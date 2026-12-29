# GLM-5.3 流式解析器

输入是本轮的工具表和 **生成提示之后新增的 token ID**。输出分成 `reasoning`、`content`、按原始顺序编号的 `calls`。每次调用单独提供工具名、可追加的参数 JSON、完成标志和诊断。只把 `content` 当作用户可见的回复。

[Lean 示例](../examples/glm53/Use.lean) · [Python 示例](../examples/glm53/consume.py) · [形式化规范和验证](GLM53-VERIFICATION.md) · [性能与内存](GLM53-PERFORMANCE.md)

## 运行

项目固定 Lean 4.37.1，使用 Lake，无外部 Lean 包。运行只需原生程序和仓库内的 [GLM 字节表](../data/glm53.bpe)。无需模型权重、模型服务、Python 或 Rust。在项目根目录运行

```sh
lake build glm53
.lake/build/bin/glm53 < examples/glm53/batch.jsonl
.lake/build/bin/glm53 < examples/glm53/stream.jsonl
.lake/build/bin/glm53 < examples/glm53/cutoff.jsonl
lake env lean --run examples/glm53/Use.lean
python3 examples/glm53/consume.py --cut
```

整个项目用 `lake build` 构建。用 `scripts/package.sh` 生成包含四套解析器的源码包和当前平台原生包，校验和在 `dist/SHA256SUMS`。原生包解压后可直接运行 `./bin/glm53 < examples/glm53/stream.jsonl`。原有 `glimmer` 及 `Glimmer.Parser` 的调用方式保持不变。单独部署 GLM 时将 `glm53` 和 `data/glm53.bpe` 一起复制，或使用 `--vocab FILE`。查找顺序为命令行、`GLM53_VOCAB`、当前目录、可执行文件目录、其父目录、可执行文件目录上溯三级的目录。各目录都查找 `data/glm53.bpe`。词表来源见 [GLM53-NOTICE](../data/GLM53-NOTICE)。

三个输入样例描述同一轮的两次 `read`。完整回复的第一组参数是 `{"path": "src/lib.py", "lines": [1, 20]}`，第二组是 `{"path": "tests/test_main.py"}`。`cutoff.jsonl` 在第二条路径生成到 `tests/test` 时截断。此时 `closed=1`、`current=1`、`reason="length"`、`fault="incompleteTool"`，第一组仍完整，第二组的 `preview.raw` 为 `tests/test`。索引从 0 开始，即便名称相同也能区分两次调用。

## 接到推理服务

1. 用官方模板构造历史和本轮提示。每次生成新建一个 `Parser`，可共享只读词表。本轮工具列表在整个生成期间固定。历史助手消息、工具结果、`<|assistant|>` 以及预填的 `<think>` 均留在提示里。
2. 传递刚生成的 ID，保留专用标记。收到 `text` 按通道追加。按 `index` 独立保存每个 `call` 的 `name`，并把**所有**该索引事件的 `arguments` 按顺序拼接。边读边显示参数时使用 `parameter.key` 和 `data.raw`。预览与 JSON 是两条独立的增量流，避免重复显示。
3. 收到 `close` 后该次调用已完整，无需等后一个调用或整轮结束。具体执行前检查工具是否在本轮可用、诊断、完整 JSON Schema 和授权。高风险操作还可要求整轮正常结束。解析器不执行工具。
4. 若服务剥掉终止 token，调用 `finish` 并说明原因。保留终止 token 时，首个终止原因已经生效。工具结果通过模板生成下一轮提示，随后换一个解析器。需要继续生成的临时停顿只读 `status`，不要提前 `finish`。

### Lean

```lean
import Glm53.Parser
open Glm53

def demo : IO Unit := do
  let v ← Vocab.load
  let ts ← IO.ofExcept <| Tools.parse r#"[{"name":"read"}]"#
  let (p, a) := (Parser.new v ts).feed #[154842, 14978, 154843, 878]
  let (q, b) := p.feed #[154844, 154829]
  let (r, c) := q.finish .stop
  let o := ((Output.consume {} a).consume b).consume c
  IO.println o.content
  for call in o.calls do
    IO.println s!"{call.index} {call.name} {call.arguments} {call.complete}"
  IO.println (repr r.status)
```

| 入口 | 返回值与用途 |
| --- | --- |
| `Glm53.parse v ts ids reason` | `Result` 包含 `output` 和终态 `status`，默认 `.eof`。|
| `Parser.new v ts`、`p.feed ids`、`p.finish reason` | 后两者返回新解析器和本次 `Array Event`，空块合法。每次使用返回的新状态。|
| `p.status` | 当前状态，不提交结束。|
| `Output.consume out events` | 可选累加器。完整调用用 `call.decoded?` 得到 JSON 对象，未完成时返回 `none`。|
| `events.foldl (Event.appendArguments i) acc` | 只累加索引 `i` 的参数，初始 `acc=""`。|
| `p.feedWith sink acc ids`、`p.finishWith sink acc reason` | 直接折叠到自定义状态，无中间事件数组。对同一通道的文本和相同索引、交付方式的数据，处理两段应等价于处理拼接后的一段。|

生产入口见 [Parser.lean](../Glm53/Parser.lean)、[Types.lean](../Glm53/Types.lean) 和 [Output.lean](../Glm53/Output.lean)。`import Glm53` 同时导入规范和证明。`Tools.parse` 接受 JSON 工具数组，`Tools.fromJson` 接受已经解析的值。支持 `{"name":...,"parameters":...}` 和 `{"type":"function","function":{...}}`。共享的工具读取器也可展开命名空间。名字非空且唯一，大小写、点号和前缀都按原样精确匹配。直接构造 Lean 工具列表时同名取第一项。工具加载、延迟加载及其权限由调用方决定。

### JSON Lines

UTF-8，每行一个请求，返回一行 JSON 并刷新标准输出。空行跳过。一个进程同时维护一个活动的流式回合。以下命令可独立发送一轮

```sh
printf '%s\n' '{"tokens":[154842,14978,154843,878,154844,154829],"tools":[{"name":"read"}]}' | .lake/build/bin/glm53
```

| 请求 | 作用 | 响应 |
| --- | --- | --- |
| `{"op":"parse","tools":[],"tokens":[154842,14978],"end":"stop"}` | 一次性解析，省略 `op` 也可以。与活动流隔离。 | `output`、`status` |
| `{"op":"start","tools":[],"collect":true}` | 新建或替换活动流。默认收集结果，`false` 可免存已交付的内容。 | `events: []`、`status` |
| `{"op":"feed","tokens":[154842,14978]}` | 只输入新 ID，不附带结束条件。 | `events`、`status` |
| `{"op":"finish","end":"length"}` | 结束当前流。默认 `eof`。 | `events`、`status`，收集模式下还有 `output` |

上述 `tools` 可省略，默认为空。每个 ID 必须是 JSON 自然数。请求格式错误返回 `{"error":"..."}`，保留之前状态。有效自然数超出词表属于模型流错误，出现在 `status`。进程读到标准输入 EOF 即退出，需要最终快照时先发送 `finish`。响应中的文本和参数字符串已经过传输层 JSON 编码，客户端应先解析外层 JSON。

### 事件与快照

`text` 带 `channel` 和 `text`。其余事件均带 `index` 和 **可直接拼接的字符串** `arguments`，有时为空。一次 `feed` 内可合并相邻同类文本或数据。跨块比较时忽略这些分组差异。

| `type` | 额外字段 | 何时发送 |
| --- | --- | --- |
| `call` | `name`、`registered` | 名字有明确边界时，JSON 从 `{` 开始。|
| `parameter` | `key`、`plan`、`unexpected` | 读到值起始标记，提交成员名和分隔符，已知字符串同时提交开引号。|
| `data` | `raw`、`delivery` | 收到可交付的值字符。`escaped` 追加转义片段，`json` 原样追加，`preview` 只提供原文。|
| `commitString` | 无 | 之前待定的原文已确定只能按字符串解释，集中补交开引号和之前原文的转义片段。|
| `endParameter` | `key`、`valueType`、`mismatch` | 值结束，提交剩余片段。尚待定的值在这里提交完整取值。|
| `duplicate` | `key` | 重复键只记问题，后一次值不加入参数。|
| `close` | `missing` | 在允许关闭的位置收到结束 ID，提交 `}`，该索引冻结。|

`output.calls[i]` 包含 `index`、`name`、`registered`、`arguments`、`complete`、`clean`、`issues`、`preview`。预览是当前非重复字段的 `{key,raw}` 或 `null`，字段结束后清空。历史原文已经通过事件交付。已提交的参数始终是某个合法 JSON 对象的前缀，包括错误和取消时。未完成时不会自动补引号、补右括号或合成调用。

* `complete` 表示结构完整且参数可解为一个 JSON 对象。它不保证工具已注册或参数合规。
* `clean` 当且仅当已完整、已注册、没有列出的局部问题。`issues` 按发生顺序包含 `unknownTool`、`duplicate`、`unexpected`、`typeMismatch`、`missing`，除第一种外附带 `key`。其中重复键取首个值。缺少必填键在关闭时检查。
* 同一轮稍后发生错误，已关闭调用仍保持原值。整轮的 `status.terminal` 与单次调用的 `complete` 是两个独立信号。

## 协议依据与选择

本项目以本地 GLM-5.3 的 `chat_template.jinja`、`tokenizer.json`、`tokenizer_config.json`、`generation_config.json` 和 `config.json` 为准。模板以 `<|assistant|><think>` 开始生成，历史推理清理和 `reasoning_effort` 只影响提示。模板渲染已有消息时提取 `reasoning_content`、去掉可见正文首尾空白、按字典插入顺序遍历各次调用的参数。新的输出已经是渲染边界之后的内容，解析时逐字保留两条文本通道的空白。

下式为该边界后的规范形式。`*` 表示可重复零次或多次。工具名紧跟开始标记，字符串直接写入，其他类型按 `tojson(ensure_ascii=False)` 写入。没有调用 ID 字段或包围全部调用的外层标签。

```text
turn      = reasoning "</think>" content call*
call      = "<tool_call>" name field* "</tool_call>"
field     = "<arg_key>" key "</arg_key>" "<arg_value>" raw "</arg_value>"
```

| ID | 含义 |
| --- | --- |
| 0–154819 | 普通 ByteLevel BPE。拼接原始字节后增量解 UTF-8，允许一个字符横跨多个 token。|
| 154820、154827、154829 | 分别为 `<|endoftext|>`、`<|user|>`、`<|observation|>`。命中立即结束，原因依次为 `eos`、`user`、`observation`。|
| 154821–154837 中其余 ID | 掩码、提示角色及媒体边界等，在生成流中报 `invalidToken`。|
| 154841、154842 | `<think>`、`</think>`。文本区分别切到推理、正文。起始处允许再次出现 `<think>`，同通道重复切换不输出标记。|
| 154843、154844 | `<tool_call>`、`</tool_call>`。在推理区遇到调用开始也能隐式结束推理。|
| 154847、154848、154849、154850 | 依次为键开始、键结束、值开始、值结束。|
| 154838–154840、154845–154846、154851–154855 | 保留其文本拼写，包括代码标记、`<tool_response>`、`/nothink`、框及媒体占位符。|
| ≥154856 | 词表未映射，报 `invalidToken`。模型配置的填充词表尺寸不能用作解码范围。|

### 边界与歧义

* 控制权来自专用 ID。普通字节组成的同名拼写保持为数据，不能伪造调用。推理和正文中除两个思考标记与调用开始外，非特殊标签按文本处理。遇到保留的停止 ID 时，无论当前位置都结束本轮。
* 工具名允许前导空格、制表符、CR、LF。这四种分隔符也允许在各参数对之间、键结束和值开始之间、以及调用之间。名字是连续的普通字符，非空且不含这些分隔符或 `<`。第一个分隔符、键开始或调用结束确认名字。空参数调用可一次产生 `call` 和 `close`。名称未确认时只在 `status` 记录前缀。键原样保留，允许空键。
* 读键时只有键结束 ID 结束键，读值时只有值结束 ID 结束值。其他支持的标签保留字面量，包括值内的 `</tool_call>`。键值没有 XML 实体解码。模板没有提供一般的定界符转义，**第一次出现的本字段结束 ID 生效**，即使它落在代码或嵌套 JSON 字符串中。相同 ID 序列无法表明生成者是否想引用这个结束标记。正文中的专用调用开始标记也存在同类歧义。调用方需要在执行前结合工具权限和业务语义验证。
* 首次调用后只容许分隔空白和更多调用。其他尾部文本触发 `trailingText` 并保留此前完整调用。不尝试从出错后缀中猜测下一个可执行调用。工具表为空时仍报告结构，调用带 `unknownTool`。

与参考实现 [`glm47.rs`](https://github.com/vllm-project/vllm/blob/4940aaca67f4cc162a1d11280f0561ca2e35aef0/rust/src/parser/src/reasoning/glm47.rs) 和 [`glm47_moe.rs`](https://github.com/vllm-project/vllm/blob/4940aaca67f4cc162a1d11280f0561ca2e35aef0/rust/src/parser/src/tool/glm_xml/glm47_moe.rs) 对应的规则包括隐式结束推理、灵活的名字分隔和多个调用。Rust 工具路径扫描解码文本并在整个调用收齐后转换参数。本实现对结构标记使用 ID，逐字段发送原文与 JSON，显式报告不合法的尾部和字段，类型选择遵循下表。不能把两者在非规范输入上的策略当作完全等价。

### 类型选择

| `plan` | 条件 | 提交策略 |
| --- | --- | --- |
| `string` | 类型提示仅允许字符串 | 用 JSON 字符串转义原文，不去除空白、引号或反斜杠。`true`、`001`、`"abc"` 均是原文。|
| `json` | 有类型提示且排除字符串 | 严格增量识别一个 JSON 值，保留数字词法、内部和边缘空白。只有可扩展的前缀能提交。结束时类型与提示不符则标记问题，无法形成 JSON 则报错。|
| `infer` | 缺少类型提示或字符串与其他类型共存 | 立即发送 `raw`。值结束时优先选允许的非字符串 JSON，去掉外部空白。整数候选还需满足下文的拼写规则。没有候选时对全部原文加引号并转义。若中途已能确定只能按字符串解释，可提前提交。|

例如字符串 `"12"` 和整数 `12` 都能渲染成原文 `12`。类型为 `string` 时保留字符串，类型为 `integer|string` 或无提示时选择整数。原文变成 `12s` 时，后两种允许字符串的情形可以转成字符串。在此之前只能可靠地展示原文。无类型提示时原文中的一对引号也会保留。数字不经机器浮点转换，带小数点或指数的词法归为 `number`，`integer` 只接受整数词法。

当提示允许字符串和整数、排除一般 `number` 时，整数必须能按原样渲染回来。整数零写作 `0`，十二写作 `12`。因此原文 `-0`、` 12 `、`012` 都按字符串保留。这个规则只影响 `infer` 分支。纯整数、无提示和允许一般 `number` 时的处理保持原样。见[联合类型证明](GLM53-VERIFICATION.md#联合类型的歧义和选择)。

顶层键优先查 `properties`，否则使用 `additionalProperties`。未指定时允许额外键，显式 `false` 记录 `unexpected`。共享的[提示提取器](../Glimmer/Schema.lean)支持常见类型名、类型数组、局部 JSON Pointer、`anyOf` / `oneOf` 类型并集、`allOf` 类型交集、`nullable` 和从 `enum`、`const`、`items`、`properties` 推断的外层类型。引用递归深度预算为 32，未知引用和循环可退回无提示。该检查只覆盖第一层必填键、重复键、显式禁止的额外键与外层类型等。它不检查枚举成员、范围、正则、嵌套结构、组合模式的完整约束或执行权限。

### 结束和错误

`status.zone` 取 `reasoning`、`content`、`name`、`arguments`、`key`、`beforeValue`、`value`、`afterCall`。终止时保持此前的语法位置。`closed` 是完整调用数，`current` 是已命名未完成的索引或 `null`。`heldBytes` 是未形成完整 UTF-8 字符的字节数，最多 3。`heldChars` 是尚待分隔的名字、键或等候值开始的键长度。Lean 的 `pending` 总是可读，命令行只在终态返回其字符串，以避免反复传回增长中的长键。类型未定的值见 `preview`。

`terminal=true` 表示已停止接收本轮输入，之后的输入和再次结束都不产生新事件。停止 ID 和外部结束取先到者。`reason` 接受 `stop`、`eof`、`length`、`cancelled`，也可传被上游剥掉的 `eos`、`user` 或 `observation`。原因和故障可同时存在。长度截断在正常正文位置可以没有故障，不能据此断言回复语义已完结。

| `fault` | 含义 |
| --- | --- |
| `null` | 到当前边界未发现错误。结合 `terminal` 和 `reason` 判断是否已结束。 |
| `incompleteUtf8` | 结束时仍有未完成字符，优先于下两种截断。 |
| `incompleteReasoning` | 结束时仍在推理区。保留已收到的推理，正文不补写。 |
| `incompleteTool` | 结束时仍在工具名、参数或调用内部。 |
| `invalidToken`、`invalidUtf8` | 未映射的 ID 或非法编码。前者另附 `invalidToken` 数值。半个字符后接非终止语法标签也属非法编码。 |
| `invalidName`、`expectedKeyOrClose`、`expectedValue`、`trailingText` | 结构偏离上述语法。 |
| `invalidJson` | 严格 JSON 字段不能继续，或读到值结束标记时仍不完整。例如非法转义或孤立代理项。 |

后三行属于读入时的致命错误，`reason=null`，第一处错误冻结已交付前缀。识别基本单位是普通 UTF-8 字符或一个专用标签。触发致命错误的单位和其后内容均不提交。单次调用的局部 `issues` 不会自动终止下一次调用。
