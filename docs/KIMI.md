# 在推理服务中使用 Kimi K3.1 Pro 解析器

[XTML 协议和异常策略](KIMI_PROTOCOL.md) · [Lean 规范与验证](KIMI_VERIFICATION.md) · [延迟、吞吐和内存](KIMI_PERFORMANCE.md)

**每次生成新建一个解析器，只传本轮新增的 token ID。** 保留所有控制 ID。把 `response` 文本发给用户，单独保存 `reasoning`。工具名一出现就按 `index` 建槽位，在同一槽位里追加 `arguments`。工具是否完整由该槽位的 `complete` 决定。

## 构建与试跑

在项目根目录使用 `lean-toolchain` 指定的 Lean 4.37.1 和 Lake。没有外部 Lean 包。编译和 `lake test` 不需要模型目录。运行 Kimi 时只需检查点里的 `tiktoken.model`，无需 Python、Rust、权重或网络。

```sh
lake build Kimi kimi
export KIMI_VOCAB=/models/target/tiktoken.model
.lake/build/bin/kimi < examples/kimi-batch.jsonl
.lake/build/bin/kimi < examples/kimi-stream.jsonl
.lake/build/bin/kimi < examples/kimi-cutoff.jsonl
```

`lake build kimi` 只构建服务所需的原生目标。部署时复制 `.lake/build/bin/kimi` 和词表，用 `kimi --vocab /path/to/tiktoken.model` 指定路径。`scripts/package.sh` 生成的原生包也包含 `bin/kimi`，Kimi 词表需单独提供。

查找顺序为 `--vocab`、`KIMI_VOCAB`，然后在工作目录、程序目录、程序目录的上一级和上三级、`/models/target` 依次检查 `data/tiktoken.model` 和 `tiktoken.model`。常驻进程一次加载，可连续处理多轮。另一个程序 `glimmer` 仍使用自己的词表和协议。

### 两次同名调用，中途停止

```sh
python3 examples/kimi.py          # 标准库客户端，逐 token 消费
python3 examples/kimi.py --cut    # 在第二个文件名中停下
lake env lean --run examples/KimiUse.lean
```

[示例消息](../examples/kimi-batch.jsonl) 是官方模板渲染的 107 个新增 ID。可见回复为“我先读两个文件。”。第 78 个 ID 后以 `length` 结束，[汇总](../examples/kimi-cutoff.jsonl) 中的 `status.closed = 1`、`status.current = 1`、`status.fault = "incompleteCall"`。两个槽位如下。

| index | name | 已交付的 arguments 字符串 | closed | complete | candidate | blockClosed |
| ---: | --- | --- | --- | --- | --- | --- |
| 0 | `read_file` | `{"path":"A.lean"}` | true | true | true | false |
| 1 | `read_file` | `{"path":"B.` | false | false | false | false |

完整输入中，第 53 和 100 个 ID 分别闭合调用，第 103 个闭合工具区块。第二次调用的参数最终为 `{"path":"B.lean","start":2}`。截断时没有补引号或右花括号。第一次调用的内容和完成判定已经固定。

## 选择起始通道

生成提示通常已经打开第一个通道。三种设置方式选一种，缺省按官方 `thinking=true` 处理。

| JSON 请求字段 | Lean 模式 | 适用输入 |
| --- | --- | --- |
| `"thinking":true` 或 `"mode":"thinking"` | `.thinking` | 官方默认续写，初始文本为推理 |
| `"thinking":false` 或 `"mode":"response"` | `.response` | 关闭思考，初始文本立即可见 |
| `"prompt_tokens":[…]` | `Mode.ofPrompt? v ids` | 从生成提示末尾识别上述两种模式。给最后 10 个 ID 就够了，识别失败会拒绝请求 |
| `"mode":"tagged"` | `.tagged` | 模型从显式通道标签或完整 assistant 消息头开始。无标签的开头按公开文本处理 |
| `"mode":"auto"` | `.auto` | 缺少提示上下文。暂存初始普通文本，直到标签消除歧义。截断时不把待判定文本交给任何通道 |

**实时显示时优先传已知模式或提示词尾部。** 同一串开头文字可能属于两个通道。`auto` 无法在没有后续证据时保证立即显示。历史消息、之前的调用、工具结果和提示本身不要放进 `tokens`。

## 原生 Lean API

运行时导入 [Kimi.Parser](../Kimi/Parser.lean)。[完整示例](../examples/KimiUse.lean) 同时调用一次性与流式 API 并核对整份结果。

```lean
import Kimi.Parser
open Kimi

def runTurn (v : Vocab) (tools : Tools) (chunks : Array (Array TokenId))
    (mode : Mode) (reason : End) : IO Result := do
  let mut p := Parser.new v tools mode
  let mut out : Output := {}
  for chunk in chunks do
    let (q, es) := p.feed chunk
    for e in es do
      if let .text .response s := e then IO.print s
      -- e.index? and e.arguments give the slot and JSON delta.
    out := out.consume es
    p := q
  let (q, es) := p.finish reason
  return ⟨out.consume es, q.status⟩

def runBatch (v : Vocab) (ids : Array TokenId) : Result :=
  parse v ["read_file"] ids .thinking .eof
```

- `let v ← Vocab.load (← Vocab.defaultPath)` 读原始词表。多个请求可共享 `v`，每个请求独立持有 `Parser`。
- `Tools` 是 `List String`。`Tools.parse` 从 JSON 字符串读取，`Tools.fromJson` 接受 `Glimmer.Json`，两者返回 `Except String Tools`。
- `p.feed ids` 返回新状态和当前块的 `Array Event`。每次用新状态继续。`p.status` 可随时读取。`p.finish reason` 标记外部结束，不生成额外事件。
- `Output.consume` 是可选的汇总器。`out.calls[i]?` 取 `Option Call`，调用名在 `c.info.name`，参数在 `c.arguments`。可查 `c.complete`、`c.candidate` 和 `out.blockClosed i`。
- 只需消费增量时可丢弃事件数组。`p.feedWith step acc ids` 和 `p.finishWith step acc reason` 接受纯函数 `step : A → Event → A`，返回 `Parser × A`，省去事件数组。单个数据段可能更细。`parse` 直接汇总，不保留事件日志。

## JSON Lines

[KimiMain.lean](../KimiMain.lean) 每行接收一个 UTF-8 JSON 对象，回复一行并刷新。一个进程同时保有一轮流式状态。空白行跳过，请求格式错误返回 `{"error":"…"}` 并保留原状态。标准输入 EOF 退出进程，需要结束状态时请先发 `finish`。

```jsonl
{"thinking":false,"tokens":[22931,163588,12092,163589,163586]}
{"op":"start","tools":["read_file"],"prompt_tokens":[163587,39964,163589],"collect":true}
{"op":"feed","tokens":[163588,39964,163589,163587,12092,163589,22931]}
{"op":"finish","end":"length"}
```

第一行是独立的批量请求，得到 `output.content = "hello"`。第二行开始另一轮，第三行已经交付 `{"type":"text","channel":"response","text":"hello"}`。这一轮在回复通道内停止，最后一行报告 `incompleteChannel`，已交付的 `hello` 保留。

| op | 输入 | 输出 |
| --- | --- | --- |
| `parse` 或省略 | `tokens`，可选工具、起始通道、`end` | `output` 和 `status`。对当前流式轮次无影响 |
| `start` | 可选工具、起始通道、`collect`，默认 true | 替换本进程当前轮次，返回空 `events` 和初始 `status` |
| `feed` | `tokens` 为自然数数组，允许空块 | 所有新增 `events` 和当前 `status` |
| `finish` | 可选 `end`，默认 `eof` | 空 `events`、最终 `status`。开启收集时另有 `output` |

`tools` 默认 `[]`。数组元素可以是名称字符串、`{"name":"f"}` 或 `{"type":"function","function":{"name":"f","parameters":{…}}}`。配置解析器拒绝空名和重名。匹配按解码后的完整名称进行，大小写和 Unicode 拼写均有意义。XTML 已显式声明值类型，解析器不按工具 schema 猜测或改写参数。

外部 `end` 可选 `stop`、`length`、`cancelled`、`eof`、`eom`、`eos`。后两种用于引擎已经剥离终止 ID 的情况。最先发生的带内结束、结构错误或显式结束生效。其后再发 `feed` 或 `finish`，状态不变也不再交付事件。

### 消费增量

[Python 示例](../examples/kimi.py) 展示了 `collect:false` 的常驻进程用法。`feed` 可在同一包里交付多项。按顺序处理所有事件，即使该包同时报告错误也要保留先前的有效增量。

| type | 何时出现 | 调用方操作 |
| --- | --- | --- |
| `text` | 有完整 Unicode 标量 | 按 `channel` 将 `text` 追加到 `reasoning` 或 `response`。汇总里的公开字段名为 `content` |
| `call` | 调用头的 SEP | 在 `index` 建槽，保存 `name`、`registered`、`wireIndex`、`indexMatches` |
| `value` | 参数头的 SEP | 记录 `form`、`valueType`、可选 `key`、`duplicate` |
| `data` | 值的可解码片段 | 可从 `raw` 取得原文。JSON 增量用 `arguments` |
| `endValue` | 值的闭标签 SEP | 检查 `valid` 和 `actual`。JSON 的 null 对应字符串 `"null"`，无法解析对应 JSON null |
| `close` | 调用闭标签 SEP | 先追加最后的 `arguments`，再读取 `complete` 和 `problem` |
| `blockClosed` | 工具区块闭标签 SEP | `index < count` 的调用均收到外层确认 |

从 `call` 到 `close` 的每个事件都带 `index` 和 `arguments`。**把这些事件的 `arguments` 原样串接一次**，其中已有键、转义和标点，不能再把 `raw` 拼进去。`arguments` 在传输 JSON 内是字符串。事件分组可随块大小改变，字符顺序和所有边界事件相同。

### 判定完成状态

| 字段 | 可以确定的事实 |
| --- | --- |
| `closed` | 已有该调用自己的完整闭标签。调用名、参数和错误判定随即固定 |
| `complete` | `closed` 且参数通过本协议的类型、JSON 和分字段重名检查，能解码出 JSON 对象 |
| `candidate` | `complete && registered && indexMatches`。流式客户端用 `call` 和 `close` 的字段计算 |
| `problem` | 第一个参数问题，`duplicate` 或 `badValue`。开放调用中为 null 只表示尚未发现问题 |
| `blockClosed` | 包围该调用的工具区块也已结束，等价于 `index < output.sealedCount` |

**执行前仍需检查工具 schema、权限和业务约束。** 若业务要求整批提交，再等 `blockClosed` 或完整消息。调用索引每轮从 0 重新开始。连续两次调用同名工具会占用两个槽位。应用需要跨轮的调用 ID 时自行生成，并将对应结果关联回下一轮历史。

`status.closed` 统计结构闭合的调用，包含参数不合格的项。`status.current` 是唯一未闭合槽位的索引，无则为 null。`status.terminal` 表示这一轮停止接收数据，`reason` 记录结束来源，`fault` 记录解析或截断问题。参数问题在各调用中单独报告。`messageClosed` 说明确实读到消息闭标签。其余位置字段及完整异常表见[协议文档](KIMI_PROTOCOL.md)。

## 验证

```sh
lake test
scripts/verify_kimi.sh
uv run --with-requirements tests/kimi/requirements.txt scripts/verify_kimi.sh /models/target
```

最后一个命令还使用本地官方 tokenizer 复核固定样本并做随机往返。参见[各步依赖与证明边界](KIMI_VERIFICATION.md)。
