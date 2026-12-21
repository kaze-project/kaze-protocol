# DeepSeek V4.1 Flash 流式解析器

输入是**本轮可用的工具和 assistant 新生成的 token ID**。输出分为私有推理、可见回复和按生成顺序编号的工具调用。流式接口每次只返回增量，批处理接口直接返回汇总。两种接口共享同一套结束规则。

[协议与 Lean 证明](DEEPSEEK-VERIFICATION.md) · [延迟、吞吐和内存](DEEPSEEK-PERFORMANCE.md) · [Glimmer 1.5](../README.zh-CN.md#glimmer-15-流式解析器)

## 构建与试跑

在仓库根目录使用 [lean-toolchain](../lean-toolchain) 指定的 Lean 4.37.1 和 Lake。构建、解析和 Lean 测试不需要网络、模型权重、Python 或 Rust。运行 Python 示例只需要标准库。

```sh
lake build DeepSeek deepseek
lake exe deepseek_test
.lake/build/bin/deepseek < examples/deepseek/batch.jsonl
.lake/build/bin/deepseek < examples/deepseek/stream.jsonl
.lake/build/bin/deepseek < examples/deepseek/cutoff.jsonl
lake env lean --run examples/deepseek/Use.lean
python3 examples/deepseek/consume.py --cut
```

只需原生程序时可以单独执行 `lake build deepseek`。部署时复制可执行文件和 [data/deepseek-v41.bpe](../data/deepseek-v41.bpe)，也可以用 `--vocab FILE` 或环境变量 `DEEPSEEK_VOCAB` 指定词表。查找顺序为命令行、环境变量、当前目录、程序目录、程序的上一级与上三级目录下的 `data/deepseek-v41.bpe`。词表加载一次，所有轮次共用。预编译包可直接使用 `./bin/deepseek`。

最小的一次性请求可以直接复制运行。

```sh
printf '%s\n' '{"tokens":[30594,128822,23166,1]}' | .lake/build/bin/deepseek
```

得到 `output.reasoning = "你好"`、`output.content = "Hi"`、`output.calls = []` 和 `status.reason = "eos"`。只把 `content` 送到用户回复区域。

## 把解析器接到推理服务

1. 每次生成前选择起始模式，创建一个解析器。可重用词表和已解析工具表。一轮产生多个调用时无需重建。工具结果进入下一次提示后，为**下一段续写**重新初始化。
2. 顺序传入新增 ID，允许空块。不要传历史消息、工具返回结果、提示头或上一次已经交过的 ID。保留 ID 1 以及思考、DSML 的专用 ID。先把 ID 解码为普通字符串会丢失区分标记和文字所需的信息。
3. 立即处理每个事件。分别追加 `reasoning` 和 `content`，按 `index` 保存调用名和参数。只想转发增量时可关闭服务端汇总。
4. 一旦 `status.terminal` 为真就可停止。若引擎剥离 EOS、达到长度限制或取消了生成，要传入实际结束原因。**也要处理 finish 的事件**，例如最后一个尚未确定是标签还是正文的 `<`。
5. 依据下表选择下一步。解析器始终不执行工具。

### 如何选择起始模式

| 提示的末尾 | Lean | JSON Lines | 新生成部分 |
| --- | --- | --- | --- |
| `<think>`，ID 128821 | `.thinking` | `"thinking"`，默认 | 私有推理，ID 128822，然后是可见回复和可选调用 |
| `</think>`，ID 128822 | `.chat` | `"chat"` | 可见回复和可选调用 |
| 官方的 `action`、`query`、`authority`、`domain`、`title`、`read_url` 任务标记 | `.chat` | `"chat"` | 任务结果，无推理区 |

可传入 `prompt_tokens`，只检查最后一个 ID，传最后一项也够用。Lean 中提供 `Mode.fromPrompt?` 和 `Parser.fromPrompt?`。无法识别时返回 `none`，命令行会返回 `error`。如果同时给出 `mode`、`thinking_mode` 和提示结尾，三者须一致。任务提示以实际结尾为准，可以只传 `prompt_tokens`。

一串普通文字在两种模式下都可能是合法前缀。仅凭这些 ID 无法知道它是推理还是回复。缺省值选择推理，防止在等待 `</think>` 时提前公开文字。

### 怎样判断能用到哪一步

下表是汇总 `output.calls[i]` 中的标志。索引从 0 开始，同名调用也有不同索引。

| 标志 | 为真时可以确定的事 |
| --- | --- |
| `closed` | 已读到该次调用的结束标签。调用名、参数和诊断已冻结。 |
| `complete` | 已闭合，且每个采用的值都能独立解码，组合后一定是 JSON 对象。仍可能有重复键、工具未注册或类型不符等诊断。 |
| `clean` | `complete`，工具名合法且已精确注册，解析器执行的各项检查均通过。 |
| `blockClosed` | 该索引已被外层 `</｜DSML｜ calls>` 确认。 |
| `candidate` | `clean && blockClosed && status.normalEnd`。可以交给下一步完整参数校验、权限及业务检查。 |

`candidate` 是**每次调用独立**的筛选结果。一个调用有参数错误时，同块的其他调用仍可能通过。若业务要求整块原子执行，可额外要求有调用且全部通过。完整的 Schema 验证、权限、幂等和调用之间的依赖由执行方负责。不要用尝试解析半段 JSON 的成功与否来代替上面的判断。

[截断示例](../examples/deepseek/cutoff.jsonl) 在生成第二个参数值期间用 `length` 结束。此时 `status.closed = 1`、`current = 1`、`fault = "incompleteTool"`。

| 调用 | 已收到的参数 | closed | complete | candidate |
| --- | --- | --- | --- | --- |
| 0 · `repo::read` | `{"path": "src/main.lean", "lines": [1, 40]}` | true | true | false |
| 1 · `search` | `{"query": "def parse` | false | false | false |

第一条已经完整，可以预先校验。第二条的 `preview.raw` 是 `def parse`。外层块还没闭合，整轮也没有正常停止。[完整示例](../examples/deepseek/stream.jsonl) 读到外层结束标签及 EOS 后，两个 `candidate` 均为真。

## Lean 接口

原生服务只需 `import DeepSeek.Parser`。检查定理时使用 `import DeepSeek`。以下函数和 [可运行的完整示例](../examples/deepseek/Use.lean) 使用相同的公开接口。

```lean
import DeepSeek.Parser
open DeepSeek

def collectTurn (v : Vocab) (tools : Tools) (mode : Mode)
    (chunks : Array (Array TokenId)) (why : End) : Result := Id.run do
  let mut p := Parser.new v tools mode
  let mut out : Output := {}
  for ids in chunks do
    let (next, events) := p.feed ids
    out := out.consume events
    p := next
  let (done, events) := p.finish why
  return ⟨out.consume events, done.status⟩
```

* `Vocab.load` 读取并检查词表布局，`Tools.parse json` 解析工具数组，类型为 `Except String Tools`。Lean 直接构造 `Tools` 时每个 `Tool.name` 应是带命名空间的完整名称，并保证唯一。
* `observe v tools ids mode none` 观察尚未主动结束的前缀。ID 内已有 EOS 或遇到错误时仍可终止。`parse v tools ids mode why` 等于用 `some why` 观察，默认 `why = .eof`。
* `p.feed ids` 和 `p.finish why` 返回新解析器和本次的 `Array Event`。使用新解析器推进。汇总后从 `result.output.calls[i]?` 取记录，从 `c.info` 取名称，用 `result.output.blockClosed i` 和 `result.candidate i` 检查相应标志。
* `c.object?` 只在该调用完整时按需解出 JSON 对象。`result.candidate? i` 只在该索引通过候选筛选后返回 `some (info, obj)`。用 `obj.lookup "path"` 等读取字段，数值在 `.num` 中保留词法原文。缺少调用或检查未通过时为 `none`。
* `p.feedWith sink acc ids`、`p.finishWith sink acc why` 直接把事件折入任意累加器，省去事件数组。`p.feedRuns sink acc ids` 还可合并单个 token 中的相邻文字或参数数据。对满足 `Compatible` 的消费函数二者结果相等。关心包次数的函数应明确选择接口。
* 只需增量时，无须保留旧解析器、历史 token 或 `Output`。每条并发流持有独立的解析器值。若保留所有历史快照，输出所占内存也会被保留。

## JSON Lines 接口

一个常驻进程维护一个流式会话。每行写一个 UTF-8 JSON 对象，每行读一个响应，程序逐行刷新。空白行跳过。以下四行可以直接传给同一个进程。

```jsonl
{"op":"start","mode":"chat","tools":[],"collect":true}
{"op":"feed","tokens":[23166,21716]}
{"op":"feed","tokens":[240,1]}
{"op":"finish","end":"eof"}
```

第一块立即返回 `Hi`，并保留 3 个字节。第二块补全 `🌏`，随后遇到 EOS。最后一次请求取回汇总。实际服务集成可参考 [Python 消费示例](../examples/deepseek/consume.py)，用引擎产生的新 ID 数组迭代器替换 `chunks`。

| op | 输入 | 响应 |
| --- | --- | --- |
| `parse`，可省略 | `tokens`，可选工具、起始模式与 `end` | `output`、`status`。独立计算，保留已有流式会话。 |
| `start` | 可选 `tools`、起始模式、`collect` | 新建或替换会话，返回空 `events`、初始 `status`。默认汇总。 |
| `feed` | `tokens` 非负整数数组 | 本次 `events`、最新 `status`。 |
| `snapshot` | 无 | 需要 `collect=true`，只观察当前 `output` 和 `status`。 |
| `finish` | 可选 `end` | 最后的 `events`、`status`。开启汇总时还返回 `output`。 |

`tools` 可为 OpenAI 函数数组、直接的函数定义或名称字符串数组。支持 `namespace` 字符串、含 `name` 的对象、函数上的同名字段或已经限定的 `repo::read`。命名空间冲突、空分量、多个 `::` 分隔符、重复注册都会让请求失败。只按完整名称查找，不根据后缀猜工具。可选的简单注册表写作 `["repo::read","search"]`。

`end` 可选 `eos`（已知引擎移除了 EOS）、`stop`（明确正常停止）、`length`、`cancelled`、`eof`（只知数据已尽，默认）。`parse` 还允许 `"live"`，表示暂时观察。第一个终止条件生效。用 `finish` 之后的 `feed` 不能恢复本轮。需要续传时使用 `snapshot`。进程标准输入 EOF 本身不产生额外响应。

### 消费增量

| 事件 `type` | 应如何处理 |
| --- | --- |
| `text` | 按 `channel` 把 `text` 追加到 `reasoning` 或 `content`。 |
| `call` | 新建索引，保存 `qualifiedName`、`namespace`、`name`、`registered`、`validName`。第一段 `arguments` 为 `{`。 |
| `parameter` | 开始一个字段，含 `key`、`string` 布尔值或 null、`encoding`。 |
| `data` | `raw` 用于即时预览。相同内容对 JSON 的贡献已计入 `arguments`。 |
| `endParameter` | 当前字段结束，含 `valueType` 和 `mismatch`。关闭预览。 |
| `duplicate` | 报告重复键，不覆盖首次取值。 |
| `close` | 调用闭合，含 `complete` 和缺失的必填项 `missing`。 |
| `blockClosed` | `count` 个调用已由外层结束标签确认。 |

**所有带 `index` 的事件**都要将 `arguments` 原样追加一次，并依次收集可选的 `issues`。不要重新插入逗号、引号或大括号。即使 `collect=false`，也可以由这些增量、外层 `count` 和结束状态恢复调用并计算是否为候选。相邻片段可能随分块合并，逐字符内容、结构事件和顺序不变。

### 状态与诊断

* `status.zone` 是当前或停止时的位置，依次可能为 `thinking`、`content`、`beforeInvoke`、`inInvoke`、`inValue`、`afterInvoke`、`afterBlock`。形成完整的开始标签前不会创建新调用。
* `status.closed` 是已闭合的调用数，`current` 是唯一仍在生成的调用索引或 null。`blockClosed` 表示外层块已结束。仅文本回复不需要工具块。
* `heldBytes` 是暂存的不完整 UTF-8 字节数。`heldAtoms` 是当前候选分隔符的长度或标签识别进度。正文至多 10 个协议原子，值内至多 13 个，标签名没有这个上限。专用 DSML 在分隔符中计一个原子。
* `terminal` 表示无需继续输入。`normalEnd` 需要终止、没有 `fault` 且原因为 `eos` 或 `stop`。`length`、`cancelled`、`eof` 即使碰巧落在完整结构末尾也不算正常停止。
* 请求无效时返回 `error`，原会话保持不变。模型输出错误体现在 `status.fault` 或每个调用的 `issues`。终止错误不抹掉此前的增量。详细的歧义策略和错误表见 [协议说明](DEEPSEEK-VERIFICATION.md)。

## 验证

```sh
scripts/verify_deepseek.sh
lake test
```

第一条运行 DeepSeek 离线验证，第二条保留原项目的 Glimmer 回归入口。可选的官方模板比对、独立内核重放、证明范围与可信边界见 [验证说明](DEEPSEEK-VERIFICATION.md)。在 Linux 上运行 `scripts/package.sh` 可生成四套解析器的源码包和原生包。
