# 形式化规范与验证

## 重现

```sh
lake build
lake test
lake env lean scripts/Audit.lean
LEAN_NUM_THREADS=4 lake env leanchecker Glimmer
```

默认构建包含 [Glimmer.lean](../Glimmer.lean) 导入的整个库、规范和证明，以及 `glimmer` 原生程序。要逐个查看定理，可在导入 `Glimmer` 的文件中执行下列命令。

```lean
import Glimmer
#print Glimmer.Spec.Published
#print Glimmer.Spec.RoundTrip
#print Glimmer.Output.Stable
#check Glimmer.parse_correct
#check Glimmer.Parser.deliver_correct
#check Glimmer.Parser.chunk_invariant
#check Glimmer.Parser.events_irrevocable
#check Glimmer.Parser.output_irrevocable
#check Glimmer.Parser.snapshot_exact
#check Glimmer.Parser.preview_sound
#check Glimmer.Parser.arguments_prefix
#check Glimmer.Parser.complete_sound
#check Glimmer.Parser.complete_decodes
#check Glimmer.Parser.clean_iff
#check Glimmer.Json.parse_quote
#check Glimmer.Parser.clean_sound
#check Glimmer.Parser.template_roundtrip
#check Glimmer.Parser.template_eom
#print axioms Glimmer.parse_template
```

[Audit.lean](../scripts/Audit.lean) 枚举所有导入的 Kaze、Glimmer 和 Kimi 模块及其声明，包括私有辅助声明。它拒绝新增公理，也检查每个声明的传递公理依赖，白名单只有 Lean 的 `propext`、`Classical.choice`、`Quot.sound`。最后打印核心定理的依赖。`leanchecker` 用 Lean 内核重新检查库的编译产物。还可以执行 `LEAN_NUM_THREADS=4 lake env leanchecker --fresh Glimmer`，在空环境中重放包括上游依赖的整个导入闭包。测试与基准没有作为证明前提，也没有用原生计算替代内核证明。

## 规范如何独立于实现

有两种互补的检查。

1. **任意有限输入的语义**　[Spec.run](../Glimmer/Spec.lean) 从完整 ID 列表与可选结束条件产生语义推导。它依次解释完整的字节与控制符序列、字符与控制符序列、类型化协议项序列、事件序列。每种推导的剩余状态决定观察到的 `status`。`none` 表示没有额外的结束信号，`some r` 在列表末端附加一次显式结束。列表本身可以已经含有 EOS、EOT 或错误。
2. **从消息出发的往返规范**　[Message.render、Message.renderPrefix 和 Published](../Glimmer/Spec/Template.lean) 不读取解析器状态。两个渲染函数按模板写出字节与控制符序列。`Published` 直接用原消息列表判断四个文本视图、调用次序、名字、完整参数、内外闭合、结束原因和错误状态。它能检验解析器与低层规范共同采用的协议约定。

在第一种检查中，规范保留整个字段历史。每次按全串的最长候选后缀计算可交付部分。实现仅保存尚未决断的后缀。语义写入器按顺序保存已见键的列表和完整字段，即使它只有字符串一种可能。实现用哈希集合去重，用增量 JSON 状态决定何时能够丢弃历史。批处理将事件直接折叠进结果，流式版本额外合并相邻同通道片段。协议的原子规则、工具名与类型决策、事件观察接口是明示的共享定义。[单次调用的规范](../Glimmer/Spec/Snapshot.lean) 不依赖事件或写入器。它直接解释已结束的参数列表，再看末尾是闭合、等待下一个标签还是正在输入参数。连同对原始字段列表构造对象、按通道投影和计数的独立刻画，可以从结果反查原始协议项。

### 读定理时的约定

- 以下名字都在 `Glimmer` 下。`Parser.flatten` 按序连接所有输入数组。`Parser.deliver` 是反复调用真实 `feed`、可选调用一次 `finish` 并收集所有事件的数学模型。`collected` 再用 `Output.consume` 得到可观察结果。这两个定义都在证明文件里，服务可以直接逐批消费，避免保留日志。
- 比较事件时仅将 `text` 和 `raw` 按 Unicode 标量展开为 `Event.atoms`。每个结构事件的顺序、索引、字段边界、诊断都保留。不同分块产生的数组边界无需一致。完整结果相等则连参数 JSON 字符串、预览和全部状态字段也完全相等。
- 不撤回定理左侧为尚未显式结束的前缀，右侧允许继续输入并可显式结束。左右的分块可以无关。对两个不同截断点都先 `finish` 会得到两个独立终止的会话。此时尾部的 `to=...` 等歧义允许由各自结束条件消解。若已收到 EOS、EOT、错误或已显式结束，同一会话的后续输入不再改变结果。

## 定理索引

| 要核实的性质 | 定理与源文件 |
| --- | --- |
| 实际一次性入口等于整串语义，工具、长度、合法性均无限制 | [`parse_correct`](../Glimmer/Proof/Core.lean) |
| 真实在线实现对任意纯累积函数的细粒度事件折叠符合规范，包含任意空分块 | [`Parser.foldChunks_correct`、`Parser.feed_append`](../Glimmer/Proof/Core.lean) |
| 实际对外事件数组、状态、汇总均符合规范 | [`Parser.deliver_correct`、`Parser.collected_correct`](../Glimmer/Proof/Streaming.lean) |
| 同一 ID 串、同一结束条件下，任意分块观察相同，结束后等于批处理 | [`Parser.chunk_invariant`、`Parser.stream_eq_parse`](../Glimmer/Proof/Streaming.lean) |
| 所有已发布事件保持为前缀，包括原文预览与字段切换 | [`Parser.events_irrevocable`](../Glimmer/Proof/Streaming.lean) |
| 各通道、每次调用的参数与问题列表只追加，索引和名字固定，闭合后整个 Call 不变，外层确认单调 | [`Parser.output_irrevocable`、`Output.Stable.frozen`、`Output.Stable.sealed`](../Glimmer/Proof/Stability.lean) |
| 终止后追加任意后缀或重复结束不改变观察结果 | [`Parser.finish_terminal`、`Parser.eos_terminal`、`Parser.stopped_deliver`、`Parser.after_terminal`](../Glimmer/Proof/Termination.lean) |
| 可见、私有、进度和答案各自是对应正文的有序拼接 | [`Parser.projected`、`Spec.body_exact`](../Glimmer/Proof/Routing.lean) |
| 每个槽的名字来自对应开始事件，参数恰好由该索引的增量拼成，完成等价于索引小于 closed | [`Parser.calls_correct` 与 `CallsMatch`](../Glimmer/Proof/Calls.lean) |
| 长度恰为已识别的开始标签数，closed 恰为闭标签数，至多一个未完成调用 | [`Spec.grammatical`](../Glimmer/Proof/Shape.lean)、[`Parser.counts_exact`](../Glimmer/Proof/Count.lean) |
| 每个调用槽的完整记录等于对其原始字段的直接解释，覆盖半截参数、类型未决、JSON 前缀和每条诊断 | [`Spec.snapshot_at`](../Glimmer/Proof/Snapshot.lean)、[`Parser.snapshot_exact` 与 `Spec.Accounted`](../Glimmer/Proof/Preview.lean) |
| 原文预览来自首个同名且未闭合的参数。任何截断和错误下，已提交的 `arguments` 都是某个合法 JSON 对象的前缀 | [`Parser.preview_sound`、`Parser.arguments_prefix`](../Glimmer/Proof/Preview.lean) |
| 对任意输入，每个已完成调用都可在协议项序列中找到完整的 invoke 见证，参数等于整字段对象且识别为 JSON object | [`Parser.complete_sound` 与 `Spec.Witness`](../Glimmer/Proof/Complete.lean) |
| 用实际 JSON 解码器读取任意完整调用的参数一定得到对象 | [`Parser.complete_decodes`](../Glimmer/Proof/Clean.lean)、[`Json.parse_object`](../Glimmer/Proof/Decode.lean) |
| `clean` 当且仅当调用存在、块已确认、工具已登记且路由匹配、键不重复、必填键齐全，每个字段均无恢复、额外键和提示类型诊断 | [`Parser.clean_iff`、`Spec.Qualified` 与 `Spec.Checked`](../Glimmer/Proof/Clean.lean) |
| 外层确认数恰为最近一个块闭合处的已闭 invoke 数。clean 保证已注册、已对齐、无诊断、完整对象且得到外层确认，并且后续保持 | [`Parser.blocks_exact`、`Parser.clean_sound`、`Output.Stable.clean`](../Glimmer/Proof/Blocks.lean) |
| 任意有限输入，含错误与截断，UTF-8 挂起至多 3 字节，值内分隔符挂起至多 16 个标量 | [`Parser.lookahead_bound`](../Glimmer/Proof/Bounds.lean) |
| 正常模板任意多段、任意多调用，按渲染前的列表恢复。段间 EOM 后，未结束也立即可读 | [`Parser.template_roundtrip`、`Parser.template_eom`、`Parser.template_terminated`、`parse_template`](../Glimmer/Proof/Template.lean) |

### 关键中间论证

- [字节表与 UTF-8](../Glimmer/Proof/Input.lean) 证明区间遍历与逐项展开等价，具体 UTF-8 状态机模拟列表语义，并有 `Spec.decode_string` 证明任意 Lean 字符串编码后能原样还原。
- [最长候选后缀](../Glimmer/Proof/Delimiter.lean) 的 `cut_join`、`cut_longest` 和 `cut_append` 分别说明不丢字、所留后缀最长、已交付部分永远不必参与后续匹配。由此得到 [Reader 的历史压缩证明](../Glimmer/Proof/Reader.lean)。
- [被拒绝的 JSON 前缀](../Glimmer/Proof/JsonPrefix.lean) 在任意续写后仍被拒绝，首尾去空白也不能把它变成合法 JSON。`JsonText.Cursor.classify_trim` 证明对任意字符串，在线分类结果与对去掉外围空白的全串分类相同，因此闭合时不用重扫整个值。[`wholeOrCopy_eq`](../Glimmer/Schema.lean) 证明跳过无效复制的优化保持结果。[`forced_run` 和 `forced_text`](../Glimmer/Proof/Forced.lean) 证明早期确定为字符串的条件在任意续写后保持，并且最终结果就是原文的 JSON 转义。特别覆盖了整数字面量还可能发展为小数或指数的情况。[`Spec.writer_refines`](../Glimmer/Proof/Emit.lean) 证明字符串早交付与哈希集合实现正确。[`Field.committed_step`、`Field.committed_end` 和 `invocation_exact`](../Glimmer/Proof/Arguments.lean) 证明对任意字段分片，最终对象等于 [独立的完整字段列表解释](../Glimmer/Spec/Arguments.lean)。
- [引用与转义](../Glimmer/Proof/Quoted.lean) 覆盖任意 Unicode 字符、控制字符和引号。[`Spec.object_valid`](../Glimmer/Proof/Object.lean) 通过把完整 JSON 值嵌入对象的上下文证明对象有效性，保留数值词法。
- [解码器与识别器](../Glimmer/Proof/Decode.lean) 的 `Json.parse_iff` 证明两者对任意字符串接受性相同。`Json.parse_quote`、`JsonText.quote_injective` 和 `string_roundtrip` 分别说明任意原文的引号编码可逆，不同键不会因转义得到相同的名字，纯字符串参数不会被意外转换。[嵌套栈](../Glimmer/Proof/Nesting.lean) 的不变量保证已接受的最外层对象确实构造为对象。
- [属性转义](../Glimmer/Proof/Attributes.lean) 对任意预处理后的 Unicode 参数名证明一次解码往返。[原始值](../Glimmer/Proof/Value.lean)、[结构标签](../Glimmer/Proof/Tags.lean)、[完整 ATEM 块](../Glimmer/Proof/ToolTurn.lean) 和 [多条消息](../Glimmer/Proof/Frames.lean) 逐层组成模板定理。

### 适用范围

任意输入定理量化任意工具列表、任意有限自然数 ID 序列与分块，词表本身也作为参数。对畸形输入承诺的是 [规定的错误与保留策略](PROTOCOL.md)。不会推断模型的未表达意图。

模板定理额外要求合法且与保留路由不冲突的工具名，以及参数原文不含两个字面闭标签。以独立轮结束信号结尾的往返定理要求消息列表非空。`Parser.template_eom` 处理任意条 EOM 结尾的消息，包含空前缀、只有推理或只有进度的情形。此时可以继续生成，也可以用外部结束原因停止。参数名可含需转义的字符，参数可以重复。输入条件是展开后的字节与控制符串等于该列表的渲染结果，不要求某一种 BPE 切分。文本和值指模板已经净化的线路内容。期望的参数对象应用同样明确的类型消歧和重复键策略，无法还原协议本身丢失的类型信息。保留了停止 ID 的情形另允许任意尾随输入。扩展语法如一次块内多 invoke 仍受任意输入定理约束。

证明对象是纯 Lean 的 token 到事件、输出和状态的函数，另包含项目自带 JSON 解码器的上述性质。JSON 有效性相对于 [JsonText](../Glimmer/JsonText.lean) 定义的严格语法，包括代理对约束。没有证明与每一种第三方 JSON 库、模型实现或 Rust 分支等价。词表文件的来源、I/O、JSONL 信封与工具配置的反序列化、编译器及操作系统不在纯函数定理内。实际词表、模板和跨语言接口通过下述独立检查核对。完整业务 schema、调用权限和进程资源可用性也不属于定理。

## 端到端回归

```sh
scripts/verify.sh
```

该脚本执行常规模块重放、公理检查、Lean 与 Python 示例和以下两项 Python 标准库测试。`--fresh` 重放可单独运行。

- [protocol.py](../tests/protocol.py) 经原生 JSONL 进程核对 6 个短续写、4 个长编码续写、3 个段落边界样本、全字节拆分、短样本的所有二分位置与所有截断点、四种外部结束原因、提前停止、重叠标记、类型选择、15 组联合类型的精确提交时点、传输层 Unicode 转义和 2,000 组定种子的混合错误输入。用 Python JSON 解析结果与渲染前的调用对照。检查流式事件重放及不收集汇总的模式。
- [latency.py](../tests/latency.py) 把每个已发字符或结构事件对齐到其源字节所在的 token，计算额外等待的 token 数。方法和结果见 [性能记录](PERFORMANCE.md)。

[原生 Lean 测试](../Test.lean) 独立求值短续写的整串规范，比较批处理、逐 token 与多种分块，在每一个切点检查累计输出与调用状态。形式化证明不依赖样例或随机种子。

## 核对模型文件

提供的字节词表有 200001 个三字节小端绝对偏移，后接所有普通 token 的原始字节。第 i 项由相邻偏移给定，前 200000 个 ID 全部非空。加载时检查边界、单调性和本模型的最大条目长度 113。对来源一致性使用完整文件比较。

```sh
uv run python scripts/export_vocab.py --check /models/glimmer/tokenizer.json
```

当前文件共 2,012,649 字节，SHA-256 为 `288f97b069888f0904a45b3dbfdc7d32314896e9d8f20fd434589773256d6307`。去掉 `--check` 可以重新生成。特殊 ID 由 [Input.lean](../Glimmer/Input.lean) 单独映射。

三组会话由 [template_cases.py](../tests/template_cases.py) 编写，长样本直接读取项目中的 Lean 代码作为补丁和接口上下文。脚本分别用所给聊天模板渲染历史生成提示和补上 assistant 后的整段会话，核对 token 前缀后取差，最后确认保留特殊标记的解码等于原续写。样例是实际模板与 tokenizer 的输出，未采样模型权重。普通回归只读取已保存的样例。

可选的来源复核需要原始模型目录、Jinja2 和 Hugging Face tokenizers。下面用 uv 准备环境，也可用已有 Python 环境安装同一份依赖。

```sh
uv venv .venv --python python3
. .venv/bin/activate
uv pip install -r tests/requirements.txt
uv run python tests/template_cases.py --check
uv run python tests/template_cases.py --check --coding
uv run python tests/template_cases.py --check --boundaries
```

也可在装好依赖后运行 `scripts/verify.sh /models/glimmer` 一次核对全部项目。
