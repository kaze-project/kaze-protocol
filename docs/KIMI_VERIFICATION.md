# 验证 Kimi 解析器

[调用说明](KIMI.md) · [协议](KIMI_PROTOCOL.md) · [性能复现](KIMI_PERFORMANCE.md)

## 可重复的检查

在项目根目录使用 `lean-toolchain` 指定的 Lean 4.37.1。仅构建和重放证明不需要检查点或 Python。

```sh
lake build Glimmer Kimi kimi
lake test
lake env lean scripts/Audit.lean
LEAN_NUM_THREADS=4 lake env leanchecker Kimi
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Kimi
```

`lake test` 保留 Glimmer 的测试并运行 Kimi 的合成字节词表测试。[Audit.lean](../scripts/Audit.lean) 遍历 Kaze、Glimmer 和 Kimi 的导入模块、公开和私有声明，拒绝新增公理和白名单之外的传递公理依赖。白名单仅含 Lean 自带的 `propext`、`Classical.choice`、`Quot.sound`。它还打印核心定理的依赖。`leanchecker` 用 Lean 内核重放库，`--fresh` 从空环境重放整个导入闭包，耗时较长。

以下命令还覆盖实际词表、原生与跨进程回归、示例及逐 token 交付。第一种只需 Python 标准库与词表。第二种额外使用本地官方模板，依赖列在 [requirements.txt](../tests/kimi/requirements.txt)。已安装这些依赖时可直接执行 `scripts/verify_kimi.sh /models/target`。命令均不运行模型推理。

```sh
KIMI_VOCAB=/models/target/tiktoken.model scripts/verify_kimi.sh
uv run --with-requirements tests/kimi/requirements.txt scripts/verify_kimi.sh /models/target
```

要重跑原有 Glimmer 的完整回归，执行 `scripts/verify.sh`。它无需 Kimi 词表。

## 证明的陈述

`import Kimi` 导入规范、实现及证明。以下名称均相对于 `Kimi`。可以用 Lean 的 `#check Kimi.Parser.deliver_correct` 等命令查看完整签名。

### 任意有限输入

[Spec.run](../Kimi/Spec.lean) 的输入是词表、工具名列表、起始模式、扁平的 ID 列表和 `Option End`。`none` 表示实时前缀，`some e` 表示在列表末尾追加一个外部结束条件。列表本身可以已包含结束标记、非法 ID、损坏的 UTF-8、破损的标签或参数。核心等式对所有这些情况都成立。

1. [Spec.Input](../Kimi/Spec/Input.lean) 将每个 rank 解释为字节序列或一个控制符，按标量规范解码。[Spec.Reader](../Kimi/Spec/Reader.lean) 在字符列表上确定通道、位置及结构项。与实现共享明确列出的 [XTML 终结符](../Kimi/Tag.lean) 和[通道转换表](../Kimi/Grammar.lean)。
2. [Spec.Arguments](../Kimi/Spec/Arguments.lean) 保留完整字段列表、原始块或尚未结束的参数草稿。[Spec.Emit](../Kimi/Spec/Emit.lean) 解释结构项，形成调用历史和事件。`Derivation.result` 直接投影通道、按出现顺序编号并从整值计算参数与判定。计算这个结果不需要调用公开解析器或折叠事件。
3. 运行时使用完整 UTF-8 条目的快速路径、增量字节解码、字符串头缓冲、键集合和增量 JSON 游标。证明先建立各层的状态对应，再证明按块执行、合并同类增量和收集结果保持语义。

| 文件 | 核心定理与保证 |
| --- | --- |
| [Input](../Kimi/Proof/Input.lean)、[Join](../Kimi/Proof/Join.lean) | `Entry.bytes_ofBytes` 保持所有字节。`Spec.decode_string` 给出完整 UTF-8 串的标量解码。`Decode.feed_eq` 和 `Parser.consume_joins` 证明缓存路径和逐字节路径在兼容消费器下相等 |
| [Reader](../Kimi/Proof/Reader.lean)、[Emit](../Kimi/Proof/Emit.lean)、[Snapshot](../Kimi/Proof/Snapshot.lean) | `Reader.refines`、`Spec.write_word` 证明字符与整值语义的实现。`Spec.result_from_events` 证明折叠输出等于独立投影结果 |
| [Core](../Kimi/Proof/Core.lean) | `parse_correct` 覆盖真正的一次性入口。`Parser.foldChunks_correct` 覆盖任意兼容消费器和初始累加值。`Parser.feed_append` 对所有消费器成立 |
| [Batch](../Kimi/Proof/Batch.lean)、[Streaming](../Kimi/Proof/Streaming.lean) | `Parser.deliver_correct` 证明实际 `feed` 和可选 `finish` 的状态、事件与汇总。`chunk_invariant`、`stream_eq_parse`、`retokenize` 覆盖任意分块、空块和保持字节/控制序列的普通 BPE 重分词 |
| [Deltas](../Kimi/Proof/Deltas.lean) | `Parser.deltas_exact`、`slot_deltas`、`arguments_prefix` 直接覆盖跨语言客户端的做法。按索引过滤实际事件，工具声明恰好一次，拼接的 `arguments` 等于对应槽位参数且满足前缀关系，已闭合时恰有一次与该槽位一致的结束判定 |
| [Stability](../Kimi/Proof/Stability.lean)、[Bounds](../Kimi/Proof/Bounds.lean) | `Parser.events_irrevocable`、`output_irrevocable` 和 `cutoffs_stable` 允许两个不同的截断点、分块与外部结束条件。文本和每个已交付的参数串均为前缀，既有槽位、工具名及首个问题不会改变，已闭合调用完全冻结，区块确认只增不减 |
| [Termination](../Kimi/Proof/Termination.lean) | `Parser.finish_no_events`、`end_output` 证明结束不补数据。`eos_terminal`、`after_terminal` 证明终止和后续输入的吸收性 |
| [Structure](../Kimi/Proof/Structure.lean) | `Spec.structure_exact` 用[独立的调用子语法](../Kimi/Spec/Structure.lean)重建所有完整调用和至多一个开放调用。`Parser.counts_exact` 对应开闭和区块确认计数，`complete_sound` 为完成项给出包含真实闭合项的调用见证 |
| [Block](../Kimi/Proof/Block.lean) | `Parser.blockClosed_iff` 证明某槽位收到区块确认当且仅当有一个工具区块闭合项出现在该调用闭合之后。`blockClosed_closed` 保证该槽位存在并已结构闭合 |
| [Complete](../Kimi/Proof/Complete.lean)、[Json](../Kimi/Proof/Json.lean)、[Decode](../Kimi/Proof/Decode.lean) | `Parser.slot_exact`、`complete_iff`、`candidate_iff` 将编号、注册、分字段键唯一性、各值声明类型和原始对象检查关联到规范。`complete_decodes` 证明每个完整参数串通过分类且 `Glimmer.Json.parse` 确实返回对象。`Spec.Field.string_exact` 保证字符串值往返 |

`Event.atoms` 只把文本和数据增量拆成 Unicode 标量，保留通道、索引、引用规则、所有结构事件与诊断。两种分块可以有不同的包数。定理比较规范化事件的逐项相等和 `Output`、`Status` 的直接相等，不抹去空参数、重复调用、错误或结束原因。自定义 `feedWith` 消费器若需跨分词等价，必须满足 `Compatible`，即分别消费相邻同类数据等于消费拼接后的数据。对固定 token 序列的分块等价没有这个前提。

### 从消息描述出发的独立检查

[Spec.Assistant.render](../Kimi/Spec/Template.lean) 独立地将归一化的消息编码为字节和控制符。它通过属性转义、通道、从 1 开始的调用编号、分字段或原始块以及消息尾构造输出。`Assistant.expected` 从原消息计算预期字段。两者都不执行接收端的扫描器。

- [Prompt](../Kimi/Proof/Prompt.lean) 的 `Mode.ofPrompt_iff` 给出提示词识别的充要条件。任意历史后必须以 OPEN、至多 8 个普通 rank 拼成的 `think` 或 `response`、SEP 结束。[Ambiguity](../Kimi/Proof/Ambiguity.lean) 证明裸文本前缀可同时属于两种合法续写。`Parser.undecided` 刻画 `auto` 在这种情况下的空输出和未判定长度。
- [Attribute](../Kimi/Proof/Attribute.lean)、[Render](../Kimi/Proof/Render.lean)、[Channels](../Kimi/Proof/Channels.lean) 和 [Publish](../Kimi/Proof/Publish.lean) 分别证明属性还原、工具块、通道以及调用历史与源消息的对应。
- [Spec.no_text_decoder](../Kimi/Proof/Ambiguity.lean) 给出两个合法参数块。一个只有字段 `a`，值里写着结束标签和字段 `b` 的开始标签。另一个有 `a`、`b` 两个字段。把控制 ID 转成普通文本后两者字节完全相同，任何只读文本的解析器都无法同时还原这两份 JSON。
- [Template](../Kimi/Proof/Template.lean) 的 `Parser.template_roundtrip`、`template_before_end` 和 `parse_template` 覆盖已知预填、未知预填、显式通道和可带名字的完整 assistant 消息。要求工具名非空，输入展开与指定渲染一致。允许任意工具集、任意多次调用、任意 Unicode 字符串、任意原始值和分块，包括需要标错的参数。完整 EOM 后可接任意尾部。
- [Prefix](../Kimi/Proof/Prefix.lean) 的 `Parser.template_prefix` 只要求当前输入展开为渲染前缀，未到达的后缀无需能被词表编码。`name_ready` 证明调用头 SEP 处已有名字和新槽位，`calls_ready` 证明每次闭合即可得到该调用的最终内容和判定，无需等待工具区块结束。
- [Latency](../Kimi/Proof/Latency.lean) 的 `Parser.text_now`、`field_now`、`raw_now` 给出具体 `feed` 的单次交付等式。给定相应的通道或开放值状态，只要本次解码得到非空的连续普通文本，就在本次返回该段。允许标量跨输入边界。[Bounds](../Kimi/Proof/Bounds.lean) 证明 `heldBytes ≤ 3`，且已知模式下 `unresolved = 0`。任意长的属性、未知起始通道、JSON 嵌套或键集合没有固定内存上界。

## 证明边界与对照数据

定理对传入的任意 `Vocab` 成立。实际文件是否来自目标检查点、文件加载 I/O、官方 Python 归一化、编译器与运行时、JSON Lines 传输和外部工具执行不在证明内。共享转换表是否符合目标协议由独立模板定理和外部对照补充检查。服务负责选择正确的提示模式、验证工具 schema 与授权。

| 检查 | 运行内容 |
| --- | --- |
| [KimiChecks](../KimiChecks.lean) | 合成单字节词表、五种渲染方式、UTF-8 和终止边界。用实际词表检查两套样本、不同块宽以及短样本每个截断点的执行规范 |
| [generate.py](../tests/kimi/generate.py) | 分别渲染历史加生成提示、历史加完整消息，验证共同前缀后取新增 ID。从原始消息独立计算预期字段。`--check` 逐字节复核 [turns.json](../tests/kimi/turns.json) 与 [coding.json](../tests/kimi/coding.json) |
| [official.py](../tests/kimi/official.py) | 用本地 `TikTokenTokenizer` 检查 34 个归一化和原始块案例，默认另生成 256 轮多轮上下文，包含随机属性、嵌套参数、转义和同名调用 |
| [protocol.py](../tests/kimi/protocol.py) | 独立比较全部 163,584 个 rank 的 1,105,983 个字节。检查端到端示例、边界与失败策略、短样本全部二分点和停止点、长样本控制位置与随机停止点、单字节重分词、2,000 次可复现变异 |
| [stress.py](../tests/kimi/stress.py) | 单块内多次同名调用、大量字段后的重名冲突、深层数组、超长数值、同一服务进程交替完成和放弃轮次 |
| [latency.py](../tests/kimi/latency.py) | 直接从预期消息、BPE 字节和各标签边界构建每个 token 应交付的事件，核对即时文本、参数原文和 JSON 增量，以及闭合时刻 |

模板样本使用人工编写的对话、仓库真实代码和补丁，未采样模型或使用权重。实际词表 SHA-256 为 `b6c497a7469b33ced9c38afb1ad6e47f03f5e5dc05f15930799210ec050c5103`。需要扩大抽查时可单独运行以下命令。

```sh
python3 tests/kimi/protocol.py --fuzz 12000
python3 tests/kimi/stress.py --count 2048 --depth 32768
uv run --with-requirements tests/kimi/requirements.txt python tests/kimi/official.py --model /models/target --count 1024 --seed 3218
```
