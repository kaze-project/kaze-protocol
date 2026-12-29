# GLM-5.3 规范与证明

[使用与协议](GLM53.md) · [库入口](../Glm53.lean) · [公理审计](../scripts/AuditGlm53.lean) · [性能](GLM53-PERFORMANCE.md)

## 复验

项目根目录执行以下命令。验证脚本的常规路径只需固定的 Lean 工具链、标准 shell 与 Python 3 标准库，无需模型目录。

```sh
lake build
lake test
lake exe glm53_test
scripts/verify_glm53.sh
```

`lake test` 保留 Glimmer 的原生测试。GLM 脚本会构建库、CLI、测试程序及基准，运行原生规范对照，审计公理，重放 Lean 模块，跑 Lean 和 Python 示例，再检查原生 JSON Lines 接口。要核对官方文件，安装 [tests/requirements.txt](../tests/requirements.txt) 中的 Jinja2 与 tokenizers 后运行

```sh
uv run --with-requirements tests/requirements.txt scripts/verify_glm53.sh /models/target
```

也可以在已安装依赖的环境中直接运行 `scripts/verify_glm53.sh /models/target`。该选项只读本地模板、配置和 tokenizer，不读取模型权重。验证命令不会覆盖词表或样例。单独检查证明可用

```sh
lake build Glm53
lake env lean scripts/AuditGlm53.lean
LEAN_NUM_THREADS=4 lake env leanchecker Glm53
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Glm53
```

最后一条从空环境重放整个依赖闭包，耗时较长。审计遍历导入的 `Glm53` 和共享的 `Kaze`、`Glimmer` 模块中的所有声明，包括私有辅助声明。它拒绝新增公理，并检查传递依赖仅使用 Lean 的 `propext`、`Classical.choice` 和 `Quot.sound`。另以 `#print axioms` 列出主要定理。原项目的完整回归用 `scripts/verify.sh`。

## 规范如何定义结果

区分两件事。第一件是**任意有限输入按选定规则应得什么结果**，包括非法 ID、半个 UTF-8 字符、半个工具调用、重复键和终止后的垃圾。第二件是**原始结构化消息什么时候可以无损还原**。前者不要求输入有效，后者必须排除模板本身造成的碰撞。

1. [Spec/Input.lean](../Glm53/Spec/Input.lean) 把每个 ID 展开为普通字节列表或专用控制符。`Spec.unicode` 根据字节列表和 Unicode 标量数值范围产生字符、控制标签、边界或错误。保留字节与标签的区别。
2. [Spec/Protocol.lean](../Glm53/Spec/Protocol.lean) 给出各语法位置的产生式。[Spec/Document.lean](../Glm53/Spec/Document.lean) 保存两段原始文本、按顺序关闭的调用列表、当前调用与终止信息。保留原始键值对列表，含重复项。产生式还定义这个前缀上应公开的增量。
3. [Spec/Arguments.lean](../Glm53/Spec/Arguments.lean) 由各原始字段的完整拼写计算类型、提交前缀、预览和诊断。`Spec.meaning` 在[总规范](../Glm53/Spec.lean)中直接投影文档为结果，不通过运行解析器或重放事件计算期望输出。
4. [Spec/Source.lean](../Glm53/Spec/Source.lean) 用归纳关系单独描述文本、分隔空白、名字、字面量、带任意多组参数的调用和可能的截断位置。[Spec/Template.lean](../Glm53/Spec/Template.lean) 从结构化助手回合正向构造模板续写。
5. 实现只保存 [Machine](../Glm53/Machine.lean) 当前所需的上下文、已见键集合和 JSON 游标。[Parser](../Glm53/Parser.lean) 在普通词片可整体处理时跳过逐字符事件构造。[Output](../Glm53/Output.lean) 提供块内合并与可选累加器。规范不导入生产状态机。共同使用的定义包括 ID 映射、公开数据类型、语法位置、工具表和 JSON 类型规则。

## 任意有限输入的定理

下表中的 `xs`、`ys` 为任意有限的 ID 数组列表，可以有空块。`Parser.flatten` 去掉块边界。`e : Option End` 取 `none` 表示仍在生成，`some r` 表示追加外部结束。内部已经停止时后续输入被忽略。除非另有说明，定理在 `Glm53.Parser` 下，对任意词表、工具表和 ID 成立。

| 定理 | 验证内容 |
| --- | --- |
| [`Glm53.parse_correct`、`foldChunks_correct`](../Glm53/Proof/Core.lean) | 一次性 API 等于 `Spec.meaning`。直接折叠接口对任何满足相邻片段拼接律 `Compatible` 的消费者给出规范事件的折叠值，机器与原始历史的压缩表示一致。 |
| [`deliver_correct`、`collected_correct`](../Glm53/Proof/Streaming.lean) | 反复调用生产 `feed` 和可选 `finish` 的状态、规范化事件序列、累积结果均精确符合规范。 |
| [`chunk_invariant`、`stream_eq_parse`](../Glm53/Proof/Streaming.lean) | 展平后相同的输入和相同结束条件给出相同快照及状态，规范化事件完全相同。外部结束时流式与一次性 API 相同。 |
| [`wire_invariant`](../Glm53/Proof/Streaming.lean) | 即使采用不同 BPE 分词，只要展开后普通字节、专用标记和结束边界的序列相同，结果和规范化事件仍相同。 |
| [`text_delivery`](../Glm53/Proof/Text.lean) | 独立按通道拼接所有文本事件，得到该通道的准确全文。 |
| [`raw_delivery`](../Glm53/Proof/Raw.lean) | 从事件直接读取字段边界、重复键通知和每个非重复值的原文，逐字符对应原始文档，包括尚未确定类型或尚未结束的值。 |
| [`events_irrevocable`](../Glm53/Proof/Streaming.lean)、[`output_irrevocable`](../Glm53/Proof/Stability.lean) | 任意已读前缀扩展后，历史事件仍为前缀。两条文本、按索引的参数和问题列表只追加，名字、索引和注册状态不变。已完成调用整体冻结。|
| [`fragments_exact`](../Glm53/Proof/Fragments.lean)、[`lifecycle`](../Glm53/Proof/Lifecycle.lean) | 对任意索引直接拼接事件中的 `arguments` 等于快照的对应字符串。事件流中恰好每个已关闭调用有一个开始和一个关闭，最后至多再有一个已命名的开始。 |
| [`close_on_id`](../Glm53/Proof/Boundary.lean) | 对任意单个 ID，当且仅当此前未停止、没有半个字符、处于参数之间或读到非空名字、且该 ID 是 154844 时，当次 `feed` 发出一个具有正确索引的 `close`，完成数加一。其他情况没有关闭，计数不变。 |
| [`finish_status`、`finish_snapshot`、`retained_stop`](../Glm53/Proof/Boundary.lean) | 任意位置结束都不改变快照中的输出或已交付事件，状态按当前区域、剩余字节和结束原因更新。保留停止 ID 并接任意后缀，等价于剥掉该 ID 并给出相应的外部结束原因。 |
| [`snapshot_exact`、`counts_exact`、`preview_sound`](../Glm53/Proof/Calls.lean) | 每个槽对应原始历史的相同位置。`complete` 当且仅当索引小于 `closed`。预览确实是当前字段的原始键与已接收原文。 |
| [`complete_sound`、`complete_decodes`](../Glm53/Proof/Calls.lean) | 完整调用来自对应原始调用，参数精确等于[首个键值生成的对象文本](../Glm53/Proof/Object.lean)，经实际 JSON 解码器可得一个对象。 |
| [`decoded_fields`](../Glm53/Proof/Decoded.lean)、[`Glm53.JSON.assemble`](../Glm53/Proof/JSON/Composition.lean) | 即使存在局部诊断，实际 `Call.decoded?` 得到的对象也精确等于按原序保留各键首次出现，再分别解码每个所选值。字符串字段的值还原为未改写的原文。 |
| [`clean_iff`](../Glm53/Proof/Clean.lean) | `clean` 精确等价于已关闭、已注册、字段名唯一、通过所定义的外层类型与额外键检查、所有必填键出现。 |
| [`source_grammar`、`complete_span`](../Glm53/Proof/Source.lean)、[`control_ids`](../Glm53/Proof/Markers.lean) | 已使用部分符合归纳语法。每个完整调用都有连续的源区间。所有完整调用所需的控制标记 ID 按顺序构成原始 token 的子序列。 |
| [`arguments_prefix`](../Glm53/Proof/Prefix.lean)、[`Glm53.JsonPrefix.prefix_iff`](../Glm53/Proof/Viable.lean) | 每个已提交参数串均能扩展成合法 JSON 对象。严格 JSON 字段的可继续条件等价于存在接受后缀，包括 Unicode 转义的中间位置。存在后缀不代表实际调用已经完成。 |
| [`lookahead_bound`](../Glm53/Proof/Bounds.lean)、[`eos_terminal`、`finish_terminal`、`after_terminal`](../Glm53/Proof/Termination.lean) | 半个字符至多 3 个字节。正文和值区没有待匹配的标签拼写。三个停止 ID 及外部结束立即终止，后续馈送不改变已交付状态和内容。 |

事件规范化 `Event.atoms` 仅将文本与数据按 Unicode 标量拆分，保留通道、调用索引、交付模式及所有结构事件。`preview` 是当前字段的光标，结束时清空，原文事件仍在历史中。证明通过[字节解码](../Glm53/Proof/Input.lean)、[整词片优化](../Glm53/Proof/Fast.lean)、[块内合并](../Glm53/Proof/Batch.lean)、[状态精化](../Glm53/Proof/Refine.lean)和[文档投影](../Glm53/Proof/Projection.lean)连接到实际代码。没有输入长度、分块宽度或调用次数的测试上限假设。

## 模板往返与可信边界

[`template_roundtrip`、`template_implicit`、`template_terminated`、`Glm53.parse_template`](../Glm53/Proof/Template.lean) 验证规范模板续写、无正文且用调用隐式结束推理的兼容形式、保留终止标记后附任意后缀、以及一次性入口。正向渲染的证明见 [Payload](../Glm53/Proof/Payload.lean) 与 [Rendering](../Glm53/Proof/Rendering.lean)。

* 入口是模板已选定推理并裁剪历史可见文本之后的助手续写。假设展开 ID 所得字节和专用标记与该渲染一致。普通文本可以任意拆成 BPE，包含跨 token 的 UTF-8。
* `Template.Turn.Safe` 排除正文与推理中的通道标记和调用开始 ID，排除名字为空、含分隔符或 `<` 等情况，要求名由普通字符表示，键值内部不含自己的结束 ID，严格 JSON 字段可解析。其他标签可以出现在载荷中。
* [`Spec.value_exact` 与 `Parser.template_dictionary`](../Glm53/Proof/Values.lean) 进一步连接原始有类型的有序字典。键唯一，非字符串为允许、无外部填充的合法 JSON，字符串的原文不能同时表示允许的非字符串。当字符串和整数都允许且一般 `number` 被排除时，整数零不能写成 `-0`。于是完整参数和按事件拼接的参数都等于源字典的规定表示。[`Parser.template_decoded`](../Glm53/Proof/Decoded.lean) 进一步给出实际解码后的有序键值数组。冲突输入仍受任意输入定理覆盖，按[类型选择规则](GLM53.md#类型选择)得到确定结果。

Lean 验证的是纯解析库与以上数学定义的关系。模板文件确实如何渲染、官方 tokenizer 是否对应给定表、工具描述是否可信、OS 管道、编译器和 JSON Lines 封装不在定理的量化范围内。类型提示与本项目 JSON 文法也没有被证明等价于任意外部 JSON Schema 验证器。命令行只负责传输和序列化，接入时仍要做完整业务验证。

## 用 GLM-4.7 的一次调用检查参数语义

给 `read` 的参数声明加上 `"allOf": [{}]`，之前的解析器会把路径 `"12"` 变成数字 `12`，也会漏报缺少必填键 `path`。空对象接受所有值，和它取交集应该保留原有约束。之前规范和实现共用根 schema 解析，两边都会丢掉同层的 `properties` 和 `required`。

[独立定义](../Glm53/Spec/Glm47.lean)固定一个工具和一个键，只考虑键缺失、字符串和整数。`Candidate` 要求源参数满足约束，且正向渲染得到观察到的原文。`allOf_empty` 和 `candidates_congruent` 说明加上这条约束不改变候选集合。允许字符串和整数时，每个整数都有一个渲染结果相同的字符串，见 `ambiguous_integer`。

[parse_required_string](../Glm53/Proof/Glm47.lean) 把候选集合和 Kaze 的 `Parser.collected` 接起来。对一次规范调用、一个必填字符串键，任意分块下，有无根级 `allOf: [{}]` 都得到同一个调用。键存在时 `decoded?` 保留原文，包括空字符串。键缺失时得到 `missing`。这个定理没有假设解析器已经选对了字段类型。

输入从 `<tool_call>` 开始，到 `</tool_call>` 结束。工具名满足名称语法，名称、键和值的普通 token 必须展开为原始字节。[GLM-4.7 的官方模板和词表](https://huggingface.co/zai-org/GLM-4.7/tree/602d01efcdd332c5238ca4bcede555defbe83eb7)中，前 151,329 个普通 token 和仓库的 GLM-5.3 词表前缀逐项相同。证明中的 `reindex` 把后续控制 ID 加 3,491，再调用现有解析器。[回归样例](../Glm53Checks.lean)使用官方模板生成的 ID。词表比对是外部检查，`glm53` 命令行仍然接收 GLM-5.3 ID。

### 联合类型的歧义和选择

把这个键改成必填的 `string | integer`，原文 `12` 有两个来源，`"12"` 和 `12`。只有模板能原样写出的十进制整数才产生这种歧义。比如 `-0` 是合法的 JSON 数字，但整数零经模板渲染只会得到 `0`，所以原文 `-0` 的唯一来源是字符串。

| 定理 | 结论 |
| --- | --- |
| [`ambiguous_iff`、`preferred_unique_iff`](../Glm53/Spec/Glm47.lean) | 对所有原文，存在两个不同候选当且仅当原文等于某个整数的十进制表示。`Preferred` 在有整数候选时选它。字段存在时恰有一个首选结果，缺失时没有候选。|
| [`read_integer`、`ambiguity_correct`](../Glm53/Proof/Integer.lean) | 状态机逐字保留任意长度的整数。对 JSON 识别器判为整数的原文，排除外部空白和负零就精确得到有歧义的输入。运行时无需将数字转成机器整数。|
| [`parse_union`](../Glm53/Proof/Glm47.lean) | 在上述单次调用的输入条件下，`type` 数组和 `anyOf`、两种声明顺序、有无根级 `allOf: [{}]` 共八种写法给出同一个调用。对任意分块，`clean` 且 `decoded?` 得到某个源参数当且仅当它满足 `Preferred`。缺键仍报 `missing`。|

这些定理只讨论一个必填键和上述两种源类型。跨字段约束、其他类型的联合和一般 JSON Schema 组合在范围之外。`ambiguous` 是单独的判定函数，CLI 沿用原有事件格式。

## 独立测试

* [export_glm53.py](../scripts/export_glm53.py) 反转官方 ByteLevel 字节映射，核对所有普通词片、36 个附加 ID、两份配置中的停止 ID、字节覆盖以及整份词表。可单独运行 `python3 scripts/export_glm53.py --check /models/target`。
* [vocabulary.py](../tests/glm53/vocabulary.py) 让所有 154,820 个普通 ID 实际经过原生解码路径。153,725 个词片可单独解码，1,082 个需要前后补入同一字符的其他字节，13 个单字节不可能属于合法 UTF-8。对可用词片另作逐字节重新分词及流式字符串测试。有本地模型目录时再比对官方解码结果。
* [render.py](../tests/glm53/render.py) 直接执行官方 Jinja 模板，对历史的生成提示与附加助手后的完整消息分别编码。验证提示恰为 ID 前缀，并用官方 tokenizer 反解续写。期望值直接取自结构化消息。固定样例包括 15 个短回合、5 个编程回合、17 次调用，覆盖工具乱序返回、延迟加载、清除旧推理、同名调用、无工具、原始源码和补丁。它们是可复现的构造对话，不是采样得到的模型日志。
* [Glm53Checks.lean](../Glm53Checks.lean) 对短输入的每个截止点独立运行全历史规范和生产 API，另有 1,000 条混合流。[protocol.py](../tests/glm53/protocol.py) 从原生进程逐事件重新构造输出。完整模式检查全部短样例单切点、逐 token、空块、随机块、各结束原因、所有附加 token、伪标记、非法字节、代理项、错误封装和 800 组变异/生成输入。
* [generated.py](../tests/glm53/generated.py) 有本地模板时再生成 200 段含历史的对话，包含 400 个助手回合、600 次调用。检查原字典类型、长转义值和交错标签，比较批量、混合分块及只读事件的消费结果。
