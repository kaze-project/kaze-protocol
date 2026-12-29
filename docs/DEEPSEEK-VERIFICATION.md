# DeepSeek V4.1 Flash 的协议、歧义与证明

[构建与调用](DEEPSEEK.md) · [性能数据](DEEPSEEK-PERFORMANCE.md) · [Lean 总入口](../DeepSeek.lean)

## 1. 规范的依据与边界

本项目解析一次生成的 assistant 续写。多轮历史、工具结果、图像和推理预算由提示模板处理。每次采样的起点由生成提示的末尾确定，历史推理是否被模板删除不影响解析器。下表中的模型文件路径相对于 DeepSeek V4.1 Flash 模型目录。

| 文件 | 核对内容 |
| --- | --- |
| `tokenizer.json`、`tokenizer_config.json`、`config.json` | 129,280 个 ID 的范围、ByteLevel 逆映射、添加词、EOS、特殊标记和 UTF-8 分片 |
| `encoding/encoding.py`、`encoding/README.md`、`chat_template.jinja` | 生成提示、任务、双换行、V4.1 带空格的 DSML、命名空间、两类值的序列化 |
| `encoding/tests/test_input_*.json` | 多轮和工具结果、中途 system 消息、快速任务和图像提示的实际渲染 |
| [`deepseek_v41.rs`](https://github.com/vllm-project/vllm/blob/4940aaca67f4cc162a1d11280f0561ca2e35aef0/rust/src/parser/src/tool/deepseek_dsml/deepseek_v41.rs)、同目录的 `deepseek_v41/tests.rs` 与共享实现 | 流式延迟、裸调用块、缺少 string 属性、首个重复键、V4 与 V4.1 的区别 |

**规范分两层。** [模板规范](../DeepSeek/Spec/Template.lean)从原始消息正向构造有意义的输出并给出应当发布的结果。[任意输入规范](../DeepSeek/Spec.lean)给每个有限 token 序列和每种观察方式一个确定解释，包括所有异常及中断情况。官方整段解码函数对缺失标签等情况可抛错，模板只生成完整消息，因此截断、某些兼容输入和诊断需要明确约定。下文区分这两类规则。

## 2. 官方模板生成的续写

正常提示尾为 `<｜Assistant｜><think>` 或 `<｜Assistant｜></think>`，这些 ID 已消费。思考模式续写包含推理和一个 `</think>`，聊天模式从正文开始。聊天模式也用于官方六种快速任务。正文允许为空。若有调用，正文后恰好附加两个 LF 和一个非空调用块，然后是 EOS。下例展示思考模式完整续写，首行已经是新生成部分。

```text
先核对入口。</think>开始检查。

<｜DSML｜ calls>
<｜DSML｜ invoke name="repo::read">
<｜DSML｜ parameter name="path" string="true">src/main.lean</｜DSML｜ parameter>
<｜DSML｜ parameter name="lines" string="false">[1, 40]</｜DSML｜ parameter>
</｜DSML｜ invoke>
<｜DSML｜ invoke name="status">

</｜DSML｜ invoke>
</｜DSML｜ calls><｜end▁of▁sentence｜>
```

用 `D` 表示单个专用 DSML ID，`LF` 为一个换行，双引号内为字符字面量。`+` 表示一个或多个，`?` 表示可选。这里的 `end` 也可由推理引擎在带外提供。

```text
thinking  ::= reasoning END_THINK content block? end
chat      ::= content block? end
block     ::= LF LF "<" D " calls>" LF invoke+ "</" D " calls>"
invoke    ::= "<" D ' invoke name="' name '">' LF fields "</" D " invoke>" LF
fields    ::= LF | parameter+
parameter ::= "<" D ' parameter name="' key '" string="' flag '">'
              raw "</" D " parameter>" LF
flag      ::= "true" | "false"
```

* `｜` 是全角竖线。V4.1 的三个标签名都有一个前导空格。旧版 `<｜DSML｜tool_calls>` 不触发调用。标签和数据可以在任意 BPE 片段内部交界，`>\n`、`</`、`。\n\n` 等都可能分别落在一个 token 中。
* 推理、正文和参数原文保留空白。调用块开始时优先取含两个 LF 的较长分隔符。正文原本结尾的额外 LF 保留。无参数调用仍有独立的开始、结束和参数对象 `{}`。
* 工具名允许一个 `::` 分隔的命名空间，`qualifiedName` 保留线上原文。`namespace` 和 `name` 分开给出。精确匹配 `files::lookup`、`search::lookup` 和 `lookup`，同名调用各占一个索引。
* `string="true"` 的原文是字符串内容，包括看起来像 JSON 的文字。按 JSON 字符串规则转义一次。不去外层引号，不解 XML 实体，也不解释反斜杠。`string="false"` 原样拼入一个 JSON 值，可为嵌套对象、数组、数字、布尔值、null 或带引号的字符串。保留空白、数字精度和转义拼写，边读边验证。
* 例如 `001` 在 true 下变成 `"001"`，在 false 下是错误数值。false 的 `"001"` 则能直接解码成字符串。显式标志优先于工具类型提示。Python 编码器会尝试解开字符串形式的 arguments，Jinja 模板有时会把它包入名为 `arguments` 的字段。解析器依据**实际生成的字段**还原对象，不再额外拆包。

### ID 和 UTF-8

[输入层](../DeepSeek/Input.lean)使用打包的解码表，每项由目录中连续的两个 24 位小端偏移确定。目录含最后一个结束偏移。普通部分是 ID 3 至 127999 的 ByteLevel 字节，另有官方标为非特殊的文字添加词。添加词中的三个控制按 ID 独立解释。

| ID | 含义 |
| --- | --- |
| 1 | `<｜end▁of▁sentence｜>`，触发 `.eos` |
| 128821 / 128822 | `<think>` / `</think>` |
| 128825 | `｜DSML｜`，必须配合周围字符才能构成结构 |
| 128799–128820、128823–128824、128826–128845、129264–129270 | 按添加词字面文本解码，包括角色、旧协议、任务和图像占位文字 |
| 0、2、其余保留或特殊占位符及超范围 ID | 在 assistant 续写中报 `invalidToken` |

普通 BPE 能拼出与控制 ID 同形的文字，仍然属于文字。这条策略同时适用于正文和参数。例如字符串里普通 ID 拼出的 `</｜DSML｜ parameter>` 会完整保留。若先把 ID 抹平为字符串，这一区别会丢失。

字节解码采用严格的 UTF-8 标量范围，无效前缀、孤立续字节、过长编码、代理码点或超过 U+10FFFF 均不产生替代字符。每个完整标量按字节顺序交给语法层，跨块保留至多 3 个待续字节。标量没结束时遇到另一个协议标记会报错。真正停止时单独报告未完整字节数。

## 3. 歧义、兼容和停止策略

`normalEnd` 只保证本解析器按下述规则正常停止。官方 Python 整段解码器更严格，例如要求固定换行，拒绝重复键、推理和正文中的特殊标记拼写。它处理的是整段文本，无法判断某种拼写究竟来自专用 ID 还是普通 BPE。这里按 ID 区分两者，同时接受下述兼容输入。

Rust 参考测试还演示了把 `string="false"` 下的非法 JSON 退回成字符串。为了让 JSON 片段一到就能追加，本解析器对显式 false 保留原文。若后来发现它不能单独解码，报告 `invalidJson` 并令该调用 `complete=false`。例如前缀 `12` 已按数字发布后再收到 `x`，不会把已发布的数字改写为 `"12x"`。

### 标记和未完成数据

* 推理区只由专用 `</think>` 结束。允许模型重复思考开始 ID 并忽略它。推理中即使出现 DSML 也只属私有数据，不产生工具调用。进入正文后再次出现任一专用思考标记会终止。值内这两个标记按其字面拼写保留。
* 兼容缺少前置双 LF 的裸 `<｜DSML｜ calls>`。即使只有一个 LF，裸标记也能开始块，此时该 LF 属于正文。普通的 `<`、半截标签、相似拼写或旧协议在失配后原样释放。若正文真的包含精确的新协议开始标记，按结构解释。
* 标签之间接受零个或多个空格、Tab、CR、LF。标签内使用上面给出的属性顺序和空格。属性按原文处理，在首个可结束的 `">` 处关闭。值名允许为空。调用名不可为空。属性内没有 XML 实体、反斜杠转义或可逆的通用引号转义。若一个输入有多个解释，取识别到的第一个结束位置。
* 进入参数后，仅精确的 `</` + 专用 DSML ID + ` parameter>` 结束原文。其他标签包括调用结束、代码中的 XML、嵌套调用示例在此位置均是数据。匹配结束分隔符时不依赖 JSON 是否已经闭合。没有补写括号、标签或缺省的调用。
* **不可逆的例子**。一个字符串字段 k 的值可以含有真实的结束标签、LF 和字段 j 的开始标签。其渲染与两个字段 k、j 完全一样。[no_total_inverse](../DeepSeek/Proof/Prefix.lean) 给出可检查的反例。因此即便结果无诊断，也只能断定它符合选定的线上解释。调用方无法从歧义数据推断生成者原意。
* 正文和参数持有与分隔符前缀相符的**最长后缀**。例如正文末尾的 `\n\n<` 在 live 观察时暂存。下一字确定失配即可原样发布。若在这里主动结束，这些普通字符归正文。若完整的专用 DSML 已进入候选开始标记，结束时仍未完成，则继续隐藏该候选并报 `incompleteMarker`。值内的半个候选结束标签在停止时一直暂存。发生解码错误时也不会强制冲刷尚未判定的后缀。
* 一轮最多一个外层块，允许任意多次调用。关闭外层块后只接受结束信号。第一条终止原因或不可恢复错误获胜，此后所有输入对公开结果无影响。取消或限长可恰好落在完整结构的边界，此时即使没有 `fault`，`normalEnd` 仍为假。

### 诊断

| `status.fault` | 何时发生 |
| --- | --- |
| `invalidToken` | 不接受的 ID 或普通词条没有有效字节范围。另给 `invalidToken` 数值。 |
| `invalidUtf8` | 字节流不合法，或标量中途插入控制。 |
| `unexpectedThinkingMarker` | 正文中再次出现思考控制。 |
| `invalidTag` | 结构位置出现不允许的数据或标签，例如空调用块、空调用名、错误类型标志。 |
| `trailingContent` | 完整调用块后还有字符或标记。 |
| `incompleteUtf8` | 结束时还有未完成的标量。此错误优先于其他截断诊断。 |
| `incompleteReasoning` | 结束时仍在推理区。 |
| `incompleteMarker` | 正文停在含专用 DSML 的调用块起始候选中。 |
| `incompleteTool` | 结束时仍在外层块或参数内，即使所有已开始的调用都恰好闭合。 |

错误在结束前发生时 `reason` 可以为空。此时 `terminal` 已为真。语法错误发生前已经完整的调用保持不变。单次调用的诊断放入 `issues`，它们不阻塞同一块中后续结构正确的调用。

| `issues[].type` | 处理 |
| --- | --- |
| `invalidName` / `unknownTool` | 保留原名。拒绝空命名空间或空末段、多重限定以及未注册的工具进入候选。 |
| `duplicate` | 同名参数第一次取值生效。重复项按语法读完，不再产生参数片段。 |
| `missingFlag` | 兼容没有 `string` 的字段。若提示只允许字符串则立即按字符串处理。否则一直提供 `raw`，结束字段时才确定 JSON 的拼写。 |
| `invalidJson` | 显式 false 的原文无法单独组成一个 JSON 值。保留已发出的片段，`complete=false`。即使把该原文嵌入对象后碰巧可解析也不通过。 |
| `unexpected` / `missing` / `typeMismatch` | 额外字段、未提供必填字段或最外层 JSON 类型与提示不符。保持值和标志。 |

缺少标志是非标准扩展。它沿用 [Glimmer 的类型提示](../Glimmer/Schema.lean)。若原文无法被识别成 JSON，就按字符串保留。若允许字符串且原文是带引号的 JSON 字符串或与其他提示类型不符，也把原文整体当字符串。其余识别出的 JSON 保留去除外部 ASCII 空白后的拼写。每个缺失标志都会留下诊断。

这些检查只覆盖浅层形状。支持部分本地 `$ref`、联合类型、属性和必填键，递归推断有 32 层上限。整数指不含小数点和指数的词法形式。列出 `properties` 又省略 `additionalProperties` 时，对未列出的键给出保守的 `unexpected` 诊断。不会穷尽嵌套约束、枚举取值、数值范围和自定义格式。注册工具的存在不代表获得执行权限。

## 4. 形式化规范与证明范围

在 Lean 中导入 `DeepSeek` 即可检查下面的定义。定理名称均在 `DeepSeek` 命名空间下。

**全输入规范。** [Spec.run](../DeepSeek/Spec.lean) 接收任意 `Vocab`、工具列表、起始模式、有限的自然数 ID 列表和可选结束信号。它没有调用实际解析器。

1. [Spec.piece、Spec.utf8](../DeepSeek/Spec/Input.lean) 把 ID 展开成字节和带身份的控制记号，按合法的数值范围解释 UTF-8。
2. [Spec.read](../DeepSeek/Spec/Reader.lean) 保存当前正文或字段的**整个输入**。每一步重新切出最长候选后缀，取前后两次已确定部分的差。标签终结符、文法产生式和停止策略见 [Grammar](../DeepSeek/Grammar.lean)。
3. [Spec.Document](../DeepSeek/Spec/Document.lean) 保存所有被识别出的原始参数、未完成的值、已闭合的调用序列和外层确认数。`Document.view` 从整份文档重新计算字段、JSON、预览和诊断。[Spec.emit](../DeepSeek/Spec/Emit.lean) 同时规定细粒度事件。文档的观察函数不依赖重放增量。
4. 生产实现只保留 UTF-8 游标、短候选后缀、当前标签、已见键的哈希集合和必要的值状态。对显式 JSON 用增量识别器。证明把这份状态与完整文档对应起来，再把实际公开的分块、合并、停止及消费函数接到同一个规范上。生产路径不运行全历史规范。

令 `p = Parser.new v ts m`，`xs` 是任意长短的数组块列表，`flat xs` 为其中所有 ID 按顺序拼接。`p.deliver xs e` 模拟客户端依次调用实际的 `feed`，并在 `e = some r` 时调用一次 `finish r`。`p.collected xs e` 再用 `Output.consume` 汇总这些包。证明对所有有限输入有效，不要求注册表完备、ID 合法、结构闭合、UTF-8 或 JSON 有效。

| 结论 | 可直接检查的定理 |
| --- | --- |
| 单个 token 的字节遍历符合词表语义，合法 Unicode 编码还原为对应字符 | [Vocab.feed_eq、decode_refines、Spec.decode_string](../DeepSeek/Proof/Input.lean) |
| 丢弃已经发布的正文或参数前缀，对任何后缀都不会改变后续解释 | [Spec.longest、Spec.cut_append、Reader.advance_eq](../DeepSeek/Proof/Reader.lean) |
| 哈希集合、值游标及字段增量符合从完整字段重算的结果 | [Writer 的对应关系](../DeepSeek/Proof/Writer.lean)、[Spec.view_trace](../DeepSeek/Proof/Document.lean) |
| 快速字符路径与一般规则相等，整 token 合并对满足拼接律的消费函数等价 | [Parser.fastPipeline_eq](../DeepSeek/Proof/Fast.lean)、[Parser.feedRuns_eq](../DeepSeek/Proof/Runs.lean)、[两种生产消费函数的拼接律](../DeepSeek/Proof/Sinks.lean) |
| 单次解析、实时观察及对任意累加器的流式折叠均符合规范 | [parse_correct、observe_correct、Parser.foldChunks_correct](../DeepSeek/Proof/Core.lean) |
| 真实包的规范化事件、状态和汇总与规范一致。相同 ID 与结束条件下，重分块结果相等，流式等于一次性 | [Parser.deliver_correct、collected_correct、chunk_invariant、stream_eq_parse](../DeepSeek/Proof/Streaming.lean) |
| 只拼接同一索引事件的 `arguments`，在每个观察点就能得到汇总中的参数 | [Parser.arguments_exact](../DeepSeek/Proof/Fragments.lean) |
| `flat xs` 是 `flat ys` 的前缀时，较早的 live 事件仍是较晚事件的前缀。推理、正文、每次调用名、参数和诊断稳定，已闭合记录完全冻结 | [Parser.events_irrevocable](../DeepSeek/Proof/Streaming.lean)、[Parser.output_irrevocable、Output.Stable.frozen](../DeepSeek/Proof/Stability.lean) |
| 结束必停，已终止后继续送任何后缀和结束条件都不能产生新事件或改变公开状态 | [Parser.finish_terminal、eos_terminal、stopped_deliver、after_terminal](../DeepSeek/Proof/Termination.lean) |
| 无错误的终止观察一定没有未闭合调用或未决定的数据。终止后重分块再扩展，公开结果和已通过的候选判定保持不变 | [Parser.finished、terminal_irrevocable、candidate_irrevocable](../DeepSeek/Proof/Stops.lean) |
| 文档可重建全部语法项，包括重复键和半个字段。推理区没有正文或调用，外层确认只覆盖非空的已闭合序列 | [Spec.transcript_exact、Parser.coherent](../DeepSeek/Proof/Shape.lean) |
| 所有调用名与输入语法项逐一同序，闭合数等于结束标签数，闭合记录和当前预览都有对应的连续语法项 | [Parser.names_exact、closes_exact、closed_source、preview_source](../DeepSeek/Proof/Provenance.lean) |
| 同一索引和键的预览原文只能增长，闭合后它一定是该键第一次取值的前缀 | [Parser.preview_irrevocable、preview_closed](../DeepSeek/Proof/Preview.lean) |
| `complete` 当且仅当该项来自已闭合序列且采用的值都有效。它的实际参数串可由 `Glimmer.Json.parse` 解成对象。显式字符串可还原，显式 JSON 原文不变 | [Parser.counts_exact、complete_iff、complete_decodes、Spec.Parameter.string_decodes、json_spelling](../DeepSeek/Proof/Complete.lean) |
| 工具表不改变分区、状态、调用顺序和完整名称。注册成功等价于名称合法且工具表里有完整名称完全相同的项 | [Parser.registered_iff、routing_independent](../DeepSeek/Proof/Registry.lean) |
| 起始为思考模式且未读到 ID 128822 时，实际传出的事件只能是推理文本。创建调用必须先读到两个专用 DSML ID，思考模式下两者都必须在 128822 之后 | [Spec.Control.witnesses、Parser.before_endThink、private_events、call_controls](../DeepSeek/Proof/Controls.lean) |
| 从聊天模式开始不会产生推理正文。思考模式在有效边界切换后，后续事件和最终可见结果与从聊天模式开始解析同一后缀一致 | [Parser.chat_no_reasoning、thinking_reset、private_prefix、split_turn](../DeepSeek/Proof/Controls.lean) |
| `clean` 和 `candidate` 分别满足 [独立的字段和注册条件](../DeepSeek/Spec/Checks.lean) 及停止、外层确认条件 | [Spec.checked_iff、Parser.clean_iff、candidate_iff、candidate_decodes](../DeepSeek/Proof/Checks.lean) |
| 按需查询的对象恰好由对应参数串解码得到，两个可选接口的返回条件分别等价于 `complete` 和 `candidate` | [Call.object_iff、Parser.object_available、Result.candidate?_iff、Parser.candidate_available](../DeepSeek/Proof/Access.lean) |
| 对象中的键、顺序和值恰好是各个采用字段独立解码的结果。按键查询只返回首次出现的值，缺少的键一定查不到 | [Embedded.State.read_value](../DeepSeek/Proof/Embedded.lean)、[Spec.Summary.object_exact、Parser.object_fields、lookup_exact](../DeepSeek/Proof/JsonObject.lean) |
| 对满足 `Message.Valid` 的模板输入，按原始调用索引取出的 JSON 对象逐项保留源消息的键和顺序，包括键内和首尾的空格。字符串取原文，其他值独立解码 | [Parser.template_object](../DeepSeek/Proof/JsonObject.lean) |
| 对于以后完整的调用，早期字符串预览一定是实际查询结果的前缀。显式 JSON 预览是某个完整原文的前缀，该原文独立解码后等于查询结果 | [Parser.preview_object](../DeepSeek/Proof/JsonObject.lean) |
| UTF-8 至多余 3 字节，正文、值分别至多余 10、13 个协议原子。实时正文和参数预览恰好发布除最长候选后缀外的全部标量 | [Parser.lookahead_bound](../DeepSeek/Proof/Bounds.lean)、[Parser.content_timely、preview_timely](../DeepSeek/Proof/Latency.lean) |

`chunk_invariant` 中汇总和状态是 Lean 中的完整相等。比较事件时 [Event.atoms](../DeepSeek/Proof/Batch.lean) 只把一段连续文本或值拆成单个 Unicode 标量，保留顺序、调用索引、编码方式、字段边界和诊断。块数改变可以改变传输包的数量。不可撤回定理从**尚未主动结束的前缀**出发，后面的观察允许任意结束信号。对相同前缀先 `finish` 再重开一条更长的流，得到的是两次独立观察，前一次可能已经冲刷末尾的换行。

**推理边界。** 设输入为 `A ++ [128822] ++ B`，A 中还没有出现过 128822。从思考模式读完 A 时，如果流仍然活跃且没有未完成的 UTF-8 字节，`split_turn` 证明整轮恰好等于从聊天模式单独解析 B 的结果，再把推理字段设为 A 的推理。三段可按任意方式分块，B 可以不合法或不完整。若 A 已经终止或有未完字节，解析器保持终态或报告解码错误。`private_events` 对没有专用结束 ID 的前缀无须任何合法性条件。

**参数对象。** `lookup_exact` 直接描述 `c.object?.bind (fun o => o.lookup key)`。例如模型为一个显式 false 字段生成了 `1, "y": 2`。虽然拼上大括号后看似能得到两个合法字段，这段原文无法单独解码，调用不会成为 `complete`，也取不到对象。对于实际完整的调用，证明对任意嵌套深度同时追踪独立值与包装后对象的解码栈，保证字段内部的字符不会增删外层字段。字符串的转义与键名的转义均包含在证明内。

**模板正向定理。** [Message.render 和 Published](../DeepSeek/Spec/Template.lean) 仅使用原消息、模板常量和期望 JSON 定义结论。[Parser.template_roundtrip、parse_template、Parser.template_eos、parse_template_eos](../DeepSeek/Proof/Template.lean) 从实际 token 展开得到模板字节和控制序列这一前提出发，证明两种模式下的原文、调用顺序与数量、每条完整 JSON、外层闭合及结束结果。EOS 版本还允许在其后追加任意噪声。[Parser.template_prefix](../DeepSeek/Proof/Prefix.lean) 只要求已展开的字节和控制序列是该渲染的前缀，允许最后一枚 ID 停在半个 Unicode 标量里。已发布的文字与每个参数必为目标值的前缀，闭合的调用参数已经精确相等。

正向定理使用一个充分的无歧义子集。推理和正文按普通 Unicode 字节渲染，控制 ID 显式构造。工具名非空，名称和键中不含 `>`，同一调用的键互异。值中不含真正的参数结束分隔符，false 值是有效 JSON。可含任意多次调用和任意多个参数，工具可以未注册。正向定理不承诺每次调用都符合工具约束。上述限制不适用于全输入正确性、任意分块、稳定性和诊断定理。

## 5. 复现验证

仓库包含测试数据与解码表。以下命令可离线运行。脚本从任意工作目录启动都会切到项目根目录。

```sh
scripts/verify_deepseek.sh
scripts/verify.sh
```

前者构建库、CLI 和原生测试，审计证明依赖，用 Lean 内核逐模块重放，运行两个语言的示例、分块测试及逐 token 延迟检查。后者运行原 Glimmer 套件。也可单独运行以下检查。

```sh
lake build DeepSeek deepseek deepseek_test
.lake/build/bin/deepseek_test --all-cuts
lake env lean scripts/AuditDeepSeek.lean
LEAN_NUM_THREADS=4 lake env leanchecker DeepSeek
LEAN_NUM_THREADS=4 lake env leanchecker --fresh DeepSeek
python3 tests/deepseek/protocol.py --full
python3 tests/deepseek/latency.py
```

[AuditDeepSeek.lean](../scripts/AuditDeepSeek.lean) 遍历从总入口导入的所有 DeepSeek 和共享的 Kaze 和 Glimmer 声明，包括私有辅助声明。它拒绝新公理和标准 `propext`、`Classical.choice`、`Quot.sound` 以外的证明依赖，并对关键定理执行 `#print axioms`。额外的 `--fresh` 命令在新环境中重放总入口及所有导入项。

### 对照官方 tokenizer 和两份模板

若本地已有提供的模型目录和可选 [Python 依赖](../tests/requirements.txt)，可运行以下命令。只读取 tokenizer 和协议文件，不访问或下载权重。

```sh
uv venv .venv
uv pip install --python .venv/bin/python -r tests/requirements.txt
PATH="$PWD/.venv/bin:$PATH" scripts/verify_deepseek.sh /models/target
```

也可以只运行下列两项对照检查。去掉 `--check` 才会重新写出仓库中的对应文件。

```sh
python3 scripts/export_deepseek.py --check /models/target/tokenizer.json
.venv/bin/python tests/deepseek/fixtures.py --check --model /models/target
```

* [导出工具](../scripts/export_deepseek.py) 重算所有词条和偏移，逐字节比对 1,224,537 字节的表。[词表说明与许可](../data/DEEPSEEK-NOTICE) 包含 tokenizer 的来源和摘要。
* [模板对照](../tests/deepseek/fixtures.py) 分别运行两份官方渲染器，对完整对话和每一轮提示独立编码，核对提示是 ID 前缀，截取该轮续写，并与原消息、官方整段解码函数和 Lean CLI 比对。当前共 96 段续写，含同名跨命名空间调用、六种任务、工具结果、多轮、图像历史与非对象 arguments。
* 对照程序还逐一检查 129,280 个 ID。126,578 个独立构成完整 UTF-8 的普通词条按组比对，1,095 个末尾缺字节的词条同时检查中断和补齐，375 个单独非法的片段检查拒绝。其余为 1,228 个排除项和 4 个控制。
* [原生测试](../DeepSeekChecks.lean) 使用 20 段固化的模板续写。默认短样本逐个检查 1,545 个 token 切点。验证脚本的 `--all-cuts` 还逐个检查代码、补丁及嵌套参数的长样本，共 12,664 个切点。[JSON Lines 测试](../tests/deepseek/protocol.py) 另用单字节 token 构造 208 个切点，并加入 300 个固定种子的变异样本。它检查跨块 UTF-8、形似控制符的文字、参数内标签、恶意或无效 JSON 片段、终态继续输入和传输错误等。

**可信边界。** Lean 证明从给定词表字节、工具值、模式、ID 和结束条件开始。模板与词表文件的来源、Python 导出和对照程序、CLI 的 JSON 封装、Lean 编译器及运行时、业务 Schema 和工具执行均不在定理内。文件检查、原生回归和独立模板对照分别覆盖其中可测试的部分。有限输入的数学结论不保证机器永不耗尽内存。
