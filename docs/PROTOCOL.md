# 线路协议与解析策略

## 1. 一轮生成的边界

Glimmer 的输出格式依据模型目录中的 `chat_template.jinja`，重点是 `esc`、`esc_attr`、`render_atem`、`render_valid_recipients` 和末尾的 assistant 分支。结束 ID 取自 `generation_config.json`，普通 ID 的原始字节取自 `tokenizer.json`。兼容行为参照 [`muse.rs`](https://github.com/vllm-project/vllm/blob/4940aaca67f4cc162a1d11280f0561ca2e35aef0/rust/src/parser/src/unified/muse.rs)。`tokenizer_config.json` 的 `response_template` 能提取部分完整字段，但没有描述可见进度消息、部分调用或分块时的处理。

`add_generation_prompt=true` 使提示以 `<|start|>assistant` 结束。历史中的 system、user、tool 角色和历史调用只参与构造提示。一次解析从当前生成的第一个 ID 开始，到第一个终止条件结束。下一轮使用新的工具表和解析状态，索引从零重新计数。

| ID | 记号 | 语义 |
| --- | --- | --- |
| 0 … 199999 | BPE | 查出一个或多个原始字节 |
| 200022 | `<|start|>` | 完整角色头开始 |
| 200023 | `<|message|>` | 消息头与正文之间的分隔符 |
| 200007 | `<|eom|>` | 当前段结束，同一轮可继续 |
| 200008 | `<|eot|>` | 本轮结束，记 `eot` |
| 200001 | `<|end_of_text|>` | 模型配置的另一个停止 ID，记 `eos` |
| 其他 | 包括 BOS、PAD、媒体和保留 ID | 当前文本生成接口中为 `invalidToken`，同时返回原 ID |

只按 ID 识别控制符。普通 BPE 字节拼成的 `<|eot|>` 等字符串只是文本。普通字节按严格 UTF-8 逐标量解码，允许任意跨 token、跨块的切分。拒绝过长编码、代理区和 U+10FFFF 以外的码点。不会产生替代字符，也不会把特殊 ID 当作缺失的续字节。文本、标签、原始值按 Unicode 标量匹配，区分大小写，无 Unicode 归一化。

## 2. 模板的正常形式

以下文法中的 START、MSG、EOM、EOT、EOS 表示上表里的单独 ID，拼写成字符串只为阅读方便。双引号内的其他内容是普通 UTF-8。`LF` 为单个换行。`name` 采用 Muse 路由字母表 `[A-Za-z0-9_.-]+`。

```text
turn         = segment (EOM START "assistant" segment)* end
segment      = " to=" name MSG body
end          = EOT | EOS | 服务显式结束 | EOM 服务显式结束
tool-body    = "<atem:function_calls>" LF invoke LF "</atem:function_calls>"
invoke       = "<atem:invoke name=\"" attr "\">" LF
               (parameter LF)* "</atem:invoke>"
parameter    = "<atem:parameter name=\"" attr "\">" raw "</atem:parameter>"
```

模板会先输出可选的 `self`。有工具调用且有可见正文时，将正文路由到 `commentary`，随后逐个工具发消息。同轮多次调用用 EOM 分隔。无工具的最终回答通常路由到 `user`。单独的 `self` 或 `commentary` 可能只生成 EOM，调用方还需在生成结束时显式 `finish`。解析器也允许其他段次序，例如工具后继续给用户回复。

| 路由 | 发布及汇总 |
| --- | --- |
| `self`、省略收件人的 MSG | `reasoning` 私有通道 |
| `commentary` | 同时追加到 `commentary` 和 `content` |
| `user` | 同时追加到 `answer` 和 `content` |
| `developer` | 丢弃该段正文 |
| 其他，包括 `tool` | 等待 ATEM 块。invoke 的 name 给出实际调用名 |
| 初始无标记纯文本回退 | `plain` 事件，同时追加到 `answer` 和 `content` |

合并时不补换行或空格。若需要区分原始段落边界，请保留输入 ID。事件流只承诺内容和结构事件的顺序，可以合并相邻同通道文本。

### 路由歧义

- 初始和 EOM 之后可用简写头，也可显式写 START 加 `assistant`。显式头要求角色字面量。接收去除两端 ASCII 空白后的 `to=NAME` 或空头。ASCII 空白指空格、TAB、CR 和 LF。
- 模型有时漏写 EOM。在正文中遇到 START 会开始新的显式头。遇到 MSG 时，紧邻它的 `to=NAME` 即使与前文没有空格也作为新路由。没有完整路由时，先将未决字符归回旧通道，再将新的无收件人正文作为私有推理。
- 在线只扣住仍可能成为 `to=NAME` 的最长后缀。例子中 `auto=user` 后紧跟 MSG 会保留 `au`，将 `to=user` 解释为头。在 `auto=user!` 中所有字符都交还原通道。名称不设长度上限，所以这项等待没有与输入无关的固定上限。结束、EOM 或 START 会将尚未与 MSG 组成头的候选交还旧通道。
- 普通正文中的 ATEM 字样不会开启调用。反过来，参数值中的普通 `to=...` 不会改变路由。
- 初始一直没有 MSG 时，等结束才允许普通纯文本回退。如果去掉首尾空白后是 `t`、`to` 或以 `to=` 开头，则按残缺头处理并抑制显示。显式头和段间的残缺头也不回退显示。若在生成无路由文本的模型上应用这条兼容策略，首字会等到结束。需要严格只显示已路由文本的应用可以过滤 `plain`。

## 3. ATEM 块和参数

块内至少一个 invoke。兼容一个块内连续写多个 invoke，按开始标签完成的先后顺序逐个编号。块外层闭合后到下个路由边界之间的普通文本丢弃。结构标签之间可有任意 ASCII 空白。命名开始标签恰有一个 `name`，标签名之后至少一个空白，等号两侧可有空白，可用双引号、单引号或不带引号的名称。裸名称只能含路由字母。invoke 名不可为空，带引号的参数键可为空。`>` 总是结束结构标签，属性中的 `>` 要写成实体。

模板转义属性名。解析时反解一次 `&quot;`、`&#39;`、`&apos;`、`&lt;`、`&gt;`、`&amp;`，从左向右一次扫描，避免重复反解。模板还会对调用方提供的 `<|`、`<image>`、`<video>` 插空格，对头内换行做替换。原始拼写可能已丢失，解析器保留线路上实际出现的文本。

ATEM 不要求合法 XML。值从参数开标签的 `>` 后立即开始，空白、引号、反斜线、实体和其他 ATEM 标签都是普通字符。只认下列两个闭标签，按最先完整出现的标记分割。

1. `</atem:parameter>` 正常结束参数。前面的换行属于值。
2. `</atem:invoke>` 兼容缺失最后一个参数闭标签的输出。同时结束该参数和调用。若前面紧邻 LF，去掉一个作为分隔换行。记录 `recovered`，调用不满足 `clean`。重复键已经有 `duplicate`，其被舍弃的值不另发字段事件。

协议没有给原始值中的这两个字面量提供无歧义转义。即使它们出现在代码、补丁或 JSON 字符串中，也会切断值。解析器不能从相同的 token 串恢复两种不同意图。可以约定另一个承载格式或让生成端在 JSON 字符串内转义相应字符。等待时仅保留上述标签和 `LF + </atem:invoke>` 的最长可能前缀，最多 16 个字符。若工具途中停止，这段未决后缀不会猜作原文，也不虚构闭标签。

### 名称与工具表

`Tools.parse` 接受一个数组。普通函数、OpenAI 的 `function` 包装和带 `tools` 数组的 `namespace` 可以混用。命名空间成员拼成 `namespace.member`。空工具名与重复的注册名使配置请求失败。直接构造 Lean 的 `Tools` 列表时，查找按第一个匹配项解释。

- `emitted` 是从属性读取并反解实体后的名字，`recipient` 为路由名。精确注册名优先。
- 将未注册的 `A.B` 按**第一个**点分开。只有非空的 `A` 已注册，并且 `B=A` 或工具表中没有 `A.` 开头的成员时，才归一为 `A`。这也兼容 `A.` 和模型把参数名写成后缀的情况。其余保持原样，绝不按尾部名字跨命名空间查找。
- `registered` 表示归一后的 `name` 在工具表内。`aligned` 表示路由为通用 `tool`，或者归一后的路由名等于 `name`。每个 invoke 独立判断。未知或不匹配的调用仍可读，附 `unknownTool` 或 `differentRecipient`。
- 别名折叠可能有业务歧义。严格服务可额外要求 `emitted=name` 并检查 `recipient`。注册表在开始一轮后固定。

### 类型与 JSON

同名参数以第一次为准，其余记录 `duplicate`，继续按结构扫描以找到下一字段。不同 invoke 之间使用独立的键集合。输出对象按首次出现顺序组装，空调用为 `{}`。顶层使用 `, ` 和 `: ` 分隔，不走浮点数转换，不重排嵌套对象或规整数值词法。

| 参数提示和原文 | 决策 |
| --- | --- |
| 仅允许字符串 | 始终保留原文，包括前后空白、拼成 JSON 的引号、`null` 和前导零。在线转义 |
| 字符串和其他类型均可能 | 仅当原文是一个合法的、被提示允许的非字符串 JSON 值时采用该值，否则按原文字符串处理 |
| 缺少提示、类型不明或未允许字符串 | 能读成完整 JSON 就采用，去掉外层 ASCII 空白。失败则将完整原文转义为字符串。若与已知提示不符，报告 `typeMismatch` |
| 在线 JSON 识别器已进入错误状态 | 对任何后续输入都只可能走原文字符串分支，立即发出 `commitString`，补齐已预览部分并继续在线转义 |
| 提示允许字符串，而且 JSON 的外层类型排除了其他可接受的解释 | 同样可以提前转成原文字符串。例如 `string|null` 遇到 `{` 时已经排除了 null。一段数字开头仍可能变成小数或指数，所以允许 `number` 时要保留这项可能性 |
| 仍有不能排除的 JSON 解释 | 立即发原文预览。最终类型和相应 JSON 片段等到闭标签再发，避免把 `3`、`30`、`30s` 混淆 |

流式模式下 `integer|string` 读到 `3` 时只预览，接着读到 `.` 时就能确定为原文字符串。对于 `number|string`，此时还可能生成 `3.5`。

例如原文 `1984` 在 `string|null` 下是字符串，在 `integer|string` 下是整数。原文 `null` 在 `string|null` 下是 JSON null。只声明 `integer` 的参数若生成了 `1.10`，保留这个数的拼写并标记类型不匹配。缺少 schema 时无法知道合法 JSON 拼写是否本意是字符串。

类型提示规则见 [Schema.lean](../Glimmer/Schema.lean)。支持 `properties`、`additionalProperties`、`required`、类型名和类型数组、`enum`、`const`、`nullable`、`anyOf` 或 `oneOf` 的类型并集、`allOf` 的已知类型交集，以及相对于参数根对象的本地 `$ref`。引用深度预算 32，循环或无法解析时按未知处理。根对象可经过引用或单分支 `allOf`。显式类型名优先于字面值推断。`number` 接受整数。整数按无小数点且无指数的词法识别。

这是类型提示和有限诊断。不会验证嵌套属性、枚举成员值、数值范围、正则约束、所有 JSON Schema 组合语义或嵌套 JSON 的重复键。若设置了 `properties` 但没有写 `additionalProperties`，对表外键保守给出 `unexpected`，与模板补出的封闭对象一致。显式允许额外属性或为它们提供 schema 时按该声明解释。缺少的必填键在 invoke 闭合时给出 `missing`。未配对的 JSON 代理转义按非法 JSON 处理。

## 4. 终止与事件

| `status.fault` | 终止条件 |
| --- | --- |
| `null` | 未发现结构错误，也可能仍在生成或在段间收到外部停止 |
| `invalidToken` | 不支持的 ID，或普通 ID 的词表区间无效 |
| `invalidUtf8` | 非法 UTF-8，或未完成标量被非结束控制打断 |
| `invalidHeader` | 已有控制边界可确定头不合法，包括头内意外的 EOM、START |
| `invalidTag` | 在等待结构标签时遇到非空白非 `<` 字符，或已读到 `>` 而标签不符合当前位置的规则 |
| `interruptedTool` | 工具结构内出现 START、MSG 或 EOM |
| `incompleteHeader` | 结束时留有不允许回退的头 |
| `incompleteTool` | 结束时仍在等待块、调用、参数标签，或正在读值 |
| `incompleteUtf8` | 结束时挂有 1 至 3 个字节，优先于其他截断原因。可结合 `zone`、`current` 判断其余状态 |

`terminal` 对以上错误或结束均为真。遇到结构错误时在检测点停止，后来的 EOS 不能替代原错误，`reason` 可为 null。结束造成的截断则保留 `reason`。`zone` 记录停止位置，`heldChars` 是当时尚未决断的语法缓存字符数或错误标签长度，`heldBytes` 是残留 UTF-8 字节数。两者不含已发布的预览和为判定 JSON 类型而保存的完整值。

每个请求只发该批的增量。事件及持久字段如下。

| JSONL 事件 | 核心字段与含义 |
| --- | --- |
| `text` | `channel`、`text` |
| `call` | `index` 和不可改的 `name`、`emitted`、`recipient`、`registered`、`aligned` |
| `parameter` | `key`、`streamString`、`unexpected`。开始新的原文预览 |
| `data` | `raw` 是本次增量，可能同时贡献 JSON 片段 |
| `commitString` | 转入在线字符串模式，`arguments` 含开引号及先前尚未计入 JSON 的原文转义 |
| `endParameter` | `key`、`valueType`、`mismatch`、`recovered`。结束预览 |
| `duplicate` | 标记本次被忽略的重复键 |
| `close` | `missing` 给出缺少的必填键。调用已闭合 |
| `blockClosed` | `count` 是已获外层确认的调用总数 |

除 `text`、`blockClosed` 外都有 `index` 和 `arguments`。仅将后者追加进 JSON。当前 `preview` 是一个随字段切换的视图。要保留所有原文，可把 `data.raw` 按调用和字段另存。不要尝试执行一个看似能解析的前缀。即使某个 invoke 已经闭合，外层 ATEM、后一个 invoke 或整轮仍可能失败。

### 与参考实现的兼容边界

按 Muse 的语义采用多 invoke、简写头、漏 EOM、最后一个参数漏闭合、首个重名键优先、名称归一和字符串保真。这里使用 token 控制边界，收紧了结构标签和残缺头回退，显式区分了 invoke、块、轮的完成状态，保留出错前的结果和诊断。数值及内层 JSON 的词法保真、属性实体解码、类型别名、早期字符串判定和原文预览也可能令增量或 JSON 的空白与 Rust 版本不同。以本文和可执行规范为准。
