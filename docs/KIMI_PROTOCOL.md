# Kimi K3.1 Pro 的 XTML 输出协议

[调用和示例](KIMI.md) · [可执行规范](../Kimi/Spec.lean) · [模板渲染器](../Kimi/Spec/Template.lean) · [证明范围](KIMI_VERIFICATION.md)

## 解析边界

本库处理一次 assistant 文本生成及其工具调用。协议依据来自 Kimi K3.1 Pro 模型目录中的 `encoding_k3.py`、`tokenization_kimi.py`、`tiktoken.model`、`tokenizer_config.json` 和 `generation_config.json`。其中 `build_chat_segments` 决定续写边界，`_render_assistant_segments` 决定通道和调用的顺序，`normalize_tool_arguments` 决定参数表示。参考实现为 [`kimi_k3.rs`](https://github.com/vllm-project/vllm/blob/4940aaca67f4cc162a1d11280f0561ca2e35aef0/rust/src/parser/src/unified/kimi_k3.rs) 和同目录 `kimi_k3/grammar.rs`。模板未规定的恢复行为由本库单独定义。

多轮服务先用完整历史生成提示，再将**新生成**的 ID 交给解析器。历史可能包含更早的推理、多次调用、调整顺序后的工具结果和系统工具声明。这些都在本轮边界之前。下一次生成要用新的 `Parser`。重建历史时保留本轮的 `reasoning_content`、`content` 和有序的 `tool_calls`，由应用管理跨轮调用 ID。模型的消息序列、图片和媒体 token 不属于本文的文本续写语言。

### 词表和控制符

| 数值 ID | 文档记号 | 含义 |
| --- | --- | --- |
| 0 至 163583 | 普通字节 | 原始 BPE rank，查 `tiktoken.model`，一个条目可止于 UTF-8 标量内部 |
| 163587 | OPEN | `<\|open\|>` 开标签 |
| 163588 | CLOSE | `<\|close\|>` 闭标签 |
| 163589 | SEP | `<\|sep\|>` 标签头结束 |
| 163586 | EOM | `<\|end_of_msg\|>`，生成配置的终止 ID |
| 163585 | EOS | `[EOS]`，也接受为终止 ID |

其余 ID（包括 BOS、保留位和其他特殊符号）在活动消息里报 `invalidToken`。词表缺失的普通条目同样报错。三个 XTML 控制 ID 即便在配置里标作 `special:false`，也必须按专用 ID 处理。

标签名、属性和正文来自普通字节。**只有专用 ID 才能形成结构。** 例如参数里几个普通 BPE 拼出的 `<|close|>argument<|sep|>` 全部是参数值。提前做通用文本解码、跳过特殊 token，或对渲染后的整段字符串重新分词，都会丢失这种区别。渲染对照使用 `apply_chat_template(..., tokenize=True)`。

## 官方模板的正常形式

下面 `O(h)` 表示 OPEN、普通 UTF-8 字节串 `h`、SEP，`C(h)` 把 OPEN 换成 CLOSE。引号内只是头的实际拼写。换行和缩进只为排版，`TEXT` 可以为空。`?`、`*`、`+` 分别表示可选、零次或多次、一次或多次。

```text
assistant   = O(message role="assistant"[ name="…"])
              think? response tools? C(message) EOM
think       = O(think) TEXT C(think)
response    = O(response) TEXT C(response)
tools       = O(tools) call+ C(tools)
call        = O(call tool="…" index="…") (field* | raw) C(call)
field       = O(argument key="…" type="…") TEXT C(argument)
raw         = O(json type="object") TEXT C(json)
```

- `thinking=true` 是官方默认值。生成提示已经写入消息头和 `O(think)`。续写从推理正文开始，即使没有推理文字也会有 `C(think) O(response)`。空白推理照原样保留。
- `thinking=false` 时整个推理通道省略。提示末尾已有 `O(response)`。即使本轮只需调用工具，模板仍渲染空的回复通道。
- 模板的 `index` 是本轮从 1 开始的十进制序号。工具可以重复。调用头里没有传输历史中的任意 `tool_call_id`。
- 模板把属性中的 `&` 和 `"` 分别写成 `&amp;` 和 `&quot;`。只解码一次，因此 `&amp;quot;` 解码后仍为 `&quot;`。值正文不做实体替换。空键可以保留，空工具名无效。
- 模板中仅属性使用这种转义。`TEXT` 内的制表符、前后空格、换行、NUL、Unicode 组合符号、字面控制符拼写都属于数据。

### 参数归一化及反向解析

| 输入给官方模板的 arguments | 模板表示 | 对外的 `arguments` |
| --- | --- | --- |
| `None`、空字符串、空对象 | 无参数标签 | 收到 `C(call)` 时追加 `{}` |
| 字典 | 按顺序渲染每个键和值。字符串取原文，其他值用 `json.dumps(..., ensure_ascii=False)` | 形如 `{"k":value,"k2":value2}` 的紧凑外层对象 |
| 可解析成对象的字符串 | 顶层解析一次，字符串还原为文本，其他值保留原始 JSON 片段 | 重新引用键和字符串，保留其他值的拼写、次序和内部空白 |
| 非空但不是可解析对象的字符串 | 原样放入 `json type="object"`，包括纯空白、数组和损坏的 JSON | 整段原文。只有合法 JSON 对象才通过检查 |

官方对象字符串解析器可丢弃第一个完整对象之后的内容。键和字符串的 Unicode 转义拼写、顶层分隔空白、被丢弃的尾部和调用方给出的原 ID 无法从续写恢复。形式化模板从归一化后的字段序列或原始块开始，明确保留重复键等异常。模型也可以直接生成合法的原始对象块。

`string` 的值是**未加引号的原文**，即使内容是 `true`、`123`、`null` 或含双引号，也按字符串做 JSON 转义。`number` 接受整数和其他 JSON 数值。`boolean`、`null`、`array`、`object` 要求恰好一个相应类型的 JSON 值，可带 JSON 外部空白。正式类型名里没有 `integer`。数值不经过浮点或固定位宽转换。解析检查采用项目的严格 UTF-8 和 JSON 语法，包括转义代理对配对。

工具头、参数头和片段按读取顺序交付。分字段形式在第一个键到来时追加 `{`，以后用逗号。字符串引号分别在该参数的开闭标签处追加，右花括号在调用闭合时追加。原始块直接交付整段 JSON，不添加外层括号。非字符串的每一段都立即对外可见，合法性到值闭合才能最终确定。即使原始块已经能解码为对象，缺少调用闭标签时 `complete` 仍为 false。

## 歧义和兼容范围

[通道规则](../Kimi/Grammar.lean) 和[标签规则](../Kimi/Tag.lean) 给出确定的选择。调用方可依据提示词选择模式，不需要对完整续写做两遍解析。

- **初始文本。** 任取文本 `s`，推理续写 `s C(think) O(response) C(response)…` 和无推理续写 `s C(response)…` 在 `s` 结束前完全相同。`auto` 暂存 `s`。读到 `C(think)` 或 `O(response)` 才把它交给推理，读到 `C(response)` 才把它交给公开回复。提前结束报告 `ambiguous`，不发布待判定内容。若需事后恢复，请保留原 ID 和正确的提示上下文。
- **显式开头。** 初始可直接接收 `O(think)`、`O(response)`、`O(tools)`，也可先接收完整 assistant 消息头。`tagged` 下没有显式标签的起始文本直接公开，适用于确知输入为公开纯文本的场景。
- **省略部分标签。** 提示已开推理时可用 `O(response)` 直接切换到回复。模型显式打开的推理必须先 `C(think)`。推理闭合后允许直接进入 `O(tools)`。回复正文后也允许直接进入工具区块或 `C(message)`。回复或工具区块闭合后可以在没有 `C(message)` 的情况下结束，`messageClosed` 仍为 false。
- **属性。** 要求模板顺序、大小写、单空格分隔和双引号。未识别的实体保留字面形式。允许缺少 `index` 或其值异常，原值记为 null 或字符串。它只影响 `indexMatches`，绝不用于选取更新槽位。无名调用、未知类型、重排或多余属性均拒绝。
- **工具和参数。** 未注册工具保留自己的名字、槽位和全部增量，`registered=false`。重复分字段键或值类型错误只标记该调用的首个 `problem`，后续结构仍继续解析。原始块和嵌套对象只检查 JSON 语法与根类型，未检查其内部重名键。需要拒绝这类重名时，应用应使用保留键对的解码器再验证。
- **与参考 Rust 的差异。** 已选定 `thinking` 时，意外的 `C(response)` 不会把已经交付的私有推理重放到公开回复。错误的非字符串值保留收到的字节拼写并标错，不在结束时改成带引号字符串。对不完整控制序列、未知头和坏 UTF-8 采用停在首错的策略。这样所有已经发送的字符都无需修订。

## 停止、截断和错误

`status.zone` 是当前或停止时的语法位置。`tag` 为 `open`、`close` 或 null，表示还在读取哪个头。`heldChars` 为该头已收普通标量数，`heldBytes` 为待补齐的 UTF-8 字节数（至多 3），`unresolved` 为 `auto` 里尚未选定通道的标量数。这些计数不包含控制 ID。进入终态后保存的是停止时的诊断信息。

| fault | 触发条件与保留结果 |
| --- | --- |
| `invalidToken` | 未支持的 ID，数值见 `invalidToken` 字段 |
| `invalidUtf8` | 非法前缀、续字节、过长编码、代理码点、超出 Unicode 范围，或标量被非结束控制 ID 打断。保留此前完整字符 |
| `unexpectedControl` | 独立 SEP、头内又遇 OPEN 或 CLOSE 等 |
| `unexpectedText` | 应只有结构和间隔的位置遇到非空白普通字符。间隔仅允许空格、制表、回车和换行 |
| `invalidTag` | 头已读到 SEP，但拼写、属性或嵌套不匹配。包括空工具区块和混合两种参数形式 |
| `incompleteUtf8` | 结束时仍有残字节 |
| `incompleteTag` | 尚未读到标签的 SEP |
| `ambiguous` | 未知预填通道仍未判定 |
| `incompleteCall` | 停在调用或值内部，可从 `current` 找到未完成槽位 |
| `incompleteTools` | 停在开着的工具区块内、调用之间，保留已有闭合调用 |
| `incompleteChannel` | 起始或消息头后仍待通道、推理中、推理后仍待回复或工具、已知回复通道未闭合 |

结束时先检查残字节，再检查未读完的标签，最后检查通道位置。缺失标签从不由结束操作代填。语法或解码错误会立即停止，若此前没有结束原因，`reason` 为 null。完整 `C(message)` 后忽略越界尾部，只观察结束原因。`terminal=true` 不保证调用有效，`fault=null` 也不表示所有工具都已注册或所有参数都合格。请逐项检查[调用完成条件](KIMI.md#判定完成状态)。
