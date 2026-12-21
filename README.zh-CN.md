# Kaze Protocol

[English](README.md)

四套 Lean 4 流式解析器分别处理推理、正文和工具调用。每套都有独立的规范、证明和 JSON Lines 接口。在仓库根目录运行 `lake build` 和 `lake test` 即可构建并测试全部四套解析器，无需模型权重。

| 模型 | 命令行程序 | 协议与证明 | 验证脚本 |
|---|---|---|---|
| [Muse Glimmer 1.5](#muse-glimmer-15) | `glimmer` | [ATEM](docs/VERIFICATION.md) | `scripts/verify.sh` |
| [Kimi K3.1 Pro](docs/KIMI.md) | `kimi` | [XTML](docs/KIMI_VERIFICATION.md) | `scripts/verify_kimi.sh` |
| [DeepSeek V4.1 Flash](docs/DEEPSEEK.md) | `deepseek` | [DSML](docs/DEEPSEEK-VERIFICATION.md) | `scripts/verify_deepseek.sh` |
| [GLM-5.3](docs/GLM53.md) | `glm53` | [GLM](docs/GLM53-VERIFICATION.md) | `scripts/verify_glm53.sh` |

可执行文件在 `.lake/build/bin/`。Kimi 在 `lake test` 中使用合成词表，运行其 CLI 和验证脚本时请将 `KIMI_VOCAB` 指向官方的 `tiktoken.model` 文件。运行 `scripts/package.sh` 可打包四套程序和源码。

四套解析器共用 [Kaze.Stream](Kaze/Stream.lean)。[对应的证明](Kaze/Proof/Stream.lean)说明，逐项把输出交给下游处理，与先收集完整列表再按顺序处理，结果相同。

[SGLang 工具调用测试](tests/sgl/README.md)用模板渲染前的调用作为参考，检查 Python、Rust 和 Lean 的解析结果，以及不同分块方式对 SGLang 输出的影响。

## Muse Glimmer 1.5

输入为本轮的工具定义和 **assistant 新生成的 token ID**。解析器区分私有推理、发给用户的消息和多个 ATEM 工具调用。每次输入只返回新增事件。按调用索引拼接 `arguments` 就能得到逐步增长的 JSON 对象。调用名、已交付文本和已交付参数都无需修改。

| 要做的事 | 入口 |
| --- | --- |
| 嵌入 Lean 服务 | [Glimmer/Parser.lean](Glimmer/Parser.lean) 和 [完整示例](examples/Use.lean) |
| 从其他语言调用 | [JSON Lines 命令行](Main.lean)、[输入样例](examples/stream.jsonl) 和 [Python 消费示例](examples/consume.py) |
| 核对协议、歧义和失效策略 | [协议说明](docs/PROTOCOL.md) |
| 检查形式化规范和证明 | [验证说明](docs/VERIFICATION.md)、[任意输入规范](Glimmer/Spec.lean)、[模板规范](Glimmer/Spec/Template.lean) |
| 复现实测 | [延迟、吞吐和内存](docs/PERFORMANCE.md) |

### 直接运行预编译版

Linux x86-64 预编译包除源码外还带有 `bin/glimmer`，适用于使用 glibc 的系统。解压后进入包的根目录即可试跑，不需要 Lean。源代码包从下一节开始。

```sh
./bin/glimmer < examples/stream.jsonl
./bin/glimmer < examples/cutoff.jsonl
```

### 构建与试跑

在项目根目录使用 `lean-toolchain` 指定的 Lean 4.37.1 和 Lake。没有外部 Lean 包。仓库包含解码所需的 [字节词表](data/glimmer.bpe)，构建、运行和基本测试都不需要模型权重、Python 或 Rust。

```sh
lake build
lake test
lake env lean --run examples/Use.lean

.lake/build/bin/glimmer < examples/batch.jsonl
.lake/build/bin/glimmer < examples/stream.jsonl
.lake/build/bin/glimmer < examples/cutoff.jsonl
```

只构建原生服务可用 `lake build glimmer`。部署时可以一起复制 `glimmer` 和 `data/`，也可以用 `--vocab FILE` 指定表。查找顺序为命令行参数、环境变量 `GLIMMER_VOCAB`、工作目录的 `data/glimmer.bpe`、可执行文件目录及其父目录与项目根目录的同名文件。

#### 从 Python 看增量

[consume.py](examples/consume.py) 只用标准库，支持源码构建和预编译包。它只向屏幕显示可见文本和参数原文，按索引独立拼接 JSON，区分已闭合和被截断的调用，全程不执行工具。实际对接时将 `turn` 的 `chunks` 换成推理服务生成的新 ID 数组迭代器。

```sh
uv run python examples/consume.py
uv run python examples/consume.py --cut
```

### 最小请求

```sh
printf '%s\n' '{"tokens":[328,76976,200023,19873,200008]}' | .lake/build/bin/glimmer
```

使用预编译包时把命令末尾的程序路径改为 `./bin/glimmer`。这段续写为 ` to=user<|message|>Hello<|eot|>`。结果的 `output.content` 和 `output.answer` 都是 `Hello`，`output.calls` 为空，`status.reason` 为 `eot`。

输入只含新生成部分。模板的生成提示已含 `<|start|>assistant`。若引擎返回了完整的第一个 assistant 头也可接收。**保留特殊 token ID**，不要先转为跳过特殊标记的文本。每轮新建解析器，历史、工具返回结果与下一轮提示不送入同一个解析器。

### 流式调用

每行一个 UTF-8 JSON 请求，每行一个响应，写完即刷新。下面四行可直接传给同一个进程。

```jsonl
{"op":"start","tools":[],"collect":true}
{"op":"feed","tokens":[328,76976,200023,19873]}
{"op":"feed","tokens":[200008]}
{"op":"finish","end":"eof"}
```

第一条 `feed` 已返回 `{"type":"text","channel":"user","text":"Hello"}`。最后一条取回汇总。对同一 token 串，允许空块、任意切块和在任意位置结束。

| op | 请求字段 | 行为 |
| --- | --- | --- |
| `parse` 或省略 | `tokens`、可选 `tools` 和 `end` | 一次性解析，返回 `output`、`status`，保留原流式会话 |
| `start` | 可选 `tools` 和 `collect` | 新建或替换本进程唯一的流式会话。默认汇总。只要增量时设置 `collect:false` |
| `feed` | `tokens` | 追加这一批新 ID，返回 `events`、`status` |
| `finish` | 可选 `end` | 还要消费这一行的 `events`。返回最终 `status`，汇总模式还返回 `output` |

`end` 可用 `eof`（默认）、`length`、`cancelled`、`stop`、`eot` 或 `eos`。最后两种可用于引擎剥离了对应结束 token 的场景。流中首个终止条件优先。已经终止的会话继续 `feed` 或 `finish` 也不会改变观察结果。临时没有新 token 时用空数组，等生成真正停止后再 `finish`。

`tools` 支持 `{"name":"shell","parameters":{...}}`、`{"type":"function","function":{...}}` 和模板的 `namespace` 对象组成的数组。未提供时按空表解释。输入格式错误会返回 `{"error":"..."}`，保留当前会话。请求对象中同名 JSON 字段取最后一项，建议避免重复。生成序列中的异常经 `status.fault` 或每个调用的 `issues` 报告。

#### 消费事件

- 只向用户展示 `text` 中的 `commentary`、`user`、`plain`。单独保管 `reasoning`。汇总的 `content` 按原顺序拼接全部可见文本，`commentary` 和 `answer` 分别提供进度与最终回答视图。
- 收到 `call` 时创建从零开始的 `index` 对应的记录。后续对所有带索引的事件，将 `event.arguments` 追加到该记录的 JSON 文本。不能按名称合并，两次调用可能同名。
- `parameter` 给出键，`data.raw` 给出未转义值的增量。它可用于预览，即使对应的 JSON 类型暂时无法确定。不要把 `raw` 再追加到 `arguments`。`commitString` 表示原本不确定的值已确定为字符串，之前只预览过的部分会补进 JSON。
- `close` 确认单个 invoke。`blockClosed` 的 `count` 确认索引小于它的调用都已有外层块闭标签。增量边界可随切块变化，按字符展开的事件顺序保持一致。

#### 判断一次调用的状态

| 信号 | 可以确定的事实 |
| --- | --- |
| `status.current = i` | 索引 i 的调用已经开始，尚未闭合。预览及 JSON 前缀都不能执行 |
| `calls[i].complete` 或 `i < status.closed` | 已有 invoke 闭标签，参数是完整 JSON 对象。该调用的名字、参数和诊断已固定 |
| `calls[i].blockClosed` 或 `i < output.sealedCount` | 已收到这个调用所属的 ATEM 块闭标签 |
| `calls[i].clean` | 上述两项成立，工具已登记且收件人匹配，无解析诊断。可以进入业务校验 |
| `status.terminal` | 不再产生新事件。检查 `reason`、`fault` 和各调用状态来判断结束情况 |

**执行前**请校验完整的工具 schema、授权范围和应用自身的停止策略。解析器不执行工具。`clean` 只覆盖解析层面的检查。若应用要求整轮成功，另检查 `status.fault` 和结束原因。工具名可能经过兼容映射，原始值保存在 `emitted` 与 `recipient` 中。

[截断示例](examples/cutoff.jsonl) 在第二次调用刚开始时停止。索引 0 的 `shell` 参数为 `{"command": "python -m pytest -q", "timeout": 60}`，已经完整且块已闭合。索引 1 的 `probe` 尚未闭合，参数仍为空前缀。此时 `closed=1`、`current=1`、`reason="length"`、`fault="incompleteTool"`。完整输入中 `probe` 会以 `{}` 结束。

在 Lean 中可用 `Json.parse c.arguments` 取得参数对象。[`Parser.complete_decodes` 与 `Parser.clean_iff`](Glimmer/Proof/Clean.lean) 分别证明了完整调用必定解码成对象，以及 `clean` 的精确判断条件。

### Lean 接口

生产程序只需 `import Glimmer.Parser`。一次加载 `Vocab.load`，多个请求可以共享这个不可变值。下面的片段可直接作为 Lean 程序使用。

```lean
import Glimmer.Parser
open Glimmer

def main : IO Unit := do
  let v ← Vocab.load
  let ts ← IO.ofExcept (Tools.parse "[]")
  let (p, a) := (Parser.new v ts).feed #[328, 76976, 200023, 19873]
  let (q, b) := p.finish .stop
  let o := (Output.consume {} a).consume b
  IO.println o.content
  IO.println (repr q.status)
  let one := parse v ts #[328, 76976, 200023, 19873] .stop
  unless one == Result.mk o q.status do throw (IO.userError "mismatch")
```

`Parser.feed` 与 `finish` 返回新状态和 `Array Event`。每次用新状态继续。`Output.consume` 是可选汇总器。在低内存服务中可直接消费增量。需要自定义纯累积函数时用 `feedWith` 和 `finishWith`，它们按更细的事件粒度调用 `A → Event → A`，省去事件数组。避免在热路径保留每个旧快照，以便 Lean 对独占字符串和数组就地更新。

### 核验

```sh
lake build
lake test
lake env lean scripts/Audit.lean
lake env leanchecker Glimmer
uv run python tests/protocol.py --full
uv run python tests/latency.py
```

最后两项只用 Python 标准库。也可直接运行 `scripts/verify.sh` 核验构建、证明、示例和回归。[验证说明](docs/VERIFICATION.md) 列出了主要定理、信任边界和从所给 tokenizer、聊天模板重新核对测试样本的方法。词表的来源与许可见 [NOTICE](data/NOTICE) 和 [LICENSE](data/LICENSE)。

### 重新打包

在 Linux 上安装 GNU tar 后，运行 `scripts/package.sh` 可在 `dist/` 生成独立的源码包和对应架构的原生包，内含离线词表和测试数据。运行 `(cd dist && sha256sum -c SHA256SUMS)` 可核对归档完整性。原生包的 `licenses/lean/` 包含 Lean 发行版附带的许可文本。
