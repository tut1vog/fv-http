# QA-II-A：请求读取规则的局部替换

**状态：评审通过，QA20 裁决为限定 A（2026-12-29）。** 正式裁决见[第十节](#ruling)。没有修改 HF、HF-X、IV、SD 的任何定义。评审提出的 QA-F09–QA-F12 已写入本文与后续报告。QA-II-B 见 [`qa-ii-b.md`](qa-ii-b.md)。

证明在 `theories/QARead.v`、`theories/QAKeep.v`、`theories/QADiffer.v`，不含公理和未完成的证明。非标准规则都是数的函数，不对应任何软件；反例是模型中的见证。

## 结论

记 $H[\rho]$ 为以 $\rho$ 作为请求读取规则的 HTTP/1.1 连接执行（`QARead.Run`）， $\rho_{std}$ 为 HF 的规则（`QARead.std`）， $\top$ 为什么都允许的规则（`QARead.any`）。

| 要求 | 结论 | 定理 | 等级 |
| --- | --- | --- | --- |
| A1 保守性 | **成立，双向** | `QARead.run_std`：同样的事件、同样的状态，不多也不少 | E4 |
| A2 差分表达能力 | **成立** | `QADiffer.off_shown`、`QADiffer.cut_shown`：长度取错就有边界读错的执行，而 HF-X 没有这条执行 | E3 |
| A3 未修改语义保持 | **成立（所列性质）** | `QAKeep` 的定理对当前可替换的请求读取规则全体成立，没有假定请求边界正确 | E4 |
| A4 区分两类不变量 | **给出精确标准并逐条归类** | `QARead.every_rule` 与[第六节](#kinds) | E3 |

**QA16、QA17、QA18 同时成立，用的是同一个定义、同一套状态与事件。** 范围是单条 HTTP/1.1 连接；上游连接的偏差由 QA-II-B 接入代理的执行。

## 一、替换目标（QA11）

$\rho$ 是三个关系（`QARead.rule`）。它们看到的输入相同（`QARead.given`）。

| 项 | 内容 |
| --- | --- |
| 输入 | 输入是否结束；已经登记的条目；读取模式；已到达而未读过的八位组 |
| `r_take` | 可以登记哪个条目；之后的读取模式；连接是否应结束；剩余哪些八位组 |
| `r_head` | 可以认为读到了哪个请求的头部 |
| `r_pass` | 不登记条目时可以跳过什么；之后的读取模式 |

**规则不能改变的事实**，由沿用不改的 `HFXRun.xapply` 与 `HFXRun.xfacts` 保证：

- 条目的序号是下一个序号；
- 条目取自已经到达的八位组，从当前读取位置开始，不能跳过也不能回头；
- 其余状态都不变，写端没有打开时不能读；
- 只有“读头部”这一事件能进入等待正文的状态（`QARead.Reads`）。

最后一条是结构条件。没有它，提前响应可以给一个从未读过头部的请求。HF 的规则满足它，所以加上它不影响 A1。

规则**没有**任何与安全有关的准入条件：不要求读对边界、不要求读到的请求由客户端发出、也不要求取走的区间非空。

## 二、依赖（QA12）

请求读取在 HF-X 中只出现在三处事件前提里，都在 `HFXRun.SOccurs`：`XsTake`（`HFSeq.Reads1` 与 `HFServerConn.Ends`）、`XsHead`（`HeadOf`）、`XsPass`（`PassedBy` 或停止读取）。`XsDrop` 与其余 17 种事件不引用读取规则。

对 HF-X 与 QA-I 的 12 个文件，按编译产生的引用关系统计以 `XRun` 陈述的 96 个定理：

| 类别 | 数量 | 例子 |
| --- | --- | --- |
| 证明的引用链不经过读取规则的事实 | 43 | `HFXInst.begun_sent`、`HFXInst.takes_log`、`HFXOctets.ins_outs` |
| 证明的引用链经过它们 | 53 | `HFXOctets.out_origin`、`HFXInst.gens_one`、`QAFrame.takes_whole` |

统计不计 `HFXRun.sevent_step`：它是“HF-X 的步骤是 HF 的步骤”，几乎所有定理都经过它，但它不使用读取的内容。若也计入，经过的有 70 个。

**引用依赖不等于语义依赖。** `out_origin` 与 `gens_one` 在 53 个之中，因为现有证明借用了“提前响应的方法与条目一致”。第五节证明它们的结论不需要读取规则。所以统计给出的是证明的写法，归类要看第六节。

## 三、参数化的连接执行（QA13、QA14）

`QARead.Step` 只替换上面三处前提，其余事件直接使用 `HFXRun.SOccurs` 与 `HFXRun.KOccurs` 本身，没有抄写（`QARead.other_same`）。状态、事件、事件的效果都是 HF-X 的原定义。`QARead.v` 全文 148 行。

| 定理 | 内容 |
| --- | --- |
| `QARead.run_more` | 规则允许得多，执行就多 |
| `QARead.run_any` | 任何规则的执行都是 $H[\top]$ 的执行 |
| `QARead.every_rule` | 对 $\top$ 成立，等价于对每个规则成立 |
| `QARead.stricter` | 只在 HF 允许的范围内作选择的规则，执行都是 HF-X 的执行 |

## 四、保守性（QA15、QA16）

$$H[\rho_{std}]\vdash(t,b)\iff\mathrm{XRun}\vdash(t,b)$$

`QARead.run_embeds` 是嵌入，`QARead.run_returns` 是反向，两者合为 `QARead.run_std`。因为两边是同一类型的事件与状态，这是相等，不需要擦除或对应关系。与 HF 的无事件执行也一致（`QARead.run_hf`）。

这个证明很短，应如实看待：原因是新执行只抽出了三处前提。它说明抽取没有改变含义，不说明 HF 的规则忠实于 RFC。

## 五、边界偏差（QA17）

两族规则，分别从内部与外部检验。

**`QADiffer.off d f`：HF 的读取，但长度取错。** HF 读到长度为 $n$ 的请求时，服务端只前进 $f(n)$ 个八位组。

- $f(n)=n$ 时，执行恰好是 HF-X 的执行（`QADiffer.off_std`）。
- 长度取错时有边界读错的执行（`QADiffer.off_shown`），取短、取长都包括。**适用前提（QA-F09）**，设第一个请求长 $n$ ：
  - 客户端实际发出了 $a>0$ 个请求，每个都是合格的真实请求（`HFXPairEx.Fine`），也没有要求关闭连接；
  - 第一个请求之后连接可以继续（`ReqPersists`），客户端配置允许持久连接；
  - $f(n)\ne n$ ；
  - 有足够的输入可取： $f(n)$ 不超过这 $a$ 个请求的总长。取长时必须有后续请求。

所以标准与偏差在同一族里，只差一个函数。

**`QADiffer.cuts`：SD-TR 的 `TRCut`。** 那是 [#919](https://github.com/tut1vog/fv-http/pull/919) 为检验核心定义写的抽象系统，源站把第 $j$ 个请求取成任意的 `cut j` 个八位组。它有自己的执行与历史，先于本轮工作。

| 定理 | 内容 |
| --- | --- |
| `QADiffer.cuts_run` | `TRCut` 的执行都是 $H[\rho]$ 的执行，连接事件相同，另加“生成响应”的事件（`TRCut` 没有这种事件） |
| `QADiffer.framed_cut` | 边界没有读错，当且仅当取走的每个长度都正确 |
| `QADiffer.framed_core` | 边界没有读错，当且仅当 SD-TR 的 `Core` 成立 |
| `QADiffer.cut_shown` | 任何一个错误长度都有执行走到；它的事件不是任何 HF-X 执行的事件 |
| `QADiffer.more_taken` | 客户端只发出一个请求，服务端登记两个并回答第二个 |

**对 `Core2` 的等价（QA-F10）** 是 `QADiffer.framed_core2`：`Core2 (told h)` 当且仅当边界没有读错。它需要三个条件：

- `Realizes e h`： $h$ 是 `TRCut` 的系统走到 $e$ 时的历史；
- `Here e t k s`：事件列 $t$ 与两端状态 $k$ 、 $s$ 是参数化执行走到同一个 $e$ 时的情形；
- `told h`：`Core2` 说的是带提交记录的历史，这里取 $h$ 本身，不含代理自己的提交。

它与 `framed_core` 都以 `TRCut` 为共同的中间系统，**不说明**任意参数化执行都有忠实的 `Core2` 历史。

**对照中的一处差别。** `TRCut` 允许客户端在还有无人请求的响应内容时继续发新请求，HF 的客户端不允许（RFC 9112 §9.2）。所以 `cuts_run` 限于 `QADiffer.Asked`。这是未修改的客户端规则在起作用，不是新执行的缺口。

上述结论都有具体实例：`QADiffer.one_cut`（任何错误长度）、`QADiffer.one_off`、`QADiffer.one_more`。

## 六、独立于规则的性质（QA18）

以下定理都对任意 $\rho$ 成立，不假定请求边界正确。

**“任意”的范围（QA-F11）**：只指 `QARead.rule` 能表达的请求读取规则。响应的读取、作答、写出都仍是 HF 的规则。把其中任何一条也改为可替换之后，这里的性质须重新检查。

| 性质 | 定理 |
| --- | --- |
| 状态中写出、到达的内容就是事件写出、带来的内容 | `QAKeep.state_outs`、`QAKeep.state_ins` |
| 到达的是写出的前缀 | `QAKeep.ins_begin` |
| 每个到达的八位组由一次到达带来，之前由一次写出发出，属于唯一一条此前生成的消息 | `QAKeep.octet_origin` |
| 读过的内容此前都已到达 | `QAKeep.over_there` |
| 每一端读过的区间首尾相接，没有八位组被读两次 | `QAKeep.span_chain`、`QAKeep.span_once` |
| 请求与条目按序号唯一 | `QAKeep.begun_num`、`QAKeep.takes_num` |
| 响应按组与组内次序唯一，按起始位置也唯一 | `QAKeep.gens_key`、`QAKeep.gens_alone` |
| 响应生成之前，它回答的条目已登记，或者头部已读到 | `QAKeep.answer_after`、`QAKeep.early_after` |
| 每个条目至多一条最终响应 | `QAKeep.one_final` |
| 客户端仍是 HF 的客户端 | `QAKeep.run_client` |

**来源不等于解析忠实（QA-F12）。** `QAKeep.octet_origin` 说八位组来自哪条消息、内容不变。它不保证规则由这些八位组读出的请求与写出的请求语义一致：`QARead.any` 允许任何读法。反例是 `QAPairEx.read_otherwise`。后者是独立的实现对应义务。

身份的定义是显式的：请求按连接内的发出序号，条目按登记序号，响应按（条目序号，组内次序）。**请求序号与条目序号相同，不表示它们是同一个请求**，那正是会失效的协议不变量。

<a id="kinds"></a>
### 结构不变量与协议不变量

标准：对 $\top$ 成立的是**结构不变量**，由 `QARead.every_rule` 对每个规则成立；对 $\rho_{std}$ 成立、而对某个规则有反例的是**协议不变量**。

| 不变量 | 类别 | 依据 |
| --- | --- | --- |
| 接收的八位组来自对端的写出 | 结构 | `QAKeep.octet_origin` |
| 八位组不会凭空产生 | 结构 | `QAKeep.ins_begin` |
| 通信的基本因果次序 | 结构 | `QAKeep.octet_origin`、`QAKeep.answer_after`、`QAKeep.early_after` |
| 消息实例身份唯一 | 结构，按上述定义 | `QAKeep.begun_num`、`QAKeep.takes_num`、`QAKeep.gens_key` |
| 一个八位组至多属于一个条目 | 结构 | `QAKeep.span_once` |
| 每个条目至多一条最终响应 | 结构（对读取规则而言） | `QAKeep.one_final`；它依赖未修改的作答规则 |
| 两端对请求边界一致 | **协议** | 标准：`QAFrame.takes_whole`；反例：`QADiffer.cut_shown` |
| 条目数不超过发出的请求数 | **协议** | 标准：`HFMulti.conn_asked`（连接自身的超时 408 除外）；反例：`QADiffer.more_taken` |
| 服务端按标准规则读取 | **协议** | 标准：`HFServerConn.server_log`；反例：`QADiffer.cut_shown`，否则与 `QARead.stricter` 矛盾 |
| 停止读取后不再登记条目 | 依赖规则，未给出反例 | 标准：`HFServerConn.server_shut`；规则可以在停止模式下继续读取 |
| 事务安全 | 需要证明的结论 | 不列入不变量；`QADiffer.framed_core` 只在 `TRCut` 的系统里给出等价条件 |

**后续差分建模的约定。** 每个差分模型应写明它的规则、规则是否在 $\rho_{std}$ 之内，以及它使用了上表哪些协议不变量。使用协议不变量时，须对自己的规则重新证明；结构不变量可以直接引用。

## 七、证明复用（QA19）

| 类别 | 定理 | 条件 |
| --- | --- | --- |
| 原样复用 | `HFClientConn` 中关于客户端执行的定理 | 经 `QAKeep.run_client`，对任意 $\rho$ |
| 原样复用 | `HFXProxy` 中对任意下游成立的定理，如 `HFXProxy.send_cause`、`HFXProxy.give_cause` | 下游连接换成 `QADiffer.front_by`；上游仍是标准连接 |
| 原样复用 | 消息布局与区间的引理（`HFXOctets.tile_one`、`HFXInst.insts_app` 等） | 与执行无关 |
| 条件复用 | 全部以 `XRun` 陈述的定理 | $\rho$ 在 $\rho_{std}$ 之内（`QARead.stricter`） |
| 条件复用 | 不读请求的步骤是 HF 的步骤 | `QAKeep.other_step`，逐步成立；整条执行的 `SRun` 定理不能由此得到 |
| 重新证明 | 第六节表中的结构性质 | 原定理以 `XRun` 陈述，不能直接引用。新证明只写一次，对所有 $\rho$ 有效 |
| 失效 | `QAFrame.takes_whole`、`QAFrame.never_misframed`、`HFMulti.conn_asked` | 对偏差规则有反例 |
| 未迁移 | `HFXHops`、`HFXEnds`、`HFXStatus`、`HFXWhole` 中以 `XRun` 或 `HFXProxy.h1_front` 陈述的定理 | 没有逐条判断，需要时再证 |

代价：`QAKeep.v` 有 291 行。它重证的是原先已有的结论，因为原证明绑定在 `XRun` 上。没有抄写通信规则的定义。新增一个差分规则时，不需要再付这部分代价。

## 八、对两条相关研究线的意义

- **SD-TR。** `QADiffer.framed_core` 是“执行中的边界事实”与“历史上的核心判定”之间的等价，两边的定义互不引用。可供 SD2-29 使用。它只覆盖 `TRCut` 的系统，不涉及首轮两跳域的历史对应。
- **IV。** 差分现在可以落在连接的读取规则上，不只落在代理的转换上。如何把一个实现模型的读取函数写成 $\rho$，本轮没有做。

<a id="limits"></a>
## 九、限制与剩余义务

- **QA-L6** 只有 HTTP/1.1 的单条连接，只替换**请求**的读取。响应的读取（客户端）与两端的写出没有参数。
- **QA-L7**（已由 QA-II-B 解决，`QAPair.Pair`）`HFXProxy.PRun` 的上游连接写死为 `XStep`。下游可以换（`QADiffer.front_run`），所以“客户端到代理读错”能放进组合执行，“代理到源站读错”还不能。后者正是请求走私最关心的位置。
- **QA-L8** 规则仍以整条请求为单位登记，正文内部的读取位置没有解决（R3）。
- **QA-L9** 规则看不到更早到达、已经读过的八位组，也看不到每次到达的分段。它能看到已登记的条目。
- **QA-L10** A3 只对第六节列出的性质成立，不是“所有与读取无关的性质都保持”的元定理。
- **QA-L11** A2 的见证是抽象规则。没有证明某个真实实现的读取可以写成 $\rho$，也没有覆盖性（P1）的一般定理。

<a id="ruling"></a>
## 十、架构裁决（QA20）

**正式裁决：限定 A。** 用户于 2026-12-29 批准，并启动 QA-II-B。

| 任务 | 裁决证据 |
| --- | --- |
| QA16 保守性 | E4 |
| QA17 边界偏差 | E3，限定抽象实例 |
| QA18 结构保持 | E4，限定所列性质 |
| QA19 复用 | E1–E3，总体成本优势未证明 |
| QA20 | 限定 A：单连接 HTTP/1.1 |

Q1–Q6 的更新见 [`qa-i.md`](qa-i.md#ruling)。以下是提交评审时的依据。

| 裁决标准 | 判断 | 等级 |
| --- | --- | --- |
| 保守性 | 成立 | E4（单条 HTTP/1.1 连接） |
| 偏差表达 | 成立，两族规则，其中一族以独立系统对照 | E3 |
| 结构保持 | 所列性质对任意规则成立 | E4（同上） |
| 局部性 | 定义层面好：只改三处前提。证明层面中等：结构性质重证了一次 | E1 |

**A 的限定**：单条 HTTP/1.1 连接、请求读取这一条规则。组合执行没有验证。

**为什么不是 B。** B 的条件是复制了大量基础语义或证明。定义没有复制。证明有一次性的重写，但新定理对所有规则有效，且标准情形是它的特例。评审同意：291 行的重证把 `XRun` 上的结论推广到任意规则，不构成 B。**今后的约定**：新的结构性定理先对参数化执行陈述，标准版本作为推论；已经冻结的定理不迁移。
