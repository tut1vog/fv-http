# IV-X-C1：响应归属与回传语义（IV561–IV590）

> 在写明的模型、前提与服务器接口之下，HAProxy 写给第 `i` 个请求的响应，如果是回传的响应，就是附着给第 `i` 个请求的那个流从后端连接读到的响应，并且是服务器记录中为该附着消息生成的响应。相同内容的响应也能区分，因为归属来自流的身份与连接上的附着状态，不比较内容。

- **HAProxy 自身的部分**（`HapRelay.relay_forwarded`、`HapRelay.relay_numbers`）对任意有限个请求成立，不需要服务器的任何性质。
- **响应来源的部分**（`HapRespSrc.relay_source`）**有条件**：服务器已生成的最终响应与消息的一个前缀逐一对应，每个已回答的消息恰好有一个响应。这是环境接口 IV-O397a。没有得到响应的消息可以存在，这里没有“每个请求最终都会得到响应”的活性结论。
- 与 IV-X-B 合并后，`HapRespObs.history` 在两个请求的执行上给出 SD-II-R-II 的完整 `HCC2`，请求与响应都在内，剩余条件只有两个未完成读取的位置。它依赖 IV-O397a、IV-O397b 与客户端接口 IV-O398。同一观察在 SD-II-R-IV 中良构，并在同样的位置条件下满足 `Cons4`（`HapRespHop4.wf4`、`HapRespHop4.cons4`）。

新文件都在 `implementations/lifecycle/`：`HapRelay.v`（模型与归属）、`HapRespSrc.v`（响应来源）、`HapRelayRules.v`（相同内容的响应与反例）、`HapRespObs.v`（SD-II 的观察与合成）、`HapRespHop4.v`（SD-II-R-IV 的适配）、`HapRespWit.v`（见证）。没有修改 HF、HS、SD-II 或已有的 IV 定义与陈述。

**这不是**响应路径 C 代码的证明，不是 nginx 响应生成的证明，也没有证明客户端收到的响应**内容**与服务器生成的相同。HAProxy 写给客户端的响应只有来源、区间与通道中记录的值，没有实际写出的字节（证据缺口 IV-O399a 到 IV-O399c）。

## 验收问题

1. **消除了哪些尚未证明的假设？** `HapReqC.whole_rest` 剩下的 `ReqProj.Answers` 不再需要作为整体假设：两跳的 `LRespI`、`RelayC`，以及 `Known2` 中响应区间与编号的良构性，都由执行与两个接口推出。`HapBack.rsp` 的两个布尔值原来可以任取，现在必须与响应的读取状态一致（`HapRelay.Link`）。
2. **哪些新定理可以直接引用？** 见[引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** `HapToNgx.Hops` 的全部前提，加上本轮新增的 IV-O393 到 IV-O398（IV-O397 分为 a、b 两项），见 [IV569](#iv569)。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 在函数模型上有两条，都不是关于 C 代码的结论：

- RFC 9112 §9.2：客户端把收到的响应关联到第一个尚未得到最终响应的请求。`HapRelay.reads_in_order` 对 HAProxy 在后端连接上的行为给出这一点；它同一时间只有一个未决请求。
- RFC 9112 §9.3.2：服务器按收到请求的次序发送响应。`HapRelay.writes_in_order` 对 HAProxy 在客户端连接上的行为给出这一点。

## 主定理（IV577、IV586）

```text
回传（IV577）  yrun u e s                    任意一次执行，三条规则可以全部关闭
             ∧ Relayed s j m               客户端连接上第 j 个响应就是后端连接上第 m 个响应
             ∧ WrittenFor s j i            第 j 个由请求 i 的流写出
             ∧ ReadBy s m k                第 m 个由附着 k 的流读出
             ⟹ ((0, i), k) ∈ fwds 0        IV-X-A 的转发记录

来源（IV583）  加上规则 r_done、r_next 与 Served s g
             ⟹ j = i，m = k，g 的第 k 项是服务器为消息 k 生成的文本，通道中记录的值是它的读取结果

合成（IV586）  HapToNgx.Hops ∧ HapReqC.Sees ∧ yrun（同一组请求）∧ Served ∧ SeesResp
             ⟹ ( HCC2 Held Corresponds FwdCorr e2 ⟺ 两个未完成的读取各自位于下一个消息处 )
```

`WrittenFor` 与 `ReadBy` 由流的身份查出，没有用计数定义。用计数得到的编号与它们相同，这是定理。

<a id="hcc"></a>
## 适用的 HCC 版本（IV-F150）

| 候选 | IV-X-C1 的结果 |
| --- | --- |
| SD-II-R-II | 有条件的 `HCC2`（`HapRespObs.history`） |
| SD-II-R-III | 只有请求方向的适配（`HapReqHop3.lift_iff`，IV-X-B） |
| SD-II-R-IV | 有条件的 `WF4`、`Cons4`（`HapRespHop4.wf4`、`HapRespHop4.cons4`） |
| SD-II-R-V 与 HCC v1 候选（#762） | 尚未建立完整适配 |

`HCC2` 的证明**不是**最终 HCC v1 的证明。

<a id="iv561"></a>
## C1-A：模型（IV561–IV570）

**IV561：冻结的接口。** 请求方向直接使用 IV-X-B（PR #761）的 `HapReqC.Sees`、`HapReqC.request_history`、`HapReqC.whole_rest`、`HapFwdRec.fwds`，没有修改。`HapRelay.run_x` 证明新模型去掉响应后就是 `HapOrigin.xrun` 的执行。

**IV562：对照 SD-II-R-IV。** R-IV（#758，提交 `71cd584`，已合入 main）按响应实例记录回传：`fr` 的一项是（客户端请求，它的第 `m` 个响应，上游请求，它的第 `n` 个响应）。本阶段每个请求只有一个最终响应，所以两个实例编号都是 0。R-V（#762，尚未合入）另外区分 `GeneratedFor`、`Resolves` 与 `RelayedFrom`，与 IV568 的区分一致。

**IV563：已有模型中的响应信息。** `HapBack` 只有 `rs_done` 与 `rs_kal` 两个布尔值，它们说明后端连接能否复用，不指明任何响应，**不能作为归属证据**。`HapOrigin` 在附着时就不再跟踪流，因此也没有“这个流将把响应写到哪里”的信息。

<a id="iv564"></a>
**IV564 到 IV568：五个事件与记录。**

| 事件 | 谁的记录 | 模型中的对象 |
| --- | --- | --- |
| 生成 | 服务器 | `g`：文本与它回答的消息序号（`HapRespSrc.Served`） |
| 读取 | HAProxy，后端连接 | `y_rd` 的一项：流、区间、值 |
| 归属 | HAProxy 的状态 | `HapRelay.ReadBy`：读出响应的流是哪一次附着 |
| 回传 | HAProxy，客户端连接 | `y_wr` 的一项：流、区间、来自后端的第几个响应，或 HAProxy 自己生成 |
| 取得 | 客户端 | `HapRespObs.cl_ic`：客户端取得前 `c` 个（IV-O398） |

- 响应实例的编号（IV565）是它在各自连接上的序号，区间由消耗与写出的字节数算出。`HapRelay.places_ok` 证明区间相接、不重叠、不为空。
- “响应是为哪个请求生成的”与“它终止了哪个待决请求”是两回事（IV568）。前者只在 `g` 中，HAProxy 的任何步骤都不查看它；后者由 `y_res`（后端）与 `y_fsent`（前端）决定。`HapRelayRules.undone` 与 `HapRelayRules.late_excess` 是两者不同的执行。

**模型的步骤。** 状态保留代码自己的指针，没有请求序号：

| 状态 | 代码 |
| --- | --- |
| `y_fcur`、`y_bcur` | 客户端连接与后端连接各自的 `h1c->h1s` 所属的流，每条连接至多一个 |
| `y_ch` | 流的响应通道 `strm->res`；后端一侧的 `sc_ic` 与客户端一侧的 `sc_oc` 是同一个流的同一个通道（`sc_strm.h` 55–68） |
| `y_res`、`y_fsent` | 两侧的 `h1s->res.state` 是否为 `H1_MSG_DONE` |
| `y_in`、`y_pos` | 从后端收到的字节与 `h1_process_demux` 已消耗的数目 |

- `YResp`：附着在后端连接上的流，从未读字节的前端取一个最终响应，放进**自己的**通道。定界由已有的函数 `HapResp.hap_resp` 计算。
- `YPut`：客户端连接上的流写出**自己的**通道里的内容。

两个步骤都没有说这两个流是同一个，也没有提到请求序号或响应序号。

**哪些是程序状态，哪些是为证明添加的（IV-F148）。**

| 类别 | 字段 | 说明 |
| --- | --- | --- |
| 真实程序状态的抽象 | `y_strm`、`y_fcur`、`y_fsent`、`y_fend`、`y_bcur`、`y_res`，`y_ch` 中的响应值，`y_in` 未消耗的部分 | 对应上表的指针、解析状态与缓冲区。流的身份代表它的地址，模型中不重复使用，这是比真实地址更强的抽象 |
| 历史变量 | `y_own`、`y_att`、`y_rd`、`y_wr`，`y_out`，`y_ch` 中的响应序号，`y_in` 已消耗的部分与 `y_pos` | 记录过去的事件。`YRead` 查看 `y_own` 只为选取没有用过的身份；`y_in` 与 `y_pos` 只以“未读的字节”这一差值参与步骤；其余历史变量不决定哪个步骤能够执行 |
| 由历史计算的观察 | `ReadBy`、`WrittenFor`、`Relayed`，`HapRespObs` 的 `up_ic`、`cl_ig`、`rel` | 只被定理使用，步骤中不出现 |

所以来源序号没有反过来控制模型的行为：`YPut` 写出通道里的内容时不检查序号，序号只是随值一起复制。

<a id="iv569"></a>
**IV569：新增的可信前提。** 都由阅读 HAProxy 3.5.0 源码得到，没有 C 合同，也没有函数级的对应证明。

| 编号 | 内容 | 依据 | 直接假设响应来源正确？ | 直接假设回传对象正确？ | 去掉之后 |
| --- | --- | --- | --- | --- | --- |
| IV-O393 流与通道 | 每条连接至多一个流；响应进入读出它的流的通道；写给客户端的是该连接上的流的通道内容 | `h1s_new`、`h1c_bck_stream_new`、`h1_rcv_buf`、`h1_snd_buf`、`sc_ic`、`sc_oc` | 否，不涉及服务器 | 部分：它规定读出与写出经过同一个流，没有规定这个流属于哪个请求 | 没有回传定理。这是回传结论的核心前提 |
| IV-O394 后端连接的复用 | 响应读完才能复用（`r_done`）；有未读字节时不复用（`r_rest`） | `h1s_destroy`、`h1s_finish_detach`、`h1_process` | 否 | 否 | 去掉 `r_done`：回传仍沿转发记录，来源结论失败（`HapRelayRules.undone`） |
| IV-O395 客户端连接的推进 | 写完当前响应才处理下一个请求（`r_next`） | `h1s_destroy`、`h1_process` | 否 | 否 | 回传仍沿转发记录，第 `j` 个响应不再属于第 `j` 个请求（`HapRelayRules.skipped`） |
| IV-O396 执行域 | 没有临时响应、隧道、读到关闭为止的响应；事件表示完成，部分读取或写出不记录 | 用户裁决的第一阶段范围 | 否 | 否 | 执行域之外 |
| IV-O397a 服务器按序生成 | 已生成的最终响应与消息的一个前缀按次序逐一对应；到达的字节是这些文本的前缀；每个文本单独读取时恰好是一个最终响应（`HapRespSrc.Served`） | 环境接口，对应 nginx；没有证明 | **是**，对服务器自己的记录 | 否 | 来源结论失败（`HapRelayRules.late_excess`） |
| IV-O397b 不超前回答 | 生成的响应数不超过 nginx 已接受的请求数（`HapRespObs.sr_after`） | 环境接口；是最终状态上的数量约束，**没有**证明每个生成事件发生在对应的接受之后 | 否，只限制数量 | 否 | `fr` 引用的上游请求可能没有写出或没有被处理，`RelayC`、`Proc` 与引用有效性没有依据 |
| IV-O398 客户端接口 | 客户端取得前 `c` 个写出的响应，并按次序与请求对应 | 环境接口，对应 RFC 9112 §9.2 | 否 | 只涉及客户端自己的计数 | 没有第一跳的 `LRespI`；IV577 不受影响 |

IV-O397a 没有说 HAProxy 在哪里切分字节，也没有说哪个流读到哪个文本；这两点是 `HapRespSrc.read_places` 的结论。

**IV570：能够支持的义务。** 两跳的响应归属、回传在转发关系之内、实例的唯一性、次序与不重复。不能支持临时响应、状态码跨跳比较与响应内容。

<a id="iv571"></a>
## C1-B：归属与回传（IV571–IV580）

| 任务 | 定理 | 需要的规则 |
| --- | --- | --- |
| IV573 每个已读响应有唯一的流 | `HapRelay.read_stream` | 无 |
| IV573 第 `m` 个响应由第 `m` 次附着读出 | `HapRelay.reads_in_order` | `r_done` |
| IV576 回传记录两端存在，通道记录的值与读取记录的值相同（不是实际写出的字节） | `HapRelay.relay_ends` | 无 |
| **IV577 回传沿转发关系进行** | `HapRelay.relay_forwarded` | 无 |
| IV578 第 `j` 个写出的响应属于第 `j` 个请求 | `HapRelay.writes_in_order` | `r_next` |
| IV578 次序保持，没有重复回传 | `HapRelay.relay_up`、`HapRelay.relay_once` | `r_done`、`r_next` |
| IV580 最小回传定理 | `HapRelay.relay_numbers`、`HapRespSrc.relay_source` | `r_done`、`r_next`；来源另需 IV-O397a |

**IV579：相同内容的响应。** `HapRelayRules.equal_answers`：两个逐字节相同的请求，两个逐字节相同的响应。每个响应回传给自己的请求，两次交叉的对应都不成立。

**关闭规则的反例**（函数模型的执行，不是真实 HAProxy 的行为）：

- `HapRelayRules.undone`：服务器完全遵守接口，但第一个流没有读响应就离开，而连接仍被复用。为第一个消息生成的响应回传给第二个请求。`HapRespWit.undone_seen`：此时 `RelayC` 仍然成立，失败的是后端一跳的 `LRespI`。所以只检查“回传在转发关系之内”发现不了这种错误。
- `HapRelayRules.left_over`：没有 `r_rest` 时，服务器多生成的响应留给下一个流；有这条规则时同样的步骤不能执行。

**服务器接口的必要性与模型限制（IV-F149）。** `HapRelayRules.late_excess`：三条规则都打开，服务器为第一个消息生成了两个响应，多余的一个在下一个流附着之后才到达，模型把它回传给第二个请求。这说明 IV-O397a 独立于三条规则，不能从它们推出。它的范围有两点限制：

- 这是当前模型的事实。模型没有保留 HAProxy 的全部状态，所以不能推出真实 HAProxy 无法区分这两种情况。
- 服务器为正确的请求生成响应，与两跳对请求的定界一致，是两项不同的协议义务，不能互相代替。

<a id="iv581"></a>
## C1-C：SD-II 的观察与合成（IV581–IV589）

**IV581、IV582：观察。**

| 字段 | 来源 |
| --- | --- |
| 上游 `ic`（HAProxy 取得的响应） | `HapRespObs.up_ic`：读出响应的流的附着序号与区间 |
| 客户端 `ig`（HAProxy 写出的响应） | `HapRespObs.cl_ig`：写出它的流的请求序号与区间 |
| `fr` | `HapRespObs.rel`：两个流的序号 |
| 上游 `ig` | `HapRespObs.up_ig`：服务器接口的记录 |
| 客户端 `ic` | `HapRespObs.cl_ic`：客户端接口的记录 |

`HapRespObs.sr_after`（IV-O397b）另外要求服务器只回答它已接受的请求。

**IV583 到 IV585：对接 R-IV。** `HapRespHop4.hop4_of` 把同一观察写成 `RHop4.hop4`，取 `fo = []`、`fl` 为 HAProxy 自己生成的响应、`fqc = frc = true`。`HapRespHop4.wf4` 证明它满足 `WF4`；`HapRespHop4.cons4` 证明它满足 `Cons4`，当且仅当两个未完成的读取位置正确。

| R-IV 的条款 | 结果 |
| --- | --- |
| `fr` 的两端引用存在 | 成立（`rl_ref`） |
| `frc = true`：每个写出的响应在 `fr` 或 `fl` 中 | 在模型内成立（`rl_all`）。真实的 `frc` 还要覆盖复用器自己写出的错误响应，它们没有流，不在模型中 |
| `fr` 在 `fq` 之内，不合并、不重复、保持次序、不无声丢弃、与 `fl` 不相交 | 成立 |
| `Proc`：上游请求已被处理 | 成立，来自 `sr_after` |
| `ust` | 取自 HAProxy 读出的状态码（`HapRespHop4.statuses`），本阶段的结论不使用它 |
| `pexp`、`fe` | 为空，本阶段不需要 |
| `Safe4` | `HapRespHop4.safe4`：另需请求的值满足 `full`。`full` 是参数；R-IV 自己的固定视图 `cfull` 需要从两个实现的状态得到 `cview` 的映射，本轮没有给出，所以**不能**声称 `CSafe` |

**IV584：截取条件（IV-F143）。** `HapRespObs.cut_refs`：`fq` 引用的上游请求都存在，当且仅当 `fq` 不超前于写方。`HapRespObs.cut_covers`：每个写出的消息都有记录，当且仅当 `fq` 不落后。两者合起来恰好是同一处截取（`HapRespObs.cut_same`）。所以在声称 `fqc = true` 且 `fo = []` 时，R-IV 完全恢复了 R-II 的 `HapFwdC.cut_together`；不作完整性声明时，只排除超前。

**IV586：合成。** `HapRespObs.history` 见上。`HapRespWit.answered_twice` 是全部前提同时成立的见证：两个相同的 POST，两个相同的响应，都被读取、回传与取得，`HCC2`、`WF4` 与 `Cons4` 成立。陈述中保留 `y_x y = t_mid unit t`，即请求执行与响应执行有同一个中间状态（IV-F147）。

**IV587、IV588：消除的条件。**

| 条件 | 状态 |
| --- | --- |
| `Answers`：第一跳 `LRespI` | CONDITIONAL：IV-O398 |
| `Answers`：第二跳 `LRespI` | CONDITIONAL：IV-O397a |
| `Answers`：`RelayC` | CONDITIONAL：回传在模型内已证，`fq` 的截取足够长另需 IV-O397b |
| `Known2` 的响应部分 | 同上，`HapRespObs.known` |
| `WF4` 与 `Cons4` | CONDITIONAL：同 `HCC2`，`HapRespHop4.wf4`、`HapRespHop4.cons4` |
| R-IV 的固定请求视图（`cview`、`CSafe`） | OPEN：没有从实现状态到视图的映射 |
| R-V 的响应视图（状态码、定界、关闭） | OPEN：见下 |

**证据缺口 IV-O399（IV-F146）。** `YPut` 保留流的身份、响应来源、读取到的值与写出区间，但区间长度只要求大于零，没有由响应的序列化结果计算。

| 编号 | 缺少的证据 |
| --- | --- |
| IV-O399a | HAProxy 响应输出的内容与字段变换 |
| IV-O399b | 输出字节与写出区间长度的对应 |
| IV-O399c | 客户端读取的内容与 HAProxy 输出的对应 |

**IV589：审计。** 前提是否承担了结论：

- IV577 的两端都由流的身份查出。HAProxy 的步骤没有提到服务器的记录、请求的内容或两个编号的关系。`scripts/check-iv-life.sh` 检查 `relay_forwarded`、`relay_numbers`、`relay_source` 不使用 nginx 与 SD-II 的任何常量。
- IV-O393 是承重的前提。“读出与写出经过同一个流的通道”加上“流只为一个请求创建、至多附着一次”，就推出 IV577，证明本身不难。它的价值取决于对这几个指针的阅读是否正确。
- 响应来源的正确性在 IV-O397a 中，对服务器是假设，不是结果。本轮证明的是它在经过 HAProxy 之后仍然保持。

<a id="iv590"></a>
## IV590：关口

| 问题 | 回答 |
| --- | --- |
| 响应归属是否由执行状态推出？ | 是，在函数模型上，由流的身份、附着关系与通道推出 |
| 回传是否沿请求转发关系？ | 是，不需要服务器的前提，也不需要三条规则 |
| 相同内容的响应能否区分？ | 能，有见证 |
| 是否得到完整的 `HCC2`？ | 得到，**有条件**：IV-O397a、IV-O397b、IV-O398，两个请求，每个请求一个最终响应。R-IV 的 `Cons4` 相同 |
| 是否证明了响应内容端到端相同？ | 否。写给客户端的字节没有模型（IV-O399a 到 IV-O399c） |

**裁决（2026-12-27）：** 核心证明通过，批准进入 IV-X-C2（IV591–IV630）：nginx 响应生成与接受请求的对应，HAProxy 响应内容与输出字节的对应，最新 HCC 候选所需的观察，以及对客户端接口的评估。IV-O397a、IV-O397b 应从 nginx 已有的执行状态、请求对象与写出事件推出，不能只把它们移进新的模型定义。响应通信一致性与响应内容完整性是两条独立的结论，后者是否属于 HCC 由 SD-II 裁决。临时响应、提前响应、408、部分消费、共享连接池、重试与缓存继续暂缓。

## 评审整改（IV-F144–IV-F150）

| 编号 | 整改 |
| --- | --- |
| IV-F144 | 首段与 [IV569](#iv569) 把 IV-O397a 写成前缀性质，注明没有活性结论 |
| IV-F145 | [IV569](#iv569) 单独登记 IV-O397b |
| IV-F146 | IV-O399 拆为三项；注明 `relay_ends` 的值是通道记录 |
| IV-F147 | `HapRespWit.answered_twice` 的陈述加入中间状态相同 |
| IV-F148 | [模型的步骤](#iv564)之后列出程序状态、历史变量与观察 |
| IV-F149 | 原“给安全研究的线索”改为服务器接口的必要性与模型限制 |
| IV-F150 | 增加[适用的 HCC 版本](#hcc) |

除 `HapRespWit.answered_twice` 加强外，已有定理的陈述与前提没有修改。

<a id="cite"></a>
## 引用清单

| 定理 | 内容 |
| --- | --- |
| `HapRelay.relay_forwarded` | 回传沿转发关系，不需要三条规则 |
| `HapRelay.relay_numbers`、`HapRelay.reads_in_order`、`HapRelay.writes_in_order` | 编号与次序 |
| `HapRespSrc.read_places`、`HapRespSrc.relay_source` | 响应的边界与来源，依赖 IV-O397a |
| `HapRespSrc.reads1_app` | 响应的读取不受后续字节影响 |
| `HapRespObs.history`、`HapRespObs.answers`、`HapRespObs.known` | 请求与响应合成后的 `HCC2` |
| `HapRespHop4.wf4`、`HapRespHop4.cons4`、`HapRespHop4.safe4` | 同一观察在 SD-II-R-IV 中的判断 |
| `HapRespObs.relays`、`HapRespObs.relays_ok`、`HapRespObs.cut_same` | R-IV 的回传条款与截取条件 |
| `HapRelayRules.equal_answers`、`HapRelayRules.undone`、`HapRelayRules.skipped`、`HapRelayRules.left_over`、`HapRelayRules.late_excess` | 见证与反例 |
| `HapRespWit.answered_twice`、`HapRespWit.undone_seen` | 合成的见证，错误归属由哪一条发现 |

引用时必须注明：HAProxy 与 nginx 的函数模型；一条客户端连接与一条后端连接；HTTP/1.1；每个请求一个最终响应，没有临时响应，没有读到关闭为止的响应；没有重试与缓存；流的指针关系是前提 IV-O393；响应来源依赖服务器接口 IV-O397a、IV-O397b；没有响应内容的结论；适用的是 SD-II-R-II 与 R-IV，不是 HCC v1。
