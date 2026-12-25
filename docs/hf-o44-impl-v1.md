# HF 对 HS-O44 的定义修改（O44a–c）

HS-IV-H 把 HS-O44 拆成三项交还 HF（[`hs-iv-h-v1.md`](hs-iv-h-v1.md) 第 10 节）。HF 的审查报告 [`hf-o44-v1.md`](hf-o44-v1.md) 第 7 节提出 O44a–d 四项裁决，经评审正式批准。本文是实施报告，第 9 节是首轮评审（HF-F88–F90）的整改。本 PR 按裁决修改 HF 的定义：正常 FIN 的双端对应（保留半关闭），空闲连接与已开始的不完整请求分离，连接级 408 有独立来源并与请求级记录分开计数。随后逐条复核 HF-III-C 到 HF-III-F，并对 HS 文件做相应修改。这些修改会改变部分 HS 定理的适用范围，第 7 节逐项登记。**修改的依据只是规范允许哪些行为，不以恢复 `Steady` 为目标。**

改动在已有文件里，没有新文件。HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCheck HFClient HFClientConn HFClientRead HFConditional HFConn HFConnEx HFContext HFDecode HFDuplex HFDuplexEx HFExact HFExchange HFExpect HFExpectEx HFField HFFlow HFFlowEx HFGenerate HFGiven HFIncr HFLookup HFMedia HFMessage HFMethod HFMulti HFMultiEx HFMultipart HFNegotiate HFNegotiated HFOctets HFOrigin HFPartial HFPercent HFPersist HFPipe HFProcessing HFProxy HFProxyRun HFProxyRunEx HFReceive HFRegress HFRelay HFRepr HFRequestFields HFResource HFResponseFields HFRole HFRouted HFSend HFSeq HFServerConn HFServerRead HFStatus HFSyntax HFTarget HFTargetUri HFTrailer HFTrip HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits = 2410 -->共 2410 条结论，全部不含公理（`scripts/check-hf.sh`）。合入 main 之后，HS 的 685 条结论全部闭合，149 段冻结文本没有变化（`scripts/check-hs.sh`）；IV 的生命周期文件 248 条结论全部闭合（`scripts/check-iv-life.sh`）。

## 0. 结论

1. **O44a：正常 FIN 现在蕴涵对端已结束发送，并且对端写出的字节都已到达。** 约束放在联合执行 `HFConn.JStep` 上，单端模型不变。服务器看到 `EFin` 时，客户端必须已经结束发送（`SendEnded`：已关闭，或者不再发起请求且没有待写字节），并且服务器已到的字节就是客户端写出的全部。客户端看到 `EFin` 时，服务器必须已经关闭写方向（`WriteEnded`：`WShut` 或 `WGone`），条件对称。结束发送与仍可读取分开表示：不再发送的客户端仍处在 `MQuiet`，可以读（`send_ended_reads`）；关闭写方向的服务器仍可接收（`write_shut_reads`）。所用状态确有对应语义：结束发送之后不再写出任何字节（`send_ended_stays`、`write_ended_stays`）。在任何运行上，一端看到对方的 FIN 时，对方写出的字节全部已到，而且之后不再发送（`conn_fin`）。`ELost`、两端的主动关闭和超时都不加条件。
2. **O44b：零字节不再是不完整请求。** `SS_incomplete` 要求请求已经开始（`HFServerRead.ReqBegun`）。没有到达任何字节时不算开始；遵守 RFC 9112 §2.2 SHOULD 的服务器，只到达它必须忽略的那一个空行时也不算开始。逐一核对其他构造子之后的结论是：空闲连接上没有任何途径得到 400（`HFServerRead.idle_no_400`），只剩 408 一种回答（经 `SS_refuse` 与 `MayWait`）。更多空行是否算请求开始，由服务器在规范允许的范围内自行决定：可以当作空闲连接，也可以当作一条已开始的消息。所以四类输入不互斥，本文也不这样宣称。
3. **O44c：空闲连接上的 408 是连接级记录，有独立来源，单独计数。** 新增的记录 `HFSeq.Idled m` 不消费字节，只能是最后一条，记下之后服务器停止读取（`sequence_idled_last`）。它的来源是：没有请求开始，且服务器的等待已到期（`HFServerConn.log_idled`：`blank` 与 `k_late`）。它不为 HEAD 或 CONNECT 分帧（`idle_framed`）。这个 408 分三个阶段：记下它时服务器决定关闭并停止读取；响应写出之后服务器不再开始新的响应，也不会切换协议（`idled_closes`）；随后服务器关闭写方向（`HFMultiEx.idle_shut`）。请求级的拒绝 `Refused` 现在只针对已开始的请求（`RefusedAt` 要求 `ReqBegun`），所以每条请求级记录的位置上都有客户端的一条请求（`HFMulti.conn_asked`）。日志总是由请求级记录接至多一条连接级记录组成，前者不超过客户端的请求数（`HFMulti.conn_log_split`）。
4. **竞争仍然存在，而且有了具体见证。** `HFMultiEx.idle_crosses` 是 RFC 9112 §9.5 的竞争：客户端发出 GET，服务器在它到达之前放弃等待，写出自己的 408 并关闭；客户端把它读成 GET 的响应，然后关闭。这条运行上 `Steady` 与 `Framings` 都成立，所以这两个条件都不能排除它。来源、写出、接收、客户端归属与连接终止五项都分别有记录（第 4 节）。
5. **`Steady` 仍然推不出，这一点已在修改后重新证明。** HS 的 `done_can_pass_sent`、`log_can_pass_sent` 换用新见证后照旧成立：服务器在客户端发送任何请求之前，就决定了一条连接级 408（第 6 节）。旧见证依赖的两步，即零字节上的 400 和客户端未结束发送时的 FIN，都已不可达。

## 1. 定义的变化

| 位置 | 修改前 | 修改后 | 依据 |
| --- | --- | --- | --- |
| `HFServerRead.SS_incomplete` | `e <> EOpen -> NoRequest x -> ...` | 另加 `ReqBegun lv x` | RFC 9112 §8 针对收到的不完整请求消息；§2.2 SHOULD 忽略请求行前至少一个空行 |
| `HFServerRead.ReqBegun`（新） | | `x <> [] /\ (obeys lv Should -> x <> [CR; LF])` | 同上 |
| `HFSeq.entry` | `Took \| Refused` | 另加 `Idled m` | RFC 9110 §15.5.9；RFC 9112 §9.5 |
| `HFServerConn.MayRefuse` | 作出拒绝时的输入上 `ServerSays` 允许该拒绝 | 另要求当前输入 `ReqBegun`（HF-F89） | 请求级拒绝的判定时刻与当前输入一致 |
| `HFSeq.RefusedAt` | 作出拒绝时的一段前缀 `u` 上 `ServerSays` 允许该拒绝 | 另要求 `ReqBegun lv u` | 请求级拒绝针对已开始的请求 |
| `HFSeq.Sequence`、`Reads1` | | 新增 `Q_idle`、`R1_idle`（输入为空行或空，模式为 `Reading`） | 同上 |
| `HFServerConn.Ends` | | 新增 `E_idle`：`blank x`、`k_late c x`、`AnswersFor x a`，记录后停止并决定关闭 | 空闲且等待到期；把它建模为终止性事件是 HF 的选择，不是 RFC 的 SHOULD（O44d） |
| `HFServerConn.Replied` | | `Idled m`：单条状态 408 的响应，按 `m` 分帧 | |
| `HFConn.JStep` | `J_client`、`J_server` 只要求 `Begins` | 另加 `FinFrom`：端点从 `EOpen` 变为 `EFin` 时，对端已结束发送，且已到字节等于对端写出的字节 | RFC 9293 §3.6、§3.6.1；RFC 9112 §9.8 |
| `HFMulti.Framings` | 只约束 `Refused` 的分帧方法 | 通过 `framed` 也约束 `Idled` 的分帧方法 | 连接级 408 同样由服务器选择分帧 |

## 2. O44a：FIN 与半关闭

| 事件 | 条件 | 证明 |
| --- | --- | --- |
| 服务器看到 `EFin` | 客户端 `SendEnded`，并且 `s_all = c_out` | `HFConn.fin_needs_end`、`conn_fin` |
| 客户端看到 `EFin` | 服务器 `WriteEnded`，并且 `c_all = s_out` | `HFConn.conn_fin` |
| 结束发送后仍可读取 | 客户端 `MQuiet` 仍满足 `reads`；服务器 `WShut` 仍可 `W_arrive` | `send_ended_reads`、`write_shut_reads` |
| 结束发送后不再写出 | `c_out`、`s_out` 不再增长 | `send_ended_stays`、`write_ended_stays` |
| `ELost`、主动关闭、超时 | 无条件 | `JStep` 只约束 `EFin` |
| 新连接上的 FIN | 不可能：客户端尚未结束发送 | `HFConn.fresh_no_fin` |

`SendEnded` 不用 `MClosed` 表达，因为 `MClosed` 同时失去读取能力。`MSwitched` 不算结束发送：切换之后的字节不属于 HTTP/1.1，FIN 也不再由这一层描述。

## 3. O44b：空闲与已开始

| 输入 | 400 | 408 | 不响应地结束 |
| --- | --- | --- | --- |
| `[]` | 不可能（`idle_no_400`） | `SS_refuse`（`MayWait`），或连接级 `Idled` | `SS_end` |
| 遵守 §2.2 SHOULD 时的 `CRLF` | 不可能（`idle_no_400`） | 同上 | 同上 |
| 不遵守 SHOULD 时的 `CRLF`，以及更多空行 | 可以（服务器可以把它当作已开始的消息） | 可以 | 可以 |
| 已开始而不完整 | 可以（`SS_incomplete`） | 可以 | 可以 |

空闲时的 408 有两种记法：请求级的 `Refused 408` 需要请求已经开始，所以在 `[]` 上只能记为连接级的 `Idled`。

## 4. O44c：五项分别记录

| 项目 | 记录位置 | `idle_crosses` 上的值 |
| --- | --- | --- |
| 响应来源 | 服务器日志 `s_log` 的记录类型，及其来源条件 `log_idled` | `[Idled m]`，服务器一个字节也没读到（`s_all = []`） |
| 实际写出 | `s_said`、`s_out` | `[[r408]]`，`t408` |
| 实际接收 | `c_all` | `t408` |
| 客户端归属 | `c_got` | `[(0, r408)]`：归给第 0 条请求 `gq` |
| 连接终止 | `s_write`、`c_mode` | `WLast`、`MClosed` |

连接级 408 仍然留在服务器日志里，没有删除，也没有标记为某条请求的正常响应：它在日志中的类型就是 `Idled`。客户端按 RFC 9112 §9.2 把它关联到唯一未完成的请求。服务器来源与客户端归属不一致这一事实，由上表的两行分别记录。按裁决，严格归属 \(A_{\mathrm{strict}}\) 与允许连接级例外的归属 \(A_{\mathrm{exception}}\) 由 HS 定义并分别证明；HF 提供见证与记录。

## 5. HF-III-C 到 HF-III-F 的复核

28 个受影响的文件都已重新编译。陈述发生变化的结论如下，其余结论陈述不变。

| 结论 | 变化 | 原因 |
| --- | --- | --- |
| `HFConn.trip_conn` | 新增三个前提：服务器端为 `EFin` 时它收到了全部请求；客户端端为 `EFin` 时它收到了全部响应，且服务器停止；`IdleAnswer` | O44a；O44c：HF-III-A 的一次交换若在请求开始前拒绝，只能是一条结束连接的 408，在运行中记为 `Idled` |
| `HFServerConn.acts_run` | 新增前提 `IdleAnswer` | 同上 |
| `HFIncr.serving_once` | 408 分支的前提另加 `ReqBegun Must x` | O44b |
| `HFSeq.sequence_uncons`、`reading_uncons`、`ReadAt` | 增加 `Idled` 一支 | 新记录类型 |
| `HFMulti.Framings` | 也约束 `Idled` | 第 1 节 |

`server_reads_on`、`server_goes_on`、`conn_requests`、`conn_responses`、`conn_exchange`、`interval_kept` 以及 HF-III-E、HF-III-F 的结论，陈述都没有变化。新增的结论有 `idle_no_400`、`begun_dec`、`idle_may_wait`、`blank_no_start`、`sequence_idled_last`、`sequence_asked`、`log_idled`、`never_late_idle`、`idled_closes`、`idle_framed`、`conn_fin`、`send_ended_stays`、`write_ended_stays`、`fin_needs_end`、`fresh_no_fin`、`conn_asked`、`conn_log_split`、`idle_crosses`。

**被排除的行为。** 修改之后，有三种行为不再是运行。第一种是零字节上请求级的拒绝，包括服务器配置在零字节上触发 413/414/431 限制的情形。这些不是对请求的回答，而且除 408 之外，RFC 没有为空闲连接给出其他依据。第二种是空闲连接上 408 之后继续读取，这是 O44d 所记的建模选择。第三种是对端未结束发送时的 FIN。这三处都写在 `IdleAnswer` 与 `JStep` 的注释里。

## 6. 见证前后的准确变化

| 见证 | 修改前 | 修改后 |
| --- | --- | --- |
| `HSRefuse.ref_run` | 新连接上 `W_end EFin`，零字节上经 `SS_incomplete` 决定 400 并写入 `s_left` | 两步都不可达（`fresh_no_fin`、`idle_no_400`）。改为：等待到期的服务器（`origin_late`）在零字节上记下 `Idled m`，决定 408，并写入 `s_left` |
| `HSRefuse.done_can_pass_sent` | `c_sent = []`、`s_done = 1`，`Steady` 不成立 | 陈述不变，由新的 `ref_run` 证明 |
| `HSRefuse.log_can_pass_sent` | 日志比请求多一条 | 陈述不变 |
| `HSRefuse.resp_integrity_without_steady` | 多出的一条是 `Refused 400` | 陈述不变，多出的一条是 `Idled` |
| `HSRefuse.conn_log_extra` | 超出客户端请求的记录是 `Refused st m` | 改为 `Idled m`：请求级拒绝的位置上总有客户端的请求（`conn_asked`） |
| `HSRefuse.conn_done_cases` | 第二种情形以 `Refused` 结尾 | 第二种情形以 `Idled` 结尾 |
| `HFMultiEx.idle_crosses`（新） | | 连接级 408 与客户端在途请求交叉，`Steady` 与 `Framings` 成立（第 4 节） |

## 7. HS 的语义变化（HF-F90）

HS 的安全命题文本没有改：`hs-freeze` 检查通过，只说明被冻结的文本不变。下面几处定义与结论的修改会改变定理的适用范围，逐项登记如下。新的记录类型 `Idled` 只在 HS-O44c 之后出现。因此在不含 `Idled` 的日志上，新旧判定逐一等价（`HFMulti.took_no_idled`、`HFMulti.framings_no_idled`、`HFMulti.head_known_no_idled`）。这三条引理在 HF 中陈述，写出的是 HS 定义前后的原文。

| 项目 | 修改前 | 修改后 | 适用范围的变化 |
| --- | --- | --- | --- |
| `HSAnswer.NoRefusal` | 没有一条记录是 `Refused` | 每条记录都是 `Took`，即也排除 `Idled` | 新增排除的记录类型是 `Idled`。在无 `Idled` 的日志上与旧定义等价（`took_no_idled`）。不这样改，`jrun_steady` 就不再成立：没有请求级拒绝的运行上，仍可以有连接级 408 使 `Steady` 失效（`HSRefuse.done_can_pass_sent`） |
| `HSRefuse.HeadKnown` | 只约束 `Refused` 的分帧方法 | 通过 `framed` 也约束 `Idled` | 新增对连接级响应的分帧约束。`Idled` 从不按 HEAD 分帧（`idle_framed`），所以客户端在 `Idled` 的位置上发出过 HEAD 的运行不满足 `HeadKnown`。在无 `Idled` 的日志上与旧定义等价（`head_known_no_idled`） |
| `HFMulti.Framings` | 只约束 `Refused` | 也约束 `Idled` | 在无 `Idled` 的日志上与旧定义等价（`framings_no_idled`）。在有 `Idled` 的日志上更强 |
| `HSRefuse.conn_log_extra` | 超出客户端请求数的那条记录是 `Refused st m` | 是 `Idled m` | 陈述改变。原因是请求级拒绝现在只针对已开始的请求，它的位置上总有客户端的请求（`conn_asked`） |
| `HSRefuse.conn_done_cases` | 第二种情形以 `Refused` 结尾 | 以 `Idled` 结尾 | 陈述改变，原因同上 |
| `HSRefuse.ref_run` 及 HS195 的见证 | 零字节上的 400，FIN 发生在客户端结束发送之前 | 等待到期后的 `Idled` 408 | 见证改变（第 6 节）。`done_can_pass_sent`、`log_can_pass_sent`、`resp_integrity_without_steady` 的陈述不变 |

原有 HS 结论的情况分三类：

- **陈述不变、前提也不变**：`conn_log_bound`、`conn_done_bound`、`conn_done_log`、`conn_log_reading`、`conn_done_reading`，以及 `refused_*` 系列等不带上面三个前提的结论。它们针对的是全部运行，而运行的集合本身随 O44a、O44b 缩小了：对端未结束发送时的 FIN，以及零字节上的请求级拒绝，都已不再是运行。
- **陈述不变、前提变强，适用范围在有 `Idled` 的运行上缩小**：
  - 以 `NoRefusal` 为前提：`conn_log_sent`、`conn_done_sent`、`jrun_steady_run`、`jrun_steady`、`jrun_attrib`、`hs_conn_both`；
  - 以 `Framings` 为前提：`resp_attrib_steady`、`resp_stages`、`resp_group_span`，以及 `HSSpan` 的 `resp_span_agree`、`resp_span_fixed`、`resp_span_kept_agree`、`hs_conn_span`；
  - 以 `HeadKnown` 为前提：`conn_framings`、`resp_attrib_head`、`resp_stages_head`、`resp_group_span_head`、`hs_conn_answer`；
  - main 上新增的 `HSParse`：`strict_attrib_head`、`strict_attrib_no_refusal`、`resp_span_parsed`、`resp_five_stages` 以 `HeadKnown` 或 `NoRefusal` 为前提，情况相同；`HSRead.hs_span_read` 以 `HeadKnown` 为前提，也一样。这两个文件是在 HS-O44 定义修改之前写成的，本 PR 没有改动它们。

  在无 `Idled` 的运行上，这些前提与修改前相同。
- **陈述改变**：`conn_log_extra`、`conn_done_cases`，见上表。

`idle_crosses` 满足 `Steady` 与 `Framings`，所以以它们为前提的字节边界与次序结论（`resp_attrib_steady`、`resp_group_span`）在这条运行上照样成立。它们说的是客户端读出的字节与服务器写出的响应组对应，不说响应组的来源是那条请求。来源的问题留给 HS（第 4 节，`A_strict` 与 `A_exception`）。

## 8. 影响说明

| 项目 | 内容 |
| --- | --- |
| 定义变化 | 第 1 节：`SS_incomplete`、`RefusedAt`、`entry`、`Ends`、`Replied`、`JStep`、`Framings` |
| 依赖影响 | HF：28 个文件重新编译，陈述变化见第 5 节与第 9 节；IV：`NgxTwoSafe` 的 `Client` 与 `joint` 补上 FIN 前提（第 10 节）；HS：`HSJoint`、`HSAnswer`、`HSRefuse` 的定义与结论修改，适用范围的变化见第 7 节，冻结文本不变；IV-VI-B 的 `implementations/lifecycle/NgxTwoHF.v`、`HFWit.v` 只用到 `Took` 与 `W_take`，本地未编译，由 GitHub 检查 |
| 适用范围 | HTTP/1.1 单连接；代理的两条连接沿用 HF-III-F |
| 回归结果 | `check-hf` 2410 条，`check-hs` 685 条，`check-iv-life` 248 条，全部闭合 |

**合法性。** 新的约束只排除规范不允许的行为：对端未结束发送时的 FIN（RFC 9293 §3.6），以及零字节上的 400（RFC 9112 §8 只针对不完整的消息）。空闲连接上的 408（RFC 9110 §15.5.9）、半关闭、`ELost` 和两端的主动关闭都保留。§9.5 的竞争仍可达（`idle_crosses`）。

**充分性。** 连接级 408 的来源、写出、接收、归属与终止都有独立的记录与结论（第 4 节）。请求级与连接级记录分开计数（`conn_log_split`）。没有为 HS 预先选定 \(A_{\mathrm{strict}}\) 或 \(A_{\mathrm{exception}}\)。

**可组合性。** 按工程规则检查了上一层合规前提的继承情况。`trip_conn` 与 `acts_run` 新增的前提都是 O44 的条件本身，不是为了让证明通过而收窄执行域。HF-III-E、HF-III-F 建立在 `XStep` 上，不经过 `JStep`，陈述不变，只重新编译。

## 9. 首轮评审的整改（HF-F88–F90）

**HF-F88：区分决定关闭、写完响应与实际关闭。** 原来 `idled_closes` 的结论允许 `WSwitched`。现在证明了 `Idled` 的 408 不会导致协议切换：它不是 101，也不按 CONNECT 分帧（`HFServerConn.idled_no_tunnel`）。所以 `idled_closes` 的结论去掉了 `WSwitched` 分支，并且在任何时刻都有 `s_write s <> WSwitched`。三个阶段在模型中分别是三个状态：

| 阶段 | 状态 | 证明 |
| --- | --- | --- |
| 决定关闭 | 记下 `Idled` 时，`s_mode = Halted`，且 `s_due = true` | `idled_closes`、`IdleInv` |
| 写完响应 | 答复之后 `Closing`：`WLast`，然后是 `WShut` 或 `WGone`；`s_left = []` 时字节已全部写出 | `idled_closes`，`idle_crosses`（`WLast`、`s_left = []`） |
| 实际关闭 | `W_shut` 之后为 `WShut`；客户端随后看到服务器的 FIN，这合乎 `FinFrom` | `idle_shut`（`WShut`、`c_end = EFin`） |

`idle_crosses` 保留原样，只多给出 `s_left = []` 与 `c_end = EOpen` 两个分量，供 `idle_shut` 接续使用。`idle_shut` 在同一条运行之后加两步：服务器执行 `W_shut`，然后客户端收到 FIN。运行仍满足 `Steady` 与 `Framings`。这里没有引入无限运行或公平性。

**HF-F89：统一判定时刻。** 复核可达执行之后，确认原定义有这个缺口。`RefusedAt` 的前缀 `u` 可以是单个 CR，它满足 `ReqBegun`，对它的判断又可以取任意的 `e`（`SS_incomplete`）。而 `MayRefuse` 在当前输入 `[CR; LF]` 上允许 408（`SS_refuse`）。所以遵守 SHOULD 的服务器在只收到一个空行时，可以记下一条请求级的 `Refused 408`。现在 `MayRefuse` 明确要求当前输入满足 `ReqBegun`。由此得到三条性质：

| 性质 | 证明 |
| --- | --- |
| 记下请求级 `Refused` 的那一步，当前输入已开始请求 | `HFServerConn.refused_begun` |
| 零字节，以及 SHOULD 级下只有一个 CRLF 时，都不能记下新的 `Refused` | `HFServerConn.refused_idle` |
| 已作出的拒绝不被后到的字节改变：到达不改日志，而在一部分字节上允许的拒绝，在更多字节上仍允许 | `HFServerConn.arrive_log`、`HFSeq.refused_at_more` |

这个修改不收窄规范允许的行为。在当前输入是被忽略的空行时，服务器仍然可以回答 408，只是要记为连接级的 `Idled`（第 3 节）。CR 之后、LF 之前作出的决定仍然是请求级拒绝。这是 §2.2 对空行的读法：CR 本身还不是空行。

**HF-F90：HS 的语义变化。** 见第 7 节的影响表与三条等价引理。

## 10. 合入 main 后 IV 文件的兼容修改

main 上新增的 `implementations/lifecycle/NgxTwoSafe.v`（IV281–IV288）用 `lift_client`、`lift_server` 把客户端运行和 nginx 的服务器运行拼成一条联合运行（`joint`）。O44a 之后这一拼法需要 FIN 的依据。原来的 `joint` 对任意客户端运行成立，其中也包括客户端在服务器关闭写方向之前就看到 FIN 的运行，以及服务器在客户端结束发送之前就看到 FIN 的运行。这两种正是 O44a 排除的执行。所以只改了两处，IV 的安全结论陈述不变：

| 项目 | 修改 | 对适用范围的影响 |
| --- | --- | --- |
| `NgxTwoSafe.Client`（IV281） | 另要求 `c_end k <> EFin`：客户端没有看到服务器的 FIN。连接丢失（`ELost`）不排除 | 只排除 O44a 之后不可能拼入联合运行的客户端；`client_two` 与 `SafeWit` 的客户端都满足 |
| `NgxTwoSafe.joint`（IV283） | 另要求 `s_end h <> EFin` | `ngx_two_safe` 由 `TwoTaken` 的 `tt_quiet`（`s_end h = EOpen`）给出，陈述不变 |

`ngx_two_safe`、`ngx_two_safe_drained`、`accepted_written` 与 `SafeWit` 的陈述都不变。这些修改需要 IV 线确认。
