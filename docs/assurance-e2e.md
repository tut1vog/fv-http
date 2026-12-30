# 端到端可信假设审计（I05）

本文是 Protocol Instantiation & Refinement 阶段第 I05 项。基线是一致性基础理论的冻结版本 `158dffe`，加上本阶段 I01–I04 的实例化文件（`theories/InstH1.v`、`InstIdent.v`、`InstQpack.v`、`InstGrpc.v`）。

目的只有一个：对每一条顶层定理，把它的依赖拆成三类，逐条写明，回答「整个项目到底证明了什么，哪些结论还靠 Profile、外部解析器或转发行为假设」。

本项目只做形式化证明和模型中的见证，不在真实软件或真实环境中复现。下文「外部实现假设」一列是结论推到真实程序时需要的条件，本仓库不对它们做实测。

## 0. 三类依赖

| 记号 | 含义 | 由什么保证 |
| --- | --- | --- |
| **P** 形式化证明 | 定理本身与它传递依赖的引理 | Rocq 内核；`Print Assumptions` 为 closed（`scripts/check-e2e.sh`、`scripts/check-assumptions.sh`） |
| **M** 模型前提 | 定理陈述里的假设：写出类、可达关系、读者模型、对应关系、配置参数。它们是 Rocq 命题，但定理不证明它们对某个具体输入成立 | 部分由别的定理对具体模型给出（表中「已对模型给出」）；其余是使用定理时要另外满足的条件 |
| **X** 外部实现假设 | 模型与真实代码、真实部署之间的关系：模型是否过近似实现、配置是否一致、实现是否按模型命名流 | **不由内核保证**；证据等级沿用 [`assurance.md`](assurance.md) 第 4 节的 L1–L4 |

M 与 X 的界线：M 是「定理在什么条件下成立」，可以在 Rocq 里陈述；X 是「真实系统是否满足这些条件」，只能靠代码层证明（L4）、全称精化（L3）、实测（L2）或读源码（L1）。

### 0.1 机械检查

- `scripts/e2e-manifest.txt` 列出本文审计的 254 条顶层定理，`docs/e2e-statements.txt` 是 Rocq 对它们打印出的完整陈述；
- `scripts/e2e-definitions.txt` 列出这些定理所谈论的 162 个关键定义（写出类 `ReqFwd.qw_ok`，改写 `InstH1.W_h1`，`CompSpec.Full`、`CompSpec.Identity`、`CompSpec.same_meaning`、`CompSpec.prefix_by`、`CompSpec.IdPreserving`，生成器 `CompIdent.Gen`，`CompCompose.Relay`，`CompTrace.Reach`，可达关系 `InstIdent.H2Reach`、`InstIdent.QReach` 及其事件函数 `InstIdent.opened_by`、`InstIdent.ended_by`、`InstIdent.hb_next`、`InstIdent.reset_by`、`InstIdent.ready`、`InstIdent.committed_by`，执行历史 `InstQpack.HRun` 与 `InstQpack.ArrivalCorrespondence`，H1 读写 `InstH1.h1_lreq_of`、`InstH1.h1_read`、`InstH1.h1_sent`，gRPC 消息域 `InstGrpc.msgs_on`、`InstGrpc.obs_msgs` 与消息边界 `InstGrpc.msg_ends`、`InstGrpc.msg_lreqs`，HTTP/3 提交与接受 `InstIdent.HeaderDecided`、`InstIdent.HeaderAccepted`、`InstIdent.MessageDecided`、`InstIdent.RequestAccepted`、`InstIdent.commit_ok`、`InstIdent.H3X`，带写出的运行 `DownOrder.H3XF`、`DownOrder.H2ReachF` 与 nginx 的 H3 翻译 `DownOrder.ngx_h3_fwd`，独立调度 `DownOrder.QSched`，端到端身份映射 `E2E.HopM`、`E2E.chain_map`、`E2E.EndToEndId`，生命周期 `E2E.ProvisionalSuffix`、`E2E.Erases`，具体的 QPACK 前缀解析器 `H3Live.qprefix_parse`，RFC 9204 附录 A 的静态表 `QpackStatic.qpack_static`，轨迹精化的读者关系 `TraceRefine.RefinesClose` 与状态关系 `TraceRefine.StRel`，可执行语义的规范关闭标志 `CloseExec.close_of`，中间件的读写系统 `Middle.RReach` 与 nginx 的读入转发循环 `Middle.ngx_relay`，nginx 作为整条请求读者 `NgxFull.ngx_full_mr` 及其与写出请求的关系 `NgxFull.R_ngx`、改写 `NgxFull.W_ngx`、保留的字段名 `NgxFull.N_ngx`，带关闭标志的 nginx 中继 `RelayClose.ngx_relay_close`，与 `req_sim` 相容的观察 `TraceFull.ReqSimCompat`，「name: value」字节上的发送方逻辑请求 `SpFull.h1_sent_sp`，nginx 的转发策略关系 `NgxPolicy.NgxPolicy`、它转发的读入 `NgxPolicy.ngx_reads_close` 与带提前关闭的整条请求读者 `NgxPolicy.ngx_full_mr_close`，端到端关系 `NgxE2E.R_e2e`、改写 `NgxE2E.W_e2e` 与共同观察范围 `NgxE2E.N_e2e`，HAProxy 作为整条请求读者 `HapFull.hap_full_mr`、其关系 `HapFull.R_hap`、保留的字段名 `HapFull.keep_hap` 与 `HapFull.N_hap`，任意后端的链关系 `ScopeCompose.R_chain`、后端保持的维度 `ScopeCompose.BackSem` 与组合观察范围 `ScopeCompose.N_chain`，带附加关闭策略的读者 `ClosePolicy.with_close` 与 nginx 的实例 `ClosePolicy.ngx_close_mr`，五条安全性质 `Security.BoundaryI`、`Security.RequestI`、`Security.OriginI`、`Security.OrderI`、`Security.ConnI`，nginx 实际关闭读者上的逻辑请求 `SecTight.ngx_read_close`，联合系统的转发 `ChainTrace.fwd_of`、联合步 `ChainTrace.JStep`、可达 `ChainTrace.JReach`、中间关系 `ChainTrace.Mid` 与联合不变式 `ChainTrace.JInv`，nginx 写出与提交的对应 `ChainBatch.Fwd` 与批处理链 `ChainBatch.chain_batch`，可执行的单跳步 `ChainRun.step_fn`、联合步 `ChainRun.jstep_fn` 与运行 `ChainRun.jrun`，连接生命周期的列表形式 `SecLattice.CloseL`，链的统一观察对象 `SecObs.cobs` 及其上的五个谓词 `SecObs.BoundaryO`、`SecObs.RequestO`、`SecObs.OriginO`、`SecObs.OrderO`、`SecObs.ConnO` 与合取 `SecObs.Secure`，nginx 关闭位置 `SecObs.close_at` 与链模型的观察 `SecObs.obs_chain`，nginx 在联合轨迹中自己的来源记录 `ChainOrigin.j_mid`，转发到第一个策略检查失败为止 `ChainRelay.take_ok`，RFC 接收方从放宽写出类读到的请求 `H2Chain.qw_full_ws`，nginx 的 HTTP/2 翻译 `H2Chain.h2tr`、它在流上接受的请求 `H2Chain.h2_req` 与跨协议关系 `H2Chain.R_h2`，HTTP/2 联合系统 `H2Chain.HStep`、`H2Chain.HReach`，HTTP/3 单步 `H3Chain.H3S`、联合系统 `H3Chain.J3Step`、`H3Chain.J3Reach` 与流上接受的请求 `H3Chain.H3Req`，HTTP/2 流的输入 `H2Chain.sin`、帧对输入的作用 `H2Chain.in_frame` 与其折叠 `H2Chain.in_run`，本次运行写出的 target 条件 `H2Chain.rt_ok`，跨协议来源一致 `CrossOrigin.OriginAgree`，三种前端共用的安全陈述 `XSpec.XSecure`，HTTP/2 的两种接受 `H2Accept.H2ImplementationAccepted`、`H2Accept.H2RFCMessageAccepted` 与兼容条件 `H2Accept.H2Compat`，HTTP/3 字段节绑定 `H3Bound.QSectionBound` 及受限执行 `H3Bound.H3SB`、`H3Bound.J3ReachB`，RFC 取值 `H3Bound.reject_rfc`、`H3Bound.t0_rfc`，组合规格 `ChainSecure.ChainSecure`、`ChainSecure.BoundaryHop`、`ChainSecure.ChainSecure1`、`ChainSecure.ChainSecure2`、`ChainSecure.ChainSecure3`，非平凡性 `Sat.NonTrivial1`、`Sat.NonTrivial2`、`Sat.NonTrivial3`，被拒帧保留的块拼装 `H2Chain.keep_blk`，HTTP/1.1 生命周期 `ChainSecure.LifecycleSecure1`，HTTP/3 字段节绑定的结论 `ChainSecure.FieldsBound3`，帧拼装单元的独立语义 `H2Glue.u_step`、`H2Glue.u_run`，比较关系 `H2Glue.Rf`、`H2Glue.fields_eq`，以及 Z06 对被拒帧的旧读法 `H2Glue.in_run_z06`，提前转发的单跳轨迹 `StreamTrace.TStep`、`StreamTrace.TReach`，nginx 对未结束流的写出 `H2Early.ew_of`、`H2Early.pend`，提前转发的 HTTP/2 联合系统 `H2Early.EStep`、`H2Early.EReach` 与其不变式 `H2Early.EI`，HTTP/3 流上已到达的首部块与 DATA `H3Early.view`、nginx 的写出 `H3Early.ew3`，提前转发的 HTTP/3 联合系统 `H3Early.QStep`、`H3Early.QReach`、不变式 `H3Early.QI` 与完成流的条件 `H3Early.done_ok`），`docs/e2e-definitions.txt` 是 Rocq 对它们打印出的定义体；
- 本文末尾的「指纹」表是每条陈述、每个定义体的 sha256 前 12 位，由脚本生成。

`scripts/check-e2e.sh`（CI 中运行）机械保证的只有以下几件事：

1. 每条清单定理、每个清单定义都在本文正文出现（按名字；自动生成的指纹表不算，删掉正文里的名字就会失败）；
2. 每条清单定理都不依赖公理；
3. 当前陈述与 `e2e-statements.txt` 逐字一致（加减一个前提就失败）；
4. 清单定义的当前定义体与 `e2e-definitions.txt` 逐字一致（改动 `qw_ok`、`W_h1`、`Full`、`Identity`、`H2Reach`、`QReach`、`ArrivalCorrespondence`、`Relay` 等的内部就失败）；
5. 本文的指纹表是当前的（所以任何上述变化也会在本文本身产生 diff）。

它**不**检查的：未列入清单的定义（包括清单定义所用的下层定义）内部的变化；本文各行的文字是否仍然准确描述定理。后者靠评审：`--update` 生成的 diff 列出变了的陈述与定义，评审者据此改对应的行。
- I01–I04 与第八轮新增的引理与定理在 `scripts/check-assumptions.sh` 的 instantiation 块中逐条 `Print Assumptions`。

## 1. 一条请求经过的层，与覆盖它们的定理

```
客户端 ──H1/H2/H3──▶ 前端 ──(HPACK/QPACK)──▶ 降级/转发写出 ──H1──▶ [中间跳 …] ──H1──▶ 后端解析 ──▶ 应用（gRPC）
          E5 身份          E6 QPACK              E4 实现配对         E3 两跳链         E1/E2 单跳        E7 gRPC
```

| 层 | 这一层要回答的问题 | 顶层定理（行号见第 2 节） |
| --- | --- | --- |
| H2/H3 流身份 | 协议栈给出的请求身份是否满足 `Gen` 的要求（唯一、先开后交、任意顺序提交） | E5 |
| QPACK 字段节 | 解码结果是否属于请求流携带的那个字段节，按哪张表解析、哪张表解码 | E6 |
| 降级与转发写出 | 前端写给 H1 后端的字节，后端按位置读回的是不是前端转发的请求 | E4 |
| H1 单跳 | 后端提交的逻辑请求在全部观察维度上是不是前端提交的前缀 | E1、E2 |
| H1 多跳 | 中间件按序转发时，末端是否仍是首端的前缀 | E3 |
| gRPC | HTTP 请求、RPC 调用、消息三种身份是否分开且各自保持 | E7 |

## 2. 顶层定理逐条

### E1 H1 单跳：完整逻辑请求（I01）

**定理**：`InstH1.h1_full`、`InstH1.h1_full_parts`、`InstH1.h1_full_indep`、`InstH1.h1_identity_origin`。

**结论**：对任意 RFC profile `q`，后端从整个载体读出的逻辑请求序列，是前端提交序列的 `CompSpec.Full` 前缀。观察维度是身份 `IdH1 conn i`、来源、边界（载体偏移）、内容（方法、target、版本、解码后内容）、权威（Host 字段值）、全部头部与 trailer 字段（按名字）；允许的改写只有字段值里 SP 串的长度（`W_h1`）。`h1_full_parts` 拆成 `Boundary`、`Content`、`Authority`、`Field`、`Identity`、`Order`、`Cardinality` 七条。

| 类别 | 内容 |
| --- | --- |
| P | `ReqFwd.qser_roundtrip`（strict 读回写出的整条请求）；`Main.spec_complete` 与 `Mono.Req_mono`（推到任意 profile，读法只差 `SpRun.req_sim`）；`SpRun.field_values_sim`；`InstH1.hop_safe_ends`（带边界的单跳定理）；`CompSpec.full_iff`、`semantic_iff` |
| M | `Forall ReqFwd.qw_ok ws`：每个写出都是 `qser` 形式，方法、target、字段在 strict 文法里，Host 恰好一个，帧字段与 `qfr` 一致，不是 CONNECT。后端是 `Exec.spec q`（任一 `Profile`）。`h1_full` 里两端从同一张表 `orgs` 取来源，来源相等是位置归属的构造性结果，不是两份独立记录的一致。`h1_full_indep` 把两份记录分开（前端 `orgsF`、后端 `orgsB`，后端的来源取自它自己的连接表、PROXY 头或客户端证书）：两份记录在后端读到的每个位置上一致时 `Full` 成立；`h1_identity_origin` 给出反方向，`Identity` 成立就迫使它们一致，`h1_origin_mismatch` 是不一致时 `Identity` 失败的实例。H1 不重排，位置映射 μ 是恒等，`Origin_B(i) = Origin_F(μ(i))` 在这里就是 `orgsB i = orgsF i`；多路复用跳上的 μ 是 `CompIdent` 的身份映射。所以「来源保持」是两份记录之间的前提，线上字节不提供它。观察维度不含关闭标志、不同名字段之间的相对顺序、字段名大小写、chunk 扩展（`InstH1.v` 文件头） |
| X | 真实前端写出的字节是某组 `qw_ok` 写出的 `qw_bytes`（写出器过近似）。真实后端的读法等于某个 profile 的 `spec`（规约层证据，见 `assurance.md` 第 4 节第一、二行）。前端与后端各自记录的来源在每个位置上一致（A13） |

**非空**：`InstH1.h1_full_live` 给出 HAProxy 转发的两条具体请求（GET、带内容的 POST，各带 `Host: a`），前提成立，strict 后端读出整个序列，Host 值与边界都对上，不是空前缀。

**边界**：实现后端（nginx、HAProxy、llhttp 等）的一致定理只覆盖（方法, target, 内容），所以 `Authority`、`Field` 两个维度目前只对 RFC 后端成立；nginx 默认配置真实写出的字节是 `qw_bytes_sp`（每个字段值前多一个 SP），`ReqFwdSp` 只对（方法, target, 内容）证明了它，完整维度在 `qw_bytes_sp` 上的版本还没有。

### E2 H1 单跳：任意时刻、任意交错

**定理**：`InstH1.h1_trace_semantic`、`CompInst.h1_trace_safe`、`CompInst.ngx_trace_safe`。

**结论**：在 `CompTrace` 的执行系统中，每个可达状态上后端已提交的请求都是前端已提交请求的前缀；`h1_trace_semantic` 在除边界外的全部维度上（`Semantic`），另两条在（方法, target, 内容）上；连接未关闭时后端恰好停在最后一个已提交请求之后。

| 类别 | 内容 |
| --- | --- |
| P | `CompTrace.trace_prefix`、`trace_boundary`；各读者的 `faithful_tr` 与 `accept_stable`（`Prefix.spec_prefix_accept`、`NgxNgx.ngx_req_ext`） |
| M | `CompTrace.Reach`：一条连接、一个前端、一个后端；交付与读取任意交错；前端中止一个写出后关闭连接（`EAbort`，没有它结论不成立：`CompTrace.abort_reuse_breaks`）；后端在 `MMore` 时只等待；写出类 `qw_ok` |
| X | 实现中止写出后确实关闭连接、不在同一连接上继续写；实现的增量读取满足 `accept_stable`（nginx 有 `ngx_rd_prefix` 的证明，其余实现只按一次读完建模，`assurance.md` 第 4 节共同假设）；nginx 函数模型等于代码（解析器 L4） |

**边界**：轨迹层的后端不记录每个请求结束时的位置，所以轨迹层给的是 `Semantic` 加「当前位置」不变量，逐请求的边界相等由整段读取的 `h1_full` 给出。

### E3 H1 两跳链

**定理**：`CompInst.h1_chain_ngx_hap`。

| 类别 | 内容 |
| --- | --- |
| P | `CompCompose.safe_trans`；两跳各自的 `pair_step_is_hop_safe` |
| M | `Forall qw_ok ws1`、`Forall qw_ok ws2`；`Relay`：中间件 B 写出的请求序列（在（方法, target, 内容）上）就是它从第一跳读到的序列，按顺序 |
| X | nginx 的转发行为满足 `Relay`：在模型中已证（U2，E15：`Middle.ngx_relay_relay`，并由 `Middle.ngx_hap_chain_relay` 去掉这一前提）。剩下的是实现层的循环对应：nginx 按 `Middle.ngx_relay` 的方式逐个读入（`ngx_req`）并按读入顺序调用 `ngx_http_proxy_create_request`（写出器 `Pair.ngx_fwd` 有 VST 桥接，循环本身没有）；以及部署层：每个读入的请求都写到同一条上游连接（与 X8 同类） |

### E4 实现配对：nginx 真实写出字节、H2 降级

**定理**：`ReqFwdSp.pair_ngx_hap_sp`、`NgxH2Pair.pair_v2_ngx_hap`。

| 类别 | 内容 |
| --- | --- |
| P | `ReqFwdSp.faithful_sp_hap`；`ReqFwdDev.be_stream_prefix_on`；`NgxH2Pair.ngx_v2_front_ws`；C 层：`BridgeProxyRequest.create_request_bridge`（`implementations/nginx/proofs/` 的 VST 证明，CI 的 `nginx-vst` 任务） |
| M | `Forall Pair.ngx_front ws`（nginx 前端写出类）；`NgxH2Pair.sec_ok sec`（HPACK 解码后字段节到伪首部的切分满足的条件）与 `Forall (ngx_v2_front sec) ws` |
| X | 见 `assurance.md` 第 4 节「nginx → nginx / HAProxy / RFC 后端」「H2/H3 → H1 降级」两行：默认配置下 nginx 写出器 L4、HAProxy 后端 L3；H2 降级写出器 `ngx_v2_fwd` 只读源码（L1）；HPACK 解码正确 |

### E5 多路复用身份：从协议状态机推出 `Gen`（I02，第八轮 P01 修订）

**定理**：`InstIdent.h2_reach_gen`、`InstIdent.h2_committed_opened_ended`、`InstIdent.h2_commit_step`、`InstIdent.h3_reach_gen`、`InstIdent.h3_committed_complete`、`InstIdent.h3x_reach_gen`、`InstIdent.h3x_commit_accepted`、`InstIdent.h3x_commit_header`、`InstIdent.h3_header_decided_not_accepted`、`InstIdent.commit_any_order_gen`、`CompMux.mux_safe`、`CompMux.h3_downgrade_id`。

**三个事件分开**：开流（StreamOpened）、传输层结束（TransportEnded）、请求提交（RequestCommitted）。上一版把 H2 的远端半关闭、H3 的 FIN 直接当作提交，这不对：RFC 9113 §6.2 允许 HEADERS 带 END_STREAM 但不带 END_HEADERS，后面的 CONTINUATION 仍属于同一字段块；RFC 9000 §3.2 把 Recv、Size Known、Data Recvd、Data Read 分开，FIN 只是 Size Known，而且 HTTP/3 解析与 QPACK 解码可能还没决定。

**结论（H2）**：`H2Reach c al en hb rs cm` 跟踪 `H2State.conn_recv` 从空连接出发的运行：`al` 开流（HEADERS 让流离开 idle），`en` 远端半流由 END_STREAM 结束（`ended_by`，不含 RST_STREAM），`hb` 字段块未完成的流（无 END_HEADERS 的 HEADERS 打开、带 END_HEADERS 的 CONTINUATION 关闭，`hb_next`），`rs` 被重置的流（对端 RST_STREAM 或本端流错误，`reset_by`），`cm` 已提交的请求（`committed_by`）。提交要求：流已开、字段块完整、未重置、未提交过；store-and-forward 档（`early = false`）还要求远端半流已结束，early-forwarding 档（`early = true`）字段块完整即提交。每次运行都是 `Gen` 的运行（`h2_reach_gen`），所以 `Committed ⇒ Opened`，store-and-forward 下还有 `Committed ⇒ TransportEnded`（`h2_committed_opened_ended`）；`h2_commit_step` 说明一次提交步知道什么（字段块完整、未重置），`h2_commit_when_complete` 是它在 store-and-forward 下的逆。计算见证：END_STREAM 先于 END_HEADERS 时传输层结束但不提交，结束字段块的 CONTINUATION 才提交（`h2_continuation_delays_commit`；trailer 同样，`h2_trailers_delay_commit`）；被重置的流不提交（`h2_reset_not_committed`）；early 档的提交点（`h2_early_commit`）；乱序提交（`h2_out_of_order`）。

**结论（H3）**：`QReach n sk dr cm` 按 RFC 9000 §3.2 隐式开流（`h3_opened n`）、§4.6 流上限；FIN 把流放入 Size Known（`sk`），全部数据到齐进入 Data Recvd（`dr`），提交要求流已开、HTTP/3 + QPACK 层已决定（参数 `decided`），store-and-forward 档还要求 Data Recvd。`h3_committed_complete`：`Committed ⇒ Opened ∧ DecoderDecided`，store-and-forward 下还有 `∧ DataRecvd ∧ SizeKnown`；`h3_fin_not_commit`：FIN 不提交；`h3_undecided_never_committed`：未决定的流永不提交。这里的 `decided` 是一个固定谓词参数，`h3_committed_complete` 中的「complete」只表示满足这个参数化的提交条件。

**第九轮（Q01、Q02）：提交绑定到提交时刻的接受。** `h3_decided_at`（第一个字段节不再 blocked）只是「首部已决定」，`QdErr` 也满足它：`h3_header_decided_not_accepted` 在 `QpackH3.bytes_binding_conflates` 的可达连接上给出流 4 首部已决定但解码错误、不可能被接受。现在分开四个谓词，每个都取在某个 QPACK 连接状态 `c` 上：`HeaderDecided`（首部有结果，含错误）、`HeaderAccepted`（首部 `QdOk`）、`MessageDecided`（整条结束了的流在 `h3_outcome_q` 下不是 blocked，含 trailer 与消息检查）、`RequestAccepted`（结果是 `OAccept q`）；`request_accepted_parts`：接受 ⇒ 消息已决定 ∧ 首部已接受。`H3X` 把传输事件、请求流字节与 QPACK 解码器连接（`QpackH3.qc_step`）放进同一次执行，提交只看**当时**的连接状态与**当时**的字节（`commit_ok`）：store-and-forward 要求 Data Recvd 且 `RequestAccepted`，early-forwarding 要求 `HeaderAccepted`；每次提交连同当时的状态与字节记入日志。`h3x_qreach` / `h3x_reach_gen`：`H3X` 的运行是 `QReach`（因而 `Gen`）的运行。`h3x_commit_accepted`：store-and-forward 下 Committed(s) ⇒ Opened(s) ∧ DataRecvd(s) ∧ 在提交时刻的状态上 `OAccept q`，且最终状态给出同一个 `q`（由 `h3_qpack_final_stable`；只有「早决定推出晚状态一致」这一方向，晚状态从不用来解释早提交）。`h3x_commit_header`：early-forwarding 下首部在提交时刻已接受且之后保持；消息其余部分（trailer、消息检查）仍可能失败，转发方此时怎么做（重置已转发的流）不在模型里。`h3x_decode_error_never_committed`：首部在当前状态上解码错误的流两档都不提交（评审 R01 之前前提是「在所有状态上都错误」，初始状态上不可满足；现在的前提由 `h3x_decode_error_live` 在可达运行上满足）。`h3x_live`：一次 store-and-forward 提交的具体运行（静态表含 `plain_get_accepted` 的四个伪首部）。

`commit_any_order_gen` 让每个提交的请求带各自的内容、来源、边界与字段。

| 类别 | 内容 |
| --- | --- |
| P | `H2State.conn_recv`、`open_check`（§5.1.1 流号递增与奇偶）、`continuation_no_transition`；`InstIdent.conn_recv_shape`、`recv_rended_mono`、`h2_inv`、`ready_spec`、`h3_inv`；`CompIdent.gen_inv` |
| M | `H2Reach`：只收帧（发送方向不在内，本地发起的流与服务器推送不在范围）；连接错误即停止；提交规则如上，档位 `early` 是参数。`QReach`：只看客户端双向流（id ≡ 0 mod 4）；「全部数据到齐」是一个事件（`QRAll`），字节级的重组与流量控制不在模型里；`decided` 是参数；绑定到 QPACK 执行状态的版本是 `H3X`（第九轮），提交条件取当时的连接状态。`mux_safe` 的前提：每条流的读者 `faithful_mr`、帧序列 `framed`、流号不重复 |
| X | 真实 HTTP/2、HTTP/3 栈按 `conn_recv`、`QReach` 的规则命名、结束并重置流；代理的提交点与所声明的档位一致（store-and-forward 或 early-forwarding，两档分别有定理）；QUIC 的 Size Known / Data Recvd 判断正确；实现只在请求被接受（store-and-forward）或首部被接受（early-forwarding）后提交，且依据的是当时的解码状态；early-forwarding 的实现在消息后续失败时重置已转发的流 |

### E6 QPACK：到达、解码、当前三张表（I03）

**定理**：`QpackH3.h3_qpack_decides`、`InstQpack.dq_conn_sound_arrival`。

**结论**：解码器连接的每次运行都有执行历史（`InstQpack.HRun`：每个事件当时生效的表 `H`，每个字段节到达时的表 `A`；`qc_run_hrun` 说明任何 `qc_run` 都有历史）。当请求流在（流号, 序号）上的字节按**到达时的表**解析为登记的字段节时，HTTP/3 读到的非阻塞结果是这个字段节在**同一历史中**某张表 `td` 上的解码，且 T_arrival ⊑ T_decode ⊑ T_current。三张表可以两两不同，用到达时的表解码会得到不同结果（`three_tables_differ`）。表相关的那一半解析器（Required Insert Count 与 Base，RFC 9204 §4.5.1）有 Rocq 实现 `qsec_of_raw`，只读最大容量与插入数（`qsec_of_raw_dims`），同一前缀在不同插入数下得到不同 RIC（`raw_depends_on_arrival`）。

| 类别 | 内容 |
| --- | --- |
| P | `QpackH3.qc_run_inv`、`qc_tags_unique`、`deliver_ok`；`InstQpack.hrun_inv`、`arrival_functional`、`hrun_qc_run`、`qc_run_hrun` |
| M | `HRun`（`QpackH3.qconn` 模型：字段节在交付时按当时的表解码一次并保存，RIC 在到达时解码一次，确认在交付时发出）；`ArrivalCorrespondence secof`：请求流第 `ord` 个字段节的字节在到达表上解析为登记的那个字段节；`h3_qpack_decides` 另要求本流的字段节已全部到达、所需插入已发生 |
| X | `secof_at rawof` 中的 `rawof`（前缀整数、字符串字面量、Huffman，RFC 9204 §4.1，与表无关）没有 Rocq 实现，只由 `validation/xcheck` 的 `parse_qsec` 驱动对照独立用例；真实解码器只在到达时解析前缀、只解码一次；静态表 `sget` 是参数（RFC 9204 附录 A 的具体内容不在定理里） |

### E7 gRPC：HTTP 请求、RPC 调用、消息三种身份（I04）

**定理**：`Grpc.grpc_server_st_profile_free`、`InstGrpc.grpc_proxy_msg_id_space`、`InstGrpc.grpc_proxy_obs_msg_ids`、`InstGrpc.grpc_msgs_full`、`InstGrpc.grpc_msg_ends_body`。

**结论**：一个调用的 HTTP 身份 `IdH2 conn sid`、调用身份（逐跳的流）与消息身份 `IdGrpc conn sid i` 两两不同，每个消息身份投影回它的调用（`grpc_ids_distinct`）；任意交错下按流内顺序提交消息是 `Gen` 的运行，第 k 条消息得到 `IdGrpc conn s k`（`grpc_msgs_gen`、`grpc_msgs_ids`）；消息的身份与内容只由调用的内容字节决定，与 DATA 帧切分无关（`grpc_msgs_rechunk`、`grpc_msgs_full`，一帧两条消息、一条消息三帧：`grpc_frame_not_message`）；代理与消息身份分两个域（第八轮 P03）：在**潜在消息身份空间** `msgs_on dom`（调用在 `dom` 中的每个 `IdGrpc c s k`，不论这条调用是否真的发了第 k 条消息）上，代理保持消息身份当且仅当它对调用的流映射是单射（`grpc_proxy_msg_id_space`，反方向用的是潜在消息 k = 0）；在**实际观测到的消息** `obs_msgs dom nm`（`k < nm (c, s)`，`nm` 是每个调用实际携带的消息数）上，单射推出消息身份保持（`grpc_proxy_obs_msg_ids`），反方向不成立：没有消息的调用可以与别的调用并到同一上游流而不产生任何观测到的冲突（`grpc_obs_converse_fails`），每个调用至少一条消息时等价恢复（`grpc_obs_iff`）；两调用并到一条上游流的反例 `grpc_merge_breaks`。消息层逻辑请求的 `lr_end` 是调用内容中的字节偏移（`InstGrpc.msg_ends`：每条消息 5 字节前缀加载荷之后的位置，与 H1 的 `lr_end` 同一单位），最后一条消息的结束位置等于消息体长度（`grpc_msg_ends_body`；`Grpc.ex_body` 的两条消息结束于 7 与 12，`grpc_msg_ends_ex`）；内容完全相同的两个调用身份不同（`grpc_same_content_distinct`）。

| 类别 | 内容 |
| --- | --- |
| P | `Hpack.pipeline_st_profile_free`；`Grpc.feed_concat`、`gdecode_limit_irrelevant`、`grpc_read_req_limit_free`；`InstGrpc.grpc_msgs_gen`、`commit_msgs_ids` |
| M | 调用的读法是 `Grpc.grpc_read_req`（每个 HTTP/2 流至多一个调用）；消息按流内顺序提交；`grpc_proxy_obs_msg_ids` 的前提是「代理的流映射 `f` 在调用上单射」，这是待满足的前提，不是对某个代理的证明；`nm` 是观测到的消息数，由读者给出 |
| X | 真实 gRPC 库按 `grpc_read_req` 读调用（payload 不解析 Protocol Buffers，`grpc-timeout` 等是普通元数据，见 `Grpc.v` 文件头）；真实 gRPC 代理（含 nginx `grpc_pass`）保持一对一流映射；客户端与服务端的 HPACK 状态从同一起点演进 |

### E8 迁移：旧结论与新规范（E01–E03）

**定理**：`Legacy.legacy_shape_obsby`、`Legacy.h1_full_legacy`、`ProfileRefine.safety_preservation`、`ProfileRefine.profile_update_keeps`。

| 类别 | 内容 |
| --- | --- |
| P | `CompObs.obs_refl`；`InstH1.h1_full`、`project_read`、`project_sent`；`CompRefine.prefix_by_trans`；`Mono.Req_mono`、`Main.spec_complete`、`Main.spec_accept` |
| M | 旧结论的形状 `Legacy.LegacyShape`；观察集 `Legacy.K_old`（身份、来源按位置，内容是 方法/target/内容 的投影）；语义精化 `ProfileRefine.RefinesBy`（观察映射 `req_sim`）；`profile_le p q` |
| X | 同 E1、E4：旧配对定理推到真实系统时的写出器与后端证据不变 |

细目见 [`legacy-proof-audit.md`](legacy-proof-audit.md)、[`profile-refinement.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/profile-refinement.md)。

### E9 跨层身份：H3 流 → 降级 → H1 位置（E04）

**定理**：`CrossId.h3x_h1_identity`、`CrossId.h3x_downgrade_id`、`CrossId.h2_downgrade_id`。

| 类别 | 内容 |
| --- | --- |
| P | `InstIdent.h3x_reach_gen`、`h2_reach_gen`、`h3x_commit_accepted`；`CompIdent.commit_once`、`committed_allocated`；`InstH1.h1_full_indep` |
| M | `InstIdent.H3X` 运行，store-and-forward 档；`Forall qw_ok ws`；`CrossId.DowngradeOrder`：前端在后端连接上的第 i 个写出是第 i 个已提交流的翻译 |
| X | 同 E5（A8）；后端来源记录与流来源一致（A13）；`DowngradeOrder` 在 E11 中对「提交即转发」的前端证明，真实前端按这个方式转发是 A14 |

`h3x_downgrade_id` 取代了 E5 表中 `CompMux.h3_downgrade_id` 在 H3 上的用法：不再需要 `NoDup sids`，读者也不再是不看 QPACK 状态的 `H3Wire.h3_requests`。

### E11 降级写出顺序 = 流提交顺序（U1）

**定理**：`DownOrder.h3xf_downgrade_order`、`DownOrder.h3xf_h1_identity`、`DownOrder.h2f_downgrade_order`、`DownOrder.h2f_h1_identity`、`DownOrder.ngx_h3_downgrade`。

| 类别 | 内容 |
| --- | --- |
| P | `DownOrder.h3xf_log`（提交日志与写出逐项对应）、`DownOrder.h3xf_h3x`、`DownOrder.h2f_h2`（去掉写出就是原来的运行）；`InstIdent.h3x_inv`；E9 的 `CrossId.h3x_h1_identity`、`CrossId.h2_downgrade_id`；`NgxH2Pair.ngx_h3_front_ws` |
| M | `DownOrder.H3XF`、`DownOrder.H2ReachF`：在 `H3X` / `H2Reach` 上加写出列表，提交一个流的那一步同时写出它的翻译，其余步骤不写；nginx 的 H3 翻译 `DownOrder.ngx_h3_fwd`（提交时的 QPACK 状态解码字段节，`NgxH3.ngx3_section`，`NgxH2Pair.ngx_v2_fwd`）与配置条件（Host 合法、`part` 切分内容） |
| X | A14：真实降级前端在提交一个流时转发它，只用一条后端连接，连接上不写别的；其余同 E9 |

`CrossId.DowngradeOrder` 从 E9 的前提变成定理：`h3xf_h1_identity` 是 `h3x_h1_identity` 去掉这个前提的版本，另外证明了每个已提交的流恰好一个写出（`length ws = length cm`）。`ngx_h3_downgrade` 说明 nginx 翻译出的写出都在 `NgxH2Pair.ngx_h3_front` 里，所以 `pair_h3_ngx_*` 适用于这条按提交顺序排好的写出序列。`DownOrder.downgrade_order_not_free` 说明前提不是空的：同样的写出换个顺序就不满足。H2 侧的运行不带字段块，翻译是连接状态上的关系，nginx 的 H2 翻译还没有接上。

### E12 评审 R01–R06 的加强版本

**定理**：`InstIdent.h3x_decode_error_never_committed`、`InstIdent.h3x_decode_error_live`、`E2E.idcorr_of_unique`、`E2E.e2e_safe_mapped`、`E2E.e2e_system_life`、`E2E.h1_chain_mapped`、`E2E.e2e_swap`、`DownOrder.qsched_fifo_order`、`DownOrder.qsched_pool_breaks`、`H3Live.h3x_live_corresp`。

| 类别 | 内容 |
| --- | --- |
| P | `InstIdent.h3x_commit_accepted`、`h3x_commit_header`、`request_accepted_parts`、`QpackH3.qc_dec_later`、`QpackH3.bytes_binding_conflates`；`CompRefine.prefix_by_trans`；`InstH1.h1_full_indep`；`CompSpec.committed_ignores_provisional`；`InstQpack.HRun` |
| M | 逐跳身份映射 `E2E.HopM` 与中间件转发记录，复合映射 `E2E.chain_map`，结论 `E2E.EndToEndId`（映射到首发送方的身份，且单射）；生命周期 `E2E.LifecycleSafe`（`E2E.Erases`：任意位置插入临时事件，加 `CloseFinal`）；独立调度 `DownOrder.QSched`；具体解析器 `H3Live.qprefix_parse`（RFC 9204 §4.5 的单字节子集） |
| X | 中间件的转发记录与它的实际行为一致（A6/U2）；真实前端的调度方式（A14）；一般的 QPACK 解析器（A9） |

`E2E.e2e_swap`：旧结论（前缀、两端唯一、`IdCorr`）对一次交换都成立，`EndToEndId` 不成立，所以加强版本严格更强。`DownOrder.qsched_pool_breaks`：任取式调度下写出顺序可以不等于提交顺序，E11 的结论只对同步转发与单个 FIFO 队列成立（`qsched_fifo_order`）。`H3Live.h3x_live_corresp` 的运行里，请求流字节中的字段节就是解码器连接登记并按到达表解析出的那个（CorrespondenceLive）；`InstIdent.h3x_live` 只证明抽象模型可满足（AbstractLive）。这两条用的是四项的人造静态表；收尾 S01、S03：`H3Live.h3x_live_rfc` 在 RFC 9204 附录 A 的静态表上给出同样带字节对应的提交（RFCReferenceLive，`:method GET`、`:scheme https`、按名引用的 `:authority`、`:path /`），`H3Live.h3x_error_rfc` 是带字节对应的解码错误见证（一个任何表都满足不了的动态引用，解码为 `QdErr`，从不提交）。静态表由 `scripts/gen-qpack-static.py` 从 nghttp3 与 ls-qpack 两份独立转写生成，两者 99 项逐项一致才输出。

### E13 轨迹精化（U5）

**定理**：`TraceRefine.trace_refines`、`TraceRefine.trace_safety_preservation`、`TraceRefine.close_matters`、`TraceRefine.h1_profile_trace_safe`。

| 类别 | 内容 |
| --- | --- |
| P | `CompTrace.trace_safe`；`ProfileRefine.stricter_close`；`ReqFwd.faithful_spec`；`Prefix.spec_prefix_accept` |
| M | 读者关系 `TraceRefine.RefinesClose`（接受时同剩余、请求按 `S` 相关、抽象关闭则具体也关闭）；状态关系 `TraceRefine.StRel`；`CompTrace` 的单连接系统 |
| X | 同 E2（A4、A5）；真实后端按 profile 读（A2、A3） |

`close_matters` 说明只看忘掉关闭标志的读者不能推出轨迹精化，所以关闭标志进入了比较。`h1_profile_trace_safe`：任何 `p ⊑ q` 的 profile 读者（关闭标志在内）在 `qw_ok` 写出下，任意交错的每个时刻都满足请求前缀（`req_sim` 后再取 方法/target/内容）与边界不变量。见 [`profile-refinement.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/profile-refinement.md) 第 5 节。

### E14 双关闭标志的 Profile 轨迹精化（U5 加强）

**定理**：`CloseExec.spec_complete_close`、`CloseExec.spec_close_agree`、`TraceRefine.profile_trace_refines_close`、`TraceRefine.h1_profile_trace_safe_close`。

| 类别 | 内容 |
| --- | --- |
| P | `Complete.exec_fuel_complete`；`Main.spec_accept`；`Mono.Req_mono`；`Client.persistent_sim`；`ProfileRefine.rfc_choice_agree`；`Sound.req_body_exec_sound`；E13 的 `trace_safety_preservation` |
| M | 规范关闭标志 `CloseExec.close_of`（分帧强制关闭或不持久）；`Spec.Req` 的关闭标志仍是非确定的，`close_of` 是它允许的最小值（`Req_close_of`、`Req_close_of_allowed`） |
| X | 同 E13 |

`spec_complete_close`：`Req p` 关联的任何请求，解析器都以同一剩余接受，请求 `req_sim` 相同，且解析器关闭时关系语义的关闭标志也为真。`spec_close_agree`：两个 profile 对同一输入都接受时关闭标志相同（不需要 `profile_le`）。所以 `profile_le p q` 时 `Stream.spec_mr p` 与 `Stream.spec_mr q` 之间是保持关闭标志相等的 `RefinesBy req_sim`，`profile_trace_refines_close` 给出两个都带关闭标志的系统之间的轨迹精化，不需要逐对证明。

### E15 中间件的读入 → 写出（U2）

**定理**：`Middle.relay_reach`、`Middle.ngx_relay_relay`、`Middle.ngx_relay_steps`、`Middle.ngx_hap_chain_relay`、`Middle.ngx_rfc_chain_relay`、`Middle.ngx_relay_part_needed`。

| 类别 | 内容 |
| --- | --- |
| P | `Pair.ngx_fwd_is_qser`（经 `ngx_front`）；`ReqFwd.pair_ngx_backend`；`ReqFwdSp.pair_ngx_hap_sp`、`pair_ngx_rfc_sp` |
| M | 中间件的读写系统 `Middle.RReach`（读一条，或在检查 `ok` 通过时转发下一条未转发的；检查失败则停在那里，不跳过）；nginx 的循环 `Middle.ngx_relay`：用 `ngx_req` 读，`ngx_fwd_ok` 通过时用 `Pair.ngx_fwd` 写，`Transfer-Encoding` 出现即按 chunked 读入；分块函数 `part` 满足 `concat (part b) = b`；前端写出 `Forall qw_ok ws1` |
| X | 实现循环对应（见 E3 的 X 行）；A1、A2 同 E4 |

`relay_reach`：读与转发任意交错时，每个时刻写出的都是读入的一个前缀经 `fwd`，按顺序，所以 `Relay` 在每个时刻成立。`ngx_relay_steps` 说明 `ngx_relay` 是这个系统的一次运行。`ngx_hap_chain_relay`、`ngx_rfc_chain_relay`：前端 → nginx → HAProxy 或任何 RFC profile，后端读到的是前端写出请求的前缀，不再有 `Relay` 前提，后一跳读的是 nginx 真实写出的「name: value」字节（`qstream_sp`）。`ngx_relay_part_needed`：分块函数丢掉内容时，视图上的 `Relay` 仍成立，但 HAProxy 读到前端没有发送的内容；所以单有视图上的 `Relay` 不够，写出还必须属于下一跳忠实读取的写出类。

### E16 nginx 后端的完整观察（U3）

**定理**：`NgxFull.ngx_req_agree_full`、`NgxFull.ngx_full_exact`、`NgxFull.ngx_full`、`NgxFull.ngx_drops_fields`。

| 类别 | 内容 |
| --- | --- |
| P | `NgxReq.ngx_req_agree` 的证明（复制并加强：版本 `ngx_rl_agree_ver`、字段 `NgxHeaders.nginx_fields_agree`）；`ReqFwd.qser_roundtrip`；`InstH1.hop_safe_ends` |
| M | 写出 `Forall qw_ok ws`；nginx 读者 `NgxFull.ngx_full_mr`（方法、target、版本、nginx 存下的字段、内容；没有 trailer）；改写 `NgxFull.W_ngx`：内容相等，Authority 与字段值在 nginx 一侧去掉值两端空白（RFC 9110 §5.5：不属于字段值）后按 SP 串等价；字段名集合 `NgxFull.N_ngx`：头部字段、名字只含字母数字与「-」 |
| X | A2（nginx 解析器模型 = 真实 nginx，L4）；nginx 默认 `ignore_invalid_headers on` |

`ngx_full`：nginx 作为后端，在 `qw_ok` 写出下读到的是写出请求的 `Full` 前缀：边界、身份、来源、内容（含版本）、Authority（Host 值）和 `N_ngx` 内的每个头部字段。这是 `InstH1.h1_full` 在实现模型上的版本。`ngx_drops_fields` 说明观察不能更宽：名为 `x_a` 的合法字段和 trailer 字段都写出了，nginx 的请求里都没有。这是模型中的偏差，不改变请求的顺序与边界。

### E17 Full 端到端语义保持：V01–V03

**定理**：`RelayClose.ngx_relay_close_prefix`、`RelayClose.ngx_relay_close_mr`、`RelayClose.ngx_hap_chain_relay_close`、`RelayClose.ngx_rfc_chain_relay_close`、`RelayClose.ngx_relay_close_stops`；`TraceFull.profile_trace_safe_compat`、`TraceFull.h1_full_trace_safe_close`、`TraceFull.h1_profile_trace_semantic`；`SpFull.h1_full_sp`、`SpFull.h1_full_sp_trace_safe_close`。

| 类别 | 内容 |
| --- | --- |
| P | E15 的 `Middle.ngx_relay_prefix`、`ngx_relay_front`；`NgxNgx.ngx_mr`；E14 的 `profile_trace_safe_close`；`InstH1.spec_full_tr`、`spec_full_stable`、`req_sim_meaning`、`hop_safe_ends`；`ReqFwdSp.qser_sp_roundtrip`；`Main.spec_complete` |
| M | V01：中继在转发当前请求后按 `c || early m t` 停止，提前关闭策略 `early` 是参数；V02：观察关系 `R` 与 `req_sim` 相容（`ReqSimCompat`）；V03：写出 `Forall qw_ok ws`，线上字节是 `qw_bytes_sp` |
| X | V01 同 E15；V02 同 E13；V03：nginx 写出 `qw_bytes_sp`（`implementations/nginx/proofs/` 的 VST 证明，A1） |

V01：`ngx_relay_close` 的写出是 `Middle.ngx_relay` 写出的前缀，所以 E15 的结论对它都成立；其视图是 nginx 关闭读者 `ngx_mr lim early` 所读序列的前缀：nginx 不在它关闭的请求之后再转发。`ngx_relay_close_stops`：两个流水线请求、第一个带 `Connection: close` 时，`ngx_relay` 转发两个，`ngx_relay_close` 只转发一个。V02：`profile_trace_safe_compat` 对与 `req_sim` 相容的 `R` 去掉 E14 结论里的存在量词；`h1_full_trace_safe_close` 以完整写出请求（`qw_full`）为观察，`h1_profile_trace_semantic` 给出 `InstH1.W_h1` 下所有字段名的 `Semantic` 前缀，对 `p ⊑ q` 的 profile `p` 的系统（关闭标志在内）在每个可达状态成立。轨迹包含仍是改标后的包含。V03：`h1_full_sp` 在 nginx 真实写出的「name: value」字节上给出 `Full`，请求结束位置按真实偏移计；`h1_full_sp_trace_safe_close` 是它的轨迹版本。

### E18 中间件转发策略与多跳组合：V04–V05

**定理**：`NgxPolicy.ngx_fwd_policy`、`NgxPolicy.ngx_relay_close_policy`、`NgxPolicy.ngx_reads_close_mr`、`NgxPolicy.ngx_reads_full_mr`、`NgxPolicy.ngx_relay_close_after_close`；`NgxE2E.ngx_e2e_chain`、`NgxE2E.ngx_e2e_semantic`、`NgxE2E.ngx_e2e`、`NgxE2E.ngx_policy_rewrites`。

| 类别 | 内容 |
| --- | --- |
| P | E17 的 `RelayClose.ngx_relay_close`、`ngx_relay_close_front`、`SpFull.spec_full_exact_sp`、`h1_full_sp`；E16 的 `NgxFull.ngx_full_exact`、`ngx_full`；`Pair.ngx_front_ok`、`drop_names_values`；`InstH1.hop_safe_ends`；`CompRefine.prefix_by_trans`；`SpRun.field_values_sim`、`sq_trim` |
| M | 前端写出 `Forall qw_ok ws`；`part` 拼回内容（`forall b, concat (part b) = b`）；nginx 的转发策略是 `Pair.ngx_fwd` 所写的默认配置（Host 设为配置值 `hostv`，HTTP/1.1，重新生成分帧，去掉 `ngx_req_hidden` 中的逐跳字段，丢弃 trailer），提前关闭策略 `early` 是参数；两端按位置用同一张来源表 `orgs` |
| X | 同 E15–E17：`ngx_fwd` 与 nginx C 代码的对应、中继循环与实现的对应（X7）、nginx 写出 `qw_bytes_sp`（A1） |

V04：`NgxPolicy hostv rin rout` 把 nginx 对一条请求的修改写成显式关系，分开两类维度。未授权修改的维度保持：方法、target、内容，以及名字不在 `ngx_req_hidden` 中的每个字段（值、次序都不变，不去空白）。被允许的修改满足声明的策略：版本为 HTTP/1.1，Host 为 `hostv`，分帧二选一（`Transfer-Encoding: chunked` 且无 Content-Length，或 Content-Length 等于内容长度且无 Transfer-Encoding），`ngx_removed` 中的逐跳字段被去掉，trailer 为空。`ngx_fwd_policy`：`ngx_fwd` 的每个写出都满足它。`ngx_relay_close_policy`：中继的第 i 个写出是第 i 个转发读入的策略像（顺序与来源按位置对应），写出与转发读入一样多（`ngx_relay_close_count`，不凭空产生请求）。`ngx_reads_close_mr`：转发读入是 nginx 带提前关闭的读者所读序列的前缀，该序列在关闭的请求之后停止；`ngx_reads_full_mr` 再接到第 1 跳的 `NgxFull.ngx_full_mr`。`ngx_relay_close_after_close`：第一个请求关闭连接时，至多转发它，之后不再读入。

V05：前端 → nginx → RFC 后端。`ngx_e2e_chain`：后端从第 2 跳取下的请求按位置是前端写出请求某个前缀的 `R_e2e` 像，`R_e2e = req_sim ∘ NgxPolicy ∘ R_ngx`（第 2 跳、nginx 策略、第 1 跳依次组合）。`ngx_e2e_semantic`：在各跳共同的观察范围 `N_e2e`（`NgxFull.N_ngx` 中且不在 `ngx_req_hidden` 中的头部字段名）上，后端的逻辑请求在改写 `W_e2e hostv` 下与前端的意义相同：方法、target、版本、内容相等，Authority 是 `hostv`（按 SP 串比较），字段值按 SP 串与两端空白比较。这是 `Semantic`，不是 `Full`：两跳的请求结束位置是两条不同载体上的偏移，不可比较；`Full` 的边界部分按跳给出：`ngx_e2e` 同时给出第 1 跳 `Full`（观察范围 `W_ngx`、`N_ngx`）、第 2 跳 `Full`（`W_h1`，所有字段名）与端到端 `Semantic`（`W_e2e hostv`、`N_e2e`）。`ngx_policy_rewrites`：一个 Host 为 `a` 的写出到第 2 跳时 Host 为 `b`，`x-a` 不变，`Keep-Alive` 被去掉：端到端结论只能在声明的改写下成立，单跳改写 `W_h1` 不够。

### E19 不同实现的观察范围组合：V06

**定理**：`HapFull.hap_req_agree_full`、`HapFull.hap_full_exact`、`HapFull.hap_full`、`HapFull.hap_full_sp`、`HapFull.hap_drops_us`；`ScopeCompose.ngx_chain_gen`、`ScopeCompose.ngx_chain_semantic`、`ScopeCompose.ngx_scope_in_hap`、`ScopeCompose.ngx_hap_e2e_semantic`、`ScopeCompose.ngx_hap_e2e`、`ScopeCompose.scope_strict`。

| 类别 | 内容 |
| --- | --- |
| P | `HapReq.hap_req_agree`、`hap_rl_agree`、`hap_det`、`HapHeaders.hap_fields_back`；`ReqFwd.qser_roundtrip`、`ReqFwdSp.qser_sp_roundtrip`；E18 的 `NgxPolicy.ngx_relay_close_policy`、`ngx_reads_full_mr` 与 `NgxE2E` 的列表引理；E16 的 `NgxFull.ngx_full_exact` |
| M | 写出 `Forall qw_ok ws`；`part` 拼回内容；后端在「name: value」字节上按关系 `Rb` 忠实（`faithful_exact`），`Rb` 保持 `BackSem Rb Nb` 所列维度；nginx 策略与 E18 相同 |
| X | HAProxy 代码 ↔ `HapReq.hap_req`（HAProxy 配对定理已列的解析器对应）；E16–E18 的 nginx 假设 |

HAProxy 作为后端（U3 的 HAProxy 部分）：`hap_req_agree_full` 在 `hap_req_agree` 上加版本与字段（字段经 `index_all`）；`hap_full`、`hap_full_sp` 在 `qw_ok` 写出下给出 `Full`，观察范围是改写 `W_h1` 与 `N_hap`（头部字段，名字满足 `keep_hap`：不含「_」，不是 Content-Length、Connection、Upgrade、Host；Host 值单独作为 Authority 保持），后者在 nginx 真实写出的字节上。`hap_drops_us`：名为 `x_a` 的字段写出了，HAProxy 的请求里没有。

组合：`ngx_chain_gen` 对任意在 `qw_bytes_sp` 上按 `Rb` 忠实的后端给出链关系 `R_chain Rb = Rb ∘ NgxPolicy ∘ R_ngx`；`ngx_chain_semantic`：端到端观察范围是各跳范围的交 `N_chain Nb = N_ngx ∩ ngx_kept ∩ Nb`，在 `W_e2e hostv` 下 `Semantic`。实例：RFC 后端（`Nb` 为全部名字）与 HAProxy（`Nb = keep_hap`）。`ngx_scope_in_hap`：nginx 转发的范围包含在 HAProxy 的范围里，所以 nginx 之后接 HAProxy 时交就是 `N_e2e`；`ngx_hap_e2e` 同时给出第 1 跳 `Full`（`W_ngx`、`N_ngx`）、第 2 跳 `Full`（`W_h1`、`N_hap`）与端到端 `Semantic`（`W_e2e hostv`、`N_e2e`）。`scope_strict`：两种实现的范围不同，字段名 `x.a` 在 HAProxy 的范围里、不在 nginx 的范围里，交严格小于 HAProxy 的范围。

### E20 实现关闭策略的条件精化：V07

**定理**：`ClosePolicy.close_policy_refines`、`ClosePolicy.close_policy_safe`、`ClosePolicy.ngx_close_refines`、`ClosePolicy.ngx_close_trace_safe`、`ClosePolicy.ngx_close_policy_matters`。

| 类别 | 内容 |
| --- | --- |
| P | E14 的 `TraceRefine.trace_safety_preservation`；E16 的 `NgxFull.ngx_full_exact`；`NgxNgx.ngx_req_ext` |
| M | 两个读者只差附加的关闭策略（`with_close mr pol`）；条件：`mr` 不关闭地接受的每个请求上，抽象策略关闭蕴含具体策略关闭；写出 `qw_ok` |
| X | nginx 的提前关闭行为是某个 `early`（参数，不由本文确定）；E16 的 nginx 假设 |

`close_policy_refines`：`with_close mr pol1` 精化 `with_close mr pol2`（`RefinesClose`，请求相等）**当且仅当** `mr` 不关闭地接受的每个请求上 `pol2` 关闭蕴含 `pol1` 关闭：具体实现至少在抽象实现关闭的地方都关闭。条件是精确的，所以不同关闭策略之间没有无条件的精化，有条件的精化就是这一条。`close_policy_safe`：条件成立时抽象系统的轨迹安全传到具体系统（与 E14 一样是改标后的轨迹包含）。nginx：`ngx_close_mr lim early` 与 V04 的 `ngx_full_mr_close` 逐点相等（`ngx_close_mr_eq`）；`ngx_close_refines`：关闭得更多的策略精化关闭得更少的；`ngx_close_trace_safe`：任何提前关闭策略下的轨迹系统，每个可达状态都提交了前端完整请求的 `R_ngx` 前缀（观察范围 `W_ngx`、`N_ngx`）；`ngx_close_policy_matters`：条件不能去掉，从不关闭的策略不精化总是关闭的策略。

### E21 五条安全性质

**定理**：`Security.chain_security`、`Security.ngx_rfc_security`、`Security.ngx_hap_security`、`Security.ngx_rfc_connection_traces`。

| 类别 | 内容 |
| --- | --- |
| P | E16 的 `NgxFull.ngx_full`；E18 的 `NgxPolicy.ngx_reads_close_mr`、`ngx_relay_close_count`、`ngx_relay_close_after_close`；E17 的 `RelayClose.ngx_relay_close_mr`、`SpFull.h1_full_sp_trace_safe_close`；E19 的 `ScopeCompose.ngx_chain_semantic`；E20 的 `ClosePolicy.ngx_close_trace_safe`；`CompSpec.semantic_iff`、`full_iff`、`identity_order`、`identity_cardinality`；`InstH1.hop_safe_ends` |
| M | 写出 `Forall qw_ok ws`；`part` 拼回内容；后端在 `qw_bytes_sp` 上按 `Rb` 忠实且满足 `BackSem Rb Nb`；两端按位置用同一来源表；store-and-forward 转发 |
| X | 同 E16–E20：nginx、HAProxy 代码与模型的对应（X7），nginx 的实际 `early`，nginx 写出 `qw_bytes_sp`（A1）；early-forwarding 不在模型中 |

`chain_security`：对任意在类中的后端，链上同时成立 Boundary Integrity（每跳的 `Boundary`，偏移按该跳载体计）、Request Integrity（端到端 `Content`、`Authority`、`Field`，范围 `N_chain Nb`，改写 `W_e2e hostv`）、Origin Integrity（`Identity`）、Order Integrity（`Order`、`Cardinality`）与 Connection Integrity 的中继部分（关闭之后不读入不转发，不多出请求）。`ngx_rfc_security`、`ngx_hap_security` 是 RFC 后端与 HAProxy 的实例；`ngx_rfc_connection_traces` 是 Connection Integrity 的轨迹部分（第 1 跳任意 `early`，第 2 跳带关闭标志的 RFC profile），内容是各跳的 `CompTrace.Inv`：接收方未关闭时已消费位置是已提交请求的结束位置，中止写入的尾部 `s_tail` 为空或是某个写出的真前缀；它不约束已交付未消费的 `avail`（E22 的 `reach_two_unread`）。各性质去掉前提时的反例见 [`security-properties.md`](security-properties.md)。

### E22 组合轨迹安全第一阶段：W01–W04

**定理**：`SecTight.reach_two_unread`、`SecTight.h1_sp_two_unread`、`SecTight.ngx_full_close`、`SecTight.ngx_read_close_prefix`、`SecTight.ngx_reads_close_at`、`SecTight.chain_security_close`、`SecTight.ngx_chain_semantic_indep`、`SecTight.ngx_chain_identity_origin`、`SecTight.ngx_chain_origin_hops`、`SecTight.ngx_hop1_identity_origin`、`SecTight.ngx_chain_origin_mismatch`、`SecTight.ngx_chain_hop_origin_not_needed`；`ChainTrace.jreach_parts`、`ChainTrace.chain_trace_safe`、`ChainTrace.chain_trace_semantic`、`ChainTrace.ngx_rfc_chain_trace`。

| 类别 | 内容 |
| --- | --- |
| P | E21 的 `Security.chain_security`；E20 的 `ClosePolicy.with_close_faithful`、`with_close_stable`、`ngx_full_tr`、`ngx_full_stable`；E19 的 `ScopeCompose.ngx_chain_semantic`、`chain_meaning`；`CompTrace.trace_safe`；`InstH1.hop_safe_ends`、`imap_ext_lt`；`Pair.ngx_front_ok` |
| M | 同 E21；W02 的联合系统是 store-and-forward：nginx 在第 1 跳提交请求的同一步在第 2 跳写出，策略检查不过时不转发并关闭客户端连接；W03 的三方来源记录是参数 |
| X | 同 E21 |

W01：`reach_two_unread` 是 `Inv` 的回归见证，说明 `Inv` 的位置条款只在接收方未关闭时成立，真前缀条款针对的是中止写入的尾部 `s_tail`：两个完整写出都已交付、尚未读取的状态可达，`Inv` 成立而 `avail` 含两个完整请求。W04：`ngx_full_close` 在 nginx 实际中继所用的关闭读者上给出第 1 跳 `Full`（`W_ngx`/`N_ngx`，含结束偏移），`ngx_read_close_prefix` 说明它是 `NgxFull.ngx_read` 的前缀，`chain_security_close` 让五条性质用同一个连接生命周期。W03：`ngx_chain_semantic_indep` 与 `ngx_chain_identity_origin` 给出三方独立来源记录下端到端 `Semantic` 的充要条件（后端与前端记录在后端接受的位置上一致），`ngx_chain_origin_hops` 说明每跳一致充分，`ngx_chain_hop_origin_not_needed` 说明不必要，`ngx_chain_origin_mismatch` 是不一致时 `Identity` 不成立的活见证。W02：`chain_trace_safe` 在联合系统的每个可达状态上给出两跳的 `Inv`、中间关系 `Mid` 与后端提交对前端写出的 `R_chain` 前缀，`chain_trace_semantic` 给出端到端 `Semantic`；`ngx_rfc_chain_trace` 是 RFC 后端的实例。批处理与联合轨迹的对应（W05）与联合系统的非空见证（W06）见 E23。

### E23 组合轨迹安全第二阶段：W05–W06

**定理**：`ChainBatch.chain_fwd`、`ChainBatch.chain_trace_batch`、`ChainBatch.ngx_rfc_chain_batch`；`ChainRun.jrun_sound`、`ChainRun.chain_run_witness`、`ChainRun.chain_run_safe`。

| 类别 | 内容 |
| --- | --- |
| P | E22 的 `ChainTrace.jreach_parts`、`chain_trace_safe`、`mr1_tr`、`mr1_stable`、`fwd_of_ok`；`CompTrace.trace_batch`（每跳原样复用）；`SpFull.spec_full_tr_sp`、`InstH1.spec_full_stable` |
| M | 同 E22（store-and-forward 的联合系统）；W06 的运行用 `lim = 1000`、`early = never`、Host 改写为 `b`、`buffering = true`、`part d = [d]`、RFC 后端 `spec_full_mr strict` |
| X | 同 E21 |

W05：`chain_fwd` 说明在每个可达联合状态上，nginx 在第 2 跳的写出恰好是它在第 1 跳提交的前 `n` 个请求经 `fwd_of` 的像，这些请求都通过 `ok_of`，`n` 是全部提交数，或者少一个，少的那个未通过检查且 nginx 已关闭客户端连接；第 2 跳没有中止写出，线上字节就是这些写出的载体。`chain_trace_batch` 在此之上对两跳各用一次 `trace_batch`：两个接收方的提交都是批处理链 `chain_batch`（第 1 跳用 nginx 的关闭读者批量解析前端线上字节，前 `n` 个经 `fwd_of` 转发，再由后端读者批量解析）在当前线上字节上的前缀。交付时序与交错只改变各接收方走到哪里，不改变读到什么。`ngx_rfc_chain_batch` 是 RFC 后端的实例。

W06：`jrun_sound` 说明可执行的联合步 `jstep_fn` 逐步对应 `JStep`，运行结果可达。`chain_run_witness` 是一次具体运行：前端写出三个请求（带内容的 POST、带 `Connection: close` 的 GET、再一个 GET），nginx 读入并转发前两个，Host 由 `a` 改写为 `b`，读到第二个后关闭客户端连接，第三个已交付但未读取；RFC 后端正常提交两个转发的请求。`chain_run_safe` 说明 E22 与 W05 的定理在这个状态上都有实际内容（后端提交 2 个，`R_chain` 前缀，等于批处理链的前 2 个）。这是模型中的求值，不涉及真实软件。

### E24 组合轨迹安全第三阶段：W07–W08

**定理**：`HapTrace.hap_req_app`、`HapTrace.hap_full_stable`、`HapTrace.hap_trace_safe`、`HapTrace.ngx_hap_chain_trace`、`HapTrace.ngx_hap_chain_semantic`、`HapTrace.ngx_hap_chain_batch`；`SecLattice.origin_order`、`SecLattice.request_origin_semantic`、`SecLattice.four_suffice`、`SecLattice.indep_request`、`SecLattice.indep_origin`、`SecLattice.indep_boundary`、`SecLattice.indep_conn`。

| 类别 | 内容 |
| --- | --- |
| P | HAProxy 模型自身的精化定理 `HapReqLine.hap_reqline_refines`、`HapHeaders.hap_headers_refines`、`HapChunked.hap_chunked_refines`；`Prefix.line_app_ok`；`HapFull.hap_full_exact_sp`；`ScopeCompose.hap_back`；E22、E23 的 `chain_trace_safe`、`chain_trace_semantic`、`chain_trace_batch`；`CompSpec.semantic_iff`、`identity_order`、`identity_cardinality`、`boundary_cardinality` |
| M | 同 E22；W08 的独立性见证是逻辑请求列表，不是运行 |
| X | 同 E21（HAProxy 按 `hap_req` 解析，X7） |

W07：`hap_req_app` 说明 HAProxy 模型接受的请求在其后追加字节时仍被接受、剩余部分随之延长，由模型自身的三条精化定理（请求行、字段节、chunked）得出，不另作假设；于是 `hap_full_stable`（`accept_stable`），`hap_trace_safe` 是单跳轨迹安全，`ngx_hap_chain_trace`、`ngx_hap_chain_semantic`、`ngx_hap_chain_batch` 是 前端 → nginx → HAProxy 作为一个执行系统的实例（端到端观察范围 `N_chain keep_hap`）。

W08：`origin_order` 说明 Origin 蕴含 Order，`request_origin_semantic` 说明 Request 与 Origin 合起来恰为端到端 `Semantic`，`four_suffice` 说明 {Boundary, Request, Origin, Connection} 足以给出全部五条，Order 是冗余的。这四条都不能去掉：`indep_request`、`indep_origin`、`indep_boundary` 各自给出另外几条成立而该条不成立的例子（`indep_origin` 也说明 Order 推不出 Origin）；`indep_conn` 说明连接生命周期不是请求列表的性质：关闭之后仍忠实转发一个请求，列表上的四条全部成立，而生命周期的列表形式 `CloseL` 不成立，所以 `ConnI` 只能陈述在 nginx 的中继上。

**更正（X01）**：W08 的 `four_suffice` 不含 Connection，`indep_conn` 用的 `CloseL` 也没有与 `ConnI` 对应，且第二跳 Boundary 与端到端 Request、Origin 用了同一对列表。所以 E24 只支持：Origin 推出 Order；Request 与 Origin 合起来恰为 `Semantic`；Boundary、Request、Origin 在单对列表上相互独立；列表语义一致不足以保证关闭生命周期。五条性质的最小充分集见 E25。

### E25 统一观察对象、联合轨迹中的独立来源、与原批处理中继的对应：X01–X03

**定理**：`SecObs.five_from_four`、`SecObs.obs_good`、`SecObs.obs_indep_boundary`、`SecObs.obs_indep_request`、`SecObs.obs_indep_origin`、`SecObs.obs_indep_conn`、`SecObs.close_at_reads`、`SecObs.close_at_relay`、`SecObs.chain_obs_secure`、`SecObs.trace_closed_frozen`；`ChainOrigin.chain_trace_semantic_indep`、`ChainOrigin.chain_trace_identity_origin`、`ChainOrigin.chain_trace_semantic_iff`、`ChainOrigin.chain_trace_origin_hops`、`ChainOrigin.chain_trace_origin_mismatch`、`ChainOrigin.chain_trace_hop_origin_not_needed`；`ChainRelay.relay_mstream`、`ChainRelay.chain_trace_relay`、`ChainRelay.chain_trace_relay_back`、`ChainRelay.chain_trace_hop2`、`ChainRelay.ngx_rfc_chain_trace_e2e`。

| 类别 | 内容 |
| --- | --- |
| P | E22 的 `SecTight.chain_security_close`、`identity_origin_gen`、`relabel_origin`；E22、E23 的 `ChainTrace.jreach_parts`、`chain_trace_semantic`、`step_read_open`、`step_back`、`ChainBatch.chain_fwd`、`fwd_len`；`CompTrace.trace_batch`、`trace_safe`；`ClosePolicy.ngx_close_mr_eq`；`NgxE2E.ngx_e2e_chain`（V 系列批处理定理，原样复用）；`CompSpec.prefix_closed`、`semantic_iff`、`identity_order`、`identity_cardinality` |
| M | 同 E22；独立性见证是抽象观察，不是运行；`close_at` 由 nginx 关闭读者的关闭标志定义 |
| X | 同 E21 |

X01：观察对象 `cobs` 把第 1 跳（前端写出 `o_s1`、nginx 读入 `o_r1`）、第 2 跳（nginx 写出 `o_s2`、后端读入 `o_r2`）与生命周期（nginx 关闭客户端连接时已读入的请求数 `o_close`）分开。`BoundaryO` 按跳比较，`RequestO`、`OriginO`、`OrderO` 比较端到端（`o_r2` 对 `o_s1`），`ConnO` 要求关闭之后 nginx 不再读入也不再写出。`five_from_four`：Boundary、Request、Origin、Connection 推出全部五条，Order 冗余；`obs_indep_boundary`、`obs_indep_request`、`obs_indep_origin`（Order 仍成立）、`obs_indep_conn` 说明四条各自不可去掉，见证中第 2 跳写出与第 1 跳不同（authority 改写、结束偏移不同），按跳与端到端的比较不混用。`chain_obs_secure`：链模型的观察 `obs_chain`（第 1 跳 nginx 的关闭读者，第 2 跳它的中继，`close_at`）对任意忠实后端满足 `Secure`；其中 `ConnO` 由 `close_at_reads`、`close_at_relay` 给出，对任意位置的关闭请求成立，比 `ConnI` 只管第一个请求更强。`trace_closed_frozen`：联合执行中 nginx 关闭客户端连接之后，它的提交与第 2 跳写出不再改变。最小充分集因此是 `cobs` 上的 {Boundary, Request, Origin, Connection}。

X03：`chain_trace_semantic_iff`：在每个可达联合状态上，三方独立来源记录下端到端 `Semantic` 当且仅当后端与前端的记录在后端已提交的位置上一致；`chain_trace_origin_hops` 说明每跳一致充分；在 W06 的具体运行上，`chain_trace_origin_mismatch` 是记录不一致时 `Identity` 不成立的可达见证，`chain_trace_hop_origin_not_needed` 说明 nginx 的记录与前端不一致（第 1 跳 `Identity` 不成立）时端到端仍成立，即每跳一致不是必要条件。轨迹逻辑请求的结束偏移统一为 0：这些是语义与来源的结论，不是边界结论，轨迹中的边界由各跳 `Inv` 的位置条款承担。

X02：`relay_mstream` 说明 V 系列的中继 `ngx_relay_close` 就是 nginx 关闭读者读出的请求，到第一个策略检查失败为止，经 `fwd_of` 的像。`chain_trace_relay`：每个可达联合状态上 nginx 在第 2 跳的写出是 `ngx_relay_close` 在第 1 跳当前线上字节上的输出前缀；`chain_trace_relay_back`：后端提交是其批处理读者在中继完整输出上的前缀；`chain_trace_hop2`：第 1 跳没有中止写出时，二者就是 V01–V07 的对象 `ngx_hop2 ... ws` 与其上的后端批处理流。`ngx_rfc_chain_trace_e2e` 由 V 系列的 `NgxE2E.ngx_e2e_chain` 原样得出联合状态的端到端关系。

### E26 跨协议语义保持：HTTP/2、HTTP/3 → nginx → HTTP/1.1（X04–X09）

**定理**：`H2Chain.spec_full_exact_ws`、`H2Chain.qw_ok_ws_rt_of_ok`、`H2Chain.h2tr_policy`、`H2Chain.hreach_h2f`、`H2Chain.hreach_reach2`、`H2Chain.h2_chain_safe`、`H2Chain.h2_chain_corresp`；`H2Run.hrun_sound`、`H2Run.chain_h2_witness`、`H2Run.chain_h2_witness_corresp`；`H3Chain.h3s_h3xf`、`H3Chain.j3reach_h3xf`、`H3Chain.h3_chain_safe`、`H3Chain.h3_chain_corresp`。

| 类别 | 内容 |
| --- | --- |
| P | `DownOrder.H2ReachF`、`H3XF`、`h3xf_log`、`h3xf_h3x`、`ngx_h3_fwd`；`CrossId.h2_downgrade_id`、`h3x_downgrade_id`；`NgxH2Pair.roundtrip_ws_rt`、`ngx_h2_front_ws`、`ngx_h3_front_ws`、`qw_ok_dev_ws`；`ReqFwdDev.qser_ok_ctl_wider`、`qser_ok_dev_wider`；`Ambiguity.req_unique`；`NgxPolicy.ngx_fwd_policy`；`CompTrace.trace_safe`；`ChainRun.step_fn_sound` |
| M | store-and-forward：提交流的那一步写出它的翻译，只用一条后端连接；HTTP/2 流的已解码字段块与 DATA 原由输入 `msg` 给出（Y01 起改为由本次运行的帧给出，见 E27），HTTP/3 由 `H3XF` 的流字节与 QPACK 状态给出；nginx 的 `chunked` 标志任意；RFC 后端要求 target 属于 `request-target`（原为全称前提 `Hrt`；HTTP/3 版本的这个前提在 `reject := fun _ => false` 这类配置下不可满足，因而旧定理只在这类配置下空真；Y02 起改为本次运行写出上的 `rt_ok`，见 E27） |
| X | HPACK/QPACK 解码正确（A7、A9）；nginx 的 H2/H3 模块与 `ngx_h2_section`/`ngx3_section`、`ngx_v2_fwd` 一致；其余同 E21 |

X05：nginx 的 HTTP/2、HTTP/3 写出属于放宽类 `qw_ok_ws`（字段值可带首尾空白），不属于 `qw_ok`。`spec_full_exact_ws`：任意 RFC profile 在 `qw_ok_ws_rt` 上对 `qw_full_ws`（值去首尾空白后的请求）在 `req_sim` 意义下 `faithful_exact`；`qw_ok_ws_rt_of_ok`：`qw_ok` 写出属于 `qw_ok_ws_rt`，且两种观察在其上相同。两类写出经这个观察相容，并不相等。X06：`h2tr` 是 nginx 的实际翻译（`ngx_v2_fwd ngx_h2_section`），不再有抽象的 `fwd`。X04：`h2_req` 是 nginx 在流上接受的请求，`R_h2` 说明后端读到的请求在 `req_sim` 与去空白意义下是它的 `NgxPolicy` 像（`h2tr_policy`）。

X07：`HStep` 把 HTTP/2 连接状态机（`H2State.conn_recv`）与第 2 跳的 `CompTrace` 合成一个系统；`hreach_h2f` 说明前半是 `H2ReachF` 运行，第 2 跳恰好承载其写出；`hreach_reach2` 说明第 2 跳可达；`h2_chain_safe` 给出第 2 跳 `Inv` 与 `req_sim` 前缀；`h2_chain_corresp`：后端第 i 个提交恰对应 nginx 第 i 个提交的流（该流已在连接上打开），与该流上被接受的请求 `R_h2` 相关，且不同提交对应不同的流：每个后端提交有且仅有一个前端流，任何流不会被用两次。X08：`chain_h2_witness` 是一次具体运行，两个并发流按与打开相反的顺序完成，后端在第二个流结束之前已提交第一个，最终按 3、1 的顺序提交两个请求，Host 改写为 `b`，POST 内容 `hi` 保持；`chain_h2_witness_corresp` 把 `h2_chain_corresp` 用到该状态上。X09：`H3S` 是 `H3XF` 的单步，`J3Step` 把它与第 2 跳合成；`h3_chain_safe`、`h3_chain_corresp` 是 HTTP/3 的对应结论（流的请求按其提交时的 QPACK 状态解码，`H3Req`）。HTTP/3 的具体非空运行尚未给出（Y04 补上，见 E27）。

**更正（Y02）**：E26 中 HTTP/3 的 `h3_chain_safe`、`h3_chain_corresp` 原来带全称前提 `Hrt`（任意 QPACK 状态、任意字节上 nginx 的每个写出都有合法 target）。`H3Chain.h3_hrt_global_false` 证明在 `reject := fun _ => false` 这类配置下这个前提不成立（nginx 的 `:path` 字节类检查接受 0x80），所以原陈述在这类配置下是空真的；它没有说明其他 `reject` 取值下的情形。现在两条定理改为只要求本次运行的写出满足 `rt_ok`。

### E27 输入绑定与假设消减：Y01–Y08

**定理**：`H2Chain.hreach_inputs`、`H2Chain.h2_commit_input_bound`、`H2Chain.h2_commit_fields_exact`、`H2Chain.h2_commit_body_exact`、`H2Chain.spec_full_exact_ws_sp`、`H2Chain.h2_chain_corresp_sp`；`H2Run.chain_h2_witness_bound`；`H3Chain.h3_hrt_global_false`、`H3Chain.h3_chain_corresp_sp`；`H3Run.j3run_sound`、`H3Run.chain_h3_witness`、`H3Run.chain_h3_witness_corresp`；`SFChain.hreach_run`、`SFChain.hreach_commit_log`、`SFChain.h2_chain_store_forward`、`SFChain.h3_chain_store_forward`；`CrossOrigin.h2_origin_corresp`、`CrossOrigin.h2_origin_iff`、`CrossOrigin.h3_origin_corresp`、`CrossOrigin.h2_origin_positional_fails`、`CrossOrigin.h3_origin_positional_fails`；`XSpec.xsecure_prefix`、`XSpec.h1_xsecure`、`XSpec.h2_xsecure`、`XSpec.h3_xsecure`。

**定义**：`H2Chain.sin`、`H2Chain.in_frame`、`H2Chain.in_run`、`H2Chain.rt_ok`、`CrossOrigin.OriginAgree`、`XSpec.XSecure`。

| 类别 | 内容 |
| --- | --- |
| P | E26 的全部；`Hpack.hdecode_st`、`H2Wire.strip_headers`、`H2Wire.strip_pad`；`InstIdent.h2_commit_step`、`h2_run`、`h3x_inv`；`QpackH3.h3_qpack_final_stable`；`ReqFwdSp.qw_bytes_sp_w`；`NgxHeaders.flr_ctl_all`、`field_rest_ctl_vbyte` |
| M | store-and-forward（`SFChain` 固定 `early = false`）；HTTP/2 帧的填充不校验（`strip_pad_irrelevant`：校验只会拒绝）；HPACK 解码失败是连接错误，运行没有下一步；HTTP/3 字段节按流号绑定，不按 HEADERS 字节（A9）；nginx 的 `chunked` 标志任意 |
| X | nginx 的 HPACK 解码与 `Hpack.hdecode_st` 一致（A7，现在是实现对应，不再是消息内容的外部输入）；QPACK 同 A7、A9；nginx 的 H2/H3 模块与 `ngx_h2_section`/`ngx3_section`、`ngx_v2_fwd` 一致；nginx 按 `qw_bytes_sp` 序列化（V03）；其余同 E21 |

Y01：HTTP/2 联合状态多了 `h_fr`（本次运行接受的帧）、`h_hp`（HPACK 连接状态）、`h_in`（每条流的 `sin`：正在收集的字段块、已解码的首部节、DATA 载荷、尾部节）和 `h_log`（每次提交时该流的输入快照）。`in_frame` 是一帧对输入的作用（HEADERS/CONTINUATION 去填充与优先级后累积，END_HEADERS 时用连接的 HPACK 状态解码，DATA 去填充后追加），`in_run` 是它在帧序列上的折叠。`hreach_inputs`：输入恰是 `in_run` 作用于本次运行的帧；`h2_commit_input_bound`：每次提交记录的输入是提交之前那段帧给出的；`h2_commit_fields_exact`：后端请求的方法与 target 是从本次运行的 HEADERS 字节解出的 `:method`、`:path`，nginx 读到的请求保留的字段恰是 `ngx_h2_section` 留下的那些；`h2_commit_body_exact`：后端请求的内容恰是本次运行该流 DATA 载荷的拼接。`msg` 不再存在。`chain_h2_witness_bound`：具体运行上，后端第二个请求的内容 `hi` 来自流 1 的两个 DATA 帧，方法与 target 来自其 HEADERS 帧，流 3 的 `:authority` 取自流 1 写入的 HPACK 动态表项，解码依赖运行顺序。

Y02：`rt_ok` 只要求本次运行的写出满足 `rt_target`；`h3_hrt_global_false` 说明全称形式在 `reject := fun _ => false` 这类配置下不可满足（它固定了 `reject`，所以不能据此说旧定理对所有 `reject` 都空真，只能说在这类配置下空真）。HTTP/2 也同步局部化。Y04：`chain_h3_witness` 是 HTTP/3 的具体运行（流 0 先打开、后完成，流 4 先完成；QPACK 字段节按静态表；流 0 的内容 `hi` 来自本次运行的 DATA 帧），所有前提（Host 值、`part`、RFC 后端及其稳定性、`rt_ok`）都实例化；`chain_h3_witness_corresp` 由此得到后端提交 0 是流 4、提交 1 是流 0。

Y03：`spec_full_exact_ws_sp` 说明 RFC 后端在 nginx 实际写出的字节 `qw_bytes_sp` 上同样忠实（多出的空格是读方去掉的首尾空白，`qw_ok_ws_rt` 在 `sp_w` 下封闭、观察不变）。`HReach`、`J3Reach` 的第 2 跳序列化器改为参数，`h2_chain_corresp_sp`、`h3_chain_corresp_sp` 是 `qw_bytes_sp` 上的实例，两个具体运行都在 `qw_bytes_sp` 上执行。

Y05：`hreach_run` 说明 HTTP/2 的簿记是帧序列的函数；`hreach_commit_log` 给出每次提交时的条件；`h2_chain_store_forward`：后端第 i 个请求对应流 s，存在本次运行帧的一个前缀（到提交为止），在该前缀之后 s 已打开、已提交、对端半边已结束、字段块完整、未被重置，s 的输入就是这段帧给出的，nginx 接受了从中解出的首部节，后端请求的内容恰是这段帧的 DATA。`h3_chain_store_forward`：提交时流处于 Data Recvd，RFC 消息层在提交时的 QPACK 状态上接受了提交时的字节，这些字节就是运行结束时流的字节，最终 QPACK 状态给出同一请求。

Y06：`OriginAgree` 通过 nginx 的提交列表比较后端记录与前端记录；`h2_origin_corresp`、`h3_origin_corresp`：记录一致时，每个后端提交带着它所来自的那条流的来源，前端标签互不相同时不会有别的已提交流同名；`h2_origin_hops`、`h3_origin_hops` 是逐跳版本；`h2_origin_iff` 是充要条件。`h2_origin_positional_fails`、`h3_origin_positional_fails`：在两个具体运行上，按位置比较、前端按打开顺序编号的记录不一致，而后端请求都有对应的流：多路复用下必须经提交列表比较。

Y07：`XSecure ids Front R got` 是三种前端共用的陈述：后端每个提交都有前端单元（H1 是第 1 跳上的位置，H2/H3 是流号）及其请求，二者满足声明的关系，且不同提交用不同单元。`h1_xsecure`（`ChainTrace.JReach`，关系 `R_chain`）、`h2_xsecure`、`h3_xsecure`（关系 `R_h2`）。`xsecure_prefix`：它对后端提交的前缀封闭。

Y08：最终定理的依赖分层见 [`trusted-base.md`](trusted-base.md) 第 6 节。

### E28 提交接受、字段节绑定、组合规格与可满足性：Z01–Z08

**定理**：`SFChain.h2_commit_final`、`SFChain.h3_commit_final`；`H2Accept.ngx_split`、`H2Accept.h2_impl_rfc`、`H2Accept.h2_commit_accepted`、`H2Accept.h2_dev_commit`、`H2Accept.h2_witness_compat`；`H3Bound.j3reachb_reach`、`H3Bound.binv_reach`、`H3Bound.qpack_section_input_bound`、`H3Bound.h3_commit_fields_bound`、`H3Bound.jbrun_sound`、`H3Bound.h3_chain_witness_bound`、`H3Bound.h3_witness_bound_sat`；`ChainSecure.h1_chain_secure`、`ChainSecure.h2_chain_secure`、`ChainSecure.h3_chain_secure`；`Sat.h1_final_sat`、`Sat.h2_final_sat`、`Sat.h2_final_strict_sat`、`Sat.h3_final_sat`、`Sat.chain_secure_sat`。

**定义**：`H2Accept.H2ImplementationAccepted`、`H2Accept.H2RFCMessageAccepted`、`H2Accept.H2Compat`、`H3Bound.QSectionBound`、`H3Bound.H3SB`、`H3Bound.J3ReachB`、`H3Bound.reject_rfc`、`H3Bound.t0_rfc`、`ChainSecure.ChainSecure`、`ChainSecure.BoundaryHop`、`ChainSecure.ChainSecure1`、`ChainSecure.ChainSecure2`、`ChainSecure.ChainSecure3`、`Sat.NonTrivial1`、`Sat.NonTrivial2`、`Sat.NonTrivial3`。

| 类别 | 内容 |
| --- | --- |
| P | E27 的全部；`H2Msg.accept`、`H2Msg.project`、`H2Msg.guards`、`NgxH2.ngx_h2_section`、`NgxH2.rfc_rejects_all`、`NgxH2.ngx_dev_edge_ws`；`QpackH3.dq_conn_sound`、`qc_run_grows_secs`、`sec_tags_at`；`H3Live.qprefix_parse`、`InstQpack.qsec_of_raw`；`InstIdent.h2_committed_opened_ended`、`h2_inv` |
| M | store-and-forward；Z06 的 HTTP/2 部分要求 "closed" 严格（`sp_closed_strict`，§5.1 的 MAY）；HTTP/3 的字段节只在所有字节到达后从流字节读出（`J3ReachB`），QPACK 前缀与行编码的子集同 `H3Live`；`H2Compat` 是显式的兼容条件，不是定理 |
| X | nginx 的 H2 消息层与 `ngx_h2_section` 一致、HPACK 同 A7；QPACK 线格式解析 `qprefix_parse` 覆盖的编码子集之外的块不在模型中（A9）；其余同 E27 |

Z01：`H2ImplementationAccepted x rin`（nginx 的消息层接受流输入 `x`，构造出 `rin`）与 `H2RFCMessageAccepted mp x q`（RFC 9113 §8 消息层在 profile `mp` 下接受 `x` 的首部节、内容与尾部节，得到 `q`）分开定义，不要求两者相等。`ngx_split`：nginx 的伪首部循环与 RFC 的投影收集同一组伪首部，nginx 保留的字段是 RFC 普通字段的子列表。`h2_impl_rfc`：nginx 接受且 `H2Compat mp x` 成立时，RFC 层接受，方法、路径、内容相同，nginx 保留的字段都在 RFC 的字段中。`H2Compat` 恰好列出两者可能不同的点：尾部节中的伪首部（§8.1）、http(s) 的空 `:path`（§8.3.1）、profile 的守卫（`H2Msg.guards`：字段名与值的语法、伪首部值、Content-Length、Host）。`h2_commit_accepted`：后端每个提交都对应一个被 nginx 接受的、提交时记录的流输入；对它兼容的每个 profile，RFC 层也接受，且 RFC 请求的内容等于后端请求的内容。`h2_dev_commit`：一次可达运行，nginx 提交了一个所有 RFC profile 都拒绝的流（值带前导空格，`ngx_dev_edge_ws`）：兼容条件不是空的，两种接受集合在真实运行上不同。`h2_witness_compat`：`H2Run` 的运行上最严格的 RFC profile 的兼容条件成立，两层都接受每个提交的流。

Z02：`QSectionBound rb dr tb sid ord s`：流 `sid` 的全部字节已到达，`h3_front` 把它们分成消息 `m`，序号 `ord`（0 是首部节，1 是尾部节）选出 `m` 的字段块 `y`，`qprefix_parse y` 与 `qsec_of_raw tb` 读出的正是 `s`。`H3SB`/`J3ReachB` 是同一执行的受限版本：登记字段节只能取这样读出的节，其他步不改变字段节；`(流号, 序号)` 的身份机制保持。`j3reachb_reach`：受限运行是 `J3Reach` 运行，E26、E27 与本节的所有 H3 定理都适用。`qpack_section_input_bound`：连接持有的每个字段节，在之后的每个状态都与该流最终的字节绑定。`h3_commit_fields_bound`：提交时接受的输出所用的首部字段，是从被提交字节的 HEADERS 载荷解析出的字段节在某个不晚于提交时的表上的 QPACK 解码。

Z03：`ChainSecure X O B L A := X ∧ O ∧ B ∧ L ∧ A`，保留 `XSecure` 为第一项。`h1_chain_secure`、`h2_chain_secure`、`h3_chain_secure` 在同一执行上同时给出：`XSecure`；来源（记录经提交列表一致时，后端第 i 个请求的来源就是第 i 个提交的流，其请求与后端请求相关）；边界（`BoundaryHop`：后端读位置恰在第 |got| 个写出的末尾；HTTP/2 的后端内容恰是该流的 DATA，HTTP/3 被提交的字节是该流的全部字节）；生命周期（HTTP/1.1：后端提交数 ≤ nginx 写出数 ≤ nginx 在第 1 跳提交数；HTTP/2：提交时该流已打开、已结束、未被 nginx 半关闭、未被重置；HTTP/3：已打开、Data Recvd、结束时的输出与提交时相同）；提交被接受（HTTP/1.1：nginx 在该位置提交了前端请求并按策略写出；HTTP/2：同 Z01；HTTP/3：RFC 9114 消息层在提交时接受）。

Z04 由单独的审计给出（`trusted-base.md` 第 7 节）；本节吸收了其中三条建议：F09（字段节与字节绑定，Z02）、F28/F32 的见证取值与 F33 的初始表（Z05）。

Z05：`h3_chain_witness_bound` 在 RFC 9204 附录 A 静态表（`QpackStatic.rfc_sget`）、RFC 初始动态表（`t0_rfc = dq0 0`：容量 0、无条目）与 RFC 9114 的帧类型拒绝（`reject_rfc`：§7.2.8 的保留类型与不允许出现在请求流上的类型）上执行：字段节由可执行步从 HEADERS 字节读出（`jbrun_sound`），流 0 的 GET 与流 4 的 POST（内容 `hi`）都到达后端。`h3_witness_bound_sat`：在该运行上 `h3_xsecure` 适用，流 0 的提交解码的正是从其 HEADERS 字节 `rfc_block` 解析出的字段节。

Z06：`h2_commit_final`（"closed" 严格）：提交时记录的首部节与内容在之后的每个状态都是该流的首部节与内容（已提交流在 `en` 中、`rended` 永远为真，严格档位下它只能再收 CONTINUATION，而 `in_frame` 只在帧被流接受时才改变流的首部节、内容与尾部节；R01 起被拒帧仍拼装字段块，见 E29）。`h3_commit_final`：提交时的字节是之后每个状态的接收缓冲，流保持 Data Recvd，最终 QPACK 状态给出与提交时相同的被接受请求，不需要 `rt_ok`。

Z07：`NonTrivial` 指前端至少接受一个请求、nginx 至少写出一次、后端至少提交一个请求。`h1_final_sat`、`h2_final_sat`、`h3_final_sat`：存在满足最终定理全部前提的非平凡运行，并在其上实例化结论；`h2_final_strict_sat`：同样的帧在 `H2State.p_strict` 下的运行，满足 `h2_commit_final` 的全部前提；`chain_secure_sat`：四个运行（含 Z05 的 RFC 表运行）上 `ChainSecure` 成立，且对任意来源记录成立。

Z08：基线与依赖图见 [`trusted-base.md`](trusted-base.md) 第 8 节。

### E29 帧拼装精化、H3 字段节绑定的组合、生命周期与来源见证：R01–R04

**定理**：`H2Glue.in_run_glue`、`H2Glue.in_run_ok_blk`、`H2Glue.in_run_ok_hst`、`H2Glue.hreach_glue`、`H2Glue.glue_split_witness`；`ChainSecure.h3_chain_secure_bound`；`Sat.h2_origin_fires_sat`。

**定义**：`H2Chain.keep_blk`、`H2Glue.u_step`、`H2Glue.u_run`、`H2Glue.Rf`、`H2Glue.fields_eq`、`H2Glue.in_run_z06`、`ChainSecure.LifecycleSecure1`、`ChainSecure.FieldsBound3`。

| 类别 | 内容 |
| --- | --- |
| P | E28 的全部；`H2Wire.glue`、`H2Wire.continuation`、`H2Wire.strip_headers`、`H2Wire.strip_pad`；`SecObs.trace_closed_frozen`；`H3Bound.j3reachb_reach`、`H3Bound.h3_commit_fields_bound` |
| M | 同 E28；R01 的结论只对 `glue` 接受的帧序列（字段块连续，CONTINUATION 只跟在同一流的 HEADERS 之后）陈述；HPACK 同 A7 |
| X | 同 E28 |

R01：Z06 的 `in_frame` 在帧未被流接受（`ok` 为假）时保留整个流输入，连正在拼装的字段块 `i_blk` 也不更新。若被拒的是不带 END_HEADERS 的 HEADERS 帧，随后的 CONTINUATION 就只解码自己的载荷，HPACK 状态与连接实际的解码不同。现在被拒帧经 `keep_blk` 处理：首部节、内容与尾部节不变，`i_blk` 取该帧拼装后的值。`u_step`/`u_run` 是 `H2Wire.glue` 输出单元的独立语义：字段块按到达顺序由 HPACK 解码（RFC 9113 §4.3），成为流的首部节，已有首部节时成为尾部节；DATA 载荷追加到内容。`in_run_glue`：`glue`（是否校验填充均可）接受的序列，所有帧都被接受时，`in_run` 与 `u_run` 同时失败，或在相同 HPACK 状态结束且每个流的首部节、内容、尾部节相同（`Rf`）。`in_run_ok_blk`：不论各帧是否被接受，字段块拼装与 HPACK 状态都与全部接受的运行相同。`in_run_ok_hst`：因此对任意接受标志，`in_run` 与 `u_run` 同时失败，或结束于相同的 HPACK 状态。`hreach_glue`：联合运行的每个可达状态，若其帧序列被 `glue` 接受，运行的 HPACK 状态就是 `u_run` 的；若每个帧都被接受，流输入也相同。`glue_split_witness`：字段块 `x-k: v`（增量索引）拆在被拒的 HEADERS 与 CONTINUATION 两帧上；`glue`、`u_run` 与 `in_run` 解码出整块并把条目插入动态表，而 Z06 的读法 `in_run_z06` 只解码 CONTINUATION 的载荷并失败。

R02：`h3_chain_secure_bound`：`J3ReachB` 运行在 `h3_chain_secure` 的前提下同时给出 `ChainSecure3` 与 `FieldsBound3`（每个提交所用的首部字段是从被提交字节的 HEADERS 载荷解析出的字段节的 QPACK 解码）。

R03：`LifecycleSecure1` 增加第三项：后端连接关闭后，任何一步都不再改变后端已得到的请求与 nginx 已写出的请求，后端保持关闭（`SecObs.trace_closed_frozen`）。`h2_origin_fires_sat`：在 `H2Run` 的运行上（提交列表 `[3; 1]`，后端得到两个请求），后端记录 `orgs_b2`（第 i 个请求记为第 i 个提交流的流号）与前端记录（流号本身）经提交列表一致，两个来源不同，`ChainSecure2` 的来源项因此实际生效：每个后端请求都对应一个流并带有该流的来源。

R04：`scripts/baseline.sh --strict` 在工作树与冻结基线不同时以非零状态退出；基线文件记录冻结提交、Rocq 与 Dune 的版本，以及定理、脚本、生成器、快照、`flake.nix`、`flake.lock`、`dune-project` 的散列（`trusted-base.md` 第 8 节）。

### E30 提前转发：HTTP/2 → nginx（`proxy_request_buffering off`）→ HTTP/1.1（F1–F6）

**定理**：`StreamTrace.stream_safe`、`StreamTrace.stream_no_pending_commit`；`H2Early.ereach_treach`、`H2Early.early_corresp`；`H2EarlyRun.erun_sound`、`H2EarlyRun.early_corresp_sp`、`H2EarlyRun.early_run_witness`、`H2EarlyRun.early_reset_witness`。

**定义**：`StreamTrace.TStep`、`StreamTrace.TReach`、`H2Early.ew_of`、`H2Early.pend`、`H2Early.EStep`、`H2Early.EReach`、`H2Early.EI`。

| 类别 | 内容 |
| --- | --- |
| P | E29 的全部；`CompTrace.inv_step`、`CompTrace.Inv`；`NgxH2Pair.ngx_h2_front_ws`；`H2Chain.spec_full_tr_ws_sp`、`InstH1.spec_full_stable` |
| M | nginx 关闭请求缓冲：首部节完整后立即开始上游请求，内容按 DATA 帧逐块 chunked 发送，对端半关闭时写出最后一块；流被重置时关闭上游连接；一条上游连接，正在转发的流结束前其他流等待；target 条件只对本次运行开始的请求（`rt_ok`），同 Y02 |
| X | nginx 的 H2 消息层同 `NgxH2.ngx_h2_section`、HPACK 同 A7；nginx 实际的块大小与缓冲策略不在模型中：模型里每个 DATA 帧一个 chunk |

F1：`CompTrace` 的前端只能整条写出或中止并关闭。`TStep` 在同一状态上加入提前转发：`TPart w k` 让待发字节变成 `w` 的前 `k` 个字节，并且必须延伸已发出的待发字节（前端不必知道请求最终是哪个 `w`，只需已发字节是某个合法写出的前缀）；`TDone w` 以 `w` 完成请求；`TAbort` 放弃待发请求并关闭连接。`stream_safe`：每个可达状态上，后端的请求是已完成写出的 `R`-前缀，后端未关闭时恰好停在第 |got| 个写出的末尾；证明把待发字节看作 `CompTrace` 的中止尾部，再用 `CompTrace` 的不变式。`stream_no_pending_commit`：待发字节不会产生请求。反方向是 `CompTrace.abort_reuse_breaks`：丢弃待发字节后继续使用连接，会让忠实且稳定的后端接受一个没人写过的请求，因此 `TAbort` 必须关闭连接。

F3：`ew_of x` 是 nginx 对当前输入为 `x` 的流的写出（每个 DATA 载荷一个 chunk），`pend w` 是去掉最后一块的字节。`EStep` 是联合系统：帧推进连接与流输入（`in_frame`，同 E29）；nginx 开始转发一个首部节已完整的流（`ECommit`，或流已结束时整条写出，`ECommitWhole`）；当前流的 DATA 帧延长待发字节，END_STREAM 完成请求，RST_STREAM 中止并关闭；后端事件同 `CompTrace`。`EI` 是联合不变式：已完成的流与写出一一对应（`ew_of`），已完成的流互不相同、都已开始且已结束，当前流的待发字节正是 `pend (ew_of 当前输入)`。`ereach_treach`：联合运行的第二跳是 `StreamTrace` 运行，即 nginx 在流打开期间发出的每个字节，都是它最终完成的那个请求的开头。

F4：`early_corresp`：后端第 i 个请求属于第 i 个完成的流：该流由 nginx 开始转发、对端半关闭已结束，nginx 从该流完整输入读出的请求与后端请求满足 `R_h2`；不同的后端请求对应不同的流；后端请求数不超过完成的流数。`early_corresp_sp`：RFC 后端（`spec_full_mr q`）在 nginx 实际字节上的实例。

F6：`estep_fn`/`erun` 是可执行步，`erun_sound` 证明其可靠。`early_run_witness`：在 `H2Run` 的帧上，流 1（POST /a）的 HEADERS 之后 nginx 开始转发；第一个 DATA 帧之后，线上已有一个未完成请求的字节（`s_tail` 非空，`s_fwd` 为空），后端尚无请求；END_STREAM 之后后端得到一个内容为 "hi" 的请求，`early_corresp_sp` 在该运行上实例化。`early_reset_witness`：同一个流在第一个 DATA 帧后被重置，nginx 中止并关闭连接，线上留着未完成请求的字节；后端读入全部字节后没有请求，且此后任何后端事件序列都不会产生请求。

### E31 提前转发：HTTP/3 → nginx → HTTP/1.1（F5）

**定理**：`H3Early.h3_done_app`、`H3Early.view_app`、`H3Early.front_view`、`H3Early.qreach_treach`、`H3Early.early3_corresp`；`H3EarlyRun.qrun_sound`、`H3EarlyRun.early3_corresp_sp`、`H3EarlyRun.early3_run_witness`、`H3EarlyRun.early3_reset_witness`。

**定义**：`H3Early.view`、`H3Early.ew3`、`H3Early.QStep`、`H3Early.QReach`、`H3Early.QI`、`H3Early.done_ok`。

| 类别 | 内容 |
| --- | --- |
| P | E30 的全部；`H3Wire.h3_scan3`、`H3Wire.h3_done`、`H3Wire.h3_front`、`H3Wire.h3_frames_scan3`、`H3Wire.h3_scan3_fuel`；`QpackH3.qc_step`、`QpackH3.dq_conn`；`H3Chain.f_policy`、`H3Chain.H3Req`；`NgxH2Pair.ngx_h3_front_ws` |
| M | 同 E30：nginx 在首部块完整、QPACK 能解码时开始上游请求，每个完整 DATA 帧一个 chunk，FIN 且流组装成消息时写出最后一块，流被重置时关闭上游连接；字段节在开始转发时按当时的 QPACK 状态解码；流组装失败（`h3_front` 不是 `NOk`）的结束不在模型中 |
| X | 同 E26/E27 的 HTTP/3 部分（QPACK 同 A7/A9）与 E30 |

`h3_done_app`：流的完整帧只随字节到达而增长（后来的完整帧序列以先前的为前缀）。`view` 从完整帧取出首部块与其后的 DATA 载荷（尾部节之前）；`view_app`：首部块不变，DATA 只增长；`front_view`：已结束且组装成消息 `m` 的流上，`view` 给出 `m` 的首部块与 DATA。`QStep` 是联合系统，状态含流字节、已结束与被重置的流、QPACK 连接，当前转发流记录开始时的 QPACK 状态与解码出的字段节。`QI` 是不变式：已完成的流与写出一一对应（`done_ok`：流组装成消息，按开始时的 QPACK 状态解码，写出是 `ew3`），当前流的待发字节是其当前 `view` 的 `pend`。`qreach_treach`：第二跳是 `StreamTrace` 运行。`early3_corresp`：后端第 i 个请求属于第 i 个完成的流：nginx 开始转发了它，它已结束，`H3Chain.H3Req`（开始时的 QPACK 状态）给出的请求与后端请求满足 `R_h2`；不同请求对应不同的流。`early3_corresp_sp`：RFC 后端的实例。

`early3_run_witness`：在 `H3Run` 的 QPACK 设置上（流 0 的字段节为 POST /a），HEADERS 到达后 nginx 开始转发；DATA "h" 之后线上已有一个未完成请求的字节，后端尚无请求；DATA "i" 带 FIN 后，后端得到一个内容为 "hi" 的请求。`early3_reset_witness`：流在 "h" 之后被重置，nginx 中止并关闭连接；后端读入全部字节后没有请求，且此后任何后端事件序列都不产生请求。

### E10 端到端组合（E05）

**定理**：`E2E.e2e_system`、`E2E.e2e_safe`、`E2E.h1_chain_full`。

| 类别 | 内容 |
| --- | --- |
| P | `CompRefine.prefix_by_trans`；`CompSpec.committed_ignores_provisional`；实例中 `InstH1.h1_full_indep`、`E2E.h1_ids_unique`、`E2E.h1eq_trans` |
| M | `E2E.LocalSafety`（逐跳前缀）、`E2E.Compatible`（观察传递且每个中间件中继）、`E2E.IdentityPreserving`（两端身份唯一）、`E2E.ProvisionalSuffix`；结论 `E2E.EndToEndSafe`；H1 实例的观察 `E2E.H1Eq`。结论中的身份对应偏弱（`E2E.idcorr_of_unique`），加强版本见 E12 |
| X | 中间件中继（A6，`trusted-base.md` U2）；来源记录（A13）；写出类与后端同 E1 |

`E2E.e2e_relay_needed`、`E2E.e2e_trans_needed` 说明中继与传递都不能去掉，结论不在前提里。

## 3. 全链路：现在能拼到哪里

以「H2 客户端 → nginx（H2→H1 降级）→ HAProxy → 应用」为例，逐段对应：

| 段 | 已有定理 | 粘合处需要的命题 | 状态 |
| --- | --- | --- | --- |
| 客户端 → nginx：流身份 | E5 `h2_reach_gen` | nginx 的 H2 接收按 `conn_recv` 命名流 | X，L1（只读源码） |
| nginx：HPACK → 字段节 | `Hpack.f_layer_adds_no_point`、E4 的 `sec_ok` | HPACK 解码正确 | M 已陈述，X 为 L1–L2（nginx H2/H3 随机差分在 CI） |
| nginx：流 → H1 位置 | `CompMux.one_per_stream_id`；E9 `CrossId.h3x_h1_identity`；E11 `DownOrder.h3xf_h1_identity`、`h2f_h1_identity`（写出顺序已证） | nginx 在提交一个流时转发它（A14） | 模型内已证；H3 接上 nginx 的翻译（`ngx_h3_downgrade`），H2 只到一般翻译关系 |
| nginx 降级写出 → HAProxy | E4 `pair_v2_ngx_hap`（方法, target, 内容） | 完整维度（I01）在 `qw_ok_ws` 类上的版本 | **没有定理**：`h1_full` 的写出类是 `qw_ok`，降级写出类是 `qw_ok_ws` |
| HAProxy → 应用 | HAProxy 函数模型 `hap_req` | HAProxy 交给应用的就是 `hap_req` 读出的请求 | X，L3 |

所以「全链路端到端一致性」目前是**逐段定理加显式粘合前提**，不是一条 Rocq 定理。原来有两处粘合没有任何定理；第一处（降级写出顺序与流提交顺序的对应）已由 E11 在「提交即转发」的模型上证明，剩下一处（上表加粗）是下一步最值得补的：

1. ~~降级写出顺序与流提交顺序的对应~~（E11）；
2. 完整观察维度推广到实现写出类（`qw_ok_ws`、`qw_bytes_sp`）与实现后端（字段一致定理）。

## 4. 外部实现假设汇总

| 编号 | 假设 | 出现在 | 现有证据 | 等级 |
| --- | --- | --- | --- | --- |
| A1 | 前端写出器的模型过近似真实写出器 | E1–E4 | nginx 默认配置：VST 桥接；其余写出器只读源码 | L4 / L1 |
| A2 | 后端解析器模型的读法等于真实解析器 | E1–E4 | nginx L4，HAProxy L3（部分 L4），llhttp L3，RFC 后端是规约层 | L1–L4 |
| A3 | 真实后端的读法属于某个 RFC profile（E1 的完整维度） | E1 | profile 设计逐条对应 RFC（`docs/traceability.md`）；实现模型只对 m/t/b 有一致定理 | 规约层 / 未连到实现 |
| A4 | 中止写出后关闭连接、不复用 | E2 | 无（`abort_reuse_breaks` 说明它必要） | L1 |
| A5 | 增量读取满足前缀稳定 | E2 | nginx `ngx_rd_prefix`、Node `node_feed`；其余按一次读完 | L1–L4 |
| A6 | 中间件按序原样转发（`Relay`） | E3 | 模型内：nginx 的读入转发循环满足 `Relay`（`Middle.ngx_relay_relay`，E15）；实现循环与模型的对应无证据 | 模型已证 / 实现 L1 |
| A7 | HPACK/QPACK 解码正确、静态表正确（E27 起 HTTP/2 的消息内容由模型解码器从帧中解出，A7 只剩 nginx 解码器与模型一致） | E4、E6、E27 | 独立用例对照（`validation/xcheck`）、nginx H2/H3 差分 | L2 |
| A8 | H2/H3 栈按 `conn_recv`、`QReach` 命名、结束与重置流；代理的提交点符合所声明的档位；QUIC 的 Size Known / Data Recvd 判断正确、按流可靠按序交付 | E5 | 状态机逐条对应 RFC 9113 §5.1、§6.2、§6.10，RFC 9000 §3.2 | 规约层 |
| A9 | QPACK 前缀的表无关解析 `rawof` 正确，且只在到达时解析一次 | E6 | `parse_qsec` 驱动对照 RFC 9204 附录 B 等独立用例 | L2 |
| A10 | gRPC 库按 `grpc_read_req` 读调用 | E7 | 对照 gRPC 官方文档与互通测试用例（`validation/xcheck`） | L2 |
| A11 | gRPC 代理的流映射是单射 | E7 | 无 | 未证 |
| A12 | 部署：版本、配置、拓扑与各 profile 文档一致 | 全部 | 不由证明保证 | — |
| A13 | 前端与后端各自记录的请求来源在每个位置上一致（H1 线上不带来源） | E1 | `h1_identity_origin` 说明它是 `Identity` 的必要条件；本身无证据 | 未证 |
| A14 | 降级前端在提交一个流时转发它，只用一条后端连接、连接上不写别的（`H3XF` / `H2ReachF` 的提交步） | E11 | 无；nginx 为每个请求从上游连接池取连接，多个流落到同一条连接时的先后需要单独论证 | 未证 |

## 5. 结论

在模型里已证明的：H1 单跳在全部七个维度上不走私（对任意 RFC profile），在任意交错下除边界外的全部维度不走私；H2、H3 的流身份由协议状态机生成并满足 `Gen`，开流、传输层结束与请求提交分开，提交要求消息完整（字段块完整、未重置；H3 还要求数据到齐与解码已决定）；QPACK 解码结果属于到达时解析出的那个字段节，三张表落在同一执行历史里且有先后；gRPC 的三种身份分开，消息身份与帧切分无关，在潜在消息身份空间上代理保持消息身份等价于保持调用身份，在实际观测到的消息上只有单向蕴含。

结论推到真实系统时依赖的，是第 4 节的 A1–A14。其中 A6（`Relay`）、A11（gRPC 代理单射）、A13（来源记录一致）、A14（提交即转发）和第 3 节剩下的一处粘合没有任何证据，A1 的大部分只到读源码。第 3 节第一处粘合（降级写出顺序）已在模型内证明（E11）。下一阶段若继续做精化，按收益排序：第 3 节剩下的粘合 > A6 > 把实现后端的一致定理扩到字段（解除 E1 的边界）。

<!-- e2e-fingerprints:begin (generated by scripts/check-e2e.sh --update) -->

| 对象 | 指纹 |
|---|---|
| 定理 `InstH1.h1_full` | `0c5c494d1704` |
| 定理 `InstH1.h1_full_parts` | `390188c4a8e2` |
| 定理 `InstH1.h1_full_indep` | `ead8ad1e9f03` |
| 定理 `InstH1.h1_identity_origin` | `b37983a65464` |
| 定理 `InstH1.h1_trace_semantic` | `77e4ff293cdd` |
| 定理 `CompInst.h1_trace_safe` | `6d527558fc91` |
| 定理 `CompInst.ngx_trace_safe` | `45d481137c84` |
| 定理 `CompInst.h1_chain_ngx_hap` | `94461a61b1b5` |
| 定理 `ReqFwdSp.pair_ngx_hap_sp` | `8b48c801be3c` |
| 定理 `NgxH2Pair.pair_v2_ngx_hap` | `17678d9a4f15` |
| 定理 `CompMux.mux_safe` | `6d88b7dc1e31` |
| 定理 `CompMux.h3_downgrade_id` | `798aa6ce4f95` |
| 定理 `InstIdent.h2_reach_gen` | `3a021cc3a05e` |
| 定理 `InstIdent.h2_committed_opened_ended` | `fb34333ced93` |
| 定理 `InstIdent.h2_commit_step` | `0889854cb928` |
| 定理 `InstIdent.h3_reach_gen` | `349b34a95270` |
| 定理 `InstIdent.h3_committed_complete` | `ae86d4e04b90` |
| 定理 `InstIdent.commit_any_order_gen` | `82e543541238` |
| 定理 `QpackH3.h3_qpack_decides` | `229182cca017` |
| 定理 `InstQpack.dq_conn_sound_arrival` | `56bcdb15d448` |
| 定理 `Grpc.grpc_server_st_profile_free` | `7218fde3f52d` |
| 定理 `InstGrpc.grpc_proxy_msg_id_space` | `9c61bc69d79c` |
| 定理 `InstGrpc.grpc_proxy_obs_msg_ids` | `f507d6e154e5` |
| 定理 `InstGrpc.grpc_msgs_full` | `d10c01c9e2d1` |
| 定理 `InstGrpc.grpc_msg_ends_body` | `da112767add4` |
| 定理 `InstIdent.h3x_reach_gen` | `baae84b5b8e6` |
| 定理 `InstIdent.h3x_commit_accepted` | `929c9bd30024` |
| 定理 `InstIdent.h3x_commit_header` | `4fae6373078e` |
| 定理 `InstIdent.h3_header_decided_not_accepted` | `396fb2dd2525` |
| 定理 `Legacy.legacy_shape_obsby` | `addff0687a67` |
| 定理 `Legacy.h1_full_legacy` | `4974820a37f6` |
| 定理 `ProfileRefine.safety_preservation` | `3e7f47b900ae` |
| 定理 `ProfileRefine.profile_update_keeps` | `d3269b01a79b` |
| 定理 `CrossId.h3x_h1_identity` | `e3d9f9f96d1e` |
| 定理 `CrossId.h3x_downgrade_id` | `aeeeec613949` |
| 定理 `CrossId.h2_downgrade_id` | `fd95281dfe6c` |
| 定理 `E2E.e2e_system` | `e2909a5468e4` |
| 定理 `E2E.e2e_safe` | `dfc0adb38d3e` |
| 定理 `E2E.h1_chain_full` | `d3269b01a79b` |
| 定理 `DownOrder.h3xf_downgrade_order` | `fd95281dfe6c` |
| 定理 `DownOrder.h3xf_h1_identity` | `25076ebb2b99` |
| 定理 `DownOrder.h2f_downgrade_order` | `82f94d261d25` |
| 定理 `DownOrder.h2f_h1_identity` | `e19bef025627` |
| 定理 `DownOrder.ngx_h3_downgrade` | `992747b42eaf` |
| 定理 `InstIdent.h3x_decode_error_never_committed` | `e6198495766f` |
| 定理 `InstIdent.h3x_decode_error_live` | `608ffdb05ff3` |
| 定理 `E2E.idcorr_of_unique` | `5926df882647` |
| 定理 `E2E.e2e_safe_mapped` | `64323ecf4646` |
| 定理 `E2E.e2e_system_life` | `295b5974f7e1` |
| 定理 `E2E.h1_chain_mapped` | `6e488b8ea3ef` |
| 定理 `E2E.e2e_swap` | `7062f6b96a2c` |
| 定理 `DownOrder.qsched_fifo_order` | `8b10a02d78c1` |
| 定理 `DownOrder.qsched_pool_breaks` | `f5c878892a50` |
| 定理 `H3Live.h3x_live_corresp` | `9e3f45dfaacc` |
| 定理 `H3Live.h3x_live_rfc` | `a68c68a9c16c` |
| 定理 `H3Live.h3x_error_rfc` | `bba51f1eb0f0` |
| 定理 `TraceRefine.trace_refines` | `f4d5f5ba7aab` |
| 定理 `TraceRefine.trace_safety_preservation` | `006fbb0ee60b` |
| 定理 `TraceRefine.close_matters` | `6ad6fb34cd7c` |
| 定理 `TraceRefine.h1_profile_trace_safe` | `8537eceab2ec` |
| 定理 `CloseExec.spec_complete_close` | `562d0764f34d` |
| 定理 `CloseExec.spec_close_agree` | `1f0a471e8ee2` |
| 定理 `TraceRefine.profile_trace_refines_close` | `f3198e2fba62` |
| 定理 `TraceRefine.h1_profile_trace_safe_close` | `4de16ea4be6d` |
| 定理 `Middle.relay_reach` | `b36018de3576` |
| 定理 `Middle.ngx_relay_relay` | `e8530866ec76` |
| 定理 `Middle.ngx_relay_steps` | `49382460da80` |
| 定理 `Middle.ngx_hap_chain_relay` | `c2fd37afd3e4` |
| 定理 `Middle.ngx_rfc_chain_relay` | `a64be60822bb` |
| 定理 `Middle.ngx_relay_part_needed` | `1f2b0d436f92` |
| 定理 `NgxFull.ngx_req_agree_full` | `73b8d4cc0a66` |
| 定理 `NgxFull.ngx_full_exact` | `e4417281a9ef` |
| 定理 `NgxFull.ngx_full` | `1561fdaabe9b` |
| 定理 `NgxFull.ngx_drops_fields` | `a769d7e03e40` |
| 定理 `RelayClose.ngx_relay_close_prefix` | `1003331d50f6` |
| 定理 `RelayClose.ngx_relay_close_mr` | `c2fdc410e776` |
| 定理 `RelayClose.ngx_hap_chain_relay_close` | `f28c1a7b0654` |
| 定理 `RelayClose.ngx_rfc_chain_relay_close` | `df3e5aa46a81` |
| 定理 `RelayClose.ngx_relay_close_stops` | `e923f770eac3` |
| 定理 `TraceFull.profile_trace_safe_compat` | `de48c94be373` |
| 定理 `TraceFull.h1_full_trace_safe_close` | `ea99484b577c` |
| 定理 `TraceFull.h1_profile_trace_semantic` | `c0b00c8c0dfa` |
| 定理 `SpFull.h1_full_sp` | `e0c64f533781` |
| 定理 `SpFull.h1_full_sp_trace_safe_close` | `4444380086e5` |
| 定理 `NgxPolicy.ngx_fwd_policy` | `5b0ae654b29f` |
| 定理 `NgxPolicy.ngx_relay_close_policy` | `e1e01e5203d1` |
| 定理 `NgxPolicy.ngx_reads_close_mr` | `0a7e043e7d4a` |
| 定理 `NgxPolicy.ngx_reads_full_mr` | `d3269b01a79b` |
| 定理 `NgxPolicy.ngx_relay_close_after_close` | `d6f34544c647` |
| 定理 `NgxE2E.ngx_e2e_chain` | `aeeeec613949` |
| 定理 `NgxE2E.ngx_e2e_semantic` | `460e4e8d5aee` |
| 定理 `NgxE2E.ngx_e2e` | `c855a156926d` |
| 定理 `NgxE2E.ngx_policy_rewrites` | `9e2d52633ec6` |
| 定理 `HapFull.hap_req_agree_full` | `c71d76b72d65` |
| 定理 `HapFull.hap_full_exact` | `6a0fe8457e07` |
| 定理 `HapFull.hap_full` | `4a6f891f11ac` |
| 定理 `HapFull.hap_full_sp` | `619bb3fc19bf` |
| 定理 `HapFull.hap_drops_us` | `26ed0906f604` |
| 定理 `ScopeCompose.ngx_chain_gen` | `8545fe7a0c7b` |
| 定理 `ScopeCompose.ngx_chain_semantic` | `524b43b1c5d4` |
| 定理 `ScopeCompose.ngx_scope_in_hap` | `0bb331ad0078` |
| 定理 `ScopeCompose.ngx_hap_e2e_semantic` | `5604b815073b` |
| 定理 `ScopeCompose.ngx_hap_e2e` | `0f44bcdeabda` |
| 定理 `ScopeCompose.scope_strict` | `fe10a5c068e2` |
| 定理 `ClosePolicy.close_policy_refines` | `f5576023677e` |
| 定理 `ClosePolicy.close_policy_safe` | `410fb0096086` |
| 定理 `ClosePolicy.ngx_close_refines` | `e700b0c8e202` |
| 定理 `ClosePolicy.ngx_close_trace_safe` | `f6a288ab8088` |
| 定理 `ClosePolicy.ngx_close_policy_matters` | `9d34853db12a` |
| 定理 `Security.chain_security` | `8ca4703fad16` |
| 定理 `Security.ngx_rfc_security` | `73fd090ac968` |
| 定理 `Security.ngx_hap_security` | `165f91d63c29` |
| 定理 `Security.ngx_rfc_connection_traces` | `f07974127d25` |
| 定理 `SecTight.reach_two_unread` | `0a29e62d7aaf` |
| 定理 `SecTight.h1_sp_two_unread` | `0cc3f8e491a5` |
| 定理 `SecTight.ngx_full_close` | `c18f59efd766` |
| 定理 `SecTight.ngx_read_close_prefix` | `8e021878f8ff` |
| 定理 `SecTight.ngx_reads_close_at` | `9ef208b90b45` |
| 定理 `SecTight.chain_security_close` | `87b98115a090` |
| 定理 `SecTight.ngx_chain_semantic_indep` | `31abb64c328f` |
| 定理 `SecTight.ngx_chain_identity_origin` | `7e90ffb4278a` |
| 定理 `SecTight.ngx_chain_origin_hops` | `4c7f9a64056e` |
| 定理 `SecTight.ngx_hop1_identity_origin` | `95a01f8f33fe` |
| 定理 `SecTight.ngx_chain_origin_mismatch` | `da6230a9c4d4` |
| 定理 `SecTight.ngx_chain_hop_origin_not_needed` | `d3269b01a79b` |
| 定理 `ChainTrace.jreach_parts` | `e2909a5468e4` |
| 定理 `ChainTrace.chain_trace_safe` | `d6f34544c647` |
| 定理 `ChainTrace.chain_trace_semantic` | `aeeeec613949` |
| 定理 `ChainTrace.ngx_rfc_chain_trace` | `e3d9f9f96d1e` |
| 定理 `ChainBatch.chain_fwd` | `ac3f57c40c35` |
| 定理 `ChainBatch.chain_trace_batch` | `b70d4b85141f` |
| 定理 `ChainBatch.ngx_rfc_chain_batch` | `467cc2bde475` |
| 定理 `ChainRun.jrun_sound` | `a342ade69f38` |
| 定理 `ChainRun.chain_run_witness` | `70853b1801eb` |
| 定理 `ChainRun.chain_run_safe` | `aef2da7a86f5` |
| 定理 `HapTrace.hap_req_app` | `03c69e99d672` |
| 定理 `HapTrace.hap_full_stable` | `7a1760273ede` |
| 定理 `HapTrace.hap_trace_safe` | `3314dbe36395` |
| 定理 `HapTrace.ngx_hap_chain_trace` | `6b898bc26fac` |
| 定理 `HapTrace.ngx_hap_chain_semantic` | `a38dfe70b960` |
| 定理 `HapTrace.ngx_hap_chain_batch` | `54fbb03eee12` |
| 定理 `SecLattice.origin_order` | `f111e8bfa96d` |
| 定理 `SecLattice.request_origin_semantic` | `83f280fbc54f` |
| 定理 `SecLattice.four_suffice` | `44a4e6bd5340` |
| 定理 `SecLattice.indep_request` | `3601f69975a7` |
| 定理 `SecLattice.indep_origin` | `f27648c18732` |
| 定理 `SecLattice.indep_boundary` | `fc9904746681` |
| 定理 `SecLattice.indep_conn` | `02d13561f84e` |
| 定理 `SecObs.five_from_four` | `d588730f7c83` |
| 定理 `SecObs.obs_good` | `b719e33f657c` |
| 定理 `SecObs.obs_indep_boundary` | `1e26ff2e3519` |
| 定理 `SecObs.obs_indep_request` | `ef4bbec9ac8b` |
| 定理 `SecObs.obs_indep_origin` | `cc1d37a39830` |
| 定理 `SecObs.obs_indep_conn` | `414402ef3b4a` |
| 定理 `SecObs.close_at_reads` | `889cdf65615d` |
| 定理 `SecObs.close_at_relay` | `521f7e27b095` |
| 定理 `SecObs.chain_obs_secure` | `d60e5c216e75` |
| 定理 `SecObs.trace_closed_frozen` | `e421349a3a94` |
| 定理 `ChainOrigin.chain_trace_semantic_indep` | `26b6bb5dc826` |
| 定理 `ChainOrigin.chain_trace_identity_origin` | `6c36443ec779` |
| 定理 `ChainOrigin.chain_trace_semantic_iff` | `ae69c81a33c6` |
| 定理 `ChainOrigin.chain_trace_origin_hops` | `48f095f0fb36` |
| 定理 `ChainOrigin.chain_trace_origin_mismatch` | `5c8d18614ec4` |
| 定理 `ChainOrigin.chain_trace_hop_origin_not_needed` | `c402d837bceb` |
| 定理 `ChainRelay.relay_mstream` | `0a4cde6740d8` |
| 定理 `ChainRelay.chain_trace_relay` | `87d7f1f49b65` |
| 定理 `ChainRelay.chain_trace_relay_back` | `8581858de9f1` |
| 定理 `ChainRelay.chain_trace_hop2` | `f5e11c4b6fe9` |
| 定理 `ChainRelay.ngx_rfc_chain_trace_e2e` | `32dd32d88eb3` |
| 定理 `H2Chain.spec_full_exact_ws` | `bac0cc3f8de2` |
| 定理 `H2Chain.qw_ok_ws_rt_of_ok` | `21a3097b088b` |
| 定理 `H2Chain.h2tr_policy` | `7a461479faa2` |
| 定理 `H2Chain.hreach_h2f` | `e47002b1d1c4` |
| 定理 `H2Chain.hreach_reach2` | `9f0f2000849f` |
| 定理 `H2Chain.h2_chain_safe` | `70c2467ef980` |
| 定理 `H2Chain.h2_chain_corresp` | `a11307bc9107` |
| 定理 `H2Run.hrun_sound` | `6e3292b6aee8` |
| 定理 `H2Run.chain_h2_witness` | `90d0854fd5d7` |
| 定理 `H2Run.chain_h2_witness_corresp` | `f373dc5701f0` |
| 定理 `H3Chain.h3s_h3xf` | `b140fba1ce87` |
| 定理 `H3Chain.j3reach_h3xf` | `58ec3137379a` |
| 定理 `H3Chain.h3_chain_safe` | `c48851967ba9` |
| 定理 `H3Chain.h3_chain_corresp` | `ca0a3e0384a5` |
| 定理 `H2Chain.hreach_inputs` | `b950ae84d4db` |
| 定理 `H2Chain.h2_commit_input_bound` | `81cc6ce7a52a` |
| 定理 `H2Chain.h2_commit_fields_exact` | `90ca438e0e0c` |
| 定理 `H2Chain.h2_commit_body_exact` | `00de34f453c5` |
| 定理 `H2Chain.spec_full_exact_ws_sp` | `450dcb38f65e` |
| 定理 `H2Chain.h2_chain_corresp_sp` | `5d6d666c18c2` |
| 定理 `H2Run.chain_h2_witness_bound` | `23a4554e4131` |
| 定理 `H3Chain.h3_hrt_global_false` | `e3f4c95db849` |
| 定理 `H3Chain.h3_chain_corresp_sp` | `996bd1073879` |
| 定理 `H3Run.j3run_sound` | `61bf9745ffe2` |
| 定理 `H3Run.chain_h3_witness` | `c9fd11cf8b4f` |
| 定理 `H3Run.chain_h3_witness_corresp` | `c12c527aa818` |
| 定理 `SFChain.hreach_run` | `2848ae67d0a7` |
| 定理 `SFChain.hreach_commit_log` | `f233e3f7286a` |
| 定理 `SFChain.h2_chain_store_forward` | `ba81b6e804ac` |
| 定理 `SFChain.h3_chain_store_forward` | `a6db083bd196` |
| 定理 `CrossOrigin.h2_origin_corresp` | `994682ba1507` |
| 定理 `CrossOrigin.h2_origin_iff` | `25a970de6abc` |
| 定理 `CrossOrigin.h3_origin_corresp` | `11f6ed2aa8f7` |
| 定理 `CrossOrigin.h2_origin_positional_fails` | `574542090afe` |
| 定理 `CrossOrigin.h3_origin_positional_fails` | `7aff7ba551be` |
| 定理 `XSpec.xsecure_prefix` | `0bd0d7e2413b` |
| 定理 `XSpec.h1_xsecure` | `d00d0f900fe0` |
| 定理 `XSpec.h2_xsecure` | `df19be803436` |
| 定理 `XSpec.h3_xsecure` | `1f38db63f126` |
| 定理 `SFChain.h2_commit_final` | `db8c98dd87e3` |
| 定理 `SFChain.h3_commit_final` | `cfffefaf8646` |
| 定理 `H2Accept.ngx_split` | `a105601037e1` |
| 定理 `H2Accept.h2_impl_rfc` | `0ca8d7c0a6ee` |
| 定理 `H2Accept.h2_commit_accepted` | `4e14114b58f1` |
| 定理 `H2Accept.h2_dev_commit` | `4cee0e932e5c` |
| 定理 `H2Accept.h2_witness_compat` | `513f4d3324fe` |
| 定理 `H3Bound.j3reachb_reach` | `e949266f9314` |
| 定理 `H3Bound.binv_reach` | `eceab7280710` |
| 定理 `H3Bound.qpack_section_input_bound` | `33b8bf55cf5e` |
| 定理 `H3Bound.h3_commit_fields_bound` | `b5dc8ee770f9` |
| 定理 `H3Bound.jbrun_sound` | `53fb01681b76` |
| 定理 `H3Bound.h3_chain_witness_bound` | `d3269b01a79b` |
| 定理 `H3Bound.h3_witness_bound_sat` | `aeeeec613949` |
| 定理 `ChainSecure.h1_chain_secure` | `a2de2dc4d00d` |
| 定理 `ChainSecure.h2_chain_secure` | `92280c98a494` |
| 定理 `ChainSecure.h3_chain_secure` | `87456679e261` |
| 定理 `Sat.h1_final_sat` | `2e20f765b5c8` |
| 定理 `Sat.h2_final_sat` | `dbe8f44c7e06` |
| 定理 `Sat.h2_final_strict_sat` | `45169a8a0477` |
| 定理 `Sat.h3_final_sat` | `fa3d547b5539` |
| 定理 `Sat.chain_secure_sat` | `e1204c843dfc` |
| 定理 `ChainSecure.h3_chain_secure_bound` | `ad224ba83c16` |
| 定理 `Sat.h2_origin_fires_sat` | `9b394e97f7dd` |
| 定理 `H2Glue.in_run_glue` | `b48ddc4d15a7` |
| 定理 `H2Glue.in_run_ok_blk` | `3a220c0df491` |
| 定理 `H2Glue.in_run_ok_hst` | `0e876eecbed5` |
| 定理 `H2Glue.hreach_glue` | `caaae12b2fbb` |
| 定理 `H2Glue.glue_split_witness` | `82949775a5bb` |
| 定理 `StreamTrace.stream_safe` | `03dc9bd738f2` |
| 定理 `StreamTrace.stream_no_pending_commit` | `eeb724c397cb` |
| 定理 `H2Early.ereach_treach` | `966b35c6080f` |
| 定理 `H2Early.early_corresp` | `f2a7e8a3932d` |
| 定理 `H2EarlyRun.erun_sound` | `5f9866e28cb0` |
| 定理 `H2EarlyRun.early_corresp_sp` | `6265b11d4fab` |
| 定理 `H2EarlyRun.early_run_witness` | `c2e59c2d25a9` |
| 定理 `H2EarlyRun.early_reset_witness` | `e93bfb009d76` |
| 定理 `H3Early.h3_done_app` | `d7958c2265ee` |
| 定理 `H3Early.view_app` | `582bdfa32e46` |
| 定理 `H3Early.front_view` | `0de8a16194aa` |
| 定理 `H3Early.qreach_treach` | `06f7b36be0ee` |
| 定理 `H3Early.early3_corresp` | `b73767adfbd7` |
| 定理 `H3EarlyRun.qrun_sound` | `4d7ae7d9a1aa` |
| 定理 `H3EarlyRun.early3_corresp_sp` | `2498b1f4577f` |
| 定理 `H3EarlyRun.early3_run_witness` | `05c374766d26` |
| 定理 `H3EarlyRun.early3_reset_witness` | `23ef94f79209` |
| 定义 `ReqFwd.qw_ok` | `7665ecd673cf` |
| 定义 `InstH1.W_h1` | `7cc8148016cc` |
| 定义 `InstH1.h1_lreq_of` | `1501323cc63c` |
| 定义 `InstH1.h1_read` | `f74540a574c4` |
| 定义 `InstH1.h1_sent` | `01cf97506297` |
| 定义 `CompSpec.prefix_by` | `f32c56c789d1` |
| 定义 `CompSpec.same_meaning` | `b55d6bd14280` |
| 定义 `CompSpec.Full` | `2236344ee2e4` |
| 定义 `CompSpec.Identity` | `9cd4bae7802c` |
| 定义 `CompSpec.IdPreserving` | `e61eac15b6de` |
| 定义 `CompIdent.Gen` | `8d81b11c1a2c` |
| 定义 `CompCompose.Relay` | `558bb1d8088b` |
| 定义 `CompTrace.Reach` | `08218b5373dc` |
| 定义 `InstIdent.opened_by` | `ef078214bef1` |
| 定义 `InstIdent.ended_by` | `b2637ed59abc` |
| 定义 `InstIdent.hb_next` | `4e0d8566bfef` |
| 定义 `InstIdent.reset_by` | `4041268b6fd1` |
| 定义 `InstIdent.ready` | `fc6b5576b0d2` |
| 定义 `InstIdent.committed_by` | `a559b10427b4` |
| 定义 `InstIdent.H2Reach` | `0546f59202db` |
| 定义 `InstIdent.QReach` | `c4e188c9922d` |
| 定义 `InstQpack.HRun` | `39257d2ce262` |
| 定义 `InstQpack.ArrivalCorrespondence` | `28568ab51e2f` |
| 定义 `InstGrpc.msgs_on` | `cf509104bef7` |
| 定义 `InstGrpc.obs_msgs` | `47e1324ec99f` |
| 定义 `InstGrpc.msg_ends` | `974d44af42cc` |
| 定义 `InstGrpc.msg_lreqs` | `7dde66aa8c2d` |
| 定义 `InstIdent.HeaderDecided` | `a19de5aef20a` |
| 定义 `InstIdent.HeaderAccepted` | `17e23fb7db70` |
| 定义 `InstIdent.MessageDecided` | `5051f1dd6866` |
| 定义 `InstIdent.RequestAccepted` | `3982d9c46304` |
| 定义 `InstIdent.commit_ok` | `3bd42c62f43c` |
| 定义 `InstIdent.H3X` | `59acbb0f86f6` |
| 定义 `Legacy.LegacyShape` | `af55b1d86ab1` |
| 定义 `Legacy.K_old` | `f997000dd8cb` |
| 定义 `ProfileRefine.RefinesBy` | `f81fdc37795a` |
| 定义 `CrossId.DowngradeOrder` | `5b943424885b` |
| 定义 `E2E.LocalSafety` | `374c2d8131d2` |
| 定义 `E2E.Compatible` | `a0470a69ea81` |
| 定义 `E2E.IdentityPreserving` | `3b96f40d6b56` |
| 定义 `E2E.LifecycleSafe` | `cf0f62b16ea8` |
| 定义 `E2E.EndToEndSafe` | `8251368d150f` |
| 定义 `E2E.H1Eq` | `c12920bc9952` |
| 定义 `DownOrder.H3XF` | `85bff4f98bcc` |
| 定义 `DownOrder.H2ReachF` | `2403a9e87b63` |
| 定义 `DownOrder.ngx_h3_fwd` | `8ca40179ac76` |
| 定义 `E2E.ProvisionalSuffix` | `708e5dec87ec` |
| 定义 `E2E.HopM` | `c55933d40312` |
| 定义 `E2E.chain_map` | `c2298665ee8a` |
| 定义 `E2E.EndToEndId` | `6c4c5550d20e` |
| 定义 `E2E.Erases` | `690cc968e7ce` |
| 定义 `DownOrder.QSched` | `1208325b4623` |
| 定义 `H3Live.qprefix_parse` | `785c7c4fcae7` |
| 定义 `QpackStatic.qpack_static` | `bb9e395bdc5a` |
| 定义 `TraceRefine.RefinesClose` | `1bcd5444a717` |
| 定义 `TraceRefine.StRel` | `b357533c4ec6` |
| 定义 `CloseExec.close_of` | `3e7b1b0268cd` |
| 定义 `Middle.RReach` | `242d831fb2a6` |
| 定义 `Middle.ngx_relay` | `4a9be1dac9b3` |
| 定义 `NgxFull.ngx_full_mr` | `13dfc1411cde` |
| 定义 `NgxFull.R_ngx` | `65732b51e957` |
| 定义 `NgxFull.W_ngx` | `e6241ce668a9` |
| 定义 `NgxFull.N_ngx` | `c5dd20a80d53` |
| 定义 `RelayClose.ngx_relay_close` | `ba221865d626` |
| 定义 `TraceFull.ReqSimCompat` | `32896c23773a` |
| 定义 `SpFull.h1_sent_sp` | `74881f0512fd` |
| 定义 `NgxPolicy.NgxPolicy` | `23bf62e90b7e` |
| 定义 `NgxPolicy.ngx_reads_close` | `7e21f148dedc` |
| 定义 `NgxPolicy.ngx_full_mr_close` | `c97d66cef602` |
| 定义 `NgxE2E.R_e2e` | `0ea458043e50` |
| 定义 `NgxE2E.W_e2e` | `33f5c0ccea18` |
| 定义 `NgxE2E.N_e2e` | `1b02f50b3f71` |
| 定义 `HapFull.hap_full_mr` | `4b5d1d262795` |
| 定义 `HapFull.R_hap` | `39fa25cf0afd` |
| 定义 `HapFull.keep_hap` | `31c3d21ee17b` |
| 定义 `HapFull.N_hap` | `33ed20c2dbb9` |
| 定义 `ScopeCompose.R_chain` | `e9db03921dab` |
| 定义 `ScopeCompose.BackSem` | `f74932a50b1e` |
| 定义 `ScopeCompose.N_chain` | `f7f13e1fc4fb` |
| 定义 `ClosePolicy.with_close` | `1f70118edcd9` |
| 定义 `ClosePolicy.ngx_close_mr` | `19f22694ce3d` |
| 定义 `Security.BoundaryI` | `c915dc79cb99` |
| 定义 `Security.RequestI` | `702fa02aec86` |
| 定义 `Security.OriginI` | `4b024d6a465c` |
| 定义 `Security.OrderI` | `ddea8fb8e0a2` |
| 定义 `Security.ConnI` | `7233127ee5b1` |
| 定义 `SecTight.ngx_read_close` | `5825b69e1180` |
| 定义 `ChainTrace.fwd_of` | `ab1b5891ae17` |
| 定义 `ChainTrace.JStep` | `73b71b2b726e` |
| 定义 `ChainTrace.JReach` | `91c81700ca24` |
| 定义 `ChainTrace.Mid` | `d74586742a46` |
| 定义 `ChainTrace.JInv` | `0918a55ac88b` |
| 定义 `ChainBatch.Fwd` | `cbb983671e5a` |
| 定义 `ChainBatch.chain_batch` | `374273999b09` |
| 定义 `ChainRun.step_fn` | `109f368c63fa` |
| 定义 `ChainRun.jstep_fn` | `277b5a6b95bd` |
| 定义 `ChainRun.jrun` | `f7ac941591b2` |
| 定义 `SecLattice.CloseL` | `f08ad276ed68` |
| 定义 `SecObs.cobs` | `f95a4cc33538` |
| 定义 `SecObs.BoundaryO` | `1701c72919d0` |
| 定义 `SecObs.RequestO` | `1857e08c47eb` |
| 定义 `SecObs.OriginO` | `7ad719e179aa` |
| 定义 `SecObs.OrderO` | `5c200ee0fd1b` |
| 定义 `SecObs.ConnO` | `6f93f214b075` |
| 定义 `SecObs.Secure` | `04b3b3c15ad1` |
| 定义 `SecObs.close_at` | `aba68ca8d190` |
| 定义 `SecObs.obs_chain` | `5788c51f018b` |
| 定义 `ChainOrigin.j_mid` | `8ff34484eb6b` |
| 定义 `ChainRelay.take_ok` | `530626b2f6b5` |
| 定义 `H2Chain.qw_full_ws` | `13d44a262809` |
| 定义 `H2Chain.h2tr` | `eafee5bf15ff` |
| 定义 `H2Chain.h2_req` | `27b8b00bc4cd` |
| 定义 `H2Chain.R_h2` | `626052f3ff25` |
| 定义 `H2Chain.HStep` | `6610ba395160` |
| 定义 `H2Chain.HReach` | `aefc0179d810` |
| 定义 `H3Chain.H3S` | `4c51dd75ce1b` |
| 定义 `H3Chain.J3Step` | `4abe151aad02` |
| 定义 `H3Chain.J3Reach` | `575f2e2598e3` |
| 定义 `H3Chain.H3Req` | `50ae30890805` |
| 定义 `H2Chain.sin` | `f2230c62b8f1` |
| 定义 `H2Chain.in_frame` | `ca990d862bea` |
| 定义 `H2Chain.in_run` | `73310dabe305` |
| 定义 `H2Chain.rt_ok` | `c000628821a6` |
| 定义 `CrossOrigin.OriginAgree` | `22958ae55c46` |
| 定义 `XSpec.XSecure` | `b1bed9e16de0` |
| 定义 `H2Accept.H2ImplementationAccepted` | `fb2184c2d5c4` |
| 定义 `H2Accept.H2RFCMessageAccepted` | `3ff6f5cab2d3` |
| 定义 `H2Accept.H2Compat` | `c3261fd2b59b` |
| 定义 `H3Bound.QSectionBound` | `eab1773ee80a` |
| 定义 `H3Bound.H3SB` | `5cffe8755c33` |
| 定义 `H3Bound.J3ReachB` | `d7af78b48a4a` |
| 定义 `H3Bound.reject_rfc` | `71bcb79914ef` |
| 定义 `H3Bound.t0_rfc` | `38f9628cfbe0` |
| 定义 `ChainSecure.ChainSecure` | `726a6afb4602` |
| 定义 `ChainSecure.BoundaryHop` | `16ec13708c2d` |
| 定义 `ChainSecure.ChainSecure1` | `ff28682426a4` |
| 定义 `ChainSecure.ChainSecure2` | `a38a85d5f8da` |
| 定义 `ChainSecure.ChainSecure3` | `c4c7fa850c16` |
| 定义 `Sat.NonTrivial1` | `45b8e9933787` |
| 定义 `Sat.NonTrivial2` | `7a16393a22e3` |
| 定义 `Sat.NonTrivial3` | `479b451e7522` |
| 定义 `H2Chain.keep_blk` | `a92e21008961` |
| 定义 `ChainSecure.LifecycleSecure1` | `43cfdd898900` |
| 定义 `ChainSecure.FieldsBound3` | `eb2739f4ca7f` |
| 定义 `H2Glue.u_step` | `33e41fea1879` |
| 定义 `H2Glue.u_run` | `ea015e4320cb` |
| 定义 `H2Glue.Rf` | `b7c5b50eb587` |
| 定义 `H2Glue.fields_eq` | `5beeac4394ab` |
| 定义 `H2Glue.in_run_z06` | `6ebff3ecf573` |
| 定义 `StreamTrace.TStep` | `33d1a53c96e2` |
| 定义 `StreamTrace.TReach` | `d386958726d1` |
| 定义 `H2Early.ew_of` | `d062ccfeede8` |
| 定义 `H2Early.pend` | `61cc71225cc1` |
| 定义 `H2Early.EStep` | `7522697e61d5` |
| 定义 `H2Early.EReach` | `03498699ea5a` |
| 定义 `H2Early.EI` | `0eb66069e89e` |
| 定义 `H3Early.view` | `1fe87043a503` |
| 定义 `H3Early.ew3` | `ecd16b110419` |
| 定义 `H3Early.QStep` | `bda308d2b666` |
| 定义 `H3Early.QReach` | `5990232584e6` |
| 定义 `H3Early.QI` | `2890557b0ecc` |
| 定义 `H3Early.done_ok` | `e5ea30e45caf` |

<!-- e2e-fingerprints:end -->
