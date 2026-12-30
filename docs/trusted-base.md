# 可信基收缩（E06）

本文是 End-to-End Composition & Proof Migration 阶段第 E06 项：对顶层定理的每个前提分类，目标是逐渐减少「未建立」，并写清每个外部假设的证据边界。它承接 [`assurance-e2e.md`](assurance-e2e.md) 的 P/M/X 三分法，把 M 中「本应由定理给出、但目前还没有」的部分单独列为 U。

本项目只做形式化证明和模型中的见证，不在真实软件或真实环境中复现。

## 0. 四类前提

| 类别 | 含义 | 判定 |
| --- | --- | --- |
| **Proved** | 已由其他 Rocq 定理消去 | 在 Rocq 里由引用的定理推出，CI 检查不依赖公理 |
| **Model** | 模型明确要求的条件 | 是定理陈述的范围选择（profile 档、写出类、整段输入），不打算证明 |
| **External** | 对模型外实现或部署的假设 | 只能靠代码层证明、精化、实测或读源码；证据等级沿用 L1–L4 |
| **Unresolved** | 两个模型层之间尚未建立的连接 | 两边都在 Rocq 里，但中间缺一条定理；目标是把它变成 Proved |

## 1. 本阶段新增的顶层定理

### 1.1 `E2E.e2e_system`（E05）

`WellFormed ∧ LocalSafety ∧ Compatible ∧ IdentityPreserving ∧ ProvisionalSuffix ⇒ EndToEndSafe`，抽象组件模型，任意个中间件。评审 R02、R04 之后，这条定理的身份结论与生命周期前提都偏弱，见 1.6；它保留作为较弱的版本。

| 前提 | 类别 | 说明 |
| --- | --- | --- |
| WellFormed（各组件的列表是其事件轨迹的 `committed`） | Model | 由陈述的形状给出 |
| `LocalSafety`（每一跳 `prefix_by R`） | Model（抽象层） | 实例中由单跳定理给出，见 1.2 |
| `Compatible`：`R` 传递 | Model | 实例中证明（`E2E.h1eq_trans`）；`E2E.e2e_trans_needed` 说明不能去掉 |
| `Compatible`：`RelayAll` | Model | 实例中是外部假设，见 1.2；`E2E.e2e_relay_needed` 说明不能去掉 |
| `IdentityPreserving`（两端身份唯一） | Model | 实例中证明：H1 按位置（`E2E.h1_ids_unique`），H2/H3 由 `CompIdent.Gen`。**注意**：结论中的 `IdCorr` 由它单独推出（`E2E.idcorr_of_unique`），不反映实际转发对应，见 1.6 |
| `ProvisionalSuffix`（分析的轨迹之后只有临时事件；原名 `LifecycleSafe`） | Model | `CompSpec.committed_ignores_provisional`；只允许后缀，见 1.6 的 `LifecycleSafe` |

**非循环。** 每个前提只谈一跳或一个组件；结论谈（首发送方, 末接收方）这一对，它只在 `LocalSafety` 的首尾两项里分别出现一次。`e2e_relay_needed`、`e2e_trans_needed` 给出「其余前提成立、结论不成立」的系统，所以结论没有藏在前提里。

### 1.2 `E2E.h1_chain_full`（E05 的 HTTP/1.1 实例）

两跳 RFC 后端，观察 `H1Eq`：来源、内容（方法、target、版本、内容）、Authority 与全部字段（在 SP 串长度下）。身份与边界是单跳内的名字，不跨跳比较。

| 前提 | 类别 | 证据 |
| --- | --- | --- |
| `Forall qw_ok ws1`、`Forall qw_ok ws2` | Model；推到真实前端是 External | nginx、HAProxy、HAProxy 位置写出器、Pingora 的写出类已证明在 `qw_ok` 内（Proved，`Legacy.rfc_pair_full`）；真实写出器属于写出类：nginx 默认配置 L4，其余 L1 |
| 单跳 1、单跳 2 的 `Full` | **Proved** | `InstH1.h1_full_indep` |
| 两跳的来源记录一致 | External（A13） | 线上没有来源字段；`InstH1.h1_identity_origin` 说明它是 `Identity` 的必要条件 |
| B 的中继：`prefix_by H1Eq (h1_sent ws2) (h1_read ws1)` | External + **U2** | 中间件按读入顺序转发、不改写观察到的维度。（方法, target, 内容）维度上，nginx 的读入转发循环已在模型中证明（`Middle.ngx_relay_relay`、`Middle.ngx_hap_chain_relay`）；`Full` 的字段与 Authority 维度上还没有（nginx 改写 Host，见 U3） |
| 两端身份唯一 | **Proved** | `E2E.h1_ids_unique` |
| `H1Eq` 传递 | **Proved** | `E2E.h1eq_trans` |

### 1.3 `CrossId.h3x_h1_identity`（E04）

H3 请求流 → 降级前端 → H1 后端，store-and-forward 档。结论：H1 后端的 `Full` 前缀，位置 → 流号映射单射，每个位置对应一个已开、已提交、Data Recvd、在提交时刻的 QPACK 状态上被接受且最终状态给出同一请求的流，来源等于该流的来源，内容是该流的翻译。

| 前提 | 类别 | 证据 |
| --- | --- | --- |
| `H3X` 运行 | Model；真实 H3 栈按 `H3X` 运行是 External | RFC 9000/9114/9204 的转写（L1） |
| `early = false` | Model | 档位选择；early 档用 `InstIdent.h3x_commit_header` |
| `Forall qw_ok ws` | 同 1.2 | |
| `DowngradeOrder tr cm rb ws`：第 i 个写出是第 i 个已提交流的翻译 | **Proved**（U1 已消去）+ Model | `DownOrder.h3xf_downgrade_order`：在 `DownOrder.H3XF`（提交步同时写出翻译）上成立；`DownOrder.h3xf_h1_identity` 是去掉此前提的版本，见 1.5 |
| 后端来源记录与流来源一致 | External（A13） | |
| 位置 → 流号映射单射、定义域完整 | **Proved** | `CrossId.h3x_downgrade_id`（由 `h3x_reach_gen` 与 `CompIdent.commit_once`）。旧的 `CompMux.h3_downgrade_id` 把 `NoDup sids` 作为前提、读者是不看 QPACK 状态的 `h3_requests`；这里不再需要这两点 |
| 提交时刻接受、最终状态一致 | **Proved** | `InstIdent.h3x_commit_accepted` |

### 1.4 `ProfileRefine.profile_update_keeps`（E03）

| 前提 | 类别 | 证据 |
| --- | --- | --- |
| `profile_le p q` | Model | 两个 Profile 记录之间的可判定关系 |
| 对 `q` 的单跳前缀性质 | Proved（若引用的定理对 `q` 成立） | 例如 `InstH1.h1_full` 对任意 `q` |

### 1.5 `DownOrder.h3xf_h1_identity`、`h2f_h1_identity`、`ngx_h3_downgrade`（U1）

降级前端的写出序列不再是任意的 `ws`：`H3XF` / `H2ReachF` 在 `H3X` / `H2Reach` 的运行上加一个写出列表，提交一个流的那一步同时写出它的翻译 `fwd`，其余步骤不写。

| 前提 | 类别 | 证据 |
| --- | --- | --- |
| `H3XF` / `H2ReachF` 运行 | Model；真实前端「提交即转发、一条后端连接、不写别的」是 External（X8） | 去掉写出就是 `H3X` / `H2Reach` 运行（`DownOrder.h3xf_h3x`、`h2f_h2`），所以它们的定理都适用 |
| 写出顺序 = 提交顺序 | **Proved** | `DownOrder.h3xf_log`（提交日志与写出逐项 `Forall2`，两档都成立）、`h3xf_downgrade_order`（store-and-forward 档，提交后流字节不变）、`h2f_downgrade_order` |
| 每个已提交流恰好一个写出 | **Proved** | `length ws = length cm`，同上 |
| nginx 的写出在 `ngx_h3_front` 里 | **Proved**，配置条件是 Model | `DownOrder.ngx_h3_writes`、`ngx_h3_downgrade`：翻译 `ngx_h3_fwd` 是提交时 QPACK 状态解码字段节后的 `ngx_v2_fwd NgxH3.ngx3_section`；Host 合法、`part` 切分内容 |
| `Forall qw_ok ws`、来源记录 | 同 1.3 | |
| 前提不空 | **Proved** | `DownOrder.downgrade_order_not_free` |

### 1.6 评审 R01–R06 之后的加强版本

| 定理 | 加强了什么 | 前提类别 |
| --- | --- | --- |
| `E2E.e2e_safe_mapped`、`E2E.e2e_system_life` | 每跳的身份映射 `HopM h` 与中间件的转发记录 `mm_rec` 是组件自己的执行记录；结论 `EndToEndId mu`：`mu`（沿链路复合，`chain_map`）把末接收方的每个身份映到它代表的首发送方请求的身份，且在已接收的部分上单射。只需首发送方身份唯一。`E2E.e2e_swap`：旧结论（前缀、两端唯一、`IdCorr`）都成立而记录显示交换，新结论不成立 | 逐跳映射：Model（实例中由协议给出）；转发记录：External（与 U2 同一缺口） |
| `E2E.h1_chain_mapped` | H1 两跳实例：跳的映射是按位置的 `pos_map`，由 `Full` 推出（`E2E.h1_hop_mapped`，Proved）；中间件的转发记录是前提 | 记录：External + U2 |
| `E2E.e2e_system_life` 的 `LifecycleSafe tr full` | 观察到的整条轨迹是分析的轨迹在**任意位置**插入临时事件（`Erases`），且关闭后不再提交（`CompSpec.CloseFinal`）；推出已提交列表不变（`committed_erases`）且在第一次关闭时已固定（`closefinal_committed`） | Model；early 档转发后失败的处理仍不在模型里 |
| `InstIdent.h3x_decode_error_never_committed` | 前提从「在所有连接状态上都解码错误」（初始状态上必然是 `QdBlocked`，前提不可满足，原定理空泛）改为「在当前可达状态上解码错误」；`h3x_decode_error_live` 给出满足前提的可达运行，`h3x_decode_error_stays` 说明之后的状态也不会提交 | Proved |
| `H3Live.h3x_live_corresp` | 非空见证带上字节与字段节的对应：HEADERS 帧携带编码后的字段节，`HRun` 记录到达表，`ArrivalCorrespondence (secof_at rawof)` 对具体解析器 `H3Live.qprefix_parse`（RFC 9204 §4.5 的单字节整数子集）成立，请求在提交时被接受。`InstIdent.h3x_live` 仍是抽象见证 | 解析器是定义（Proved）；一般解析器仍是 X6 |
| `theories/LegacyBridge.v` | 147 条形状定理各有一个内核检查的 `ObsBy K_old` 实例 | Proved |
| `H3Live.h3x_live_rfc`、`H3Live.h3x_error_rfc`（收尾 S01、S03） | 非空见证用 RFC 9204 附录 A 的静态表（`QpackStatic.qpack_static`，99 项，由两份独立实现的转写交叉生成）；错误见证也带字节与字段节的对应 | 静态表转写：External（与 RFC 原文的对照经两份实现，L2） |
| `E2E.e2e_system_life`（收尾 S02） | 两端的 `CloseFinal` 都进入结论：首发送方与末接收方的已提交列表都在第一次关闭时固定 | Proved |

## 2. 未建立的连接（Unresolved）

| 编号 | 两端 | 缺什么 | 影响的定理 |
| --- | --- | --- | --- |
| U1a | 同步转发模型：提交一个流的那一步写出它（`DownOrder.H3XF`、`H2ReachF`） | **已消去**（1.5）：`h3xf_downgrade_order`、`h3xf_h1_identity`、`h2f_h1_identity` | — |
| U1b | 提交与写出分开调度：提交进队列、写出另取（`DownOrder.QSched`） | **部分**：单个 FIFO 队列保序（`qsched_fifo_order`，Proved）；可以任取的调度（工作者池、连接池）不保序（`qsched_pool_breaks`，反例）。多条后端连接上各自的顺序、以及流到连接的分配映射，没有模型 | 连接池部署下的跨协议身份 |
| U1c | 具体实现 ↔ 上述模型 | External（X8）：nginx 实际是哪一种调度、是否精化到 `H3XF` 或 FIFO 的 `QSched`。另外 H2 侧 nginx 的翻译（`H2Reach` 不带字段块）还没接上 `ngx_h2_front` | — |
| U2 | 中间件读到的请求 ↔ 它写出的请求 | **（方法, target, 内容）维度已消去**（`theories/Middle.v`，`assurance-e2e.md` E15）：通用读写系统在任意交错下每个时刻都满足 `Relay`（`relay_reach`）；nginx 的读入转发循环 `ngx_relay` 满足 `Relay` 且写出都在 `ngx_front` 中（`ngx_relay_relay`、`ngx_relay_front`），前端 → nginx → HAProxy / RFC 后端的链不再需要 `Relay` 前提（`ngx_hap_chain_relay`、`ngx_rfc_chain_relay`）；`ngx_relay_part_needed` 说明视图上的 `Relay` 单独不够。带关闭标志的版本（V01，`theories/RelayClose.v`）：`ngx_relay_close` 在当前请求转发后按解析器的关闭标志与实现自身的提前关闭策略 `early`（参数）停止，写出是 `ngx_relay` 写出的前缀（`ngx_relay_close_prefix`），视图是 nginx 关闭读者 `NgxNgx.ngx_mr` 所读的前缀（`ngx_relay_close_mr`），链定理照样成立（`ngx_hap_chain_relay_close`）。字段级（V04，`theories/NgxPolicy.v`）：读入与写出之间是显式的转发策略关系 `NgxPolicy`（未授权维度保持，Host、版本、分帧、逐跳字段、trailer 按声明修改），中继写出按位置是转发读入的策略像（`ngx_relay_close_policy`）；多跳组合（V05，`theories/NgxE2E.v`）：前端 → nginx → RFC 后端在共同观察范围 `N_e2e`、改写 `W_e2e hostv` 下端到端 `Semantic`，两跳各自 `Full`（`ngx_e2e`）。不同实现的观察范围组合（V06，`theories/ScopeCompose.v`）：任意后端时端到端范围是各跳范围的交（`ngx_chain_semantic`），nginx → HAProxy 实例 `ngx_hap_e2e`。剩下：HAProxy 作为中间件的策略关系；实现循环与模型的对应（X7） | `CompInst.h1_chain_ngx_hap`（已有无前提版本）、`E2E.h1_chain_full` |
| U3 | 实现后端（nginx、HAProxy、llhttp、Pingora…）↔ `Full` 的 Authority 与字段维度 | **nginx 已消去**（`theories/NgxFull.v`，`assurance-e2e.md` E16）：nginx 后端在 `qw_ok` 写出下得到 `Full`（`ngx_full`；观察范围是改写 `W_ngx` 与字段名集合 `N_ngx`，引用时须一并写明，不同实现的 `Full` 观察范围不同），字段名限于 nginx 保留的（字母数字与「-」，头部字段），值按 nginx 一侧去掉两端空白比较；版本也已对上（`ngx_req_agree_full`）。`ngx_drops_fields`：含下划线的字段名与 trailer 不在 nginx 的请求里。**HAProxy 已消去**（V06，`theories/HapFull.v`，`assurance-e2e.md` E19）：`hap_full`、`hap_full_sp`，观察范围是 `W_h1` 与 `N_hap`（名字满足 `keep_hap`），`hap_drops_us`：含下划线的字段名被丢弃。剩下：llhttp、Pingora 等后端 | 137 条 C 类配对定理中后端为 nginx 之外的部分（[`legacy-proof-audit.md`](legacy-proof-audit.md)） |
| U4 | nginx 真实写出 `qw_bytes_sp` ↔ `Full` | **已消去**（V03，`theories/SpFull.v`）：`h1_full_sp` 在「name: value」字节上给出 `Full`（请求结束位置按 `qw_bytes_sp` 计），`h1_full_sp_trace_safe_close` 是带关闭标志的轨迹版本 | `ReqFwdSp.pair_*_sp` 的 `Full` 版本 |
| U5 | `CompTrace` 轨迹 ↔ Profile 精化 | **大部分已消去**（`theories/TraceRefine.v`，[`profile-refinement.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/profile-refinement.md) 第 5 节）：`RefinesClose` 推出改标意义下的 `Traces(具体) ⊆ Traces(抽象)`（`trace_refines`）与轨迹安全保持（`trace_safety_preservation`）；`profile_le p q` 时带关闭标志的 `p` 精化不关闭的 `q`（`profile_trace_refines`）；加强（`theories/CloseExec.v`，第 5.1 节）：可执行语义的关闭标志是所接受请求的函数 `close_of`（`spec_close_canon`、`spec_close_agree`），`profile_le p q` 时两个都带关闭标志的 profile 读者之间成立 `RefinesClose`（`profile_trace_refines_close`），不需要逐对证明。策略关闭不同的实现之间：没有无条件的有向精化，条件精化见 V07（`theories/ClosePolicy.v`，`assurance-e2e.md` E20）：只差附加关闭策略的两个读者之间，精化当且仅当抽象策略关闭蕴含具体策略关闭（`close_policy_refines`），nginx 任意 `early` 下的轨迹安全 `ngx_close_trace_safe`；Full 观察上的实例（V02，`theories/TraceFull.v`）：与 `req_sim` 相容的观察关系可消去存在量词（`profile_trace_safe_compat`），`h1_full_trace_safe_close`、`h1_profile_trace_semantic` 给出完整请求语义上的轨迹安全；轨迹包含是对后端读事件改标后的包含，不是原始事件序列相等 | 策略关闭不同的实现之间的轨迹层复用 |
| U6 | 写出类 `qw_ok_vis`、`qw_ok_ctl`、`qw_ok_dev`、`qw_ok_ws_rt` ↔ `h1_full` | 这些类上的 `qser_roundtrip` 接到 `hop_safe_ends` | Apache、Envoy、Go、带控制字符的 nginx 前端对 RFC 后端的 `Full` |

## 3. 外部假设的证据边界

| 编号 | 假设 | 证据边界 |
| --- | --- | --- |
| X1 | 真实前端写出的字节属于模型写出类 | nginx 默认配置：L4（`create_request_bridge`）；其余写出器：L1，只读源码 |
| X2 | 真实后端读法等于模型 | nginx 解析器 L4；HAProxy L3（部分 L4）；llhttp L3；Pingora L3；Envoy、Tomcat、httpd L2；Go L1 |
| X3 | 未知行为的后端属于后端类（`go_be` 等） | 只读源码，加有限差分（Go 没有） |
| X4（= A13） | 相邻组件的来源记录一致 | 部署层，无证据 |
| X5 | 真实 H2/H3 栈按 `H2Reach` / `H3X` 运行 | RFC 转写，h2spec 与 RFC 9204 附录 B 的独立用例对照（`validation/xcheck`），不运行实现 |
| X6 | QPACK 表无关解析器 `rawof` / `secof` | 验证驱动中的 OCaml 解析器，未验证 |
| X7 | 中间件按读入顺序转发、不改写观察维度 | 模型一侧已证（`Middle.ngx_relay_relay`）；剩下 nginx 的事件循环与 `Middle.ngx_relay` 的对应，部署与实现层，无证据 |
| X8（= `assurance-e2e.md` A14） | 降级前端在提交一个流时转发它，只用一条后端连接，连接上不写别的 | 无；nginx 为每个请求从上游连接池取连接 |

## 4. 本阶段收缩了什么

- **D → Proved**：`CompMux.h3_downgrade_id` 的两点——读者 `H3Wire.h3_requests`（不看 QPACK 连接状态）和前提 `NoDup sids`——在 `CrossId.h3x_downgrade_id` 里都不再需要：单射与定义域完整由 `H3X` 运行经 `Gen` 推出；H2 同样（`CrossId.h2_downgrade_id`）。
- **C → Proved**：四条 RFC 后端配对定理（`Pair.pair_ngx_rfc`、`pair_hap_rfc`、`HapFwdPos.pair_hapx_rfc`、`PingoraFwd.pair_pg_rfc`）经 `Legacy.rfc_pair_full` 升到 `Full`。
- **Unresolved 被命名**：「降级写出顺序 = 流提交顺序」原来只在 `assurance-e2e.md` 里用文字写着「没有定理」，现在是一个 Rocq 定义 `CrossId.DowngradeOrder`，出现在它所支撑的定理的前提里，可以逐项消去。
- **身份唯一从前提变成定理**：`E2E.e2e_system` 的 `IdentityPreserving` 在 H1 实例中由 `E2E.h1_ids_unique` 证明。

U1 在后续一步拆成三层（评审 R03）：U1a（同步转发模型）已消去；U1b（独立调度）只在单个 FIFO 队列下成立，连接池式的任取调度有反例；U1c（实现对应）是外部假设 X8。所以这一步消去的是模型内的证明责任，实现层的可信基仍在：U1 之外，U2–U6 都还在，另外新增了 X8。

## 5. 评审 R01–R06 的处理

| 编号 | 问题 | 处理 |
| --- | --- | --- |
| R01 | `h3x_decode_error_never_committed` 的前提不可满足 | 改为当前可达状态上的前提，加可达见证 `h3x_decode_error_live`（1.6） |
| R02 | `IdCorr` 由两端唯一性直接推出 | `E2E.idcorr_of_unique` 把这一点写成定理；加 `EndToEndId` 与逐跳映射版本 `e2e_safe_mapped`、`h1_chain_mapped`；`e2e_swap` 说明新结论严格更强（1.6） |
| R03 | U1 的消解范围 | 拆成 U1a/U1b/U1c，补独立调度模型 `QSched`：FIFO 保序、任取不保序（第 2 节） |
| R04 | `LifecycleSafe` 只是临时事件后缀 | 改名 `ProvisionalSuffix`；新的 `LifecycleSafe` 允许任意位置的临时事件并要求关闭后不提交（1.6） |
| R05 | 147 条迁移只是语法检查 | `theories/LegacyBridge.v`：每条一个内核检查的实例（[`legacy-proof-audit.md`](legacy-proof-audit.md) 第 4 节） |
| R06 | 非空见证没有字节与字段节的对应 | `H3Live.h3x_live_corresp`（CorrespondenceLive）；`InstIdent.h3x_live` 是 AbstractLive（1.6） |
| 统计 | 137 条 C 类不全是 MTB | 124 MTB、12 MTB+隧道、1 Host，已改 [`legacy-proof-audit.md`](legacy-proof-audit.md) 3.3 节 |

收尾 S01–S03（第二轮评审，Approve with minor revisions）见 1.6 末三行。之后以合并后的提交作为 End-to-End Composition & Proof Migration 阶段的冻结基线（评审建议的候选基线是 `b8267c1`，收尾只加文件与加强结论，不改已有定义）。

这些修正没有让任何旧定理失效；它们收紧的是几条结论的解释。仍然成立的总体判断：剩下的主要瓶颈是模型是否忠实（X1–X8），而不是模型内还缺多少定理。当时的下一步是 U5（Profile 轨迹精化），再做 U2、U3；暂不把 C 类逐条提升到 `Full`。

**冻结基线。** 收尾 S01–S03 合并后的 `94958d2` 是 End-to-End Composition & Proof Migration 阶段的冻结基线：之后的工作（U5 起）只加新文件，不改这一阶段的定义。U5 的结果见第 2 节 U5 行。

**U5 的 RFC Profile 部分已结束**（第三轮评审）：`profile_le` 下所有 RFC profile 之间带关闭标志的轨迹精化是一条统一定理（`TraceRefine.profile_trace_refines_close`，基于 `CloseExec.spec_close_agree`），在 Full 观察上的实例见 `TraceFull`。剩下的只是实现策略层：主动关闭策略不同的实现之间不要求统一的有向精化。下一阶段是 Full End-to-End Semantic Preservation（V01–V05：带关闭标志的中继、Full 轨迹安全、真实序列化上的 Full、中间件的字段级转发关系、多跳 Full 组合），之后 V06（不同实现的观察范围组合）、V07（实现关闭策略的条件精化）。不扩充 Profile，不逐对重写历史证明。

**V04–V05**（`assurance-e2e.md` E18）：nginx 的转发写成显式策略关系 `NgxPolicy.NgxPolicy`，端到端关系是三段的组合 `R_e2e = req_sim ∘ NgxPolicy ∘ R_ngx`。端到端结论是 `Semantic`，观察范围是 `N_e2e`（`N_ngx` 中且不在 `ngx_req_hidden` 中的头部字段名），改写是 `W_e2e hostv`（Authority 换成配置的 `hostv`）；边界按跳给出（第 1 跳 `ngx_full` 的范围是 `W_ngx`、`N_ngx`，第 2 跳 `h1_full_sp` 的范围是 `W_h1` 与所有字段名），两条载体上的偏移不可比较。外部假设不变：`ngx_fwd` 是 nginx 默认配置的模型（与 C 代码的对应、中继循环的对应，X7），提前关闭策略 `early` 是参数，来源按位置对应（`InstH1.h1_full_indep` 写明独立来源记录须一致的条件）。下一步 V06、V07。

**V06**（`assurance-e2e.md` E19）：HAProxy 后端的 `Full`（`HapFull.hap_full`、`hap_full_sp`，范围 `W_h1`/`N_hap`）；任意在 nginx 写出字节上忠实的后端，端到端观察范围是各跳范围的交 `N_chain Nb = N_ngx ∩ ngx_kept ∩ Nb`（`ScopeCompose.ngx_chain_semantic`）；nginx → HAProxy 时交等于 `N_e2e`（`ngx_scope_in_hap`），两种实现自身的范围不同（`scope_strict`）。外部假设：HAProxy 代码 ↔ `HapReq.hap_req`，以及 E16–E18 的 nginx 假设。下一步 V07。

**V07**（`assurance-e2e.md` E20）：关闭策略不同的实现之间只有条件精化，条件是精确的（`ClosePolicy.close_policy_refines` 是当且仅当）：具体实现至少在抽象实现关闭的地方都关闭。nginx 任意提前关闭策略下的轨迹安全 `ngx_close_trace_safe`（观察范围 `W_ngx`、`N_ngx`）；`ngx_close_policy_matters` 说明条件不能去掉。nginx 实际的提前关闭行为仍是外部假设（`early` 为参数）。V01–V07 至此完成；下一步按评审回到五条安全性质（Boundary、Request、Origin、Order、Connection Integrity）。

**五条安全性质**（`assurance-e2e.md` E21，[`security-properties.md`](security-properties.md)）：Boundary、Request、Origin、Order、Connection Integrity 在 前端 → nginx → 后端 链上由 `Security.chain_security` 一并给出（实例 RFC 后端与 HAProxy），Connection Integrity 的轨迹部分是 `ngx_rfc_connection_traces`。外部假设保留不变，并加上一条：模型是 store-and-forward，early-forwarding 不在模型中。

**W01–W04**（`assurance-e2e.md` E22）：Connection Integrity 的描述已按 `Inv` 的实际内容改正（位置条款只在接收方未关闭时成立，真前缀条款针对中止写入的尾部，`avail` 不受约束，见证 `SecTight.reach_two_unread`）；第 1 跳 Boundary 改用 nginx 实际的关闭读者（`ngx_full_close`、`chain_security_close`）；三方独立来源记录下端到端来源一致的充要条件（`ngx_chain_semantic_indep`、`ngx_chain_identity_origin`）；两跳合成一个执行系统后的联合不变式（`ChainTrace.chain_trace_safe`）。仍是模型内结论，store-and-forward 的假设不变。

**W05–W06**（`assurance-e2e.md` E23）：联合轨迹的每个可达状态都是批处理链（第 1 跳批量解析、按 `fwd_of` 转发、第 2 跳批量解析）的前缀（`ChainBatch.chain_trace_batch`）；可执行联合步上的一次具体运行（`ChainRun.chain_run_witness`）说明可达集合含多个请求、Host 改写、连接关闭与正常提交。外部假设不变。

**W07–W08**（`assurance-e2e.md` E24）：HAProxy 的前缀稳定性由其模型自身的精化定理得出（`HapTrace.hap_full_stable`），联合执行在 HAProxy 后端上同样成立（`ngx_hap_chain_trace`）；HAProxy 按 `hap_req` 解析仍是外部假设。W08 的 `four_suffice` 只说明 Order 由 Origin 推出。

**X01–X03**（`assurance-e2e.md` E25）：五条性质在统一观察对象上的最小充分集是 {Boundary, Request, Origin, Connection}（`SecObs.five_from_four`，四条各自独立），链模型满足全部五条（`chain_obs_secure`）；联合轨迹中的独立来源充要条件（`ChainOrigin.chain_trace_semantic_iff`）；联合轨迹与 V 系列批处理中继的对应（`ChainRelay.chain_trace_hop2`）。外部假设不变。

**X04–X09**（`assurance-e2e.md` E26）：HTTP/2、HTTP/3 前端经 nginx 到 HTTP/1.1 后端的联合执行中，每个后端提交唯一对应一个前端流（`H2Chain.h2_chain_corresp`、`H3Chain.h3_chain_corresp`）。新增的模型前提：HTTP/2 流的已解码内容由输入给出；外部假设仍是 HPACK/QPACK 解码正确与 nginx 的 H2/H3 模块与模型一致；RFC 后端的 target 条件是显式前提。仍限于 store-and-forward。

**Y01–Y08**（`assurance-e2e.md` E27）：输入绑定与假设消减。HTTP/2 不再有外部输入 `msg`：每条流的字段节与内容由本次运行的帧经模型 HPACK 解码器与 DATA 拼接得出；HTTP/3 的全称 target 前提被证明在 `reject := fun _ => false` 这类配置下不可满足（之前的 H3 定理在这类配置下空真；`h3_hrt_global_false` 固定了 `reject`，不涉及其他取值），改为本次运行的 `rt_ok`，并给出满足全部前提的具体运行；跨协议结论改在 nginx 的实际字节 `qw_bytes_sp` 上；store-and-forward 有专门定理；三种前端统一为 `XSecure`。依赖分层见第 6 节。

**Z01–Z08**（`assurance-e2e.md` E28）：HTTP/2 的提交与完整消息层接受衔接：nginx 接受与 RFC 接受分开定义，二者之间的差异由显式兼容条件 `H2Compat` 列出，并有一次可达运行说明二者确实不同（`H2Accept`）；HTTP/3 的字段节可以限定为从本次运行的 HEADERS 字节读出（`H3Bound.J3ReachB`），第 7 节的 F09 在这类运行上不再是自由输入；组合规格 `ChainSecure`；提交时刻与最终状态一致；最终定理的前提有非平凡的满足者（`Sat`）；HTTP/3 见证改用 RFC 9204 静态表、RFC 初始表与 RFC 9114 的帧类型拒绝（F28、F32、F33）。基线与依赖图见第 8 节。

## 6. 最终定理的依赖分层（Y08）

对象：`XSpec.h1_xsecure`、`XSpec.h2_xsecure`、`XSpec.h3_xsecure`、`SFChain.h2_chain_store_forward`、`SFChain.h3_chain_store_forward`，以及两个具体运行 `H2Run.chain_h2_witness_bound`、`H3Run.chain_h3_witness_corresp`。

| 层 | 内容 | 由什么保证 |
| --- | --- | --- |
| Rocq 内核 | 上述定理全部在全局上下文中封闭（`scripts/check-assumptions.sh` 的迁移块逐条 `Print Assumptions`），不依赖公理 | 内核检查 |
| 定理前提（每次使用时要给出） | nginx 配置：Host 值合法（`Hhost`）、`part` 拼回原内容（`Hpart`）；第 2 跳后端在所用序列化上忠实且前缀稳定（RFC 后端时由 `spec_full_tr_ws_sp`、`spec_full_stable` 给出，不再是假设）；本次运行的写出 target 合法（`rt_ok`，具体运行上已证） | 使用方；两个具体运行中全部实例化 |
| 模型定义（模型即规约） | HTTP/2 连接状态机 `H2State.conn_recv`；帧到流输入 `in_frame`（填充与优先级的剥离、HPACK 按到达顺序解码）；HPACK 解码器 `Hpack.hdecode_st`；HTTP/3 的 `H3XF`（QUIC 流事件、QPACK 连接 `qc_step`、提交条件）；nginx 的翻译 `ngx_h2_section`/`ngx3_section`、`ngx_v2_fwd`、`ngx_fwd`；第 2 跳的 `CompTrace` 与 RFC 后端 `spec_full_mr`；store-and-forward（提交即写出、一条后端连接） | 逐条对照 RFC（`docs/traceability.md`）；模型本身不经实验 |
| 实现对应（外部假设） | nginx 的 HPACK 解码与 `hdecode_st` 一致（A7）；QPACK 字段节按流号绑定、表无关解析正确（A7、A9）；nginx 的 H2/H3 模块与 `ngx_h2_section`/`ngx3_section`、`ngx_v2_fwd` 一致；nginx 按 `qw_bytes_sp` 序列化（V03）；nginx 在提交一个流时转发它、只用一条上游连接（A14）；HTTP/2 栈按 `conn_recv` 命名与结束流（A8） | 读源码（L1）；HPACK/QPACK 与 nginx H2/H3 有差分与独立用例（L2） |
| 仅有实验支持 | HPACK/QPACK 解码与独立用例、nginx H2/H3 随机差分（`validation/xcheck`、CI） | 实验 |

第 7 节逐项列出这些定理仍自由的输入及其来源。

这一轮消去的前提：HTTP/2 的消息内容输入 `msg`（现在是模型内的函数，只剩 A7 的实现对应）；HTTP/3 与 HTTP/2 的全称 target 前提（HTTP/3 的那条不可满足）；跨协议结论与 nginx 实际序列化之间的缺口（V03 的 `qw_bytes_sp` 现在接上）。仍在的：A7、A8、A9、A14 与 nginx 模块的实现对应；early-forwarding 不在定理范围内；后端只有一条连接。

## 7. 自由输入与来源表（Z04）

第 6 节按「谁保证」分层；`Print Assumptions` 封闭只说明没有公理，不说明模型的输入从哪里来。这一节换一个维度：对第 6 节的最终定理（`XSpec.h1_xsecure`、`h2_xsecure`、`h3_xsecure`，`SFChain.h2_chain_store_forward`、`h3_chain_store_forward`，`CrossOrigin.h2_origin_corresp`、`h3_origin_corresp`）与两个具体运行（`H2Run.chain_h2_witness_bound`、`H3Run.chain_h3_witness_corresp`），列出每一个**在最终陈述中仍是自由的输入**：Section 的 `Variable` 闭合后成为定理的全称参数、事件构造器的参数、初始状态、每次运行要给出的前提。

**扫描方法。** `scripts/free-inputs.py` 从上述五个文件出发，沿 `From FvHttp Require` 取传递闭包（159 个文件），列出其中全部 `Variable(s)`、`Hypothesis`、`Context` 声明（235 处）。其中绝大多数是通用引理的结构参数（如 `CompTrace` 的 `W`、`view`、`R`、`P`、`mr`，`ClosePolicy` 的 `mr`），在链定理里已被具体定义实例化（`P := qw_ok` / `qw_ok_ws_rt`，`wbytes := qw_bytes` / `qw_bytes_sp`，`mr1 := ngx_close_mr lim early` 等），不再自由。逐条对照后，仍自由的只有下表各项；它们都来自 `ChainTrace.Joint`、`H2Chain.H2Chain`/`Input`、`H3Chain.H3Chain`、`DownOrder.H3XF`/`Ngx`、`InstIdent`（`H3X` 一节）、`CrossOrigin.Origin` 这几个 Section，以及事件类型 `CompTrace.ev`、`H2Chain.HStep`、`H3Chain.H3S`、`QpackH3.qcev`。这是源码层的扫描，不是 Rocq 查询；定理的确切参数以各文件中的陈述为准。

**列的含义。**「同一次执行决定」：**是**——由本次运行的事件经模型函数算出；**全称**——定理对它的所有取值成立，它是威胁模型或调度的一部分，不需要信任，但取值范围就是模型覆盖的范围；**运行常量**——整次运行固定的配置或 profile，定理对所有取值成立，但真实部署取哪个值是外部事实；**否**——本应由执行决定，模型里却可以任意选择，这是可信基要收缩的项。「具体运行」一列是 `H2Run` / `H3Run` 见证中的取值。

### 7.1 环境与调度输入（全称）

| 编号 | 输入 | 出现在 | 来源 | 约束 | 同一次执行决定 | 具体运行 |
| --- | --- | --- | --- | --- | --- | --- |
| F01 | H1 客户端写出 `EWrite w`、`EAbort w k`（第 1 跳） | `ChainTrace.JFront` → `CompTrace.Step` | 攻击者 / 客户端 | `qw_ok w`（`ReqFwd.qw_ok`：`hx_ok`、`qser_ok`、`qfr_ok`），连接未关闭；`EAbort` 截断在 `qw_bytes w` 内 | 全称 | （H1 见证在 `ChainRun`） |
| F02 | HTTP/2 帧 `f` | `H2Chain.HFrame` | 攻击者 / 客户端 | 连接存活（`conn_recv` 不是连接错误）、`in_frame` 成功、第 2 跳未关闭 | 全称 | `f_open1`、`f_req3`、`f_d1`、`f_end1` |
| F03 | HTTP/3 请求流字节 `E3Frame sid d fin` | `H3Chain.SFrame`、`DownOrder.FFrame` | 攻击者 / 客户端 | `sid mod 4 = 0`、`sid / 4 < lim`、流未结束；内容由 `H3Wire.h3_frames` 从字节解析 | 全称 | `b_hdr`、`b_data` |
| F04 | 「全部到达」`E3All sid` | `H3Chain.SAll`、`DownOrder.FAll` | QUIC 传输 | 只要求流已收到 FIN 且尚未标记；重组、流控、丢包重传不在模型中 | 全称 | 流 4、流 0 |
| F05 | 后端事件 `EDeliver d`、`ERead`、`EBClose` | `ChainTrace.JBack`、`H2Chain.HBack`、`H3Chain.J3Back`；H1 中继的 `JFwd`/`JStop`/`JMidRead`/`JMidClose` | 调度 | `d` 单调且不超过已写字节；读按 `mr` 的结果 | 全称 | 「全部交付后读」 |
| F06 | 可达状态 `S` | 各最终定理 | — | `JReach` / `HReach` / `J3Reach` | 是（由上述事件生成） | `run_d`、`run3` |

### 7.2 字段节与表事件

| 编号 | 输入 | 出现在 | 来源 | 约束 | 同一次执行决定 | 具体运行 |
| --- | --- | --- | --- | --- | --- | --- |
| F07 | HTTP/2 字段节 `i_fs`、trailer `i_tr` | `H2Chain.in_frame`、`close_blk` | HEADERS/CONTINUATION 片段经 `Hpack.hdecode_st` 按到达顺序解码 | 解码失败即无步 | **是**（Y01） | 流 1 字面量插入动态表，流 3 引用索引 62 |
| F08 | HTTP/2 内容 `i_data` | `H2Chain.in_frame` | DATA 载荷去填充后拼接 | — | **是** | `"h" ++ "i"` |
| F09 | QPACK 字段节事件 `CSection sid tag s` 的内容 `s` | `QpackH3.qc_step`、`H3Chain.SQpack` | 事件参数 | `tag` 未用过、调度器接受（`qsch_step`）；**不要求** `sid` 已打开或有 HEADERS 帧，**不**由 HEADERS 字节解析；`dq_conn sid c ord y` 的 `y` 不参与结果 | **否**（Z02，A7/A9） | `sec_get` 给流 4、`sec_post` 给流 0；两个 HEADERS 载荷长度都是 0 |
| F10 | 编码器流指令 `CInsert f`、`CCapacity v` | `QpackH3.qc_step` | 事件参数（编码器流字节不在模型中） | `insert_verdict`、`set_capacity_verdict` 不报错 | 全称（作为攻击者输入）；但未从编码器流字节解析 | 未使用 |
| F11 | 解码器确认 `CAcked n` | `QpackH3.qc_step` | 事件参数 | 调度器接受 | 全称；它是解码器（nginx）自己的动作，真实实现何时发出不受约束 | 未使用 |
| F12 | QPACK 提交时刻状态 `c0`、流字节 `x` | `H3Chain.SCommit` 的日志 | 当时的 `t_c`、`t_rb sid` | — | **是** | — |

### 7.3 nginx 配置与实现参数

| 编号 | 输入 | 出现在 | 来源 | 约束 | 同一次执行决定 | 具体运行 |
| --- | --- | --- | --- | --- | --- | --- |
| F13 | `hostv` | 三条链 | nginx 配置（`proxy_set_header Host` 的值） | `Hhost`：`field_ok (host_hdr hostv) && matchb host_value hostv` | 运行常量 | `"b"` |
| F14 | `buffering` | 三条链 | nginx 配置（`proxy_request_buffering`） | 无 | 运行常量 | `true` |
| F15 | `part` | 三条链 | nginx 实现（转发 chunked 内容时的切分） | `Hpart`：`concat (part b) = b`；只在 `chunked && negb buffering` 时影响写出（`Pair.ngx_fwd`） | 运行常量，且对同一内容总是同一切分；真实 nginx 的切分取决于读缓冲与到达时机，不是内容的函数 | `fun d => [d]` |
| F16 | H1 的 `chunked` | `ChainTrace.fwd_of` | `chunked_of (req_fields q)` | — | **是** | — |
| F17 | H2 的 `ch : nat -> bool` | `H2Chain.h2tr` | 自由参数（注释：nginx 的 `r->headers_in.chunked`） | 无；按流号取值，与本次运行无关 | **否**。nginx（`src/http/v2/ngx_http_v2.c`，`ngx_http_v2_run_request`）在没有 Content-Length 且处理请求头时流未结束（HEADERS 未带 END_STREAM）时置 1；这两项都由本次运行的帧决定。只在 `negb buffering` 时影响写出 | `ch_ex := fun _ => false`；流 1 按上面的规则应为 `true`，因为 `buffering = true` 写出不变 |
| F18 | H3 的 `chunked` | `DownOrder.ngx_h3_fwd`（存在量词） | 每次提交任取 | 无 | **否**，且比 F17 更松：同一流的不同提交可取不同值。nginx（`src/http/v3/ngx_http_v3_request.c`，`ngx_http_v3_process_request_header`）在没有 Content-Length 且请求头之后流上还有数据时置 1 | `H3Run.f_fn` 固定为 `false` |
| F19 | H1 的 `early : bytes -> bytes -> bool` | `ChainTrace.Joint`，`ClosePolicy.ngx_close_mr` | nginx 的提前关闭策略 | 无（V07 说明定理对任意策略成立） | 运行常量（按方法、target 决定） | — |
| F20 | H1 的 `lim` | `NgxFull.ngx_full_mr lim` | nginx 的长度上限 | 无 | 运行常量 | — |
| F21 | nginx 的翻译 `ngx_h2_section`、`ngx3_section`、`ngx_v2_fwd`、`ngx_fwd`、`ngx_req` | 模型定义 | 读 nginx 源码转写 | — | 不是输入（固定定义），实现对应是外部假设（第 6 节） | — |

### 7.4 协议 profile 与连接设置

| 编号 | 输入 | 出现在 | 来源 | 约束 | 同一次执行决定 | 具体运行 |
| --- | --- | --- | --- | --- | --- | --- |
| F22 | H2 `p : sprofile` | `H2State.conn_recv` | RFC 9113 的 MAY 选择（§5.1 closed、§5.1.2、§5.4.1） | 记录的任意取值 | 运行常量 | `p_lenient` |
| F23 | H2 `r : role` | `H2State.conn_recv` | 本端角色 | 任意；nginx 前端应为 `RServer`，最终定理对两者都成立 | 运行常量 | `RServer` |
| F24 | H2 `limit` | `H2State.open_check` | 本端通告的 SETTINGS_MAX_CONCURRENT_STREAMS | 无；不与本次运行中发送的 SETTINGS 帧绑定（模型不含本端发送） | 运行常量 | `100` |
| F25 | H2 `hp : hprofile`（`hp_cap`、`hp_max`） | `Hpack.hdecode_st`，初始状态 `hstate0 hp = (hp_max, [])` | 本端 HPACK 设置（SETTINGS_HEADER_TABLE_SIZE）与整数长度上限 | 无；初始动态表为空（符合 RFC 7541） | 运行常量 | `p_std`（8, 4096） |
| F26 | H2/H3 `early : bool` | `committed_by`、`commit_ok` | 转发档位 | `SFChain` 固定为 `false`；`XSecure` 对两者都成立 | 运行常量 | `false` |
| F27 | H3 `lim` | `SFrame`：`sid / 4 < lim` | 本端 initial_max_streams_bidi | 无 | 运行常量 | `100` |
| F28 | H3 `reject : nat -> bool` | `H3Wire.h3_frames`、`h3_front`、`h3_outcome_q` | 本端对请求流上非法帧类型的判断 | 无。RFC 9114 规定了它：§7.2.8 的保留类型（`H3Frame.h2_reserved`：0x02、0x06、0x08、0x09）与 §7.2 中只能出现在控制流上的类型；未知类型必须忽略。`h3_frames_fuel_reject_irrelevant`：解析成功时结果与 `reject` 无关 | 运行常量；Y02 的反证固定 `reject := fun _ => false`，只能宣称旧定理在这类配置下空真 | `reject3 := fun _ => false`，不拒绝 §7.2.8 的保留类型，不是 RFC 取值 |
| F29 | H3 `mp : H2Msg.mprofile` | `h3_outcome_q` | 字段名、值、伪头校验等级与 Host 检查（RFC 9114 §4.2–4.3 的 SHOULD/MAY） | 记录的任意取值 | 运行常量 | `H3Msg.p_h3` |
| F30 | H3 `qpf : qprofile` | `Qpack.ric_verdict` | RFC 9204 §2.2.1 的选择 | 记录的任意取值 | 运行常量 | `q_impatient` |
| F31 | H3 `promised` | `Qpack.blocked_verdict` | 本端 SETTINGS_QPACK_BLOCKED_STREAMS | 无 | 运行常量 | `1` |
| F32 | H3 静态表 `sget : nat -> option field` | `QpackH3.decode_now` | 参数 | 无；RFC 9204 附录 A 的转写 `QpackStatic.qpack_static` 已存在（`H3Live.h3x_live_rfc` 使用），链定理没有用它 | 运行常量；最终定理对任意表成立，所以链的 QPACK 结论不依赖表的正确性，但见证的意义依赖 | `sget3`：6 项自定的表，不是附录 A（附录 A 的 0 是 `:authority`），Z05 |
| F33 | H3 初始 QPACK 表 `t0 : dqtable` | `j3init t0`、`qc0 t0` | 参数 | 无（容量、条目、插入计数、确认计数都可任取）。RFC 9204 §3.2.2：「The initial capacity of the dynamic table is zero」，表初始为空；只有最大容量（本端 SETTINGS_QPACK_MAX_TABLE_CAPACITY）是配置 | **否**：应只剩最大容量一个配置 | `QpackH3.ex_t0`：容量 40、已有 1 项、插入与确认计数为 1，不是 RFC 初始状态；见证只用静态引用，结论不受影响 |
| F34 | Hpack 静态表、Huffman 表 | `Hpack` 内的定义 | RFC 7541 附录 A、B 的转写（`scripts/gen-hpack.py`） | — | 不是输入（固定定义）；转写正确性同 1.6 的静态表行（L2） | — |

### 7.5 后端与每次运行的前提

| 编号 | 输入 | 出现在 | 来源 | 约束 | 同一次执行决定 | 具体运行 |
| --- | --- | --- | --- | --- | --- | --- |
| F35 | H1 第 2 跳读者 `mr2`、关系 `Rb` | `ChainTrace.Joint`、`XSpec.H1` | 使用方 | `Hf2 : faithful_tr qw_bytes_sp qw_full Rb qw_ok mr2`、`Hs2 : accept_stable mr2` | 运行常量；RFC 后端与 HAProxy 后端时由定理给出（第 6 节） | — |
| F36 | H2/H3 后端 profile `q` | `spec_full_mr q` | 使用方 | 任意 RFC profile；序列化固定为 `qw_bytes_sp` | 运行常量 | `strict` |
| F37 | `rt_ok (h_ws S)`、`rt_ok (t_ws (j_h3 S))` | `XSpec`、`SFChain`、`CrossOrigin` | 每次运行的前提 | 本次运行的写出 target 合法；对给定运行可判定 | 是（只看本次运行的写出），但不是由模型推出的；H1 链由 nginx 自己的检查 `ok_of` 给出，不需要 | 两个见证中已证 |
| F38 | 来源记录 `orgsF`、`orgsM`、`orgsB : nat -> O` | `CrossOrigin.Origin` | 各组件自己的记录 | `OriginAgree` / `HopAgree` 为前提；单射是结论中的可选前提 | **否**：线上没有来源字段（X4 = A13） | — |

### 7.6 结论

下表只列「否」与需要说明的「全称」「运行常量」项。前三行是这一轮能在模型里收缩的。

| 项 | 现状 | 建议 |
| --- | --- | --- |
| F09 `CSection` 内容与流号 | 与 HEADERS 字节无关，`dq_conn` 的 `y` 不参与 | Z02：要求 `CSection sid _ s` 的 `s` 是 `sid` 上 HEADERS 帧载荷经 QPACK 线格式解析的结果（`H3Live.qprefix_parse` 已有单字节整数子集），保留按 `(sid, ord)` 的身份 |
| F17、F18 `chunked` | H2 是按流号的自由函数，H3 每次提交任取 | 定义为本次运行的函数：「没有 Content-Length，且在处理请求头时流尚未结束」（H2 看 HEADERS 是否带 END_STREAM，H3 看请求头之后是否还有字节）；然后把 `ch` 从 `H2Chain` 的 Section 参数里去掉。只影响 `buffering = false` 时的写出形状，`XSecure` 的结论不变，但 `ngx_h2_front` 的写出集合会变小 |
| F33 初始 QPACK 表 | 任意 `dqtable` | 把 `t0` 换成由最大容量生成的 RFC 初始表（容量 0、无条目、计数 0），两个见证改用它 |
| F28、F32 `reject`、`sget` 的见证取值 | 见证用的不是 RFC 取值 | Z05：见证改用 `QpackStatic.qpack_static` 与「§7.2.8 保留类型 ∪ 控制流类型」；定理本身对任意取值成立，不用改 |
| F01 H1 攻击输入 | 限于写出类 `qw_ok`（含截断） | 这是威胁模型的边界：H1 链不覆盖客户端发送 `qw_ok` 之外的字节（畸形请求行、重复 Content-Length 等走私常用输入）。单跳定理 `NgxFull.ngx_full` 的前提同样是 `Forall qw_ok ws`；扩大写出类或加任意字节写出事件是独立的工作 |
| F02 H2 帧 | 以 `H2Wire.frame` 记录输入，帧头的字节层解析不在链中 | 记作模型范围；帧头解析（长度、类型、标志、流号）与 `conn_recv` 的对应是 A8 的一部分 |
| F04、F10、F11 传输与 QPACK 控制事件 | 抽象事件，不从 QUIC 包或编码器流字节解析 | 记作模型范围（X5）；F11 是 nginx 自己的动作，按实现对应列入 A7 |
| F15 `part` | 运行常量且是内容的函数 | 真实切分取决于到达时机；`Hpart` 已保证拼接不变，观察只在 `buffering = false` 时可见。若之后做 early-forwarding，应改为由到达事件决定 |
| F24、F25、F27、F31 本端设置 | 运行常量，与本次运行中本端发出的 SETTINGS 无关 | 模型不含本端发送方向，记作配置；它们是 nginx 的配置值，不是攻击者可控输入 |
| F38 来源记录 | 自由函数，一致性是前提 | 不变（A13）；线上没有来源字段，只能由部署保证 |

所有「否」项都在定理的全称参数里：现有定理对它们的任意取值成立，所以没有一条定理因此变假；收缩它们改变的是见证与模型对真实执行的忠实程度，而不是安全结论的强度。例外是 F09：在它被绑定之前，H3 的「字段节来自本次运行的字节」不是定理内容（第 6 节的 A7/A9）。

### 7.7 Z02、Z05 之后

7.6 表中的前四行在本轮有了模型内的处理：F09——在受限执行 `H3Bound.J3ReachB` 上，`CSection sid _ s` 的 `s` 必须是 `sid` 全部字节到达后由 `h3_front`、`qprefix_parse`、`qsec_of_raw` 从对应字段块读出的节（`QSectionBound`），`qpack_section_input_bound`、`h3_commit_fields_bound` 把它推到最终状态与提交；不受限的 `J3Reach` 仍保留（它是 `J3ReachB` 的上界，`j3reachb_reach`），所以旧定理不变、新定理更强。F28、F32、F33——见证 `H3Bound.h3_chain_witness_bound` 用 `reject_rfc`、`QpackStatic.rfc_sget` 与 `t0_rfc = dq0 0`。F17、F18（`chunked`）未改：它只影响 `buffering = false` 时的写出形状。

## 8. 研究基线与可信依赖图（Z08）

**基线。** Z 系列的合并提交 `dee615d` 是冻结的研究基线。`docs/baseline-z.txt` 由 `scripts/baseline.sh` 从该提交（`git show`，不读工作树）生成，记录：冻结提交的完整 SHA；工具链（Rocq 9.3.0、Dune 3.23.1，由 `flake.nix`/`flake.lock` 固定）；最终定理清单；以及理论文件、全部脚本与生成器（`scripts/`）、陈述与定义快照、`flake.nix`、`flake.lock`、`dune-project` 的 sha256。`scripts/baseline.sh --check` 列出工作树中与基线不同的文件并以 0 退出；`--strict`（R04）在有任何不同时以非零状态退出，可在 CI 或审阅时要求基线未被改动。R 系列之后的改动（`H2Chain.in_frame`、`ChainSecure.LifecycleSecure1` 等，见 `assurance-e2e.md` E29）会在 `--check` 中列出，基线本身不随之改变。最终定理：

| 定理 | 内容 | 前提的满足者 |
| --- | --- | --- |
| `XSpec.h1_xsecure`、`h2_xsecure`、`h3_xsecure` | 统一陈述 `XSecure` | `Sat.h1_final_sat`、`h2_final_sat`、`h3_final_sat` |
| `SFChain.h2_chain_store_forward`、`h3_chain_store_forward` | store-and-forward 的逐提交对应 | 同上 |
| `SFChain.h2_commit_final`、`h3_commit_final` | 提交时刻与最终状态一致 | `Sat.h2_final_strict_sat`、`Sat.h3_final_sat` |
| `H2Accept.h2_commit_accepted` | 提交与 nginx / RFC 消息层接受 | `H2Accept.h2_witness_compat`（兼容）、`h2_dev_commit`（不兼容） |
| `H3Bound.qpack_section_input_bound`、`h3_commit_fields_bound` | 字段节与 HEADERS 字节绑定 | `H3Bound.h3_witness_bound_sat` |
| `ChainSecure.h1_chain_secure`、`h2_chain_secure`、`h3_chain_secure` | 组合规格 | `Sat.chain_secure_sat` |
| `ChainSecure.h3_chain_secure_bound`（R02） | 组合规格与字段节绑定 | `H3Bound.h3_witness_bound_sat` 的运行 |
| `H2Glue.in_run_glue`、`in_run_ok_hst`、`hreach_glue`（R01） | 帧拼装精化 | `H2Glue.glue_split_witness` |
| `StreamTrace.stream_safe`、`H2Early.early_corresp`（F1–F4） | 提前转发的对应 | `H2EarlyRun.early_run_witness`、`early_reset_witness` |
| `H3Early.early3_corresp`（F5） | HTTP/3 提前转发的对应 | `H3EarlyRun.early3_run_witness`、`early3_reset_witness` |

它们都在全局上下文中封闭（`scripts/check-assumptions.sh` 的迁移块），陈述与关键定义的指纹在 `assurance-e2e.md` 末尾。

**依赖图。** `scripts/dep-graph.py` 按 `From FvHttp Require` 扫描链层文件（源码层，不是 Rocq 查询）。链层内部：

```mermaid
graph TD
  H2Chain --> ChainTrace
  H3Chain --> ChainTrace
  H3Chain --> H2Chain
  SFChain --> ChainTrace
  SFChain --> H2Chain
  SFChain --> H3Chain
  CrossOrigin --> ChainTrace
  CrossOrigin --> H2Chain
  CrossOrigin --> H2Run
  CrossOrigin --> H3Chain
  CrossOrigin --> H3Run
  XSpec --> ChainTrace
  XSpec --> H2Chain
  XSpec --> H3Chain
  H2Accept --> ChainTrace
  H2Accept --> H2Chain
  H2Accept --> H2Run
  H2Accept --> SFChain
  H3Bound --> ChainTrace
  H3Bound --> H2Chain
  H3Bound --> H3Chain
  H3Bound --> H3Run
  H3Bound --> SFChain
  H3Bound --> XSpec
  ChainSecure --> ChainTrace
  ChainSecure --> CrossOrigin
  ChainSecure --> H2Accept
  ChainSecure --> H2Chain
  ChainSecure --> H3Bound
  ChainSecure --> H3Chain
  ChainSecure --> SFChain
  ChainSecure --> XSpec
  H2Run --> ChainTrace
  H2Run --> H2Chain
  H3Run --> ChainTrace
  H3Run --> H2Chain
  H3Run --> H3Chain
  Sat --> ChainSecure
  Sat --> ChainTrace
  Sat --> H2Chain
  Sat --> H2Run
  Sat --> H3Bound
  Sat --> H3Chain
  Sat --> H3Run
  Sat --> SFChain
  Sat --> XSpec
  H2Glue --> H2Chain
  H2Glue --> H2Run
  H2Early --> H2Chain
  H2Early --> H2Glue
  H2Early --> StreamTrace
  H2EarlyRun --> H2Chain
  H2EarlyRun --> H2Early
  H2EarlyRun --> H2Run
  H2EarlyRun --> StreamTrace
  H3Early --> H2Chain
  H3Early --> H2Early
  H3Early --> H3Chain
  H3Early --> StreamTrace
  H3EarlyRun --> H2Chain
  H3EarlyRun --> H2Early
  H3EarlyRun --> H3Chain
  H3EarlyRun --> H3Early
  H3EarlyRun --> H3Run
  H3EarlyRun --> StreamTrace
```

每个文件的直接依赖与传递闭包大小：

| 文件 | 直接依赖（链层内） | 直接依赖（链层外） | 传递闭包大小 |
| --- | --- | --- | --- |
| `ChainTrace` | — | Bytes, ClosePolicy, CompRefine, CompSpec, CompStream, CompTrace, FwdSer, Grammar, InstH1, Middle, NgxE2E, NgxFull, NgxPolicy, Pair, RelayClose, ReqFwd, ReqFwdSp, ScopeCompose, SpFull, SpRun, Spec | 134 |
| `H2Chain` | ChainTrace | Abnf, Ambiguity, Bytes, ChainBatch, CompRefine, CompSpec, CompStream, CompTrace, CrossId, DownOrder, Exec, FwdSer, Grammar, H1Ser, H2Msg, H2State, H2Wire, Hpack, InstH1, InstIdent, Main, NgxH2, NgxH2Pair, NgxHeaders, NgxPolicy, Pair, ReqFwd, ReqFwdDev, ReqFwdSp, SpRun, Spec | 151 |
| `H3Chain` | ChainTrace, H2Chain | Abnf, Bytes, CompRefine, CompSpec, CompStream, CompTrace, CrossId, DownOrder, Exec, FwdSer, Grammar, H1Ser, H2Msg, H3Msg, H3Wire, InstH1, InstIdent, Main, NgxH2Pair, NgxH3, NgxPolicy, Pair, Qpack, QpackH3, ReqFwd, ReqFwdDev, SpRun, Spec | 152 |
| `SFChain` | ChainTrace, H2Chain, H3Chain | Abnf, Bytes, CompSpec, CompStream, CompTrace, CrossId, DownOrder, Grammar, H1Ser, H2Msg, H2State, H2Wire, H3Msg, H3Wire, Hpack, InstH1, InstIdent, NgxH2, NgxH2Pair, NgxH3, NgxPolicy, Pair, Qpack, QpackH3, ReqFwd, ReqFwdSp, SpRun, Spec | 153 |
| `CrossOrigin` | ChainTrace, H2Chain, H2Run, H3Chain, H3Run | Abnf, Bytes, CompSpec, CompStream, CompTrace, Grammar, H1Ser, H2State, H2Wire, H3Msg, Hpack, InstH1, InstIdent, NgxH2Pair, NgxPolicy, Pair, Qpack, QpackH3, ReqFwd, ReqFwdSp, SpRun, Spec | 156 |
| `XSpec` | ChainTrace, H2Chain, H3Chain | Abnf, Bytes, CompSpec, CompStream, CompTrace, Grammar, H1Ser, H2State, H3Msg, Hpack, InstH1, InstIdent, NgxH2Pair, NgxPolicy, Pair, Qpack, QpackH3, ReqFwd, ReqFwdSp, ScopeCompose, SpRun, Spec | 153 |
| `H2Accept` | ChainTrace, H2Chain, H2Run, SFChain | Abnf, Bytes, ChainRun, CompSpec, CompStream, CompTrace, Grammar, H1Ser, H2Msg, H2State, H2Wire, Hpack, InstH1, InstIdent, NgxH2, NgxH2Pair, NgxPolicy, Pair, RelayClose, ReqFwd, ReqFwdSp, SpRun, Spec | 156 |
| `H3Bound` | ChainTrace, H2Chain, H3Chain, H3Run, SFChain, XSpec | Abnf, Bytes, ChainRun, CompSpec, CompStream, CompTrace, DownOrder, Grammar, H1Ser, H2Msg, H3Frame, H3Live, H3Msg, H3Wire, InstH1, InstIdent, InstQpack, NgxH2Pair, NgxH3, NgxPolicy, Pair, Qpack, QpackH3, QpackStatic, RelayClose, ReqFwd, ReqFwdSp, SpRun, Spec | 160 |
| `ChainSecure` | ChainTrace, CrossOrigin, H2Accept, H2Chain, H3Bound, H3Chain, SFChain, XSpec | Abnf, Bytes, CompRefine, CompSpec, CompStream, CompTrace, Grammar, H1Ser, H2Msg, H2State, H3Msg, Hpack, InstH1, InstIdent, NgxH2Pair, NgxPolicy, Pair, Qpack, QpackH3, ReqFwd, ReqFwdSp, ScopeCompose, SecObs, SpFull, SpRun, Spec | 167 |
| `H2Run` | ChainTrace, H2Chain | Abnf, Bytes, ChainRun, CompSpec, CompStream, CompTrace, Grammar, H1Ser, H2State, H2Wire, Hpack, InstH1, InstIdent, NgxH2, NgxH2Pair, NgxPolicy, Pair, RelayClose, ReqFwd, SpRun, Spec | 153 |
| `H3Run` | ChainTrace, H2Chain, H3Chain | Abnf, Bytes, ChainRun, CompSpec, CompStream, CompTrace, DownOrder, Grammar, H1Ser, H2Msg, H3Msg, H3Wire, InstH1, InstIdent, NgxH2Pair, NgxH3, NgxPolicy, Pair, Qpack, QpackH3, RelayClose, ReqFwd, SpRun, Spec | 154 |
| `Sat` | ChainSecure, ChainTrace, H2Chain, H2Run, H3Bound, H3Chain, H3Run, SFChain, XSpec | Abnf, Bytes, ChainRun, CompSpec, CompStream, CompTrace, Grammar, H1Ser, H2State, H2Wire, Hpack, InstH1, InstIdent, NgxH2Pair, NgxPolicy, Pair, RelayClose, ReqFwd, ReqFwdSp, ScopeCompose, SpFull, SpRun, Spec | 168 |
| `H2Glue` | H2Chain, H2Run | Bytes, H2Wire, Hpack | 154 |
| `StreamTrace` | — | CompAgree, CompRefine, CompSpec, CompStream, CompTrace | 42 |
| `H2Early` | H2Chain, H2Glue, StreamTrace | Abnf, Bytes, CompRefine, CompSpec, CompStream, CompTrace, FwdSer, Grammar, H1Ser, H2Msg, H2State, H2Wire, Hpack, InstH1, InstIdent, NgxH2, NgxH2Pair, NgxPolicy, Pair, ReqFwd, ReqFwdSp, SpRun, Spec | 156 |
| `H2EarlyRun` | H2Chain, H2Early, H2Run, StreamTrace | Bytes, ChainRun, CompSpec, CompStream, CompTrace, Grammar, H2Frame, H2State, H2Wire, Hpack, InstH1, InstIdent, NgxH2Pair, NgxPolicy, Pair, ReqFwd, ReqFwdSp, SpRun, Spec | 157 |
| `H3Early` | H2Chain, H2Early, H3Chain, StreamTrace | Abnf, Bytes, CompRefine, CompSpec, CompStream, CompTrace, DownOrder, FwdSer, Grammar, H1Ser, H2Msg, H2Wire, H3Msg, H3Wire, InstH1, InstIdent, NgxH2Pair, NgxH3, NgxPolicy, Pair, Qpack, QpackH3, ReqFwd, ReqFwdSp, SpRun, Spec | 158 |
| `H3EarlyRun` | H2Chain, H2Early, H3Chain, H3Early, H3Run, StreamTrace | Bytes, ChainRun, CompSpec, CompStream, CompTrace, DownOrder, Grammar, H3Msg, H3Wire, InstH1, InstIdent, NgxH2Pair, NgxPolicy, Pair, Qpack, QpackH3, ReqFwd, ReqFwdSp, SpRun, Spec | 160 |

读法：第 6 节的五层对这张图上的每个节点都适用；链层之外的直接依赖分三组——规约层（`Spec`、`Grammar`、`Abnf`、`H2Msg`、`H3Msg`、`H3Wire`、`H3Frame`、`Qpack`、`QpackH3`、`QpackStatic`、`H2State`、`H2Wire`、`Hpack`、`SpRun`、`SpFull`），nginx 模型（`NgxH2`、`NgxH3`、`NgxPolicy`、`NgxH2Pair`、`NgxHeaders`、`ReqFwdSp`），组合框架（`CompSpec`、`CompStream`、`CompRefine`、`CompTrace`、`InstIdent`、`DownOrder`、`CrossId`）。第一组是逐条对照 RFC 的模型即规约，第二组对应外部假设 A7、A9 与 nginx 模块的实现对应，第三组是组合框架与身份模型，其定义（`CompTrace.Step`、`InstIdent.H3X`、`DownOrder.H3XF` 等）属于第 6 节的「模型定义」层。`CrossOrigin`、`H2Accept`、`H3Bound` 在源码上依赖见证文件 `H2Run`、`H3Run`：可执行步与见证用到其中的定义（`H3Run.j3step_fn`、`H2Run.hrun`、`H2Run.lit`），一般定理（`ngx_split`、`h2_impl_rfc`、`h2_commit_accepted`、`binv_reach`、`qpack_section_input_bound`、`h3_commit_fields_bound` 等）只用 `H2Chain`、`H3Chain`、`SFChain` 及其下层的定义。

