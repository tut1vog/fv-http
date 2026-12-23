# 语义对应 SC-I（SC01–SC10）：四项历史主张与 SD 1.0、HS 的对应

SC（Semantic Correspondence）回答三个问题：异构执行语义能否共享同一个安全定义（SC-Q1）；HS 已证明的协议安全性能在多大范围内迁移到 TD（SC-Q2）；SD 1.0 是否足以表达 TD 希望解释的安全性质（SC-Q3）。SC-I 只处理 TD-L2 已有的四项主张（L2-1 到 L2-4，按 #600 整改后的版本 a73a03d）与 HS-IV-A 冻结的协议执行域（#604，1d0bb43，`HSProto.hs_proto_no` 是唯一的 HS 基线）。

Rocq 文件是新增的 `theories/SCPair.v`、`theories/SCL2.v`、`theories/SCHS.v`<!-- sc-count: SCHS SCL2 SCPair = 86 -->，共 86 条定理、引理与推论，全部闭合、不含公理（`scripts/check-sc.sh` 对每条逐一 `Print Assumptions`）。SD 1.0、`HSProto.ProtoExec`、`HSCons.CStep`、TD 的 Profile 与机制等级都没有修改，没有新增历史案例。

**基线。** 分支是 `main` 合并 #604 的头（`claude/hs-iv-a-protocol`，含 #603）。#600 没有合入，所以 `TSL2R`、`TSL2X` 不在基线里：SC 需要的两处——`TSL2R.skip_sd` 的陈述与 `TSL2X.w_get_cl` 的载荷——在 `SCL2` 里按原定义重写（`sc01_both` 的前半、`SCL2.w_get_cl`），#600 合入后可以改为直接引用。#606（HS-IV-B）的 `rel_of_iff`、`rel_rfc_iff`、`proto_rel_same_obs` 本轮没有使用。

## 0. 结论

1. **TD-Σ 的 `SD` 不是冻结的 SD 1.0，两者互不蕴含。** MDEV/MPAIR 成员的谓词 `TSCand.SD_pair = Refine.NoSmuggle` 比较的是读方读出的（方法、目标、正文）列表与转发列表的前缀关系；SD 1.0 比较的是写方与读方报文在字节载体上的锚点与足迹（`SDAudit.BoundaryViolation`）。**在一般 PAIR 系统空间上（任意写方类 `F`、任意 `ReqFwd.backend`），经固定观察映射 π（HS-I 的 `HSDomain.pi`），`SD_pair` 与 `SD10sys` 互不蕴含**：存在 `SD_pair` 成立而 SD 1.0 不成立的系统（应答后关闭的后端，`SCPair.sdpair_not_sd10`），也存在 SD 1.0 成立而 `SD_pair` 不成立的系统（分帧正确但报错方法的后端，`SCPair.sd10_not_pair`），合起来是 `SCPair.sdpair_sd10_incomparable`。这个量化范围比 TD-Σ 成员的实际系统大：`TSCand.sys MPAIR` 只构造 `be_spec q`，`TSCand.sys MDEV` 只构造 `BodyDev.be_xspec d q`，两个反例的后端（`Expect.be_eclose`、`SCPair.be_relabel`）不是这样构造的。**MPAIR、MDEV 各自可构造系统子域上的关系仍待独立审查**（SC-O2），本轮没有在那里找到反例，也没有证明等价。两者共享的是一个**充分核心**：在写方类 `W` 上忠实的后端（`ReqFwdDev.faithful_on`）同时满足两者（`SCPair.core_both`）。
2. **四项主张的请求边界现象都能在冻结的 SD 1.0 上写出并证明。** 用同一个观察映射（写方报文是组件本意发送的那条报文，读方报文是后端每次取走的字节）：L2-1 在 v0.6 见证上 SD 1.0 违例**当且仅当**偏差跳过 POST /x 的内容（`SCL2.sc01_iff`，固定实例，两个方向）；L2-2 逐步转发的 HTTP/2 前端输出被协议族内的 RFC 后端读成两条请求，截断后为一条（`sc02_violation`、`sc02_capped_safe`，对照）；L2-3 在客户端字节上代理一跳违例、服务器一跳安全（`sc03_proxy_violation`、`sc03_server_safe`）；L2-4 nginx 由解码后的 `$uri` 构造的请求被 RFC 后端与 nginx 后端都读成两条（`sc04_violation`、`sc04_violation_ngx`）。L2-3 的历史后果（响应被当成另一资源的内容）**不是**请求边界性质，不在 SD 1.0 的 `ChainSmuggling` 之内，也不在 TD 与 HS 的执行模型之内。
3. **HS 的安全定理可以迁移到协议合规子域，迁移是精确的。** 设 `D = {(ws, be, fuel) | 每条写入的字节都是 SpecSends，be ∈ ProtoRecv}`，`R(e, h) := ce_n h = 0 ∧ cobs h 0 = π(e)`。执行覆盖（`SCHS.sc07_cover`）与性质迁移（`SCHS.sc07_transfer_pi`）都已证明，由 `hs_proto_no` 得到 `∀e∈D, ¬BoundaryViolation(π(e))`。覆盖用到的唯一接收方事实是「剩余字节是输入的后缀」，它由 `Spec.Req` 的定义证明（`SCHS.spec_suffix`），不引用任何安全性质。
4. **违例的执行不属于当前冻结的 `ProtoExec`，HS 因而给出归因。** 观察中有边界违例的局部执行不是当前 `ProtoExec` 中任何执行的观察（`SCHS.sc07_nogo`）。这只排除了冻结域内具有相同观察的执行，**不**说明它不属于完整形式化的 HTTP 协议，也**不**说明它不符合 RFC；当前冻结域是否有覆盖缺口，本轮没有证明（§9）。由此得到构造性的 `¬(Forall SpecSends ws ∧ ProtoRecv be)`（`SCHS.sc07_writer_or_reader`），具体归因由另一侧已证成立的推论承担（`sc07_writer_of_reader`、`sc07_reader_of_writer`）。四项主张逐项落地（`SCL2.sc07_attribution`）：L2-1 写方是 SpecSends、后端不在 ProtoRecv；L2-2 后端 `be_spec strict` 在 ProtoRecv、写方输出不是 SpecSends；L2-3 客户端请求是 SpecSends、代理不在 ProtoRecv；L2-4 用后端 `be_spec strict`（在 ProtoRecv）推出 nginx 写出的请求不是 SpecSends，nginx 后端 `be_ngx lim0` 是否属于 ProtoRecv 本轮未证（§6）。这些都是模型内的定理，不是对历史组件的断言。
5. **SC10 阶段性裁决：证据不足，暂不选择路线。** 已有证据支持 B 与 C 的组成部分，排除「直接把 TD-Σ 当前的成员谓词当作共享 SD」这一读法，不能排除 D。SC-Q3 的回答见第 12 节。

## 1. 结果矩阵

| 对象 | 局部谓词 | SD 1.0 对应 | 观察保持 | HS 复用 | 限制归属 |
| --- | --- | --- | --- | --- | --- |
| L2-1 | `TSCand.SD MDEV` = `Refine.NoSmuggle`（视图前缀）；TD 见证 `TSL2.cl0_iff_skip` | 固定实例上：SD 1.0 边界违例 ⇔ 偏差跳过 POST /x 这一行为属性（`sc01_iff`；不是两个安全谓词的等价）；跳过时两谓词同时失败（`sc01_both`）；安全侧到写方族（`sc01_family`、`sc01_rfc_family`）。一般 PAIR 系统空间上两谓词互不蕴含（`sdpair_sd10_incomparable`），MDEV 可构造子域上未审 | 边界信息保持；视图内容不进入 SD 1.0；`π` 的关闭约定见 §8 | 对照执行被覆盖并由 `hs_proto_no` 得安全（`sc07_l21`）；违例执行不在当前 `ProtoExec` 中；归因：后端不在 `ProtoRecv` | 性质不同（SC/SD，一般 PAIR 空间上已证）；实现证据不足（IV，FA-1b 仍是假设）；MDEV 可构造子域上两谓词的关系未证（SC，SC-O2）；违例执行在当前 `ProtoExec` 之外（已证），不等于协议覆盖完整 |
| L2-2 | TD 观察：`Stream.stream lenient` 读出的条数；`TSCand.MH2` 的系统空间不含逐步转发前端 | 固定实例对照：截断与否决定违例（`sc02_violation`、`sc02_violation_req`、`sc02_capped_safe`） | 写方报文取一条 HTTP/2 消息的转换结果；TD 读方与 `be_spec` 读方只在实例上一致（SC-O3b） | 后端在 `ProtoRecv`；HS 推出前端输出不是 `SpecSends`（`sc02_not_sends`） | 执行模型限制（TD：MH2 不含该前端）；观察信息不足（TD/SC：读方对应只到实例）；实现证据不足（IV） |
| L2-3 | TD 见证 `TSL2X.get_iff_skip`、`get_hops_disagree`（两个读方读同一段字节） | 代理一跳违例、服务器一跳安全（`sc03_proxy_violation`、`sc03_server_safe`）；后果不在 SD 1.0 内 | 三层分开：读方观察（已证）、机制主张（代理偏差，同源假设）、模型外后果（响应与缓存） | 服务器一跳被覆盖；代理一跳不在当前 `ProtoExec` 中；归因：代理不在 `ProtoRecv`，客户端请求是 `SpecSends`（`sc07_l23`） | 性质不同（SC/SD）；执行模型限制（TD：无响应方向、无代理写方）；协议域覆盖不足（HS：无响应方向）；SD 表达限制**未证明** |
| L2-4 | TD 见证 `NgxNgx.ngx_ngx_uri_var_smuggles`（`rd1` 读出两条视图） | 固定实例违例，RFC 后端与 nginx 后端都是（`sc04_violation`、`sc04_violation_ngx`）；安全侧到写方族（`sc04_safe_family`），见证在族外（`sc04_outside_class`） | 只到固定实例；没有「任意 `$uri` 配置、任意编码路径」的族结论 | 用 `be_spec strict`（在 `ProtoRecv`）推出写出的请求不是 `SpecSends`（`sc04_not_sends`）；`be_ngx lim0` 的 SD 1.0 违例已证，`ProtoRecv` 成员资格未证 | 证明尚未完成（SC/TD：族结论）；实现证据部分（IV） |

## 2. 共同的观察映射

SD 1.0 在一跳上的观察是一对报文表：写方报文 `WM i a f`、读方报文 `RM a f`（`SDGeneric`），违例是 `¬HopSI ∨ ¬Exclusive`（`SDAudit.BoundaryViolation`）。HTTP/1.1 的载体是一条连接上的字节偏移（`SDGenericH1.h1_w`、`h1_r`）。对 PAIR 形状的局部执行（写入列表 `ws`、后端 `be`、读取次数 `fuel`），SC 用的就是 HS-I 的映射 `HSDomain.pi`：

- 写方报文 `i` 是第 `i` 条写入，区间 `[prev cs i, cs_i)`，`cs = cums 0 ws`；
- 读方报文 `j` 是后端第 `j` 次取走的字节，锚点是上一次取走的末尾，区间到本次末尾（`HSDomain.rends`，按「剩余字节」算消费量）。

`SCHS.hobs` 是同一映射在字节串上的写法，`SCHS.pi_hobs` 证明二者一致。对 L2-2、L2-3 这类前端输出不是 `qwrite` 的见证，直接用 `hobs [x]`：写方报文是组件本意发出的那一条报文（HTTP/2 前端对一条 HTTP/2 消息的转换结果、客户端的一条请求）。这个切分是各局部模型本来就有的信息——每个见证都是把组件作用在一条报文上——是 SC 唯一做出的选择（§8）。

## 3. SC01：L2-1

**原始执行域与量化范围。** `TSCand.MDEV` 的系统是（写方类 `F`、后端 `BodyDev.be_xspec d q`），`TSCand.SD MDEV` 对**所有**读取次数与**所有** `F` 中写入组成的连接量化。TD 的见证是 `F = Pair.ngx_front`、`q = strict`、写入 `[TSL2.kw]`、三次读取。

**局部安全谓词。** `TSCand.SD MDEV (sys (F, d, q)) ⇔ Refine.NoSmuggle F (be_xspec d q)`（`SCPair.mdev_is_nosmuggle`，按定义）。`TSL2R.skip_sd` 的结论 `¬TSCand.SD MDEV …` 是这个谓词的否定，不是 SD 1.0 的。

**公共安全谓词。** `SCPair.SD10 ws be fuel := ¬BoundaryViolation (π ws be fuel)`，它就是单跳的 `¬ChainSmuggling`（`SCPair.sd10_single_hop`）；系统形式 `SD10sys F be` 与 `SD_pair` 同样量化。

**映射使用的信息。** 写入的字节长度与后端每次留下的剩余字节；不用后端报出的方法、目标、正文。

**观察是否保持。** 边界信息保持；内容不进入 SD 1.0 的边界观察。在一般 PAIR 系统空间上两个谓词互不蕴含（§8，`sdpair_sd10_incomparable`）；`sys MDEV` 可构造的子域上未审（SC-O2）。

**已证的蕴含方向。**

| 定理 | 内容 | 范围 |
| --- | --- | --- |
| `SCL2.sc01_iff` | `BoundaryViolation (π [kw] (be_xspec d strict) 3) ⇔ bd_skip d POST /x = true`：边界违例与偏差的一个行为属性等价，不是 `SD_pair` 与 SD 1.0 两个安全谓词等价 | 固定输入、任意偏差 `d`，双向 |
| `SCL2.sc01_both` | 跳过时 `¬TSCand.SD MDEV …` 与 SD 1.0 违例同时成立（前半即 `TSL2R.skip_sd` 的陈述） | 同上，单向 |
| `SCL2.sc01_family` | 偏差 `d` 的后端在它不跳过的写入（或无正文的写入）组成的任意连接上满足 SD 1.0 | 模型族（任意 `d`、`q`、写入列表、读取次数） |
| `SCL2.sc01_rfc_family` | RFC 后端在 nginx 的全部写入上满足 SD 1.0（`TSL2R.sd_contrast` 的安全侧推广到整个写方类） | 模型族 |
| `SCPair.core_both` | 在 `W` 上忠实的后端同时满足 `SD_pair` 与 SD 1.0 | 一般定理 |

**未证的义务。** MDEV 可构造子域（`be_xspec d q` 这一族后端）与 MPAIR 可构造子域（`be_spec q`）上 `SD_pair` 与 `SD10sys` 的关系：两个反例的后端都不是这样构造的，子域内的关系没有研究（SC-O2）。不跳过 POST /x 不说明偏差安全，这一点在 SD 1.0 上同样成立：`SD10sys` 对所有写入量化。

## 4. SC02：L2-2

**原始执行域。** `H2Stream.front_progressive p_loose false t_base fl_cl0 [evil_request] []`：一条声明 `content-length: 0`、内容是一条完整请求的 HTTP/2 消息，经逐步转发的转换器；TD 的观察是 `Stream.stream lenient` 读出的请求条数（`TSL2X.h2_progressive`）。TD-Σ 里与 HTTP/2 有关的成员 `TSCand.MH2` 的系统是（`H2Trans.tprofile`、`Profile`），安全谓词 `SD_h2` 用的是存储转发的 `H2Trans.serialize`；逐步转发的前端不在这个系统空间里，所以 `TSCand.SD MH2` 无法陈述 L2-2（这是成员定义的事实，不需要证明）。

**SD 1.0 对应。** 写方报文是这一条 HTTP/2 消息转换出的全部字节（78 字节），读方是协议族内的 RFC 后端：

| 定理 | 内容 |
| --- | --- |
| `SCL2.sc02_violation`、`sc02_violation_req` | `be_spec strict` 与 `be_spec lenient_req` 都在 47、78 处各取一条，第二条的锚点在写方报文内部：违例 |
| `SCL2.sc02_capped_safe` | 截到声明长度后（47 字节）只取一条，结束在报文末尾：`HopSI ∧ Exclusive` |

这是 SD 1.0 上的固定实例对照：保持其余条件不变，只改「是否截断」，一个违例、一个安全。

**观察保持。** TD 的读方（`Stream.stream lenient`）与这里的读方（`be_spec`）在这一实例上给出相同条数（2 与 1），一般的对应没有证明。这正是 TD-L2-II-A 建议的下一步（在 `be_stream`、`Stream.stream`、`ngx_rd` 之上统一读方）；读方统一 TD 已在 #605 给出（§16，SC-O3a），读方条数与 SD 1.0 边界观察的一般对应仍待做（SC-O3b）。

**HS。** 后端在 `ProtoRecv`，于是 HS 推出前端输出不是 `SpecSends`（`sc02_not_sends`）：在形式化协议里，这一现象是写方的责任。

## 5. SC03：L2-3

按评审要求分三层。

| 层 | 内容 | 状态 |
| --- | --- | --- |
| 已有读方观察 | 跳过 GET 内容的读法与 strict 读法在客户端字节上的分歧（`TSL2X.get_iff_skip`、`get_hops_disagree`） | SD 1.0 上：代理一跳违例（`sc03_proxy_violation`，在 48、79 处各取一条），服务器一跳安全（`sc03_server_safe`） |
| 机制主张 | 代理认为 GET 没有内容（FA3-1a，同源，作为假设） | 模型内：代理不在 `ProtoRecv`（`sc03_not_proto`），客户端请求是 `SpecSends`（`sc03_sends`），所以 HS 把违例归于代理（`sc07_l23`） |
| 模型外后果 | 代理把另一资源的内容当作所请求页面的响应 | 不是请求边界性质；TD 与 HS 都没有响应方向；未证明 SD 1.0 无法表达它 |

限定：比较的是两个读方对同一段客户端字节的读法，没有代理写方的模型（TD 的 OP3-2），所以服务器实际收到的字节（代理转发的内容）不在模型里。

## 6. SC04：L2-4

**原始执行域。** 固定的客户端请求（路径里有编码的 CR LF）、`proxy_pass` 含 `$uri` 的 nginx 配置；TD 的结论是 nginx 后端的读循环 `NgxNgx.rd1` 读出两条视图（`ngx_ngx_uri_var_smuggles`），#600 整改后为 M2。

**SD 1.0 对应。** 写方报文是 nginx 由这条客户端请求构造的那一条请求 `NgxNgx.uri_write`：

| 定理 | 内容 | 范围 |
| --- | --- | --- |
| `SCL2.sc04_violation` | RFC 后端在 28、77 处各取一条：违例 | 固定实例 |
| `SCL2.sc04_violation_ngx` | nginx 后端（`ReqFwd.be_ngx`）同样 | 固定实例 |
| `SCL2.sc04_safe_family` | nginx 后端在扩展后的 nginx 写方类 `NgxNgx.ngx_front_x` 上满足 SD 1.0（TD 的 MC4-2 安全侧） | 模型族 |
| `SCL2.sc04_outside_class` | `uri_write` 不在 `ngx_front_x` 内 | — |

固定实例没有被扩大：没有「任意 `$uri` 配置、任意编码路径都违例」的族结论，SC 也不声称有。

**HS。** 归因用的接收方是 RFC 后端 `be_spec strict`：它在 `ProtoRecv`，于是 HS 推出 `uri_write` 的字节不是 `SpecSends`（`sc04_not_sends`、`sc07_attribution`）。两种接收方的证据并不对称：

| 接收方 | SD 1.0 实例结论 | `ProtoRecv` 成员资格 |
| --- | --- | --- |
| `be_spec strict` | 已证（`sc04_violation`） | 已证（定义） |
| `be_ngx lim0` | 已证（`sc04_violation_ngx`） | 本轮未证 |

所以「nginx 写出的请求不是 `SpecSends`」可以保留，但它经由 RFC 后端得到；本轮没有证明 nginx 接收方属于 `ProtoRecv`，也没有用 nginx 接收方做 HS 归因。

## 7. SC05：写方与读方证据的充分性

| 主张 | 模型内已有的信息 | 由已有定理推出（本轮） | 需要额外假设 | 需要独立实现证据 |
| --- | --- | --- | --- | --- |
| L2-1 | nginx 写方模型 `TSL2.kw`；偏差词汇 `BodyDev` | SD 1.0 上的双向实例结论；`kw` 是 `SpecSends`（`sc01_kw_sends`）；偏差后端不在 `ProtoRecv`（`sc01_not_proto`） | 历史后端跳过 Content-Length（FA-1b，结果反推）：SC 的结论都以「`d` 跳过」为前提，不确认它 | 后端实现；nginx 写方的 C 证明条件（IV 的 CX-1 与 MI3-P1 前提），本轮未用 |
| L2-2 | 按 RFC 9113 写的逐步转发转换器（不是历史组件） | SD 1.0 对照；输出不是 `SpecSends` | AS2-1–AS2-4（一般转换器代替历史组件、固定消息、单连接） | 历史前端组件 |
| L2-3 | 代理读法（`BodyDev.cl0_methods [GET]`）、strict 服务器 | 两跳的 SD 1.0 结论；代理不在 `ProtoRecv`；客户端请求是 `SpecSends` | 代理行为（FA3-1a）；没有代理写方 | 代理与服务器的实现 |
| L2-4 | `NgxUri.ngx_norm` 的解码、`uri_write` | SD 1.0 实例违例（两种后端）；写方不是 `SpecSends`；见证在 `ngx_front_x` 之外 | 固定配置与固定输入 | 解码一步已有与来源无关的依据（TD 的 E 为 PARTIAL）；写方构造没有 C 证明 |

没有为完成对应而假设待证结论：每条 SD 1.0 结论都从局部模型的定义算出或证明，`π`/`hobs` 只读写入长度与剩余字节。

## 8. SC06：观察语义保持

| 审查项 | 结果 | 依据 |
| --- | --- | --- |
| 映射是否丢失必要信息 | **是，对内容。** SD 1.0 的边界观察不含方法、目标、正文：分帧正确而报错方法的后端在 SD 1.0 上安全、在 `SD_pair` 上不安全。SD 1.0 另有 `SDAudit.CommitSemIntegrity` 管内容，但它不在 `ChainSmuggling` 里 | `SCPair.sd10_not_pair` |
| 映射是否凭空补充信息 | **是，对关闭。** `π` 令消费终点等于报文终点（HS-I 的约定 `ce = me`）。应答后关闭、丢弃剩余字节的后端，在 `π` 下表现为一条读方报文覆盖了后面的写入；`Refine.gamma` 把这种「读完即关」当作安全。后端类型 `ReqFwd.backend` 不区分「消费」与「关闭时丢弃」，这一区分是映射加进去的解释 | `SCPair.sdpair_not_sd10` |
| 四个见证的违例是否由上一条约定造成 | **实例计算支持「否」，后半依赖后端语义。** 分三层：(1) 一般引理 `SCL2.bv_two` 只要求 `rends = [a; b]` 与 `0 < a`，它证明违例，**不**证明关闭与丢弃不存在，也**不**证明 `a` 小于写方长度；(2) 固定实例计算（`SCL2.Inside`，`sc06_l21`–`sc06_l24`，五个后端）进一步给出：第一次取走返回的剩余字节恰好是输入从 `a` 起的后缀（这一步没有丢弃或补充字节），`0 < a < length x`，第二次取走结束在写方报文末尾；违例的锚点 `a` 只由第一次取走决定（`bv_inside`）；(3) 第二次取走是「消费」还是「关闭并丢弃」，`ReqFwd.backend` 的类型不区分，属于后端语义解释：对 `be_spec` 剩余字节按定义就是解析器的剩余（`SCHS.be_spec_suf`），对 `be_xspec` 由 `BodyDev` 的定义、对 `be_ngx` 由 `NgxReq` 的定义决定，本轮没有单独证明后两者不丢弃。违例结论不依赖第 (3) 层 | `bv_two`、`Inside`、`sc06_l21`–`sc06_l24`、`bv_inside` |
| 固定实例是否被扩大为模型族 | 否。实例结论（`sc01_iff`、`sc02_*`、`sc03_*`、`sc04_violation*`）都按实例陈述；族结论只出现在安全侧，且都由 `faithful_on` 推出（`sc01_family`、`sc01_rfc_family`、`sc04_safe_family`） | 各定理的量词 |
| 单次执行性质是否被扩大为系统性质 | 否。违例实例只用来否定全称的系统性质（一个反例足够）；正面的系统性质只来自族定理 | `SD10` 与 `SD10sys` 分开定义 |
| 是否通过映射定义编码了预期结论 | 否。映射只读写入长度与剩余字节；同一映射在同一模型里给出两种结论（`sc01_iff` 的两个方向、L2-2 的截断对照、L2-3 的代理与服务器）；HS 一侧的覆盖关系是观察相等，不是安全性 | `SCHS.hobs`、`SCHS.sc07_cover` |

## 9. SC07：HS 安全定理的复用

**基线。** `HSProto.hs_proto_no : HSNo ProtoExec ce_n cobs`，执行域 `ProtoExec` 只要求每跳写方是 `SpecSends`、接收方在 `ProtoRecv`、状态 `CReach` 可达。

**局部执行域 `D` 与对应关系 `R`。**

```
D := {(ws, be, fuel) | Forall (λw. SpecSends (qw_bytes w)) ws ∧ ProtoRecv be}
R((ws, be, fuel), h) := ce_n h = 0 ∧ cobs h 0 = π ws be fuel
S_i(e) := ¬BoundaryViolation (π e)        S_H(h) := ¬ChainSmuggling (cobs h) (ce_n h)
```

`D` 是局部模型里已有的协议合规子域：它对 TD 的写方类与后端都不作限制，只取其中写方字节是规范报文、后端属于形式化接收方族的执行。

**执行覆盖**（`SCHS.sc07_cover`，字节串形式；`π` 形式经 `pi_hobs`）：对 `D` 中每个执行，构造一跳的 HS 执行——写出全部字节、全部交付、全部读入，然后只要分帧函数接受就提交（`SCHS.commit_loop`、`cstate_of_run`）。所得可达状态的 SD 观察恰好是局部观察。构造只用到接收方留下的剩余字节是输入的后缀（`SCHS.BeSuf`），对 `ProtoRecv` 的成员它由 `Spec.Req` 的定义逐层证明（`SCHS.spec_suffix`：取行、字段、头部、chunked、正文各一条引理），与安全性质无关。

**性质迁移**（`SCHS.sc07_transfer`、`sc07_transfer_pi`）：`R` 是观察相等，`S_H(h) ⇒ S_i(e)` 是直接的；于是 `∀e∈D, S_i(e)`。域非空（`SCHS.sc07_nonvacuous`：两条 GET、strict 后端、两次提交）。

**实例。** L2-1 的 RFC 对照执行（`[kw]`、`be_spec strict`）在 `D` 内，被覆盖并由 `hs_proto_no` 得到 SD 1.0 安全（`SCL2.sc07_l21`）；L2-3 的服务器一跳同样（`sc07_l23`）。

**不在当前 `ProtoExec` 中与归因。** `SCHS.sc07_nogo` 的严格结论是 `BoundaryViolation o ⇒ ¬∃h k, ProtoExec h ∧ k ≤ ce_n h ∧ cobs h k = o`：它只排除当前冻结域中具有相同观察的执行。三个命题要分开：

| 命题 | 本轮状态 |
| --- | --- |
| 违例执行不属于当前 `ProtoExec` | 已证（`sc07_nogo`） |
| 违例执行不属于完整形式化的 HTTP 协议 | 未证：冻结域只是一个子域（单跳 HTTP/1.1、`SpecSends` 写方、`ProtoRecv` 接收方） |
| 违例执行不符合 RFC | 未证：RFC 没有在本轮形式化为执行集合 |

所以本轮不能说「不存在 HS 覆盖缺口」。HS 的定理在这里起的作用是归因：`sc07_writer_or_reader` 保留构造性的 `¬(Forall SpecSends ws ∧ ProtoRecv be)`，具体落到写方或读方，由已证明另一侧成立的推论承担（`sc07_writer_of_reader`、`sc07_reader_of_writer`，逐项见 `SCL2.sc07_attribution`）。

**没有做的。** 没有证明双向执行等价，也不需要。TD 的写方类（`qw_ok`、`Pair.ngx_front`、`NgxNgx.ngx_front_x`）是否落在 `SpecSends` 内没有证明（SC-O1）；本轮只对具体写入 `kw`、L2-3 的客户端请求逐个证明。在族的层面，安全侧另有一条不经 `hs_proto_no` 的路径（HS-I 的 `HSDomain.pi_boundary`、本文件的 `pi_boundary_on`），本轮按要求以 `hs_proto_no` 为基线，两条路径并存。

## 10. SC08：对应失败的原因归属

只登记已有数学结果能支持的归属；未证明的标为待研究。

| 主张 | 原因 | 状态 | 后续责任 |
| --- | --- | --- | --- |
| L2-1 | 性质不同：在一般 PAIR 系统空间上，`SD_pair` 与 SD 1.0 互不蕴含 | **已证**（`sdpair_sd10_incomparable`）；在 L2-1 实例上二者同时失败（`sc01_both`） | SC / SD |
| L2-1 | 证明尚未完成：MDEV（与 MPAIR）可构造子域上二者的关系 | 待研究（SC-O2） | SC |
| L2-1 | 实现证据不足：后端行为是结果反推 | 沿用 TD 登记（E 为 INSUFFICIENT） | IV |
| L2-1 | 协议域之外（当前 `ProtoExec`） | **已证**：违例执行不在当前 `ProtoExec` 中（`sc07_nogo`），后端不在 `ProtoRecv`（`sc01_not_proto`） | — |
| L2-1 | 协议域覆盖不足 | **未证，也未排除**：「在当前冻结域之外」不等于「不在完整形式化协议内」或「不符合 RFC」（§9） | HS / SC |
| L2-2 | 执行模型限制：`TSCand.MH2` 的系统空间不含逐步转发前端 | 按成员定义成立 | TD |
| L2-2 | 观察信息不足：TD 读方与 `be_spec` 读方的对应只到实例 | 读方统一见 #605（SC-O3a）；边界观察对应待研究（SC-O3b） | TD / SC |
| L2-2 | 实现证据不足：前端是一般转换器而非历史组件 | 沿用 TD 登记 | IV |
| L2-3 | 性质不同：历史后果是响应归属与缓存，不是请求边界 | 判断成立；**未证明** SD 1.0 无法表达 | SC / SD |
| L2-3 | 执行模型限制：TD 无响应方向、无代理写方 | 沿用 TD 的 OP3-1、OP3-2 | TD |
| L2-3 | 协议域覆盖不足：HS 无响应方向 | HS 自身登记（HS-O3） | HS |
| L2-4 | 证明尚未完成：只到固定实例 | 族结论未证；安全侧族结论已证（`sc04_safe_family`） | SC / TD |
| L2-4 | 协议域之外（当前 `ProtoExec`）：经 `be_spec strict` 归于写方 | **已证**（`sc04_not_sends`）；nginx 接收方 `be_ngx lim0` 的 `ProtoRecv` 成员资格未证 | SC / HS |
| L2-4 | 实现证据不足：写方构造没有 C 证明 | 沿用 TD 登记（E 为 PARTIAL） | IV |
| 全部 | SD 表达限制 | **没有一项被证明是 SD 1.0 的表达限制**：四项的请求边界部分都已在 SD 1.0 上证明；L2-3 的后果是否可表达未定 | — |

## 11. SC09：实际复用审计

| 类别 | 内容 |
| --- | --- |
| 直接复用的定义 | SD 1.0：`SDGeneric.StructIntegrity`、`SDTrans.HopSI`、`SDGeneric.Exclusive`、`SDAudit.BoundaryViolation`、`SDCore.ChainSmuggling`、`SDGenericH1.h1_w`、`h1_r`；HS：`HSDomain.pi`、`rends`、`cums`、`HSProto.ProtoExec`、`ProtoRecv`、`HSCons.CStep`、`CReach`、`cpi`、`cobs`、`cexec`、`HSSpec.SpecSends`、`HSExec.xs`、`xc`、`xfull`；TD：`TSCand.SD`、`SD_pair`、`sys`、`MDEV`、`BodyDev.be_xspec`、`qw_xok`、`cl0_methods`、`TSL2.kw`、`H2Stream.front_progressive`、`fl_cl0`、`NgxNgx.uri_write`、`ngx_front_x`；其他：`Refine.NoSmuggle`、`Expect.be_eclose`、`ReqFwdDev.faithful_on`、`ReqFwd.be_spec`、`be_ngx` |
| 直接复用的定理 | `HSProto.hs_proto_no`、`HSDomain.pi_boundary`、`HSDomain.cums_incr`、`HSExec.hop_firstn_boundary`、`SDConsolidate.h1_exclusive`、`ReqFwd.faithful_spec`、`Refine.compose`、`Refine.compose_faithful_on`、`Expect.faithful_eclose`、`BodyDev.faithful_xspec`、`NgxNgx.faithful_x`、`TSL2.kw_front`、`TSL2.cl0_iff_skip`、`Pair.ngx_front_ok`、`ReqFwdDev.qw_ok_ctl_wider`、`Ambiguity.req_unique`、`Main.spec_accept`、`ReqFwd.spec_nil`、`HSSpec.msg_get_sends` |
| 需要额外条件才能复用 | `HSDomain.pi_boundary` 只对 `qw_ok` 与 `faithful` 陈述，SC 需要任意写方类上的忠实性：重写为 `SCPair.rends_prefix_on`、`pi_boundary_on`（证明同构）；`hs_proto_no` 需要执行覆盖：新增后缀引理与提交循环 |
| 新增的对应引理 | 86 条：`SCPair` 15 条（两谓词的关系与共同核心）、`SCHS` 34 条（后缀引理、观察对应、执行覆盖、迁移、不可覆盖、归因）、`SCL2` 37 条（四项主张的实例与族结论、规范报文证明、违例依据的实例计算） |
| 重写而非引用 | `TSL2R.skip_sd` 的陈述（`sc01_both` 前半）、`TSL2X.w_get_cl`（#600 未合入） |
| 仍依赖专用语义的部分 | L2-2 的逐步转发前端（`H2Stream`）；L2-4 的路径解码（`NgxUri`）；偏差词汇 `BodyDev`；TD 的三种读方（`be_stream`、`Stream.stream`、`ngx_rd`）只在实例上与 `rends` 对齐 |

## 12. SC10：对 SD 1.0 的阶段性裁决

| 路线 | 已有证据支持的 | 不能排除的 | 已排除的 |
| --- | --- | --- | --- |
| A：统一 Profile 与统一 SD | 无（SC-I 不检验 Profile 的统一） | 原则上不能排除 | — |
| B：异构 Profile，共享统一 SD | 三种执行词汇（`BodyDev`、HTTP/2 转换输出、nginx 请求构造）上的请求边界现象都能在冻结的 SD 1.0 上经同一观察映射陈述并证明（§3–§6）；HS 的定理经同一映射迁移（§9） | 是 | 在一般 PAIR 系统空间上，「把 TD-Σ 当前的成员谓词当作共享的 SD」：`SD_pair` 与经 π 的 SD 1.0 互不蕴含（`sdpair_sd10_incomparable`）。MPAIR、MDEV 可构造子域上没有排除（SC-O2）。B 要成立，成员谓词须换成 SD 1.0 加各成员的观察映射，或在可构造子域上证明二者一致；本轮只对 PAIR/DEV 形状的执行做了 |
| C：共享公共安全核心，允许专用性质 | 共同的**充分**核心 `faithful_on` 同时推出 `SD_pair` 与 SD 1.0（`core_both`）；`SD_pair` 的内容分量与 L2-3 的响应后果是 SD 1.0 边界之外的性质 | 是 | — |
| D：相互关联的安全性质族 | `SD_pair` 与 SD 1.0 互不蕴含但有共同充分核心，这与「相互关联的性质族」一致 | 是 | — |

**裁决：证据不足，暂不选择。** 需要特别区分两件事：本轮得到的公共部分是**统一观察**（同一个 `π`/`hobs`，跨三种执行词汇与 HS 都可用）和**共同充分条件**（`faithful_on`），还没有一个被两种性质**共同蕴含**的公共安全性质。路线 C 若要求后者，目前没有证据；若只要求前者，证据已经在。这正是评审指出的「统一安全性质与统一安全观察是两种不同要求」。

**三个研究问题的阶段性回答。**

- **SC-Q1**：部分是。四项主张的异构执行可以共享冻结的 SD 1.0（同一观察映射下都已在固定实例上证明）。在一般 PAIR 系统空间上，经固定观察映射 π，`SD_pair` 与 `SD10sys` 互不蕴含；MPAIR、MDEV 各自可构造系统子域上的关系仍待独立审查，所以「TD-Σ 成员谓词与 SD 1.0 不共享语义」只在一般空间上成立。
- **SC-Q2**：HS 的安全定理精确地迁移到协议合规子域 `D`（覆盖与迁移都已证明）；违例执行不是当前 `ProtoExec` 中任何执行的观察（`sc07_nogo`），HS 对它们给出的是归因而不是安全性；这不说明它们在完整协议或 RFC 之外。族层面的迁移还差 TD 写方类与 `SpecSends` 的包含关系（SC-O1）。
- **SC-Q3**：就请求边界而言，SD 1.0 足以表达四项主张希望解释的性质（四项都在 SD 1.0 上证明了实例结论）。L2-3 的历史后果是否能由 SD 1.0 表达没有确定；TD-Σ 现有的 `SD` 表达的是另一个性质。

## 13. 剩余义务

| 编号 | 义务 | 责任 |
| --- | --- | --- |
| SC-O1 | TD 写方类（`qw_ok`、`Pair.ngx_front`、`NgxNgx.ngx_front_x`）的字节落在 `HSSpec.SpecSends` 内，或刻画落在其外的部分 | SC / HS |
| SC-O2 | MPAIR（`be_spec q`）与 MDEV（`BodyDev.be_xspec d q`）各自可构造系统子域上 `SD_pair` 与 `SD10sys` 的关系 | SC |
| SC-O3 | 按 §16 重新划分。SC-O3a（读方统一，TD 已在 #605 完成，SC 不重复）：`be_stream`、`Stream.stream` 是 `CompStream.mstream` 的实例，`ngx_rd` 在 L2-4 实例上与之一致。SC-O3b（边界观察对应，待做）：`mstream` 的读出条数与 π 的读方报文 `rends` 之间的一般关系，以及 `Excess`/`Exact` 与 `BoundaryViolation` 的逻辑关系 | SC |
| SC-O4 | 用 #606 的 `rel_rfc_iff`、`proto_rel_same_obs` 把 `D` 的后端扩大到关系型接收方 | SC |
| SC-O5 | L2-3 的响应归属后果能否由 SD 1.0 或 SD 族中的性质表达；需要响应方向的执行模型 | SD / TD / HS |
| SC-O6 | 关闭时丢弃的字节：`ReqFwd.backend` 不区分消费与丢弃，`π` 的约定把丢弃算作消费（`sdpair_not_sd10`）；要让 SD 1.0 正确判断关闭型后端，需要在后端类型或映射中显式表示关闭 | SC / SD |

## 14. 本轮没有做的事

- 没有修改 SD 1.0、Profile、HS 的协议执行域或 TD 的机制解释等级。
- 没有新增历史案例，没有设计通用语义框架，没有研究最小性、可判定性与复杂度。
- 没有在真实软件或环境里复现任何行为；所有结论都是模型内的定理。
- 没有新增 JSON 登记或 CI 任务；`scripts/check-sc.sh` 是本地的公理审计脚本，CI 的 `scripts/check-axioms.py` 也覆盖 `theories/` 下的全部常量。

## 15. 公理审计

```
scripts/check-sc.sh
sc-count: 86 results in SCHS SCL2 SCPair
ok: 86 semantic-correspondence theorems closed under the global context
```

## 16. 后续成果说明：TD-L2-II-B（#605）

SC-I 保持 #600（a73a03d）的冻结口径，不追溯修改上面的评价。评审时 TD 在 #605（`theories/TSL2B.v`，未合入，头 328c7e3）取得了共同读方抽象，记在这里，避免 SC-II 重复：

| #605 的结果 | 内容 | 与 SC-I 的关系 |
| --- | --- | --- |
| `CompStream.mstream` | `be_stream`、`Stream.stream` 是消息读方 `mreader` 的流 `mstream` 的实例（`ReqFwd.be_stream_mstream`、`CompInst.spec_view_mstream`）；`ngx_rd` 是 `CompSched.rloop` 在 `ngx_mr` 上的实例（`NgxNgx.ngx_rd_rloop`），与 `mstream` 只在 L2-4 实例上一致（`l24_common`）；#605 把四个见证都陈述在 `mstream` 上 | 解决了 SC-O3 原先登记的「读方统一」部分（SC-O3a）；SC-I 的 L2-2 读方对应只到实例，这一判断针对的是 #600 的口径 |
| `Excess`、`Exact` | 读出条数多于（等于）参考条数 `n` | 是读方观察，不是边界观察：它数请求，不看锚点与足迹 |
| `excess_refutes` | 字节是 `qstream ws` 时，`Excess … (length ws)` 否定 `Refine.NoSmuggle` | 连接的是 `SD_pair`，不是 SD 1.0；与 SC-I 的 SD 1.0 实例结论并列 |
| `l21_l23_open` | L2-1、L2-3 的字节上 strict 解析器第一条之后不关闭 | 与 §8 的第 (3) 层同一问题的一部分（`be_mr` 丢掉关闭标志）；只覆盖解析器的关闭标志，不覆盖 `be_xspec` 的剩余字节解释 |
| `l24_shape` | L2-4 的写入由 `be_ngx` 读出，否定只含这一条写入的类上的 `NoSmuggle` | 系统不在 TD-Σ 成员内，与 `sc04_violation_ngx` 并列 |

尚未完成的是边界观察的对应（SC-O3b）：`Excess`/`Exact` 与 `BoundaryViolation (π …)` 之间、`mstream` 的条数与 `rends` 的长度和锚点之间的一般关系。四个实例上两边都已算出（#605 的 `l21_excess`–`l24_excess` 与本文的 `sc01_iff`、`sc02_violation`、`sc03_proxy_violation`、`sc04_violation`），一般定理没有。

注：`SCPair.sdpair_not_sd10`、`SCPair.sdpair_sd10_incomparable` 在评审版本（91dfefd）里名为 `pair_not_sd10`、`pair_sd10_incomparable`。`pair_` 前缀是遗留证明审计（`scripts/check-legacy.sh`）保留给组件配对定理的，所以改名，陈述没有变。
