# PC：Profile 符合性（PC01–PC30）

主线验收标准是 Implementation ⊑ Profile，不是整个实现的完全正确性。三层分工如下：

- HTTP 语义层；
- Profile 层：P_nginx ∥ P_backend ⊨ φ；
- 实现层：I ⊑ P。

两层之间由组合精化与性质保持连起来。对安全性质，允许发散的有限轨迹精化 Traces_fin(I) ⊆ Traces_fin(P) 已经足够；观察语义必须保留目标性质依赖的事件，不能靠隐藏事件得到平凡精化。

本阶段先审计已有工作，然后只补缺口。精化与模拟的通用理论不重建：带观察映射的前向模拟、有限历史的观察迹迁移在 INV（`INVEvent.ObsFwdSim`、`obs_trace_sim`、`trace_transfer`），安全迁移在 PF-IV（`PFTransfer.safe_transfer`），观察包含、前缀观察与组合在 P3（`P3Refine`、`P3Compose`）。新文件只有三个：

- `theories/PCCore.v`：PC01–PC08，与协议无关；
- `theories/PCChain.v`：nginx 链模型的事件标签，即 Profile 一侧；
- `implementations/nginx/bridge/PCNginx.v`：PC09，nginx 实现连接状态机的符合性。

三个文件都不含公理，由 `scripts/check-assumptions.sh` 的「PC profile conformance」一段逐条 `Print Assumptions`。

PC-II-A（PC11–PC20）再加两个文件，同样不含公理，由「PC-II-A components」一段检查（37 条）：

- `theories/PCComp.v`：PC11–PC18，端口、两个组件、分解与替换；
- `implementations/nginx/bridge/PCNginxComp.v`：PC19、PC20，nginx 组件的独立符合性与任意后端。

PC-II-B（PC21–PC30）再加两个文件，并在 `PCComp.v` 末尾加双侧带域的替换规则。这些同样不含公理，由「PC-II-B HAProxy component」一段检查（30 条）：

- `theories/PCHap.v`：PC21–PC28、PC30，HAProxy 请求方向的连接模型及其对后端 Profile 的符合性；
- `implementations/nginx/bridge/PCNginxHap.v`：PC29、PC30，nginx 与 HAProxy 两个连接模型的组合。

## 审计：已有工作与 Profile 符合性

已有结论的问题不在于缺精化理论，而在于形状不对。现有的 nginx 实现精化是状态可达性模拟：`ImplConn.csim` 说每个具体步要么对模型不可见，要么是一个 `ChainTrace.JStep`；`ImplConn.creach_jreach` 说可达具体状态的抽象在模型中可达。这里有三个问题：

1. `JStep` 和 `CStep` 都不带事件，所以结论只对状态不变式成立。`INVEvent.state_sim_not_trace` 说明，状态模拟推不出关于事件顺序的性质。
2. `csim` 允许停顿而不比较事件。`P3Compose.fwdsim_product` 说明，这种模拟在乘积下不能组合。
3. 没有一个对象叫 P_nginx。`ProfileRefine` 把 nginx 归为「实现偏差」，它不精化任何 RFC Profile；RI 给出了响应方向的偏离见证。因此 P_nginx 只能是 nginx 自己的读者 `ngx_close_mr`。

| 分支 | 在证明链上的位置 | 与 I ⊑ P 的关系 | PC 中的用法 |
| --- | --- | --- | --- |
| IR、IC | 调用方组合、连接状态机、模型 | `CStep` 到模型的状态模拟；可信基清单 T1–T12 | PC09 给 `csim` 加上事件；PC10 从 IR08、IC10 出发 |
| CC、CPJ、CH | 调用方组合 | 把调用方组合从人工核对变成有证据等级的定理 | PC08 的调用方规则在这里实例化 |
| RC | 响应方向的前提 | 合同只需在可达输入域上成立 | PC01 的定义带输入域（`ConformsOn`） |
| RI | 响应读者 | nginx 的交换读者不满足 RFC 响应合同 | P_nginx 不取 RFC Profile |
| SR、SR2 | 响应方向的合同 | `XSafe` 只用到边界与内容，两者各自不可删 | PC02：已有一个性质的最小观察，并证明它不能再隐藏 |
| CL、UL、CL2、MC | VST 合同 | 合同链接与非空性；主路径 18 条被调合同的闭合状态 | PC08 的前提；PC10 的剩余假设 |
| SAT | VST 前置条件 | 主定理前提与 VST 前置条件联合可满足 | PC08 前提的非空性 |
| EX | 一次调用的 Clight 执行 | 请求行解析器：安全，且返回码等于模型 | PC08 两个前提（部分正确、安全）的实例 |
| ProfileRefine、TraceRefine | Profile 之间 | Profile 之间的语义精化与轨迹精化；`close_matters` | PC01 与它们对齐；关闭标志作为事件保留 |

## PC01–PC08：通用理论（`PCCore`）

系统沿用 `INVCore` 的写法：一个初始谓词加一个带事件的步关系。观察映射是 `E -> option O`，`None` 是内部步。

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| PC01 | `FinTrace`、`Conforms`、`ConformsOn`、`conforms_on_all` | 有限观察迹；符合性 = 实现的每条有限观察迹都是 Profile 的有限观察迹；带域的版本按历史与终态限制具体运行 |
| PC02 | `conforms_hide`、`Keeps`、`keeps_visible` | 隐藏全部事件时，任何实现都符合任何有初态的 Profile；所以符合性必须同时说明保留哪些事件。被保留的事件一旦出现，观察迹就非空 |
| PC03 | `conforms_sim`、`conforms_on_sim` | 证明规则：`INVEvent.ObsFwdSim` 推出符合性；带域的版本要求域在步关系上向回封闭。具体系统可以有内部步，也可以在内部步上发散 |
| PC04 | `conforms_refl`、`conforms_trans`、`conforms_trans_vis` | 预序；当中间系统的事件全部可见时，可以跨两个观察映射传递 |
| PC05 | `Par`、`par_sim_l`、`par_sim_r`、`conforms_par_l` | 同步并行组合：Profile 一侧事件全部可见、同步条件写在 Profile 事件上时，左右两侧的组件都可以换成符合它的实现。规则针对比较事件的模拟，因此避开了 `P3Compose.fwdsim_product` 的反例 |
| PC06 | `conforms_safe`、`conforms_on_safe`、`conforms_covers`、`conforms_safe_pf`、`fintrace_prefix` | Profile 有限观察迹上的任何性质都对实现成立；符合性恰好是 PF 的覆盖 `Covers`，因此 `PFTransfer.safe_transfer` 直接适用；观察迹前缀封闭，所以能迁移的就是安全性质 |
| PC07 | `conforms_stop`、`conforms_not_live`、`conforms_diverge` | 终止、阻塞与发散不被观察：立即停下的系统符合任何 Profile，所以要求进展的性质不迁移；给符合的系统加一个静默自环，它仍然符合。连接关闭是普通事件，实例必须保留它（`TraceRefine.close_matters`） |
| PC08 | `contract_sim`、`contract_conforms`、`contract_crash` | 函数合同的规则：调用方步关系对被调方结果单调时，部分正确合同（每个返回值都是模型值）推出调用方符合「用模型的调用方」。被调方崩溃时没有返回值，规则就不成立（反例 `contract_crash`），所以还需要被调方的安全性。请求行解析器的两个前提由 EX 给出：`ExRefine.parser_rc` 与 `ExParseLine.ex_safe` |

## PC09：nginx 实例

**Profile 一侧（`PCChain`）。** 联合系统是三部分：客户端、hop 1 上的 P_nginx（`ngx_close_mr`），以及 hop 2 上的 P_backend（后端读者 `mr2`）。观察 `obs` 包含：

- 客户端的写和中止；
- 两跳上的送达；
- nginx 的读：提交了什么、是否关闭；
- nginx 的关闭；
- 后端的读：已提交列表、是否关闭；
- 后端的关闭。

模型一侧不隐藏任何事件。

| 定理 | 内容 |
| --- | --- |
| `PCChain.JStepL`、`jstepl_jstep`、`jstep_jstepl`、`jstepl_iff` | 带标签的联合步，与 `JStep` 的迁移完全相同 |
| `PCChain.jhreach_jreach` | 带标签的历史终止在 `JReach` 状态，所以 `ChainTrace`、`ChainSecure` 的定理都适用 |
| `PCChain.FrozenAfterClose`、`model_frozen` | 一条关于事件顺序的性质：nginx 关闭客户端连接之后，不再有 nginx 的读事件。Profile 的每条有限观察迹都满足它 |

**实现一侧（`PCNginx`）。**

| 定理 | 内容 |
| --- | --- |
| `PCNginx.CStepL`、`cstepl_iff` | 带观察的 `CStep`，与 `CStep` 的迁移完全相同。唯一不观察的是 `CNet`，即内核接收队列，模型里没有对应物 |
| `PCNginx.cstepl_none` | 不观察的步只改内核接收量，不改 nginx、客户端写出与后端 |
| `PCNginx.csiml` | 带事件的 `csim`：每个被观察的具体步恰好是一个观察相同的 `JStepL`，`CNet` 不改变抽象 |
| `PCNginx.nginx_obs_sim` | 在保持已提交请求 `Fwdable` 的具体步上，`ObsFwdSim` 成立 |
| `PCNginx.nginx_conforms` | `ConformsOn`：每条已提交请求都 `Fwdable` 的运行，其观察迹是 P_nginx ∥ P_backend（连同客户端）的观察迹 |
| `PCNginx.nginx_keeps` | 除 `CNet` 外每一步都被观察（`Keeps`），所以符合性不是靠隐藏得到的 |
| `PCNginx.nginx_frozen` | 事件顺序性质的迁移：nginx 的运行里，关闭客户端连接之后不再有 nginx 的读。`ImplConn.cstar_closed_frozen` 是它在状态层面的对应 |

## PC10：剩余假设与实际范围

`nginx_conforms` 的对象是 `CStep`，即按 nginx 行为手写、决策步取 C 模型的连接状态机，不是 Clight 程序本身。从 C 到 Profile 的每一段如下：

| 段 | 证据 | 是否在 `nginx_conforms` 的证明项里 | 剩余假设 |
| --- | --- | --- | --- |
| `CStep` ⊑ P_nginx ∥ P_backend | Rocq（本阶段） | 是 | `Fwdable`：部署前提 `HostCfg`、`TargetFieldsOk`、origin-form（IR08 T8，`docs/input-domains.md`） |
| `c_req` = 模型读者 | Rocq（`ImplDecide.c_req_enc`，六条桥接定理） | 是（`CAccept`、`CReject` 用 `c_req`） | 调用顺序 T3 人工核对；头部处理函数分派 T5 人工 |
| `Spec*` 纯模型 = C 函数 | VST `semax_body`，部分正确 | 否：经同一份模型源文件相连，`Link.nginx_c_no_smuggle` 只是合取 | 主路径 18 条被调合同中未闭合的部分（MC）；VST 可靠性只对请求行解析器的一次调用实例化（EX） |
| C 调用方、事件循环 ⊑ `CStep` | 无 | 否 | `CStep` 本身就是这条假设：事件循环、`read_request_header`、缓冲区搬移、超时与关闭策略（T3、T7、T10） |
| 函数合同 ⊑ 调用方一步 | `PCCore.contract_conforms`（通用规则） | 否 | 只有请求行解析器同时具备两个前提（`parser_rc`、`ex_safe`）；其余六个单元没有执行级结论 |
| 响应方向 | RI、SR、SR2 | 否 | 本阶段只做请求方向；nginx 的 `ngx_exchange` 不满足 RFC 响应合同，响应方向的 P_nginx 应取 `ngx_exchange` 本身 |
| 组合的分解 | `PCComp.chain_par_traces`、`PCComp.subst_both_on`（PC-II-A） | 否（另有组件版 `PCNginxComp.nginx_any_backend`） | 已在 PC15–PC20 完成：`JStepL` 与两个组件的 `Par` 观察迹相同，后端可换成任何模拟后端 Profile 的实现 |

终止性不在其中：目标性质是安全性质，有限轨迹包含允许发散（PC07）。

## PC-F01：跨实现证据矩阵

四类证据分开列，不能互相替代：

- 模型精化：协议层模型与 Profile 或 RFC 读法一致；
- 代码证明：C（或 Rust）到协议层模型的机器检查证明；
- 轨迹符合性：PC 意义下的有限观察迹包含；
- 人工假设：没有机器证明、靠抄写、差分测试或审查成立的部分。

| 实现 | 角色 | 模型精化 | 代码证明 | 轨迹符合性（PC） | 人工假设 |
| --- | --- | --- | --- | --- | --- |
| nginx 1.31.x | 前端、中介 | `NgxReq.ngx_req_agree` 等；`ImplDecide.c_req` 与模型读者一致（六条桥接定理） | VST：19 个单元（`docs/impl-closure-map.tsv` M01–M19），部分正确；请求行解析器另有 Clight 执行级结论（EX：`ExRefine.parser_rc`、`ExParseLine.ex_safe`） | 整机：`PCNginx.nginx_conforms`。组件：`PCNginxComp.nginx_comp_conforms`（PC19），对象都是手写连接状态机 `CStep` | `CStep` 本身（事件循环、`read_request_header`、缓冲区搬移、超时与关闭）；调用顺序 T3、分派 T5；MC 未闭合的被调合同；手写副本靠差分测试 |
| HAProxy 3.5.0 | 后端、中介 | `HapReq.hap_req_agree`、`HapFull.hap_req_agree_full` | VST：chunk-size 行、`hex2i`、chunk 扩展、Content-Length（`body_clen`）；`h1_headers_to_hdr_list` 的运行（`h1/H1Main.body_ok`，`FNone` 路径不跟踪）；部分正确 | 组件：`PCHap.hap_backend_conforms`（PC28），对象是手写连接模型 `HBStep`，域为 `DomH`；与 nginx 组合：`PCNginxHap.nginx_hap_conforms`（PC29） | `HBStep` 本身（缓冲、内核队列、keep-alive 与关闭的结构）；放弃条件 `hfull` 是参数；抽取与去 goto（差分测试）；`prelude.h` 的宏替换；`h1_parse_chunk_size` 外层循环未证 |
| curl 8.24.0 | 客户端（响应读者） | `CurlChunkAgree.curl_chunked_agree`、`CurlRespAgree.curl_sl_agree` | VST：`implementations/curl/proofs`（`verify_header`、chunk、Content-Length、`strnum`、`strparse`） | 无：响应方向不在 PC 范围内 | 逐字复制的 C；`memchr` 按 C 标准语义给规范 |
| Node.js 26.15.0（llhttp 9.5.0） | 后端 | `LlhttpHeaders.ll_headers_refines`；`NodeReq`；配对 `NgxNode` | 无（llhttp 由 TypeScript 生成 C，未验证） | 无：没有 `mreader` 实例，不能作为后端组件 | 整个模型从源码手抄 |
| Pingora 0.9.1（httparse 1.10.1） | 前端、反向代理 | `PingoraReq.pg_req_agree`、`PingoraChunked.pg_chunked_agree`、`PingoraRespAgree.pg_resp_agree` | 无（Rust） | 无 | 整个模型从源码手抄 |

结论：nginx 与 HAProxy 有组件级轨迹符合性，对象都是手写连接模型，不是 C 程序；两者的决策步分别取代码层模型 `ImplDecide.c_req` 与 `HapReq.hap_req`，后者各有部分 VST 证明。Node.js 与 Pingora 只有模型精化，没有读者实例，也没有连接模型。curl 在响应方向，不在 PC 范围内。

## PC-F02：`nginx_conforms` 的适用条件

`PCNginx.nginx_conforms` 与组件版 `PCNginxComp.nginx_comp_conforms` 的全部前提如下。

| 条件 | Rocq | 含义 | 性质 |
| --- | --- | --- | --- |
| 域 | `AllFwdable`（组件版 `AllFwdableN`） | 每个已提交请求都 `Fwdable`：通过 `ngx_fwd_ok`（`ok_of hostv q = true`：请求行与字段值可由严格发送方写出，不是 CONNECT，配置的 Host 值合法），请求体长度小于 10^64（`ngx_sprintf "%O"` 的界），目标是 origin-form | 对客户端输入的限制，按运行的终态读。它限制运行而不隐藏事件。IR08 T8，`docs/input-domains.md` |
| `Hh` | `hostv <> []` | nginx 写到 hop 2 的 Host 值非空 | 配置 |
| `Hp` | `forall b, concat (part b) = b` | 请求体分段写出时不丢不增字节 | 配置与写出模型 |
| 实例常量 | `D.lim`、`buffering = true` | 读者的长度上限取 `D.lim`（`CC.MAXOFF / 16`，C 模型的缓冲区上界）；`proxy_request_buffering on` | 固定 |
| 任意 | `early`、`mr2` | 提前关闭策略、后端读者都是参数 | 不是前提 |

观察投影 `PCChain.obs` 保留：

- 客户端的每次写与中止（连同写出的请求和中止位置）；
- 两跳上的每次送达（送达到的位置）；
- nginx 的每次读：
  - `OFwd q c`：提交了 `q`，在 hop 2 写出 `fwd_of q`，之后是否关闭；
  - `OStop q`：提交了 `q`，策略拒绝，关闭；
  - `OMid1 c`：没有提交，之后是否关闭；
- nginx 的关闭；
- 后端的每次读（全部已提交请求与是否关闭）；
- 后端的关闭。

唯一隐藏的是内核接收队列 `CNet`（`PCNginx.nginx_keeps`），模型里没有对应物。hop 2 写出的字节由 `q` 唯一确定（`PCComp.fwd_joint`）。

不观察的有：nginx 的解析位置与缓冲区、`n_out` 的字节（`CInv` 说它就是 hop 2 的线上字节）、时间。因此依赖时间或进展的性质不迁移（PC07）。

## PC11–PC18：组件与替换（`PCComp`）

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| PC11 | `PAlone1`、`PAlone2`、`PSync`、`port_sync`、`port_c_alone`、`port_c_sync` | 组件接口：`out` 是事件发给对方的消息，`inp` 是从对方收的消息，两者都没有的是本地事件。`PCCore.Par` 取这组条件，就是「发送与同一消息的接收同步，其余各走各的」。实现经观察映射落到 Profile 事件时，继承 Profile 的端口 |
| PC12 | `NStep`、`nout` | nginx 组件：状态是 hop 1；事件分三类。客户端的写、中止、送达是输入；提交并转发 `NFwd q c` 是端口输出 `fwd_of q`；其余（提交后拒绝、不提交、关闭）是本地事件。不出现后端读者 |
| PC13 | `BStep mr2`、`bin` | 后端组件（连同 hop 2 信道），对任意读者 `mr2`：`BRecv w` 从端口收 `w`，送达、读、关闭是本地事件 |
| PC14 | `lab_alone_n`、`lab_alone_b`、`lab_sync` | 唯一的联合事件是转发：nginx 的 `NFwd q c` 与后端的 `BRecv (fwd_of q)`。客户端是 nginx 组件的环境，不是第三个组件。信道是单向的（nginx 到后端），`JStepL` 里没有响应 |
| PC15 | `jstepl_par`、`par_lab_some` | `JStepL` 的一步恰好是组合 `ParChain` 的一步，观察相同；组合的每一步都被观察 |
| PC16 | `fwd_joint`、`close1_local`、`stop_local`、`close2_local`、`jstepl_nstep`、`jstepl_bstep` | 分解后转发是同步对，写出的字节恰为 `fwd_of q`；nginx 的关闭与拒绝只动 nginx，后端的关闭只动后端。联合步里属于 nginx 的事件，不论后端是什么，都是 nginx 组件的一步 |
| PC17 | `par_chain_conforms`、`chain_par_conforms`、`chain_par_traces` | 双向：`ParChain` 与 `JStepL` 的有限观察迹集合相等 |
| PC18 | `par_back_l`、`subst_l_on`、`subst_l`、`subst_r`、`conforms_on_then`、`subst_both_on` | 替换。左侧：组件实现在自己状态的一个向回封闭的域上模拟组件 Profile，则它与任何伙伴组合后，在终态落在域内的运行上符合「Profile 与同一伙伴的组合」。伙伴的步不碰左侧状态，所以域在组合里仍向回封闭（`par_back_l`），这就是 `ConformsOn` 前提的保持。右侧：模拟后端 Profile 的伙伴可以替换它。两侧同时替换由 `conforms_on_then` 接起来 |

左侧替换要求 Profile 一侧全部可见（`@Some`），与 `PCCore.par_sim_l` 相同；停顿式模拟在乘积下不能组合（`P3Compose.fwdsim_product`）。

## PC19、PC20：nginx 组件与任意后端（`PCNginxComp`）

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| PC19 | `CNStep`、`cn_embed` | `CStep` 中属于 nginx 的部分：客户端写与中止、内核队列（不观察）、`recv`、接受（提交并转发）、拒绝、关闭。状态是 `kst * nst`，不含后端读者。它的每一步放在任何后端状态、任何读者旁边，都是一步 `CStepL`，所以 `PCNginx.csiml` 直接复用 |
| PC19 | `nginx_comp_obs_sim`、`nginx_comp_conforms`、`nginx_comp_keeps` | I_nginx ⊑ P_nginx：在已提交请求都 `Fwdable` 的运行上，nginx 组件符合 nginx 组件 Profile `NStep`。对任意 `early`、`hostv`（非空）与 `part` 成立，不依赖后端；只隐藏内核队列 |
| PC19 | `cstepl_comp_sim`、`cstepl_in_comp`、`nginx_conforms_via_comp` | 整机 `CStep` 就是 nginx 组件与后端 Profile 的组合的一次运行：`CStep` 的后端读 `n_out`，Profile 的后端读 hop 2 的线上字节，`CInv` 说两者相同。所以 PC09 的整机结论可以经组件重新得到 |
| PC20 | `nginx_any_backend` | 对任何模拟后端 Profile `BStep mr2` 的后端实现，nginx 组件与它的组合符合联合 Profile `JStepL`，域相同 |
| PC20 | `nginx_any_backend_frozen` | 安全性质迁移：`FrozenAfterClose` 对每个这样的组合成立 |
| PC20 | `nginx_profile_backend`、`nginx_hap_backend` | 后端取 Profile 本身，以及取 HAProxy 的读者 `hap_full_mr` |

于是新增一个后端只需要一条证明：它的实现模拟 `BStep mr2`。nginx 一侧的证明不必修改。

PC17 是双向的，所以「组件组合」与「联合 Profile」可以互换使用：在联合 Profile 上证明的轨迹性质，组件组合同样满足，反之亦然。

**拆分之后仍然存在、不能单独消除的依赖：**

| 依赖 | 原因 |
| --- | --- |
| `AllFwdableN` | 它读 nginx 已提交的请求，而请求由客户端决定。所以它是对客户端输入的假设，属于 nginx 组件的环境，与后端无关；在组件版里它只读 nginx 自己的状态 |
| `Hh`、`Hp` | nginx 的配置 |
| hop 2 是可靠有序的字节流 | 后端 Profile 包含信道。传输会丢字节或乱序的后端不模拟它 |
| 后端读者 `mr2` 的性质 | `FrozenAfterClose` 不需要；`ChainTrace` 的其他定理需要 `faithful_tr`、`accept_stable`，HAProxy 已证（`HapTrace`） |
| 响应方向 | `JStepL` 只有请求方向，信道单向 |

## PC21：HAProxy 已有工作的覆盖范围

| 已有 | 覆盖 | 没有覆盖 |
| --- | --- | --- |
| `HapReq.hap_req` | 一段字节上的请求读取：请求行、头部循环、头部之后的检查、Content-Length 或 chunked 的请求体、是否关闭 | 连接：套接字、缓冲区、keep-alive 循环、关闭时机 |
| `HapFull.hap_full_mr`、`hap_full_exact` | 把 `hap_req` 包成整条请求的读者；读出的请求与写出方的 `qw_full` 满足 `R_hap` | 同上 |
| `HapTrace.hap_full_tr_sp`、`hap_full_stable`、`hap_trace_safe` | 在 nginx 写出的字节上 `faithful_tr`、`accept_stable`；hop 2 的可达状态满足 `CompTrace.Inv` | 是 Profile 层的读者，HAProxy 的连接不在其中 |
| `implementations/haproxy`（VST） | chunk-size 行、`hex2i`、chunk 扩展、Content-Length、`h1_headers_to_hdr_list` 的运行，部分正确 | `h1_parse_chunk_size` 外层循环；mux、套接字与缓冲区函数 |
| `HapChain.hap_mid_trace` | HAProxy 作为中介的联合模型 | 中介方向，不是本阶段的后端方向 |

所以本阶段缺的是连接层：一个不是 `BStep hap_full_mr` 的 HAProxy 连接模型，和它对 `BStep hap_full_mr` 的模拟。

## PC22–PC28：HAProxy 后端组件（`PCHap`）

**状态 `hst`（PC22）**，即 mux_h1 前端连接的请求一侧：

- `h_ws`：对端写进 TCP 流的内容，按写分开记录（流历史的影子变量，字节是 `hwire`）；
- `h_net`：内核为套接字收下的字节数；
- `h_rcvd`：`raw_sock_to_buf` 已拷进输入缓冲区的字节数；
- `h_buf`：输入缓冲区本身，解析出的请求用 `b_del` 删掉；
- `h_reqs`：已交给 stream 的请求；
- `h_closed`：连接已对读关闭；
- `h_gave`：缓冲区满而请求仍不完整时，HAProxy 放弃了。

**迁移 `HBStep`（PC23）。**

| 步 | 实现行为 | 观察（PC24） |
| --- | --- | --- |
| `HRecv w` | 对端写入 | `BRecv w`（端口） |
| `HKernel d` | 内核收下字节 | 隐藏 |
| `HRcv d` | `rcv_buf` 把已收下的字节拷进缓冲区（仅在连接未关闭时） | `BDlv d` |
| `HAcc` | `hap_req` 接受：请求交给 stream，从缓冲区删去已消费的部分，按请求决定保持或关闭 | `BRead (已提交 ++ [q]) c` |
| `HRej` | `hap_req` 拒绝：回 400 并关闭 | `BRead 已提交 true` |
| `HGive` | `hap_req` 还要更多字节，而缓冲区已满（`hfull`，参数）：关闭 | `BRead 已提交 true` |
| `HClose` | 任何关闭（超时、shutdown） | `BClose` |

`HBStep` 不复制 `BStep hap_full_mr`，两者的不同之处有：

- 字节流；
- 内核队列；
- 带删除的缓冲区，而不是位置；
- 关闭后不再拷贝；
- 缓冲区满时放弃；
- 定义里没有符合性前提。

二者共有的只是解析决策 `hap_req`，也就是已有模型和 VST 片段所针对的那部分。HAProxy 流式转发请求体，`HAcc` 则在消息结束时提交，这正是 Profile 观察请求的时刻。

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| PC24 | `hap_keeps`、`hap_hidden` | 只隐藏内核队列；隐藏的步不改流、缓冲区、已提交请求与关闭状态 |
| PC25 | `RelH`、`hap_init`、`wire_rel` | 抽象到 hop 2：流就是 Profile 的线上字节，`h_rcvd` 是送达数，缓冲区就是 `avail`；初态对应 |
| PC26 | `rel_recv_step`、`rel_kernel`、`rel_rcv` | 写入、内核收下、拷进缓冲区都保持抽象关系。分段送达靠 `firstn_add`：新缓冲区等于旧缓冲区接上新到的字节 |
| PC27 | `rel_acc`、`rel_rej`、`rel_close` | 解析结果、消费位置（`b_del` 删去「缓冲区长度减剩余长度」个字节，对应 Profile 的位置前移）、提交与关闭都对应 |
| PC27 | `hap_giveup_unmatched` | 放弃没有对应：Profile 读到 `MMore` 就等待，不关闭。所以放弃要由域排除，而不是隐藏 |
| PC28 | `DomH`、`domh_back`、`hap_backend_obs_sim`、`hap_backend_conforms` | 在 `DomH` 的运行上（收到的每个写都 `qw_ok`，且从未放弃），HAProxy 连接模型符合 `BStep hap_full_mr`。`DomH` 在步上向回封闭 |

**双侧带域的替换（`PCComp.subst_both_on2`）。** `subst_both_on` 只允许左侧带域。HAProxy 也需要域，所以新规则让两侧各带一个向回封闭的域。组合在两个域都成立的运行上符合（`par_sim_both`）；两个域在组合里都仍然向回封闭（`par_back_both`），哪一个都没有被丢掉。

## PC29、PC30：nginx 与 HAProxy 的组合（`PCNginxHap`）

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| PC29 | `nh_writes` | 组合的每次运行里，HAProxy 收到的写按顺序就是 nginx 对它已提交请求的转发 |
| PC29 | `nh_domh` | 所以 `DomH` 的前一半（收到的写都 `qw_ok`）由 nginx 的域 `AllFwdableN` 和 `Hp` 推出（`ChainTrace.fwd_of_ok`）：它被消去，不是被假设 |
| PC29 | `nginx_hap_conforms_dom`、`nginx_hap_conforms` | 在「nginx 已提交请求都 `Fwdable`，且 HAProxy 从未放弃」的运行上，nginx 连接模型与 HAProxy 连接模型的组合符合以 `hap_full_mr` 为后端的联合 Profile |
| PC30 | `nginx_hap_frozen` | `FrozenAfterClose` 迁移到这个组合 |
| PC30 | `hap_backend_inv` | `HapTrace.hap_trace_safe` 迁移到 HAProxy 连接模型：在 `DomH` 的运行上，HAProxy 交给 stream 的请求是它收到的写的 `R_hap` 前缀 |
| PC30 | `hap_witness` | 非空性见证（`PCCore.conforms_stop` 说明立即停下的系统也符合）：一次在 `DomH` 内的可达运行。它收到 `w_post` 与 `w_close` 两个写，先只拷进第一个请求并提交（保持连接），再拷进第二个并提交（关闭）。观察迹逐项给出 |

`DomH` 的后一半（`h_gave = false`，请求头部放得进缓冲区）留在结论里，因为 nginx 一侧没有任何东西限制请求头部的大小。这是一条实际的部署前提：`tune.bufsize` 要放得下 nginx 转发的最大请求头部。

## 没有做的

- Node.js 与 Pingora 的连接模型：它们连读者实例都没有。
- 用 PC08 把 EX 的请求行结论接进一个调用方步关系。这需要先在 9.1.1 的 e2e 层给出参数化的调用方。
- 响应方向的符合性：端口需要改成双向。
- C 调用方与事件循环到 `CStep`：组件版的对象仍是手写连接状态机，不是 C 程序的完整符合性。
