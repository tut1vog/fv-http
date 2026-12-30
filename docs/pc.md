# PC：Profile 符合性（PC01–PC140）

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

PC-F04 与 PC-III-A（PC31–PC40）再加四个文件、一份清单和一个检查脚本。文件同样不含公理，由「PC-III-A implementation evidence」一段检查（40 条）：

- `implementations/nginx/bridge/PCNginxHapRun.v`：PC-F04，nginx 与 HAProxy 组合的可达见证；
- `theories/PCEvid.v`：PC31–PC38，与实现无关的证据框架；
- `theories/PCEvidHap.v`、`implementations/nginx/bridge/PCEvidNginx.v`：PC39，HAProxy、nginx 及两者组合的实例；
- `docs/pc-evidence.tsv` 与 `scripts/check-pc-evidence.py`：PC40，证据清单及其依赖审计，`check-assumptions.sh` 在同一段末尾调用。

PC-F05、PC-F06 与 PC-III-B1（PC41–PC50）再加一个文件和一个测试脚本。文件不含公理，由「PC-III-B1 nginx request decision」一段检查（5 条）：

- `implementations/nginx/bridge/PCNgxDecide.v`：PC43、PC48、PC49，nginx 的实现侧请求判定关系及其接入；
- `scripts/test_check_pc_evidence.py`：PC-F06，证据审计的回归测试，与检查脚本一起在 `check-assumptions.sh` 中运行。

PC-F07–PC-F09 与 PC-III-B2（PC51–PC60）再加一个文件。它不含公理，由「PC-III-B2 nginx decision coverage」一段检查（13 条）：

- `implementations/nginx/bridge/PCNgxCover.v`：调用方判定 `CallerDec`、扩展的判定关系 `IDecX`、覆盖定理，以及 HTTP/1.1 接受的见证。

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

`DomH` 的后一半（`h_gave = false`）留在结论里，因为 nginx 一侧没有任何东西限制请求头部的大小。它是按运行终态读的运行条件，不是配置定理；它与 `tune.bufsize` 的关系见 PC-F03。

## PC-F03：前提的分类

`PCNginxHap.nginx_hap_conforms` 及其组件结论的前提分四类，彼此不能替代。只有在一条机器检查的蕴含定理把某个前提推出来之后，才把它算作已证的保证；在那之前，部署上的解读只是人工假设。

| 前提 | Rocq | 类别 | 现状 |
| --- | --- | --- | --- |
| 已提交请求可转发 | `AllFwdableN (fst x)` | 输入域：客户端选择的请求，按运行终态读 | 假设；IR08 T8，`docs/input-domains.md` |
| HAProxy 没有放弃 | `h_gave (snd x) = false` | 运行条件：限制运行，不隐藏事件，按运行终态读 | 假设；没有任何配置定理推出它 |
| 放弃条件 | `hfull`（`PCHap` 的段落参数） | 抽象参数 | 与 HAProxy 的配置项没有证明联系；`hfull` 取任何函数结论都成立 |
| 「`tune.bufsize` 放得下 nginx 转发的最大请求头部，所以 `h_gave` 恒为 `false`」 | 无 | 人工假设（部署解读） | 没有证明。要升级为配置保证，需要两条目前都不存在的定理：`hfull` 由配置（`tune.bufsize`、`tune.maxrewrite`）定义；nginx 转发的请求头部有上界（例如由 `large_client_header_buffers` 推出）且这个上界不触发 `hfull`，再由二者推出可达运行上 `h_gave = false` |
| Host 值非空 | `Hh : hostv <> []` | 配置（nginx） | 假设 |
| 请求体分段不丢不增 | `Hp : forall b, concat (part b) = b` | 配置与写出模型（nginx） | 假设 |
| 读者上限、请求体缓冲 | `D.lim`、`buffering = true` | 实例常量（固定配置） | 固定 |
| HAProxy 收到的写都合法 | `Forall qw_ok (h_ws x)` | 已消去 | `PCNginxHap.nh_domh` 由 nginx 一侧推出 |
| 提前关闭策略、后端读者 | `early`、`mr2` | 参数 | 不是前提 |

在 PC-III 的框架里，运行条件和输入域都放进实现的环境 `Env`，并要求 `Env` 推出连接模型上的对应条件（PC39 的 `Env1 i -> AllFwdableN (pi1 i)`、`Env2 i -> h_gave (pi2 i) = false`）。它们仍是假设，在 `docs/pc-evidence.tsv` 里登记为 `assumption`（N10、N11、H10）。

## PC-F04：组合的可达见证（`PCNginxHapRun`）

`PCCore.conforms_stop` 说明立即停下的系统也符合，所以 PC29 需要一次真正走通的组合运行。`PCNginxHapRun` 用一个可执行的命令解释器 `pexec`（`pexec_sound`、`prun_sound`：每条命令都是 `ParNH` 的一步）跑一次具体运行，再用 `vm_compute` 检查终态（`check_ex_true`）：

1. 客户端写 `w_post` 与 `w_close`（`ChainRun`、`RelayClose` 的两个写），内核收下、nginx 拷进缓冲区；
2. nginx 两次提交并转发（`NFwd`），与 HAProxy 的 `BRecv` 同步；
3. HAProxy 的内核收下 96 字节，拷进缓冲区，两次 `hap_req` 接受并提交。

| 定理 | 内容 |
| --- | --- |
| `nginx_hap_witness` | 对任意 `hfull`，存在 `ParNH` 的可达历史，终态在两侧的域内（`AllFwdableN`，`h_gave = false`），nginx 提交了两个请求，HAProxy 收到两个写并提交了两个请求 |
| `nginx_hap_witness_frozen` | 这次运行满足 `FrozenAfterClose`（由 `PCNginxHap.nginx_hap_frozen` 得到） |

`w_close` 要求关闭，但这次运行里 HAProxy 没有走关闭步（`h_closed = false`），所以见证不对关闭作任何断言。

## PC31–PC38：实现证据框架（`PCEvid`）

目标规则是：InitCorrespondence ∧ InternalStepPreservation ∧ ObservableStepSimulation ∧ EnvironmentAssumptions ⇒ Implementation ⊑ ConnectionModel；再与 PC-II 的 ConnectionModel ⊑ Profile 组合，得到 Implementation ⊑ Profile。实现 `I` 是任意带事件的系统 `(InitI, StepI)`。版本、配置和环境不在框架里隐含：它们只能作为 `InitI`、`StepI` 的参数或 `Env` 出现。

| 编号 | 定理或定义 | 内容 |
| --- | --- | --- |
| PC31 | `Evidence` | 一份证据由以下几部分组成：投影 `pi : SI -> SM`、事件标签 `lab : EI -> option EM`（`None` 是实现的内部步）、不变式 `Inv`、环境 `Env`，以及下面四条局部义务。最终的符合性不是义务，而是定理 |
| PC32 | `evidence_pi_ext` | 只有 `pi` 在 `Inv` 上的取值起作用。各实例另证投影读哪些字段（PC39）。这里给的是充分的投影，不声称它最小 |
| PC33 | `InitCorr` | 实现的初态投到模型初态，且满足 `Inv` |
| PC34 | `InternalPres` | 标签为 `None` 的步（落在 `Env` 内）不改投影、保持 `Inv` |
| PC35 | `ObsStepSim` | 标签为 `Some v` 的步（落在 `Env` 内）投到模型的一步 `v`、保持 `Inv` |
| PC36 | `evidence_sub`、`evidence_contract` | 实现步通过关系 `g` 调用被调函数。用被调方的模型函数 `f`（`graph f`）证出的证据，对每个 `g ⊆ graph f` 都成立。这就是 PC08 的部分正确读法（`PCCore.contract_sim`）。能崩溃的被调方要有自己的崩溃步，这时包含关系不成立（`PCCore.contract_crash`） |
| PC37 | `EnvBack`、`evidence_weaken`、`envback_and`、`conforms_on_mono`、`conforms_on_discharge`、`evidence_par` | 环境沿步向回封闭；可以加强；可以取合取。若某个保证 `G` 在所有可达状态上推出假设 `A`，就可以从域中消去 `A`（`nh_domh` 的一般形式）。两份证据在 `Par` 下组合，环境取合取 |
| PC38 | `evidence_sim`、`evidence_reach`、`evidence_sufficient`、`evidence_to_profile`、`evidence_to_profile_all` | 四条义务推出 `INVEvent.ObsFwdSim`，因而 I ⊑ M（在 `Env` 上）。模型运行恰好停在 `pi i`，所以若模型在某个域 `DM` 上符合 Profile，且 `Env` 推出 `DM ∘ pi`，就得到 I ⊑ P（在 `Env` 上，观察为 `obind lab oM`） |
| — | `evidence_not_necessary` | 这些义务是充分的，不是必要的。反例：实现先走 `a` 再提供 `b` 和 `c`，模型在走 `a` 时就选定分支。实现符合模型，但对任何 `pi`、`Inv` 都没有 `Evidence`。所以不声称义务集最小 |

框架只讨论实现走的步。它不说终止，不说进展（`PCCore.conforms_not_live`），也不说整个程序的内存安全：一次崩溃只有作为 `StepI` 的一步时才会被看见。

## PC39：nginx 与 HAProxy 的实例

| 定理 | 内容 |
| --- | --- |
| `PCEvidNginx.ngx_impl_profile` | 对任意实现，若有对 `PCNginxComp.CNStep` 的 `Evidence`，且 `Env` 推出 `AllFwdableN (pi i)`，则它在 `Env` 上符合 nginx 组件 Profile `NStep D.lim` |
| `PCEvidHap.hap_impl_profile` | 对任意实现，若有对 `PCHap.HBStep hfull` 的 `Evidence`，且 `Env` 推出 `DomH (pi i)`，则它在 `Env` 上符合后端 Profile `BStep hap_full_mr` |
| `PCEvidNginx.nh_impl_profile` | 两个实现分别有对 `CNStep`、`HBStep hfull` 的证据，按标签同步并排运行。若 nginx 一侧的 `Env` 推出 `AllFwdableN`，HAProxy 一侧的 `Env` 推出 `h_gave = false`，则组合符合联合 Profile。它由 `evidence_par` 与 `PCNginxHap.nginx_hap_conforms` 得到，HAProxy 一侧不需要 `qw_ok` |
| `PCEvidNginx.CNStepG`、`cnstepg_graph`、`ngx_contract_profile` | 把 `CNStep` 中的 `ImplDecide.c_req early` 换成关系 `g`。取 `graph c_req` 时就是 `CNStep`；任何包含于这张图的 `g` 都符合 |
| `PCEvidHap.HBStepG`、`hbstepg_graph`、`hap_contract_profile` | 对 `HapReq.hap_req` 做同样的事 |
| `PCEvidNginx.a1_reads` | PC32：nginx 的抽象只读 `k_fwd`、`k_tail`、`k_fclosed`、`n_in` 的长度、`n_pos`、`n_reqs`、`n_closed`。`k_net`、`n_in` 的字节、`n_fq`、`n_out` 不在抽象里，但 `CNStep` 读它们，所以投影仍须给出 |
| `PCEvidHap.relh_gave`、`relh_net` | PC32：`RelH` 不读 `h_gave`；`h_net` 在两个界之间变动时 `RelH` 保持 |

这些实例的对象仍是任意的 `I`。对真实的 nginx 1.31.x 与 HAProxy 3.5.0，`Evidence` 的义务都没有证明。它们是剩余工作，见 PC40 的 N5–N7、H5–H7。手写连接模型的符合性（PC19、PC28）与真实源码的符合性不能互相替代。

## PC40：证据清单与依赖审计

`docs/pc-evidence.tsv` 每行登记一条证据或一条义务，类别分开：

- `machine`：Rocq 定理，状态只能是 `proved`；
- `review`：人工阅读，`assumed` 或 `open`；
- `difftest`：经验检查，`checked` 或 `open`，不能是 `proved`；
- `assumption`：显式前提，`assumed`；
- `open`：没有人完成的义务；
- `claim`：派生结论，状态由依赖计算。

`scripts/check-pc-evidence.py` 检查以下几点：

- 每个 `machine` 行引用的名字是对应模块源码里的 `Theorem` 或 `Lemma`，并且在 `check-assumptions.sh` 里有 `Print Assumptions`；
- 非 `machine` 行引用的路径存在；
- 依赖都存在，且无环；
- `machine` 行不依赖非 `machine` 行；
- `claim` 行的状态等于计算值：只有全部依赖为 `proved` 时才是 `proved`，否则是 `conditional`。

所以经验检查和人工阅读不会被算成证明。当前三条结论都是 `conditional`：

- N12：真实 nginx 符合前端 Profile；
- H11：真实 HAProxy 符合后端 Profile；
- P3：二者组合符合联合 Profile。

它们依赖的未完成项是 N5–N7、N13 与 H5–H7、H12（初态、内部步、可见步、环境向回封闭四条义务）。nginx 的被调方证据已在 PC42 拆开（N8、N8a–N8l），HAProxy 的 H8 仍是整体阅读。清单的列与审计规则在 PC-F06 中加强过，见下。

## PC-F05：补全清单中的前提

`PCEvidHap.hap_impl_profile` 要求 `Env i -> DomH (pi i)`，`DomH` 有两半，PC40 只登记了后一半。现在分开登记：

| 行 | 前提 | 独立的 HAProxy（H11） | 与 nginx 组合（P3） |
| --- | --- | --- | --- |
| H13 | 收到的写都 `qw_ok`（`DomH` 前一半） | 假设 | 由 P0（`PCNginxHap.nh_domh`、`nh_writes`）消去：HAProxy 收到的写就是 nginx 的转发，`qw_ok` 由 `AllFwdableN` 与 `Hp` 推出 |
| H10 | `h_gave = false`（`DomH` 后一半） | 运行条件，假设 | 运行条件，假设（PC-F03） |

`EnvBack` 也作为独立义务登记：N13（nginx）与 H12（HAProxy），与 N5–N7、H5–H7 并列，都是 `open`。清单增加 `scope` 列：`standalone` 是单个实现的结论，`composed` 是组合的结论。两者需要的前提不同，H13 只出现在独立结论的依赖里。

## PC-F06：审计的可靠性

清单的列现在是 `id impl scope edge obligation kind audit ref status deps trust tags`。

**两种依赖分开。**

- `deps` 是逻辑依赖：结论由哪些定理和前提推出。
- `trust` 是源码可信性依赖：凭什么说这些定理的对象就是真实程序，例如手写副本的差分测试 N9、H9。

N9、H9 现在进入了 N12、H11、P3 的依赖链。`trust` 只能指向 `difftest`、`review` 或 `assumption` 行。结论的状态按 `deps` 与 `trust` 一起计算，所以经验检查的 `checked` 不会让结论变成 `proved`。

**最终结论必须登记的类别。** 每行带 `tags`。关于真实实现（`impl` 带版本号）的结论，沿 `deps` 与 `trust` 向下必须遇到带以下每个标签的行，否则检查失败：

| 结论 | 必需标签 |
| --- | --- |
| 所有真实实现 | `init`、`internal`、`obs`、`envback`、`trust` |
| 另加 nginx | `domain`、`config`，以及判定的十二项子义务（见 PC-F07） |
| 另加 HAProxy | `callee`、`runcond`、`writes` |
| 组合 | 两者分别检查（PC-F07） |

规则写在检查脚本里，不写在清单里，所以删行不能同时删掉规则。

**回归测试。** `scripts/test_check_pc_evidence.py` 对清单做变异（PC-F07 之后是 116 次），要求每一次都失败：

- 对每条结论，删掉它唯一提供某个必需标签的依赖；
- 删掉任何被引用的行；
- 把差分测试、阅读、假设行或有条件的结论改成 `proved`；
- 给机器行加一个没有审计的定理名。

测试保证类别完整，不保证每一条具体依赖都在：同一类别有两行时，删掉其中一行不会被发现。

**`Print Assumptions` 的范围。** 它列出一条 Rocq 陈述依赖的公理，此外什么也不说。具体有三点：

1. 它不检查陈述的对象就是真实程序，这由 `trust` 行负责。
2. 它看不见陈述自己的前提，例如 `LocalContracts` 是前提，不是公理。
3. 它只覆盖被运行的那些陈述。

因此每个 `machine` 行要写明 `audit`，检查脚本按这个值去对应的审计里找这个名字：

| `audit` | 审计 |
| --- | --- |
| `closed` | `scripts/check-assumptions.sh` 运行 `Print Assumptions`，要求 Closed under the global context |
| `e2e` | `implementations/nginx/e2e/Audit.v` 打印，`tools/check-e2e.py` 与 `e2e/axioms.txt` 比较（VST、CompCert 的公理，逐条列出） |
| `unit:ID` | VST 单元 `implementations/nginx/proofs/ID` 由单元构建对照 `implementations/nginx/audit-baseline.tsv` 审计（`ok`，或 `extra`：声明过的额外公理，如 `Verif_hash_find.base_aligned8`） |

## PC41：`CNStepG`、`c_req` 与已有证明的关系

`ImplDecide.c_req` 是 nginx 1.31.10 的请求判定，由各 C 函数的模型拼成（IR01）。各块的已有证据如下：

| `c_req` 的块 | 模型 | 已有证据 | 缺口 |
| --- | --- | --- | --- |
| 请求行 | `RL.parse` | VST `Verif_request_line.body_ngx_http_parse_request_line`；调用方（带缓冲区搬移）`Verif_process_line_proj.run_proj`、`run_headers_stream`（合同关系由 `LStar` 模拟），`CallerCompose.line_c_req`；EX-II 的 `ExE2E.nginx_c_exec_rl_ret`（入口可达、执行安全、正常返回则返回码等于模型，见 PC-F08） | EX 只覆盖一个缓冲区（`Joint.xw`）上的一次调用，读出返回码、`b->pos`、`r->state`，不读方法与 URI 指针；终止性未证 |
| Host | `HC.host_model` | VST `Verif_host.body_ngx_http_validate_host`；`BridgeHost.validate_host_bridge` | 没有执行级结论 |
| 头部循环 | `BH.hcaller` | VST `Verif_prh.body_ngx_http_process_request_headers`、`PrhHand.headers_entry`、`headers_exit`；`CallerHeader.header_caller` | `allow_underscores`、`r->upstream` 取关；没有执行级结论 |
| `process_request_header` | `P.spec_process_request_header` | VST `Verif_prh_header.body_ngx_http_process_request_header`（单元审计 `extra`：`base_aligned8`） | 输入 `c_prh_in` 取默认 server、无 `Keep-Alive` 值、`allow_connect` 关 |
| 请求体 | `BC.caller`、`Content-Length` | VST `RbHand.kcalls_proj`、`Verif_chunked.body_ngx_http_parse_chunked`；`CallerBody.body_caller`、`length_caller` | chunked 过滤器自己的记账（`ctx->length`、输出链、`rb->rest`）不建模 |
| 字段处理 | `t_handle` | Connection 类型由 C 模型算（`BridgeConn.c_handle_all`） | 按名分派与其余处理器读自源码（IR08） |
| 目标 | `t_target` | 转发部分 `ImplTarget.c_uri_bridge` | 目标字节本身取自模型（IR08） |
| 保活 | `t_close` | 无 | IR08 |
| 组合 | — | `CallerCompose.callers_c_req`、`callers_accept`（CC）；`CallerHandoff.unified_c_req`（CH09，三个调用方在一条流上交接） | 只有 HTTP/1.x 的接受 |

`PCEvidNginx.CNStepG g` 只在接受（`NLAccept`）与拒绝（`NLReject`）两步用到 `g`。所以实现侧需要的是一条只产生 `CAcc` 与 `CRej` 的判定关系，以及它包含于 `graph (c_req early)` 的证明。

## PC42：拆开 N8

原来的 N8 是一句「C 的判定包含于 `graph c_req`，部分靠 VST、组合靠阅读」。现在拆成以下几组，每行单独登记类别与审计：

| 组 | 行 | 类别 |
| --- | --- | --- |
| 组合 | N8：`PCNgxDecide.idec_graph`、`ngx_idec_profile` 与 CH09、CC 的定理 | 机器（`closed`） |
| 非空性 | N8w：`PCNgxDecide.idec_acc09`、`idec_rej` | 机器（`closed`） |
| 请求行、调用方、执行 | N8a、N8b、N8c | 机器（单元与 e2e） |
| Host、头部、`process_request_header`、请求体 | N8d、N8e、N8f、N8g | 机器（单元） |
| 合同作为执行上的关系 | N8h：除请求行外，VST 部分正确性的读法 | 阅读 |
| 受信的块 | N8i（`t_handle`）、N8j（`t_target`）、N8k（`t_close`） | 假设，每块一个合同 |
| 覆盖缺口 | N8l：头部循环、处理器、`process_request_header`、请求体中的拒绝，以及缓冲区上限处的 NGX_AGAIN，都没有 `IDec` 情形 | `open` |

## PC43–PC49：实现侧判定关系（`PCNgxDecide`）

| 编号 | 定理或定义 | 内容 |
| --- | --- | --- |
| PC43 | `LocalContracts` | 五个局部合同，每个说被调关系的每个回答都是对应函数模型的值。`HostR ⊆ graph c_host_ok` 与 `PrhR ⊆ graph spec_process_request_header` 有 VST；`HandR`、`TgtR`、`CloseR` 是 IR08 的受信块 |
| PC43 | `IDec` | nginx 调用方能达到的判定，读自调用方的运行，不引用 `c_req`。请求行、头部、请求体是 CC、CH 的调用方运行（`LStar`、`HStar`、`BodyAt`），其余各块取上面的关系。四种情形：HTTP/1.x 接受 `DAcc`（CH09 的交接运行）、HTTP/0.9 接受 `DAcc09`、请求行拒绝 `DRejLine`、Host 拒绝 `DRejHost` |
| PC44 | N8c | EX-II 的 `ExE2E.nginx_c_exec_rl_ret`，只针对联合运行的决策缓冲区，内容分四层，见 PC-F08。它是登记的证据，不在 `idec_graph` 的证明依赖里 |
| PC45 | N8e | 头部循环由 VST 单元的 `headers_entry`、`headers_exit` 接到调用方 `HStar`；未满足的前提是 `allow_underscores`、`r->upstream` 关闭，且头部错误没有 `IDec` 情形 |
| PC46 | N8g | 请求体由 `RbHand.kcalls_proj` 接到 `KStar`；未满足的前提是过滤器自己的记账，以及 `BodyLater` 要求的字节合法（原来还要求长度上界，已证明不需要，见 [`delta-ii-a.md`](delta-ii-a.md#delta-o13)） |
| PC47 | `idec_graph` 的证明 | 组合规则复用 CH09（`unified_c_req`）与 CC（`line_c_req`）。各局部合同只在它出现的位置被代入，不需要整体合同。CL、UL 说明调用方用的被调合同就是已证的那些（`docs/impl-closure-map.tsv`） |
| PC48 | `idec_graph` | 在 `LocalContracts` 下，`IDec` 的每个判定都是 `c_req early` 的判定 |
| PC49 | `ngx_idec_profile` | 用 `IDec` 判定的连接模型 `CNStepG IDec` 在 `AllFwdableN` 上符合 nginx 组件 Profile（`PCEvidNginx.ngx_contract_profile`） |
| — | `lc_graph`、`idec_acc09`、`idec_rej` | 各关系取函数模型时合同成立；`GET /`（HTTP/0.9）被接受，首字节为 1 的请求行被拒绝。所以 `IDec` 不空 |

在 `DAcc`、`DAcc09` 中，请求起点、方法终点与方法号读自整条流上的 `RL.parse`。`CallerCompose.line_c_req` 证明这就是调用方自己的末态按已丢弃字节平移，所以没有引入新假设。

## PC50：本批消除与剩余的假设

**消除的。** 原 N8 中「调用组合靠阅读」的部分，现在是机器证明（N8，`closed`）。具体是三件事：

- 请求行、头部、请求体三个调用方的交接；
- 它们与 Host、处理器、`process_request_header`、目标、保活的组合；
- 组合结果等于 `c_req`。

此外，请求行、Host、头部、`process_request_header`、请求体五块的被调证据按单元逐行登记（N8a、N8b、N8d–N8g），不再合成一句。

**仍是假设的。**

- N8i、N8j、N8k：三个受信块，每块一个明确的合同。
- N8h：VST 部分正确性作为执行上的关系，除请求行外靠阅读。
- N8l（`open`）：头部循环、处理器、`process_request_header`、请求体中的拒绝，以及缓冲区上限处的等待，都没有 `IDec` 情形。真实 nginx 在这些位置的判定因此不被 `ngx_idec_profile` 覆盖，要由 N7 的可见步模拟另行处理。
- 连接级的 N5–N7、N13：都没有动，它们是 PC-III-B2 的工作。

N12 仍是 `conditional`。

## PC-F07：按实现分别检查证据类别

PC-F06 的检查只看必需标签的集合，所以组合结论 P3 删掉 nginx 的初态义务 N5 之后，HAProxy 的 H5 仍提供 `init`，检查照样通过。现在改为：

- **按实现计标签。** 标签只对「`impl` 列写了该实现」的行算数。组合结论对 nginx 与 HAProxy 分别要求各自的全部标签，一方不能替另一方。
- **N8 逐项检查。** nginx 的判定义务拆成十二个标签，每个都必须有行提供：`callee-compose`、`callee-line`、`callee-caller`、`callee-exec`、`callee-host`、`callee-headers`、`callee-prh`、`callee-body`、`callee-handlers`、`callee-target`、`callee-close`、`callee-coverage`。HAProxy 仍是一个 `callee`（H8 尚未拆分）。
- **回归测试新增单方删除。** 对每条组合结论、每个两侧都有的通用标签，删掉一侧带该标签的全部依赖，要求检查失败。连同原有的变异，测试共做 116 次变异，全部被拒。

## PC-F08：EX-II 证据的准确表述

N8c 只说下面四件事，对象是联合运行的决策缓冲区 `Joint.xw` 上的一次调用：

| 层 | 内容 | 状态 |
| --- | --- | --- |
| 入口可达 | 从程序初始状态经三步到达解析器入口，内存不变 | 已证 |
| 执行安全 | 在 `tcb.ec_mem_sub` 下，执行对任意步数不卡死 | 已证 |
| 返回则对应 | 如果解析器正常返回，返回值就是模型返回码 | 已证（部分正确性） |
| 终止 | 解析器一定返回 | 未证 |

N8c 没有接入 `idec_graph`：`IDec` 的请求行一块用的是调用方运行与 `RL.parse`，不用 EX 的结论。它在清单里作为 `callee-exec` 类证据，与 N8h（其余被调方的执行读法）并列。

## PC-F09：HTTP/1.1 接受的非空性

`PCNgxCover.idec_acc11`：请求 `GET / HTTP/1.1`、`Host: a`、空行，经过 `IDec` 的 `DAcc` 情形被转发。各部分如下：

- **请求行调用方**：`LStar` 零步，解析返回 `NGX_OK`，位置 16，版本 1001；
- **头部调用方**：一步 `HLine`，读出 `Host: a`；再一次调用返回头部结束（位置 26）；
- **字段处理**：处理器给出状态；
- **`process_request_header`**：返回 `NGX_OK`，非 chunked，`Content-Length` 为 −1；
- **请求体**：无（`BANone`）；
- **保活**：`t_close` 为 `false`。

见证中五个局部合同都取函数模型本身（`PCNgxDecide.lc_graph` 的 `gHost`、`gHand`、`gPrh`、`gTgt`、`gClose`），每个前提都由计算检查。得到的请求是方法 `GET`、目标 `/`、版本 1001、一个字段、空请求体，之后没有剩余字节。

## PC51、PC52：nginx 请求判定的控制流与结果

`PCNgxCover.CallerDec s d` 是 nginx 请求调用方的判定，按控制流分情形。它的语义来源是 CC、CH 的调用方状态机（`LStar`、`HStar`、`BodyAt`、`KStar`），以及这些状态机末次调用的返回值。fv-nginx 的 VST 单元把这些返回值与 C 函数联系起来；其余调用由 `LocalContracts` 的五个关系代表。

| 情形 | 控制流 | 结果 `cdec` | 连接模型（`dec_out`） |
| --- | --- | --- | --- |
| `CAcc11`、`CAcc09` | 三个调用方交接完成（CH09），或 HTTP/0.9 | `CDAcc q r c` | `NLAccept`，观察 `NFwd` |
| `CRejLine` | 请求行解析返回错误码 | `CDRej RLine` | `NLReject`，观察 `NMid true` |
| `CRejHost` | `ngx_http_validate_host` 拒绝 | `CDRej RHost` | 同上 |
| `CRejHdr` | 头部行解析返回 `NGX_HTTP_PARSE_INVALID_HEADER` | `CDRej RHdr` | 同上 |
| `CRejHand` | 头部处理器拒绝 | `CDRej RHand` | 同上 |
| `CRejPrh` | `process_request_header` 不返回 `NGX_OK` | `CDRej RPrh` | 同上 |
| `CRejBody` | chunked 解析返回错误码 | `CDRej RBody` | 未覆盖（PC56） |
| `CWaitLine`、`CWaitHdr`、`CWaitBody` | `NGX_AGAIN`，缓冲区还有空间 | `CDWait` | 不走步 |
| `CLimitLine`、`CLimitHdr` | `NGX_AGAIN`，缓冲区已满且不能再分配（`large_client_header_buffers`，参数 `full`） | `CDLimit` | 未覆盖（PC57） |

**结果语义（PC52）。**

- **接受**：提交并转发。
- **拒绝**：不提交，并关闭，观察为 `NMid true`。
- **等待**：没有可观察事件。原文写的「连接模型不走步」当时没有定理支撑，`CWaitLine`、`CWaitBody` 甚至没有提到流 `s`。PC-F10 改为：在等待所在的流上 `c_req` 也是 `CMore`，所以连接模型没有转发或拒绝步（`PCNgxFinal.wait_sim`）。请求行、头部、`Content-Length` 三处已证，chunked 请求体的等待未证（N8p）。
- **关闭**：客户端关闭、超时等，在任何时候都可以发生，对应 `NLClose`，观察为 `NClose`。它不是请求判定的结果，所以不在 `CallerDec` 里。

## PC53–PC57：非成功结果

| 编号 | 内容 | 定理 |
| --- | --- | --- |
| PC53 | 头部调用方的某次调用返回非法行时，不管之前有过多少读入、`NGX_AGAIN`、清空与搬移缓冲区，`hcaller` 在整条流上都给出 `HCErr`，取 `c_req` 的燃料亦然 | `header_caller_err`、`hcaller_err_fuel`、`hdr_err`（`lh_split`：请求行与头部两个调用方在一条流上） |
| PC54 | 处理器拒绝：`HandR` 给出 `None`，`c_req` 拒绝 | `idecx_graph` 的 `XRejHand` 情形，借 `hdr_done` |
| PC55 | `process_request_header` 不是 `NGX_OK`：`PrhR` 的输出，`c_req` 拒绝 | `idecx_graph` 的 `XRejPrh` 情形 |
| PC56 | chunked 请求体的错误：`CallerDec` 有这一情形，`IDecX` 没有。需要 `CallerBody` 对错误返回的类比定理（`KRef` 只描述完成），没有做。PC61 发现这一情形的前提不可满足（`crejbody_vacuous`），PC62–PC65 用 `OInval` 重新表述并证明 | `caller_uncovered` 中的 `RBody` |
| PC57 | 增量读取与资源上限：等待不产生判定，与 `c_req` 的 `CMore` 一致。缓冲区上限处 nginx 回 414 或 494 并关闭，而 `c_req` 没有上限、仍在等待，所以连接模型不能把它当拒绝。连接模型能做的是关闭（`limit_close`：`NLClose` 总可走），这需要 Profile 分支决定是否接受「上限即关闭」这一观察 | `limit_close`、`caller_uncovered` 中的 `CDLimit` |

`Content-Length` 请求体没有错误返回，只有等待。

## PC58–PC60：两段推导

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| PC58 | `caller_cover` | `CallerDec ⊆ IDecX`（在 `LocalContracts` 下，对 `Covered` 的判定）：覆盖除 `RBody` 与 `CDLimit` 外的全部情形 |
| PC58 | `caller_uncovered` | 不被覆盖的判定恰好是 `CDRej RBody` 与 `CDLimit` |
| PC59 | `idecx_graph` | `IDecX ⊆ graph c_req`：原 `IDec` 的四种情形，加上头部非法行、处理器拒绝、`process_request_header` 非成功三种拒绝 |
| PC59 | `caller_graph`、`ngx_caller_profile` | 合起来是 `CallerDec ⊆ graph c_req`（覆盖的判定上）；用这些判定的连接模型 `CNStepG CallerG` 在 `AllFwdableN` 上符合 nginx 组件 Profile |

**PC60：清单的变化。**

- 已证：N8 增加 `idecx_graph`、`caller_graph`、`ngx_caller_profile`；N8w 增加 `idec_acc11`；新增 N8m（`caller_cover` 等）。
- 仍未完成：
  - N8l：请求体错误，`open`；
  - N8n：缓冲区上限，`open`，交由 Profile 分支；
  - N8o：`CallerDec` 列全了 C 控制流的全部结果，这是对源码的阅读，`assumed`。
- 不变：N8i–N8k 三个受信合同、N8h 执行读法，以及连接级的 N5–N7、N13。

N12 仍是 `conditional`。

## PC-F10：等待与输入流

PR 449 中的问题：

- `caller_graph` 只处理 `dec_out d = Some y` 的判定，所以 `CDWait` 被归为「已覆盖」，却从未进入证明。
- `CWaitLine`、`CWaitBody` 没有把调用方状态与 `s` 联系起来，任何流上都能成立。

`PCNgxFinal` 的做法：

- 判定类型换成 `wdec`，等待与上限都带阶段（`SLine`、`SHdr`、`SLen`、`SChunk`）。输出判定（`wout d = Some y`）与无输出判定分开处理，不再用一个 `Covered` 混在一起。
- 每个等待都写明它等待的流：
  - 请求行：`s = CL.c_w c1`，即调用方到目前为止读入的全部字节。
  - 头部：`LineHost s … []`，流的末尾就是头部调用方读到的位置。
  - `Content-Length`：头部之后的缓冲区就是长度循环的流，循环的缓冲区已取完，`l_rest > 0`。
  - chunked：同上，`kcall` 返回 `NGX_AGAIN`。
- 三个定理证明在这条流上 `c_req` 也等待：

| 定理 | 内容 |
| --- | --- |
| `wait_line_more` | 请求行调用返回 `NGX_AGAIN`，则 `c_req (c_w c1) = CMore`。依据是 `LW.line_rc`：`SpecLineCaller.line_stream` 要求返回码不是 `NGX_AGAIN`，它的证明其实也覆盖 `NGX_AGAIN`（剩余字节为空时两边都等待） |
| `wait_hdr_more` | 头部调用返回 `NGX_AGAIN`，则 `c_req s = CMore`。依据是 `header_caller_more`：已完成的行数之外，任意燃料下 `hcaller` 都给出 `HCMore`；行数上界由 `hn_bound` 给出 |
| `wait_len_more` | `Content-Length` 循环取完缓冲区、仍有剩余长度，则 `c_req s = CMore`（`length_wait_at`） |

- `wait_sim`（PC66）：`c_req (cbuf n) = CMore` 时，`CNStep` 从 `n` 出发没有 `NFwd` 步，也没有 `NMid true` 步。等待因此由零个判定步模拟；读入（`NDlv`）、写出、关闭仍可发生。`wait_sim_caller` 把它用到 `CallerDec2` 的五种等待与上限。
- chunked 等待只登记为无输出，没有 `c_req` 定理（N8p）。参考关系 `KRef` 没有「等待」结尾；chunk 跨出缓冲区时，`BridgeChunked.caller` 的 `CAgain` 来自长度检查，而 `finish` 对超过 `MAXOFF - 9` 的大小给出错误。把这两种结尾加进参考关系是下一步的工作。

## PC-F11：接受路径

`CAcc11`、`CAcc09` 以 `IDec s (CAcc …)` 为前提，所以接受的覆盖按定义成立。`CallerDec2` 的 `CAcc11'`、`CAcc09'` 改为直接带上调用方运行与末次返回：

- 请求行的 `LStar` 与返回码；
- 头部的 `HStar` 与 `OHDone`；
- 处理器、`process_request_header`；
- `BodyAt` 与 `BodyLater`；
- 目标与 keep-alive 的局部合同。

`caller_cover2` 由这些前提构造 `IDec`（`DAcc`、`DAcc09`）。需要说明的是，这两组前提与 `DAcc`、`DAcc09` 完全相同：它们是对同一组调用方事实的定义复用，不是独立证据。证据表的 N8m 因此注明，接受路径的覆盖不算独立的覆盖证据。接受路径真正的证据在 `CallerHandoff.unified_c_req` 一边（N8）。

## PC-F12：按阶段的控制流对应

`caller_uncovered` 只对已定义的类别分类，不说明真实控制流已经列全。原来的 N8o 是一整条阅读，现在按阶段拆成五条（全部 `review`、`assumed`），并新增一条 `open`：

| 编号 | 阶段 | 列出的出口 | 仍靠阅读的部分 |
| --- | --- | --- | --- |
| N8o1 | 请求行 | `NGX_OK`；`NGX_AGAIN` 且缓冲区有空间（`CWaitLine'`）；`NGX_AGAIN` 且缓冲区已满（`CLimitLine'`）；错误码（`CRejLine'`） | C 循环没有别的出口 |
| N8o2 | Host | 接受（进入头部，或 HTTP/0.9 的 `CAcc09'`）；拒绝（`CRejHost'`） | 同上 |
| N8o3 | 头部循环 | 带字段的行（`HLine`）、头部结束（`OHDone`）、等待或上限、非法行（`CRejHdr'`） | 缺四个字段偏移的行没有 `HStep`，也没有 `CallerDec2` 情形（`hcaller` 拒绝它）；解析器在 `NGX_OK` 时总会设置这些偏移，这一点是阅读 |
| N8o4 | 处理器与 `process_request_header` | 某个处理器拒绝（`CRejHand'`）；全部通过后 `NGX_OK` 或非 `NGX_OK`（`CRejPrh'`） | 同上 |
| N8o5 | 请求体 | 无请求体；`Content-Length`（`CWaitLen`，完成时 `BALength`）；chunked（`kcall` 以 OK、AGAIN、完成或 `OInval` 结束，返回码由 `kcall_rc` 证明） | 过滤器没有别的出口，请求体也没有调用方侧的上限 |
| N8p | chunked 等待 | 无输出 | 没有 `c_req` 定理（见 PC-F10） |

## PC61–PC65：请求体错误

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| PC61 | `kcall_rc`、`crejbody_vacuous` | 审计 `CallerBody`、`KStar`、`KRef`：`KRef` 只有完成的结尾。`kcall` 返回 `OEnd rc` 时 `rc` 只能是 `NGX_OK` 或 `NGX_AGAIN`（`run_wf`），所以 `PCNgxCover.CRejBody` 的前提不可满足，`RBody` 那条「未覆盖」其实是空的。chunked 解析器的拒绝是 `OInval` |
| PC62 | `KRefE`、`KLoopE`、`kloope_step` | 拒绝的参考关系：从偏移 `p` 起有 `n` 个完整 chunk，然后解析器给出 `OInval`。`KLoopE`：在流的任意延伸上，调用方位置处的拒绝等价于请求体起点处的拒绝。读入、`NGX_AGAIN`、`NGX_OK`、部分取数据、缓冲区复用这五种步都保持它。请求体的调用历史因此与原始输入流对应 |
| PC63 | `body_err`、`krefe_caller` | 某次调用返回 `OInval` 时，从请求体起点在流上有 `KRefE`；燃料足够时 `BridgeChunked.caller` 给出 `CErr` |
| PC64 | `chunked_err_at` | 从缓冲区的偏移 `o` 起：不管缓冲区怎样变化，`c_read_body` 在流上给出 `BErr` |
| PC65 | `IDecY`、`idecy_graph` | 扩展判定关系加入 `YRejBody`，在 `LocalContracts` 下 `IDecY ⊆ graph c_req`。这里用到 `c_req_body`：头部被接受后，`c_req` 等于 `c_read_body` 在头部之后的流上的结果 |

## PC66–PC69：等待、上限与统一定理

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| PC66 | `wait_sim`、`wait_sim_caller` | 见 PC-F10 |
| PC67 | `limit_abs_close`、`limit_not_reject` | 上限处 nginx 回 414 或 494 并关闭，而 `c_req` 在同一条流上等待（`caller_classify`）。PC 不单方面把上限解释为关闭。`LimitAsClose ob := ob = Some NClose` 是留给 P3 的抽象条件：在这个条件下，上限判定由一步 `NLClose` 模拟。`limit_not_reject` 证明，若抽象把上限映射为拒绝，参考模型在这条流上无法匹配。已把这一点告知 P3 |
| PC68 | `caller_classify`、`caller_unproved` | 每个 `CallerDec2` 判定都落在下面三类之一。不在任何一类中的只有 chunked 等待，以及类型上存在、但没有构造子产生的请求体上限 |
| PC69 | `ngx_caller_profile2` | 用 `CallerDec2` 的输出判定做决定的连接模型，在 `AllFwdableN` 上符合 nginx 组件 Profile。定义域限制与 `ngx_caller_profile` 相同：`AllFwdableN`、`LocalContracts`，以及 N8o1–N8o5 的阅读 |

`caller_classify` 的三类：

- 有输出的判定等于 `c_req` 的输出；
- 行、头部、`Content-Length` 的等待，以及行与头部的上限，都在 `c_req` 等待的流上；
- 无输出的判定都是等待或上限。

## PC70：证据审计与剩余假设

`PCNgxFinal` 的 30 条定理都是 `Closed under the global context`（`check-assumptions.sh` 的 CheckPC7）。证据表的变化：

- 消除：N8l 从 `open` 变为 `proved`（PC61–PC64）。
- 拆分：N8o 拆为 N8o1–N8o5，每条只覆盖一个阶段。
- 新增：N8p（chunked 等待，`open`）。
- 改写：N8m 改为 `CallerDec2 → IDecY` 与等待对应，并注明接受路径是定义复用；N8n 写明 `c_req` 在上限处等待，以及 PC67 的条件。

剩余的 nginx 判定层假设：

| 类别 | 条目 |
| --- | --- |
| 受信局部合同 | N8i（处理器）、N8j（目标）、N8k（keep-alive） |
| 执行读法 | N8h |
| 控制流阅读 | N8o1–N8o5 |
| 资源上限 | N8n，等 P3 决定观察方式 |
| chunked 等待 | N8p |
| 连接级 | N5–N7、N13 |

N12 与 P3 仍是 `conditional`。按评审意见，这一轮之后转入 PC-III-B3，不再继续加强单个实现。

## PC-F13：覆盖义务逐项审计

在 PR 453 之前，检查脚本只按标签判断一个结论是否完整：结论依赖的行里，每个必需标签至少出现一次即可。N8l、N8n、N8o1–N8o5、N8p 都带 `callee-coverage`，删掉其中一行，只要还有别的行带这个标签，检查就照样通过。

现在 `check-pc-evidence.py` 多了一条规则：对每个点名实现版本的结论，以及它涉及的每个实现，凡是带该实现必需标签的非结论行，都必须在结论的传递依赖里，逐行检查。

`test_check_pc_evidence.py` 相应加了一组变异：对每个结论的每条这样的直接依赖，只要别的依赖到不了它，就删掉它，检查必须失败。用旧脚本跑这组测试，删掉 P3 的 N8n、N8o5、N8p 都会通过；用新脚本则全部被拒绝。

## PC71：nginx 连接生命周期与已有证明

| nginx 中的环节 | 已有对象 | 关系 |
| --- | --- | --- |
| `ngx_http_init_connection`、`ngx_http_wait_request_handler` | `ImplConn.cinit`、`CNInit` | 手写初态，没有对 C 的证明（N5） |
| `recv()` 进缓冲区（`ngx_http_read_request_header`） | `CNStep.NLRecv`；调用方的读步（`LRead`、`HRead`、`KRead`、体长 `LRead`） | 前者在流上，后者在调用方缓冲区上。PC77 把两者接起来 |
| `ngx_http_process_request_line` 的循环 | `SpecLineCaller.LStar`（fv-nginx 的 VST 投影，N8b） | 机器证明到调用方状态机 |
| `ngx_http_process_request_headers` 的循环 | `HStar`（N8e） | 同上 |
| 请求体过滤器 | `KStar`、`LStarB`（N8g） | 同上；过滤器自身的记账不建模 |
| 判定 | `CNStep` 调用 `c_req` | `CallerDec2 ⊆ graph c_req`（PC68） |
| `ngx_http_proxy_create_request` | `cwrite_k` | IR06 的桥接 |
| 关闭（拒绝后、请求后、客户端、超时、缓冲区上限） | `NLClose`、`NLReject`、接受时的 `c` | 上限的观察方式待 P3 决定（N8n） |
| 事件循环、定时器、内存池 | 不建模 | N6 中「不改变状态」的部分 |

`CNStep` 的一步判定就是一次 `c_req` 调用，作用在整个未消费的流上。nginx 则是三个调用方状态机交替读入，各自分多次调用解析器。PC-III-B1、PC-III-B2 证明了每个调用方的最终判定等于 `c_req`。到 `CNStep` 之间还缺一层：每一次中间调用、搬移和读入在 `CNStep` 里对应什么。

## PC72、PC73：实现侧连接模型

`PCNgxConn.IStep` 按阶段描述连接：

- 阶段：`PLine`（请求行调用方配置）、`PHdr`（加头部调用方配置）、`PBodyK` 或 `PBodyL`（加请求体调用方配置）、`PDead`。
- `recv()`：把字节同时追加到收到的字节（`n_in`）和当前调用方的缓冲区（`feed`），标签 `NDlv`。
- 内部步，没有标签：
  - 调用方自己的步：等待的调用、清空与搬移、请求体分段取数据、缓冲区复用。这些步不读入字节，读入只经 `recv()`。
  - 阶段交接：请求行返回 `NGX_OK`；头部结束，处理器与 `process_request_header` 通过，按分帧进入 chunked 或长度请求体。
- 判定步：
  - 拒绝：请求行错误、Host、头部非法行、处理器、`process_request_header`、chunked `OInval`；
  - 转发：HTTP/0.9、无请求体、chunked 完成、长度完成；
  - 上限关闭；
  - 任意关闭。

`IStep` 不是 `CNStep` 的复写。它没有 `c_req`，判定读的是调用方配置与五个局部关系，中间调用也都是单独的步。

**人工抽象：**

- Host、方法、目标与请求起止位置在判定步上对整个缓冲区读取。C 代码在请求行结束时读取一次。两者相等对方法有证明（`method_stable`），对 Host 与目标只是阅读。
- 内存池、定时器、事件循环不建模。
- 转发写出的字节取 `cwrite_k`（IR06）。

**源码版本与配置：** nginx 1.31.x；`large_client_header_buffers` 是参数 `full`；`allow_underscores` 关闭，`r->upstream` 关闭（N8e）；`proxy_request_buffering on`（N11）。

**投影 `pi`：** 保留客户端一侧与 nginx 的字节和请求记账（`kst * nst`），丢掉阶段。

**不变式 `Inv`：**

- 请求起点在已收字节内；
- 已收字节都在 0–255；
- `PhInv`：当前调用方的历史就是未消费的流。请求行阶段是 `c_w c1 = cbuf`；头部阶段是 `cbuf = stream2 c1 c2 []`；请求体阶段是 `cbuf = CHo.stream c1 c2 (k_w c3) []`。另有各阶段已经通过的返回值。

## PC74–PC79：四条义务

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| PC74（N5） | `conn_init` | 初态投影到 `CNInit` |
| PC75、PC76（N6） | `conn_internal` | 内部步保持投影与不变式。chunked 等待（N8p）也是内部步：有限观察迹符合性不要求参考解析器在同一时刻返回 `CMore`，所以 N8p 在这条路线上不再是义务 |
| PC77（N7） | `conn_obs` | 每个带标签的步都是 `CNStep` 的一步，并到达投影后的后继。判定经 `PCNgxFinal.caller_classify`：在 `LocalContracts` 下，由调用方配置和步的前提构造 `CallerDec2`，它的输出就是 `c_req (cbuf n)`；接受后剩余的字节成为下一个请求行调用方的初始缓冲区 |
| PC-F14 | `close_state` | 上限关闭与任意关闭的后继，恰是 `NLClose` 的后继，而不仅仅是存在一步关闭 |
| PC78（N13） | `conn_envback` | `Env`（已提交请求 `Fwdable`，连接累计收到的字节不超过 `MAXOFF - 9`）沿步向回封闭。字节上限是新的环境假设（N15），来自 chunked 解析器的 `off_t` 上界 |
| PC79 | `ngx_conn_evidence`、`ngx_conn_profile` | `Evidence` 成立；经 `PCEvidNginx.ngx_impl_profile`，`IStep` 在 `Env` 上符合 nginx 前端 Profile |

23 条定理都是 `Closed under the global context`（CheckPC8）。

**PC-F14 的强度区分：**

- `PCNgxFinal.wait_sim` 是判定层结论：`c_req` 等待时，`CNStep` 没有转发或拒绝步。
- 连接层由 `conn_internal` 给出：实现侧的等待步保持投影与不变式。
- `PCNgxFinal.limit_abs_close` 只说存在一步关闭。连接层由 `close_state` 给出后继状态的对应。
- 上限观察成什么，仍由 P3 决定（N8n）。

**没有做：** `IStep` 的可达见证，即一条从 `IInit` 经读入、三个阶段到转发的运行。`conn_obs` 的判定步前提是否在真实运行里都能满足，目前只由 PC-F09 在判定层的见证间接支持。

## PC80：证据矩阵与人工信任

三条边分别记账：

| 边 | 证据 | 清单 |
| --- | --- | --- |
| nginx C → `IStep` | 没有证明，也还没有逐函数审查 | N5、N6、N7、N13（`open`）；调用方状态机本身由 VST 单元给出（N8a、N8b、N8e、N8g，机器）；控制流列全靠阅读（N8o1–N8o5） |
| `IStep` → `CNStep` | 机器证明 | N5m、N6m、N7m、N13m、N14 |
| `CNStep` → `NStep` | 机器证明 | N1、N2 |

新增的抽象层没有提高 C 一侧的证据等级：N5–N7、N13 仍是 `open`，N12 与 P3 仍是 `conditional`。

**对「多强的假设下 nginx 的 HTTP 行为符合 Profile」的回答：**

- 若 nginx 的请求处理代码按 `IStep` 的方式运行（N5–N7、N13，目前没有审查），则符合 Profile。成立的条件：
  - 五个局部合同中的三个受信块（N8i–N8k）；
  - VST 合同的执行读法（N8h）；
  - 控制流列全的五条阅读（N8o1–N8o5）；
  - 环境条件：已提交请求 `Fwdable`（N10）、字节上限（N15）、配置（N11）；
  - 手抄函数与源码一致（N9，差分测试）。
- 其余各层都是机器证明。
- 缓冲区上限只有在 P3 接受「上限即关闭」时才不需要额外条件（N8n）。
- 人工信任集中在 C → `IStep` 这条边。下一步最有价值的工作是对照源码逐函数审查 N5–N7（`ngx_http_init_connection`、`ngx_http_read_request_header`、`ngx_http_finalize_request`、`ngx_http_close_connection` 的路径）。

## PC-F15：`IStep` 的非空见证

`PCNgxConn.ngx_conn_profile` 对一个从不移动的步关系也成立，所以需要说明 `IStep` 真的能走。`PCNgxConnRun.v` 写了一个执行器 `iexec`（给一条命令，算出下一步）并证明它可靠（`iexec_sound`：算出的每一步都是 `IStep` 的步），然后用 `vm_compute` 算一条 17 步的运行：

| 段 | 命令 | 事件 |
| --- | --- | --- |
| 客户端写两个请求 | `ChainRun.w_post`（POST，`Content-Length: 2`，请求体 `hi`）、`RelayClose.w_close`（GET，`Connection: close`） | `EWrite` ×2 |
| 增量读取 | 内核先交 3 个字节，nginx 收下，请求行调用方等待（`LAgain`），再交其余字节 | `ENet`、`ERecv`、`ESilent`、`ENet`、`ERecv` |
| 第一个请求 | 请求行结束，两行头部，头部结束，取 2 字节请求体，转发并保持连接 | `ESilent` ×5、`EAcc` |
| keep-alive 的第二个请求 | 请求行、两行头部，无请求体，转发并关闭 | `ESilent` ×3、`EAcc` |

`conn_witness`：这条运行从 `IInit` 可达，终态满足 `Env`，提交了两个请求，事件标签是上表的序列，连接最后关闭。用到的局部合同实例写明在定理里：五个局部关系取函数模型 `PCNgxDecide.gHost`、`gHand`、`gPrh`、`gTgt`、`gClose`（合同由 `lc_graph` 给出），`early` 恒假，`full` 恒假，`hostv` 取 `hostv_ex`。`conn_witness_profile`：它的投影是带相同标签的 `CNStep` 运行（经 `ngx_conn_evidence`）。证据清单 N14w。10 个定理全部 Closed（CheckPC9）。

这只说明 N14 不是空洞的，不涉及 C 程序。

## PC-F16：N15 的界与逐行检查的范围

- N15 的定义是 `Z.of_nat (length (I.n_in (i_n i))) <= KC.MAXOFF - 9`，即「不超过」。`n_in` 是连接建立以来 `recv()` 返回的全部字节，跨所有 keep-alive 请求，不是一个请求或一个缓冲区。文档、证据清单与 `PCNgxConn.v` 的注释统一为这一说法。PC-III-B-FINAL 的审计还发现：源码的检查（`ngx_http_parse.c:2410`）是对每个 chunk 的大小，N15 对整条连接，是更强的充分条件。
- PC-F13 的逐行检查原先按 impl 文本里有没有数字挑行，N10、N11、N14、N15（impl 只写 `nginx`）会被跳过。现在按 scope 列：单独的结论覆盖本族 scope 为 `-`、`standalone`、`alone` 的行，组合的结论再加 `composed`。`alone` 是新值，表示只在实现单独运行时需要的行（H13）；组合结论只有在依赖的某个 `composed` 行写明「H13 is discharged」时才跳过它（P0）。scope 不在这四个值里的行被拒绝。N14 加了 `init internal obs envback` 标签。
- 回归：`test_check_pc_evidence.py` 逐个删除 N12、P3 对 N10、N11、N14、N15、N16、N17、N18 的依赖，H11 对 H10、H13 的依赖；去掉 P0 的解除说明；给出未知 scope。旧检查器放过其中 12 个（N12、P3 各自去掉 N10、N14、N15、N16、N18，去掉 H13 的解除，未知 scope）。共 220 个变异全部被拒。

## PC-F17：上限观察为关闭是定理的边界

`lab` 把 `ELimit` 映为 `Some (Some NClose)`。`limit_close_state`、`close_state` 证明了后继状态就是 `NLClose` 给出的状态，没有证明在上限处结束和关闭是同一种协议行为：源码在上限处先回 414 或 494 再关闭，这个响应在观察里被丢掉。这一选择登记为 N16（`assumption`，标签 `obs`），N12 与 P3 都依赖它；它在链上是否足够，由 P3 决定。

## PC81–PC90：nginx 源码符合性审计

见 [`pc-nginx-audit.md`](pc-nginx-audit.md)。要点：

- PC81：nginx 1.31.10（提交 `6c42fae`），CI 的构建选项，配置 C1–C3，10 个文件的 sha256（`implementations/nginx/pc-source/fingerprints.tsv`）。
- PC82：函数 ↔ 阶段 ↔ `IStep` 构造子的双向表，40 行源码；22 个构造子有源码依据，`SWrite`、`SAbort`、`SNet` 是环境。`scripts/check-pc-source-map.py` 检查双向一致、对应关系从不标为 machine，设了 `NGINX_SRC` 时核对指纹与行号；283 个变异全部被拒。
- PC83–PC85：N5、N6、N7 由 open 变为 review（人工审查，不是机器证明）。
- PC86：结束与上限的观察契约；四种在 `IStep` 里没有对应拒绝步的拒绝（复杂 URI、`max_headers`、提前的处理器拒绝、`client_max_body_size`）观察为关闭，登记为 N17。
- PC87：环境条件 E1–E6 的来源与范围；上游失败时 nginx 回 502/504 且保持连接，`IStep` 无对应步，登记为 N18；N13 仍是 open。
- PC88：VST、EX、CH、CL、UL 各项与源码行的链接。
- PC89：N12 依赖的 42 行：机器证明 21、人工审查 9、经验检查 1、未覆盖义务 11（open 2，作为前提登记 9）。
- PC90：条件性结论（`pc-nginx-audit.md` PC90）。nginx 方向到此停止，下一阶段 HAProxy（PC-III-C）。

## PC91–PC100：HAProxy 源码对应审计（PC-III-C1）

见 [`pc-haproxy-audit.md`](pc-haproxy-audit.md)。要点：

- PC91：HAProxy 3.5.0（提交 `cf7df90c`，与 VST 抽取同一个 tag，抽取固定的文件逐一核对），13 个文件的 sha256，配置 C-H1–C-H4。配置登记为 H15，HAProxy 的结论现在也必须依赖 `config` 标签。
- PC92：复用 nginx 的机制。`check-pc-source-map.py` 加 `--impl haproxy`；`check-pc-evidence.py` 的机器行加 `hap:main`、`hap:h1` 两种审计类别，核对 HAProxy 自己的两份公理检查清单。
- PC93–PC95：H5、H6、H7 由 open 变为 review（人工审查）。38 行源码对应到 `HBStep` 的 7 个构造子和 `HInitP`，其中 `HRecv`、`HKernel` 是环境。找到六处不一致（FA–FF）。stream 在头部之后、请求体之前就开始，而 `HAcc` 在消息结束时提交；超过 `tune.http.maxhdr` 的拒绝只能观察为关闭。这两项登记为 H14（观察选择）。
- PC96：H8 拆成九行：五个函数合同是机器证明（H8a–H8e，chunk size 行、`hex2i`、chunk 扩展、Content-Length、`h1_headers_to_hdr_list` 的运行），一个审查（H8f），三个 open（请求体各函数 H8g、Content-Length 空值 H8h、分阶段调用的组合 H8i）。
- PC97–PC98：已有证明逐项链接到源码行；运行域 E-H1–E-H4，H12 仍是 open。
- PC99：H11 依赖 24 行：机器证明 10、人工审查 5、经验检查 1、未覆盖义务 8（open 4，前提 4）。
- PC100：最小补证方案。不建新的手写状态机；需要新证的主要是 H8i 和带影子变量的投影（FF），其余由 `PCEvid`、`PCHap`、`PCEvidHap`、`PCEvidNginx` 与 `hap_witness` 复用。成本：本轮新增 Rocq 0 行，复用已有定理 80 条；nginx 的 PC41–PC90 新增了 2210 行、81 条定理。

## PC101–PC110：HAProxy 分段执行（PC-III-C2）

见 [`pc-haproxy-audit.md`](pc-haproxy-audit.md) 的 PC-III-C2 一节。要点：

- PC101–PC106（`PCHapStage`）：HAProxy 的分段调用 `scall`（头部从缓冲区开头解析、完成前不消费；Content-Length 与 chunked 请求体按段消费）在不变式 `SInv` 下组合成 `hap_req`。`stage_graph`：每次调用的结束、错误、等待都是 `hap_req` 在「已消费历史 ++ 缓冲区」上的结论。这是增量解析的正确性（PC-F19），不是前缀稳定性。
- PC107（`PCHapImpl`）：独立的实现侧连接模型 `IStepH`。影子历史只由实际消费的字节更新，没有一步以 `HBStep` 或 `hap_req` 为前提（PC-F18）。它对 `HBStep` 的四条义务全部机器证明（`hap_stage_evidence`），符合后端 Profile（`hap_stage_profile`）。
- PC108：三条满足环境的非空运行。Content-Length 分两次投递，chunked 分五次投递，各有多次静默调用；另有一次读完的请求。
- PC109（`PCNgxHapStage.nh_stage_profile`）：nginx 的 `IStep` 与 `IStepH` 并排，符合联合 Profile。
- PC-F20：H14 拆为 H14a（提交点）与 H14b（资源上限观察为关闭）。H8h 拆为 H8h1（空值的函数正确性，open）与 H8h2（终止不需要，机器证明）。
- H8i 由 open 变为机器证明，新增手工桥 H8j（C 的调用循环就是 `IStepH`，前提）。H12 不因模型层 EnvBack 成立而升级。H11、P3 仍是有条件的。
- 成本：新增 3 个文件、1006 行、51 条定理；nginx 的对应工作是 2210 行、81 条。

## PC-F21–PC-F23、PC111–PC120：方法标准化（PC-IV-A）

见 [`pc-method.md`](pc-method.md)，自动生成的报告见 [`pc-report.md`](pc-report.md)。要点：

- PC-F21：H8h2 只是通用语义定理；「C 阶段函数不返回时没有可观察步」是前提 H8h3；一般终止性在范围外。
- PC-F22：`qw_ok` 在 `IStep ‖ IStepH` 层消去（`nh_stage_profile_dis`，P4 的 `discharges` 写 H13）。
- PC-F23：`IStep ‖ IStepH` 的组合见证（`nh_stage_witness`），有两次同步转发，HAProxy 分段读完两个请求。
- PC111：十步流程，每步写明输入、产物和证据等级。
- PC112：实现描述文件 `impl.json` 与组合清单 `pc-compositions.json`，由 `check-pc-impl.py` 检查。
- PC113：源码对应检查器从描述文件读配置，不再硬编码实现。
- PC114：`PCEvidKit.Case` 案例接口，nginx、HAProxy 两个实例。
- PC115：`PCStaged.StagedContract` 分段解析接口，HAProxy 实例；函数合同仍是 `evidence_contract`。
- PC116：证据表加 `discharges` 列，检查器不再读文字。
- PC117：依赖图 `pc-evidence-graph.json`，逻辑依赖与可信性分开。
- PC118：报告 `pc-report.md` 自动生成，并检查是否最新。
- PC119：两个案例上的回归测试，359 项。
- PC120：接入规范与成本度量。
- 没有新增第三个实现，没有改 Profile，没有提升任何证据等级。

## PC-F24–PC-F26、PC121–PC130：证据可靠性与复现审计（PC-IV-B）

见 [`pc-method.md`](pc-method.md#pc-iv-b)。要点：

- PC-F24：P3 依赖 P4，P4w 是 P3 的非空性证据；报告、依赖图与检查器用同一个闭包函数，组合的定理、见证与消去行由检查器对到结论的路径。
- PC-F25、PC124：只有已证的组合机器行能消去；被消去的行属于组合中的某个实现；消去者不依赖它消去的行，且在组合结论的路径上；被消去的前提边不展开，其余前提照常计入。
- PC-F26：标签、前提名、版本系列与审计类型都从描述文件读；检查器有 `--root`、`--src` 两个参数。
- PC121：每一行都被某个结论依赖，或是见证、辅助行。
- PC122：`docs/pc-premises.tsv` 登记每个机器定理的显式前提，证据表的 `premises` 列由它决定；读的是源码文本，不是 Rocq 的类型检查。
- PC123：等级隔离规则逐条检查。
- PC125：合成中继组件（`theories/PCSynth.v`、`examples/pc-synthetic`）用同一组工具检查，不改检查器，并生成独立报告。
- PC126：版本、配置、依赖、定理引用的变异回归。
- PC127：复现清单 `docs/pc-repro.json`，以及依赖图与报告在两个哈希种子下逐字节复现。
- PC128：观察投影与见证登记。
- PC129：报告按层次列出可信基与剩余假设。
- PC130：统一入口 `scripts/pc-accept.sh`。
- 没有新增真实实现，没有提升任何证据等级。

## PC-F27、PC-F28、PC131–PC140：最终声明与闭合（PC-FINAL）

见 [`pc-final.md`](pc-final.md) 与 [`pc-statements.md`](pc-statements.md)。要点：

- PC-F27：H16g 的证明不经过 `evidence_weaken`，按证明改登记（新增 H12g，H12m 为单独运行的前提并由 P4 消去）；`scripts/pc-proof-deps.py` 按证明文本双向核对机器行的依赖（45 行），N8 拆出 N8y，并改正若干依赖。依赖图仍是经过核对的人工登记。
- PC-F28：复现分为 R1（数据与生成文件，检查）、R2（固定环境下的证明与公理审计，检查）、R3（上游源码、抽取与工具链，只登记）。
- PC131–PC136：研究问题与非目标、通用定理、nginx（N12）、HAProxy（H11）与组合（P3）三份条件性声明，以及条件汇总。开放义务 N13、N8n、H12、H8g、H8h1 保留；P3 依赖 14 个人工审查、2 个经验检查、15 个显式前提。
- PC137：`implementations/nginx/bridge/PCFinal.v` 把 nginx 实现侧模型与组合读成 Profile 3.0 的有序观察包含（`pcf_ngx_p3`、`pcf_nh_p3`，单向），并把 HAProxy 阶段证据代入 P3 的链实例（`pcf_p3o45`，关闭 P3-O45）；已证与候选映射分表列出。
- PC138：按 MT-II-C 的结果，与 MT 的接口分为可直接提供、只能单向、需要反向模拟或观察充分性、MT 开放问题四类。
- PC139、PC140：复现说明、成本比较、接入指南、最终审计与文档索引。PC v1.0 阶段性闭合，后续理论重心转到 MT。

## 没有做的

- Node.js 与 Pingora 的连接模型：它们连读者实例都没有。
- 用 PC08 把 EX 的请求行结论接进一个调用方步关系。这需要先在 9.1.1 的 e2e 层给出参数化的调用方。
- 响应方向的符合性：端口需要改成双向。
- C 程序到实现侧连接模型 `IStep` 的机器证明：PC81–PC90 只做了人工审查（N5–N7 为 review），C 程序停在 `Env` 里（N13）没有处理；这需要整程序验证，本项目不做。HAProxy 一侧 H5–H7 已人工审查（PC93–PC95），C 到 `HBStep` 的机器证明同样不做；H12 未处理；调用组合 H8i 已在模型层证明（PC106），C 的调用循环就是 `IStepH` 只是前提（H8j），请求体 C 函数的外层组合（H8g）与 Content-Length 空值（H8h1）未证。
- `h_gave = false` 的配置推导：需要 `hfull` 由配置定义，以及 nginx 转发的请求头部大小上界（PC-F03）。
- 义务集的必要性：只证了充分性，`evidence_not_necessary` 说明这组义务不是必要的。
- chunked 请求体等待的 `c_req` 对应（N8p），以及缓冲区上限（N8n）：后者要 Profile 分支决定观察方式。
- 除请求行外，各被调方的执行级结论（N8h）。
- PC122 的前提检查接 Rocq 的类型检查器（现在读源码文本，Section Hypothesis 是过近似）；观察投影是否合适仍由 P3/PES 判断。
