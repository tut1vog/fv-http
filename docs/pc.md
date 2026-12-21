# PC：Profile 符合性（PC01–PC10）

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
| 组合的分解 | `PCCore.par_sim_l`、`par_sim_r` | 否 | `JStepL` 是整体定义的联合系统；`JFwd`（hop 1 的读与 hop 2 的写同步）、`JStop`（读后关闭）还没有写成 `Par` 的实例，所以「把 P_backend 换成后端实现」这一步尚未实例化 |

终止性不在其中：目标性质是安全性质，有限轨迹包含允许发散（PC07）。

## 没有做的

- 把 `JStepL` 分解成 P_nginx 与 P_backend 的 `Par` 乘积，并用 `par_sim_r` 把后端换成 HAProxy 或 Node.js 的实现模型。
- 用 PC08 把 EX 的请求行结论接进一个调用方步关系。这需要先在 9.1.1 的 e2e 层给出参数化的调用方。
- 响应方向的符合性。
