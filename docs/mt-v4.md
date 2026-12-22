# MT-II-B 复审修正与 MT-II-C：上下文精确性（MT-F08–MT-F10、MT31–MT40）

MT-II-B（[`mt-v3.md`](mt-v3.md)）建立了第一个 HTTP 研究域 `MTHttp.H1`，并证明 HAProxy 分阶段模型在两种上下文中被 Profile v3 后端 profile 过近似。复审指出三处问题：一个特定模拟关系的失败被写成了整个研究域不可表达（MT-F08）；静默步不变性与非空性的解释过强（MT-F09）；`H1` 是否有有效原始表示没有研究（MT-F10）。本阶段先修正这三处，然后回答 MT30 留下的主要问题：组件单独的观察等价能否提升为组合上下文中的观察等价（MT31–MT40）。

新增文件：
- `theories/MTPortTrace.v`：MT31–MT35，协议无关的端口轨迹与 `PCCore.Par` 下的组合性。
- `theories/MTHttpCompose.v`：MT33–MT37、MT39–MT40 在 H1 中的读法。
- `theories/MTHttpBuf.v`：MT38，缓冲式后端连接及其精确对应。
- `theories/MTHttpEff.v`：MT-F10，有效表示边界与有效子研究域。

修改的文件：
- `theories/MTExpressiveness.v`：MT-F08 的一般定理。
- `theories/MTHttp.v`：MT-F08 实例、MT-F09，以及头注释的更正；`h1_not_total_expressive` 更名为 `h1_simto_not_total`。
- `theories/MTHttpHap.v`：非空性登记。
- `scripts/check-mt.sh`、`scripts/mt-indep.py`。

**不修改任何冻结定义**，PC、P3、PES 的文件都没有改动；没有 `Admitted`，没有新的全局公理，没有经典原理。

## 结论

1. **整个 H1 不可表达，这次是真的证明了。** 一般定理是：若某个域内实现 `i` 对空间中每个 profile `p` 都有一个合法一元上下文，使 `C[i]` 的某个观察不是 `C[p]` 的观察，则任何关系都不能过近似（`MTExpressiveness.witness_not_over`），因而不可表达（`MTExpressiveness.witness_not_expressive`）。组件 `MTHttp.cdlv` 在空连接上报告交付了 5 个字节，单独上下文中任何后端 profile 都没有这条观察（`MTHttp.cdlv_witness`）。所以 `H1` 上既不过近似（`MTHttp.h1_not_overapprox`），也不可表达（`MTHttp.h1_not_expressive`）。原来的 `h1_not_total` 只说明 `SimTo` 这一个关系不是全关系，更名为 `MTHttp.h1_simto_not_total`。**范围**：`HComp` 允许端口标签上的任意状态机，比 HTTP 后端宽得多，`cdlv` 不是现实实现。这一结论**不**说明 Profile v3 无法表达现实 HTTP 实现。
2. **静默步：只有自循环是无条件不可见的。** `MTHttp.stutter_ice` 加入的静默步满足 `None => s' = s`，所以它证明的是静默自循环的不变性。改变状态的静默步可以改变以后的观察（`MTHttp.silent_move_visible`）。一个带改变状态的内部步的组件是否与另一个组件 `ICE`，由端口轨迹是否相等决定（结论 4）。
3. **非空性是独立义务。** `HDom` 只约束环境，与初始状态、执行无关。有一个组件属于定义域，却没有初始状态，被每个 profile 模拟，在任何上下文中都没有轨迹（`MTHttp.dom_not_init`）。另一个组件有初始状态但没有一步（`MTHttp.init_not_exec`）。`MTHttp.HasExec` 推出 `MTHttp.HasInit`（`MTHttp.exec_init`）。HAProxy 实例的登记范围是：有初始状态，单独上下文中有提交一个请求的非空端口轨迹（`MTHttpHap.hap_has_exec`）。
4. **组合性：端口轨迹包含在 `Par` 下保持（MT33–MT35）。** `PCCore.Par` 的一次运行，被观察为 `t`，恰好由三部分组成（`MTPortTrace.par_fintrace`）：左组件在 `fproj t` 上的运行、右组件在端口轨迹 `cproj t` 上的运行，以及 `t` 上逐事件的端口条件 `PortOK`。投影见 `MTPortTrace.par_project`，重建见 `MTPortTrace.par_reconstruct`。因此右组件端口轨迹的包含（相等）提升到任意左组件组合的观察包含（相等）（`MTPortTrace.par_trace_mono`、`MTPortTrace.par_trace_eq`），目标包含不作前提。所需条件见 MT35 一节。条件之一是同步与单独条件必须读端口标签：读内部事件时，结论不成立（`MTPortTrace.raw_sync_breaks`）。
5. **H1 中 `ICE` 恰好是端口轨迹相等（MT36）。** `MTHttpCompose.ice_iff_traceeq`：两个域内组件上下文等价，当且仅当它们单独的端口轨迹集合相等。`ICE` 量化了全部上下文，端口轨迹相等只看各组件自己。
6. **反向义务闭合（MT37）。** 实现与 profile 的端口轨迹相等，推出每个上下文中观察集合相等（`MTHttpCompose.traceeqp_ctx`）。只有反向包含时，也推出每个上下文中的反向包含（`MTHttpCompose.rev_ctx`、`MTHttpCompose.rev_under`）。MT29 留下的前端上下文义务由此闭合，不需要任何模拟关系。
7. **第一个独立的 HTTP 精确实例（MT38）。** 缓冲式后端 `MTHttpBuf.bufC` 的构造是：一个接收队列，一个交付计数，一个输入缓冲区；读取时在缓冲区上运行解析器，并从缓冲区前端删去已消费的字节。它的定义不引用 `BStep`、`CompTrace.Step`、`wire` 或 `avail`（`scripts/mt-indep.py`）。对每个读取器 `mr`：
   - 它与 `BStep mr` 互相模拟（`MTHttpBuf.buf_sim`、`MTHttpBuf.buf_rev_sim`）；
   - 端口轨迹相等（`MTHttpBuf.buf_traceeq`）；
   - 单独上下文和每个前端上下文中观察相等（`MTHttpBuf.buf_ctx`）；
   - 对每个标准安全等价（`MTHttpBuf.buf_seceq`）。

   用 HAProxy 的解析器时，存在一次提交一个请求的非空执行（`MTHttpBuf.buf_hap_exec`）。
8. **环境相对的精确性（MT39）。**
   - `MTHttpCompose.ExactOn` 在固定的端口轨迹环境上比较。环境由前端保证时，它提升到前端上下文（`MTHttpCompose.exacton_front`）。
   - 它不自动推广到更宽的环境（`MTHttpCompose.exacton_not_wider`）。两侧都留在环境内时才能推广（`MTHttpCompose.exacton_wider`）。
   - 空环境让任意一对都 `ExactOn`（`MTHttpCompose.exacton_false`），所以环境必须先于标准固定。
   - 两侧用同一个环境时是等价关系（`MTHttpCompose.eqon_equiv`）；两侧用不同环境时不对称（`MTHttpCompose.eqon2_not_sym`）。
9. **HTTP 表示定理（MT40）。**
   - 端口轨迹相等是 `P3B` 的安全关系（`MTHttpCompose.traceeqp_secrel`）。
   - 域内组件与某个 profile 安全等价，当且仅当它的端口轨迹集合等于某个读取器的端口轨迹集合（`MTHttpCompose.seceq_iff_traceeqp`、`MTHttpCompose.h1_seceq_iff_repr`）。
   - 在这样的「可表示子域」`MTHttpCompose.H1X` 上，Profile v3 后端空间精确可表达（`MTHttpCompose.h1x_expressive`）。它是最大的这种子域：本文只给出逐组件的刻画，一般子域上的最大性定理在 [`mt-v5.md`](mt-v5.md) MT-F11 中证明（`MTHttpCompose.h1x_maximal`）。
10. **完整 H1 没有有效原始表示（MT-F10）。**
    - `MTHttpEff.h1_no_rawrep`：对每个标准，`H1` 都没有 `MTEffective.RawRep`。证明是构造性对角化：`list nat` 经收缩嵌入 `bytes`（`MTHttpEff.dec_enc`），前端参数 `f_early` 取遍全部布尔函数（`MTHttpEff.cantor_retract`）。障碍在上下文里，先于任何实现、profile 或标准。
    - 换到商上也不行：没有从 `list nat` 到组件的函数能触到每个 `ICE` 类（`MTHttpEff.h1_no_class_code`）。
    - 有效子研究域 `MTHttpEff.H1E` 有原始表示（`MTHttpEff.h1e_rawrep`），以保持合法性与观察的嵌入进入 `H1`（`MTHttpEff.h1e_legal_embed`、`MTHttpEff.h1e_obs_embed`），并且每个组件在 `H1` 中与其读取器安全等价（`MTHttpEff.h1e_exact`）。

## MT-F08：模拟关系失败不等于不可表达

`Expressive ≡ ∃R, Total R ∧ SecRel R`。`¬Total SimTo` 只排除了一个 R。修正分三步：

| 结论 | Rocq | 强度 |
| --- | --- | --- |
| `SimTo` 不是全关系 | `MTHttp.h1_simto_not_total`（原 `h1_not_total_expressive`）、`MTHttp.h1_not_total` | 只关于 `SimTo` |
| 观察见证 ⇒ 不过近似 ⇒ 不可表达 | `MTExpressiveness.ObsWitness`、`MTExpressiveness.witness_not_over`、`MTExpressiveness.witness_not_expressive` | 一般研究域，一元上下文 |
| `cdlv` 是 `H1` 的观察见证 | `MTHttp.cdlv_witness`（单独上下文的观察 `[PR (BDlv 5)]`，`MTHttp.no_profile_dlv`） | 对一切读取器 |
| 完整 `H1` 不过近似、不可表达 | `MTHttp.h1_not_overapprox`、`MTHttp.h1_not_expressive` | 对一切标准 |

见证形式要求每个 profile 有一个上下文区分它与 `i`，上下文可以依赖 profile。证明只用 `DomPreserving`、`Total` 与一元上下文中的 `CompOver`，并经 `MTExpressiveness.expressive_over` 推到 `Expressive`。

**范围。** `HComp` 是端口标签上的任意迁移系统，`cdlv` 在什么都没发送时报告交付，没有现实 HTTP 后端会这样做。结论说明研究域定义得太宽，而不说明 Profile v3 表达不了现实实现。合适的研究域由 MT40 给出：`H1X` 是精确可表达的最大子域。

## MT-F09：静默自循环、改变状态的内部步与非空性

| 情形 | 结论 | Rocq |
| --- | --- | --- |
| 静默自循环（`None => s' = s`） | 两种上下文中观察不变，`ICE` | `MTHttp.stutter_alone`、`MTHttp.stutter_front`、`MTHttp.stutter_ice`、`MTHttpCompose.stutter_traceeq` |
| 改变状态的静默步 | 可以改变以后的观察，不 `ICE` | `MTHttp.silent_move_visible` |
| 一般内部步（弱模拟） | `ICE` 当且仅当端口轨迹相等 | `MTHttpCompose.ice_iff_traceeq` |

HAProxy 的 stage 调用（`PCHapImpl.ICall`）改变解析阶段与缓冲区，不是自循环。它对外的影响通过端口轨迹体现：`MTHttpHap.hap_over` 给出端口轨迹包含。是否 `ICE` 于某个 profile 取决于反向包含，见 MT38 一节。

非空性：

| 义务 | 定义 | 与其他义务的关系 |
| --- | --- | --- |
| 角色兼容 `MTHttp.HDom` | 环境沿迁移向后封闭 | 不推出下面两项：`MTHttp.dom_not_init` |
| `MTHttp.HasInit` | 有初始状态 | 不推出执行：`MTHttp.init_not_exec` |
| `MTHttp.HasExec` | 单独上下文中有非空端口轨迹 | 推出 `HasInit`：`MTHttp.exec_init` |

`MTHttp.dom_not_init` 的组件 `cnone` 被每个 profile 模拟，在任何上下文中都没有轨迹（连空轨迹也没有），所以它是一切过近似结论的平凡见证。MT22 中「角色固定避免平凡等价」的说法不成立，已从 `mt-v3.md` 中撤回。实例的登记范围：

| 实例 | `HasInit` | `HasExec` | 内容 |
| --- | --- | --- | --- |
| HAProxy 分阶段 `MTHttpHap.hapC` | 是 | 是，`IEnv` 中 | 提交一个请求的单独运行（`MTHttpHap.hap_has_exec`）；前端上下文中的非空性未单独证明 |
| 缓冲式后端 `MTHttpBuf.bufC hap_full_mr` | 是 | 是 | 同一条读取观察（`MTHttpBuf.buf_hap_exec`） |

## MT31–MT32：端口轨迹与静默闭包

`MTPortTrace.VRun s t s'` 表示：从 `s` 出发、可见端口轨迹为 `t`、结束于 `s'` 的运行。静默步（标签 `None`）可以改变状态。端口轨迹只由组件自身定义，与上下文、profile 无关。`MTPortTrace.fintrace_vrun` 说明它恰好是 `PCCore.FinTrace`。静默闭包 `MTPortTrace.Silent` 是自反传递的（`MTPortTrace.silent_refl`、`MTPortTrace.silent_trans`）。弱可见步 `MTPortTrace.WStep` 是静默步、一个可见步、静默步。运行就是弱可见步的序列（`MTPortTrace.vrun_cons_iff`）。

## MT33–MT35：投影、重建与组合性

设置：左组件的事件全部可见（它的事件就是它的端口事件），右组件有端口标签 `lab`。单独与同步条件按 `PCCore.AloneCR`、`PCCore.SyncCR` 读在标签上。H1 的前端上下文 `CFront f` 正是这种形式（`MTHttpCompose.front_iff`）。profile 一侧也是：`MTHttpCompose.pfront_iff`。

| 定理 | 内容 |
| --- | --- |
| `MTPortTrace.par_project` | `Par` 的运行投影为左组件在 `fproj t` 上的运行、右组件在 `cproj t` 上的运行，`t` 上每个事件满足 `PortOK` |
| `MTPortTrace.par_reconstruct` | 反过来，两侧的运行与 `PortOK` 交织为 `Par` 的运行；右组件的静默步排在它下一个可见步之前，末尾的静默步放在最后 |
| `MTPortTrace.par_fintrace` | `Par` 的观察轨迹集合 = `PortOK` ∧ 左轨迹 ∧ 右端口轨迹 |
| `MTPortTrace.par_trace_mono`、`MTPortTrace.par_trace_eq` | 右组件端口轨迹包含（相等）⇒ 对任意左组件，组合观察包含（相等） |
| `MTHttpCompose.alone_le_ctx`、`MTHttpCompose.traceeq_ctx` | H1 读法：组件端口轨迹包含 ⇒ 每个上下文中观察包含 |

复审要求显式研究的条件：

| 条件 | 本阶段的回答 |
| --- | --- |
| 同步条件是否完全由可见端口事件决定 | 是，并且必要：`AloneCR`、`SyncCR` 只读标签；读内部事件的同步条件下，端口轨迹相同的两个组件组合后不同（`MTPortTrace.raw_sync_breaks`） |
| 静默步是否影响同步能力 | 不影响：静默步永不同步（`SyncCR` 在 `None` 上为假），且总可以单独走（`AloneCR` 在 `None` 上为真）；重建时静默步被调度到下一个可见步之前 |
| 调度限制是否依赖不可见状态 | `Par` 的调度是任意交织，没有读取不可见状态的调度决定；带优先级或公平性的调度不在本结论内 |
| 组件环境假设是否在组合中保持 | 保持：H1 的两种上下文用同一个 `hstepE`（环境限制在组件自己的迁移上），组合不改变它 |
| 有限轨迹语义是否足够 | 对本研究域的观察（有限端口事件序列）足够：死锁、拒绝与发散都不观察（PC07）。若观察拒绝或终止，需要失败语义，结论不直接适用 |

## MT36–MT37：上下文等价与反向迁移

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `MTHttpCompose.ice_iff_traceeq` | `ICE c d` ⇔ 两者在域内且端口轨迹相等 | — |
| `MTHttpCompose.over_ctx` | 实现端口轨迹 ⊆ profile 端口轨迹 ⇒ 每个上下文观察包含 | — |
| `MTHttpCompose.rev_ctx`、`MTHttpCompose.rev_under` | profile 端口轨迹 ⊆ 实现端口轨迹 ⇒ 每个上下文中反向包含 | — |
| `MTHttpCompose.traceeqp_ctx` | `TraceEqP c mr` ⇒ 每个上下文观察相等 | — |

与 MT-II-B 的关系：`MTHttp.simto_over` 用模拟得到过近似，`MTHttpCompose.over_ctx` 只要端口轨迹包含，不需要模拟。MT29 中「前端上下文的反向方向需要 profile 被组件模拟」的说法过强：只需要端口轨迹的反向包含。

## MT38：首个独立的 HTTP 精确实例

| 要求 | 满足情况 |
| --- | --- |
| 实现状态类型与 Profile 状态类型有真实区别 | `MTHttpBuf.bst`（接收队列、交付计数、输入缓冲区、已提交请求、关闭标志）对 `CompTrace.st`（已提交写的线、尾部、两个位置、关闭标志） |
| 实现侧有独立定义的执行转移 | `MTHttpBuf.BBStep`：读取后从缓冲区前端删去消费的字节；定义闭包不含 `PCComp.BStep`、`CompTrace.Step`、`CompTrace.st`、`CompTrace.wire`、`CompTrace.avail`（`scripts/mt-indep.py`） |
| 至少一个非空的请求处理执行 | `MTHttpBuf.buf_hap_exec`（HAProxy 解析器，提交一个请求） |
| 双向观察包含 | `MTHttpBuf.buf_sim`、`MTHttpBuf.buf_rev_sim`、`MTHttpBuf.buf_traceeq` |
| 覆盖哪些上下文 | 全部 H1 上下文：单独，以及每个前端参数 `f` 下的 nginx 参考前端（`MTHttpBuf.buf_ctx`）；对每个标准安全等价（`MTHttpBuf.buf_seceq`） |
| 环境 | 无限制（`henv` 为真），对每个读取器成立 |

不是 idspace，不是候选模型自模拟，也不是只加静默自循环。两者共享的是读取器（解析函数）与端口事件。这就像一个服务器与它的模型共享解析函数：精确性在连接管理这一层，不在解析器这一层。关联关系 `MTHttpBuf.BRel` 的核心是 `skipn s_pos wire = b_buf ++ b_pend`：profile 的「线 + 位置」与实现的「缓冲区 + 队列」描述同一段未消费字节。

**HAProxy 分阶段模型的反向包含仍未证。** 缺的数学义务是：每条 `BStep hap_full_mr` 端口轨迹都是 `PCHapImpl.IStepH` 在 `IEnv` 中的端口轨迹。分开写是：

1. **stage 完备性**：在 `hap_full_mr` 接受的缓冲区上，stage 调用序列能到达 `SFin` 并提交同一个请求；在 `MMore` 上能停在等待阶段；在 `MRej` 上能到达 `SErr`。
2. **环境可达性**：profile 的读取发生时，`IEnv` 中没有 give-up（`hfull` 不触发）。

满足这两条后，由 `MTHttpCompose.traceeqp_ctx` 即得每个上下文中的精确等价。

## MT39：环境相对的精确性

`MTHttpCompose.ExactOn Ev c mr`：对 `Ev` 中的端口轨迹，实现与 profile 同有或同无。`Ev` 是端口轨迹上的谓词，先于标准固定。

| 定理 | 结论 |
| --- | --- |
| `MTHttpCompose.exacton_all` | `Ev` 为全集时就是 `TraceEqP` |
| `MTHttpCompose.exacton_mono` | 缩小环境保持 `ExactOn` |
| `MTHttpCompose.exacton_front` | 前端 `f` 保证 `Ev`（`MTHttpCompose.Guar`：`f` 能参与的每个交织的组件侧轨迹都在 `Ev` 中）时，`CFront f` 中观察相等 |
| `MTHttpCompose.exacton_wider` | 两侧端口轨迹都在 `Ev` 中时，`ExactOn Ev` 推广为 `TraceEqP` |
| `MTHttpCompose.exacton_not_wider` | 不动的组件与任何 profile 在空轨迹上 `ExactOn`，在全部轨迹上都不精确 |
| `MTHttpCompose.exacton_false` | 空环境使任意一对 `ExactOn`：事后选择环境（例如取满足标准的轨迹）不证明任何东西 |
| `MTHttpCompose.eqon_equiv`、`MTHttpCompose.eqon_eqon2` | 组件之间共同环境的 `EqOn` 是等价关系，等于两侧环境相同的 `EqOn2` |
| `MTHttpCompose.eqon2_not_sym` | 两侧环境不同的 `EqOn2` 不对称 |

`Guar` 的限制：组件侧轨迹包含组件自己的输出（交付、读取、关闭），前端不能约束它们，所以有用的 `Ev` 应只约束组件收到的写。H1 中实现的部署环境 `henv` 限制的是实现自己的迁移，profile 一侧没有对应限制。这正是「两侧不同环境」：`MTHttpHap.hap_over` 只在 `IEnv` 中成立，HAProxy 实例若要精确，应在 `ExactOn` 中写明对应的端口轨迹环境。

## MT40：HTTP 表示定理

> 在 H1 中（端口同步条件读在标签上，前端为固定的 nginx 参考组件，有限端口轨迹观察），组件与 Profile v3 后端 profile 的端口轨迹相等，足以给出一切上下文中的精确表达；而且也是必要的。

| 定理 | 内容 |
| --- | --- |
| `MTHttpCompose.traceeqp_secrel` | `TraceEqP` 是安全关系 |
| `MTHttpCompose.seceq_iff_traceeqp` | 域内组件 `SecEq c mr` ⇔ `TraceEqP c mr` |
| `MTHttpCompose.h1_seceq_iff_repr` | 域内组件与某个 profile 安全等价 ⇔ `Representable c` |
| `MTHttpCompose.h1x_expressive` | 可表示子域 `H1X` 上精确可表达 |

模型现状：

| 模型 | 状态 |
| --- | --- |
| 缓冲式后端 `MTHttpBuf.bufC mr`（任意读取器） | 精确，所有上下文，`H1X` 中（`MTHttpBuf.buf_repr`） |
| HAProxy 分阶段 `MTHttpHap.hapC` | 只有过近似（`MTHttpHap.hap_over`），环境 `IEnv`；反向义务见 MT38 |
| `MTHttp.cdlv` | 没有任何 profile 过近似它，不在 `H1X` 中 |
| `MTHttp.cnone` | 被每个 profile 模拟；没有任何轨迹，不与任何 profile 精确（profile 有空轨迹） |

**任意多组件组合还缺什么。** `MTPortTrace.par_trace_eq` 只替换右边一个组件，左组件任意但必须全部可见。要推广到两个可变组件与任意拓扑，还需要：

- 左组件也带端口标签时的对称版本（证明结构相同，需要把 `fproj` 换成左组件的端口投影）；
- 多端口组件的端口划分，并证明各端口的同步条件只读该端口的标签；
- 研究域的逐槽角色兼容条件（MT-O2）。

## MT-F10：有效表示边界

四个问题分开：

| 层次 | 问题 | 完整 `H1` | 有效子域 `H1E` |
| --- | --- | --- | --- |
| 1 | 语义研究域有无表达价值 | 有：`H1X` 上精确可表达（MT40） | 每个组件在 `H1` 中精确（`MTHttpEff.h1e_exact`） |
| 2 | 原始对象有无有效表示 | **没有**：`MTHttpEff.h1_no_rawrep` | 有：`MTHttpEff.h1e_rawrep` |
| 3 | 观察等价类有无有效表示 | **没有**：`MTHttpEff.h1_no_class_code` | 由层次 2 得到 |
| 4 | 有效表示上的安全问题是否可判定 | 不适用 | 未研究：依赖读取器族与标准 |

`h1_no_rawrep` 的证明：

1. `RawRep` 必须触到每个合法上下文 `CFront f`；
2. `f_early : bytes -> bytes -> bool` 取遍全部布尔函数；
3. `MTHttpEff.enc` 把 `list nat` 收缩嵌入 `bytes`（`MTHttpEff.dec_enc`）；
4. 对角函数 `x ↦ negb (early_of (rctx (dec x)) x [])` 不被任何代码触到（`MTHttpEff.cantor_retract`）。

全程构造性，不用排中律、选择或基数库。障碍与 HTTP 安全性无关，在任何 profile 与标准之前。

`h1_no_class_code` 用组件族 `MTHttpEff.cfam P`：端口轨迹 `map BDlv r ++ [BClose]` 出现当且仅当 `P r`（`MTHttpEff.cfam_word`）。所以每个 `list nat` 上的谓词给出一个 `ICE` 类（经 `MTHttpCompose.ice_iff_traceeq`），对角谓词取否定（`MTHttpEff.iff_not`）。这说明「换到商上」也去不掉障碍：问题不只在上下文参数，组件的等价类本身就太多。

两个研究域：

| 研究域 | 用途 | Rocq |
| --- | --- | --- |
| `U_HTTP^sem` = `MTHttp.H1` | 一般执行语义、表达性、组合定理 | MT31–MT40 |
| `U_HTTP^eff` = `MTHttpEff.H1E rf ff Q` | 有效表示与统一可判定性 | `MTHttpEff.h1e_rawrep` |
| 连接 | 恒等嵌入，保持合法性与观察 | `MTHttpEff.h1e_legal_embed`、`MTHttpEff.h1e_obs_embed` |

`H1E` 的组件是代码索引的读取器族 `rf` 上的缓冲式后端，上下文是单独或代码索引的前端族 `ff`。现有 `H1` 的定义没有缩小。

## 对 MT-II-B 文档的更正

- MT22「通过角色固定避免空执行导致的平凡等价」：不成立，见 MT-F09。
- MT27「内部 stage 调用对一切上下文不可见」：只对静默自循环成立；stage 调用改变状态，见 MT-F09。
- MT28、MT30「整个研究域上 Total 不成立，因而不可表达」：原证明只针对 `SimTo`；现在由 `MTHttp.h1_not_expressive` 正式证明，范围见 MT-F08。
- MT29「前端上下文的反向方向需要 profile 被组件的可见步模拟」：只需要端口轨迹的反向包含（`MTHttpCompose.rev_ctx`）。

`mt-v3.md` 的相应位置已改写并指向本文。

## 检查

- `scripts/check-mt.sh`：无 `Admitted`、无公理；基础文件依赖检查（新增的实例文件不被基础文件引用）；全部定理、引理、例子与 Σ 类型定义闭合，新增 `MTHttpEff.h1e_rawrep`；本文与 `mt-v1.md`–`mt-v3.md` 引用的 MT 名字存在。
- `scripts/mt-indep.py`：新增 `MTHttpBuf.BBStep`、`MTHttpBuf.bufC`、`MTHttpBuf.bst` 的定义闭包不含 profile 的迁移、状态、线与计算出的缓冲区。

## 尚未解决的问题

- HAProxy 分阶段模型的反向包含：stage 完备性与 `IEnv` 中的可达性（MT38）。
- 两个可变组件与多端口组件的组合定理（MT40）。
- 有效子域上安全问题的可判定性（MT-F10 层次 4），以及 `EffectiveCQFor H1E R P3 SD`。
- 从 H1 观察到 SD v1.0 载体的映射。
