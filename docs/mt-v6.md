# MT-III-B：HTTP 执行到 SD 语义（MT-F13–MT-F15、MT51–MT60）

MT-III-A（[`mt-v5.md`](mt-v5.md)）把 SD 的正确性拆成三个阶段，并在缓冲式后端上解决了第一阶段：执行层基准 `MTHttpCrit.CommitOK` 在端口观察上充分。本阶段做两件事。

1. 补强 MT-III-A（MT-F13–MT-F15）：
   - 固定 `CommitOK` 中的关系 `Rq`，得到三个具体基准；
   - 把非平凡性分到单个固定模型上；
   - 把提交完整性与边界完整性分开。
2. 研究第二阶段（MT51–MT60）：在缓冲式 HTTP/1.1 后端上，把执行、公共观察与 SD v1.0 的数学对象接起来。要回答三个问题：
   - 这种对应需要哪些额外信息；
   - 在哪些条件下性质可以迁移；
   - 哪些方向不成立。

新增文件：
- `theories/MTSDCarrier.v`：MT51–MT54、MT57，以及读方边界的见证。
- `theories/MTBaseline.v`：MT-F13–MT-F15、MT55、MT56、MT59。

两者都是实例文件，基础文件不依赖它们。`scripts/check-mt.sh` 与 `scripts/mt-indep.py` 已相应扩充。

**不修改任何冻结定义。** SD v1.0、Profile v3、H1 的语义都不变。没有 `Admitted`，没有新的全局公理。

## 结论

1. **`CommitOK` 是模板，现在有三个固定基准（MT-F13）。** `Rq` 选得不同，就是不同的安全问题。三个基准各有规范来源：

   | 基准 | 关系 | 规范来源 |
   | --- | --- | --- |
   | `MTBaseline.CountIntegrity` | `MTBaseline.Rq_count`（恒真） | 不提交多于收到的写（`MTBaseline.count_iff`） |
   | `MTBaseline.CommitCorrespondence` | `MTBaseline.Rq_view`：方法、目标、内容相同 | `ReqFwd.faithful` 的视图，即前端读到并转发的内容 |
   | `MTBaseline.SemanticIntegrity` | `MTBaseline.Rq_sem`：在 `SpRun.req_sim` 下等于写出的请求 | RFC 后端的 `CompTrace.Inv` 实例（`SpFull.spec_full_tr_sp`） |

   HAProxy 自己的关系 `MTBaseline.Rq_hap`（`HapFull.R_hap`，可以丢掉字段）也推出视图对应，但与语义完整性互不蕴含（`MTBaseline.sem_hap_incomparable`，MT-F17 更正：此前写作「介于两者之间」，没有证据）。

   蕴含关系是 语义 ⇒ 视图 ⇒ 计数，HAProxy 关系 ⇒ 视图（`MTBaseline.baseline_chain`、`MTBaseline.commit_mono`）。每一步都是严格的，见证都是可达运行：
   - `MTBaseline.count_not_view`：方法为空的请求，计数成立而视图对应不成立；
   - `MTBaseline.view_not_sem`：版本是 1.0 的请求，视图对应成立而语义完整性不成立。

   独立性审计已扩到固定之后的关系。`scripts/mt-indep.py` 检查四个 `Rq` 与三个命名基准的源码闭包（205 个名字），不含 SD、DA、PES、P3、`MTObservation`、`MTAdequacy` 的定义。之前只审计了模板，模板不引用 SD，并不排除传入一个引用 SD 的 `Rq`。

2. **非平凡性分层（MT-F14）。** `MTHttpCrit.commit_nonvacuous` 改为登记成族级非平凡性：正例是空运行，反例是另一个读取器 `mr0`。本阶段把以下几层分开，都在一个固定模型 `bufC mr` 内陈述：
   - `MTBaseline.HasCommit`：有提交的可达运行；
   - `MTBaseline.GoodCommit`：有提交、并且满足基准的可达运行；
   - `MTBaseline.BadRun`：违反基准的可达运行。

   结果如下：
   - **忠实模型没有反例。** 读取器满足 `faithful_tr` 与 `accept_stable` 时，每个可达运行都满足它自己的关系（`MTSDCarrier.faithful_commit`），所以 `BadRun` 为空（`MTBaseline.faithful_no_bad`）。实例有 RFC profile（`MTBaseline.spec_sem_all`）与 HAProxy 解析器（`MTBaseline.hap_sem_all`）。
   - **真实解析器上有满足基准的提交运行。**
     - `MTBaseline.spec_good_commit`：RFC profile `strict` 从 `ChainRun.w_post` 的字节提交一个请求，满足语义完整性。
     - `MTBaseline.hap_good_commit`：HAProxy 解析器的同一个运行。
     - `MTBaseline.hap_exec_commit`：`MTHttpBuf.buf_hap_exec` 的运行确有提交，并满足 HAProxy 关系。
   - **固定模型内两种判决都有。** 合成的急切读取器 `MTBaseline.mre` 收到任何字节就提交。同一个模型里，有满足语义完整性的提交运行，也有连计数完整性都违反的运行（`MTBaseline.fixed_nontrivial`）。

   真实的忠实实现不必同时出现两种判决。两种判决同时出现，只要求在研究域或合成模型中。

3. **五个性质分开，SD 的位置是精确的（MT-F15）。** 同一个运行上有五个性质：
   - 提交计数；
   - 顺序对应；
   - 请求语义（以上三个是基准）；
   - 边界完整性：载体 `MTSDCarrier.alphaX` 上的 `HopSI`；
   - 归属唯一性：载体上的 `Exclusive`。

   `MTBaseline.classification` 一次给出以下关系：
   - 语义 ⇒ 视图 ⇒ 计数；
   - **SDsafe ⇒ 计数完整性**（`MTBaseline.sdsafe_count`）。来源是一般定理 `MTBaseline.sd_count`：`HopSI` 与 `Exclusive` 把读方消息单射到写方消息，所以读方消息不多于写方消息；
   - **语义完整性推不出 `HopSI`**：读取器 `mrb` 在第一个写的第一个字节后就提交，提交的请求在语义上正确，但第二个读方消息的锚点不在任何写方锚点上（运行 `MTSDCarrier.xb`）；
   - **语义完整性与 `HopSI` 合起来推不出 `Exclusive`**：读取器 `MTBaseline.mrd` 两次读到空消息，两个读方消息共享锚点 0（运行 `MTBaseline.xd`）；
   - **SDsafe 推不出视图对应**：读取器按写的边界提交了一个方法为空的请求（运行 `MTBaseline.xc`）。

   所以在缓冲式 HTTP/1.1 后端上，`SDsafe` 与提交对应、语义完整性互不蕴含；它只推出计数。这不说明 SD 有错：SD 刻画的是边界与归属，请求内容本来就不在 SD 载体里（SD59）。基准没有为了与 SD 一致而修改。

4. **执行与 `CompTrace` 锁步对应（MT52）。** `MTSDCarrier.buf_exec` 证明：缓冲式后端的每个可达运行都有一个 `CompTrace` 执行（`SDMsg.Exec`），两者逐步对应，并且：
   - 终态由 `MTHttpBuf.BRel` 联系；
   - 前端已提交的写，就是运行收到的写；
   - SD 已有的两条记录可以从运行读出：消费终点 `SDMsg.recf` 是 `MTSDCarrier.rf`，消息终点 `SDMsg.recm` 是 `MTSDCarrier.rm`（对任意终点报告 `me`）。

   运行的位置是 `MTSDCarrier.pos`，即已交付字节数减去缓冲长度。

5. **执行级 SD 载体就是 SD 自己的 hop（MT51、MT52）。** `MTSDCarrier.alphaX me x` 由两部分组成：
   - 写方消息：收到的写在字节偏移上的区间（`SDGenericH1.h1_w`、`SDH1.ends`）；
   - 读方消息：运行的记录（`SDGenericH1.h1_r`）。

   `MTSDCarrier.alphaX_h1hop` 证明它等于锁步执行的 `SDTransChain.h1hop`，也就是 SD 分支已经用于执行的那个 hop。

   `MTSDCarrier.SDsafe` 是 `HopSI ∧ Exclusive`，排除 `BoundaryViolation`（`MTSDCarrier.sdsafe_nbv`）。反方向是一个经典步，只证明到双重否定（`MTSDCarrier.nbv_iff`）。

6. **观察只携带写方，不携带读方边界（MT53）。**
   - 写方由观察中的 `BRecv` 决定（`MTSDCarrier.writes_obs`）；
   - 已提交列表由最后一个 `BRead` 决定（`MTSDCarrier.hbeta_got`）；
   - 读方边界不由观察决定：读取器 `mra`、`mrb` 从同样两个 `w_post` 的字节读出同样两个请求，端口轨迹相同，但 `mra` 的载体 SDsafe，`mrb` 的载体违反 `HopSI`（`MTSDCarrier.reader_hidden`）；
   - 因此没有一个观察谓词能对两个读取器的模型同时判定载体的 `HopSI`（`MTSDCarrier.no_obs_decider`）。量词范围（MT-F18）：这是两个模型并集上的统一判定不存在，不是说每个模型内部都没有观察谓词；单模型内部的充分性本文没有研究。两者的一般关系见 [`mt-v7.md`](mt-v7.md)（`MTPropExpr.uniform_iff_union`、`MTPropExpr.per_model_not_uniform`）。

   缺的信息是每次提交的消费偏移（或消息终点）。它来自解析器，不在端口事件里。

7. **读取器合同是观察到载体映射的已证充分条件（MT54、MT57）。** `MTSDCarrier.alphaO` 只从观察取载体：写方取收到的写，读方取前 `length (last_got o)` 个写方区间。

   在合同成立的读取器上，这个映射是正确的。合同有三条：
   - `faithful_tr`；
   - `accept_stable`；
   - 消息终点忠实，即 `SDMsg.MsgFaithful`。从不在接受时关闭的读取器，可以用消费终点，`SDContract.consumption_msgfaithful`。

   在这些读取器上，下面三条同时成立：
   - 运行的载体等于观察的 `alphaO`（`MTSDCarrier.carrier_factor`）；
   - 载体满足 SD 的 `BridgeSafe`，因而 SDsafe（`MTSDCarrier.contract_sdsafe`，复用 `SDTransJoint.h1_bridge`）；
   - 读取器自身关系 `R` 下的提交完整性 `CommitOK (fun q w => R q (qw_full w))` 成立（`MTSDCarrier.faithful_commit`，复用 `CompTrace.trace_safe`）。只有 `R = req_sim`（RFC profile）时它才是固定的语义完整性；HAProxy 得到的是 `Rq_hap`（MT-F17）。

   `MTSDCarrier.noclose_chain` 是三者合起来的形式。

   合同之外，无条件推广不成立。`MTSDCarrier.alphaO_needs_contract` 给出一个可达运行：`alphaO` 判它安全，它的载体却违反 `HopSI`，而它的读取器不忠实（`MTSDCarrier.mrb_not_faithful`）。所以 `alphaO` 不是安全的定义，它的正确性目前只在合同的适用域内得到证明。不能靠选取 `alphaO` 来消除合同这项义务。合同不是已证的必要条件（MT-F16）：没有证明合同外的读取器一律不能分解，某些不满足合同的读取器上 `alphaX` 仍可能等于 `alphaO` 的观察像。另外，完整载体可由观察恢复，强于指定性质可由观察表达：载体分解推出载体上每个性质都观察充分（`MTPropExpr.carrier_to_property`），反方向不成立（`MTPropExpr.property_not_carrier`）。

   `scripts/mt-indep.py` 审计 `alphaX` 与 `alphaO` 的闭包（200 个名字），不含任何基准、`CommitOK`、`GotPrefix`，也不含 SD 的安全谓词（`HopSI`、`StructIntegrity`、`Exclusive`、`Owns`、`SDsafe`）。

8. **良构性与基准的迁移（MT55、MT56）。**
   - `MTBaseline.wf_transfer`：对任意读取器，可达运行的写都在类 `qw_ok` 中，写方终点严格递增，写方消息锚点互异，记录长度与提交数、写数一致。
   - `MTBaseline.count_transport`：计数基准是载体的性质（读方消息数 ≤ 写方消息数）。
   - `MTBaseline.view_not_on_carrier`：视图对应不是载体的性质。两个可达运行的载体相同，判决不同，没有载体上的谓词能对两个模型同时判定（两个模型并集上的统一判定，MT-F18）。它在观察上是充分的（`MTHttpCrit.buf_commit_sufficient`）。在 `MTSufficiency` 的分解里，这是语义基准在第二阶段的信息损失。

9. **受限 H1 正面实例（MT59）。** `MTBaseline.h1_instance` 用 RFC profile `strict` 的读取器 `spec_full_mr strict`，跑一个 `ChainRun.w_post` 的运行。整条链在这个运行上都已贯通：
   - 运行可达，提交一个请求，满足语义完整性；
   - 载体是 `[0,50)` 上的一个写方消息与一个读方消息；
   - 载体等于观察的 `alphaO`；
   - 载体 SDsafe。

   一般定理是 `MTSDCarrier.noclose_chain`，它对所有忠实、稳定、从不在接受时关闭的读取器成立。这个实例说明适用域非空，并且包含真实解析器的运行。

## 已证的方向与未证的方向

| 关系 | 状态 | 依据 |
| --- | --- | --- |
| 执行 → `CompTrace` 执行 | 已证（任意读取器） | `MTSDCarrier.buf_exec` |
| 执行 → SD 载体（`alphaX` = `h1hop`） | 已证（任意读取器） | `MTSDCarrier.alphaX_h1hop` |
| 观察 → SD 载体（`alphaO`） | 合同下已证（充分条件）；无条件推广不成立（一个反例）；合同的必要性未证 | `MTSDCarrier.carrier_factor`、`MTSDCarrier.alphaO_needs_contract` |
| SDsafe ⇒ 计数完整性 | 已证（任意读取器） | `MTBaseline.sdsafe_count` |
| SDsafe ⇒ 视图对应、语义完整性 | 不成立 | `MTBaseline.classification` |
| 语义完整性 ⇒ SDsafe | 不成立 | `MTSDCarrier.reader_hidden` |
| 合同（关系 `R`）⇒ `CommitOK_R` ∧ SDsafe | 已证 | `MTSDCarrier.noclose_chain`、`MTSDCarrier.contract_sdsafe` |
| 合同（`req_sim`，RFC profile）⇒ 语义完整性 | 已证 | `MTBaseline.spec_sem_all` |
| 语义完整性与 HAProxy 关系 | 互不蕴含，二者都推出视图对应 | `MTBaseline.sem_hap_incomparable`、`MTBaseline.baseline_chain` |
| SDsafe ⇒ 合同 | 未证，也不期望成立：合同是读取器的全局性质，SDsafe 只是一个运行的性质 | — |

## 对两个科学问题的回答

- **问题 A（边界完整性）。** 在缓冲式 HTTP/1.1 后端上，SD 的 `HopSI ∧ Exclusive` 就是执行级载体上的边界与归属完整性。载体与 SD 的 `h1hop` 相同，不需要额外假设。观察不含读方边界；已证的观察级判定在读取器合同下成立，合同是充分条件，必要性未证。
- **问题 B（请求完整性）。** SD 不刻画请求内容。SDsafe 只推出计数完整性，推不出顺序对应或语义完整性；语义完整性也推不出 SDsafe。在合同的适用域内（关系取 `req_sim` 时）两者同时成立，这是两个独立的结论，不是等价。

## 复用登记（MT58）

按 PES155 的原则，只有实际进入证明依赖的关系才登记为形式化复用。

| 分支 | 实际进入证明 | 只是架构对应 |
| --- | --- | --- |
| SD | `SDTrans.hop`、`SDTrans.HopSI`、`SDGeneric.Exclusive`、`SDGeneric.WellAnchored`、`SDAudit.BoundaryViolation`、`SDGenericH1.h1_w`、`SDGenericH1.h1_r`、`SDH1.ends`、`SDH1.ends_incr`、`SDMsg.Exec`、`SDMsg.recf`、`SDMsg.recm`、`SDContract.cons_end`、`SDContract.consumption_msgfaithful`、`SDTransChain.h1hop`、`SDTransChain.exec_facts`、`SDTransJoint.h1_bridge`、`SDCorrespondence.incr_mono` | `SDConsolidate` 的请求完整性（`RequestIntegrity`）与 SD 的分层，用于解释问题 B，未进入证明 |
| INV | `CompTrace.trace_safe`、`CompTrace.Inv`（前缀条件） | 其他 INV 不变量 |
| PES | 无 | `Attr`、`GuarE`、`SDSafeSt` 的关系，未进入证明 |
| DA | 无 | `DAuth`、`DToken` 与独立原则，只作为方法论 |
| PS | `PSRealize`（经 `MTSufficiency`） | — |
| MT | `MTSufficiency`、`MTHttpCrit`、`MTHttpBuf`（`BRel` 与步引理） | — |

## 局限

- 只有一个后端模型：缓冲式后端 `bufC`。HAProxy 分阶段模型上没有做这条链。
- 观察级映射只在读取器合同下证明。会在接受时关闭的读取器，消息终点可能报告不出来（`SDContract.msgfaithful_unsatisfiable`）。真实 RFC 读取器的 `MsgFaithful` 只在一个具体运行上验证过，没有一般证明。
- 视图对应与语义完整性不能迁移到 SD 载体。若要在载体上陈述它们，需要给载体加内容，这就改变了 SD v1.0 的定义，本阶段不做。
- 基准的规范来源是现有的 `ReqFwd.faithful` 与 `CompTrace.Inv` 实例；它们是否就是请求完整性的正确规范，仍是人工规范选择。
- 「不引用 SD」是源码闭包审计，不是定理。

## 尚未解决的问题

- 在 HAProxy 分阶段模型与前端上下文中重做 MT52–MT57。
- 给真实 RFC 读取器一个一般的消息终点报告，或者在 `Connection: close` 之外的写类上证明它从不在接受时关闭。
- 带内容的载体扩展与 SD 的请求完整性分层（`SDConsolidate`）的对应：是否存在一个保守扩展，使语义基准可以迁移。
- 多跳链（`SDCore.ChainBoundary`）上的同一分解。

## 复审更正（MT-F16–MT-F18）

本节由 MT-III-B2 加入，详见 [`mt-v7.md`](mt-v7.md)。
- MT-F16：读取器合同是已证的充分条件，合同外只证明了无条件推广不成立，合同的必要性未证；载体可恢复强于性质可表达。
- MT-F17：`MTSDCarrier.faithful_commit` 是关于参数 `R` 的结论 `CommitOK_R`，固定的语义完整性只是 `R = req_sim` 的实例；`Rq_hap` 与 `Rq_sem` 互不蕴含。
- MT-F18：`MTSDCarrier.no_obs_decider` 与 `MTBaseline.view_not_on_carrier` 否定的是跨两个模型的统一谓词，不否定单个模型内部的充分性。
