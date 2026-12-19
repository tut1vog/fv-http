# 闭源实现的 Profile 推断（AA 阶段）

读不到源码时，能否只凭有限的外部可观测行为，形式化地推断实现可能属于哪些 profile，并证明在这些可能的 profile 下哪些安全性质仍然成立？本阶段（AA01–AA09）在 Rocq 里回答这个问题；AB01–AB08 是对 AA 的评审修订，第 8、9 节和各节标注 AB 的部分是修订内容；AC01–AC08（第 11 节）研究 profile 的观察等价与规范化；BB01–BB10（第 13 节）补上关闭语义、计数与下界，并削弱表示前提；BC01–BC10（第 14 节）研究结构假设与覆盖分解；BD01–BD10（第 15 节）研究行为偏序与可判定覆盖；BE01–BE10（第 16 节）研究实现表示与上下近似；BF01–BF10（第 17 节）研究候选与最优近似；BG01–BG10（第 18 节）证明 `meet` 是交集并建立伽罗瓦连接；BH01–BH08（第 19 节）建立语言闭包、把不可辨识性推广到结构化实现空间，并冻结 Profile v1 基线（`docs/profile-v1.md`）；BI 阶段的实现可信证据见 `docs/impl-evidence.md`。按项目决定，这里的「黑盒」全部是本仓库里的模型，不运行任何真实程序。

## 1. 三个问题分开回答

| 问题 | 含义 | 结论 | 定理 |
| --- | --- | --- | --- |
| 可表达性 | 假设空间里有没有一个 profile 能表示这个实现 | 只能被证据**否定**，不能被证据确立 | `Candidates.empty_refutes`；`Limits.finite_observation_insufficient` |
| 可辨识性 | 不同 profile 能否靠外部观察区分 | 只能辨识到观察等价类；不在等价下不变的性质，任何证据都定不下来 | `ObsEquiv.equiv_indistinguishable`、`not_invariant_undetermined` |
| 完备性 | 有限观察是否够用 | 有限假设空间、满足可区分条件时够用（Theorem B）；对不受限制的实现不够用（Theorem A） | `ObsEquiv.finite_identification`；`Limits.finite_observation_insufficient` |

## 2. 候选集合（`theories/Candidates.v`）

证据 `E = [(x1, o1); …; (xn, on)]`，假设空间 `H`，profile 的语义 `sem p x o`（关系，允许非确定）。候选集合

    C(E) = { p ∈ H | ∀ (x, o) ∈ E, sem p x o }

以谓词表示，不压成逐点三值表（`H1Infer.three_valued_loses` 给出三值表会丢信息的具体例子）。

- **AA03 单调**：`cand_app`、`cand_monotone`：证据只会删去候选。
- **AA04 可靠**：`inference_sound`：若 `p ∈ H` 表示实现（`Represents I p`：实现的每个行为都是 `p` 的行为），且证据确实是在实现上观察到的，`p` 永远不会被删去。
- **零候选**：`empty_refutes`：候选集合为空，说明 `H` 表达不了这个实现，或者证据不是真的观察。
- **AA07 不确定下的安全**：`candidate_safety`：对全部候选成立的性质对真实 profile 成立；`PropertyDetermined H E S`：全部候选对 `S` 判断一致；`determined_monotone`、`determined_truth`；`candidate_safety_impl` 经一条传递律把 profile 层的结论推到实现上。
- **AB04 空集与四值判断**：候选为空时 `PropertyDetermined` 空真，对任何性质和它的否定同时成立（`determined_vacuous`）。对外的判断因此分四种（`Judged`）：Confirmed（候选非空，全部满足）、Refuted（候选非空，全部不满足）、Undetermined（有满足的也有不满足的）、Conflict（候选为空）。`judged_unique`：至多一种成立；`DeterminedPlus` 是非空的确定，`judged_determined_plus`、`determined_plus_judged` 是它与 Confirmed/Refuted 的对应；`judged_truth`：在表示前提下，只有 Confirmed 给出真实 profile 满足性质，只有 Refuted 给出不满足，Conflict 不可能出现。

**可信基边界。** 证据只能说明 `Observed(I) ⊆ Behaviour(I)`，安全传递要的是 `Behaviour(I) ⊆ Behaviour(p)`，方向相反。所以 `Represents` 在每条谈到真实实现的定理里都是显式前提，从来不是结论。第 4 节证明了这一步不能由有限证据补上。

## 3. 观察等价与辨识（`theories/ObsEquiv.v`）

确定性语义 `f p x`。`obs_equiv p q := ∀ x, f p x = f q x`。

- **AA05**：`equiv_indistinguishable`：等价的 profile 对任何证据同进同出；`not_invariant_undetermined`：区分两个等价 profile 的性质，任何二者都相容的证据都定不下来。
- **AA06 / Theorem B**：`identification_complete`：用可分离的探针集探测真实 profile，剩下的恰好是它的等价类；`separating_exists`：每对 profile 要么等价、要么有一个区分输入时（`Distinguishable`），有限可分离探针集存在；`finite_identification` 把两者合起来；`invariant_determined`：等价下不变的性质，类辨识出来后即被决定。
- `coarser_equiv`、`compat_coarsen`：粗的观察只会合并等价类，细观察下的证据也是粗观察下的证据。
- **AB07 参数可辨识与行为可辨识**：`BehaviourDetermined H E`：剩余候选在全部输入上行为相同。参数定不下来不等于行为定不下来：语义不读的参数永远定不下来，而行为已经确定（`param_not_behaviour`，一个最小例子）；行为确定后，所有在等价下不变的性质都被决定（`behaviour_determined_invariant`）。第 6 节的两个未定点是**参数**未定，但不是**行为**未定：第 11 节证明它们在全部输入上冗余，Node.js 的候选集合因此是 `param_not_behaviour` 的一个真实 HTTP 实例（`ProfileEquiv.node_param_vs_behaviour`）。

## 4. 有限观察的极限（`theories/Limits.v`，AA08 / Theorem A）

- `finite_observation_insufficient`：输入空间总有新输入、观察至少两个值时，对任何实现和任何有限探针表，都有另一个实现在所有探针上一致、在别处不同。
- `sound_certifier_silent`：一个只看固定探针表观察结果、对所有实现都可靠的认证器，若性质能在任何有限表之外被破坏（`RefutableFresh`），它对任何实现都说「否」。
- **AB07 自适应探测**：探针可以依赖已有回答时结论不变：`run strat n g` 是按策略 `strat` 自适应探测 `n` 次的历史，`run_update`：在策略从没问过的输入上改动实现，历史不变；`adaptive_certifier_silent`、`adaptive_backend_certifier_silent`：自适应、可靠的有限认证器同样不会认证任何后端。
- HTTP 实例：`refutable_gamma_fresh`：组合定理用的后端安全性质 `Refine.gamma W` 对任何非空写出类都是这样的性质；`backend_certifier_silent`：没有任何有限黑盒观察能证明一个后端在 `gamma W` 里。

这就是「推断给出的是假设下的结论」的精确含义：推断在 `Represents` 成立的前提下缩小候选；它本身证明不了 `Represents`。

## 5. HTTP/1.1 观察语义（`theories/Observation.v`，AA01）

`Spec.outcome` 按 lens 投影到五个维度：

| 维度 | 字段 | 内容 |
| --- | --- | --- |
| 接受 / 完成 | `o_verdict` | 接受、拒绝、等待更多（总可见） |
| 状态码 | `o_status` | 拒绝时的状态码 |
| 读法 | `o_req` | 读出的请求 |
| 边界 | `o_rest` | 报文在哪里结束 |
| 连接生命周期 | `o_close` | 是否关闭连接 |

`project_coarsen`：粗 lens 看到的是细 lens 所见的函数。组合定理的后端视图 `ReqFwd.backend` 是又一个投影（`bview_of_frame`、`bview_of_full`）。写出器的「序列化」维度和多报文轨迹不在本文件里：前者属于写出器，后者是一报文观察在 `Stream.stream` 上的迭代，留待后续。

## 6. HTTP/1.1 实例（`theories/H1Infer.v`）

假设空间是全部 `Spec.Profile`（2^24 个），不做枚举；观察取最粗的「是否接受」（`facc`）。关键是单调性：接受对 profile 序向上封闭（`facc_mono`，来自 `Mono.Req_mono`、`Main.spec_accept`、`Main.spec_complete`），所以一个探针在全部 2^24 个 profile 上的接受条件，由最小接受者和最大拒绝者两三次闭合计算定下（`acc_single`、`acc_or`、`acc_and`）。

- `probe_formula`：24 个探针各自的接受条件。22 个是单个决策点；探针 12（start-line 里的裸 CR）是 `lenient_request_line || bare_cr_start`，探针 23（带参数的 gzip）是 `other_codings && comp_params`。
- `h1_cand_iff`：24 个探针之后候选集合的精确刻画：每个点都定下来，除了真实 profile 宽松读 request-line 时的 `bare_cr_start`，和真实 profile 拒绝其他编码时的 `comp_params`。
- `h1_identified`：两种例外都不出现时，在 2^24 个 profile 里唯一确定；`h1_undetermined`：两种例外对这组探针是真的（两个取值都留下）。
- `cand_lens_acc`：任何更细的 lens 给出的候选集合都在这里面，所以上面的辨识结论对每个 lens 都成立。
- `infer`、`infer_exact`：盲推断过程只拿一个接受 oracle（profile 不是它的参数），输出三值摘要。**注意 `infer_exact` 只对形如 `facc t` 的 oracle 成立**，即只在黑盒确实是某个 profile 时保证摘要精确；对假设空间外的 oracle，`infer` 仍然返回一个摘要，不报告冲突。第 8 节的 `infer_r` 修正了这一点。
- `three_valued_loses`：换一组证据就不行：只看到探针 23 被拒时，`lenient` 被排除，但它的每个点都出现在某个候选里。
- **AA07 实例**：`Covers f q`：`q` 接受的每个请求，检查器 `f` 都以同样的边界和读法接受（检查器能看到后端真正执行的东西）。`cand_covered`：证据显示黑盒拒绝冒号前空白时，最宽松的 RFC 请求解析器覆盖全部候选，未定的点不影响结论；`cand_not_covered`：证据里一个区分探针就让全部候选都不被覆盖；`impl_accept_covered`（AB05 前叫 `impl_covered`）：在存在某个 profile 以接受观察表示实现的前提下，**只把接受覆盖**推到实现上，边界和读法没有传过去，因为实现被看成 `bytes -> bool`。完整的分层见第 9 节。

**两个未定点在行为上冗余。** 第 11 节（AC03）证明：request-line 宽松时 `bare_cr_start` 的取值、拒绝其他编码时 `comp_params` 的取值，都不改变任何输入上的 `Req` 推导。所以候选集合里剩下的 profile 在全部输入上行为相同，未定的只是参数。

## 7. 盲测（`theories/InferenceValidation.v`，AA09）

1. **已编目 profile 当黑盒**（HAProxy、HAProxy trusted、Node.js、Tomcat、Envoy、Apache httpd、Go、Pingora）。`catalogue_recovered`：摘要定下的每个点都等于真值（独立检查读 profile，推断过程不读）；`infer_truth`：对所有 profile 的同一结论；`catalogue_unknowns`：

   | 黑盒 | 未定点 | 剩余候选 |
   | --- | --- | --- |
   | HAProxy / HAProxy trusted | `bare_cr_start`、`comp_params` | 4 |
   | Node.js | `bare_cr_start` | 2 |
   | Tomcat、Envoy | `bare_cr_start`、`comp_params` | 4 |
   | Go | `comp_params` | 2 |
   | Apache httpd、Pingora | 无 | 1（`apache_identified`、`pingora_identified`） |

   Node.js 有两个候选，但 `node_covered`：「被最宽松的 RFC 请求解析器覆盖」对全部候选成立；`node_not_hap_covered`：「被 HAProxy 的 profile 覆盖」对全部候选都不成立（探针 11 区分）；`node_ambiguous`：「start-line 接受裸 CR」这一性质定不下来。也就是说，**profile 没有唯一确定，安全性质的判断已经确定**。

2. **不是 profile 的模型当黑盒**：nginx 和 HAProxy 的函数模型（`ReqFwd.be_ngx`、`ReqFwd.be_hap`）。二者都接受两个空格分隔的 request-line，又都拒绝裸 CR 分隔的 request-line，而 RFC 决策点 `lenient_request_line` 把这两种宽松捆在一起，没有 profile 能这样做（`rl_conflict`）。所以 24 个探针就让候选集合为空（`ngx_out_of_space`、`hap_out_of_space`），在精确接受观察下没有 profile 表示这两个模型。AA 版本里，这个冲突只由单独写的证明给出，`infer` 本身对这两个 oracle 仍返回摘要；AB 版本的 `infer_r` 直接返回 `IConflict`（第 8 节）。候选为空说明当前假设空间解释不了证据，本身不推出软件有漏洞。

3. **单侧证据**：如果只要求 profile 接受黑盒接受的东西（`Refine.gamma_accept_subset` 需要的方向），`hap_profile` 与 HAProxy 模型在探针上相容（`hap_upper`）。但单侧证据向上封闭（`upper_mono`、`upper_lenient`），`lenient` 永远是候选，所以它不能从上方约束黑盒；`Covers` 这类结论需要精确观察下的表示。

## 8. 带冲突结果的推断（`theories/InferResult.v`，AB01–AB04）

`infer_r : (bytes -> bool) -> InferenceResult` 返回 `IConflict` 或 `IConsistent summary`。24 个回答之间只有两条跨点约束：探针 4 接受则探针 12 接受，探针 23 接受则探针 11 接受（`obs_consistent`）。以下定理都对**任意 oracle** 成立，不要求它来自某个 profile：

| 定理 | 内容 |
| --- | --- |
| `infer_conflict_iff` | 返回冲突，当且仅当候选集合为空 |
| `infer_consistent_exact` | 返回 `IConsistent s` 时，`s` 精确刻画候选集合 |
| `infer_consistent_nonempty` | 返回 `IConsistent s` 时，`decode s` 是一个候选 |
| `infer_total` | 每个 oracle 都得到两种结果之一，摘要长度 24 |
| `infer_r_profile` | 来自 profile 的 oracle 总是 `IConsistent`，摘要即 `infer` 的结果 |
| `judge_point_correct` | 每个决策点的四值判断（Confirmed / Refuted / Undetermined / Conflict）正确 |

回归（AB03）：`ngx_infer_conflict`、`hap_infer_conflict`：nginx 和 HAProxy 的函数模型由推断过程本身得到 `IConflict`；`catalogue_consistent`：8 个已编目 profile 都得到 `IConsistent`。`combo_realizable`、`combos_consistent`：四个受约束探针的 16 种回答组合里，恰好 9 种能由某个 profile 产生，其余 7 种都是冲突（与评审的独立穷举一致）。这是抽象组合的计数，不是真实软件里的出现频率。

## 9. 覆盖的分层（`theories/Coverage.v`，AB05–AB06）

`H1Infer.Covers f q` 同时说三件事：接受集合包含、边界一致、读法一致。实现层分开定义，实现看成完整的解析结果 `parser := bytes -> outcome`：

| 层 | 定义 | 传到实现需要的表示前提 |
| --- | --- | --- |
| 接受 | `AcceptCoverage` | 接受观察下的表示（`Represents semA`）：`impl_accept_covered` |
| 边界 | `BoundaryCoverage` | 完整结果的表示 `RepresentsFull`（实现只在 `q` 接受处接受，且结果相同）：`impl_semantic_covered` |
| 读法 | `SemanticCoverage` | 同上 |
| 请求流（丢掉关闭标志） | `StreamCoverage` | 由读法层推出（`semantic_stream`），不需要另加前提 |

`semantic_boundary`、`boundary_accept`：每一层推出下一层。`StreamCoverage` 从剩余字节反复解析，关闭连接的消息之后也继续读，所以它是反复解析的性质，不是连接的性质（BB01 之前这一层叫 `TraceCoverage`，名字过强）；带关闭标志的两层见第 13 节。`impl_semantic_covered_cand`：黑盒在探针上的接受被观察到，又有某个接受相同的 profile 完整表示它时，覆盖全部候选的检查器在读法层覆盖它；第 13 节 BB05 把「接受相同」削弱到只在探针上、只要一个方向。

**AB06。** `acceptance_cannot_decide_semantic`：只要 `f` 覆盖 `q` 且 `q` 接受某个输入，就有两个实现，接受行为都与 `q` 处处相同，一个在读法层被覆盖，另一个连边界层都不被覆盖。所以任何接受层的证据、任何接受层的表示前提，都定不下边界层和读法层。`node_acceptance_gap` 是 Node.js profile 与最宽松 RFC 请求解析器的实例。这说明观察能力决定了能传递的性质：接受观察只能传递接受覆盖，边界与读法需要能观察（或假设）完整解析结果。

## 10. 证据等级：行为证据维度 B

L1–L4 和 `docs/assurance.md` 第 5 节的 S/M/I/V/C/R 都以读源码或代码证明为前提，纯行为证据放不进去。这里建议在矩阵里加一列 **B（行为证据）**，与其他维度独立，不直接折算成 L 等级：B3 不比 L2 更可信，二者回答不同的问题。

| 等级 | 含义 | 本阶段的对应 |
| --- | --- | --- |
| B0 | 没有行为证据 | — |
| B1 | 有有限的相容性观察，候选集合没有机器证明 | — |
| B2 | 候选集合的推断正确性经机器证明：真实 profile 不会被删去，零候选可判，推断过程对任意 oracle 报告冲突 | `inference_sound`、`empty_refutes`、`infer_conflict_iff` |
| B3a | 对给定的观察集，候选集合的刻画完备（任意 oracle） | `infer_consistent_exact`、`h1_cand_iff` |
| B3b | 观察集对假设空间辨识完备：剩余候选在全部输入上观察等价 | 对 HTTP/1.1 请求 profile 的接受、分帧与连接序列观察**已达到**（AC07）：`ProfileEquiv.probes_separate`、`cand_iff_equiv`、`cand_behaviour`。`finite_identification` 仍只是一般的存在定理 |
| B4 | 在写明的实现限制下（如状态数上界），有完备的一致性验证证明 | 未达到；`Limits.v` 说明没有这种限制时不可能（包括自适应探测） |

本阶段的结论都是对模型黑盒说的，没有观察任何真实软件，所以表中各项是方法达到的等级，不是任何真实实现的等级。B 等级只说明候选集合可信到什么程度；从候选集合到实现的安全结论还要经过第 9 节的表示前提，观察到哪一层，就最多传递哪一层。

## 11. 观察等价与规范化（`theories/ProfileEquiv.v`，AC01–AC08）

**AC01–AC02 三种观察等价。** `acc_equiv`（接受）、`frame_equiv`（后端视图 `be_spec`：方法、target、内容、剩余字节）、`stream_equiv`（一条连接上的请求序列 `be_stream`）。在 profile 空间里三者重合：`acc_frame`、`acc_iff_frame`、`frame_stream`、`stream_frame`。`stream_equiv` 同样丢掉关闭标志；带关闭标志的分帧、请求序列和连接轨迹见第 13 节 BB02–BB03。原因是两个 profile 都接受时读法和边界相同（`Ambiguity.req_unique`），所以接受相同就推出分帧相同。对任意实现这不成立（第 9 节 `acceptance_cannot_decide_semantic`），差别正在于 profile 空间本身的结构。完整结果里的拒绝状态码这里没有用到；关闭标志由 BB02 补上。

**AC03 两个未定参数在全部输入上冗余。**

| 定理 | 内容 | 原因 |
| --- | --- | --- |
| `bcs_req`、`bcs_redundant` | `lenient_request_line` 为真时，`bare_cr_start` 的取值不改变任何 `Req` 推导 | 宽松的 request-line 本来就把裸 CR 当空白读（`ReqLine_uncr`：CR 换成 SP 前后读出同一个 request-line）；PStart 位置别处没有裸 CR 能起作用 |
| `cp_req`、`cp_redundant` | `other_codings` 为假时，`comp_params` 的取值不改变任何 `Req` 推导 | 带参数的压缩编码要求编码列表不只是 `chunked`，而那时已经被 `other_codings` 拒绝（`comp_param_chunked`） |

证明靠一组同余引理（`Fields_congr`、`Chunked_congr`、`Body_congr`、`Framing_congr`、`ReqBody_congr`、`ReqLine_congr`、`target_ok_congr`）：每个关系只通过列出的决策点读 profile。

**AC04–AC06 规范形。** `norm` 把两个冗余点清成 `false`。`norm_equiv`：规范化保持行为；`norm_idem`：幂等；`equiv_iff_norm`：两个 profile 等价当且仅当规范形相同，所以规范形恰好代表等价类；`norm_fixed`：规范形就是满足「宽松 request-line 则 `bare_cr_start` 为假」和「拒绝其他编码则 `comp_params` 为假」的 profile，共 3 × 3 × 2^20 = 9,437,184 个。这就是接受（也是分帧、连接序列）观察下的等价类数。这个数在 AC 只是由结构推出的计数，BB06 在 Rocq 里证明了它（`ClassCount.classes_count`）。

**AC07 探针集辨识完备。** `probes_separate`：两个 profile 等价，当且仅当它们对 24 个探针的回答相同；`cand_iff_equiv`：探测任何 profile 后的候选集合恰好是它的等价类；`cand_behaviour`：剩余候选的行为总是确定的。这把第 10 节的 B3b 升级为已达到（对这三种观察）。

**AC08 等价类内不变的性质。** `covers_invariant`、`inspector_invariant`：`Covers f q` 对后端一侧和检查器一侧都在等价类内不变；`backend_invariant`：只逐点读后端视图的性质都不变，`pointwise_gamma`、`pointwise_nosmuggle` 说明 `Refine.gamma W` 和 `Refine.NoSmuggle F` 属于这类；`property_verdict_transfer`（原名 `property_decided`，名字过强，BB04 改名）：任何不变性质，对任何真实 profile `t`，`S t` 成立时判断是 Confirmed，不成立时是 Refuted。它传递判断，不计算判断：Confirmed 与 Refuted 二者必居其一，正好等价于 `S t ∨ ¬S t`，见第 13 节 BB04。

## 13. 补齐辨识理论与削弱可信假设（BB01–BB10）

**BB01 三层带关闭语义的覆盖（`theories/CloseCoverage.v`）。**

| 层 | 定义 | 含义 |
| --- | --- | --- |
| 请求流 | `Coverage.StreamCoverage` | 丢掉关闭标志，从剩余字节反复解析 |
| 带关闭的请求序列 | `CloseAwareCoverage` | `CompStream.mstream`：关闭连接的消息之后停止读 |
| 连接轨迹 | `TraceCoverage` | `TraceRefine.RefinesClose`：CompTrace.v 的事件系统（写、中止、投递、读、关闭） |

消息层前提 `SemanticCloseCoverage`：实现接受时，检查器在同一边界接受，读法相同（`req_sim`），并且检查器只在实现也关闭时关闭。`semantic_close_aware`：它推出带关闭的请求序列覆盖；`semantic_close_iff_trace`：它与连接轨迹覆盖等价；`trace_covered_safe`：被轨迹覆盖的实现在每个可达状态都满足 CompTrace.v 的轨迹不变式（后端请求是前端写入的前缀、边界不变式、中止规则），对转发写入成立。`forget_separates`：把 strict profile 的关闭标志强制关掉得到的解析器，读法层和请求流层都被 strict 覆盖，带关闭的两层都不被覆盖（具体输入是两个连在一起的 HTTP/1.0 请求）。这是 `TraceRefine.close_matters` 在覆盖层的对应。

**BB02 接受等价保留关闭标志。** `acc_cframe`、`acc_iff_cframe`：带关闭标志的后端视图 `cframe`（方法、target、内容、剩余字节、关闭标志）在 profile 空间里与接受等价重合，依据是 `CloseExec.spec_close_agree`；`acc_cstream`：带关闭的请求序列逐条 `req_sim`。

**BB03 接受等价就是连接轨迹的互相精化。** `acc_iff_trace`：`acc_equiv p q` 当且仅当两个方向都有 `RefinesClose`（关闭标志保留）；`equiv_trace_refines`：`p` 的连接系统的每次运行，都有 `q` 的系统的对应运行（`TraceRefine.trace_refines`，反过来同样成立）；`equiv_trace_safe`：轨迹不变式跨等价传递；`cand_trace`：24 个探针留下的每个候选与真实 profile 的连接轨迹互相精化。所以第 11 节的等价链延伸为：接受 = 分帧 = 请求流 = 带关闭分帧 = 带关闭请求序列 = 连接轨迹互相精化 = 规范形相同。

**BB04 不变、确定、可判定（`theories/PropertyVerdict.v`）。**

| 概念 | 陈述 | 状态 |
| --- | --- | --- |
| 不变 | 性质在等价类内不变（`ClassInvariant`） | `covers_invariant`、`backend_invariant` 等 |
| 确定 | 候选对性质意见一致（`DeterminedPlus`） | `invariant_determined_plus`；不会是 Undetermined（`invariant_not_undetermined`），不会冲突（`invariant_not_conflict`） |
| 可判定 | 能给出 Confirmed 或 Refuted | `verdict_iff_decidable`：恰好等价于 `S t ∨ ¬S t`；有布尔判定函数时由 `decide_verdict` 计算 |

`verdict_of_backend`、`verdict_of_faithful`、`verdict_of_no_smuggle`：对 `Refine.gamma W` 和 `Refine.NoSmuggle F`，判断二选一等价于这两个性质在真实后端上的排中律；它们对所有写入、所有输入量化，本仓库没有给出它们在 profile 上的判定过程，所以对它们只能说「确定」，不能说「可判定」。`decide_verdict sb o`：对任意 oracle `o`（任何黑盒在 24 个探针上的回答），候选为空时给 Conflict，否则把布尔判定 `sb` 用在一个候选（`decode`）上；`decide_verdict_any`：对任意 oracle，它的结果就是 `Judged` 给出的判断（`box_cands_equiv`：同一 oracle 的候选彼此等价）；`decide_verdict_correct`：对 profile `t` 的 oracle，结果是 Confirmed 当且仅当 `S t`。

**BB05 表示前提只需在探针上（`theories/Coverage.v`）。** `RepresentsFull I q` 已经在全部输入上给出一个方向（实现接受处 `q` 接受）。原定理另要求全部输入上接受相同，但证明只用它把 `q` 留在候选集合里，所以只需要另一个方向、只在探针上：`ProbeFaithful I q`（探针上 `q` 接受则实现接受）。`impl_semantic_covered_probes` 用这个较弱前提得到同样结论；`global_probe_faithful`：旧前提推出新前提；`probe_premise_strictly_weaker`：在任何一个未观察、`q` 接受的输入上拒绝的实现满足新前提而不满足旧前提。实现因资源限制、配置限制或不支持的特性在未观察输入上多拒绝，不再破坏这条定理。

**BB06 等价类的精确个数（`theories/ClassCount.v`）。** `nf_list` 显式列出全部规范形；`nf_list_nodup`、`nf_list_iff`（恰好是 `norm` 的不动点）、`nf_list_length`（3 · 3 · 2^20）、`nf_list_count`（用二进制算出 9,437,184）；`classes_count`：每个 profile 恰好与表中一个元素等价。由 BB02–BB03，这也是带关闭分帧和连接轨迹观察下的类数。各类的大小（1、2、4 个 profile 各 4,194,304、4,194,304、1,048,576 类）由同样的结构得到，没有单独形式化。

**BB07 至少需要 24 个布尔观察。** 因为 2^23 = 8,388,608 < 9,437,184。`fixed_lower_bound`：任意 `k` 个固定的布尔问题（任意 `Profile -> bool`，不限于黑盒探针），若回答相同就推出接受等价，则 `k ≥ 24`；`adaptive_lower_bound`：任意决策树，每个节点问一个布尔问题、下一个问题可以依赖前面的回答，若叶子定得下等价类，则深度 ≥ 24；`probes_optimal`：24 个探针达到这个下界。所以在逐位回答、要求精确区分全部等价类的条件下，现有探针集在最坏情况下是最优的，自适应也降不到 23。

**BB08–BB09 两个极端之间（`theories/ParserSpace.v`）。**

| 空间 | 接受相同能定下什么 | 定理 |
| --- | --- | --- |
| 任意函数 | 什么都定不下 | `Coverage.acceptance_cannot_decide_semantic` |
| 结构约束：剩余是后缀、接受必消耗输入、接受与拒绝在追加输入后保持（`WellFormed`） | 仍定不下边界 | `wellformed_cannot_decide_boundary` |
| 逐点可表示：每个被接受的输入上，行为与某个 profile 相同，profile 可随输入变（`PointwiseRep`） | 边界、关闭标志、读法全部定下 | `pointwise_agree`、`pointwise_acc_frame` |
| 单个 profile 完整表示（`RepresentsFull`） | 同上 | `represents_pointwise` 把它归入上一行 |
| RFC profile 空间 | 同上，且有限探针辨识完备 | 第 11 节，BB06–BB07 |

`spec_progress`、`spec_stable`：profile 满足消耗与保持两条结构约束（后缀约束由 BC01 补上）。`wellformed_cannot_decide_boundary`：两个满足全部三条约束的解析器，处处接受相同，读到同一个请求、同一个关闭标志，但一个消耗 1 字节、一个消耗 2 字节。`accept_lifts`、`accept_lifts_trace`：逐点可表示的实现，只要被 profile 检查器接受覆盖，就被带关闭的读法层覆盖，从而被连接轨迹覆盖。`wellformed_not_pointwise`：上面的两个结构良好的解析器不可能都逐点可表示。所以在这两个条件里，能把接受证据向上传递的是逐点可表示，而不是这三条结构约束；它比「与某个 profile 完全等价」弱得多，profile 可以随输入变化。逐点可表示只是充分条件；BC07 给出充要条件。

**BB10 表示前提表。** 每种结论需要的前提列在 `docs/assurance.md` 第 7 节的表里（BC10 改写，区分充分、必要与充要）。

## 14. 结构假设与覆盖分解（BC01–BC10）

**BC01、BC04 profile 的结构（`theories/SpecStructure.v`）。** `spec_suffix`：剩余字节是输入的后缀；`spec_cps`：被消耗的前缀单独送进解析器，得到同一个请求、同一个关闭标志、剩余为空，即 profile 的解析结果（外延语义）不依赖被消耗前缀之后的字节。这是关于 `spec` 这个函数的结论，不说明某个具体程序运行时没有读取后面的字节：一个实现可能读了再丢掉，执行层面的读取范围需要另外的实现层证明。核心是 `Req_frame`：`Req p` 在 `u ++ y` 上剩下 `v ++ y` 的推导，就是在 `u` 上剩下 `v` 的推导；每次读行都停在被消耗部分里的 LF 上（`next_line_cut`），Content-Length 的内容按长度数，不靠后面的字节定界。`PrefixSufficient.spec_wellformed`、`spec_wellformed_plus`：每个 profile 满足下面全部四条约束。

**BC02 消耗前缀充分性（`theories/PrefixSufficient.v`）。** `ConsumedPrefixSufficient I`：`I x` 接受、`x = u ++ rest` 时，`I u` 以同一请求、同一关闭标志接受且剩余为空。它与 `Stable` 互相独立：`take1` 稳定但不满足它（`take1_not_cps`，需要两个字节才接受却只消耗一个），`stub` 满足它但不稳定（`stub_not_stable`）。

**BC03 接受相同推出边界相同。** `cps_boundary`：两个满足 `Suffix`、`Stable`、`ConsumedPrefixSufficient` 的解析器，若处处接受相同，则在两者都接受的输入上边界相同（不需要 `Progress`）。证明正是评审给出的论证：消耗较少的一方单独接受它的前缀，另一方于是也接受这个前缀，稳定性使它在原输入上停在这个前缀之后，所以不会消耗更多。结论与 HTTP 无关。`profile_boundary`：对 profile 由此重新得到「接受等价推出边界相同」，不经过 `Ambiguity.req_unique`。

**BC05 边界之外定不下。** `boundary_not_reading`、`boundary_not_close`：两个满足全部四条约束的解析器，接受处处相同、边界处处相同，读到的请求可以不 `req_sim`，关闭标志可以不同。所以结构约束最多定到边界。

**BC06–BC08 覆盖分解（`theories/CoverDecomp.v`）。**

  SemanticCloseCoverage I f  ⟺  SemanticCloseCoverage I lenient ∧ AcceptCoverage I f

`cover_decomp`；`decomp_le` 对任何 `f ≤ g` 成立，`lenient` 是 profile 序的最大元。证明按评审的思路：正向用 `CloseExec.stricter_close_eq` 把覆盖从 `f` 传到 `lenient`，反向用 `spec_close_agree` 和 `req_sim_trans`。前一半与 `f` 无关，可以在不同检查器之间复用，而且对每个 `f` 都是必要的，所以它恰好是接受覆盖缺的那部分。`trace_decomp`：连接轨迹层同样分解；`close_aware_of_decomp`：两半合起来给出带关闭的请求序列覆盖和轨迹覆盖。`pointwise_close_lenient`（BC06）：逐点可表示推出前一半。`SemanticCloseCoverage I lenient` 仍是关于实现的全局假设，有限观察确立不了它（`Limits.backend_certifier_silent` 的论证同样适用）。

**BC09 强弱与独立。**

| 关系 | 定理 |
| --- | --- |
| 逐点可表示 ⇒ 通用部分 `SemanticCloseCoverage I lenient` | `pointwise_close_lenient` |
| 反过来不成立：比 `lenient` 更常关闭的解析器有通用部分，却不逐点可表示 | `pointwise_strictly_stronger` |
| 四条结构约束 ⇏ 逐点可表示（同一个更常关闭的解析器） | `force_close_wellformed`、`wellformed_plus_not_pointwise` |
| 逐点可表示 ⇏ 稳定性：拒绝一个前缀被 `lenient` 接受的输入 | `refuse_pointwise_not_stable` |

所以逐点可表示与结构约束是两条独立的轴，不能排成一条强弱链；结构约束定到边界（BC03），通用部分加接受覆盖定到读法、关闭和轨迹（BC07）。

| 实现空间 | 接受相同能定边界 | 能定读法 | 能定关闭 |
| --- | --- | --- | --- |
| 任意函数 | 否（`acceptance_cannot_decide_semantic`） | 否 | 否 |
| `WellFormed` | 否（`wellformed_cannot_decide_boundary`） | 否 | 否 |
| `WellFormed` + 消耗前缀充分 | 是（`cps_boundary`） | 否（`boundary_not_reading`） | 否（`boundary_not_close`） |
| `PointwiseRep` | 是（`pointwise_agree`） | 是，按 `req_sim` | 是 |
| RFC profile 空间 | 是 | 是，按 `req_sim` | 是 |

**BC10** 见 `docs/assurance.md` 第 7 节的表。

## 15. 行为偏序与可判定覆盖（`theories/BehaviourOrder.v`，BD01–BD10）

**BD01–BD03 代表元。** `accept_le p q`：`p` 接受的输入 `q` 都接受；`obs_leq p q`：24 个探针回答逐位蕴含。`canon p` 直接取探针回答 `pform k p` 作决策点。`canon_equiv`：保持接受；`canon_idem`：幂等；`canon_iff`：`canon` 相同当且仅当接受等价；`canon_norm`：与 `norm` 表示同一组等价类；`canonical_iff`：不动点恰好是满足「`lenient_request_line` 推出 `bare_cr_start`」和「`comp_params` 推出 `other_codings`」的 profile。`norm` 把冗余点清成 `false`，`canon` 把它们设成与观察一致的值，所以前者给出唯一代表，后者的代表与观察偏序一致。

**BD04 观察偏序就是全局接受包含。** `accept_le_iff_obs`：`accept_le p q ⟺ obs_leq p q`。反方向是限制到探针；正方向先在 `canon` 上把观察偏序读成 `profile_le`（`le_of_fld`），再由 `facc_mono` 推到全部输入。所以 24 个探针不仅辨识等价类，还完整表示等价类之间的包含关系。

**BD05 反对称。** `accept_le_antisym`：双向包含即接受等价；`canonical_antisym`：在代表元上就是相等。

**BD06 序同构。** `encode`、`decode` 在代表元与三元组（20 位布尔向量，两条三元链）之间来回。`order_iso`：二者互逆，且 `accept_le` 恰好对应逐分量的序 `tle`；`class_order`：任意两个 profile 的序都由它们代表元的编码读出。所以商空间按序同构于 2^20 × 3 × 3。两条三元链是 (`lenient_request_line`, `bare_cr_start`) ∈ {(F,F) < (F,T) < (T,T)} 和 (`other_codings`, `comp_params`) ∈ {(F,F) < (T,F) < (T,T)}。

**BD07 格。** `join`、`meet` 在代表元上逐位取或、取与。`join_ub_l`、`join_ub_r`、`join_least`：最小上界；`meet_lb_l`、`meet_lb_r`、`meet_greatest`：最大下界；`top_max`、`bot_min`：最大元与最小元，`lenient_top`、`strict_bot`：它们分别与 `lenient`、`strict` 等价；`join_meet_distr`、`meet_join_distr`：两条分配律（作为代表元的等式）。

**BD08 profile 之间的覆盖。** `profile_cover_iff`：对两个 profile，接受包含、探针逐位序、`AcceptCoverage (spec p) q`、`SemanticCloseCoverage (spec p) q`、`TraceCoverage (spec p) q`、`Covers q p` 是同一个关系，并推出带关闭的请求序列覆盖。通用部分由 `spec_pointwise` 和 `pointwise_close_lenient` 自动满足，所以在 profile 之间只剩接受包含。

**BD09 判定。** `obs_leb`：24 次比较；`obs_leb_spec`：它判定 `accept_le`；`accept_le_dec`：构造性的可判定性。`cover_verdict q o`：用 `PropertyVerdict.decide_verdict` 和 `obs_leb` 判断「黑盒（若在 profile 空间内）的连接轨迹被检查器 `q` 覆盖」；`cover_verdict_any`：对任意 oracle 给出的就是 `Judged` 的判断，候选为空时是 Conflict；`cover_verdict_correct`：对 profile `t` 的 oracle，Confirmed 当且仅当 `TraceCoverage (spec t) q`。这是 BB04 判定框架的第一个非平凡可执行实例。

**BD10 适用范围（BE01 修正）。** 上面的判定都在模型内部：比较的是两个 profile。用到闭源实现 `I` 上，Confirmed 要传递成「`I` 的连接轨迹被 `q` 覆盖」，需要同时满足两个条件：

1. 通用语义覆盖 `SemanticCloseCoverage I lenient`（第 14 节，关于读法与关闭标志）；
2. 接受上界 `UpperRepresented I`：某个与 `I` 的探针回答一致的候选 profile 接受 `I` 接受的全部输入（关于未观察输入上的接受）。

两个条件互相独立，它们一起是充分条件。从对任意实现、任意目标都成立的统一传递定理里去掉任意一个，定理就不再成立（第 16 节 `upper_needed`、`generic_needed`）；对某个固定目标它们不必要，对「所有目标的 Confirmed 都可靠」在候选非空时充要（第 17 节 BF01、BF06）。有限观察都确立不了它们（`Limits.backend_certifier_silent`）。Refuted 与 Conflict 不需要它们（`refuted_sound_any`、`conflict_sound_any`）。

## 16. 实现表示与上下近似（`theories/Approximation.v`，BE01–BE10）

记 `oracle_of I x = acc (I x)`，`TraceProp q p = TraceCoverage (spec p) q`。

**BE01–BE02 Confirmed 向实现传递。** `UpperRepresented I`：存在 `p ∈ Cand(E_box (oracle_of I))` 且 `AcceptCoverage I p`。`impl_trace_of_confirmed`：通用部分、上界表示和 `TraceProp q` 的 Confirmed 一起推出 `TraceCoverage I q`；`impl_trace_of_verdict` 是用可执行的 `cover_verdict` 的版本。证明是：Confirmed 给出上界 `p` 满足 `accept_le p q`（`profile_cover_iff`），于是 `AcceptCoverage I q`，再由 `trace_decomp` 与通用部分合成。两个前提都不能去掉：

- `upper_needed`：`extra` 在探针上与 `strict` 一致、只在探针外的一个输入 `jreq`（裸 LF 请求行加折叠头）上像 `lenient` 一样接受。它满足通用部分，探针证据给出 Confirmed（检查器 `strict`），但没有上界表示，也不被 `strict` 覆盖。
- `generic_needed`：`forget strict`（接受与 `strict` 相同，关闭标志一律清掉）有上界表示，也得到 Confirmed，但通用部分不成立，连接轨迹也不被覆盖。

**BE03 确认与反驳不对称。** 纯逻辑层（Section `Asymmetry`）：对全称性质 `∀y, R y (g y)`，`universal_refuted_by_witness`：观察集上一个反例否定所有与观察一致的 `g`；`universal_never_confirmed`：只要有一个未观察输入 `x` 和一个使 `R x o` 不成立的输出 `o`，就有与观察一致但性质不成立的 `g`。HTTP 实例：`refuted_sound_any`：覆盖判定 Refuted 时，对任意实现都有一个探针 `I` 接受而 `q` 拒绝，所以 `I` 既不接受覆盖也不轨迹覆盖，不需要任何表示前提；`conflict_sound_any`：Conflict 时没有 profile 与 `I` 的探针回答一致；`no_finite_confirmation`：任何实现都有一个探针回答相同、却不被 `strict` 接受覆盖的实现。

**BE04 带关闭的请求序列覆盖。** `close_aware_accept`：`CloseAwareCoverage I f` 推出 `AcceptCoverage I f`（取 fuel 1）；`close_aware_iff`：对 profile，`accept_le p q ⟺ CloseAwareCoverage (spec p) q`。于是第 15 节的等价链补上了这一环。

**BE05–BE06 上下近似。** `Upper I p := AcceptCoverage I p`（`p` 是 `I` 接受集合的上界），`Lower I p`：`p` 接受的 `I` 都接受。`upper_exists_iff`：有上界当且仅当 `lenient` 是上界；`lower_exists_iff`：有下界当且仅当 `strict` 是下界。`upper_le`、`lower_le`：上界向上封闭、下界向下封闭。

**BE07 格运算与集合运算。** `join_union_incl`：`join` 至少接受并集；`meet_inter_incl`：`meet` 至多接受交集。`join_not_union`：两个单点 profile `only0`、`only6`（只开 `fld 0` 或 `fld 6`）都拒绝 `jreq`，它们的 `join` 接受，所以 `join` 严格大于并集。`meet` 是否等于交集由第 18 节 BG07 解决（是）：`upper_meet_closed_iff` 证明它恰好等价于「对任意实现，上界在 `meet` 下封闭」。

**BE08 最优近似。** `lower_join_closed_iff`：下界在 `join` 下封闭当且仅当 `join` 等于并集，而 `join_not_union` 说明不是；`no_greatest_lower`：接受集合恰为 `only0 ∪ only6` 的实现以二者为下界，却没有同时大于二者的下界，所以最大下近似一般不存在。`least_upper_unique`：最小上近似在接受等价下唯一；`least_upper_exists`：上界可判定且在 `meet` 下封闭时最小上近似存在（取 9,437,184 个规范形中全部上界的 `meet`）；`upper_dec_profile`：实现本身是 profile 时上界由 `accept_le_dec` 判定。

**BE09 单调性质的传递。** `DownClosed S`：接受集合变小保持 `S`；`UpClosed S`：变大保持。`down_transfer`：上界满足向下封闭的性质则实现也满足；`up_transfer`：下界满足向上封闭的性质则实现也满足。实例：`upper_cover`：上界被 `q` 覆盖（`obs_leb p q`）推出实现接受覆盖，加上通用部分推出轨迹覆盖；`lower_serves`：下界在 `q` 之上推出 `q` 接受的请求实现都接受；`sandwich_exact`：`Lower I pL`、`Upper I pU` 且 `pU ≤ pL` 时 `I` 与 `pU` 接受相同。

**BE10 可信假设矩阵。** 见 [`docs/assurance.md`](assurance.md) 第 7 节。BF01 起按上界、下界是否存在两个独立维度分四种情形（双侧近似、仅上近似、仅下近似、无 profile 上下界），双侧近似内部再分精确表示、严格夹逼、有界但无最优近似。

## 17. 候选与最优近似（`theories/BestApprox.v`，BF01–BF10）

**BF01 必要性的量化范围。** BE02 的两个前提一起是充分条件；`upper_needed`、`generic_needed` 说明的是：对任意实现、任意目标的统一传递定理，去掉任何一个就不成立。对固定目标不必要：`fixed_target_not_necessary`：`extra` 被 `lenient` 轨迹覆盖（通用部分就够），却没有上界表示。BE10 的矩阵改成上界、下界两个独立维度（见 `docs/assurance.md` 第 7 节）。

**BF02 定义。** `GreatestLower I g`：`g` 是下界，且大于所有下界；`LowerRepresented I`：某个候选是下界。与 `LeastUpper`、`UpperRepresented` 对称。

**BF03–BF04 候选就是最优近似。** `candidate_upper_is_least`：候选 `p` 若是上界，就是最小上近似。证明只用 BD04：任一上界 `q` 在探针上不小于 `I` 的回答，也就是不小于 `p` 的探针回答，由 `accept_le_iff_obs` 得 `accept_le p q`。不需要枚举规范形，也不需要 `meet` 等于交集。`upper_represented_has_least` 是推论。对称地，`candidate_lower_is_greatest`：候选若是下界，就是最大下近似；`lower_represented_has_greatest`；`greatest_lower_unique`。这与 `no_greatest_lower` 不矛盾：那里的两个下界都不是候选。

**BF05 精确表示。** `candidates_equiv`：同一观察下的候选两两接受等价。`exact_iff_two_sided`：存在一个候选与 `I` 接受完全相同，当且仅当 `I` 既有上界表示又有下界表示。

| 候选附加条件 | 结论 | 定理 |
| --- | --- | --- |
| 候选是上界 | 最小上近似 | `candidate_upper_is_least` |
| 候选是下界 | 最大下近似 | `candidate_lower_is_greatest` |
| 候选同时是上下界 | 精确接受表示 | `exact_iff_two_sided` |
| 都不是 | 只说明与有限观察相容 | — |

**BF06 统一传递的充要条件。** `SoundPlus I`：对每个目标 `q`，`TraceProp q` 的 Confirmed 都推出 `TraceCoverage I q`。`sound_plus_iff`：候选非空时，`SoundPlus I ⟺ SemanticCloseCoverage I lenient ∧ UpperRepresented I`。反方向取一个候选 `p` 作目标：所有候选与 `p` 接受等价，所以 Confirmed，于是 `TraceCoverage I p`，再由 `trace_decomp` 拆成通用部分和 `AcceptCoverage I p`。`sound_plus_conflict`：候选为空时 `SoundPlus I` 空真而上界表示不成立，所以候选非空这个前提不能去掉。

**BF07 `meet` 与交集。** 证明了在 24 个探针上 `meet` 恰是交集、`join` 恰是并集（`meet_inter_probes`、`join_union_probes`）；全局上 `join` 严格大于并集（`join_not_union`）。全局的 `meet` 等于交集在第 18 节 BG07 证明。

**BF08 最小上近似的存在条件。** 构造逻辑下有两条路：有上界表示时直接取候选（BF03，不需要可判定性或 `meet` 封闭）；一般情形用 BE08 的 `least_upper_exists`（有上界、上界对 `meet` 封闭、上界可判定）。`minimal_least_of_meet_closed`：上界对 `meet` 封闭时，极小上近似就是最小上近似。在显式的排中律假设下（作为定理的前提，不是公理）：`classical_minimal_upper`：有上界就有极小上近似；`classical_least_upper`：再加上 `meet` 封闭就有最小上近似。所以即使将来证明 `meet` 等于交集，也只是去掉「`meet` 封闭」这个前提；在构造逻辑下，存在性与可判定性仍要单独处理。

**BF09 极小上近似与极大下近似。** `MinimalUpper`、`MaximalLower`；`classical_maximal_lower`：排中律下有下界就有极大下近似。`maximal_lower_not_unique`：`no_greatest_lower` 的实现 `I01` 以 `only0`、`only6` 为两个互不可比的极大下近似（`only0_maximal`、`only6_maximal`），所以下近似可能要保留多个极大元。度量 `weight`（探针回答为 `true` 的个数）沿严格包含严格下降（`weight_lt`），这是有限性在证明中的用处。

**BF10 可信基矩阵。** `least_upper_computed`：有上界表示时，推断不会冲突，推断摘要解码出的 profile 就是最小上近似。`upper_rep_not_identifiable`：`extra` 与 `spec strict` 在全部探针上回答相同，前者没有上界表示，后者有，所以上界表示不能由这 24 个探针辨识（任意有限观察见第 18 节 BG03）。存在、最优、唯一、可计算、可辨识五个方面的矩阵见 `docs/assurance.md` 第 7 节。

## 18. 接受滤子、Meet 闭包与伽罗瓦连接（`theories/AcceptFilter.v`、`theories/MeetClosure.v`，BG01–BG10）

**BG01 量化范围的修订。** 第 17 节的不可辨识结论原先只对固定的 24 个探针证明；BG03 补上任意有限观察。经典存在性结论都要求近似集合非空（`classical_minimal_upper`、`classical_maximal_lower` 的前提）。`docs/assurance.md` 第 7 节的矩阵已同步。

**BG02 下界方向的对称定理。** `greatest_lower_computed`：有下界表示时推断不冲突，摘要解码出的 profile 就是最大下近似。`lower_rep_not_identifiable`：`no_greatest_lower` 的实现 `I01` 在探针上与 `join only0 only6` 回答相同（BF07 的 `join_union_probes`），后者有下界表示，`I01` 没有：若有，BF04 给出最大下近似，与 `no_greatest_lower` 矛盾。

**BG03 任意有限观察。** `upper_rep_finite_silent`、`lower_rep_finite_silent`：对任意有限输入表 `T`，有两个实现在 `T` 上回答相同，一个有上（下）界表示，另一个没有。构造：取比 `T` 和探针都长的输入 `z`（`fresh`），`strict` 在 `z` 上拒绝（由 `jreq` 的拒绝和 `spec_stable` 延长），`plus_one z` 只在 `z` 上比 `strict` 多接受；对称地 `minus_one z` 只在 `z` 上比 `lenient` 多拒绝。自适应：`run s o n` 是策略 `s` 按已有回答选下一个查询、问 `n` 次的记录；`run_agree`：两个 oracle 在一次运行的查询上一致，运行就相同。`upper_rep_adaptive_silent`、`lower_rep_adaptive_silent`：对任意策略和次数结论同样成立。这些都是模型内的构造，`plus_one`、`minus_one` 不对应任何真实实现。

**BG04–BG06 每个输入的接受滤子。** `AccSet x`：接受 `x` 的 profile；`accset_up`：向上封闭。`meet_inter_iff_principal`（构造的）：`MeetInter`（`meet` 处处等于交集）当且仅当 `PrincipalAll`（每个非空 `AccSet x` 都是主滤子：有 `m` 使 `p` 接受 `x` 当且仅当 `m ≤ p`）。`minacc x`：所有接受 `x` 的规范形的 `meet`，可计算；`minacc_spec`：在 `MeetInter` 下它生成 `AccSet x`；`minacc_unique`：接受等价下唯一；`minacc_canonical_unique`：规范代表元唯一，`principal_canon` 给出它。

**BG07 Meet 闭包。** `meet_inter`：`MeetInter` 成立；`meet_is_intersection`：`facc (meet p q) x = facc p x && facc q x`。证明在可执行语义上（`pand_accept`）：两个规范 profile 都接受 `x` 时，它们的逐位合取也接受。三次运行读同一行（`line3`）；行内容只在裸 CR 是否换成 SP 上可能不同，而当恰好一方不替换时，它的成功运行说明内容不含 CR（`step_content`、`chunk_content`、`strict_rl_crfree`），否则就是被丢弃的空白开头行。其余决策点都是「条件成立且开关关闭则拒绝」的闸门，两边都通过则合取也通过（`gate3`、`flush3`、`target3`、`body3`）。唯一的「或」在请求行：裸 CR 可以被替换（`bare_cr_start`），也可以当分隔符（`lenient_request_line`）；规范 profile 上后者推出前者（`lenient_bcs`），`reqline3` 用的就是这一点。所以 BB 以来的两条三元链正是让 `meet` 成为交集所需的规范化。推论：`principal_all`、`minacc_least`（`minacc x` 是接受 `x` 的最小 profile）、`upper_meet_closed_all`、`minimal_upper_least`。

**BG08 具体化。** `gamma p := facc p`；`UpperL L p`：语言 `L` 在 `gamma p` 内；`Representable L`：有 profile 上界，`representable_iff`：当且仅当 `L ⊆ gamma lenient`；`gamma_mono`。

**BG09 伽罗瓦连接。** `Galois L a`：对所有 `p`，`L ⊆ gamma p ⟺ a ≤ p`。`upper_iff_minacc_all`：`L ⊆ gamma p` 当且仅当 `L` 中每个 `x` 都有 `minacc x ≤ p`，即 `alpha L` 是 `minacc x`（`x ∈ L`）之并。`galois_constructive`：上界可判定时构造地存在；`galois_em`：在排中律作为定理前提时对所有可表示语言存在；`alpha_gamma`：`alpha (gamma p)` 就是 `p`；`galois_unit`、`galois_unique`。限制：具体语言要可表示；数学上的存在不等于可计算，对闭源实现，`alpha` 依赖的接受集合本身观察不到（BG03）。

**BG10 若 Meet 不成立。** `minimal_below`（排中律为前提）：每个上界之下都有极小上界，所以极小上界集合表示了全部上界；`minimal_upper_unique`：在 `MeetInter` 下极小上界都等价。BG07 证明了 `MeetInter`，所以在当前 24 参数基线上这一支只作为一般格论结论保留：扩展 profile 空间后若出现新的「或」组合，`meet` 可能不再是交集，届时最优上近似要换成极小上界的集合。

## 19. 语言闭包与 Profile v1 冻结（`theories/ProfileClosure.v`、`theories/ConstrainedSilence.v`、`theories/ProfileV1.v`，BH01–BH08）

**G01 关系形式。** 第 18 节的伽罗瓦连接是关系形式的：`Galois L a` 是命题「`a` 是 `L` 的最优 profile 上界」，不是关于 `L` 的函数；对一般的 `L : bytes -> bool` 没有可执行的 `alpha`，因为只把 `L` 当作黑盒时，有限次查询定不了它的上界（BG03，以及下面的 BH06）。

**BH01 具体语言空间与可执行的 α。** 具体一侧是输入语言 `L : bytes -> bool`，按包含（`LSub`）排序；抽象一侧是 profile 的接受偏序 `accept_le`，其商是行为类。`galois_ext`：`Galois` 只依赖 `L` 的逐点取值。当「`p` 是不是 `L` 的上界」可由布尔函数 `u` 判定时（`DecidesUpper L u`），`alpha_by u`（通过 `u` 的规范形的 `meet`）就是可执行的抽象：`alpha_by_galois`。两类语言因此有可执行的 α：有限语言 `lang xs`（`alpha_fin_galois`，判定函数 `upper_fin xs` 逐个检查 `facc p x`），以及接受集合 `gamma q`（`alpha_gamma_exec`，判定函数 `obs_leb q`）。`alpha_join xs` 是 `minacc x`（`x ∈ xs`）之并，`alpha_join_galois`、`alpha_fin_join`：它与 `alpha_fin xs` 接受等价。

**G02 参考语义。** `minacc`、`alpha_by`、`alpha_fin` 都在 `nf_list`（9,437,184 个规范形）上折叠，可计算但代价高，定位是参考语义：今后任何更快的算法（例如按 24 个探针直接构造），都要证明与它们接受等价，`galois_unique` 给出的等价判据正是为此准备的：两者满足同一个 `Galois L _` 即等价。

**BH02 单调与插入。** `alpha_mono`：`L1 ⊆ L2` 时 `alpha L1 ≤ alpha L2`。`galois_insertion`：`Galois (gamma p) a` 当且仅当 `a` 与 `p` 接受等价，所以先具体化再抽象在行为类商上是恒等（伽罗瓦插入）；`galois_canonical`：取规范代表元时就是 `canon p` 本身。`concretize_inj`、`concretize_canon_inj`：`gamma` 在商上单射，在规范 profile 上单射。

**BH03 闭包。** `Rho L M`：`M` 是 `gamma (alpha L)`（存在 `a` 使 `Galois L a` 且 `M` 逐点等于 `gamma a`）。`rho_functional`：闭包至多一个（逐点）；`rho_extensive`：`L ⊆ ρ(L)`；`rho_monotone`；`rho_closed`、`rho_idempotent`：`ρ(ρ(L)) = ρ(L)`；`rho_least`：`ρ(L)` 是包含 `L` 的最小可精确表示语言；`rho_fin`：有限语言的闭包可执行。

**BH04 不动点。** `ExactRep L`：`L` 恰是某个 profile 的接受集合。`exact_iff_fixpoint`：`ExactRep L` 当且仅当 `L` 是自己的闭包；`exact_iff_rho`：有闭包 `M` 时，`L` 可精确表示当且仅当 `L = M`；`rho_exact`：闭包总是可精确表示的。

**BH05 并与交。** `galois_union`：`alpha (L ∪ M) = alpha L ∨ alpha M`；`join_galois`、`join_rho`：`gamma (join p q) = ρ(gamma p ∪ gamma q)`；`join_rho_strict`：闭包确实可能加入新输入（`join_not_union`）。对比 `meet_exact`、`meet_rho`：`gamma (meet p q)` 恰是 `gamma p ∩ gamma q`，交不需要闭包。

**BH06 结构约束下的不可辨识性。** BG03 的 `plus_one z`、`minus_one z` 只改一个输入，破坏前缀稳定性，属于不受限制的实现空间。`Structured I` 把推断用到的结构约束合在一起：`WellFormedPlus I`（后缀、进展、稳定、消耗前缀充分）、`SemanticCloseCoverage I lenient`，再加 `PointwiseRep I`（每个接受输出都是某个 profile 在同一输入上的输出）；`spec_structured`：每个 profile 的解析器都满足。构造：`umsg n` 是一条完整请求，目标是带 userinfo 的 http URI（24 个字段之一 `userinfo_ok`），另加 `n` 行填充头，由 H1Ser.v 的 `ser` 写出；`umsg_lenient`：`lenient` 整条读完、不剩字节；`umsg_strict`：`strict` 不接受；`umsg_length`：长度超过 `n`。对这样的 `u`，`up u` 在以 `u` 开头的输入上取 `lenient`，在 `u` 的真前缀上答 `ONeedMore`，其余取 `strict`；`down u` 在以 `u` 开头的输入上拒绝，其余取 `lenient`。`up_structured`、`down_structured`：两者都满足 `Structured`；关键是完整消息 `u` 的真前缀既不被 `lenient` 接受也不被拒绝（`lenient_prefix`、`lenient_prefix_rej`），`strict` 也不接受（`strict_prefix`）。结论：`upper_rep_structured_finite_silent`、`lower_rep_structured_finite_silent`（任意有限输入表），`upper_rep_structured_adaptive_silent`、`lower_rep_structured_adaptive_silent`（任意自适应策略和次数），一个成员就是 profile 本身。所以 BG03 的结论不依赖于离开结构化空间。

**G03 适用范围。** 不可能性结论的准确表述：对不受限制的实现空间（BG03），以及对满足 `Structured` 的实现空间（BH06），任何预先给定的有限观察预算都无法普遍决定上下界表示性质。它不排除更强的、非结构性的先验（例如「实现属于某个已知有限族」，或「实现就是某个 profile」时 `profile_upper_rep` 直接给出表示）；这类先验是实现可信证据的问题，留给 BI 阶段。所有构造都是模型内的解析器，不对应任何真实实现。

**BH07 依赖与可信基。** 见 `docs/profile-v1.md`：AA–BH 的核心定理依赖链、可信基与未解决假设。

**BH08 冻结 Profile v1。** `ProfileV1.profile_v1_baseline` 把今后语义扩展必须保持（或明确替换）的结论写成一个命题：24 个探针、`3·3·2^20` 个行为类、每个 profile 的结构性质、偏序与格、关系伽罗瓦连接与闭包、最优界的计算、覆盖分解、结构化空间上的不可辨识性。每个合取项由原定理证明，任何一个被破坏，这个文件就编译不过；它的 `Print Assumptions` 与其他推断定理一起在 CI 中检查。

## 20. 后续

- BI：实现可信证据，见 `docs/impl-evidence.md`（实现契约 `ImplContract.v`）。BJ（同一文档第 7–13 节，`ContractEvidence.v`）证明契约与覆盖等价，并给出由模块决策记录和局部证明组合出的契约实例；BK（第 14–17 节）给出独立实现 `IndepParser.indep` 及其到 EA3 的端到端连接；BL（第 18 节）补上功能下界 `Required ⊆ A(indep)`、生命周期安全、非空见证，并证明推断出的候选正是 `indep` 的最小上近似（`indep_inferred`）。评审建议先做这一步，再增加 Profile 参数。BM（第 19 节，`IndepFamily.v`）给出参数化实现族：推断能区分最小上界不同的成员，探针答案相同当且仅当最小上界接受等价（`obs_iff_upper`），而上界之内的差别（例如消息域过滤）观测不到（`not_identified`）。BN（第 20 节，`UpperEvidence.v`）回答 `UpperRepresented` 从哪里来：它等价于推断结果覆盖实现，可以由源码契约加 24 次观测检查给出，也可能在结构良好的实现上失败（`consistency_not_coverage`）。BO（第 21 节，`ObsEvidence.v`）把观测义务落到独立的观测记录上（`observed_guarantee`）。BP（第 22 节，`BlindCompare.v`）在冻结的模型记录上做模型内盲推断，并与源码证据对照（`blind_matrix`）。BQ（第 23 节，`Expressiveness.v`）刻画 Profile v1 的表达能力：可表示当且仅当残差 `A(I) \ A(lenient)` 为空（`rep_iff_no_residual`）。BR（第 24 节，`CoreResidual.v`）是 Profile v2 的抽象基础：A(I) 唯一地分成核心与残差，在 R ∩ A(lenient) = ∅ 时扩展上界 `A(I) ⊆ A(P) ∪ R` 等价于核心在 P 之下且残差在 R 中（`extended_iff`），R 为空时退化为 v1 上界（`conservative_empty`）。BS（第 25 节，`ResidualDomain.v`）把 R 限制为有限个只读字节的类别的并，建立 α、γ 的 Galois 连接，并证明 (核心最小上界, α(Residual)) 是最优扩展上界（`optimal_extended`）。BT（第 26 节，`StreamRealize.v`）：接受语言可由良构流式解析器实现，当且仅当它后缀封闭且不含空输入（`realizable_iff`）；BS 的最优扩展语言不一定可实现（`optimal_not_realizable`）；结构化精化推出扩展上界，反之不成立（`srefine_extup`、`extup_not_srefine`）。BU（第 27 节，`ExtContract.v`、`implementations/nginx/bridge/ExtLifecycle.v`）：扩展契约在残差读取器良构且相容时给出扩展生命周期安全（`ext_life_secure`），无类别时退化为 v1 的 `contract_life_secure`。BV（第 28 节，`StructOrder.v`）：结构化参考的序不是上半格（`no_common_upper`），可以有极小而无最小（`minimal_not_least`），语言最优可以严格优于结构化最优（`struct_price`）。BW（第 29 节，`StructSelect.v`）：在固定有限参考类中，每个候选之上有极小候选（`fin_cover`），最小参考存在当且仅当极小候选只有一个 `SEq` 类（`fin_least_iff`）；选择算法 `verdict` 以 `SLe` 证书为参数，可执行，并把“证据不足”与“无候选”分开。BX：Profile v2 基线冻结（`ProfileV2.v`）；整个分支的结论、依赖、信任假设、正反例与证据等级汇总在 `docs/profile-research-summary.md`。
- 拒绝状态码的观察等价与对应的等价类数（关闭标志已由 BB02 补上）。
- 通用部分 `SemanticCloseCoverage I lenient` 能否再拆成按决策点的局部条件，使每一条单独对应一类实现行为。
- 消耗前缀充分性之外，还有哪些与协议无关的结构条件能定到读法或关闭标志。
- 拆分 `lenient_request_line`、偏差层（`Deviation.v`）进入假设空间：评审建议在 24 参数基线固定之后再做，扩展时可以用 BB06–BB07 的计数衡量表达能力换来的辨识代价。
