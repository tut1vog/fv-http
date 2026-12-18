# 闭源实现的 Profile 推断（AA 阶段）

读不到源码时，能否只凭有限的外部可观测行为，形式化地推断实现可能属于哪些 profile，并证明在这些可能的 profile 下哪些安全性质仍然成立？本阶段（AA01–AA09）在 Rocq 里回答这个问题。按项目决定，这里的「黑盒」全部是本仓库里的模型，不运行任何真实程序。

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

**可信基边界。** 证据只能说明 `Observed(I) ⊆ Behaviour(I)`，安全传递要的是 `Behaviour(I) ⊆ Behaviour(p)`，方向相反。所以 `Represents` 在每条谈到真实实现的定理里都是显式前提，从来不是结论。第 4 节证明了这一步不能由有限证据补上。

## 3. 观察等价与辨识（`theories/ObsEquiv.v`）

确定性语义 `f p x`。`obs_equiv p q := ∀ x, f p x = f q x`。

- **AA05**：`equiv_indistinguishable`：等价的 profile 对任何证据同进同出；`not_invariant_undetermined`：区分两个等价 profile 的性质，任何二者都相容的证据都定不下来。
- **AA06 / Theorem B**：`identification_complete`：用可分离的探针集探测真实 profile，剩下的恰好是它的等价类；`separating_exists`：每对 profile 要么等价、要么有一个区分输入时（`Distinguishable`），有限可分离探针集存在；`finite_identification` 把两者合起来；`invariant_determined`：等价下不变的性质，类辨识出来后即被决定。
- `coarser_equiv`、`compat_coarsen`：粗的观察只会合并等价类，细观察下的证据也是粗观察下的证据。

## 4. 有限观察的极限（`theories/Limits.v`，AA08 / Theorem A）

- `finite_observation_insufficient`：输入空间总有新输入、观察至少两个值时，对任何实现和任何有限探针表，都有另一个实现在所有探针上一致、在别处不同。
- `sound_certifier_silent`：一个只看固定探针表观察结果、对所有实现都可靠的认证器，若性质能在任何有限表之外被破坏（`RefutableFresh`），它对任何实现都说「否」。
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
- `infer`、`infer_exact`：盲推断过程只拿一个接受 oracle（profile 不是它的参数），输出三值摘要；对这组探针摘要恰好等于候选集合。
- `three_valued_loses`：换一组证据就不行：只看到探针 23 被拒时，`lenient` 被排除，但它的每个点都出现在某个候选里。
- **AA07 实例**：`Covers f q`：`q` 接受的每个请求，检查器 `f` 都以同样的边界和读法接受（检查器能看到后端真正执行的东西）。`cand_covered`：证据显示黑盒拒绝冒号前空白时，最宽松的 RFC 请求解析器覆盖全部候选，未定的点不影响结论；`cand_not_covered`：证据里一个区分探针就让全部候选都不被覆盖；`impl_covered`：在存在某个 profile 表示实现的前提下推到实现本身。

**限制。** 两个未定点只是对这组探针未定。它们是否在全部输入上观察等价（真正的不可辨识），需要穿过解析器的证明，这里没有做。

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

2. **不是 profile 的模型当黑盒**：nginx 和 HAProxy 的函数模型（`ReqFwd.be_ngx`、`ReqFwd.be_hap`）。二者都接受两个空格分隔的 request-line，又都拒绝裸 CR 分隔的 request-line，而 RFC 决策点 `lenient_request_line` 把这两种宽松捆在一起，没有 profile 能这样做（`rl_conflict`）。所以 24 个探针就让候选集合为空（`ngx_out_of_space`、`hap_out_of_space`）：推断报告证据冲突，而不是给出一个错的 profile；并且在精确接受观察下没有 profile 表示这两个模型。

3. **单侧证据**：如果只要求 profile 接受黑盒接受的东西（`Refine.gamma_accept_subset` 需要的方向），`hap_profile` 与 HAProxy 模型在探针上相容（`hap_upper`）。但单侧证据向上封闭（`upper_mono`、`upper_lenient`），`lenient` 永远是候选，所以它不能从上方约束黑盒；`Covers` 这类结论需要精确观察下的表示。

## 8. 证据等级：行为证据维度 B

L1–L4 和 `docs/assurance.md` 第 5 节的 S/M/I/V/C/R 都以读源码或代码证明为前提，纯行为证据放不进去。这里建议在矩阵里加一列 **B（行为证据）**，与其他维度独立，不直接折算成 L 等级：B3 不比 L2 更可信，二者回答不同的问题。

| 等级 | 含义 | 本阶段的对应 |
| --- | --- | --- |
| B0 | 没有行为证据 | — |
| B1 | 有有限的相容性观察，候选集合没有机器证明 | — |
| B2 | 候选集合的推断正确性经机器证明（真实 profile 不会被删去，零候选可判） | `inference_sound`、`empty_refutes`、`h1_truth_kept` |
| B3 | 在声明的假设空间和观察模型内，辨识完备性经机器证明 | `h1_cand_iff`、`h1_identified`、`finite_identification` |
| B4 | 在写明的实现限制下（如状态数上界），有完备的一致性验证证明 | 未达到；`Limits.v` 说明没有这种限制时不可能 |

本阶段的结论都是对模型黑盒说的，没有观察任何真实软件，所以表中各项是方法达到的等级，不是任何真实实现的等级。把 B 列正式并入 `docs/assurance.md` 的矩阵和 README，留到与并行进行的修订合并后再做。

## 9. 后续

- 证明探针 12、23 的未定点在全部输入上观察等价（或给出区分输入），把「对这组探针未定」升级为真正的不可辨识。
- 拆分 `lenient_request_line`（多空格与裸 CR 分隔），使 nginx、HAProxy 的 request-line 行为可表达；这是第 7 节第 2 条揭示的可表达性缺口。
- 用更细的 lens（状态码、边界、关闭）和多报文轨迹做推断，并对写出器加入序列化维度。
- 偏差层（`Deviation.v`）进入假设空间，使函数模型也有候选。
