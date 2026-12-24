# SD-II-G：R3 违反的可靠性（SD261–SD264，首轮草稿）

SD-II-F 闭合时的裁决（版本 3ae67f3 复核）把下一步定为 R3 的违反可靠性：

$$\neg R3sem(e)\Rightarrow\neg S_{\mathrm{semantic}}(e)\;?$$

也就是：两个组件对 HTTP 请求语义的理解不同，是否必然构成安全违反？这决定 SD 2.0 应当要求全面的语义一致，还是只要求保持与安全决定相关的语义。

定义与证明：`theories/SGSem.v`。登记：`evidence/sd-ii-g/semantic.json`；检查：`make check-sd-ii-g`。

**基线。** 本分支叠在 PR #635（SD-II-F）之上。这是首轮草稿，判断由实施 agent 一人作出，没有第二人复核。见证是两个组件、一个消息的抽象执行，没有在任何实现或真实环境中复现任何行为。SD 1.0 与 HISem 的定义没有修改。

## 0. 结论

1. **不成立：语义分歧本身不推出安全违反**（`sem_not_needed`）。第二个组件看到的字段与声明的步骤不同（`R3sem` 不成立），但唯一的检查只读目标：`DecPreserve`、`R3int`、`R3dec_strict` 都成立。
2. **在检查读取的方面上，分歧就是违反**（`relevant_violation`，一般）：一个检查读取的方面上，下游被依赖的视图与被检查的视图不同、又没有被有资格的组件重新检查，`DecPreserve` 就不成立。见证 `target_differs`。
3. **条件性正面结论**（`sem_dec_preserve`）：`Authorized` ∧ `R3sem` ∧ `R3int`，并且检查之后没有步骤被授予该检查读取的方面，则 `DecPreserve` 成立（复用 `HISem.sem_keeps`）。
4. **与 R3 的决策条款的关系**（`dec_preserve_live`）：`R3int` ∧ `DecPreserve` ⇒ `R3dec_live`。

初步回答：SD 2.0 不必要求全面的语义一致；要保持的是安全决定读取的那些方面。哪些方面算“安全决定读取的”由策略的 `p_dom` 给出，这一点是策略的输入，不是证明的结果。

## 1. 独立标准 `DecPreserve`（SD261）

$$\mathrm{DecPreserve}\iff\forall\ \mathrm{chk}(k,i,v,q),\ \forall (m,j)\ \text{下游且被依赖},\ \bigl(\forall x\in p\_dom(q,k),\ nf_x(\mathrm{view}_{m,j})=nf_x(v)\bigr)\lor \mathrm{Superseded}(k,i,q,m,j)$$

被依赖（`relied`）与重新检查（`Superseded`）沿用 SD-II-B 的定义。定义中没有 `R3sem`、`allowed` 或策略的步骤 `p_st`；检查脚本核对这一点。

## 2. 定理（SD262–SD264）

| 定理 | 内容 | 性质 |
| --- | --- | --- |
| `sem_not_needed` | SD262：¬`R3sem` ∧ `DecPreserve` ∧ `R3int` ∧ `R3dec_strict` | 见证：命题 G 的反例 |
| `relevant_violation` | SD263：检查读取的方面上的分歧（被依赖、未被重新检查）⇒ ¬`DecPreserve` | 一般 |
| `target_differs` | ¬`R3sem` ∧ ¬`DecPreserve` ∧ `R3int` ∧ ¬`R3dec_strict` | 见证 |
| `sem_dec_preserve` | SD264：`Authorized` ∧ `R3sem` ∧ `R3int` ∧ 之后的步骤不被授予检查读取的方面 ⇒ `DecPreserve` | 一般 |
| `dec_preserve_live` | `R3int` ∧ `DecPreserve` ⇒ `R3dec_live` | 一般 |

见证的策略 `P2`：视图是（目标，字段）两个数，目标 9 是受限的；检查读取目标（`d2`），守卫是“目标不是 9”（`g2`）；两个组件之间的步骤是恒等、不授予任何方面。

## 3. 局限与下一步

- `DecPreserve` 依赖策略声明的检查读取域 `p_dom`：漏报一个方面，会让在那个方面上的分歧显得无害。是否存在不依赖 `p_dom` 声明的语义安全标准，没有研究。
- 只考虑了检查：组件依据语义作出的其他决定（路由、缓存键）没有建模为检查时，不在 `DecPreserve` 的范围内。
- 见证很小；HTTP 语义的实例（`HIHttp` 的 `hnf` 上的分歧）是下一步。
