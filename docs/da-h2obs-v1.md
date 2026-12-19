# HTTP/2 观察充分性：第五阶段（DA41–DA50）

第四阶段说明 H2 的 SD 载体是 `beta` 的像，但读方足迹用的是 `Enter`（读方对该流的输入发生了变化），它不等于「参与构造该请求的帧」（`enter_undercount`）。这一阶段回答：用观察到的足迹 F_o 判定的 `MSafe`，与用独立定义的贡献足迹 F_c 判定的 `MSafe`，是否相同；如果不总相同，成立的确切条件是什么。

| 文件 | 内容 |
| --- | --- |
| `theories/DAH2Obs.v` | DA43–DA49：贡献关系 `Assigned`、两种足迹的比较、判定一致的确切条件、实际提交时刻、流身份恢复、相对最小表示 |
| `theories/DAMuxEvent.v`（增补） | DA46–DA47 的协议无关部分：`Issued`、`SameClaims`、`msafe_three`、`obs_exact`、`obs_honest_iff`、`obs_shrink` |

同时修正了 DA40 报告的三处表述（见第 8 节）。

## 1. DA41：H2 观察定义审计

| 定义 | 含义 | 依赖 | 备注 |
| --- | --- | --- | --- |
| `WFoot fr s` | 写方：类型为 HEADERS/CONTINUATION/DATA、标号为 `s` 的帧 | 只依赖帧序列 | 不看 `ok`（流是否接受该帧） |
| `Enter fr s k` | 读方对流 `s` 的输入在第 `k` 帧前后不同 | 读方状态机 `step`、`view` | 是**状态变化**，不是**读入**，也不是**构造** |
| `RFoot fr n s` | `k < n` 且 `Enter fr s k` | 同上 | 读方足迹 |
| `Committed fr cms` | 提交 `(s, n)` 时，读入 `n` 帧后流 `s` 的输入非空 | 同上 | 协议良构历史的前提 |
| `Routed` | 帧只改变其标号流的输入，且只有承载帧会改变 | 同上 | 读方性质；nginx 满足（`ngx_routed`） |
| `ok` 标志 | 流状态机是否接受该帧 | 帧序列 | nginx 对 `ok = false` 的 HEADERS 仍保留头块（`keep_blk`），以维持 HPACK 连续性 |

结论：`Enter` 把三件事混在一起。读过的帧不一定改变输入；改变输入的帧不一定被协议分配给该请求（被拒绝的 HEADERS 片段）；被分配的帧不一定改变输入（空片段）。

## 2. DA42：已有充分性结果审计

| 定理 | 说明了什么 | 没说明什么 |
| --- | --- | --- |
| `h2_si`、`h2_chain_si` | 路由读方、已提交时，`StructIntegrity` 成立 | 足迹是 `Enter`，不是贡献 |
| `h2_chain_si_timed`、`hreach_timed_iff`、`hreach_timed` | 用实际提交时刻 `ks`（`HReachT` 的影子记录）给出同一结论 | 同上 |
| `enter_undercount` | 读方足迹可以小于写方足迹 | 不说明这是否影响判定 |
| `h2_data_covered` | DATA 帧一定进入读方足迹 | 不覆盖 HEADERS/CONTINUATION |
| `h2_front_commits_nodup`、`h2_exec_positions` | 前端不对同一流提交两次；提交位置来自执行 | 与足迹无关 |
| `h2_reach_witness` | 时刻版可达性非空 | — |
| `SDObsJoint.fixed_at`、`ReachH` | 影子记录的值在记录时刻固定 | 一般框架，不针对 H2 足迹 |

缺口：没有任何定理比较 `Enter` 与独立定义的贡献关系，也没有说明 `enter_undercount` 是否无害。

## 3. DA43：实际提交时刻

| 结论 | 前提 | 定理 |
| --- | --- | --- |
| nginx H2 链的每次执行，用其提交与实际时刻 `combine (h_cm S) ks` 建的历史，在两种足迹下都 `MSafe` | `HReachT … S ks` | `h2_chain_msafe_timed` |

上一轮的 `h2_chain_msafe` 只说「存在一组时刻」。这里的时刻就是执行记录下来的时刻，证明复用 `h2_chain_si_timed`、`hreach_timed_iff`、`h2_front_commits_nodup`。

## 4. DA44–DA45：独立贡献关系与足迹比较

三个关系分开定义（`DAH2Obs.v`）：

| 关系 | 定义 | 角色 |
| --- | --- | --- |
| `Read fr n k` | `k < n` 且 `k` 在帧序列内 | 读入 |
| `Assigned fr n s k` | `k < n`，该帧被流接受（`ok = true`），是 HEADERS/CONTINUATION/DATA，标号为 `s`（RFC 9113 §6.1、§6.2、§6.10、§8.1） | 构造（协议层的贡献） |
| `RFoot`（`Enter`） | 读方对 `s` 的输入改变 | 状态变化（观察） |

`Assigned` 不用 `Enter`、`RFoot`，也不用任何读方状态。

| 关系 | 定理 |
| --- | --- |
| 贡献 ⊆ 读入 | `assigned_read` |
| 观察 ⊆ 读入 | `obs_read` |
| DATA 帧上：贡献 ⊆ 观察（nginx） | `assigned_data_obs` |
| HEADERS 上不成立：被接受的空片段有贡献、无状态变化 | `assigned_not_obs` |
| 反方向也不成立：被拒绝的 HEADERS 片段改变了保留的头块，有观察、无贡献 | `obs_not_assigned` |

两种足迹互不包含。所以「F_o = F_c」不可能是结论，只能比较判定。

## 5. DA46–DA47：判定何时一致

协议无关部分（`DAMuxEvent.v`）：

| 结论 | 定理 |
| --- | --- |
| `MSafe` ⇔ `Issued` ∧ `Honest` ∧ `TokLinear` | `msafe_three` |
| `Issued`、`TokLinear` 只依赖骨架（发送、`mprod`、被声明的令牌序列），`SameClaims` 下保持 | `same_issued`、`same_toklinear` |
| 骨架相同、E′ 诚实时：`MSafe E` ⇔ `MSafe E′` ∧ `Honest E` | `obs_exact` |
| 骨架相同、两者都诚实时：`MSafe E` ⇔ `MSafe E′` | `obs_honest_iff` |
| 保持：骨架相同时把足迹缩小（观察缺失）保持 `Honest`，因而保持 `MSafe` | `obs_shrink` + `msafe_three` |
| 反射：小足迹安全时，大足迹安全当且仅当大足迹诚实 | `obs_grow` |
| 反射可以不成立 | `obs_shrink_not_reflect` |
| 判定等价当且仅当 `MSafe E′ → Honest E` | `obs_agree_iff` |

所以足迹只经由 `Honest` 影响判定。观察缺失只在一个方向上无害：大足迹安全推出小足迹安全（保持）；反过来，小足迹安全推出大足迹安全（反射）需要额外的归属保证，即大足迹诚实。（修正：初版把单向保持写成了「观察缺失无害」。）

H2 上（`h2hist` 用观察足迹，`h2ahist` 用贡献足迹，两者骨架相同 `h2_same`；贡献足迹总是诚实 `assigned_honest`）：

| 结论 | 前提 | 定理 |
| --- | --- | --- |
| `MSafe(F_o)` ⇔ `MSafe(F_c)` ∧ `Honest(F_o)` | 无 | `h2_obs_exact` |
| `MSafe(F_o)` ⇔ `MSafe(F_c)` | `Routed` | `h2_obs_adequate`（经 `obs_honest`） |
| 不路由时不成立：SD71 的错误路由读方，观察判定不安全，贡献判定安全 | — | `naive_obs_vs_assigned` |

**条件**：由 `h2_obs_exact`（A ⇔ B ∧ H）只能推出 (A ⇔ B) ⇔ (B → H)（`obs_agree_iff`）。所以：

- `Honest(F_o)` 是判定一致的**充分**条件；
- 在贡献侧安全（`MSafe(F_c)`）时它也是**必要**条件；
- 无条件的精确刻画是 `MSafe(F_c) → Honest(F_o)`；贡献侧不安全时，即使观察不诚实，两个判定也可以一致（都为「不安全」）。

`Routed` 是 `Honest(F_o)` 的充分条件，nginx 满足。前提里没有 `StructIntegrity`，也没有 `MSafe`。（修正：初版写作「恰好在读方诚实时」，过强。）

反例说明了贡献足迹的局限：`Assigned` 由帧标号计算，看不到忽略标号的读方。所以对读方安全而言，F_c 不能取代 F_o。

## 6. DA48：流身份能否恢复

| 结论 | 前提 | 定理 |
| --- | --- | --- |
| 每次提交至少观察到一个帧，且观察到的帧都标有所提交的流 | `Routed`、初始输入为空、`Committed` | `h2_id_from_obs` |
| 一般历史中身份不能由单元恢复 | — | `DAMuxEvent.id_not_from_units` |

即：在路由读方上，流身份可以由观察足迹加帧内容恢复；这依赖帧标号，不是单纯从帧编号集合恢复。

## 7. DA49：相对最小表示

| 域 | 结论 | 定理 |
| --- | --- | --- |
| 抽象历史 | 声明、足迹、`mprod` 都需要 | `DAMuxEvent`、`DAMux`（第四阶段） |
| 协议良构（路由读方 + `Committed`） | 判定只是「提交的流序列无重复」；足迹、帧内容都多余 | `h2_routed_claims_suffice`（基于 `h2_msafe_nodup`） |
| 同上 | 流序列不能省：同一帧序列，`[(3,4);(1,4)]` 安全，`[(1,4);(1,4)]` 不安全 | `h2_claims_needed` |
| 不路由 | 流序列无重复也不够 | `h2_claims_insufficient_unrouted` |
| 具体可达（`HReachT`） | 一律 `MSafe` | `h2_chain_msafe_timed` |

## 8. DA40 报告的修正

在 `docs/da-mux-v1.md` 中：

1. `msafe_iff` 的前提由「无」改为「无额外历史前提」，并写明依赖两条映射定律：`proj (su t) = Some t`、`ss` 单射。
2. `msafe_unit` 删去了未使用的 `MNonEmpty` 前提（代码已改，`msafe_decompose` 随之调整）。
3. `msafe_rename` 只说明单元名字无关，不能单独推出「任意执行交错都无害」。

## 9. DA50：总结

| 类别 | 结论 |
| --- | --- |
| 定理 | 两种足迹互不包含；`MSafe(F_o)` ⇔ `MSafe(F_c)` ∧ `Honest(F_o)`；路由读方上两者判定相同；nginx H2 链按实际提交时刻在两种足迹下都 `MSafe`；路由读方上流身份可恢复，判定只依赖提交的流序列 |
| 模型假设 | 贡献按 RFC 9113 的帧标号和流接受标志定义；读方是确定性帧状态机；nginx HPACK 解码器同 A7 |
| 规范选择 | 被拒绝的 HEADERS 片段不算贡献；空片段算贡献；不要求每个协议状态变化都与请求身份有关 |
| 外部义务 | 见下 |

仍未解决：

- **O-e 实际来源充分性（Actual Provenance Adequacy）**：`Assigned` 是协议层分配，不是读方内部真实使用的数据来源；已证的是状态变化观察与协议分配观察的判定关系，未证的是它们与实际来源的判定关系。
- **不改变输入的 HEADERS 片段**：判定上无害（`h2_obs_adequate`），但若规范要求「每个被分配的帧都被消费」，需要另一个完整性性质，这里不讨论。
- **H3**：见 `docs/da-h3obs-v1.md`（DA51–DA60）。
- **O2**：令牌原则是否就是现实中的走私，仍属外部义务。
