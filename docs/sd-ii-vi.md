# SD-II-VI：HCC-X v0.2 整合

**状态：第一步（SD-II-VI-1）待用户验收。** HCC-X v0.1 冻结不变；本阶段只建立整合候选，不应用。不新增评价体系。

## 一、三层结构

按用户的建议，候选分为三层：

| 层次 | 回答的问题 | 判定 | 已整合的候选 |
| --- | --- | --- | --- |
| 观察有效性 | 记录能否代表一次自洽的通信执行 | Invalid（两跳 `UV02.QTIll`） | V-C9（`UCand2.TWFV`） |
| 通信一致性 | 是否已经存在可确认的通信冲突 | Viol（`UV02.QViol`、`UV02.QTViol`） | V-C8（`UViewC.HConflictC`）、V-C2（`UCand.SameStartD`）、V-C9（`UCand2.TConflictV`） |
| 证据完整性 | 是否掌握足够证据确认通信安全 | Safe / Gap（`UV02.QSafe`、`UV02.QGap`） | V-C8（`Res408C`）、V-C1（`UClose.Abandoned`）、V-C7（`UClose.Unconsumed`）、V-C6（`UCand.TCompleteR`） |

## 二、SD-II-VI-1 的结论（`theories/UV02.v`）

| 定理 | 结论 |
| --- | --- |
| `UV02.samestart_conflictC`、`UV02.q_conflict_C` | 写方记录完整时，V-C2 不在 V-C8 的冲突之外增加任何东西；两者只在写方记录不完整时有区别 |
| `UV02.safe_Q`、`UV02.safeC_Q`、`UV02.safeA_Q`、`UV02.safeU_Q` | v0.1 与各单独候选判 Safe 的一跳观察，整合候选仍判 Safe |
| `UV02.tsafe_Q`、`UV02.tsafeR_Q` | 两跳同上 |
| `UV02.qviol_violD` | 整合候选的每个 Viol 都是 v0.1 的 Viol 或 V-C2 新增的 Viol |
| `UV02.viol_out` | v0.1 的 Viol 离开 Viol 的唯一途径是 V-C8 的终止性连接级 408 |
| `UV02.qtviol_tviol`、`UV02.faithful_Q`、`UV02.qtsafe_not_viol` | 两跳：候选 Viol 都是 v0.1 Viol；物理代理的忠实观察上两者一致；v0.1 Viol 不会变成 Safe |
| `UV02.qverdicts_disjoint`、`UV02.qtverdicts_disjoint` | 判定两两互斥 |

**回归（各候选的代表见证在整合后保持各自的判定变化）：**

| 见证 | v0.1 | 整合候选 | 来源 |
| --- | --- | --- | --- |
| `UV02.r_early_viol` | Gap | Viol | V-C2 |
| `UV02.r_abandon_safe` | Gap | Safe | V-C1 |
| `UV02.r_unread_safe` | Gap | 有声明时 Safe，无声明时不是 Safe | V-C7 |
| `UV02.r_head_safe` | Viol | Safe | V-C8 |
| `UV02.r_two_ill` | Viol | 记录无效（冲突诊断保留） | V-C9 |
| `UV02.r_two_kept` | Viol | Viol | V-C9（忠实重建） |

各候选之间没有出现相互抵触：V-C2 只在写方记录不完整时起作用，V-C1 的合法放弃使用部分读取记录，不会触发 V-C2；V-C8 的放宽只针对终止性 408。

## 三、尚未完成（后续步骤）

1. **SD-II-VI-2：接入 HF-X 生命周期事实。** V-C1、V-C6、V-C7 目前仍依赖记录标志（Aborted、声明列表 u）。用户要求以 HF-X 的执行事实支撑：V-C1 对应 `HFXStatus.GivenUp`（须写明最终响应归属 `ri_group g = i`），V-C7 对应 `HFXStatus.Unconsumed`，V-C6 对应 `HFXWhole.Forsaken`。需要的是“记录标志由执行事实推出”的投影定理。RS 移交的 RS-P1（确知未读且以后也不会读）与 V-C7 同类，RS-P2（只凭请求头答复后的了结）与 V-C1 同类。
2. **方法一致性。** `UViewC.MethCons` 暂不进入有效性层：按用户对 F263 的裁决，先区分记录错误与客户端实际用错方法。
3. **目标身份、响应转换、信息性响应**（O-RT-2、O-RT-1、V-12），以及部分消息（O-RT-3、V-14、RS-P4）与代理弃用响应的登记（RS-P3）。
4. **21 项违反证明的完整回归**（L1、L2 走单跳边界与视图条款，L3 见第八节），以及新增 Safe 的四个问题与 `RTOverEx.Keeps` 五项必要检查。
5. **用 HS、IV、RT、RS 的执行验证可满足性**（含 F260）。
