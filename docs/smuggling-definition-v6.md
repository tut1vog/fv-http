# SD52：请求走私的形式化定义——基线 v6

第六阶段（SD45–SD52）不扩展语义，而是审查 v5 评估的**独立性与可信度**。评审的判断是：瓶颈已经从「构造数学定义」转向「数学定义与真实研究对象之间的对应关系是否可信」。v5 的过度陈述已在原处标注「SD45 修订」（v5 6 处，冻结说明 1 处），逐条核对见 [`smuggling-claim-audit-v5.md`](smuggling-claim-audit-v5.md)。

| 任务 | 交付 |
| --- | --- |
| SD45 陈述核对 v5 | [`smuggling-claim-audit-v5.md`](smuggling-claim-audit-v5.md)（F1–F8） |
| SD46 证据等级 | [`smuggling-evidence-levels.md`](smuggling-evidence-levels.md)；`theories/SDBridge.v` |
| SD47 独立复核协议 | [`smuggling-review-protocol.md`](smuggling-review-protocol.md)；`scripts/sd-review.py`；[`review/`](review/) |
| SD48 来源可追溯 | [`smuggling-traceability.md`](smuggling-traceability.md) |
| SD49 负对照审查 | [`smuggling-negative-review.md`](smuggling-negative-review.md)；`theories/SDNegative.v` |
| SD50 观察与因果 | [`smuggling-observation-causality.md`](smuggling-observation-causality.md)；`theories/SDCausal.v` |
| SD51 定义职责 | [`smuggling-definition-scope.md`](smuggling-definition-scope.md) |
| SD52 基线 v6 | 本文 |

检查：

- `scripts/check-sd.sh` 对 `theories/SD*.v` 中全部 Theorem、Lemma、Corollary 运行 `Print Assumptions`，全部 332 条「Closed under the global context」（v5 为 319 条）。没有 `Admitted`，没有公理。
- 签名审计与候选快照照常比对。快照新增 `SDCausal.HeadOnly` 及其依赖 `SDSyntax.HeadOK`。v5 冻结的 90 个定义的哈希**全部不变**。

## 1. 评审意见的处理

| 意见 | 结果 |
| --- | --- |
| SD-R16：16 个类别不是 16 份独立证据 | v5 的结果改称**回顾性概念覆盖**。证据等级表（§2）把人工编码、人工归约与机器判定分开。CL.0、0.CL 两类提升到 L4：它们的配置由字节级读取器在 Kettle 载荷上算出，不再手写。算出的判定与手写对照完全一致（`bridge_matches_controls`）。复核协议与脚本把编码与判定分开，供未参与者独立复核 |
| SD-R17：O17 原则与 K4 | `refviolation_split`：K4 = K3 ∪ `HeadOnly`。`k3_depends_on_starts`：K3 只依赖消息起止。所以按 O17 原则，K3 是走私的结构核心，`HeadOnly` 是语法一致性。K4 改定位为语法一致性性质（§3） |
| SD-R18：`Determined` 与因果 | 区分为三类关系：信息充分性、干预下的不变性与敏感性、因果。前两类本轮有定理；因果需要读取器的结构模型，留作 O24 |
| SD-R19：冻结的边界 | 改为「对指定候选及其 SD 内部定义依赖进行机器检查的版本冻结」。冻结与评估同在 `d8c36a4`，这一事实如实记录。v6 的快照在 v5 基础上只有新增，没有修改 |

## 2. 证据等级

详见 SD46。

| 等级 | 性质 | K3 判定达到该等级的类别 |
| --- | --- | --- |
| L1–L2 | 人工编码与归约 | 全部 16 个 |
| L3 | 机器判定（手写配置） | 14 个 |
| L4 | 机器判定（由字节级读取器算出的配置） | C9 CL.0、C14 0.CL |

v5 的「12 个覆盖」应读作：在本项目的人工编码与归约下，12 个类别的效果配置被 K3 机器判定为违反；其中 2 个的配置由模型算出。各类别攻击机制本身的模型见证（L5）与一般定理（L6），列在 SD46 §2，它们与 K3 判定是两条独立的证据链。

## 3. 定义的分层定位 v6

| 性质 | 定位 | 状态 |
| --- | --- | --- |
| K3 `MsgViolation` | **请求走私的结构核心**：单跳 H1 字节载体上消息结构完整性的违反 | 冻结 |
| K4 `RefViolation` | HTTP 二元语法一致性的违反；= K3 ∪ `HeadOnly` | 冻结 |
| `HeadOnly` | 消息起止正确、头部与正文分界不同 | 新增并冻结 |
| K5 `Swallowed` | 请求完整性的违反 | 冻结 |
| K1 `Desync`、K2 `StructViolation`（消耗） | 诊断量 | 冻结，不承担规范职责 |
| 连接状态、影响、字段内容 | O10、O5、`Integrity` | 不变 |

写成一条安全性质，在 `UWF`、`DWF`、`InRange` 下（`mclean_iff`）：

> 对下游提交的每条消息 m，存在上游写入的请求 r，使 start(m) = start(r) 且 end(m) ≤ end(r)。

请求走私就是对这一性质的违反。

## 4. 逻辑关系矩阵 v6

R1–R97 见前五版。下表是新增的。

| # | 关系 | 分类 | Rocq | 前提或备注 |
| --- | --- | --- | --- | --- |
| R98 | 字节级读取器算出的 CL.0、0.CL 配置违反 K3、K4；两边都是 RFC 读取器时都不违反 | 见证（由模型计算） | `SDBridge.bridge_cl0`、`bridge_0cl`、`bridge_rfc` | Kettle 载荷 `w_cl`；`cl0_all` 代表偏离的一跳 |
| R99 | 算出的配置与手写对照判定相同 | 见证 | `bridge_matches_controls` | |
| R100 | K3 只依赖上游结束、消息起点、消息结束 | 干预不变性 | `SDCausal.k3_depends_on_starts`、`k3_head_invariant` | |
| R101 | 只改下游头部结束即可改变 K4 | 干预敏感性 | `k4_head_sensitive` | |
| R102 | K3 由消息偏移确定，K4 不由它确定 | 信息充分性 / 不可定义性 | `k3_msg_determined`、`k4_not_msg_determined` | |
| R103 | K4 = K3 ∪ `HeadOnly` | 等价 | `refviolation_split` | `UWF`、`DWF`、`InRange` |
| R104 | 新增的 5 个负对照与完整性错误对照上 K3、K4 都为假 | 见证 | `SDNegative.neg_controls` | |
| R105 | 写入方意图与写出字节一致时，K3 没有已知的误报来源 | 论证（**SD53 修订**：研究假设，缺全称证明） | SD49 §4 | 依赖 A1 |

## 5. 开放问题 v6

| # | 问题 | 状态 |
| --- | --- | --- |
| O1–O16、O18、O19、O21 | 见 v4、v5 | 不变 |
| O17 | 语法层次的选择原则 | **配置层已陈述并证明为干预不变性版本**（R100–R103）；因果版本见 O24 |
| O20 | 把原则写成 `Determined` 定理 | **改述**：`Determined` 只表达信息充分性。原则的配置层版本已由 R100–R103 给出，O20 关闭，由 O24 接续 |
| O22 | 独立复核 | **协议与工具已就绪**（SD47），等待未参与原始编码的复核者 |
| O23 | 新增：把其余类别提升到 L4。需要能处理 chunked 正文的 `rd`，以及浏览器、超时、Expect 各模型的读取器接口 | 新增 |
| O24 | 新增：在读取器的结构模型（找头部结束 → 算正文长度）上陈述因果：对头部结束的干预经由正文长度传到下一条消息的起点 | 新增，接 O17 |

## 6. 结论

1. **v5 的四处过度陈述已收窄**：覆盖是回顾性的概念覆盖（F1）；K4 不是走私判据（F2、F3）；`Determined` 不是因果（F4）；冻结是对 SD 内部打印文本的版本检查（F5）。
2. **证据链分层了**：人工判断（L1–L2）、机器判定（L3）、由模型算出的配置（L4）、模型见证（L5）、一般定理（L6）各自标明。CL.0 与 0.CL 达到 L4。
3. **K3 是请求走私的结构核心**。它只依赖消息起止（R100），K4 比它多出的部分恰好是不改变消息起止的头部分歧（R103）。所以在 O17 原则下，K3 与 K4 的分工有了定理，而不只是论证。
4. **负对照扩充到 9 个**（7 个正常结局、2 个非走私的完整性错误），另有 1 个待定对照。K3、K4 在这 10 个上都没有误报。（**SD53 修订**：口径应为：负对照误报 0/9，待定对照 1 个判为非违反，不计入误报率。）
5. **复合类别的判断维持为研究判断**：结构核心（K3）可以严格定义；语法一致性（K4/`HeadOnly`）、请求完整性（K5）、连接生命周期、安全影响各自是独立的性质。没有证明不存在统一谓词。
6. **剩余的可信假设**：
   - 文献编码与归约（L1–L2），待独立复核（O22）；
   - 写入意图 A1；
   - 单跳、请求方向、二元语法的范围（SD43）；
   - 读取器契约在具体实现上的实例化（O16）。
