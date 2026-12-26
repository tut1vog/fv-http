# HF 最终独立复核记录

本文件对应验收意见 HF-F114。早先的三份独立抽查记录（[公共语义](hf-independent-common.md)、[HTTP/2](hf-independent-h2.md)、[HTTP/3](hf-independent-h3.md)）写明，抽查后补写的接口由发现问题的审查者自己编写，尚未由他人复核。这里补上定向复核，并说明每一项由谁、依据什么复核过。没有重审其余 2495 条规则。

## 复核方式

- 复核者没有参与编写被复核的四个模块。依据是 RFC Editor 发布的 9110、9111、9113、9114、9204 正文，先从原文写出应有的判断，再展开 Rocq 定义对照。
- 复核结论中能写成命题的部分，写成与原有角色关系之间的定理，放在 [HFReviewCompose](../theories/HFReviewCompose.v)。这些角色关系（`Prec`、`Processing`、`promise_result` 等）由不同作者在更早阶段写成，不是被复核接口的改写。
- 复核中新写的代码（[HFH2DebtHistory](../theories/HFH2DebtHistory.v) 与 HFReviewCompose）又交给另外的审查者检查，他们只拿到 RFC 与代码，没有参与编写。检查分三次，发现与处置见第 3 节。第三次之后的修改只有该节列出的几处，由 Rocq 重新检查，没有再作第四次审查。第三次对入口清单是抽查，没有逐条核对缓存与 HTTP/3 两张表，这两张表的名字与两份外部契约文件一致。
- 审查者都是独立会话中的智能体，不是人工专家。隔离依靠会话与材料限制。

## 1. 四个接口的结论

| 接口 | 结论 | 复核依据 |
| --- | --- | --- |
| `HFCacheAdmission.local_hit` | 通过 | 适用条件成立时，命中的回答与对一切接收者成立的 `Prec` 一致（`HFReviewCompose.hit_verdict`）。忽略条件时得到无条件结果，判为未修改时得到 `Processing` 允许的 304（`hit_ignored`、`hit_not_modified`）。条件失败时见 `hit_failed` |
| `HFCacheAdmission.registered_processing` | 通过，含一处保守选择 | 对标准方法与 `Processing` 相同（`standard_unchanged`）。未登记的扩展方法不能使用“变更已完成”的例外，这比 RFC 9110 §13.1.1 的文字更窄，理由是未登记的方法无从判断是否改变状态 |
| `HFH2SendAudit` | 通过，适用范围有限 | 状态码 200 至 599 的检查在入队与发出两处都生效。`after_reduction` 正好是严格历史在“一次缩窗后只有 WINDOW_UPDATE”区间上的特例（`HFH2DebtHistory.after_reduction_iff`），不能用于跨越新 SETTINGS 的历史 |
| `HFH3PushChecked` | 通过，适用于成功路径 | 接受的承诺不会触发 `promise_result` 的错误，也不会同时落入拒绝分支（`accepted_no_error`、`accepted_not_refused`）。固定的额度可按时点切分（`checked_app`），额度中途增大时先后两段可以接起来（`raised_midway`） |
| `HFH2FlowHistory` | 余额核算通过，发送许可取宽松读法 | 严格历史保持同样的余额等式（`strict_balances`）。默认合规判定改用 `HFH2DebtHistory`，见第 2 节 |

表中没有写模块名的定理都在 HFReviewCompose 或该行接口所在的模块里。

### 与实际角色处理路径的组合

- **缓存命中。** 直接交付先由 `HFCacheValidate.select` 选定条目，`local_hit` 绑定同一条目再求条件，`HFCachePolicyUse.permission_to_use` 单独给出复用许可。已缓存的 301 遇到通配条件时忽略条件，200 得出未修改。命中的无条件状态恰为 412 时条件照常适用，这是 RFC 9110 §13.2.1 的字面要求。
- **推送。** `reply` 一次只使用一个额度。MAX_PUSH_ID 在响应中途增大时，要在增大的位置把输入切成两段，并假定两段之间解码器状态与承诺历史没有被其他流改变。提前用增大后的额度检查整段输入会漏掉越界承诺（`late_limit_hides`）。跨流交错时以连接日志为准。
- **转发队列。** 状态范围在接收与发出两处检查，本地生成的失败响应也受同样限制，与 `HFTranslateLedger.audited` 的来源绑定可同时使用。
- **HTTP/2 发送。** 三个独立实现的 HTTP/2 发送路径都符合严格判定。客户端与服务器只在窗口为正时发送非空 DATA。代理只对尚未发送过 DATA 的流发送空的终结帧，这样的流也可能因 SETTINGS 变为负窗口，[交错测试](../experiments/hf-viii/streams/test_debt_review.py)用独立写成的 Python 判定器检查了这一情形。

## 2. 负窗口判定（HF-F115）

默认判定改为 RFC 9113 §6.9.2 的严格读法，三种零窗口与正窗口的情形、另一种读法的依据和 SETTINGS 还清负债的约定，见[角色入口清单第 6 节](hf-role-entry.md#6-http2-负窗口的判定口径)。

RFC 的依据是两条文字的优先关系。§6.9.1 允许窗口不足时发送空的终结 DATA，没有提到负窗口。§6.9.2 专门规定负窗口，要求 “MUST NOT send new flow-controlled frames until it receives WINDOW_UPDATE frames that cause the flow-control window to become positive”，DATA 不论长度都是流量控制帧，故后者作为特别规定优先。宽松读法的依据是空 DATA 不消耗窗口，§6.9.1 的例外没有排除负值。

同一个 SETTINGS 帧里多次出现初始窗口时，按 §6.5.3 依次生效，中间值也可以形成或还清负债。

## 3. 对新代码的独立检查

| 轮次 | 对象 | 发现 | 处置 |
| --- | --- | --- | --- |
| 第一次 | 两个新模块 | 核心规则正确。允许从负窗口却没有标记的状态出发；对端引起的流错误算到发送方头上；没有开流与结束；一处定理弱于注释 | 增加 `agrees` 与 `sane` 前提，区分 `Breach` 与 `PeerFault`，加入 `Opens`、`Ends`，改写注释与定理 |
| 第二次 | 连接日志 | 重新使用流号会清掉负债；日志项放错位置时没有报告；RST_STREAM 与带 END_STREAM 的 HEADERS 没有结束发送 | 记录用过的流号，增加 `BadLog` 与 `closes`，补充例子 |
| 第三次 | 第二次之后的连接日志、[角色入口清单](hf-role-entry.md) | 判定逻辑没有发现中等以上的问题，合法发送者未被误判，违规发送者未被放过。`sane` 没有要求活动流都在用过的流号内，`Opens` 的记录位置说明不足。入口清单有两项会拒绝合法实现（`CompliantPRun`、`HFOriginInstant.exchange`），另有六处说明不准或缺漏 | `sane` 增加该条件并重新证明，注释写明位置。清单的八处全部改正：前两项移到限定范围的说明，补上 HTTP/2 推送、CONNECT 目标、Host 语法、列表字段合并与未处理请求的重试 |

## 4. 三份旧记录中的待复核项

| 旧记录 | 当时的保留 | 现在的状态 |
| --- | --- | --- |
| 公共语义 | HFCacheAdmission 的验证属于自检 | 由本文件复核 |
| HTTP/2 | 对队列状态范围和 `after_reduction` 的修正尚需独立复核 | 由本文件复核，跨越 SETTINGS 的历史由 HFH2DebtHistory 补全 |
| HTTP/3 | HFH3PushChecked 未经另一位审查者复核；设置 2 至 5 的解释 | 由本文件复核。设置 0 不在强制错误集合内，与 RFC 9114 §7.2.4.1 一致 |
| [转发与状态接收](hf-independent-relay-status.md) | HFRelayScope 为审查后新增 | 该记录末节的“追加复核”已处理，未发现新问题，本次未重做 |
| [取消与关停](hf-independent-cancel.md) | HFH3SignalPolicy、HFDrainHistory 为补写 | 该记录的“增量复核”已处理，结论为在输入真实时通过，本次未重做 |

## 5. 仍由调用方负责的条件

- 传入的条目、快照、历史、额度和时刻来自同一次执行。
- 缓存的跨方法复用由 `permits_method` 给出，规约没有证明具体注册表正确。
- 推送的可缓存性、安全方法与权威性判定由外部提供。
- 实现程序没有与 Rocq 定义作机器证明的对应，Python 判定器只提供测试证据。
