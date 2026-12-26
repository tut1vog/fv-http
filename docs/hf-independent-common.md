# HF 独立抽查记录 · RFC 9110 与 RFC 9111

抽查以 RFC Editor 发布的 [9110 XML](https://www.rfc-editor.org/rfc/rfc9110.xml) 和 [9111 XML](https://www.rfc-editor.org/rfc/rfc9111.xml) 为准。先读规则及例外，再沿 Rocq 定义检查调用方能取到哪些结果。以下保留修正前的判断。审查者随后编写了补充接口，因此对新代码的验证当时属于自检，后来已由他人[定向复核](hf-final-review.md)。范围限于下列路径，未逐条复核两个 RFC，也没有运行具体缓存实现。

## 修正前发现

1. **命中不代表可以计算条件。** 9110 §13.2.1 要求先作通常检查，无条件结果在 2xx 和 412 以外时忽略条件。无表示选择或修改语义的方法也要忽略。主处理关系 `HFProcessing.Processing` 的条件分支有 `HFConditional.Admit`，但 [HFCacheValidateRequest](../theories/HFCacheValidateRequest.v) 的 `evaluation` 可以独立调用。其 `Some` 分支只对候选要求在库且 `usable`，没有上述两道检查。以可复用的 GET 301 和 `If-None-Match: *` 为例，`cache_rep` 标成存在，`decision` 得出 `PNotModified`。直接据此生成 304 会掩盖重定向。404 也有同样问题。反方向，若扩展方法不选择或修改表示但有可复用 200，旧 `None` 分支仍索要跳过的理由。这里是两个入口之间缺少适用性约束，主处理关系本身已排除上述误判。
2. **安全扩展方法的重复成功例外。** 9110 §§13.1.1、13.1.4 在条件失败时禁止执行，只对看起来已经成功的状态变更允许改回 2xx。`HFProcessing.AP_already` 检查了 `x_applied` 和 `state_changing`。后者沿用 `Cache.unsafe` 的标准方法表，所有扩展都判真。若调用者错误地为安全扩展设置 `x_applied`，旧接口没有按注册表拦截。该风险依赖不一致的应用输入。

## 修正与使用

[HFCacheAdmission](../theories/HFCacheAdmission.v) 提供两处组合。旧入口仍可用于其局部命题，调用方需要显式采用新约束。

- 对**本地命中**使用 `local_hit`。先将请求目标解析成与缓存一致的 URI，给出实际候选集合、选择策略和无条件状态。这个接口限定无条件状态等于已选条目的状态。它用 `select` 固定同一条目，绑定年份及表示，再检查 `Admit`。`ignored_iff`、`cached_error`、`no_selection` 给出忽略条件的边界。此处 `None` 表示忽略，保留普通处理结果。它不指示缓存未命中。转发、重新验证和重构后状态不同的部分响应要走相应路径。
- `strict_decision` 将适用且采用 Must 或 Should 的命中接到原 `evaluation` 的实际求值分支。9110 §13.2.1 的 MUST 是默认严格读法。9111 §4.3.2 对可复用 200/206 的 SHOULD 是另列 Lax 读法的依据。该读法要求跳过有理由，仍执行第 5 步的范围检查。Should 要求缺少 Last-Modified 时采用 Date 或接收时间的替代值，见 `recommended_date`。这个值不会凭空变成强 If-Range 日期。日期适用范围限于旧年份解析与完整时间解析一致的输入，跨 RFC 850 五十年边界须另查 `HFConditionalDate` 和 `HFCacheValidateDate`。
- 对源站使用 `registered_processing`。安全方法不能进入 `OAlready`，未知扩展保守地不使用此例外。`standard_unchanged` 证明标准方法与原关系等价。即使方法不安全，仍须由应用确认本次请求确有状态变更且看起来已完成。
- `wildcard_redirect` 固定旧判定。`local_pair` 用同一个通配条件和单条目快照构造两次新入口的见证，301 忽略，200 得出未修改。示例假定条目当下可用，仅验证条件分派。Rocq 9.3.0 在临时目录编译该模块，十条定理与例证均经 `Print Assumptions` 检查为闭合。

## 同时核过的组合

| 原文范围 | 声明与检查结果 |
| --- | --- |
| 9110 §§9.2、9.3.3，9111 §§3、4、4.4 | `HFMethod.standard_table` 区分安全、幂等、可缓存。PUT 和 DELETE 幂等，仍触发写穿。`HFCachePolicyStore.post_rule` 对 POST 要求显式新鲜度和相同目标的 Content-Location。`HFCachePolicyUse.compatible` 只允许把标准 POST 副本用于 GET/HEAD。还要独立组合 `through` 的上游先后顺序和 `HFCacheRangeInvalidation.event`。不安全或安全性未知的方法收到 2xx/3xx 时，目标的各变体都受影响，可选额外目标限同源。 |
| 9111 §§3、3.5、5.2.1、5.2.2 | `admission` 对标准策略逐项约束方法、最终状态、状态支持、禁止存储、共享限制、授权和存储依据。`HFCacheStorage.disposition` 保留 must-understand 配合 no-store 的 SHOULD 及有理由偏离的余地。请求指令整体可选，选择遵循 no-store 后，还要用 `storage` 检查即时交换各副本的持久化与尽力清理。已缓存命中与新写入分开。`only_cached` 仅在选择遵循且没有例外时要求匹配的副本或 504。 |
| 9111 §§4、4.1、4.2.4 | `permission_to_use` 的未验证分支检查未失效、时钟、Age 和所有 no-cache 限制。断连可提供陈旧复用许可，仍受 `forbids_stale` 中 must-revalidate 以及共享缓存的 proxy-revalidate、s-maxage 约束。单条许可不能决定多个变体的优先级，还须检查 `select` 的匹配、偏好和 Date 排序。 |
| 9110 §§13.1–13.2，9111 §§4.3.1–4.3.2 | `generating.every_tag` 必须带相关标签，`include_lm` 对单副本非子范围请求保留 SHOULD 例外。`received_conditions` 去掉仅适用源站的 If-Match 和 If-Unmodified-Since。`step34` 先用弱比较处理 If-None-Match，有该条件时跳过 If-Modified-Since。`union` 为额外标签保留来源，部分副本需通过 `fully_satisfies`。 |
| 9111 §§4.3.4–4.3.5 | `HFCacheValidateUpdate.targets` 对强验证器取所有强匹配，空集也不降级。只有弱验证器时按 Date 取最近匹配，无验证器时要求唯一且同样无验证器。`validation.changes_exact` 逐项更新。HEAD 200 的 `head_effect` 允许有理由偏离更新或判旧的建议，但一旦更新，仍强制按 §3.2 合并字段。 |

**实现接入前提**　`usable` 中的 `allowed_now`、`permits_method` 等是外部事实。必须用同一请求、完整快照、时钟和实际输出证明复用许可，验证成功要指向该条目本次有效的更新。选择器、存储策略、写穿和失效关系不会仅因导入模块而自动生效。例外理由、注册表、日期可信度与应用事实也要独立取证。本文未证明这些输入的来源或并发更新的一致性。
