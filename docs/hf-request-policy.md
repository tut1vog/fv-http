# 请求方法、上下文、认证与协商

[逐项索引](../evidence/hf/request-policy-links.tsv)包括 RFC 9110 §§9–12 新增的 98 处关键词和 54 节。CONNECT 及已有的期待处理条款沿用其他索引。两个补充模块共 43 条定理、引理和例子。索引中的同一条款有时需要同时读取多个声明，例如客户端约束、服务器动作及缓存许可。仅满足其中一项不能推出完整合规性。

## 方法和重试

[HFRequestPolicy](../theories/HFRequestPolicy.v) 和 [HFMethod](../theories/HFMethod.v) 共同使用应用事实和 HTTP 观测结果。support 只规定通用服务器必须实现 GET、HEAD。资源当前允许的方法另行判断。未实现时建议 501，已实现但目标不允许时建议 405。响应 405 必须给出 Allow，空列表也要发送字段。

[自动重试](https://www.rfc-editor.org/rfc/rfc9110.html#section-9.2.2)对客户端使用方法幂等性，对代理还提到请求幂等性。在已知某个请求幂等但方法本身不保证幂等时，两种解释可能不同。

| automatic 的参数 | 代理的必要证据 |
| --- | --- |
| ByMethod | 方法本身幂等，与 HFClient.MayRetry 一致 |
| ByRequest | 方法幂等或知道本次请求语义幂等 |

distinct_readings 构造两种解释的差异。只知道原操作未执行，仍不足以让代理自动重试非幂等请求。Should 下二者都不自动重试上一次失败的自动重试。引用此处证明时须注明解释，不能把保守解释下得到的结论直接推广到另一种解释。安全性和幂等性针对请求的预期效果，日志、修订历史等副作用另行记录。

按 [RFC 9110 §9.3](https://www.rfc-editor.org/rfc/rfc9110.html#section-9.3) 选择已发请求的分支时，还须检查以下条件。

- GET、HEAD、DELETE 的请求内容建议仅在直达且来源已表明支持时发送。来源不应依赖私下约定接收内容。HEAD 响应不含内容，字段参照同一 GET，可省略只在生成内容时确定的字段。
- POST 创建资源时，建议 201、指向主要新资源的 Location 和描述结果并提及新资源的表示。若结果等价于已有表示，可用 303 指向已有资源。只有明确新鲜度和匹配目标的 Content-Location 才能进入 POST 缓存复用判断。reuse_as 仅检查方法，还要满足 HFCachePolicyStore、HFCachePolicyUse 的其余条件。
- PUT 完成创建后返回 201，修改已有表示返回 200 或 204。若另一个资源才是期望目标，发送合适的重定向，客户端可决定是否继续。put_review 把转换、重配置和解释性拒绝分开。对未知头字段和尾部字段，建议都不存为资源状态。成功响应的验证器要求请求数据未变且验证器反映新表示。
- DELETE 的 202 表达尚待执行，204 对应已执行且不补充信息，200 携带状态说明。OPTIONS 可以选定某跳，代理不能凭空加 Max-Forwards。TRACE 的客户端敏感字段过滤和接收者反射过滤要分别检查。敏感字段分类由相应主体提供。

## 上下文和认证

[HFRequestPolicyFields](../theories/HFRequestPolicyFields.v) 对 [§10](https://www.rfc-editor.org/rfc/rfc9110.html#section-10) 补充跨版本判断。100-continue 需要内容，等待 100 前需声明该期待。客户端可等一段时间或直接发内容。HTTP/1.0 忽略期待。对于 HTTP/1.1 及以上，完整请求头带该期待并指示将有内容、且还没收到内容时，来源服务器应立即根据请求头作出最终答复或立即发 100。若仅凭头部无法决定最终结果，就必须选择后者。提前发最终答复时建议说明关闭还是继续读取。正常处理完已接受的内容后仍须发最终状态。这里的 complete 指方法、目标、头部都已收到，不能用请求体完成来代替。

From 的用户配置和机器人联络建议分别处理。未配置地址的机器人不能同时满足两项建议，需配置地址或解释例外。Referer 的去除用户信息、片段、安全来源保护和缩短路径由 HFRequestFields 给出。标识符中广告等非必要内容受禁止，版本判定、细节和第三方产品限制由 criteria 输入。TE 的 Connection 选项检查用于 HTTP/1.1，HTTP/2 和 HTTP/3 另有字段禁令。

[§11](https://www.rfc-editor.org/rfc/rfc9110.html#section-11) 的语法、保护空间和认证流程见 HFAuth、HFAccess。源站 401、代理 407 均须有适用挑战，其他响应也可带挑战。代理保留端到端的 Authorization、WWW-Authenticate、Allow。若收到的 Connection 明确点名这些字段，还需先按逐跳移除规则处理，preserved 的定理假设不含此情形。代理认证凭据由请求它的下一跳消费，协作认证可以中继。具体认证方案判定、保护空间例外、有效期以及是否支持尾部认证信息由方案提供。

## 内容协商

[§12](https://www.rfc-editor.org/rfc/rfc9110.html#section-12) 中，q_precision 直接从文法证明小数位不超过三位。数值转换不能代替语法验证。HFAccept 支持读取位于参数中间的 q，建议发送方放在最后。HFNegotiate 区分未给偏好、空字段和无可接受表示；可忽略偏好，或在无匹配时回复 406。非空 Accept-Encoding 无匹配且未排除 identity 时建议不编码。415 与内容编码无关时，禁止带 Accept-Encoding。用户缺少语言偏好控制时，不能发送 Accept-Language。

vary_permission 只检查 Vary 条件，未匹配时必须为本次请求验证所用的存储响应。有星号的 Vary 不会直接命中。星号不能由代理新添。缓存复用仍需符合 [RFC 9111 §4](https://www.rfc-editor.org/rfc/rfc9111.html#section-4) 的完整条件。

这些声明依赖应用提供判定，例如创建目标、是否对数据做过转换、何种信息算敏感。Should 与 Must 之间的差异记录在各关系中，部署若偏离建议应逐项解释。当前证据没有证明某个端点已经把全部条件绑定到同一执行，也未完成 HF-VIII 的独立实现验证。
