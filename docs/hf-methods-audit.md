# RFC 9110 §§9–13 的角色核对

`HFMethodsAudit.v` 对接现有方法、缓存、认证、协商和前置条件关系。逐项结论见 `evidence/hf/review/9110-methods.tsv`。表中 checked 指所列角色在说明的模型范围内满足该规则。

## 方法和缓存

`saved_method` 将完整及部分存储归约到标准准入条件。`not_storable` 排除 PUT、DELETE、CONNECT、OPTIONS 和 TRACE。`write_invalidates` 在收到成功 PUT 或 DELETE 的缓存执行失效事件后，证明同一目标仍在库内的每个变体都已标记失效。移除的条目自然不在结果列表中。上述准入结论针对未启用覆盖指令的标准策略。

`post_requirements` 同时要求显式新鲜度与唯一的 Content-Location，由实现的 same_location 判定目标等价。`reuse_checks` 抽取后续方法兼容性，并证明遇到无参数 no-cache 必须重新验证。`target_independent` 仅表明替换正文不会改变 HTTP/1.1 目标重建与方法令牌，应用如何解释请求仍需另查。

## 字段和偏好

`highest_known` 核对源站和代理两类质询的凭据与钱包排名。`auth_info_unchanged` 保留 Connection 未提名的 Authentication-Info。逐跳提名与端到端保留的交界仍列为 partial。

`response_preferences` 验证同资源后续请求可以读取响应中列出的媒体范围和内容编码。客户端选择遵循媒体偏好时，`preferred_type` 给出实际 Content-Type 的正权重证据。`highest_positive` 在同用途可用编码列表中排除零权重并选出最高者。无编码的默认可接受性另由 CodingWeight 处理。

注册表、可配置默认偏好和语言提示是作者或用户界面的策略输入。`english_fallback` 展示仅选 en-gb 时基本过滤会遗漏 en-US，加上 en 后能匹配。此例只展示一种可行提示方式。

## 条件扩展和执行顺序

`unknown_safe` 检查扩展的部署依据。`conditional_order` 要求小写、无重复的完整列表，过滤扩展后仍按 If-Match、If-Unmodified-Since、If-None-Match、If-Modified-Since、If-Range 排列。`custom_condition` 给出一个插入位置示例。该列表约束扩展规范，未实现扩展自身的求值器。

`local_order` 覆盖 Should 层已通过常规检查、准备本地处理的请求。缓存转发、Lax 解释和时钟来源仍需单独核对。
