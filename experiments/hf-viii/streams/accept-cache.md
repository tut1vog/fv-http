# RFC 9111 集成缓存验收

在 streams 目录运行 `python3 -B -m unittest -v test_accept_cache`。依据本地 RFC 9111 XML，通过 Service 事件接口逐字节交付。首轮 6 个方法，5 个通过，1 个失败。失败项属于 /item 范围扩展，保留普通断言。

## 首轮发现

第 0 秒 GET /item 得到 alpha。第 10 秒 GET 携带 If-None-Match `"x"` 和 Range `bytes=1-2`。代理把自身的 `"1"` 加入列表，源站返回 304，标签为 `"1"`。下游得到 206 和 lp。§4.3.2 允许不合并标签，但合并后仅命中缓存标签时要求使用更新后的完整响应生成 200。HFCacheValidateUpdate.answer_304、needs_full 和 union_reuses_update 已有相应约束。cache_proxy.py 在更新后再次调用 Entry.answer 并按原请求截取范围。CACHE.md 与 SESSION.md 未要求 /item 支持范围，这一失败来自可达的额外行为。回归允许原样转发，此时既定源站忽略该范围并返回完整 200。

## 通过项与判据

* §§3、3.5、4、4.4 和 5.2.2.5。九种版本组合各自冷启动。带 Authorization 的请求只收到 max-age=10，不能据此共享给后续请求。测试只发合成字段，不执行身份认证。POST 写穿，no-store 响应未成为新副本，后续 GET 联系源站并读取新内容。对照 HFCachePolicyStore 和 HFCacheStatusDelivery。
* §§3、3.3、4 与 5.2。另用手写 HTTP/1.1 源站响应接入三种下游。带显式寿命的 no-store、private、单段 206，以及缺少存储依据的 302、412、500 均未直接满足后续完整 GET。后者用 max-stale 探测零寿命条目。206 可以存储，但不能用这两个字节回答完整请求。对照 HFCacheRange 和 HFCacheValidateRequest。
* §§4、4.2、4.3 和 5.2。核对代理转发指令、未命中与过期时的 If-Match、命中时忽略源站专用条件、Age、寿命等于年龄时的验证、标签并集、更新后的 Date 和弱比较。对照 HFCacheAdmission、HFCacheValidateRequest 和 HFCacheValidateUpdate。

存储、选择命中、合并标签及采用请求 no-store 是本实现的选择。§5.2.1 允许不实现请求指令。测试固定这些选择以触发后续义务，也记录未主动附加验证器的行为。外部未观察到复用不能证明内存未写入。合成响应超出日常应用输出。未穷举扩展、跨源、变体、断网、分段重组或并发。

## 修订后

六个方法全部通过。仅在代理扩充已有客户端标签列表、304 的标签不匹配客户端而命中缓存副本时，代理改用更新后的完整响应。代理自测另查九种版本组合，保留没有客户端列表的正常范围验证及命中客户端标签时的 304。
