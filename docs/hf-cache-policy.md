# HTTP 缓存策略

本页给出 RFC 9111 的入口。实现者按消息流向组合 [Cache-Control 语法](../theories/HFCachePolicy.v)、[存储](../theories/HFCachePolicyStore.v)、[复用](../theories/HFCachePolicyUse.v)、[字段和范围](hf-cache-range.md)、[时间](hf-cache-age.md)及[验证](hf-cache-validate.md)。逐位置索引见 [cache-policy-links.tsv](../evidence/hf/cache-policy-links.tsv)。

## 是否启用

客户端和服务器都可以不缓存。隧道模式没有 HTTP 缓存行为。一个用户专用的缓存是私有缓存，多个用户间复用的缓存是共享缓存。角色和缓存范围分别配置。即使从不缓存，代理仍有 Cache-Control 透传和禁止改变内容的义务。

缓存键最少包含原请求方法和解析后的目标 URI。只存 GET 的实现可以省去恒定的方法分量。额外分量可包含来源站点、用户分区和 Vary 指定的请求字段。保留原请求元数据，以便以后判断授权、变体、年龄及可用范围。不要从删减后的转发副本推断原请求没有 Authorization。

## 收发和解释 Cache-Control

从各字段行按顺序读取逗号列表，识别引号及其中的转义。生成时不产生空成员，接收时按 HTTP 通用列表规则容忍合理数量的空成员。指令名称是大小写无关的 token。可选参数紧跟等号，两侧不插入空白。参数可以是 token 或 quoted-string。接收时对有参数定义的指令宜兼容两种拼写。生成时必须保留形式区别，检查完才能去引号。字段名列表比较时忽略大小写，不限已注册名称。[读取证明](../theories/HFCachePolicyWire.v)给出单条指令和已剥离首尾空白的一行与 Cache.cc 之间的关系。

| 流向 | 指令 | 生成参数 |
| --- | --- | --- |
| 双向 | max-age | 非空十进制秒数，禁止加引号 |
| 请求 | min-fresh、max-stale | 同上，max-stale 可省参数 |
| 响应 | s-maxage | 同上，必须有参数 |
| 响应 | no-cache、private | 可省参数。有参数时为字段名列表，即使只有一个名称也应使用引号。单 token 的例外要有充分理由 |
| 请求 | no-cache、only-if-cached | 无参数 |
| 双向 | no-store、no-transform | 无参数 |
| 响应 | public、must-revalidate、proxy-revalidate、must-understand | 无参数 |

请求和响应分别处理。请求指令不会自动出现在响应里。代理转发时保留收到的指令、参数、顺序和重复次数，不可因自身不认识而省去。forwards 检查实际转发字段中的指令序列，代理额外产生的指令也须满足其生成约束。若另有逐跳删除要求，例如 Connection 错误提名了整个 Cache-Control，须同时检查两项义务，不能无条件声称总有合规转发结果。

请求指令整体上是建议性的，缓存可以选择支持哪些指令。若支持，按其语义处理。max-age 给年龄上限，未同时给 max-stale 时也表示不希望收到陈旧响应。min-fresh 指明还需保持新鲜的时长。max-stale 可以给出允许陈旧的时长，省略时不指定上限。no-cache 希望先向源站验证。only-if-cached 通常要么返回满足其余条件的已存响应，要么返回 504。no-transform 表达客户端不希望转换内容。响应指令对缓存有约束力。响应 no-transform 对所有中间方都禁止转换内容。只改传输编码而保持解码内容不变不属于这种转换。

## 存储的交集

候选 st 是尚未移除字段的原始交换。admission 检查以下条件，store 给出不存、完整存储及片段存储三条路径。

1. 识别方法，已实现其全部缓存规则，且方法允许缓存。GET、HEAD、POST 有缓存定义。POST 还要求显式新鲜度信息和唯一指向本次目标的 Content-Location。未知方法没有默认缓存许可。
2. 状态为最终响应。206、304 和含 must-understand 的响应需要识别状态码并实现其所有缓存义务。304 仅用于更新。206 和未完成的响应另过范围准入检查。
3. 响应 no-store 禁止保存当前请求和响应的任何部分或用此响应服务其他请求。支持请求 no-store 时也禁止保存本次交换的任何部分，原有命中条目不受影响。按 [HFCacheStorage](../theories/HFCacheStorage.v) 对每份实际副本另检禁止故意持久化及转发后尽快尽力清除易失副本。发 must-understand 时通常也应发 no-store。支持前者且实现相应状态义务时通常应忽略后者。偏离建议要有充分理由。
4. 共享缓存遇到无限定 private 禁存。含一个或更多字段名时可放弃存储，也可剔除所列字段后保留其余部分。每次出现的限制都要满足。私有缓存可以将 private 本身作为准入依据。
5. 共享缓存收到带 Authorization 的请求须另有明确授权并满足相应条件。public、must-revalidate 和适用的 s-maxage 提供这种许可。proxy-revalidate 单独不足。
6. 还需要至少一条准入依据。public、适用的 private、Expires、max-age、共享缓存的 s-maxage、明确许可的扩展或定义为可启发式缓存的状态均可。无验证器、无过期时间的条目也可能符合要求。public 不抵消其他禁止条件。
7. 对实际保留字段另检 storage_ok，确保满足逐跳字段、排除项、指令和凭据字段的要求。响应重定向、404 或包含 Set-Cookie 都不独立构成禁止存储的条件。

响应指令的存在性、新鲜度值的有效性、能否复用是不同判断。格式异常、重复的时间值以及溢出处理见时间页。字段名受限的 private 或 no-cache 可按无限定形式保守处理。对没有定义合并规则的异常重复，特别是多条 no-cache，请在复用前逐一检查受限字段或要求验证。时间模块 no_cache_ok 使用首个值，permission_to_use 另用 all_no_cache 检查每次出现的限制。

## 从缓存服务

先核对目标、方法复用许可、变体、授权和额外分区。GET 的已存结果可服务 GET 或 HEAD。HEAD 本身不提供 GET 正文。符合条件的 POST 结果可服务后来的 GET 或 HEAD，不能用于直接满足新的 POST。对每个候选逐一计算 permission_to_use，使用固定的真实时间、策略和例外证据，再把当前可用性交给 HFCacheValidate.select 排序。在没有其他偏好区分时按 Date 取最近项。也可向上游发送带 max-age=0 或 no-cache 的请求来消除歧义。

- 验证路径需要本次交换对同一条目的成功验证证据及更新后的输出。success304 和 real_update 将 304 与真实匹配集连接。返回全新表示时按新响应处理。
- 直接路径要求未失效且有时钟。检查 no-cache，允许限定形式删掉字段。再检查新鲜或确有陈旧复用许可且没有相应禁止。按当前年龄替换整个 Age。ordinary_hit 给出无扩展时与时间模块的等价关系。
- 没有时钟每次都要重新验证。断连表示找不到到源站的路径，仍须服从禁止使用陈旧响应的指令。代理专用的 proxy-revalidate 和 s-maxage 对共享缓存产生该限制。must-revalidate 的断连错误处理见时间页。
- 合并请求时同一响应对每个请求都要单独满足复用条件。无法满足的请求仍需另行转发才能完成。through 使用唯一事务号，要求不安全方法在发出回复前已经转发并收到对应响应，未知安全性也按不安全处理。另行执行失效规则。

## 扩展、应用和保护

本地忽略不认识的指令。信息性扩展不改基本行为。行为扩展与原指令并发，只有认识该扩展且其规范在该交换上确实修改对应条件时，才能按修改后的条件处理。standard 禁用扩展。fallback 证明未知指令不能提供豁免。[勘误 9166](https://www.rfc-editor.org/errata/eid9166) 留待文档更新，涉及其他 HTTP 扩展与缓存的交互，未作为现行修订引入。本接口直接处理 Cache-Control 扩展，额外字段的作用需要其适用规范。

注册新指令要给出名称和指向规范的引用并经 IETF Review。设计时应说明重复出现、参数多余或缺失、适用方向等情况。field_registry 和 registry 记录本版字段及指令。Age、Cache-Control 和 Expires 为永久字段，Pragma 已弃用，Warning 及其代码注册表已废止。旧式 Pragma 请求可有兼容处理，响应中的 Pragma 没有等同于 no-cache 的规定语义。

[示例和可选控制](../theories/HFCachePolicyEx.v)展示不缓存、直接命中、共享授权、限定字段移除、Set-Cookie 及 504 等情形。应用在 HTTP 获取后可重新显示过期历史记录，也可选择遵守缓存指令。隐藏且用户难以控制的应用缓存应明确如何对待这些指令。缓存内容应作为敏感信息保护，私有缓存宜允许用户按来源清除条目。存储来源检查可约束意外插入，按来源站点分区可减少跨站命中时间泄露。这些措施不保证解析一致性、保密性或消除全部时间差。

## 验证边界

admission、permission_to_use、through、storage、select 和字段转发各检查不同事件，调用者需将同一真实事务和配置传给它们。外部输入包括时钟、传输和存储观察、用户和来源身份、目标 URI 解析、扩展方法与字段定义、实际支持的状态和指令、偏离建议的理由。验证成功、扩展授权和例外不能凭空设真。本文没有证明任一实际缓存实现满足这些关系，也没有将所有操作合并成并发执行器。前言、版权、目录、关键词解释、致谢、索引和作者信息不产生新的缓存操作。

## 跨事务的写入和年龄

缓存接口接收已解析的目标 URI。调用方先把请求的目标转换成该 URI，再用同一表示建立存储记录。HFCachePolicyStore.saved_exchange 对完整和部分保存都要求该目标等于存储键中的 URI。saved_post_target 将标准 POST 的显式新鲜度和 Content-Location 检查连回这次请求。URI 的等价比较仍由 same_location 负责。

HFCacheMutation.received 描述一次收到响应的状态变化。调用方提供唯一事务号、真实请求表、返回事件和对应响应。write_order 检查不安全方法在本地应答前已向上游发送并收到响应。先对旧集合应用失效规则，再选择是否存入本次响应。surviving_target 覆盖同一目标的所有旧变体。subsequent_use 要求后续服务使用新存入的条目，或为旧条目提供有效验证证据。post_without_storage 展示即使本次不保存，旧变体仍然要移除或标记。并发操作需另给真实顺序和验证来源。

验证后应使用 HFCacheReceiptServe.reuse。字段合并保留的旧 Age 不再参与最近一轮计时。same_clock_direct 只有在最近消息和合并字段的 Age 输入也相同时才能回到旧 direct 关系。参见[跨轮复验](../experiments/hf-viii/cache/assessment.md#age-after-validation)。
