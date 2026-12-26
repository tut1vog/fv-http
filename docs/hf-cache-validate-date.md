# 用完整时间选择和验证缓存条目

[HFCacheValidateDate.v](../theories/HFCacheValidateDate.v) 衔接 RFC 9110 §5.6.7 与 RFC 9111 §§4、4.1、4.3。原有 [HFCacheValidate](../theories/HFCacheValidate.v) 和 [HFCacheValidateUpdate](../theories/HFCacheValidateUpdate.v) 已经按秒比较。差异发生在读取 RFC 850 两位年份的日期时，旧接口只用当前年份确定 50 年窗口。

以 2026 年 1 月 1 日 00:00:00 UTC 为观察时刻，`Thursday, 01-Jan-76 00:00:01 GMT` 超过未来 50 年一秒。仅用年份会得到 2076 年，完整日期读取得到 1976 年。`boundary_second` 验证了这两个解析结果。此差异可能改变 Date 排序、Last-Modified 匹配及强度判断。

## 调用顺序

1. 固定有效的 UTC 观察时刻 `t`，使用与新鲜度计算相同的配置和日期来源。对缓存响应按 `k_date_ci` 处理大小写。`calendar_agrees` 证明 `stamp` 与时间模块的标准日历一致，无法取得唯一有效 Date 时取接收时间。
2. 用 `choose_at` 在可用候选中应用变体偏好、缺失 Vary 的建议和 Date 排序。`chosen_latest` 检查与有有效 Vary 的候选同分时的日期约束。可用性仍由调用方接入实际新鲜度或验证许可。
3. 构造验证请求时用 `generating_at`。只有一个候选、不请求子范围、存在 Last-Modified 且没有例外理由时，`include_modified` 要求 If-Modified-Since 对应同一时刻。条件字段使用 [HFConditionalDate](../theories/HFConditionalDate.v) 的完整日期读取。评估客户端条件时用 `decision_at`，由外层负责检查候选资格和是否选择评估。缺失 Last-Modified 时可按既有策略使用 Date 或接收时间，`no_strong_fallback` 排除据此满足日期型 If-Range。
4. 收到 304 后用 `validation_at`。先按目标和变体等条件确定候选，再按强、弱、无验证器的顺序筛选。`all_strong_updates` 确定全部强匹配项，`weak_newest` 要求弱匹配只更新最近的一项。HEAD 的字段等价回调可用 `head_equal`，由调用方提供其他字段的比较规则。

## 旧接口适用域

以下是充分条件。先要求 `c_year t = k_year c`，再对相关字段检查 `stable`。它允许 IMF-fixdate 和 asctime，并要求成功解析的 RFC 850 日期不超出完整时间窗口。对于响应字段，先按配置处理大小写再检查。单值读取遇到缺失或多值时双方都不产生日期。

| 证明 | 需要检查的输入 |
| --- | --- |
| `selection_agrees` | 数据库中每个条目的 Date 和 Last-Modified |
| `targets_agree`、`validation_agrees` | 304 和初选集合中每个条目的 Date 和 Last-Modified |
| `decision_agrees` | 当前条目的 Date 和 Last-Modified，以及请求的 If-Modified-Since 和 If-Range |

在适用域内可把 `validation_at` 转回原验证关系，继续使用既有的变更对和保存证明。域外应直接使用完整时间关系，不能假定旧验证结果相同。生成路径这里只证明了单一候选的日期义务。未证明任意日期恢复策略、跨时刻重解析或并发缓存的一致性。存储时已解释的日期应保留其原始时间语义，调用者需保证使用一致的观察上下文。

## 不同接收时刻的组合

[HFCacheReceipt](../theories/HFCacheReceipt.v) 为每个保存条目保留字段名称到接收时刻的映射。history 由有效的初始接收和若干次更新构造。更新时只有实际替换的字段采用新时刻。changed、unchanged 和 retained_lm 给出读取结果，未改写原始报文字节。同一字符串在两个字段或两次接收中可能有不同的完整日期。

validation 按初选条件依序取出候选，再将新响应的验证器与各条目原有的时间解释比较。all_strong 给出强匹配的全部更新对象。single_weak 对弱匹配给出唯一被选中的条目，且其响应日期不早于其余匹配项。preserved 将实际更新对追溯到旧数据库，并证明新条目的字段接收历史和响应时刻成立。存储许可、授权和实际响应发送仍需另行校验。

series 和 lifetime 分别使用 Date 与 Expires 的接收上下文。两者在各自输入上与单一日历读取一致时，same_series、same_lifetime 允许复用原有时间线和寿命证明。单次接收由 single_receipt 直接满足。跨多次更新且解释不同的情况不能径直套用单一日历的 hit。

## 区分闰秒和下一分钟

[HFCacheInstant](../theories/HFCacheInstant.v) 处理命中时的日期条件与候选排序。arrival 保存每条记录最近一次接收的完整时间。arrived 核对其来自初次接收或实际刷新。Last-Modified、Date 继续按各自的字段接收时间解释。Date 或接收时刻可以为 If-Modified-Since 提供后备值，但不能充当 If-Range 的强修改日期。latest_date、modified_at_midnight 和 exact_range 区分 2016 年末闰秒与下一分钟。served 将实际条件结果、同一条目、年龄与可复用性一起检查。只有满足 recorded、ordered_dates、safe 等兼容前提时，才能通过 served_same 沿用原有秒数比较。持续时间仍由缓存年龄策略单独计算。

[验证请求生成](../theories/HFCacheInstantGenerate.v)按接收时确定的完整日历值检查发出的验证器。supplies 区分原样保留的请求值与新生成的值。仅有一个无标签条目且不是子范围时，exact_date 要求提供同一修改时刻。changed_date 要求改写后使用 IMF-fixdate。仅转发冲突的客户端条件时，不可把它当成缓存已发起对该条目的验证。

[验证后的更新](../theories/HFCacheInstantUpdate.v)沿用各字段的接收时间。304 含强验证器时更新所有强匹配，只有弱验证器时从匹配项中选日期最近的一项。没有验证器时保留唯一无验证器条目的规则。validation_same 给出可改用秒数投影的前提。对于 HEAD，head_equal 用本次接收时间读取新值，用原接收时间读取旧值。ETag 与长度的比较仍由调用方提供。head_changed 保留有理由偏离建议的空间，no_head_refresh 展示没有例外理由时，两个相邻时刻不能相互刷新。
