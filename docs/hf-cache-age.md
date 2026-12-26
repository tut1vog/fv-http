# HF-M2 缓存新鲜度与 Age

本批按 [RFC 9111 §1.2.2](https://www.rfc-editor.org/rfc/rfc9111.html#section-1.2.2)、[§4.2](https://www.rfc-editor.org/rfc/rfc9111.html#section-4.2)、[§5.1](https://www.rfc-editor.org/rfc/rfc9111.html#section-5.1) 和 [§5.3](https://www.rfc-editor.org/rfc/rfc9111.html#section-5.3)核对。另覆盖 [§4](https://www.rfc-editor.org/rfc/rfc9111.html#section-4) 和 [§5.2](https://www.rfc-editor.org/rfc/rfc9111.html#section-5.2) 中影响未验证复用的部分义务。逐项声明见[缓存追溯表](../evidence/hf/cache-links.tsv)。

## 输入及算术

[HFCacheAge](../theories/HFCacheAge.v) 使用二进制自然数。parse 只接受至少一个十进制数字，整串须合法。精确算术保留全部位。有限精度策略在读入、加法、求时间差等发生上溢时使用 2147483648 或该实现可方便表示的最大正数。前者可以直接按文本输出，即使内部字长不足。建议给非负整数至少 31 位。不能把超过 2147483648 的所有输入一律截断到这个值，较宽的字长可能精确容纳它们。overflow_value、overflow_sum、residence_overflow 分别核对输入与后续计算。cap_stable 证明重复应用同一转换不再改变结果。

普通接收路径按列表语法去除空项后取第一个成员。该成员非法就忽略 Age，不用后面的值替代。无可用值时取 0。interpretation 单列偏离两项建议所需的理由，选出的值须可表示。出现 Age 意味着这次请求没有由源站生成或成功验证该响应。反方向无法推断，见 absence_ambiguous。

取产生当前存储条目的请求发起、响应到达和当前三个有序时刻。成功验证后应更新基准。响应日期缺失时使用到达时刻。按以下步骤计算年龄。

1. 校正值为输入年龄加响应到达时刻与请求发起时刻之差。
2. 可以直接以校正值作为初始年龄。需要照顾可能没有正确写入 Age 的旧缓存时，保守算法取校正值与表观年龄中较大的一个。表观年龄为响应到达时刻减去响应日期，不得低于 0。
3. 初始年龄加上响应到达后在本缓存驻留的时间，得到当前年龄。legacy_current 将已有 Cache.current_age 接到保守选择。
4. 每次未经验证复用时必须用当前年龄替换所有 Age，输出唯一一项。emit 是一个构造，hit_age 对任意符合约束的字段顺序给出结论。wire 用已有十进制规约描述输出，不要求实现按一元自然数分配存储。

## 寿命与日期

[HFCacheAgeFresh](../theories/HFCacheAgeFresh.v) 的 lifetime_source 先检查共享缓存适用的 s-maxage，再检查 max-age，然后才考虑 Expires 与响应日期之差。已命中的时长指令覆盖 Expires，包括非法的 Expires。需要使用 Expires 时，非法值按已过期处理。无时钟源站仅能使用固定在过去的值，或使用由有时钟系统与该资源关联的值。没有把一年当作最大生存期。

重复值可选择采用首值或按已过期处理。非法时长通常按零处理，非合规输入的恢复策略另行给定。冲突时还要满足限制复用的指令，例如 max-age 不解除 no-cache。没有显式有效期时，可以在状态码允许启发式缓存或有明确可缓存依据时使用估计算法，也可以不使用。Last-Modified 间隔的某个比例是一种算法选择。带查询的目标没有被排除。

date_policy 默认按不区分大小写的 HTTP 日期读取，只接受语法支持的时区。偏离建议须提供理由，任何路径都不能让本机时区影响结果。no_zone_effect 证明更换本地时区选项不改变算术时间线和显式寿命。nearest_before 要求选取不晚于收到的 Expires 的最近可表示时刻。nearest_tick 给出固定秒数时钟格上的构造。比如每 60 秒一格，收到时刻 179 就向下取到 120。

## 复用关口

[HFCacheAgeServe](../theories/HFCacheAgeServe.v) 中 hit 针对未重新验证的命中。调用者须另外检查请求匹配、变体、授权、失效、范围、缓存键和其余准入条件。该关系要求存在时钟。新鲜条件采用严格小于，年龄等于寿命时已经不新鲜。请求的 max-age、min-fresh 和 no-cache 偏好与接收方强制执行的条件分开。

- 未经验证不可复用无参数的 no-cache 响应。若采用带字段名的形式，必须从实际输出中排除所有列出的字段。
- 对已陈旧的响应，先排除禁止复用的适用指令。即使断网也不能绕过 must-revalidate。共享缓存还须检查 proxy-revalidate 和 s-maxage。额外扩展指令造成的禁止同样优先。
- 通过该检查后还必须断网或有明确许可。max-stale 可以无参数或给出允许超时的上界。其他许可需要具体依据，例如适用的扩展指令或明确的外部约定。禁止与许可并存时禁止优先。
- 断网且必须重新验证时应答错误。通常返回 504，允许更适用的错误或有理由偏离建议。offline_duty 表示这条分支，不能把所有断网请求都判为 504。

[HFCacheAgeEx](../theories/HFCacheAgeEx.v) 包括大于 64 位的输入、计算溢出、首成员错误、两种初始年龄、重复指令、过期边界和完整的未验证命中见证。no_validation_hit 中请求发起于 5，响应到达于 10，首个 Age 为 6，在时刻 14 得到当前年龄 15，并将原字段替换。

## 尚需接入的事实

时钟读数、有效扩展、是否断网、外部许可和偏离建议的依据由调用方提供。内部时间早于请求发起等异常情况要先恢复到有序时间线。模型没有从真实时钟事件证明这一点。日期解析沿用已有 HTTP 日期规约。没有覆盖所有非法指令的恢复算法、扩展的重写语义或真实存储失效后的网络验证事件。通过本节的检查仅说明年龄与新鲜度部分满足所列前提。

## 以接收时刻为准的日历

[共享缓存实验](../experiments/hf-viii/cache/README.md)发现，仅有当前年份不足以遵守 [RFC 9110 §5.6.7](https://www.rfc-editor.org/rfc/rfc9110.html#section-5.6.7) 的五十年限制。standard_calendar 现在按大小写策略规范化后调用 HFFieldPolicyDate.ReadDate。rank_correct 证明二进制比较与月、日、时、分、秒的排列一致。decoded_date 要求即使实现有例外处理，也必须保留成功读取的值。old_expires 复现超过界线一秒的实际案例。

HFCacheAgeServe.dated 将 received_utc 固定到 s_resp_time。抽象时间以公历 0000 年 1 月 1 日为原点。输入 Unix 秒数时须统一加上 Conditional.unix_offset，比较年龄时相同偏移相消。日期以接收时刻解释，保存后不因一次后续复用跨过五十年阈值而改变。校验多个保存时间不同的条目时需要分别保留接收上下文。

另见[不同接收时刻的组合](hf-cache-validate-date.md#不同接收时刻的组合)和[条件请求处理入口](hf-conditional-date.md)。
