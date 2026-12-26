# HF-VIII 源服务器 UTC 盲测

仅读取分发的 theories/*.v，初测按 hf-utc-1758 核对，复验使用 hf-civil-1801。Python 实现无导入。

- Conditional.v 的 civil_ok、三种日期读取器及 Origin.v 的 weekday、imf_render 决定格式。星期只校验拼写，读入时不核对日期。年份含 0000，秒允许 60，规约没有限制插入时刻。Spec.v 的 field_values 保留字段值原字节，假定调用方已经完成字段行边缘空白处理。
- HFFieldPolicyDate.v 的 ReadDate 先按 rfc850_year 选年并验证，再按完整时间严格超过 50 年才退百年，退后重新验证。年份差恰好 50 时第一步保留当前世纪的候选，因此有些过去 50 年的值不会前移。沿用自然数减法下限 0。
- HFConditionalInstant.v 的 order、last_modified、verdict_at 和 run 是本次依据。民用时间元组直接比较，可以区分闰秒和下一分钟。把 last_modified now modified 的结果同时作为返回的日期和条件所用 lm。初测时 ready 单独接收 lm，原始修改时间与它的关系留待确认。
- 无标签时只有星号匹配现有表示。先判 If-Match 或 If-Unmodified-Since，再判 If-None-Match 或 GET/HEAD 的 If-Modified-Since。按推荐路径执行 304。日期字段重复或无效时忽略该时间条件。依 HFConditionalDate.v 的 range_field、last_step 和 Conditional.v 的 step5，存在但重复、无效或不匹配的 If-Range 关闭部分响应。
- 仅适用于题设已准入场景，出现 Range 就代表单个有效 bytes=0-0。固定三种方法和响应体，412 按题设为空。返回的日期是选定的验证器，并不表示各状态码都要发送该字段。

已手工运行 historic、at_limit、one_second_later、leap_century、Leap 边界及一组条件优先级、重复字段和范围断言。另对 0000 至 9999 年的 3 月 1 日做了渲染回读测试。回读本身不能证明星期正确。

## hf-civil-1801 复验

HFOriginInstant.v 解答了初测疑点。selected 选择 last_modified org meta，exchange 将其传给 processing，shared_value 证明渲染和条件判断共用该民用时间，execute 将同一值传入 run。规约允许 now 与 org 分开传递，题设只有一个时钟参数，因此用 now 同时表示解析参照时间和响应生成时间，用 modified 表示 meta。实现无需修改。

复现 future_metadata 的闰秒与次日零点，另测普通相邻两秒。每组均验证未来元数据截断后 If-Modified-Since 返回 304、If-Unmodified-Since 允许 PUT、If-Range 允许 206，以及调换时间后保留较早的修改时间。八项断言均核对返回日期、状态和响应体，全部通过。
