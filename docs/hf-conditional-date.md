# 条件请求的完整接收时间

RFC 9110 §5.6.7（`section-5.6.7-18`）要求接收方在解释 RFC 850 两位年份时判断日期是否超过未来五十年。若候选年份恰好是当前年份加五十，月、日和时分秒仍可能改变结果。这个差异会沿 §13.1.3 至 §13.1.5 进入 §13.2.2 的条件判定。

## 使用范围

`HFConditionalDate.admitted now lv x q v` 将有效的当前民用时间、`HFConditional.Admit` 与新关系 `PrecAt` 组合。调用者提供同一接收时刻的 UTC `civil`，以及已经选定的表示和 Last-Modified。三个条件字段均使用 `HFFieldPolicyDate.ReadDate now`，再通过 `to_seconds` 与既有上下文中的时间比较。

- `single_date` 只读取单个 If-Modified-Since 或 If-Unmodified-Since 值。重复或无法解析时跳过对应日期条件。
- `range_field` 优先识别完整实体标签。没有 If-Range 和提供了无效 If-Range 仍是两种情况。后者不开放范围，日期分支仍由 `step5` 检查强验证器及精确相等。
- `decide` 保留 If-Match、If-None-Match 的优先级和角色限制。`strict_order` 证明 Should 层的唯一判定。`optional_skip` 保留原关系在 Must、Lax 下的额外选择，不能绕过先前失败的 If-Match 或 If-Unmodified-Since。

## 处理与执行入口

调用 `HFProcessingDate.ProcessingAt now lv x q o` 描述允许的处理结果，调用 `HFProcessingDate.execAt now x q bnd b` 选取一个具体结果。接收方负责提供有效 UTC 时间。`execAt_level` 证明在时间有效、上下文良构、基础响应和分隔符满足原处理入口条件时，执行结果符合新关系。证明不要求新旧日期读法一致。

通过准入检查后，304、412、已完成操作的成功响应和继续处理均使用 `PrecAt`。若继续处理，`HFProcessing.RangeResult` 负责普通响应、206、416 和无效范围拒绝。`open_gate` 从新版判定直接推出开放范围时方法为 GET 且有 Range 字段。`exec_range_result` 将这两个条件接到已有的 `exec_range`，使范围处理独立于日期读取器。

原有 `HFProcessing.Processing`、`exec` 和 `exec_range_sound` 继续提供原接口。新关系保留未准入时的处理及原转发规则。已选表示的 Last-Modified、缓存角色和 `FwdCache` 为转发添加本地验证器时使用的 `own_date` 未在这里重新解释。调用旧入口的上层关系也不会自动切换到新入口。

## 等价适用域

`compatible_prec` 证明只要 `compatible now x q` 成立，任意规则层级和判定下，`PrecAt now lv x q v` 与 `Prec lv x q S1 v` 等价。该前提比较两项可选日期和 If-Range 的完整解析结果。它是充分条件，某项被更高优先级的条件遮蔽时，即使解析不同，判定也可能一致。

同一前提下，`compatible_processing` 证明两版处理关系允许完全相同的结果，`compatible_exec` 证明给定相同基础响应和分隔符时，两版执行函数返回相同结果。

`safe_domain` 给出从输入检查上述前提的方法。上下文年份应与当前时间的年份相同。对三个字段中的单值，若 IMF-fixdate 未匹配且 RFC 850 成功解析，则候选时间不能超过五十年边界。标准 IMF-fixdate、未进入 RFC 850 成功分支的值和非单值字段均不需要额外的世纪修正。`stable_read` 证明这一条件下两个日期读取器相同。

## 一秒之差

`HFConditionalDateEx.split_year` 使用接收时间 2025-01-01 00:00:00 UTC 和字段值 `Wednesday, 01-Jan-75 00:00:01 GMT`。只看年份得到 2075，完整接收时间得到 1975。接收时间再晚一秒时，候选日期正好在五十年边界上，完整读取也保留 2075。

下表为源服务器上 Should 层的 GET 判定。前两行取 Last-Modified 晚于上述 1975 时刻且不晚于上述 2075 时刻，例如 2000 年 1 月 1 日 00:00:01 UTC。最后一行提供 Range，并以该 1975 时刻为强验证器。

| 条件 | 只看年份 | 完整时间 | 证明 |
|---|---|---|---|
| If-Modified-Since | VNotModified | VGo false | `modified_change`、`different_verdict` |
| If-Unmodified-Since | VGo false | VFail true | `unmodified_change` |
| If-Range | VGo false | VGo true | `range_change` |

`VFail true` 保留已完成操作的例外资格。`VGo true` 表示通过范围条件，后续仍需检查范围能否满足。反例使用符号时间戳及 `stamp_increase` 的严格单调性，避免直接展开巨大的自然数秒数。

`HFProcessingDateEx.civil_response` 把第一行的条件接到基础状态为 200 的处理入口。旧 `exec` 得到 304，新 `execAt` 选择基础响应 200。由 `changed_response` 可知，此时新版 Should 关系允许该 200，并排除所有 304 结果。

## 闰秒和日期相等

当比较涉及闰秒时，按整数秒比较可能把相邻两个时刻判为相等。对于已准入的源站请求，使用 [HFConditionalInstant.processing](../theories/HFConditionalInstant.v) 和 run，传入有效的当前时间及选定表示的完整修改时刻。ready 要求这个时刻的秒数投影和原上下文一致。调用方必须保留修改时刻的来源，从整数秒无法反推唯一值。

order 先比较年，再比较年内日历顺序。exact_match 证明在有效输入上相等当且仅当六个时间分量相同。order_seconds 仅给出非严格单调性。这个比较键不用于计算持续时间。HFValidator.LastModSent 和 lm_stamp 也使用完整时刻裁定修改时间是否超过报文生成时间。last_modified_seconds 证明投影仍等于两个秒数的最小值。

以 2016 年末闰秒和 2017 年元旦零点为例，表示在零点修改。若条件日期为前一秒，则未执行过的条件 PUT 返回 412，条件 GET 返回正文，带日期 If-Range 的 GET 返回完整正文。若修改时刻就是闰秒，强日期可开放范围，条件 GET 可返回 304。HFConditionalInstant.responses 核对这五种结果。run_sound 将执行选择接回处理关系，agrees 在判定一致时接回 execAt。未准入的请求、注册方法的额外限制和缓存命中应分别遵守对应的处理规则。

[HFOriginInstant.exchange](../theories/HFOriginInstant.v) 是有时钟且修改时间可确定的源站策略。独立实现方指出，单看 ready 无法判断条件判定的 lm 是否与实际生成的 Last-Modified 一致。现在 selected 从生成时间和原始修改时间得到公开验证器，shared_value 将其同时绑定到首部生成和比较，execute 给出完整调用。fs 是基础表示可生成的修改日期字段，最终各状态的发送要求另行适用。比较时钟与消息生成时钟可分开传入。此策略不强制其他实现使用相同的元数据来源。
