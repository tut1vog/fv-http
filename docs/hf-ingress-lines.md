# HTTP/1.1 请求头未完成时的字段行义务

[HFIngressLines](../theories/HFIngressLines.v) 补充[输入复核](hf-ingress-review.md)中未完成头部的情形。适用于普通 HTTP/1.x 请求服务器，排除 message/http 封装。判定点是接收方已经读到这些完整行、尚未作出最终决定的时刻。若此前已经按限制拒绝，须在当时的前缀评价该决定。

## 已识别的行

`events p x` 按接收方选择的 `Profile` 和 `pline` 切行。连续的前导空行与请求行按 `ReqStart` 处理，等价性见 `start_ok`。仅当主版本是 1 时继续。接收方可以选择识别单 LF。首字段前以 SP 或 HTAB 起首的整行可逐行忽略，否则扫描在该处停止，是否拒绝仍由 §2.2 约束。字段名已识别后，同样的起首字节表示续行。空行终止字段区，后面的正文、尾字段和下一条请求均不参与本次扫描。

`reaches` 给出从头部起点到某行的路径，`recorded` 证明已到达的行不会因后面缺少空行而丢失。`event_source` 反向给出每个事件的请求行、路径和对应字段行。扫描检查字段名及分隔符，值的合法性留给原有解析器。尚未结束的行、无法识别的字段名或行切分失败会停止扫描。空结果不能证明请求合法。

## 接收判定

* [§5.1](https://www.rfc-editor.org/rfc/rfc9112.html#section-5.1) 的 `gap_priority` 对合法字段名与冒号之间非空的 SP、HTAB 序列强制 400。诊断在首处这样的空白停止，不受展开折行选择影响。
* [§5.2](https://www.rfc-editor.org/rfc/rfc9112.html#section-5.2) 的 `fold_choices` 允许 400 或在解释和转发之前展开每处折行。`replay` 逆序累积字段，按 `Spec.F_obs_fold` 去掉交界处的空白，每次独立选正数个 SP。成功读取时 `fields_of` 恢复原顺序，并要求转换、去除首尾空白后的字段与请求完全相同。待收齐时展开仅是前缀见证。
* `lines_checked` 在这两类拒绝之外保留 `checked`，`unchanged` 和 `lines_total` 分别证明无此类事件时的等价性和所有输入上至少有一个选择。该入口约束接收判定，未规定首次响应时序、关闭、跨次扫描展开选择的一致性或实际转发行为。连接调用方仍须记录已处理的前缀及所用字段，核对响应和复用义务。

[例证](../theories/HFIngressLinesEx.v) 中 `old_silence` 与 `require_reply` 对照末尾缺空行时同一输入的处理。`different_widths` 对两处折行分别选两个和一个 SP，允许展开后继续等待，也允许拒绝。禁用展开时不能等待。`boundaries` 检查首字段前空白、头部终点、未结束的行及单 LF 策略。

对应 [RFC 9112 原文位置](../evidence/hf/h1-coverage-links.tsv) 为 `9112:section-2.2-3#1`、`9112:section-2.2-8#1`、`9112:section-5.1-2#1` 和 `9112:section-5.2-4#1`。已核准勘误 7744、8284 未改动这些义务。7214、7633、9284 已被拒绝。
