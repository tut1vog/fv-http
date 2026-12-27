# HF 独立抽查 · HTTP/2 与 HPACK

本次先按本地 RFC 9113 XML、RFC 7541 文本及 RFC 9110 §15 追踪定义和组合，再核对已有条目。审查者未参与这些定义的原始实现。下文分开记录初判和审查后由同一审查者补写的修正。这些修正后来已由他人[定向复核](hf-final-review.md)。范围限于下列路径，不据此推断全部 RFC 条款或实际服务器已通过验收。

## 初判与反例

**转发队列漏检最终状态码上界。** [RFC 9110 §15](https://www.rfc-editor.org/rfc/rfc9110.html#section-15) 规定有效范围为 100 到 599，建议客户端把越界值按 5xx 处理。取 GET 的同一响应流，先收到未终结的 103，再收到终结的 `:status 600`。在 [HFH2Fields](../theories/HFH2Fields.v) 中，`control` 允许解析这组三位数字，`send` 禁止生成。原 [HFTranslateQueue](../theories/HFTranslateQueue.v) 的 `from_two` 只要求至少 200，进而可记录 `Complete 600 []`。原 `framed` 也只查下界和严格解析回读。即使响应带 `Content-Length: 0`，状态码 600 仍能通过这一回读。这里的漏洞发生在形式化组合，未测试具体代理实现。

**负窗口下存在两种发送解读。** [§6.9.1](https://www.rfc-editor.org/rfc/rfc9113.html#section-6.9.1) 允许无额度时发送零长度终结 DATA。[§6.9.2](https://www.rfc-editor.org/rfc/rfc9113.html#section-6.9.2) 又要求缩窗产生负债后暂停新的流控帧直至恢复为正。原 `allowed_data` 和 `may_finish_empty` 将前一例外用于负值。流窗口为 −1 时仍可发空终结 DATA。若只归还 1，窗口恰为 0，单看余额也无法识别曾发生负债。不能把原结论解释为对后一条严格读法的证明。

## 修正与回归

- 队列的 HTTP/2、HTTP/3 完成结果和 HTTP/1.1 输出均检查 200 到 599。`verified_final` 与 `emitted_final` 分别覆盖入队判断和实际放行历史，后者包含本地生成的失败响应。[HFH2SendAudit](../theories/HFH2SendAudit.v) 的 `parsed_600`、`interim_then_invalid` 和 `roundtrip_insufficient` 保留反例。`invalid_received` 给出无偏离理由时按 500 解释的一个合法选择，并排除原码生成和成功转发。消息层仍能表示收到的越界三位码。缺失、重复、非三位或 101 由字段规则处理。网关如何选择本地错误和响应内容仍由 `terminal` 与 `local` 策略决定。
- 保留原零长度例外，新增可选的 `after_reduction`。以一次缩窗后的账本为起点，区间内仅处理 WINDOW_UPDATE。`wait_positive` 证明原余额为负且累计本流授信仍不能使其为正时，连空终结帧也不能发。`debt_exception` 和 `no_debt_empty` 区分负债与从未欠账的零额度。跨越下一次 SETTINGS 时须重新核对历史，本接口没有给出任意交错调度下的完整策略。跨越 SETTINGS 的严格判定现由 [HFH2DebtHistory](../theories/HFH2DebtHistory.v) 给出，并作为默认的合规判定。
- 使用 Rocq 9.3，在独立临时目录复制已有依赖后依次编译 `HFTranslateQueue.v`、`HFTranslateQueueEx.v`、`HFH2SendAudit.v`。原两条请求按序放行的正例和新增反例均通过。可在项目根目录运行 `dune build theories/HFTranslateQueueEx.vo theories/HFH2SendAudit.vo` 复验。

## 其他抽查路径与前提

| RFC 范围 | 实际核对结果及调用条件 |
|---|---|
| 9113 §§4.3、6.2、6.6、6.10 | `HFH2Envelope.to_block` 先去填充，再取优先级或承诺编号。续帧只取 END_HEADERS，保留首帧 END_STREAM。`HFH2Frames.step` 在整条连接的一个方向上只接受同一非零流号的续帧，插入其他帧或孤立续帧均为连接协议错误。未完片段没有事件。`decoded_wire` 要求末尾无待续块，普通 `run` 可停在前缀。须先解压后按流投影。 |
| 9113 §§5.1、8.1、8.3.2、8.6 | `HFH2Message.informational` 允许任意数量未终结 1xx，逐个调用 `valid`，排除 101。`closing` 限制最终响应后的 DATA 和终结尾部。`HFH2State.transition` 对预留流立即终结的 HEADERS 仍检查中间激活时的并发额度。`HFH2AuditSession.complete` 使用同一历史的双向投影，前提为已解压、设置限制固定的区间。成功 CONNECT 需另走隧道规则。 |
| 9113 §§4.3.1、6.5、6.9 | `apply_all` 顺序处理参数，遇错即停，忽略不支持的设置。`progress` 按 SETTINGS 帧排队确认，`HFH2Compression.advance` 在收到 ACK 时取已确认快照。两次单独确认先降后升，`HFHpack.acknowledge` 保留最低上限。同一帧重复参数只确认最终快照。`signed_delta` 对调用者提供的所有活动窗口作有符号调整，连接额度不变。`HFH2Frames.step` 对填充 DATA 记录完整载荷长度，`HFH2StateFlow.sent` 必须使用同一原载荷。 |
| 7541 §§2.3、4–6 | `HFHpackTable.lookup` 排除整项索引 0，首个动态索引为 62。`insert` 按未压缩长度加 32 计费，超大项清空表。`HFHpackWire.read_bits` 拒绝 EOS 和超过七位或含零的尾位。`HFHpack.parse` 仅允许块首更新容量。`scheduled` 约束发送者报告最低及最终容量，接收者无法重建私有选择。`HFHpack.connection_fault` 把解码失败接至连接级压缩错误。转发永不索引字段必须保存 `fields` 及真实复制关系，单独使用 `plain` 会丢失标记。 |

未逐项复核 Huffman 码表、所有扩展、部署资源上限或网络计时。每个方向的压缩上下文、设置快照、活动流集合与实际帧历史必须由调用者一致提供。分层定理不能单独保证这些输入来自同一连接。
