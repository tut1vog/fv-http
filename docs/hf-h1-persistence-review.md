# HTTP/1.1 持久连接的三个边界

[HFH1PersistenceReview](../theories/HFH1PersistenceReview.v) 核对 [RFC 9112 §9.3](https://www.rfc-editor.org/rfc/rfc9112.html#section-9.3)。前两项给原状态机增加路径条件，第三项直接在原服务端运行上证明。源键对应审计表中的段落和关键词序号。

| 源键 | 结论 | 适用范围 |
| --- | --- | --- |
| 9112:section-9.3-5#1 | `server_signal`、`early_signal` | 不支持持久连接时，每条非 1xx 响应都须含 close。每次 `SStep` 后检查已记录响应组和提前排队的响应，保证在首次写出前就能拒绝缺少信号的响应。 |
| 9112:section-9.3-6#1 | `may_start`、`no_further_start`、`no_more_after_10` | 依照 `K_start` 的发送条件，若收到的各条响应均允许持久连接，就可追加请求。一旦收到无 keep-alive 的 HTTP/1.0 响应，即使它是中间响应，此后已发请求列表也不再增长。仍允许处理在途消息。 |
| 9112:section-9.3-7#1 | `drain_prefix`、`drain_or_close`、`unread_after_final` | 提前发送最终响应后，若服务器尚在处理正文、排空拒绝的请求或已经停止读取，则到达 `HFExpectConn.ConnSettled` 时，必须能找到一次完整消费请求的转换，或已关闭写端。 |

`server_run` 和 `client_run` 分别把受限路径投影回原有的 `SRun` 和 `KRun`。原关系仍可单独使用，不能从投影推出原关系的每条路径都满足新增条件。客户端只检查 `c_got` 中已读的响应。服务端的 `consumed` 给出连接起止状态之间的一段运行，标出按 `Req` 接收或按 `PassedBy` 排空的实际步骤，且其输入保留待处理字节前缀。未落定的有限执行可以继续等数据，证明没有假设对端必定发完，也不保证最终一定落定。`WLast` 表示准备关闭，只有 `WShut` 或 `WGone` 满足这里的 `Closed`。

## 正反例

[HFH1PersistenceReviewEx](../theories/HFH1PersistenceReviewEx.v) 复用 Expect 示例的请求头、正文和响应字节。

- `allow_100` 允许禁用持久连接的服务器提前发送 100。`reject_early_200` 证明同一配置下原 `W_early` 可排队一条没有 close 的 200，新路径拒绝它。`allow_persistent_200` 证明启用持久连接时这一响应可以排队。
- `old_interim_difference` 和 `old_interim_can_send` 在给定的 HTTP/1.0 中间响应观察状态上尝试同一个 GET。缺少 keep-alive 时原转换允许发送，新路径拒绝。有该选项时新路径也允许发送。这两个局部例子未断言合规服务器会产生这种中间响应。
- `drained_before_reading` 在提前发送 200 后收齐正文并恢复读取。`abandoned_after_write` 证明放弃读取后仍开放写端的状态尚未落定，执行关闭写端的步骤后才落定。

可用 `dune build theories/HFH1PersistenceReviewEx.vo` 连同依赖构建证明与样例。
