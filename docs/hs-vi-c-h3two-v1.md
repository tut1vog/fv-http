# HS-VI-C／HS658：两条并发请求，响应反序完成

HS657 把一条请求整条载完。一条请求分不出正确的归属和碰巧对上的归属——只有一条流、一条响应时，任何从响应到请求的映射都是对的。本轮按评审要求给出**异质请求、异质响应、反序完成**的见证：`theories/HSH3Two.v`。

## 一、这条执行

请求流 0 上客户端问 HF 的示例请求；请求流 4 上问另一条（`HSH3Two.q2`：另一个 authority、另一个 path）。两条请求都写完并结束各自的 lane 之后，服务器**先**把流 4 的响应整条写完并结束该 lane，客户端也把它整条读完；**之后**服务器才在流 0 上写第一个字节。两条响应的正文不同。

执行写成 `two_pre ++ two_post`，所以「反序」这件事是按构造摆明的，不靠额外论证。

## 二、见证的三项异质性

| 定理 | 结论 |
|---|---|
| `HSH3Two.request_fields_differ` | 两条请求的字段不同（`query ≠ q2`） |
| `HSH3Two.requests_differ` | 两条请求在 lane 上的记录不同 |
| `HSH3Two.responses_differ` | 两条响应在 lane 上的记录不同 |

于是本文件里没有任何一条结论可以靠「内容恰好相等」或「交付恰好按请求次序」来满足。

## 三、反序完成

`HSH3Two.answered_in_reverse`：在 `two_pre` 这个时点上——

- 流 4 的响应已整条写出（`said_frames AtServer 4 two_pre` 是三个帧），
- 客户端已整条读完（`heard_frames AtClient 4 two_pre` 与之相同），
- `XFin AtServer 4` 已经发生，
- 而服务器在流 0 上**什么都还没写**（`said_frames AtServer 0 two_pre = []`），
- 两条请求的记录在此之后都不再变（`said_frames AtClient 0 two_pre = said_frames AtClient 0 two_t`）。

完整执行里流 0 的响应才写出（`said_frames AtServer 0 two_t` 是另外三个帧）。

## 四、两条流互不串

`HSH3Two.read_per_stream`：每条流上，一端读到的正是**对端在该条流上**的记录——四条等式。两条流同时开着、而且反序完成，记录仍然没有串。这是 `HSH3Dom.read_is_prefix` 在这条执行上的实例，前缀在这里就是全部。

`HSH3Two.two_units`：八条记录（两条流 × 两端 × 说过／读到）都是请求流的单元记录（`HFXH3Units.Units` 在 `HFXH3Units.kind0` 上），所以**两端在两条流上都在单元层合规**。

## 五、接到 HF 的消息层

- `HSH3Two.two_request_events`：两条 lane 读成 `HFH3Examples.qstream` 与 `[Headers q2]`；
- `HSH3Two.two_response_events`：另两条读成 `XH3.rs0` 与 `XH3.rs4`；
- `HSH3Two.two_exchanges`：每条流上这一对消息都是该流上的一次交换——流 0 取自 `XH3.stream0`，流 4 由本文件的 `HSH3Two.exch2` 给出（`q2_layout`、`q2_control`、`q2_valid` 按 HF 示例的同样方式证，响应那一半直接取自 `XH3.stream4`）。

`HSH3Two.two_requests_reverse_order` 把上面收成一条。

## 六、本轮**没有**建立什么

- **归属没有建立**：这条执行说明记录不串、而且异质的反序交换是可能的；但「每条响应是为该流上的那条请求生成的」不在 `XRun` 里——服务器为什么把某条响应写进某条流，传输不知道（F311、F312 的裁决在这里继续适用）。
- 字段一致仍是构造如此：两端的 `XDec` 交付的是写方认定的字段，`XRun` 不强制（HS659、HS660）。
- 本执行域上 Safe、Viol、Gap 三项仍全是 **OPEN**。
- 并发只到两条流、每条一次交换；没有中间响应，没有重置，没有推送。

## 七、下一轮

HS659：同一执行内双方消息解释一致——这正是本轮与 HS657 都只能「构造如此」的那一条，要靠两端各自的 QPACK 合规来强制。
