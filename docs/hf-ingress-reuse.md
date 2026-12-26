# 按交换序号核验 HTTP/1.1 复用

[RFC 9112 §9.3](https://www.rfc-editor.org/rfc/rfc9112#section-9.3) 要求复用前读完消息。[HFIngressReuse](../theories/HFIngressReuse.v) 把 [输入复核](hf-ingress-review.md) 的 `kept_exchange` 接到 HF-III-D 的双端执行。这里检查已完成交换上的一次复用选择。流水线中提前发送下一请求仍由原连接规则处理。

## 从日志取证

`permit` 在同一连接、同一序号 i 上核对服务器的 `Took q`、响应组的最后一条 r 和业务许可 `allow i q how r`。客户端归属游标与服务器完成计数都须越过 i。另查双方所处的模式、客户端输入端、请求持久性、强制定界错误与响应的 `MayKeep`。业务层可以对相同请求的不同出现位置给出不同决定。

`position` 从 `conn_exchange` 取完整请求及其前缀，从 `group_interval` 取同一组已经越过客户端读取游标的字节。响应组与客户端记录按 `Forall2 SentAs` 逐项对应。单用 `SentAs` 容许正文截短，因此还用 `final_bytes` 分离临时响应和最终响应，证明完整的严格响应文本位于客户端已消费的区间，并且可自定界。请求余量与该响应文本一起满足 `kept_exchange`。`keep_frame`、`keep_wire` 证明相同字节允许保持连接，不推断实际必须保持。

`cursor` 对照先前日志与 `firstn i`，证明长度相符，并在业务处理满足 `eligible` 时给出继续和结束两种 `Process` 步。调用者在每个位置重新实例化 `bound`。向后移动游标后不能把前一位置的许可当作全局 `stays`。这一投影没有承诺下一次发送可立即执行，也没有为整个输入建立调度或活性证明。

## 关闭与范围

[§9.6](https://www.rfc-editor.org/rfc/rfc9112#section-9.6) 的任一方向 close 都与 `permit` 矛盾，见 `no_close`。`request_close`、`reply_close` 对已完成位置证明服务器停止增加读取日志、客户端停止增加发送日志。后者允许服务器先前已收到更多流水线请求，携带 close 的组仍是最后一个已回答组。关闭状态继承原模型中的协议切换分支，切换后不能复用 HTTP。关闭提示仍按 SHOULD 对待。

复用证明继承 `Steady` 和 `Framings`，以及旧请求读取与新分帧可互转的 `compatible` 条件。只覆盖已记为 `Took` 的完整请求，包含读完后业务拒绝的情形。仅有早期响应、尚未排空的请求和独立的 `Refused` 日志需要各自的规则。

[示例](../theories/HFIngressReuseEx.v) 使用两个相同 GET 和两个含三字节正文的 200 响应。第二次交换可继续也可主动结束。错误响应、仅允许第一次的业务规则、尚未读到最终响应和任一方向 close 都无法取得相应许可。
