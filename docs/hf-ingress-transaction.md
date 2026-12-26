# HTTP/1.1 的请求记录与响应归属

## 服务端接收

[HFIngressTransaction](../theories/HFIngressTransaction.v) 的 session 描述一段完整读完并处理的普通请求。适用于源服务器和代理的下游接收方向。实现者按以下顺序提供证据。

1. 保存上一请求的余量。before_head 按接收顺序记录随后读到的各批字节，recognition 在首次认出有效头部时结束。若余量本身已经够用，这个列表为空。
2. [Expect 时序](hf-ingress-expect.md)的 ticks 从最近事件向前排列。收到内容、发出 100、向上游发头部、等待、处理和发最终响应都是独立事件。complete 要求实际处理和回答，提前回答后完整排空也可使用。发生中断或仅发出早期拒绝就关闭的路径仍由原连接关系处理。
3. collected 证明只取 Receive 事件并按发生顺序拼接，得到同一累计输入。对它调用[字段行检查](hf-ingress-lines.md)和完整请求判定。frame 得到 FramedRequest，eligible 另查实际接收的数据经传输解码后符合方法约束，或者业务层认可拒绝。传输解码关系 decode、按头部决定响应的 by_head 与业务拒绝策略 refuse 均为输入。
4. 处理结果追加到 log，余量归下一条。reuse_at 证明每个有后继的记录都通过本次序号上的 stays 检查，且不要求强制关闭。observed_frames 证明从空连接开始的整段记录与实际累计字节一致。单独投影到旧 prefix 时，只保留各位置存在许可，逐位置授权必须回到 session。
5. 若要使用[双端复用证据](hf-ingress-reuse.md)，将 stays 实例化为 paired。每个序号提供同一连接该点的双端快照、业务许可和响应内容解码关系。paired_final 核对对应响应组末项、已发最终响应的状态码和字段、内容关系及双方没有 close。调用方仍须保证快照来自同一执行。该实例要求日志上的字段表示相同，涉及等价变换时需另外提供对应关系。

[示例](../theories/HFIngressTransactionEx.v)从 POST 头部开始，先发 100，接收一个字节，处理后发 200 并结束。no_permission 排除在未获许可时继续消费下一个请求。这套入口选择 lenient_req，完整交换以外的前缀、其他语法、切换和中断仍有独立入口。

## 客户端和代理接收

[HFIngressResponse](../theories/HFIngressResponse.v) 将 [RFC 9112 §6.3 第 5 项](https://www.rfc-editor.org/rfc/rfc9112.html#section-6.3) 的不可恢复长度错误定位到首个等待请求。按实际请求方法和状态码先排除隧道、无消息体和传输编码。相同的 200 字节串对 GET 可构成错误，对 HEAD 和成功 CONNECT 不能用长度字段决定后续边界。irrevocable 证明后续任何字节均不能修复已识别的错误。

disposition 从接收、连接和报告三个关系推出拒绝、停止及角色对应的报告。即使继续接收字节，no_later_delivery 也排除旧客户端日志越过该错误再交付响应。can_finish 给出关闭动作。attributed 证明在从空连接可达的执行中，这组动作属于相应序号的请求，用户代理关闭并丢弃，代理还必须向下游返回 502。动作清单允许不同排列，未规定调度时限或独立验证下游实际写出的 502 字节。仅有不再交付的证明不能替代关闭和报告义务。
