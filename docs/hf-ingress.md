# HTTP/1.1 请求边界与连接前缀

## 实现入口

从 [HFH1Detail.FramedRequest](../theories/HFH1Detail.v) 读取完整请求。增量实现可参考同文件的 framed_core、core_sound 和 core_complete。先验证请求行、版本、目标、Host 和 Connection，再对**所有方法**使用同一个 Body 判断。字段行冒号前有空白时服务器须拒绝。输入不完整时，不能把当前缓冲区的结尾当作请求结尾。此入口负责成功分帧，拒绝、提前响应和连接动作另有条件。

[HTTP/1.1 消息体](https://www.rfc-editor.org/rfc/rfc9112.html#section-6)的定界与方法无关。[CONNECT](https://www.rfc-editor.org/rfc/rfc9110.html#section-9.3.6)没有请求内容，版本决定如何解释后续字节。移除分帧及其余传输编码后，用 decoded_method 检查内容。即使解码后为空，传输编码也可能消耗字节。成功的 CONNECT **响应**在头部结束后切换，客户端忽略其中的长度字段。请求和响应的规则不能对调。

## 多请求读取

[HFIngress](../theories/HFIngress.v) 的 prefix 表示已完整消费的请求记录，保留未读取的后缀。

* Accepted 带有解码完成的内容。Declined 需有独立的拒绝依据。若要越过被拒绝的请求继续读取，仍须把整条消息排空，且具体错误及连接状态允许复用。无法可靠确定边界的消息不得按此规则跳过。
* 每次继续读取都要求 MayGoOn 和 stays_http。后者由该次回复的连接状态提供。已切换的流不能再作为 HTTP 输入。boundaries 对同一输入、相同消费条数证明剩余字节相等，并逐请求给出 req_sim。
* [HFIngressRun](../theories/HFIngressRun.v) 的 Feed、Commit 与 Stop 允许任意分段。stable 量化所有后续输入，避免把暂时可见的局部后缀当成永久边界。same_boundary 允许比较不同分段完成的两条运行。切换必须另有握手成立的证据。handed_off 排除切换后继续读取 HTTP。

## 与旧入口的关系

Spec.ReqBody 和 HFOctets.req_kind 的旧 CONNECT 特例只检查定界字段，直接将头部后的输入交出。该路径仅用于解释早期结果，不能作为通用接收算法。HFIngress.compatible 给出充分条件，普通方法直接适用，CONNECT 需要没有 Transfer-Encoding 且所有参与定界的 Content-Length 数值都是零。common 证明在该域中两个请求关系等价。accepted_sequence 把全部接受且兼容的前缀接到旧 HFSeq.Sequence 的停止状态。没有把旧连接定理无条件推广到域外。

[新版接收判定](hf-ingress-decision.md)已覆盖拒绝、等待与提前响应。仍需把切换双方的实际状态和代理的多连接调度接到新版入口。尤其不能用旧 Req 判定新版未完成的 CONNECT 可以继续读取。解码器、拒绝许可和握手状态均需实现在部署时提供，不能以任意真值代替这些判断。
