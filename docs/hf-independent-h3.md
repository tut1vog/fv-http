# HTTP/3 与 QPACK 独立抽查

审查先从本地 RFC 9114、9204 XML 的正文条件出发，沿 Rocq 声明跟踪参数、状态和输出。下文区分原始判断和审查后补充的接口。补充接口由审查者编写，编译和见证可复查，后来已由他人[定向复核](hf-final-review.md)。本次抽查没有覆盖全部条款、外部 QUIC 实现或部署中的证书验证。

## 原始发现

1. RFC 9114 §§4.6、7.2.5 要求将推送额度、重复承诺和推送响应关联到同一个 push ID。原有 [HFH3Delivery.consume](../theories/HFH3Delivery.v) 保留解码结果，但 [HFInterimSeries.event3](../theories/HFInterimSeries.v) 的 Push3 只向消息层输出 Promise。[HFH3FrameUse.push_frame](../theories/HFH3FrameUse.v) 检查承载流和 QPACK，push_stream 只分离流头与剩余字节。[HFH3Audit.matched_push](../theories/HFH3Audit.v) 确实通过日志约束承诺方法和已登记的推送流，但该关系没有把 push_stream 的剩余字节解析成同一组消息事件。把 reads3 和 accepted 合起来仍然缺少推送检查。
2. 可复现输入为请求流 0 上的 `05 03 00 00 00 01 04 00 00 ff 01`。前五字节承诺 ID 0，QPACK 字段列表为空。后六字节是 204。即使客户端从未发送 MAX_PUSH_ID，原局部关系仍可给出 Promise 和 204 并接受消息。前者缺少合法请求字段，且无推送额度。单独拒绝这条输入无法证明两个条件都已检查，故分别检查额度前提和 request_message。
3. RFC 9114 §§7.2.4、7.2.4.1、11.2.2 存在需要说明的解释选择。原 prohibited_setting 将 0 与 2 至 5 一同强制报错。注册表把 0 列为保留值，但 RFC 9113 §6.5.2 未定义 HTTP/2 设置 0。按 §7.2.4.1 第 5 段的限定，强制报错集合为 2 至 5。EID 8999 的备注包含另一种解读，本地状态为 Reported。复查时 [HFH3ControlSettings](../theories/HFH3ControlSettings.v) 已将 0 排除在扩展解释和强制错误集合之外。

## 新接口的使用边界

[HFH3PushChecked](../theories/HFH3PushChecked.v) 给出选择逐项精确比较、保留全部关联并允许使用推送的成功路径。

* reply 从请求流响应字节启动 checked。每个承诺的流号、push ID 和有序字段直接来自同一次 push_frame。allow_promise 同时检查额度、历史一致性和 usable。后者要求完整请求字段校验、无正文和尾部，并对这组字段使用调用方提供的可缓存性、安全方法、内容指示和权威性判定。权威性须来自 HFH3PushOrder.consider 所要求的同源验证流程。history_checked 从一致的历史推出新历史仍一致、旧关联仍在且新增关联均合格。
* fulfilled 消费服务器单向流的类型、编号和全部剩余帧，按承诺方法校验推送响应。method_bound 证明该方法与日志中每条同编号承诺一致。调用者必须传入同一连接的实际关联历史、已占用推送编号集合、解码器状态和当时的本地额度。跨流交错由连接日志记录。先到的推送流可暂存，使用前再完成关联。该接口没有证明任意交错调度都能完成。
* 未通过成功路径时，先按 HFH3Control.promise_result 检查越界和发现的冲突，分别对应 H3_ID_ERROR 和 H3_GENERAL_PROTOCOL_ERROR。无资格使用时按 reject_promise 处理取消建议，禁止使用或缓存。响应自身另受 cache_push 限制。客户端不比较的例外仍见 compare_promise。单凭缺少成功见证无法选择错误码，也不能由此拒绝普通响应。
* unchecked 证明原反例，no_credit 与 excluded 排除无额度输入。on_request 和 on_push 以同一关联日志验证真实 GET 承诺、请求流 0 上的 204 和推送流 3 上的 204。静态表见证只假定该特定请求可缓存、方法安全、目标有权威性。新文件已用 Rocq 9.3 在临时目录单独编译。

## 其余抽查

| 原文 | 实际检查与适用前提 |
| --- | --- |
| RFC 9114 §§6.2.1、7.2.4 | HFH3Control.transition 要求首帧 SETTINGS，第二次到达会失败，ingest 缓存未完成帧。send_settings 拒绝重复标识符，process_settings 允许接收者拒绝重复，继续处理时只在已提供的候选值中选择。未知键保持默认值。实际默认表和扩展注册表由调用方给出。 |
| RFC 9114 §7.2.4.2、RFC 9204 §3.2.3 | HFQpackBridge.from_peer 和 from_local 分别按对端、本地参数 1 和 7 初始化。恢复早期数据须额外应用 HFQpackAudit.resumed_setting。曾记住非零容量时，即便增加容量也违反相同值条件，QPACK 诊断为 514。遗漏该项还会触发 HFH3FrameUse.omitted 的 HTTP/3 诊断 265。两条规则为分层诊断，不能要求一个实际关闭码同时等于两者。 |
| RFC 9114 §§4.1、4.5，RFC 9204 §§2.1.2、2.2、4.4 | HFH3Frames.scan 保留多次信息响应，accepted 要求最终响应和各段合法，response_control 排除 101。HFInterimSeries.qpack_series 的前缀为独立 HEADERS，后段必须另证接受。HFQpackState.blocked_ids 对流去重，编码端用 known，解码端用 actual。HFH3Delivery.between 计数同流先前队项，取消使等待见证失效。HFH3Audit.blocked_head 排除跨越阻塞队首交付。原始 decoder_step 的 Begin 不检查来源，连接级使用需配合 observed 和 trace。 |
| RFC 9114 §4.4 | HFH3Lifecycle.handshake 要求同一请求流及已验证的 CONNECT 2xx。connected_exchange 按双向 DATA 拼接字节，both_directions 将未许可已知帧对应到连接错误。实际 TCP 建连先后见 HFH3RequestPath.established，关闭见 teardown。transport 仍需提供真实的流归属、切换边界和 FIN 或 RESET。 |
| RFC 9114 §§4.1.1、5、7.2.3 | HFH3Control.cancel_valid 对客户端允许控制流取消先到，服务端必须已发出承诺。HFH3Shutdown.processed 将允许下游执行的交付计入处理，cannot_reject 排除其后声称未处理。HFH3Session.status_of 在已验证的 GOAWAY 界限以下保留不确定性，retry_boundary 针对缺少其他重试依据的特定条件。 |
