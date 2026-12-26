# HTTP/1.1 分帧与双方切换

[HFIngressSwitch](../theories/HFIngressSwitch.v) 将[接收判定](hf-ingress-decision.md)与 HFSwitchPath 的一次请求、一次最终响应路径连接。适用范围是双方使用 HTTP/1.1、请求持久化、没有等待 100 的单次握手。此处不覆盖多条在途请求或多个临时响应。

## 从请求到交接

ordered_handshake 按 start、a1 至 a8 的顺序给出八个步骤和最终接收游标。计划 z 固定双方看到的请求、响应和两个方向的 HTTP 字节。发送队列和接收请求两步使用新规则，余下六步沿用 HFInterleave.move。

* 入队时要求 RequestOctets strict 对所有后缀给出同一边界。接收时从 a3 的实际服务器输入通过 decision 读取请求，剩余字节与 a4 相同。decoded_method 在分帧和传输解码后检查 CONNECT 无内容。
* 服务器在 a4 之后按 W_switch、W_write 选择并写出响应。SwitchOk 约束切换响应的字段和 Upgrade 提议，RspOctets 约束响应在线上的确切边界。客户端收到响应并按 K_final 进入 MSwitched。成功的 CONNECT 要求 2xx，101 仍适用独立的 Upgrade 条件。
* established 还要求 opened 提供实际建连或切换许可。接收游标上的 Process 汇总整次交接。a4 只表示请求已读，单独读出请求不能建立隧道。boundary 证明客户端读取后的后缀和服务器到达 Tunnel 的可达性。对任意后缀的边界结论不授予提前发送隧道字节的许可。

旧路径的请求证明只有在 compatible 成立时才由 legacy_ready 导入。ordered 是此处专用的组合路径。没有将旧 ReqBody 对 CONNECT 的特殊读法用于新路径，也没有声称所有旧运行定理均已迁移。

## 切换和拒绝

tunnel_only 要求成功交接有对应的已接受请求和切换状态码。ordinary 排除非 CONNECT 且非 101 的切换。refused 排除 Declined 进入隧道。拒绝后可按 decline_close 停止读取，或在已排空、持久性和具体复用许可都满足时按 continue_http 继续。reuses 排除同一处理结果同时建立隧道并复用 HTTP。no_return 组合 HFSwitch 的双方终止性质与接收游标，证明切换后 HTTP 请求和响应日志保持不变，游标不能再执行 HTTP 动作。

## 见证和依赖

[HFIngressSwitchEx](../theories/HFIngressSwitchEx.v) 用带 chunked 定界的 CONNECT 和 200 响应走完八步。零长度结束块和空尾部仍需实际消费，解码后的内容为空。no_cut_at_head 排除只读到头部便算作完整请求，outside_legacy 证明该例超出旧兼容域。rejected 在同样的请求后改用 403，客户端保留 HTTP，服务器按拒绝策略排空后复用。

实例中 endpoint 固定测试目标和成功状态，with_connection 另以外部 TCP 建连证据为前提。部署必须提供目标访问策略、实际连接结果、传输解码和拒绝后复用许可。该见证验证握手和定界，不表示部署应主动给 CONNECT 加上传输编码。
