# HTTP/1.1 请求语法的边界条件

[HFH1SyntaxReview](../theories/HFH1SyntaxReview.v) 补充 RFC 9112 第 2 至 3 节的局部决策。下文区分已在接收关系中证明的性质和可供发送、转发实现采用的函数。现有请求入口和代理转发路径保持原样。

## 正文结束与请求行长度

第 2.2 节要求把正文末尾的 CRLF 一并计数。对按 Content-Length 定界的正文，分段写入时还可以继续追加字节，到完成事件才能核对总长度。`ending_count` 从 [HFSend.Ends](../theories/HFSend.v) 推出已声明的长度等于原数据长度加二。`extra_unannounced` 排除声明原长度却追加 CRLF 后仍然完成的情形。`two_counted` 验证只有 CRLF 的两字节正文。分块传输的块分隔符另按分块文法处理。

第 3 节的 `line_limit` 在方法和目标已分离后接受实现的方法名列表和可选的 URI 容量，按八位组计算长度。目标超限时，`target_overflow` 对所有符合级别给出 414。目标未超限时，`method_overflow` 证明在 Should 级别返回 501 当且仅当方法比所有已实现方法都长。两项同时触发时优先执行强制的 414。`competing_limits` 还检查等于上限、等长的未知方法和只执行强制规定的情形。结果 None 表示继续后续检查。应用方提供实际容量和方法表。

## 绝对形式与 Host

第 3.2.2 节的 `accepts_absolute` 证明非 CONNECT 方法的合法绝对形式在满足相应 HTTP 或 HTTPS 方案限制时通过 [Spec.target_ok](../theories/Spec.v)，且分类为 FAbsolute。这里不区分代理与源站。其他字段、资源权限和路由仍需独立检查。

对于已判定为绝对形式的目标，`absolute_fields` 删除所有旧 Host 行，解析 URI 后生成唯一的 Host。它去掉用户信息并保留显式端口。`regenerated` 证明结果满足 HostFrom，`no_authority` 证明没有 authority 时唯一的值为空。该操作仅用于重建字段，不能用来跳过接收时对 Host 的合法性检查。

`agrees_http` 核对无片段且满足 HttpUri 的目标。[HFProxy.forward_host](../theories/HFProxy.v) 也用于绝对形式的代理转发和环路判断。原先目标 `urn:a` 会保留收到的 `Host: old`，现在生成空值。`foreign_target` 和 `remove_old_hosts` 验证无 authority 和多个大小写不同的原字段。`forward_absolute` 与 `relay_absolute` 证明 FwdReq 关系和 relay_req 成功路径都满足 HostFrom。原 Host 如果被 Connection 点名，发送器仍可能拒绝转发。结论不保证一定转发。

## CONNECT 与全站 OPTIONS

`reserved_forms` 根据已通过的目标检查限定 authority-form 仅用于 CONNECT，星号形式仅用于 OPTIONS。

第 3.2.3 节中，客户端根据目标 URI 生成隧道地址。`tunnel_address` 沿用 [HFOrigin.port_num](../theories/HFOrigin.v) 的约定，省略端口或端口文本为空时采用方案默认值，显式端口按数值转成十进制。只支持 HTTP 和 HTTPS，主机为空或端口数值越界时不生成目标。`omitted_port` 证明省略端口的分支。`tunnel_valid` 在输入符合 HttpUri 且生成成功时证明目标满足 CONNECT 接收检查，端口和规范化主机与原 URI 的源一致。`connect_examples` 覆盖 80、443、显式 81、零端口和空主机。代理收到的 CONNECT 仍须携带明确端口。

第 3.2.4 节中，`last_star` 证明对已识别为绝对形式的目标，`options_override` 恰在末跳、方法为 OPTIONS、路径为空且没有查询时指定星号。它不依赖方案名。其余情况保留普通路由决策。`options_examples` 验证中间代理、空查询 `?` 和根路径 `/` 均不触发覆盖。
