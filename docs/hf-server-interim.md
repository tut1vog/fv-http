# HTTP/1.1 在 100 之后拒绝请求

`HFServerInterim.v` 对应 `experiments/hf-viii/duplex/server-gaps.md` 第 2、3 条。证明使用现有连接执行、预期处理历史和响应解析关系，实验程序与原有状态机保持原样。

## 请求归属和日志

原有 `Reads1` 从 `Bodying` 只能完成同一请求或停止读取，不能直接登记拒绝。`old_refusal_single` 也证明原有 `Replied` 对 `Refused` 的单响应条件无法容纳 100 加 400。新增 `accounted` 为这一条结束连接的拒绝提供观察语义。

1. 保留所有已完成的请求和响应，由 `prior` 从实际执行中取出 `Replies` 前缀。
2. 在已读请求头、已有请求都已应答、写缓冲为空时，用 `W_early` 和 `W_write` 先提交 100。正文可以随后到达，结束信号用 `W_end` 记录。
3. 已经无法补救的分块语法错误或输入结束后的截断可触发 400。再次用 `W_early` 写最终响应，带 Connection 关闭信号，写尽后依次进入 `WShut` 和 `WGone`。
4. 原始 `s_log` 没有新增 `Took`，不会将不完整请求交给应用。观察日志在原有前缀后增加一个 `Refused 400`。它对应 `vgroups` 中的同一个回复组，`vdone` 只增加一次。`immutable_group` 证明关闭后的后续执行不能改变这一结果。

`refusal_after_continue` 可接到任意满足条件的正常执行前缀。`recorded_history` 将从新连接开始的实例接到 `HFIngressExpect.settled`，记录提前关闭意图且没有 Processed 事件。`client_group` 证明收到完整响应字节的客户端将两个响应归于同一请求位置，读完 400 后停止。

`truncated_example` 的 POST 声明两字节却只收到一字节便结束。`corrupt_example` 的块长行首字节为 G，任意后缀都不能使当前请求重新成立。两者都由真实头部和正文解析关系验证。`loss_after_hint` 给出传输中断后保留已提交的 100、直接关闭且没有最终回复的路径。模型中写出表示本地提交，不能保证对端收妥，也未形式化实验程序或操作系统写失败调度。

## 空主机的判定时机

`deny_head` 用于未选择配置默认站点、且有效权威部分已给出但主机分量为空的拒绝策略。它要求头部已经完整，版本、目标、Host 语法、连接字段和正文定界检查已通过。无可用权威来源、HTTP/1.1 缺失 Host、重复 Host 或语法不合法走各自的规则。`absolute_wins` 确保绝对形式目标中的非空主机优先。

`empty_example` 验证空 Host 与只含端口的 Host。两者都有 100-continue 预期和非零正文长度，此时仍欠正文，完整请求上的 `missing_host` 尚不成立。`empty_before_completion` 和 `early_history` 证明此时可直接答 400 并关闭，不先发 100。`head_grounds` 则证明若同一头部随后确实组成完整请求，原来的 `missing_host` 和 400 拒绝依据均成立。此策略没有将站点支持范围、连接选项或所有其他语义错误统一归为主机错误。
