# HTTP/1.1 输入前缀上的 Expect 时序

[HFIngressExpect](../theories/HFIngressExpect.v) 接续[首次动作判定](hf-ingress-review.md)，为 RFC 9110 §10.1.1 的一次请求记录已经发生的动作。[HFIngressExpectEx](../theories/HFIngressExpectEx.v) 复用入口与代理的 POST 报文。原有的 decision、first_action 和连接执行关系保持原义。

## 从哪一批输入开始计时

`scheduled` 的 parts 按到达顺序排列，到首次能读出选定请求 q 的完整有效头部为止。它要求 `recognition` 逐批检查前缀。`first_complete` 证明初始缓冲区 x 等于这些批次的拼接，且在每个更早的批次边界都不能识别该头部。`cannot_coalesce` 排除先收到完整头部、后收到正文却把两批当成首次识别的轨迹。直接使用 `history` 时，调用者须提供首次识别的 x。

后续事件 h 按最新在前排列。`prefix` 和 `at_event` 可以在任意较长轨迹中恢复每一步之前的记录和当时的许可条件。`Receive` 追加接收者下一次读取的字节，`AwaitContent` 表示等待正文，`Processed` 表示已收完并完成处理，要求当前累计输入有 q 的完整分帧读取证明。网络在接收者行动前自行到达的字节不构成一次读取。模型以接收者可观察的事件先后表达立即性，没有设定超时秒数。

## 每次接收、等待和处理前的检查

`content_boundary` 要求三种事件发生前，当前请求已经满足 `paid`。触发条件固定在 x，后续输入无法撤消已经产生的义务。

| 首次识别时的情形 | 允许继续的条件 | 证明或实例 |
| --- | --- | --- |
| 源站收到有内容指示的 100-continue，尚无正文 | 已发 100 或最终响应 | origin_boundary、wait_after |
| 源站同批收到部分或全部正文 | 可以省略 100，须有非空内容前缀的 Gives 证据 | content_arrived、body_with_head |
| 代理收到有内容指示的 100-continue，包括同批有正文 | 已发最终响应或已向上游发出请求行和头部 | proxy_boundary、proxy_local |
| HTTP/1.0 | 该期望不产生等待限制，轨迹中没有发送 100 的事件 | v10_free、v10_silent |

`SendHead` 同时检查 FwdReq 和发送字节上的严格 Head。`Local100` 在代理上要求相信下一跳仅支持 HTTP/1.0。此调度策略让本地 100 在首次识别后立即发出，允许与转发头部交换先后，且已经发过 100 时不重复生成（local_prompt、no_resend）。`Relay100` 将一次新收到的上游 100 与按 FwdResp 转发的下游 100 配对，要求此前有 SendHead（relay_source、upstream_continue）。本地去重不会禁止转发另一次上游临时响应。

## 最终响应与中断

`final_once` 证明每次 SendFinal 之前均无最终响应。尚欠立即动作时必须有仅凭头部决定的 final_by 证据。`immediate_final` 对源站和代理各保留这一选择，也排除无依据的提前 417。在 Should 层级，尚无完整读取证据时，最终响应须记录与计划相符的关闭或继续读取指示。此处使用完整分帧可读性作为读取边界，未建模应用延迟消费已缓冲内容的时间。

`settled` 是有限轨迹的 Expect 完成条件。发过 100 且处理完内容后，必须已发最终状态或发生提前中断（final_required、needs_final、successful）。可在任意仍开放的前缀中断（can_interrupt），中断后没有后继事件。该条件不保证调度器最终前进，也不要求每个中间前缀都已经完成整次交换。

## 适用范围

该检查针对固定候选请求、lenient_req 有效头部及普通最终状态。未记录的其他 1xx 不解除义务。SendFinal 记录发送事实，业务响应许可、实际指示的编码、后续读完或关闭及跨请求关联仍由相应响应与连接关系检查。代理的上游 100 输入是事件证据，完整两条连接的字节对应另见 HFProxyRun 与 HFProxyExpect。非分块的附加传输编码仍需解码器提供正确的内容到达判断。此处没有证明从任意现有连接日志自动提取该历史。

对应 evidence 为 9110:section-10.1.1 的 13.1–13.4、14、16、17 和 19 各条 #1。
