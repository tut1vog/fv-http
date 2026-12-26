# HTTP/1.1 接收判定与提前响应

[输入与连接前缀](hf-ingress.md)给出完整请求的读取规则。以下入口区分接收、业务处理与连接上的消费位置。

## 当前输入可产生哪些判定

[HFIngressDecision.decision](../theories/HFIngressDecision.v) 以服务器限制、遵守层级、传输状态、当前字节为参数，结果沿用 HFServerRead.sverdict。限制由部署提供，分别记录实际触发 413、414、431 的输入前缀。EOpen 表示仍可接收，EFin 表示正常结束，ELost 包括传输故障、非正常结束或放弃等待。

* SRead 给出按 lenient_req 完整读取的候选请求、剩余字节和关闭标志。所有方法都要求完整 Body。处理方法前还须满足 eligible，包括传输解码和 CONNECT 无内容约束。
* SWait 仅适用于 EOpen。严格读取尚未成功，若头部已结束则必须有效，且尚无确定的头部错误、分块错误或已结束的分块。该检查也覆盖 CONNECT。它仅说明解析仍可等待。若有 Expect 义务，须另查下文的头部动作。
* SRefuse 的 grounds 分开处理无法补成严格请求的输入、版本与编码、长度要求、错误请求行重定向、空主机、未实现方法、不支持的期望、超时和本地限制。408 还要求当前可以等待。遵守 SHOULD 时，拒绝须能排除开头一个空行的影响。Only400 包括 Must400 和字段名与冒号间的空白。response_priority 与 seen_first 证明已发现的此类错误要求 400，除非更早的前缀已触发限制且当时尚无该错误。
* 请求已开始、严格读取仍不完整且传输已结束时，还允许不发送错误响应或发送 400、408。若 Only400 成立须发 400。独立成立的其他拒绝依据仍可使用。空闲连接结束用 SEnd，不能凭空增加一条已处理的请求。

判定表达允许的选择。语法上能读取的请求仍可能被拒绝。严格读取成功会排除继续等待。mandatory_impossible 证明 Only400 输入的任何扩展都不能严格读取成功。

## 头部已到达

[HFIngressDecisionRun.early_action](../theories/HFIngressDecisionRun.v) 要求头部有效并已验证定界字段。indicates 根据最终分块编码或有效的正长度判断是否宣告后续内容。got 由实际内容接收提供，不能仅因收到了某个分块控制字节便宣称内容已到。关系核验了必要条件，got 为真须有后续字节及内容指示。q 与 HFSeq.Bodying 相同，表示最终应匹配的请求。early_matches 证明后续完整读取须与先前头部的请求行和字段一致。

原服务器遇到 HTTP/1.1 及以上次版本的 100-continue 期望，且已宣告内容、尚未收到内容时，不能静默等待。HeadAct 允许给出仅凭头部即可决定的最终响应、发 100 或按代理职责转发。代理自己发 100 要有上游仅支持 HTTP/1.0 的判断。HTTP/1.0 请求不得收到 100。final_by 只将去掉内容及尾部字段的请求交给决策函数，并要求最终状态在 200 至 599，成功 CONNECT 转入独立握手路径。by_head 必须提供具体响应的语义依据。实际响应的字段、内容、发送顺序和唯一性另由发送规约约束。

## 拒绝后的连接位置

move 描述读取位置的变化。Pending 和非最终的头部动作不消费字节。AbortRead 与 FinishEarly 结束 HTTP 读取并保留原缓冲区。继续读取下一条请求前须读完当前消息。Resume 要求先前某个已开始的输入前缀存在独立拒绝依据，当前完整读取成功，实际拒绝许可成立，并且允许保持连接。drain_complete 证明有完整排空和连接证据。forced_stop 排除在带有 Transfer-Encoding 的 HTTP/1.0 请求或同时含有该字段与 Content-Length 的请求后继续使用 HTTP 连接。refines 和 preserves 将这些动作接入 HFIngressRun.step 与 reachable。事件仅记录游标变化，不能据此重复发送最终响应。

## 与旧定理衔接的范围

[HFIngressDecisionLegacy](../theories/HFIngressDecisionLegacy.v) 的 read_iff 对 compatible 请求成立。拒绝依据涉及所有未来扩展，says_iff 另要求给当前输入任意续接都无法读出 CONNECT 头部，且跳过一个开头空行后也满足该条件。已读出普通方法头部时可用 known_method 建立此条件。ordinary_exists 在该域内迁移旧判定的存在性。early_sequence 对应 Q_head。legacy_pass 还要求在作出拒绝的前缀上满足上述条件，并提供排空和持久连接证据。

discarded 可以描述 Host 错误等没有有效请求记录时的纯语法排空。HFIngressRun 日志仍只记录完整 FramedRequest，故此类排空不能直接作为 Resume。下述进展证明适用于任意前缀。判定存在性不保证每个头部动作都有完整的发送、上游调度与握手证据。

[见证](../theories/HFIngressDecisionEx.v)覆盖头部后发送 100、禁止静默等待、内容到达前正常关闭、完整读取以及缺失 Host 的 400 判定。

## 任意输入上的判定与日志

[HFIngressTotal.progress](../theories/HFIngressTotal.v) 对任意字节前缀、连接结束方式、限制及建议层次构造一个允许的判定。旧读者只用于判断是否已具备可读的头部。其成功分支重新对头部后的字节执行 body_exec，包含 CONNECT。body_failed 排除任何未来续接恢复，body_wait 排除已经结束或确定无效的分块。对拒绝见证选取 400，对读取见证允许读后关闭，其他许可仍由 decision 描述。此处只处理读取，不替代方法、版本、语义或最终错误回复的义务。

[HFIngressJoint](../theories/HFIngressJoint.v) 的 replay 把任意新版 prefix 转为逐条 Process 的判定轨迹。both 从代理两侧的实际运行恢复各自的输入和剩余字节，同时保留消息来源。两侧可以采用不同解码器。由旧日志转入的条件是全部条目成功读取、方法与旧定界相容，并为每项给出解码和继续使用 HTTP 的证据。[提前响应见证](../theories/HFIngressJointEx.v)中，服务器先输出最终响应，仍须读取第一条请求的两个内容字节才能读下一条请求。重放只恢复边界，实际发送和到达的顺序由原路径保留。

[切换证明](hf-ingress-switch.md)另行处理超出旧兼容域的请求。代理两侧同时存在拒绝排空、非兼容切换及多条在途请求时，不能直接应用 both。
