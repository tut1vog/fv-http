# HTTP/1.1 分角色约束补遗

[原规范](https://www.rfc-editor.org/rfc/rfc9112.html)的 XML 段落编号见 [h1-coverage-links.tsv](../evidence/hf/h1-coverage-links.tsv)。此表含 137 个非术语 BCP 14 位置，§6.2 的第一个位置已在转换表绑定。旧表 [rfc-requirements.md](rfc-requirements.md) 按句子记账，两套行号不能相加。编辑性勘误与被驳回的勘误均不在此表增加协议义务。

下述局部谓词约束各自命名的场景。实现应把这些约束叠加在报文文法、请求和响应读取、发送及连接运行关系上。选择 Must 保留偏离建议的空间，Should 加上建议。许可分支不免除其他适用义务。这里的连接关闭指按顺序发起本端关闭，网络中断或进程失败不能保证动作送达。

## 接收和转发

* HFH1CoverageSyntax 与 HFH1CoverageWire 补足 [§§2–5](https://www.rfc-editor.org/rfc/rfc9112.html#section-2)。按八位字节解析。行读取器先去掉紧靠 LF 的 CR。对余下的 CR，要么判无效，要么全部换成 SP。发送时内容以外的行不含裸 CR。请求前后不能额外附加 CRLF。内容中的 CRLF 计两个字节。首字段前的空白起首行逐行整行忽略，或拒绝整个消息。
* 中间人按本跳实际支持的版本发送。为兼容有理由怀疑不能处理较新响应的客户端，允许把 1.1 请求的响应降到 1.0，建议根据具体客户端特征触发。RequestLineRange 的 8000 单位为八位字节。服务器不认识的超长方法建议回答 501，目标超过可接受范围必须回答 414。无效请求行建议回答 400，或用正确编码的目标做 301，避免静默修正。
* HostFrom 用去掉用户信息的主机及端口，无 authority 时仍有一个空 Host。绝对形式按目标重建，忽略旧 Host 的路由含义，同时执行 Host 字段的接收检查。SafeFallback 表达上下文唯一确定 authority 时使用默认值的许可。CONNECT 单独采用 authority-form。代理接到空路径且无查询的绝对形式 OPTIONS 时，最后一跳向源发星号。
* 状态行即使没有原因短语也保留状态码后的 SP。请求字段名后冒号前空白引发 400，响应代理转发前删除这些空白。按 Spec.Fields 切出每处折行及其相邻 OWS 和 RWS，Joined 允许每处独立选择任意正数个 SP。请求服务器还可回 400。代理或网关收到响应时还可丢弃并回 502（旧表 44）。用户代理和 message/http 消费者必须展开。普通发送方不得生成折行。message/http 单消息封装的行长与编码遵守 MIME 外部约束。

## 定界和连接

* HFH1CoverageTransfer 与 HFSend、HFOctets、HFGiven、HFDecode 共同使用。严格遵守 [§6.3](https://www.rfc-editor.org/rfc/rfc9112.html#section-6.3) 的顺序，先处理无内容响应及成功 CONNECT，进而检查 Transfer-Encoding，再检查 Content-Length。只在进入相应分支时调用错误规则。代理转发双字段消息先去掉收到的长度，再处理编码，目标消息另行检查发送约束。重编码由 codec 解释含参数的有序编码列表，前后内容相同。压缩算法与扩展参数语义由各自编码规范提供。
* 无传输编码时，无效长度若不能解析为值相同的合法列表，服务器回 400 并关闭，代理关闭上游、丢弃响应并回 502（旧表 66），用户代理关闭并丢弃。checked 在自然数上检查上限，实际定宽累加应在乘 16 加下一位之前检测越界。保留或丢弃尾字段受 HFTrailer 约束。Register 以注册资料、已有内容编码关系及 IETF 审查结论为输入。
* HFH1CoverageLifecycle 配合 HFServerConn、HFClientConn 与 HFPipe。客户发 close 后不再发请求，读完相应最终响应即关闭（旧表 117）。响应归属按尚无最终响应的最早请求确定。失效流水线的代理重试受幂等性限制，重连节奏遵守 Pace。未重试时建议先转发现有响应，再关闭相关的下游连接。监控、超时和临时过载是本地策略及观测，Monitor 以各次事件观察为时间点。
* [§§9.7–9.8](https://www.rfc-editor.org/rfc/rfc9112.html#section-9.7) 依赖 TLS 握手与告警服务。客户端先建立 TLS，所有 HTTP 数据经应用数据记录传输。有效关闭告警对应 EFin，中断对应 ELost。按关闭定界的响应没有有效告警不能视为完成。已收满声明长度或收到末尾零块时，即使缺少告警也建议将请求视为完成。尾字段仍需独立验证。ClientShutdown 与 ServerShutdown 只列本端告警动作，AwaitPeer 表示等待对方告警，若对方已经发送则立即满足。

本表记录逐位置约束和局部证明。外部编解码器、部署上下文和 TLS 事件由实现提供。语义组合、独立实现及互操作验收仍需另行验证。
