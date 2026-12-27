# REF-M1 独立验收 · 双端接收与连接

> 本文件是当时快照的审查记录，保留原文。之后的合规结论以 [CONFORMANCE.md](CONFORMANCE.md) 为准，适配层以 [TRUST.md](TRUST.md) 为准。

2026-12-27，审查快照 `96b9ce1`。**不通过**。READ-03、04 涉及强制义务，READ-05 涉及请求边界。以下记录仅覆盖该快照及当时的本机 `_build/ref-http`。审查中未改实现或 HF，未重新构建二进制，后续修改需另行复验。此处不签核生成、资源状态、代理、切换后的应用协议或生产可用性。

## 方法与判据

逐条核对 RFC Editor 的 [RFC 9110](https://www.rfc-editor.org/rfc/rfc9110.html) 和 [RFC 9112](https://www.rfc-editor.org/rfc/rfc9112.html)，沿着关系、可执行函数、提取入口和 TCP 调用路径检查。高表示违反强制义务或边界不一致，阻断验收。中表示偏离建议义务且缺少理由，或能力声明需收窄。实现者应仅根据 HF 落实整改，HF 缺口先回灌并独立复查。下列字节中每个 `\r\n` 均表示两个实际八位字节。请求实验使用新建的明文回环连接，发送后半关闭写端，读取至 EOF。除特别标注，正向结论限于所述路径。

## 重点裁决

### REF-HF-01 · 100 后正文错误

**中 · Reference Defect（Should 层），提前关闭本身属于 Implementation Freedom。** [9110 §10.1.1](https://www.rfc-editor.org/rfc/rfc9110.html#section-10.1.1) 规定服务器发出 100 后，在收到并处理内容后必须给出最终状态，提前断开除外。[9112 §8](https://www.rfc-editor.org/rfc/rfc9112.html#section-8) 允许对未收齐的请求在关闭前发送错误响应，[§9.5](https://www.rfc-editor.org/rfc/rfc9112.html#section-9.5) 允许主动关闭。单纯截断时不回答并不违反该 MUST。已确定的错误语法另适用 [§2.2](https://www.rfc-editor.org/rfc/rfc9112.html#section-2.2) 的 400 加关闭建议以及 [§7.1](https://www.rfc-editor.org/rfc/rfc9112.html#section-7.1) 的分块语法。不能把 [§6.3](https://www.rfc-editor.org/rfc/rfc9112.html#section-6.3) 针对特定错误字段的强制 400 外推到所有正文错误。

[测试](test.py) 先发送 `POST / HTTP/1.1\r\nHost:a\r\nExpect:100-continue\r\nTransfer-Encoding:chunked\r\n\r\n`，读完 100 后发送 `bad-size!\r\n`。实测无最终响应。即便不等 FIN，块大小行也已不合法。[RefLife.drive](../theories/RefLife.v) 在 pending 时无条件放弃 `Send None` 的错误响应。[HFSeq.Reads1](../theories/HFSeq.v) 的 R1_refuse 确实不能从 Bodying 出发，但 [HFServerConn.W_early](../theories/HFServerConn.v) 可再次执行。写完 100 后 WOpen、空 s_left、pre_final 为假，Bodying 与答复下标不变，可排入 [HFAssoc.bare_answer](../theories/HFAssoc.v) 400 并转 WLast。W_shut 也允许中止。无需新增读转换才可发送错误。

整改时保留 [HFServerRead.server_says](../theories/HFServerRead.v) 已判明的错误并证明第二次 W_early，或给出偏离 SHOULD 的具体理由。区分合法正文、确定错误、FIN 截断和写端故障。复验应分别检查最终响应次数、关闭和剩余输入。现有测试只确认静默关闭，不能证明推荐级合规。

### REF-HF-02 · Bodying 的未来正文

**无缺陷 · Implementation Freedom，排除 Non-constructiveness。** [9110 §7.5](https://www.rfc-editor.org/rfc/rfc9110.html#section-7.5) 允许请求尚未完整时响应，[§10.1.1](https://www.rfc-editor.org/rfc/rfc9110.html#section-10.1.1) 对满足条件的源站要求及时决策。原文未指定内存状态形式。令上述头部后续分别为 `1\r\na\r\n0\r\n\r\n` 与 `1\r\nb\r\n0\r\n\r\n`。[HFSeq.HeadOf、R1_head、R1_rest](../theories/HFSeq.v) 仅在最后一步检查完整请求。[RefServer.preview](../theories/RefServer.v) 用空正文占位，[RefLife.earlier_head、tracks_from、push_sound](../theories/RefLife.v) 对所有相同头部的见证维持模拟。[HFExpectConn.req_head_blind](../theories/HFExpectConn.v) 也明确消去正文。因此运行时无须预知两个补全中的哪一个。此结论限于有限轨迹模拟，未证明任意调度下的及时性或完整 EPath。建议保留两个不同补全及错误分支的同前缀测试。

## 阻断项和其他整改

### READ-03 · 源站接受未受保护的 HTTPS 目标

**高 · Reference Defect。** [9110 §7.4](https://www.rfc-editor.org/rfc/rfc9110.html#section-7.4) 对非可信网关的源站有强制拒绝要求。明文直连 `GET https://a/ HTTP/1.1\r\nHost:a\r\n\r\n` 实测 200、正文 REF。[Spec.target_ok](../theories/Spec.v) 只做目标语法判断。[RefServer.dispatch、reply](../theories/RefServer.v) 缺少 [HFTargetUri.target_of](../theories/HFTargetUri.v) 与 [HFAuthority.route、RouteOk、fit、served_secured](../theories/HFAuthority.v) 的路由验证。仅绑定回环未提供可信网关依据。应显式配置明文直连上下文，在正常及提前成功路径前校验目标，并复验拒绝、不切换、合法 HTTP 目标仍可访问。另按 [9112 §3.2.2](https://www.rfc-editor.org/rfc/rfc9112.html#section-3.2.2) 检查绝对形式目标的 authority 优先级。

### READ-04 · 无正文响应错误复用旧版连接

**高 · Underspecification，HF 允许错误复用，REF 实际选择复用。** [9112 §6.3 第 1 项](https://www.rfc-editor.org/rfc/rfc9112.html#section-6.3) 确定 HEAD 响应在头部结束。[§6.1](https://www.rfc-editor.org/rfc/rfc9112.html#section-6.1) 另要求客户端处理带 Transfer-Encoding 的 HTTP/1.0 消息后关闭连接。两项同时适用。

实测运行 `client 127.0.0.1 PORT HEAD / --count=2 --sequential`，测试端收到首个 HEAD 后仅回 `HTTP/1.0 200 OK\r\nConnection:keep-alive\r\nTransfer-Encoding:chunked\r\n\r\n`，同一 socket 收到第二个 HEAD。[Response.RB_nobody、rbody_exec、conn_exec](../theories/Response.v) 直接产生 CKeep，persistent 为真。[HFClientRead.MayKeep](../theories/HFClientRead.v) 的 no_body 分支绕过 [HFServerRead.Suspect](../theories/HFServerRead.v)。[RefClient.answer](../theories/RefClient.v) 经 [HFClientConn.K_final](../theories/HFClientConn.v) 保持 MSend。应先收紧 HF 连接处置及其可执行对应，再复验 HEAD、204、304 和无 TE 对照组。保留头部边界，故障连接不得再写第二请求。

### READ-05 · CONNECT 请求边界

**高 · Inconsistency，HF 依赖与原文不符。** [9110 §9.3.6](https://www.rfc-editor.org/rfc/rfc9110.html#section-9.3.6) 规定 CONNECT 请求没有内容，同时把头后字节解释交由具体版本。[9112 §6](https://www.rfc-editor.org/rfc/rfc9112.html#section-6) 指定请求分帧独立于方法，[§6.3](https://www.rfc-editor.org/rfc/rfc9112.html#section-6.3) 的隧道特殊处理针对成功响应。不能据此把声明了非零长度的请求判为头部即完整。

实测 `CONNECT a:80 HTTP/1.1\r\nHost:a\r\nContent-Length:1\r\n\r\n` 后半关闭，收到 200。[Spec.ReqBody](../theories/Spec.v) 对 CONNECT 只检查 Framing 并把全部余串原样返回，连带影响 [HFServerRead.Passed](../theories/HFServerRead.v)、[HFOctets.ReqOctets](../theories/HFOctets.v) 和 [RefServer.reply](../theories/RefServer.v)。早期响应单独看不能证明读完请求，关键证据是 ReqBody 允许以此作为完整读取。应独立修订 HF 中分帧与方法语义的衔接，复验无字段、零长度、非零长度未收齐及分块输入，检查拒绝后余串和交接边界。

### READ-06 · 未支持的传输编码

**中 · Reference Defect，源站 Should 级不满足。** [9112 §6.1](https://www.rfc-editor.org/rfc/rfc9112.html#section-6.1) 建议服务端对不理解的传输编码返回 501。实测 `POST / HTTP/1.1\r\nHost:a\r\nTransfer-Encoding:unknown, chunked\r\n\r\n0\r\n\r\n` 得到 200 REF。[Spec.FR_chunked、UnknownCoding](../theories/Spec.v) 允许分帧与拒绝分开判定。[HFServerRead.Refusal](../theories/HFServerRead.v) 可表达相关拒绝，[H1Ser.te_plain](../theories/H1Ser.v) 提供能力检查，[HFProxy.fq_coding](../theories/HFProxy.v) 仅作已有使用示例，代理义务不直接适用于源站。RefServer.reply 未做能力检查。应根据实际支持集合分流，复验未知前置编码和单独 chunked。客户端也需标明未解码的数据层次，不能由去除最外层分块推出全部传输编码都已解码。

## 其余接收路径抽查

| 范围与条款 | 证据和结论 |
| --- | --- |
| 请求行、Host、字段冒号，[9112 §3.2](https://www.rfc-editor.org/rfc/rfc9112.html#section-3.2)、[§5.1](https://www.rfc-editor.org/rfc/rfc9112.html#section-5.1) | Spec.host_ok、lenient_req 与 HFServerRead.Only400。缺少 Host 和重复 Host 的样例均收到 400。字段名后空白按静态检查拒绝。未穷举宽松语法。 |
| 双端分帧与截断，[9112 §6.3](https://www.rfc-editor.org/rfc/rfc9112.html#section-6.3)、[§8](https://www.rfc-editor.org/rfc/rfc9112.html#section-8) | Spec.FR_length、FR_chunked、Response.RBody、HFClientRead.finished、ClientSays。请求两个 Content-Length 分别为 1、2 实测 400 并关闭。测试覆盖定长截断失败、分块解码、FIN 定界。main.ml 将传输故障映射 ELost，静态核查其不作正常 FIN。客户端将不完整与拒绝合并报错，建议单独保留 CIncomplete 供上层识别。 |
| 增量和前缀，[9110 §7.6](https://www.rfc-editor.org/rfc/rfc9110.html#section-7.6) | [HFIncr.feed、cfeed](../theories/HFIncr.v) 与 [RefCore.receive_q_productive、receive_r_productive](../theories/RefCore.v) 对合法输入保留余串。[HFGiven.Gives](../theories/HFGiven.v) 与 [RefStream.q_stream、r_stream](../theories/RefStream.v) 只担保合法补全时的前缀。已输出字节需结合退出状态消费。 |
| 归属、复用与关闭，[9112 §9.2](https://www.rfc-editor.org/rfc/rfc9112.html#section-9.2)、[§9.3](https://www.rfc-editor.org/rfc/rfc9112.html#section-9.3)、[§9.6](https://www.rfc-editor.org/rfc/rfc9112.html#section-9.6) | HFAssoc.is_final、HFClientConn.K_interim、K_final、RefClient.ready、ownership，HFSeq.Reads1、HFServerConn.W_answer、[HFDuplex.ServerActs](../theories/HFDuplex.v)。103 后最终响应同属队首、流水线顺序、显式 close 后不再处理余串均通过现有测试。READ-04 仍未满足。 |

独立运行 `python3 -B ref/test.py _build/ref-http`，两组 PASS。表中补充回环观察未改入测试脚本。测试通过只说明快照行为可复现。复签须在修订后的 HF、提取产物及同一组正反例上重新检查上述各项。

## 整改后独立复验 · 2026-12-27

本次针对工作树增量和现有二进制 `_build/ref-http`（SHA-1 `7fb2afc57373c193ec719b57240e7bc72df7ba22`，试验前后核对一致）。独立运行 `python3 -B ref/test.py _build/ref-http`，三组 PASS。另用 Python socket 在回环临时端口重做下列对照。未重新编译或运行内核复查。条款与适用角色沿用上述对应编号。

| 项目 | 实测和静态证据 | 裁决 |
| --- | --- | --- |
| REF-HF-01 | 相同头部先收到单个 100，随后分别送入错误块大小和截断的 `1\r\n`，半关闭后均收到一个 400、Connection: close 和 EOF。[RefLife.drive_with、after_continue、push_with](../theories/RefLife.v) 现在用第二次 W_early 排入错误响应，保留已写的 100。[RefTimed.run_server](../theories/RefTimed.v) 经 timestamp 使用该路径。 | 已关闭。传输写失败仍属信任边界。 |
| REF-HF-02 | 上文两个完整补全在相同 100 后分别得到 200 和单字节 a、b。RefLife.tracks_from 和 RefJoint.reading 对同头部的量化保留。 | 维持无缺陷。 |
| READ-03 | policy_test 确认明文 HTTPS 目标返回 421。另发 `GET http://a/ HTTP/1.1\r\nHost:b\r\n\r\n` 得 200。[RefPolicy.destination、policy_accept](../theories/RefPolicy.v) 使用 HFAuthority.route 和无证书、非可信网关上下文，RefServer.reply 先判 policy。站点配置服务所有 HTTP 来源，因此仅凭 200 无法区分 authority 选择，优先级依据 target_of 的静态路径。 | 已关闭。 |
| READ-04 | 按原见证分别测试 HEAD 200、GET 204、GET 304。三次都在首响应后 EOF，客户端拒绝发第二请求并以非零状态退出。去掉 TE 的 HEAD 200 对照实际发出第二个 HEAD，给第二响应后正常结束。[main.ml](main.ml) 收到响应后调用 [RefTransport.unsafe_reuse](../theories/RefTransport.v)，条件满足时触发 Abort。 | **TCP 路径已关闭，HF 关系仍开放。** reuse_guard 仅证明守卫为假可排除 Suspect。HFClientRead.MayKeep、Response.RB_nobody、conn_exec 未变。应单列 HF 回灌；建议将此回环对照纳入长期测试。 |
| READ-05 | 带分帧字段的 CONNECT 按独立整改项跟踪。policy_test 中无此类字段的 CONNECT 回显及拒绝其他目的地均通过。 | 本次未签核该项。 |
| READ-06 | 原 `unknown, chunked` 和套件 `gzip,chunked` 均返回 501，单独 chunked 仍能正常回显。RefPolicy.coding_ok 和 policy_accept 覆盖源站成功路径。 | 源站问题已关闭。客户端流式字节的解释范围仍同上。 |

**复验范围。** [RefJoint.Duplex、coupled、joint_sound](../theories/RefJoint.v) 现在覆盖双端有限执行的 JRun 模拟，BytesIn 和 receives 限制交付的输入前缀，BytesOut 允许部分写出，PassedOn 保存交接余串。RefTimed.timed_execution 为实际 renderer 建立 EmitWith，timed_end 排除结束后等待。RefTransport.paced_duplex 支持客户端事件的组合。但 Peer 允许任意满足 receives 的事件，不能由此推断调度必定执行适配层的 Abort，也不能据此声称所有 HF 允许的接收实现均受保护。复验确认本轮已测实现路径通过，READ-04 的 HF 缺口与 READ-05 继续分开跟踪，暂不签核整个里程碑。

## READ-04、READ-05 二次复验与 HF 扩展 · 2026-12-27

回环对象 `_build/ref-http` 的 SHA-1 为 `d47397db12552f4228df43756448c290a9909780`，试验前后一致。HFEndpointRead（后在 REF-F01 中由 HF 最终入口取代并删除，见 [README](README.md#与-hf-最终入口的对应)）为本次独立增加的保守扩展，无 REF 依赖，未改写原有 HF 定义。在独立目录 `_build/read-audit` 复制该源文件，使用 Rocq 9.1.1、已有的 HF 编译产物运行以下命令，均退出 0。

```sh
rocq compile -Q ../ref91/_build/default/theories FvHttp -Q . FvHttp HFEndpointRead.v
rocq check -silent -Q ../ref91/_build/default/theories FvHttp -Q . FvHttp FvHttp.HFEndpointRead
```

- **READ-04 在加严端点范围内通过。** 重做上轮四组测试。带 TE 的 HTTP/1.0 keep-alive 响应在 HEAD 200、GET 204、GET 304 三例均未收到第二条请求，无 TE 的 HEAD 200 对照完成两次请求。main.ml 现直接采用 [guarded_poll](../theories/RefTransport.v) 的返回状态。HF 的 SinglePoll 同时约束 KRun、发送列表和至多一个新增响应。poll_no_reuse 证明新增 Suspect 响应后任意后继 KRun 都无法增加已发请求。单独使用 EndpointPoll 时仍需检查响应个数，不能替代 SinglePoll。
- **READ-05 在加严端点范围内通过。** 回环请求为 `CONNECT a:80 HTTP/1.1\r\nHost:a:80\r\n` 加指定字段和空行，尾随单字节 X。无分帧字段、单个 Content-Length 为 0 时收到 200 和 X。长度为 1、00 或带 Transfer-Encoding 为 chunked 时，在客户端尚未半关闭时均收到 400、Connection: close 和 EOF，无尾部回显。ConnectRisk 的单个规范零值是本保守子集的选择，并非判定 00 在通用语法中无效。EndpointServe 在单答复 ServerActs 上叠加 EndpointReply。risky_stops 约束错误处置，connect_boundary 证明任意非 Stop 的 CONNECT 答复对应的头部，可对任意后续字节满足普通 Body 的零长度分支，完整保留余串。

**未解决范围。** 本次只验证新增 HF 接口及所测程序行为。原有 MayKeep、ReqBody、Passed 和不受限的 KRun 仍可描述更宽路径。原始读取在风险 CONNECT 上构造的 q 只可用于拒绝判断，不能由此推导报文已按普通分帧完整接收。没有把此扩展推广到代理、任意多响应合并步骤、未记录的跳过步骤或其他 HF 使用方。MSwitched 在此仅表示不再发送 HTTP 请求，未证明底层描述符已关闭。主线负责检查 [RefEndpoint](../theories/RefEndpoint.v) 对接口的实例化及其与实际构建的衔接。本次局部通过不作全栈签核。
