# REF 独立验收 · 多路复用、单消息转换与代理

> 本文件是当时快照的审查记录，保留原文。之后的合规结论以 [CONFORMANCE.md](CONFORMANCE.md) 为准，适配层以 [TRUST.md](TRUST.md) 为准。其中的 `h2_interleaved` 和 `h2_no_clock` 针对旧的 HTTP/2 调度器，已随它删除，原文件的链接一并去掉。

2026-12-27 初审。基线为 `25aabe36` 上的工作树增量，包括未提交的 RefH2、RefH3、RefBridge、RefProxy 系列与适配层。**暂不签核在线端点与代理。** 以下按初审时的定义描述，便于在并行修改后复验。只查 RFC Editor 原文及本仓库形式化、证明和调用点，未引入外部软件源码。审查时现有二进制的用法仍只列出 H1 双端。因此下列见证是静态路径与可复验输入，不声称已经运行新二进制或重检内核。

限定域为 GET、POST，H2 明文先验连接、默认设置，H3 每流有序交付及正常 FIN、静态表短编码，H1 固定回环上游，转换仅涉及一个完整消息。证据分为强制阻断、条件阻断和范围限制。下列 HF 名称是实现者的复验入口。现有 HF 已能表达主要阻断判据，缺少的是接入或组合证明。

## 阻断及复验判据

**MUX-01 · 源站目标与连接不匹配，高，Reference Defect。** 依据 [9110 §7.4](https://www.rfc-editor.org/rfc/rfc9110.html#section-7.4)、[9113 §8.3.1](https://www.rfc-editor.org/rfc/rfc9113.html#section-8.3.1)、[9114 §4.3.1](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.3.1)。[HFAuthority.route、served_secured](../theories/HFAuthority.v) 和 [RefPolicy.plain_link、destination](../theories/RefPolicy.v) 给出对照。构造默认前言、流 1、GET、https、a、/、结束标志齐全。[h2_req、h2_result](../theories/RefH2.v) 只检查消息和路径就能进入 200。复验须在直连明文拒绝此目标，http 对照仍正常。该限制不能直接放到通用的转换解析器上，离线 H2 消息可能代表安全连接。[ref3_read、ref3_answer](../theories/RefH3.v) 与 [QUIC 驱动](quic.py) 也未建立每个请求的 authority 与本地证书及服务范围之间的关系。H3 若仅签核已获授权的交付，应把此条件显式列为外部前提。若签核在线服务，须用同连接两个不同目标复验，其中一个不在服务证书覆盖范围内。

**MUX-02 · 空主机，高，Reference Defect。** 依据 [9110 §4.2.1](https://www.rfc-editor.org/rfc/rfc9110.html#section-4.2.1)、[§4.2.2](https://www.rfc-editor.org/rfc/rfc9110.html#section-4.2.2)。[HFResource.HttpUri、hu_auth、http_uri_ok](../theories/HFResource.v) 与 [Grammar.reg_name、host_value](../theories/Grammar.v) 的条件有别。`:80` 整串非空且满足 host_value，解析出的 a_host 却为空。[collect](../theories/RefBridge.v) 对 `GET / HTTP/1.1\r\nHost: :80\r\n\r\n` 不能排除此例。目标解码仍采用同一弱条件，eq_query 不会发现。H2Msg.authority_syntax 和 H3Msg.nonempty_authority 也无法单独排除此例。复验要让空主机在端点及各转换入口失去成功路径，保留 `a:80` 对照。生成端同样检查。此处是跨层组合缺口，H2Msg 本已注明语法近似。

**MUX-03 · 代理提前响应，高，Reference Defect。** 依据 [9110 §10.1.1](https://www.rfc-editor.org/rfc/rfc9110.html#section-10.1.1)。[HFProxyRun.ProxyDue、PStep、continue_source、proxy_due_met](../theories/HFProxyRun.v) 可直接裁决。下游只发 `POST / HTTP/1.1\r\nHost:a\r\nExpect:100-continue\r\nContent-Length:1\r\n\r\n`，暂缓正文。[proxy_continue_ok](../theories/RefProxy.v) 只给头部、版本和序列化见证。[main.proxy](main.ml) 在 MoreDown 发本地 100 并继续等正文，尚未连上游，也无 p_old 依据。若 eligible 为假还会停等。复验应在暂缓正文时观察 ProxyMet 所需的上游请求头或基于头部的最终决定，检查 100 来源。用可转发和不可转发目标各测一次。对 H2 在线源站若允许同一 Expect，另检查 [HFExpect.Due](../theories/HFExpect.v)，h2_ends 仅枚举结束流，无法据此推出提前决定。无 Expect 的自生成族不触发此项。

**MUX-04 · 下游复用，高，Reference Defect。** 依据 [9112 §9.3](https://www.rfc-editor.org/rfc/rfc9112.html#section-9.3)。[HFPersist.proxy_10_closes、kept_req_proxy](../theories/HFPersist.v) 适用于下游。proxy_in 将 SRead 的 cl 原样传给 Forward，main.proxy 仅据 last 递归。Spec.persistent 对 `GET / HTTP/1.0\r\nHost:a\r\nConnection:keep-alive\r\n\r\n` 可真。复验应在首个成功应答后关闭，尾随第二请求不得抵达上游。1.1 持久连接对照应完成两次。独立新建上游连接不能替代下游判据。

**MUX-05 · 时钟，条件阻断，Reference Defect。** 依据 [9110 §6.6.1](https://www.rfc-editor.org/rfc/rfc9110.html#section-6.6.1)。[HFGenerate.OriginDate、stamp_ok](../theories/HFGenerate.v) 与 [HFProxy.fr_dated、fr_date、relay_resp](../theories/HFProxy.v) 分角色判定。初审 h2_reply 和 ref3_response 的 200 仅有状态字段，gateway 的 px_clock 固定 None，proxy_echo 也展示了无 Date 对无 Date。代理本地错误却使用 timestamp。有可靠时钟的运行环境须验证成功响应与缺 Date 上游的转发路径，并保留已有有效 Date。无钟纯函数可按 NoClock 单独签核，不可据此签核有钟运行。QpackStatic 的 date 名索引为 6，在 ref3_line 的短名字域内。测试还应检查累计重放时已发送的响应不随下次读钟改变。

## 局部通过与能力边界

| 核查点 | HF 和 REF 证据及裁决 |
| --- | --- |
| [9113 §3.4](https://www.rfc-editor.org/rfc/rfc9113.html#section-3.4)、[§5](https://www.rfc-editor.org/rfc/rfc9113.html#section-5)、[§6.5](https://www.rfc-editor.org/rfc/rfc9113.html#section-6.5)、[7541 §2.3.2](https://www.rfc-editor.org/rfc/rfc7541.html#section-2.3.2) | h2_first、scan、conn_run、flow_run、recv_settings、run_st 按连接顺序重放。[receive_exact、serve_checked、read_checked](../theories/RefH2Proof.v) 覆盖成功输出。`h2_interleaved` 对两个单字节变量证明流 3 先完成。此调度及累计缓冲为 Implementation Freedom。没有任意分片下所有成功输出单调扩展的定理，incremental 有运行时检查。 |
| [9113 §6.5.2](https://www.rfc-editor.org/rfc/rfc9113.html#section-6.5.2)、[§6.9](https://www.rfc-editor.org/rfc/rfc9113.html#section-6.9) | 限默认设置。h2_acks 的窗口和表下界不能证明所有收到的配置都是默认值。H2Settings.recv_settings 无角色参数，还需外层排除服务器显式 ENABLE_PUSH=1。非默认配置和窗口持续补充不签核。总量 65535 不保证单个 DATA 可写，仍受 no_max=16384 和单帧构造限制。 |
| [9114 §6.2.1](https://www.rfc-editor.org/rfc/rfc9114.html#section-6.2.1)、[§8](https://www.rfc-editor.org/rfc/rfc9114.html#section-8)、[9204 §4.5](https://www.rfc-editor.org/rfc/rfc9204.html#section-4.5) | ref3_control_sound、ref3_decode_ok、ref3_server_sound、ref3_client_sound、ref3_delivery_sound 与 ref3_once 覆盖固定控制字节、静态解码、交错和终结。ref3_progress 仅对 a、/ 及 vi_ok 范围成立。零容量及发送短编码是实现选择。接收端只认部分合法编码，H3Reject 合并错误，控制流身份、唯一性和生命周期由适配层承担。未签核完整静态表线编码、通用错误码或 QUIC。 |
| [9110 §7.6.1](https://www.rfc-editor.org/rfc/rfc9110.html#section-7.6.1)、[9112 §6.3](https://www.rfc-editor.org/rfc/rfc9112.html#section-6.3)、[9113 §8.2.2](https://www.rfc-editor.org/rfc/rfc9113.html#section-8.2.2) | [request_conversion、response_conversion、request_chain、response_chain](../theories/RefBridgeWire.v) 保留规范化记录。[all_pairs](../theories/RefBridgeProgress.v) 给出任意版本对的单字节 POST 族。exact2 限流 1 和无未完成帧，check_q、check_r 检查无余串。regular 先消除逐跳和重建字段。保留顺序的判据仅对投影后的字段有效。拒绝多 Cookie、非空尾字段及不支持的编码是部分转换器的范围选择。没有代理 Via、控制应答或安全传输证明。 |
| [9110 §7.6.3](https://www.rfc-editor.org/rfc/rfc9110.html#section-7.6.3)、[9112 §3.2.2](https://www.rfc-editor.org/rfc/rfc9112.html#section-3.2.2) | proxy_forward、proxy_back 对成功路径给出 FwdReq Should、FwdResp Should 与严格线格式。固定上游和每次新建连接属 Implementation Freedom。proxy_post、proxy_echo 是消息见证，不能推出 PRun、完整的 FwdAll 或故障调度。 |

复签时应记录修订后源码、实际提取产物、上述正反例和信任边界。限定域外的能力限制不作已实现功能计入，也不单独阻断上述限定域。

## 同日增量静态复核

- MUX-01 的 H2 分支已在 h2_reply 接入 h2_origin，明文 https 见证不能再得到成功答复，通用 h2_req 仍可独立解析。H3 的 secure_target 限定 https 且要求非空主机，证书覆盖关系仍须由在线层提供。
- MUX-02 的原见证在 h2_site、has_host、collect 三处均被阻断。collect_host、collect1_host、collect23_host 已将非空主机写入结论。H3 的 has_host 单独不证明完整的 AuthOk，不能代替对交付目标的验证。
- 本轮仅按新增定义核对以上两项。尚未检查这些修订的提取二进制，未对 MUX-03 至 05 做整改后签核。

## 第二次增量静态复验 · 2026-12-27

沿用以上各项的一手依据与判据。检查了最新定义、[提取入口](ExtractRef.v)、[TCP 与 worker 分派](main.ml)及 [QUIC 调用路径](quic.py)。**在下述限定域内，初审五项均已静态通过，未发现新的关键阻断项。** 运行测试和内核检查由主线另行记录。

| 编号 | 复验结论 |
| --- | --- |
| MUX-01 | [service_checked、target_checked](../theories/RefH2Proof.v) 将 h2_origin 和 h2_site 的结果约束到明文 HTTP 和 well_hosted。H3 的 [ref3_scheme](../theories/RefH3.v) 与 [scoped_write](../theories/RefMuxPolicy.v) 合用。服务器将实际监听端口拼入唯一允许的 `127.0.0.1:port`，worker 调用 scoped_step，在 H3Write 前重读同流缓冲及末段并精确比较。错目标无法产生写动作，分片也不能绕过。scoped_client 保持客户端步骤。证书确实覆盖此回环 IP、证书验证成功和正确绑定仍是 HFAuthority.served_secured 的部署前提，未从字符串相等推出证书有效。 |
| MUX-02 | [query_host、conversion_host](../theories/RefBridgeWire.v) 已覆盖 read_query 和成功转换后的非空主机。收发两侧继续经 collect、h2_site、has_host 及在线 H3 固定目标检查。原 `:80` 反例无法进入这些成功路径。离线转换仍仅签核 request_conversion、response_conversion 的投影及明确的 H1 安全上下文。 |
| MUX-03 | [proxy_early_ok、proxy_error_wire](../theories/RefProxy.v) 对 MoreDown 后的完整有效头部给出 417、CClose。SRead 也先检查相同的 expects_continue，早于 eligible 和上游转发。两条路径的拒绝决定只依赖请求头，main.proxy 写出后退出，原本地 100 和停等路径已消失。这符合 HFProxyRun.ProxyMet 的本地最终决定分支。未建立任意调度下完整 PRun。H2/H3 的进展结论仍只覆盖无 Expect、无需提前响应的请求族。 |
| MUX-04 | proxy_forward 给出 last 与 px_close 的等式。proxy_persistent 在 last 为假时推出 ReqPersists true q。适配器仅在上游成功且 last 为假时递归，因此旧版下游尾串不再进入第二次转发。 |
| MUX-05 | `h2_no_clock` 覆盖成功 H2 回答的常规字段。h3_no_clock 与 ref3_response 的唯一状态字段相符。gateway.px_clock 为 None，代理本地错误和转发均不取时间，timestamp 留给独立 H1 源站。仅签核 HFGenerate.NoClock、HFProxy.fr_date 与 fr_dated 在该配置下的行为。NoClock 是对 HTTP 服务的外部假设，未证明部署中没有可用可靠时钟。有钟部署仍需按初审 MUX-05 复验。 |

适配器在默认控制字节通过检查前排队双向流，之后再按事件顺序交付。ref3_progress 的固定 authority 为 a，该进展定理本身不覆盖带实际端口的 scoped_step。在线实例的完整进展、证书环境、系统调用及错误恢复仍不在此项静态签核内。此前列明的默认设置、短编码、大小界限与单消息限制继续适用。
