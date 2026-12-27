# REF-M1 独立验收 · 双端发送

> 本文件是当时快照的审查记录，保留原文。之后的合规结论以 [CONFORMANCE.md](CONFORMANCE.md) 为准，适配层以 [TRUST.md](TRUST.md) 为准。

**结论：不通过。** 2026-12-27，`ref/http11` 提交 `96b9ce1fd2b45fdbcc19bf18f70af176a64774b8`，使用工作区已有 `_build/ref-http` 做 IPv4 回环抽查，并对照该提交源码。未独立重建二进制。仅审查直连明文客户端和示例源站的发送行为。其他工作中的变更及整改后回归未验收。

[RefCore.check_q](../theories/RefCore.v#L46) 检查严格读取是否恰好耗尽字节。[RefClient.build](../theories/RefClient.v#L123) 再比较方法、目标、Host 和正文。[RefServer.good](../theories/RefServer.v#L44) 联结 Wrote、关闭和 SwitchOk。三者均未承诺下列高层义务。以下反例不推翻这些局部定理。

高表示阻断验收，含强制义务、错误的成功信号或缺失关键前提。中表示建议级偏差或须明确环境的事项。**实现缺陷**对应 Reference Defect，**约束不足**对应 Underspecification，**实现自由**对应 Implementation Freedom。未能由局部命题推出联合合规时，先查其他 HF 层是否已有定义。仅在已有层仍缺约束时列 HF 问题。

## 复现约定

在仓库根目录按 [README](README.md) 构建。以下 Python 3 辅助函数可直接复测。C 记录客户端实际输出，监听端不回包，随后关闭，客户端报错属预期。S 发送原始字节，默认 HTTP/1.1 和 Host 为 a，空行结束头部，b 为实际发送的正文。短暂不发正文用于检查提前响应。每项独立使用新连接。表内省略响应的空 reason phrase 与 CRLF。

```python
import socket, subprocess, time
exe = "_build/ref-http"

def C(args):
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        s.listen()
        s.settimeout(2)
        cmd = [exe, "client", *map(str, s.getsockname()), *args.split()]
        with subprocess.Popen(cmd, stdin=subprocess.PIPE, stderr=subprocess.PIPE) as p:
            p.stdin.write(b"x")
            p.stdin.close()
            try:
                conn, _ = s.accept()
            except TimeoutError:
                return "未连接"
            with conn:
                time.sleep(.05)
                conn.settimeout(.25)
                return collect(conn)

def collect(s):
    data = b""
    try:
        while part := s.recv(4096):
            data += part
    except TimeoutError:
        pass
    return data

def S(line, *fields, b=b"", version="1.1", host="a"):
    with subprocess.Popen([exe, "server", "0"], stdout=subprocess.PIPE) as p:
        try:
            port = int(p.stdout.readline().split()[1])
            h = [] if host is None else ["Host:" + host]
            lines = [line + " HTTP/" + version, *h, *fields, "", ""]
            with socket.create_connection(("127.0.0.1", port), 2) as s:
                s.sendall("\r\n".join(lines).encode() + b)
                s.settimeout(.25)
                return collect(s)
        finally:
            p.terminate()
```

## 客户端

| 编号、级别与分类 | 条款与实测 | HF 依据、位置及整改验收条件 |
|---|---|---|
| C1 高 · 实现缺陷 | [9112 §3.2](https://www.rfc-editor.org/rfc/rfc9112.html#section-3.2)、[§3.2.1](https://www.rfc-editor.org/rfc/rfc9112.html#section-3.2.1) 的 MUST。C("GET http://a/") 对直连源站发绝对形式，Host 却是回环地址和临时端口。 | [main.ml:64](main.ml#L64) 直接拼接拨号地址，[ClientReq.client_ok](../theories/ClientReq.v#L50) 会拒绝该不一致。[HFTargetUri.Sends](../theories/HFTargetUri.v#L116) 和 [HFRequestFields.TargetSaid](../theories/HFRequestFields.v#L566) 已约束直连。写出前由同一目标生成请求行和 Host，或拒绝输入。 |
| C2 高 · 约束不足及实现缺陷 | [9112 §3.2.3](https://www.rfc-editor.org/rfc/rfc9112.html#section-3.2.3) 与 §3.2 的 MUST。C("CONNECT a:80") 发 Host 为 127.0.0.1 加监听端口。目标主机 a 与 Host 不同。 | TargetSaid 的 CONNECT 分支只调用 target_of，其 FAuthority 分支忽略 Host。Sends 显式排除 CONNECT。client_ok 的 uri_authority 也无法从 a:80 提取该信息。HF 需关联原目标 authority、缺省端口补全及 Host。不能强求 Host 恒等于整段请求目标，原 URI 可能省略默认端口。实现应分离拨号地址和目的地并验证两种端口情况。 |
| C3 高 · 实现缺陷 | [9110 §9.3.8](https://www.rfc-editor.org/rfc/rfc9110.html#section-9.3.8) MUST NOT、[§9.3.7](https://www.rfc-editor.org/rfc/rfc9110.html#section-9.3.7) MUST。C("TRACE / --stdin") 发送 x，C("OPTIONS / --stdin") 发送 x 且没有 Content-Type。 | [HFClient.ClientReq、OptionsOk](../theories/HFClient.v#L43) 已覆盖。build 应拒绝前者，后者需合法且真实的媒体类型或拒绝。C("CONNECT a:80 --stdin") 实测未连接，保留该回归。 |
| C4 高 · 实现缺陷 | [9110 §10.1.1](https://www.rfc-editor.org/rfc/rfc9110.html#section-10.1.1) MUST NOT。C("POST / --expect") 同时发 Expect 为 100-continue 和长度 0。 | client_ok 与 [HFRequestFields.expect_has_content](../theories/HFRequestFields.v#L175)。build 应检查解码后的内容，零长度固定正文和仅有终止块、尾字段的编码都需测试。 |
| C5 中 · 实现缺陷及联合约束不足 | [9110 §8.6](https://www.rfc-editor.org/rfc/rfc9110.html#section-8.6) SHOULD NOT。C("GET /")、C("HEAD /")、C("CONNECT a:80") 均带 Content-Length 为 0。空 POST 带 0 合理。 | [RefCore.frame_fields](../theories/RefCore.v#L89) 只看分块开关。[SenderRules.ua_cl](../theories/SenderRules.v#L479) 有标准方法的构造依据，但 ClientReq 和 [HFSend.ReqFraming](../theories/HFSend.v#L295) 未要求这个选择。补联合检查并为扩展方法提供语义参数。 |
| C6 中 · 实现缺陷 | [9112 §9.3.2](https://www.rfc-editor.org/rfc/rfc9112.html#section-9.3.2) SHOULD NOT。C("POST / --count=2") 对端未发送响应便收到两次 POST。没有部分失败恢复机制。 | [HFPipe.Pace](../theories/HFPipe.v#L105) 在 recovers=false 下限制启动下一请求。[main.ml:115](main.ml#L115) 只检查次数和少数开关。对不幂等方法等前次最终状态，或给出可靠恢复证据。 |
| C7 中 · 前提待落实 | [9110 §9.3.1](https://www.rfc-editor.org/rfc/rfc9110.html#section-9.3.1)、[§9.3.2](https://www.rfc-editor.org/rfc/rfc9110.html#section-9.3.2)、[§9.3.5](https://www.rfc-editor.org/rfc/rfc9110.html#section-9.3.5)、[§10.1.5](https://www.rfc-editor.org/rfc/rfc9110.html#section-10.1.5) 的 SHOULD 及例外。源码中 --stdin 未核对 GET、HEAD、DELETE 的事先支持。实测所有请求均无 User-Agent。 | HFClient.ContentOk、HFRequestFields.UserAgentOk。增加明确支持和静默配置，缺省策略需说明。实测 C("GET / --stdin") 已发 x，回归时未声明支持应不发内容。不能由一次通信成功推断此前已知支持。 |

## 源站

| 编号、级别与分类 | 条款与实测 | HF 依据、位置及整改验收条件 |
|---|---|---|
| S1 高 · 实现缺陷 | [9112 §6.1](https://www.rfc-editor.org/rfc/rfc9112.html#section-6.1) MUST NOT。S("GET /chunk",version="1.0",host=None) 收到 200、Transfer-Encoding 为 chunked、Trailer 和尾字段。关闭连接并未解除版本约束。 | [HFSend.RspFraming.sf_peer](../theories/HFSend.v#L284)。[RefServer.reply](../theories/RefServer.v#L26) 按路径分支，需按请求版本限制，低版本使用已知长度并移除相应尾部。 |
| S2 高 · 实现缺陷 | [9110 §7.4](https://www.rfc-editor.org/rfc/rfc9110.html#section-7.4) MUST。明文直连且没有可信网关，S("GET https://a/") 仍返回 200 REF。另测 S("GET http://a/chunk",host="b") 返回普通 200，仅凭这一点无法判断它用了哪个主机。 | [HFAuthority.fit、RouteOk](../theories/HFAuthority.v#L228)、[HFTargetUri.target_of](../theories/HFTargetUri.v#L62)。先重建目标、校验连接与服务范围再分派，明文 HTTPS 用例须拒绝。[9112 §3.2.2](https://www.rfc-editor.org/rfc/rfc9112.html#section-3.2.2) 要求接收绝对形式并使用其主机信息，不能一律拒绝绝对形式或要求 Host 与其一致。 |
| S3 高 · 实现缺陷 | [9110 §13.1.2](https://www.rfc-editor.org/rfc/rfc9110.html#section-13.1.2)、[§13.2](https://www.rfc-editor.org/rfc/rfc9110.html#section-13.2) MUST。普通 GET / 有现行表示 REF，S("GET /","If-None-Match: *") 仍返回 200 REF。 | [HFConditional.P3_false_get](../theories/HFConditional.v#L114)、[HFProcessing.AP_304](../theories/HFProcessing.v#L259)、[HFExchange.Exchange](../theories/HFExchange.v)。reply 跳过前置条件。此例应 304 且无正文，另测 HEAD 及适用的非 GET 方法失败分支。 |
| S4 高 · 有钟环境的实现缺陷 | [9110 §6.6.1](https://www.rfc-editor.org/rfc/rfc9110.html#section-6.6.1)、[§5.6.7](https://www.rfc-editor.org/rfc/rfc9110.html#section-5.6.7)。S("GET /")、S("GET /",host=None)、S("POST /early","Content-Length: 1") 的 200、400、413 均缺 Date。 | [HFGenerate.OriginDate、stamp](../theories/HFGenerate.v#L24)。有可用 UTC 时钟时 2xx、3xx、4xx MUST 生成，1xx、5xx 可选。无钟时 MUST NOT。适配器没有声明或传入时钟。覆盖 echo、empty_ok、chunk_message、early413、bare_answer 全路径，验证时间格式、时窗及无钟分支。计时器本身不足以证明 UTC 可靠。 |
| S5 高 · 实现缺陷 | [9110 §9.1](https://www.rfc-editor.org/rfc/rfc9110.html#section-9.1)、[§9.3.4](https://www.rfc-editor.org/rfc/rfc9110.html#section-9.3.4)、[§9.3.5](https://www.rfc-editor.org/rfc/rfc9110.html#section-9.3.5)。S("PUT /","Content-Length: 1",b=b"x")、S("DELETE /")、S("Z /") 均 200。服务循环无资源更新，随后 GET 仍是 REF。S("GET /","Content-Length: 1",b=b"x") 却返回 x。 | [HFMethod.Answers、RefusalCode](../theories/HFMethod.v#L356)、[HFTarget.ContentFree](../theories/HFTarget.v#L45)。明确资源与支持集合，成功必须能解释操作效果。PUT 新建成功 MUST 201，替换成功 MUST 200 或 204。未知或未实现方法 SHOULD 501，已实现但目标不允许 SHOULD 405，后者 [§10.2.1](https://www.rfc-editor.org/rfc/rfc9110.html#section-10.2.1) MUST 有 Allow。不能仅凭扩展方法名判错。GET 按所选表示响应。 |
| S6 中 · 实现缺陷及 HF 范围待核 | [9110 §9.3.7](https://www.rfc-editor.org/rfc/rfc9110.html#section-9.3.7)、[§9.3.8](https://www.rfc-editor.org/rfc/rfc9110.html#section-9.3.8) SHOULD。S("TRACE /") 和 S("OPTIONS /") 均返回 REF 且没有能力说明。 | HFMethod.A_trace、A_options。若支持，应反映脱敏请求或列出实际可用能力。HF 的 A_options 对非星号成功在 Should 层强制 AllowIs，原文以 Allow 举例且取决于适用能力。此处有 Overspecification 风险，需用上下文限定，不能将所有 OPTIONS 缺 Allow 记为 MUST 失败。 |
| S7 中 · 实现缺陷及约束不足 | [9110 §15.5](https://www.rfc-editor.org/rfc/rfc9110.html#section-15.5)、[§15.5.14](https://www.rfc-editor.org/rfc/rfc9110.html#section-15.5.14)。S("POST /early","Content-Length: 1") 为 413、长度 0、关闭。若同时传 b=b"x" 实测为 200。非 HEAD 错误 SHOULD 说明原因及是否临时。 | [HFStatus.Holds、Explained](../theories/HFStatus.v#L116)、[HFRequestFields.HeadAct](../theories/HFRequestFields.v#L140)。[early_reply](../theories/RefServer.v#L185) 仅看目标，没有容量事实。给出真实拒绝理由和解释，重测分段。Holds 将 STooLarge 委托给应用，Explained 只检非空，单字节 note 不能证明解释充分。分段差异本身不能单独判违规。 |

## 分块、字段和切换

- **B1 高，有条件的实现缺陷。** [9112 §6.1](https://www.rfc-editor.org/rfc/rfc9112.html#section-6.1)、[§6.3](https://www.rfc-editor.org/rfc/rfc9112.html#section-6.3)。C("POST / --chunk --stdin") 首次连接发送单个数据块和终止块，无 Content-Length。HFSend.ReqFraming 的 qf_peer 要求已知对端支持，明确的用户配置可满足 MUST。应写明 --chunk 的知识前提并绑定到目标。正文已全读入，ahead=true 时单独 chunked 不满足 qf_length 的 Should。需解释保留尾字段的取舍或按已知长度发送。
- **B2 高，许可证据缺失。** [9110 §6.5.1](https://www.rfc-editor.org/rfc/rfc9110.html#section-6.5.1)、[§6.6.2](https://www.rfc-editor.org/rfc/rfc9110.html#section-6.6.2)。C 的分块用例和 S("GET /chunk") 均预告 x-ref 并发 x-ref:done。[HFTrailer.TrailerGen](../theories/HFTrailer.v#L41) 要求发送者知道该字段允许用作尾字段，属 MUST。按 [HFField.std](../theories/HFField.v#L54) 查不到此扩展。需定义其语法、可丢弃性、尾部许可和重复规则并证明，或停发。无 TE: trailers 单独不构成禁止发送的依据。
- **B3 中，应用前提。** [9110 §8.3](https://www.rfc-editor.org/rfc/rfc9110.html#section-8.3)、[§8.4](https://www.rfc-editor.org/rfc/rfc9110.html#section-8.4)。已知媒体类型时 SHOULD 标明，未知 stdin 不能直接判错。S("POST /","Content-Length: 1","Content-Encoding: gzip",b=b"x") 回 x，无编码说明。此输入不是有效 gzip，只证明路径未验证。按 [HFMedia.CtypeSent](../theories/HFMedia.v)、[HFRepr.EncodingSent](../theories/HFRepr.v#L59) 明确是新生成的不透明数据还是保留编码表示，后者须标记实际应用的编码。应补有效编码样本。
- **B4 高，实现缺陷及联合约束不足。** [9110 §7.8](https://www.rfc-editor.org/rfc/rfc9110.html#section-7.8)、[§15.2.2](https://www.rfc-editor.org/rfc/rfc9110.html#section-15.2.2)。S("GET /","Connection: upgrade","Upgrade: ref") 收到 101、Connection 和匹配的 Upgrade，随后 EOF。[HFDuplex.SwitchOk](../theories/HFDuplex.v#L111) 已管字段和顺序。[HFSwitch.SwitchFits](../theories/HFSwitch.v#L266) 另有 p_honor。新协议无法履行请求时 MUST NOT 切换。当前 [main.ml:40](main.ml#L40) 结束连接且没有接收交接的协议。须实现可履约的交接并检验尾字节，或不选择升级。不得用 loose 的恒真前提证明实际履约。
- **B5 高，实现缺陷及约束不足。** [9110 §9.3.6](https://www.rfc-editor.org/rfc/rfc9110.html#section-9.3.6)。S("CONNECT a:80","Expect: 100-continue","Content-Length: 1") 直接收到无长度和传输编码的 200，随后 EOF。S("CONNECT a:0") 得 400。无效端口拒绝和成功响应无定界字段符合 MUST。CONNECT 不含内容，不能由这例推导欠一个 100。成功信号表示已进入隧道，示例没有建立目的端连接。[HFMethod.A_connect](../theories/HFMethod.v#L390) 与 SwitchOk 缺目的端已就绪事实，[HFSwitch.TRun](../theories/HFSwitch.v#L532) 单独描述搬运。补联合前提和交接证据，或在未建立时拒绝。不得把模拟切换记作可用隧道。

## 允许的选择与回归门槛

[9110 §10.1.1](https://www.rfc-editor.org/rfc/rfc9110.html#section-10.1.1) 与 HFRequestFields.HeadAct、WaitOk 允许不同等待策略。S("POST /","Content-Length: 1","Expect: 100-continue") 未交正文即收 100。已有部分或全部内容时可省略 100。客户端 [main.ml:98–111](main.ml#L98) 收 100 或一次等待无可读字节时继续，收到提前最终响应停止等待。每次 select 的一秒并非总时限。这里的等待长度属实现自由。100 后错误处理另归连接审查。拒绝同时有 Expect 的升级亦是允许的选择。

[9110 §9.3.2](https://www.rfc-editor.org/rfc/rfc9110.html#section-9.3.2)、[§8.6](https://www.rfc-editor.org/rfc/rfc9110.html#section-8.6) 与 HFMethod.HeadOf 允许 HEAD 省略 Content-Length。S("HEAD /") 无正文符合要求。普通 Host 位于首位，分块预告与实发名一致，100、101 无正文或定界字段。以上为局部通过。

整改后按同一命令重新构建，逐个重放 C、S，固定记录提交、配置、状态、字段、正文、关闭及交接结果。补齐 HF 联合命题与实现映射，逐项说明 SHOULD 例外后重新签核。本轮已用上方函数重新执行 C3、C4、C6、C7 的 GET、S1、S2 的 HTTPS、S3、B1、B2、B4、B5 的成功切换用例，观察到相同输出。当前所有整改回归均待执行。

## 第一次整改复验 · 2026-12-27 03:02–03:03 UTC

**本轮暂不通过。** 同一基线加工作区整改，实测 CLI 的 SHA-256 为 `7eb80e814b9e87a579cb328ec3b2f9766bb9236f586325c7e523765a6427d37c`。复用了上面的 C、S，回环接收静默窗口为 150 毫秒。证据为原始收发与证明源码审阅，未独立重跑内核。无回包表示该窗口内没有观察到，另以实现分支确认。下文结论仅指这个快照。

### 已通过的项目与例外

- **C2–C7。** CONNECT a:80 使用 Host a:80。TRACE 带内容、空 POST 加 --expect、空分块 POST 加 --expect、GET 加 --stdin 均未连接。带正文的 OPTIONS 在两种定界下都有 application/octet-stream。空 GET、HEAD、CONNECT 不发长度。无响应时两次 POST 只发第一条。[RefOutbound.build_safe_ok、fixed_context](../theories/RefOutbound.v#L242) 和 [paced_run](../theories/RefOutbound.v#L27) 支持这些结果。UserAgentOk 的 silent=true 是固定静默配置，须在 CLI 契约中说明。C2 的原始 URI 缺省端口语义仍超出只有显式 host:port 的接口。
- **S1–S4。** HTTP/1.0 的 /chunk 无 Host 返回 400，有 Host 返回 200、长度 3、关闭，两者均无分块。明文绝对 HTTPS 请求得 421。If-None-Match 为星号时 GET、HEAD 得 304 无正文，POST 得 412。GET 使用不匹配的 If-Match 得 412。[RefPolicy.policy_accept、evaluation_ok](../theories/RefPolicy.v#L32) 证明允许目标和条件判决，不能单独推出每个分支的完整 Processing。观察到 200、304、400、405、412、413、415、421 有单个正确格式的 Date，日期与测试主机 UTC 相符，501、100、101 省略属允许选择。[RefCalendar.dated_origin、dated_octets](../theories/RefCalendar.v#L46) 结合 [RefTimed.final_date](../theories/RefTimed.v#L30) 支持日期及字节保持，提前和拒绝响应另用 dated_origin 的空 Date 前提。[main.ml:40–48](main.ml#L40) 的 UTC 转换与取样可信，Clock t t 不证明真实发送延迟。NoClock 未在该 CLI 注入。
- **B1、B2。** [RefFields.ref_defs](../theories/RefFields.v#L7) 明定 x-ref 可丢弃、不可合并且可作尾字段。分块请求和响应均预告并发出 done。[RefFields.known_length_chunk_request](../theories/RefFields.v#L247) 明确排除了已知长度下这个选择的 Should。若 --chunk 明确表示用户知道对端支持并主动演示尾字段，按 Must 验收该选项，默认定长按 Should 验收。参数自身不能证明真实对端能力。build_safe_ok 对实际分块给出 ReqOctets、ReqFraming 和部分上下文，ClientReq 只涉及定长投影。[H1Ser.ser_ok](../theories/H1Ser.v#L188) 排除传输编码及尾字段，故没有实际分块的 RequestContext。RefFields.build_chunk_fields 仍指旧 build，新的 OPTIONS 还会产生媒体类型行。全域证明需在 build_safe 上补齐 TrailerGen 和与定界无关的请求义务。此处是证明范围限制，并未观察到不合法的尾字段。
- **B5。** S("CONNECT a:80",b=b"x") 收到 200、Date、空行后是 x。改 b:80 得 403。[RefSwitch.connect_semantics、handoff_echo、handoff_end](../theories/RefSwitch.v#L36) 配合 [main.ml:34](main.ml#L34) 可验收指定本地回显端点和剩余字节交接。此结论限于 a:80 明确映射到内建服务的配置，未验证外部隧道。

### 阻断验收的项目

1. **C1 部分修复，高。** 原来不同主机的绝对目标未连接。另在 C 中用已绑定的端口 P 拼成 `GET http://127.0.0.1:P/` 及 `GET https://127.0.0.1:P/`，两者均经明文发出完整绝对目标。[RefOutbound.dest_for](../theories/RefOutbound.v#L47) 从报文反推 ToProxy，[main.ml:78–89](main.ml#L78) 未外部指定代理。此证据不适用于声明的直连源站。依据 C1 条款及 HFAuthority.MaySend，需把实际目的角色与 TargetSaid 绑定。若明确提供代理模式，另验其适用域。
2. **S5、S6 部分修复，高。** Z 得 501，PUT、DELETE、TRACE、OPTIONS 得 405，消除了错误的 200。但 [RefPolicy.supported](../theories/RefPolicy.v#L46) 对后四者为 false。若它代表 a_implemented，则 [HFStatus.Holds](../theories/HFStatus.v#L307) 的 SMethodNotAllowed 前提为假，且与 HFMethod.RefusalCode 的 Should 不符。[RefServer.problem_fields](../theories/RefServer.v#L26) 对 / 宣告 GET,HEAD,POST,CONNECT，实际 CONNECT 仅绑定 a:80。需区别已实现与按资源允许，用同一资源表核验 ErrorFields 的 405 分支及 HFResponseFields.AllowTrue。不能只检查有无 Allow。
3. **S5 的 GET 表示仍不一致，高。** S("GET /","Content-Length: 1",b=b"x") 返回 x，无正文请求返回 REF。[RefServer.echo_body](../theories/RefServer.v#L17) 不区分方法，[RefPolicy.context](../theories/RefPolicy.v#L28) 固定表示数据 REF。按所声明的同一资源、同一状态，HFMethod.A_get、HFTarget.content_get_delete 与 HFExchange.Exchange 缺乏共同见证。需使 GET 与所选表示一致，再核对 HEAD 和条件分支。客户端禁止发送该输入不能约束其他客户端。
4. **B3 新反例，高。** S("POST /","Content-Encoding:","Content-Length: 1",b=b"x") 返回 415 且有 Accept-Encoding: identity。显式 identity 或 gzip 也一样。[9110 §12.5.3](https://www.rfc-editor.org/rfc/rfc9110.html#section-12.5.3)、[HFNegotiated.Refuses415](../theories/HFNegotiated.v#L624) 和 [HFRepr.CodingRefused](../theories/HFRepr.v#L94) 要求区分原因。空列表无法见证任何被拒的编码，若另有原因则 r4_other 禁止该字段。显式 identity 虽属发送方 Should 例外，返回的偏好却依 CodingWeight 和 TakesTrue 声明接受 identity。该矛盾在 Must 仍成立。改按解析后的编码判定，并按实际拒绝原因选择字段。gzip 单例符合拒绝未知编码的策略。
5. **B4 部分修复，高。** S("GET /","Connection: upgrade","Upgrade: ref",b=b"x") 现在收到 101 后的 x，不带 x 只收到 101。授权与交接已实现，[RefSwitch.authorized](../theories/RefSwitch.v#L56) 非 CONNECT 分支没有 HFSwitch.SwitchFits 的 p_honor 见证。纯粹等待后续数据的回显服务没有给出原 GET 的等价结果。需证明新服务能履行该请求或对不适用请求放弃切换。不能以 CONNECT 的 MethodSem 或尾字节回显代替。

### 建议级与应用事实

**S7 尚未闭合。** 仅发 /early 的一字节长度头部得到 413、关闭，合并发送正文得到 200。需说明 HFStatus.Holds 所用 STooLarge 的真实容量策略。前一例及缺 Host 的 400 仍为零长度，对可识别非 HEAD 请求不满足 Explained Should。其他错误正文只重复三位状态码，足以过非空检查，不能充当已证实的详细解释。Should 例外需记录依据，未据此单独判定违反 Must。对普通 POST 带 100-continue 的分段输入仍观察到一次 100。

本次通过的局部项目保留。后续复验应固定更新后的二进制摘要，重放五组阻断用例，并单列应用前提、Should 例外以及尚未覆盖的联合证明。

## 最终发送复验 · 2026-12-27 03:09 UTC

**本次发送侧复验通过，限于下述应用契约与已检查的执行范围。** 测试前后 `_build/ref-http` 的 SHA-256 均为 `3e5f820cdb1a0fc2fc12f9b02eaceaa05e4d4d8617cd336538c3b77ff1756777`。重放上一轮五组阻断反例，均不再复现。本节取代前两轮对这些反例的开放判定。用例运行与证明源码审阅独立进行，未把正在编译的证明当作已完成内核复查。构建结论以相同源码的最终检查记录为准。

| 复验项 | 回环观测 | 判定与证据 |
|---|---|---|
| C1 直连请求 | 将 C 的临时监听地址填入绝对目标，http、https 两种方案均在连接前报 unsupported request。 | 通过。[RefOutbound.direct_form、target_check](../theories/RefOutbound.v#L47) 固定 ToOrigin 并排除 FAbsolute。 |
| S5、S6 方法与 Allow | S 对 / 分别发 PUT、DELETE、TRACE、OPTIONS，均得 405，Allow 恰为 GET、HEAD、POST。Z 得 501。 | 通过。[RefApp.ordinary_app、refused_reply](../theories/RefApp.v) 分离标准方法识别、普通资源许可和专用 CONNECT 目的地。ErrorOk 与 MethodSem 的目标为 Should。 |
| S5 获取表示 | S("GET /","Content-Length: 1",b=b"x") 得 REF，换 /chunk 得分块 REF 及 x-ref:done。 | 通过。[RefServer.echo_body](../theories/RefServer.v#L17) 已消除 GET 对输入正文的依赖。[RefApp.retrieval_reply](../theories/RefApp.v#L97) 覆盖策略接受且不升级的 GET、HEAD，HEAD 见证采用同一表示的定长 GET。 |
| B3 编码拒绝 | 复用上轮的一字节 POST，Content-Encoding 为空及 identity 均得 200 和 x。gzip 得 415 及 Accept-Encoding: identity。 | 通过。[RefPolicy.content_ok、refused_encoding](../theories/RefPolicy.v#L51) 与 [RefObligations.coding_refusal](../theories/RefObligations.v#L14) 对应实际编码集合及 Refuses415 Should。此测试只检查拒绝依据，未要求实现解码器。 |
| B4、B5 切换 | 在 S 中加 Connection: upgrade、Upgrade: ref 和 Content-Length。GET 长度 0 且无尾字节，101 后立即收到 REF。有尾字节 xyz 时收到 REFxyz。HEAD 同输入只收 xyz。POST 长度 1、输入 xxyz 时收 xxyz。CONNECT a:80 无长度且带尾字节 xyz，200 后只收到 xyz。带长度 1 则 400 并关闭。 | 通过。[RefServer.initial_record](../theories/RefServer.v#L263)、[RefObligations.service_open、payload_stops](../theories/RefObligations.v)、[main.ml:55](main.ml#L55) 共同说明先发初始记录、再交接尾部。仅适用于约定的 ref 协议和本地回显端点。service_open 的结论是 p_honor，未由此推得所有 GRun。 |
| S3 条件请求 | S("GET /","If-None-Match: *") 得 304、Date、空正文。 | 原反例通过。RefPolicy.evaluation_ok 以 Admit 为前提，连接 Prec Should 和计算判决。未将单个判决或测试扩张为所有前置条件、表示及最终报文的 Exchange 定理。 |

**S7 的容量事实与解释。** S("POST /early","Content-Length: 1","Expect: 100-continue") 仅发头部时直接得 413、Date、Connection: close、长度 17 和正文 `Content too large`。去掉 Expect 并同批发送 x 得 200 和 x。相同分段头部换 HEAD 得 100，完整 HEAD 得 200 无正文。[RefObligations.early_explanation](../theories/RefObligations.v#L39) 以 upload_limits 解释 STooLarge，已满足非空说明，且没有声称临时拒绝。按 [9110 §15.5.14](https://www.rfc-editor.org/rfc/rfc9110.html#section-15.5.14)，本项接受的应用选择是该端点不愿为尚未收齐的 POST 继续接收上传，完整到达时可以处理。其限额是当前接收阶段愿再接收的量。upload_limits 只按方法和目标给出应用事实，未证明固定字节阈值、资源耗尽或任意切分下状态码一致。保留这一契约时无实质冲突。不能据此宣称确定大小上限。此前缺 Host 的空 400 属独立的建议级例外，仍需在错误策略中说明。

**执行证明与验收层级。** 本次对 HFExec 的核验限于所列定理的前提与结论。[RefSend.build_safe_send](../theories/RefSend.v#L140) 在 build_safe 成功时对实际报文给出严格字节、RequestChecks、TrailerGen Should 及目标和上下文事实，覆盖含媒体类型的分块请求。定长按 ReqFraming Should。主动选择 --chunk 的前提是用户已知对端支持，为示例尾字段选择 Must，已知长度时不满足 Should 的限制仍成立。静默 User-Agent 配置不变。[RefJoint.joint_sound](../theories/RefJoint.v#L207) 以 Duplex 为前提，[RefRound.post_joint](../theories/RefRound.v#L156) 具体化了带时间的任意正文 POST 交换。它们不自动涵盖任意 OCaml 运行、外部时钟、全部应用例外或所有组合的语义联合证明。此前五项已有具体修复和回归，未发现这些发送行为与适用 Must 义务仍有冲突。全项目验收仍须合并读取、连接、构建与信任边界审查。
