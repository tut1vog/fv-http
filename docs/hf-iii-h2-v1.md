# HTTP 协议形式化 HF-III-H2：代理联合执行（第 0 部分：IV478 的三项移交）

HF 的最终目标、验收标准与里程碑见 [`hf-goals.md`](hf-goals.md)。HF-III-H2 的范围由 #690 复审第五节给出：

- 代理双连接；
- 请求与响应的流式转发（HF-R5）；
- Expect 与提前响应接入代理执行；
- 响应来源；
- CONNECT、Upgrade 与隧道（HF-R7）；
- 跨阶段组合。

本文件先记录第 0 部分（H2-0）。它处理 IV-IX-B 评审第三节交给 HF 的三项：fq_length、fq_host_gone、代理与网关的角色区分。H2 的其余部分尚未开始。按用户安排，本 PR 在 H2-0 这个可以停下的点上提交。

HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCheck HFClient HFClientConn HFClientRead HFConditional HFConn HFConnEx HFContext HFDecode HFDuplex HFDuplexEx HFExact HFExchange HFExpect HFExpectConn HFExpectConnEx HFExpectEx HFField HFFlow HFFlowEx HFGenerate HFGiven HFIncr HFLife HFLimits HFLookup HFMedia HFMessage HFMethod HFMulti HFMultiEx HFMultipart HFNegotiate HFNegotiated HFOctets HFOrigin HFPartial HFPercent HFPersist HFPipe HFProcessing HFProxy HFProxyRun HFProxyRunEx HFReceive HFRegress HFRelay HFRepr HFRequestFields HFResource HFResponseFields HFRole HFRoles HFRouted HFSend HFSeq HFServerConn HFServerRead HFStatus HFSwitch HFSwitchEx HFSyntax HFTarget HFTargetUri HFTrailer HFTrip HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits = 2661 -->共 2661 条，全部不含公理。

| 文件 | 内容 |
| --- | --- |
| `theories/HFProxy.v` | `fq_length` 改为 RFC 9110 §8.6 的形式；新增 `canon_length`、`canon_length_ok`、`leading_zero_length` |
| `theories/HFRoles.v`（新） | 端角色 `endpt`、中间组件种类 `ikind`、消息方向 `mdir`；按种类与方向分派的义务 `Duty`；Via 的两种强度；Host 被 Connection 点名时的四段陈述 |
| `theories/HFGenerate.v`、`theories/SNField.v` | 拆开 `fq_length` 的两处证明随之调整，陈述不变 |

## 1. fq_length（移交一）

RFC 9110 §8.6 规定 Content-Length 的语法是 `1*DIGIT`，值是内容的十进制长度，没有禁止前导零。原 `fq_length` 要求转发的长度文本等于规范十进制表示 `dec`，这比 RFC 强。

新的要求是：要么没有 Content-Length，要么恰好一个值 `v`，满足 `matches content_length v` 且 `decimal_value v = length (req_body q')`。原来的要求保留为 `canon_length`，即 HF 自己的发送器写出的更强性质：

- `canon_length_ok`：前者推出后者；
- `leading_zero_length`：`05` 是合法的长度 5，但不是规范文本。

这是一次放宽，原来满足 `FwdReq` 的转发仍然满足。

## 2. fq_host_gone（移交二）

报文是 origin-form、而 Connection 点名了 Host 时（`HostNamed q`），分四段陈述：

1. **输入方的问题。** RFC 9112 §3.2 要求客户端在每个 HTTP/1.1 请求中发送 Host，没有 Host 的请求服务器回 400。把 Host 列为连接选项，等于要求下一跳收不到 Host，与 §3.2 冲突。RFC 9110 §7.6.1 的「发送方 MUST NOT 把面向内容所有接收者的字段列为连接选项」是否直接覆盖 Host，原文举的例子是 Cache-Control，HF 不作这个更强的断言。
2. **中间节点的清理。** 中间节点移除 Connection 点名的字段（§7.6.1）。代理转发的请求里没有来自客户端的 Host（`fq_host_gone`）。
3. **清理后能否转发。** 作为代理的转发不能：剩下的请求没有 Host，不是合法的 HTTP/1.1 请求（`host_gone_invalid`）。没有一个满足 `FwdReq` 又合法的转发（`proxy_host_named_unsent`），代理只能自己回应。
4. **有无独立的目标来源。** 代理没有：目标中没有 authority。网关以用户代理的身份向下一跳发请求，它自己的请求恰好有一个 Host（`gateway_host`）。

`FwdReq` 的定义没有改，改的是陈述方式：清理后的结果不再被读作「合规的转发」。

## 3. 代理与网关（移交三）

三个概念分开表达：

- `endpt`：一方在连接上是客户端还是服务器（两端分别是 `HFClientConn`、`HFServerConn`）；
- `ikind`：一方在链路中是源服务器、代理还是网关（RFC 9110 §3.7）；
- `mdir`：消息是请求还是响应。

`HFServerConn.k_proxy` 只表示第二项在服务器一端的取值，即这个服务器是不是代理（`ServerOf`、`is_proxy`）。它决定 RFC 9112 §9.3、RFC 9110 §10.1.1 给「代理」的规则。网关对它的客户端是源服务器（§3.7），所以服务器一端取 `k_proxy = false`（`server_proxy`）。

`Duty k d` 按种类与方向分派：

| 种类 | 请求 | 响应 |
| --- | --- | --- |
| 代理 | `HFProxy.FwdReq` | `HFProxy.FwdResp` |
| 网关 | `HFRole.GwReq`（中间节点的共同义务，并且向下一跳是用户代理） | `HFRole.GwResp` |
| 源服务器 | 不转发 | 不转发 |

Via 的强度（§7.6.3）：

- 每个中间节点都给请求加 Via（`requests_signed`）；
- 代理给每个响应加 Via（`responses_signed`）；
- 网关可以不加（`gateway_may_not_sign`）。

代理能做的转发，网关在请求是用户代理可以发出的请求时也能做（`proxy_gateway_req`、`proxy_gateway_resp`）。网关的义务在 HF-II-A 已有（`HFRole`），本部分没有新的网关语义，只是把它与代理在同一个入口下分开。

## 4. 影响说明

| 范围 | 变化 | 影响 | 处理 |
| --- | --- | --- | --- |
| `HFProxy.fq_length` | 放宽 | 构造 `FwdReq` 的证明在这一项给出数字串与数值；拆开它的证明多一个存在量词 | `HFProxy`、`HFGenerate`、`SNField` 已改，陈述不变；`HFProxy` 的 93 个反向依赖已编译 |
| IV（`implementations/lifecycle/HapRules.v`、`HapLength.v`） | `HapRules.forward_iff` 的证明有两处要由 `rule_length` 的规范十进制推出放宽后的条件 | 陈述不变；IV 定理数目不变（760） | 两处各加一次 `HFProxy.canon_length_ok`；`HapLength` 的注释改为 `canon_length`。IV 文档中「`fq_length` 的十进制文本强于 RFC」一项（`docs/iv-ix-b.md`、`docs/iv-ix-final.md`）由 IV 更新 |
| `fq_host_gone`、`k_proxy` | 定义不变 | 无 | 新的陈述在 `HFRoles` |

## 5. 合法性、充分性、可组合性

1. **合法性。** `fq_length` 回到 RFC 9110 §8.6 的文字。Host 的四段陈述逐条对应 RFC 9110 §7.6.1、RFC 9112 §3.2。Via 的两种强度对应 §7.6.3。
2. **充分性。** `fq_length` 的放宽不排除任何原有转发。角色区分只把已有的 `FwdReq`、`FwdResp`、`GwReq`、`GwResp` 放到同一个入口，没有给出新的网关行为。没有证明网关的义务是完整的：例如网关对 Host 的改写自由，仍按 `HFRole.GwReq` 的用户代理义务处理。
3. **可组合性。** `Duty` 是 H2 代理联合执行的入口：下游一端的服务器配置由 `ServerOf` 决定，转发的每条消息由 `Duty` 决定。H2 的双连接模型将在这上面搭建。
