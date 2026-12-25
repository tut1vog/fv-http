# HS-IV-N：HS291 的答案是 NO——遵守 `Should` 的客户端也去不掉 `HeadKnown`

HS-IV-M 的结论是 `obeys (c_lv c) Should ∧ JRun ∧ HeadKnown → StrictAttrib`（`HSIdle.strict_attrib_head_should`）。HS-F130 把剩下的那个问题定为 HS276／HS291 的主目标：

```
JRun ∧ ClientShould  ⟹  StrictAttrib
```

**在 HF 当前的执行域里，答案是 NO。** 缺口此前已经精确到一处：`HSIdle.strict_attrib_should` 本身不要 `HeadKnown`，但它要 `HFMulti.Framings`，而 `Framings` 只有 `HSRefuse.conn_framings` 这一条来路。本文给出一条可达运行，在它上面 `Framings` 失效，五条归属命题全部失效，而**客户端一步都没有越界**。

这条结论是对 HF 形式化执行域说的。它是否同时是对 RFC 合规的 HTTP 执行域说的，取决于 HF 当前的请求限制与提前拒绝语义是否准确覆盖规范，这一点本文**不作判定**，已交 HF 独立审查（HS-O51，见第 3 节）。

## 1. 见证

```coq
Theorem should_head_desync : exists c d k s,
  obeys (c_lv c) Should /\ obeys (k_lv d) Should /\ JRun c d jfresh (k, s) /\ live k /\ c_end k <> EFin /\
  nth_error (c_sent k) 0 = Some head_q /\ req_method head_q = s_HEAD /\ length (c_sent k) = 2 /\
  c_out k = head_u /\ c_left k = gu /\ s_all s = pre2 /\
  nth_error (s_log s) 0 = Some (Refused 414 as_get) /\ framed (Refused 414 as_get) = Some as_get /\ as_get <> s_HEAD /\
  length (s_log s) = 1 /\ length (s_said s) = 1 /\ NoPre s /\
  RespRead k 1 smug_r /\ rsp_status smug_r = 200 /\ nth_error (vgroups s) 1 = None /\
  ~ ChainSmuggling (conn_obs k s) 0 /\
  ~ Framings k s /\ ~ HeadKnown k s /\ ~ StrictAttrib k s /\ ~ SimAttrib k s /\ ~ RespAttrib k s /\
  ~ ExceptionAttrib k s /\ ~ RequestAttrib k s.

Corollary strict_attrib_needs_head : ~ (forall c d k s, obeys (c_lv c) Should -> JRun c d jfresh (k, s) -> StrictAttrib k s).
Corollary framings_not_free : ~ (forall c d k s, obeys (c_lv c) Should -> JRun c d jfresh (k, s) -> Framings k s).
```

两侧的合规等级都写进了结论（HS-F134）：客户端 `cl_should = mkCcfg RoleUA true Should`（`c_lv = Should`），服务器 `srv_lim = mkScfg false true lim_pre2 Should (fun _ => True)`（`k_lv = Should`）——**两边都在 `Should` 这一级**。同一条结论里还保留了 `~ ChainSmuggling (conn_obs k s) 0`（直接复用 `HSJoint.hs_conn_no`），所以这条运行把两件事明确分开了：**请求方向的 SD 1.0 边界没有被违反，失效的是响应归属**。

运行是 `HSIdle.head_desync_run`，**十步** `HFConn.JStep`（HS-F132）：

1. `K_start head_q`：客户端登记一个 `HEAD` 请求（`head_q = q_of (B "HEAD")`）。
2. `K_write head_u`：把它**整条写出去**。
3. `K_start gq`：流水线上再登记一个 `GET`。此时 `c_wait ≠ []`，`K_start` 的那条前提是空成立的。
4. `W_arrive pre2`：服务器只收到请求行的**前两个字节**（`pre2 = firstn 2 head_u`，也就是 `HE`）。运行允许这样：`J_server` 只要求 `s_all` 是 `c_out` 的前段。
5. `W_take (Refused 414 as_get) Passing`：服务器按模型里**自己对请求目标长度的限制**拒绝（`lim_pre2`）。此刻还没有任何请求行到达，于是这条拒绝按 `HFDuplex.AnswersFor` 允许的方法分帧——**不是 HEAD**（`HSIdle.answers_pre2`）。用的结尾是 `E_waits`（`ServerThen … Drain`，`HSIdle.then_drain_pre2`）：它还没有越过这条请求、但再来一些字节就能越过，所以**它不是「该关了」的状态**（`s_due = false`）。这一步的规范依据有实质性疑问，见第 3 节。
6. `W_answer`：那条 414 带正文，正文恰好是一段完整的 200 响应文本（`smug_t`，就是 HS274 用的那一条）。`HSIdle.r414body_wrote` 机证它是一组合法写出：`Content-Length` 与正文长度一致、不带 `Connection: close`、按 `GET` 分帧时 414 允许带正文。因为 `s_due = false`，`W_answer` 的 `Cd` 前提是空成立的，**所以这条 414 不必宣告关闭**。
7. `W_write t414body`：整条写出去。
8. `K_arrive t414body`：客户端全部收下。
9. `K_final head_q [gq] r414head smug_t CKeep`：客户端把这条 414 读成**自己那条 HEAD 的响应**。对 HEAD 的响应没有正文，不管 `Content-Length` 写了什么（RFC 9112 §6.3 第 1 条，`Response.no_body`），所以它**读到头部就停**，正文 `smug_t` 留在输入里。
10. `K_final gq [] smug_r [] CKeep`：剩下的 `smug_t` 就是它读到的下一条响应，客户端把它记在自己那条 `GET` 的序号上。

三个「已到哪一步」必须分开说（HS-F132），结论里都有对应的合取项：

| 对象 | 本运行终态 | 结论中的合取项 |
| --- | --- | --- |
| 服务器实际收到的请求字节 | 两个字节 `HE` | `s_all s = pre2` |
| 客户端已经写出的请求字节 | 只有那条 HEAD 的完整文本 | `c_out k = head_u` |
| 客户端已登记但尚未写出的请求 | 那条 GET，仍在待写缓冲里 | `c_left k = gu`、`length (c_sent k) = 2` |

所以这**不是**两条请求都已写出的流水线运行：第二条只完成了 `K_start` 登记，没有执行对应的 `K_write`。反例不依赖它被写出——客户端在序号 1 上记下一条响应，而服务器连第一条请求都没有读完。

服务器决定了**一组**响应（`length (s_said s) = 1`），客户端记下了**两条**（序号 0 和 1）。序号 1 上 `nth_error (vgroups s) 1 = None`，所以连最弱的 `HSAnswer.RespAttrib`（「读到的那条是服务器在同一序号决定的某条的字节级前段」）都失败——不需要比较状态码，那个序号上**什么都没有**。本运行 `NoPre s`（`s_pre s = []`），所以 `vgroups s = s_said s`，上面两种写法在这里是同一回事。

## 2. 客户端哪一步都没有越界

这一点是本文的全部分量，所以逐条写清楚：

| 客户端做的事 | 是不是 `Should` 级以下的行为 |
| --- | --- |
| 登记两条请求并流水线 | 不是，RFC 9112 §9.3 明确允许 |
| 把第一条请求整条写出 | 不是 |
| 读到的每个字节都归属到某条请求上 | 不是——它**没有**用 `K_extra`，没有 `U_adrift`，没有丢弃任何字节 |
| 按自己请求的方法给响应定界 | 不是，这正是 RFC 9112 §6.3 第 1 条要求的做法 |
| 在 HEAD 的响应之后继续读 | 不是，那条 414 没有宣告关闭 |

对照 HS274：那条见证需要客户端**丢掉**一段无法归属的字节（`U_adrift`，挂在 `Should` 级上），所以收紧到 `Should` 就堵死了。本文这条不需要客户端让步**任何**一步，堵不住。

两条见证给出的是两类不同的失效来源：

| 性质 | HS274 | HS291 |
| --- | --- | --- |
| 客户端遵守 SHOULD | 否 | 是 |
| 依赖客户端丢弃无归属字节 | 是 | 否 |
| `HeadKnown` | 成立 | 失败 |
| `StrictAttrib` | 失败 | 失败 |

## 3. 414 的规范依据存疑：HS-O51（HS-F131）

本文的见证使用的限制是

```coq
Definition lim_pre2 : limits := fun st u => st = 414 /\ u = pre2.
```

HF 把限制抽象为任意谓词 `limits := nat -> bytes -> Prop`，于是模型允许服务器**在尚未收到请求目标时就宣告请求目标超长**。RFC 9112 §3 把 414 与**已经收到**超过服务器愿意解析长度的 request-target 联系起来，RFC 9110 §15.5.15 也把 414 定义为目标 URI 过长导致的拒绝。服务器可以自行决定 URI 长度限制，这一点并不能直接推出它可以在还没有收到 URI 时认定它超长。此外，RFC 9110 §9.3.2 禁止服务器在 HEAD 响应中发送内容，而对「尚未识别方法时产生的提前拒绝」这条义务如何适用，规范没有现成答案。

因此必须区分两个命题，本文只证了第一个：

| 命题 | 状态 |
| --- | --- |
| `∃ e ∈ HF. ¬StrictAttrib(e)` | 已证（`HSIdle.should_head_desync`） |
| `∃ e ∈ RFCConformingHTTP. ¬StrictAttrib(e)` | 尚未证明 |

两者不可合并。本文不主张这条运行完全符合 RFC，也不主张 HTTP 标准本身允许这种行为。规范充分性审查已作为 **HS-O51** 正式交还 HF 独立裁决：任意 `limits` 谓词是否过度近似（O51a）、414 是否需要已观察到的超限证据（O51b）、413／414／431 的证据义务（O51c）、方法未识别时提前拒绝的正文与定界义务（O51d）、`AnswersFor` 对方法未知情形的抽象是否充分（O51e）、`Should` 等级能否代表相关义务已全部满足（O51f）、以及最终裁决与影响表（O51g）。HF 必须依据规范独立判断，不以恢复安全定理为目标修改定义；本 PR 的证明作为旧模型上的回归材料保留。

对安全专家的线索（本项目只到这里为止，不做 PoC、不做复现）：这条运行是**按方法定界的错位**在模型里的形状，它需要三件事同时成立——

1. 一端按**请求的方法**给响应定界（对 HEAD 的响应没有正文），
2. 另一端在**还不知道方法**的时候就生成了响应，并且按一个带正文的方法分帧，
3. 这条响应**没有**宣告关闭，连接继续。

第 2 条就是关键，也正是 HS-O51 要审查的那一条：错位不需要任何一方「违规」，只需要**响应的分帧依据**与**对方给响应定界的依据**在同一条连接上取自不同的来源。

## 4. 顺带闭合的两项（HS-F133）

| 编号 | 实际问题 | 处置 |
| --- | --- | --- |
| HS-O38 | 可达运行上 `Framings` 能否失效 | **本轮关闭** |
| HS-O43 | HEAD 盲拒在连接层是否可达 | **本轮关闭** |
| HS-O39a | 日志长度超过请求数量 | HS-IV-H 已关闭，与本轮无关 |
| HS-O39b | `Steady` 数量界能否被突破 | HS-IV-H 已关闭，与本轮无关 |

本文的运行给出了 `Framings` 失效的可达见证：`nth_error (s_log s) 0 = Some (Refused 414 as_get)`、`framed … = Some as_get`、`nth_error (c_sent k) 0 = Some head_q` 而 `req_method head_q = s_HEAD`（`HSIdle.framings_not_free`）。注意 `HSAnswer.framings_can_fail` 写的是**同类性质**的失效，但用的是 400 拒绝状态；本文用的是 414，所以**不能**声称 `framings_can_fail` 那个具体状态已被证明可达。

## 5. HS276 还剩什么

剩下的是 HS292 及其后续：提取比**整个 `Should` 配置**更局部的充分条件。本文把这个问题的形状也说清楚了——

- 对 HS274 那条路，起作用的是「不丢弃无法归属的字节」（`U_adrift`）；
- 对本文这条路，起作用的是别的东西：客户端在这里**完全合规**，救回归属的条件必须落在**服务器**一侧（谁可以按什么方法分帧），或者落在 `Framings` 本身。

两条见证说明了两类失效来源。**是否存在一条统一的不变量能够同时排除它们，本文不作判定**；「至少必须有两个独立条件」不是已证结论。接下来按 HS303–HS310 推进：分别提取现有 `Should` 证明实际使用的局部义务与 `HeadKnown` 实际提供的定界一致性义务，表述为可独立审查的协议性质，再证明两项联合推出严格归属，并检查是否仍然依赖整体 `Should` 配置。

## 6. 本文没有做什么

- 没有改动任何冻结文本，没有改 HF 的任何定义或陈述，没有给任何已有定理加前提。
- 没有判定 `HeadKnown` 是不是**最弱**的那个充分条件：只证了去掉它不行。
- 没有判定这条运行是否符合 RFC，也没有据此宣布 HTTP 标准存在固有缺陷。
- 本轮已随 #690 合入后的执行域重新机证：见证里的服务器状态补齐了 `s_pre`（本运行恒为 `[]`），`RespDecided` 改读 `vgroups` 后结论不变，`exception_strict_iff` 与 `request_strict_iff` 的 `NoPre` 前提由 `NoPre s` 就地满足。

Rocq 改动：`theories/HSIdle.v` 从 86 条增至 104 条。HS 三十三个文件<!-- hs-count: HSAnswer HSAttrib HSBridge HSChain HSConn HSCons HSDomain HSExec HSFree HSGot HSHead HSIdle HSJoint HSKeep HSLife HSMain HSObl HSObs HSOct HSParse HSPartial HSPipe HSProto HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 900 -->共有 900 条定理、引理与推论，无公理、无未完成证明。
