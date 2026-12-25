# HS-IV-N：HS291 的答案是 NO——遵守 `Should` 的客户端也去不掉 `HeadKnown`

HS-IV-M 的结论是 `obeys (c_lv c) Should ∧ JRun ∧ HeadKnown → StrictAttrib`（`HSIdle.strict_attrib_head_should`）。HS-F130 把剩下的那个问题定为 HS276／HS291 的主目标：

```
JRun ∧ ClientShould  ⟹  StrictAttrib
```

**答案是 NO。** 缺口此前已经精确到一处：`HSIdle.strict_attrib_should` 本身不要 `HeadKnown`，但它要 `HFMulti.Framings`，而 `Framings` 只有 `HSRefuse.conn_framings` 这一条来路。本文给出一条可达运行，在它上面 `Framings` 失效，五条归属命题全部失效，而**客户端一步都没有越界**。

## 1. 见证

```coq
Theorem should_head_desync : exists c d k s,
  obeys (c_lv c) Should /\ JRun c d jfresh (k, s) /\ live k /\ c_end k <> EFin /\
  nth_error (c_sent k) 0 = Some head_q /\ req_method head_q = s_HEAD /\ length (c_sent k) = 2 /\
  nth_error (s_log s) 0 = Some (Refused 414 as_get) /\ framed (Refused 414 as_get) = Some as_get /\ as_get <> s_HEAD /\
  s_all s = pre2 /\ length (s_log s) = 1 /\ length (s_said s) = 1 /\
  RespRead k 1 smug_r /\ rsp_status smug_r = 200 /\ nth_error (s_said s) 1 = None /\
  ~ Framings k s /\ ~ HeadKnown k s /\ ~ StrictAttrib k s /\ ~ SimAttrib k s /\ ~ RespAttrib k s /\
  ~ ExceptionAttrib k s /\ ~ RequestAttrib k s.

Corollary strict_attrib_needs_head : ~ (forall c d k s, obeys (c_lv c) Should -> JRun c d jfresh (k, s) -> StrictAttrib k s).
Corollary framings_not_free : ~ (forall c d k s, obeys (c_lv c) Should -> JRun c d jfresh (k, s) -> Framings k s).
```

运行是 `HSIdle.head_desync_run`，十一步都是 `HFConn.JStep` 的构造子。两侧的合规等级都只说模型里的参数：客户端 `cl_should = mkCcfg RoleUA true Should`（`c_lv = Should`），服务器 `srv_lim = mkScfg false true lim_pre2 Should (fun _ => True)`（`k_lv = Should`）——**两边都在 `Should` 这一级**，与 RFC 全部允许行为之间的对应程度仍由 HF 的规范符合性工作负责（HS-F127）。

十一步：

1. `K_start head_q`：客户端登记一个 `HEAD` 请求（`head_q = q_of (B "HEAD")`）。
2. `K_write head_u`：把它**整条写出去**。
3. `K_start gq`：流水线上再登记一个 `GET`。此时 `c_wait ≠ []`，`K_start` 的那条前提是空成立的。
4. `W_arrive pre2`：服务器只收到请求行的**前两个字节**（`pre2 = firstn 2 head_u`，也就是 `HE`）。运行允许这样：`J_server` 只要求 `s_all` 是 `c_out` 的前段。
5. `W_take (Refused 414 as_get) Passing`：服务器按**自己对请求目标长度的限制**拒绝（`lim_pre2`，RFC 9112 §3：一个不愿解析更长目标的服务器 MUST 回 414，所以 `Spec.Allowed` 在 414 这一支不对输入设任何条件）。此刻还没有任何请求行到达，于是这条拒绝按 `HFDuplex.AnswersFor` 允许的方法分帧——**不是 HEAD**（`HSIdle.answers_pre2`）。用的结尾是 `E_waits`（`ServerThen … Drain`，`HSIdle.then_drain_pre2`）：它还没有越过这条请求、但再来一些字节就能越过，所以**它不是「该关了」的状态**（`s_due = false`）。
6. `W_answer`：那条 414 带正文，正文恰好是一段完整的 200 响应文本（`smug_t`，就是 HS274 用的那一条）。`HSIdle.r414body_wrote` 机证它是一组合法写出：`Content-Length` 与正文长度一致、不带 `Connection: close`、按 `GET` 分帧时 414 允许带正文。因为 `s_due = false`，`W_answer` 的 `Cd` 前提是空成立的，**所以这条 414 不必宣告关闭**。
7. `W_write t414body`：整条写出去。
8. `K_arrive t414body`：客户端全部收下。
9. `K_final head_q [gq] r414head smug_t CKeep`：客户端把这条 414 读成**自己那条 HEAD 的响应**。对 HEAD 的响应没有正文，不管 `Content-Length` 写了什么（RFC 9112 §6.3 第 1 条，`Response.no_body`），所以它**读到头部就停**，正文留在输入里。
10. 剩下的 `smug_t` 就是它读到的下一条响应。
11. `K_final gq [] smug_r [] CKeep`：客户端把它记在自己那条 `GET` 的序号上。

服务器决定了**一组**响应（`length (s_said s) = 1`），客户端记下了**两条**（序号 0 和 1）。序号 1 上 `nth_error (s_said s) 1 = None`，所以连最弱的 `HSAnswer.RespAttrib`（「读到的那条是服务器在同一序号决定的某条的字节级前段」）都失败——不需要比较状态码，那个序号上**什么都没有**。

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

## 3. 它说了什么，没说什么

说了：在 HF 当前的联合执行域里，`JRun ∧ ClientShould` 不足以保证响应归属，**无论归属命题取到多弱**。`HeadKnown`（或者别的什么能推出 `Framings` 的东西）是必须的，不是证明的残留。

没说：没有说任何真实服务器会把一段完整响应文本放进 414 的正文里；见证是对「HF 的执行语义允许的服务器」这个全称量词的一次实例化，说的是**模型允许**，不是**实现如此**。也没有说这条运行里谁违反了 RFC：两侧在模型里都是 `Should` 级，而模型的 `Should` 级与 RFC 的对应程度由 HF 负责。

对安全专家的线索（本项目只到这里为止，不做 PoC、不做复现）：这条运行是**按方法定界的错位**在模型里的形状，它需要三件事同时成立——

1. 一端按**请求的方法**给响应定界（对 HEAD 的响应没有正文），
2. 另一端在**还不知道方法**的时候就生成了响应（这里是读到两个字节就触发自己的限制），并且按一个带正文的方法分帧，
3. 这条响应**没有**宣告关闭，连接继续。

第 2 条就是关键：错位不需要任何一方「违规」，只需要**响应的分帧依据**与**对方给响应定界的依据**在同一条连接上取自不同的来源。

## 4. 顺带闭合的三项

`HSAnswer.framings_can_fail` 早就把这种失效写成了一个**状态**，当时留下的问题是「`JRun` 能不能到达它」，登记为 HS-O38、HS-O39a、HS-O39b。本文的运行到达了它：`nth_error (s_log s) 0 = Some (Refused 414 as_get)`、`framed … = Some as_get`、`nth_error (c_sent k) 0 = Some head_q` 而 `req_method head_q = s_HEAD`，于是 `Framings` 失效（`HSIdle.framings_not_free`）。所以这三项**不再是开放问题**：那个状态是可达的，并且在它上面归属确实失败。

## 5. HS276 还剩什么

剩下的是 HS292：提取比**整个 `Should` 配置**更局部的充分条件。本文把这个问题的形状也说清楚了——

- 对 HS274 那条路，起作用的是「不丢弃无法归属的字节」（`U_adrift`）；
- 对本文这条路，起作用的是别的东西：客户端在这里**完全合规**，救回归属的条件必须落在**服务器**一侧（谁可以按什么方法分帧），或者落在 `Framings` 本身。

所以「比 `Should` 更局部的充分条件」不会是单独一条客户端禁令，它至少要分成客户端侧（丢弃行为）与服务器侧（分帧依据）两部分。这一条登记为 HS292 的前提。

## 6. 本文没有做什么

- 没有改动任何冻结文本，没有改 HF 的任何定义或陈述，没有给任何已有定理加前提。
- 没有判定 `HeadKnown` 是不是**最弱**的那个充分条件：只证了去掉它不行。
- 没有碰 HF 的 `s_pre`／`vgroups`／`vdone`（#690 还没有合入 main），所以 HS-O51 的三步仍然在等那个 PR。

Rocq 改动：`theories/HSIdle.v` 从 86 条增至 104 条。HS 三十三个文件<!-- hs-count: HSAnswer HSAttrib HSBridge HSChain HSConn HSCons HSDomain HSExec HSFree HSGot HSHead HSIdle HSJoint HSKeep HSLife HSMain HSObl HSObs HSOct HSParse HSPartial HSPipe HSProto HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 900 -->共有 900 条定理、引理与推论，无公理、无未完成证明。
