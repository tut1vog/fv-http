# HS-IV-M：HS274 的二值答案是 NO——宽松客户端能把连接自己的 408 的正文当成别人的响应

HS273c 的第一半（`docs/hs-iv-m-blank-v1.md`）把「客户端先丢掉一组响应的头部、再在同一序号登记请求」这一情形按执行域切成两半，并证明遵守 `Should` 的客户端取不走那一组的任何字节。本文判定剩下的那一半：**宽松客户端那条路是通的**，而且通到底——它能让客户端在自己第一个请求的序号上记下一条 200，而服务器在那个序号上决定的是连接自己的 408。

所以 HS274（`JRun ∧ HeadKnown → StrictAttrib`）的答案是 **NO**，并且带着确切的执行域。

## 1. 见证

`theories/HSIdle.v`：

```coq
Theorem head_known_not_attrib : exists c d k s,
  JRun c d jfresh (k, s) /\ HeadKnown k s /\ live k /\ c_end k <> EFin /\
  RespRead k 0 smug_r /\ rsp_status smug_r = 200 /\
  nth_error (s_said s) 0 = Some [r408b] /\ rsp_status r408b = 408 /\
  nth_error (s_log s) 0 <> None /\ length (c_sent k) = 1 /\
  ~ StrictAttrib k s /\ ~ SimAttrib k s /\ ~ RespAttrib k s /\ ~ Steady c d (k, s) /\ ~ obeys (c_lv c) Should.
```

运行本身是 `lax_crossing_run`，逐步都是 `HFConn.JStep` 的构造子，两侧配置都是现成的：两侧的配置只说模型里的**形式化合规等级**：服务器是 `HSRefuse.origin_late`（`k_lv = Should`），客户端是 `cl_lax = mkCcfg RoleUA true Must`（`c_lv = Must`）。这两个等级是 HF 执行语义里的参数，**不等于**「完全遵守 RFC」或「遵守所有 MUST」——这两个执行域与 RFC 全部允许行为之间的对应程度由 HF 的规范符合性工作负责（HS-F127）。

响应方面只定义了两件东西，都由 `HFAssoc.octets_of` 按 `rser_ok` 机证为合法：

```coq
Definition smug_r : response := mkResponse (1, 1) 200 [] [(s_Content_Length, dec 0)] [] [].
Definition r408b : response := mkResponse (1, 1) 408 [] [(s_Content_Length, dec (length smug_t)); (s_connection, s_close)] smug_t [].
```

也就是：连接自己那条 408 带正文，而正文恰好是一段完整的 200 响应文本（`smug_t = rser smug_r`）。`r408b_wrote` 证明它是一组合法的写出（`HFServerConn.Replied (Idled m) [r408b] t408b CClose`）——408 可以带正文，Content-Length 与正文长度一致，`Connection: close` 与 `Told` 一致。

运行的九步：

1. `W_take`＋`HFServerConn.E_idle`：输入为空、`k_late` 成立，连接记下自己的 `Idled m`，`s_due := true`、模式 `Halted`（这正是 `HSRefuse.ref_s2`）。
2. `W_answer`：按那条记录决定响应组 `[r408b]`，`s_done` 变成 1，而客户端此时 `c_sent = []`。
3. `W_write head408`：先写出 408 的头部。
4. `K_arrive head408`：客户端收下这段头部。
5. `K_extra`（经 `HFAssoc.U_adrift`）：客户端把它**丢掉**。此时 `c_wait = []`，所以 `K_extra` 的前提都满足；`U_adrift` 要的正是 `~ obeys (c_lv c) Should`。
6. `K_start gq`：客户端登记自己的第一个请求（`GET`）。`K_start` 的 `c_wait s = [] -> c_in s = []` 这条前提此刻成立，**正是因为上一步把输入清空了**。
7. `W_write smug_t`：服务器写出 408 的正文，也就是那段 200 文本。
8. `K_arrive smug_t`：客户端收下它。
9. `K_final`：客户端把它读成自己那个 `GET` 的最终响应，记下 `(0, smug_r)`。

于是 `c_got = [(0, smug_r)]`，而 `s_said` 在序号 0 上是 `[r408b]`。`SentAs` 与 `rsp_sim` 都要求状态码相等，200 ≠ 408，所以三条归属命题——`HSParse.StrictAttrib`、`HSGot.SimAttrib`、`HSAnswer.RespAttrib`——在这条运行上同时失败。

## 2. 这条运行落在哪里

- **`HeadKnown` 成立，但是空成立。** 它只约束 HEAD：日志里那条记录的方法 `m` 与客户端的 `GET` 都不是 HEAD，前提就被排除了。换句话说，HS274 里的 `HeadKnown` 对这类错位一点约束力都没有——这正是 HS274 该被判定的原因。
- **`live k` 成立、`c_end k <> EFin` 也成立。** 所以 HS260/HS261 放宽到的那些执行条件（`HSGot.steady_sim_head_live`、`steady_sim_head_unclosed`）一条都不是缺的那一条。
- **`Steady` 不成立。** 这一条不是另证的，而是已有安全定理的逆否：`HSGot.steady_sim_attrib_live` 在 `Framings ∧ live` 下由 `Steady` 推出 `SimAttrib`，而这条运行满足 `Framings`（由 `HSRefuse.conn_framings` 从 `HeadKnown` 得到）与 `live`、却不满足 `SimAttrib`，所以它不满足 `Steady`。**`Steady` 是承重的，不是装饰。** 失效处就在第 2 步：`s_done` 变成 1 而 `c_sent` 还是空的。
- **执行域只差一件事：客户端不遵守 `Should`。** 服务器那一侧没有任何让步。

## 3. 它说了什么，没说什么

说了：在 SD 1.0 的 HTTP/1.1 连接模型里，`JRun ∧ HeadKnown` 不足以保证响应归属，**无论归属命题取到多弱**（`RespAttrib` 已经是最弱的一条，它只要求「读到的那条是服务器在同一序号决定的某条的字节级前段」）。要恢复归属，必须另外约束决定数与请求数的关系（`Steady`），或者另外约束客户端的取舍行为（`obeys … Should`）。

没说：没有说任何真实服务器会把一段完整响应文本放进 408 的正文里。见证是对「HF 的执行语义允许的服务器」这个全称量词的一个实例化——它说的是**模型允许**，不是**实现如此**。也没有说这条运行合乎 RFC：它只说这条运行落在 HF 的 `c_lv = Must` 执行域里，而那一步用的 `U_adrift` 在 HF 里挂在 `Should` 级上。

对安全专家的线索（本项目只到这里为止，不做 PoC、不做复现）：这条运行是响应队列错位的模型级形状，它需要两件事同时成立——**连接级的拒绝响应带有可被解析为响应的内容**，以及**一端会丢弃自己无法归属的字节而不是终止连接**。第二件事就是 `U_adrift`，它在实现里对应的是「跳过垃圾字节继续读下一个响应」这一类容错。

### 3.1 本轮分别公布的三条（HS-F127）

这三条是互相独立的，不能合成一句「规范允许走私」：

1. **HF 的 `Must` 级客户端存在使严格归属失败的可达执行**（本文的 `head_known_not_attrib`）。
2. **HF 的 `Should` 级客户端在 `HeadKnown` 下满足严格归属**（`HSIdle.strict_attrib_head_should`，在本栈最上面那个 PR 里）。
3. **HF 的这两个执行域与 RFC 全部允许行为之间的对应程度，仍由 HF 的规范符合性工作负责**，本文不作判断。

第 3 条不是客套话。评审独立核对了 RFC 9112 §9.2：没有待处理请求时收到数据，客户端**不能把它视为有效响应**（MUST NOT），而关闭连接是 SHOULD 级、纯 CRLF 的情况另有例外。HF 把「丢弃无法归属的字节」这件事挂在 `Should` 级的 `U_adrift` 上；如果 HF 的 `Must` 级最终要覆盖 §9.2 的那条 MUST NOT，本文这条见证所在的执行域就比现在的 `c_lv = Must` 更窄。那是 HF 的规范符合性问题，不是本判定的前提：本判定说的是「在 HF 当前的 `Must` 级执行域里可达」，并且这一点与第 2 条正面结论同时成立。

## 4. HS275 与 HS277 跟着一起判定

`HSAttrib.exception_strict_iff` 与 `HSAttrib.request_strict_iff` 在任意 `JRun` 上把结论搬到另外两种形式上，于是同一条运行把它们一并判定：

```coq
Corollary head_known_not_exception : exists c d k s,
  JRun c d jfresh (k, s) /\ HeadKnown k s /\ ~ ExceptionAttrib k s /\ ~ RequestAttrib k s /\ ~ StrictAttrib k s.
```

- **HS275（`JRun ∧ HeadKnown → ExceptionAttrib`）= NO。** 把连接自己那条记录列为具名例外救不回来：客户端记下响应的那个序号上**确实有**自己的请求（`nth_error (c_sent k) 0 = Some gq`），缺的是服务器在那个序号决定的响应。例外条款放宽的是「那个序号上的日志记录可以是 `Idled`」，而这条运行里失败的是 `SentAs`。
- **HS277 的一半**：`HeadKnown` 在这条运行上成立，所以把它整条去掉得到的 `JRun → StrictAttrib` 也是 **NO**（同一条运行即见证）。`HeadKnown` 的必要性（HS276）是另一个问题，本文没有做。

## 5. 还差什么

- **HS274 的收紧版仍然 OPEN**：`JRun ∧ HeadKnown ∧ obeys (c_lv c) Should → StrictAttrib`。HS273c 的第一半已经堵死了宽松客户端用的那条路（遵守 `Should` 时 `K_extra` 取走的只能是空的），HS273a／HS273c 的 `client_step_x0` 已经把客户端侧的保持做到不带任何数量界；剩下的是 HS273b 的另一半（从 `Ahead` 走到 `Crossing0` 的那一步仍卡在 `HFMulti.Later` 的推广）与 HS273d。
- 本文**没有**给任何已有定理加前提，也没有改 HF 的 `MInv`／`Ahead` 定义，没有动任何冻结文本。

Rocq 改动：`theories/HSIdle.v` 从 19 条增至 28 条。HS 三十三个文件<!-- hs-count: HSAnswer HSAttrib HSBridge HSChain HSConn HSCons HSDomain HSExec HSFree HSGot HSHead HSIdle HSJoint HSKeep HSLife HSMain HSObl HSObs HSOct HSParse HSPartial HSPipe HSProto HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 824 -->共有 824 条定理、引理与推论，无公理、无未完成证明。
