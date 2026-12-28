# HS-VI-B HS637（第一部分）：响应语义一致的执行依据（HS-F272 仍有剩余义务）

HS636 按用户的裁决没有用 `HFDuplex.SentAs` 宣布语义一致，而是把缺口写成了一句可检验的话：**从完整交付推出客户端正文不短于服务器正文**。本轮（`theories/HSXSem.v`，新建，9 条）不是去加强 `SentAs`，而是绕开它，从客户端自己的读取步出发，把这一步做完。

本轮不新增公理，不修改 HF、HCC-X 或其他研究线的任何文件。

## 一、为什么绕开 `SentAs`

`HFDuplex.SentAs` 的正文条件是 `exists b, rsp_body r = rsp_body r' ++ b`，字段只到 `fs_sim`，尾部字段不在其中；`HSFull.sentas_not_bodies` 是这条松弛真实存在的常备见证（HEAD 的情形）。所以本轮不从 `SentAs` 出发。

另一条路本来就在库里：读在某一组文本开头的那一步，读到的是这一组的**第一条响应**，差别只到空格游程（`HSPipe.group_first`，底下是 `HFCut.classify_read`）。而 `Response.rsp_sim` 要求的正是：版本、状态码、原因相同，字段相似，**正文相等**，**尾部字段相似**。`sim_body`、`sim_trailers` 把后两项单独取出来。

## 二、一次客户端读取步

```coq
Theorem step_group_first c k k' q os ws u h z :
  KInv c k -> KStep c k k' -> c_got k' <> c_got k -> c_wait k = q :: os ->
  Wrote (req_method q) (offers_upgrade q) ws u false h -> c_in k = u ++ z ->
  exists r rs r', ws = r :: rs /\ c_got k' = c_got k ++ [(c_owner k, r')] /\ rsp_sim r r'.
```

依据是 `SORead.kstep_got`：一次归档步必然带着 `ClientSays … (c_in k) (CRead r' x' ck)`，并把 `(c_owner k, r')` 追加到 `c_got`。`step_body_pinned` 是它的语义读法：正文相等、尾部字段相似、状态码相同。

## 三、把这一步接到运行上

`SORead.owner_start` 把客户端已完成拥有的那些组的文本排在 `c_in k` 之前。只要它也已经收到正在读的这一组的字节，那些字节就是 `c_in k` 的开头——「之前那些组的文本」是同一段，依据是 `SORead.begins_unique_gtexts`。

```coq
Theorem group_front c d k s u :
  Steady c d (k, s) -> Framings k s -> reads k ->
  (forall j r, In (j, r) (c_got k) -> j < c_owner k) ->
  (exists v1, GTexts (firstn (c_owner k) (c_sent k)) (firstn (c_owner k) (vgroups s)) v1 /\
     Begins (v1 ++ u) (c_all k)) ->
  exists z, c_in k = u ++ z.
```

## 四、交付条件就是一个字节计数

同一个输出的两个前缀，按长度顺序互为前缀（`begins_le`）。所以上面那个交付条件不必写成关于 `c_all k` 的前缀假设，而可以写成一个计数：客户端收到的字节数，不少于服务器写到这一组为止写出的字节数。

```coq
Theorem delivered_front c d k s u v1 :
  Steady c d (k, s) -> Framings k s -> reads k ->
  (forall j r, In (j, r) (c_got k) -> j < c_owner k) ->
  GTexts (firstn (c_owner k) (c_sent k)) (firstn (c_owner k) (vgroups s)) v1 ->
  Begins (v1 ++ u) (s_out s) ->
  length v1 + length u <= length (c_all k) ->
  exists z, c_in k = u ++ z.
```

合起来：

```coq
Theorem delivered_step_pinned … :
  … -> exists r rs r', ws = r :: rs /\ c_got k' = c_got k ++ [(c_owner k, r')] /\
    rsp_body r = rsp_body r' /\ fs_sim (rsp_trailers r) (rsp_trailers r') /\
    rsp_status r = rsp_status r'.
```

这是从**完整字节交付**推出来的，不是从 `SentAs` 推出来的：客户端收到的字节数一旦够到这一组的末尾，它归档的那条响应与服务器写出的那一条在正文上相等、尾部字段相似。`Begins (c_all k) (s_out s)`（客户端收到的是服务器输出的前缀）来自 `HFConn.conn_ends`，不是新假设。

**但 HS-F272 不算闭合**，剩余义务见第五、第六节。

还剩的两处要先说清楚：

- 本轮对准的是一组的**第一条**响应。单终局响应组里它就是那一条；带中间响应（1xx）的组还需要逐条推进，归 HS638 之前的工作。
- 「`length v1 + length u <= length (c_all k)`」这项计数本轮作为前提，没有从 HS636 的区间相等反过来推。两者是同一件事的两面：HS636 说区间逐条相等，这里说字节数够；把前者当作后者的来源还要一步，HS638 收敛时一并交代。

## 五、与 `HSRead.span_read_back` 路线的对照

用户指出 HS-IV 已有的这条定理与本轮的接口正好对得上：

```coq
Theorem span_read_back ro e kk q ws w h z l n :
  Wrote (req_method q) (offers_upgrade q) ws w false h ->
  Answers ro e kk [q] (w ++ z) l ([], n) ->
  Forall2 rsp_sim ws (map snd l) /\ ...
```

两条路线的差别：

| | 本轮的 `group_first` 路线 | `span_read_back` 路线 |
|---|---|---|
| 覆盖的响应 | 只到这一组的**第一条**（单终局组即全部） | **整组** `Forall2 rsp_sim ws (map snd l)` |
| 需要的客户端证据 | 一次归档步的 `ClientSays`，等待表可以是 `q :: os`（流水线可用） | 一段完整读取的 `Answers ro e kk [q] (w ++ z) l ([], n)`，等待表写成 `[q]` |
| 还要做的事 | 带中间响应（1xx）的组要逐条推进 | 把真实运行的那几步归档提取成 `Answers` 证据；流水线里后续等待的请求 `os` 要说明不影响这段读取 |

所以下一轮优先改走 `span_read_back`：它一次给出整组的 `rsp_sim`，省掉逐条推进。要做的是「从运行的若干连续归档步提取 `Answers`」，以及流水线中 `os` 的处理。

## 六、HS-F272 的剩余义务（本轮没有做完的部分）

1. **整组而不只是第一条**：见第五节。
2. **尾部字段只到相似**：`Response.rsp_sim` 给的是 `fs_sim (rsp_trailers r) (rsp_trailers r')`，不是相等；把「尾部字段一致」说成等号需要另一步（空格游程归一化层面的交代）。
3. **`rsp_sim` 到 HCC-X 视图一致性**：本轮停在 HF 的响应记录上，没有把 `rsp_sim` 接到 HCC-X 的视图相等判定上。这一层是 HS638 收敛时要给的，包括 `rsp_sim` 下 HCC-X 的 `HSafe`／`HViol` 判定是否不变。
4. **字节计数的来源**：`length v1 + length u <= length (c_all k)` 本轮是前提，没有从 HS636 的区间相等反推。

## 执行域的三项固定报告

### HCC-X v0.1 单跳 H1

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e, HSafe(π_X(e))` | **NO** | `HSXHead.head_viol` |
| `∀e, ¬HViol(π_X(e))` | **NO** | 同上 |
| `∃e, HSafe(π_X(e))` | **YES** | `HSXFirst.first_xf_safe`、`HSXPipe.two_xf_safe`、`HSXMixed.mix_xf_safe` |
| `∃e, HGap(π_X(e))` | **OPEN** | 有判据，尚无落在判据上的执行 |

本轮不产生新的投影执行，判定一行未变。`HSFinal.DomRange`（HCC v1）按冻结表不变。

## 本轮的定理

`theories/HSXSem.v`（新建）：`sim_body`、`sim_trailers`、`step_group_first`、`step_body_pinned`、`group_front`、`run_step_pinned`、`begins_le`、`delivered_front`、`delivered_step_pinned`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXFirst HSXHead HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2372 -->
