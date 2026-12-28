# HS-VI-B HS637（第二部分）：归档顺序是定理，整组语义对应已接上

用户在 #898 的评审里指出三处要收紧（HS-F275 到 HS-F277）。本轮（`theories/HSXIdx.v`，新建，12 条）把其中两项做成定理，第三项按要求补齐回归；并按 #900 的评审改走 `HSGot.steady_said_sim` 这条已有路线，把整组响应的语义对应接到归档记录上（第四节）。

本轮不新增公理，不修改 HF、HCC-X 或其他研究线的任何文件。

## 一、HS-F275：`RecIndexed` 从执行规则推出

HS636 的 `HSXPin.recs_match` 把「第 j 条客户端归档记录的归属键是 j」当作前提。本轮在用户点名的那类运行上把它证出来：**归档的都是终局响应，而且没有组被跳过**。两项都写在一个配置的运行上，不比较两端的记录：

```coq
Definition FilesInOrder (c : ccfg) (d : scfg) : Prop :=
  forall l k s, STRun c d l (k, s) ->
    (forall i r q, In (i, r) (c_got k) -> nth_error (c_sent k) i = Some q -> is_final q r = true) /\
    (forall i, i < c_owner k -> got_of i (c_got k) <> []).
```

- `jstep_got`：一次 `HFConn.JStep` 要么不动 `c_got`，要么在末尾追加一条 `(c_owner k, r)`，而 `c_owner` 至多前进一格。服务器那一侧的步骤两者都不动。
- `recs_keys`：**运行的标签正好带着 `c_got` 的键**，`map (fun x => fst (fst x)) (recs l) = map fst (c_got k)`。依据是 `SORead.jlab` 的定义：它查 `nth_error (c_got k') (length (c_got k))`，所以追加一条就给出带那个键的 `JRec`，不追加就给出 `JNone`（`HSXTile.jlab_none_eq`）。
- `got_keys_seq`：在上面两项条件下，`map fst (c_got k) = seq 0 (c_owner k)` 且 `length (c_got k) = c_owner k`。归档必定前进这一半，用的是 HF 自己的不变量 `HFClientConn.ki_final`（终局响应的键一定小于 `c_owner`）；前进必定归档那一半，用的是「没有组被跳过」——如果前进时没有归档，这一组的记录就空着，与条件矛盾。
- `recs_indexed`：于是 `HSXPin.RecIndexed` 是定理。

所以 HS636 的结论现在可以这样读：**在归档的都是终局响应、没有组被跳过的运行上**，客户端每条归档记录的字节区间与同序号响应组的区间相同；归档按序这一项不再是额外假设。

## 二、HS-F276：这些字节确实是服务器的输出

`recs_match` 的布局是对着 `c_all k`（客户端收到的字节）说的。`HFConn.conn_ends` 已经把它放在服务器输出里面；只要客户端把输出收全、手上没有没解析完的字节，两者就重合：

```coq
Theorem match_bytes c d l k s :
  STRun c d l (k, s) -> Framings k s -> reads k -> … ->
  c_in k = [] -> length (s_out s) <= length (c_all k) ->
  exists us, s_out s = concat us /\ length us = c_owner k /\ … /\
    (forall i a e, In (i, a, e) (recs l) -> i < c_owner k ->
       exists u, nth_error us i = Some u /\
         a = length (concat (firstn i us)) /\ e = a + length u).
```

这就把区间说成了**服务器自己输出上的区间**。注意它没有断言 `us` 与 HS635 的 `HSXJoin.srv_texts_tile` 构造的文本列表逐项相等——那一条要用 `HFMulti.wrote_unique`，它要求其中一个 `Wrote` 的关闭定界标志为 `false`，覆盖范围另算。

## 三、HS-F277：另外两条已有运行的回归

`first_match`（HS630 的单请求）与 `mix_match`（HS633 的异质流水线）把 `recs_match` 的全部十项前提落到这两条既有运行上，不新造运行。分帧前提来自 `HSAnswer.framings_no_refusal`（两边服务器都没有拒绝），其余是各自状态的事实。加上 HS636 的 `two_match`，三条归档运行都在域内。

## 四、HS-F272：整组语义对应已经接上，缺口收窄为字段视图

用户指出 `HSGot.steady_said_sim`、`HSGot.steady_sim_attrib` 已经给出整组响应的语义对应，不必再为 `HSRead.span_read_back` 重新构造执行证据。本轮按这条路线做完了合成：

- `SORead.strun_steady` 把 HS636 已有的 `STRun ∧ Framings ∧ reads` 变成 `Steady`。
- `HSXIdx.recs_full` 把 `HSXPin.recs_match` 的区间结论与 `HSGot.steady_said_sim` 的语义结论并到同一条记录上：对每条归档记录 `(i, a, e)`，同时给出它在 `c_all k` 上的字节区间 `a = length (concat (firstn i us))`、`e = a + length u`，给出这段字节的来源 `Wrote (req_method q) (offers_upgrade q) ws u false h`，并给出 `Forall2 rsp_sim ws (got_of i (c_got k))`。

也就是说，在这个执行域里，客户端每条归档记录对应的响应，与服务器为同一请求写出的那一组响应逐条 `rsp_sim`，而 `rsp_sim` 已经包含版本、状态码、原因短语相等，正文严格相等，普通字段与尾部字段 `fs_sim`。HS637 第一部分的九条定理不再扩展，留作单步路线上的独立局部证明。

两点需要交代：

- `HSGot.steady_said_sim` 给出的是 `vgroups s` 的第 `i` 组，不是服务器已完成的 `s_said`。要把结论直接陈述在 `s_said` 上，还需通过相应的序号界建立转换，本轮没有做。
- `HSXPin.recs_match` 的文本列表 `us` 与 `HSXJoin.srv_texts_tile` 的文本列表之间的逐项相等仍未给出（HS-F276 的剩余部分）。

### `fs_sim` 不蕴含 HCC-X 的 `fsame`

用户建议优先证明 `fs_sim(fs₁, fs₂) ⇒ fsame(fs₁, fs₂)`，或者准确指出它缺少的前提。本轮的结论是**后者**，而且缺口的位置是确定的：

- `SpRun.fsim f g` 要求名字相等，值在 `sq`（压缩连续空白）之后相等。
- `RField5.FKeep n fs fs'` 对 `HFField.std_lists` 里的名字只要求 `list_elems` 相等，但对其余名字要求 `field_values n fs' = field_values n fs`，而 `field_values` 只是 `map snd (filter …)`，不做任何归一化。

两者的差就是空白压缩。`HSXIdx.fs_sim_not_fsame` 在模型里给出见证：`[(x-a, "p  q")]` 与 `[(x-a, "p q")]` 满足 `fs_sim`，不满足 `fsame`。所以从 `rsp_sim` 走到 HCC-X 的视图一致，对不在 `std_lists` 里的字段名，还需要额外前提——或者是该名字按列表读取，或者是它的值已经归一化——这不是靠收紧协议执行域能补上的，也不应当为此要求原始字段列表相等。

HS-F272 因此仍然开着，但剩余义务从四项收到两项：`rsp_sim` 到 HCC-X 响应视图的一致性（核心，缺口已定位到上面这一条），以及 `vgroups` 与 `s_said` 的序号界转换。整组覆盖与尾部字段的语义关系已经由 `recs_full` 与 `rsp_sim` 自身给出；完整交付的字节计数只是单步路线的条件，主定理这一路不需要它。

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

`theories/HSXIdx.v`（新建）：`jstep_got`、`jlab_rec`、`recs_keys`、`nth_error_seq_start`、`got_keys_seq`、`recs_indexed`、`match_bytes`、`first_match`、`mix_match`、`recs_full`、`fs_sim_not_fsame`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2383 -->
