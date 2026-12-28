# HS-VI-B HS635：服务器一侧的响应文本铺满它的输出，以及 `inst_attrib` 的前提交代

HS634 证明了客户端归档的那些区间铺满它消费掉的字节。一般的响应对应定理还差另一半：服务器自己写出的那些响应文本，是不是也按序铺满它的输出；以及把两半拼起来时，`SORead.inst_attrib` 的那些前提究竟从哪里来。本轮（`theories/HSXJoin.v`，新建）做这两件事，外加用户在 #886 评审里要求的两项措辞整改。

本轮不新增公理，不修改 HF、HCC-X 或其他研究线的任何文件。

## 一、区间铺砌的算术

`STiles a sp` 说一串区间从 `a` 开始、首尾相接、每段非空，而且它们的长度之和正好等于终点（`schain` 加 `a + slen sp = sfin a sp`）。这一层只谈自然数区间，两端都不提。

- `recs_stiles`：HS634 的三元组铺砌（`HSXTile.Tiles`）去掉序号之后仍是区间铺砌。
- `spans_from_stiles`：只要每段文本非空，`HSLayout.spans_from off ts` 这个布局就从 `off` 起铺满这些文本拼起来的字节。文本非空是协议事实（`HFExpect.rspoctets_nonempty`），不是关于客户端的假设。
- `tilings_agree`：两个铺砌如果起点相同、终点相同、段数相同，而且逐段地一个含在另一个里，那么它们逐段相等。

```coq
Theorem tilings_agree a rs gs :
  STiles a rs -> STiles a gs -> length rs = length gs -> sfin a rs = sfin a gs ->
  (forall j x y, nth_error rs j = Some x -> nth_error gs j = Some y -> fst y <= fst x /\ snd x <= snd y) ->
  forall j x y, nth_error rs j = Some x -> nth_error gs j = Some y -> x = y.
```

「终点相同」是本轮证明过程中发现必须补的前提：没有它，含在里面的那个铺砌可以整体短一截。它是一条字节计数的等式（客户端消费掉的字节数等于服务器写出的字节数），不是「两端记录相等」。

## 二、服务器自己的响应文本与它们的位置

`HFServerConn.server_replies_nopre` 把服务器的输出拆成每个已答复日志条目一段文本。`replies_texts` 给这些文本起了名字，并且两个方向都能按序号取用：由响应组取文本，或由文本取响应组、日志条目与 `Replied`。

```coq
Theorem srv_texts_tile d s : SRun d sfresh s -> s_pre s = [] -> s_left s = [] ->
  s_done s = length (s_said s) ->
  (forall j ws, nth_error (s_said s) j = Some ws -> ws <> []) ->
  exists ts, length ts = length (s_said s) /\ s_out s = concat ts /\
    STiles 0 (spans_of ts) /\
    (forall j ws, nth_error (s_said s) j = Some ws ->
       exists t e h, nth_error ts j = Some t /\ nth_error (s_log s) j = Some e /\ Replied e ws t h).
```

前提全是服务器一端自己的：从 `sfresh` 起的一次运行、没有提前写出的字节（`s_pre s = []`）、没有欠着没写的字节（`s_left s = []`）、已答复条数等于响应组数、每组至少有一条响应。文本非空由 `replied_nonempty` 给出，它走 `HSProjResp.wrote_chunks` 与 `rsptext_nonempty`，所以「每组文本非空」不是额外假设，而是从组里有响应推出来的。

## 三、`SORead.inst_attrib` 的四项前提从哪里来（HS-F270）

`SORead.inst_attrib` 的完整形状是

```coq
Theorem inst_attrib c d l k s : STRun c d l (k, s) -> Framings k s -> reads k -> InstAttrib k s l.
```

而 `InstAttrib` 本身对每条记录还要求 `i < c_owner k` 与 `i < s_done s`。本轮把后两项单独命名：

```coq
Definition Settled (k : cconn) (s : sconn) (l : list jev) : Prop :=
  forall i a e, In (i, a, e) (recs l) -> i < c_owner k /\ i < s_done s.
```

- `settled_of_done`：`Settled` 可以从「客户端只为自己已经完成拥有的组归档」加上 `c_owner k <= s_done s` 得到。后一项是充分条件里的一项假设，不是本轮证明出来的事实。连接在最后一条响应写完之前关闭、或者某一组还在写的时候，它**可能**不成立；但并没有证明这类情形必然使它失效——服务器还在写某条响应而客户端也尚未完成对应归档时，数量界仍可能成立（HS-F274）。
- `settled_attrib`：在 `Settled` 之下，每条记录都拿得到同序号的日志条目、响应组、文本与 `Replied`，以及两侧的 `Begins` 和区间包含。
- 尚未答复完的那一组（`i = s_done s`，HF-III-H 的提前响应）不在 `Settled` 里，只能走 `SORead.inst_attrib_v`：它对这一组给出的是「提前组」那一支，没有日志条目。客户端仍然拥有的组（`c_owner k <= i`）两条路都够不着。
- `first_settled`、`two_settled`：HS630 与 HS632 的两条归档运行都满足 `Settled`，所以这个域不是空的。

另外按用户的评审更正一处归类：**`HSAnswer.RespSpan` 已经同时引用客户端和服务器两侧的记录**，不是服务器一端自己能够满足的内部条件，本轮的文件头与 `hs-vi-b-mixed-v1.md` 里原来的说法都按这一点改过。

## 四、为什么区间相等还不等于实例相等（接 HS-F271）

`tilings_agree` 只给区间相等。要把它用到真实运行上，还缺一步：`inst_attrib` 给的区间是以 `v0`（该组之前那些组的文本拼起来）为起点算的，而 `srv_texts_tile` 给的区间是以 `ts` 的前缀长度为起点算的，这两个起点目前还没有被证明是同一个数。可用的工具是 `SORead.begins_unique_gtexts`（同一串组、同一个输出的前缀唯一），接下来的方向是用它把 `v0` 钉到 `concat (firstn i ts)` 上。

这一步连同「每组只有一条终局响应、没有中间响应、没有连接级响应、两端相关字节均已完整交付和消费、每个请求恰有一次对应归档」这个域，以及区间相等之后仍需单独交代的响应语义一致性依据（预计走 `HFMulti.conn_exchange` 的 `SentAs`），都归 HS636。

## 执行域的三项固定报告

### HCC-X v0.1 单跳 H1

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e, HSafe(π_X(e))` | **NO** | `HSXHead.head_viol`（HEAD 定界过强，SD-II 已登记为定义缺口） |
| `∀e, ¬HViol(π_X(e))` | **NO** | 同上 |
| `∃e, HSafe(π_X(e))` | **YES** | `HSXFirst.first_xf_safe`、`HSXPipe.two_xf_safe`、`HSXMixed.mix_xf_safe` |
| `∃e, HGap(π_X(e))` | **OPEN** | 有判据（`HSXLife.part_q_gap`、`part_r_gap`、`switch_take_gap`），还没有落在判据上的具体执行 |

本轮没有改变任何一行判定：`HSXJoin.v` 不产生新的投影执行，只给算术层与服务器一侧的事实。

### `HSFinal.DomRange`（HCC v1，回归基线）

判定按 HS-V-C 的冻结表保持不变。

## 本轮的整改

- **HS-F268**（措辞）：`hs-vi-b-mixed-v1.md` 里「四段字节的长度互不相同」已收窄为 `mix_lengths` 实际证明的三项（两条请求长度不同、两条响应长度不同、同方向内部两个区间不同）。
- **HS-F269**（措辞）：同一文件里 `recs_chain` 的「对任意运行成立」已改为「对任意 `SORead.STRun` 成立」，并点明该关系逐步带着 `s_done ≤ length c_sent` 一类的限制，HS629 的 `HSXBegun.dom_run_not_genafter` 已证这类限制不能推广到全部 HF 执行。
- **HS-F270**：本报告第三节与 `theories/HSXJoin.v` 的文件头。
- **HS-F271**：第四节交代了缺口与下一步，正式处理在 HS636。

## 本轮的定理

`theories/HSXJoin.v`（新建）：`schain_sum`、`stiles_first`、`stiles_cons`、`stiles_fin`、`recs_schain`、`recs_sfin`、`recs_slen`、`recs_stiles`、`spans_from_stiles`、`tilings_agree`、`forall_from_nth`、`nth_error_lt`、`nth_firstn_some`、`replies_len`、`replied_nonempty`、`replies_texts`、`srv_texts_tile`、`settled_of_done`、`settled_attrib`、`first_settled`、`two_settled`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXFirst HSXHead HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPipe HSXTile HSXViews = 2351 -->
