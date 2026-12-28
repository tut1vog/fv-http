# HS-VI-B HS636：两套区间的逐项对应，以及响应语义还差什么

HS635 建立了两端各自的区间结构，但没有把它们接起来：`SORead.RecOK` 把一条记录夹在 `length v0` 与 `length v1` 之间，而 `HSXJoin.srv_texts_tile` 给的是另一套文本列表，两者的起点是不是同一个数还没有证明。本轮（`theories/HSXPin.v`，新建，13 条）按用户 #892 评审第四节的五步推进，并处理 HS-F271 至 HS-F274。

本轮不新增公理，不修改 HF、HCC-X 或其他研究线的任何文件。

## 一、两侧文本的对应（HS-F273）

- `gtexts_texts`：一条 `HFMulti.GTexts` 链就是每组一段文本的拼接，而且这个文本列表的**每个前缀仍是对应组前缀的链**；同时给出逐项的来源：第 `i` 段文本是为 `c_sent` 的第 `i` 条请求、`vgroups` 的第 `i` 组响应写出的，带着 `Wrote (req_method q) (offers_upgrade q) ws u false h`。
- `gtexts_pin`：同一个输出上，任何一条覆盖前 `i` 组的链都只能是这些文本的前 `i` 段拼起来的，依据是 `SORead.begins_unique_gtexts`。

```coq
Theorem gtexts_pin qs rs y us i v0 :
  Begins (concat us) y ->
  GTexts (firstn i qs) (firstn i rs) (concat (firstn i us)) ->
  GTexts (firstn i qs) (firstn i rs) v0 -> Begins v0 y ->
  v0 = concat (firstn i us).
```

这就是 F273 要的那一步。注意当前组的文本 `w` 本轮没有再单独和 `ts[i]` 对齐，因为不需要：`SORead.RecOK` 的上界见证 `v1` 覆盖的是前 `S i` 组，`gtexts_pin` 同样把它钉成 `concat (firstn (S i) us)`，所以区间的终点由文本列表自己决定，不依赖 `w` 与 `ts[i]` 相等。要再证一条文本相等可以用 `HFMulti.wrote_unique`，但它要求其中一个 `Wrote` 的关闭定界标志为 `false`，本轮用到的 `Wrote` 恰好都来自 `GTexts`（标志为 `false`），而 `Replied` 那一侧的标志未必是 `false`，所以那一条的覆盖范围要另行交代，本轮不写进结论。

`run_gspans` 把这两条合到一次运行上：

```coq
Theorem run_gspans c d l k s :
  STRun c d l (k, s) -> Framings k s -> reads k ->
  (forall j r, In (j, r) (c_got k) -> j < c_owner k) ->
  exists us, c_all k = concat us ++ c_in k /\
    length us = length (firstn (c_owner k) (c_sent k)) /\
    (forall i u, nth_error us i = Some u -> exists q ws h,
       nth_error (c_sent k) i = Some q /\ nth_error (vgroups s) i = Some ws /\
       Wrote (req_method q) (offers_upgrade q) ws u false h) /\
    (forall i a e, In (i, a, e) (recs l) -> i < c_owner k ->
       exists u, nth_error us i = Some u /\
         length (concat (firstn i us)) <= a /\
         e <= length (concat (firstn i us)) + length u).
```

## 二、逐项序号对应与区间相等（HS-F271）

`recs_match` 把客户端自己的铺砌（HS634）、服务器的布局（HS635）和上面的包含关系交给 `HSXJoin.tilings_agree`，得到逐条**区间相等**，并同时给出归属：

```coq
Theorem recs_match c d l k s :
  STRun c d l (k, s) -> Framings k s -> reads k ->
  (forall j r, In (j, r) (c_got k) -> j < c_owner k) ->
  (forall j ws, j < c_owner k -> nth_error (vgroups s) j = Some ws -> ws <> []) ->
  RecIndexed l ->
  rlen (recs l) = cpos k ->
  length (recs l) = c_owner k ->
  c_owner k <= length (c_sent k) ->
  cpos k + length (c_in k) = length (c_all k) ->
  exists us, c_all k = concat us ++ c_in k /\ length us = c_owner k /\
    (forall i u, nth_error us i = Some u -> exists q ws h, ...) /\
    (forall i a e, In (i, a, e) (recs l) -> i < c_owner k ->
       exists u, nth_error us i = Some u /\
         a = length (concat (firstn i us)) /\ e = a + length u).
```

前提里有一项是跨端的，其余各项只说一端（HS-F276 的更正：`HFMulti.Framings` 同时检查 `s_log` 与 `c_sent`，不是单端条件）：

| 前提 | 说的是谁 |
|---|---|
| `STRun`、`reads` | 执行关系与客户端自己的读取义务（沿用 HS635 的交代） |
| `Framings` | **跨端**：同时检查 `s_log` 与 `c_sent`（HS-F276） |
| 记录只属于已完成拥有的组 | 客户端 |
| 每个已答复组至少有一条响应 | 服务器 |
| `RecIndexed`（第 j 条记录的组序号是 j） | 客户端：每个请求恰有一次归档，按序。**这一项已经承担了一部分归属义务**，所以本轮结论应读作「在客户端按序归档等条件下」，不是无条件的归属（HS-F275） |
| `rlen (recs l) = cpos k` | 客户端：归档区间的长度之和等于它消费掉的字节数 |
| `length (recs l) = c_owner k` | 客户端：记录条数等于它完成拥有的组数 |
| `c_owner k <= length (c_sent k)` | 客户端 |
| `cpos k + length (c_in k) = length (c_all k)` | 客户端：消费掉的加上手上没解析完的，等于收到的 |

没有任何一项是「两端记录相等」或同等强度的假设，但 `RecIndexed` 预设了客户端归档序号的正确排列（HS-F275），`Framings` 是跨端条件（HS-F276）。从正常客户端的执行规则推出 `RecIndexed`（没有跳读、没有中间响应的运行）是 HS637 的首要任务。F271 举的那个反例（S=[0,4),[4,10) 与 C=[0,6),[6,10)）正是被 `tilings_agree` 的「逐段包含」挡住的：两套区间连续覆盖且数量相等还不够，必须逐段包含，而逐段包含在这里来自 `SORead.RecOK`。

## 三、响应语义：只有 `SentAs` 不能宣布语义一致（HS-F272）

用户的判断成立。`HFDuplex.SentAs` 的正文条件是 `exists b, rsp_body r = rsp_body r' ++ b`，允许客户端的正文只是服务器正文的开头；字段也只到 `fs_sim`（空格游程意义下的相似），尾部字段不在其中。本轮因此**不**用 `SentAs` 宣布语义一致，而是把它给了什么、还差什么写成定理：

```coq
Theorem exchange_fields c d k s i :
  Steady c d (k, s) -> Framings k s -> i < c_owner k -> i < s_done s ->
  exists ws, nth_error (s_said s) i = Some ws /\ Forall2 SentAs ws (got_of i (c_got k)) /\
    (forall j r r', nth_error ws j = Some r -> nth_error (got_of i (c_got k)) j = Some r' ->
       rsp_version r = rsp_version r' /\ rsp_status r = rsp_status r' /\
       rsp_reason r = rsp_reason r' /\ fs_sim (rsp_fields r) (rsp_fields r') /\
       (length (rsp_body r) <= length (rsp_body r') -> rsp_body r = rsp_body r')).
```

`sentas_body_full` 是其中的正文那一条：正文相等被归约为一个长度事实。所以 F272 的剩余义务是明确的一句话：**从完整交付推出客户端正文不短于服务器正文**。可走的两条路都已登记：复用 `HFExpect.received_decided` 的 `rsp_sim` 路线（`HFDuplex.sim_sent` 说明 `rsp_sim` 严格强于 `SentAs`），或者从本轮的区间相等加解析唯一性（`HFMulti.rsp_text_unique` 只给文本边界唯一，不给取值唯一，所以还需要一条取值层的往返引理）重新推出。在这一步做完之前，HS 不声称「客户端归档的响应与服务器写出的响应语义一致」，也不声称由此得到 HCC-X 视图一致。

### 还没有给出的两条（HS-F276）

`recs_match` 的结论是关于 `c_all k` 的：`c_all k = concat us ++ c_in k`。它**没有**直接给出 `s_out s = concat us`，也**没有**给出 `us` 与 HS635 的 `HSXJoin.srv_texts_tile` 构造的服务器文本列表逐项相等。这不影响区间定理本身；结合 `HFConn.conn_ends` 已有的前缀关系可以补一个推论，明确「这些字节确实来自服务器输出」，归 HS637。

## 四、在归档见证上检验全部前提

`two_match` 把 `recs_match` 的全部十项前提落到 HS632 的流水线运行上：两项分帧与读取义务来自 `HFMultiEx.two_done` 与 `HSProjEx.two_reads`，其余七项都是那次运行自己的状态事实。所以这个域不空，结论对一条真实执行成立。另外两条已有运行（HS630 的单请求、HS633 的异质流水线）的回归 `first_match`、`mix_match` 还没有补，归 HS637（不新造运行，HS-F277）。

## 五、HS-F274 的措辞整改

`docs/hs-vi-b-join-v1.md` 与入口文档里关于 `c_owner k <= s_done s` 的说法已改：它是充分条件里的一项假设，连接提前关闭或某组还在写时**可能**不成立；并没有证明这类情形必然使它失效——服务器还在写而客户端也尚未归档时，数量界仍可能成立。

## 执行域的三项固定报告

### HCC-X v0.1 单跳 H1

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e, HSafe(π_X(e))` | **NO** | `HSXHead.head_viol` |
| `∀e, ¬HViol(π_X(e))` | **NO** | 同上 |
| `∃e, HSafe(π_X(e))` | **YES** | `HSXFirst.first_xf_safe`、`HSXPipe.two_xf_safe`、`HSXMixed.mix_xf_safe` |
| `∃e, HGap(π_X(e))` | **OPEN** | 有判据，尚无落在判据上的执行 |

本轮不产生新的投影执行，没有改变任何一行判定。`HSFinal.DomRange`（HCC v1）按冻结表不变。

## 本轮的定理

`theories/HSXPin.v`（新建）：`gtexts_texts`、`gtexts_pin`、`firstn_snoc_nth`、`run_gspans`、`nth_error_det`、`spans_from_len`、`spans_from_slen`、`recs_match`、`forall2_nth`、`sentas_body_full`、`exchange_fields`、`two_match`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXFirst HSXHead HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXTile HSXViews = 2363 -->
