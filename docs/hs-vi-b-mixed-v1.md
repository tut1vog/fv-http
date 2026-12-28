# HS-VI-B HS633–HS634：异质流水线，以及客户端自己的读取铺满

本轮两件事：按 HS-F267 补一条内容可区分的流水线回归（HS633），以及为一般响应对应定理准备只提客户端的那一半（HS634）。

Rocq 文件是新增的 `theories/HSXMixed.v`（HS633，24 条结果）与 `theories/HSXTile.v`（HS634，12 条结果）。HS 一百三十三个文件<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXFirst HSXHead HSXLife HSXMixed HSXNormal HSXObs HSXPipe HSXTile HSXViews = 2330 -->共有 2330 条定理、引理与推论。本轮没有引入公理，也没有未完成的证明（`scripts/check-hs.sh` 对每条逐一 `Print Assumptions`）。没有修改 HF、HCC-X 或其他研究线的任何文件。

## 一、HS633：两条交换在两侧都不一样

HS632 的两条请求都是 `gq`、两条响应都是 `ok3`，所以那一轮只能说明「内容相同的两条消息不会被放到错误的区间」，不能检验「内容不同的两条消息会不会被弄混来源」。本轮把两侧都换成可区分的：

| | 第一次交换 | 第二次交换 |
|---|---|---|
| 请求 | `gq`，目标 `/` | `bq`，目标 `/b` |
| 响应 | `ok3`，200，正文 `abc` | `nf`，404，正文 `none` |

`mix_lengths` 证明的是：两条请求的字节长度不同，两条响应的字节长度不同，而且同一方向内部的两个区间不同。它没有断言这四段字节的长度两两互不相同（例如请求与响应之间的长度关系不在该定理之内）。（HS-F268）

```coq
Theorem mix_run : STRun cl2 origin2 l_mix (mix_k, mix_s).
```

步骤与 HS632 的那条相同，只是第二条请求与第二条响应换了内容；404 的响应字节经 `nf_octets`（走 `Server.resp_exec_sound`）证明确实是 `nf_r` 的序列化。

裁决与 HS632 平行，只是前提多了一条目标身份确定（两个目标各一条）：

| 结果 | 内容 |
|---|---|
| `mix_xf_wf` | `XOneH1B.HWF` |
| `mix_xf_normal` | `HSXNormal.NormalObs`（前提 `HSOne.TargetDet cx gq` 与 `HSOne.TargetDet cx bq`） |
| `mix_xf_safe` | `XOneH1B.HSafe` |
| `mix_xf_not_viol` | `~ XOneH1B.HViol` |
| `mix_dirq_same`／`mix_dirr_same` | 两端分别算出的请求表、响应表相同 |
| `mix_rows` | 逐行列出两端的响应记录，并且两条响应的状态码不同、正文不同，两条请求的目标不同 |
| `mix_jrun`／`mix_srv_reads`／`mix_buffers`／`mix_tiles` | 与 HS631、HS632 相同的执行事实 |

这正是 HS-F267 要的回归：内容可区分之后，区间、归属键与视图三项仍然逐行相等。

### 对照 REF-T3

REF-X 的 REF-T3 是「合规谓词缺少一个方向的义务，而所有已登记入口都通过了」。本轮的用意与它相同：HS632 的见证里每条消息都长得一样，所以「归属正确」这件事有可能只是因为无从区分而成立。换成四段互不相同的内容之后，`mix_dirr_same` 仍然成立，说明那一轮的结论不是这种退化情形。这条对照以后每轮继续做。

## 二、HS634：客户端自己的读取铺满它消费的字节

一般响应对应定理需要两端的表相同，而按用户的要求，执行域里不能直接写「两端记录相等」。本轮给出只提客户端一端的那一半。

```coq
Theorem recs_chain c d l b : STRun c d l b ->
  chain 0 (recs l) /\ rend 0 (recs l) <= cpos (fst b).

Theorem recs_tiles c d l k s : STRun c d l (k, s) -> rlen (recs l) = cpos k ->
  Tiles 0 (recs l) /\ rend 0 (recs l) = cpos k.
```

- `recs_chain` 对任意 `SORead.STRun` 成立（该关系在每一步都要求 `s_done ≤ length c_sent` 一类的限制；HS629 的 `HSXBegun.dom_run_not_genafter` 已经证明这类逐步限制不能推广到全部 HF 执行，所以这里的「任意」是指这一关系之内的任意运行，不是任意 HF 执行）（HS-F269）：客户端自己归档每条响应时记下的区间互不重叠、按序排列，而且都落在它已经消费掉的那段字节之内。证明是对 `SORead.STRun` 归纳：标签由 `SORead.jlab` 从两端状态算出，读取步的区间正是 `cpos` 从读前到读后的那一段，而 `SORead.says_cut` 保证每次读取至少吃掉一个字节。
- `recs_tiles` 多要一个条件：这些区间的长度之和等于 `cpos k`。它说的是「客户端只因为归档响应而消费字节」——没有 `K_skip`、也没有 `K_extra` 吃掉任何字节。这是关于客户端自己行为的条件，不涉及任何服务器记录。
- `tiles_consec` 由此给出：第 j+1 段从第 j 段结束的地方开始。

两条见证都满足这个条件：`first_tiles`、`two_tiles`，以及本轮的 `mix_tiles`；`two_reads_consecutive` 把流水线那条的结论写成「第二条响应的读取从第一条结束处开始」。

### 还欠什么

另一半在服务器一侧：`SORead.inst_attrib` 已经证明每条客户端记录都落在服务器为同序号日志条目写出的那一组的区间之内。把两半拼成「客户端归档的每条完整响应都唯一对应一条服务器写出实例，且区间、交换归属与响应语义一致」，还需要服务器的各组按序铺满它的输出（`HSProjResp.resp_instance_spans` 配 `HSAnswer.RespSpan`），以及记录条数等于写出的响应条数。这三项都是各端自己行为的条件，不是「两端记录相等」。HS635、HS636 做这一步拼装。

## 执行域的三项固定报告

### HCC-X v0.1 单跳 H1

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e, HSafe(π_X(e))` | **NO** | `HSXHead.head_viol`（HEAD 定界过强，SD-II 已登记为定义缺口） |
| `∀e, ¬HViol(π_X(e))` | **NO** | 同上 |
| `∃e, HSafe(π_X(e))` | **YES** | `HSXFirst.first_xf_safe`、`HSXPipe.two_xf_safe`、本轮的 `HSXMixed.mix_xf_safe`，三条都是投影出来的真实执行 |
| `∃e, HGap(π_X(e))` | **OPEN** | 有判据（`HSXLife.part_q_gap`、`part_r_gap`、`switch_take_gap`），还没有落在判据上的具体执行 |

### `HSFinal.DomRange`（HCC v1，回归基线）

判定按 HS-V-C 的冻结表保持不变。

## 本轮的定理

`theories/HSXMixed.v`（新建）：`nf_octets`、`mix_run`、`mix_out`、`mix_said`、`mix_cmeth`、`mix_lengths`、`mix_dirq_same`、`mix_dirr_same`、`mix_hq_bw`、`mix_hr_bw`、`mix_tabs`、`mix_keys`、`mix_keys_r`、`mix_dirq_normal`、`mix_dirr_normal`、`mix_xf_wf`、`mix_xf_normal`、`mix_xf_safe`、`mix_xf_not_viol`、`mix_rows`、`mix_jrun`、`mix_srv_reads`、`mix_buffers`、`mix_tiles`。

`theories/HSXTile.v`（新建）：`rend_snoc`、`chain_snoc`、`chain_sum`、`tiles_first`、`tiles_cons`、`tiles_consec`、`jlab_none_eq`、`recs_chain`、`recs_tiles`、`first_tiles`、`two_tiles`、`two_reads_consecutive`。
