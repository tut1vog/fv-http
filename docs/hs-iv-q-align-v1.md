# HTTP 标准安全性 HS-IV-Q（第二批）：客户端的读取轨迹与两个守卫的判定

<!-- hs-count: HSAlign HSAnswer HSAttrib HSBridge HSChain HSClose HSConn HSCons HSDomain HSExec HSFixed HSFree HSGot HSHead HSIdle HSJoint HSKeep HSLife HSLimit HSMain HSObl HSObs HSOct HSParse HSPartial HSPipe HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 1120 -->

本文是 HS-IV-Q 的第二批，机证全部在 `theories/HSAlign.v`（25 条陈述，无公理）。
两件事：HS353 剩下的客户端那一半的**结构**，以及 HS359、HS360 两个守卫的**判定**。

## 1. 客户端读取轨迹（HS353 的另一半）

第一批把跨端关闭保持收缩成一条关于字节位置的条件（`HSRHead.GotAtGroup`），
并证完了服务器那一半（`HSRHead.server_last_head`）。客户端那一半不可能无条件成立——
`HSFixed.close_not_kept` 就是一条它失败的运行——所以这里要的是它的结构。

`HFClientConn.KInv` 的 `ki_suffix` 只说「未读的尾巴是已到字节的后缀」，
对已读过的那一段什么也没说。本文把它补上：

**`HSAlign.client_read_trace`**：任何客户端运行里，
`c_all k = concat us ++ c_in k`，其中每个段 `u ∈ us` 要么是客户端在那里读出的一条响应的开头
（`HSAlign.ChunkHead`：非空，且以 `Response.RHead` 在 `Response.rlenient` 下读得出的头部开头），
要么是它按 `HFAssoc.Unowned` 丢掉的一段（`K_extra` 那一步，且丢掉的不是 `CStop`）。

证明是对客户端运行的归纳，逐步对应十个构造子：`K_arrive` 把新字节同时加在两头，
读取三步（`K_interim`、`K_final`、`K_skip`）各切下一段，`K_extra` 丢掉一段，其余各步两头都不动。
切段靠两条引理：`HSAlign.resp_chunk`（任意 profile、任意是否到末尾，
由 `HFOctets.rhead_cut` 与 `HSAlign.rbody_cut` 对 `Response.RBody` 的五个构造子逐一取出）
与 `HSAlign.skipped_chunk`（`HFClientConn.Skipped` 同样处理）。
注意 `HFOctets.rsp_octets` 只覆盖未到末尾的情形，所以切割这一步是单独证的。

**`HSAlign.client_read_trace_should`**：客户端在 `Should` 级时，丢掉的段都是空白的
（`HFAssoc.Unowned` 剩下的两支里，`U_close` 被 `n <> CStop` 排除，`U_adrift` 要求客户端不遵守 `Should`）。
也就是说，一个守规矩的客户端消费掉的字节就是一条接一条的响应，中间只夹空白。

这是 `HFServerConn.Replies` 的客户端对应物：服务器那边已写出的文本按组切分，
客户端这边已读过的字节按读取切分。

**每一段是什么（HS-F160）**：只有分解还不够，分解没有记下每段对应哪一条记录、哪一个序号、
以及是正常读取、跳过还是丢弃。`HSAlign.CSeg` 与 `CTrace` 把这些记进去，三种标签：
`CS_got i r`（读出并归档的响应，带它的序号与记录）、`CS_skipped`（拒收后跳过的响应）、
`CS_dropped`（按 `HFAssoc.Unowned` 丢掉的字节）；中间响应与最终响应由记录自己的状态码分辨
（`Response.interim`），所以三种标签够用。归档只增不减（`HSAlign.kstep_got`、`cseg_mono`），
所以旧段在新状态下仍是段，`HSAlign.client_ctrace` 是对运行的归纳，
`ctrace_readtrace` 说明它强于上面那条。

## 2. 剩下的是什么

缺的不只是一句「边界对齐」。即使有了带标签的轨迹，**每段占据的字节区间**仍然没有记下来，
也就没有和服务器的组边界对上：客户端第 `i` 条记录所在的段，
与服务器第 `i` 组里对应那条响应的字节，是不是同一段字节。
这正是分帧一致性在做的事，所以它不可能无条件成立，也不应当再被当作 `HFMulti.Framings` 的替身写进执行域。
本文**没有**证明区间对应，也没有从客户端不漂移推出它。
组那一侧的位置已经有现成的东西可用——SD-II 的 `SOResp.Piece` 与 `HSRHead.GotPlaced` 的四项位置——
把客户端这一侧的区间补上并与之对应，是下一轮的事。

## 3. HS359：第二个守卫是免费的

`HSFixed.SeenRefusalStep` 对「既非限额也非 408」的拒绝要两件事：
读侧仍开（`s_end s = EOpen`），以及确实收到了字节（`blank (s_in s) = false`）。

第二件**可以整个去掉**，但要把话说准（HS-F161）：
本文证的不是「非空白这个条件可以推出来」——非空与非空白并不等价
（`[CR; LF]` 非空却是空白的）。证的是**桥接从来只用到非空**：
`HSLimit.step_request_exists` 的证明最后推出 `s_in s = []` 再与守卫矛盾，空白性从头到尾没有进入，
所以把前提换成 `s_in s <> []` 结论不变（`HSAlign.step_request_ne`）；
而非空是免费的——每一步拒绝都带着 `HFServerConn.MayRefuse`，
它的定义里本来就含 `HFServerRead.ReqBegun`，其前半正是输入非空（`HSAlign.mayrefuse_nonempty`）。
两件事合起来：原来那条非空白的守卫可以移除。

## 4. HS360：第一个守卫只在一个状态码上需要

第一件**不是**免费的，但它需要的范围比原来写的窄得多。
`HSFixed.refusal_or_closing` 的第二支——§8 允许服务器在连接收尾时回应不完整的请求——
只会带 400 或 408 这两个状态码。所以状态码既非限额、非 408、也非 400 时，这一支自己就死了，
守卫根本用不上（`HSAlign.any_refusal_method`：把 `HSFixed.open_refusal_method` 的 `EOpen`
换成 `e = EOpen \/ st <> 400`）。

于是守卫缩成一条：

```
Seen400Step c s s' :=
  forall st f, s_log s' = s_log s ++ [Refused st f] ->
    limit st \/ st = 408 \/ st <> 400 \/ s_end s = EOpen.
```

`HSAlign.seen_of_seen400` 说它弱于原来那条，
`HSAlign.path_refusal_method_400`、`path_head_known_400`、`path_strict_400`
把 HS332 的三条结论原样搬到它上面，
`HSAlign.DomKeep400`、`dom_keep_seen_400`、`dom_keep_400_strict` 给出相应的执行域与同样的 YES。

**所以 HS-F151 记的那个第三类收缩成了一种情形**：读侧已经关闭之后做出的 400 拒绝。

这一类**不能整个等同于 §8 那一支**（HS-F162）：`HFServerRead.ServerSays` 有两条会拒绝的来源，
`SS_incomplete` 是 §8 那一支，而普通拒绝（经 `HFServerRead.Refusal`）对连接的结束状态没有任何要求。
`HSAlign.close_400_cases` 把两者分开写：读侧关闭后的 400 要么是普通拒绝，要么是 §8 那一支
（后者还必然满足 `NoRequest` 与 `ReqBegun`）。
`HSAlign.close_400_ordinary` 说明普通拒绝那一支在联合运行里仍然是读出请求行之后做出的，
和读侧是否关闭无关。只有 §8 那一支才是 HS323 交给 HF 裁决的问题——
规范是否允许这样的响应，以及它按哪个方法分帧。两边的工作可以各自推进。

## 5. 判定表的变化

| 命题 | 上一轮 | 本轮 |
| --- | --- | --- |
| 客户端已读过的字节的结构 | 只有 `ki_suffix`（存在一个前缀） | **已证**：一条接一条的段（`client_read_trace`），`Should` 客户端的丢弃段都空白 |
| 每段对应哪条记录、哪个序号、哪种消费 | 未记 | **已证**（`HSAlign.CSeg`、`CTrace`、`client_ctrace`，三种标签） |
| 每段占据的字节区间与组边界的对应 | 未记 | 仍**未记**（下一轮，复用 `SOResp.Piece` 与 `HSRHead.GotPlaced`） |
| 原守卫（输入非空白）能否去掉 | 未判定（HS-F151） | **可以**：桥接只用到非空，而非空免费（`mayrefuse_nonempty`、`step_request_ne`；非空与非空白不等价） |
| 守卫「读侧仍开」能否由运行推出 | 未判定（HS-F151） | **只在 400 上需要**（`any_refusal_method`、`Seen400Step`） |
| `DomKeep` 之外的第三类 | 「不满足守卫的拒绝」 | 收缩为「读侧关闭后的 400 拒绝」，其中只有 §8 那一支是 HF 的裁决（`close_400_cases`） |
| 区间对应（`GotPlaced` 的客户端一半） | 未证 | 仍**未证**；带标签的轨迹已备好，区间未记 |
| `DomKeep`／`DomShould` 上的严格归属 | OPEN | 仍 OPEN |

## 6. 这些结论说了什么、没说什么

- `client_read_trace` 是关于**状态**的：它说已读过的字节能切成段，不说别的。
  带标签的 `CTrace` 记下了每段的种类、以及归档段对应的序号与记录，
  但**没有**记下每段占据的字节区间，所以两条切分还谈不上已经对上
  （跳过的响应与丢弃段仍然不进 `c_got`）。区间这一步本文没有做。
- 第二个守卫的「免费」只对本文检查过的那一处用法成立
  （`HSLimit.step_request_exists` 的空输入矛盾）。若以后有别的地方要用空白性，那是另一回事。
- 第一个守卫**没有被证伪**，也没有被证明：本文只证明了它在 400 以外用不上。
  读侧关闭后的 400 拒绝在模型里是否可达、规范是否允许，本文都没有判定；
  而且这一类里普通拒绝与 §8 那一支要分开看（`close_400_cases`），不能都算作 §8。
- `DomKeep400` 上的 YES 与 `HSFixed.dom_keep_seen_strict` 一样，仍要「没有 408 拒绝」
  与「`Idled` 不落在 HEAD 序号上」这两条记录条件；本文没有动它们。
- 本文没有研究最弱条件、统一不变量或独立条件的最少数量，也没有改动 HF 的任何定义。

## 7. 检查

- `scripts/check-hs.sh`：38 个文件通过，本文的 `hs-count` 为 1120。
- `scripts/check-readme-theorems.py` 与 `scripts/entry-docs.py`（`generate`／`reset`／`check-pr`）见 PR 描述。
