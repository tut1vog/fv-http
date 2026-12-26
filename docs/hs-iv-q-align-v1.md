# HTTP 标准安全性 HS-IV-Q（第二批）：客户端的读取轨迹与两个守卫的判定

<!-- hs-count: HSAlign HSAnswer HSAttrib HSBridge HSChain HSClose HSConn HSCons HSDomain HSExec HSFixed HSFree HSGot HSHead HSIdle HSJoint HSKeep HSLife HSLimit HSMain HSObl HSObs HSOct HSParse HSPartial HSPipe HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 1100 -->

本文是 HS-IV-Q 的第二批，机证全部在 `theories/HSAlign.v`（16 条陈述，无公理）。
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

## 2. 剩下的是什么

两边都切成了段，缺的只有**边界对齐**：客户端第 `i` 条记录所在的段，
与服务器第 `i` 组最后一条响应的字节，是不是同一段字节。
这正是分帧一致性在做的事，所以它不可能无条件成立，也不应当再被当作 `Framings` 的替身写进执行域。
本文**没有**证明边界对齐，也没有从客户端不漂移推出它——
那需要把两条切分一起归纳，是下一轮的事。本文把两边的切分都准备好了。

## 3. HS359：第二个守卫是免费的

`HSFixed.SeenRefusalStep` 对「既非限额也非 408」的拒绝要两件事：
读侧仍开（`s_end s = EOpen`），以及确实收到了字节（`blank (s_in s) = false`）。

第二件是**免费的**。每一步拒绝都带着 `HFServerConn.MayRefuse`，
而它的定义里本来就含 `HFServerRead.ReqBegun`，其前半正是「输入非空」
（`HSAlign.mayrefuse_nonempty`）。而桥接用这个守卫**只用来**得到这一件事：
`HSLimit.step_request_exists` 的证明最后推出 `s_in s = []` 再与守卫矛盾，空白性从头到尾没有进入。
于是 `HSAlign.step_request_ne` 把前提换成 `s_in s <> []`，结论不变。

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
那正是 §8 那一支，也就是 HS323 交给 HF 裁决的那个问题——
规范是否允许这样的响应，以及它按哪个方法分帧。在 HF 回答之前，这一类只能留在守卫里。

## 5. 判定表的变化

| 命题 | 上一轮 | 本轮 |
| --- | --- | --- |
| 客户端已读过的字节的结构 | 只有 `ki_suffix`（存在一个前缀） | **已证**：一条接一条的段（`client_read_trace`），`Should` 客户端的丢弃段都空白 |
| 守卫「输入非空」能否由运行推出 | 未判定（HS-F151） | **YES，免费**（`mayrefuse_nonempty`、`step_request_ne`） |
| 守卫「读侧仍开」能否由运行推出 | 未判定（HS-F151） | **只在 400 上需要**（`any_refusal_method`、`Seen400Step`） |
| `DomKeep` 之外的第三类 | 「不满足守卫的拒绝」 | 收缩为「读侧关闭后的 400 拒绝」＝§8 那一支（HF 的裁决） |
| 边界对齐（`GotAtGroup` 的客户端一半） | 未证 | 仍**未证**，两边的切分已经备好 |
| `DomKeep`／`DomShould` 上的严格归属 | OPEN | 仍 OPEN |

## 6. 这些结论说了什么、没说什么

- `client_read_trace` 是关于**状态**的：它说已读过的字节能切成段，
  **没有**说这些段与 `c_got k` 里的记录一一对应（跳过的响应与丢弃段都不进 `c_got`，状态里也不留痕迹）。
  要把段与记录对上，需要在不变量里额外记账，本文没有做。
- 第二个守卫的「免费」只对本文检查过的那一处用法成立
  （`HSLimit.step_request_exists` 的空输入矛盾）。若以后有别的地方要用空白性，那是另一回事。
- 第一个守卫**没有被证伪**，也没有被证明：本文只证明了它在 400 以外用不上。
  读侧关闭后的 400 拒绝在模型里是否可达、规范是否允许，本文都没有判定。
- `DomKeep400` 上的 YES 与 `HSFixed.dom_keep_seen_strict` 一样，仍要「没有 408 拒绝」
  与「`Idled` 不落在 HEAD 序号上」这两条记录条件；本文没有动它们。
- 本文没有研究最弱条件、统一不变量或独立条件的最少数量，也没有改动 HF 的任何定义。

## 7. 检查

- `scripts/check-hs.sh`：38 个文件通过，本文的 `hs-count` 为 1100。
- `scripts/check-readme-theorems.py` 与 `scripts/entry-docs.py`（`generate`／`reset`／`check-pr`）见 PR 描述。
