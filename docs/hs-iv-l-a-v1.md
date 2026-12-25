# HS-IV-L A 组：流水线上的响应组，与运行在组前端做不到的事（HS225 到 HS231）

HS-IV-K 的解析一侧只在**一个**等待中的请求上成立（`c_wait k = [q]`），HS-F104 要求把这个限制讲明白而不是糊过去。本轮把它去掉，并把「运行在一个已写出响应组的前端做不到什么」钉死两条。HS232 没有完成，第 6 节写明剩下的是什么。

三条结论：

1. **队首请求的响应组在有等待队列尾的情况下照样读回来**：同一个归纳带着任意的等待队列尾 `os`——已完成的响应组回答它自己那条请求，把尾巴原样留在后面（HS228）。HS220 的运行结论随之推广，`c_wait k = [q]` 这个限制去掉了。要说准的是：前提是 `c_wait k = q :: os`，证明的是**当前队首**那条请求的响应组可以完整读取，后面允许排着任意多条等待请求；**没有**证明从流水线初始状态经过前面所有响应组之后，任意指定序号的那个组都能正确读取（HS-F107）。
2. **三种收尾分开**：`CKeep`、`CClose`、`CTunnel` 各自给出客户端读完以后的状态（HS227）。
3. **运行在组前端做不到两件事**：读成别的响应（`group_first`：读到的一定与该组第一条 `rsp_sim`），以及拒绝并跳过它（`group_no_skip`：`HFClientConn.KStep` 的 `K_skip` 构造子需要一个 `CRefuse`，而已写出的响应组前端给不出 `CRefuse`）。这正是一条运行可能**不**构成 `HFAssoc.Answers` 派生的两种方式（HS229、HS230）。两条的适用域都是「完整响应组已经位于输入前端」的状态，**不**覆盖只收到部分字节的中间状态（HS-F108）；`HFMulti.no_refuse` 已经给出更一般的形式（`RspOctets rstrict m u r kk -> u ++ v = xs ++ bb -> ~ ClientSays ro e m xs CRefuse`，`xs` 可以是尚未收齐的输入），连同 `HFMulti.no_refuse_close` 可以直接复用，本轮没有重复证明也没有把结论扩到那里。

Rocq 改动：新增 `theories/HSPipe.v`（11 条结果）。HS 二十六个文件<!-- hs-count: HSAnswer HSBridge HSConn HSCons HSDomain HSExec HSHead HSJoint HSKeep HSLife HSMain HSObl HSObs HSOct HSParse HSPipe HSProto HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrip = 696 -->共有 696 条定理、引理与推论，无公理、无未完成证明。SD 1.0 与 HS-Proto v1.0 冻结清单未改，HF 与 SD-II 的定义一行未动；本轮没有碰 HF 的 HS-O44 分支，B 组（HS233–HS240）另行提交。

## 1. 本轮任务与完成情况

| 编号 | 任务 | 完成情况 |
| --- | --- | --- |
| HS225 | 完成 HS-F103–F106 | 已完成，随 #680 合入 |
| HS226 | 补齐完整解析的剩余字节定理 | 已完成（`HSRead.span_rest`，随 HS-F103 交付） |
| HS227 | 分别处理 `CKeep`、`CClose`、`CTunnel` | **本轮**：`span_end_cases` |
| HS228 | 把单请求等待队列推广到 `q :: os` | **本轮**：`wrote_all_wait`、`span_answers_wait`、`span_records_wait`、`span_got_exact_wait` |
| HS229 | 从实际 `K_interim` 步骤恢复解析关系 | **部分**：`group_step_first`（该步记下的就是该组第一条，up to `rsp_sim`） |
| HS230 | 从实际 `K_final` 步骤恢复解析关系 | **部分**：同上，同一条定理覆盖两个构造子 |
| HS231 | 处理分段到达、等待及其他交错步骤 | **部分**：`answers_keeps`（后续字节到达、输入结束被获知都不会推翻已有解析）、`answers_compose`（一条派生接着另一条） |
| HS232 | 运行 → `Answers` 的对应，判定 HS-O48b-1 | **未完成**，见第 6 节；两种失败方式已排除，两条通用引理已就位 |

## 2. HS228：队首请求，加上任意长的等待队列尾

```coq
Theorem wrote_all_wait ro e kk q os ws w d h z : Wrote (req_method q) (offers_upgrade q) ws w d h ->
  (d = true -> z = [] /\ e = EFin) ->
  Answers ro e kk (q :: os) (w ++ z) (map (pair kk) ws) (os, after z h).
```

`HFDuplex.wrote_all` 是这条定理在 `os = []` 时的样子。同一个对 `Wrote` 的归纳原样搬过来就够了：`A_final` 的递归落在 `Answers ro e (S kk) os x1 [] (os, CNext x1)`，而 `A_here` 对任意等待队列都成立，所以尾巴 `os` 全程不动。运行一侧随之推广：

```coq
Theorem span_records_wait c k q os ws w h z : KRun c cfresh k -> reads k -> c_wait k = q :: os -> c_in k = w ++ z ->
  Wrote (req_method q) (offers_upgrade q) ws w false h ->
  exists k', KRun c k k' /\ … /\ c_wait k' = os /\ c_got k' = c_got k ++ map (pair (c_owner k)) ws /\ …
```

**要说准**：HS-F104 指出的另外两条限制仍在——前提仍要求客户端**站在该组首字节**（`c_in k = w ++ z`），并且该请求名下还没有记录；本轮**没有**证明每个 `HSAnswer.RespSpan` 之前都存在这样的起始状态。去掉的只有「只能有一个等待中的请求」这一条。

## 3. HS227：三种收尾

```coq
Theorem span_end_cases … : … exists k', KRun c k k' /\ c_wait k' = os /\ c_got k' = c_got k ++ map (pair (c_owner k)) ws /\
    match h with
    | CKeep => c_in k' = z
    | CClose => c_mode k' = MClosed
    | CTunnel => c_in k' = z /\ c_mode k' = MSwitched
    end.
```

`CClose` 一支只给模式，不给剩余字节：读完之后客户端处在 `MClosed`，而 `HFAssoc` 的终态 `CStop` 本来就不携带剩余字节（HS-F103 已记）。

## 4. HS229、HS230：组前端的步骤

```coq
Theorem group_step_first c k q os ws w h z k2 r : reads k -> c_wait k = q :: os -> c_in k = w ++ z ->
  Wrote (req_method q) (offers_upgrade q) ws w false h ->
  KStep c k k2 -> c_got k2 = c_got k ++ [(c_owner k, r)] ->
  exists r0 ws0, ws = r0 :: ws0 /\ rsp_sim r0 r.
```

证明是把 `KStep` 的十个构造子逐一看过：只有 `K_interim` 与 `K_final` 会给记录表添一项，其余（含 `K_skip` 的两个分支）都让 `c_got` 原样不动；这两个构造子里都带着 `ClientSays … (c_in k) (CRead r x' k0)`，经 `HFDuplex.front_read` 即得与该组第一条响应的 `rsp_sim`（`group_first`）。

跳过也做不到：

```coq
Theorem group_no_skip ro e q ws w h z : Wrote (req_method q) (offers_upgrade q) ws w false h ->
  ~ ClientSays ro e (req_method q) (w ++ z) CRefuse.
```

`CS_refuse` 要求 `RAllowed ro false m x RReject`，也就是「无论再来多少字节都解析不出一条响应」；而已写出的响应组前端本来就解析得出一条（`RspOctets` 经 `rsp_octets_mono` 落到 `rfloor ro`，`rprofile_le_strict_floor`）。于是 `HFClientConn.K_skip` 在组内不可达。

## 5. HS231：两条通用引理

```coq
Lemma answers_keeps ro e e' kk os x l n y : e <> EFin -> Answers ro e kk os x l n ->
  Answers ro e' kk os (x ++ y) l (fst n, lift_next y (snd n)).
Lemma answers_compose ro e kk os x l os1 x1 l1 n : Answers ro e kk os x l (os1, CNext x1) ->
  Answers ro e (kk + (length os - length os1)) os1 x1 l1 n -> Answers ro e kk os x (l ++ l1) n.
```

第一条经 `HFClientRead.client_keeps`：后续字节到达，或输入结束被获知（`c_end` 从 `EOpen` 变成别的），都不会推翻已经读出来的东西——前提 `e <> EFin` 不是限制，因为 `EFin` 之后本来就不会再有字节到达（`K_arrive` 要求 `EOpen`）。第二条让两条派生首尾相接，序号用 `kk + (length os - length os1)` 对齐，这个差正好是第一条派生里 `A_final` 的次数。

这两条是 HS232 的零件：交错的到达用第一条抬起，逐步累积的记录用第二条拼接。

## 6. HS232：还差什么

**没有完成**。缺的是一条运行层面的归纳，其不变量是「客户端正站在该组**尚未读完的后缀**上，而已记下的部分与该组前缀 `rsp_sim`」。现在的状态是：

| 零件 | 状态 |
| --- | --- |
| 组前端读不成别的响应 | **已证**（`group_first`、`group_step_first`） |
| 组前端不能拒绝、跳过（排除 `K_skip`） | **已证**（`group_no_skip`） |
| 到达与「输入结束」不推翻已有解析 | **已证**（`answers_keeps`） |
| 派生首尾相接 | **已证**（`answers_compose`） |
| 中间状态里的 `K_extra`（要求 `c_wait = []`）与 `K_start`（往 `c_sent`、`c_wait` 各加一条） | **不作为最终定理的外部前提**：`K_extra` 在仍等着当前请求的状态上自然排除，`K_start` 让两个长度同时加一因而 `c_owner` 不变、队首也不变，应当证明不变量在这两步下保持（HS-F109） |
| 「站在剩余后缀上」的不变量本身 | **未做**：要对 `Wrote` 的结构与运行同时归纳 |

因此 HS-O48b-1（任意运行上 `Forall2 rsp_sim ws (got_of i (c_got k))`）在本 PR 的范围内仍然 **OPEN**，HS-O50 也仍然 OPEN，但缺口已经从「不知道怎么下手」缩小为上表最后两行。按 HS-F109 的要求，禁止正常流水线行为（发新请求）来换取安全结论这条路不走；上表两行的「不作为外部前提」已经在后续 PR 里兑现（HS232 的最终定理没有任何按中间状态量化的前提）。本轮**没有**改 `HFMulti` 的不变量（评审允许，但本轮不需要，也不想在 HF 的 O44 修改进行中去动同一批文件）。

## 7. 本轮没有做的事

- 没有完成 HS232，也没有宣称 HS-O48b-1 的任何部分成立。
- 没有证明每个 `RespSpan` 之前都存在「站在组首字节」的状态（HS-F104 的第二条限制仍在）。
- 没有碰 HF 的 HS-O44 分支：B 组（HS233–HS240）等 #681 完成 HF-F88–F90 后另行提交。
- 没有碰代理改写、多连接与 HTTP/2。

## 8. OPEN

- **HS-O40**（续）：组内单条响应的区间。
- **HS-O41a–c**、**HS-O42**、**HS-O43**：同前。
- **HS-O44a–c**（在 HF，#681 进行中）。
- **HS-O45**、**HS-O46**、**HS-O47**：同前。
- **HS-O48a**：已证（五项，见 HS-IV-K 报告第 7 节）。
- **HS-O48b-1**（语义一致，优先）、**HS-O48b-2**（字面相等，次要）：仍 OPEN，缺口见第 6 节。
- **HS-O49**：与 SD-II 候选性质 `R1p_resp` 的对接。
- **HS-O50**：运行 → `Answers` 方向的引理。本轮排除了两种失败方式并备齐两条通用引理，剩下的是「站在剩余后缀上」的运行归纳。

## 9. 复现

```
dune build theories/HSPipe.vo
bash scripts/check-hs.sh
python3 scripts/check-readme-theorems.py
python3 scripts/entry-docs.py check-pr --base origin/main
```

## 10. RFC 条文

本轮没有引用规范条文：结论都是对 HF 既有定义与定理（`wrote_all`、`front_read`、`client_keeps`、`answers_run`、`RAllowed`）的组合。**本会话没有独立抓取 RFC 原文**（网络白名单不含 RFC 条文站点）。
