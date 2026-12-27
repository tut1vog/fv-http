<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBridge HSChain HSClose HSConn HSCons HSDomain HSExec HSFixed HSFree HSGot HSHead HSIdle HSJoint HSKeep HSLife HSLimit HSMain HSMinv HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTimeout HSTrack HSTrip = 1164 -->

# HTTP 标准安全性 HS-IV-Q（第六批，按 F165–F169 修订）：两个冻结域上还剩哪些情形

机证在 `theories/HSTimeout.v`（17 条，HS364、HS366 与 F167–F169 的形式化记录）。没有新增执行域。

本文的第一版把结论的适用域写宽了，并且把「现有证明最后一次用到某个前提的位置」
当成了「安全性质最后一个缺失的条件」。本版按评审逐条收回，并把每条限制写成机证。

## 1. 这一批证了什么（准确版）

- `HSTimeout.jpathg_keep`：把路径条件作为参数，从 `HSClose.JPathG` 读出服务器那一侧的
  `HFLimits.KeepPath`（`HSLimit.jpath_refusal` 是它在 `RefusalStep` 上的特例）。
- `HSTimeout.dom_keep_408_terminal`：`HSFixed.DomKeep` 上日志里的 408 是**日志的**最后一条，
  连接处于 `Halted` 且 `s_due = true`（经 `HFLimits.late_halts`）。
- `HSTimeout.keep400_noidlehead_strict_or_timeout`：在
  **`HSAlign.DomKeep400` ∧ `NoIdleHead`** 之下，要么 `HFMulti.Framings` 与
  `StrictAttrib`（以及 `live` 时的 `SimAttrib`／`SimExact`）成立，要么 `Terminal408`。
- `HSTimeout.should400_noidlehead_strict_or_timeout`：同一句话在 `HSFixed.DomShould` 上的形式，
  **仍然带着** `Seen400Step` 路径与 `NoIdleHead` 两个前提。
- `HSTimeout.keep400_cases`（HS366）：客户端是否在连接空转的那个序号上发过 HEAD 是可判定的
  （`idle_head_b`、`idle_head_b_true`、`idle_head_b_false`），
  于是上面的 `NoIdleHead` 可以从前提里去掉，得到**三分覆盖**：
  归属成立、`Terminal408`、或者 `IdleHead`。
  这是**情形覆盖**，三支**没有**证明互斥（HS-F171）：`Terminal408` 与 `StrictAttrib` 可以同时成立，
  所以不要把它说成「归属已完成二值判定」。

## 2. 适用域：没有证明的是什么（HS-F165）

定理名现在带着前提。**没有**证明的是

> `DomKeep ⟹ StrictAttrib ∨ Terminal408`。

证明的是

> `DomKeep400 ∧ NoIdleHead ⟹ (Framings ∧ StrictAttrib) ∨ Terminal408`。

冻结域上**尚未解决的情形共三类**（HS-F170；若把已证归属成立的普通情形也算上，则总共四类）：

1. **请求级的 408 拒绝**——不是连接自己的空转，而是对某条请求的 408。
2. **`Idled` 与 HEAD 序号重合**（`HSTimeout.IdleHead`）。
3. **读侧结束后的 400 拒绝**——`HSAlign.Seen400Step` 的作用是**排除**这一类，
   而 `HSFixed.DomKeep` 并不给出这个条件，所以在 `DomKeep` 上这一类仍然存在，
   `keep400_cases` 也不覆盖它。

## 3. 「日志不再增长」不等于「不再写出响应」（HS-F166）

`HSTimeout.dom_keep_408_log_closed`（原名 `dom_keep_408_no_more`）的结论只有
`s_log s' = s_log s /\ s_mode s' = Halted`。

| 命题 | 状态 |
| --- | --- |
| 408 是最后一条请求日志 | 已证（`dom_keep_408_terminal`） |
| 此后不再追加请求日志 | 已证（`dom_keep_408_log_closed`） |
| 此后不再产生任何响应 | **未证** |
| 此后不再写出任何字节 | **未证** |
| 客户端不会再归档其他响应 | **未证** |

原因是 `W_answer` 与 `W_write` 对停下来的服务器仍然可用：
它可以回答已经登记在 `s_pre` 里的记录，也可以把 `s_left` 欠下的字节写出去。
所以第一版那句「此后没有可被挤占的响应」是错的，已删除。

## 4. 局部化只能取转换前的序号，而且不够（HS-F167）

`HFMulti.server_step_q` 用到 `Framings` 的两处都经 `HFMulti.group_client`，
用的是**答复那一步转换前**的序号；答复之后 `s_done` 已经增长，
所以不能把 `Framings k s'` 机械换成 `HSMinv.ServerNeeds k s'`。正确的形状是

```coq
Definition ServerNeedsPre (k : cconn) (s s' : sconn) : Prop := FramingsAt (s_done s) k s'.
```

`HSTimeout.server_needs_pre_of_framings` 给出全局条件推出它。
HS 不改 HF 的文件，所以弱化本身在这里写成**假设**：`HSTimeout.ServerStepLocal`。
`HSTimeout.LocRun`、`locrun_minvc`、`locrun_strict` 是在这个假设之下的条件结论——
客户端那一步只要 `HSMinv.IdleFramings`，服务器那一步只要 `ServerNeedsPre`。

**这不足以闭合目标**：局部化之后仍然要求**答复那个序号**上方法分帧一致，
而争议恰恰是最后一个序号可以不一致。即便 HF 完成 HS-O52，HS 仍要做末尾记录的归纳。

## 5. 不变量自己可能仍然过强（HS-F168）

`HSIdle.AheadC` 的第二支里带着 `Wrote (req_method q) (offers_upgrade q) rest w dd kk`：
剩余响应组必须能按客户端请求的方法解释为合法写出。
`HSTimeout.aheadi_wrote`、`aheadc_wrote` 把这一点写成机证。

所以**把 `Framings` 从定理签名里去掉，并不等于不变量内部不再要求方法分帧一致**。
下一轮要重新判断的是：严格归属究竟需要完整的 `MInvC`，
还是只需要正常前缀满足它、末尾特殊响应满足更弱的头部与终止条件。本文不作判断。

## 6. 客户端那一侧还欠两项（HS-F169）

`HSMinv.MixRun` 与 `HSTimeout.LocRun` 都仍然要求客户端处于 `Should`，
而冻结的 `DomKeep`、`DomShould` 只要求客户端不漂移。
而且被弱化的那个客户端条件 `IdleFramings`，恰恰正是 `Idled` 落在 HEAD 序号上时失败的那一条：
`HSTimeout.idle_head_breaks_framings`。

这两项**不计入**已经解决的服务器侧义务。

## 7. 判定表

| 问题 | 状态 |
| --- | --- |
| `DomKeep400 ∧ NoIdleHead` 上的归属 | **已证**为析取（`keep400_noidlehead_strict_or_timeout`；两支不互斥） |
| `DomKeep400` 上的情形分类 | **已证三分覆盖**（`keep400_cases`，三支未证互斥，HS-F171） |
| `DomKeep`／`DomShould` 上的严格归属 | 仍 **OPEN**，四类情形未覆盖（第 2 节） |
| 408 是日志最后一条 | **已证** |
| 408 之后不再写出响应或字节 | **未证**（第 3 节） |
| 完整 `MInvC` 在末尾方法不一致时是否可保持 | **未判定**（第 5 节，HS369–371） |
| 客户端归纳能否只要求不漂移 | **未判定**（第 6 节，HS375–377） |
| HF 侧局部分帧引理（HS-O52） | 未完成；HS 侧以 `ServerStepLocal` 作为独立接口 |

## 8. 这些结论说了什么、没说什么

- `keep400_noidlehead_strict_or_timeout` 与 `keep400_cases` 的非归属分支**不是**「归属失败」，
  只是本批没有判定，不要读成模型里存在反例。
- 408 的终局性来自域自带的 `HFLimits.CloseOn408`，按 HS-F143 它是一条策略，
  不是现行 RFC 的 SHOULD 合规要求。
- 剩余工作**不是一项义务**。HF 的 HS-O52 是其中一项，HS 这边至少还有第 5、6 节两项。

## 9. 检查

- `scripts/check-hs.sh`：42 个文件通过，本文的 `hs-count` 为 1164，冻结陈述未变。
- `scripts/check-readme-theorems.py`、`scripts/entry-docs.py check-pr`：通过。
