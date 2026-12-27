# HS-IV-V 方向验收：到 HS450 为止 HS 手上有什么

<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1394 -->

按 HS450 的退出标准交付四项：已证明的最强结论、每项尚缺的具体数学命题、
已有的合规见证与反例、以及尚未解决的义务对 HCC 是否有直接价值。
本文不含新的机证，只是对已合入与在审成果的汇总与判定登记。

## 1. 已证明的最强结论

### 1.1 边界安全（SD 1.0）

`HSMain.hs_h1_no : HSNo H1Compliant hx_n h1obs`——在形式化的 HTTP/1.1 单连接合规执行上，
**没有** `SDCore.ChainSmuggling`。配套的 `HSMain.hs_h1_not_yes`、`HSMain.hs_h1_nonvacuous`
排除了空洞性。这是本线最强、也是唯一一条关于「协议本身」的整体安全结论。

### 1.2 响应归属（`HSParse.StrictAttrib`）

最强的一条是 HS442–HS450 的等价：

```coq
HSKeepStrict.fileok_iff_strict :
  FileOk c d <-> (forall k s, JRun c d jfresh (k, s) -> StrictAttrib k s)
```

它把「沿整条运行的严格归属」化成归档那一步上的单步条件，两个方向都证了。
支撑它的是无条件的保持性：`HSKeepStrict.sstep_groups_grow`（响应组沿服务器步逐点增长）、
`sstep_strict`、`srun_strict`、`kstep_strict_nofile`。

此外已证的充分条件有两条：
`HSIdle.gotinv_strict`（`JRun ∧ HFMulti.GotInv ⇒ StrictAttrib`）
与 `HSFramed.locrund_strict_now`（`HSDrift.LocRunD` 上无条件成立，#751 已消除接口假设）。

### 1.3 空闲超时这一支

- `HSIdleFrozen.idle_head_not_idle_framings`：任何 `JRun` 上，空闲 HEAD 序号都让
  `HSMinv.IdleFramings` 失败——于是 `LocRunD` 从该状态起接不了客户端步。
- `HSIdlePre.idled_no_pre`：可达状态上 `s_done` 处是 `Idled m` ⇒ `s_pre = []`（纯服务器命题）。
- `HSIdleAnswer.replied_idle_group`：已答复的空闲序号上那一组是单条 408，
  且服务器写出的字节以它的头部开头（只要 `SRun`）。
- `HSKeepStrict.idle_head_keeps`：做出空闲记录的那几步不改变归属。

## 2. 尚缺的具体数学命题

按「写成命题」的要求逐条列出。

**(G1) 冻结域是否强制单步条件**

```coq
HSFixed.DomShould ... -> FileOk c d          (* OPEN *)
HSFixed.DomKeep   ... -> FileOk c d          (* OPEN *)
```

按 `fileok_iff_strict`，这两条分别等价于 `DomShould`、`DomKeep` 上的 `StrictAttrib`。
**这是本线剩下的唯一主命题。**

**(G2) 归档步上的来源对应（G1 的实质内容，HS-F191 第四层）**

```
JRun c d jfresh (k1, s1) -> JStep c d (k1, s1) (k2, s1) ->
c_got k2 = c_got k1 ++ [(c_owner k1, r)] ->
  r 是从服务器在该序号写出的那一组字节上读出来的
```

已证的只有前两层：字节前缀可比（`HSAlign.AlignedAt`）与位于客户端消费偏移
（`HSClient.SameStart`，且只证了单向）。第四层——写出事件与读取事件的来源对应——没有证。

**(G3) 没有 obs-fold 时字段值是否完全相等**

SD-II 裁决要求登记：正式 HF 执行上若无 obs-fold，能否从共同原始字节推出完整请求字段值相等，
从而排除 `SpRun.sq` 对连续空格的无依据压缩（对照 `SNField.quote_missed`）。
登记为局限，不阻塞。

**(G4) HF 到 HCC 的观察投影**

尚未开始，因此 `RHccI.LRespI` 所要的实例区间、顺序与前缀证据目前**没有来源**。

## 3. 已有的合规见证与反例

| 运行／见证 | 它证明了什么 | 它**不**证明什么 |
| --- | --- | --- |
| `HSClose.idle_head_witness` | Should 合规、`StrictAttrib` 成立，而 `HSRefuse.HeadKnown`、`HFMulti.Framings`、`HSIdle.BodyAgrees` 全部失败 | 不是走私反例：辅助不变量失败 ≠ 违反 |
| `HSIdleAnswer.head_group_single_not_necessary` | 无条件要求 `HSIdleHead.HeadGroupSingle` 为 NO（该状态没有任何响应组而归属成立） | 不说明已答复时的情形 |
| `HSIdleAnswer.group_single_without_filing` | `HeadGroupSingle` 成立而客户端未归档的可达见证 | 不给出反方向的蕴涵 |
| `HSAttrib.idle_no_smuggling`（`HFMultiEx.idle_crosses`） | `Steady ∧ Framings ∧ StrictAttrib ∧ ExceptionAttrib ∧ ¬RequestAttrib ∧ ¬ChainSmuggling` | 用户已裁决：当前 HCC 判 `¬HCCI` 属**候选误判**（SD-II 的 R-III-7），不是协议缺陷 |
| HS274 | 客户端漂移下字节被误读，属实际违反 | 与 `idle_crosses` 不可混为一谈 |
| `HSLocal.owner_bound_failure_is_not_keep_failure` | 序号界失败不等于 `GroupsKeep` 失败 | 不构成服务器步的归属保持失败 |

## 4. 尚未解决的义务对 HCC 是否有直接价值

| 缺口 | 对应的 HCC 义务 | 判断 |
| --- | --- | --- |
| **(G2)** 归档步的来源对应 | `RHccI.LRespI` 的实例区间与前缀要求 | **直接相关**：HCC 要求响应实例的区间一致，而 G2 正是「读出的那条记录来自服务器写出的那一组」。解决 G2 很可能同时给出 `LRespI` 的核心证据 |
| **(G1)** 冻结域 ⇒ `FileOk` | 若把 HCC 的安全域取为同样的冻结域，则是同一个问题的响应侧 | **直接相关**，但要注意 `DomShould` 含 `CloseOn408`，属额外安全策略，不能据此宣称协议自身的保证 |
| **(G4)** 投影 | `ObsWF`、`Known`、写方与观察完整性 | **必须先做**：没有它，HS-V-C 的任何蕴涵都只是在任意构造的观察之间比较 |
| **(G3)** 空格来源 | `ILSem` 的解释粒度 | **间接**：不影响 HS-V 的限定域判定，但影响能否把 `req_sim` 用作通用等价关系 |
| `HSMinv.IdleFramings` 这一类辅助不变量 | 无 | **无直接价值**：`HSIdleFrozen` 已证明这条路线在 `IdleHead` 上走不通，不应再投入 |

## 5. 当前判定表

| 命题 | 状态 |
| --- | --- |
| HTTP/1.1 单连接请求方向 SD 1.0 安全（`hs_h1_no`） | **YES** |
| 服务器步保持 `StrictAttrib` | **YES** |
| 整配置归属 ⟺ 单步 `FileOk` | **YES** |
| `GotInv ⇒ StrictAttrib`、`LocRunD ⇒ StrictAttrib` | **YES** |
| `IdleHead ⇒ ¬IdleFramings`（`JRun` 上） | **YES** |
| `Idled` 与同序号提前响应组互斥 | **YES** |
| 已答复的空闲序号上那一组是单条 408 | **YES** |
| 无条件要求 `HeadGroupSingle` | **NO** |
| `DomShould`、`DomKeep` 的 `IdleHead` 严格归属 | **OPEN**（＝G1） |
| 完整形式化 HTTP 标准无 SD 1.0 请求走私 | **OPEN** |
| 协议自身的 HCC 安全 | **OPEN**（投影尚未开始） |

## 6. 本轮四问

**一、本轮从 HF 协议执行本身新增证明了什么？**
本文不含新机证；HS-IV-V 这一轮的新增见 `hs-iv-v-pre-v1.md`（纯服务器不变量）
与 `hs-iv-v-keep-v1.md`（保持性与等价）。

**二、本轮成果消除了 HCC 的哪一项具体证明义务？如果没有，为什么仍值得继续？**
没有。本文的作用是把 HS-IV 的剩余义务收敛成第 2 节的四条命题，
使 HS-V 可以按 HCC 的义务表逐项接入，而不是继续扩充辅助不变量。

**三、本轮是否改变了任何安全命题的 YES / NO / OPEN 判定？**
没有。第 5 节是对已有判定的汇总登记。

**四、距离协议自身的 HCC 安全判定还剩哪些直接障碍？**
G4（投影）必须先做；G2 是响应侧的核心；G1 是 G2 在冻结域上的形态；G3 是解释粒度的局限。
