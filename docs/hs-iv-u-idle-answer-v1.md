<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleHead HSInduct HSJoint HSJudge HSKeep HSKeepBut HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1358 -->

# HTTP 标准安全性 HS421–HS430：空闲序号两侧都判了

机证在 `theories/HSIdleAnswer.v`（14 条），外加 `theories/HSIdleHead.v` 的注释更正。
没有新增执行域，没有新增运行关系。

#752 的三条意见全部成立，本文照单整改，并把评审预判的两个判定正式机证。

## 1. 三处更正

**HS-F196**：`HSRHead.HeadOctets u r` 的定义是
「存在 `x'`，使 `u` 由 `r` 的头部后接 `x'` 组成」，
所以它**不**说响应没有正文，也**不**说写出的只有头部。
仓库里本来就有 `HSRHead.wrote_single_head`：任何单条响应的写出都满足它。
「带正文的拒绝不满足 `HeadGroupSingle`」这句话撤回
（源码注释、`hs-iv-t-idlehead-v1.md`、入口文档都已改）。

**HS-F195**：`HSIdleHead.idle_head_obligation_named` 证的是

```
HeadReadAt i k s  ⇒  HeadGroupSingle i s ∧ GotAt i k s
```

反方向没有证。所以「这一支归结为 `HeadGroupSingle` 一条义务」撤回。
`HeadReadAt` 还要求客户端在那里恰好归档一条、用同一段头部字节解析、状态码非 101，
而 `idle_head_run_strict` 另外还要 `HSInduct.ButRun`。

**HS-F194**（在 `hs-o52-settled-v1.md` 里改）：`HSDrift.LocRunD` 的客户端构造子
除「不漂移」外还要求 `HSMinv.IdleFramings k' s`，
`strict_without_interface` 的条件清单补上了这一条。
这不是细节——本文处理的正是 `IdleFramings` 失效的那种情形。

## 2. HS423：无条件的 `HeadGroupSingle` 是 NO

```coq
Theorem head_group_single_not_necessary : exists c d k m,
  JRun c d jfresh (k, ref_s2 m) /\ IdleHead k (ref_s2 m) /\ StrictAttrib k (ref_s2 m) /\
  (forall i, ~ HeadGroupSingle i (ref_s2 m)).
```

见证就是 `HSClose.idle_head_path` 走到的终态 `HSRefuse.ref_s2 m`：
日志是 `[Idled m]`、`s_done = 0`、`s_said = []`、`s_pre = []`，
于是 `HFServerConn.vgroups` 是空表，**任何序号上都没有响应组**。
那条运行可达，而且严格归属成立（客户端什么都没归档）。
所以 `HeadGroupSingle` 不是这一支安全性的必要条件。

`group_says_nothing_of_the_client` 把同一个见证用在另一个方向，但**它只说明了一半**
（HS-F199）：那个状态根本没有响应组，所以它不构成「`HeadGroupSingle` 成立、
而客户端仍未归档」的见证。补上的见证是 `group_single_without_filing`，
由 `idle_head_answered` 在同一条运行上再走一步服务器的 `W_answer`
（就是 `HSRefuse.ref_run` 的那一步）到 `HSRefuse.ref_s3 m`：

```coq
Theorem group_single_without_filing : exists c d k s,
  JRun c d jfresh (k, s) /\ IdleHead k s /\ HeadGroupSingle 0 s /\
  got_of 0 (c_got k) = [] /\ StrictAttrib k s.
```

序号 0 上有了那一组单条 408 和它的头部字节，客户端的记录表仍然是空的。

## 3. HS424–HS425：服务器已答复时，那一组的形状由 HF 定死

`HFServerConn.Replied (Idled m) ws w k` 的定义就是
「存在 `r`、`d`，使 `ws = [r]`、`rsp_status r = 408`、`Wrote m false [r] w d k`」。
配上 `HFServerConn.server_reply`（可达状态上第 `i` 组确实是第 `i` 条日志条目的答复）
与 `HSRHead.wrote_single_head`：

```coq
Theorem replied_idle_group d s i m : SRun d sfresh s ->
  nth_error (s_log s) i = Some (Idled m) -> i < length (s_said s) ->
  exists r w, nth_error (vgroups s) i = Some [r] /\ rsp_status r = 408 /\ HeadOctets w r.
```

于是 `head_group_single_replied`：服务器已经答复的空闲序号上，
`HSIdleHead.HeadGroupSingle` **成立**（YES）。
注意这里一点新假设都没有加：三件事全是 HF 自己的记账要求。

## 4. HS426–HS428：客户端那边也判了

```coq
Theorem idle_record_408 d k s i m r2 : SRun d sfresh s ->
  nth_error (s_log s) i = Some (Idled m) -> i < length (s_said s) ->
  GotInv k s -> got_of i (c_got k) = [r2] -> rsp_status r2 = 408.
```

**在 `HFMulti.GotInv` 之下**，客户端在那个序号上归档的那份记录**也必定是 408**。
理由不是服务器怎么分帧的，而是 `HFDuplex.SentAs` 把状态码原样带过来——
而这个对应关系正是不变量提供的（HS-F198）。所以这三条是条件性分析，
不是独立建立归属来源；把 `GotInv` 换成冻结域，同样的命题是 OPEN。
`HSIdle.gotinv_strict` 说明这不是小缺口：有了 `GotInv`，整个严格归属目标已经达成。

`idle_record_single`：越过那个序号时（`i < c_owner k`），
归档的记录**恰好一条**，而且是 408。

`idle_index_strict`：那个序号上严格归属的条款成立，
作为来源的就是服务器自己那条 408：

```coq
exists r, RespDecided s i r /\ SentAs r r2 /\ rsp_status r = 408.
```

## 5. HS429–HS430：没有响应组的序号上会不会有归档

```coq
Theorem filed_needs_group i k s : GotInv k s -> got_of i (c_got k) <> [] ->
  exists ws, nth_error (vgroups s) i = Some ws.
```

在不变量之下，这是**不可能**的。只有这一句：蕴涵是单向的，
从不变量推出响应组存在，**不能**反过来说「尚未答复的序号上是否可能已有归档」
与「这条运行保不保持不变量」是同一个问题（HS-F199，原来的说法已撤回）。

## 6. HS421 的两条接口整改（HS-F193）

```coq
Theorem butrun_step_local_guarded c d n k k' s s' : ButRun c d n (k, s) ->
  JStep c d (k, s) (k', s') ->
  (SStep d s s' -> s_pre s <> [] -> pre_final (s_pre s) = false ->
     c_owner k <= length (s_said s)) ->
  ((c_got k' <> c_got k \/ c_owner k' <> c_owner k) ->
     c_owner k <> n -> GotAt (c_owner k) k' s') ->
  ButRun c d n (k', s').
```

两个守卫都继承了 #748 的形态：服务器条件只在服务器步上要，
序号处的条款只在真的归档或推进序号时要。

另外按评审的第二点，序号界再收紧一层：

```coq
Theorem groups_keep_owner_said_at d k s s' : SStep d s s' ->
  (nth_error (vgroups s') (length (s_said s)) <> nth_error (vgroups s) (length (s_said s)) ->
     c_owner k <= length (s_said s)) ->
  GroupsKeep k s s'.
```

要界的前提不再是「存在未完成的提前响应组」，而是
**这一步真的改动了前沿那一组**。

## 7. 本批的判定表

| 命题 | 判定 | 前提 |
| --- | --- | --- |
| 无条件要求 `HeadGroupSingle` | **NO**（HS423） | 无 |
| 服务器已答复该序号时 `HeadGroupSingle` | **YES**（HS424–425） | `SRun` |
| 该组是单条、408、头部字节 | **YES** | `SRun` |
| `GotInv` 下客户端在该序号的记录是 408 | **YES**（HS426） | `GotInv` |
| `GotInv` 下越过该序号时记录恰好一条 | **YES**（HS427） | `GotInv` |
| `GotInv` 下该序号上严格归属的条款 | **YES**，来源是服务器那条 408（HS428） | `GotInv` |
| 无响应组的序号上存在归档 | `GotInv` 下**不可能**（HS429–430） | `GotInv` |
| **冻结域上**该序号的客户端记录必为 408 | **OPEN** | — |
| 整条运行的归纳（HS431–433） | 未做 | — |
| `DomShould`、`DomKeep` 的 `IdleHead` 分支（HS434–435） | **OPEN** | — |

按 HS-F198：凡以 `GotInv` 为前提的行都是条件性分析。
`HSIdle.gotinv_strict`（`JRun` ∧ `GotInv` ⇒ `StrictAttrib`）说明，
一旦在冻结域上拿到 `GotInv`，整个目标就已经达成，
所以这些条款不能代替「从冻结域本身推出了什么」。

HS431–HS435 留给下一批。服务器那一侧（无条件为 NO、已答复为 YES）是无条件判定的；
客户端那一侧的几条都带 `GotInv`。另有一个独立缺口：客户端读取的起点
与服务器那一组写出的起点是不是同一处（HS-F186、HS-F191 的第二、第四层）。

## 8. 检查

- 逐文件编译：`theories/HSIdleAnswer.vo`、`theories/HSIdleHead.vo` 通过。
- `scripts/check-hs.sh`：60 个文件通过，1358 条，本文的 `hs-count` 见页首，冻结陈述未变。
- `check-readme-theorems.py`、`entry-docs.py check-pr`：通过。
- 没有公理，没有 `Admitted`。

## 9. 本轮四问（HS436 起的固定格式）

**一、本轮从 HF 协议执行本身新增证明了什么？**
两条无条件的服务器侧事实：可达状态上已答复的空闲序号，其响应组必是单条 408，
且服务器实际写出的那段字节以它的头部开头（`replied_idle_group`，只要 `SRun`，
由 `HFServerConn.Replied`、`server_reply` 与 `HSRHead.wrote_single_head` 给出）；
以及一条可达见证，该序号上响应组已在而客户端记录表为空（`group_single_without_filing`）。
客户端那几条（HS426–428）不属于这一类：它们以 `HFMulti.GotInv` 为前提。

**二、本轮成果消除了 HCC 的哪一项具体证明义务？如果没有，为什么仍值得继续？**
没有直接消除任何一项。最接近的是 `RHccI.LRespI` 的实例内容一侧：
`replied_idle_group` 把响应组与**实际写出的字节**绑在一起，
而 HS-V-A 的原则之一正是不得把 `s_said` 当作已完整写出的响应字节——
这条定理是那条原则在空闲序号上的具体依据。
HCC 对实例区间、顺序与前缀的要求，本轮没有触及。

**三、本轮是否改变了任何安全命题的 YES / NO / OPEN 判定？**
改变了两条：无条件要求 `HeadGroupSingle` 由预判转为机证 **NO**；
服务器已答复该序号时转为机证 **YES**。
新增登记一条 OPEN：冻结域上该序号的客户端记录必为 408（去掉 `GotInv` 之后）。
`DomShould`、`DomKeep` 的 `IdleHead` 分支仍为 **OPEN**。

**四、距离协议自身的 HCC 安全判定还剩哪些直接障碍？**
在冻结域上取得 `HFMulti.GotInv`，或绕开它直接建立 `HSParse.StrictAttrib`；
客户端读取起点与服务器写出起点的对应（HS-F186、HS-F191 的第二与第四层）；
以及 HF 运行到 HCC 观察的投影本身尚未开始，响应实例的区间证据还没有来源。
