# HS442–HS450：归属只可能在归档的那一步丢失

<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1394 -->

机证在 `theories/HSKeepStrict.v`（15 条，无公理、无 `Admitted`）。
本批把「沿运行保持」这件事做完了，而且结论是无条件的：
**不需要执行域、不需要 `HFMulti.GotInv`、不需要任何分帧条件。**

## 1. HS442：响应组只会逐点增长

```coq
Theorem sstep_groups_grow d s s' : SStep d s s' ->
  forall i ws, nth_error (vgroups s) i = Some ws ->
    exists ext, nth_error (vgroups s') i = Some (ws ++ ext).
```

`W_answer` 与 `W_switch` 把前沿那一组补成 `map fst (s_pre s) ++ ws` 再追加，
`W_early` 把它补成 `map fst (s_pre s) ++ [r]`，其余八个构造子根本不动 `s_said` 和 `s_pre`。
于是 `HSAnswer.RespDecided` 沿服务器步单调（`sstep_respdecided`）。

## 2. HS443：每一个服务器步都保持严格归属

```coq
Theorem sstep_strict d k s s' : SStep d s s' -> StrictAttrib k s -> StrictAttrib k s'.
Theorem srun_strict d k s s' : SRun d s s' -> StrictAttrib k s -> StrictAttrib k s'.
```

理由很直接：`HSParse.StrictAttrib` 只谈 `c_got`、`c_sent` 和 `RespDecided`，
服务器步不动前两个，第三个单调。

不归档的客户端步同样保持它（`kstep_strict_nofile`）：客户端的请求表只增不减，
而条款只谈它已经有的序号。

## 3. HS448：整条运行恰好归结到归档的那一步

```coq
Definition FileOk (c : ccfg) (d : scfg) : Prop :=
  forall k1 s1 k2 r, JRun c d jfresh (k1, s1) -> JStep c d (k1, s1) (k2, s1) ->
    c_got k2 = c_got k1 ++ [(c_owner k1, r)] ->
    exists q r0, nth_error (c_sent k2) (c_owner k1) = Some q /\
      RespDecided s1 (c_owner k1) r0 /\ SentAs r0 r.

Corollary fileok_iff_strict c d :
  FileOk c d <-> (forall k s, JRun c d jfresh (k, s) -> StrictAttrib k s).
```

两个方向都证了，所以这是**等价**，不是单向充分条件：
`strict_run` 是由 `FileOk` 沿 `JRun` 归纳得出归属，
`strict_all_fileok` 是反过来——归档步之后的状态本身就是一条运行，
刚归档的那条记录就在里面。

配合 `HSClient.kstep_got_owner`（客户端步要么归档一条，要么一条都不归档），
`strict_lost_only_when_filing` 把这件事写成它最直白的形态：
**归属只可能在归档的那一步丢失。**

## 4. 对空闲 HEAD 这一支

空闲记录是服务器步做出来的，所以它不可能是归属丢失的地方：
之前成立的，之后照样成立（`idle_head_keeps`）。
这就是这一支在服务器侧的全部代价，剩下的全在归档步上——正是 HS444 到 HS447 的位置。

## 5. HS449–HS450 的判定

`HSFixed.DomShould` 与 `HSFixed.DomKeep` 的 `IdleHead` 分支仍为 **OPEN**。

本批改变的是缺口的**形状**，不是它的状态：按 `fileok_iff_strict`，
问题现在精确地是「这两个域是否强制 `FileOk`」——一个关于**单步**的条件，
不再是「能否把某个不变量沿运行带下去」。
两个方向都没有定论：本文既没有造出在域内归档未决定记录的运行，也没有排除它。

与之前的说法相比有一处实质改进：以前写的缺口是 `HFMulti.GotInv`，
而 `HSIdle.gotinv_strict` 表明那个不变量强到足以直接推出整个目标；
`FileOk` 则恰好就是目标本身的逐步形态，没有多要任何东西。

## 6. 定理表

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `sstep_groups_grow` | **HS442**：响应组沿服务器步逐点增长 | 无 |
| `sstep_respdecided` | `RespDecided` 沿服务器步单调 | 无 |
| `sstep_strict`、`srun_strict` | **HS443**：服务器步与服务器运行保持归属 | 无 |
| `kstep_strict_nofile` | 不归档的客户端步保持归属 | 无 |
| `strict_lost_only_when_filing` | **HS448**：归属只可能在归档步丢失 | 客户端队列前缀 |
| `strict_run` | `FileOk` ⇒ 沿整条运行的归属 | 无 |
| `strict_all_fileok`、`fileok_iff_strict` | 二者**等价** | 无 |
| `idle_head_keeps` | 空闲记录那几步不改变归属 | 无 |

## 7. 本轮四问

**一、本轮从 HF 协议执行本身新增证明了什么？**
服务器步对响应组的逐点单调性，以及由它得到的三条保持性；
再加上一条等价：配置上所有可达状态的严格归属，等于逐步的 `FileOk`。
全部无条件。

**二、本轮成果消除了 HCC 的哪一项具体证明义务？如果没有，为什么仍值得继续？**
没有直接消除，但它给 HS-V-C 的 `RHccI.LRespI` 判定提供了做法：
`LRespI` 的「已读取实例构成实际响应的前缀」「后续请求的响应读取时前面的实例完整」
都是沿运行的保持性命题，而本批说明这类命题在 HF 上应当按「只在归档步检查」来组织。
`sstep_groups_grow` 本身也是 HS-V-A 提取服务器响应实例时的单调性依据。

**三、本轮是否改变了任何安全命题的 YES / NO / OPEN 判定？**
「服务器步保持严格归属」「归属只可能在归档步丢失」「`FileOk` 与整配置归属等价」
三条由未判转为 **YES**。
`DomShould`、`DomKeep` 的 `IdleHead` 分支仍为 **OPEN**，但缺口改写成了单步条件 `FileOk`。

**四、距离协议自身的 HCC 安全判定还剩哪些直接障碍？**
第一，两个冻结域是否强制 `FileOk`——即归档步上客户端读出的那条记录是否必是已决定的响应。
它要的正是客户端读取起点与服务器写出起点的对应（HS-F186、HS-F191 的第二与第四层），
这是唯一仍然缺失的那一层。
第二，HF 运行到 HCC 观察的投影尚未开始，响应实例的区间与顺序证据还没有来源。

## 8. 检查

- `theories/HSKeepStrict.vo` 编译通过。
- `scripts/check-hs.sh`：`ok: 1394`，63 个文件，冻结陈述未变。
- `check-readme-theorems.py`、`entry-docs.py check-pr`：通过。
