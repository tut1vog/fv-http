# HTTP 标准安全性 HS-IV-C3-B（HS141–HS150）：协议义务与执行规则的对应

HS-IV-C3-A 在规范生命周期执行域上证明了目标安全定理，交叉评审接受了第五个二值结论，并把下一个问题提了出来：**执行域定义里的约束，有多少可以从 HTTP 协议规范本身推出？** 这个问题决定了五个（现在六个）域上的 YES 能否提升为原始命题的 YES。本轮就做这件事，方法是把每条义务拆成三步，并且刻意分开登记：

1. 独立陈述义务本身，不引用任何执行域的步骤关系；
2. 证明域是否满足它（规则的**充分性**）；
3. 另外问安全性是否需要它（**必要性**），没有答案就登记为 OPEN。

Rocq 文件是新增的 `theories/HSObl.v`（41 条结果）。HS 十六个文件<!-- hs-count: HSConn HSCons HSDomain HSExec HSHead HSKeep HSLife HSMain HSObl HSObs HSProto HSRecv HSRel HSResp HSSend HSSpec = 494 -->共有 494 条定理、引理与推论，无公理、无未完成证明。SD 1.0（`SDCore`、`SDGeneric`、`SDGenericH1`、`SDTrans`）与 HS-Proto v1.0 冻结清单未改，既有 HS 文件的定理陈述也没有改动（本轮没有修改 `theories/HSHead.v` 及更早的文件）。

## 0. 四问答复

**问一：形式化的 HTTP 协议本身是否保证不会发生请求走私？**
本轮给出第六个二值结论：在**发送方另外满足 RFC 9110 §10.1.1 的 Expect 义务**的规范生命周期域 `HSObl.NormExecE` 上，**是**，已形式化证明（`HSObl.hs_norm_expect_no`、`hs_norm_expect_not_yes`，非空见证 `hs_norm_expect_nonvacuous`）。此外，HS-IV-C2 那个域里的**步骤守卫可以整个换成状态上的义务**，目标定理照旧成立（`HSObl.hs_obl_no`）。对「完整的形式化 HTTP/1.1」：**仍然 OPEN**。

**问二：如果不能，需要补充什么条件？**
本轮的答案比前几轮具体：
- 安全性不需要 HS-IV-C2 的**步骤守卫**（「放弃过字节之后不得再提交」）。只要状态满足「从未放弃过字节」，在**没有守卫**的域里就已经安全（`HSObl.keep_noskip_safe`、`hs_obl_no`）。
- 但是 §9.3 的**光标层读法**（消费光标正好停在最后一次提交的终点）**不够**：HS-IV-C2 的那个见证满足它却仍然不安全（`HSObl.no_gap_not_sufficient`，机器证明）。义务必须写在**覆盖**层面——每次提交都从上一次提交的终点开始（`HSObs.Contiguous`）。
- 覆盖层读法是否充分，仍然 OPEN（HS-O21）。

**问三：是否已经形式化证明？**
是。`scripts/check-hs.sh` 逐条检查了 494 条结果都闭合在全局上下文中（无公理、无 `Admitted`）。

**问四：原始命题是否已经回答？**
没有。六个域上的 NO 都成立，`𝓔_HTTP` 仍小于完整 HTTP/1.1：CONNECT、协议升级、内部处理阶段、活性义务都不在域内；§9.3 的覆盖层必要性未证（HS-O18、HS-O21）。

## 1. HS141：Expect 的发送方义务

RFC 9110 §10.1.1：客户端**不得**在不含内容的请求里生成 100-continue 期待。把它写在协议关系上，不引用任何执行域：

```coq
Definition ExpectSendOk (x : bytes) : Prop :=
  forall r rest close,
    Req lenient_req x r rest close -> ExpectsContinue (req_fields r) -> req_body r <> [].
```

`req_body` 是 RFC 9110 §6.4 意义上的**内容**，不是线上的字节，所以一条只有末块的 chunked 报文在这里同样算「没有内容」。

| 结果 | 内容 |
| --- | --- |
| `HSObl.msg_exp_breaks_expect_obligation` | HS-IV-C3-A 的那条见证是合规发送（`SpecSends`）却**违反**该义务——这正是 HS-F61 的判定，现在是机器证明 |
| `HSObl.msg_exp_c_meets_expect_obligation` | HS-F61 新建的那条见证满足该义务。这里用到解析的唯一性（`Ambiguity.req_unique`，它的 `req_sim` 把内容钉死成相等），所以一次求值就足以覆盖**所有**解析 |
| `HSObl.spec_sends_expect_stronger` | `SpecSendsExpect := SpecSends /\ ExpectSendOk` 严格强于 `SpecSends`：前者蕴涵后者，反向不成立（反例就是上面那条见证） |

这把 HS-O19 里「发送方一侧的规范缺口」从一句话变成了定理：`SpecSends` 是分帧层的义务，对 Expect 一无所知。

## 2. HS142：符合规范的 Expect 生命周期

§10.1.1 还规定了客户端发出期待之后该做什么：等一个临时响应再发内容。本模型里这件事看得见——写方游标 `n_sent` 停在头部末尾，100-continue 发出，游标才继续走。十一步可达执行 `HSObl.nd_reach`：

```
NWrite 66 → NDeliver 66 → NRead 66 → NHead(POST …, 66) → NContinue 0
→ NWrite 5 → NDeliver 5 → NRead 5 → NCommit POST → NFinal 0 → NClose
```

`HSObl.hs_expect_lifecycle_conforming` 把它打包：发送方满足 `SpecSendsExpect`、100-continue 发出时 `n_sent = 66`（内容**还没有写出去**）、`n_ends` 为空、终态是 `NormalEnd`、这条执行不是走私。

**同时如实登记**：这个等待纪律是**允许**的，不是**要求**的。HS-IV-C3-A 的那条执行把 71 个字节一次写完（`HSObl.hs_expect_wait_not_required`），在同一个域里同样可达。模型约束的是接收方，不是客户端的写入时序，所以 §10.1.1 的「等待」在这里不是义务（HS-O19）。

## 3. HS143：响应顺序的累积不变量

HS-F62 定下了逐事件的规则（每个响应事件指向 `n_fin s`）。累积形式是：

```coq
Definition NRespOrd (s : nst) : Prop :=
  Forall (fun i => i <= n_fin s) (n_prov s) /\ Forall (fun i => i <= n_fin s) (n_cont s).
```

`HSObl.n_resp_ord`：凡是发出过的临时响应与 100-continue，它们指向的请求到现在为止要么已经答复完毕，要么正是当前在答复的那条。与 `HSHead.n_final_advance` 合起来，这就是 §9.2 的归属规则与 §9.3.2 的顺序要求在线上这一侧的全部内容。

## 4. HS144：流水线——并行处理与线上顺序

§9.3.2 允许服务器并行处理流水线请求，同时要求响应按接收顺序发出。两半都在见证里：

```
NWrite 52 → NDeliver 52 → NRead 52 → NHead(26) → NCommit → NHead(52) → NCommit
→ NFinal 0 → NFinal 1 → NClose
```

`HSObl.hs_pipeline_order`：到 `np7` 时两条请求都已提交（`n_ends = [26; 52]`）而**一个响应都还没发**（`n_fin = 0`），然后两个最终响应按 0、1 的顺序发出，终态 `NormalEnd`，观察里有两条读方报文，不是走私。「内部并行处理」在本模型里仍然没有表示——模型约束的是线上顺序（HS-O24）。

## 5. HS145：到达、物理读取、逻辑消费、提交

四个位置的序关系在 HS-IV-C3-A 已有（`HSHead.n_ord`）。本轮把头部放进这条链：

| 结果 | 内容 |
| --- | --- |
| `HSObl.head_end_le` | 解析器返回的头部长度不超过输入长度 |
| `HSObl.n_head_read` | 每条已记录头部的结束位置都 ≤ `n_read`：头部的字节**已经被物理读取** |
| `HSObl.n_head_inflight` | 在途的那条头部满足 `n_pos s < h <= n_read s`：它的字节已被读取，但**还没有被逻辑消费**——`n_pos` 要等提交才动 |

这是 HS-III-D 对整条报文画的那条线，现在画在了一条报文**内部**。

## 6. HS146：RFC 9112 §9.3 的独立陈述，以及光标层读法为什么不够

§9.3 要求服务器在发送响应后读完整个请求正文，或者关闭连接。在一个带消费光标的模型里，它禁止的是**留下缺口**：被消费掉却不属于任何已提交请求的字节。先把它写成只关于光标和提交终点的陈述，不涉及任何域：

```coq
Definition NoGapConsume (ends : list nat) (pos : nat) : Prop := pos = prev ends (length ends).
```

| 结果 | 内容 |
| --- | --- |
| `HSObl.norm_no_gap` | 规范生命周期域**总是**满足它（即 `HSHead.n_pos_last`） |
| `HSObl.k_pos_gap`、`HSObl.keep_no_gap_iff` | 在 HS-IV-C2 的**带守卫**域里，光标领先最后一次提交的量恰好是被放弃的字节数，所以那里「满足义务」等价于「没放弃过字节」 |
| **`HSObl.no_gap_not_sufficient`** | **但在没有守卫的域里，光标层读法不足以保证安全**：HS-IV-C2 的那个见证满足 `NoGapConsume`（它放弃第一条请求的字节之后又提交了第二条，于是光标重新落在最后一次提交的终点上），`k_skip` 却不为零，而且它的 H1 观察违反 `HopSI` |

这是本轮最要紧的一条。它说明：**§9.3 在模型里的正确形态不是光标层的，而是覆盖层的**——每次提交都要从上一次提交的终点开始，也就是 `HSObs.Contiguous`。那个见证确实违反覆盖层形态（`HSObs.keep_yes_observation_artifact` 含 `~ Contiguous o_bad`）。覆盖层形态在无守卫域里是否充分，仍然 OPEN（HS-O21）。

## 7. HS147：对应关系，充分性与必要性分开

HS-IV-C2 把义务写进了**步骤**关系（`strict = true` 的提交守卫）。交叉评审的反对意见是：这把建模手段与协议条款等同起来了。本轮给出更准确的说法——**不需要那个守卫**：

| 结果 | 内容 |
| --- | --- |
| `HSObl.kstep_skip_mono` | 放弃计数单调不减 |
| `HSObl.kreach_strict_of_noskip` | 无守卫域里 `k_skip = 0` 的可达状态，同样是带守卫域的可达状态（因为单调性保证整条执行都没有放弃过） |
| `HSObl.keep_state_boundary` | 带守卫域的每个可达状态都满足 SD 1.0 的两条载体条件 |
| **`HSObl.keep_noskip_safe`** | **充分性**：在**没有守卫**的域里，只要状态满足「从未放弃过字节」，它就是安全的 |
| `HSObl.keep_violation_needs_gap` | 逆否形式，也就是评审要的那句话：无守卫域里安全性只可能在义务被违反的地方失效 |
| **`HSObl.hs_obl_no`** | 执行层面：把步骤守卫**换成**每个状态上的义务，目标定理照旧成立（`OblExec := KeepExec false /\ 每个状态 k_skip = 0`）。非空性 `hs_obl_nonvacuous` |

**必要性仍然 OPEN**（HS-O21）：无守卫域里已知的唯一不安全状态是 HS-IV-C2 的见证，而 HS-IV-C2-R 已经证明它的判定是 H1 观察的产物（`HSObs.opi_bad_sound`）。在忠实观察下是否存在违反义务且不安全的状态，本轮没有回答，也没有声称。

## 8. HS148：异常终止与观察覆盖

关闭连接时留着一条已解析但未提交的请求，这是可达的、不是 `NormalEnd`、而且是安全的（`HSObl.hs_abnormal_end`）。但要注意观察对这个状态说了什么：**什么也没说**。`nfoot` 只走已提交的请求，所以那 66 个已经被读取并解析成头部的字节，在观察里不产生任何读方报文（`hr (nobs t_ab 0) = []`）。

这与 HS-O22 登记的是同一个盲区：`ChainSmuggling` 看不见「被丢弃」的请求，只看得见「被错误归属」的请求；前者在 `SDGeneric.Complete` 的层面。本轮把它从放弃字节扩大到异常终止，登记为 HS-O22 的第二种情形。

## 9. HS149：规范域落在满足义务的 C2 域里

HS-IV-C3-A 证明了 HS-IV-B 嵌入规范域且观察相同。与 HS-IV-C2 的提升合成之后：

```coq
Theorem nreach_to_kreach ws R s :
  ProtoRel R -> NReach ws R s ->
  KReach true ws R (k_of_c (nerase s)) /\ k_skip (k_of_c (nerase s)) = 0 /\
  kpi ws (k_of_c (nerase s)) = npi ws s.
```

每个规范域状态都是 HS-IV-C2 域里一个**满足义务**的状态，观察一样。所以第六个结论与第四、第五个结论在观察上是一致的，不是三套互不相干的说法。

## 10. HS150：第六个二值结论与覆盖表

```coq
Definition NormExecE (t : nexec) : Prop :=
  (forall k, k <= ne_n t -> Forall ExpectSendOk (ne_ws t k)) /\ NormExec t.
Theorem hs_norm_expect_no : HSNo NormExecE ne_n nobs.
```

| 执行域 | 观察 | 结论 | 依据 |
| --- | --- | --- | --- |
| `HSProto.ProtoExec` | `cobs` | NO | HS-IV-A |
| `HSRel.RelExec` | `robs` | NO | HS-IV-B |
| `HSResp.LifeExec` | `lobs` | NO | HS-IV-C1 |
| `HSKeep.KeepExec true` | `kobs` | NO | HS-IV-C2 |
| `HSObs.OKeepExec true` | `oobs` | NO | HS-IV-C2-R |
| `HSHead.NormExec` | `nobs` | NO | HS-IV-C3-A |
| **`HSObl.OblExec`**（无守卫 + 状态义务） | `kobs` | **NO** | 本轮，`hs_obl_no` |
| **`HSObl.NormExecE`**（发送方另满足 §10.1.1） | `nobs` | **NO** | 本轮，`hs_norm_expect_no` |
| `HSKeep.KeepExec false` | `kobs` | NO，但观察映射存在已证误判 | HS-IV-C2-R |
| `HSObs.OKeepExec false` | `oobs` | OPEN | HS-O21 |
| 完整形式化 HTTP/1.1 | — | OPEN | 第 12 节 |

第六个二值结论：**在发送方同时满足分帧义务与 RFC 9110 §10.1.1 Expect 义务的规范生命周期域上，形式化的 HTTP 协议已证明不会发生链式走私**；并且 HS-IV-C2 域的步骤守卫可以换成状态义务而结论不变。

## 11. 本轮研究约束的遵守情况

| 约束 | 本轮做法 |
| --- | --- |
| 义务独立于执行域陈述 | `ExpectSendOk` 写在 `Spec.Req` 上，`NoGapConsume` 只关于光标与提交终点；两者的定义里都没有出现步骤关系 |
| 充分性与必要性分别登记 | 第 7 节：充分性是定理，必要性是 OPEN（HS-O21），并写明已知见证为什么不构成必要性证据 |
| 不以预设安全结论的方式定义准入条件 | `OblExec` 的附加条件是 `k_skip = 0`（一条关于状态的协议义务），不是安全谓词；`NormExecE` 的附加条件是发送方义务 |
| 不修改 SD 1.0 | 未改动；`keep_state_boundary` 走已有的 `cpi_boundary` |
| 每次扩大或修订执行域都直接尝试目标安全定理 | `hs_obl_no`、`hs_norm_expect_no` 都是直接证明；并给出域之间的嵌入（第 9 节） |
| 非空性见证必须满足发送方规范义务 | 本轮的见证用的是 HS-F61 的合规报文；`hs_norm_expect_nonvacuous` 明确要求 `ExpectSendOk` |

## 12. 未解决问题登记

| 编号 | 状态 | 内容 |
| --- | --- | --- |
| HS-O18 | OPEN（本轮有进展） | §9.3 与模型约束的对应：**光标层读法已证明不充分**（`no_gap_not_sufficient`），覆盖层读法（`HSObs.Contiguous`）是正确形态但其充分性未证；§9.3 对最终目标安全性质的必要性仍未证 |
| HS-O19 | OPEN（本轮有进展） | Expect／100-continue：发送方义务已形式化（`ExpectSendOk`）并证明 `SpecSends` 不蕴涵它；**活性义务（服务器必须回应、417、超时）仍未形式化**，客户端的「等待」纪律在模型里是允许而非要求 |
| HS-O20 | OPEN | `KS_abandon` 与真实接收方行为的对应 |
| HS-O21 | OPEN（本轮细化） | 无守卫域里，满足覆盖层义务（`Contiguous`）的状态是否都安全；忠实观察下是否存在不安全状态 |
| HS-O22 | OPEN（本轮扩大） | 观察覆盖的盲区：被放弃的字节、以及**异常终止时已读未提交的请求**都不进入任何读方报文（`hs_abnormal_end`），`ChainSmuggling` 看不见「被丢弃」只看得见「被错误归属」 |
| HS-O23 | OPEN | 规范域的响应方向比 HS-IV-C1／C2 窄（建模选择） |
| HS-O24 | OPEN | CONNECT、协议升级、以及流水线请求的**内部并行处理**未表示；线上响应顺序已按 §9.2／§9.3.2 约束 |
| HS-O25 | OPEN | `NormalEnd` 的更强性质：缓冲区无未完成请求、已发送内容的完整归属 |

## 13. 距离最终目标还差什么

本轮之后，「执行域的约束有多少来自协议本身」这个问题的答案是分层的：

1. **已经确定来自协议、且安全性确实需要的**：接收方的分帧义务（HS-II／HS-III 已证），以及发送方的分帧义务。
2. **已经确定来自协议、安全性在当前观察下不需要作为步骤约束的**：HS-IV-C2 的提交守卫——它可以换成状态上的义务（第 7 节）。
3. **形态已经确定、充分性未证的**：§9.3 的覆盖层形态（HS-O18、HS-O21）。
4. **仍然是建模选择的**：响应只能指向头部已解析的请求（HS-O23）、响应的线上顺序之外没有内部处理阶段（HS-O24）、`KS_abandon` 的粒度（HS-O20）。
5. **根本没有进入模型的**：活性（HS-O19）、CONNECT 与升级（HS-O24）、观察覆盖层面的丢弃（HS-O22、HS-O25）。

## 14. 复现

```
nix develop --command dune build theories/HSObl.vo
nix develop --command bash scripts/check-hs.sh
```

## 15. 关于 RFC 条文

本轮引用的条文（RFC 9110 §10.1.1 的 Expect 与 100-continue、§6.4 的内容定义、RFC 9112 §9.2 的响应归属、§9.3 的持久连接义务、§9.3.2 的流水线）都来自仓库中既有的形式化与注释，**没有独立抓取条文原文**（本会话的网络白名单不含 RFC 站点）。涉及条文判读的结论一律按「尚未建立对应」登记，不作为已证事实。
