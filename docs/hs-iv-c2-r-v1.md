# HTTP 标准安全性 HS-IV-C2-R（HS121–HS130）：第四个二值结论的独立审计

HS-IV-C2 在两个相差一项执行约束的形式化执行域上得到了不同的安全结论。交叉评审（HS-F51–F56）接受了其中的数学内容，退回了两条协议层读法：`strict = true` 与 RFC 9112 §9.3 的对应（HS-F52），以及扩展执行语义下 SD 观察映射的忠实性（HS-F51）。本轮不新增执行机制，也不构造新的反例，只做一件事：把上一轮的结果逐条审一遍，把「已证明的数学」「尚待建立的协议对应」「观察映射的忠实性」三者分开登记。

Rocq 文件是新增的 `theories/HSObs.v`（29 条结果）。HS 十四个文件<!-- hs-count: HSConn HSCons HSDomain HSExec HSKeep HSLife HSMain HSObs HSProto HSRecv HSRel HSResp HSSend HSSpec = 400 -->共有 400 条定理、引理与推论，无公理、无未完成证明。SD 1.0（`SDCore`、`SDGeneric`、`SDGenericH1`、`SDTrans`）一个字没有改动，`theories/HSKeep.v` 的定理陈述也没有改动（只改了注释与一个定理的名字，见第 10 节），HS-Proto v1.0 冻结清单未变。

## 0. 结论

**对外结论（按 HS-F56 的措辞）**：HS-IV-C2 在两个相差一项执行约束的形式化执行域上获得了不同的安全结论。在当前 SD 观察下，严格域已证明无走私，放宽域存在形式化违反见证。该执行约束与 RFC 9112 §9.3 的准确对应，以及扩展执行语义中 SD 观察映射的忠实性仍待审查。

本轮把这句话里的两项「待审查」各推进了一步：

1. **观察映射的不忠实已经被定位，并且已经形式化**（HS124、HS125、HS129）。H1 观察用累计提交终点重建读方报文的起点。在 HS-IV-C2 之前，每次提交都从上一次提交的终点开始，这个重建是忠实的；`KS_abandon` 一旦跳过字节，提交的起点就不再是上一条的终点。把起点显式记进状态之后（`HSObs.ost`、`HSObs.OStep`），同一个见证状态在**执行自身给出的足迹**下满足 `HopSI` 与 `Exclusive`（`HSObs.opi_bad_sound`），而在 H1 观察下不满足（`HSKeep.kpi_bad_violates`）。两者**表示相等**的充要条件是 `HSObs.Contiguous`（`HSObs.contiguous_iff`：充分方向本轮证明，必要方向由 SC 线的交叉评审给出并已并入本分支）。注意「表示相等」比「安全判定相等」强：后者 `Contiguous` 只是充分条件，必要性没有刻画。所以第四个二值结论的否定侧**登记为 `MODEL_OBSERVATION_VIOLATION`**：它已证明的是模型与观察之间的对应问题，不是协议层的走私状态。

2. **正面结论不受影响**（HS125、HS128）。严格域里每次提交都从上一条的终点开始（`HSObs.o_contiguous_strict`、`HSObs.o_starts_strict`），两种观察在这个域上逐点相同，于是换成忠实观察之后安全结论照旧（`HSObs.opi_boundary_strict`、`HSObs.hs_keep_no_faithful`）。HS-I 到 HS-IV-C1 的全部结果都在「每次提交从上一条终点开始」这个条件之内，因此不受这次审计的影响。

3. **`strict = true` 与 §9.3 的对应没有建立**（HS122）。见证放弃的是 `HSSpec.msg_get` 的**头部字节**；这条请求按 RFC 9112 §6.3 第七条正文长度为零，形式化解析器也确实给它返回空内容（`HSObs.msg_get_content_empty`）。所以这个见证不能证明「接收方没有读完请求正文」。**HS-O18 重新打开**，定理 `hs_keep_93_necessary` 改名为 `HSKeep.hs_keep_guard_separation`（数学陈述不变）。

4. **头部阶段标记不是「头部已完成」**（HS126）。`KS_head` 只要求缓冲区里有一个未消费的字节，一个字节就能让标记落下（`HSObs.k_head_one_byte`、`HSObs.k_head_one_byte_buf`）。HS-O17 拆成三项，只有 HS-O17a 已证。

5. **三个概念要分开**（HS127）：报文完整性、字节归属、逻辑消费。被放弃的字节在忠实观察下不被任何读方报文认领（`HSObs.skip_unclaimed`）——它们只是被消费掉了；H1 观察把它们算进了下一条读方报文的足迹，违反正是从这里来的。

6. **仍然开着**：放宽域里是否存在在**忠实**观察下也不安全的执行（HS-O21，本轮没有构造，也不需要构造）；`strict = true`（或任何模型约束）与 §9.3 的对应（HS-O18）；完整头部的表述（HS-O17c）；`KS_abandon` 与真实接收方行为的对应（HS-O20）；Expect／100-continue 的语义（HS-O19，`ExpectWait` 在 `hs_keep_no_expect` 的证明里没有被用到，见第 10 节）。

## 1. HS121：两个域的准确数学差异

两个域共用同一个步骤关系 `HSKeep.KStep`，差别只在提交那一条的一个前提：

```coq
| KS_commit s m rest :
    k_open s = true -> k_head s = S (length (k_ends s)) ->
    (strict = true -> k_skip s = 0) -> R (kbuf ws s) m rest -> ...
```

其余九个构造子逐字相同，不提 `strict`。由此有三条：

| 结果 | 内容 |
| --- | --- |
| `HSObs.kstep_relax` | `KStep true ws R s e s' -> KStep false ws R s e s'`：严格域的每一步都是放宽域的一步 |
| `HSObs.kreach_relax` | 可达性随之单调：`KReach true -> KReach false` |
| `HSObs.kstep_strict_of_noskip` | `KStep false ws R s e s' -> k_skip s = 0 -> KStep true ws R s e s'`：在没有放弃过字节的状态上，两个域的步骤集合相同 |

所以两个域的全部分歧都落在**放弃过字节之后的提交**这一件事上，不在别处。这是「两个相差一项执行约束的执行域」这句话的确切含义。

## 2. HS122：`strict = true` 与 RFC 9112 §9.3 的对应审计

RFC 9112 §9.3 对服务器的要求是：发出最终响应之后，要么读完整个请求正文，要么关闭连接。模型里的约束是：放弃过未消费字节之后不得再提交。两者都不是对观察的安全谓词，而是对接收方步骤的条件——但它们**不是同一条**，而且本轮之前也从未证明过它们等价。

### 2.1 已证明的（数学）

| 陈述 | 依据 |
| --- | --- |
| 在 `strict = true` 的域上，每个可达状态的消费指针就是已提交报文边界加上放弃量，而放弃量在提交前必须为零；于是读方边界始终是写方边界的前缀 | `HSKeep.k_boundary`、`HSKeep.k_inv` |
| 见证状态在 `strict = true` 的域上不可达 | `HSKeep.ks_bad_not_strict` |
| 两个相差这一条前提的域上，安全结论不同 | `HSKeep.hs_keep_guard_separation`（= `hs_keep_no` 与 `hs_keep_yes` 的合取） |
| 放宽域里存在可达状态，其 H1 观察不满足 `HopSI` | `HSKeep.ks_bad_reach`、`HSKeep.kpi_bad_violates` |

### 2.2 尚未证明的（协议对应）

| 曾经的说法 | 现在的状态 |
| --- | --- |
| `strict = true` 精确表达 RFC 9112 §9.3 | **撤回**。没有证明任何方向的蕴涵。模型约束作用于「任何未消费字节」，§9.3 作用于「请求正文」，两者的类型都不同（见第 3 节）。HS-O18 重新打开 |
| 见证说明接收方没有读完请求正文，因而违反 §9.3 | **撤回**。`HSSpec.msg_get` 是只带 Host 字段的 GET，按 §6.3 第七条其内容长度为零；形式化解析器对它返回空内容与空剩余（`HSObs.msg_get_content_empty`）。见证放弃的 26 个字节是这条请求的**头部**（`HSObs.witness_abandons_head`，`k_skip ks_bad = length msg_get`） |
| §9.3 是链级安全性的必要条件 | **撤回**。已证的是两个特定域的结论不同，不是「任何安全的执行域都满足这条约束」。普遍必要性（∀E, Safe(E) ⇒ Strict(E)）没有陈述也没有证明（HS-F54） |
| 去掉 §9.3 就会出现真实的走私状态 | **撤回**。见证在执行自身的足迹下结构完好（第 5、9 节）；当前已证明的是观察映射的不忠实 |

### 2.3 这条模型约束到底是什么

只能说到这一步：它是一条**提交侧的执行约束**——「放弃过未消费字节之后不得再在这条连接上提交请求」。它与 §9.3 共享一个直觉（答复之后不要把剩下的字节当成新请求），但：

- §9.3 的两支是「读完正文」或「关闭连接」；模型约束不提关闭，`KS_close` 在两个域里都可用，而且关闭之后也不能提交（`HSKeep.k_close_terminal`），所以「关闭」那一支在模型里是被另一条机制覆盖的。
- §9.3 的触发条件是「已发出最终响应」；模型约束不看响应，它看的是 `k_skip`。`KS_abandon` 确实要求 `k_fin s = S (length (k_ends s))`（已答复正在接收的这条请求），所以放弃动作本身带响应条件，但提交侧的守卫不带。
- §9.3 管的是正文；模型约束管的是任何未消费字节。

建立对应需要的是一个能表述「请求正文的剩余部分」的状态分量，也就是把头部结束位置记进状态——那是 HS-O17c 与 HS-O18 的共同前置。本轮没有做。

## 3. HS123：术语与类型的一致性

| 概念 | RFC 依据 | 模型里的对应 | 类型 |
| --- | --- | --- | --- |
| 请求正文（content） | RFC 9110 §6.4、RFC 9112 §6 | **没有对应分量**：`HSKeep.kst` 不记录头部结束位置 | — |
| 请求整体（head + content） | RFC 9112 §2.1 | 提交所消费的那段字节 | `bytes` 的一段，由 `k_pos` 与 `k_ends` 划出 |
| 逻辑消费 | HS-III-D 的读法 | `k_pos` | `nat` |
| 放弃 | 无（模型自造的动作） | `k_skip` 的增量，`KS_abandon` | `nat` |
| 答复 | 与 RFC 9110 §10.1.1、RFC 9112 §9.3 有关，但模型事件不是这两条的形式化（§10.1.1 的情形以完整头部等前提为条件，本模型没有） | `k_fin`、`KS_final` | `nat` |

结论：模型里没有「请求正文」这个对象，所以「放弃正文」这个说法本轮起停止使用。`KS_abandon` 的准确读法是**放弃这条连接上尚未消费的字节**，它比 §9.3 所管的动作粗——既能跳过正文，也能跳过头部（见证跳过的正是头部）。报告正文、入口文档与 `theories/HSKeep.v` 的注释都已按这个读法改写。

## 4. HS124：原有观察映射的前提在新域是否仍然成立

SD 1.0 的 H1 实例把读方报文的足迹定义为

```coq
Definition h1_r (ce me : list nat) : list (rmsg nat) :=
  map (fun j => RM (ms ce j) (iv (ms ce j) (nth j me 0))) (seq 0 (length me)).
```

其中 `ms ce j = prev ce j`，即**上一条提交的终点**。也就是说，H1 观察不读执行里的「这条提交从哪里开始」，而是从累计终点把它重建出来。这个重建与执行自身足迹**表示相等**的充要条件是：每次提交都从上一次提交的终点开始（`HSObs.contiguous_iff`）。

HS-I 到 HS-IV-C1 的每一个域都满足它，而且是定理而不是假设：`HSCons.c_boundary` 给出 `c_pos s = xlen (length (c_ends s)) ws`，消费指针恰好停在已提交报文的边界上。HS-IV-C2 的严格域也满足（`HSKeep.k_boundary` 在 `k_skip = 0` 时同样给出这个式子）。

放宽域不满足。`HSKeep.k_boundary` 在那里的形状是

$$k\_pos(s) \;=\; \mathit{xlen}(|k\_ends(s)|, ws) \;+\; k\_skip(s),$$

多出来的 `k_skip` 正是被放弃的字节。于是提交可以从「上一条终点 + 放弃量」开始，而 H1 观察仍然按「上一条终点」记它的起点。**这就是 HS-F51 指出的那件事**：扩展执行语义引入了与提交不一一对应的消费事件之后，用累计提交终点恢复读方足迹的前提已经不成立了。

## 5. HS125：忠实性的独立验收标准

本轮把起点显式记进状态，作为审计用的精化：

```coq
Record ost := OS { o_k : kst; o_starts : list nat }.
```

`HSObs.OStep` 就是 `HSKeep.KStep`，只是在提交那一步把 `k_pos` 追加到 `o_starts`，其余步骤原样转发。它**不是一个新的执行域**，这一点是机器证明的：

| 结果 | 内容 |
| --- | --- |
| `HSObs.ostep_kstep`、`HSObs.oreach_kreach` | 每条精化执行投影回原来的执行 |
| `HSObs.kreach_oreach` | 每条原来的执行都能带上起点抬升为精化执行 |

执行自身给出的足迹与相应的观察：

```coq
Definition ofoot (o : ost) : list (rmsg nat) :=
  map (fun j => RM (nth j (o_starts o) 0)
                   (iv (nth j (o_starts o) 0) (nth j (k_ends (o_k o)) 0)))
      (List.seq 0 (length (k_ends (o_k o)))).
Definition opi (ws : list bytes) (o : ost) : hop nat :=
  Hop (h1_w (firstn (xfull ws (k_sent (o_k o))) (xc ws))) (ofoot o).
```

**验收标准**（HS125 要的就是这一条）：

```coq
Definition Contiguous (o : ost) : Prop :=
  forall j, j < length (k_ends (o_k o)) -> nth j (o_starts o) 0 = ms (k_ends (o_k o)) j.

Lemma opi_kpi_of_contiguous ws o : Contiguous o -> opi ws o = kpi ws (o_k o).
```

即：H1 观察忠实 ⟸ 每条提交从上一条的终点开始。反方向由 SC 线的交叉评审补上，已并入本分支并重新编译、`Print Assumptions` 闭合：

```coq
Lemma contiguous_of_opi_kpi ws o : opi ws o = kpi ws (o_k o) -> Contiguous o.
Theorem contiguous_iff ws o : Contiguous o <-> opi ws o = kpi ws (o_k o).
```

所以对**观察表示相等**，`Contiguous` 是充要条件（已证）。对**安全判定相等**，它只是充分条件：判定相等比表示相等弱，两个不同的观察可以给出相同的判定，本轮没有刻画判定相等的必要条件。还有一条要写明：不连续时两种观察的差异方向**不固定**——若放弃的字节落在某条写方报文中间，`opi` 的锚点会落在写方报文内部而违例，`kpi` 反倒可能不违例。所以不能把 `opi` 说成「一致地更宽松的观察」。

另外（SC 指出的一处登记）：被放弃的字节不归入任何读方报文，而 SD 1.0 的 `BoundaryViolation` 只看归属与足迹，不看「有没有字节被丢掉」。于是在 `opi` 之下，读方把**一整条**写方报文放弃掉、再从下一条写方锚点开始提交，也不会有违例——那是一条请求被静默丢弃，属于 `SDGeneric.Complete` 层面的性质，`ChainSmuggling` 看不到。本轮的安全结论都不排除这种丢弃（HS-O22）。

观察记录本身的良构性则对**所有**域成立，而且只由步骤关系的形状推出，不需要任何协议或安全前提（HS-F60）：

```coq
Lemma o_starts_length strict ws R o :
  OReach strict ws R o -> length (o_starts o) = length (k_ends (o_k o)).
```

严格域满足这条标准，并且满足得更具体——第 j 条提交的起点就是写方前 j 条报文的总长：

```coq
Lemma o_starts_strict ws R o :
  ProtoRel R -> Forall SpecSends ws -> OReach true ws R o ->
  length (o_starts o) = length (k_ends (o_k o)) /\
  (forall j, j < length (k_ends (o_k o)) -> nth j (o_starts o) 0 = xlen j ws).
Corollary o_contiguous_strict ... : OReach true ws R o -> Contiguous o.
```

于是正面结论在忠实观察下照旧（HS128）：

```coq
Theorem opi_boundary_strict ws R o :
  Forall SpecSends ws -> ProtoRel R -> OReach true ws R o ->
  HopSI (opi ws o) /\ Exclusive (hr (opi ws o)).
Theorem hs_keep_no_faithful : HSNo (OKeepExec true) oe_n oobs.
```

读方请求身份、锚点与足迹的语义来源，在这里第一次写明：**身份**是这条连接上的提交序号（与 HS-IV-C1 相同）；**锚点**是这次提交开始消费的位置；**足迹**是从锚点到这次提交结束的那段字节。三者都取自执行本身，不经过任何重建。H1 观察则用「上一条终点」代替锚点，这是一条约定，在 `Contiguous` 之下与上面的语义一致，之外不一致。

## 6. HS126：头部阶段标记与协议报文头的对应

`KS_head` 的前提只有三条：连接开着、`k_head s = length (k_ends s)`（还没为当前这条请求标记过）、`k_pos s < k_read s`（缓冲区里至少有一个未消费的字节）。它不检查任何解析结果。于是：

```coq
Theorem k_head_one_byte ws R :
  0 < length (xs ws) -> KReach true ws R (KS 1 1 1 0 [] true 1 [] 0 0).
Lemma k_head_one_byte_buf ws :
  0 < length (xs ws) -> length (kbuf ws (KS 1 1 1 0 [] true 1 [] 0 0)) = 1.
```

一个字节到达就能让标记落下。所以这个事件只能叫**抽象头部阶段标记**，不能叫「头部已解析」。HS-O17 相应拆成三项：

HS-F58 还要求把 HS-O17a 的量化范围写准：两条定理证的不是同一件事。

| 命题 | 状态 |
| --- | --- |
| 响应之前连接上已有字节到达 | **已证**（`HSKeep.k_resp_arrived`，任意域、无额外前提） |
| 严格域中符合定理前提的对应请求已开始到达 | **已证**（`HSKeep.k_head_arrival`，限 `KReach true` 且带 `k_skip s = 0`、`k_head s = length (k_ends s)`、`k_pos s < k_read s` 这些状态前提） |
| 一般执行域中响应与对应请求到达的完整关系 | **待证明** |
| 请求头部已完整解析 | **OPEN** |

于是三项编号的状态是：

| 编号 | 内容 | 状态 |
| --- | --- | --- |
| HS-O17a | 答复与「被答复的请求已开始到达」的关系 | **部分已证**：上表前两行已证，第三行待证 |
| HS-O17b | 答复一条请求要求它的请求行已解析完成、方法与请求目标已确定 | **未证**。模型里没有这些对象；标记不检查解析结果 |
| HS-O17c | 答复一条请求要求它的完整头部已收到（RFC 9110 §10.1.1 的真正前提） | **OPEN**。需要把头部结束位置记进状态 |

## 7. HS127：完整性、归属、消费

| 概念 | 内容 | 在本轮的位置 |
| --- | --- | --- |
| 完整性 | 一段字节构成一条完整的规范请求 | 提交侧的准入条件 `ProtoRel`／`RelRfc` 保证 |
| 归属 | 哪一条读方请求认领哪些字节 | `ofoot`（忠实）或 `h1_r`（重建） |
| 消费 | 消费指针推进了多少 | `k_pos`，由提交与 `KS_abandon` 共同推进 |

三者在本轮分开之后，被放弃的字节的身份就清楚了：

```coq
Theorem skip_unclaimed u :
  u < kg -> ~ (exists m, In m (ofoot o_bad) /\ r_foot nat m u).
```

它们被**消费**了，但不被任何读方报文**认领**，也不构成任何被提交的请求。H1 观察则把它们算进了下一条读方报文的足迹（因为那条报文的锚点被重建成了上一条的终点，也就是 0），这正是 `HopSI` 失败的来源。换句话说：失败的不是「某条请求横跨了两条报文」这件事实，而是观察约定把一段没人认领的字节挂到了一条请求名下。

## 8. HS128：两侧分别登记可信假设

### 8.1 正面（`hs_keep_no`、`opi_boundary_strict`、`hs_keep_no_faithful`）

| 依赖 | 性质 |
| --- | --- |
| 发送方写出的是规范请求（`HSSpec.SpecSends`） | 准入条件，与 HS-II-B 起各轮相同 |
| 接收方每次提交都是协议关系允许的一次解析（`HSRel.ProtoRel`） | 准入条件，与 HS-IV-B 相同 |
| H1-v8 执行语义加头部阶段标记、答复事件与放弃动作 | 域的定义 |
| 提交侧守卫 `strict = true` | 域的定义；与 §9.3 的对应未建立（HS-O18） |
| SD 1.0 的 `StructIntegrity`、`Exclusive`、`ChainBoundary` | 冻结载体，未修改 |
| 观察映射 | 两种都可以：H1 约定（`kpi`）或执行自身的足迹（`opi`），两者在这个域上相等 |

不依赖：§9.3 的条文解读、`KS_abandon` 与实现的对应、任何安全谓词。

### 8.2 否定（`hs_keep_yes`）

| 依赖 | 性质 |
| --- | --- |
| H1 观察对放宽域的忠实性 | **本轮已反证**（`HSObs.keep_yes_observation_artifact`）。这是把结论登记为 `MODEL_OBSERVATION_VIOLATION` 的直接原因 |
| `RelRfc` 接受 `msg_get`（提交那一步的前提） | 已证，`vm_compute` 可查（`HSObs.msg_get_content_empty`） |
| `KS_abandon` 对应真实接收方的某个动作 | **未证**（HS-O20） |
| 该执行是协议允许的 | **未判定**：取决于 §9.3 的对应（HS-O18）与上一行 |

### 8.3 机器可查的部分

`scripts/check-hs.sh` 对 HS 的十四个文件逐条跑 `Print Assumptions`：400 条结果全部闭合，无公理、无 `Admitted`；导入白名单与 HS-Proto v1.0 冻结清单同时核对。

## 9. HS129：第四个二值结论的协议解释，重新判定

见证状态连同它的起点：`HSObs.o_bad = OS HSKeep.ks_bad [kg]`（`kg = length msg_get = 26`，`kL = length (xs ws1) = 52`），可达性与 `HSKeep.ks_bad_reach` 一一对应（`HSObs.o_bad_reach`，七步相同，只在提交那一步多记一个起点）。两种观察：

| 观察 | 读方足迹 | 结果 |
| --- | --- | --- |
| H1 约定 `kpi` | `[RM 0 (iv 0 52)]`：一条请求从 0 跨到 52，横跨写方两条报文 | `~ HopSI`（`HSKeep.kpi_bad_violates`） |
| 执行自身 `opi` | `[RM 26 (iv 26 52)]`：一条请求从 26 跨到 52，正是写方第二条报文 | `HopSI` 且 `Exclusive`（`HSObs.opi_bad_sound`） |

```coq
Theorem keep_yes_observation_artifact :
  ~ HopSI (kpi ws1 (o_k o_bad)) /\ HopSI (opi ws1 o_bad)
  /\ Exclusive (hr (opi ws1 o_bad)) /\ ~ Contiguous o_bad.
```

四种解释的判定：

| 解释 | 判定 |
| --- | --- |
| (a) 形式化协议语义本身允许走私 | **未支持**。在执行自身的足迹下，这条执行的每一条读方请求都被它真正来自的那条写方报文拥有 |
| (b) 形式化覆盖与真实协议不一致（域里多了或少了执行） | **未判定**。取决于 §9.3 的对应（HS-O18）与 `KS_abandon` 的对应（HS-O20） |
| (c) 观察映射在扩展语义下不忠实 | **已证成立**（上面这条定理）。这是目前唯一被证明的解释，也是最小的那个 |
| (d) SD 1.0 不适用于扩展生命周期 | **部分**。SD 1.0 的载体本身没有问题——在忠实足迹下 `StructIntegrity` 成立；出问题的是 H1 实例 `h1_r` 用累计终点重建锚点这条约定。SD 1.0 不必修改，要改的是实例化方式 |

因此：**`hs_keep_yes` 的数学陈述不变，它的协议解释降级为 `MODEL_OBSERVATION_VIOLATION`。**在 HS-O18 与 HS-O21 解决之前，不得用它支持「HTTP 标准本身允许走私」「分帧规则不足以保证无走私」或「协议条款必要性已证」中的任何一条。

### 9.1 二值结论的重新登记

审计之后，各执行域与观察映射的组合应当这样登记：

| 执行域 | 观察映射 | 是否保证无走私 |
| --- | --- | --- |
| `HSProto.ProtoExec` | `cobs` | YES |
| `HSRel.RelExec` | `robs` | YES |
| `HSResp.LifeExec` | `lobs` | YES |
| `HSKeep.KeepExec true` | `kobs` | YES |
| `HSObs.OKeepExec true` | `oobs` | YES |
| `HSKeep.KeepExec false` | `kobs` | NO，但该观察映射在这个域上已证明存在误判 |
| `HSObs.OKeepExec false` | `oobs` | **OPEN** |
| 完整形式化 HTTP/1.1 | 待完善 | OPEN |

`HSKeep.hs_keep_yes` 保留在仓库里，作为观察忠实性的回归测试；它不再计入「协议不安全」的证据。

还开着的问题（HS-O21，优先级低于原始协议命题）：人为放宽的那个域（`OKeepExec false`）里是否存在在**忠实**观察下也不安全的执行。那需要一条流，其中前一条报文的尾部与后一条报文的开头合起来恰好构成协议关系允许的一条请求（这时读方的一条请求会真的横跨两条写方报文，而且它的锚点就是执行自身的锚点）。本轮没有构造，按评审要求也不需要构造。注意：这是一个关于**模型**的问题，不是关于某个实现的问题。

## 10. HS130：撤回、改名与义务登记

### 10.1 撤回与改名

| 项 | 处理 |
| --- | --- |
| `hs_keep_93_necessary` | 改名 `HSKeep.hs_keep_guard_separation`，陈述不变（两个域的结论不同）。未保留兼容别名——项目里没有外部引用者，入口文档同步改名 |
| 「§9.3 的必要性已证」 | 从 `docs/hs-iv-c2-v1.md`、`docs/entry/hs.md`、README 全部撤下 |
| 「真实的走私状态」 | 同上；改为「形式化违反见证」 |
| 「分帧义务不是链级安全性的充分条件」 | 降级为：在当前 SD 观察下，放宽域存在违反见证；该违反目前已定位在观察映射上 |
| 「放弃正文」 | 改为「放弃未消费字节」（第 3 节） |
| HS-O17「已关闭」 | 撤回。拆为 HS-O17a（已证）／HS-O17b（未证）／HS-O17c（OPEN） |
| HS-O18「以条件的形式回答」 | 撤回，重新打开 |

### 10.2 义务表（本轮之后）

| 编号 | 内容 | 状态 |
| --- | --- | --- |
| HS-O17a | 答复要求请求已开始到达 | 部分已证：响应之前连接上已有字节到达（任意域）与严格域中符合前提的对应请求已开始到达都已证；一般执行域的完整关系待证（见第 6 节的四行登记） |
| HS-O17b | 答复要求请求行已解析、方法与目标已确定 | 未证（模型无此对象） |
| HS-O17c | 答复要求完整头部已收到 | OPEN |
| HS-O18 | 模型约束与 RFC 9112 §9.3 的对应 | **重新打开** |
| HS-O19 | Expect／100-continue 的语义 | OPEN。`HSKeep.ExpectWait` 只是一条等待条件，而且 `HSKeep.hs_keep_no_expect` 的证明根本没有用到它（它只是把 `hs_keep_no` 在一个更窄的准入条件上重述一遍），所以那条推论不构成任何关于 Expect 的保证（HS-F55） |
| HS-O20 | 真实接收方的「放弃未消费字节」是否就是 `KS_abandon` | OPEN |
| HS-O21 | 放宽域里是否存在在忠实观察下也不安全的执行 | **本轮新登记**，OPEN |
| HS-O22 | `opi` 下的安全结论不排除整条报文被静默丢弃（放弃的字节不归入任何读方报文，`ChainSmuggling` 看不到，属 `SDGeneric.Complete` 层面） | **本轮新登记**（SC 指出），OPEN |
| HS-O5b、HS-O5c、HS-O5d | π 的写方观察时机、提交点对应、中间状态判定 | 不变 |

### 10.3 交给 SC 分支交叉评审的材料

按 HS-F51 的建议，观察忠实性这部分（第 4、5、9 节与 `theories/HSObs.v` 的 `ofoot`、`Contiguous`、`opi_kpi_of_contiguous`、`o_contiguous_strict`、`o_starts_length`、`keep_yes_observation_artifact`）交给 SC 分支独立核对。三个问题：

1. `ofoot` 选择的提交身份、锚点与足迹是否符合 SD 1.0 的语义要求？
2. `Contiguous` 是两种观察表示相等的充分条件，还是充要条件？（本轮只证了充分方向，必要方向只有一个见证。）
3. 当前的证明能够支持的，是观察表示相等、安全判定相等，还是更强的行为对应？

此外还有一条可以交付出去的方法论结论：**形式化证明完全正确，也可能因为观察映射不准确而得到错误的现实解释**。任何研究线扩展执行模型时，都应当重新检查既有观察映射的适用前提，而不只是重跑安全定理。

**SC 线的答复**（已收到并并入本分支）：

| 问题 | SC 的结论 |
| --- | --- |
| 1. `ofoot` 的身份／锚点／足迹是否符合 SD 1.0 | 符合 `SDGeneric` 的读方职责；SC-I／II 的 π 用在没有放弃事件的读方上，相当于 `Contiguous` 恒成立，两条线的结论不冲突。需要登记一处：被放弃的字节不归入任何读方报文，`opi` 下的 YES 不排除整条报文被静默丢弃（HS-O22） |
| 2. `Contiguous` 是充分还是充要 | 对**观察表示相等**是充要（逆向引理已给出，已并入 `HSObs.v` 并编译通过）；对**安全判定相等**只是充分，必要性未刻画；不连续时两种观察的差异方向不固定 |
| 3. 当前证明支持到哪一层对应 | 三层：`OStep` 与 `KStep` 之间两个方向的执行对应、观察表示相等（当且仅当 `Contiguous`）、`Contiguous` 下的安全判定相等。不支持 `opi` 与组件实际语义之间的对应（属于模型外的语义验证） |
| 定性 | 建议登记为 SD 1.0 的 **H1 实例化方式**（`h1_r` 由终点重建锚点）在扩展执行域上的适用范围问题，而不是 SD 1.0 定义本身的问题——与本报告第 9 节的判定一致 |

## 11. 本轮没有做的事

- 没有加任何执行机制，没有新的域，没有新的反例。
- 没有刻画「两种观察给出相同安全判定」的必要条件：`Contiguous` 对**表示相等**是充要（`contiguous_iff`，必要方向来自 SC 线），但对**判定相等**只是充分条件。
- 没有处理「整条报文被静默丢弃」这一类性质：它在 `SDGeneric.Complete` 的层面，`ChainSmuggling` 看不到（HS-O22）。
- 没有证明「任意响应都要求被答复的那条请求已经开始到达」在一般执行域上成立（第 6 节的第三行，HS-F58）。
- 没有把 `OKeepExec false` 上的安全性判下来（HS-O21），而且按评审的排序，它的优先级低于原始协议命题。
- 没有把头部结束位置记进状态，所以 HS-O17c 与 HS-O18 都没有推进到可证的形态。
- 没有研究「哪些附加规范条件可以恢复安全保证」——在否定结果的协议解释定下来之前，这个问题的前提还不成立。
- 没有抓取 RFC 原文：本会话的网络白名单不含 RFC 条文站点，§6.3、§9.3、§10.1.1 的引用来自项目既有的条款清单（`docs/hs-ii-b-v1.md`、`docs/hs-iv-c1-v1.md`）与模型注释，没有独立核对条文文字。
- 没有做任何实现侧的研究，也没有构造任何可用于真实软件的输入。

## 12. 每轮必答的四个问题

1. **形式化 HTTP 协议是否保证无走私？** 在 HS-I 到 HS-IV-C1 的全部域、以及 HS-IV-C2 的严格域上：是，已证明，且不需要附加安全条件。在 HS-IV-C2 的放宽域上：当前 SD 观察下存在违反见证，但本轮已证明该见证在执行自身的足迹下结构完好，因此这不是一个协议层的否定答案，而是一个模型—观察对应问题。
2. **如果不能，需要加什么条件？** 还不能回答。要先定下否定结果的解释（HS-O18、HS-O21）。本轮唯一能说的是：在严格域上不需要任何附加安全条件，而严格域与放宽域的差别是一条提交侧的执行约束，不是安全谓词。
3. **是否已经形式化证明？** 本轮的每一条都在 `theories/HSObs.v` 里，29 条结果（含 SC 线补上的逆向引理），无公理、无未完成证明；HS 全线 400 条同样如此。
4. **原始命题 ∀τ∈𝓔_HTTP, ¬ChainSmuggling(π(τ)) 回答了吗？** 没有。执行域仍不含响应内容、Expect、CONNECT 与升级、关闭与写入的竞争，接收方族与消费语义的覆盖性仍未证明，π 的忠实性在扩展生命周期上本轮才第一次被独立检查，而且检查结果是：H1 实例的锚点约定在能放弃字节的域上不忠实。

## 13. 复现

```sh
nix develop --command dune build theories/HSObs.vo
nix develop --command bash scripts/check-hs.sh
```

`msg_get` 的内容为空这一条可以直接算：

```coq
Theorem msg_get_content_empty :
  exists m t, be_spec lenient_req msg_get = Some (m, t, [], []).
Proof. exists [x47; x45; x54], [x2f]. vm_compute. reflexivity. Qed.
```

（`[x47; x45; x54]` 是 `GET`，`[x2f]` 是 `/`，第三项是内容，第四项是剩余字节。）

## 14. HS-F57–F60 的整改

| 条目 | 要求 | 处理 |
| --- | --- | --- |
| HS-F57（P1） | 不得把 `Contiguous` 的必要性登记为已证明；统一改为已证的充分条件；一般必要方向交 SC | 做完，并已闭合：SC 线的交叉评审给出逆向引理，已并入 `theories/HSObs.v`（`contiguous_of_opi_kpi`、`contiguous_iff`，重新编译、`Print Assumptions` 闭合）。现在的措辞是：**观察表示相等**——充要（已证）；**安全判定相等**——充分（已证），必要性未刻画 |
| HS-F58（P1） | 收紧 HS-O17a 的闭合范围，按四行登记 | 做完：第 6 节新增四行登记（任意域的「响应之前已有字节到达」已证／严格域中符合前提的对应请求已开始到达已证／一般执行域的完整关系待证／完整头部 OPEN），第 10.2 节与 `hs-iv-c2-v1.md` 同步 |
| HS-F59（P1） | 删除仍残留的 RFC §10.1.1 许可声明，改为「当前模型允许的响应事件」 | 做完：`docs/hs-iv-c2-v1.md` 第 0.2 节、第 9.2 节见证步骤表、第 10 节条款表与第 12.4 节都已改写；本报告第 3 节的「答复」一行同样改写 |
| HS-F60（P1） | 建立一般性的观察记录长度不变量，仅由 `OStep` 结构推出 | 做完：`HSObs.o_starts_length`——`OReach strict ws R o -> length (o_starts o) = length (k_ends (o_k o))`，对两个模式都成立，证明不用任何协议或安全前提（第 5 节） |

HS-IV-C2-R 至此闭合；下一阶段是 HS-IV-C3-A（HS131–HS140，规范生命周期与观察对应）。
