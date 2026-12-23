# HTTP 标准安全性 HS-III-B（HS51–HS60）：请求生命周期与条件的来源

HS-III-A 在动态执行语义上得到了条件性 NO，但其中一条条件（`HSExec.PrefixStable`，接受不因后续字节到达而改变）与 RFC 的关系没有建立，而且它的读取步骤把「增量处理」「按分帧完成」「提交一个请求」三件事合并成了一步。本轮把这三件事分开，并回答：**动态边界保证到底需要什么**。

Rocq 文件是新增的 `theories/HSLife.v`（35 条结果）。HS 七个文件<!-- hs-count: HSDomain HSExec HSLife HSMain HSRecv HSSend HSSpec = 238 -->共有 238 条定理、引理与推论。本轮证明没有引入额外公理，也没有未完成的证明（`scripts/check-hs.sh` 对每条逐一 `Print Assumptions`）。`HSLife` 只导入 RFC 层、RFC 写方、冻结的 SD 载体、`INVCore` 与 HS 自己的文件，没有 Profile v1–v3、TD、PC 或实现模型（`scripts/hs-imports.py`）。SD 1.0 与 `theories/Spec.v`、`theories/Grammar.v` 都没有修改。

## 0. 结论

1. **动态边界保证不需要 `PrefixStable`**（`HSLife.y_boundary`）。把接收方的义务换成
   > 在一条由完整请求组成的流的任何已到达前缀上，**当接收方发生提交时，本次消费的字节必须恰好构成一条完整的规范请求，并且保留其后的剩余字节**（`HSLife.CommitsComplete`：`u = x ++ rest` 且 `P x`）

   之后，执行级边界不变量照样成立，而且 `PrefixStable`、HS-II 的 `BoundaryOn`、确定性与无状态性都不是它的前提。排除「提交半条报文」的是完整请求的前缀唯一性（`HSLife.frames_prefix_unique`），那是 RFC 分帧规则本身的性质，不是额外假设。
2. **新条件的数学内容比「完整请求到达后才提交」强**（HS-F23）。它包含四件事：存在一条属于 `P` 的完整请求；它是当前未消费字节的前缀；本次提交消费的字节恰好是它；剩余字节恰好是其后的后缀。只说「完整请求已经到达」的命题是 `∃x∈P, ∃y, u = x ++ y`，不约束提交后的剩余字节，两者不等价。规范内容上，前半（消费的是一条完整请求）对应 RFC 9110 §6.1 定义的完整性，后半（剩余字节保持为对应后缀）对应持久连接上请求首尾相接地读取（RFC 9112 §9.3 与流水线顺序）。两部分与条文之间都仍是人工对应，HS-O10 保持 OPEN。
3. **H1-v6 域严格包含 HS-III-A 的接收方类**。带内部状态、可非确定的接收方在域内（`HSLife.rd_count_complete`），HS-III-A 的无状态接收方是特例（`HSLife.x_in_h1v6`，H1-v5 的每条执行连同观察一起嵌入 H1-v6），并且存在满足新义务却不满足 `HSExec.XReader` 的接收方（`HSLife.h1v6_strictly_wider`）。于是 H1-v6 上的 NO（`HSLife.hs_h1v6_no`）蕴含 HS-III-A 的结论，域更宽、条件更弱。
4. **`PrefixStable` 里真正用到的只是剩余字节分量**（`HSLife.RestStable`，HS57）。削弱是严格的：`be_wobbly` 的剩余字节稳定而上报的方法会变（`be_wobbly_rest_stable`、`be_wobbly_not_prefix_stable`）。HS-III-A 的条件经由 `RestStable` 推出本轮的条件（`HSLife.reader_commits_complete`），所以形式化里的接收方族不需要任何新假设就落在 H1-v6 内（`be_spec_commits_complete`）。
5. **忠实性审查有了两侧见证**：半条报文写出但未提交的状态在域内且观察是安全的（`y_partial_write_safe`），提前提交的接收方在可达状态上使 `HopSI` 不成立并且违反义务（`ypi_can_violate`）；读方报文只由提交事件产生（`y_ends_only_commit`），写方报文的条数由写入完成刻画（`xfull_spec`）。
6. 仍然**没有**建模：响应方向、Expect 与提前响应、升级与 CONNECT、发送与交付的区别、关闭与写入的竞争。本轮按停止条件只处理 Accept/Complete/Commit 的语义。

## 1. HS51：RFC 的完整性与增量处理义务，形式化成什么

本轮关心的是三类条文，和它们能支撑的形式化条件：

| 条款 | 规范内容 | 能支撑的形式化条件 |
| --- | --- | --- |
| RFC 9110 §6.1 | 报文由起始行、头部、可选正文构成；分帧所指示的全部字节到达后，报文才是完整的 | 「提交的请求必须是一条完整请求」——即 `CommitsComplete` 的前半：被消费的部分属于完整请求类 |
| RFC 9110 §7.6 一带的转发语义 | 允许增量处理与流式转发 | 「处理」是独立事件，不产生请求提交——即 `rd_process` 这条不消费、不提交的转移 |
| RFC 9112 §6.1–§6.3 | 正文长度由 Transfer-Encoding 与 Content-Length 判定 | 完整请求类就是 HS-II 的 `HSSpec.SpecSends` / `HSRecv.SpecFrames` |
| RFC 9112 §9.3 | 服务端必须读完请求正文，或在发送响应后关闭连接 | 与请求边界无直接关系；本轮只用它说明「提交」不等于「连接结束」，不作为条件 |

**本轮能说的与不能说的**。能说：本轮的义务只用到「完整性」这一个 RFC 定义过的概念，不再出现 RFC 从未提及的流稳定性。不能说：条文到 `CommitsComplete` 之间仍有一步人工阅读——RFC 定义了什么是完整报文，但「不得把不完整的报文当作已收到的请求来提交」这一句是把定义读成义务，本会话的网络不可达 RFC 原文站点，没有独立重新抓取条文核对。因此 HS-O10 不是闭合，而是收窄（第 11 节）。

## 2. HS52：三类事件与复用的定义

```coq
Record reader := RD {
  rd_process : St -> bytes -> St -> Prop;
  rd_commit : St -> bytes -> bytes -> bytes -> bytes -> bytes -> St -> Prop }.

Inductive YEv := YWrite (n : nat) | YProcess | YCommit (m t b : bytes) | YClose.
```

- `rd_process`：增量处理。读取已到达的字节，只改接收方自己的状态，**不消费字节、不产生请求**。
- `rd_commit`：提交。给出方法、目标、正文与剩余字节，消费掉被提交的那一段。
- 两者都是**关系**而不是函数：接收方可以是非确定的，状态类型 `St` 任意。
- `Complete`（按分帧完成）没有单独做成一个事件，而是作为**提交的义务**出现：`CommitsComplete` 要求每次提交时被消费的部分是一条完整请求。单独建模 Complete 事件要求模型知道「接收方认为报文完成了」，那是实现内部状态，按本轮停止条件不做。

复用的定义：可达性仍是 `INVCore.Reach`（INV-I），载体仍是冻结的 SD 1.0（`SDGenericH1.h1_w`、`h1_r`），字节流与累积边界仍是 HS-III-A 的 `xs`、`xc`、`xlen`、`xfull`。ES 的执行模型依旧不能整体复用（`ESCore` 直接导入实现模块，HS 原则 1 与导入白名单都排除它）。

## 3. HS53：写方报文身份与写入完成

观察里的写方报文取前 `xfull ws n` 条。这个数由两条引理刻画：

```coq
Lemma xlen_xfull ws n : xlen (xfull ws n) ws <= n.
Lemma xfull_next ws n : xfull ws n < length ws -> n < xlen (S (xfull ws n)) ws.
Theorem xfull_spec ws n k :
  k <= length ws -> xlen k ws <= n -> (k = length ws \/ n < xlen (S k) ws) -> xfull ws n = k.
```

即：写出 `n` 个字节时，恰好写完了 `k` 条报文，当且仅当前 `k` 条报文的字节都已写出，且（除非报文已经写完）第 `k+1` 条还没写完。所以「写方报文身份」在模型里由**写入完成**决定，而不是由写方的意图决定：写了一半的报文不产生写方报文。为什么以写入完成为观察时机，仍是建模选择（HS-O5b）。

## 4. HS54：提交事件与 SD 读方报文

```coq
Lemma y_ends_only_commit ws rd s e s' :
  YStep ws rd s e s' -> y_ends s' <> y_ends s -> exists m t b, e = YCommit m t b.
```

```coq
Lemma y_commit_ends ws rd s m t b s' :
  YStep ws rd s (YCommit m t b) s' ->
  exists e, y_ends s' = y_ends s ++ [e] /\ length (y_ends s') = S (length (y_ends s)).
```

两条合起来：只有提交事件改变读方观察（写入、增量处理与关闭都不改变 `y_ends`），而且每次提交恰好新增一条读方报文。于是 SD 读方报文与提交事件一一对应，与「接收方读了多少字节」「内部处理到哪里」无关。这把 HS-O5c 从「接受是否等同于提交」收窄为「模型把提交放在了对的位置吗」：模型里提交是唯一产生读方报文的事件，剩下的是这一建模选择与真实接收方的对应（仍是人工对应）。

## 5. HS55：中间状态与完成状态上的忠实性

三项检查：

1. **执行进行中不算违例**。`y_partial_write_safe`：发送方写出前 3 个字节、接收方（形式化自己的 `be_spec lenient_req`）还没提交的状态可达，且该状态的观察满足 `HopSI` 与 `Exclusive`。半条报文在路上不会被报成走私。
2. **提前提交算违例，且违反义务**。`ypi_can_violate`：接收方 `rd_eager` 在三个字节到达时就提交并消费掉，可达状态 `s_eager_y` 的观察里有一条读方报文而写方报文为空，`HopSI` 不成立；同时 `rd_eager_not_complete` 证明它违反 `CommitsComplete`。所以违例确实是义务挡下的，不是映射构造出来的。
3. **读写两侧的观察时机各自有刻画**（第 3、4 节）。

这两条见证都是**具体实例**，它们说明当前映射能给出安全与违例两类结果，但不能单独证明一般的生命周期观察忠实性（HS-F26）。仍然没有回答的是「为什么写方以完整写出为观察时机」（HS-O5b）、「模型的提交点是否对应真实接收方的提交点」（HS-O5c 余项），以及「增量消费与最终提交之间的对应」（HS-O11d，见第 6 节）。

## 6. HS56：允许内部状态的接收方

```coq
Definition rd_count (be : backend) : reader nat :=
  RD (fun n _ n' => n' = n)
     (fun n u m t b rest n' => be u = Some (m, t, b, rest) /\ n' = S n).

Corollary rd_count_complete q : ws_colon q = false -> CommitsComplete SpecSends (rd_count (be_spec q)).
```

带计数器的接收方在域内；一般地，任何「提交动作与某个 backend 一致」的带状态接收方都在域内（`commits_complete_of_backend`，对任意状态类型成立）。反向地，HS-I 到 HS-III-A 的无状态接收方是 `fun_reader` 这个特例，并且整条执行连同观察一起嵌入本轮的模型：

```coq
Theorem x_in_h1v6 (t : xexec) : HSExec.H1v5 t ->
  exists t' : yexec unit, H1v6 t' /\ ye_n t' = xe_n t /\ forall k, yobs t' k = xobs t k.
```

于是 HS-O11（带状态接收方能否归约到 `backend`）的主要部分不再需要回答：定理直接覆盖带状态接收方，限制被取消而不是被绕过。但覆盖范围要说清楚（HS-F25）：`YS_process` 允许任意改变内部状态，却保持 `y_pos`、`y_ends`、`y_sent` 不变，也就是说模型里**增量处理不消费字节**，消费位置只由提交更新。因此 HS-O11 拆成四项：

| 子问题 | 状态 |
| --- | --- |
| HS-O11a：任意内部状态类型 | CLOSED（`commits_complete_of_backend` 对任意 `St` 成立） |
| HS-O11b：非确定的提交关系 | CLOSED（`rd_commit` 是关系） |
| HS-O11c：增量处理过程中的状态变化 | CLOSED（`rd_process`，对边界结论透明） |
| HS-O11d：增量消费与最终提交之间的对应 | OPEN，并入 HS-O5 后续处理 |

## 7. HS57：`PrefixStable` 里真正需要的部分

```coq
Definition RestStable (be : backend) : Prop :=
  forall x y m t b r, be x = Some (m, t, b, r) ->
    exists m' t' b', be (x ++ y) = Some (m', t', b', r ++ y).
```

边界论证只读剩余字节分量，所以只需要剩余字节稳定；方法、目标与正文可以随后续字节变化。削弱是严格的：

```coq
Lemma be_wobbly_rest_stable : RestStable be_wobbly.
Lemma be_wobbly_not_prefix_stable : ~ PrefixStable be_wobbly.
Theorem h1v6_strictly_wider :
  CommitsComplete SpecSends (fun_reader be_wobbly) /\ ~ XReader SpecSends be_wobbly.
```

`be_wobbly` 与 `be_spec lenient_req` 的剩余字节完全相同，只在输入长度等于 `|msg_get|` 时把上报的方法换成空串。它满足本轮的义务，却不在 HS-III-A 的接收方类里。按停止条件，本轮**不**研究完整 `PrefixStable` 的必要性，也不研究最弱前提。

## 8. HS58：从完整性义务推出边界保证

这是本轮的主结果。先是 RFC 分帧规则的一条性质：

```coq
Lemma frames_prefix_unique x y : SpecFrames x -> SpecFrames (x ++ y) -> y = [].
Lemma complete_prefix_eq x y x' y' : SpecFrames x -> SpecFrames x' -> x ++ y = x' ++ y' -> x = x'.
```

完整请求是前缀无关的：一条完整请求不可能是另一条完整请求的真前缀（由 `HSRecv.frames_end` 反过来读）。于是「只在完整请求到达时提交」自动排除了「提交半条报文」——半条报文不是完整报文，而两条完整报文若都是同一段字节的前缀就必须相等（`commit_at_message`）。

```coq
Definition CommitsComplete (P : bytes -> Prop) (rd : reader) : Prop :=
  forall st u m t b rest st', Arrival P u -> rd_commit rd st u m t b rest st' ->
    exists x, P x /\ u = x ++ rest.

Theorem y_boundary ws rd (P : bytes -> Prop) s0 :
  (forall u, P u -> SpecFrames u) -> (forall u, P u -> 0 < length u) ->
  Forall P ws -> CommitsComplete P rd ->
  forall s, YReach ws rd s0 s -> YInv ws s.
```

`Arrival P u` 是「`u` 是一条由 `P` 报文组成的流的某个已到达前缀」，义务只在这些输入上要求，与 HS-II-C 对接收方义务的处理一致。不变量 `YInv` 与 HS-III-A 的一样：已提交的边界恰好是发送方累积边界的前 k 项，消费位置恰好是第 k 条报文的末尾。

与 HS-III-A 的条件相比：

| | HS-III-A（H1-v5） | HS-III-B（H1-v6） |
| --- | --- | --- |
| 接收方形态 | 函数、无状态、确定 | 关系、带任意状态、可非确定 |
| 分帧义务 `BoundaryOn` | 需要 | 不是前提（本轮的证明不使用它；**不是**说它被 `CommitsComplete` 蕴含，见下） |
| 流式接受稳定性 | 需要 `PrefixStable` | 不需要 |
| 新义务 | — | `CommitsComplete`（只提完整性） |
| 形式化接收方族是否在域内 | 是（`be_spec_xreader`） | 是（`be_spec_commits_complete`，由 HS-III-A 的条件推出） |

**与 `BoundaryOn` 的关系（HS-F24）**。本轮**不**声称 `CommitsComplete` 蕴含 `BoundaryOn`：`BoundaryOn` 对任意后缀字节全称量化并定义在 `backend` 上，`CommitsComplete` 只在 `Arrival P` 的输入上要求并定义在带状态的 `reader` 上，量化范围与接收方表示都不同。成立的是同一输入域、同一接收方表示下的受限版本：

```coq
Lemma commits_complete_boundary_on_arrivals (P : bytes -> Prop) be :
  (forall x, P x -> SpecFrames x) -> CommitsComplete P (fun_reader be) ->
  forall x y m t b rest, P x -> Arrival P (x ++ y) ->
    be (x ++ y) = Some (m, t, b, rest) -> rest = y.
```

反方向（HS-III-A 的条件推出本轮的义务）仍然成立：`reader_commits_complete`。本轮不研究双向等价。

## 9. HS59：H1-v6 上的 NO 与非空性

```coq
Definition H1v6 : yexec -> Prop := YCompliant SpecSends.
Theorem hs_h1v6_no : HSNo H1v6 ye_n yobs.
Corollary hs_h1v6_not_yes : ~ HSYes H1v6 ye_n yobs.
Theorem hs_h1v6_nonvacuous :
  exists t : yexec unit, H1v6 t /\ (forall k, k <= ye_n t -> length (hr (yobs t k)) = 2) /\
    ~ ChainSmuggling (yobs t) (ye_n t).
```

链的每一跳有自己的发送方报文序列、接收方、初始状态与当前状态；`hs_life_reduction` 把逐跳的边界结论提升为链级 NO（经 `HSMain.hs_no_of_boundary`，SD 1.0 的链级定义未改）。非空性见证由 HS-III-A 的见证沿 `x_in_h1v6` 搬过来：两跳，每跳一条 Content-Length 请求与一条 chunked 请求，接收方是 `be_spec lenient_req`。

一处范围说明：`yexec` 的状态类型 `St` 对整条链是同一个（链上各跳的接收方状态类型相同）。要让各跳用不同的状态类型，取它们的和类型即可，本轮没有把这一步写出来。

## 10. 本轮没有做的事

- 没有建模响应方向、Expect/100-continue、1xx、升级（101）与 CONNECT。
- 没有区分「发送」与「交付」：写入一步就让字节对接收方可见。
- 没有把「按分帧完成」做成独立事件（需要接收方内部状态，按停止条件不做）；它作为提交的义务出现。
- 没有研究 `PrefixStable` 或 `CommitsComplete` 的必要性，也没有研究最弱前提（停止条件）。
- 没有建模关闭与写入的竞争，也没有建模依据先前事件决定后续写入的发送方。
- 没有引入任何实现 Profile，没有重新设计 SD 1.0，没有修改 `theories/Spec.v` 与 `theories/Grammar.v`。

## 11. HS60：安全结论、条件来源与剩余义务

**定理**：`HSLife.hs_h1v6_no`。**条件**：发送方每条报文是 `SpecSends`（RFC 写方义务，人工审计的条款清单）；接收方满足 `CommitsComplete SpecSends`（每次提交消费的字节恰好是一条完整规范请求且剩余字节保持为其后缀；规范依据见第 1 节，人工对应，未证明）；每条报文非空（定理）；状态可达（模型定义）。**没有**用到流式接受稳定性、确定性或无状态性。

| 编号 | 义务 | 状态 | 下一步 |
| --- | --- | --- | --- |
| HS-O3 | Expect 与提前响应、中途停止并复用、101 与 CONNECT、关闭与重开 | 部分闭合（写入切碎、读写交错、增量处理、关闭已建模） | HS-III-C |
| HS-O5a | 观察映射非平凡性 | CLOSED（`ypi_can_violate`、`xpi_can_violate`） | — |
| HS-O5b | 写方生命周期观察的忠实性 | OPEN，但观察时机已被 `xfull_spec` 精确刻画 | HS-III-C |
| HS-O5c | 读方提交与 SD 读方报文的对应 | **部分闭合**：读方报文只由提交事件产生（`y_ends_only_commit`），处理与提交已分开；模型提交点与真实接收方提交点的对应仍是人工对应 | HS-III-C |
| HS-O5d | 中间状态上安全判定的合理性 | **部分闭合**：两侧见证（`y_partial_write_safe`、`ypi_can_violate`） | — |
| HS-O6 | `theories/Grammar.v` 与 RFC ABNF 一致 | 部分闭合（人工审计） | 第三方核对 |
| HS-O9 | RFC 接收方覆盖的完整性 | OPEN | 与 HS-O6 一起 |
| HS-O10 | 动态条件的规范依据 | OPEN。已用「基于完整报文消费的提交义务」替代全局流式稳定性；该义务与 RFC 报文完整性、连接管理以及 SD 提交语义之间的对应仍需证明或审计 | HS-III-C（HS61、HS68） |
| HS-O11a–c | 任意内部状态类型、非确定提交关系、增量处理中的状态变化 | **CLOSED**（`commits_complete_of_backend`、`rd_count_complete`、`rd_process`） | — |
| HS-O11d | 增量消费与最终提交之间的对应（模型里增量处理不消费字节） | OPEN，并入 HS-O5 | HS-III-C |
| HS-O12 | 发送与交付的区别、关闭与写入竞争、响应方向 | OPEN | HS-III-C |
| HS-O13 | 其余 22 个容错开关对应的 RFC 许可 | OPEN | 人工审计 |

**把 H1-v6 的定理读成标准层面的保证时，需要相信的东西**（替换 HS-III-A 第 11 节的第 9、10、11 条）：

9'. 「提交时消费的字节恰好构成一条完整请求、剩余字节保持为其后缀」对应 RFC 9110 §6.1 的完整性与 RFC 9112 §9.3 的正文读取义务（HS-O10，人工对应，未证明）。
10'. 模型把「提交」放在了与真实接收方相同的位置（HS-O5c 余项）。
11'. 「写出即可读」这一交付假设不影响边界结论（HS-O12）。

HS-III-A 的第 9 条（无状态假设）不再需要：定理覆盖带状态接收方。

**交付给 TD 的理论知识**：

| HS 成果 | TD 可以利用的知识 |
| --- | --- |
| `HSLife.y_boundary` | 动态边界正确性只需要一条实现义务：提交时消费的字节恰好是一条完整请求，且剩余字节保持为其后缀。候选 Profile 不必表达解析器的流式单调性，也不必是确定的或无状态的 |
| `HSLife.frames_prefix_unique`、`complete_prefix_eq` | 完整请求前缀无关：完整请求语言是前缀码。只要实现每次消费的都是一条完整请求，它消费的就必然是发送方的那一条请求——这条事实把「消费了什么」与「边界正确」直接连起来，且与具体解析算法无关 |
| `HSLife.commits_complete_of_backend` | 带内部状态的实现模型只要证明「提交动作与某个 backend 一致」，就继承全部边界结论，状态部分不必建模 |
| `HSLife.RestStable`、`be_wobbly` | 边界性质只关心剩余字节；上报的方法、目标、正文变化不影响边界。区分这两类性质能让候选理论少证一大半 |
| `HSLife.y_ends_only_commit`、`xfull_spec` | 写入进度、处理进度与提交是三件事；观察只应该从提交与写入完成取值 |
| `HSLife.x_in_h1v6` | 旧模型的执行连同观察嵌入新模型：换更一般的执行语义不必重证旧结论 |
| `HSLife.h1v6_strictly_wider` | 证明的是**接收方类**严格扩展（存在满足新义务而不满足 `HSExec.XReader` 的接收方）。**没有**证明 SD 可观察轨迹的集合严格变大 |

## 12. 每轮必答的四个问题

1. **本轮实际证明了哪一项 HTTP 标准安全性质？** 动态执行语义下的请求边界一致性，条件换成了一条以完整报文消费为内容的提交义务：在写入任意切碎、读写任意交错、接收方带任意内部状态且可非确定的执行里，只要发送方合规、且接收方每次提交所消费的字节恰好构成一条完整规范请求并保留其后的剩余字节，每个可达状态都保持 SD 1.0 的结构完整性与读方互斥性（`y_boundary`、`ypi_boundary`、`hs_h1v6_no`）。这条义务是否由 RFC 保证仍是 OPEN（HS-O10）。
2. **距离最终 YES/NO 还剩哪些具体义务？** 第 11 节。执行模型一侧剩响应方向、Expect 与提前响应、升级与 CONNECT、交付与关闭竞争（HS-O3 余项、HS-O12）；规范对应一侧剩 HS-O6、HS-O9、HS-O10（已收窄）、HS-O13，以及观察忠实性的 HS-O5b、HS-O5c 余项。
3. **本轮是否发现 HTTP 形式化语义或 SD 1.0 需要修订？** 都不需要修订，一个字节都没有改。一点记录：HS-III-A 的 `PrefixStable` 不是错的，但比需要的强，而且它的规范依据不清楚；本轮用完整性义务替换之后，HS-III-A 的结论成了新结论的特例（`x_in_h1v6`），旧文件不必改动。
4. **本轮证明识别出了哪些能够被候选理论直接使用的协议语义事实？**
   - 完整请求前缀无关（`frames_prefix_unique`）：完整请求语言是前缀码，这是 HTTP/1.1 分帧规则的结构性事实，也是「每次消费一条完整请求 ⟹ 边界正确」的全部内容。
   - 同一段字节上的两条完整请求必然相等（`complete_prefix_eq`）：接收方不可能「切错位置却切出一条合法请求」。
   - 边界性质只依赖剩余字节分量（`RestStable`）：请求内容的不稳定不影响边界。
   - 提交是唯一产生读方观察的事件，写入完成是唯一产生写方观察的事件（`y_ends_only_commit`、`xfull_spec`）。
   - 增量处理可以与提交分开建模，而且不需要知道实现内部状态：处理步骤对边界结论完全透明（`y_inv_step` 的处理分支）。

## 13. 复现

```sh
nix develop --command dune build theories/HSLife.vo
nix develop --command bash scripts/check-hs.sh
```

`scripts/check-hs.sh` 检查三件事：七个 HS 文件不含 `Admitted` 与公理声明、导入白名单、以及每条结果 `Print Assumptions` 为空。

## 14. 交叉评审与整改（HS-F23–F27）

评审结论：有条件通过，完成 HS-F23–F27 后批准进入 HS-III-C。

| 编号 | 问题 | 整改 |
| --- | --- | --- |
| HS-F23（P0） | 把 `CommitsComplete` 简化成「只要完整请求到达后才提交」，弱于定义 | 第 0、1、11、12 节与 README、源码注释、TD 交付表统一改为「当接收方发生提交时，本次消费的字节必须恰好构成一条完整的规范请求，并且保留其后的剩余字节」，并写明它与「完整请求已到达」不等价 |
| HS-F24（P0） | 报告称 `BoundaryOn` 被 `CommitsComplete` 蕴含 | 第 8 节删除该声明，改为「本轮的证明不使用 `BoundaryOn` 作为直接前提」，并补上同输入域、同接收方表示下的受限版本 `commits_complete_boundary_on_arrivals` |
| HS-F25（P1） | 有状态接收方的覆盖范围需要限定 | 第 6 节说明 `YS_process` 不改变 `y_pos`、`y_ends`、`y_sent`，并把 HS-O11 拆成 a–d 四项，HS-O11d（增量消费与提交的对应）OPEN 并入 HS-O5 |
| HS-F26（P1） | 两条见证不能单独证明一般的生命周期忠实性；`y_ends_only_commit` 只有一个方向 | 第 5 节写明见证的范围；第 4 节补 `y_commit_ends`：每次提交恰好新增一条读方报文 |
| HS-F27（P1） | HS-O10 状态与 TD 交付说明 | 第 11 节 HS-O10 改为「已用基于完整报文消费的提交义务替代全局流式稳定性；该义务与 RFC 报文完整性、连接管理以及 SD 提交语义之间的对应仍需证明或审计」，并在 TD 交付表注明 `h1v6_strictly_wider` 只证明接收方类严格扩展，未证明 SD 可观察轨迹集合严格变大 |
