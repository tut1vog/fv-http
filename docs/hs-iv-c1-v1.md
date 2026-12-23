# HTTP 标准安全性 HS-IV-C1（HS101–HS110）：请求与响应的生命周期

HS-IV-B 把准入条件定在形式化协议关系上：接收方每次提交都必须是 `Spec.Req` 允许的一次解析。那个模型缺的是**生命周期**——没有响应事件，所以 RFC 9112 §9.3 的「读完正文或者关闭」只能在提交一侧表述（HS-F34），RFC 9110 §10.1.1 允许的「内容读完之前就发最终响应」根本没法表达。本轮把响应加进来。

本轮刻意**不预设事件顺序**：最终响应可以发生在它所答复的请求被提交之前（§10.1.1），临时响应可以在最终响应之前（§15.2）。协议确实要求、因而写进步骤前提的，是「响应按请求到达的顺序发出」（§9.3.2）与「每个请求至多一个最终响应」。

Rocq 文件是新增的 `theories/HSResp.v`（21 条结果）。HS 十二个文件<!-- hs-count: HSConn HSCons HSDomain HSExec HSLife HSMain HSProto HSRecv HSRel HSResp HSSend HSSpec = 344 -->共有 344 条定理、引理与推论。本轮证明没有引入额外公理，也没有未完成的证明。SD 1.0、`theories/Spec.v`、`theories/Grammar.v`、`theories/HSProto.v`、`theories/HSRel.v` 都没有修改；HS-Proto v1.0 的冻结清单未变。

## 0. 结论

1. **第三个二值结论也是 YES**（`hs_resp_no`，HS109）。把响应事件、临时响应、最终响应与连接复用加进执行模型之后，准入条件仍然只有「发送方规范 + 每次提交都是协议关系允许的解析」，安全定理照旧成立，没有附加安全条件。
2. **响应事件进了模型，但还没有影响请求方向的执行行为**（HS-F49）。精确地说：（a）本轮增加了临时响应、最终响应事件及其顺序约束；（b）这些事件不改变任何请求方向的状态，请求一侧的步骤没有一条带响应前提；（c）尚未建立「由响应触发的请求处理状态变化」；（d）当前没有独立的连接复用决策事件。因此本轮的结论应当这样读：**在保持原有请求执行语义的条件下，加入当前定义的临时响应与最终响应事件，无需额外安全假设即可保持 SD 1.0 的请求边界安全性**。
3. **模型允许最终响应先于请求提交**（`l_final_before_commit`、`l_final_after_read`，HS102、HS104）：存在可达状态，最终响应已经发出而被答复的请求还没有提交。这说明本轮没有把「响应在提交之后」偷偷写进定义；但它**不等于** RFC 9110 §10.1.1 那种情形（方法、目标与完整头部都已收到）已经获得形式化证明——模型里没有头部解析事件，那个前提根本无法表述（HS-O17）。
4. **响应不进入 SD 观察**（`lpi`、`lpi_resp_blind`，HS105）。生命周期状态的观察就是它投影掉响应字段之后的 H1-v8 观察；凡是投影相同的两个状态，观察相同。观察映射没有重新解释。
5. **两个模型互相对应，观察集合相同**（`rreach_to_lreach`、`lreach_to_rreach`，HS106；`life_rel_same_obs`，HS-F50）：HS-IV-B 的每条执行都嵌入新模型，新模型的每条执行都投影回去，而且两边逐跳观察相同，边界不变量因而直接迁移（`l_boundary`，HS107）。这组对应就是「响应扩展是保守扩展」的精确形式。
6. **域非空且响应真的发出了**（`hs_resp_nonvacuous`，HS108）：两跳、每跳两条请求全部提交，请求 0 先收到一个临时响应、两条请求都收到最终响应（`l_fin = 2`、`l_prov = [0]`）。
7. **仍然欠着的**：模型不要求被答复的请求已经开始到达（没有头部解析事件），所以「答复下一个请求」在一个字节都没到的时候也允许（新登记 HS-O17）；RFC 9112 §9.3 的义务本身（读完内容或者关闭）也还不是定理，本轮只证明了两支各自**可用**（新登记 HS-O18）。Expect／100-continue、请求提前终止、关闭与写入竞争、CONNECT 与升级属于 HS-IV-C2。

## 1. HS101：响应事件与请求身份

状态在 H1-v8 的四个位置之上加两项记账：

```coq
Record lst := LS {
  l_sent : nat; l_deliv : nat; l_read : nat; l_pos : nat;
  l_ends : list nat; l_open : bool;
  l_prov : list nat;   (* 收到过临时响应的请求 *)
  l_fin : nat }.       (* 已收到最终响应的请求条数，按顺序 *)

Inductive LEv := LWrite (n) | LDeliver (n) | LRead (n)
  | LCommit (m : bytes) | LProv (i : nat) | LFinal (i : nat) | LAbort | LClose.
```

**请求身份**：连接上的第 i 条请求就是提交表 `l_ends` 的第 i 项所对应的那条。响应用这个下标指名它答复的请求。`l_fin s` 同时是「已答复条数」与「下一条要答复的请求的下标」——这一条就把 §9.3.2 的顺序要求编进了状态，不需要额外的顺序公理。

两条响应步骤的前提都是 `l_fin s <= length (l_ends s)`：

- `l_fin s < length (l_ends s)`：答复一条**已提交**的请求；
- `l_fin s = length (l_ends s)`：答复**正在接收**的那一条——这正是 RFC 9110 §10.1.1 允许的情形。

```coq
| LS_prov s : l_open s = true -> l_fin s <= length (l_ends s) ->
    LStep ws R s (LProv (l_fin s)) (… l_prov := l_prov s ++ [l_fin s] …)
| LS_final s : l_open s = true -> l_fin s <= length (l_ends s) ->
    LStep ws R s (LFinal (l_fin s)) (… l_fin := S (l_fin s) …)
```

接收方一侧的准入条件原样沿用 HS-IV-B 的 `HSRel.ProtoRel`，提交步骤的前提仍是 `R (lbuf ws s) m rest`。本轮没有回到解析函数。

## 2. HS102：临时响应、最终响应与请求处理完成

| 概念 | 模型里的表示 | RFC 依据（按既有审计清单，未独立抓取原文） |
| --- | --- | --- |
| 临时响应（1xx） | `LProv i`，记进 `l_prov` | RFC 9110 §15.2：临时响应可以在最终响应之前发出，并且不终止交换 |
| 最终响应 | `LFinal i`，使 `l_fin` 加一 | RFC 9110 §15：每个请求一个最终响应 |
| 请求处理完成 | `i < l_fin s` | 最终响应发出即视为该请求的答复完成 |
| 响应顺序 | `LFinal` 只能答复下标 `l_fin s` | RFC 9112 §9.3.2：响应按请求接收顺序发送 |
| 答复先于提交 | `l_fin s = length (l_ends s)` 允许 | RFC 9110 §10.1.1：可以在读完内容前发最终响应 |

要点：**临时响应不计作处理完成**——`l_prov` 与 `l_fin` 是两件事，`LProv` 不改 `l_fin`。而且 `LProv` 只会发给「当前正在答复的那条请求」（下标 `l_fin s`），所以临时响应不会越过最终响应的进度（`l_resp_scope`）。

## 3. HS104：RFC 允许的事件顺序

不变量（`l_resp_ord`，对任意关系 `R` 成立，不需要协议条件）：

$$\mathrm{l\_fin}(s) \le 1 + |\mathrm{l\_ends}(s)|,\qquad
\forall i \in \mathrm{l\_prov}(s),\; i \le \mathrm{l\_fin}(s) \;\land\; i \le |\mathrm{l\_ends}(s)|.$$

推论（`l_resp_scope`，HS101、HS102）：

- 每条已答复的请求下标都 `≤ length (l_ends s)`：响应只会指向已提交的请求或正在接收的那一条，不会指向更后面的；
- 每条收到过临时响应的请求下标都 `≤ l_fin s`：临时响应不越过最终响应的进度。

而**没有**被写进去的顺序约束：响应必须在提交之后。`l_final_before_commit` 明确给出反例式的见证——

```coq
Theorem l_final_before_commit ws R : LReach ws R (LS 0 0 0 0 [] true [] 1).
```

一步就到：从初态直接发一个最终响应，此时 `l_ends = []`，被答复的请求一条都还没提交。

**这个见证能说明什么、不能说明什么**（HS-F47）。它说明的是：模型允许最终响应先于请求提交，所以「响应在提交之后」没有被偷偷写进定义。它**不能**说明 §10.1.1 的情形已经获得可达性证明——见证里写入、交付、读取、提交全是 0，`ws` 为空时它同样成立，也就是说一个字节都没到的时候就答复了，而 §10.1.1 讲的是方法、目标与完整头部都已收到之后提前答复。把字节推进一些可以更靠近一点：

```coq
Theorem l_final_after_read ws R :
  LReach ws R (LS (length (xs ws)) (length (xs ws)) (length (xs ws)) 0 [] true [] 1).
```

整条流已写入、已交付、已物理读取，一条都没提交，这时发最终响应。字节确实在那里了；缺的仍然是「头部已被解析」这个事件（HS-O17）。另外要说明：第 8 节非空性见证里的 `ls_full_reach` 是**两条请求都提交之后**才追加响应事件的，所以它也没有覆盖真正的提前响应生命周期。

## 4. HS103：持久化、复用与关闭义务

RFC 9112 §9.3 的义务有两支：读完请求内容，或者关闭连接。本模型里这两支各自**可用**，但**义务本身不是定理**。

**关闭那一支**（`l_close_available`）：

```coq
Lemma l_close_available ws R s : LStep ws R s LClose (… l_open := false …).
```

任何状态都可以关闭，没有前提（RFC 9112 §9.6：连接随时可以关闭）。按 HS-F48：这是**关闭动作的可用性**，即 `∀s, ∃s', s -LClose→ s'`；它不是 §9.3 的关闭**义务**（在某种情形下必须关闭）。两者是不同的命题，后者本轮没有证明。

**消费那一支**（`l_committed_consumed`）：

```coq
Theorem l_committed_consumed ws R s :
  (forall x m rest, R x m rest -> RelRfc x m rest) -> Forall SpecSends ws ->
  LReach ws R s ->
  forall i, S i <= length (l_ends s) -> xlen (S i) ws <= l_pos s.
```

读法：**凡是已经提交的请求，其全部字节（头部与正文）都已被逻辑消费。** 证明只用两件事：边界不变量给出 `l_pos s = xlen (length (l_ends s)) ws`，以及 `xlen` 对请求条数单调（`xlen_mono`）。

HS-F46 指出的两件事，这里都照改了。第一，索引条件原来写成 `S i <= length (l_ends s)`，而要表示「请求 i 之后连接上还提交过请求」应当是 `S (S i) <= length (l_ends s)`（即 `i + 2 ≤ |ends|`）。第二，原来的陈述带着 `i < l_fin s`（请求 i 已被答复）这个前提，但证明开头 `intros HP Hws HR i _ Li` 把它直接丢掉了——也就是说证到的其实是上面这条**与响应无关**的更强命题。所以现在把它按真实内容陈述，另外把带复用读法的那条写成推论，并且明说它同样不依赖响应前提：

```coq
Corollary l_consumed_before_next ws R s :
  … -> forall i, i < l_fin s -> S (S i) <= length (l_ends s) -> xlen (S i) ws <= l_pos s.
```

与 HS-F34 的对照（修订后）：

| 说法 | HS-III-D | 本轮 |
| --- | --- | --- |
| 每次提交新请求之前，此前提交的请求已完整逻辑消费 | 已证 | 已证（`l_committed_consumed`） |
| 响应已发出、连接被复用时，上一条请求已完整逻辑消费 | 无法表述（无响应事件） | 可表述且成立（`l_consumed_before_next`），但**证明不用响应前提**，所以它是边界不变量的推论，不是复用义务的证明 |
| 关闭那一支可用 | 无法表述 | 已证（`l_close_available`），但只是动作可用性 |
| §9.3 的完整生命周期义务已成定理 | 否 | **否**（HS-O18）。模型没有「服务器决定不再复用连接」的决策事件，没有响应内容，也没有请求方向会因为响应而改变的步骤；真正用到响应与复用决策的证明留给 HS-IV-C2 |

**撤回**：本报告先前版本（以及入口文档的对应段落）说「HS-F34 的生命周期问题已解决一半」，这个说法按 HS-F46 撤回。本轮在这一项上的实际进展是：响应事件已经进入模型，使得这条义务**可以表述**；它尚未被证明。

## 5. HS105：生命周期扩展后的 SD 观察映射

```coq
Definition lpi (ws : list bytes) (s : lst) : hop nat := cpi ws (c_of_l s).
Lemma lpi_resp_blind ws s s' : c_of_l s = c_of_l s' -> lpi ws s = lpi ws s'.
```

`c_of_l` 丢掉 `l_prov` 与 `l_fin`，观察就是 H1-v8 的那个 `HSCons.cpi`。`lpi_resp_blind` 是「响应不进入 `ChainSmuggling` 的观察」这句话的精确形式：观察只是投影后状态的函数。按 HS-F44 的规矩，这里也说清楚观察读的是什么——写方锚点与足迹、读方累计提交终点，不含方法，更不含响应。

**这既是优点也是限定**：响应方向的安全性质（例如响应与请求的配对是否可能错位）不在本轮的观察范围内，本轮证明的仍然是请求方向的边界完整性。响应走私（response smuggling）需要 SD 一侧先有对应的载体，那是另一件事。

## 6. HS106：与 HS-IV-B 模型的双向对应

| 定理 | 内容 |
| --- | --- |
| `rreach_to_lreach` | `RReach ws R s → LReach ws R (l_of_c s)`：HS-IV-B 的每条执行都嵌入新模型（响应记账取空） |
| `lreach_to_rreach` | `LReach ws R s → RReach ws R (c_of_l s)`：新模型的每条执行投影回 HS-IV-B；两个响应事件在投影下是**原地步**（状态不动） |
| `lbuf_c` | 待处理缓冲区在投影下不变（`reflexivity`） |
| `life_in_rel`、`rel_in_life`、`life_rel_same_obs`（HS-F50） | 执行级双向对应：每条 `LifeExec` 执行有一条跳数相同、逐跳观察相同的 `RelExec` 执行，反之亦然。即 $\mathcal{O}_{\mathrm{LifeExec}} = \mathcal{O}_{\mathrm{RelExec}}$ |

所以生命周期扩展**没有**改变请求方向的执行语义，只是在旁边加了记账与两个不改变字节位置的事件。这也是安全性质能直接迁移的原因，以及为什么本轮的实质内容是**响应扩展的保守性**，而不是新的安全性质（HS-F49）。

## 7. HS107：既有边界不变量直接迁移

```coq
Theorem l_boundary ws R s :
  (forall x m rest, R x m rest -> RelRfc x m rest) -> Forall SpecSends ws ->
  LReach ws R s ->
    l_ends s = firstn (length (l_ends s)) (xc ws) /\
    l_pos s = xlen (length (l_ends s)) ws /\
    length (l_ends s) <= length ws.
```

证明路径：`lreach_to_rreach` → `HSRel.rreach_mono`（放大到 `RelRfc`）→ `HSRel.rel_in_proto`（落回 HS-IV-A 的冻结域）→ `HSCons.c_boundary`。与 HS-F45 的读法一致：剩余字节稳定性只用在代表函数 `be_spec lenient_req` 上。

## 8. HS108、HS109：非空性与第三个二值结论

**非空（HS108）**：`hs_resp_nonvacuous` 给出 `ls_full`——两跳、每跳两条请求全部提交，`l_prov = [0]`（请求 0 收到过临时响应）、`l_fin = 2`（两条都已最终答复），观察每跳两条读方报文且无走私。响应事件在见证里真的发生过，不是形式上挂着。

**安全定理（HS109）**：

```coq
Theorem hs_resp_no : HSNo LifeExec le_n lobs.
Corollary hs_resp_not_yes : ~ HSYes LifeExec le_n lobs.
```

域定义：

```coq
Definition LifeExec (t : lexec) : Prop :=
  forall k, k <= le_n t ->
    Forall SpecSends (le_ws t k) /\ ProtoRel (le_R t k) /\
    LReach (le_ws t k) (le_R t k) (le_st t k).
```

准入条件里没有任何安全谓词，也没有任何关于响应时机的安全假设。

$$\boxed{\;\mathrm{SpecSends}\;\land\;\mathrm{ProtoRel}\;\land\;\mathrm{LReach}\;\Longrightarrow\;\neg\mathrm{ChainSmuggling}\;}$$

## 9. HS110：三个二值结论、规范依据与剩余条件

### 9.1 三个结论

| 域 | 接收方准入 | 生命周期 | 无走私？ | 附加安全条件 | 定理 |
| --- | --- | --- | --- | --- | --- |
| `ProtoExec`（HS-IV-A） | 形式化解析函数族 | 只有请求方向 | YES | 无 | `HSProto.hs_proto_no` |
| `RelExec`（HS-IV-B） | 协议接受关系的任意子关系 | 只有请求方向 | YES | 无 | `HSRel.hs_rel_no` |
| `LifeExec`（本轮） | 同上 | **加临时响应、最终响应事件及其顺序约束**（请求方向语义不变） | YES | 无 | `HSResp.hs_resp_no` |
| 完整 HTTP/1.1 执行语义 | — | 还缺头部阶段、复用决策、Expect、提前终止、关闭竞争、CONNECT 与升级 | OPEN | 待确定 | — |

三个结论共用当前的请求方向观察约定与 SD 1.0 载体。第三行要按 HS-F49 的口径读：本轮新增的是响应事件及其顺序约束，这些事件不改变请求方向的状态，也没有「响应触发请求处理状态变化」的事件和独立的复用决策事件；所以结论是「在保持原有请求执行语义的条件下，加入当前定义的临时响应与最终响应事件，无需额外安全假设即可保持 SD 1.0 的请求边界安全性」。

### 9.2 本轮用到的规范依据

| 条款 | 在模型里的体现 | 状态 |
| --- | --- | --- |
| RFC 9112 §9.3.2（响应按请求顺序发送） | `LFinal` 只能答复下标 `l_fin s` | 写进步骤前提 |
| RFC 9110 §15（每个请求一个最终响应） | `l_fin` 单调加一 | 写进步骤前提 |
| RFC 9110 §15.2（临时响应在最终响应之前） | `LProv` 不改 `l_fin`，且只发给下标 `l_fin s` | 写进步骤前提 |
| RFC 9110 §10.1.1（可在读完内容前发最终响应） | `l_fin s = length (l_ends s)` 允许 | **不**写成约束；证明了「最终响应先于提交」可达，但 §10.1.1 自己的前置条件（方法、目标、完整头部已收到）尚无法表述 |
| RFC 9112 §9.3（读完正文或关闭） | 两支各自可用：`l_committed_consumed`（已提交请求的消费完整性）、`l_close_available`（关闭动作可用） | **义务本身不是定理**（HS-O18） |
| RFC 9112 §9.6（连接随时可关闭） | `LS_close` 无前提 | 写进模型 |

条款内容按评审方的独立核对与既有人工审计清单记录；本轮没有独立抓取 RFC 原文（网络白名单限制）。

### 9.3 剩余义务

| 编号 | 义务 | 性质 |
| --- | --- | --- |
| HS-O17（本轮新增） | 模型不要求被答复的请求已经开始到达（没有头部解析事件），因此「答复下一个请求」在该请求一个字节都没到时也允许；RFC 9110 §10.1.1 的提前响应情形也因此无法表述 | 执行模型覆盖 |
| HS-O18（本轮新增） | RFC 9112 §9.3 的义务（读完请求内容或者关闭连接）本身不是定理。模型里没有连接复用决策事件，也没有任何请求方向的步骤以响应为前提，所以「答复之后若继续复用则必须已读完内容」无法作为用到响应前提的定理给出 | 执行模型覆盖（HS-IV-C2） |
| HS-O3、HS-O12 余项 | 响应**内容**、Expect 与 100-continue 的完整语义、请求提前终止、关闭与写入竞争、CONNECT 与协议升级、不可靠交付 | 执行模型覆盖（HS-IV-C2） |
| HS-O15 | 分帧驱动的逻辑消费在扩展生命周期中的适用范围 | 建模决定 |
| HS-O9（收窄后） | `Spec.Profile` 这个参数化是否穷尽 RFC 的容错许可 | 覆盖义务 |
| HS-O16a | 字段值 SP 条数与 close 标志的对应 | 协议定义 vs 解析算法（残余） |
| HS-O5b、HS-O5c | 写方观察时机、提交点与真实接收方交付应用层的点 | 观察忠实性 |
| HS-O6、HS-O13 | `theories/Grammar.v` 与 RFC ABNF 一致；容错开关的条款理由 | 形式化翻译的可信度 |
| HS-O14 | 模型的逻辑消费位置与实现指针的对应 | 实现对应 |
| HS-O1 余项 | `RfcSends` 覆盖协议允许的全部发送行为 | 覆盖义务 |

**两种「无附加条件」照旧分开**：`ProtoExec`、`RelExec`、`LifeExec` 上不需要附加安全条件（已证明）；把域扩大到 HS-IV-C2 的那些机制之后仍然不需要（待证明）；不安全时需要哪些附加条件（待研究）。

### 9.4 下一阶段：HS-IV-C2（HS111–HS120）

按评审重排后的安排。本阶段的要害是让响应与复用**真正影响请求方向的执行行为**，而不是再加一层保守扩展；CONNECT 与协议升级留到 HS-IV-C3。

| 编号 | 任务 |
| --- | --- |
| HS111 | 请求头部完成阶段：引入「头部已解析」事件，关掉 HS-O17 |
| HS112 | 响应与请求身份的对应：在有头部阶段之后重新定义响应指向哪一条请求 |
| HS113 | 临时响应、最终响应与请求生命周期的规范顺序关系 |
| HS114 | 「继续使用连接／关闭连接」的显式决策语义 |
| HS115 | RFC 9112 §9.3 持久化义务的表述与证明（HS-O18） |
| HS116 | Expect／100-continue 与提前响应语义 |
| HS117 | 发送、交付与关闭的生命周期对应 |
| HS118 | HS-O15 与 SD 观察在扩展域上的忠实性 |
| HS119 | 第四个二值结论：扩展域上是否仍然无走私；若为 NO，给出可恢复安全性的附加规范条件 |
| HS120 | 阶段汇总与剩余义务重排 |

本阶段的约束（评审给定）：不预先要求所有响应都发生在完整请求提交之后；不把接收方边界正确性直接当作协议准入条件；不通过排除 RFC 允许的执行来取得安全结论；不预设新增执行域一定可以投影回 `RelExec`；继续区分协议定义、可证明性质与额外安全条件。

## 10. 本轮没有做的事

- 没有建模响应**内容**：响应事件只有「发出了临时／最终响应」这一事实，没有状态码、字段或正文。
- 没有建模「服务器决定不再复用连接」这一决策事件，所以 §9.3 的义务仍不是定理（HS-O18，见第 4 节的对照表）。
- 没有让响应影响请求方向的执行：请求一侧的步骤没有一条带响应前提，也没有「响应触发请求处理状态变化」的事件（HS-F49）。
- 没有证明 RFC 9110 §10.1.1 意义上的提前响应执行可达（缺头部解析事件，HS-O17）。
- 没有把响应方向纳入 SD 观察，响应走私不在本轮范围内。
- 没有修改 SD 1.0、`theories/Spec.v`、`theories/Grammar.v`、`theories/HSProto.v`、`theories/HSRel.v`，HS-Proto v1.0 冻结清单未变。
- 没有回到解析函数做准入条件：接收方一侧仍是 HS-IV-B 的 `ProtoRel`。
- 没有研究最弱前提，也没有证明任何条件的必要性。
- 没有独立抓取 RFC 原文（网络白名单限制）。

## 11. 每轮必答的四个问题

1. **本轮实际证明了哪一项 HTTP 标准安全性质？** 在保持原有请求执行语义的条件下，加入当前定义的临时响应与最终响应事件及其顺序约束，准入条件仍只有「发送方规范 + 每次提交都是协议关系允许的解析」，每一跳的观察仍保持 SD 1.0 的结构完整性与读方互斥性（`hs_resp_no`、`hs_resp_nonvacuous`）。也就是响应扩展的**保守性**：两个域的观察集合相同（`life_rel_same_obs`）。另外证明了已提交请求的消费完整性（`l_committed_consumed`），这一条不依赖响应。
2. **距离最终 YES/NO 还剩哪些具体义务？** 第 9.3 节的表。本轮新增 HS-O17 与 HS-O18；HS-F34 的生命周期问题**没有**被解决一半，它现在只是变得可以表述。剩下的主体是 HS-IV-C2 的十项任务。
3. **本轮是否发现 HTTP 形式化语义或 SD 1.0 需要修订？** 都不需要修订，一个字节都没有改。一点记录：响应事件在投影下是原地步，这说明「请求方向的边界完整性」与「响应生命周期」在当前形式化里是可以分开证明的两件事——这一点本身值得记下，因为它意味着响应方向的安全性质必须另外立题，不会由本轮结论顺带得到。
4. **本轮证明识别出了哪些能够被候选理论直接使用的协议语义事实？**
   - 请求身份可以用「连接上的第 i 条提交」表示，响应顺序义务（§9.3.2）用同一个计数器就能编码（`l_fin`）。
   - 「答复先于提交」（§10.1.1）与「边界完整性」互不冲突：前者可达，后者照旧（`l_final_before_commit`、`hs_resp_no`）。
   - 已提交请求的字节必然已被完整逻辑消费，这一条只需要边界不变量与 `xlen` 单调性，与响应无关（`l_committed_consumed`、`xlen_mono`）。换句话说，在当前模型里，复用是否安全不取决于「是否读完了内容」，而取决于**有没有办法不读完就继续提交**——这正是 HS-IV-C2 要加的那个决策事件。
   - 响应记账对 SD 观察透明（`lpi_resp_blind`），所以请求方向的结论可以独立于响应方向复用。

## 12. 复现

```sh
nix develop --command dune build theories/HSResp.vo
nix develop --command bash scripts/check-hs.sh
```

`scripts/check-hs.sh` 检查四件事：十二个 HS 文件不含 `Admitted` 与公理声明、导入白名单、每条结果 `Print Assumptions` 为空，以及 HS-Proto v1.0 的冻结清单未变。

## 13. 本轮整改（HS-F46–HS-F50）

| 编号 | 评审意见 | 处理 |
| --- | --- | --- |
| HS-F46（P0） | `l_reuse_body_read` 索引条件不准确，且证明丢掉了 `i < l_fin s`，实为与响应无关的命题；不得登记「HS-F34 已解决一半」 | 定理改名 `l_committed_consumed` 并按真实内容陈述（无响应前提）；复用读法写成推论 `l_consumed_before_next`，索引改为 `S (S i) <= length (l_ends s)`，并注明其证明同样不用响应前提；第 4 节重写对照表并明确撤回「已解决一半」；入口文档同步 |
| HS-F47（P0） | `l_final_before_commit` 见证太弱，不能说 §10.1.1 情形已获可达性证明 | 第 0、3 节改为「模型允许最终响应先于请求提交」；明确满足 §10.1.1 前置条件的提前响应执行尚未形式化；新增 `l_final_after_read`（整条流已读取、尚未提交时答复）作为更靠近的见证，并说明仍缺头部解析事件；注明 `ls_full_reach` 是两条请求都提交之后才追加响应事件 |
| HS-F48（P1） | `l_close_always` 只是关闭动作可用，不是 §9.3 的关闭义务 | 改名 `l_close_available`，第 4 节与注释按「动作可用性」定位，生命周期义务登记为 HS-O18（OPEN） |
| HS-F49 | 报告与 README 须精确描述新增执行行为 | 第 0.2 条按（a）(b)(c)(d) 四点写明，并采用评审建议的结论表述；§9.1 表第三行、第 10 节、入口文档同步 |
| HS-F50 | 增加执行级双向观察对应 | 新增 `rexec_of_life`、`lexec_of_rel`、`life_in_rel`、`rel_in_life`、`life_rel_same_obs`：$\mathcal{O}_{\mathrm{LifeExec}} = \mathcal{O}_{\mathrm{RelExec}}$，跳数与逐跳观察都相同。可直接交付 SC |
