# HTTP 标准安全性 HS-IV-C1（HS101–HS110）：请求与响应的生命周期

HS-IV-B 把准入条件定在形式化协议关系上：接收方每次提交都必须是 `Spec.Req` 允许的一次解析。那个模型缺的是**生命周期**——没有响应事件，所以 RFC 9112 §9.3 的「读完正文或者关闭」只能在提交一侧表述（HS-F34），RFC 9110 §10.1.1 允许的「内容读完之前就发最终响应」根本没法表达。本轮把响应加进来。

本轮刻意**不预设事件顺序**：最终响应可以发生在它所答复的请求被提交之前（§10.1.1），临时响应可以在最终响应之前（§15.2）。协议确实要求、因而写进步骤前提的，是「响应按请求到达的顺序发出」（§9.3.2）与「每个请求至多一个最终响应」。

Rocq 文件是新增的 `theories/HSResp.v`（16 条结果）。HS 十二个文件<!-- hs-count: HSConn HSCons HSDomain HSExec HSLife HSMain HSProto HSRecv HSRel HSResp HSSend HSSpec = 339 -->共有 339 条定理、引理与推论。本轮证明没有引入额外公理，也没有未完成的证明。SD 1.0、`theories/Spec.v`、`theories/Grammar.v`、`theories/HSProto.v`、`theories/HSRel.v` 都没有修改；HS-Proto v1.0 的冻结清单未变。

## 0. 结论

1. **第三个二值结论也是 YES**（`hs_resp_no`，HS109）。把响应事件、临时响应、最终响应与连接复用加进执行模型之后，准入条件仍然只有「发送方规范 + 每次提交都是协议关系允许的解析」，安全定理照旧成立，没有附加安全条件。
2. **HS-F34 的那条限定变成了定理**（`l_reuse_body_read`，HS103、HS107）。HS-III-D 只能说「每次提交新请求之前，此前提交的请求都已完整逻辑消费」，因为模型里没有响应、没有复用决策。现在有了：**如果请求 i 已经收到最终响应，而连接上又提交了更后面的请求，那么请求 i 的字节（头部与正文）已经被完整逻辑消费**。§9.3 的另一支（关闭）在任何状态下都可用（`l_close_always`）。
3. **§10.1.1 的情形是可达的**（`l_final_before_commit`，HS102、HS104）：模型里存在一个可达状态，最终响应已经发出而被答复的请求还没有提交。所以本轮没有把「响应在提交之后」偷偷写进定义。
4. **响应不进入 SD 观察**（`lpi`、`lpi_resp_blind`，HS105）。生命周期状态的观察就是它投影掉响应字段之后的 H1-v8 观察；凡是投影相同的两个状态，观察相同。观察映射没有重新解释。
5. **两个模型互相对应**（`rreach_to_lreach`、`lreach_to_rreach`，HS106）：HS-IV-B 的每条执行都嵌入新模型，新模型的每条执行都投影回去，边界不变量因而直接迁移（`l_boundary`，HS107）。
6. **域非空且响应真的发出了**（`hs_resp_nonvacuous`，HS108）：两跳、每跳两条请求全部提交，请求 0 先收到一个临时响应、两条请求都收到最终响应（`l_fin = 2`、`l_prov = [0]`）。
7. **仍然欠着的**：模型不要求被答复的请求已经开始到达（没有头部解析事件），所以「答复下一个请求」在一个字节都没到的时候也允许（新登记 HS-O17）。Expect／100-continue、请求提前终止、关闭与写入竞争、CONNECT 与升级属于 HS-IV-C2。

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

一步就到：从初态直接发一个最终响应，此时 `l_ends = []`，被答复的请求一条都还没提交。这是本轮避免预设的直接证据。

## 4. HS103：持久化、复用与关闭义务

RFC 9112 §9.3 的义务有两支。两支在本模型里分别是：

**关闭那一支**（`l_close_always`）：

```coq
Lemma l_close_always ws R s : LStep ws R s LClose (… l_open := false …).
```

任何状态都可以关闭，没有前提（RFC 9112 §9.6：连接随时可以关闭）。

**读完那一支**（`l_reuse_body_read`）：

```coq
Theorem l_reuse_body_read ws R s :
  (forall x m rest, R x m rest -> RelRfc x m rest) -> Forall SpecSends ws ->
  LReach ws R s ->
  forall i, i < l_fin s -> S i <= length (l_ends s) -> xlen (S i) ws <= l_pos s.
```

读法：**请求 i 已经收到最终响应，而连接上又提交了第 i+1 条或更后面的请求（也就是把连接复用了），那么请求 i 的全部字节都已经被逻辑消费。** 证明只用两件事：边界不变量给出 `l_pos s = xlen (length (l_ends s)) ws`（提交位置恰好落在报文边界上），以及 `xlen` 对请求条数单调（`xlen_mono`）。

与 HS-F34 的对照：

| 说法 | HS-III-D | 本轮 |
| --- | --- | --- |
| 每次提交新请求之前，此前提交的请求已完整逻辑消费 | 已证 | 已证 |
| 响应已发出、连接被复用时，上一条请求已完整逻辑消费 | **无法表述**（无响应事件） | **已证**（`l_reuse_body_read`） |
| 关闭那一支可用 | 无法表述 | 已证（`l_close_always`） |
| §9.3 的完整生命周期义务已成定理 | 否 | **仍然否**：模型没有「服务器决定不再复用」的决策事件，也没有响应内容；上面两条是这条义务在本模型里的两个可表述分支 |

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

所以生命周期扩展**没有**改变请求方向的执行语义，只是在旁边加了记账与两个不改变字节位置的事件。这也是安全性质能直接迁移的原因。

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
| `LifeExec`（本轮） | 同上 | **加响应、临时响应、最终响应、复用与关闭** | YES | 无 | `HSResp.hs_resp_no` |
| 完整 HTTP/1.1 执行语义 | — | 还缺 Expect、提前终止、关闭竞争、CONNECT 与升级 | OPEN | 待确定 | — |

三个结论共用当前的请求方向观察约定与 SD 1.0 载体。

### 9.2 本轮用到的规范依据

| 条款 | 在模型里的体现 | 状态 |
| --- | --- | --- |
| RFC 9112 §9.3.2（响应按请求顺序发送） | `LFinal` 只能答复下标 `l_fin s` | 写进步骤前提 |
| RFC 9110 §15（每个请求一个最终响应） | `l_fin` 单调加一 | 写进步骤前提 |
| RFC 9110 §15.2（临时响应在最终响应之前） | `LProv` 不改 `l_fin`，且只发给下标 `l_fin s` | 写进步骤前提 |
| RFC 9110 §10.1.1（可在读完内容前发最终响应） | `l_fin s = length (l_ends s)` 允许 | **不**写成约束，而是证明这种状态可达 |
| RFC 9112 §9.3（读完正文或关闭） | `l_reuse_body_read` 与 `l_close_always` 两支 | 一支是定理，一支是永远可用的步骤 |
| RFC 9112 §9.6（连接随时可关闭） | `LS_close` 无前提 | 写进模型 |

条款内容按评审方的独立核对与既有人工审计清单记录；本轮没有独立抓取 RFC 原文（网络白名单限制）。

### 9.3 剩余义务

| 编号 | 义务 | 性质 |
| --- | --- | --- |
| HS-O17（本轮新增） | 模型不要求被答复的请求已经开始到达（没有头部解析事件），因此「答复下一个请求」在该请求一个字节都没到时也允许 | 执行模型覆盖 |
| HS-O3、HS-O12 余项 | 响应**内容**、Expect 与 100-continue 的完整语义、请求提前终止、关闭与写入竞争、CONNECT 与协议升级、不可靠交付 | 执行模型覆盖（HS-IV-C2） |
| HS-O15 | 分帧驱动的逻辑消费在扩展生命周期中的适用范围 | 建模决定 |
| HS-O9（收窄后） | `Spec.Profile` 这个参数化是否穷尽 RFC 的容错许可 | 覆盖义务 |
| HS-O16a | 字段值 SP 条数与 close 标志的对应 | 协议定义 vs 解析算法（残余） |
| HS-O5b、HS-O5c | 写方观察时机、提交点与真实接收方交付应用层的点 | 观察忠实性 |
| HS-O6、HS-O13 | `theories/Grammar.v` 与 RFC ABNF 一致；容错开关的条款理由 | 形式化翻译的可信度 |
| HS-O14 | 模型的逻辑消费位置与实现指针的对应 | 实现对应 |
| HS-O1 余项 | `RfcSends` 覆盖协议允许的全部发送行为 | 覆盖义务 |

**两种「无附加条件」照旧分开**：`ProtoExec`、`RelExec`、`LifeExec` 上不需要附加安全条件（已证明）；把域扩大到 HS-IV-C2 的那些机制之后仍然不需要（待证明）；不安全时需要哪些附加条件（待研究）。

### 9.4 下一阶段：HS-IV-C2

按评审的安排，剩余协议执行范围分项处理，每扩大一次执行域就直接尝试证明对应的安全命题：

| 编号 | 任务 |
| --- | --- |
| HS111 | Expect／100-continue 的完整语义：客户端等待与服务器提前拒绝对分帧的影响 |
| HS112 | 请求提前终止：服务器在读完之前答复并要求关闭时，剩余字节的归属 |
| HS113 | 关闭与写入的竞争：关闭与发送方仍在写入同时发生时的可达状态 |
| HS114 | CONNECT 与协议升级：退出 HTTP/1.1 分帧之后的字节归属 |
| HS115 | HS-O15 在扩展生命周期中的适用范围，以及 HS-O17 的处理（是否引入头部到达事件） |
| HS116 | 对扩展后的域重做安全命题，按 9.3 节的三行登记给出结论 |

## 10. 本轮没有做的事

- 没有建模响应**内容**：响应事件只有「发出了临时／最终响应」这一事实，没有状态码、字段或正文。
- 没有建模「服务器决定不再复用连接」这一决策事件，所以 §9.3 的完整生命周期义务仍不是定理（见第 4 节的对照表）。
- 没有把响应方向纳入 SD 观察，响应走私不在本轮范围内。
- 没有修改 SD 1.0、`theories/Spec.v`、`theories/Grammar.v`、`theories/HSProto.v`、`theories/HSRel.v`，HS-Proto v1.0 冻结清单未变。
- 没有回到解析函数做准入条件：接收方一侧仍是 HS-IV-B 的 `ProtoRel`。
- 没有研究最弱前提，也没有证明任何条件的必要性。
- 没有独立抓取 RFC 原文（网络白名单限制）。

## 11. 每轮必答的四个问题

1. **本轮实际证明了哪一项 HTTP 标准安全性质？** 在加入响应事件、临时响应、最终响应、连接复用与关闭之后的执行域上（准入条件仍只有「发送方规范 + 每次提交都是协议关系允许的解析」），每一跳的观察都保持 SD 1.0 的结构完整性与读方互斥性（`hs_resp_no`、`hs_resp_nonvacuous`）。另外证明了 §9.3 的复用分支：请求已答复且连接被复用时，该请求的字节已完整逻辑消费（`l_reuse_body_read`）。
2. **距离最终 YES/NO 还剩哪些具体义务？** 第 9.3 节的表。本轮关掉了 HS-F34 的一半限定（复用分支成为定理），新增 HS-O17；剩下的主体是 HS-IV-C2 的五项机制。
3. **本轮是否发现 HTTP 形式化语义或 SD 1.0 需要修订？** 都不需要修订，一个字节都没有改。一点记录：响应事件在投影下是原地步，这说明「请求方向的边界完整性」与「响应生命周期」在当前形式化里是可以分开证明的两件事——这一点本身值得记下，因为它意味着响应方向的安全性质必须另外立题，不会由本轮结论顺带得到。
4. **本轮证明识别出了哪些能够被候选理论直接使用的协议语义事实？**
   - 请求身份可以用「连接上的第 i 条提交」表示，响应顺序义务（§9.3.2）用同一个计数器就能编码（`l_fin`）。
   - 「答复先于提交」（§10.1.1）与「边界完整性」互不冲突：前者可达，后者照旧（`l_final_before_commit`、`hs_resp_no`）。
   - 连接复用蕴含上一条请求的完整逻辑消费，这一条只需要边界不变量与 `xlen` 单调性（`l_reuse_body_read`、`xlen_mono`）。
   - 响应记账对 SD 观察透明（`lpi_resp_blind`），所以请求方向的结论可以独立于响应方向复用。

## 12. 复现

```sh
nix develop --command dune build theories/HSResp.vo
nix develop --command bash scripts/check-hs.sh
```

`scripts/check-hs.sh` 检查四件事：十二个 HS 文件不含 `Admitted` 与公理声明、导入白名单、每条结果 `Print Assumptions` 为空，以及 HS-Proto v1.0 的冻结清单未变。
