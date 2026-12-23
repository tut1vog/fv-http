# HTTP 标准安全性 HS-IV-B（HS91–HS100）：形式化协议关系允许哪些接收方？

HS-IV-A 冻结的执行域 `HSProto.ProtoExec` 里，接收方族是**解析函数**族：`ProtoRecv be := ∃q, ws_colon q = false ∧ be = ReqFwd.be_spec q`，而 `be_spec q` 是对解析算法 `Exec.spec q` 的投影（HS-F38）。形式化协议本身却是一条**关系** `Spec.Req`。本轮问：只用这条关系当准入条件，能接收方能做什么，安全结论还成立吗？

Rocq 文件是新增的 `theories/HSRel.v`（25 条结果）。HS 十一个文件<!-- hs-count: HSConn HSCons HSDomain HSExec HSLife HSMain HSProto HSRecv HSRel HSSend HSSpec = 323 -->共有 323 条定理、引理与推论。本轮证明没有引入额外公理，也没有未完成的证明（`scripts/check-hs.sh` 对每条逐一 `Print Assumptions`）。SD 1.0、`theories/Spec.v`、`theories/Grammar.v`、`theories/HSProto.v` 都没有修改；HS-Proto v1.0 的冻结清单（`scripts/hs-freeze.py --check`）未变。

## 0. 结论

1. **准入条件里只剩那条关系**（`ProtoRel`，HS94）：接收方每次提交都必须是形式化协议关系允许的一次解析——`RelRfc x m rest`，即存在某个 `ws_colon` 为假的 `Spec.Profile`，它在输入 `x` 上分帧出一条请求、方法是 `m`、剩下 `rest`。定义里没有 `BoundaryOn`、没有 `RfcFramesOn`、没有 `RestStable`，也不要求接收方是函数、确定的或无状态的：`RelRfc` 是关系，接收方每次提交都可以换一个 profile 的许可。
2. **关系与解析函数在「方法 + 边界」上完全一致**（`rel_of_iff`、`rel_rfc_iff`，HS91–HS93）。`Main.spec_accept`（无前提）与 `Main.spec_complete`（无前提，**剩余字节相同**）给出逐点等价：「关系允许这个方法与这个边界」⟺「解析函数返回它们」。这比安全结论需要的还多一点：SD 观察 `HSCons.cpi` 读的是写方锚点与累计提交终点，**方法并不进入 `ChainSmuggling` 的观察**（HS-F44，层次见第 3.1 节）。两者的差别只在字段值里 SP 的条数（`SpRun.req_sim`）与 close 标志。**HS-O16 就此得到回答**（残余见第 8 节）。
3. **边界由关系自己定死**（`rel_rfc_unique`，HS93）：任意两个 profile 的两次接受，方法相同、剩余字节相同。这条由 `Ambiguity.req_unique` 推出，不经过解析函数。所以把接收方从「一个 profile 的解析函数」放大到「任意 RFC 许可的解析、每次提交现选」，在分帧维度上**没有增加任何行为**。
4. **H1-v8 的分帧义务在这里是推论**（`rel_rfc_boundary`，HS97）：在合规写入上，关系的任何一次接受都停在报文末尾。它是结论，不是准入条件。
5. **两个域的观察集合相等**（`proto_exec_in_rel`、`rel_exec_in_proto`、`proto_rel_same_obs`、`robs_rexec_of`，HS96、HS98、HS-F42）：每条冻结域的执行有一条观察逐跳相同的关系域执行，反之亦然，链长也相同。观察映射仍是 `HSCons.cpi`，一个字节都没有重新解释。**把接收方从固定函数族放大到「逐次选择协议许可解析」的关系族，在当前 SD 观察上没有产生任何新的边界行为。**
6. **关系域上的安全定理成立，仍然没有附加安全条件**（`hs_rel_no`，HS99）。域非空，且见证里的接收方就是整条关系、不是函数（`hs_rel_nonvacuous`）。
7. **模型照旧不预设结论**（`rel_excludes_be_half`、`rel_model_permits_violation`，HS95）：每五字节切一刀的接收方照样装得进 `RStep`，它被挡在外面的原因是准入条件，而挡住它的那一步正是第 4 条的推论。

一句话：**第二个二值结论也是 YES**——形式化协议关系（限 `ws_colon` 为假的 profile 族、限本模型的生命周期）不允许 SD 1.0 意义下的请求走私，证明不需要任何附加安全条件。

## 1. HS91：`Spec.Req`、`Allowed`、`Exec.spec`、`be_spec` 的准确关系

| 对象 | 类型 | 是什么 |
| --- | --- | --- |
| `Spec.Req p x r rest close` | 关系 | 形式化协议：在容错开关 `p` 下，字节 `x` 分帧出请求 `r`，剩下 `rest`，close 标志为 `close` |
| `HSDomain.Allowed x o` | 关系 | HS-I 用的读方关系，覆盖接受、拒绝与等待三种判定 |
| `Exec.spec p x` | 函数 | 解析算法：`exec_fuel p (S |x|) x` 的结果分情况（`Ok` → `OAccept`、`Err` → `OReject`、`More`／`OutOfFuel` → `ONeedMore`） |
| `ReqFwd.be_spec q` | 函数 | 对 `Exec.spec q` 的投影：接受时给出（方法、目标、正文、剩余），否则 `None` |

本轮把「接收方可以提交什么」抽成一条只含方法与剩余字节的关系（这两项里，SD 观察实际只用到剩余字节，见第 3.1 节）：

```coq
Definition rrel := bytes -> bytes -> bytes -> Prop.          (* 输入、提交的方法、剩余 *)
Definition RelOf (q : Profile) : rrel :=
  fun x m rest => exists r close, Req q x r rest close /\ m = req_method r.
Definition RelRfc : rrel :=
  fun x m rest => exists q, ws_colon q = false /\ RelOf q x m rest.
Definition rel_of_backend (be : backend) : rrel :=
  fun x m rest => exists t b, be x = Some (m, t, b, rest).
```

三条等价（`rel_of_sound`、`rel_of_complete`、`rel_of_iff`、`rel_rfc_iff`）：

$$\mathrm{RelOf}(q) \;=\; \mathrm{rel\_of\_backend}(\mathrm{be\_spec}\ q),\qquad
\mathrm{RelRfc} \;=\; \mathrm{rel\_of\_backend}(\mathrm{be\_spec}\ \mathrm{lenient\_req}).$$

第二条用 `Mono.Req_mono` 把任意 `ws_colon` 为假的 profile 抬到 `Spec.lenient_req`，再用第一条。

## 2. HS92：soundness 与 completeness 的量化范围与前提

| 定理 | 陈述 | 量化范围 | 前提 |
| --- | --- | --- | --- |
| `Main.spec_accept` | `spec p x = OAccept r rest close → Req p x r rest close` | **任意** profile、**任意**输入 | 无 |
| `Main.spec_complete` | `Req p x r rest close → ∃r' close', spec p x = OAccept r' rest close' ∧ req_sim r r'` | **任意** profile、任意输入 | 无；**剩余字节 `rest` 相同** |
| `Main.spec_sound` | `ws_colon p = false → Allowed x (spec p x)` | 任意输入 | `ws_colon p = false`（RFC 9112 §5.1 要求服务器拒绝字段名与冒号间的空白） |
| `Mono.Req_mono` | `profile_le p q → Req p … → Req q …` | 任意两个 profile | `profile_le p q` |
| `Ambiguity.req_unique` | `Req p x r₁ rest₁ c₁ → Req q x r₂ rest₂ c₂ → req_sim r₁ r₂ ∧ rest₁ = rest₂` | **任意两个** profile | 无 |

两条关键观察：

- `spec_accept` 与 `spec_complete` **都没有前提**，`spec_complete` 还给出**同一个** `rest`。所以第 1 节的等价是无条件的，不是「在某些合规输入上」才成立。
- `req_sim` 保持方法、目标、版本与正文完全相等，只在字段值里 SP 的条数上放松（`SpRun.req_sim`：obs-fold 展开成几个 SP 由接收方选，语义读到的东西不依赖这个选择）。观察 `HSCons.cpi` 读的是提交位置与方法，所以这个差别在本模型里不可见。

## 3. HS93：规范关系允许的行为 vs 解析函数选择的行为

| 维度 | 关系允许的 | 解析函数选的 | 差别 |
| --- | --- | --- | --- |
| 边界（剩余字节） | 唯一 | 同一个 | **无**（`spec_complete` 同 `rest`；`req_unique` 跨 profile 唯一） |
| 方法、目标、版本、正文 | 唯一 | 同一个 | **无**（`req_sim` 保持相等） |
| 字段值里的 SP 条数 | 多种 | 一种 | 有，观察读不到（`req_sim`） |
| close 标志 | 可以为真 | 一个具体值 | 有，本模型不读（关闭与中止是独立事件，不受关系约束） |
| 是否接受 | 由 profile 决定 | 同一个 profile 同一结果 | 无 |

`rel_rfc_unique` 是本节的核心，而且它的证明里没有解析函数：

```coq
Theorem rel_rfc_unique x m1 rest1 m2 rest2 :
  RelRfc x m1 rest1 -> RelRfc x m2 rest2 -> m1 = m2 /\ rest1 = rest2.
```

### 3.1 三个层次保留的信息（HS-F44）

| 层次 | 保留的信息 |
| --- | --- |
| `Spec.Req p x r rest close` | 完整请求结构（方法、目标、版本、字段、正文、trailer）、剩余字节、close 标志 |
| `RelRfc x m rest` | 方法、剩余字节 |
| `HSCons.cpi`／`HSRel.robs`（SD 观察） | 写方锚点与足迹、读方累计提交终点；**方法不在其中** |

所以第 1–3 节证明的等价**强于**安全结论需要的那一点：`req_sim` 给出的方法、目标、正文一致性是额外的辅助结果，边界结论只用到剩余字节这一维。报告里凡是写「观察读到的数据」的地方，含义都是「`RelRfc` 这一层的数据」，不是 SD 观察本身。

读法：**形式化协议关系在「提交的方法」与「边界」这两个维度上已经是函数**。把接收方从「固定一个 profile 的解析函数」放大到「每次提交可以用任意 `ws_colon` 为假的 profile 的许可」，并不会多出任何一种分帧行为。这正面回答了评审的问题「现有形式化协议关系能够独立表达哪些接收行为」：在分帧维度上，和 HS-IV-A 的那一族完全一样；多出来的自由度只在字段值的 SP 条数与 close 标志上。

## 4. HS94：基于协议关系的接收方执行语义

状态与事件沿用 H1-v8（`HSCons.cst`、`HSCons.CEv`：已写、已交付、已物理读取、已逻辑消费、提交位置表、连接开关），只换提交规则：

```coq
| RS_commit s m rest :
    c_open s = true -> R (cbuf ws s) m rest ->
    RStep ws R s (CCommit m)
      (CS (c_sent s) (c_deliv s) (c_read s)
          (c_pos s + (length (cbuf ws s) - length rest))
          (c_ends s ++ [c_pos s + (length (cbuf ws s) - length rest)]) true)
```

与 `HSCons.CS_commit` 的唯一区别是前提：那里是 `be (cbuf ws s) = Some (m,t,b,rest)`（函数给出唯一结果），这里是 `R (cbuf ws s) m rest`（关系允许即可）。

这里必须把四件事分开（HS-F43）：

1. **执行框架允许用非确定的关系描述接收方**：`RStep` 对任意 `rrel` 有定义，关系可以在同一缓冲区上给出多种提交。
2. **每次接受可以由不同的协议解析选择提供依据**：`RelRfc` 是对 `ws_colon` 为假的 profile 族求并，接收方不必自始至终用同一个 profile。
3. **但准入之后的关系在「方法 + 剩余字节」上是偏函数**：`proto_rel_functional`（由 `rel_rfc_unique` 推出）证明，满足 `ProtoRel` 的关系不可能在同一个缓冲区上给出两个不同的方法或两个不同的边界。这是本轮的**正面成果**，不是限制：协议关系自己把这件事定死了。
4. **接收方仍然可以不提交**：`ProtoRel` 是包含关系而不是相等，所以拒绝、停下、少提交都允许；本模型没有把「拒绝」「等待」「处理完毕」分开（`Allowed` 的拒绝与等待分支不在这里，响应方向也还没有建模）。

准入条件：

```coq
Definition ProtoRel (R : rrel) : Prop :=
  forall x m rest, R x m rest -> RelRfc x m rest.
```

「接收方每次可能做的提交，都是形式化协议关系允许的一次解析。」本轮约束要求不得把 `BoundaryOn`、`RfcFramesOn`、`RestStable` 用作准入条件——这条定义里一个都没有。它也不要求接收方穷尽关系允许的全部提交（`⊆` 而不是 `=`），所以 HS-IV-A 的每个 `be_spec q` 都落在里面。

## 5. HS95：这个定义有没有偷偷预设边界安全结论？

三条证据：

1. **定义里不出现任何安全谓词。** `ProtoRel`、`RelRfc`、`RelOf`、`RStep` 的定义里没有 `HopSI`、`StructIntegrity`、`Exclusive`、`ChainSmuggling`，也没有 `BoundaryOn`／`RfcFramesOn`／`RestStable`。
2. **模型的基本不变量不需要协议条件。** `rel_ord`：对**任意**关系 `R`，可达状态都满足 `0 ≤ 消费 ≤ 读取 ≤ 交付 ≤ 发送 ≤ |流|`。所以位置关系不是结论的来源。
3. **同一个模型允许不安全的执行。** `rel_model_permits_violation`：每五字节切一刀的接收方（HS-IV-A 的 `be_half`）照样装进 `RStep`，在两条合规写入上到达一个观察不满足 `HopSI` 的可达状态；而 `rel_excludes_be_half` 证明它**不满足准入条件**——它的某次提交不是任何 RFC 许可的解析。把它挡在外面的是准入条件，不是 `RStep` 的形状。

值得注意第 3 条的证明路径：`rel_excludes_be_half` 用的是 `rel_rfc_boundary`（第 6 节），也就是说「为什么切一刀的接收方不合规」这件事，本轮是从协议关系推出来的，不是另外假设的。

## 6. HS96、HS97：协议关系与冻结域的对应，以及动态执行所需条件

**观察对应（HS96）。** 两个域的状态类型相同，观察映射就是同一个 `HSCons.cpi`：

```coq
Lemma robs_rexec_of t : forall k, robs (rexec_of t) k = cobs t k.
Proof. reflexivity. Qed.
```

`reflexivity` 不是巧合：`rexec_of` 只把每跳的 backend 换成 `rel_of_backend (ce_be t k)`，状态序列原样搬过去。

**可达性对应。**

| 定理 | 内容 |
| --- | --- |
| `rreach_of_creach` | `CReach ws be s → RReach ws (rel_of_backend be) s` |
| `creach_of_rreach` | `RReach ws (rel_of_backend be) s → CReach ws be s` |
| `rreach_creach_iff` | 两者等价：函数驱动的接收方在两套语义下走到的状态完全一样 |
| `rstep_mono`、`rreach_mono` | 关系放大保持可达（提交规则对关系是正向的） |
| `proto_in_rel` | `ws_colon q = false → CReach ws (be_spec q) s → RReach ws RelRfc s` |
| `rel_in_proto` | `RReach ws RelRfc s → CReach ws (be_spec lenient_req) s` |

**动态执行所需条件（HS97）。** H1-v8 一侧需要 `BoundaryOn SpecSends be` 与 `RestStable be`。在关系一侧，对应的性质是定理：

```coq
Theorem rel_rfc_boundary x y m rest : SpecSends x -> RelRfc (x ++ y) m rest -> rest = y.
Theorem rel_rfc_empty m rest : ~ RelRfc [] m rest.
```

即：在一条合规报文后面接任意字节，关系的任何一次接受都恰好停在报文末尾；空输入上关系不接受。这两条经第 1 节的等价由 HS-II-C 的 `be_spec_frames`／`frames_on_iff` 与 HS-III-A 的 `be_spec_prefix_stable` 推出（`HSCons.be_spec_h1v8`）。**所以答案是「能」：动态执行需要的分帧条件可以直接由协议关系推出，不必作为准入条件。**

## 7. HS98、HS99：覆盖、非空与关系语义下的安全定理

**覆盖（HS98、HS-F42）。** 两个方向都在**执行级**成立：

```coq
Theorem proto_exec_in_rel t : ProtoExec t -> RelExec (rexec_of t).
Theorem rel_exec_in_proto t :
  RelExec t -> ProtoExec (cexec_of_rel t) /\ forall k, cobs (cexec_of_rel t) k = robs t k.
Theorem proto_rel_same_obs : (* 两个方向的 ∃t'，链长相同、逐跳观察相同 *)
```

反向那条把每一跳都读成 `be_spec lenient_req`（`cexec_of_rel`），观察等式由 `reflexivity` 得证，因为两边都是 `HSCons.cpi (ws k) (st k)`。于是

$$\mathcal O_{\mathrm{ProtoExec}} \;=\; \mathcal O_{\mathrm{RelExec}},$$

观察包含链长度与各跳的 SD 观察。这比单向的安全迁移更有解释力：新增的自由度（逐次换 profile、非确定）在当前 SD 观察上不产生新的边界行为。这条也适合作为交给 SC 的稳定接口。

**非空（HS98）。** `hs_rel_nonvacuous`：两跳、每跳两条请求（一条按 Content-Length 分帧、一条 chunked），而且见证里的接收方就是 `RelRfc` **整条关系**，不是某个函数——这正是「关系语义下的执行」而不是换了写法的 H1-v8。

**安全定理（HS99）。**

```coq
Theorem hs_rel_no : HSNo RelExec re_n robs.
Corollary hs_rel_not_yes : ~ HSYes RelExec re_n robs.
```

证明路径：准入条件 → `rreach_mono` 放大到 `RelRfc` → `rel_in_proto` 落回冻结域 → `HSCons.cpi_boundary`（前提由 `be_spec_h1v8` 给出）→ 每跳 `HopSI ∧ Exclusive` → `SDCore.boundary_no_smuggling`。域定义里没有任何安全条件。

**这条定理证明的是哪一件事（HS-F45）。** 它的形式是

$$R \subseteq R_{\mathrm{RFC}} \Longrightarrow \mathrm{Safe}(R),$$

安全性沿可达状态的包含关系迁移。它**不是**

$$R \subseteq R_{\mathrm{RFC}} \Longrightarrow \mathrm{RestStable}(R),$$

后者本轮没有建立，也不需要：剩余字节稳定性只在证明内部用了一次，用在代表函数 `be_spec lenient_req` 上（`HSCons.be_spec_h1v8`）。这正是本轮值得记下的一点——此前几轮的稳定性条件可以当作**代表模型的证明工具**，不必要求每个准入接收方都自己满足它。

$$\boxed{\;\mathrm{SpecSends}\;\land\;\mathrm{ProtoRel}\;\land\;\mathrm{RReach}\;\Longrightarrow\;\neg\mathrm{ChainSmuggling}\;}$$

## 8. HS100：第二个二值结论与剩余义务

### 8.1 两个二值结论

| 域 | 准入条件 | 结论 | 定理 |
| --- | --- | --- | --- |
| `ProtoExec`（HS-IV-A） | 规范发送方、接收方属于解析函数族、H1-v8 执行 | **YES（无走私），无附加安全条件** | `HSProto.hs_proto_no` |
| `RelExec`（本轮） | 规范发送方、**每次提交都是协议关系允许的解析**、同一套执行语义 | **YES（无走私），无附加安全条件** | `HSRel.hs_rel_no` |

第二个结论比第一个强的地方：准入条件不再提解析算法，接收方不必是函数、不必确定、可以每次换 profile。第二个结论**不**比第一个强的地方：在分帧维度上两个域一样大（第 3 节），所以它是「把准入条件从算法换成关系」的结论，不是「把域扩大到更多执行」的结论。

### 8.2 HS-O16 的状态

HS-IV-A 新登记的 HS-O16 是「`Exec.spec` 这一族解析函数与规范关系 `Spec.Req` 允许的接收行为之间的覆盖与等价程度」。本轮的回答：

| 问题 | 答案 |
| --- | --- |
| 解析函数接受的，关系是否允许？ | 是，无前提（`spec_accept`，`rel_of_sound`） |
| 关系允许的，解析函数是否接受、边界是否相同？ | 是，无前提，剩余字节相同（`spec_complete`，`rel_of_complete`） |
| 方法与边界是否完全一致？ | 是；目标与正文也相等（`req_sim`）。SD 观察本身只用到边界，所以这比结论需要的更强（第 3.1 节） |
| 还差什么？ | 字段值里 SP 的条数、close 标志、以及 `Allowed` 的拒绝与等待分支（`spec_sound` 需要 `ws_colon = false`），本模型都不读 |

**HS-O16 在本模型关心的数据上关闭，残余改记为 HS-O16a（字段值与 close 标志的对应，待响应方向建模后才有意义）。**

### 8.3 剩余义务

| 编号 | 义务 | 性质 |
| --- | --- | --- |
| HS-O1 余项 | `RfcSends` 覆盖协议允许的全部发送行为 | 覆盖义务 |
| HS-O9 | 形式化 profile 族覆盖 RFC 允许的全部接收方。**本轮把它变窄了**：族内的自由度已经证明与关系一致，剩下的是「`Spec.Profile` 这个参数化本身是否穷尽 RFC 的容错许可」 | 覆盖义务 |
| HS-O15 | 分帧驱动的逻辑消费覆盖全部合规执行 | 覆盖义务（建模决定） |
| HS-O16a（本轮改写） | 字段值 SP 条数与 close 标志的对应 | 协议定义 vs 解析算法（残余） |
| HS-O3、HS-O12 余项 | 响应方向与响应内容、Expect 与提前响应、升级与 CONNECT、关闭与写入竞争、不可靠交付 | 执行模型覆盖 |
| HS-O5b、HS-O5c | 写方观察时机、提交点与真实接收方交付应用层的点 | 观察忠实性 |
| HS-O6 | `theories/Grammar.v` 与 RFC ABNF 一致 | 形式化翻译的可信度 |
| HS-O13 | 其余容错开关对应的 RFC 许可；`ws_colon = false` 的条款理由 | 形式化翻译的可信度 |
| HS-O14 | 模型的逻辑消费位置与实现指针的对应 | 实现对应 |

**两种「无附加条件」照旧分开**（HS-F40 的规矩在本轮继续适用）：

| 命题 | 状态 |
| --- | --- |
| `ProtoExec` 与 `RelExec` 上不需要附加安全条件 | **已证明** |
| 把域扩大到协议允许的全部执行（含响应方向与生命周期）之后仍然不需要 | **待证明** |
| 如果扩大后的域不安全，需要哪些附加条件 | **待研究** |

### 8.4 下一阶段：HS-IV-C1（HS101–HS110）

本轮把「协议定义 vs 解析算法」这条界线清掉了，剩下的最大缺口是生命周期覆盖。按评审的安排，下一阶段分两段走，先做请求与响应的生命周期（HS-IV-C1），再做剩余协议执行范围（HS-IV-C2）。

| 编号 | 任务 |
| --- | --- |
| HS101 | 建立响应事件及其与请求身份的对应 |
| HS102 | 区分临时响应、最终响应与请求处理完成 |
| HS103 | 形式化连接持久化、复用和关闭义务 |
| HS104 | 建立 RFC 允许的请求与响应事件顺序 |
| HS105 | 审查生命周期扩展后的 SD 观察映射 |
| HS106 | 证明当前 `RelExec` 的正常执行可以嵌入新模型 |
| HS107 | 审查既有边界安全不变量是否可直接迁移 |
| HS108 | 建立非空性与协议生命周期覆盖见证 |
| HS109 | 直接尝试第三个二值安全结论 |
| HS110 | 汇总规范依据、证明结果与剩余条件 |

**一处必须避开的预设。** 本报告原先建议从「某次提交对应的响应已发出」这个事件起步。那个起点太强：RFC 9110 §10.1.1 明确允许服务器在完整读取请求内容之前发送最终响应，也规定了临时响应的行为；RFC 9112 §9.3 则另外规定持久连接上「读完正文或者关闭」的义务。所以 HS101 不能预设响应一定发生在请求完整提交之后——事件顺序要由协议定义决定，再去证安全性质。

HS-IV-C2 留给：Expect 与 100-continue 的完整语义、请求提前终止、关闭与写入竞争、CONNECT 与协议升级、HTTP 报文处理模式与其他协议模式的切换，以及 HS-O15 在扩展生命周期中的适用范围。每扩大一次执行域，都直接尝试证明对应的安全命题。

## 9. 本轮没有做的事

- 没有修改 `theories/HSProto.v`、SD 1.0、`theories/Spec.v`、`theories/Grammar.v`，也没有碰 HS-Proto v1.0 的冻结清单。
- 没有把 `BoundaryOn`、`RfcFramesOn`、`RestStable` 用作准入条件（本轮约束），它们只作为中间定理出现。
- 没有证明行为完全等价：close 标志与字段值的 SP 条数没有纳入观察，响应方向没有建模。
- 没有扩展执行模型（响应方向、Expect、升级、CONNECT、关闭竞争仍未建模）。
- 没有研究最弱前提，也没有证明任何条件的必要性。
- 没有重新抓取 RFC 原文（网络白名单限制）；条款内容按评审方的独立核对与既有人工审计清单记录。
- 没有因为第二个无条件安全定理成立就关闭 HS。

## 10. 每轮必答的四个问题

1. **本轮实际证明了哪一项 HTTP 标准安全性质？** 在准入条件只有「每次提交都是形式化协议关系 `Spec.Req` 允许的一次解析」的执行域上（发送方规范、接收方可以不确定、可以每次换 profile），每一跳的观察都保持 SD 1.0 的结构完整性与读方互斥性（`hs_rel_no`、`hs_rel_nonvacuous`）。
2. **距离最终 YES/NO 还剩哪些具体义务？** 第 8.3 节的表。本轮关掉了 HS-O16 的主体、收窄了 HS-O9；剩下的最大一块是生命周期覆盖（HS-O3、HS-O12 余项），也就是 HS-IV-C。
3. **本轮是否发现 HTTP 形式化语义或 SD 1.0 需要修订？** 都不需要修订，一个字节都没有改。一点记录：`Spec.Req` 在「提交的方法」与「边界」上已经是函数，这件事此前只以 `req_unique` 的形式存在于 `Ambiguity.v`，没有被用在执行域的准入条件上；本轮把它接上了。
4. **本轮证明识别出了哪些能够被候选理论直接使用的协议语义事实？**
   - 规范关系与解析函数在边界与方法上逐点等价，两个方向都无前提（`rel_of_iff`、`rel_rfc_iff`）。
   - 跨 profile 的边界唯一性可以独立于解析函数表述与使用（`rel_rfc_unique`，来自 `Ambiguity.req_unique`）。
   - 「每次提交都是协议允许的一次解析」这一条就足以推出动态执行的分帧义务（`rel_rfc_boundary`），因而足以推出边界安全（`hs_rel_no`）。
   - 关系型（非确定、可换 profile）接收方与函数型接收方在本模型的观察上不可区分，两个域的观察集合相等（`rreach_creach_iff`、`robs_rexec_of`、`rel_exec_in_proto`、`proto_rel_same_obs`）。
   - 满足「提交都是协议许可的解析」这一条的关系，在「方法 + 剩余字节」上自动是偏函数（`proto_rel_functional`）。
   - 边界安全可以沿可达状态的包含关系迁移，因而稳定性条件可以只用在一个代表函数上，不必要求每个接收方都满足（`rreach_mono`、`rel_in_proto`）。

## 11. 复现

```sh
nix develop --command dune build theories/HSRel.vo
nix develop --command bash scripts/check-hs.sh
```

`scripts/check-hs.sh` 检查四件事：十一个 HS 文件不含 `Admitted` 与公理声明、导入白名单、每条结果 `Print Assumptions` 为空，以及 HS-Proto v1.0 的冻结清单未变。

## 12. 本轮整改（HS-F42–F45）

| 编号 | 要求 | 本轮改动 |
| --- | --- | --- |
| HS-F42（P1） | 明确证明两个域的观察集合等价 | 新增执行级反向嵌入 `rel_exec_in_proto`（每跳读成 `be_spec lenient_req`，链长相同、逐跳观察由 `reflexivity` 相等）与双向的 `proto_rel_same_obs`；第 0.5 节与第 7 节改写为 $\mathcal O_{\mathrm{ProtoExec}} = \mathcal O_{\mathrm{RelExec}}$，并标为交给 SC 的接口 |
| HS-F43（P1） | 纠正非确定性接收方的表述 | 新增 `proto_rel_functional`：准入之后的关系在「方法 + 剩余字节」上是偏函数；第 4 节把四件事分开（框架允许非确定关系／每次可换 profile／准入后唯一／仍可不提交），并把第三条作为正面成果 |
| HS-F44（P1） | 纠正 SD 观察内容的声明 | 新增第 3.1 节的三层表：`Spec.Req` 保留完整请求结构与 close，`RelRfc` 保留方法与剩余字节，`cpi`／`robs` 只有写方锚点、足迹与累计提交终点，**方法不进入 `ChainSmuggling` 的观察**；第 0.2 节与第 2 节的「观察读到的数据」改为明确所指，`req_sim` 的方法／目标／正文一致性改记为更强的辅助结果 |
| HS-F45（P1） | 明确稳定性定理的适用对象 | 第 7 节写明 `hs_rel_no` 的形式是 $R \subseteq R_{\mathrm{RFC}} \Rightarrow \mathrm{Safe}(R)$（沿可达状态包含迁移），**不是** $R \subseteq R_{\mathrm{RFC}} \Rightarrow \mathrm{RestStable}(R)$；剩余字节稳定性只用在代表函数 `be_spec lenient_req` 上，是证明工具而非准入要求；`theories/HSRel.v` 的文件头同步 |
