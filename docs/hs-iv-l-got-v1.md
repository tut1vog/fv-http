# HS-IV-L D 第二组：部分到达，以及记录不变量升级到 `rsp_sim`（HS243–HS245、HS248–HS250、HS256–HS258）

（编号与文件：HS225–HS231 在 [`hs-iv-l-a-v1.md`](hs-iv-l-a-v1.md)，HS232 在 [`hs-iv-l-b-v1.md`](hs-iv-l-b-v1.md)，流水线串接在 [`hs-iv-l-c-v1.md`](hs-iv-l-c-v1.md)，HS233–HS240 与 HS251–HS255 在 [`hs-iv-l-o44-v1.md`](hs-iv-l-o44-v1.md)，本文是 HS243–HS245、HS248–HS250 与 HS256–HS258。）

本轮两件事。

**第一，把 `HSTrack`、`HSChain` 的「整组八位组已经在客户端缓冲区前端」这个前提，往回推了一步**：一条只到了一半的响应，客户端既读不出来，也不能拒绝并跳过；它在那种状态下走任何一步，都不会给 `c_got` 添项、不会推进 `c_owner`、队首那条请求也还在队首。这不是说客户端「只能等」——它仍然可以关闭、可以再发请求、可以做它自己的步骤允许的任何事；说的是这些步骤都不会**记下**一条响应。

**第二，记录不变量从 `HFDuplex.SentAs` 升级到 `Response.rsp_sim`**，这是评审本轮点名的优先目标。`HFMulti.conn_responses` 按序号把响应对应起来，但它携带的 `SentAs` **允许正文被截断，也不约束 trailers**；升级后的版本给的是 `rsp_sim`：版本、状态码、原因短语相等，字段逐项 `fs_sim`，**正文相等**，trailers 逐项 `fs_sim`。这条限制在前几轮的报告里一直挂着，现在消掉了（在下面写明的适用域内）。

| 编号 | 交付 | 适用域 |
| --- | --- | --- |
| HS243 | `HSPartial.front_cut`、`no_early_read`：一次成功的读恰好消耗掉首条响应的八位组（`xs = u ++ x'`），所以输入至少和那条响应一样长；短于它就读不出来 | 任何 `RspOctets rstrict` 见证，不需要联合运行 |
| HS244 | `HSPartial.no_early_skip`、`partial_no_record`：同样的前缀也不能被拒绝跳过（复用 `HFMulti.no_refuse`，不另证）；于是部分到达时任何一步都不改 `c_got`、`c_owner` 与队首 | `reads k` ＋ 队首请求 ＋ 该组的 `Wrote` 见证 |
| HS245 | `HSGot.reads_back`、`reads_run`、`jreads_back`：`reads` 沿步骤、沿运行向后继承——末状态还能读，就说明它从来没经过「读完末条并关闭／切换协议」那两步 | 任何 `KStep`／`KRun`／`JStep` |
| HS248 | `HSGot.GIR`（把 `HFMulti.GI` 的关系抽出来）、`gir_prefix`、`gir_add`、`gir_grows`、`SimInv`、`steady_siminv` | `Steady ∧ Framings ∧ reads k`，而在 `Steady` 上 `Framings` 与 `HeadKnown` 等价（见第 1a 节） |
| HS249 | `HSGot.steady_said_sim`、`SimExact`：已答请求的响应，按顺序、逐条 `rsp_sim` | 同上 |
| HS250 | `HSGot.SimAttrib`、`steady_sim_attrib`、`sim_attrib_resp`、`sim_exact_resp`、`RequestSim`、`request_sim`、`request_sim_no_idled` | 同上；`RequestSim` 另加 `NoIdleRead` 或 `HFMulti.NoIdled` |
| HS-F118 | `HSGot.steady_sim_head`、`steady_said_sim_head`：同样的结论直接以 `HeadKnown` 为前提 | `Steady ∧ HeadKnown ∧ reads k` |
| HS-F122 | `HSAttrib.jrun_steady_no_idled`（独立引理）、`HSGot.request_sim_jrun`：去掉 `Steady` | `JRun ∧ HeadKnown ∧ reads k ∧ NoIdled` |
| HS256 | `HSAttrib.asked_bound`：请求级记录的条数不超过客户端的请求数，与连接级记录无关 | `JRun` |
| HS257 | 见第 4 节：经 `HSAttrib.exception_strict_iff`，「去掉 `ExceptionAttrib` 对 `Steady` 的依赖」与「`JRun` 单独是否给出同序号归属」**是同一个问题**，不是两个 | — |
| HS258 | `HSAttrib.hs_attrib_weakest`：三条命题各自最弱的已证条件写成一条，免得有人只抄结论不抄适用域 | `JRun` |

## 1. 见证从哪来，为什么要 `reads`

升级不需要 HF 再改任何语义，因为见证已经在里面了：`HFMulti.read_case` 对**每一次读**都交出服务器那一侧的 `RspOctets rstrict (req_method q) u r k0` 与 `c_in k = u ++ x'`，**只有两种情况除外**——读到末条响应并且带 `CClose` 或 `CTunnel`。拿到见证后，`HFDuplex.front_read` 直接把它变成 `rsp_sim r r'`（取 `v := x'`、`b := []`）。

那两种例外不是漏洞，而是边界：它们把客户端送进 `MClosed` 或 `MSwitched`，此后 `reads` 永远为假。HS245 说明 `reads` 向后继承，所以**一个仍然能读的状态，不可能是经由那两步到达的**。这正是评审给出的目标里带 `reads k` 的原因，也是本轮把它写成前提而不是额外假设的理由。

```coq
Lemma reads_back c k k' : KStep c k k' -> reads k' -> reads k.
Theorem steady_siminv c d b : Steady c d b -> Framings (fst b) (snd b) -> reads (fst b) -> SimInv (fst b) (snd b).
Corollary steady_said_sim c d k s i : Steady c d (k, s) -> Framings k s -> reads k -> i < c_owner k ->
  exists ws, nth_error (s_said s) i = Some ws /\ Forall2 rsp_sim ws (got_of i (c_got k)).
```

`GIR` 是把 `HFMulti.GI` 的关系抽成参数后的同一条不变量——那两条结构引理（前缀、添项）的证明本来就不看关系是什么，所以是照搬，不是重证。归纳沿 `Steady` 走：客户端步骤用 `read_case` ＋ `front_read` 添项（拒绝那一步照旧由 `HFMulti.no_refuse` 排除，关闭那一步由 `reads k'` 排除），服务器步骤只要 `s_said` 只增（`sstep_grows`）。每个中间状态的 `MInv` 直接取自 `HFMulti.steady_minv`，没有重做。

## 2. HS250：归属也跟着升级

```coq
Definition SimAttrib (k : cconn) (s : sconn) : Prop :=
  forall i r', RespRead k i r' -> exists r, RespDecided s i r /\ rsp_sim r r'.
Theorem steady_sim_attrib c d k s : Steady c d (k, s) -> Framings k s -> reads k -> SimAttrib k s /\ SimExact k s.
Corollary sim_attrib_resp k s : SimAttrib k s -> RespAttrib k s.
```

`sim_attrib_resp`、`sim_exact_resp` 经 `HFDuplex.sim_sent` 退回 `SentAs` 版本，所以这是**同一条命题的加强**，不是换了一条命题——两个方向都写出来，免得只看结论的人以为换了对象。

接到上一轮的请求级归属上：

```coq
Definition RequestSim (k : cconn) (s : sconn) : Prop :=
  forall i r', RespRead k i r' -> exists q r a, nth_error (c_sent k) i = Some q /\
    nth_error (s_log s) i = Some a /\ asked a = true /\ RespDecided s i r /\ rsp_sim r r'.
Theorem request_sim c d k s : Steady c d (k, s) -> Framings k s -> reads k -> NoIdleRead k s -> RequestSim k s.
Corollary request_sim_no_idled c d k s : Steady c d (k, s) -> Framings k s -> reads k -> NoIdled (s_log s) -> RequestSim k s.
```

即：在「客户端的记录都不落在连接自己那条记录的序号上」（或者更强一点，服务器根本没产生连接级记录）的运行上，客户端读到的每条响应都来自**那条请求自己的请求级日志条目**，而且和服务器写下的那条**正文相等**。

## 1a. HS-F118：`Framings` 并没有削弱目标

评审指出报告漏掉了已经证过的 `HSRefuse.head_known_iff`：在可达运行上 `HeadKnown` 与 `Framings` **等价**，而 `HFMulti.steady_run` 正好给出那条可达运行。所以这一轮的结论本来就达到了评审目标的逻辑强度，只是报告把 `Framings` 说成了更强的前提。直接补上以 `HeadKnown` 为前提的形式：

```coq
Corollary steady_sim_head c d k s : Steady c d (k, s) -> HeadKnown k s -> reads k -> SimAttrib k s /\ SimExact k s.
Corollary steady_said_sim_head c d k s i : Steady c d (k, s) -> HeadKnown k s -> reads k -> i < c_owner k ->
  exists ws, nth_error (s_said s) i = Some ws /\ Forall2 rsp_sim ws (got_of i (c_got k)).
```

**HS-F122**：`Steady` 也不必留着。`#687` 的 `request_attrib_no_idled` 内部已经把「`JRun ∧ NoIdled → Steady`」证出来了，本轮按评审要求把它提成独立引理 `HSAttrib.jrun_steady_no_idled`，于是

```coq
Theorem request_sim_jrun c d k s : JRun c d jfresh (k, s) -> HeadKnown k s -> reads k -> NoIdled (s_log s) -> RequestSim k s.
```

没有重建任何读取不变量，就是把已有材料接起来。

## 2a. HS249 把 C 组的两条限制一起消掉了

值得单独说一句：`HSGot.steady_said_sim` 的前提里**没有任何关于「响应字节已经到齐」的条件**。它是从服务器的 `s_said` 出发的，不需要把组的字节当作前提摆进客户端缓冲区。所以

- 前几轮记为后续工作的「接到服务器日志 `s_said` 上的加强版 GI」——本轮给出了；
- `HSChain.groups_run` 那条「所有组的字节必须在起始状态就已在缓冲区里」的限制，在 `s_said` 这个表述下**不存在**。

换句话说，分批到达只是 `HSTrack`／`HSChain` 那种「以 `Wrote` 见证为前提」的表述里的问题；要「服务器写了什么、客户端记了什么」的对应，走 `s_said` 这条路不必先解决它。HS243、HS244 仍然有用，因为 `HSTrack`／`HSChain` 给的是组与字节的结构，而不只是记录的对应。

## 3. HS256：请求级记录的条数

```coq
Theorem asked_bound c d k s : JRun c d jfresh (k, s) -> length (filter asked (s_log s)) <= length (c_sent k).
```

`HSAttrib.log_bounds` 已经把每条请求级记录的**序号**压在客户端请求范围内，并且非请求级的至多一条；本轮按评审的提法直接给出**条数**：`HFMulti.conn_log_split` 把日志拆成「全是请求级的一段」加上「空或者一条 `Idled`」，过滤掉后者即得。连接级记录不占请求级的额度。

## 4. HS257、HS258：适用域本身的结论

**HS257（按 HS-F119 更正）。** 上一版报告说「去掉 `Steady`」与「`JRun` 单独是否推出归属」是同一个问题，这**说过头了**。`HSAttrib.exception_strict_iff` 消掉的是**命题这一维**：对任何固定的附加前提，`ExceptionAttrib` 与 `StrictAttrib` 同真同假，所以不必分别去问两条命题。它**没有**证明 `HeadKnown` 可以消除。于是 HS257 拆成两条，都还 OPEN：

| 编号 | 目标 | 状态 |
| --- | --- | --- |
| HS257a | 保留 `HeadKnown`，消除 `Steady`：`JRun ∧ HeadKnown → ExceptionAttrib` | **OPEN**（先做这条） |
| HS257b | 进一步消除 `HeadKnown`：`JRun → ExceptionAttrib` | **OPEN** |

**HS258。** 三条命题**目前已证明的充分条件与等价关系**汇总成一条定理，免得只抄结论的人丢掉适用域。它**不**声称这些前提具有最弱性：其中没有一条被证明是必要的。

```coq
Theorem hs_attrib_weakest c d k s : JRun c d jfresh (k, s) ->
  (ExceptionAttrib k s <-> StrictAttrib k s) /\
  (RequestAttrib k s <-> StrictAttrib k s /\ NoIdleRead k s) /\
  (NoRefusal s -> StrictAttrib k s) /\
  (HeadKnown k s -> NoIdled (s_log s) -> RequestAttrib k s) /\
  length (filter asked (s_log s)) <= length (c_sent k).
```

另外两条已证条件不在这条里，因为它们要的是 `Steady` 而不是 `JRun`：`HSParse.strict_attrib_head`（`Steady ∧ HeadKnown → StrictAttrib`）与本文的 `rsp_sim` 版本（`Steady ∧ HeadKnown ∧ reads`）。

## 5. 写准的限制

- **前提是 `Framings`，不是 `HeadKnown`。** 评审给的目标写的是 `Steady ∧ HeadKnown`。`HSRefuse.framings_head_known` 说明 `Framings → HeadKnown`，所以 `Framings` 是**更强**的前提，本轮的定理因此比目标弱一点。原因是归纳要用 `HFMulti.steady_minv`，而它本身就要 `Framings`；既有的 `conn_responses` 也一样。把 `Framings` 降到 `HeadKnown` 是独立的一条，本轮没做。
- **`reads k` 是本轮用到的前提，但没有证明它必要**（按 HS-F120 撤回上一版的必要性断言）。而且评审指出 HF 里有比 `read_case` 更合适的引理：`HFMulti.final_case` 把末条响应分成两支——**正常定界**那支照样给出 `RspOctets rstrict` 见证，**以连接关闭定界**那支给的是 `x' = [] ∧ ck = CClose ∧ ByClose rstrict …`。所以把 `CClose` 与 `CTunnel` 一并排除是**过粗**的：`CTunnel` 可以尝试直接排除第二支，正常定界的 `CClose` 可以走第一支，真正要单独研究的只有 `ByClose` 那一支。这是下一轮 HS260–HS263 的事。
- **`ByClose` 那一支上，与「决定的响应」比正文相等不成立**（HS-F121）。本轮只核对定义并与 HF 线核对过，机证判定留给 HS264、HS265；**两种比较对象在这里分别陈述，不改动任何冻结定义**。核对结果，三问三答：

  1. **已写出的部分是完整接收的。** `HFConn.conn_fin` 给出 `c_end k = EFin → c_all k = s_out s`：客户端收到的恰好是服务器**已经写出**的全部字节。
  2. **已决定但尚未写出的正文可以留在 `s_left`。** `WriteEnded`（`s_write = WShut ∨ WGone`）**推不出** `s_left = []`：`HFServerConn` 的 `W_shut` 从除 `WGone` 外的任何写状态都能发生并原样保留 `s_left`，`W_gone` 同样保留；`SInv` 的 `si_said` 对应的是 `s_out ++ s_left`，即**决定的全部文本**，不是已写出的那一段。HF 线确认这是**有意的**：服务器可以写到一半就关闭，客户端那时收到的就是截断的字节。
  3. **比较对象要分两种情形，而这不是证明技巧问题。** 自定界的响应读完时，整组已经写出（`HFMulti.Written`，由 `HFMulti.final_interval` 一类结果给出），与**决定的**响应比正文相等是对的——本文的 `HSGot.steady_said_sim` 就是这一情形。以关闭定界的响应则应当与**实际写出的字节**比：`HFMulti.final_interval` 的右支给出 `Wrote … (pre ++ c_in k ++ bb) true CClose`，也就是决定的文本在客户端拿到的字节之后还有 `bb`，所以拿 `s_said` 去比正文相等**一般不成立**。这正是 `HFDuplex.SentAs` 允许正文截断的原因。HF 将在 HF-III-H3（与 HF-R6 一起）引入「实际写出的响应」的正式概念——以关闭定界时，客户端读到的是对 `s_out` 那一段的 `ByClose` 读取——HS 这边等它，**不另造一套**。在 HF 的答复与用户裁决之前，本文不把任何一种比较对象写成唯一正确的那一种。
- HS246、HS247（分段到达的一般不变量）**没有做**，评审已批准暂缓：HS249 直接从联合运行推出记录语义一致，分批到达本来就在执行域里。HS244 只覆盖「首条响应是严格前缀」这一种部分到达，没有刻画任意分段序列；只有将来需要**独立于**联合服务器运行的客户端字节级定理时才需要恢复这两项。
- HS243、HS244 都只讲**当前队首**那条请求，和 HS-F107 之后的 A 组一样；它们不是流水线尾部的陈述。
- 没有在真实软件或真实环境里复现任何东西，也没有搭实验环境。
- 没有开始代理改写、多连接或 HTTP/2。本轮结论都以 `HFConn.JRun`／`HFMulti.Steady` 为执行域。按 HF-F95 的正式裁决：它们在这个执行域内继续有效，在纯 HTTP 的扩展执行（切换缓冲区两侧都空、客户端一侧没有结束发送）上也适用，因为那一类可以恢复 `JRun`（`grun_jrun`）；但一般的协议切换执行域恢复不了 `JRun`（`grun_not_jrun`），扩展过去必须重新检查联合执行前提与安全性质本身，**不能通过单端投影自动继承**。

## 6. 检查

Rocq 改动：新增 `theories/HSPartial.v`（4 条）与 `theories/HSGot.v`（20 条），`theories/HSAttrib.v` 从 15 条增至 19 条。HS 三十一个文件<!-- hs-count: HSAnswer HSAttrib HSBridge HSChain HSConn HSCons HSDomain HSExec HSGot HSHead HSJoint HSKeep HSLife HSMain HSObl HSObs HSOct HSParse HSPartial HSPipe HSProto HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 754 -->共有 754 条定理、引理与推论，无公理、无未完成证明，冻结文本一行未动。
