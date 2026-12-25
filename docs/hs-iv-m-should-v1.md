# HS-IV-M：HS273d——遵守 `Should` 的客户端，归属命题不需要任何数量条件

HS274 的答案是 NO（`docs/hs-iv-m-lax-v1.md`），而且它的执行域只差一件事：客户端不遵守 SHOULD。本文证明另一半：

```coq
Theorem strict_attrib_should c d k s : obeys (c_lv c) Should -> JRun c d jfresh (k, s) -> Framings k s -> StrictAttrib k s.
Corollary strict_attrib_head_should c d k s : obeys (c_lv c) Should -> JRun c d jfresh (k, s) -> HeadKnown k s -> StrictAttrib k s.
Corollary exception_attrib_should c d k s : obeys (c_lv c) Should -> JRun c d jfresh (k, s) -> HeadKnown k s -> ExceptionAttrib k s.
```

**没有 `HFMulti.Steady`，没有 `NoIdled`／`HSFree.IdleUnanswered`，没有 `HSGot.live`／`opens`／`reads`，也没有任何数量界。**

**这条线是什么，不是什么（HS-F128）。** 已证的是 `ClientShould ∧ JRun ∧ HeadKnown → StrictAttrib`（本文），以及去掉 `ClientShould` 之后全称命题有反例（HS274 = NO）。**没有**证明 `StrictAttrib → ClientShould`，也**没有**证明不存在比整个 `Should` 配置更弱的充分条件。所以「SHOULD 是分界线」只能读作：在 HF 当前的两个形式化合规等级（`c_lv = Must` 与 `c_lv = Should`）之间，归属命题的判定分界落在这两级之间。更局部的充分条件（只要 `U_adrift` 那一条禁令，而不是整个 `Should` 配置）尚未提取，登记在第 5 节。

## 1. 不变量

进位的是 `HSIdle.MInvC`：`HFMulti.GotInv` 加上「前方那段字节是服务器决定的组链，链的末项可以是连接自己那条 408」（`AheadC chain_laterX`），或者「客户端正停在那条 408 前面」（`HSIdle.Crossing0`）。

### 1.1 把链做成参数

`HFMulti.read_case` 从 `HFMulti.Ahead` 读出客户端在最前面取到的是哪一条，它的证明把前方那条组后面的链**原样传过去**。所以只要把链做成参数就能对 `LaterX` 复用同一段推理，而**不动 HF 的陈述**：

```coq
Definition ChainP := list request -> list (list response) -> list entry -> wmode -> nat -> nat -> list bytes -> Prop.
Definition AheadC (Ch : ChainP) (k : cconn) (s : sconn) (T : bytes) : Prop := …   (* Ahead，链换成 Ch *)
Lemma read_case_c Ch c k s T bb q r' x' ck : … -> AheadC Ch k s T -> …
```

`HSIdle.ahead_aheadc`、`HSIdle.aheadc_ahead`、`HSIdle.aheadi_aheadc`、`HSIdle.aheadc_aheadi` 四条都是**定义相等**：`AheadC chain_later` 就是 `HFMulti.Ahead`，`AheadC chain_laterX` 的第二支就是 `HSIdle.AheadI`。

### 1.2 客户端的每一步

```coq
Lemma client_step_x1 c d k k' s : obeys (c_lv c) Should -> JRun c d jfresh (k, s) -> KStep c k k' -> Framings k' s ->
  MInvC k s -> MInvC k' s.
```

十个构造子里三类值得说：

- **`K_start`**：请求可能正好落在那条 408 的序号上，于是链里的 `LX_idle` 要改写成 `LX_cons`。这一步由 `HSIdle.laterX_fill` 完成，它要的那个条件由 `HSIdle.fill_framings` 从 `HFMulti.Framings` 给出（经 `HSIdle.idle_group_client`，**不需要 `JRun`**）。合起来是 `HSIdle.aheadc_client_fill`——`HFMulti.ahead_client` 的对应物，多要一个 `Framings k' s`，而客户端步本来就有。
- **`K_final`**：读完当前这一组之后，链里的**下一项可能就是那条 408**（`LX_idle`）。这时客户端的 owner 前进到那个序号，而那里没有它的请求，于是状态正好变成 `HSIdle.Crossing0`。这是 HS273a 一直在找的那个转移，现在是机证的。
- **`K_extra`**：在越过的情形下取走的是空的（HS273c 第一半的 `HSIdle.unowned_blank_nil`），在流水线情形下根本不可能发生（`c_wait k = []` 与「owner 处有请求」矛盾）。

### 1.3 服务器的每一步，不带任何数量界

```coq
Lemma server_step_shut d k s s' : SStep d s s' -> s_write s <> WOpen -> MInvC k s -> MInvC k s'.
Lemma server_step_free c d k s s' : JRun c d jfresh (k, s) -> SStep d s s' -> Begins (s_all s') (c_out k) ->
  FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k) -> Framings k s' -> MInvC k s -> MInvC k s'.
```

`HFMulti.server_step` 用 `s_done s' <= length (c_sent k)` 只做一件事：取出被回答的那个序号上的请求。本文把这件事换掉：

- 写方已经结束时（`server_step_shut`），取请求与决定组的每一步都要求 `WOpen`，所以只剩搬字节和关闭，不变量按 `HSIdle.minvc_mono` 保持。
- 写方还开着时，链里不可能有 `LX_idle`（它要求写方已结束），于是状态退回 `HFMulti.MInv` 本身（`HSIdle.laterX_open`、`HSIdle.aheadc_open_ahead`、`HSIdle.minvc_open_minv`）。
- 这时若被回答的序号上有请求，走 HF 自己的 `HFMulti.group_client` ＋ `HFMulti.ahead_snoc`。若没有，那条记录**必然是连接自己的 408**（`HSFree.asked_has_request` 的逆否），而且**它的回答必然结束写方**：

```coq
Lemma reads1_entry px lim lv m z a m' z' : Reads1 px lim lv m z (Some a) m' z' -> m = Reading.
Lemma ends_idle c e x a m b : Ends c e x (Idled a) m b -> b = true /\ m = Halted.
Lemma srun_idle_due d s m : SRun d sfresh s -> In (Idled m) (s_log s) -> s_due s = true.
Lemma jrun_idle_last c d k s m i : JRun c d jfresh (k, s) -> nth_error (s_log s) i = Some (Idled m) -> S i = length (s_log s).
```

链条是：只有 `R1_idle` 会把那条记录写进日志，而它读的是 `Reading`、留下的是 `Halted`，同时 `E_idle` 把连接标为 due；**任何往日志里写一条记录的步都要求 `Reading`**（`reads1_entry`），所以此后没有东西能把 due 清掉（`HFServerConn.SInv` 的 `si_due` 把 due 与 `Halted` 绑在一起）。再由 `HFMulti.conn_log_split`，那条记录是日志的最后一条。于是 `W_answer` 的 `s_due s = true -> S (s_done s) = length (s_log s) -> cl = true` 这一条前提成立，`cl = true`，写方变成 `WLast`。`W_switch` 不需要这一步，它本来就把写方变成 `WSwitched`。

**所以 HS273a 以来一直写成显式前提的「写方已结束」，现在是从运行推出来的。**

### 1.4 从不变量到归属

```coq
Lemma jrun_minvc c d b : obeys (c_lv c) Should -> JRun c d jfresh b -> Framings (fst b) (snd b) -> MInvC (fst b) (snd b).
Lemma gotinv_strict c d k s : JRun c d jfresh (k, s) -> GotInv k s -> StrictAttrib k s.
```

`jrun_minvc` 是沿运行的归纳：起点由 `HSIdle.minvx0_fresh` 给出，每一步由上面两条给出，中间状态的 `Framings` 由 `HFMulti.framings_back` 从手上这个状态倒推回去。`gotinv_strict` 则说明 `GotInv` **本身就是归属**：客户端在某个序号上记下的每一条，都在服务器为该序号决定的那一组里（`HFDuplex.SentAs`），而那个序号上有它自己的请求这件事由 `HFClientConn.KInv` 的 `ki_owns` 给出。

### 1.5 语义那一层也不需要 `Steady`

`HSGot.sim_client_step_live` 一直只要 `HFMulti.MInv`，数量条件是经 `HFMulti.steady_minv` 进到 `HSGot.steady_siminv_live` 里的。把 `MInv` 换成 `MInvC`，同一段归纳就能在任意 `JRun` 上跑：

```coq
Lemma final_case_c Ch c k s T bb q r' x' ck : … -> AheadC Ch k s T -> is_final q r' = true -> …
Lemma sim_client_step_x c d k k' s : JRun c d jfresh (k, s) -> KStep c k k' -> live k' -> MInvC k s -> SimInv k s -> SimInv k' s.
Theorem siminv_should c d b : obeys (c_lv c) Should -> JRun c d jfresh b -> Framings (fst b) (snd b) -> live (fst b) -> SimInv (fst b) (snd b).
Theorem sim_attrib_should c d k s : obeys (c_lv c) Should -> JRun c d jfresh (k, s) -> Framings k s -> live k -> SimAttrib k s /\ SimExact k s.
Corollary sim_attrib_head_should c d k s : obeys (c_lv c) Should -> JRun c d jfresh (k, s) -> HeadKnown k s -> live k -> SimAttrib k s /\ SimExact k s.
```

`final_case_c` 与 `read_case_c` 一样，只是把链做成参数（`HFMulti.final_case` 的结论里本来就没有链）。`sim_client_step_x` 是 `HSGot.sim_client_step_live` 的同一段证明，读取步在越过的情形下由 `HSIdle.crossing_no_read` 排除。**于是 `HSGot.SimAttrib` 与 `HSGot.SimExact` 也不再需要 `Steady`**，只剩 `HSGot.live`——而这一条是实质的：以连接关闭定界的那一组，客户端读到的正文本来就可能短一截（`HSGot.byclose_read_fin`，HS-F126）。

## 2. 这条结论说了什么，没说什么

说了：在 SD 1.0 的 HTTP/1.1 连接模型里，只要客户端遵守 SHOULD 级的要求（不丢弃自己无法归属的字节），**响应归属就不需要任何关于「服务器决定了几组、客户端发了几个请求」的条件**。连接自己那条 408 可以越过请求数、可以被回答、可以被客户端在同一序号登记请求后读走——这些都不破坏归属，因为它被读走的那个序号正是服务器决定它的那个序号。

没说：

- **`HFDuplex.SentAs` 是字节级前段**：`rsp_body r = rsp_body r' ++ b`。所以这条结论不保证服务端决定的正文被完整传输（用户第五节的裁决），只保证客户端记下的那条是服务器在同一序号决定的那条的前段。
- 响应语义一致（`Response.rsp_sim`、`HSGot.SimExact`）**也不再需要 `Steady`**（第 1.5 节），但它需要 `HSGot.live`：以连接关闭定界的那一组本来就可能被读短。`HSGot.steady_sim_attrib_live` 一族作为更弱执行域上的结论原样保留。
- **`HSAttrib.RequestAttrib` 仍然是 NO**：它额外要求那个序号上的日志记录 `asked a = true`，而被读走的那条 408 的 `asked` 是 false。`HSAttrib.request_strict_iff` 把差别精确地定在 `HSAttrib.NoIdleRead` 上。
- 执行域里的 `obeys (c_lv c) Should` **不能去掉**：HS274 的见证就是去掉它之后的反例。

## 3. 与 HS274 的对照

| 命题 | 客户端 | 答案 | 依据 |
| --- | --- | --- | --- |
| `JRun ∧ HeadKnown → StrictAttrib` | 任意 | **NO** | `HSIdle.head_known_not_attrib` |
| `JRun ∧ HeadKnown → StrictAttrib` | 遵守 `Should` | **YES** | `HSIdle.strict_attrib_head_should` |
| `JRun ∧ HeadKnown → ExceptionAttrib` | 任意／遵守 `Should` | **NO**／**YES** | `HSIdle.head_known_not_exception`／`HSIdle.exception_attrib_should` |
| `JRun → StrictAttrib` | 任意 | **NO** | `HSIdle.head_known_not_attrib` |
| `JRun ∧ HeadKnown → RequestAttrib` | 遵守 `Should` | **NO** | `HSAttrib.request_strict_iff` ＋ 那条 408 的 `asked = false` |
| 响应语义一致（`SimAttrib`、`SimExact`） | 遵守 `Should` ＋ `live` | **YES** | `HSIdle.sim_attrib_head_should` |
| 正文被完整传输 | 任意 | **NO** | 第五节的裁决；`SentAs` 与 `rsp_sim` 都只管客户端记下的那一条 |

## 4. 三条归属命题的联合判定（HS-F129）

```coq
Theorem attrib_should_joint c d k s : obeys (c_lv c) Should -> JRun c d jfresh (k, s) -> HeadKnown k s ->
  StrictAttrib k s /\ ExceptionAttrib k s /\ (RequestAttrib k s <-> NoIdleRead k s) /\
  (live k -> SimAttrib k s /\ SimExact k s).
```

基础条件统一成三条：`JRun`、`HeadKnown`、`obeys (c_lv c) Should`。`Framings` 不是额外条件，它由 `HSRefuse.conn_framings` 从 `HeadKnown` 得到；`HeadKnown` 本身在前两部分其实不需要（`strict_attrib_should` 不要它），留着只是为了基础条件一致。

第三部分是**等价**而不是定理，理由在同一条运行上：

```coq
Theorem should_not_request_attrib : exists c d k s m,
  obeys (c_lv c) Should /\ JRun c d jfresh (k, s) /\ Framings k s /\ HeadKnown k s /\
  StrictAttrib k s /\ ExceptionAttrib k s /\
  RespRead k 0 r408 /\ rsp_status r408 = 408 /\ nth_error (s_log s) 0 = Some (Idled m) /\
  nth_error (c_sent k) 0 = Some gq /\ s_all s = [] /\
  ~ NoIdleRead k s /\ ~ RequestAttrib k s.
```

运行是 `HFMultiEx.idle_crosses`，客户端 `HFMultiEx.cl2` 的等级正是 `Should`。服务器一个请求都没读到（`s_all s = []`），却为连接自己决定了一条 408；客户端把它记在自己第一个请求的序号上。于是 `NoIdleRead` 失败，`RequestAttrib` 跟着失败，而 `StrictAttrib` 与 `ExceptionAttrib` 在**同一条运行**上成立——两条命题的差别就是连接自己那条记录，一个字不多（HS-O44c）。`HeadKnown` 在这条运行上也成立（日志里只有 `Idled`，客户端那条请求是 `GET`），所以它不是逃生口。

| 命题 | 在 `JRun ∧ HeadKnown ∧ ClientShould` 下 | 机证 |
| --- | --- | --- |
| `StrictAttrib` | YES | `strict_attrib_head_should` |
| `ExceptionAttrib` | YES | `exception_attrib_should` |
| `RequestAttrib` | **当且仅当** `NoIdleRead` | `attrib_should_joint` |
| `RequestAttrib`（全称） | **NO** | `should_not_request_attrib` |
| `live -> SimAttrib ∧ SimExact` | YES | `sim_attrib_head_should` |

## 5. 下一轮的主目标：`HeadKnown` 的必要性（HS-F130）

HS277（`JRun → StrictAttrib`）在任意客户端域里已经是 NO，不再重复判定。还没有答案的是

```
JRun ∧ ClientShould  ⟹  StrictAttrib
```

也就是在遵守 `Should` 的客户端域里，`HeadKnown` 到底必不必要。本文的 `strict_attrib_should` **不用** `HeadKnown`，但它要 `Framings`，而 `Framings` 目前只有从 `HeadKnown` 来的那一条路（`HSRefuse.conn_framings`）。所以 HS276 的主目标是这两者之一：在 `Should` 域里直接证出 `Framings`，或者给出一条遵守 `Should`、不满足 `HeadKnown` 而归属失败的可达运行。并列的第二项是第 1 节末尾说的那件事：提取比整个 `Should` 配置更局部的充分条件（HS292）。

没有改动任何冻结文本，没有改 HF 的 `Later`、`Ahead`、`MInv`、`read_case` 的定义或陈述，也没有给任何已有定理加前提。

Rocq 改动：`theories/HSIdle.v` 从 39 条增至 86 条。HS 三十三个文件<!-- hs-count: HSAnswer HSAttrib HSBridge HSChain HSConn HSCons HSDomain HSExec HSFree HSGot HSHead HSIdle HSJoint HSKeep HSLife HSMain HSObl HSObs HSOct HSParse HSPartial HSPipe HSProto HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 882 -->共有 882 条定理、引理与推论，无公理、无未完成证明。
