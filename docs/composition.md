# 请求走私的通用组合理论

本文是 `theories/Comp*.v` 的说明。目标是把「某个前端配某个后端不走私」这类逐对证明，提升为一组与协议无关、可机械检查、可复用的充分条件：满足这些条件的 HTTP 处理组件组合起来，仍然保持请求边界、请求身份和指定的请求语义。

理论分五层，前一层是后一层的基础：

| 层 | 文件 | 回答的问题 |
| --- | --- | --- |
| Observe | `Observe.v` | 单个读者自身是否稳定（已有：`Decided`/`WaitSelf`/`WaitOther`、`WellBehaved`） |
| 规范 | `CompSpec.v` | 「不走私」到底说什么：逻辑请求、身份、提交、七个保持性质 |
| Agreement | `CompAgree.v`、`CompStream.v` | 不同读者的观察是否相容 |
| Refinement / Composition | `CompRefine.v`、`CompCompose.v` | 用实现替换规范、多跳串联时性质是否保持 |
| Trace Safety | `CompTrace.v` | 局部性质能否提升为整条执行轨迹上任意时刻的不变量 |
| 身份与观察 | `CompIdent.v`、`CompObs.v`、`CompMux.v` | 身份是否唯一、从哪里来；观察等价与允许改写的区别；多路复用连接按流号的身份 |
| 实例 | `CompInst.v`、`CompSched.v` | 已有的 HTTP 配对定理作为通用定理的实例重新推出 |
| 协议实例化 | `InstH1.v`、`InstIdent.v`、`InstQpack.v`、`InstGrpc.v` | 具体协议执行满足抽象理论的条件（第 9 节）；端到端假设审计见 [`assurance-e2e.md`](assurance-e2e.md) |

只做形式化证明和模型中的见证，不在真实软件或真实环境中复现。

## 1. 规范（阶段一，`CompSpec.v`）

### 1.1 跳、载体与逻辑请求

**跳**（hop）是两个组件之间的一条连接：发送方写出一个**载体**（HTTP/1.1 是字节流，HTTP/2/3 是一条流上的帧或事件），接收方读它。跳上的一个**逻辑请求**（`lreq`）有六个部分：

| 部分 | 字段 | 含义 |
| --- | --- | --- |
| 身份 | `lr_id` | 它在这一跳上是谁：H1 是连接加序号，H2/H3 是连接加流号，QPACK 字段节是流加序号，gRPC 消息是流加消息序号（`rid`） |
| 来源 | `lr_org` | 它是谁的请求：进入这一跳之前所属的客户端连接或主体 |
| 边界 | `lr_end` | 它在载体上结束的位置 |
| 内容 | `lr_content` | 方法、target、内容 |
| 权威 | `lr_auth` | scheme 与 authority |
| 字段 | `lr_fields` | 按名字的字段节（头部与 trailer） |

除边界是载体上的位置（`nat`）外，其余部分都是类型参数，所以同一套定义同时适用于 H1、H2、H3、QPACK 字段节和 gRPC 消息。

### 1.2 接受与提交，观察点

一个组件在一条连接上的事件（`cev`）是：`CAccept`（读出一个请求，但还可能撤回）、`CCommit`（**提交**：前端已把它写给后端，或后端已把它交给应用，不可撤回）、`CDrop`（丢弃已接受未提交的工作）、`CReset`（重置一条流）、`CClose`（关闭连接）。

**所有安全性质都在提交点上陈述**：比较的是接收方已提交的请求序列和发送方已提交（已转发）的请求序列（`committed`）。接受、丢弃、流重置不改变它（`committed_ignores_provisional`）。这正是 HTTP/3 中被阻塞的流在连接错误时被取消、但不算「后端看到了一个请求」的理由。

连接关闭后不再提交（`CloseFinal`）：否则连接级错误之后到达的字节会被归到错误之前那个请求的身份下（反例在阶段二的轨迹层给出）。

### 1.3 结局与允许的损失

一个请求在连接上的结局（`fate`）是提交、被拒绝、流被重置、连接被关闭、仍在等待之一。只有提交把请求传下去；其余四种都是**允许的损失**（`allowed_loss`）。下面七个性质都允许接收方的列表提前停止（`prefix_closed`），所以拒绝、关闭、重置、等待都不违反安全性；违反安全性的只有：多出请求、错位、或同一位置上的请求含义不同。

### 1.4 合法改写

发送方转发时可以合法地改写请求（字段值里的 SP 串、加 Via、规范化 target 等）。改写范围是一个参数 `rewrites`：内容、权威、每个字段名各一个关系。`rw_none` 是最严格的选择（全部取相等）。性质都「在合法改写之内」比较。

### 1.5 七个保持性质

记接收方已提交的序列为 `r`，发送方已提交的为 `s`，`prefix_by R r s` 表示 `r` 逐位置在关系 `R` 下是 `s` 的前缀。

| 性质 | 定义 | 保证 |
| --- | --- | --- |
| `Cardinality` | `length r <= length s` | 接收方的请求不比发送方多 |
| `Boundary` | 逐位置 `lr_end` 相等 | 每个请求在载体上结束在同一位置 |
| `Order` | `r` 的身份序列是 `s` 的身份序列的子序列 | 不发明请求、不改变相对顺序（但允许中间缺失） |
| `Content` | 逐位置内容在改写之内 | 方法、target、内容保持 |
| `Authority` | 逐位置权威在改写之内 | 目标主机语义保持 |
| `Field N` | 逐位置、对 `N` 中每个名字字段值在改写之内 | 指定字段语义保持 |
| `Identity` | 逐位置身份相等且来源相等 | 第 i 个收到的就是第 i 个发出的，且属于同一来源 |

`Semantic N` 是内容、权威、字段、身份的合取（`semantic_iff`），`Full N` 再加上边界（`full_iff`）。

### 1.6 蕴含与不蕴含

已证的蕴含：

- `Boundary`、`Content`、`Identity` 各自蕴含 `Cardinality`（`boundary_cardinality` 等）；
- `Identity` 蕴含 `Order`（`identity_order`），`Order` 蕴含 `Cardinality`（`order_cardinality`）。

已证的不蕴含（`CompSpec.Independence`，每个见证只改一个请求的一个部分，其余性质全部保持）：

- **边界一致不推出语义一致**：`boundary_not_content`、`boundary_not_authority`、`boundary_not_field`、`boundary_not_identity`，合起来是 `boundary_not_semantic`：`~ (forall r s, Boundary r s -> Semantic r s)`。
- 语义一致也不推出边界一致：`semantic_not_boundary`（接收方读出同一个请求，但停在不同位置，于是后面的载体读法不同）。
- `Order` 弱于 `Identity`：`order_not_identity`。三个请求里接收方漏掉第二个、把第三个放到第二个位置，没有发明也没有重排身份，但第二个位置上已经是另一个请求——这正是响应队列投毒的形状。
- `Cardinality` 弱于 `Order`：`cardinality_not_order`（个数相同，两个交换）。

所以七个性质之间没有普遍的等价关系，安全结论必须说清楚它保持的是哪几个。

### 1.7 跨协议的请求身份

`rid` 给出每层的自然身份：`IdH1 conn seq`、`IdH2 conn sid`、`IdH3 conn sid`、`IdSec conn sid ord`、`IdGrpc conn sid msg`。协议转换（降级代理把 H2 流映射到 H1 连接上的位置，连接池把多个客户端连接的请求放到一条上游连接上）是身份之间的映射；它**保持身份**当且仅当在所用的身份上是单射（`IdPreserving`），单射映射的复合仍保持身份（`id_preserving_compose`）。

**字段节身份**：H3 读者要知道它读到的那段字段节字节「是」连接上的哪一个字段节。这里证明：只看字节的绑定不能保持身份，两个不同流上字节相同的字段节必然被绑定到同一个身份（`content_binding_not_injective`，对任意按内容的绑定成立）；按连接、流、序号命名的绑定在命名不冲突时是单射（`stream_binding_injective`）。`QpackH3` 现在按（流号, 序号）认出字段节；它与旧的标签成员前提的关系、与请求流上字节的内容对应，见第 6、7、8 节。

### 1.8 量化范围

每条安全结论都要说清四个选择（`scope`）：

| 维度 | 取值 | 含义 |
| --- | --- | --- |
| 单位 | `OneConnection` / `OneStream` / `WholeSystem` | 一条连接、一条流、还是整个多跳系统 |
| 时间 | `FinalInput` / `EveryPrefix` / `EveryInterleaving` | 只看输入读完后的结果、任意输入前缀、还是任意事件交错下的每个时刻 |
| 观察 | `ObsBoundary` / `ObsContent` / `ObsSemantic` / `ObsFull` | 保持哪些性质 |
| 观察点 | `AtAccept` / `AtCommit` | 在接受还是提交时比较 |

已有配对定理（`Refine.NoSmuggle` 及其实例）按这个记法是：一条连接、输入读完（多数实现）、`Content`（方法、target、内容，不含字段值）、提交点。Host 等字段另有定理（`TwoHop.v`、`EnvoyPair.env_reads_hosts`）。

## 2. 抽象组合理论（阶段二）

阶段二全部在抽象符号流和合成协议上完成，不涉及任何 HTTP 实现。

### 2.1 Agreement（`CompAgree.v`）

`Observe.WellBehaved` 只说一个读者自己的决定是终局的，不说两个读者决定得一样。

- **`well_behaved_not_agree`**：两个读同一种符号流的读者（「在第一个满足 `stop` 的符号后切开」，`cut_reader`），都满足 `WellBehaved`（`cut_well_behaved`），但对输入 `[1; 0]` 一个切在 1、一个切在 2。稳定性是一致性的必要基础，不是充分条件。
- **`Agree R1 R2 fe fi rel`**：第二个读者读第一个的输入经翻译 `fi` 之后的结果（可以是另一种协议），两者都已决定时观察满足 `rel`。
- **`agree_from_end`**：两个行为良好的读者，只要在**已结束的输入**上一致，就在**任意更早的时刻**（两者都已决定时）一致。前提是翻译单调、输入总能补全成结束的输入。这是「完整输入上的结论」提升为「任意时刻的结论」的第一步。
- **报文读者** `mreader`（在 `CompStream.v`，不依赖 Observe）：从载体前端取一个请求，返回请求、剩余、是否随后关闭；`mstream` 在一条连接上反复取。**`mstream_comparable`**：两个报文读者只要「都接受时取出相关的请求并留下相同剩余」（`BoundaryAgree`），它们在任意载体上的请求序列就可比（其中一个是另一个的前缀）。`Stream.stream_comparable` 是它的 HTTP/1.1 实例。
- **与 Observe 的桥**：取前缀的报文读者（`mr_suffix`）作为 Observe 读者是 `WellBehaved` 当且仅当它前缀稳定（`mr_stable`）：`mr_well_behaved`、`stable_of_well_behaved`。

### 2.2 Refinement（`CompRefine.v`）

- **`faithful_mr R P mr`**：对类 `P` 中任一写出后接任意字节，接收方要么不接受，要么取出与写出在 `R` 下相关的请求并停在写出末尾（或吃掉剩余并关闭）；空载体上不接受。它把 `ReqFwd.faithful`、`ReqFwdDev.faithful_on`、`Expect.faithful_close_on` 统一成一个、对任意载体成立的定义。
- **`hop_safe`**：通用配对定理。忠实接收方取出的请求序列在 `R` 下是写出序列的前缀。
- **`prefix_by_trans`**：前缀序的传递性，关系按复合传递。
- 精化方向：后端一侧 `accept_subset mr' mr`（只在模型接受处接受，且结果相同）给出 `mstream_refine`（实现取出的是模型取出的前缀）和 `hop_refine_back`（模型满足的每个跳性质实现都满足）；前端一侧 `hop_refine_front`（写出类缩小保持忠实）。
- 反方向不可靠：`over_accept_unsound`（接收方比模型多接受）、`under_approx_sender_unsound`（前端模型比真实写出少）。

### 2.3 Composition（`CompCompose.v`）

A → B → C。记 `Safe R r s := prefix_by R r s`。

- **`Relay phi recvB sentB`**：B 按顺序转发它提交的请求的翻译 `phi`，不多也不乱序（可以提前停止）。打乱单连接顺序的连接池、重排的多路复用器不是这种中继。
- **`Compatible R1 phi R2 R3`**：`R1 b a -> R2 c (phi b) -> R3 c a`。所有跳用同一观察 `R` 时，一个**充分条件**是 `R` 传递且 `phi` 不出 `R`（`compatible_same`）；反方向不成立（`compatible_same_not_necessary`：`R a b := a = 0 ∧ b = 0`、`phi` 为恒等时 Compatible 成立而 `R (phi 1) 1` 不成立）。`phi` 为恒等时 Compatible 恰好等价于 `R` 传递（`compatible_id_iff_trans`）。
- **`safe_trans`**：`Safe(A,B) ∧ Relay ∧ Safe(B,C) ∧ Compatible → Safe(A,C)`，四种请求类型可以各不相同（跨协议）。
- **`chain_safe`**：任意多个中间组件。
- 下面三个前提各有反例说明不能去掉（`Safe` 两个前提显然不能去掉；其余组合方式没有逐一给出反例）：`relay_rewrite_breaks`（B 的改写超出观察范围，例如改了 authority）、`tolerance_breaks`（「相差至多一步」这种不传递的观察每跳成立、端到端不成立）、`reorder_breaks`（B 交换两个请求再转发，两跳都精确，端到端身份错位）。
- 组合分三个层级，结论不同：
  1. 两跳各自安全，作为关系组合：`safe_trans`、`chain_safe`，已证明，前提是 `Relay` 与 `Compatible`。
  2. 行为良好的读者前面接纯的、单调、保持结束的输入翻译（去帧层、解压、降级）：仍行为良好（`precompose_well_behaved`），一致性随之保持（`agree_precompose`）。
  3. 翻译自带状态（依赖一个独立推进的环境，例如解码表、降级代理的连接状态）：`WellBehaved` **不封闭**（`stateful_precompose_breaks`：行为良好的读者加单调的有状态翻译，组合后违反 `OtherStable`）。把组合读者「等本流输入」报告为「等另一方」（`lift_wait`）后封闭（`stateful_precompose_well_behaved`），因为翻译后的输入可以在本流输入不变时增长。
  两个各有状态的读者的一般闭包 `WB(A) ∧ WB(B) ∧ Compatible ⇒ WB(B∘A)` 没有证明；第 3 层是 A 的贡献是其状态的单调函数这一特例。

### 2.4 Trace Safety（`CompTrace.v`）

系统：一个前端、一条连接、一个后端报文读者。事件：前端提交一个写出（`EWrite`）；前端写出一部分后中止并**关闭连接**（`EAbort`，例如客户端在 body 中途离开）；网络交付若干字节（`EDeliver`）；后端读取已交付的部分（`ERead`）、拒绝或关闭（`EBClose`）。交付和读取任意交错。

- **`trace_safe`**：每个可达状态满足不变量 `Inv`。推论：
  - **`trace_prefix`**：任意时刻 `B_t ⪯ F_t`（后端已提交的是前端已提交的前缀）；
  - **`trace_boundary`**：连接未关闭时，后端恰好停在第 `|B_t|` 个写出的末尾。
- 前提只有两个：`faithful_tr`（忠实；关闭时至少吃掉整个写出）和 `accept_stable`（在载体前缀上作出的接受在整个载体上不变）。后者由 Observe 给出：`trace_safe_wb` 对任何取前缀的、`WellBehaved` 的报文读者成立（经 `stable_of_well_behaved`）。**正是稳定性把一次性定理提升到每个时刻**：后端对「目前已交付部分」作出的决定，就是对整个载体的决定。
- **连接终止影响请求归属**：`abort_reuse_breaks`。同一个忠实、稳定的后端（长度前缀载体 `lp_read`，`lp_faithful`、`lp_stable`、`lp_trace_safe` 说明定理不空），前端把写出 `[5;5;5]` 中止在第二个符号后**不关闭**而继续发 `[9]`，后端取出 `[5;1;9]`：一个谁也没写过的请求。中止后关闭是 `trace_safe` 用到的规则，去掉它结论不成立。

## 3. 已有 HTTP 定理作为实例（阶段三，`CompInst.v`）

### 3.1 原证明被通用定理替代

`mreader`、`mstream`、`mstream_comparable` 拆到不依赖 Observe 的 `CompStream.v`，HTTP 文件可以直接引用。下面五个连接级归纳证明**已从原文件删除**，改为通用定理加各自的前提：

| 原定理 | 现在的证明 | 协议特有的前提 |
| --- | --- | --- |
| `ReqFwd.be_stream_prefix` | `ReqFwd.be_stream_prefix_gen` → `CompRefine.hop_safe` | `faithful be` |
| `ReqFwdDev.be_stream_prefix_on` | 同上 | `faithful_on P be` |
| `Expect.be_stream_prefix_close` | 同上（`faithful_close_on` 就是 `faithful_cl`） | `faithful_close_on P be` |
| `TwoHop.fbe_stream_prefix` | `CompRefine.hop_safe`（关系取 `sees R`） | `ffaithful_on P R be` |
| `Stream.stream_fuel_comparable` | `CompStream.mstream_comparable` | 边界唯一 `spec_boundary_unique`（即 `Ambiguity.req_unique`） |

`CompInst.pair_step_is_hop_safe`、`stream_is_mstream` 写出这一归约；`accept_subset_nosmuggle` 是 `Refine` 的后端精化律经 `CompRefine.hop_refine_back` 读出。

### 3.2 复用统计

统计方法：在 `theories/` 下（不含 `Comp*.v`）逐条取定理的证明体，看是否直接引用上面五个引理或 `Refine.compose`、`compose_faithful_on`、`gamma_accept_subset`；再按名字做传递闭包（名字相同的定理会被合并计算，所以是近似值）。

| 指标 | 数 |
| --- | --- |
| 直接引用这些引理的定理 | 91（23 个文件） |
| 其中名字是配对定理（`pair_*`、`rpair_*`、`trans_pair_*`） | 77 |
| 传递依赖它们的定理 | 194 |
| 传递依赖它们的配对定理 / 全部配对定理 | **144 / 178（81%）** |

也就是说，178 条配对定理里有 144 条的连接级部分在阶段三已是一条通用定理的实例，协议特有的只剩每个实现一条 faithful 引理（写出类上的单次读法）。其余 34 条的接入见第 4 节；接入后（统计口径同上，再加 `CompSched` 的三条定理与 `pair_tac`），**179 条配对定理中 175 条**传递依赖通用定理。

### 3.3 只有通用理论才给出的新结论

- **`h1_trace_safe q`**：任意 RFC profile 的后端，在写出、中止后关闭、交付、读取任意交错下，每个时刻 `B_t ⪯ F_t`，且连接未关时后端停在写出边界上。前提由 `ReqFwd.faithful_spec` 与 `Prefix.spec_prefix_accept` 给出。后端读者 `spec_view_mr` 保留解析器的三种结果与关闭标志：`ONeedMore` 是等待（轨迹里的 `SReadMore`，不改变状态），`OReject` 关闭，接受时按解析器的关闭标志决定是否关闭。（第一版用的 `be_mr` 把等待并入拒绝、关闭标志固定为 false，见第 7 节。）
- **`h1_trace_batch q`**：执行对应。不论字节怎样分批交付、后端何时读，任一可达状态下后端已提交的请求，就是 RFC 流函数 `Stream.stream_fuel` 在当时整条线路上给出的前若干个（通用形式 `CompTrace.trace_batch`）。
- **`ngx_trace_safe lim early`、`ngx_trace_batch`**：nginx 后端的同一结论（前缀与开放连接上的边界，加执行对应），读者是 `NgxNgx.ngx_mr`（`NMore` 为等待，关闭标志为 `Connection: close` 或提前回应），前提是 `faithful_ngx` 与 `NgxNgx.ngx_req_ext`（解析器不往后看）。
- **`h1_chain`**：HTTP/1.1 两跳。两个后端各自忠实，中间件按顺序原样转发它读到的请求（`Relay`），则末端读到的是起点写出的前缀。**`h1_chain_ngx_hap`**：nginx 居中、HAProxy 在后。`Relay` 在这里是前提，不是对 nginx 的证明（见 `assurance.md` 第 1.1 节）。

## 4. 其余配对定理接入（`CompSched.v`）

阶段三之后没接上的 34 条走的是另外几种连接级归纳。逐一看过后归成三个通用定理，原文件里的归纳证明都删掉了，改为实例：

| 通用定理 | 说的是什么 | 实例（原定理，现在的证明） |
| --- | --- | --- |
| `CompSched.sched_safe` | 带状态的读者（状态随已读请求推进）、读到「切换」请求后剩余字节全是隧道：读到的请求是写出的前缀，隧道字节在关系 `Rr` 下等于前端写出的隧道 `z` | `Tunnel.tunnel_agree`（WebSocket / 101 升级，`Rr = eq`）、`NgxTomcat.tunnel_agree_close`（`Rr`：等于 `z` 或为空，后端提前关闭）、`ConnState.be_cstream_prefix_on`（按位置换 profile 的后端）、`RPair.rd_stream_prefix`（响应方向，状态是请求方法列表）；都经 `ReqFwd.be_sched_prefix` |
| `CompSched.abort_safe` | 前端写出一个请求的严格前缀后关闭：后端读到的是完整请求的前缀，半个请求不被接受 | `EnvoyPair.abort_then_close_on`、`Expect.abort_then_close` |
| `CompSched.rloop_safe` | 读切分循环：每次读入追加到缓冲区、从请求开头重新解析，读的切分任意；解析器不往后看（前缀稳定）即可 | `NgxNgx.ngx_rd_prefix`（`ngx_rd_rloop`：nginx 读循环就是 `rloop`） |

`HapFwdPos` 与 `NgxUri` 的 10 条经 `pair_tac` 调用 `be_stream_prefix`，阶段三的统计脚本没识别出策略里的调用，实际上早已是实例。

**没有接上的 4 条**：`NgxNode.pair_ngx_node_reads`、`pair_ngx_ws_node_cuts`、`pair_ngx_ws_node_listener`、`NgxH2Pair.pair_v2_ngx_node`，都经 `NgxNode.node_reads_prefix`。Node.js（llhttp）的读循环在没有 `upgrade` 监听器时遇到 Upgrade 字段会暂停，暂停点取决于读在哪里切开（前提 `cuts_ok`），结果不只依赖字节而依赖读的切分；`rloop_safe` 的前提恰好是「解析结果对追加稳定」，这个读者不满足。这不是证明技巧的问题：要接上，需要一个允许依赖切分的通用定理，留在原处更诚实。

## 5. 多路复用连接上的 Identity（`CompMux.v`）

HTTP/1.1 的请求按连接上的位置命名，`CompSpec.Identity` 逐位置比较。HTTP/2、HTTP/3 上不行：不同流的帧任意交错，一个逐流都正确的接收方提交请求的顺序可以和发送方无关。请求按流号命名（`IdH2`、`IdH3`）。

- **`MuxAgree R r s`**：对每个流号 `sid`，接收方在该流上的请求是发送方该流上请求的前缀（关系 `R`）。`mux_trans`：沿链路组合。
- **`mux_safe`**：逐流读者对发送方的写出忠实（`faithful_mr`），帧满足「每个流上的载荷连起来就是该流的写出」（`framed`，对交错方式不作任何要求），则 `MuxAgree` 成立。
- **`mux_positional_fails`**：上述前提都成立、`MuxAgree` 成立，但按位置的前缀关系不成立。所以按流号匹配不是放宽，是对多路复用连接唯一正确的陈述。
- **降级**：把提交的请求按顺序转发到一条 HTTP/1.1 连接上，第 `i` 个请求按位置 `i` 命名。`one_per_stream_id`：位置单射地对应流号，当且仅当没有流出现两次。`rq_one_per_stream`：逐流读者每个流至多给出一个请求时成立；`h3_downgrade_id` 是 HTTP/3 实例（`H3Wire.h3_at_most_one_request`）；`two_per_stream_breaks`：逐流读者在一个流上读出两个请求（在流的字节上跑 HTTP/1.1 解析器）时不成立。

## 6. QPACK 字段节按（流号, 序号）绑定

原来 `QpackH3.dq_conn` 带参数 `bind : bytes -> nat`，按字节决定一个字段节是连接上的哪一个，`h3_qpack_decides` 要假设 `bind` 指到本流已到达的字段节。`CompSpec.content_binding_not_injective` 已说明这种绑定一般不保持身份。现在改为按位置命名：

- `H3Msg.h3_outcome_q` 的解码器类型由 `bytes -> qdec` 改为 `nat -> bytes -> qdec`，头部字段节是序号 0，trailer 是序号 1；`dec_later` 等随之改为对 (序号, 字节)。
- `QpackH3.dq_conn sid c ord y`：取连接记录的、流 `sid` 上第 `ord` 个到达的字段节的标签（`sec_tags`），读它交付时保存的结果；字节 `y` 不参与选择（`dq_conn_by_name`）。连接记录的字段节就是事件里的到达顺序（`qc_run_secs`）。
- `h3_qpack_decides` 不再有关于 `bind` 的假设，换成「本流已有 1 个（有 trailer 时 2 个）字段节到达」。`Observe.h3q_reader` 与 `all_layers_well_behaved` 的参数由 `bind` 改为流号。
- **`bytes_binding_conflates`**：一个可达的连接，流 0 的头部字段节到达时解码成功，随后的插入逐出了它引用的条目，流 4 带着同样字节的头部字段节之后到达、解码失败。两个字段节结果不同，任何只看字节的解码器都至少对其中一个流给错答案。
- 验证驱动 `validation/xcheck/xcheck.ml` 原来按字节在本流的字段节里查标签（同一流上头部与 trailer 字节相同就会绑错），改为直接用 `dq_conn sid`；17 条 h3q 用例结果不变。

## 7. 第二轮评审（R01–R06）的修改

**R02 Trace 的语义保真。** `CompTrace.Step` 增加 `SReadMore`：解析器要更多输入时，读取不改变状态，后端等下一次交付（`read_more_noop`：这一步可以消去）。H1 与 nginx 实例改用保留三种结果和关闭标志的读者（第 3.3 节）。新增执行对应 `trace_batch`：可达状态下，增量读取提交的请求等于批量解析器 `mstream` 在当时整条线路上的输出前缀；H1 实例 `h1_trace_batch` 把它接到 `Stream.stream_fuel`。证明用的不变量 `JInv` 记录批量解析器前 `|B_t|` 步停在哪里、是否已关闭。

**R01 身份唯一性（`CompIdent.v`）。** `UniqueIds rs := NoDup (map lr_id rs)` 是独立性质：`[r, r]` 对 `[r, r]` 满足 `Identity`、`Order`、`Semantic`、`Full`，但身份重复（`identity_allows_duplicates`）。唯一性从身份生成器证明，不作假设：生成器 `Gen` 在 HTTP/1.1 上取连接上的下一个序号，HTTP/2、HTTP/3 只接受比该连接已用流号都大的流号（`stream_reuse_refused`），QPACK 字段节取流内下一个序号，gRPC 消息取流内下一个编号；可达状态的身份唯一（`generated_ids_unique`），同一身份不会被两次提交产生（`commit_once`）；内容、来源、字段完全相同的两个请求得到不同身份（`same_content_distinct_ids`）。身份唯一时身份决定请求，从而决定来源（`origin_functional`、`origin_of_id`）；接收方经 `Identity` 对应到唯一的发送方列表时自身也唯一（`identity_preserves_unique`）。

**R03 观察等价与改写分离（`CompObs.v`）。** `ObsEq K a b`：在维度集合 `K`（身份、来源、边界、内容、authority、各字段）上投影相等。它是等价关系（`obs_refl`、`obs_sym`、`obs_trans`、`obs_equivalence`），并随维度弱化（`obs_weaken`）；序列上的 `ObsBy K := prefix_by (ObsEq K)` 可传递（`obsby_trans`）、可弱化（`obsby_weaken`）。`rewrites` 是有方向的允许改写：加一个 Via 值这样的策略不自反、不对称、不传递（`rewrite_not_refl`、`rewrite_directed`、`rewrite_not_trans`），所以 `same_meaning` 读作「接收方的请求是发送方请求的允许改写」，不是等价。两者在不允许改写时重合：`Full rw_none N` 恰是所有维度上的 `ObsBy`（`full_none_obs`），`Semantic rw_none N` 恰是除边界外的 `ObsBy`（`semantic_none_obs`）。

**R04、R05** 见第 2.3 节：`compatible_same` 改述为充分条件并给反例；「每个前提都必要」限定到有反例的三个；组合分三层，有状态翻译下的反例与修正后的定理。

**R06 字段节身份的三个概念（`QpackH3.v`）。** 标签成员（旧前提 `bound_to`）、出现身份（流 `k` 上第 `ord` 个到达的字段节，`dq_conn`）、单射绑定分开陈述。连接现在拒绝重复的标签，可达状态上标签唯一（`qc_tags_unique`），所以出现身份是单射（`occurrence_injective`），且蕴含成员（`occurrence_is_member`）。成员不蕴含出现身份：一个可达连接上同一流的头部和 trailer 字段节字节相同、解码结果不同；对每个字节串都满足成员关系的按字节绑定存在，而任何按字节绑定都给两者同一答案，至少错一个（`membership_not_occurrence`）。所以旧前提可以满足，但不足以确定解码的是哪一个字段节；`content_binding_not_injective` 说的是另一件事（按内容的绑定不单射）。

## 8. 第三轮评审（N01–N04）的修改

**N01 开流与提交分离（`CompIdent.v`）。** 原生成器在提交时分配 H2/H3 身份并要求流号递增，与 `CompMux` 允许的乱序提交冲突（先开流 1、3，流 3 先完成）。现在 `Gen al st` 分开记录已分配的流身份 `al` 与已提交的请求 `st`：`GOpen` 开流时检查流号递增（`stream_reuse_refused`），`GCommitStream` 提交任一已开、未提交的流，计数器命名的请求（HTTP/1.1、QPACK、gRPC）仍在提交时命名。证明了已分配唯一（`allocated_unique`）、已提交唯一（`generated_ids_unique`、`commit_once`）、已提交的流身份都已分配（`committed_allocated`）；已开的流可以按任意顺序提交（`commit_any_order`）；评审的执行「开 1、开 3、交 3、交 1」可达且身份唯一（`out_of_order_commit_reachable`）。

**N02 字段节内容对应（`QpackH3.v`）。** `dq_conn` 按位置取字段节，不看请求流上的字节。两者之间的联系是 `SectionCorrespondence secof c sid ord y`：流 `sid` 上第 `ord` 个登记的结构化字段节 `s` 满足 `secof y s`，`secof` 是把字节解析成 `qsec` 的线上解析器（验证驱动里的 `parse_qsec`，它在到达时按当时的表解码 Required Insert Count），作为参数。证明了：一个位置只对应一个登记的字段节（`section_correspondence_unique`），一个登记的字段节只在一个位置（`section_position_unique`），解析器单射时对应的字节也唯一（`section_correspondence_bytes`）；连接推进后已有的对应保持（`section_correspondence_preserved`）；对应成立且得到非阻塞回答时，回答就是该字段节在某个不晚于当前的表上的解码（`dq_conn_sound`，用到标签唯一），请求流的头部字段节同理（`h3_header_sound`）。`h3_qpack_decides` 的进度结论不变；把它解释为解码正确，要加上对应关系这一前提。`secof` 本身没有 Rocq 实现，驱动里的解析器是否满足它是未验证的。

**N03 `lift_wait` 的精度。** `lift_wait` 是保守抽象：「已决定」原样保留（`lift_wait_decided`），两种等待被合并（`lift_wait_merges`），提升后的组合读者从不报告等本流输入（`stprecompose_no_waitself`），所以它的 `EndProgress` 是空的。`stateful_precompose_well_behaved` 只保证决定的稳定性；讨论等待原因、解除阻塞或进度时要看底层读者的状态。翻译不依赖自身状态时，不提升的精确分类本来就行为良好（`stprecompose_env_free_wb`），提升只是为状态依赖付出的代价。

**N04。** `ngx_trace_safe` 补上开放连接上的边界，与 `h1_trace_safe` 同形；第 1.7 节关于旧 `bind` 的推论已改写。

## 9. 协议实例化（I01–I05，基线 `158dffe` 之后）

第七轮评审把 `158dffe` 定为一致性基础理论的冻结基线，下一阶段改为证明具体协议执行满足抽象理论要求的条件。本阶段不改 `Comp*.v` 与 `QpackH3.v`，新结论都在 `Inst*.v` 里。

**I01 H1 完整逻辑请求（`InstH1.v`）。** 把（方法, target, 内容）投影扩展到 `lreq` 的全部维度：身份 `IdH1 conn i`、来源（按位置归属，H1 线上没有来源字段）、边界（读者停下的载体偏移，`mstream_at`）、内容（方法、target、版本、解码后内容）、权威（Host 值）、头部与 trailer 字段（按名字）；允许的改写只有字段值里 SP 串的长度（`W_h1`）。对任意 RFC profile，整段读取时后端是前端的 `Full` 前缀（`h1_full`，拆成七条：`h1_full_parts`；第 i 个请求的边界就是前 i+1 个写出的长度：`h1_read_end`）；任意交错下除边界外的全部维度是 `Semantic` 前缀，加上当前位置不变量（`h1_trace_semantic`）；前提可满足且结论不是空前缀（`h1_full_live`）。不观察：关闭标志、不同名字段的相对顺序、字段名大小写、chunk 扩展。实现后端只有（方法, target, 内容）的一致定理，所以字段维度目前只对 RFC 后端成立。

**I02 H2/H3 身份生成（`InstIdent.v`）。** `H2State.conn_recv` 从空连接出发的每次运行（HEADERS 让流离开 idle 记为开流，END_STREAM 结束对端半流记为提交；第八轮 P01 已改：远端半关闭只是传输层结束，见第 10 节）都是 `Gen` 的运行，对任意请求内容成立（`h2_reach_gen`），所以提交唯一（`h2_commits_unique`）、先开后交（`h2_committed_opened`）、开流唯一（`h2_opened_unique`）；评审的乱序执行在真实状态机上计算可达（`h2_out_of_order`），被重置的流不提交（`h2_reset_not_committed`）。HTTP/3 按 RFC 9000 §3.2 隐式开流、§4.6 流上限、FIN 只定一次建模（`QReach`；第八轮 P01 已把 FIN 与提交分开，见第 10 节），同样推出 `Gen`（`h3_reach_gen`、`h3_commits_unique`、`h3_out_of_order`）。评审提的小增强：`commit_any_order_gen` 让每个提交的请求带各自的内容、来源、边界与字段。

**I03 QPACK 三张表（`InstQpack.v`）。** 表相关的那一半解析器（RIC 与 Base，RFC 9204 §4.5.1）有了 Rocq 实现 `qsec_of_raw`，只读最大容量与插入数（`qsec_of_raw_dims`），同一前缀在不同插入数下给出不同 RIC（`raw_depends_on_arrival`）；表无关的那一半 `rawof` 仍是参数，`secof_at rawof t` 是按表 `t` 解析。`HRun` 给解码器连接的每次运行加上执行历史（每个事件生效的表、每个字段节到达时的表），与 `qc_run` 等价（`hrun_qc_run`、`qc_run_hrun`）。`dq_conn_sound_arrival`：字节按**到达时的表**对应到登记的字段节时，非阻塞结果是该字段节在**同一历史**中某张表上的解码，且 T_arrival ⊑ T_decode ⊑ T_current；到达表由历史唯一确定（`arrival_functional`）。三张表两两不同、用到达表解码会阻塞的运行：`three_tables_differ`。旧的 `dq_conn_sound` 是解析器不看表时的特例（`dq_conn_sound_free`）。

**I04 gRPC 跨层（`InstGrpc.v`）。** HTTP 请求身份 `IdH2 conn sid`、调用身份（逐跳的流）、消息身份 `IdGrpc conn sid i` 两两分开（`grpc_ids_distinct`）；消息按流内顺序、跨流任意交错提交是 `Gen` 的运行（`grpc_msgs_gen`），第 k 条消息得到 `IdGrpc conn s k`（`grpc_msgs_ids`）；消息身份与内容只由调用的内容字节决定，与 DATA 帧切分无关（`grpc_msgs_rechunk`、`grpc_msgs_full`、`grpc_frame_not_message`）；代理保持消息身份当且仅当对调用的流映射单射（原名 `grpc_proxy_msg_ids`，第八轮改名 `grpc_proxy_msg_id_space` 并补观测域，见第 10 节；反例 `grpc_merge_breaks`）；内容相同的两个调用身份不同（`grpc_same_content_distinct`）。

**I05 端到端审计（[`assurance-e2e.md`](assurance-e2e.md)）。** 18 条顶层定理逐条列出依赖的已证引理（P）、陈述里的模型前提（M）与外部实现假设（X），汇总为 A1–A12（第八轮加 A13）；`scripts/check-e2e.sh` 在 CI 中核对这 18 条（第八轮起 25 条，并加了关键定义快照）的陈述与 `docs/e2e-statements.txt` 一致且不依赖公理。审计的结论：全链路目前是逐段定理加显式粘合前提，其中「降级写出顺序与流提交顺序的对应」和「完整维度推广到实现写出类与实现后端」两处还没有定理，`Relay` 与 gRPC 代理单射没有证据。

## 10. 第八轮评审整改（P01–P04）

**P01 开流、传输层结束、请求提交分开（`InstIdent.v`）。** 上一版把 H2 远端半关闭、H3 FIN 当作提交。RFC 9113 §6.2 允许 HEADERS 带 END_STREAM 而不带 END_HEADERS，字段块在 CONTINUATION 中继续（仓库里已有 `H2State.ex_headers_es_then_continuation`）；RFC 9000 §3.2 区分 Size Known 与 Data Recvd，HTTP/3 还要解析与 QPACK 解码决定。现在 `H2Reach c al en hb rs cm` 分开记录开流 `al`、远端半流结束 `en`、未完成字段块 `hb`、重置 `rs`、提交 `cm`，提交要求流已开、字段块完整、未重置、未提交过，store-and-forward 档另要求 `en`，early-forwarding 档字段块完整即提交。`h2_reach_gen` 仍推出 `Gen`；`h2_committed_opened_ended`：Committed ⇒ Opened（及 store-and-forward 下 ⇒ TransportEnded）；`h2_commit_step` / `h2_commit_when_complete`：提交步的充要条件；`h2_continuation_delays_commit`、`h2_trailers_delay_commit`：END_STREAM 先于 END_HEADERS 时不提交，CONTINUATION 结束字段块时才提交；`h2_early_commit`：early 档。H3 的 `QReach n sk dr cm` 分开 Size Known、Data Recvd 与提交，提交要求 `decided`（HTTP/3 + QPACK 已决定）且 store-and-forward 下 Data Recvd：`h3_committed_complete`、`h3_fin_not_commit`、`h3_undecided_never_committed`；`decided` 的一个实例 `h3_decided_at` 来自 QPACK 连接状态，`h3_decided_stable` 证明它沿运行保持。

**P02 位置归属与独立来源记录（`InstH1.v`）。** `h1_full` 中两端共用 `orgs`，来源相等是构造性的。`h1_full_indep`：前端记录 `orgsF`、后端记录 `orgsB` 独立时，两者在后端读到的位置上一致就有 `Full`；`h1_identity_origin`：`Identity` 反过来迫使一致；`h1_origin_mismatch`：活例上两份记录不一致时 `Identity` 失败。H1 的位置映射 μ 是恒等。审计新增外部假设 A13。

**P03 潜在消息身份域与实际消息域（`InstGrpc.v`）。** `grpc_proxy_msg_ids` 改名为 `grpc_proxy_msg_id_space`，说明它在潜在空间 `msgs_on` 上（反方向用 k = 0）；新增观测域 `obs_msgs dom nm`：`grpc_proxy_obs_msg_ids`（单射 ⇒ 观测到的消息身份保持）、`grpc_obs_converse_fails`（反方向在观测域上不成立：无消息的调用）、`grpc_obs_iff`（每个调用至少一条消息时等价）。消息的 `lr_end` 从消息序号改为调用内容中的字节偏移（`msg_ends`），`grpc_msg_ends_body` 证明最后一条消息结束于消息体末尾。

**P04 CI 保证范围（`scripts/check-e2e.sh`）。** 新增关键定义清单 `scripts/e2e-definitions.txt` 与定义体快照 `docs/e2e-definitions.txt`（`qw_ok`、`W_h1`、`Full`、`Identity`、`H2Reach`、`QReach`、`HRun`、`ArrivalCorrespondence`、`Relay` 等 27 个），以及 `assurance-e2e.md` 末尾的指纹表（每条陈述、每个定义体的 sha256 前缀）。脚本检查陈述、定义体与指纹表都是当前的；不检查未列入清单的下层定义，也不检查文档文字是否仍准确，这一点在审计文档第 0.1 节明说，原先「必须同时改 M 列」的说法已删去。

## 11. 第九轮评审整改（Q01–Q03）

**Q01 决定不等于接受（`InstIdent.v`）。** `h3_decided_at` 只说明第一个字段节不再 blocked，`QdErr` 也满足（`h3_header_decided_not_accepted`，用 `QpackH3.bytes_binding_conflates` 的可达状态）。现在分开 `HeaderDecided`、`HeaderAccepted`、`MessageDecided`、`RequestAccepted`，后者直接是 `h3_outcome_q = OAccept q`（`request_accepted_parts`）。store-and-forward 的提交要求 Data Recvd 与 `RequestAccepted`，early-forwarding 要求 `HeaderAccepted`；首部解码错误的流两档都不提交（`h3x_decode_error_never_committed`）。

**Q02 提交绑定到执行时刻（`InstIdent.v`）。** `H3X` 把传输事件、请求流字节与 QPACK 连接的 `qc_step` 放进同一次执行，提交条件取当时的连接状态与字节，并记入日志。`h3x_commit_accepted`：已提交的流在提交时刻的状态上被接受，且之后任何状态给出同一个请求；`h3x_commit_header`：early 档首部在提交时刻已接受且保持；`h3x_qreach`、`h3x_reach_gen`：仍是 `QReach` 与 `Gen` 的运行；`h3x_live`：非空见证。

**Q03 审计名称检查（`scripts/check-e2e.sh`）。** 名称检查先剔除自动生成的指纹表，只在正文里找。清单增加 4 条定理、6 个定义（共 29 条、33 个）。

## 12. 端到端组合与旧证明迁移（E01–E06，基线 `3540ecc`）

基础语义冻结，本阶段只在新文件里加定理。**E01–E02**（`Legacy.v`，[`legacy-proof-audit.md`](legacy-proof-audit.md)）：180 条配对定理按 A/B/C/D 分类，旧结论形状经 `legacy_shape_obsby` 成为 `ObsBy K_old`，`Full` 推出旧结论，反方向在 Host、边界、版本上不成立，旧读者不看关闭标志。**E03**（`ProfileRefine.v`，[`profile-refinement.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/profile-refinement.md)）：带观察映射的语义精化 `RefinesBy` 与安全保持；更严格的 Profile 是精化，兼容扩展不是。**E04**（`CrossId.v`）：`h3x_downgrade_id`、`h2_downgrade_id` 在协议运行上重证降级映射（取代 `CompMux.h3_downgrade_id`），`h3x_h1_identity` 把 H3X 提交与 H1 `Full` 接起来，写出顺序是命名前提 `DowngradeOrder`，随后在 `DownOrder.v` 的「提交即转发」运行 `H3XF` / `H2ReachF` 上证明（`h3xf_downgrade_order`、`h3xf_h1_identity`、`h2f_h1_identity`，nginx 的 H3 翻译见 `ngx_h3_downgrade`）；提交与写出分开调度时只有 FIFO 保序（`qsched_fifo_order`，`qsched_pool_breaks`）。评审 R01–R06 之后：E2E 加了逐跳身份映射的 `e2e_safe_mapped`（旧的 `IdCorr` 由两端唯一性直接推出，`idcorr_of_unique`）与任意位置临时事件的 `LifecycleSafe`；`LegacyBridge.v` 给 147 条形状定理各一个内核检查的桥接实例；`H3Live.v` 给出字节与字段节对应的提交见证。**E05**（`E2E.v`）：任意个中间件的 `e2e_system`，前提逐跳陈述，`e2e_relay_needed`、`e2e_trans_needed` 说明不循环；H1 两跳实例 `h1_chain_full`。**E06**（[`trusted-base.md`](trusted-base.md)）：前提分为 Proved / Model / External / Unresolved，U1–U6。
