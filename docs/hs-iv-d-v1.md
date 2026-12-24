# HTTP 标准安全性 HS-IV-D（HS156–HS164）：把单次交换的客户端字节接进发送方位置

HS 从 HS-IV-C3-C 之后进入等待：协议语义（HF）与安全定义（SD-II）都在动，HS 不再自行给缺失的语义写替代读法。本轮按「有限恢复、范围只做单次交换」的指示做一件事——**把协议线描述一次客户端写入的那种方式，当作 HS 的发送方类，并在它上面证明 HS 的目标性质**——另外核对 HF-III-A（PR #649）实际交付了什么，逐条更新 HS-D1 到 HS-D6。

本轮**没有**扩展执行模型（仍是 HS 自己的 `HSMain.gexec`），**没有**触碰多请求、持久连接、Expect 时序与代理。评审期间 #649 合入了 main（合并提交 `56d564c7`），于是本轮直接导入 `HFOctets`，发送方类用协议线自己的定义写成，不再留两份同文本的定义。

Rocq 改动：新增 `theories/HSOct.v`（17 条结果）。HS 十八个文件<!-- hs-count: HSBridge HSConn HSCons HSDomain HSExec HSHead HSKeep HSLife HSMain HSObl HSObs HSOct HSProto HSRecv HSRel HSResp HSSend HSSpec = 541 -->共有 541 条定理、引理与推论，无公理、无未完成证明。SD 1.0 与 HS-Proto v1.0 冻结清单未改。

## 0. 四问答复

**问一：形式化的 HTTP 协议本身是否保证不会发生请求走私？**
结论没有变化：在本项目已经写出的那几个执行域上**是**；对「完整的形式化 HTTP/1.1」**仍然 OPEN**。本轮新增的是同一条结论在一个**新的发送方类**上的版本：发送方不再由某个写方记录加序列化函数给出，而是由「这串字节对严格读方拼出一条请求」这个条件给出（`HSOct.hs_octet_no`）。

**问二：如果不能，需要补充什么条件？**
缺的仍然不是 HS 能自己补的条件。本轮把 HS-D1 到 HS-D6 按 #649 的实际交付物重新登记（第 3 节）：发送侧的字节描述**已经可用**，连接生命周期（多请求、复用、Expect 时序、代理）**仍然没有**。

**问三：是否已经形式化证明？**
是。`scripts/check-hs.sh` 逐条检查 541 条结果都闭合在全局上下文中（无公理、无 `Admitted`），并核对 HS 导入闭包里的 231 个模块都在 `origin/main`。

**问四：原始命题是否已经回答？**
没有。`∀τ∈𝓔_HTTP, ¬ChainSmuggling(π(τ))` 仍然只在已写出的域上成立。本轮正式 RFC 语义覆盖的范围增长很小：发送方一侧的**刻画方式**换成了协议线的那一种，接收方一侧与执行模型都没有变。

## 1. 本轮的正式结果

新文件 `theories/HSOct.v`。核心定义就是 HF-III-A 的 `HFOctets.ReqOctets`（#649 已合入 main，本文件直接导入）；`SendsOctets` 是同一句话在 HS 这边的写法，`sends_octets_req_octets` 把两者等同起来，所以不存在两份会各自漂移的定义：

```coq
Definition SendsOctets (p : Profile) (u : bytes) (q : request) (close : bool) : Prop :=
  u <> [] /\ forall z, Req p (u ++ z) q z close.

Definition OctetSender (u : bytes) : Prop := exists q c, ReqOctets strict u q c.
```

| 编号 | 名字 | 陈述 | 依据 |
| --- | --- | --- | --- |
| HS156 | `hs_octet_no` | 发送方类为 `OctetSender`、接收方为 `HSDomain.ReaderCompliant` 的域上 `HSNo`（推论 `hs_octet_not_yes`） | `HSMain.hs_h1_reduction`；自定界条件由 `Ambiguity.req_unique` 经 `HSSend.selfdelim_of_req` 得到 |
| HS157 | `xw_octets`、`xw_octet_sender` | OWS 层 `HSSend.xw_ok` 的每一个写，其字节都拼出它自己的请求，因而落在 `OctetSender` 里 | `HSSend.xw_roundtrip`（严格读方读回）＋请求行非空 |
| HS158 | `octet_sender_get`、`hs_octet_nonvacuous` | 域非空；两条消息、严格读方 `be_spec strict` 的一条执行里读方消息恰为 2，且没有链式走私 | `Sound.exec_fuel_sound` 给出具体见证，`HSDomain.spec_reader_compliant` 给出读方条件 |
| HS159 | `h1v2_not_octets` | `xw_ext` 是 H1-v2 的写，但它的字节**不**在 `OctetSender` 里（严格读方 501 拒绝，拼不出请求） | `HSSend.xw_ext_strict_rejects` ＋ `Main.spec_complete` |
| HS160 | `octets_not_h1v2` | `u10`（`GET / HTTP/1.0`，无字段）在 `OctetSender` 里，但不是任何 H1-v2 写的字节 | `HSSend.rfc_sends_roundtrip` ＋ `Ambiguity.req_unique`（版本分量 `(1,1) ≠ (1,0)`） |
| HS161 | `hs_octet_boundary` | 把 NO 背后的两条载体性质（`HopSI` 与 `Exclusive`）单独陈述出来 | `HSMain.gpi_boundary` |
| HS162 | `octet_one_cut` | 该类是前缀自由的：同一条流上它的两条消息不会在不同位置结束 | `Ambiguity.req_unique` ＋ `app_inv_tail` |
| HS163 | `sends_octets_req_octets`、`octet_sender_sends` | `SendsOctets` 与 `HFOctets.ReqOctets` 是同一句话 | 两边文本相同，按定义展开即得 |
| HS164 | `octets_not_spec_sends` | `u10` 在 `OctetSender` 里而不在 `HSSpec.SpecSends` 里：字节类**不**包含在规范发送方域里（HS-F76） | `HSSpec.spec_sends_covered` ＋ `octets_not_h1v2`，不需要语法反演 |

量化范围先说清楚（HS-F77）。被接过来的 `OctetSender` 是关于**一次**请求写入的条件：那串字节，在任意后缀下。`GCompliant` 再要求 `Forall OctetSender (gx_ws t k)`，所以目标定理覆盖的是**由这类写入组成的任意有限列表**（非空见证 `t_oct` 用的就是两条报文），量化范围并不比 HS 旧的那些域窄。没有覆盖的是**连接**那一层：一条连接上多次交换的应答、持久连接的生命周期、哪条响应属于哪条请求。三句话的分工是：HF 接入的层次是单次请求写入的字节语义；HS 的安全定理覆盖这类写入组成的有限列表；HF 的多次交换、持久连接生命周期与响应归属尚未接入。

另外两点，免得被读成更强的结论：

- **这不是「HF 的客户端都不会走私」。** 被接过来的只有发送方一侧的刻画方式。执行模型仍是 HS 的 `gexec`（一串写、一个后端、一个 fuel），接收方条件仍是 `ReaderCompliant`。HF 的 `Trip`、`Answers`、`Compliant` 没有出现在证明里。
- **HS159 与 HS160 合起来说明两个发送方类不可比**，所以 H1-v2 上的 NO 定理对 `OctetSender` 不成立、反之亦然。这不是坏消息，但也不是进展：它只是说明这两个域各自需要自己的 NO 定理，而两条都已经有了。`OctetSender` 比 H1-v2 多出 HTTP/1.0 一类消息，少掉严格读方拒绝的编码扩展一类消息。

## 2. HF-III-A（#649）实际交付了什么

核对的是 #649（提交 `325e79d`，已合入 main，合并提交 `56d564c7`），对照合入前 main 的文件清单，新增七个文件：`HFOctets.v`、`HFServerRead.v`、`HFClientRead.v`、`HFAssoc.v`、`HFDuplex.v`、`HFDuplexEx.v`、`HFWaits.v`。HS 这边用得上的入口（都已逐个在源码里看过，不是只看报告）：

| 名字 | 文件 | HS 的用法 |
| --- | --- | --- |
| `ReqOctets`、`req_octets`、`req_one_cut` | `HFOctets.v` | 本轮 `SendsOctets` 的文本来源；`req_one_cut` 与 HS162 是同一件事在两边的说法 |
| `ServerSays`、`server_reads` | `HFServerRead.v` | 接收方一侧的强义务，HS 尚未接 |
| `ClientSays`、`client_reads` | `HFClientRead.v` | 客户端读响应，HS 尚未接 |
| `Answers`、`close_is_last` | `HFAssoc.v` | 请求与响应的关联，HS 的响应事件仍是抽象的 |
| `Trip`、`trip_source`、`trip_reuse`、`Compliant` | `HFDuplex.v` | 一次完整交换；HS 还没有把自己的执行映射过去 |

**Expect／100-continue：HF-III-A 没有覆盖。** 全部七个文件里与 Expect 有关的只有一处——`HFServerRead.v` 里 417 的义务（`st = 417 -> ExpectOther x`），那是状态码准入，不是 100-continue 的时序语义。所以 HS-D1、HS-D2 不动，继续等 HF-III-E。

## 3. HS-D1 到 HS-D6 的状态（按 #649 的交付物逐条）

| 编号 | 需要的定义 | 本轮状态 | 变化 |
| --- | --- | --- | --- |
| HS-D1 | Expect 字段的列表语义 | **部分接入**（发送方一侧，`HSBridge`）；接收方一侧仍是整值读法 | 不变。HF-III-A 没有 Expect 语义 |
| HS-D2 | §10.1.1 的完整发送方义务（发送时序、内容存在性） | 没有 | 不变，等 HF-III-E |
| HS-D3 | §9.3 的正式语义（读完内容或关闭、复用前读完响应） | 仍然没有可引用的定义。`HFDuplex.trip_reuse` 只讲一次交换之后能否复用，不是连接生命周期的义务 | 评审说「部分具备」，核对后 HS 这边仍登记为**不可引用**：HS 需要的是跨多次交换的条件，#649 给的是单次交换的 |
| HS-D4 | 响应决策的规范语义 | 方法、状态码、条件已在 main；`HFAssoc.Answers` 给出请求与响应的关联 | 有可复用基础，HS 本轮未用（HS 的响应事件仍是抽象的） |
| HS-D5 | 带响应字节的执行语义 | 单次交换具备（`HFDuplex.Trip` 两个方向都是字节），完整连接没有 | 从「没有」改为「单次交换具备、未接入」。`npi` 的响应盲区（`HSBridge.npi_response_blind`）仍在 |
| HS-D6 | 请求方向写方类的对应 | **部分建立**，按 HS-F75 拆成四条分别登记（下表） | 不整体关闭 |

HS-F75：本轮实际证明的对应与原先登记的对象不是同一个发送方类（原先写的是 `SpecSends` ⇄ SD-II 的 `qw_ok_ctl`），所以拆开登记：

| 编号 | 对应关系 | 状态 |
| --- | --- | --- |
| HS-D6a | `HSSend.xw_ok` ⇒ `OctetSender`（`HSOct.xw_octets`，配合 `HSOct.octet_one_cut` 的前缀自由） | **已证** |
| HS-D6b | `OctetSender` 与 `HSSpec.SpecSends` | **部分可判定**：`OctetSender ⊄ SpecSends` 已证（`HSOct.octets_not_spec_sends`），反方向 OPEN（需要语法反演，HS-O26） |
| HS-D6c | SD-II 的 `ReqFwdDev.qw_ok_ctl` 与 HF 的发送方类 | **OPEN**。`H1Joint.H1Exec` 要的正是 `Forall qw_ok_ctl (h_ws u)`，而 HS 的 `xw_ok` 用的是 OWS 层的字段条件与 trim 后的分帧条件，两者没有对应 |
| HS-D6d | HF 实际执行里的客户端写入与 HS 的发送方类 | **尚未正式接入**：`HFDuplex.Trip` 的 `t_sent` 字段已经是 `ReqOctets strict u q c`，可以直接提取，但本轮没有从任何执行记录里提取过 |

所以不能说「HF 的客户端写入都落在 HS 的发送方域里」，也不能说原 HS-D6 已经关闭。

## 4. SD-II 的 `h1_live` 与 `hx_wf` 盘点

两条都在 main 上，都以 `H1Joint.H1Exec u` 为前提：

- `SIChk.hx_wf : H1Joint.H1Exec u -> SrcWF (H1Joint.hxe u chk)`
- `SHAuth.h1_live : H1Joint.H1Exec u -> R3int … -> R3dec_live …`

它们是 SD-II **自己那个 H1 联合执行模型**的性质。HS 要用，先得把 `HSMain.gexec` 的执行映射进 `H1Joint.H1Exec`，那个映射不存在，本轮也没有建。所以本轮**没有引用**这两条，只做登记。

SD-II-J（#652）已经合入 main（`e45698db`），`SJJoint.sh1_h1` 现在**可以正式引用**，引用时要连同它的适用域一起写：两个组件、一跳、步骤为恒等（`P1 g d rn`，`g`、`d`、`rn` 任意）；后端用 RFC 配置读取并按读取次序逐个回答；视图执行为 `hxe u chk`，`chk` 任意，每个读取都记为 used；一条连接，没有改写、多跳、乱序回答，也不涉及 HTTP/2。它同样以 `H1Joint.H1Exec` 为前提，所以对 HS 的门槛还是 `qw_ok_ctl`（HS-D6c）。本轮没有引用它。

## 5. 本轮没有做的事

- 没有把 HF 的 `Trip`／`Compliant` 当作 HS 的执行模型，也没有从它们推出 HS 的观察；
- 没有做 `Req strict` 到 `SpecSends` 的语法反演（`SpecSends ⊆ OctetSender` 因此仍 OPEN，HS-O26；反向不需要它，见 HS164）；
- 没有碰多请求、流水线、持久连接、Expect 时序、代理；
- 没有改动任何冻结定义，没有新建辅助模型；
- 没有启动 HS163 以后的工作。

## 6. 未解决问题登记

编号接着上一轮的 HS-O22 往下排（HS-F78：HS-O23–HS-O25 在之前的轮次里已经有确定含义，不再重复使用）。

- **HS-O26**：`SpecSends ⊆ OctetSender` 没有结论。反向已经有了（`HSOct.octets_not_spec_sends`，HS164）；这一向要么做 `Req strict` 到结构化描述的语法反演，要么另找路径——`SpecSends` 的读回用的是 `p_tc`（比 `strict` 宽），所以不能照搬既有的读回定理。
- **HS-O27**：`hs_octet_no` 的接收方条件仍是 `ReaderCompliant`（每次接受都是一次 `Allowed` 接受），不是 HF 的 `HFServerRead.ServerSays`。两者没有比较过。
- **HS-O28**：`octet_one_cut` 是「同一条流上」的前缀自由，它不蕴含连接层的任何东西；多次交换之间的边界仍然没有定义。
- ~~**HS-O29**：`SendsOctets` 与 `HFOctets.ReqOctets` 是两份同文本的定义。~~ **已关闭**：#649 合入 main 后本文件直接导入 `HFOctets`，`OctetSender` 用 `ReqOctets` 写成，`sends_octets_req_octets`（HS163）给出两种写法的等价。

## 7. 复现

```
nix develop --command bash -c 'dune build theories/HSOct.vo'
nix develop --command bash -c 'scripts/check-hs.sh'
```

`check-hs.sh` 会检查：HS 十八个文件无 `Admitted`、无公理声明，导入白名单，导入闭包与 `origin/main` 的差异，541 条结果逐条 `Print Assumptions`，以及 SD 1.0／HS-Proto v1.0 冻结文本未改。

## 8. 关于 RFC 条文

本会话的网络白名单不含 RFC 原文站点，本轮**没有**独立抓取过 RFC 9110／9112 的条文。文中提到的条款号沿用项目既有文件里的标注。
