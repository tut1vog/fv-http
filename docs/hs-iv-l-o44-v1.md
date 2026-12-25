# HS-IV-L：接入 HS-O44，三条归属命题各自判定（HS233 到 HS240）

HF #681 把 HS-O44 在 HF 一侧闭合：正常 FIN 的双端对应、空闲连接与不完整请求分离、连接级 408 有独立来源并与请求级记录分开计数（`HFSeq.entry` 的 `Idled` 构造子）。评审要求 HS 同时公布三条命题，并特别关注 `idle_crosses` 对三者各自的影响。本轮给出三条命题的定义与判定。

（编号与文件：HS225–HS231 在 [`hs-iv-l-a-v1.md`](hs-iv-l-a-v1.md)，HS232 在 [`hs-iv-l-b-v1.md`](hs-iv-l-b-v1.md)，HS-F107 指出的流水线缺口在 [`hs-iv-l-c-v1.md`](hs-iv-l-c-v1.md)，本文是 HS233–HS240。）

三条命题，三个答案。**判定都带适用域**（HS-F117）：

| 命题 | 含义 | 判定 | 已证适用域 |
| --- | --- | --- | --- |
| `HSParse.StrictAttrib`（冻结，未改一字） | 同序号的 `c_sent` 与 `s_said` 对应 | **YES**，而且**看不见**这次交叉 | `Steady ∧ HeadKnown`，或 `JRun ∧ NoRefusal`。`JRun` 单独是否足够：**OPEN** |
| `HSAttrib.RequestAttrib` | 响应来自服务器日志里**那条请求的**请求级记录 | **NO** | 反例落在 `Steady ∧ Framings` 之内（`idle_crosses`；连接完全关闭后的 `idle_shut` 同样）。恢复条件见第 3a 节 |
| `HSAttrib.ExceptionAttrib` | 同上，但允许「连接自己的记录」作为具名例外 | **YES** | 与冻结命题**完全相同**：在 `JRun` 上两者等价（HS251）。所以 `JRun → ExceptionAttrib` 同样 **OPEN** |

另外两条：`RequestAttrib` 在服务器既没拒绝也没空闲应答的运行上成立（`request_attrib_no_refusal`）；而在 `RequestAttrib` 失败的那条运行上，**请求方向的 SD 1.0 边界安全照旧成立**（`idle_no_smuggling`）——所以这次交叉本身不是 SD 1.0 的请求走私。

Rocq 改动：新增 `theories/HSAttrib.v`（15 条结果）。HS 二十九个文件<!-- hs-count: HSAnswer HSAttrib HSBridge HSChain HSConn HSCons HSDomain HSExec HSHead HSJoint HSKeep HSLife HSMain HSObl HSObs HSOct HSParse HSPipe HSProto HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 726 -->共有 726 条定理、引理与推论，无公理、无未完成证明。SD 1.0 与 HS-Proto v1.0 冻结清单未改，HF 与 SD-II 的定义一行未动；没有删除 408、没有重新标记来源、也没有加强 `Steady`。

## 1. 本轮任务与完成情况

| 编号 | 任务 | 完成情况 |
| --- | --- | --- |
| HS233 | 在 #681 定义上复核 HS 既有定理 | **已完成**：把 main 并入本线后，`HSAnswer`、`HSRefuse`、`HSSpan`、`HSParse`、`HSRead`、`HSPipe`、`HSTrack`、`HSChain`、`HSJoint` 全部**原样编译通过**，一条证明都不用改 |
| HS234 | 重新判定 `JRun → Steady` | **已完成**：仍然 **NO**（`jrun_not_steady`，由陈述未改的 `HSRefuse.done_can_pass_sent` 得到，HF 换成新的 `ref_run` 证明） |
| HS235 | 分别建立请求级、连接级与总记录数量界 | **已完成**：`log_bounds` |
| HS236 | 保持已有 `StrictAttrib` 定义，分类 `idle_crosses` | **已完成**：定义未动，见证上它**成立**（`request_attrib_fails` 的第三个分量） |
| HS237 | 定义并判定 `RequestAttrib` | **已完成**：**NO**（`request_attrib_fails`）；正面条件 `request_attrib_no_refusal` |
| HS238 | 定义并判定 `ExceptionAttrib` | **已完成**：**YES**（`exception_attrib_head`、`exception_attrib_no_refusal`） |
| HS239 | 连接级响应对 SD 1.0 与 SD-II 边界性质的影响 | **已完成**（SD 1.0 一侧）：`idle_no_smuggling`；SD-II 一侧见第 6 节，仍 OPEN |
| HS240 | 联合公布三条命题 | **已完成**：`hs_attrib_three` ＋ 开头那张表 |
| HS251（HS-F113） | 例外归属与冻结归属的等价性 | **已完成**：`exception_strict_iff` |
| HS252（HS-F114） | 请求级归属的充要条件 | **已完成**：`NoIdleRead` ＋ `request_strict_iff`、`request_iff_no_idle_read` |
| HS253（HS-F115） | 允许请求级拒绝的充分条件 | **已完成**，已机证（不再只是待验证）：`request_attrib_no_idled` |
| HS254（HS-F116） | 完整关闭见证 | **已完成**：`request_attrib_fails_shut` |
| HS255（HS-F117） | 统一结论范围 | **已完成**：开头的表、第 3a 节、第 5 节、第 6 节都带适用域 |

## 2. HS235：三种记录的数量界

```coq
Theorem log_bounds c d k s : JRun c d jfresh (k, s) ->
  (forall i a, nth_error (s_log s) i = Some a -> asked a = true -> i < length (c_sent k)) /\
  (forall i a, nth_error (s_log s) i = Some a -> asked a = false ->
     (exists m, a = Idled m) /\ S i = length (s_log s) /\ s_mode s = Halted) /\
  length (s_log s) <= S (length (c_sent k)).
```

读法：**请求级记录**（`HFSeq.asked` 为真，即 `Took` 或 `Refused`）的序号一定落在客户端自己发过的请求范围内；**不是请求级的记录**只能是连接自己的那条（`Idled`），它是日志的最后一条，而且服务器在那里已经停了；因此总数最多是「请求数 ＋ 1」。前两条分别是 `HFMulti.conn_asked` 与 `HFMulti.conn_log_split` 的直接推论，第三条是长度相加。

这三条就是把「请求级、连接级、总数」三个界分开说清楚，`Idled` 不会混进请求级计数里。

## 3. HS237：`RequestAttrib` 判定为 NO

```coq
Definition RequestAttrib (k : cconn) (s : sconn) : Prop :=
  forall i r', RespRead k i r' ->
    exists q r a, nth_error (c_sent k) i = Some q /\ nth_error (s_log s) i = Some a /\ asked a = true /\
      RespDecided s i r /\ SentAs r r'.
```

与冻结的 `StrictAttrib` 相比，多的就是中间那两条：**该序号在服务器日志里有记录，而且那条记录是请求级的**。

```coq
Theorem request_attrib_fails :
  exists c d k s, Steady c d (k, s) /\ Framings k s /\ StrictAttrib k s /\ ExceptionAttrib k s /\ ~ RequestAttrib k s.
```

见证就是 `HFMultiEx.idle_crosses`：客户端发出 GET，服务器在它到达之前放弃等待，写出连接自己的 408 并关闭；客户端把它读成自己第一条请求的响应。于是 `s_log = [Idled m]`、`s_said = [[r408]]`、`c_sent = [gq]`、`c_got = [(0, r408)]`，`Steady` 与 `Framings` 都成立。在序号 0 上：

- `StrictAttrib` 要的是「`c_sent` 第 0 条存在」加「`s_said` 第 0 组里有这条响应」——两样都有，所以它**成立**，看不出任何异常。
- `RequestAttrib` 还要「日志第 0 条是请求级记录」——而那是 `Idled m`，`asked (Idled m) = false`，所以它**不成立**。

这就是评审预期的那个否定答案，现在是机证的：**即使双方都遵守形式化的 HTTP 语义，客户端记下的响应也未必是服务器针对对应请求产生的响应。**

正面一侧：

```coq
Theorem request_attrib_no_refusal c d k s : JRun c d jfresh (k, s) -> NoRefusal s -> RequestAttrib k s.
```

`HSAnswer.NoRefusal` 在新定义下要求每条记录都是 `Took`，因此也排除了 `Idled`（HF-F90 已登记这一变化：在无 `Idled` 的日志上它与旧定义等价，`HFMulti.took_no_idled`）。所以「服务器既没有请求级拒绝、也没有连接级应答」的运行上，归属是请求级的。

## 3a. HS251 到 HS253：等价性与精确的恢复条件

**HS251（HS-F113）**：在可达运行上，例外归属与冻结归属是**同一条命题**。

```coq
Theorem exception_strict_iff c d k s : JRun c d jfresh (k, s) -> (ExceptionAttrib k s <-> StrictAttrib k s).
```

正向是删掉多出来的日志条件；反向由 `resp_read_entry` 取出该序号的日志记录、再由 `log_bounds` 分类。这说明例外条款要求的结构条件**已经由 HF 的执行语义保证**：`ExceptionAttrib` 的贡献是讲清楚冻结命题允许哪种来源，而不是在可达执行上更强或更弱。于是「`JRun → ExceptionAttrib`」与「`JRun → StrictAttrib`」一样仍然 OPEN。

**HS252（HS-F114）**：请求级归属到底缺什么，现在是充要的。

```coq
Definition NoIdleRead (k : cconn) (s : sconn) : Prop :=
  forall i r m, RespRead k i r -> nth_error (s_log s) i <> Some (Idled m).

Theorem request_strict_iff c d k s : JRun c d jfresh (k, s) ->
  (RequestAttrib k s <-> StrictAttrib k s /\ NoIdleRead k s).
Corollary request_iff_no_idle_read c d k s : Steady c d (k, s) -> HeadKnown k s ->
  (RequestAttrib k s <-> NoIdleRead k s).
```

在已经建立同序号归属的执行域内，缺的**正好**是「客户端的记录都不落在连接自己那条记录的序号上」。这是该执行域内的充要条件，**不**是协议层面的最小实现约束。

**HS253（HS-F115）**：请求级拒绝不必排除。

```coq
Theorem request_attrib_no_idled c d k s : JRun c d jfresh (k, s) -> HeadKnown k s ->
  NoIdled (s_log s) -> RequestAttrib k s.
```

`HFMulti.NoIdled` 只排除连接级记录，允许正常的请求级拒绝（`Refused` 的 `HFSeq.asked` 为真）。路线就是评审给的那条，已经机证：日志只追加（`HFMulti.completed_kept`、`HFMulti.grows_nth`），所以末状态没有 `Idled` 则此前也没有；`HFMulti.conn_log_split` 于是把每个中间状态的日志长度压在客户端请求数之内，加上 `HFServerConn.SInv` 的 `si_done` 就得到 `HSSpan.jrun_steady_if` 需要的数量界，从而恢复 `Steady`；再接 HS252 即得。它比 `NoRefusal` 弱，而且不要求 HF 改任何语义。

## 4. HS238：`ExceptionAttrib` 判定为 YES

```coq
Definition ExceptionAttrib (k : cconn) (s : sconn) : Prop :=
  forall i r', RespRead k i r' ->
    exists q r a, nth_error (c_sent k) i = Some q /\ nth_error (s_log s) i = Some a /\
      RespDecided s i r /\ SentAs r r' /\
      (asked a = true \/ (exists m, a = Idled m /\ S i = length (s_log s) /\ s_mode s = Halted)).

Theorem exception_attrib_head c d k s : Steady c d (k, s) -> HeadKnown k s -> ExceptionAttrib k s.
Theorem exception_attrib_no_refusal c d k s : JRun c d jfresh (k, s) -> NoRefusal s -> ExceptionAttrib k s.
```

证明是把三块拼起来：冻结命题给出同序号的响应对应（`HSParse.strict_attrib_head`，前提与原来**完全相同**）；`resp_read_entry` 说有记录的序号在日志里一定有一条记录（`HFMulti.said_done` 与 `HFServerConn.SInv` 的 `si_done` 字段把 `s_said` 的长度和日志长度接起来）；`log_bounds` 说不是请求级的那条只能是连接自己的、在最后、服务器已停。

例外条款是**具名**的：它不说「允许任何来源不明的响应」，它说的是「这条记录是 `Idled`，它是日志最后一条，服务器已经停在那里」。规范依据（RFC 9112 §9.5 的竞争与 408 的使用条件）属于 HF 的 O44c 裁决，本文只引用它的形式化结果，没有另立条款。

## 4a. HS254（HS-F116）：交叉在连接完全关闭之后依然存在

```coq
Theorem request_attrib_fails_shut :
  exists c d k s, Steady c d (k, s) /\ Framings k s /\ s_write s = WShut /\ c_end k = EFin /\
    StrictAttrib k s /\ ExceptionAttrib k s /\ ~ RequestAttrib k s /\ ~ ChainSmuggling (conn_obs k s) 0.
```

`HFMultiEx.idle_shut` 把同一条运行走到服务器关闭了自己一侧（`WShut`）、客户端也收到 FIN（`EFin`）的状态。四项判定在那里完全一样，所以这次交叉**不是**「只在中间状态上看到的现象」，它在连接完成关闭之后仍然保留。这条见证的 `HeadKnown` 由 `HSRefuse.framings_head_known` 从 `Framings` 得到，没有另加假设。

## 5. HS236：`StrictAttrib` 的处置

定义一个字没改，也没有被本轮的任何定理替换。它在 `idle_crosses` 上成立这件事本身已经机证（第 3 节）。因此可以明确记录：**`StrictAttrib` 不是检测这类交叉的工具**——它比较的是同序号的 `c_sent` 与 `s_said`，而连接级响应恰好也占住一个序号。要检测交叉，用的是 `RequestAttrib`；要在允许例外的前提下给出肯定结论，用的是 `ExceptionAttrib`。三条各自独立公布，不互相覆盖。

## 6. HS239：对 SD 1.0 与 SD-II 的影响

```coq
Corollary idle_no_smuggling :
  exists c d k s, Steady c d (k, s) /\ Framings k s /\ StrictAttrib k s /\ ExceptionAttrib k s /\
    ~ RequestAttrib k s /\ ~ ChainSmuggling (conn_obs k s) 0.
```

在 `RequestAttrib` 失败的那条运行上，**请求方向的边界安全照旧成立**：SD 1.0 对这条连接的观察仍然是 NO（`HSJoint.hs_conn_no`，它只需要 `HFConn.JRun`）。所以：

- 对 **SD 1.0**：这次交叉**不是**请求走私。响应方向根本不在 SD 1.0 的观察里，`π` 把一跳映到请求边界上。
- 对 **SD-II**：响应方向的候选性质（HS-O49 提到的 `R1p_resp`）该不该把这条运行判为不安全，本文**没有**回答，仍然 OPEN。本轮提供的是判定这件事所需要的三条命题和一条机证反例，而不是结论。

评审那句话在这里成立，并且现在是两条形式化结论并排放着的：交叉存在（`~ RequestAttrib`），而它并不构成 SD 1.0 走私（`~ ChainSmuggling`）。

## 7. HS233：既有定理在新定义上的复核

把 main（含 #681）并入本研究线后，HS 的全部文件**原样编译通过**：`HSAnswer`、`HSRefuse`、`HSSpan`、`HSParse`、`HSRead`、`HSPipe`、`HSTrack`、`HSChain`、`HSJoint`，一条证明都没有改。值得单独记一笔的两点：

- `HSRefuse.HeadKnown` 的文本没有变（它只约束 `Refused` 记录），而 `HFMulti.Framings` 现在还覆盖 `Idled`（经 `HFSeq.framed`）。`HSRefuse.conn_framings` 原样成立，所以旧的 HS 前提仍然给出新的、更强的 `Framings`。
- `HSAnswer.NoRefusal` 的文本没有变，但在新的 `entry` 上它的含义更严（也排除 `Idled`），这正是第 3 节正面结论能成立的原因。HF-F90 的三条等价引理把「无 `Idled` 时与旧判定一致」登记清楚了。

## 8. 本轮没有做的事

- 没有删除连接级 408、没有重新标记它的来源、没有加强 `Steady`——评审明令禁止的三条路一条也没走。
- 没有改 HF 或 SD-II 的任何定义、定理。
- 没有回答 SD-II 一侧该如何判定（第 6 节）。
- 没有把 HS-O48b-1 的记录对应接到服务器日志 `s_said` 上的「加强版 GI」（评审的另一个优先目标）：本轮的 `SentAs` 仍然来自冻结命题，`SentAs` 允许正文被截断、也不管 trailers，所以它**不是** `rsp_sim`。
- 没有开始代理改写、多连接或 HTTP/2。
- 没有把任何结论扩大到 HF-III-G 的协议切换执行域（`GRun`）。按 HF-F95 的正式裁决登记在此，三件事：已在 `HFConn.JRun` 执行域内证明的安全性质在该执行域内继续有效；纯 HTTP 的扩展执行（切换缓冲区两侧都空、客户端一侧没有结束发送，`g_cfin = false` 这个条件必须保留）**可以**恢复 `JRun`（`grun_jrun`），本文结论在那一类运行上适用；一般的扩展执行恢复不了 `JRun`（`grun_not_jrun`），扩展过去必须重新检查联合执行前提与安全性质本身，**不能通过单端投影自动继承**。反方向的嵌入（`jrun_grun`）用的是 loose 契约，不能无条件推广到任意具体协议契约。`grun_not_jrun` 正是用 `HFMulti.conn_asked` 证的：在 `early_read_as_http` 上客户端 HTTP 请求数为 1 而服务器 `Took` 为 2，所以 `conn_asked` 的结论在协议切换域里不成立。本轮只登记，不证明。（这三条在 HF 的 PR #686 里，尚未进 main，所以只写不带模块前缀的名字。）

## 9. 未决问题清单（HS-O 系列）

- **HS-O41a–c**、**HS-O42**、**HS-O43**：同前。
- **HS-O44a–c**：在 HF 一侧已闭合（#681）；HS 一侧的归属问题由本轮的三条命题分别回答。
- **HS-O45**、**HS-O46**、**HS-O47**：同前。
- **HS-O48a**：已证（五项）。
- **HS-O48b-1**：单请求与整条流水线都已判定（`HSTrack`、`HSChain`），但那是客户端一侧、组作为前提给进来；接到 `s_said` 上的强化版仍 OPEN。
- **HS-O48b-2**：仍 OPEN（字面相等，次要）。
- **HS-O49**：与 SD-II 候选性质 `R1p_resp` 的对接——本轮的 `~ RequestAttrib` 见证是它的第一个考题。
- **HS-O50**：同前。

## 10. 复现

```
dune build theories/HSAttrib.vo
bash scripts/check-hs.sh
python3 scripts/check-readme-theorems.py
python3 scripts/entry-docs.py check-pr --base origin/main
```

## 11. RFC 条文

本轮没有引用规范条文：三条命题都是对 HF 既有定义与定理（`HFSeq.entry`、`HFSeq.asked`、`HFMulti.conn_asked`、`HFMulti.conn_log_split`、`HFMulti.said_done`、`HFServerConn.SInv`、`HFMultiEx.idle_crosses`）与 HS 既有结果（`HSParse.strict_attrib_head`、`HSRefuse.done_can_pass_sent`、`HSJoint.hs_conn_no`）的组合。408 的规范依据属于 HF 的 O44c 裁决。**本会话没有独立抓取 RFC 原文**（网络白名单不含 RFC 条文站点）。
