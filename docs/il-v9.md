# 互操作语言 IL-IV-C1（IL81–IL90）：声明式接收语言与发送语言

源文件：`theories/ILSyntax.v`（导入 `Spec`、`Main`、`Sound`、`SpRun`、`Complete`、`Ambiguity`、`H1Ser`、`FwdSer`、`ReqFwd`、`ILCore`、`ILByte`、`ILProfile`、`ILSender`，不修改它们）。检查：`scripts/check-il.sh`。

## 0. 结论摘要

| 语言 | 本轮达到的层次 | 定义 | 主要定理 |
| --- | --- | --- | --- |
| 接收（Persistent） | **只到声明式层**：不调用 `spec`、`exec_fuel`、`be_spec`，但就是 `Req strict` 投影到观察，没有独立语法 | `ILSyntax.ObsReq` | `ILSyntax.obs_req_bridge`、`ILSyntax.ilp_obs`（任意 `qwrite`） |
| 发送（规范写出器） | **独立语法**：按报文结构、字段语法、分帧语义和显式块列表描述，不引用 `qw_ok`、`Sat`、`ILp` | `ILSyntax.SendBO` | `ILSyntax.send_sound`、`ILSyntax.send_complete`（构造性、原始字节相等）、`ILSyntax.sat_send` |
| 包含 | 在声明式层直接证明，不经过 `qw_ok`；不需要块长一致性 | — | `ILSyntax.send_free_obs`、`ILSyntax.send_obs`、`ILSyntax.sat_ilp_decl` |

另外两点：

- 接收语言比 `qwrite` 能表示的字节语言大：`ILSyntax.ilp_proj_char` 给出 `proj_bo (ILp fam_spec) = Repr ∩ ObsReq`，`ILSyntax.x10_obs`、`ILSyntax.x10_not_repr` 说明 HTTP/1.0 请求被完整接受，但不是任何 `qwrite` 的字节。
- 块长一致性（同一写出中长度相同的块用同一个长度编码）在对象层和字节层都是必要的：`ILSyntax.consistency_needed`、`ILSyntax.consistency_bytes`。

汇总定理：`ILSyntax.syntax_char`。

## 1. IL81：已有声明式语义的审计

| 已有定义 | 性质 | 本轮用法 |
| --- | --- | --- |
| `Spec.Req` | 归纳关系：`Head`、主版本 1、`target_ok`、`host_ok`、`conn_noctl`、`ReqBody`、关闭条件 | `ObsReq` 的定义 |
| `Spec.Head`、`Spec.Fields` | 归纳关系，但逐行切分用的是函数 `pline`、`line`（不是执行器，但也不是 ABNF） | 头部唯一性（`ILSender.head_det2`）与构造（`ILSender.head_canon`） |
| `Spec.Body`、`Spec.Chunked`、`Spec.Framing` | 归纳关系；`Chunked` 的块行同样经 `line` 切分 | IL89 的直接构造 |
| `Abnf.matches` | ABNF 规则的归纳语义；`matchb` 是它的判定（`Abnf.matchb_spec`） | 方法、目标、字段名、字段值、块长的语法 |
| `ReqFwd.qser_ok`、`ReqFwd.qfr_ok` | 布尔条件，构成 `qw_ok` | 只在 `ILSyntax.send_head_qser` 中与 `SendHead` 对照，`SendBO` 本身不引用 |
| `Main.spec_accept`、`Main.spec_complete` | 执行器与 `Req` 的两个方向 | 只在 IL83 的桥中使用 |

结论：现有的声明式层是 `Req strict`。它不依赖执行器，但它的行切分来自 `pline`/`line` 函数，字段值的规范化（去空白、obs-fold）也在这些函数与 `Fields` 中。把它改写成与解析器无关的语法是 IL-IV-C2 的任务，本轮没有完成。

## 2. IL82–IL83：观察请求语言

`ILSyntax.ObsReq x v`：存在请求 `r` 与关闭标志 `c`，`Req strict x r [] c`，并且 `(req_method r, req_target r, req_body r) = v`。

- `ILSyntax.obs_req_unfold`：展开为一个头部推导、主版本 1、`target_ok strict`、`host_ok minor`、`conn_noctl`、一个恰好消费完输入的 `ReqBody` 推导。关闭标志可以任意选取。
- `ILSyntax.obs_req_bridge`：`ObsReq x v ⇔ be_spec strict x = Some (v, [])`。方向 ⇒ 用 `Main.spec_complete`（`req_sim` 保留方法、目标、内容），方向 ⇐ 用 `Main.spec_accept`。

## 3. IL84：Persistent IL 的声明式充要条件

`ILSyntax.ilp_obs`：对任意 `qwrite w`，`ILp fam_spec w ⇔ ObsReq (qw_bytes w) (qw_view w)`。不需要 `qw_ok`，也不需要任何片段前提。

接收语言与 `qwrite` 可表示的语言要分开。`ILSyntax.Repr x v`：存在 `w`，`qw_bytes w = x` 且 `qw_view w = v`。

- `ILSyntax.ilp_proj_char`：`proj_bo (ILp fam_spec) (x, v) ⇔ Repr x v ∧ ObsReq x v`。
- `ILSyntax.x10_obs`、`ILSyntax.x10_not_repr`：`GET / HTTP/1.0` 加空头部被完整接受；而任何 `qser` 输出至少含两个 `1` 字节（`ILSyntax.cnt_qser`，来自 `HTTP/1.1`），所以它不可表示。

因此 `ObsReq` 描述的是接收方接受的字节+观察语言，`ILp fam_spec` 的字节投影是它与 `Repr` 的交。

## 4. IL85：发送方字节语法

`ILSyntax.SendBO x (m, t, b)`：存在字段表 `fs` 与载荷 `pay`，满足以下三条。

1. 结构：`x = m ++ SP :: t ++ SP :: "HTTP/1.1" ++ CRLF ++ flat_map ser_field fs ++ CRLF ++ pay`。
2. 头部 `ILSyntax.SendHead m t fs`：`matches method_r m`、`matches request_target t`、`target_ok strict m t`、每个字段 `field_ok`、`host_ok 1 fs`、`m ≠ CONNECT`。
3. 载荷，二选一：
   - `ILSyntax.SendLen`：没有 Transfer-Encoding，`cl_ok fs b`，`pay = b`。
   - `ILSyntax.SendChunks`：TE 恰为 `[chunked]`，没有 Content-Length。另有块列表 `ps`（每项是长度行与数据）和合法的 trailer `tr`，满足：
     - 每项 `ILSyntax.PieceOk`（数据非空、长度行符合 `chunk_size`、值等于数据长度）；
     - `ILSyntax.SizeConsistent ps`；
     - `pay = ILSyntax.chunk_bytes ps tr`；
     - `b` 是各块数据的拼接。

`ILSyntax.SizeConsistent ps`：列表中两项数据长度相同，则长度行相同。`ILSyntax.SendFree` 是去掉这一条的同一语法（`ILSyntax.SendBOg` 以一致性条件为参数）。

这个定义不引用 `qw_ok`、`Sat` 或任何 IL。它用到的谓词都是语法或分帧语义：ABNF 规则、`field_ok`、`target_ok`、`host_ok`、`cl_ok`、`field_values`。`ILSyntax.send_head_qser` 说明 `SendHead` 与 `qser_ok` 等价，但 `SendBO` 本身不经过它。

## 5. IL86：可靠性

`ILSyntax.send_sound`：`qw_ok w ⇒ SendBO (qw_bytes w) (qw_view w)`。chunked 写出的块列表是 `ILSyntax.pieces_of hx cs`：去掉空块，每块配上 `hx (length d)`。

- 字节相同：`ILSyntax.pieces_bytes`。
- 拼接相同：`ILSyntax.pieces_concat`。
- 每项合法：`ILSyntax.pieces_ok`，由 `hx_ok` 得到。
- 自动一致：`ILSyntax.pieces_cons`，因为长度行是长度的函数。

## 6. IL87：构造性重建

`ILSyntax.send_complete`：`SendBO x v ⇒ ∃ w, qw_ok w ∧ qw_bytes w = x ∧ qw_view w = v`。字节是原始相等，没有规范化。

- Content-Length：`w = mkQw hex m t fs QLen b`。
- chunked：块长写出器是 `ILSyntax.hx_of ps`。
  - 对长度 `n`，在 `ps` 中找第一个数据长度为 `n` 的项，取它的长度行；找不到时取 `hex n`。
  - `ILSyntax.hx_of_ok`：它满足 `hx_ok`。
  - `ILSyntax.hx_of_at`：一致性保证它在每一项上取回该项自己的长度行。
  - `ILSyntax.hx_of_bytes`：所以块编码逐字节相同。

一致性正是这一步需要的条件（用户审阅中指出的全局约束）。`ILSyntax.consistency_needed`：

- 列表 `[("1","A"); ("01","B")]` 每项合法，但不一致；
- 它不是任何 `(hx, cs)` 的 `pieces_of`。

## 7. 块长一致性在字节层也必要

`ILSyntax.consistency_bytes` 用 `ILSyntax.x_inc` 作见证：`POST /`，`host: a`，`transfer-encoding: chunked`，两个一字节块，长度行分别写 `1` 与 `01`。

- 它满足 `SendFree`，并被完整接受（`ObsReq`）；
- 它不满足 `SendBO`，因此不由任何 `qw_ok` 写出产生（`ILSyntax.send_proj`）。

证明不依赖解析器的块解码：

- 头部唯一性（`ILSender.head_det2`）确定载荷；
- 块长行不含 CR（`ILSyntax.ncr_chunk_size`），可以在第一个 CR 处切开（`ILSyntax.split_cr`）；
- 两块长度都是 1 却写成不同的长度行，与一致性矛盾（`ILSyntax.pay_inc_not`）。

`(x_inc, v_inc)` 是否能由某个 `qwrite` 表示（`Repr`），本轮没有判定。它被接受这一事实不说明它属于 `ILp fam_spec` 的字节投影。

## 8. IL88：饱和的刻画

- `ILSyntax.send_proj`：`proj_bo qw_ok (x, v) ⇔ SendBO x v`。
- `ILSyntax.sat_send`：对任意 `w`，`Sat qw_ok w ⇔ SendBO (qw_bytes w) (qw_view w)`。

结合 `ILSender.sat_sub_iff`，`Sat qw_ok` 完全由独立的发送方语法决定。

## 9. IL89：在声明式层证明包含

`ILSyntax.send_free_obs`：`SendFree x v ⇒ ObsReq x v`。证明直接构造 `Req strict` 推导：

- 头部用 `ILSender.head_canon`；
- 定长或无帧载荷用 `B_length`/`B_none`；
- 块列表用 `ILSyntax.piece_chunked` 构造 `Chunked strict` 推导。

全程不经过 `qw_ok`、`qser_roundtrip` 或 `chunk_roundtrip`。一致性不需要：接收方逐块读长度行，不要求相同长度用相同写法。

`ILSyntax.send_obs` 是对 `SendBO` 的特例。`ILSyntax.sat_ilp_decl` 用两个声明式语言重新得到 `Sat qw_ok ⊆ ILp fam_spec`，即 `ILCore.ok_pers_spec` 的饱和形式。

## 10. IL90：汇总与剩余义务

`ILSyntax.syntax_char` 汇总第 2–9 节，并重新记录 `ILSender.w_ows`：它在 `ObsReq` 中，不在 `SendBO` 中。

| 关系 | 状态 |
| --- | --- |
| `ILp fam_spec ⇔ ObsReq ∘ (bytes, view)` | 已证，任意写出 |
| `ObsReq` 的独立语法（不经 `Req`、`pline`、`line`） | **未完成**，IL-IV-C2 |
| `Sat qw_ok ⇔ SendBO ∘ (bytes, view)`，构造性 | 已证 |
| `SendBO ⊆ SendFree ⊆ ObsReq` | 已证；第一个包含严格（`x_inc`） |
| `ObsReq ⊋ Repr ∩ ObsReq` | 已证（`x10`） |
| `(Repr ∩ ObsReq) \ SendBO` 的结构化分解 | IL-IV-C2。已证成员：OWS 字段值、无内容 CONNECT、大写 `CHUNKED`（`ILSender.sat_ok_strict`）。候选：`ILSender.w_ext`（块扩展），没有证明它不在 `SendBO` 中 |

## 11. 局限

- 接收方只到声明式层：`ObsReq` 就是 `Req strict`，没有把它改写成独立语法。
- `x_inc` 只证明了属于 `ObsReq \ SendBO`，没有判定它是否可由 `qwrite` 表示。
- `w_ext` 仍是候选见证。
- 观察仍是方法、目标、内容；没有修改 SD v1.0、具体实现或既有理论文件。
