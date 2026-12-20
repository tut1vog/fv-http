# 互操作语言 IL-IV-C2（IL91–IL100）：独立接收语法与发送缺口的分解

源文件：`theories/ILRecv.v`（导入 `Spec`、`Main`、`Sound`、`Dead`、`SpRun`、`Complete`、`H1Ser`、`FwdSer`、`ReqFwd`、`ILCore`、`ILCode`、`ILByte`、`ILProfile`、`ILSender`、`ILSyntax`，不修改它们）。检查：`scripts/check-il.sh`，其中 `scripts/check-il-indep.py` 机械检查第 1 节的独立性要求。

## 0. 结论摘要

IL-IV-C1 留下两件事：接收语言只有声明式描述 `ObsReq`（就是 `Req strict`），以及 `(Repr ∩ ObsReq) \ SendBO` 没有结构化分解。本轮两件都完成了。

| 语言 | IL-IV-C1 | IL-IV-C2 |
| --- | --- | --- |
| 接收（Persistent） | 声明式层：`ILSyntax.ObsReq` | **独立语法**：语法树 `ILRecv.rtree`、产出 `ILRecv.ryield`、观察 `ILRecv.rview`、合法性 `ILRecv.RValid`；`ILRecv.RecvBO x v ⇔ ILSyntax.ObsReq x v`（`ILRecv.recv_obs`） |
| 发送（规范写出器） | 独立语法：`ILSyntax.SendBO` | 不变，另得 `SendBO ⇔ RecvBO ∧ Canonical`（`ILRecv.send_canon`） |
| 二者之差 | 三个已证成员和一个候选 | 七个显式、可判定、相互独立的类，覆盖全部差集（`ILRecv.gap_classes`、`ILRecv.canon_classes`、`ILRecv.classes_independent`） |

核心结论：

1. IL95 + IL96：`ILRecv.recv_sound`、`ILRecv.recv_complete`，合起来 `ILRecv.recv_obs`：`RecvBO x v ⇔ ObsReq x v`；再由 `ILSyntax.ilp_obs` 得 `ILp fam_spec w ⇔ RecvBO (qw_bytes w) (qw_view w)`（`ILRecv.ilp_recv`），对任意写出。
2. 接收语法无歧义：同一字节串至多有一棵合法树（`ILRecv.tree_unique`）。
3. IL98：`ILRecv.send_canon`：`SendBO x v ⇔ RecvBO x v ∧ Canonical x`，其中 `Canonical` 是语法树上七个子句的合取，不引用 `SendBO`、`qw_ok`、`Sat` 或任何 IL。
4. IL99：`ILRecv.ilp_gap`：`proj_bo (ILp fam_spec) (x, v) ∧ ¬ SendBO x v ⇔ Repr x v ∧ RecvBO x v ∧ ¬ Canonical x`。
5. 分类：差集中的每个元素恰好落在它那棵树违反的那些类中（至少一个），每个类都有只违反它的合法树；版本类没有可表示成员（`ILRecv.repr_version`）。

汇总定理：`ILRecv.recv_closure`。

## 1. IL91：接收语法的审计

验收要求：新语法的核心定义不调用 `spec`、`exec_fuel`、`be_spec`、`Req`、`Head`、`Body`、`pline`、`line`；`Canonical` 不引用 `SendBO`、`qw_ok`、`Sat`、`ILp`。

| 类别 | 定义 | 在新语法中的用法 |
| --- | --- | --- |
| ABNF | `Abnf.matches` 与规则 `method_r`、`request_target`、`HTTP_version`、`field_name`、`field_line_rest`、`chunk_size`、`chunk_ext`、`zeros`、`transfer_coding`、`content_length` | 每个语法元素的成员关系 |
| 字节运算 | `H1Ser.ser_field`、`Spec.trim`、`Spec.version_of`、`hex_value`、`decimal_value`、`CRLF_b` | 产出与字段值规范化 |
| 字段语义 | `Spec.field_values`、`Spec.list_elems`、`Spec.cl_elems`、`Spec.cl_pieces`、`Spec.coding_name`、`Spec.has_semi`、`Spec.comp_param`、`Spec.target_ok`、`Spec.host_ok`、`Spec.conn_noctl` | 合法性 |
| 不使用 | `spec`、`exec_fuel`、`be_spec`、`Req`、`ReqLine`、`Head`、`Fields`、`Body`、`Framing`、`Chunked`、`pline`、`line`、`flush` | 只在 IL95、IL96 的桥接证明中引用 |

`scripts/check-il-indep.py` 去掉注释后，检查 `ILRecv.v` 的 IL92–IL94 节（语法定义）不出现上表「不使用」一行的任何标识符，IL97 节（规范性子句）另外不出现 `SendBO`、`SendFree`、`qw_ok`、`Sat`、`ILp`、`ILs`、`ILw`、`qwrite`、`qser`、`chunk_enc`。

与 IL-IV-C1 的 `ObsReq` 比较：`ObsReq` 的行切分来自 `pline`/`line`，字段值的去空白在 `flush` 中；新语法把它们写成树的形状（行就是「不含 CR 的元素 ++ CRLF」，字段值的原始字节保存在树里，去空白由 `ILRecv.trimf` 在语义层做）。

## 2. IL92–IL94：语法树

`ILRecv.rtree`：方法、目标、版本、原始字段行列表（名字，冒号后的原始字节）、载荷 `ILRecv.rpay`：

- `PNone`：无内容；
- `PLen b`：长度分隔的内容；
- `PChunk cps zs ext tls`：块列表（每块是长度行、扩展、数据），末块的零串与扩展，原始尾部字段行。

`ILRecv.ryield` 把树写成字节：`m SP t SP v CRLF (name ":" raw CRLF)* CRLF payload`；块写成 `size ext CRLF data CRLF`，末块 `zs ext CRLF trailer* CRLF`。`ILRecv.rview` 取方法、目标与内容（块数据的连接）。

`ILRecv.RValid`：

- 各元素的 ABNF 成员关系（`ILRecv.FlOk`：字段名与冒号后字节）；
- 主版本 1；
- 去空白后的字段（`ILRecv.rfs`）满足 `target_ok strict`、`host_ok`、`conn_noctl`；
- 分帧 `ILRecv.PayOk`：`ILRecv.TEchunk`（只有一个编码 `chunked`、无参数、无 Content-Length、次版本非 0）、`ILRecv.CLlen`（无 Transfer-Encoding、Content-Length 元素都等于内容长度、至多一个片段）、`ILRecv.NoFrame`；CONNECT 不带内容，但分帧字段仍须合法；块满足 `ILRecv.CPieceOk`（长度为正，与数据长度相等）。

`ILRecv.RecvBO x v`：存在合法树，产出 `x`，观察 `v`。

## 3. IL95：可靠性

`ILRecv.recv_sound`：`RValid T → ObsReq (ryield T) (rview T)`。逐层构造 `Req strict` 推导：`ILRecv.fields_build`（字段行）、`ILRecv.chunks_build`（块）、`ILRecv.te_framing` 与 `ILRecv.cllen_framing`（分帧）。

## 4. IL96：完备性

`ILRecv.recv_complete`：`ObsReq x v → RecvBO x v`。从 `Req strict` 推导读回一棵树：`ILRecv.line_inv`、`ILRecv.fields_inv`、`ILRecv.chunked_inv`、`ILRecv.reqline_inv` 把每一步的 `line`、`flush` 切分改写成「元素 ++ CRLF」并恢复原始字段值；`ILRecv.te_of`、`ILRecv.cl_of` 读回分帧条件。

`ILRecv.recv_obs`：`RecvBO x v ⇔ ObsReq x v`。`ILRecv.ilp_recv`：`ILp fam_spec w ⇔ RecvBO (qw_bytes w) (qw_view w)`。

## 5. 无歧义

`ILRecv.tree_unique`：两棵合法树产出相同则相等。依据：方法、目标不含 SP，版本、字段行、块行不含 CR（`ILRecv.line_split`），字段名不含冒号，字段列表由空行结束（`ILRecv.fields_unique`），块列表由十六进制长度为正与末块全零区分（`ILRecv.chunks_unique`），载荷类型由分帧字段决定（`ILRecv.pay_unique`）。

无歧义使「一个字节串是否规范」有确定含义：`ILRecv.Canonical x` 定义为「`x` 的每棵合法树都满足七个子句」，而由唯一性，这只是它那一棵树的性质（`ILRecv.not_canonical`）。

## 6. IL97：规范性子句

| 类 | 子句 | 规范形式 |
| --- | --- | --- |
| `GVersion` | `ILRecv.k_version` | 版本是 `HTTP/1.1` |
| `GTrim` | `ILRecv.k_trim` | 字段值前后没有空白 |
| `GConnect` | `ILRecv.k_connect` | 方法不是 CONNECT |
| `GTe` | `ILRecv.k_te` | chunked 消息的 Transfer-Encoding 字段值恰好是一个 `chunked` |
| `GLines` | `ILRecv.k_lines` | 块行没有扩展，末块恰好是 `0` 且没有扩展 |
| `GSize` | `ILRecv.k_size` | 长度相同的块用同一个长度行（IL-IV-C1 的块长一致性） |
| `GTrailer` | `ILRecv.k_trailer` | 尾部字段值前后没有空白 |

`ILRecv.canon_b` 是七个子句的合取，`ILRecv.kc` 把类映到子句。七个子句都是语法树上的布尔函数，只用字节比较与字段语义。

## 7. IL98：规范性刻画

`ILRecv.send_canon`：`SendBO x v ⇔ RecvBO x v ∧ Canonical x`。

- ⇒（`ILRecv.tree_of_send`）：由 `SendBO` 的头部与块列表构造一棵树，它合法、规范。
- ⇐（`ILRecv.send_of_tree`）：规范合法树的字段值已去空白（`ILRecv.trimmed_id`），满足 `SendHead`；chunked 时块行无扩展、末块为 `0`，正好是 `SendChunks` 的块列表，块长一致性来自 `GSize`；长度分隔时由 `ILSender.cl_ok_of_length` 得到 `cl_ok`。

## 8. IL99：缺口的分解

逻辑形式与分类分开陈述。

**逻辑等价（缺口等价）。**

- `ILRecv.recv_gap`：`RecvBO x v ∧ ¬ SendBO x v ⇔ RecvBO x v ∧ ¬ Canonical x`。
- `ILRecv.ilp_gap`：`proj_bo (ILp fam_spec) (x, v) ∧ ¬ SendBO x v ⇔ Repr x v ∧ RecvBO x v ∧ ¬ Canonical x`。

**分类。** 用户要求只有在规范性条件拆成独立、显式、穷尽的类时才称为完整分类。这里三项都有证明：

- 显式：七个类是归纳类型 `ILRecv.gclass` 的构造子，每个对应一个布尔子句。
- 穷尽：`ILRecv.canon_classes`：`canon_b T = true ⇔ ∀ c, kc c T = true`；所以 `ILRecv.gap_classes`：`RecvBO x v ∧ ¬ SendBO x v ⇔ ∃ T c, RValid T ∧ ryield T = x ∧ rview T = v ∧ kc c T = false`。
- 独立：`ILRecv.classes_independent`：每个类都有一棵合法树只违反这一个子句（`ILRecv.Isolates`），所以没有子句被其他六个蕴含。

类之间可以重叠（一棵树可以同时违反几个子句），所以这是覆盖，不是划分。分类相对于这七个子句是完整的；它没有说这七个子句是唯一可能的切分。

**见证。** 合法性由布尔检查 `ILRecv.rvalid_b` 判定，`ILRecv.rvalid_b_sound` 证明它可靠。

| 类 | 见证树 | 对应的字节 | 可表示（`Repr`） | 在 `ILp fam_spec \ SendBO` 中 |
| --- | --- | --- | --- | --- |
| `GVersion` | `ILRecv.t_version` | `ILSyntax.x10` | 否：`ILSyntax.x10_not_repr`；且整类都不可表示（`ILRecv.repr_version`） | 否（整类为空，`ILRecv.ilp_gap_version`） |
| `GTrim` | `ILRecv.t_trim` | `ILSender.w_ows` | 是 | `ILRecv.w_ows_gap` |
| `GConnect` | `ILRecv.t_connect` | `ILSender.w_conn` | 是 | `ILRecv.w_conn_gap` |
| `GTe` | `ILRecv.t_te` | `ILSender.w_tec` | 是 | `ILRecv.w_tec_gap` |
| `GLines` | `ILRecv.t_lines` | `ILSender.w_ext` | 是 | `ILRecv.w_ext_gap` |
| `GSize` | `ILRecv.t_size` | `ILSyntax.x_inc` | **未判定** | 只证明了 `RecvBO \ SendBO`（`ILRecv.class_status`） |
| `GTrailer` | `ILRecv.t_trailer` | `ILRecv.w_trl`（尾部字段值 ` b`） | 是 | `ILRecv.w_trl_gap` |

IL-IV-B 的候选 `ILSender.w_ext` 现在有了证明：它是 Persistent 写出（`ILSender.w_ext_ilp`），但不在 `SendBO` 中，所以不在 `Sat qw_ok` 中（`ILRecv.w_ext_not_sat`）。

`ILRecv.repr_version` 的论证：观察固定了方法与目标，写出的请求行总是 `HTTP/1.1`，版本不含 CR，所以树的版本就是 `HTTP/1.1`。因此 `ILp fam_spec \ SendBO` 只能落在其余六类中，已证有成员的是五类（`GTrim`、`GConnect`、`GTe`、`GLines`、`GTrailer`）；`GSize` 是否有可表示成员取决于 `x_inc` 一类字节能否由 `qwrite` 写出，未判定。按 IL-IV-C1 评审，`x_inc` 不计为 ILp 与发送方之间的缺口见证。

对安全分析的含义（模型内）：这七类就是严格接收者接受、而规范写出器不会写出的全部字节形式。一个中间件如果在转发时只保证产出 `SendBO` 中的字节，那么它面对这七类输入时必须改写或拒绝；七类之外不存在其他「接受但非规范」的形式。这是在只观察方法、目标、内容的模型中的结论，不涉及任何具体实现。

## 9. IL100：闭合

`ILRecv.recv_closure` 汇总：

| 关系 | 状态 |
| --- | --- |
| `RecvBO ⇔ ObsReq`（独立语法） | 已证 |
| `ILp fam_spec ⇔ RecvBO ∘ (bytes, view)` | 已证，任意写出 |
| 接收语法无歧义 | 已证 |
| `Sat qw_ok ⇔ SendBO ∘ (bytes, view)` | 已证（IL-IV-C1） |
| `SendBO ⇔ RecvBO ∧ Canonical` | 已证 |
| `(ILp fam_spec) \ SendBO = Repr ∩ RecvBO ∩ ¬Canonical` | 已证 |
| 缺口按七类穷尽、各类独立 | 已证 |
| 版本类不可表示 | 已证 |
| `GSize` 类的可表示性 | **未判定** |

至此 strict profile 下的 Persistent 接收语言与规范发送语言都有了不依赖可执行解析器和具体序列化器的语法，两者之差有显式分类。

## 10. 局限

- 只对 strict profile（`fam_spec` 归约到它）；其他 profile 族的接收语法没有写出。
- 观察仍是方法、目标、内容；没有修改 SD v1.0、具体实现或既有理论文件。
- 七个类是覆盖，不是划分；完整性只相对于这七个子句。
- `GSize` 类是否含有可表示的字节未判定。
- 字段语义（`target_ok`、`host_ok`、`conn_noctl`、`field_values` 等）沿用 `Spec` 中的函数，没有再写成 ABNF。
- 接收语法的判定只给出可靠的布尔检查 `rvalid_b`（用于见证），没有证明它完备。
