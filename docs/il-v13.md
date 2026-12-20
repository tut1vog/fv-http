# 互操作语言 IL-IV-D3（IL121–IL130）：可表示性的判定与 Persistent 语言的在线实现

源文件：`theories/ILRepr.v`（导入 `ILDecode`、`ILResource` 等，不修改它们）。检查：`scripts/check-il.sh`。

## 0. 结论摘要

| 问题 | 结论 | 定理 |
| --- | --- | --- |
| 有限表示 | `Repr ⇔ FRepr`；`FRepr` 只对有限数据（字节串与可选项）量化，不对 `nat -> bytes` 函数量化 | `ILRepr.repr_iff_frepr`（`ILRepr.frepr_repr`、`ILRepr.repr_frepr`） |
| 表示的大小 | 存在大小不超过输入长度的表示（观察到的正文除外） | `ILRepr.frep_bound`、`ILRepr.repr_bounded` |
| 可判定性 | `repr_b x v = true ⇔ Repr x v`；`Repr` 可判定 | `ILRepr.repr_b_spec`、`ILRepr.repr_dec` |
| Persistent 精确码表 | `ilp_tbl x = Some v ⇔ Repr x v ∧ RecvBO x v`，它就是 `ILp fam_spec` 的 `ExactTable` | `ILRepr.ilp_tbl_exact`、`ILRepr.ilp_exact_table` |
| Persistent 在线实现 | 在线可实现，且不存在有限状态实现 | `ILRepr.ilp_online`、`ILRepr.ilp_online_not_finite` |
| 遗留问题 `x_inc` | 可表示，所以块长类在 `ILp fam_spec \ SendBO` 中有见证 | `ILRepr.x_inc_repr`、`ILRepr.x_inc_ilp_gap` |
| 可表示语言中的可达性分类 | 除版本类外，六类都有 Persistent 写出；版本类没有 | `ILRepr.repr_classes` |

汇总：`ILRepr.repr_closure`。Persistent 互操作语言现在有一条完整的证明链：数学定义（IL-I），独立语法（IL-IV-C2），成员判定与精确码表（本轮），在线构造（本轮），资源下界（IL-IV-D2）。

## 1. IL121：审计

`qwrite` 中会出现无限或无界成分的地方有四处：

| 成分 | 在 `qw_bytes` 中的作用 | 处理 |
| --- | --- | --- |
| `qw_hx : nat -> bytes` | 只在非空块的长度处取值。空块经 `FwdSer.chunk1` 写成空串，不调用 `qw_hx`；未用到的长度上的取值不影响字节 | 一个块只需要一个长度行字节串 |
| 字段列表 `qw_fs` | 写成 `name ":" value CRLF` 的串联。名字和值都是任意字节，没有语法约束 | 塌缩为至多一个字段（`ILRepr.fields_collapse`） |
| 块列表 | 写成 `size CRLF data CRLF` 的串联；长度行是任意字节，可以含 CRLF | 塌缩为至多一个非空块（`ILRepr.chunks_collapse`） |
| 尾部字段列表 | 同字段列表 | 同上 |

`Repr` 不带任何条件：没有 `hx_ok`、`hx_loc`、`qser_ok`、`qfr_ok`，也不要求字段规范。本轮所有结论都直接针对 `ILSyntax.Repr` 本身，没有换成 `qw_ok` 或 `SendBO`。

还有一个观察：chunked 写出的观察正文是 `qw_body`，它与块数据无关，所以 `Repr` 在 chunked 情形下不约束观察正文。`Repr` 因此是一个很宽的条件。`ILp fam_spec` 的约束主要来自 `RecvBO`，而 `Repr` 只排除了请求行版本不是 `HTTP/1.1` 等形状上的不可能情形。

## 2. IL122–IL124：有限表示

`ILRepr.frep` 由以下部分组成：方法、目标、至多一个头部字段、载荷形式、观察到的正文。载荷形式 `ILRepr.fpay` 有两种：

- `FLen`；
- `FChunk`：至多一个（长度行，数据）对，加上至多一个尾部字段。

`ILRepr.fr_write` 把 `frep` 写成 `qwrite`，其中块长写出器取常函数。`ILRepr.FRepr x v` 表示存在一个 `frep`，它写出的字节与观察分别等于 `x` 与 `v`。

- IL123 `ILRepr.frepr_repr`：有限表示对应一个 `qwrite`，字节与观察都完全相等。
- IL124 `ILRepr.repr_frepr`：任意 `qwrite` 都有字节与观察完全相等的有限表示，构造如下：
  - 字段列表：第一个字段之后的所有字节并入第一个字段的值；
  - 块列表：最后一个非空块之前的所有字节并入它的长度行；
  - 空块：直接丢弃。

## 3. IL125：上界

`ILRepr.fr_size` 是表示中除观察正文之外所有字节串的总长度。`ILRepr.frep_bound` 证明 `fr_size F ≤ length (qw_bytes (fr_write F))`。`ILRepr.repr_bounded` 由此得出：可表示的对总有一个大小不超过 `length x` 的表示。观察正文 `b` 由 `v` 给定，不需要搜索。

## 4. IL126：判定

`ILRepr.repr_b` 枚举输入的所有切分点（`ILRepr.splits`，`ILRepr.splits_spec`），依次检查以下几项：

- 请求行等于 `m SP t SP HTTP/1.1 CRLF`；
- 字段段是空串，或者是一行含冒号、以 CRLF 结尾的串（`ILRepr.fields_b_spec`）；
- 空行；
- 载荷等于观察正文 `b`，或者具有 chunked 形状（`ILRepr.chunkpay_b_spec`）。chunked 形状由以下几部分依次组成：
  - 一个块：空串，或「长度行 CRLF 非空数据 CRLF」（`ILRepr.chunks_b_spec`）；
  - `0 CRLF`；
  - 至多一个尾部字段；
  - CRLF。

`ILRepr.frepr_shape` 把 `FRepr` 写成这一形状。`ILRepr.repr_b_spec` 分别证明了可靠性和完备性，`ILRepr.repr_dec` 由此给出可判定性。

**可判定不等于高效。** 这是穷举切分点的有限搜索，复杂度是输入长度的高次多项式。对 `x_inc` 直接计算太慢，所以 `ILRepr.x_inc_repr` 用显式写出证明，而不是计算 `repr_b`。高效判定没有研究。

## 5. IL127–IL128：Persistent 精确码表与在线实现

- `ILRepr.ilp_tbl x`：先用 `ILDecode.recv_tbl` 取接收观察，再用 `repr_b` 检查可表示性。`ILRepr.ilp_tbl_exact` 证明 `ilp_tbl x = Some v ⇔ Repr x v ∧ RecvBO x v`。
- `ILRepr.ilp_exact_table`：上式经 `ILSyntax.ilp_proj_char` 与 `ILRecv.recv_obs`，即 `ExactTable byte obs qwrite qw_bytes qw_view (ILp fam_spec) ilp_tbl`。
- `ILRepr.ilp_online`：由 `ILDecode.ilp_online_iff` 得到。
- `ILRepr.ilp_online_not_finite`：`ILp fam_spec` 在线可实现，并且任何实现它的在线解码器都不是有限状态的（`ILResource.frame_bound` 与 `ILResource.ilp_seps`）。

## 6. IL129：表示性开放命题

IL-IV-C1 和 IL-IV-C2 一直没有判定 `ILSyntax.x_inc` 是否可表示。它的载荷是 `1 CRLF A CRLF 01 CRLF B CRLF 0 CRLF CRLF`，两个长度都是 1 的块分别使用了 `1` 和 `01` 两种长度行。

`ILRepr.w_inc` 只用一个块 `B`，让长度行写出器返回字节串 `1 CRLF A CRLF 01`，观察正文设为 `AB`。`ILRepr.w_inc_bytes` 证明它的字节恰好是 `x_inc`，观察恰好是 `v_inc`。所以：

- `ILRepr.x_inc_repr`：`x_inc` 可表示。
- `ILRepr.x_inc_ilp_gap`：`w_inc` 属于 Persistent 语言，但不在 `Sat qw_ok` 中，`x_inc` 也不在 `SendBO` 中。

这个写出的长度行含有 CRLF，远不满足 `hx_ok`。但 `Repr` 不要求 `hx_ok`，按验收要求也不应额外施加这个条件。

`ILRepr.repr_classes` 由此完成了可表示语言中的可达性分类：

| 类 | Persistent 写出 | 语法树 |
| --- | --- | --- |
| `GVersion` | 无（任何 Persistent 写出的树都满足 `k_version`） | — |
| `GTrim` | `ILSender.w_ows` | `ILRecv.t_trim` |
| `GConnect` | `ILSender.w_conn` | `ILRecv.t_connect` |
| `GTe` | `ILSender.w_tec` | `ILRecv.t_te` |
| `GLines` | `ILSender.w_ext` | `ILRecv.t_lines` |
| `GSize` | `ILRepr.w_inc`（本轮新增） | `ILRecv.t_size` |
| `GTrailer` | `ILRecv.w_trl` | `ILRecv.t_trailer` |

表中每棵树都只违反这一个子句（`ILRecv.Isolates`），它的产出与观察就是对应写出的字节与观察。IL-IV-C2 的「接收语法层面的独立性」因此可以推广到 Persistent 写出层面：除版本类外，每一类都有只属于它自己的 Persistent 见证。

## 7. IL130：汇总

`ILRepr.repr_closure` 汇总以下结论：

- `Repr ⇔ FRepr ⇔ repr_b`；
- Persistent 精确码表；
- 四类语言都在线可实现，且都不存在有限状态实现：
  - `ILp fam_spec`
  - `qw_ok`
  - 接收树语言
  - 规范树语言
- `x_inc` 可表示。

| 语言 | 精确码表 | 在线可实现 | 有限状态 |
| --- | --- | --- | --- |
| `RecvBO`（接收树语言） | `ILDecode.recv_tbl` | 是 | 否 |
| `SendBO`、`qw_ok`、`Sat qw_ok` | `ILDecode.send_tbl` | 是 | 否 |
| `ILp fam_spec` | `ILRepr.ilp_tbl` | 是 | 否 |

## 8. 局限

- `repr_b` 是穷举判定，不高效；`x_inc` 的可表示性用显式写出证明。
- `Repr` 很宽：字段和块长行都是任意字节，chunked 写出的观察正文不受块数据约束。这是 `qwrite` 模型本身的性质，本轮没有修改模型。
- 只对 strict profile（`fam_spec` 归约到它）；观察仍是方法、目标、内容。
- 没有修改 SD v1.0、具体实现或既有理论文件。
