# 互操作语言 IL-IV-D1（IL101–IL110）：HTTP 语言的可计算语法与在线实现

源文件：`theories/ILDecode.v`（导入 `ILCode`、`ILOnline`、`ILFinite`、`ILByte`、`ILProfile`、`ILSender`、`ILSyntax`、`ILRecv` 等，不修改它们）。检查：`scripts/check-il.sh`。

## 0. 结论摘要

IL-IV-C2 证明了接收语法无歧义（`ILRecv.tree_unique`）。无歧义只说明至多有一棵树，并没有给出计算这棵树的办法。本轮补上了这一步：先由字节计算出语法树，再由语法树得到精确码表，最后把 IL-III 的在线刻画实例化到 HTTP。

| 结论 | 定理 |
| --- | --- |
| 树检查器精确：`rvalid_b T = true ⇔ RValid T` | `ILDecode.rvalid_b_iff` |
| 语法树恢复：`decode_tree x = Some T ⇔ RValid T ∧ ryield T = x` | `ILDecode.decode_iff`（`ILDecode.decode_sound`、`ILDecode.decode_complete`） |
| 接收语言的精确码表 | `ILDecode.recv_tbl_exact`、`ILDecode.recv_exact_table`；成员可判定 `ILDecode.recv_dec` |
| 发送语言的精确码表，也就是 `qw_ok` 与 `Sat qw_ok` 的精确码表 | `ILDecode.send_tbl_exact`、`ILDecode.send_exact_table`、`ILDecode.qw_ok_table`、`ILDecode.sat_table` |
| 码性质（非空、前缀、观察一致） | `ILDecode.recv_code`、`ILDecode.send_code`、`ILDecode.qw_ok_recv_code`、`ILDecode.sat_code`、`ILDecode.ilp_code` |
| 在线可实现 | `ILDecode.recv_online`、`ILDecode.send_online`、`ILDecode.qw_ok_online`、`ILDecode.sat_online` |
| Persistent 投影 | 在线可实现 ⇔ 存在精确码表（`ILDecode.ilp_online_iff`）；`recv_tbl` 不是它的精确码表（`ILDecode.ilp_not_recv_tbl`） |

汇总定理：`ILDecode.decode_closure`，其中包括 `ILOnline.chunk_invariance` 在三个解码器上的实例。

IL-IV-B 之前一直缺少 `qw_ok` 的精确码表，因此 `qw_ok` 的在线解码器也无法构造。这两点本轮都已解决：`ILDecode.qw_ok_table`、`ILDecode.qw_ok_online`。

## 1. IL101：可计算性审计

| 对象 | 形式 | 可计算性 | 本轮处理 |
| --- | --- | --- | --- |
| `ILRecv.RValid` | ABNF 成员、布尔字段语义、`Forall`；CONNECT 无内容时含 `∃ n, CLlen fs n` | 每一项都可判定；其中的存在量词可以用第一个 Content-Length 元素的值作为见证 | `ILRecv.rvalid_b`（已有可靠性）+ IL102 完备性 |
| `ILRecv.RecvBO` | `∃ T`，T 是树 | 检查给定的树不等于找到树 | IL103–IL105 的 `decode_tree` |
| `ILRecv.Canonical` | `∀ T`，对所有合法树 | 由唯一性，只需检查恢复出的那一棵（证明里用 `tree_unique` 只是为了说明这一点，不用它做选择） | `ILRecv.canon_b` 作用在 `decode_tree` 的结果上 |
| `ILSyntax.SendBO` | `∃` 字段、载荷、块列表 | 由 `ILRecv.send_canon` 归约为前两项 | IL107 |
| `ILSyntax.Repr` | `∃ w : qwrite`，含函数 `qw_hx` | 本轮没有处理 | 留给 IL-IV-D3 |
| `ILp fam_spec` | 写出上的性质 | 由 `ILRecv.ilp_recv` 和 IL106，给定写出时可判定；作为字节语言还需判定 `Repr` | 第 6 节 |

## 2. IL102：树检查器的完备性

`ILDecode.rvalid_b_complete`：`RValid T → rvalid_b T = true`。证明逐项对应 `ILDecode.techunk_b_complete`、`ILDecode.cllen_b_complete`、`ILDecode.noframe_b_complete`、`ILDecode.payok_b_complete`。CONNECT 无内容且带 Content-Length 的情形，由 `ILDecode.cllen_hd` 用第一个元素的值作为见证。与 IL99 的可靠性合起来得到 `ILDecode.rvalid_b_iff`。

## 3. IL103：从字节恢复语法树

`ILDecode.parse_tree` 只做确定性的切分：

- `ILDecode.dsplit`：在第一个给定字节处切分。方法和目标在 SP 处切分，字段名在冒号处切分。
- `ILDecode.dline`：在第一个 CR 处切分，并要求后面紧跟 LF。用于请求行、字段行和块行。
- `ILDecode.dfields`：逐行读字段，遇到空行停止。字段值保留冒号之后的原始字节，不做去空白。
- `ILDecode.dchunks`：块行的长度取最长的十六进制前缀，其余部分是扩展。长度为 0 的行是末块。数据按长度截取，不按分隔符查找，所以数据中可以出现 CRLF。
- 载荷类型由去空白后的分帧字段决定：CONNECT 时无内容；有 Transfer-Encoding 时按 chunked 读；有 Content-Length 时把剩余字节作为内容；否则无内容。

`ILDecode.decode_tree` 在 `parse_tree` 的结果上再检查两件事：`rvalid_b` 为真，且产出与输入逐字节相等。递归的燃料取输入长度加一，`ILDecode.len_fields`、`ILDecode.len_chunks` 证明这个燃料足够。

## 4. IL104–IL105：可靠性与完备性

- `ILDecode.decode_sound`：`decode_tree x = Some T → RValid T ∧ ryield T = x`。这一方向由最后的检查直接得到。
- `ILDecode.decode_complete`：`RValid T → decode_tree (ryield T) = Some T`。核心是 `ILDecode.parse_complete`：每一步切分都恰好落在树的边界上。依据与无歧义证明相同：方法与目标不含 SP，行内容不含 CR，字段名不含冒号且非空，扩展不以十六进制数字开头，块长为正而末块值为 0（`ILDecode.dsplit_app`、`ILDecode.dline_app`、`ILDecode.dfields_ok`、`ILDecode.dchunks_ok`）。

两个方向合起来是 `ILDecode.decode_iff`。恢复出的树保存原始字节，包括去空白之前的字段值（`ryield T = x`）。`tree_unique` 在证明中没有用作选择原则：`decode_tree` 是直接计算出来的。

## 5. IL106–IL107：精确码表

- `ILDecode.recv_tbl x := option_map rview (decode_tree x)`。`ILDecode.recv_tbl_exact`：`recv_tbl x = Some v ⇔ RecvBO x v`。在 `ILCode.ExactTable` 的意义下，它是树语言 `RValid` 的精确码表（`ILDecode.recv_exact_table`）。
- `ILDecode.send_tbl x`：先恢复语法树，若 `canon_b` 为真，返回观察。`ILDecode.send_tbl_exact`：`send_tbl x = Some v ⇔ SendBO x v`，由 `ILRecv.send_canon` 与 `decode_iff` 得到。
- 同一张表也是以下三个语言的精确码表：
  - `qw_ok`（`ILDecode.qw_ok_table`，经 `ILSyntax.send_sound`、`ILSyntax.send_complete`）；
  - `Sat qw_ok`（`ILDecode.sat_table`）；
  - 规范树语言 `ILDecode.SendTree`（`ILDecode.send_exact_table`）。

## 6. IL108：码性质

`ILDecode.recv_prefix`：若 `RecvBO x v` 且 `RecvBO (x ++ s) v'`，则 `s = []` 且 `v = v'`。这一步经过到 strict 解析器的桥（`ILRecv.recv_obs`、`ILSyntax.obs_req_bridge`）和后缀稳定性（`ILProfile.be_spec_suffix`）。由它得到 `ILDecode.recv_code_of`：任何被接收语言读出的写出语言都是非空、观察一致的前缀码。实例有五个：

- 接收树语言（`ILDecode.recv_code`）；
- 规范树语言（`ILDecode.send_code`）；
- `qw_ok`（`ILDecode.qw_ok_recv_code`，与 `ILByte.qw_ok_code` 是两条独立的证明）；
- `Sat qw_ok`（`ILDecode.sat_code`）；
- `ILp fam_spec`（`ILDecode.ilp_code`）。

## 7. IL109：在线可实现性

把 `ILFinite.online_char` 应用于第 5、6 节的结果：

- `ILDecode.recv_online`：接收树语言（编码 `ryield`，观察 `rview`）；
- `ILDecode.send_online`：规范树语言；
- `ILDecode.qw_ok_online`：`qw_ok`（编码 `qw_bytes`，观察 `qw_view`）；
- `ILDecode.sat_online`：`Sat qw_ok`。

这里的在线可实现性是 `ILOnline.OnlineRealizes` 的含义：零前瞻，在码字最后一个字节提交，对任意输入可靠，任意分块结果相同。解码器（`ILOnline.odec_of`）的缓存没有上界，因为一条消息的长度没有上界。所以这里不包含有限内存，也不包含效率方面的结论。

**Persistent 投影另作处理。** `ILDecode.ilp_online_iff`：`ILp fam_spec` 在线可实现，当且仅当它有精确码表。`ILDecode.ilp_recv_tbl`：`recv_tbl` 是它的精确码表，当且仅当所有被接收的字节+观察都可表示。由 `x10` 可知这个条件不成立（`ILDecode.ilp_not_recv_tbl`）。所以接收语言的精确码表本身不能给出 `ILp fam_spec` 的精确码表，后者需要判定 `Repr`，留给 IL-IV-D3。

## 8. IL110：闭合

`ILDecode.decode_closure` 汇总了以下结论：

- 检查器精确；
- 语法树可恢复；
- 接收、发送两张精确码表，以及 `qw_ok` 的码表；
- 两个树语言的码性质；
- 接收、发送、`qw_ok` 三个在线解码器，以及它们的分块不变性；
- `recv_tbl` 不是 `ILp fam_spec` 的码表。

证明链：独立语法（IL-IV-C2）→ 可计算的语法树（本轮）→ 精确码表 → IL-III 的在线刻画。整条链都在同一个机器验证的证明中。

## 9. 局限

- 只对 strict profile。
- 解码器的缓存无界；有限状态和资源下界留给 IL-IV-D2。
- `ILp fam_spec` 作为字节语言的精确码表需要判定 `Repr`，没有完成，留给 IL-IV-D3。
- 前缀性的证明经过 strict 解析器的后缀稳定性，没有在语法树上直接证明。
- 递归使用燃料，所需大小已经证明。没有分析计算复杂度。
- `GSize` 类的可表示性仍未判定。本轮的结论不依赖它。
- 观察仍是方法、目标、内容；没有修改 SD v1.0、具体实现或既有理论文件。
