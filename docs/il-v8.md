# 互操作语言 IL-IV-B（IL71–IL80）：发送方规约与 Persistent IL 的精确关系

源文件：`theories/ILSender.v`（导入 `Spec`、`Exec`、`Main`、`SpRun`、`Complete`、`Ambiguity`、`H1Ser`、`FwdSer`、`ReqFwd`、`ILCore`、`ILCode`、`ILByte`、`ILProfile`，不修改它们）。检查：`scripts/check-il.sh`。

## 0. 结论摘要

问题：写出器条件 `qw_ok`（合法的块长写出器 `hx_ok`、规范的头部 `qser_ok`、一致的帧 `qfr_ok`）只是方便证明的充分条件，还是在消除内部表示差异之后已经接近 `ILp fam_spec` 的充要条件？

回答分两层。

| 层 | 关系 | 定理 |
| --- | --- | --- |
| 对象层（`qwrite` 集合） | `qw_ok ⊊ qw_ok_loc ⊊ Sat qw_ok`，三者的字节投影、字节+观察投影都相同 | `ILSender.repr_strict`、`ILSender.ok_loc`、`ILSender.loc_sat`、`ILSender.loc_strict` |
| 字节层（消去表示之后） | `Sat qw_ok ⊊ ILp fam_spec`；等号成立当且仅当每个 Persistent 字节串都由某个 `qw_ok` 写出产生 | `ILSender.sat_ok_ilp`、`ILSender.sat_ilp_iff`、`ILSender.sat_ok_strict` |
| 规范 Content-Length 片段 | `ILp fam_spec = Sat qw_ok`，并且等于显式条件 `len_ok` | `ILSender.qlen_char` |
| 规范 chunked 片段 | `ILp fam_spec = Sat qw_ok = qw_ok_loc`，并且等于显式条件 `chunk_ok` | `ILSender.chunk_char` |

所以：`qw_ok` 在对象层不是必要条件，差距全部是接收者看不到的表示差异（未使用长度上的块长写出器、字段切分）；在字节层它也不是必要条件，但差距是可以逐项列出的**非规范字节形式**（字段值前的 OWS、大写的传输编码名、块扩展）和一个**语义排除**（无内容的 CONNECT）。在头部规范、帧字段规范的片段上，消去表示之后 `qw_ok` 是精确的充要条件；片段前提里每一条都有见证说明去掉它等号就不成立。`ILSender.sender_il_char` 汇总。

所有刻画对任意 `qwrite` 成立；IL78、IL79 只加下面列出的片段前提，`hx_ok`、`target_ok`、`host_ok`、帧一致性都是推出的，不是假设的。

## 1. IL71：语言的三个投影

| 投影 | 定义 | 说明 |
| --- | --- | --- |
| 对象语言 | `L : qwrite -> Prop` | 原来的 `lang` |
| 字节+观察 | `ILSender.proj_bo L (x, v)`：存在 `w ∈ L`，`qw_bytes w = x`、`qw_view w = v` | 接收者能区分的全部信息 |
| 字节 | `ILSender.proj_b L = ILCode.blang qw_bytes L` | 复用 IL-II 的 `blang`；`ILSender.blp_proj`：`ILByte.BLp B` 就是 `proj_b (ILp B)` |

`ILSender.proj_b_bo`：字节投影是字节+观察投影的第一分量。两者对语言包含单调（`ILSender.proj_bo_mono`、`ILSender.proj_b_mono`）。

## 2. IL72–IL73：观测等价与 IL 不变性

`ILSender.oeq w1 w2`：`qw_bytes w1 = qw_bytes w2` 且 `qw_view w1 = qw_view w2`。它是等价关系（`ILSender.oeq_refl`、`ILSender.oeq_sym`、`ILSender.oeq_trans`）。

`pers_at`、`strong_at`、`weak_at` 只通过字节和（方法、目标、内容）读写出，所以对任意族 `B`，三层都对 `oeq` 封闭：`ILSender.ilp_closed`、`ILSender.ils_closed`、`ILSender.ilw_closed`（`ILSender.Closed`）。这里不需要 `WF`，也不需要族非空。

## 3. IL74：发送方饱和

`ILSender.Sat L w`：存在 `w' ∈ L` 且 `oeq w w'`。

| 定理 | 结论 |
| --- | --- |
| `ILSender.sat_ext`、`ILSender.sat_closed`、`ILSender.sat_least` | `Sat L` 是包含 `L` 的最小 `oeq` 封闭语言 |
| `ILSender.sat_idem` | 幂等 |
| `ILSender.proj_bo_sat`、`ILSender.proj_b_sat` | 饱和不改变两个投影 |
| `ILSender.sat_sub_iff` | `Sat L1 ⊆ Sat L2 ⇔ proj_bo L1 ⊆ proj_bo L2`：饱和之后的比较就是字节+观察投影的比较 |
| `ILSender.sat_ok_ilp` | `Sat qw_ok ⊆ ILp fam_spec`（由 `sat_least`、`ilp_closed`、`ILCore.ok_pers_spec`） |

第二个包含是否严格见第 6 节：严格。

## 4. IL75：对象层严格性

Content-Length 写出从不调用块长写出器（`ILSender.qlen_hx_free`：`qw_fr w = QLen` 时 `oeq w (set_hx h w)`）。

见证：`ILSender.w_good` 是一个 `qw_ok` 的 `GET`（`ILSender.w_good_ok`），`ILSender.w_bad` 只把块长写出器换成常数空串，所以不满足 `hx_ok`（`ILSender.w_bad_not_ok`），但字节与观察完全相同。`ILSender.repr_strict`：

- `qw_ok ⊆ Sat qw_ok`，`w_bad ∈ Sat qw_ok \ qw_ok`（对象层严格）；
- `proj_b (Sat qw_ok) = proj_b qw_ok`，`proj_bo (Sat qw_ok) = proj_bo qw_ok`（字节层与字节+观察层相等）。

对象层的严格性因此不说明 `qw_ok` 太强：它只排除了接收者无法区分的表示。

## 5. IL76：局部写出条件

`hx_ok` 对全部正长度量化；一次写出只用到非空块的长度。`ILSender.hx_loc hx fr`：`QLen` 时恒真；`QChunk cs _` 时每个块要么为空，要么 `hx (length d)` 是合法块长且值为 `length d`。`ILSender.qw_ok_loc` 把 `hx_ok` 换成 `hx_loc`，其余不变。

| 定理 | 结论 |
| --- | --- |
| `ILSender.ok_loc` | `qw_ok ⊆ qw_ok_loc` |
| `ILSender.loc_sat` | `qw_ok_loc ⊆ Sat qw_ok`：用 `ILSender.patch`（使用到的长度取原写出器，其余取 `hex`）得到满足 `hx_ok` 的写出，字节不变（`ILSender.patch_bytes`，依据 `ILSender.chunks_ext`） |
| `ILSender.loc_strict` | `qw_ok_loc ⊊ Sat qw_ok`：`ILSender.w_split` 把两条字段行写成一条值里含 CRLF 的字段，不满足 `field_ok`；它与两字段的 `ILSender.w_two` 字节、观察都相同 |

所以除块长写出器之外，字段切分也是一种表示差异；`qw_ok_loc` 只消去了前者，`Sat` 同时消去两者。

## 6. IL77：投影桥与字节层问题

`ILSender.proj_bridge`：若 `B` 有成员、`L1, L2 ⊆ ILp B`，则 `proj_b L1 ⊆ proj_b L2 ⇔ proj_bo L1 ⊆ proj_bo L2`。依据是 `ILByte.ilp_coherent`：同一 Persistent 语言里字节相同则观察相同。

`ILSender.sat_ilp_iff`：对 `L ⊆ ILp B`（`B` 有成员），`Sat L = ILp B ⇔ proj_b (ILp B) ⊆ proj_b L`。于是 “`qw_ok` 消去表示后是否必要” 成为一个只关于字节串的问题。

答案是否定的。三个写出都在 `ILp fam_spec` 中（用 `ILProfile.ilp_dec_ok` 计算得到），都不在 `Sat qw_ok` 中：

| 见证 | 字节特征 | 为什么不在 `Sat qw_ok` | 定理 |
| --- | --- | --- | --- |
| `ILSender.w_ows` | `host: a`（冒号后有 SP） | `qw_ok` 写出的字段经 `strict` 读回只差 SP 串长度（`ILSender.ok_read`，依据 `ReqFwd.qser_roundtrip` 与 `Ambiguity.req_unique`），所以值只能是 `a`，写出的字节没有这个 SP | `ILSender.ows_not_sat` |
| `ILSender.w_conn` | 无内容的 `CONNECT a:1` | 读回的方法是 `CONNECT`，`qser_ok` 排除它 | `ILSender.conn_not_sat` |
| `ILSender.w_tec` | `transfer-encoding: CHUNKED` | 读回的 TE 值只能是 `CHUNKED`，`qfr_ok` 要求恰为小写 `chunked`（QLen 要求没有 TE） | `ILSender.tec_not_sat` |

`ILSender.sat_ok_strict` 汇总三者，并得出 `proj_b (ILp fam_spec) ⊄ proj_b qw_ok`。

另一个候选：`ILSender.w_ext` 的块长写出器写出 `1;a`（块扩展），在 `ILp fam_spec` 中且不满足 `qw_ok_loc`（`ILSender.w_ext_ilp`）；是否存在同字节的 `qw_ok` 写出本轮没有证明（需要分析任意 `cs'` 的块编码）。

## 7. IL78：规范 Content-Length 片段

`ILSender.QLenFrag w`：`qw_fr w = QLen` 且 `ILSender.CanonHead w`。片段前提逐条说明：

| 前提 | 用途 | 去掉后的反例 |
| --- | --- | --- |
| `qw_fr w = QLen` | 载荷就是内容本身；块长写出器不被调用，所以对 `qw_hx` 无任何要求 | — （chunked 见 IL79） |
| `matchb method_r (qw_m w)`、`matchb request_target (qw_t w)` | 请求行在写出器的 SP 处切开，`strict` 读出的方法、目标就是写出的（`ILSender.head_canon`） | — |
| `forallb field_ok (qw_fs w)` | 字段行就是写出的字段（至多差 SP 串长度，`ILSender.head_det2`），值已去掉首尾空白 | `w_ows` |
| 不是 `CONNECT` | 头部之后是内容而不是隧道数据 | `w_conn` |

每个反例只违反表中对应的一条前提，其余前提都成立（`ILSender.gap_premises`）。

推出（不假设）的条件 `ILSender.len_ok`：`target_ok strict`、`host_ok 1`、没有 Transfer-Encoding、`cl_ok`（Content-Length 唯一、是数字、等于内容长度；无 Content-Length 时内容为空）。

`ILSender.qlen_char`：在片段上 `ILp fam_spec w ⇔ len_ok w ⇔ Sat qw_ok w ⇔ qw_ok (set_hx hex w)`。

必要方向的证明（`ILSender.ilp_len_ok`）：由 `ILProfile.ilp_spec_char` 得到一次 `strict` 接受，`Main.spec_accept` 转为 `Req`；`ILSender.ilp_head` 用 `Complete.head_loop_complete` 证明头部解析唯一（`ILSender.head_det2`），从而读出的头部与写出的相符，得到 `target_ok`、`host_ok`（`ILSender.host_ok_sim`）和一个 `Body` 推导；三种情形中 chunked 不可能（解码结果比输入短，`ILSender.chunked_shrink`），定长情形用 `strict` 不接受重复 Content-Length 与 `field_ok` 的去空白得到 `cl_ok`（`ILSender.cl_ok_of_length`），无帧情形得到空内容。

## 8. IL79：规范 chunked 片段

`ILSender.ChunkFrag w cs tr`：

| 前提 | 用途 | 去掉后的反例 |
| --- | --- | --- |
| `qw_fr w = QChunk cs tr`、`forallb field_ok tr` | 载荷是 `cs`、`tr` 的块编码 | — |
| `CanonHead w` | 同 IL78 | `w_ows`、`w_conn` |
| `hx_loc (qw_hx w) (qw_fr w)` | 用到的块长合法（只要求用到的长度，IL76） | `w_ext`（满足其余前提，在 `ILp fam_spec` 中，但不满足 `hx_loc`） |
| TE 值恰为 `[chunked]`、没有 Content-Length | 帧字段是规范形式 | `w_tec` |

推出的条件 `ILSender.chunk_ok`：`target_ok strict`、`host_ok 1`、内容等于块的拼接 `concat cs = qw_body w`。

`ILSender.chunk_char`：在片段上 `ILp fam_spec w ⇔ chunk_ok w cs ⇔ Sat qw_ok w ⇔ qw_ok_loc w`。

内容等于块拼接的证明不分析块解析器：把内容换成 `concat cs` 得到一个 `qw_ok_loc` 写出，它在 `ILp fam_spec` 中，并且与 `w` 字节相同（块编码不读内容字段），由 `ILByte.ilp_coherent` 两者观察相同。这是 IL77 投影桥的直接用法。

注意 IL79 的帧字段前提比 IL78 多：`w_tec` 说明 TE 规范性不能从 Persistent 推出。`w_ext` 说明 `hx_loc` 也不能推出。

## 9. IL80：汇总

`ILSender.sender_il_char`：

1. 对象层：`qw_ok ⊊ Sat qw_ok`，`qw_ok ⊆ qw_ok_loc ⊊ Sat qw_ok`，字节+观察投影相同；
2. 字节层：`Sat qw_ok ⊆ ILp fam_spec`，等号 ⇔ 字节投影包含，等号不成立；
3. 两个规范片段上：`ILp fam_spec = Sat qw_ok`。

对用户问题的回答：`qw_ok` 不只是方便证明的条件。它的超出部分分为两类：一类是表示差异，已由 `Sat` 精确消去，且不影响任何接收者；另一类是规范形式要求（去空白的字段值、小写 `chunked`、合法块长无扩展）与 CONNECT 排除。在去掉这两类差异的片段上，它就是 `ILp fam_spec` 的充要条件。`ILp fam_spec` 比 `Sat qw_ok` 多出的部分是 RFC 允许、全部 profile 都以 Persistent 语义读出、但规范写出器不产生的字节形式。

## 10. 边界与局限

- `proj_b (ILp fam_spec) \ proj_b qw_ok` 没有完整刻画：本轮给出三个证明了的成员与一个候选（`w_ext`），不声称已经列全；完整的 HTTP 语法刻画留给 IL-IV-C。
- 片段前提中的方法、目标语法前提没有给出去掉后的反例；它们保证请求行切分与写出一致，去掉后可能仍有 Persistent 写出，但观察会与写出的分量不同的情形需要单独分析。
- `ok_read` 依赖 `strict` 读回只差 SP 串长度；若观察扩大到字段，第 6 节的论证仍可用，但 IL73 的不变性需要对新的观察重新检查。
- Weak 层的 `ONeedMore` 问题本轮不处理。
- 没有修改 SD v1.0、具体实现或任何既有理论文件。
