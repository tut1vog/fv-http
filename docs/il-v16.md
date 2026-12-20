# 互操作语言 IL-IV-E2-B（IL151–IL160）：写出上 Weak 判定性的精确边界

源文件：`theories/ILDecide.v`（导入 `ILPending`、`ILWeak`、`Wait`、`Sound`、`Prefix` 等，不修改它们）。检查：`scripts/check-il.sh`。

## 0. 结论摘要

本轮把研究域限制在写出的字节 `qw_bytes w` 上，那里才决定 `ILw fam_spec`。结果是：Weak 在写出上的判定，归结为**一个**明确的语义区域。

| 问题 | 结论 | 定理 |
| --- | --- | --- |
| 构造逻辑审计 | 等待时，语义等待与注定失败互斥，其并集不可被否定；并集本身需要 `Extendable` 在该输入上的排中律 | `ILDecide.semwait_doomed_disjoint`、`ILDecide.pending_nn`、`ILDecide.pending_split_lem` |
| 三种强度 | `Ext ⇒ ¬¬Ext`；`¬¬¬Ext ⇔ ¬Ext`；`dead_dec_of_ilw` 只给出 `¬Ext` 与 `¬¬Ext` 之间的选择 | `ILDecide.ext_nn`、`ILDecide.nnn_ext` |
| 受限域 | 每个写出的字节都含完整头部（最宽松的读法），所以 `lenient` 在写出上从不在头部等待，只在正文中等待；上一轮的死亡等待族不是任何写出的字节 | `ILDecide.qw_head_ended`、`ILDecide.pend_body`、`ILDecide.conn_not_write` |
| 等待的分类 | 头部结束后，等待只在 Content-Length 正文或 chunked 正文中；前者总可延伸 | `ILDecide.wait_classes`、`ILDecide.len_wait_ext` |
| 受限归约 | 写出等待于 Content-Length 正文时不是 Weak 成员；不在这一类的等待写出都在 chunked 正文中等待 | `ILDecide.ilw_len_decided`、`ILDecide.ilw_chunk_only` |
| 可判定片段 | `dom_len`（不等待，或等待于 Content-Length 正文）可判定，其上 `ilw_b (fun _ => false)` 精确 | `ILDecide.dom_len_iff`、`ILDecide.ilw_decide_len` |
| 组合 | 一个性质的可靠正测试与可靠负测试互不冲突，任一触发处二者组合精确 | `ILDecide.compose_consistent`、`ILDecide.compose_exact` |
| 正证书 | 后缀 `y` 使 `spec lenient (x ++ y)` 完整接受；存在这样的证书 ⇔ 可延伸 | `ILDecide.pos_cert_iff` |
| 负证书 | 前缀长度 `k` 使 `conn_b` 在前 `k` 字节上为真；可靠（注定失败、不可延伸），不宣称完备 | `ILDecide.neg_cert_sound` |
| 判定定理 | `ilw_dec_cert ys ks` 处处可靠；在 `Covered ys ks` 上精确（不等待，或 Content-Length 等待，或有给定的正、负证书） | `ILDecide.ilw_dec_cert_sound`、`ILDecide.ilw_dec_cert_exact` |
| 见证 | `w_lenp` 等待于 Content-Length 正文，判定为非成员；`w_chkp` 等待于 chunked 正文，在 `dom_len` 之外，由正证书判定为非成员 | `ILDecide.w_lenp_decided`、`ILDecide.w_chkp_cert` |

汇总：`ILDecide.decide_closure`。

**剩余的精确边界**：写出的字节在 chunked 正文中等待时，是否总可延伸。只有这一区域的写出，Weak 成员判定尚未完全解决。

## 1. IL151：构造逻辑审计

`ILPending.pending_char` 证明的是：在等待前提下，

- `SemWait ⇔ Extendable`；
- `¬ Extendable ⇔ Doomed`。

不加经典公理时，这两个等价式不能推出析取 `SemWait ∨ Doomed`，因为缺少 `Extendable` 的排中律。所以 [`il-v15.md`](il-v15.md) 中「`ONeedMore` = 语义等待 ⊎ 注定失败」只是经典逻辑下的集合解释，已在那里标注。

本轮在构造逻辑下证明的是：

| 命题 | 定理 |
| --- | --- |
| `¬ (SemWait ∧ Doomed)` | `ILDecide.semwait_doomed_disjoint` |
| 等待 ⇒ `¬¬ (SemWait ∨ Doomed)` | `ILDecide.pending_nn` |
| `(Ext ∨ ¬Ext)` ∧ 等待 ⇒ `SemWait ∨ Doomed` | `ILDecide.pending_split_lem` |
| `Ext ⇒ ¬¬Ext`，`¬¬¬Ext ⇔ ¬Ext` | `ILDecide.ext_nn`、`ILDecide.nnn_ext` |

三种强度：

| 强度 | 形式 | 本仓库中的来源 |
| --- | --- | --- |
| 反证不存在延伸 | `¬ Ext x` | `conn_doomed`、负证书 |
| 无法否定存在延伸 | `¬¬ Ext x` | `dead_dec_of_ilw` 的右分支 |
| 构造出延伸 | `Ext x` | `len_wait_ext`、正证书 |

`dead_dec_of_ilw` 的右分支只是 `¬¬ Ext`，本轮没有把它提升为 `Ext`。正证书给出的是第三种强度：一个具体的后缀。

## 2. IL152：受限域

`ILDecide.qw_split`：每个写出的字节都可以写成 `A ++ CR LF CR LF ++ Q`，其中 `A` 含有请求行中的 SP。

`ILDecide.he_gen`：对这样的字节，在最宽松的行读法（裸 LF 也算行尾）下，跳过前导空行后，有一个非空起始行，再往后有一个空行。所以有 `Spec.HeadEnded`（`ILDecide.qw_head_ended`）。它对任意写出成立，不需要 `qw_ok`，也不需要 `Repr` 之外的条件。由 `IL-IV-D3` 的发现，方法、目标、字段名与值都可以是任意字节，也可能含有自己的空行；这时头部只会更早结束。

由已有的 `Wait.head_loop_more`，头部已结束时 `head_loop` 不会等待。所以 `lenient` 在写出上等待时：

- 头部已被接受（版本 1、目标、Host、Connection 检查通过，且不是 CONNECT）；
- 等待发生在正文执行器里（`ILDecide.exec_more_head`、`ILDecide.pend_body`）。

[`il-v15.md`](il-v15.md) 的死亡等待族 `conn_pre r` 头部未结束（`ILDecide.conn_not_ended`），因此不是任何写出的字节（`ILDecide.conn_not_write`）。

## 3. IL154：等待的语义分类

适用前提：`HeadEnded x`（写出总满足）。`ILDecide.wait_classes`：等待的输入恰属以下两类之一，由可计算的 `len_wait` 区分。

| 类别 | 判别 | 结论 |
| --- | --- | --- |
| Content-Length 正文 | `len_wait p x = true`（已读头部中没有 Transfer-Encoding） | 总可延伸（`ILDecide.len_wait_ext`） |
| chunked 正文 | `len_wait p x = false`：头部中有 Transfer-Encoding，`body_exec` 等待 | 未判定 |

`len_wait_ext` 的证明只用 RFC 关系：

1. 由 `Sound.framing_exec_sound` 得到 `Framing`。
2. 若正文已经足够长，或者没有帧字段，则输入本身就满足 `Req`，与等待矛盾（`Main.spec_complete`）。
3. 否则补齐 `n - |x1|` 个字节，构造 `Req p (x ++ y) _ [] _`。

不对 profile 作任何假设。

## 4. IL153：受限域上的归约

- `ILDecide.ilw_len_decided`：写出在 Content-Length 正文中等待时，不是 Weak 成员。
- `ILDecide.ilw_chunk_only`：等待而不属于这一类的写出，头部有 Transfer-Encoding，并在 chunked 正文中等待。

与 `ILPending.ilw_dec_of_dead`、`ILPending.dead_dec_of_ilw` 结合：写出上 Weak 的判定，等价于 chunked 正文中等待的写出字节上不可延伸性的判定。

## 5. IL155–IL156：可判定片段与组合

- `ILDecide.dom_len` 是可计算的布尔函数，`ILDecide.dom_len_iff` 给出其含义。在 `dom_len w = true` 上，`ilw_b (fun _ => false)` 精确判定 `ILw fam_spec`（`ILDecide.ilw_decide_len`）。
- `ILDecide.compose_consistent`、`ILDecide.compose_exact`：对任意性质 `P`，可靠的正测试（`pos x = true → P x`）与可靠的负测试（`neg x = true → ¬ P x`）不会同时触发；在任一触发的输入上，`pos` 精确判定 `P`。不同可判定片段按这一方式组合：可延伸性的正片段（`len_wait`、正证书）与负片段（负证书）。

## 6. IL157–IL158：证书

- 正证书：`ILDecide.pos_check x y` 是一次 `spec lenient` 计算，真当且仅当 `x ++ y` 被完整接受。`ILDecide.pos_cert_iff`：`Extendable lenient x ⇔ ∃ y, pos_check x y = true`。所以可延伸性是半可判定的（按 `y` 枚举），证书机器可检查。
- 负证书：`ILDecide.neg_check x k = conn_b (firstn k x)`。`ILDecide.neg_cert_sound`：在任意 profile 下，它推出注定失败与不可延伸（由 `ILPending.conn_b_doomed` 与 `ILWeak.doomed_closed`）。不宣称完备：一般的不可延伸性没有已知的有限证书。

## 7. IL159：Weak 判定定理

```
ilw_dec_cert ys ks w := ilw_b (dead_b ks) w
Covered ys ks w      := ¬ PendW w ∨ ext_b ys (qw_bytes w) = true ∨ dead_b ks (qw_bytes w) = true
ext_b ys x           := len_wait lenient x || existsb (pos_check x) ys
dead_b ks x          := existsb (neg_check x) ks
```

- `ILDecide.ilw_dec_cert_sound`：结果为 `true` ⇒ `ILw fam_spec w`，对任意 `ys`、`ks` 成立。
- `ILDecide.ilw_dec_cert_exact`：在 `Covered ys ks w` 上，结果精确。

覆盖域包含：

- 所有不等待的写出；
- 所有在 Content-Length 正文中等待的写出；
- 所有带有给定证书的写出。

不在覆盖域内的写出只能在 chunked 正文中等待，且没有给出证书（`ILDecide.ilw_chunk_only`）。

见证：

- `ILDecide.w_lenp_decided`：`Host: a`、`Content-Length: 5`、正文 `ab`。它等待于 Content-Length 正文，在 `dom_len` 中，不是 Weak 成员。
- `ILDecide.w_chkp_cert`：`Host: a`、`Transfer-Encoding: chunked`、正文 `5 CRLF ab`。它等待于 chunked 正文，不在 `dom_len` 中，但正证书 `y_chk` 使它被覆盖，并判定为非成员。

## 8. IL160：汇总与剩余义务

`ILDecide.decide_closure` 汇总了上述结论。

一般结论（任意字节串）：

- 等待不可靠（`ILPending.conn_doomed`）；
- 可延伸性半可判定（`pos_cert_iff`）；
- 一般的不可延伸性判定未知。

受限结论（写出）：

- 不在头部等待；
- Content-Length 等待可判定且总可延伸；
- Weak 在 `dom_len` 上一次解析可判定，在证书覆盖域上精确。

剩余计算性义务只有一项：chunked 正文中等待的写出是否总可延伸。若成立，`ilw_b (fun _ => false)` 在全部写出上精确，Weak 在写出上完全可判定。

chunked 正文中的等待有三种位置：

| 位置 | 预期 |
| --- | --- |
| 块数据未读完，或块数据后的 CR LF 未读完 | 直接补齐可完成 |
| 未完成的块长行 | 需要 `Viable` 的可行性完成与 CR 规范化的配合 |
| 未完成的尾部字段 | 需要尾部字段值的 `frule` 分析 |

本轮没有形式化这三者。

## 9. 局限

- chunked 正文等待的可延伸性未证（见第 8 节）。
- 负证书只有 Connection 一族，只对任意字节有用；它的输入不是写出的字节（`ILDecide.conn_not_write`），所以在写出上不会触发。在写出上真正可能需要的负证书（chunked 正文中的死亡状态）是否存在未知。
- 正证书需要外部给出候选后缀，本轮没有完备的搜索界。
- 只讨论数学可判定性，没有效率。观察与 profile 不变，SD 未动，没有加入公理。
- 判定函数的返回值不使用正证书：`ilw_dec_cert ys ks w = ilw_b (dead_b ks) w`，`ys` 只出现在 `Covered` 中。所以已证的是两件事：`ilw_dec_cert ys ks w = true ⇒ ILw fam_spec w`；`Covered ys ks w ⇒ (ilw_dec_cert ys ks w = true ⇔ ILw fam_spec w)`。**任意 `qwrite` 上的完整 Weak 判定算法尚未得到。** 这一问题登记为 IL-Open-01（[`il-v17.md`](il-v17.md) 第 9 节），暂不继续推进。
