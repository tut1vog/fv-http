# 互操作语言 IL-IV-A（IL61–IL70）：RFC profile 归约与量化消除

源文件：`theories/ILProfile.v`（导入 `Spec`、`Mono`、`Main`、`Prefix`、`ReqFwd`、`ILCore`，不修改它们）。检查：`scripts/check-il.sh`。

## 0. 结论摘要

`ILCore.fam_spec` 对 `2^24` 个 profile 各有一个成员 `be_spec q`；三层语言都对全部成员与全部后缀量化。对当前观察（方法、请求目标、内容），两个量化都可以消去：

| 层 | 归约到 | 单次判断 | 定理 |
| --- | --- | --- | --- |
| Persistent | `strict` | `be_spec strict (qw_bytes w) = Some (qw_m w, qw_t w, qw_body w, [])` | `ILProfile.ilp_strict`、`ILProfile.ilp_spec_char` |
| Strong | `strict` | 同上：在 `fam_spec` 上 Strong 与 Persistent 相等 | `ILProfile.ils_strict`、`ILProfile.ils_ilp_spec`、`ILProfile.ils_spec_char` |
| Weak | `lenient` | 只部分消去：`lenient` 对写出本身接受或拒绝时不再需要后缀，等待更多输入时仍需量化 | `ILProfile.ilw_lenient`、`ILProfile.ilw_spec_cases` |

两个代表不能互换（`ILProfile.weak_strict_not_all`、`ILProfile.pers_lenient_not_all`）。Persistent（因而 Strong）语言的成员资格有正确且完备的布尔判定函数 `ILProfile.ilp_dec`（`ILProfile.ilp_dec_ok`）。

所有结论对任意 `qwrite` 成立，没有 `qw_ok` 前提。

## 1. IL61：审计

| 现有定理 | 前提 | 结论 | 本轮用法 |
| --- | --- | --- | --- |
| `Main.spec_accept` | 无 | `spec p x = OAccept r rest c` ⇒ `Req p x r rest c` | 把可执行接受转为关系 |
| `Mono.Req_mono` | `profile_le p q` | `Req p x r x' c` ⇒ `Req q x r x' c`（请求、剩余、关闭标志都不变） | 沿 profile 序上移 |
| `Main.spec_complete` | 无 | `Req p x r rest c` ⇒ `spec p x = OAccept r' rest c'` 且 `req_sim r r'` | 回到可执行解析器 |
| `SpRun.req_sim` | — | 方法、目标、版本、内容相等；字段只差 obs-fold 展开的 SP 长度 | 观察（方法、目标、内容）与剩余字节都保持 |
| `Prefix.spec_prefix_accept`、`Prefix.spec_prefix_reject` | 无 | 接受与拒绝在追加后缀后保持，接受时剩余追加同一后缀 | 后缀稳定性 |
| `Mono.profile_le_strict`、`Mono.profile_le_lenient` | 无 | `strict` 最小，`lenient` 最大 | 两个代表 |

`req_sim` 允许字段值的 SP 长度不同，但当前观察不含字段，所以不影响结论；若 IL-V 扩大观察到字段，需要重新审计这一点。`ws_colon` 不影响任何一步（`lenient` 打开它，仍是 `fam_spec` 的成员）。

`ILProfile.be_spec_accept`：`be_spec` 报告的四元组来自 `spec` 的一次接受。

## 2. IL62–IL63：单调性与传播方向

| 定理 | 结论 |
| --- | --- |
| `ILProfile.be_spec_mono` | `profile_le p q` 且 `be_spec p x = Some v` ⇒ `be_spec q x = Some v`（观察与剩余完全相同） |
| `ILProfile.pers_up` | Persistent 沿序向上传播 |
| `ILProfile.strong_up` | Strong 沿序向上传播 |
| `ILProfile.weak_down` | Weak 沿序向下传播 |

Weak 方向相反：它约束的是「接受时读对」，接受的输入越多约束越强。

## 3. IL64–IL66：归约

| 定理 | 结论 |
| --- | --- |
| `ILProfile.ilp_strict` | `ILp fam_spec w ↔ pers_at (be_spec strict) w` |
| `ILProfile.ils_strict` | `ILs fam_spec w ↔ strong_at (be_spec strict) w` |
| `ILProfile.strong_pers_spec` | 对每个 profile，`strong_at (be_spec p) w ↔ pers_at (be_spec p) w` |
| `ILProfile.ils_ilp_spec` | `ILs fam_spec = ILp fam_spec`（逐点） |
| `ILProfile.ilw_lenient` | `ILw fam_spec w ↔ weak_at (be_spec lenient) w` |

Strong 与 Persistent 在 `fam_spec` 上相等，原因是后缀稳定性：取空后缀时 Strong 要求接受且剩余为空，再由后缀稳定性得到对所有后缀精确保留。抽象族上二者不同（`ILByte.ils_not_prefix_free` 用的是读完即关闭的接收者）。

反例：

- `ILProfile.w_lf`：方法字段里放了一整行以裸 LF 结尾的请求行。`strict` 拒绝，所以它在 `strict` 的 Weak 语言里；`lenient` 读出方法 `GET`，所以不在 `ILw fam_spec` 里（`ILProfile.weak_strict_not_all`）。
- `ILProfile.w_ctl`：字段值含 CTL 字节。`lenient` 持久地读出它，`strict` 拒绝，所以不在 `ILp fam_spec` 里（`ILProfile.pers_lenient_not_all`）。

两个反例都用 `vm_compute` 在可执行解析器上算出，只是模型中的见证。

## 4. IL67–IL68：后缀稳定性与量化消除

| 定理 | 结论 |
| --- | --- |
| `ILProfile.be_spec_suffix` | 每个 profile：接受 `x` 剩 `r` ⇒ 接受 `x ++ y` 剩 `r ++ y`，观察不变 |
| `ILProfile.be_spec_reject` | 拒绝 `x` ⇒ 拒绝 `x ++ y` |
| `ILProfile.SuffixStable`、`ILProfile.spec_suffix_stable` | 后缀稳定的一般定义；每个 `be_spec p` 都满足 |
| `ILProfile.pers_once` | 后缀稳定的接收者：`pers_at be w ↔ be (qw_bytes w) = Some (观察, [])` |
| `ILProfile.once_not_pers` | 没有后缀稳定性时单次完整解析推不出 Persistent：`be_all` 把整段输入读成一个请求 |
| `ILProfile.ilp_spec_char`、`ILProfile.ils_spec_char` | `ILp fam_spec w ↔ be_spec strict (qw_bytes w) = Some (qw_m w, qw_t w, qw_body w, [])`，`ILs` 相同 |
| `ILProfile.ilw_spec_cases` | Weak：`lenient` 对写出本身接受时等价于读对且剩余为空；拒绝时恒成立；等待更多输入时保留原来的后缀量化 |

逻辑关系：Persistent ⇒ 单次完整消费总是成立（取空后缀）；反方向恰好需要后缀稳定性，而后缀稳定性是 `spec` 的性质（`Prefix.spec_prefix_accept`），不是序列化器的性质。所以这里没有假定序列化器生成的报文规范：任意写出都直接交给 `strict` 解析判断。

## 5. IL69：可执行判定

`ILProfile.ilp_dec w`：运行一次 `be_spec strict`，比较方法、目标、内容，并检查剩余为空。`ILProfile.ilp_dec_ok`：`ilp_dec w = true ↔ ILp fam_spec w`；`ILProfile.ils_dec_ok` 对 Strong 同样成立。`ILProfile.ilp_dec_ctl`：在 `w_ctl` 上算出 `false`。

Weak 层没有给出判定函数：`lenient` 等待更多输入时，后缀量化仍在。

## 6. IL70：汇总

`ILProfile.rfc_reduction` 汇总第 3–5 节。

## 7. 边界

- 只对当前观察（方法、目标、内容）成立。观察扩大到字段时，`req_sim` 允许的 SP 长度差会进入观察，Strict 归约需要重新证明或加条件。
- Weak 层的后缀量化只在 `lenient` 等待更多输入时保留；这一情形的进一步刻画（例如由 `Wait` 中的不变式消去）没有做。
- 只研究 `fam_spec`（RFC profile 族）；nginx、HAProxy 模型族（`ILCore.fam_ngx_hap`）没有对应的归约。
- 只用 `be_spec` 的后缀稳定性；对连接关闭语义（`close` 标志）没有建模，`weak_at` 中的 `r = []` 分支在 `fam_spec` 上不会被用到。
- `qw_ok` 与 `ILp fam_spec` 的精确关系（IL-IV-B）没有研究；本轮只给出 `ILp fam_spec` 的一次解析刻画，`ILCore.ok_pers_spec` 仍是包含关系。
