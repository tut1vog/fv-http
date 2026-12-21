# PES-II-A：写出方契约与双组件组合安全（PES11–PES20，PES-F01）

PES-I 的统一定理 `PESH1.pes09_h1` 把前端写出语言 `L` 与相容条件 `CompatB b L` 作为直接给出的前提。PES-II-A 把前端也当作一个有自己契约的组件：前端实现 `F` 把它读到的东西映到它写出的请求，执行中的每个写出都是 `F` 在某个已记录输入上的输出，`CompatB` 由两个组件各自的条件与一个**规范层面**的组合条件推出。

新增文件 `theories/PESWriter.v`（24 条定理、引理与推论，全部闭合，`scripts/check-pes.sh`）。没有修改任何冻结定义，也没有修改 `PESH1`。PES-F01（PES06 的两个维度）写在 [`pes-v1.md`](pes-v1.md) 的 PES06 一节。

**结论。**

```
WContract(F, Lw) ∧ PContract(B, b) ∧ CompatB(b, Lw) ∧ ExecFB(F, B, ins, E)
  ⇒ SDSafeH1(E) ∧ 每个提交的请求都是 F 在同一序号输入上的输出的视图          PESWriter.pes18
```

组合条件 `CompatB(b, Lw)` 连接的是两个**规范**（读取方的 profile 上界与写出方的写出规范），不是两个实现。写出规范是发送方的 `qw_ok` 或 IL 的接收语法 `RecvL` 时，它对每个 `b` 都成立，前提消失（`PESWriter.pes18_rfc`、`PESWriter.compat_recv_writer`）。两个组件各自满足契约并不保证相容（`PESWriter.compat_independent`）。

## PES11：已有写出方模型、写出语言与合同

| 对象 | 位置 | 角色 |
| --- | --- | --- |
| `qwrite`、`qser`、`qw_bytes`、`qw_view` | `ReqFwd` | 一个转发的请求：字节由规范写方 `qser` 生成，视图是方法、目标、正文 |
| `qw_ok` | `ReqFwd` | 发送方规范：合法块长写方、规范首部（`qser_ok`）、一致的分帧（`qfr_ok`）；`ReqFwd.qser_roundtrip` |
| `ILCore.ok_pers_spec`、`ILSender.sat_ok_ilp` | IL | `qw_ok`（及其 `oeq` 闭包 `Sat qw_ok`）⊆ RFC 族的持久语言 |
| `ILSender.oeq`、`ILSender.Sat`、`ILSender.qw_ok_loc`、`ILSender.repr_strict` | IL | 字节与视图相同的写出对所有接收方不可区分；`qw_ok` 在对象层严格小于 `Sat qw_ok` |
| `ILRecv.RecvBO`、`ILSD.RecvL`、`ILConsolidate.SendL`、`ILRecv.send_canon` | IL | 独立的接收、发送语法；发送语法 = 接收语法 ∩ 规范形式 |
| `ReqFwdDev.qser_ok_ctl`、`ReqFwdSp.qw_ok_sp` | 偏差写方 | 控制字符、空白变体的写出规范，只对部分读方忠实 |
| `Pair.ngx_fwd`、`Pair.ngx_fwd_is_qser` | nginx 前端 | 转发写出是 `qser`，在旁件条件下满足 `qw_ok` |
| `Pair.hap_fwd_req`、`Pair.hap_fwd_is_qser`、`HapFwdPos.hap_fwd_req_pos`、`HapPolicy.hap_fwd_of` | HAProxy 前端 | 同上 |
| `PingoraFwd.pg_fwd`、`PingoraFwd.pg_fwd_is_qser`、`PingoraFwd.pg_front_ok` | Pingora 前端 | 从读到的请求到写出，满足 `qw_ok` |
| `NgxE2E.ngx_hop2` | nginx 两跳 | 写出序列全部 `qw_ok` |
| `Refine.gamma`、`PSCompose.Integ`、`PSCompose.Outputs` | 组合理论 | 读方对写出类忠实；写出类在跳上闭合 |
| `RSer.rser_roundtrip`、`FwdSer` | 响应写方 | 响应方向，本阶段不用 |

**审计发现。** 仓库里的写出方都以**函数模型**出现，契约都是同一种形状：“输出满足写出规范 `qw_ok`”（`*_fwd_is_qser`）。没有写出方的 Profile（没有参数化的发送选择），写出规范只是语言。本阶段因此把写出方契约定义为“输出落在写出规范语言内（在 `oeq` 下）”，与 `Pair`、`PingoraFwd` 已有的定理形状一致，可以直接实例化。

## PES12：写出方行为的语言投影

| 定义 / 定理 | 内容 |
| --- | --- |
| `PESWriter.WLang F` | 写出方 `F : In -> qwrite -> Prop` 的语言投影：某个输入的输出 |
| `PESWriter.ExecFB F B ins s t` | 双组件执行：`ExecH1 B (WLang F) (s :: t)`，并且前端写出的序列与输入序列 `ins` 逐项满足 `F` |
| `PESWriter.exec_inputs` | 任意写出属于 `WLang F` 的执行都可以补上输入记录，成为 `ExecFB` |

`ExecFB` 不新建执行语义：执行仍是 `CompTrace`，只是写出规则 `SWrite` 的前提是 `WLang F`，并显式记录每个写出来自哪个输入。前端契约因此不是一个未被使用的形式参数：PES18 的结论引用 `F` 与 `ins`。

## PES13：写出方契约与写出语言上界

| 定义 / 定理 | 内容 |
| --- | --- |
| `PESWriter.WContract F Lw` | `F` 的每个输出与 `Lw` 中某个写出 `oeq`（字节、视图都相同） |
| `PESWriter.wcontract_iff` | `WContract F Lw ⇔ WLang F ⊆ Sat Lw`：写出方契约恰是语言上界（在不可区分意义下） |
| `PESWriter.wcontract_mono` | 写出规范放宽时契约保持 |

取 `oeq` 而不是相等，是因为 `qwrite` 携带接收方看不到的内部表示（`ILSender.repr_strict`）；要求相等会把同一字节流的不同内部表示误判为违反契约。

## PES14：组合兼容关系

组合关系是 `PESH1.CompatB b Lw`：`b` 之下的每个 profile 一旦接受 `Lw` 中的写出后接任意字节，就读出该写出并停在其末尾；写出非空。它的两个参数是**规范**：读取方契约中的 profile 上界 `b` 与写出方契约中的写出规范 `Lw`。实现 `F`、`B` 不出现在其中。

## PES15：由组件条件推出 CompatB

| 定理 | 内容 |
| --- | --- |
| `PESWriter.compatB_sat` | `CompatB b L ⇒ CompatB b (Sat L)`：相容条件在 `oeq` 下闭合 |
| `PESWriter.compat_of_components` | `WContract F Lw ∧ CompatB b Lw ⇒ CompatB b (WLang F)` |
| `PESWriter.compat_rfc_writer` | `WContract F qw_ok ⇒ CompatB b (WLang F)`，对每个 `b` |
| `PESWriter.compat_recv_writer` | `WContract F RecvL ⇒ CompatB b (WLang F)`，对每个 `b` |

## PES16：缩小写出语言

| 定理 | 内容 |
| --- | --- |
| `PESWriter.compatB_antitone` | `L' ⊆ L ∧ CompatB b L ⇒ CompatB b L'` |

方向：写出方越保守（语言越小），相容越容易。反方向不成立：扩大写出语言可以破坏相容（`PESH1.contract_not_compat` 的 `w_short` 加进任何语言都会如此）。

## PES17：接收方精化时的保持

| 定理 | 内容 |
| --- | --- |
| `PESWriter.compatB_below` | `b' ≤ b ∧ CompatB b L ⇒ CompatB b' L`：读取方上界收紧，相容保持 |
| `PESWriter.compatB_lenient` | `CompatB lenient L ⇒ ∀ b, CompatB b L`：在最宽的 `lenient` 上相容就对所有上界相容 |
| `PESWriter.pcontract_up` | `b ≤ b' ∧ PContract I b ⇒ PContract I b'`：上界放宽，读取方契约保持 |
| `PESWriter.contract_refine` | `ReadsLess B' B ∧ Contract all_inputs B b ⇒ Contract all_inputs B' b`：接受更少、读法相同的实现保持契约 |

上界 `b` 在两边的作用相反：`b` 越紧，读取方契约越难满足（`pcontract_up` 的逆向），相容越容易满足（`compatB_below`）。实现精化只保持契约的读法部分；`WellFormed` 不随 `ReadsLess` 继承（接受更少的实现可以破坏 `Stable`），在 `pes18` 中仍是读取方的独立前提。

## PES18：双组件统一定理

```coq
Theorem pes18 {In : Type} (F : In -> qwrite -> Prop) Lw B b ins s t :
  WContract F Lw -> PContract B b -> CompatB b Lw -> ExecFB F B ins s t ->
  SDSafeH1 B s t /\
  forall j v, nth_error (s_got _ _ _ s) j = Some v ->
    exists i w, nth_error ins j = Some i /\ F i w /\ qw_view w = v.
```

| 草案 | Rocq 对象 |
| --- | --- |
| `WriterContract(F, P_F)` | `WContract F Lw` |
| `ReaderContract(B, P_B)` | `PContract B b`（Profile v1 实现契约与良构） |
| `Compatible(P_F, P_B)` | `CompatB b Lw` |
| `Exec(F, B, E)` | `ExecFB F B ins s t` |
| `SDSafeH1(E)` | `SDSafeH1 B s t`，加上提交与 `F` 输出的逐项对应 |

证明链：`compat_of_components` 得到 `CompatB b (WLang F)`，`PESH1.pes09_h1` 得到 SD 结论；第二个合取项由 `SDSafeH1` 的前缀性质与 `ExecFB` 的输入记录得到。`PESWriter.pes18_rfc` 是写出规范取 `qw_ok` 时的形式，没有相容前提。

## PES19：非空性与前提审计

| 定理 | 内容 |
| --- | --- |
| `PESWriter.wcontract_pg` | Pingora 转发模型（`PESWriter.F_pg`：从客户端字节到转发写出）满足以 `qw_ok` 为规范的写出方契约，由 `PingoraFwd.pg_front_ok` |
| `PESWriter.pes19_pingora` | Pingora 前端与任意 RFC profile 后端：每次执行 `SDSafeH1` |
| `PESWriter.compat_independent` | 只写 `w_short` 的写出方满足自己的规范，`spec strict` 满足自己的契约，二者不相容：组合条件独立于两个组件条件 |

| 前提 | 能否去掉 | 依据 |
| --- | --- | --- |
| `WContract F Lw` | 不能整体去掉：没有它写出语言不受约束，`compat_independent` 的写出方就是例子 | `PESWriter.compat_independent` |
| `PContract B b` 的契约部分 | 不能：去掉后读取方是任意解析器，可以在相容的写出上读出别的请求 | 审计结论，未单独形式化 |
| `PContract B b` 的良构部分 | 不能由契约代替 | `ILExec.unstable_pers` |
| `CompatB b Lw` | 写出规范是 `qw_ok` 或 `RecvL` 时可去掉；一般不能 | `PESWriter.compat_rfc_writer`、`PESWriter.compat_independent` |
| `ExecFB` 的输入记录 | 可由执行重建 | `PESWriter.exec_inputs` |

## PES20：阶段总结与剩余组合义务

**证明路径（单连接、HTTP/1.1 请求方向）。**

```
前端实现 F ──WContract──> 写出规范 Lw ─┐
                                        ├─CompatB(b, Lw)（qw_ok、RecvL 时自动成立）
后端实现 B ──PContract──> profile 上界 b ┘
        └────────────── ExecFB ──> pes09_h1 ──> SDSafeH1 + 提交来自 F 的输出
```

**剩余义务。**

| 编号 | 义务 |
| --- | --- |
| PES-O3（部分解决） | 写出方表述的相容条件：对 `qw_ok`、`RecvL` 规范已消去；对偏差写方（`ReqFwdDev.qser_ok_ctl`、`ReqFwdSp.qw_ok_sp`）需要逐个证明与哪些 `b` 相容 |
| PES-O8 | 写出方的 Profile：参数化的发送选择及其语言 `Lw(P_F)`，使 `CompatB(b, Lw(P_F))` 成为两个 profile 之间可判定的关系 |
| PES-O9 | 前端自身作为读取方：前端读客户端请求的 Profile 契约与 `F` 的输入之间的关系（目前 `F` 的输入是任意类型） |
| PES-O10 | 相容条件的最弱性：对固定的写出规范，`CompatB` 是否是使所有满足契约的读取方都安全的最弱条件 |
| PES-O5、PES-O1、PES-O2 | 不变，按计划在后续阶段处理 |

**不说明的事。** 模型中的 `F`、`B` 与真实程序的一致性是外部义务（O9）；只在单连接、请求方向；`F_pg` 是 Pingora 的函数模型，不是 Pingora 本身。
