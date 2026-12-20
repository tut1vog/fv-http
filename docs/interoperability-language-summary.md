# 互操作语言（IL）研究总结（IL-F01–IL-F05）

> **IL v1.0 — Frozen.** IL 分支（IL01–IL180，`theories/IL*.v` 共 21 个文件、896 条结论）在本阶段冻结。冻结记录是 [`il-v1-freeze.txt`](il-v1-freeze.txt)，由 `scripts/il-freeze.py` 生成，由 `scripts/check-il.sh` 检查（第 11 节）。冻结对象是核心定义与主定理的**陈述**，不是证明：允许新增实例、精化证明与维护性修改。统一入口是 `theories/ILConsolidate.v`。

本文自成一体，读者不必从 [`il-v1.md`](il-v1.md) 读到 [`il-v19.md`](il-v19.md)。每条结论都给出 Rocq 定理名，细节见各阶段报告（第 12 节的索引）。

| 任务 | 内容 | 本文位置 |
| --- | --- | --- |
| IL-F01 | 统一入口 `theories/ILConsolidate.v` | 第 1–7 节的定理名 |
| IL-F02 | 可信基与假设审计 | 第 9 节 |
| IL-F03 | 完整性审计与开放问题 | 第 10 节、[`il-v19.md`](il-v19.md) |
| IL-F04 | 成果总结 | 本文 |
| IL-F05 | 冻结与回归 | 第 11 节 |

**范围。** 本项目只做形式化证明与模型中的见证。下文的「HTTP」「RFC profile」「接收者」「执行」都是 Rocq 中的定义：主线规范 `Spec`/`Exec`，ES 执行语义，SD v1.0 冻结定义。所有结论都限定在形式化模型及其明确前提之内，不涉及任何真实软件，也不说明任何真实部署是否安全（第 9.4 节）。

## 1. 最终保证：从 HTTP 语法到请求边界安全

**主定理**（`ILConsolidate.il_e2e_recv`，即 `ILSD.e2e_recv`）。前提：写出的字节与观察满足独立接收语法 `RecvBO`，由当前模型中任意一个 RFC profile `q` 的读取器 `spec_view_mr q` 读取，`SDMsg.Exec` 是一次合法执行（任意分批送达、任意读取时机、可能关闭）。结论：

- **观察前缀一致**：已提交的请求是已写出请求观察的前缀；
- **`ProvFree P_h1`**：SD 轨迹满足来源性质；
- **无 `SDAudit.BoundaryViolation`**：跳满足 `HopSI` 且读方报文 `Exclusive`。

独立发送语法 `SendBO` 的写出有同样的保证（`ILConsolidate.il_e2e_send`），因为 `SendBO = RecvBO ∩ Canonical`（`ILRecv.send_canon`）。

**抽象形式**（`ILConsolidate.il_sd_safe_main`，即 `ILSD.il_sd_safe`）。对任意写出类 `L` 与任意 ES 读取器 `mr`：

```
CompatP L (fone (pkeep mr)) ∧ accept_stable mr ∧ SDMsg.Exec L mr (s :: t)
  ⇒ ProvFree ∧ HopSI ∧ Exclusive ∧ ¬ BoundaryViolation ∧ recm (me_rem mr) = recf
```

证明链：

```
SendBO ⊆ RecvBO ⇔ ILp fam_spec                     ILRecv.send_canon, ILRecv.ilp_recv
  ⇒ CompatP L (fone (pkeep (spec_view_mr q)))       ILSD.spec_compat_ilp, ILExec.keep_spec
  ⇔ ESContract（与 accept_stable）                  ILExec.es_contract_iff
  ⇒ NoDiscard，MsgFaithful ∧ MsgStable（me_rem）    ILSD.pers_nodiscard, pers_msgfaithful, stable_msgstable
  ⇒ ProvFree P_h1 ∧ HopSI ∧ Exclusive               SDMsg.h1_exec_msg_provfree, SDTransChain.exec_hop_si/excl
  ⇒ ¬ BoundaryViolation                             SDConsolidate.bv_excl
```

消息结束位置的两个前提由 IL 合同推出，最终的边界性质没有作为假设。SD 定义没有改动（`sd-freeze`）。

**这个保证不包括什么**（`ILConsolidate.il_integrity_boundary`）：

| 性质 | 由主定理保证 | 说明 |
| --- | --- | --- |
| 请求边界安全 | ✅ | 无 `BoundaryViolation` |
| 已提交请求的观察前缀一致 | ✅ | 方法、目标、内容 |
| 请求归属与排他 | ✅ | `HopSI`、`Exclusive` |
| 观察之外的字段正确（版本、字段、尾部字段） | ❌ | `ILExec.bad_full`：边界正确，版本错误 |
| 连接持续可用 | ❌ | `ILExec.mr_cl`：每次运行至多一个请求 |
| 所有写出最终提交 | ❌ | 只证明安全性，不证明活性 |
| 任意实际部署的安全 | ❌ | 见第 9.4 节 |

`ILSD.recm_rem_recf`（`me_rem` 的消息记录等于消费记录）对**任意**读取器成立，因为 `me_rem` 是由消费量构造的。`me_rem` 是否是**真实的**消息结束，要由 `MsgFaithful` 判定；它由 Persistent 推出，对 Weak 读取器可能不成立（`ILSD.skip_needs_me`）。

## 2. 什么是 HTTP 互操作语言

给定一个接收者族 `B`：任意索引类型，每个索引一个接收者 `bytes → option (方法, 目标, 内容, 剩余)`。观察只到方法、请求目标与内容（`ReqFwd.qw_view`）。对一个写出 `w` 和它之后的**任意**后缀 `y`，族中每个成员在 `qw_bytes w ++ y` 上的行为分三层（`ILCore`）：

- **Weak** `ILw B`：拒绝；或者读出 `w` 的观察，并停在边界（`r = y`）或关闭（`r = []`）。
- **Strong** `ILs B`：Weak，且从不拒绝。
- **Persistent** `ILp B`：接受，读出 `w` 的观察，并恰好留下 `y`。

三层严格包含（`ILWitness.weak_not_strong`、`ILWitness.strong_not_pers`）。后缀必须量化：单独出现时读对的写出不一定在 Weak 中（`ILWitness.single_not_weak`）。Weak 不是可用性保证（`ILWitness.weak_no_progress`）。

## 3. 为什么存在最大的互操作语言

在 `WF B`（没有成员从空输入读出请求）下，三层的每一层都满足：一个语言与 `B` 兼容 ⇔ 它包含于该层（`ILCore.compatW_iff` 等），所以该层是唯一的最大兼容语言（`ILConsolidate.il_greatest`，即 `ILCore.ILp_is_greatest`）。这是展开定义即得的基础性质。有独立内容的是以下两点：

- 极大与最大一般不同（`ILWitness.maximal_not_greatest`）；这里两者重合，是因为兼容性对并封闭（`ILCore.maximal_greatest`）。
- Weak 语言与 `gamma` 构成语言与接收者族之间的反单调 Galois 连接（`ILConsolidate.il_galois_main`）。

## 4. 如何判定一个报文属于该语言

- **Profile 归约**：全体 2^24 个 RFC profile 的 Persistent 语言（与 Strong 语言）等于 `strict` 一个 profile 的语言，只需对写出本身做一次 `strict` 解析（`ILConsolidate.il_profile_reduction`）。判定函数正确且完备（`ILProfile.ilp_dec_ok`）。Weak 语言等于 `lenient` 一个 profile 的语言（`ILConsolidate.il_weak_lenient`）。
- **独立语法**：`ILp fam_spec ⇔ RecvBO`（`ILConsolidate.il_recv_grammar`）。`RecvBO` 由语法树 `ILRecv.rtree` 与合法性 `RValid` 给出，不经过 `Req`、`pline`、`line`，并且无歧义（`ILRecv.tree_unique`）。语法树可以从字节计算恢复（`ILDecode.decode_iff`）。
- **可表示性**：`Repr` 等价于只量化有限数据的 `FRepr`，可判定但不高效（`ILRepr.repr_iff_frepr`、`ILRepr.repr_b_spec`），由此得到 `ILp fam_spec` 的精确码表（`ILRepr.ilp_exact_table`）。
- **Weak**：成员判定等价于等待输入上不可延伸性的判定（`ILWeak.ilw_b_ok`）。写出只在正文中等待（`ILDecide.qw_head_ended`），Content-Length 正文中的等待总可延伸（`ILDecide.len_wait_ext`）。带证书的判定处处可靠，在覆盖域上精确（`ILDecide.ilw_dec_cert_exact`）。剩余边界是 chunked 正文中的等待（IL-Open-01）。

## 5. 为什么具有前缀码与唯一解码性质

- 在非空族上，Persistent 语言是观察一致的前缀码：若一个写出的字节是另一个写出字节的前缀，则二者字节相等且观察相等（`ILConsolidate.il_prefix_code`，即 `ILByte.ilp_prefix_view`）。
- 唯一可解码有两条独立证明：码论证明（`ILCode.code_ud`）与执行证明（`ILCode.decoder_ud`）。
- 反过来，一个语言能被某个确定性接收者以 Persistent 语义实现，当且仅当它的码字非空（没有空码字，不是语言非空）、是前缀码、且观察一致（`ILConsolidate.il_rel_char`）。
- Persistent 严格强于唯一可解码（`ILCode.ud_not_prefix_free`）；Strong 层不保证前缀性（`ILByte.ils_not_prefix_free`）。

## 6. 在线实现需要什么条件；实现至少需要多少状态

- **在线可实现性**：一个语言在线可实现（任意分块不变、零前瞻、不提前提交）⇔ 它的码字非空、是前缀码、观察一致，并且有精确码表（`ILConsolidate.il_online_char`）。在线解码器本身总给出精确码表（`ILFinite.online_exact_table`）；分块不变见 `ILOnline.chunk_invariance`。
- **有限状态**：在有限字母表上，有限状态在线可实现 ⇔ 满足上述码性质且存在剩余表（`ILConsolidate.il_finite_state`）。
- **实现之间的分离**：离线、在线、即时拒绝三种实现之间的关系见 `ILConsolidate.il_realizability`。即时拒绝 ⇔ 在线可实现且可延伸性可判定（`ILCompute.prompt_char`）。
- **状态下界**：在任意正确的在线解码器中，`k` 个两两不剩余等价的活前缀迫使至少 `k` 个可达状态（`ILResidual.state_lower_bound`）。HTTP 上：
  - 只提交边界时，正文长度 `N` 需要 `N` 个状态，长度无界时不存在有限状态解码器（`ILResource.frame_states`、`ILResource.frame_not_finite`）；
  - 提交完整正文时，至少需要 `256ⁿ` 个状态（`ILResource.obs_states`）。

  汇总见 `ILConsolidate.il_resources`。
- **HTTP 的 Persistent 语言**：在线可实现，但不能有限状态实现（`ILConsolidate.il_pers_online_not_finite`）。

本文只给出下界，没有对应的上界（IL-Open-02）。

## 7. 发送语言与接收语言为什么不同

- **发送方**：`Sat qw_ok`（写出器条件的观测饱和）⇔ `SendBO`，一个独立的发送方语法（`ILConsolidate.il_send_grammar`）。
- **接收方**：`ILp fam_spec ⇔ RecvBO`（第 4 节）。
- **两者的关系**：`SendBO = RecvBO ∩ Canonical`（`ILConsolidate.il_send_canon`）。两者之差恰好是可表示、被接受而不规范的部分（`ILRecv.ilp_gap`），按七个显式、穷尽、相互独立的类分解（`ILConsolidate.il_gap_classes`、`ILRecv.classes_independent`）。除版本类外，每一类都有只违反它的 Persistent 写出（`ILConsolidate.il_repr_classes`）。例子包括：
  - 字段值前的 OWS；
  - 无内容的 CONNECT；
  - 大写 `CHUNKED`（`ILSender.sat_ok_strict`）。
- **对象层**：`qw_ok ⊊ Sat qw_ok`，差别只在接收者看不到的表示（`ILSender.repr_strict`）。

## 8. 互操作语言如何推出请求边界安全

见第 1 节。中间一步是 IL 与 ES 执行语义的精确对应（`ILConsolidate.il_es_contract`，即 `ILExec.es_contract_iff`）：`ESObsDec` 的合同（`faithful_tr ∧ accept_stable ∧ AccAll`）⇔ `pkeep` 下 Persistent 兼容 ∧ 稳定。所以，在 `WF` 与稳定性下，`ILp` 是 ES 合同成立的最大写出类（`ILConsolidate.il_es_greatest`）。

三层与执行的对应：

| 层 | 推出 ES 合同 / SD 边界安全所需 | 定理 |
| --- | --- | --- |
| Persistent（`pkeep`） | 稳定性 | `ILExec.es_contract_iff`、`ILSD.il_sd_safe` |
| Strong（`pkeep`） | `WF`、稳定性（此时等于 Persistent） | `ILSD.strong_stable_pers` |
| Weak（`pclose`） | `CloseOK`（关闭标志诚实）、稳定性，以及一个外部给出的消息结束 | `ILExec.faithful_iff_weak`、`ILSD.il_sd_safe_w` |

**Persistent IL 保证解析结果与剩余字节一致。** 连接持续可用、所有请求最终提交，还需要生命周期与进展假设（`ILExec.cl_contrast`）。

## 9. 可信基与假设审计（IL-F02）

### 9.1 证明正确性

- 每条 IL 结论（896 条）都由 `scripts/check-il.sh` 用 `Print Assumptions` 检查，在全局上下文下闭合：
  - 没有 `Admitted`、`Axiom`；
  - 没有经典逻辑库与外延性库。
- 语言之间用 `lequiv` 比较，族之间用逐点相等比较。
- 可信基是 Rocq 内核与 `Stdlib`。
- 构造逻辑下，等待只分解为两个互斥、且其并不可否定的部分（`ILDecide.pending_nn`）；析取需要排中律（`ILDecide.pending_split_lem`）。

### 9.2 模型正确性

IL 的 HTTP 结论依赖以下模型定义，它们是 IL 之外的可信部分：
- 主线 RFC 规范（`Spec`、`Exec`、关系 `Req`）与 profile 参数（`Spec.Profile`）；
- 写出器 `ReqFwd.qser`、`qw_ok`；
- ES 执行模型（`CompTrace`、`ESObsDec`）；
- SD v1.0 定义（`SDMsg`、`SDTransChain`、`SDAudit`，冻结）。

IL 没有修改其中任何一个。

### 9.3 观察充分性

观察只有方法、请求目标与内容。Host 及其他字段值、版本、尾部字段都不在观察中。因此：
- 完整请求下的忠实性不能由 IL 推出（`ILExec.vmap_not_lift`）；
- 字段语义的保持要由 IP 分支与 SD 的语义策略给出。

### 9.4 现实对应性

无公理的证明说明：**在模型中**，结论从前提推出。它不说明：
- 某个真实实现满足 `CompatP`、`accept_stable`、`CloseOK`；
- 真实部署没有请求走私。

主线已有部分实现模型的忠实性与稳定性证明（例如 `CompInst.ngx_mr_faithful`、`CompInst.ngx_accept_stable`），但真实实现与模型之间的精化证据不在 IL 范围内（IL-Open-04）。

### 9.5 主定理的显式前提

| 定理 | 显式前提 | 来源 |
| --- | --- | --- |
| `ILSD.il_sd_safe` | `CompatP L (fone (pkeep mr))`、`accept_stable mr`、`SDMsg.Exec` | IL、ES、SD |
| `ILSD.e2e_recv` | 写出满足 `RecvBO`、`SDMsg.Exec` | 由 `spec_view_stable` 与 `ilp_recv` 推出其余前提 |
| `ILExec.es_contract_iff` | 无（等价） | — |
| `ILExec.il_amo_safe` | 上述加每个逻辑请求可写 | ES |
| `ILDecide.ilw_dec_cert_exact` | `Covered` | — |

每个额外合同都有见证说明其不可省略（`ILExec.assumption_audit`）：
- 稳定性（`mr_unst`）；
- `CloseOK`（`mr_drain`）；
- 后缀接受（`mr_bare`）；
- `AccAll`（`mr_rej`）；
- 不关闭（`mr_cl`）。

## 10. 开放问题登记（IL-F03）

| 编号 | 开放问题 | 优先级 | 归属 |
| --- | --- | --- | --- |
| IL-Open-01 | Weak 全域成员判定：chunked 正文中等待的写出是否总可延伸；任意 `qwrite` 上的完整判定算法（`ilw_dec_cert` 的返回值不使用正证书） | 中 | IL（暂不推进） |
| IL-Open-02 | HTTP 在线解码器的效率与资源上界：分帧的对数空间上界、`Repr` 的高效判定、逐步输出正文的资源模型 | 中 | IL |
| IL-Open-03 | 扩大观察范围（Host、其他字段、版本）后的语言刻画 | 低 | 优先复用 IP |
| IL-Open-04 | 真实实现对 IL 合同（`CompatP`、`accept_stable`、`CloseOK`）的精化证据 | 高 | 主线或 EV |

其他遗留，不单独编号：
- 离线/在线、在线/即时拒绝的严格分离，以存在不可判定谓词为条件；这一存在性在不加公理的 Rocq 中不可证；
- 剩余等价没有判定算法；
- 其他 profile 族的接收语法；
- H2/H3 链中 H1 跳的逐一实例化。

## 11. 冻结与回归（IL-F05）

`scripts/il-freeze.py` 冻结两类对象：
- **28 个核心定义**：三层语言、兼容性、`fam_spec`、`Sat`、`ObsReq`、`Repr`、`SendBO`、`RecvBO`、`Canonical`、两个投影、ES 合同、`CloseOK`、`me_rem`、`NoDiscard`、`RecvL`、`SendL`；
- **`theories/ILConsolidate.v` 的 28 条主定理陈述**。

两类都沿 IL 定义传递展开，用 `Set Printing All` 打印并记录 SHA-256，共 283 段文本。`scripts/check-il.sh` 每次运行 `il-freeze.py --check`。

- **冻结**：上述定义的含义，以及主定理的陈述。
- **不冻结**：证明、注释、辅助引理、新增实例、新增文件。这与 IP v1.0 的按字节冻结不同，是为了降低主线维护成本。
- **解冻**：运行 `scripts/il-freeze.py --write`，并在提交说明与本文中写明原因。

## 12. 阶段索引

| 阶段 | 内容 | 文件 | 报告 |
| --- | --- | --- | --- |
| IL-I | 三层语言、最大性、Galois 连接、组合 | `ILCore`、`ILWitness` | [`il-v1.md`](il-v1.md) |
| IL-II | 字节语言、前缀码、唯一可解码、实现刻画 | `ILByte`、`ILCode` | [`il-v2.md`](il-v2.md) |
| IL-III | 在线解码、有限资源、剩余等价、计算性 | `ILOnline`、`ILFinite`、`ILResidual`、`ILCompute` | [`il-v3.md`](il-v3.md)–[`il-v6.md`](il-v6.md) |
| IL-IV-A | RFC profile 归约 | `ILProfile` | [`il-v7.md`](il-v7.md) |
| IL-IV-B | `qw_ok` 与 Persistent 的关系 | `ILSender` | [`il-v8.md`](il-v8.md) |
| IL-IV-C | 声明式与独立语法、差集七类 | `ILSyntax`、`ILRecv` | [`il-v9.md`](il-v9.md)、[`il-v10.md`](il-v10.md) |
| IL-IV-D | 语法计算、状态下界、`Repr` 判定 | `ILDecode`、`ILResource`、`ILRepr` | [`il-v11.md`](il-v11.md)–[`il-v13.md`](il-v13.md) |
| IL-IV-E | Weak 刻画、等待语义、判定边界 | `ILWeak`、`ILPending`、`ILDecide` | [`il-v14.md`](il-v14.md)–[`il-v16.md`](il-v16.md) |
| IL-V-A | ES 执行语义连接 | `ILExec` | [`il-v17.md`](il-v17.md) |
| IL-V-B | SD 请求走私定义连接 | `ILSD` | [`il-v18.md`](il-v18.md) |
| IL-F | 统一入口、审计、冻结 | `ILConsolidate` | [`il-v19.md`](il-v19.md)、本文 |

**关于原创性。** 上述结论是否具有学术原创性，需要与码论、在线算法、自动机最小化、协议互操作与 HTTP 请求走私形式化等方向的相关工作单独对照，并经外部评审。本分支没有做这一对照，不主张新颖性。能确认的只是：这条从协议语法到请求边界安全的证明链，已在项目内部机器验证。
