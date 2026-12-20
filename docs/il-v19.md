# 互操作语言 IL-F（IL-F01–IL-F05）：统一入口、审计与冻结

源文件：`theories/ILConsolidate.v`。冻结：`scripts/il-freeze.py`、[`il-v1-freeze.txt`](il-v1-freeze.txt)。检查：`scripts/check-il.sh`。总结：[`interoperability-language-summary.md`](interoperability-language-summary.md)。

本阶段不增加研究性证明。`theories/ILConsolidate.v` 的 28 条定理各自以一条已有结论为证明，只是把陈述集中到一处，供冻结保护。

## 1. IL-F01：统一入口

`theories/ILConsolidate.v` 按总结文档的顺序排列：

1. **最终保证**：
   - `ILConsolidate.il_e2e_recv`、`ILConsolidate.il_e2e_send`；
   - `ILConsolidate.il_sd_safe_main`、`ILConsolidate.il_integrity_boundary`、`ILConsolidate.il_sd_closure`。
2. **ES 连接**：
   - `ILConsolidate.il_es_contract`、`ILConsolidate.il_es_greatest`、`ILConsolidate.il_exec_closure`。
3. **语言理论**：
   - `ILConsolidate.il_greatest`、`ILConsolidate.il_galois_main`、`ILConsolidate.il_prefix_code`、`ILConsolidate.il_rel_char`；
   - `ILConsolidate.il_online_char`、`ILConsolidate.il_finite_state`、`ILConsolidate.il_realizability`、`ILConsolidate.il_resources`。
4. **HTTP**：
   - `ILConsolidate.il_profile_reduction`、`ILConsolidate.il_weak_lenient`；
   - `ILConsolidate.il_recv_grammar`、`ILConsolidate.il_send_grammar`、`ILConsolidate.il_send_canon`；
   - `ILConsolidate.il_gap_classes`、`ILConsolidate.il_repr_classes`、`ILConsolidate.il_repr_closure`；
   - `ILConsolidate.il_pers_online_not_finite`、`ILConsolidate.il_weak_closure`、`ILConsolidate.il_pending_closure`、`ILConsolidate.il_decide_closure`。

写出陈述的方式有两种：
- 短陈述直接写出；
- 各阶段的汇总定理用 `ltac:(let T := type of X in exact T)` 引用原陈述，不另造一个大合取。

唯一的新定义是发送语法语言 `ILConsolidate.SendL`。`il_e2e_send` 只用一行证明，组合了 `ILSD.spec_sd_safe_sub`、`ILRecv.ilp_recv` 与 `ILRecv.send_canon`。

## 2. IL-F02：可信基与假设审计

见总结第 9 节。本阶段核对的事项：

- `check-il.sh` 对全部 896 条结论运行 `Print Assumptions`，都在全局上下文下闭合；同时检查源文件没有 `Admitted`、`Axiom`、经典库与外延库。
- `ILSD.il_sd_safe` 的依赖：
  - `MsgFaithful` 由 `ILSD.pers_msgfaithful` 推出；
  - `MsgStable` 由 `ILSD.stable_msgstable` 推出；
  - 写出非空由 `ILSD.compat_ne` 推出；
  - 边界性质由 `SDMsg`、`SDTransChain`、`SDConsolidate` 的已有定理推出。

  它的前提中不含 `HopSI`、`Exclusive`、`BoundaryViolation` 或 `MsgFaithful`。
- 四个层次（证明正确性、模型正确性、观察充分性、现实对应性）分开陈述，无公理证明不等于部署安全。

## 3. IL-F03：完整性审计

### 3.1 各阶段的开放命题及其去向

| 提出处 | 命题 | 去向 |
| --- | --- | --- |
| [`il-v2.md`](il-v2.md) | 无限语言上精确码表是否必要 | 已解决：在线解码器总给出精确码表（`ILFinite.online_exact_table`） |
| [`il-v9.md`](il-v9.md)、[`il-v10.md`](il-v10.md) | `ILSyntax.x_inc` 是否可表示 | 已解决（IL129）：`ILRepr.x_inc_repr` |
| [`il-v14.md`](il-v14.md) | `LiveP lenient` 是否成立 | 已否定：`ILPending.not_live_lenient` |
| [`il-v15.md`](il-v15.md) 局限 | 写出能否落入死亡等待族 `conn_pre` | 已否定：`ILDecide.conn_not_write` |
| [`il-v16.md`](il-v16.md) 第 8 节 | chunked 正文中的等待是否总可延伸 | 登记为 IL-Open-01 |
| [`il-v12.md`](il-v12.md) | 状态上界、分帧对数空间上界 | 登记为 IL-Open-02 |
| [`il-v13.md`](il-v13.md) | `Repr` 的高效判定 | 登记为 IL-Open-02 |
| [`il-v17.md`](il-v17.md) 第 10 节 | 实现模型上的 `CloseOK`、真实实现的合同 | 登记为 IL-Open-04 |
| 多处 | 扩大观察范围 | 登记为 IL-Open-03 |

### 3.2 文档表述的修正

| 位置 | 原表述 | 修正 |
| --- | --- | --- |
| [`il-v15.md`](il-v15.md) | 等待 = 语义等待 ⊎ 注定失败 | 只作为经典逻辑下的集合解释；构造逻辑下保留 `ILDecide.pending_nn` 与 `ILDecide.semwait_doomed_disjoint`（IL151） |
| [`il-v16.md`](il-v16.md) 第 9 节 | 带证书的 Weak 判定 | 写明返回值不使用正证书，任意 `qwrite` 上没有完整判定算法（IL160 评审） |
| [`il-v18.md`](il-v18.md) | `recm_rem_recf` | 写明它对任意读取器成立，因为 `me_rem` 由消费量构造；`me_rem` 是否是真实消息结束要由 `MsgFaithful` 判定（总结第 1 节） |

### 3.3 反例与见证

每条否定或必要性结论都有机器检查的见证，以下按阶段列出。
- IL-I：`ILWitness.weak_not_strong`、`ILWitness.strong_not_pers`、`ILWitness.single_not_weak`、`ILWitness.weak_no_progress`、`ILWitness.maximal_not_greatest`。
- IL-II：`ILCode.ud_not_prefix_free`、`ILByte.ils_not_prefix_free`。
- IL-IV：`ILSender.sat_ok_strict`、`ILRecv.classes_independent`、`ILPending.conn_doomed`、`ILPending.not_live_lenient`。
- IL-V：`ILExec.accall_not_strong`、`ILExec.drain_strong_not_faithful`、`ILExec.unstable_pers`、`ILExec.cl_contrast`、`ILExec.vmap_not_lift`、`ILSD.skip_needs_me`。

### 3.4 统计

| 文件 | 结论数 |
| --- | --- |
| `ILByte.v` | 19 |
| `ILCode.v` | 34 |
| `ILCompute.v` | 36 |
| `ILConsolidate.v` | 28 |
| `ILCore.v` | 63 |
| `ILDecide.v` | 36 |
| `ILDecode.v` | 47 |
| `ILExec.v` | 58 |
| `ILFinite.v` | 56 |
| `ILOnline.v` | 27 |
| `ILPending.v` | 46 |
| `ILProfile.v` | 24 |
| `ILRecv.v` | 99 |
| `ILRepr.v` | 31 |
| `ILResidual.v` | 48 |
| `ILResource.v` | 47 |
| `ILSD.v` | 27 |
| `ILSender.v` | 63 |
| `ILSyntax.v` | 33 |
| `ILWeak.v` | 53 |
| `ILWitness.v` | 21 |
| 合计（21 个文件） | 896 |

## 4. IL-F04：成果总结

[`interoperability-language-summary.md`](interoperability-language-summary.md) 自成一体，主定理放在最前，依次回答下列问题：
- 什么是 HTTP 互操作语言；
- 为什么存在最大的互操作语言；
- 如何判定一个报文属于该语言；
- 为什么具有前缀码与唯一解码性质；
- 在线实现需要什么条件，实现至少需要多少状态；
- 发送语言与接收语言为什么不同；
- 互操作语言如何推出请求边界安全；
- 哪些性质不能由现有理论保证。

## 5. IL-F05：冻结与回归

`scripts/il-freeze.py`：
- 打印 28 个核心定义（`Print`）与 `theories/ILConsolidate.v` 的 28 条主定理陈述（`Check`，不含证明）；
- 沿 IL 定义传递展开，用 `Set Printing All` 打印；
- 共 283 段文本，各记录 SHA-256，写入 [`il-v1-freeze.txt`](il-v1-freeze.txt)。

`scripts/check-il.sh` 运行 `--check`。核心定义的含义、它们展开到的任何 IL 定义、主定理陈述，只要有改动都会使检查失败。

不冻结的对象：
- 证明、注释、辅助引理；
- 新增的实例与文件。

这与 IP v1.0 的按字节冻结不同，是为了减少主线的维护成本。如需解冻，运行 `--write`，并在提交说明与总结中写明原因。

IL 分支至此闭合。后续工作按开放问题的归属进行（总结第 10 节），不再开启 IL181 之后的编号。
