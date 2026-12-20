# PS-II-C：抽象充分性与可实现性（PS31–PS40）

PS-II-B 证明了某些规范性质在给定载体上不可表达（`PSH1Adequacy.r82_unrep`），并用必然像 `Box`、可能像 `Dia` 给出上下界。但它把载体行为 `xbeh` 与审计注记 `xctx` **自由组合**：能写下的完整行为，不一定是协议执行中真的会发生的行为。PS-II-C 把可实现的完整行为集合 `W` 作为显式参数，重新陈述 PS-II-B 的概念，并回答：**模型是否拥有足够的信息来支持一条规范结论，以及这个回答依赖哪些可实现性假设。**

本轮不引入新的协议行为实例，也不断言任何 `W` 就是真实的可实现集合。

同时完成 PS-II-B 审查的两处修正：

- **PS-F07**：`should_robust_iff_must` 的 `J` 是不受约束的理由谓词，包括恒真的 `J`；RFC 2119 的 SHOULD 要求偏离时存在合理理由，并理解、权衡其影响。报告改为「对所有不受约束的理由谓词 J 均成立的安全保证，等价于 MUST 级保证。现实中哪些理由可被视为合理，需要额外的 Admissible J 假设」；`expect_not_should_robust` 也不再说明存在一个现实中合理的 SHOULD 例外使保证失效。新增显式可接受性假设下的形式版本 `PSRealize.AdmRobust`（见下文 PS-F07 节）。已改：`docs/ps-v3.md` PS23、README、`docs/theorems.md`、`docs/limitations.md`、`theories/PSAdequacy.v` 与 `theories/PSH1Adequacy.v` 的注释。
- **PS-F08**：`docs/ps-v3.md` PS29 的「MUST 级符合集合 ⊆ `Allowed`：不成立」改为 `UNKNOWN`，已有规范文本层面的反向证据，但尚无完整的符合性证明。`allowed_rejects_ungrammatical` 只证明接受某个非文法输入的读方不符合 `Allowed`；要得到「不成立」，还缺一个满足全部相关 MUST 义务、并且接受这类输入的读方。PS30 中依赖这一判断的两行、`docs/ps-v2.md` 的 PS-F05 注、`docs/limitations.md` 与 `theories/PSH1Adequacy.v` 的注释同步修正。

新增文件：

| 文件 | 内容 |
| --- | --- |
| `theories/PSRealize.v` | 与协议无关：可实现集合与受限观察、受限 `BoxW`/`DiaW`、可表达性的充要条件、空观察类、观察精化与两个方向的迁移、受限安全保证与见证；PS-F07 的 `AdmRobust` |
| `theories/PSH1Realize.v` | PS39：把 PS-II-B 关于 #82 的结论逐条改写为「在哪些可实现性假设下成立」 |

本阶段新增 55 条结果（PSRealize 44、PSH1Realize 11；其中 4 条是 PS-II-FINAL 为 PS-F10 补的互斥与可判定完备性），`theories/PS*.v` 累计 215 条，全部 `Closed under the global context`（`scripts/check-ps.sh`）。没有修改任何已有定义或定理陈述；`theories/PSAdequacy.v`、`theories/PSH1Adequacy.v` 只改了注释。

<!-- ps-count: PSRealize PSH1Realize = 55 -->
<!-- ps-count: PSDefs PSH1 PSConform PSH1Conform PSAdequacy PSH1Adequacy PSRealize PSH1Realize = 215 -->

## 复用 PF 的已有定义

PF 分支已经有不受限的版本，本轮直接复用，不重新定义：

| PF 已有 | 含义 | PS-II-C 的用法 |
| --- | --- | --- |
| `PFTrace.Sys`、`PFTransfer.sys_of` | 带「允许的迹」的系统 | 可实现集合就是系统 `rsys W := sys_of U W`（PS31） |
| `PFTransfer.ObsEq`、`Observable`、`observable_factors`、`not_observable_no_factor` | 在**全部**迹上：性质是观察的拉回，当且仅当它在观察等价类上不变 | `free_const_observable`：`W` 取全集时，PS34 的条件就是 PF 的 `Observable` |
| `PFExpress.Expresses`、`Expressible` | 在**允许的**迹上精确表达 | PS34 的核心定理直接对 `Expressible (R := rsys W)` 陈述 |

PF 证明了「可观察 ⇔ 可分解」只在全部迹上成立，以及 `Expressible` 的若干性质，但没有「在允许的迹上可表达 ⇔ 在允许的观察等价类上不变」。这一条由 `PSRealize.expressible_iff` 补上。PA、IP、IL 分支中相近的是 IP 的意图等价与矩形性（`IPRelate.ker_ieq`、`IPRect`），它们讨论的是消息的解释，不是完整行为到观察的投影，本轮没有可直接复用的定义。

## PS31 可实现性谓词

`W : U → Prop` 是可实现的完整行为集合。它是一个参数，不是被证明的对象：给出某个 `W` 是真实可实现集合的证据，属于对协议执行的外部义务（PS40）。`rsys W` 把它表示为 PF 的系统，于是 PF 关于允许迹的全部定理都适用。

## PS32 受限观察映射

观察仍是 `pi : U → B`，但只在 `W` 上使用：

- `Img b`：存在可实现的 `u` 使 `pi u = b`（可实现的观察）。
- `ObsEqW u v`：`u`、`v` 都可实现且观察相同。它对称、传递（`obseqw_sym`、`obseqw_trans`），并且是 PF 的 `ObsEq` 在 `rsys W` 上的特例（`obseqw_obseq`）。

## PS33 受限 Box 与 Dia

| 定义 | 含义 | 与自由版本的关系 |
| --- | --- | --- |
| `BoxW S b := ∀u, W u → pi u = b → S u` | 观察为 `b` 的**可实现**完整行为都满足 `S` | 自由 `Box` 蕴含它（`box_free_w`）；`W` 取全集时相等（`free_box_iff`） |
| `DiaW S b := ∃u, W u ∧ pi u = b ∧ S u` | 观察为 `b` 的某个**可实现**完整行为满足 `S` | 它蕴含自由 `Dia`（`dia_w_free`） |

所以 `Box ⊆ BoxW`、`DiaW ⊆ Dia`：加入可实现性约束后，强化翻译可以变弱，弱化翻译可以变强，二者之间的「不确定区」只会缩小。

## PS34 可表达性的充要条件

核心验收定理（`PSRealize.expressible_iff`）：

```
Expressible (R := rsys W) (M := osys) pi S  ↔  ConstW S
ConstW S := ∀ u v, W u → W v → pi u = pi v → (S u ↔ S v)
```

即：一个规范性质能被当前模型精确表达（在可实现的完整行为上，存在载体谓词 `F` 使 `S u ↔ F (pi u)`），当且仅当它在每个可实现的观察等价类中保持一致。证明是构造性的：右推左取 `F := DiaW S`。

配套结果：

- `const_box_dia`、`const_box_expresses`：在 `ConstW` 下，`BoxW` 与 `DiaW` 在可实现观察上一致，`BoxW S` 本身就是精确翻译。
- 否定侧，构造性地陈述：`UnrepW S`（两个可实现、观察相同的完整行为对 `S` 取值不同）⇔ 存在一个**分裂**的观察 `b`，即 `DiaW S b ∧ DiaW (¬S) b`（`unrepw_iff_split`）；`UnrepW` 推出不可表达（`unrepw_not_const`、`unrepw_not_expressible`）。
- `free_unrep_iff`：`W` 取全集时，`UnrepW` 就是 PS-II-B 的 `Unrep`。

## PS35 空观察类

没有可实现完整行为的观察 `b`（`¬ Img b`）上，`BoxW S b` 空真成立，`DiaW S b` 不成立（`box_vacuous`、`dia_empty`）。所以只看 `BoxW` 会把「没有这样的行为」误读为「这样的行为都满足 S」。处理方式：

- 只在 `Img b` 上解读 `BoxW`：`BoxNE S b := Img b ∧ BoxW S b`，它蕴含 `DiaW S b`（`boxne_dia`、`box_dia_img`）。
- 反过来，`BoxW S b ∧ ¬ DiaW S b` 只在空观察类上出现（`box_not_dia_empty`）。

在可实现观察上区分三种情形：`BoxW`（由观察决定为真）、`¬DiaW`（决定为假）、分裂（观察信息不足以判定，`Split`）。

- 三者在可实现观察上两两互斥，已构造性地证明（`box_split_excl`、`notdia_split_excl`、`box_notdia_excl`）。
- 三者**覆盖所有情形**在经典逻辑下成立，但构造性地不能一般证明：`¬BoxW S b` 不能无条件推出存在一个可实现的反例。`trichotomy_dec` 在三个显式可判定前提下证明完备性：`S` 在该观察类上逐点可判定，`DiaW S b` 可判定，`DiaW (¬S) b` 可判定。没有为此引入全局公理（PS-F10）。
- 在空观察类上，`BoxW` 与 `¬DiaW` 同时成立，所以互斥只在 `Img b` 上陈述。

## PS36 观察精化

`Finer W p2 p1`：在 `W` 上，`p2` 区分开的行为至少包含 `p1` 区分开的行为（`p2 u = p2 v ⇒ p1 u = p1 v`）。它是预序（`finer_refl`、`finer_trans`）；若 `p1` 在 `W` 上经某个函数由 `p2` 得到，则 `p2` 更细（`factor_finer`）。反方向（由 `Finer` 构造这个函数）需要选择，本轮不用。

## PS37 可表达性的迁移

| 变化 | 可表达性（`ConstW`） | 不可表达性（`UnrepW`） | 定理 |
| --- | --- | --- | --- |
| 观察变细 | 保持 | 可能消失 | `const_finer` |
| 观察变粗 | 可能丢失（`coarser_loses`） | 保持 | `unrepw_coarser` |
| 可实现集合缩小 | 保持 | 可能消失（`restrict_gains`：全集上不可表达，缩小后可表达） | `const_restrict` |
| 可实现集合扩大 | 可能丢失 | 保持 | `unrepw_enlarge` |

`restrict_gains` 说明，PS-II-B 在自由上下文中的不可表达结论，在可实现性约束下可能不再成立；反过来，在某个可实现集合上证明的不可表达，对任何更大的可实现集合都成立。

## PS38 安全保证的迁移

- **受限保证的精确刻画**（`dia_guarantee`）：载体性质 `φ` 对每个可实现、满足 `S` 的完整行为成立，当且仅当 `φ` 在 `DiaW S` 上成立。所以对可实现的规范行为集合，正确的载体侧前提是 `DiaW S`，不是 `BoxW S`。
- **见证**（`box_witness`）：在可实现观察 `b` 上，`BoxW S b ∧ ¬φ b` 给出一个可实现的、满足 `S` 而违反 `φ` 的完整行为。必须有 `Img b`：空观察类上的 `BoxW` 不给出见证。
- **可实现集合缩小时**：`BoxW` 变大、`DiaW` 变小（`box_restrict`、`dia_restrict`）；保证保持（`guarantee_restrict`），见证可能丢失（`witness_restrict_lost`）。
- 与 PS25 一致：正面保证沿「可实现集合缩小」的方向迁移，见证沿「扩大」的方向迁移。

## PS39 既有模型审计

`theories/PSH1Realize.v` 把 PS-II-B 关于 #82 的结论逐条改写为带可实现性前提的形式。下表的「前提」一列是**足以推出**改写后结论的条件，不是必要条件。`W : xu → Prop` 是参数。

| PS-II-B 结论（自由上下文） | 足以推出结论的可实现性前提 | 改写后的结论 | 定理 |
| --- | --- | --- | --- |
| `r82_unrep`：#82 在 `xbeh` 上不可表达 | `(xb_abort, ctx_quiet)` 与 `(xb_abort, ctx_loud)` 都可实现 | `UnrepW W xpi R82`，因而不可表达 | `r82_unrep_w`、`r82_unrep_w_not_expressible` |
| 同上的反面 | `W` 中发送期间从不收到响应 | #82 可表达（处处为真） | `r82_const_quiet` |
| 同上的反面 | `W` 中每条请求都触发且无相反指示 | #82 可表达（等于 `ob82`） | `r82_const_triggered` |
| `ob82_box`：`ob82` = 自由 `Box` | 无 | `ob82 ⊆ BoxW`，对任意 `W` | `ob82_boxw` |
| 同上 | `(b, ctx_loud)` 可实现 | 在 `b` 处 `BoxW ⊆ ob82`，即相等 | `boxw_ob82` |
| `r82_dia_true`：`Dia` 处处为真 | `(b, ctx_quiet)` 可实现 | 在 `b` 处 `DiaW` 为真 | `r82_diaw` |
| `expect_full_not_intrinsic_rfc82` | `(xb_abort, ctx_quiet)` 可实现 | 在 `W` 上，MUST+SHOULD 级符合（#82 按原文）不给出 Expect 保证 | `expect_rfc82_not_intrinsic_w` |
| `expect_conditional_triggered` | `W` 中每条请求都触发且无相反指示 | Expect 保证在整个 `W` 上成立 | `expect_intrinsic_triggered_w` |
| 自由上下文 | `W` 取全集 | 与 PS-II-B 相同 | `r82_free` |

**审计结论。**

1. 以下条件足以推出 PS-II-B 的不可表达结论：**一个观察类中的两个完整行为**都可实现，即客户端截断 POST 后复用连接，一次是在发送期间未收到任何响应时，一次是在收到响应且没有相反指示时。
2. 以下条件足以推出 PS-II-B 中「按原文 #82，Expect 保证不内在」：其中**一个**完整行为可实现，即未收到响应时截断并复用。
3. 这两个完整行为是否可实现，fv-http 没有证明。`ExpectTiming` 只说明在各种时机下的字节序列，不说明客户端在什么信息下做出截断决定。所以这两项是对协议执行的外部义务，不是模型中已证的事实。
4. 排除上述两个指定行为，只能说明已有见证无法继续使用。若进一步证明所有可实现行为均满足 `Triggered`，则 #82 在该集合上可表达，并且在相应符合性前提下获得 Expect 保证（`r82_const_triggered`、`expect_intrinsic_triggered_w`，前提是全称的 `∀ u, W u → Triggered u`）。

> **PS-F09 更正（PS-II-FINAL）。** 原第 4 点写「若这两个行为都不可实现，#82 在该 `W` 上可表达，Expect 保证在原文 #82 下成立」。这一推论不成立：已证的是「A ∧ B ⇒ 不可表达」（A、B 为两个指定行为可实现），不能由此推出「¬A ∧ ¬B ⇒ 可表达」，因为可能还有其他满足不可表达判据的行为对。实际的正面定理使用更强的全称前提。原第 1、2 点的「只依赖」也改为「以下条件足以推出」。

## PS-F07：可接受的理由

`AdmRobust Adm os φ := ∀ J, Adm J → Intrinsic (SysConfJ J os) φ`，其中 `Adm` 是显式的可接受性假设：哪些理由谓词算作合理理由。

| 结论 | 定理 |
| --- | --- |
| MUST 级保证对任何 `Adm` 都稳健 | `must_adm_robust` |
| 只要有一个可接受的 `J`，`Adm` 稳健就推出 MUST+SHOULD（`LFull`）级保证 | `adm_robust_full` |
| `Adm` 接受恒真的 `J` 时，`Adm` 稳健恰是 MUST 级保证 | `adm_robust_must` |
| `Adm` 只接受处处为假的 `J` 时，`Adm` 稳健恰是 `LFull` 级保证 | `adm_none_full` |

所以 `should_robust_iff_must` 是 `adm_robust_must` 在「接受一切理由」时的特例。RFC 2119 的合理理由对应某个未给出的 `Adm`，相应的保证介于 MUST 级与 `LFull` 级之间；把具体的 Expect 保证放进哪一档，需要先给出 `Adm`，本轮没有给出。

## PS40 阶段总结

| 类别 | 结论 | 来源 |
| --- | --- | --- |
| **自由上下文结论**（对 `xbeh × xctx` 的全部组合） | #82 不可表达；`ob82` = `Box`；`Dia` 平凡；在这一自由上下文的三条义务模型中，按原文 #82，Expect 保证不内在（可实现执行与完整义务集合上 `UNKNOWN`，PS-F12） | PS-II-B：`r82_unrep`、`ob82_box`、`r82_dia_true`、`expect_full_not_intrinsic_rfc82` |
| **可实现上下文结论**（对任意 `W`，带显式假设） | 上表 PS39 各行；通用的可表达性充要条件、空观察类处理、精化与迁移 | `PSRealize`、`PSH1Realize` |
| **尚未证明的外部义务** | `(xb_abort, ctx_quiet)`、`(xb_abort, ctx_loud)` 是否可实现；真实客户端的截断决策依据；A100（PS28）；`Adm` 的内容；MUST 级符合集合与 `Allowed` 的两个包含方向（PS29） | 无 |

**这一阶段的结论。** 一条规范性质能否由模型回答，现在有一个可检查的判据：它在每个**可实现的**观察等价类上是否恒定（`expressible_iff`）。PS-II-B 的不可表达结论满足这一判据的否定形式；两个具体完整行为的可实现性足以推出它，这一前提现在是显式的，而不是隐含在自由组合里（它是充分条件，不是必要条件，PS-F09）。可实现性约束使不确定区缩小（`Box ⊆ BoxW`、`DiaW ⊆ Dia`），可能让自由上下文中不可表达的性质变得可表达（`restrict_gains`），但不会让已在某个可实现集合上成立的保证失效（`guarantee_restrict`）。

已证明的是：比 `ob82` 严格更弱的 `NoReuse` 是充分条件（PS-II-B）。它是否是最弱的充分条件，没有证明。

## 待办

- 闭合 PS-II：整理 PS-I 到 PS-II-C 的结论，给出 PS-II 的总报告，不再扩展元理论。
- 可实现性的证据：在不引入新协议行为实例的前提下，哪些已有执行模型（ES 的客户端动作、`ExpectTiming` 的排程）可以作为 `W` 的来源，留给 PS-III 之前评估。
- `NoReuse` 是否最弱。
