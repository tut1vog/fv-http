# PS-III 总结报告（PS-III-A 到 PS-III-D2，PS41–PS100）

本文闭合协议安全基础（PS）的第二部分 PS-III：系统组合。PS-III 研究的问题是：多个 HTTP 组件各自有已证明的局部安全保证时，在什么条件下整个系统获得系统级保证；保证来自前端校验还是中间组件；目标保证需要的最弱前置条件是什么；这一条件能否逐请求检查。

阶段报告：

| 阶段 | 编号 | 报告 |
| --- | --- | --- |
| PS-III-A | PS41–PS50 | [`ps-v5.md`](ps-v5.md) |
| PS-III-B | PS51–PS60 | [`ps-v6.md`](ps-v6.md) |
| PS-III-C1 | PS61–PS70 | [`ps-v7.md`](ps-v7.md) |
| PS-III-C2 | PS71–PS80 | [`ps-v8.md`](ps-v8.md) |
| PS-III-D1 | PS81–PS90 | [`ps-v9.md`](ps-v9.md) |
| PS-III-D2 | PS91–PS100 | [`ps-v10.md`](ps-v10.md) |

修正 PS-F11 到 PS-F22 都已写入各报告。本文只做整理、重新评价与冻结，不引入新的定义或定理。

<!-- ps-count: PSCompose PSH1Compose PSH1Chain PSH1Field PSH1Defense PSWlp PSStream = 224 -->

## 1. 状态与冻结（PS-III-F07）

- PS-III 的七个文件 `theories/PSCompose.v`、`PSH1Compose.v`、`PSH1Chain.v`、`PSH1Field.v`、`PSH1Defense.v`、`PSWlp.v`、`PSStream.v` 共 224 条定理、引理与推论。全部在全局上下文下闭合，没有 `Admitted`、公理或 `Parameter`（`scripts/check-ps.sh`）。PS 累计 439 条。
- **冻结。** PS-III 有独立的冻结清单，与 PS-II 的冻结机制相同：
  - 冻结范围：63 个核心定义，以及第 2.2 节的 95 条核心定理陈述。
  - 生成方式：`scripts/ps-freeze.py --set iii` 打印这些文本（`Set Printing All`；定义沿 `PS` 名字传递闭包，定理只打印陈述），连同 SHA-256 写入 [`ps-iii-freeze.txt`](ps-iii-freeze.txt)，共 210 段文本。
  - 检查：`scripts/check-ps.sh` 每次运行 `ps-freeze.py --check`（PS-II）与 `ps-freeze.py --set iii --check`（PS-III）。
  - 不受影响：证明过程、注释、辅助引理与新文件。
  - 解冻：只能通过 `--write`，并在文档中说明。
  - PS-II 的冻结清单 [`ps-ii-freeze.txt`](ps-ii-freeze.txt) 保持不变（仍为 204 段）。
- 没有为闭合阶段增加定理。

| 阶段 | 文件 | 新增 | 累计 |
| --- | --- | --- | --- |
| PS-II 结束时 | 八个文件 | — | 215 |
| PS-III-A | `PSCompose.v`、`PSH1Compose.v` | 32（PS-III-B 的 PS-F13 又在 `PSCompose.v` 中加 5 条，两个文件共 37） | 247 |
| PS-III-B | `PSH1Chain.v` 23 | 23（连同 PS-F13 的 5 条共 28） | 275 |
| PS-III-C1 | `PSH1Field.v` 41 | 41 | 316 |
| PS-III-C2 | `PSH1Defense.v` 53 | 53 | 369 |
| PS-III-D1 | `PSWlp.v` 42 | 42 | 411 |
| PS-III-D2 | `PSStream.v` 28 | 28 | 439 |

## 2. 核心定理与依赖关系（PS-III-F02）

### 2.1 依赖图

```mermaid
graph TD
  subgraph 复用的既有结果
    RF["Refine.compose / NoSmuggle / gamma"]
    TH["TwoHop：fbe_spec、fbe_ngx、ffaithful_*、validation_each_safe"]
    PR["Pair.ngx_fwd_is_qser / hap_fwd_is_qser；ReqFwd.faithful_*"]
    IC["IPCompose.comp"]
    IL["ILCore.greatest / maximal / union_closed"]
    P2["PS-II：PSAdequacy.Box；PSRealize.factor_finer / unrepw_not_expressible"]
  end
  C["PSCompose：Integ、KeepsOn、PolicyPres、Outputs<br/>integ_policy_on、keeps_iff_all_hops、integ_comp"]
  HC["PSH1Compose：integ_iff_nosmuggle、validation_each_safe_integ"]
  CH["PSH1Chain：RwOk、RwPres<br/>http_chain_integrity、chain_nonempty"]
  F["PSH1Field：fkind、FContract、tcomp<br/>http_field_chain、field_policy、host_policy_hfwd"]
  DF["PSH1Defense：Preserve、Establish、Inherits<br/>const_independent、fwd_depends、host_ngx_preserve"]
  W["PSWlp：WLP、dwlp<br/>preserve_iff_wlp、wlp_greatest、wlp_comp"]
  S["PSStream：StreamPre、spre、Decomp<br/>spre_greatest、decomp_iff、complete_iff、streampre_prefix_iff"]
  RF --> HC
  TH --> HC
  C --> HC
  C --> CH
  PR --> CH
  TH --> CH
  CH --> F
  C --> F
  IC --> F
  TH --> F
  P2 --> F
  F --> DF
  C --> DF
  DF --> W
  IL --> W
  P2 --> W
  F --> W
  W --> S
  DF --> S
  IL --> S
  C --> S
```

### 2.2 核心定理（冻结的 95 条陈述，按阶段）

| 阶段 | 结论 | 定理 |
| --- | --- | --- |
| PS-III-A | 完整性加 `Keeps`/`KeepsOn` 推出策略保持；对所有满足 `Integ` 的跳，`KeepsOn W` 必要且充分；`Keeps` 严格强于 `KeepsOn`；完整性本身不推出策略保持 | `PSCompose.integ_policy`、`integ_policy_on`、`keeps_iff_all_hops`、`keepson_not_keeps`、`integ_not_policy` |
| PS-III-A | 写出类闭合下逐跳完整性沿链组合；去掉闭合，一般组合定理不成立；写出类闭合与策略沿链 | `PSCompose.integ_comp`、`integ_comp_needs_outputs`、`outputs_comp`、`integ_chain`、`policy_chain` |
| PS-III-A | 前端合同组合及两个前提各自不能省（一般定理意义上） | `PSCompose.contract_compose`、`contract_needs_class`、`contract_needs_keeps` |
| PS-III-A | `NoSmuggle`、`Refine.compose`、Host 校验是组合词汇的实例；后者只覆盖 Host | `PSH1Compose.integ_iff_nosmuggle`、`integ_of_compose`、`validation_each_safe_integ`、`host_policy_scope` |
| PS-III-B | 中继（忠实读方 + 满足 `RwOk`、`RwPres` 的写方）的完整性与写出类闭合；两跳与有限链；视图策略沿链 | `PSH1Chain.relay_integ`、`relay_outputs`、`http_two_hop`、`http_chain_integrity`、`http_chain_policy` |
| PS-III-B | nginx、HAProxy 函数模型写方满足义务；三中继非空链；两条义务互不蕴含 | `PSH1Chain.rw_ngx_ok`、`rw_hap_ok`、`chain_nonempty`、`rwok_independent`、`rwpres_independent` |
| PS-III-C1 | 字段级完整性投影到视图；Host 性质在视图上不可表达 | `PSH1Field.field_view_integ`、`host_not_view_expressible` |
| PS-III-C1 | 四类字段合同的策略条件；与 `FFree` 复合只蕴含 `FFree` | `PSH1Field.exact_keeps`、`norm_keeps`、`rewrite_keeps_iff`、`free_keeps_iff`、`fk_comp_free` |
| PS-III-C1 | 字段感知中继与链；字段策略沿链 | `PSH1Field.frelay_integ`、`fchain_integ`、`http_field_chain`、`field_policy` |
| PS-III-C1 | Host 转发、配置写方的合同；Host 策略端到端；非空参考链 | `PSH1Field.hfwd_ok`、`hset_ok`、`host_policy_hfwd`、`host_chain_nonempty` |
| PS-III-C2 | `Preserve` = `KeepsOn`；建立推出保持；建立 ⇔ 从平凡策略保持；前端策略即更窄的域；继承与建立互斥；空域空真 | `PSH1Defense.preserve_keepson`、`establish_preserve`、`establish_iff_preserve_true`、`preserve_as_domain`、`inherits_not_established`、`preserve_vacuous` |
| PS-III-C2 | 原样转发的继承；规范化建立规范形；固定重写不依赖输入策略；`FFree` 无继承，`FFree` 之内可有更强策略 | `PSH1Defense.exact_inherits`、`normalize_establish`、`const_independent`、`const_not_inherits`、`free_not_inherits`、`free_refine` |
| PS-III-C2 | 消息层保持与建立；Host 三模型写方；末端 nginx 函数模型读方的 Host 定理；组件级依赖见证；混合链 | `PSH1Defense.field_preserve`、`field_establish`、`hk_ok`、`host_ngx_preserve`、`host_ngx_establish`、`fwd_depends`、`mixed_last_config`、`mixed_chain_nonempty` |
| PS-III-D1 | 保持 ⇔ `D ∧ P ⊆ WLP`；建立 ⇔ `D ⊆ WLP`；`dwlp` 最大且唯一；对行为关系反单调 | `PSWlp.preserve_iff_wlp`、`establish_iff_wlp`、`wlp_greatest`、`weakest_unique`、`wlp_anti_T` |
| PS-III-D1 | 复合与有限链；空真；`WP` 复合只单向；前缀语义是自由的 | `PSWlp.wlp_comp`、`wlp_rchain`、`wlp_disabled`、`wp_comp_strict`、`empty_hop_policy` |
| PS-III-D1 | 规范化合同可严格强于策略；Host 链的 `WLP`；继承与 `WLP`；`Box` 是 `WLP`；合同可比实现要求更强 | `PSWlp.wlp_norm_strict`、`wlp_host_chain`、`inherits_wlp`、`box_wlp`、`contract_stronger_than_impl` |
| PS-III-D2 | `PolicyPres` 是流前置条件；`spre` 最大且唯一；逐消息策略充分 ⇔ 流提升包含于 `spre`；`Integ` 与关系 `WLP` | `PSStream.policypres_iff_streampre`、`spre_greatest`、`spre_unique`、`policypres_iff_forall_spre`、`integ_streampre` |
| PS-III-D2 | 逐消息可分解 ⇔ 空流与拼接条件（全域、输入域）；两个条件都需要 | `PSStream.decomp_iff`、`decomp_on_iff`、`decomp_needs_nil`、`decomp_needs_app` |
| PS-III-D2 | 完整交付时等于逐消息条件；前缀交付时只在交付前缀上精确，一般不可分解，逐消息条件不必要 | `PSStream.streampre_map`、`complete_iff`、`streampre_prefix_iff`、`prefix_not_decomp`、`prefix_not_necessary` |
| PS-III-D2 | Host 链的流条件；两个实例完整交付；方法策略不是 Host 字段策略 | `PSStream.host_stream_pre`、`host_stream_complete`、`host_stream_instances`、`method_not_field_expr` |

## 3. 系统组合总矩阵（PS-III-F03）

所有结论都是充分条件，除非另行标明「⇔」或「必要」；「⇔」都带所写前提。

| 层次 | 已证保证 | 精确前提 | 定理 | 非空性与进展 | 证据等级 | 外部义务 |
| --- | --- | --- | --- | --- | --- | --- |
| 单跳 | 后端读出前端转发序列的前缀；策略保持 | 后端在写出类 `W` 上忠实；`KeepsOn W P P' R` | `integ_policy_on`、`integ_of_compose` | 只保证前缀 | 抽象定理 | 具体前后端的 `W` 与忠实性 |
| 单跳（必要性） | `KeepsOn W` 对所有满足 `Integ W R` 的跳必要 | 消息类型可判定相等 | `keeps_iff_all_hops` | — | 抽象定理 | — |
| 多跳 | 逐跳完整性沿链组合 | 中间写出类闭合 `Outputs` | `integ_comp`、`integ_chain` | 前缀 | 抽象定理；去掉闭合有反例 | 实现之间的写出类闭合（PS-Open-07） |
| HTTP 视图链 | 末端读到前端转发视图（方法、目标、内容）的前缀 | 每跳 `HopCertified`（该跳读方 `faithful (r_be r)` 且 `RwPres`）与 `InterfaceOK`（`RwOk`）；末端读方 `faithful be`；写出类 `qw_ok`（PS-F24） | `http_chain_integrity` | 三中继链非空（`chain_nonempty`） | RFC 参考模型；nginx、HAProxy 函数模型 | 转发客户端字段、chunked 写方、更宽写出类 |
| 字段链 | 单个字段名上复合合同下的策略保持 | `FChainOK`；末端读方忠实且有字段合同 | `http_field_chain`、`field_policy` | Host 参考链非空 | 同上 | Host 以外字段（PS-Open-08） |
| 策略继承 | 后端策略从输入策略继承 | `Preserve`，非空，`Dependent` | `exact_inherits`、`host_forward_preserve`、`fwd_depends` | 组件级见证只针对「Host 为 `a`」与单个 nginx 转发中继 | 抽象定理；函数模型 | 由哪个组件建立输入策略（PS-F17） |
| 策略建立 | 中间组件独立建立后端策略 | 固定重写配置值满足策略、域非空；规范化 `N` 幂等 | `const_independent`、`host_config_establish`、`mixed_last_config`、`host_normalize_establish` | 混合链非空 | 函数模型 | 配置中继之后的中继保持配置值（PS-F18）；非平凡规范化（PS-Open-12） |
| 关系最弱条件 | `dwlp` 是最大的充分前置条件，唯一 | 合同关系 `T`、输入域 `D` | `preserve_iff_wlp`、`wlp_greatest`、`weakest_unique` | `WLP` 空真；`Enabled`、`Total` 不等于送达（PS-F19） | 抽象定理 | 对实现 `I ⊆ T` 只是充分 |
| 流最弱条件 | `spre` 是最大的充分流条件，唯一 | 确定性跳 `list M → list N` | `spre_greatest`、`spre_unique`、`policypres_iff_forall_spre` | 不交付的跳满足一切 | 抽象定理 | — |
| 逐消息可表达 | 能逐消息检查 ⇔ 空流与拼接条件 | 输入域 `Forall W` | `decomp_iff`、`decomp_on_iff` | — | 抽象定理 | 不可精确表达时的最大逐消息充分策略（PS-Open-18） |
| 交付 | 完整交付：流条件 = 逐消息条件；前缀交付：只在交付前缀上精确 | `Integ` 对函数图；完整交付时 `length (h xs) = length xs` | `complete_iff`、`streampre_prefix_iff`、`host_stream_complete` | 完整交付是前提，不是结论 | 抽象定理；两个函数模型实例 | HTTP 链何时完整交付（PS-Open-17） |

## 4. 六个问题的回答

### Q1 两个组件各有局部安全保证，能否推出组合安全？

- **结论。** 一般不能。解析一致性（L1：两个读方处理同一输入）不构成组合的前提。写出正确性（L2）加读方忠实性（L3）推出单跳边界完整性；多跳还需要中间写出类闭合。完整性本身不推出策略保持，还需要 `KeepsOn`。
- **精确前提。** 后端在写出类 `W` 上忠实，前端写出落在 `W` 中，`Outputs`，`KeepsOn W P P' R`。
- **Rocq 定理。** `PSH1Compose.integ_of_compose`、`PSCompose.integ_comp`、`integ_comp_needs_outputs`、`integ_policy_on`、`keeps_iff_all_hops`、`integ_not_policy`。
- **非空与进展。** 只保证交付的前缀，不保证送达。
- **证据等级。** 抽象定理。`integ_comp_needs_outputs` 只说明去掉闭合后一般定理不成立，不说明每个安全系统都必须满足它（PS-F14）。
- **外部义务。** 已建模实现之间的写出类闭合（PS-Open-07）。

### Q2 已有 HTTP 实现函数模型能提供哪些多跳保证？

- **结论。** 视图层面：由 RFC 参考、nginx、HAProxy 函数模型中继组成的任意有限链，末端读到前端转发视图的前缀。字段层面：Host 的转发、规范化、配置三种 nginx 函数模型写方，在声明的字段合同下有 Host 策略保持或建立，末端读方可以是 RFC 读方或 nginx 函数模型读方，两者的结论形式不同（PS-F24）：`host_policy_hfwd` 的末端是 RFC 参考读方 `fbe_spec`，链由 Host 原样转发中继组成，策略只以 `Q ∘ map sq` 的形式出现（`sq` 规范化之后的 Host 值）；`host_ngx_preserve`、`host_ngx_establish` 的末端是 nginx 函数模型读方 `fbe_ngx`，链由转发、规范化、配置三类中继组成，策略直接作用于读到的 Host 值。两组结论不互相推出。
- **精确前提。** 视图链需要每跳 `HopCertified`（该跳读方忠实 `faithful (r_be r)`，且 `RwPres`）与 `InterfaceOK`（`RwOk`），末端读方忠实 `faithful be`，写出类 `qw_ok`（PS-F24）。`host_policy_hfwd` 还需要每跳读方在 `qw_ok_ctl` 上字段忠实且 `HostSeen`；`host_ngx_*` 需要 `HopsOk`，末端 nginx 读方的忠实性在证明内由 `ffaithful_ngx` 给出。Host 链需要写出类 `WH`、读方 `HostSeen` 与 `GOk g`。中继不转发其他客户端字段。
- **Rocq 定理。** `PSH1Chain.http_chain_integrity`、`chain_nonempty`、`PSH1Field.host_policy_hfwd`、`PSH1Defense.host_ngx_preserve`、`host_ngx_establish`。
- **非空与进展。** `chain_nonempty`、`host_chain_nonempty` 与 `mixed_chain_nonempty` 给出非空执行。完整交付只在两个具体输入上已证（`host_stream_instances`）。
- **证据等级。** 实现函数模型。PS-III 的定理不引用源码级或部署证据；函数模型与源码的对应属于其他分支（例如 nginx 的 VST 桥接，[`vst-link.md`](vst-link.md)），PS-III 未把它接入本章定理。
- **外部义务。** 转发客户端字段的写方、chunked 写方、更宽写出类，以及 `IPFieldAudit` 合同与 `qwrite` 中继的对应（PS-Open-11）。

### Q3 前端校验的安全属性在什么条件下被后端继承？

- **结论。** 当复合字段合同在输入域上把前端策略 `P` 带到后端策略 `Q` 时，`Q` 成立（`Preserve`，等价于 `D ∧ P ⊆ WLP`）。如果去掉 `P` 后合同允许违反 `Q`，这一保证就是继承来的。原样转发时任意相同策略均得到保持。当输入域内同时存在满足和不满足该策略的输入时，可以进一步证明该保证属于策略继承（`exact_inherits` 需要 `D x0`、`P x0`、`D x1`、`¬P x1`；PS-F23）。
- **精确前提。** `FChainOK`，末端读方忠实且有字段合同，输入域 `Dn W n`，非空。
- **Rocq 定理。** `PSH1Defense.field_preserve`、`exact_inherits`、`host_forward_preserve`、`fwd_depends`、`PSWlp.inherits_wlp`。
- **非空与进展。** `Inherits` 要求非空。`fwd_depends` 是组件级见证，只针对策略「Host 为 `a`」与单个 nginx 转发中继。
- **证据等级。** 抽象定理；函数模型。
- **外部义务。** 在当前模型及输入域下，后端保证依赖指定的输入策略假设；由哪个组件建立该输入策略，需要独立的实现或部署证据（PS-F17）。

### Q4 哪些安全属性可以由中间组件独立建立？

- **结论。**
  - 固定重写在输入域非空时建立一切对配置值成立的策略，不依赖输入策略。
  - 幂等规范化建立规范形。
  - 只用 `FFree` 推理时，只能建立普遍成立的策略。
- **精确前提。** 配置值合法，`GOk`，`N` 幂等。`mixed_last_config` 要求配置中继是链上最后一个中继；其后若还有中继，需另证它们保持配置值（PS-F18）。
- **Rocq 定理。** `PSH1Defense.const_independent`、`const_not_inherits`、`host_config_establish`、`mixed_last_config`、`normalize_establish`、`host_normalize_establish`、`free_not_inherits`。
- **非空与进展。** `Established` 要求非空；`mixed_chain_nonempty`。
- **证据等级。** 抽象定理；函数模型。规范化的实例只有 `sq`，在 `WH` 上为恒等，没有给出新的规范化防御。
- **外部义务。** 非平凡 Host 规范化（PS-Open-12）。

### Q5 能否严格刻画目标安全性质对应的最弱充分前置条件？

- **结论。** 能，分两层：
  - 关系层面：`dwlp D T Q` 是最大的充分前置条件，按逻辑等价唯一。它沿关系复合精确地逐跳向前计算。
  - 消息流层面：`spre W h Q` 是最大的充分流条件，同样唯一。

  这两个结论都不需要消息类型的可判定相等。
- **精确前提。** 合同关系 `T` 或确定性跳 `h`，输入域 `D` 或 `Forall W`。
- **Rocq 定理。** `PSWlp.preserve_iff_wlp`、`wlp_greatest`、`weakest_unique`、`wlp_comp`、`wlp_rchain`、`PSStream.spre_greatest`、`spre_unique`、`policypres_iff_forall_spre`。
- **非空与进展。** `WLP` 与 `StreamPre` 都是部分正确性：无后继或不交付时空真（`wlp_disabled`、`empty_hop_policy`）。`Enabled`、`Total` 不等于非空交付、完整交付或活性（PS-F19）。
- **证据等级。** 抽象定理；Host 链上有实例（`wlp_host_chain`、`host_stream_pre`）。WLP 本身是已有的程序验证理论，这里的内容在于它与 PS 对象（`KeepsOn`、`Box`、IL 的最大语言、前缀语义）的连接。
- **外部义务。** 对实现 `I ⊆ T`，合同上的最弱条件只是充分（`wlp_anti_T`、`contract_stronger_than_impl`）。

### Q6 这种最弱条件能否由逐请求校验或现实配置语言表达？

- **结论。**
  - 流条件能逐请求检查，当且仅当它对空流成立并与拼接相容。
  - 完整逐消息交付时，最弱流条件就是逐消息的 `WLP`，可逐请求检查。
  - 只有前缀交付时，最弱流条件只在已交付前缀上精确，一般不可逐请求检查；逐消息条件只是充分。
  - Host 链已交付前缀上的单消息条件是 Host 字段策略；完整交付时，整个流条件等价于逐消息 Host 校验（PS-F21）。
  - 现实配置语言能否表达这些条件：`UNKNOWN`。
- **精确前提。** 输入域 `Forall W`；`Integ` 对函数图；完整交付时 `length (h xs) = length xs`。
- **Rocq 定理。** `PSStream.decomp_iff`、`decomp_on_iff`、`complete_iff`、`streampre_prefix_iff`、`prefix_not_decomp`、`prefix_not_necessary`、`host_stream_complete`、`method_not_field_expr`。
- **非空与进展。** 完整交付是定理前提，不是结论。
- **证据等级。** 抽象定理。不可分解见证在 bool 载体上，字段策略严格性见证在 `qwrite` 上，不构成同一 HTTP 载体上的整条严格包含链（PS-F22）。
- **外部义务。** 不可精确表达时，最大的逐消息充分策略是否存在（PS-Open-18）；配置语言中可表达、组件可实施的最弱条件（PS-Open-15）。

## 5. 防御主张的最终评价（PS-III-F04）

分类沿用 PS02：M 数学、E 经验、P 概率、G 工程建议。`UNKNOWN` 与 `OUT_OF_SCOPE` 保留。下表只评价与组合相关的部分；主张的其他部分沿用 [`ps-ii.md`](ps-ii.md) 第 3 节。

| 编号 | 分类 | PS-II 后的评价（组合相关部分） | PS-III 后的评价 | 依据 |
| --- | --- | --- | --- | --- |
| K03 | M | 转发、重新编码下的歧义 `UNKNOWN`，交由 PS-III（PS-F11） | 转发并重新编码时，相关的是系统保证 G1、G2，不是同一输入上的 L1。在函数模型与写出类 `qw_ok` 上，若各跳读方忠实、写方满足 `RwOk ∧ RwPres`，且末端读方忠实（`HopCertified`、`InterfaceOK`、`faithful be`；PS-F24），末端读到前端转发视图的前缀；RFC 参考、nginx、HAProxy 函数模型写方满足 `RwOk ∧ RwPres`，相应读方的忠实性也已证。这是已建模组件上**不存在视图层面边界歧义**的条件结论。转发客户端字段、chunked 写方、一般实现仍为 `UNKNOWN` | `http_chain_integrity`、`rw_ngx_ok`、`rw_hap_ok`、`chain_nonempty` |
| K09 | E + M | 一致；PS-III 研究组合 | 数学成分**一致**：经过代理时，单读方的解析正确性不推出系统完整性（L1 不是 G1 的前提）；L2 ∧ L3 充分，多跳还需写出类闭合，去掉闭合一般组合定理不成立；策略还需要 `KeepsOn`。「simple」的经验判断不评价 | `integ_of_compose`、`integ_comp_needs_outputs`、`integ_not_policy`、`keeps_iff_all_hops` |
| K17 | G | `OUT_OF_SCOPE`；可严格陈述的防御移到 PS-III | 整体仍为 G，`OUT_OF_SCOPE`。可严格陈述的部分如下。前端校验：**条件成立**，后端保证从输入策略继承，需要复合合同在输入域上 `Preserve`，并依赖输入策略假设（PS-F17）。规范化：**条件成立**，幂等规范化建立规范形，对规范化后值的策略是继承。配置重写：**条件成立**，独立建立对配置值成立的策略。拒绝带体的 GET/HEAD/OPTIONS 与不复用连接：沿用 PS-III-A 的部分一致评价。最弱条件：逐消息前端校验充分 ⇔ 其流提升包含于 `spre`，完整交付时等于逐消息 `WLP`。「enable all available options」是否足够：`OUT_OF_SCOPE`。Host 以外字段：`UNKNOWN` | `field_preserve`、`const_independent`、`host_normalize_establish`、`policypres_iff_forall_spre`、`complete_iff`；[`ps-v8.md`](ps-v8.md) PS80 |
| K18 | M | 「前端读法必须不符合 `Allowed`」在转发情形下不是已证结论，交由 PS-III（PS-F11） | 仍**不是**已证结论。PS-III 给出的是正面陈述：在模型中，若链上完整性失败，则列出的前提（前端写出落在后端忠实的写出类中、写出类闭合、视图保持）至少有一条不成立。这不等于前端读法不符合 `Allowed`，所以对原文的转发情形仍为 `UNKNOWN` | `integ_of_compose`、`http_chain_integrity` 的逆否 |

## 6. 证据与假设审计（PS-III-F05）

### 6.1 证据等级

| 等级 | PS-III 中的对象 | 例子 |
| --- | --- | --- |
| 抽象定理（与协议无关） | `PSCompose`；`PSH1Defense` 的通用部分；`PSWlp`；`PSStream` 的通用部分 | `integ_comp`、`preserve_iff_wlp`、`spre_greatest`、`decomp_iff` |
| 参考模型 | RFC 读方 `TwoHop.fbe_spec`、`ReqFwd.be_spec`；参考写方 `canon_relay` | `chain_nonempty`、`host_chain_nonempty` |
| 实现函数模型 | nginx、HAProxy 写方 `ngx_fwd`、`hap_fwd`；nginx 读方 `fbe_ngx`、`NgxReq.ngx_req` | `rw_ngx_ok`、`host_ngx_preserve`、`fwd_depends`、`host_stream_instances` |
| 源码 | PS-III 未使用；函数模型与源码的对应由其他分支处理，未接入本章 | — |
| 部署 | 不在模型内 | — |

### 6.2 显式假设

| 假设 | 性质 | 位置 |
| --- | --- | --- |
| 写出类 `qw_ok`、`qw_ok_ctl`、`WH` | 定理前提；对函数模型写方已证闭合 | PS-III-B、C1 |
| 读方忠实 `ffaithful_on`；`HostSeen` | 对 RFC 读方与 nginx 读方已证 | PS-III-C1 |
| `GOk g`（规范化或配置保持 Host 可写） | 对恒等、合法配置值与 `sq` 已证；非平凡规范化 `UNKNOWN` | PS-III-C2 |
| 中继不转发客户端字段 | 函数模型的选择 | PS-III-B、C1 |
| 前缀语义：只保证交付前缀 | 所有系统保证都是部分正确性 | PS-III-A、D1 |
| 完整交付 `length (h xs) = length xs` | 定理前提，只在两个实例上已证 | PS-III-D2 |
| 输入策略由前端校验建立 | 模型外；由哪个组件建立需独立证据 | PS-F17 |
| `keeps_iff_all_hops` 的可判定相等 | 只用于该定理；流层面的结论不需要（PS-F20） | PS-III-A、D2 |

### 6.3 已知的证明边界

- 只有 HTTP/1.1 请求方向、单个字段名（Host）的正面实例。响应方向、HTTP/2、HTTP/3 不在 PS-III 内。
- 流层面的链与执行语义层面的 `MidChain` 没有形式对应（PS-Open-10）。
- 必要性结论只有 `keeps_iff_all_hops`（对所有满足前提的跳）以及 `preserve_iff_wlp`、`spre_greatest` 这类相对合同或相对确定性跳的最弱性。不对具体安全系统主张必要性（PS-F14）。

## 7. 开放问题（PS-III-F06）

| 编号 | 问题 | 状态 | 后续归属 |
| --- | --- | --- | --- |
| PS-Open-01 | `Allowed` 与完整 RFC MUST 符合集合的包含关系 | 开放 | 独立问题；PS-V 引用 |
| PS-Open-02 | RFC 原文与形式化义务的一致性 | 部分（只审计 #82、#100 与 `Allowed` 的决策点） | 独立问题 |
| PS-Open-03 | 合理理由集合 `Adm` 的具体语义 | 开放 | PS-V |
| PS-Open-04 | A100：#100 服务器的后端观察 | 开放 | 独立问题 |
| PS-Open-05 | 可实现集合 `W` 的现实证据 | 开放 | 独立问题 |
| PS-Open-06 | `NoReuse` 是否为最弱充分条件 | 开放；PS-III-D1 的 `dwlp` 给出最弱条件的一般刻画，未在 Expect 模型上实例化 | 独立问题 |
| PS-Open-07 | HTTP 组件之间的写出类闭合 | 部分解决：视图层面（`qw_ok`）与 Host 字段层面（`WH`）已证；转发客户端字段、chunked 写方、更宽写出类开放 | 独立问题 |
| PS-Open-08 | Host 以外的策略保持 | 部分解决：四类合同与通用迁移定理；只有 Host 实例 | 独立问题 |
| PS-Open-09 | 防御合同的最弱形式 | 关系层（`dwlp`）与流层（`spre`）已解决；合同语言层见 PS-Open-15 | 已解决（数学层面） |
| PS-Open-10 | 流层面链与 `MidChain` 的对应 | 开放 | 独立问题 |
| PS-Open-11 | `IPFieldAudit` 合同与 `qwrite` 中继的对应 | 开放 | 独立问题（IP 与 PS 的连接） |
| PS-Open-12 | 非平凡 Host 规范化的 `GOk` 及与 RFC 9110 Host 比较规则的对应 | 开放 | 独立问题 |
| PS-Open-13 | 规范化与校验在后端读方上的组件级依赖见证 | 开放 | 独立问题 |
| PS-Open-14 | 消息层最弱性 | 流层已解决（`spre`）：完整交付时等于逐消息 `WLP`，前缀交付时只在交付前缀上精确 | 已解决（确定性流谓词层面） |
| PS-Open-15 | 合同语言中可表达、组件可实施的最弱条件 | 开放 | 独立开放问题，不在 PS-III 内展开 |
| PS-Open-16 | 非空交付、完整交付与活性 | 开放 | 独立问题；PS-IV 比较各协议时引用 |
| PS-Open-17 | HTTP 链在哪些输入上完整交付 | 开放（只有两个实例） | 独立问题 |
| PS-Open-18 | 不可精确逐消息表达时的最大逐消息充分策略 | 开放 | 独立问题 |

## 8. 冻结的阶段结论

1. **PS-III-A。** 局部保证与系统保证是不同的性质。L2 ∧ L3 推出单跳边界完整性；多跳还需写出类闭合。策略保持另需 `KeepsOn`，对所有满足前提的跳它也是必要的。这些都是充分条件或一般定理的反例，不是对每个安全系统的必要性。
2. **PS-III-B。** 当每跳读方忠实且写方满足 `RwOk`、`RwPres`，末端读方也忠实时，任意有限中继链的末端读到前端转发视图的前缀（PS-F24）。RFC 参考、nginx、HAProxy 函数模型写方满足 `RwOk`、`RwPres`，非空实例已证。
3. **PS-III-C1。** 字段级观察严格细于视图，Host 性质需要它。四类字段合同各有策略条件，固定重写不保证原始值保持，但不排除策略保持（PS-F15）。只用 `FFree` 推理只能保证普遍成立的策略，具体写方需独立证明更强合同（PS-F16）。
4. **PS-III-C2。** 后端保证的来源分为继承与建立，二者互斥，都带输入域与非空条件。继承意味着后端保证依赖指定的输入策略假设；由哪个组件建立它需要独立证据（PS-F17）。固定重写在域非空时建立对配置值成立的策略，实例范围见 PS-F18。
5. **PS-III-D1。** 在输入域上，最弱充分前置条件是 `dwlp`，最大且唯一，沿复合精确计算。它是部分正确性，`Total` 不等于送达（PS-F19）。
6. **PS-III-D2。** 消息流上的最弱充分条件是 `spre`，最大且唯一。它能逐请求检查，当且仅当它对空流成立并与拼接相容。完整交付时等于逐消息 `WLP`；只有前缀交付时只在交付前缀上精确，一般不可逐请求检查（PS-F21、PS-F22）。

这些结论的原创性需要文献对照与外部评价，本文不作主张。

## 9. 下一阶段：PS-IV

PS-III 到此闭合，不再扩展。PS-IV 比较 HTTP/1.1、HTTP/2、HTTP/3 的协议安全保证。PS-III 的组合词汇（`PSCompose`）、保证来源（`PSH1Defense` 的通用部分）与最弱条件（`PSWlp`、`PSStream`）与协议无关，可以直接用于比较；HTTP/1.1 专用的部分（`PSH1Chain`、`PSH1Field`、Host 实例）只作为 HTTP/1.1 一侧的参照。PS-III 的核心定义与陈述已冻结，PS-IV 只在新文件中工作。PS-IV-A（共同观察与比较基础）见 [`ps-v11.md`](ps-v11.md)，PS-IV-B（分帧与长度确定性）见 [`ps-v12.md`](ps-v12.md)，PS-IV-C（多路复用与身份）见 [`ps-v13.md`](ps-v13.md)，PS-IV-D1（协议翻译保证）见 [`ps-v14.md`](ps-v14.md)，PS-IV-E（K13–K15 的评价）见 [`ps-v15.md`](ps-v15.md)。PS-IV 的总结与冻结见 [`ps-iv.md`](ps-iv.md)。
