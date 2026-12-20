# 意图保持（IP）：第六阶段 A 报告（IP111–IP120）：精确组合与联合执行统一

> **IP v1.0 — Frozen**（IP-VI-B）：本报告是冻结基线的一部分，原文保留；总结、信息损失表、假设审计与开放问题登记见 [`intent-preservation-summary.md`](intent-preservation-summary.md)。

问题：IP-V-B 发现组合策略 `chain_spec hostv (ngx_spec hostv') sim_spec` 不保证成帧与最终正文一致（`IPFieldAudit.ngxa_framing_gap`），而单跳 `Conforms (ngx_spec …)` 保证（`IPFieldAudit.ngxa_cl_consistent`）。这一差距在主线联合执行上是否存在？单跳保证、组合规约保证与联合执行保证之间的精确关系是什么？IP 各层结论能否与主线 `ChainIntegrity3` 写成一个统一定理？

回答（限定在形式化模型与明确前提之内）：

- **差距来自 `seq`，不来自模型。** 主线 `SDChainInt.chain_conforms` 的证明本身逐跳建立了四个 `Conforms`（nginx、HTTP/1.1 读方、中间方 `P2`、后端 `P3s`），然后由 `SDAudit.conforms_seq` 压成 `Conforms (chain_spec …)`，中间请求的 `Preserve` 在这一步丢失。`IPXComp.xc_model_conforms` 用同样的前提得到逐跳形式 `XEConf`；`IPXComp.xc_chain_conforms_factor`：`chain_conforms` 恰是 `xc_model_conforms` 再接抽象 `IPXComp.xeconf_econf`。
- **精确组合（IP113）。** `IPXComp.xc_list P Ps`：沿各跳的 `Conforms` 的关系复合（IP-IV-C 的层次 (2) 迭代）；`IPXComp.xc_chain hostv P2 P3 := xc_list (ngx_spec hostv) [mid_spec; P2; P3]`；`IPXComp.XEConf Dec hostv P2 P3 e c := ∃ r, Dec e r ∧ xc_chain hostv P2 P3 r c`。与 `PairsInVia`（层次 (3)）的连接：`IPXComp.xc_via`、`IPXComp.xc_pinf`、`IPXComp.xc_via_seq`。
- **保守性与严格性（IP114）。** `xc_chain ⇒ Conforms (chain_spec …)`（`IPXComp.xc_chain_sound`，一般 n 跳形式 `IPXComp.xc_list_sound`，`chain_spec` 就是 `seq` 的左折叠 `IPXComp.xc_chain_spec_eq`）；反向不成立，见证正是 IP-V-B 的缺口对 `rE`、`cE`（`IPXComp.xc_strict`；策略层 `IPXUnify.ipu_pol_strict`）。
- **成帧不变量（IP115）。** `IPXComp.FrameOK c`：`chunked` 且无 `content-length`，或无 `transfer-encoding` 且 `content-length` 等于最终正文长度（均在 `fnorm` 下）。单跳 nginx 建立它（`IPXComp.frm_ngx`），保持两个成帧名字的 `Preserve` 保持它（`IPXComp.frm_preserve`），所以 `mid_spec`、`sim_spec` 保持它；在精确组合上，只要 `P2` 建立它或保持两个名字、`P3` 保持两个名字，最终请求就满足它（`IPXComp.frm_xc`），具体 nginx 组合无附加前提（`IPXComp.frm_xc_ngx`）。两个前提都有反例（`IPXComp.frm_needs_p2`、`IPXComp.frm_needs_p3`）。抽象组合不给出它（`IPXComp.frm_chain_gap`）。
- **联合执行上完全证明，没有新增假设（IP115–IP117）。** `IPXJoint.xj_h2_chain`、`IPXJoint.xj_h3_chain`：主线 `h2_joint_chain_integrity`、`h3_joint_chain_integrity` 在**逐字相同的前提**下对精确策略 `XEConf` 成立（证明是主线证明把最后一步 `chain_conforms` 换成 `xc_model_conforms`）。由此 `IPXJoint.fsx_h2`、`IPXJoint.fsx_h3`：`IPFieldChain.fsem_h2`/`fsem_h3` 的全部结论，加上同一 `i e x` 上的 `xc_chain hostv (ngx_spec hostv') sim_spec x c` 与 `FrameOK c`；前提与 `fsem_h2`/`fsem_h3` 完全相同。**成帧一致性在主线联合执行的每个最终提交上已证，不是条件性结论**；它依赖的逐跳事实是主线已有的前提 `HF`（中间方转发函数满足 `ngx_spec hostv'`）与 `HR3`（后端读出满足 `sim_spec`），这两条在 SD140 具体执行上由 `SDChainInt.hf_ngx_spec`、`SDChainInt.hr3_sim_spec` 解除。
- **统一定理（IP119）。** `IPXUnify.ipu_h2`、`IPXUnify.ipu_h3`：同一组 `hx t1 t3` 上，三跳边界完整性、精确策略的 `RequestIntegrity` 与 `ChainIntegrity3`、主线 `EConf (chain_spec …)` 的 `ChainIntegrity3`、复合归属、两个策略的 `LinearSound`，以及每个最终提交共享 `i e x` 的精确组合、组合策略满足、字段观察、`NgxFinal`、`FrameOK` 与三条唯一性。非空：`IPXUnify.ipu_h2_nonempty`、`IPXUnify.ipu_h3_nonempty`。

这一差距是规约表达精度的问题：它说明 `EConf (chain_spec …)` 这个端到端策略记录得比模型实际给出的少；它不是关于任何实现的结论，也不是主线执行上的反例（主线执行满足更强的 `XEConf`）。

新文件 `theories/IPXComp.v`、`theories/IPXJoint.v`、`theories/IPXUnify.v` 都是桥接文件，已加入 `scripts/check-ip.sh` 的白名单。**SD 文件、主线文件与已有 IP 文件未修改。**

## 0. 结论摘要

| 问题 | 回答 | 定理 | 前提 |
| --- | --- | --- | --- |
| `chain_spec` 是什么 | `seq` 的左折叠 | `IPXComp.xc_chain_spec_eq` | 无（`reflexivity`） |
| 主线 `chain_conforms` 的证明结构 | 逐跳 `Conforms` 后经 `seq` 抽象 | `IPXComp.xc_model_conforms`、`IPXComp.xc_chain_conforms_factor` | `chain_conforms` 的前提 |
| 精确组合 ⇒ 组合规约 | 成立（n 跳） | `IPXComp.xc_list_sound`、`IPXComp.xc_chain_sound`、`IPXComp.xeconf_econf` | 无 |
| 组合规约 ⇒ 精确组合 | 不成立 | `IPXComp.xc_strict`、`IPXUnify.ipu_pol_strict` | — |
| 层次 (3) ⇒ 精确组合 | 成立（复合归属上） | `IPXComp.xc_via`、`IPXComp.xc_pinf`、`IPXComp.xc_via_seq` | 中间内容存在（`xc_pinf`） |
| 单跳成帧 | 成立 | `IPXComp.frm_ngx`、`IPFieldAudit.ngxa_cl_consistent` | 无 |
| 精确组合上的成帧 | 成立 | `IPXComp.frm_xc`、`IPXComp.frm_xc_ngx` | `P2` 建立或保持、`P3` 保持两个成帧名字（具体组合下自动满足） |
| 组合规约上的成帧 | 不成立 | `IPXComp.frm_chain_gap` | — |
| 联合执行上的精确策略 | 成立，H2 与 H3 | `IPXJoint.xj_h2_chain`、`IPXJoint.xj_h3_chain` | 主线全部前提（逐字） |
| 联合执行上的成帧 | 成立，共享见证 | `IPXJoint.fsx_h2`、`IPXJoint.fsx_h3`、`IPXJoint.fsx_h2_gen`、`IPXJoint.fsx_h3_gen` | 同 `fsem_h2`/`fsem_h3`；一般规约另需成帧名字前提 |
| 各类保证的关系 | 见第 8 节 | `IPXUnify.ipu_pol_chain`、`IPXUnify.ipu_lsound_chain`、`IPXUnify.ipu_local_e2e` | — |
| 统一定理 | 成立 | `IPXUnify.ipu_h2`、`IPXUnify.ipu_h3` | 主线全部前提，具体规约 |
| 非空 | 两条后端提交，两个不同来源，全部结论 | `IPXUnify.ipu_h2_nonempty`、`IPXUnify.ipu_h3_nonempty`、`IPXComp.xc_witness` | 无（具体执行） |

## 1. 文件与检查

| 文件 | 类别 | 内容 |
| --- | --- | --- |
| `theories/IPXComp.v` | 桥接（导入 `SDAudit`、`SDChainInt`、`SDTransJoint`、`SDTransJointH`、`SDTransMulti`、`IPFieldAudit` 等） | IP111 审计、IP113 精确组合、IP114 保守性与严格性、IP115 成帧不变量、IP112 三层汇总 |
| `theories/IPXJoint.v` | 桥接（另导入主线 H2/H3 联合执行与 `IPH23Bridge`、`IPFieldChain`） | IP115 联合执行上的精确策略、IP116 H2、IP117 H3 |
| `theories/IPXUnify.v` | 桥接（另导入 `IPH23Instance`、`IPXJoint`） | IP118 关系、IP119 统一定理与非空实例 |

`scripts/check-ip.sh`：所有 IP 文件中的结论（共 1139 条，其中本阶段 50 条：`IPXComp` 31、`IPXJoint` 11、`IPXUnify` 8——按脚本的计数方式，含辅助引理）在 `Print Assumptions` 下闭合；桥接白名单增加三个新文件；本文引用的名字都存在。无 `Admitted`、公理、`Parameter`，不用经典逻辑、函数外延、命题外延、证明无关。

## 2. IP111：证明依赖审计

| 对象 | 位置 | 依赖 | 审计结论 |
| --- | --- | --- | --- |
| `SDAudit.seq P Q` | 冻结 | — | 保持集合取交，授权取关系复合；**不保留中间请求的 `Preserve`**（`IPAuthBridge.seq_not_chain`） |
| `SDChainInt.chain_spec hostv P2 P3` | 冻结 | `seq`、`ngx_spec`、`mid_spec` | 恰是 `xc_seqs (ngx_spec hostv) [mid_spec; P2; P3]`（`IPXComp.xc_chain_spec_eq`，接近定义） |
| `SDChainInt.chain_conforms` | 冻结 | `ngx_conforms`、`trim_preserve`、`sim_preserve`、`HF`、`HR3`、`conforms_seq` ×3 | 证明中先得到四个逐跳 `Conforms`，再用三次 `conforms_seq` 压缩；`IPXComp.xc_model_conforms` 保留前一步，`IPXComp.xc_chain_conforms_factor` 说明 `chain_conforms` 的结论 = 前一步 + `xeconf_econf` |
| `SDChainInt.ChainIntegrity3` | 冻结 | `HopSI`、`Exclusive`、`RequestIntegrity`、`CommitOnce`、`CommitCover` | 策略参数只出现在 `RequestIntegrity` 的 `CommitSemIntegrity` 中，对策略单调（`IPXJoint.ci_pol_mono`，经 `SDSemPolicy.integrity_mono`） |
| `SDChainInt.h2_joint_chain_integrity` / `h3_…` | 冻结 | `h2_joint_e2e`/`h3_joint_e2e`（`E2E3`：来源、排他、`SemFull` 关于 `RelN (rel3 …) mid3 1`）、`h1_bridge`、`h1_read_bridge`、`SDSemPolicy.commit_integrity`、`chain_conforms` | 唯一依赖具体策略的一步是最后的 `chain_conforms`；换成 `xc_model_conforms` 证明不变（`IPXJoint.xj_h2_chain`、`IPXJoint.xj_h3_chain`） |
| `SDTransMulti.RelN`、`SDTransMulti.path_sem` | 冻结 | — | `RelN` 把中间请求存在量化；`path_sem` 的证明用的是中间跳实际写出与读到的内容，但陈述只保留存在量词 |
| `IPMultiBridge.level2_seq`、`IPMultiBridge.level3_level2`、`IPMultiBridge.level3_seq` | IP-IV-C | `conforms_seq`、`via_mcomp` | 两跳的 (3) ⇒ (2) ⇒ (1)；本轮推广为 n 跳（`IPXComp.xc_list_sound`、`IPXComp.xc_via_seq`） |
| `IPMultiBridge.seq_level2_fixed` | IP-IV-C | `IPAuthBridge.conforms_fixed`、`AFixes` | 对 nginx 组合不适用：`ngx_spec` 不满足 `AFixes`（`IPFieldAudit.ngxa_not_fixes`）。本轮不需要它：联合执行直接给出层次 (2) |
| `IPMultiBridge.chain_ri`、`IPLinearComp.linear_N` | IP-IV-C/D | `OwnerFaithful`、共享中间内容 | 逐段完整性组合为端到端；在 H2/H3 实例上端到端结论由主线直接给出，本轮没有经它们重新组合（见第 10.3 节） |
| `IPH23Bridge.ri_lsound`、`IPH23Bridge.cilin_iff`、`IPH23Bridge.originp_chain2` | IP-V-A | — | 对任意策略成立；本轮对 `XEConf` 复用 |

## 3. IP112：三个层次

| 层次 | 对象 | 成帧一致（`FrameOK`） | 定理 |
| --- | --- | --- | --- |
| 单跳保证 | `Conforms (ngx_spec h) a c` | 成立 | `IPXComp.frm_ngx` |
| 组合规约保证 | `Conforms (chain_spec h (ngx_spec h') sim_spec) r c` | **不成立**（`rE`、`cE`） | `IPXComp.frm_chain_gap`、`IPFieldAudit.ngxa_framing_gap` |
| 精确组合 | `xc_chain h (ngx_spec h') sim_spec r c` | 成立 | `IPXComp.frm_xc_ngx` |
| 联合执行保证 | 主线 H2/H3 联合执行的每个最终提交 | 成立 | `IPXJoint.fsx_h2`、`IPXJoint.fsx_h3`、`IPXUnify.ipu_h2`、`IPXUnify.ipu_h3` |

严格性：精确组合 ⊊ 组合规约（`IPXComp.xc_strict`，同一对 `rE`、`cE`）。`IPXComp.ipu_levels` 把前三行与非空见证写成一条定理：单跳成帧、精确组合 ⇒ 成帧 ∧ 组合规约、缺口对在组合规约中而不在精确组合中、`rin`/`cfin` 是精确组合的成员。

联合执行层与精确组合层的关系：联合执行给出精确策略（`IPXJoint.xj_h2_chain`），所以联合执行的保证至少是精确组合的保证；它还额外给出来源、排他、唯一与 `LinearSound`（第 9 节）。

## 4. IP113：精确组合

```
Fixpoint xc_list (P : HopSpec) (Ps : list HopSpec) : request -> request -> Prop :=
  match Ps with [] => Conforms P | Q :: Qs => mcomp (Conforms P) (xc_list Q Qs) end.
Fixpoint xc_seqs (P : HopSpec) (Ps : list HopSpec) : HopSpec :=
  match Ps with [] => P | Q :: Qs => xc_seqs (seq P Q) Qs end.
Definition xc_chain hostv P2 P3 := xc_list (ngx_spec hostv) [mid_spec; P2; P3].
Definition XEConf Dec hostv P2 P3 e c := exists rin, Dec e rin /\ xc_chain hostv P2 P3 rin c.
```

- `IPXComp.xc_chain_iff`：`xc_chain hostv P2 P3 r c ⇔ ∃ b1 b1' b2, Conforms (ngx_spec hostv) r b1 ∧ Conforms mid_spec b1 b1' ∧ Conforms P2 b1' b2 ∧ Conforms P3 b2 c`。
- `IPXComp.xc_model_conforms`：在 `chain_conforms` 的前提（`HF`、`HR3`、`RelN (rel3 …) mid3 1 a b`、后端读出 `b = cv3 w ∧ P3 w ∧ R3 c (view3 w)`）下得到 `XEConf`。四个中间请求是：nginx 在 `NgxPolicy` 下的输出 `qw_full w1`、HTTP/1.1 读方读出的 `b1'`、中间方转发 `cv3 (fwd b1')`、后端读出 `c`。
- 与 `PairsInVia` 的连接：`IPXComp.xc_via`：`PairsInVia (Conforms P) (xc_list Q Qs) cx cy cz R1 R2 ⇒ PairsInF (xc_list P (Q :: Qs)) cx cz (acomp R1 R2)`；`IPXComp.xc_pinf`：两段各自的 `PairsInF` 共享中间内容映射 `cy` 且中间内容存在时得到 `PairsInVia` 与上式；`IPXComp.xc_via_seq`：再接 `xc_list_sound` 到 `Conforms (xc_seqs …)`。

### 4.1 精度说明（精确 → 抽象，以及精确与实际中间内容）

- 本轮的「精确组合」是 IP-IV-C 的**层次 (2)**：存在一组中间请求使每一跳都 `Conforms`。它比层次 (1)（`Conforms (seq …)`）严格精确（`IPXComp.xc_strict`），比层次 (3)（以实际中间内容映射的位置为见证）严格粗（`IPMultiBridge.level2_not_level3`、`IPSeqRIComp.mcomp_not_via`）。
- 联合执行上：`XEConf` 的中间请求来自模型自己的跳关系（`NgxPolicy`、`MidR`、`fwd`、后端读出），`SDTransMulti.path_sem` 的证明里它们就是中间跳实际写出、实际读到的内容；但主线陈述（`E2E3` 中的 `SemFull … (RelN …)`）只保留存在量词，本轮没有把位置层的 `PairsInVia` 在 HTTP 执行上陈述出来（第 10.3 节开放项 1）。
- 对成帧而言层次 (2) 已经足够：`FrameOK c` 只依赖最后两跳的某个中间请求的 `Conforms`，与中间请求是否是位置上的实际内容无关。

## 5. IP114：保守性与严格性

```
xc_list_sound P Ps a c : xc_list P Ps a c -> Conforms (xc_seqs P Ps) a c
xc_chain_sound hostv P2 P3 r c : xc_chain hostv P2 P3 r c -> Conforms (chain_spec hostv P2 P3) r c
xeconf_econf Dec hostv P2 P3 e c : XEConf Dec hostv P2 P3 e c -> EConf Dec (chain_spec hostv P2 P3) e c
xc_strict :
  Conforms (chain_spec hv (ngx_spec hv') sim_spec) rE cE /\ ~ xc_chain hv (ngx_spec hv') sim_spec rE cE /\
  ~ (forall h h' r c, Conforms (chain_spec h (ngx_spec h') sim_spec) r c -> xc_chain h (ngx_spec h') sim_spec r c)
```

- 一般 n 跳的保守性对任意 `HopSpec` 列表成立，无前提（`IPXComp.xc_list_sound_gen` 是归纳引理）。
- 严格性的证明不是计算 `xc_chain` 的否定，而是经成帧不变量：若 `rE`、`cE` 在精确组合中，则 `FrameOK cE`（`IPXComp.frm_xc_ngx`），而 `cE` 有 `content-length: 2`、空正文（`IPXComp.cE_not_frame`）。
- 策略层：`IPXUnify.ipu_pol_strict`：对解码器 `fun _ r => r = rE`，`EConf … tt cE` 成立而 `XEConf … tt cE` 不成立。

## 6. IP115：成帧不变量

```
FrameOK c :=
  (fnorm (field_values s_transfer_encoding (req_fields c)) = fnorm [s_chunked] /\
   field_values s_content_length (req_fields c) = []) \/
  (field_values s_transfer_encoding (req_fields c) = [] /\
   fnorm (field_values s_content_length (req_fields c)) = fnorm [H1Ser.dec (length (req_body c))])
```

与 IP-V-B 的 `NgxFinal` 的成帧形状相比，`FrameOK` 把「某个十进制数」换成「最终正文长度」。

| 结论 | 定理 | 前提 |
| --- | --- | --- |
| nginx 单跳建立 `FrameOK` | `IPXComp.frm_ngx` | 无 |
| `Preserve k` 保持 `FrameOK` | `IPXComp.frm_preserve` | `k` 保留 `transfer-encoding` 与 `content-length` |
| `mid_spec`、`sim_spec` 保持 `FrameOK` | `IPXComp.frm_mid`、`IPXComp.frm_sim` | 无（保留全部名字） |
| 精确组合末端 `FrameOK` | `IPXComp.frm_xc` | `P2` 建立 `FrameOK` 或保留两个名字；`P3` 保留两个名字 |
| 具体 nginx 组合 | `IPXComp.frm_xc_ngx` | 无 |
| 组合规约不给出 | `IPXComp.frm_chain_gap` | — |
| `P2` 前提不可去掉 | `IPXComp.frm_needs_p2`：`P2 = drop_spec`（保留 `ngx_kept`、授权一切）时精确组合到达 `cE` | — |
| `P3` 前提不可去掉 | `IPXComp.frm_needs_p3`：`P3 = drop_spec` 时同样 | — |
| 非空 | `IPXComp.xc_witness`：`rin`、`cfin` 在精确组合中，`FrameOK cfin`、`NgxFinal hv' cfin`；中间经过读方实际接受的写出 `w0` | 无 |

`frm_xc` 的第二种情形（`P2` 保留两个名字）说明：第一跳 nginx 建立的成帧可以一路传到末端，只要后面每一跳都保留这两个名字（`mid_spec` 保留一切）。具体组合用的是第一种情形（第三跳 nginx 重新生成成帧）。

**已证与未决。**

| 性质 | 状态 |
| --- | --- |
| 精确组合（任意满足前提的 `P2`、`P3`）末端 `FrameOK` | 已证 |
| 主线 H2/H3 联合执行，具体规约，每个最终提交 `FrameOK` | **已证，无新增假设**（`IPXJoint.fsx_h2`、`IPXJoint.fsx_h3`） |
| 主线联合执行，一般 `P2`、`P3s` | 在第 6 节前提下已证（`IPXJoint.fsx_h2_gen`、`IPXJoint.fsx_h3_gen`）；前提不可去掉 |
| 主线前提 `HF`、`HR3` 本身 | 不是本轮义务：它们是主线定理的模型前提；在 SD140 具体执行上由 `SDChainInt.hf_ngx_spec`（经 `fwd_of_policy`）与 `SDChainInt.hr3_sim_spec` 解除 |
| 抽象策略 `EConf (chain_spec …)` 给出成帧 | 不成立（`IPXComp.frm_chain_gap`），这是规约精度的事实，不是待证义务 |

没有剩下的命名义务：联合执行上的成帧一致性不是条件性结论。

## 7. IP116、IP117：联合执行上的字段与成帧

`IPXJoint.fsx_h2`（section 前提与 `IPFieldChain.fsem_h2` 逐字相同：主线 `h2_joint_chain_integrity` 的全部前提，`HF : ∀ q, Conforms (ngx_spec hostv') q (cv3 (fwd q))`，`HR3 : ∀ c w, P3 w → R3 c (view3 w) → Conforms sim_spec (cv3 w) c`）：

```
fsx_h2 K h : ReachH _ (k0 hj (hinit hp)) KS K h -> rt_ok (h_ws (fst K)) ->
  exists t3, Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
    let S := fst K in let B2 := hop2 wb3 me3 (snd K) t3 in
    let s := srcN (src3 (srcw (h_ws S)) (srcw (s_fwd _ _ _ (snd K))))
                  (fun _ => idown (length (s_got _ _ _ (h_s2 S)))) 1 in
    let Y := s_got _ _ _ (snd K) in
    forall j c, nth_error Y j = Some c ->
      exists i e x, OriginP B2 s i j /\ ca2 S i = Some e /\ Dec2 e x /\
        oeq obs_method x c /\ oeq obs_target x c /\ oeq obs_body x c /\
        (forall nm, ngx_kept nm = true -> oeq (obs_fname nm) x c) /\
        auth (chain_spec hostv (ngx_spec hostv') sim_spec) x c /\ NgxFinal hostv' c /\
        xc_chain hostv (ngx_spec hostv') sim_spec x c /\ FrameOK c /\
        (forall i', OriginP B2 s i' j -> i' = i) /\
        (forall j' c', nth_error Y j' = Some c' -> OriginP B2 s i j' -> j' = j) /\
        (forall x', Dec2 e x' -> x' = x)
```

`IPXJoint.fsx_h3`：同形（`g3`/`J3TS`/`gs2`/`gw`/`ca3`/`Dec3 reject`）。相对 `fsem_h2` 新增的两个合取项 `xc_chain … x c` 与 `FrameOK c` 关于同一个 `i`、`e`、`x`。

证明路线：`IPXJoint.xj_h2_chain`（精确策略的 `ChainIntegrity3`）→ `IPXJoint.xj_h2_sound`（同一 `t3` 上的 `LinearSound`、唯一见证 `IPXJoint.uni_witness`、解码唯一 `IPH23Bridge.dec2_fun`）→ 每个提交上 `IPXComp.xc_chain_sound` + `IPFieldChain.fsem_one`（字段、授权、`NgxFinal`）+ `IPXComp.frm_xc_ngx`（成帧）。

`IPXJoint.fsx_h2_gen`、`IPXJoint.fsx_h3_gen`：任意 `P2`、`P3s`，在 `frm_xc` 的两个前提下，同一共享见证上的方法、目标、正文、保持集合之交上的字段、精确组合与 `FrameOK`。

## 8. IP118：各类保证之间的关系

| 关系 | 定理 | 说明 |
| --- | --- | --- |
| `XEConf` ⊆ `EConf (chain_spec …)` ⊆ `EPol Dec ngx_kept` | `IPXUnify.ipu_pol_chain`（经 `IPXComp.xeconf_econf`、`SDChainInt.econf_epol`） | 精确授权 ⇒ 抽象授权 ⇒ 保持集合上的意图保持 |
| `XEConf` ⇒ 同一解码上的字段观察、`NgxFinal`、`FrameOK` | `IPXUnify.ipu_pol_chain` | 具体规约 |
| `EConf` ⇒ 字段观察、`NgxFinal`（无 `FrameOK`） | `IPXUnify.ipu_pol_chain`（`IPFieldAudit.ngxa_final`） | 同上 |
| `EConf` ⇏ `XEConf` | `IPXUnify.ipu_pol_strict` | 缺口对 |
| `LinearSound XEConf` ⇒ `LinearSound EConf` ⇒ `LinearSound EPol`，且最终数 ≤ 源数 | `IPXUnify.ipu_lsound_chain`（`IPLinear.linear_qmono`、`IPLinear.linear_le`） | 来源单射对策略单调 |
| `RequestIntegrity` ⇒ `LinearSound`（实际归属上） | `IPH23Bridge.ri_lsound` | 表示条件与长度上界 |
| `ChainIntegrity3` ⇔ 三跳边界 ∧ `LinearSound` ∧ 迹性质 | `IPXUnify.ipu_local_e2e`（第三项，即 `IPH23Bridge.cilin_iff`） | `WellAnchored` 与长度相等 |
| 端到端 `RequestIntegrity` ⇏ 逐跳边界完整性 | `IPXUnify.ipu_local_e2e`（第一项，即 `SDChainInt.e2e_not_local`） | — |
| 逐跳边界完整性 ⇏ 端到端 `RequestIntegrity` | `IPXUnify.ipu_local_e2e`（第二项，即 `SDChainInt.local_not_e2e`） | — |
| `ChainIntegrity3` 对策略单调 | `IPXJoint.ci_pol_mono` | 只有 `CommitSemIntegrity` 依赖策略 |

**诚实说明。** `IPXUnify.ipu_local_e2e` 与 `IPXUnify.ipu_lsound_chain` 是已有定理的汇总，没有新内容；`IPXUnify.ipu_pol_chain` 的新内容只有 `FrameOK` 一项。字段观察不是请求完整性的组成部分，而是它的策略子句在具体规约下的读法（第 9 节图中的说明）。

## 9. IP119：统一定理

`IPXUnify.ipu_h2`（前提同 `fsx_h2`），在同一组 `hx t1 t3` 上，记 `XP := XEConf Dec2 hostv (ngx_spec hostv') sim_spec`、`AP := EConf Dec2 (chain_spec hostv (ngx_spec hostv') sim_spec)`：

```
(forall k, k <= 2 -> HopSI (H3f A B1 B2 k) /\ Exclusive (hr (H3f A B1 B2 k))) /\
RequestIntegrity A B2 s (ca2 S) (nth_error Y) XP /\
ChainIntegrity3 A B1 B2 s (ca2 S) (nth_error Y) XP tr /\ ChainIntegrity3 A B1 B2 s (ca2 S) (nth_error Y) AP tr /\
(forall i j, OriginP B2 s i j <-> acomp (OriginP B1 s0) (OriginP B2 s1) i j) /\
LinearSound XP (h_log S) Y (OriginP B2 s) /\ LinearSound AP (h_log S) Y (OriginP B2 s) /\
forall j c, nth_error Y j = Some c ->
  exists i e x, OriginP B2 s i j /\ ca2 S i = Some e /\ Dec2 e x /\
    xc_chain hostv (ngx_spec hostv') sim_spec x c /\ Conforms (chain_spec hostv (ngx_spec hostv') sim_spec) x c /\
    oeq (obs_O ngx_kept) x c /\ NgxFinal hostv' c /\ FrameOK c /\
    (i 唯一) /\ (i 不被其他提交复用) /\ (x 唯一)
```

`IPXUnify.ipu_h3` 同形。第四个合取项正是主线 `SDChainInt.h2_joint_chain_integrity` 的结论（同一组 `hx t1 t3`），所以这条定理同时是主线定理的加强与 IP-V 三层结论的合并。

非空：`IPXUnify.ipu_h2_nonempty`、`IPXUnify.ipu_h3_nonempty`：SD140 的两个具体联合执行上，后端两条提交都满足 `OriginP`、源条目、解码、精确组合、字段观察、`NgxFinal`、`FrameOK`，来源 `i0 ≠ i1`。

### 9.1 结构图（每条边的定理）

```mermaid
flowchart TD
    A["HTTP 联合执行模型"] -->|"SDTransH23.h2_joint_e2e；ipu_h2 第 1 项（SDChainInt.chain_local）"| B["逐跳完整性"]
    A -->|"IPH23Bridge.originp_chain2（ipu_h2 第 5 项）；xc_model_conforms 的中间请求（RelN，SDTransMulti.path_sem）"| C["实际归属与中间内容"]
    B --> D["精确组合语义 XEConf"]
    C -->|"IPXJoint.xj_h2_chain / xj_h3_chain（经 IPXComp.xc_model_conforms）"| D
    D -->|"IPXComp.xc_chain_sound、IPXComp.xeconf_econf、IPXJoint.ci_pol_mono；精度：IPXComp.xc_strict"| E["组合策略满足 Conforms chain_spec"]
    D -->|"IPH23Bridge.ri_lsound / cilin_sound（xj_h2_sound）；IPXUnify.ipu_lsound_chain"| F["资源敏感意图保持 LinearSound"]
    D -->|"IPXJoint.fsx_h2 / fsx_h3；IPXComp.frm_xc_ngx；IPFieldAudit.ngxa_conf_final"| G["HTTP 字段语义保证（含 FrameOK）"]
    F -->|"IPH23Bridge.cilin_iff（另需逐跳完整性与迹性质）"| H["请求完整性 ChainIntegrity3"]
    E -->|"IPXJoint.ci_pol_mono（XP ⇒ AP）"| H
    G -.->|"不是蕴含：G 是 H 的策略子句在具体规约下的读法（IPXUnify.ipu_pol_chain）"| H
```

说明：

- B、C → D：联合执行的边界完整性（B）本身不推出精确组合；D 来自主线证明中的语义部分（`E2E3` 的 `SemFull`，即 C 中的中间请求）与逐跳 `Conforms`。图中 B → D 的边表示二者在 `xj_h2_chain` 中同时出现，不是单独蕴含。
- D → E 是保守性，严格（`IPXComp.xc_strict`）：精确到抽象丢失中间请求的 `Preserve`，具体后果是 `FrameOK`（`IPXComp.frm_chain_gap`）。
- F → H 需要逐跳边界完整性与迹性质（`cilin_iff` 的另外两个合取项）；单独的 `LinearSound` 不给出 `ChainIntegrity3`（`IPXUnify.ipu_local_e2e`）。
- G → H 不是蕴含方向：统一定理 `ipu_h2` 同时陈述 G 与 H，G 由 H 的策略子句推出。

## 10. IP120：假设审计、证明范围与闭合评估

### 10.1 证明范围表

| 结论 | 层次 | 范围 | 定理 |
| --- | --- | --- | --- |
| 精确组合 ⇒ 组合规约（n 跳） | 抽象规约 | 任意 `HopSpec` | `IPXComp.xc_list_sound` |
| 组合规约 ⇏ 精确组合 | 具体见证 | nginx 组合 | `IPXComp.xc_strict` |
| 成帧在单跳、精确组合上成立，在组合规约上不成立 | 规约 | 具体与一般规约 | `IPXComp.ipu_levels`、`IPXComp.frm_xc`、`IPXComp.frm_chain_gap` |
| 主线联合执行满足精确策略 | 联合执行模型 | H2、H3，任意 `P2`、`P3s` | `IPXJoint.xj_h2_chain`、`IPXJoint.xj_h3_chain` |
| 主线联合执行上的成帧 | 联合执行模型 | 具体规约（无附加前提）；一般规约（成帧名字前提） | `IPXJoint.fsx_h2`、`IPXJoint.fsx_h3`、`IPXJoint.fsx_h2_gen`、`IPXJoint.fsx_h3_gen` |
| 统一定理 | 联合执行模型 | 具体规约 | `IPXUnify.ipu_h2`、`IPXUnify.ipu_h3` |
| 非空 | 具体执行 | SD140 两个执行 | `IPXUnify.ipu_h2_nonempty`、`IPXUnify.ipu_h3_nonempty` |
| 真实实现 | — | **不在范围** | — |

### 10.2 假设审计

| 前提 | 出现在 | 能否去掉 | 依据 |
| --- | --- | --- | --- |
| `P2` 建立 `FrameOK` 或保留两个成帧名字 | `IPXComp.frm_xc`、`IPXJoint.fsx_h2_gen`/`fsx_h3_gen` | 否 | `IPXComp.frm_needs_p2` |
| `P3` 保留两个成帧名字 | 同上 | 否 | `IPXComp.frm_needs_p3` |
| 中间内容存在 | `IPXComp.xc_pinf` | 否（与 `IPSeqRIComp.pinf_via` 相同） | `IPAttrComp.acomp_exists_needs_bound`（IP-IV-C） |
| 主线 `HF`、`HR3` | `IPXJoint.xj_h2_chain` 等 | 不讨论：主线前提逐字保留 | 具体执行上由 `SDChainInt.hf_ngx_spec`、`SDChainInt.hr3_sim_spec` 解除（`IPXUnify.ipu_h2_nonempty`） |
| 主线其他前提（`faithful_tr`、`accept_stable`、`MsgFaithful` 等） | 同上 | 不讨论 | 同上（`IPFieldChain.fsem_h2_nonempty` 同样的实例化） |
| `WellAnchored`、长度相等 | `IPH23Bridge.cilin_iff`（经 `IPXUnify.ipu_local_e2e`） | 否 | `IPInstance9.ri_linear_needs_wa`、`IPInstance9.ri_linear_needs_lx` |
| `AFixes` | 不再需要 | — | 联合执行直接给出层次 (2)，不经 `IPMultiBridge.seq_level2_fixed` |

本轮没有添加任何未证明的假设，也没有修改任何冻结定义。

### 10.3 哪些结论接近定义

接近定义：`IPXComp.xc_chain_spec_eq`（`reflexivity`）、`IPXComp.xc_chain_iff`（存在量词重排）、`IPXComp.xc_via`（`IPSeqRIComp.via_mcomp` 的实例）、`IPXComp.xeconf_econf`、`IPXJoint.ci_pol_mono`、`IPXJoint.xj_one`、`IPXUnify.ipu_local_e2e`、`IPXUnify.ipu_lsound_chain`（已有定理的汇总）。`IPXJoint.xj_h2_chain`、`IPXJoint.xj_h3_chain` 是主线证明换掉最后一步，证明本身没有新思想；它的内容在于**说明主线证明已经蕴含更强的策略**。

有独立内容的部分：`IPXComp.xc_model_conforms`（中间请求的显式构造与 `mid_spec` 的 `Preserve`）、`IPXComp.xc_list_sound`（n 跳保守性）、`IPXComp.frm_preserve`/`IPXComp.frm_xc` 与它们的两个反例、`IPXComp.xc_strict`（经不变量的严格性）、`IPXJoint.fsx_h2`/`fsx_h3`（在同一见证上合并精确组合、成帧与 IP-V 的全部结论）、`IPXUnify.ipu_h2`/`ipu_h3` 与非空实例。

### 10.4 依赖

```
IPXComp:  xc_list_sound ← xc_list_sound_gen ← SDAudit.conforms_seq
          xc_model_conforms ← SDAudit.ngx_conforms, SDSemPolicy.trim_preserve, sim_preserve, preserve_trans
          xc_via / xc_pinf ← IPSeqRIComp.via_mcomp, pinf_via
          frm_ngx ← IPFieldAudit.ngxa_cl_consistent;  frm_xc ← frm_preserve, frm_mid, frm_ngx, xc_chain_iff
          xc_strict, frm_chain_gap ← IPFieldAudit.ngxa_framing_gap, frm_xc_ngx, cE_not_frame（计算）
          xc_witness, frm_needs_p2/p3 ← hop1_w0（IPFieldAudit.ngxa_hop_witness）、hop2_w0（mida_conforms）、
                                        hop3_w0（w0_full_ws, pres_hidden）
IPXJoint: xj_h2_chain / xj_h3_chain ← 主线 h2_joint_e2e / h3_joint_e2e, h1_bridge, h1_read_bridge,
                                      SDSemPolicy.commit_integrity, xc_model_conforms
          xj_h2_sound / xj_h3_sound ← xj_*_chain, ci_pol_mono, IPH23Bridge.cilin_sound, originp_chain2, hop2_len,
                                      uni_witness（ri_lsound, ri_ounique, ri_oexcl）, dec2_fun / dec3_fun
          fsx_* ← xj_*_sound, IPFieldChain.fsem_one, IPFieldAudit.ngxa_final_gen, frm_xc / frm_xc_ngx
IPXUnify: ipu_h2 / ipu_h3 ← xj_*_sound, SDChainInt.chain_local, chain_e2e, ngxa_conf_final, frm_xc_ngx
          ipu_h*_nonempty ← IPH23Instance.h2lin_nonempty / h3lin_nonempty, fsx_h2 / fsx_h3,
                            SDChainInt.hf_ngx_spec, SDChainInt.hr3_sim_spec
```

### 10.5 闭合评估

**已闭合。**

1. IP-V-B 的成帧缺口：已定位为 `seq` 的规约精度问题，主线联合执行上的成帧一致性已无条件证明（在主线已有前提下）。
2. 单跳、组合规约、精确组合、联合执行四种保证的关系：每条蕴含与严格性都有定理或反例（第 3、5、8 节）。
3. IP 与主线的统一：`IPXUnify.ipu_h2`、`IPXUnify.ipu_h3` 把边界完整性、请求完整性、`ChainIntegrity3`（两种策略）、实际归属、`LinearSound`、字段语义与成帧放在同一组见证上，并有非空实例。
4. IP-I 到 IP-V 的抽象理论在具体协议上的落点：观察者（IP-I/II）→ 字段观察者；授权改写（IP-III）→ `HopSpec` 与 `AFixes` 判定；多消息身份与资源匹配（IP-IV）→ `OriginP` 与 `LinearSound`；精确组合（IP-IV-C 层次 (2)）→ `XEConf`。

**仍开放（不阻碍闭合，作为显式开放问题登记）。**

1. 层次 (3) 在 HTTP 执行上：把 `XEConf` 的中间请求陈述为中间跳内容映射在实际位置上的值（`PairsInVia` 形式）。需要把 `SDTransMulti.path_sem` 的证明内容提升到陈述中；成帧不需要它。
2. 逐段 `LinearSound` 经 `IPMultiBridge.chain_ri`、`IPLinearComp.linear_N` 重新组合出 `IPH23Bridge.h2lin_sound`（目前端到端结论由主线直接给出）。
3. `mid_spec` 固定原始值的充分条件（[`ip-v11.md`](ip-v11.md) 第 11.5 节第 2 项）；伪首部与 `host` 的对应；解码器正确性（RFC 9113/9114）。
4. 锚点作为意图分量的无条件统一、Hall 判据、`FCompleteEq` 的结构刻画（[`ip-v9.md`](ip-v9.md) 第 15 节、[`ip-v10.md`](ip-v10.md) 第 14 节）。
5. 其他前端与代理实现的同一实例化。

**建议。** 进入 IP-VI-B：只做理论总结与冻结，不再开启新的研究方向。总结应包括 IP01–IP120 的定理地图、各阶段的精度层次（关系 / 序列 / 三元归属 / 资源匹配 / 规约层次 (1)(2)(3)）、全部「接近定义」结论的清单与上面的开放问题登记。开放项 1 若要处理，属于主线 SD 的陈述加强，建议在主线而不是 IP 分支中进行。

### 10.6 阶段总结

| 阶段 | 内容 | 状态 |
| --- | --- | --- |
| IP-I | 抽象意图保持 | ✅ |
| IP-II | 观察者组合与有限族刻画 | ✅ |
| IP-III | 非对称保持与授权改写 | ✅ |
| IP-IV | 多消息身份与请求完整性统一 | ✅ |
| IP-V-A | H2/H3 联合执行实例化 | ✅ |
| IP-V-B | HTTP 字段语义与授权策略审计 | ✅ |
| IP-VI-A | 精确组合与联合执行统一 | ✅（本轮） |
| IP-VI-B | 理论总结与冻结 | 下一轮 |
