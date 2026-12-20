# 意图保持（IP）：第五阶段 B 报告（IP101–IP110）：HTTP 字段语义与授权策略审计

> **IP v1.0 — Frozen**（IP-VI-B）：本报告是冻结基线的一部分，原文保留；总结、信息损失表、假设审计与开放问题登记见 [`intent-preservation-summary.md`](intent-preservation-summary.md)。

问题：IP-V-A 证明了主线 H2/H3→H1 联合执行上的 `LinearSound (EConf Dec (chain_spec hostv P2 P3s))`（`IPH23Bridge.h2lin_sound`、`IPH23Bridge.h3lin_sound`）。这条定理到底保证了多少用户关心的 HTTP 语义？每一项保证依赖哪个策略、哪个假设？哪些性质根本没有被建模？

回答（限定在形式化模型与明确前提之内）：

- **`Preserve k` 恰是四类投影观察者的联合等价（目标 A）。** 方法、请求目标、正文三个投影，加上对每个 `k nm = true` 的字段名 `nm`，该名字的规范化值序列 `fnorm (field_values nm fields)` 这一投影：`Preserve k a b ⇔ oeq obs_method a b ∧ oeq obs_target a b ∧ oeq obs_body a b ∧ ∀ nm, k nm = true → oeq (obs_fname nm) a b`（`IPFieldObs.fobs_preserve_split`、`IPFieldObs.fobs_preserve_iff`）。观察者都是单个投影的核（`IPIntent.obs_ker`），不是由 `Preserve` 定义的；证明是展开加对称性，**接近定义**（第 4 节）。字段名空间是 `bytes`，无限：字段部分用按名字索引的交 `obs_imeet`，不假设有限；对 `kall` 没有任何有限名字表能代替它（`IPFieldObs.fobs_not_finite`），只有保持集合是有限表时才回到 IP-II 的有限族（`IPFieldObs.fobs_finite_meets`）。
- **`Preserve` 不看什么，有 Rocq 见证。** 版本、尾部字段、不同名字之间的顺序、字段名大小写、值两端的 OWS 与值内的 SP 串，以及保持集合以外的字段，都不被 `Preserve kall` 观察（`IPFieldObs.fobs_blind_version`、`IPFieldObs.fobs_blind_trailers`、`IPFieldObs.fobs_blind_order`、`IPFieldObs.fobs_blind_case`、`IPFieldObs.fobs_blind_ows`、`SDAudit.sim_not_raw`、`IPFieldAudit.ngxa_hop_witness`）。反方向它又“过观察”：一行 `x: 1, 2` 与两行 `x: 1`、`x: 2` 的列表元素相同，`Preserve` 区分它们（`IPFieldObs.fobs_lines_seen`）。
- **`req_sim` 是另一个投影的核。** `req_sim a c ⇔ sview a = sview c`，`sview` 是（方法、目标、版本、按原样名字且值压缩 SP 串的有序字段表、正文、同样处理的尾部字段）（`IPFieldObs.fobs_sim_ker`）；它严格细于 `obs_O kall`（`IPFieldObs.fobs_sim_finer`、`IPFieldObs.fobs_sim_strict`）。
- **`AFixes` 判定。** `sim_spec`、`mid_spec` 的授权关系固定 `obs_O kall`、版本与规范化尾部字段，所以对它们 `Conforms` 就是 `auth`（`IPFieldAudit.sima_fixes`、`IPFieldAudit.mida_fixes`、`IPFieldAudit.mida_conforms`、`IPFieldAudit.sima_conforms`）；二者都不固定原始字段表（`IPFieldAudit.sima_not_raw`、`IPFieldAudit.mida_not_raw`）。`ngx_spec` 的 `NgxAuth` 什么都不固定（方法、目标、正文、版本、尾部字段、保持集合中的字段都可以变），它对输入只读正文长度（`IPFieldAudit.ngxa_not_fixes`、`IPFieldAudit.ngxa_auth_input`）；缺失的条件恰好是 `Preserve ngx_kept` 这一合取项（`IPFieldAudit.ngxa_guar`）。组合策略 `chain_spec` 的授权关系同样不固定保持集合（`IPFieldAudit.chain_not_fixes`）。
- **具体 nginx 组合策略下的最终字段保证。** 对 `chain_spec hostv (ngx_spec hostv') sim_spec`：保持集合恰为 `ngx_kept`（`IPFieldAudit.ngxa_chain_keep`）；`Conforms` 给出 `obs_O ngx_kept` 等价与 `NgxFinal hostv' c`：版本 `(1,1)`、`host` 在 `fnorm` 下等于 `[hostv']`、成帧形状（`chunked` 且无 `content-length`，或无 `transfer-encoding` 且 `content-length` 是某个十进制数）、六个被移除名字不出现、无尾部字段（`IPFieldAudit.ngxa_conf_final`，复用 `SDChainInt.chain_final_auth`）。两个下游规约都不可替换（`IPFieldAudit.ngxa_needs_p2`、`IPFieldAudit.ngxa_needs_p3`）。
- **一个新发现：组合策略不保证成帧与正文一致。** 单个 nginx 跳的 `Conforms` 给出 `content-length` = 最终正文长度（`IPFieldAudit.ngxa_cl_consistent`）；但 `chain_spec` 的组合授权允许 `content-length: 2` 而最终正文为空（`IPFieldAudit.ngxa_framing_gap`，见证经过一个 HTTP/1.1 读方实际接受的 `qwrite`）。原因是 `seq` 丢掉了中间请求的 `Preserve`（`IPAuthBridge.seq_not_chain` 的具体实例）。这是对 `chain_spec` 这一策略的结论，不是关于主线实际执行的反例。
- **共享见证下的联合字段保证（目标 B）。** 在主线 `h2_joint_chain_integrity`、`h3_joint_chain_integrity` 的全部前提下，中间方规约取 `ngx_spec hostv'`、后端取 `sim_spec`，后端每个提交 `c`（位置 `j`）都有**同一组** `i e r`：实际归属 `OriginP B2 s i j`、源条目 `ca2 S i = Some e`、解码 `Dec2 e r`，`r` 与 `c` 在方法、目标、正文与每个 `ngx_kept` 名字的规范化值上一致，`auth (chain_spec …) r c`，`NgxFinal hostv' c`，并且 `i`、`r` 唯一、`i` 不被其他提交复用（`IPFieldChain.fsem_h2`、`IPFieldChain.fsem_h3`）。两个 SD140 具体执行上两条后端提交都满足全部结论，来自两个不同的源位置（`IPFieldChain.fsem_h2_nonempty`、`IPFieldChain.fsem_h3_nonempty`）。

新文件 `theories/IPFieldObs.v`、`theories/IPFieldAudit.v`、`theories/IPFieldChain.v` 都是桥接文件，已加入 `scripts/check-ip.sh` 的白名单。**SD 文件、主线文件与已有 IP 文件未修改。**

## 0. 结论摘要

| 问题 | 回答 | 定理 | 前提 |
| --- | --- | --- | --- |
| `Preserve k` 是哪些观察者的联合等价 | 方法、目标、正文、每个保留名字的规范化值；恰好如此 | `IPFieldObs.fobs_preserve_split`、`IPFieldObs.fobs_preserve_iff`、`IPFieldObs.fobs_same`、`IPFieldObs.fobs_ieq` | 无 |
| 字段名族能否换成有限族 | 保留名字有限时能；`kall` 时不能 | `IPFieldObs.fobs_finite_meets`、`IPFieldObs.fobs_not_finite` | 有限支撑 |
| `Preserve` 不观察什么 | 版本、尾部、跨名顺序、名字大小写、OWS、SP 串、未保留字段 | `IPFieldObs.fobs_blind_version` 等（第 4 节） | 无 |
| `req_sim` 与规范化观察 | `req_sim` = `sview` 的核，严格细于 `obs_O kall` | `IPFieldObs.fobs_sim_ker`、`IPFieldObs.fobs_sim_finer`、`IPFieldObs.fobs_sim_strict` | 无 |
| `ngx_spec` 逐项保证 | 方法、目标、正文、`ngx_kept` 名字（规范化）保持；其余由 `NgxAuth` 约束 | `IPFieldAudit.ngxa_guar`、`IPFieldAudit.ngxa_fields`、`IPFieldAudit.ngxa_hidden_split` | 无 |
| `AFixes` | `sim_spec`、`mid_spec` 成立（规范化层）；`ngx_spec`、`chain_spec` 不成立 | 第 7 节 | 无 |
| 具体组合策略的最终字段 | `obs_O ngx_kept` ∧ `NgxFinal hostv'` | `IPFieldAudit.ngxa_conf_final`、`IPFieldAudit.ngxa_final` | `P2 = ngx_spec hostv'`、`P3s = sim_spec` |
| 成帧与最终正文一致 | 单跳成立；组合策略不保证 | `IPFieldAudit.ngxa_cl_consistent`、`IPFieldAudit.ngxa_framing_gap` | — |
| 共享见证的联合字段保证 | 成立，H2 与 H3 | `IPFieldChain.fsem_h2`、`IPFieldChain.fsem_h3` | 主线全部前提，`HF`、`HR3` 取具体规约 |
| 一般 `P2`、`P3s` | 只剩保持集合之交上的字段部分 | `IPFieldChain.fsem_h2_gen`、`IPFieldChain.fsem_h3_gen` | 主线全部前提 |
| 非空 | 两条后端提交，全部结论，两个不同来源 | `IPFieldChain.fsem_h2_nonempty`、`IPFieldChain.fsem_h3_nonempty` | 无（具体执行） |

## 1. 文件与检查

| 文件 | 类别 | 内容 |
| --- | --- | --- |
| `theories/IPFieldObs.v` | 桥接（导入 `Spec`、`SpRun`、`SDSemPolicy`、`SDAudit`） | IP102 观察者、IP103 目标 A、IP105 的 `req_sim` 刻画、IP109 中关于 `Preserve` 的见证 |
| `theories/IPFieldAudit.v` | 桥接（另导入 `NgxPolicy`、`H2Chain`、`NgxH2Pair`、`SDTransJoint`、`SDChainInt`） | IP104 `ngx_spec`、IP105 `mid_spec`/`sim_spec`、IP106 `AFixes`、IP107 最终保证、成帧缺口、IP110 两个下游规约的反例 |
| `theories/IPFieldChain.v` | 桥接（另导入 `IPH23Bridge`、`IPH23Instance`） | IP108 目标 B（H2、H3、一般规约）与两个非空实例 |

`scripts/check-ip.sh`：所有 IP 文件中的结论（共 1089 条，其中本阶段 74 条：`IPFieldObs` 26、`IPFieldAudit` 41、`IPFieldChain` 7——按脚本的计数方式，含辅助引理）在 `Print Assumptions` 下闭合；桥接白名单增加三个新文件；本文引用的名字都存在。无 `Admitted`、公理、`Parameter`，不用经典逻辑、函数外延、命题外延、证明无关。

## 2. IP101：对象的表达范围

| 对象 | 定义 | 能表达 | 不能表达 |
| --- | --- | --- | --- |
| `Spec.request` | 六个分量：`req_method`、`req_target`、`req_version`、`req_fields : list (bytes * bytes)`（按收到顺序，名字原样，值已去两端 OWS）、`req_body`（传输解码后的内容）、`req_trailers` | 方法、目标、版本、有序字段行、内容、有序尾部字段 | 伪首部（`:authority`、`:scheme`、`:path`、`:method`）没有分量；收到时的成帧、字段行的原始字节、HTTP/2/3 的帧与流不在其中 |
| `SDSemPolicy.fnorm` | `map sq (map trim vs)` | 值两端 OWS、值内 SP 串不计 | 不拆逗号列表、不改大小写、不改变同名值的顺序与行数 |
| `Spec.field_values nm fs` | 小写名等于 `nm` 的字段值，按顺序 | 名字大小写不敏感地查找**小写**名字 | 大写 `nm` 什么都查不到（`IPFieldObs.fobs_upper_degenerate`）；不同名字之间的相对顺序丢失 |
| `SDSemPolicy.Preserve k a c` | 方法、目标、正文相等，且 `k nm = true` 的名字 `fnorm (field_values nm …)` 相等 | 第 4 节的联合观察者 | 版本、尾部字段、未保留字段、原始表示、跨名顺序 |
| `SDAudit.PreserveRaw k` | 同上但不经 `fnorm` | 保留名字的原始值序列 | 同上（除原始值） |
| `SDAudit.HopSpec` | `keep : bytes → bool`、`auth : request → request → Prop` | 保持集合 + 任意授权关系 | `keep` 与 `auth` 之间没有任何一致性要求（`auth` 不必固定 `keep`，第 7 节） |
| `SDAudit.Conforms P a c` | `Preserve (keep P) a c ∧ auth P a c` | 「保持 ∧ 授权」（`IPAuthBridge.conforms_apres`） | — |
| `SDAudit.seq P Q` | 保持集合之交，授权的关系复合 | 两跳的过近似 | 中间请求的 `Preserve`（`IPAuthBridge.seq_not_chain`；本阶段的具体后果见第 8 节） |
| `SDChainInt.mid_spec` | 保持全部；`auth = MidR …`：`b` 是读方接受的写出的完整视图，`b'` 与其去 OWS 视图 `req_sim` | HTTP/1.1 读方的读出关系 | — |
| `SDAudit.sim_spec` | 保持全部；`auth = req_sim` | 值内 SP 串差异 | — |
| `SDAudit.ngx_spec hostv` | `keep = ngx_kept`；`auth = NgxAuth hostv` | 版本 `(1,1)`、`host = [hostv]`、成帧、移除、无尾部 | 第 5 节 |

## 3. IP102：观察者

每个观察者都是一个投影的核 `obs_ker f`（`oeq a b := f a = f b`），定义在 `theories/IPFieldObs.v`：

| 观察者 | 投影 |
| --- | --- |
| `IPFieldObs.obs_method` | `req_method` |
| `IPFieldObs.obs_target` | `req_target` |
| `IPFieldObs.obs_body` | `req_body` |
| `IPFieldObs.obs_version` | `req_version` |
| `IPFieldObs.obs_trailers` | `req_trailers`（原样） |
| `IPFieldObs.obs_trl` | 尾部字段的 `nview`（名字原样，值 `sq`） |
| `IPFieldObs.obs_fields` | `req_fields`（原样有序表） |
| `IPFieldObs.obs_fname` `nm` | `IPFieldObs.fobs_fv nm r = fnorm (field_values nm (req_fields r))` |
| `IPFieldObs.obs_fraw` `nm` | `field_values nm (req_fields r)` |
| `IPFieldObs.obs_sim` | `IPFieldObs.sview` |

组合：`IPFieldObs.obs_imeet P O`（`∀ j, P j → oeq (O j) a b`，任意索引类型）、`IPFieldObs.obs_kfields k = obs_imeet (λ nm, k nm = true) obs_fname`、`IPFieldObs.obs_O k = obs_meets [obs_method; obs_target; obs_body; obs_kfields k]`。`obs_imeet` 只是一个定义和它的展开引理，不是无限观察者族的一般理论（本轮不做）。

## 4. IP103：目标 A

```
fobs_preserve_split k a b :
  Preserve k a b <->
  oeq obs_method a b /\ oeq obs_target a b /\ oeq obs_body a b /\
  forall nm, k nm = true -> oeq (obs_fname nm) a b
fobs_preserve_iff k a b : Preserve k a b <-> oeq (obs_O k) a b
```

`IPFieldObs.fobs_same`：`obs_O k` 与 `IPBridge.obs_preserve k` 互相精化；`IPFieldObs.fobs_ieq`：`Preserve k a c ⇔ IEq sreq sreq (obs_O k) a c`。`IPFieldObs.fobs_raw_split` 是 `PreserveRaw` 的同形结论（`obs_fraw`）；`IPFieldObs.fobs_fraw_fname`：逐名原始相等精化逐名规范化相等。

**诚实说明：这是接近定义的结论。** `Preserve` 本来就写成四个合取项，证明只是展开与等式对称（`Preserve` 写 `c = a`，核写 `a = c`）。它的价值在于：观察者是独立给出的单个投影，等价说明 `Preserve` 恰好是它们的交、**不多看任何东西**，从而第 4.2 节的「看不到」清单是完整的分量清单。

### 4.1 无限名字空间

- `IPFieldObs.fobs_finite_meets`：若 `k nm = true ⇔ In nm L`，则 `obs_kfields k` 与有限族 `obs_meets (map obs_fname L)` 等价；此时 IP-II 的有限族结论（如 `IPAuth.afixes_meets`）直接适用。
- `IPFieldObs.fobs_not_finite`：对任意有限名字表 `L`，存在 `a b` 在 `L` 中每个名字上 `obs_fname` 一致而 `obs_kfields kall` 不一致（新名字取比 `L` 中所有名字都长的 `aaa…a`）。所以 `Preserve kall` 不是任何有限 `obs_fname` 族的交；我们没有引入有限性假设。
- 退化：`IPFieldObs.fobs_upper_degenerate`：名字含大写字母（如 `X`）时 `obs_fname` 恒等（全关系），因为 `field_values` 只用小写名比较。`keep` 选中这样的名字等于什么也没保留。

### 4.2 `Preserve` 看不到的分量（见证都满足最细的 `Preserve kall`）

| 分量 | 见证 |
| --- | --- |
| 版本 | `IPFieldObs.fobs_blind_version`：`(2,0)` 与 `(1,1)` |
| 尾部字段（原样与规范化） | `IPFieldObs.fobs_blind_trailers` |
| 不同名字之间的顺序 | `IPFieldObs.fobs_blind_order`（也不是 `req_sim`） |
| 字段名大小写 | `IPFieldObs.fobs_blind_case`（`X` 与 `x`；也不是 `req_sim`） |
| 值两端 OWS | `IPFieldObs.fobs_blind_ows`（不是 `PreserveRaw`，也不是 `req_sim`） |
| 值内 SP 串 | `SDAudit.sim_not_raw`（主线已有） |
| 保持集合之外的字段 | `IPFieldAudit.ngxa_hop_witness`（`host`、`connection` 在 `ngx_kept` 之外） |

过观察：`IPFieldObs.fobs_lines_seen`：`list_elems` 相同的单行 `1, 2` 与两行 `1`、`2` 不满足 `Preserve kall`。所以 `Preserve` 既不是原始表示的保持，也不是列表语义的保持，而是「按小写名、按行、去 OWS 与 SP 串」这一具体规范化。

## 5. IP104：`ngx_spec` 逐项审计

- `IPFieldAudit.ngxa_hidden_iff`：`ngx_kept nm = false ⇔ In nm ngx_req_hidden`。
- `IPFieldAudit.ngxa_hidden_split`：`ngx_req_hidden` = 六个移除名字 `ngx_removed`（`connection`、`proxy-connection`、`te`、`keep-alive`、`expect`、`upgrade`）∪ 三个重新生成的名字（`host`、`content-length`、`transfer-encoding`）。
- `IPFieldAudit.ngxa_guar`：`Conforms (ngx_spec hostv) a c ⇔ oeq (obs_O ngx_kept) a c ∧ NgxAuth hostv a c`；`IPFieldAudit.ngxa_fields` 是逐项展开。

| 字段/分量 | 保证 | 来源 |
| --- | --- | --- |
| 方法、目标、正文 | 原始相等 | `keep`（`Preserve`） |
| `ngx_kept` 中的名字 | 规范化相等（`HopSpec` 层）；nginx 实际策略 `NgxPolicy` 给出原始相等（`IPFieldAudit.ngxa_policy_raw`，经 `SDAudit.ngx_raw`） | `keep` |
| `host` | 授权改写：输出恰为 `[hostv]`，与输入无关 | `NgxAuth` |
| `content-length`/`transfer-encoding` | 授权改写：`chunked` 且无 CL，或无 TE 且 CL = 输入正文长度；与输出正文一致（`IPFieldAudit.ngxa_cl_consistent`，因为正文被保持） | `NgxAuth` + `keep` |
| 六个移除名字 | 明确移除：输出中不出现 | `NgxAuth` |
| 版本 | 授权改写：输出 `(1,1)` | `NgxAuth` |
| 尾部字段 | 授权改写：输出为空 | `NgxAuth` |

`IPFieldAudit.ngxa_auth_input`：`NgxAuth hostv a c` 只通过 `length (req_body a)` 依赖输入。`IPFieldAudit.ngxa_hop_witness`：一个具体的满足 `Conforms (ngx_spec hv) rin (qw_full w0)` 的对：源版本 `(2,0)`、`host: evil`、`connection: close`、一个尾部字段；输出版本 `(1,1)`、`host` 改写、`connection` 不出现、无尾部字段、保留字段 `x: 1` 不变。

## 6. IP105：`mid_spec`、`sim_spec` 与 `req_sim`

- `IPFieldAudit.mida_iff`：`auth mid_spec b b' ⇔ (∃ w, qw_ok_ws_rt w ∧ b = qw_full w) ∧ req_sim b' (trim_req b)`。即中间方读到的 `b'` 与写出 `b` 的差别只是值两端 OWS（`trim_req`）与值内 SP 串（`req_sim`）；`b` 本身是版本 `(1,1)` 的完整写出视图。
- `IPFieldAudit.sima_conforms`：`Conforms sim_spec a c ⇔ req_sim a c`；`IPFieldAudit.mida_conforms`：`Conforms mid_spec b b' ⇔ auth mid_spec b b'`（经 `IPAuthBridge.conforms_fixed`）。
- `req_sim` 与规范化观察（`IPFieldObs`）：
  - `IPFieldObs.fobs_fs_sim_nview`：`fs_sim fs fs' ⇔ nview fs = nview fs'`；
  - `IPFieldObs.fobs_sim_ker`：`req_sim a c ⇔ sview a = sview c`；
  - `IPFieldObs.fobs_sim_finer`：`obs_sim` 细于 `obs_O kall`、`obs_version`、`obs_trl`；
  - `IPFieldObs.fobs_sim_strict`：`obs_O kall` 不细于 `obs_sim`。
  差别逐项：`req_sim` 看版本、尾部、跨名顺序、名字原样、值两端 OWS（只压缩 SP 串，不 `trim`）；`Preserve kall` 都不看（第 4.2 节）。所以「`req_sim` ⇒ 规范化观察等价」成立而反向不成立。

## 7. IP106：`AFixes`

`IPAuth.AFixes O A := ∀ i j, A i j → oeq O i j`。

| 规约 | 观察者 | `AFixes` | 缺失条件 / 说明 | 定理 |
| --- | --- | --- | --- | --- |
| `sim_spec` | `obs_O kall`、`obs_version`、`obs_trl`、`obs_preserve kall` | 成立 | — | `IPFieldAudit.sima_fixes` |
| `sim_spec` | `obs_fields`、`obs_raw kall` | 不成立 | 原始值相等：`req_sim` 允许值内 SP 串不同 | `IPFieldAudit.sima_not_raw`（见证 `SDAudit.sim_not_raw`） |
| `mid_spec` | `obs_O kall`、`obs_version`、`obs_trl`、`obs_preserve kall` | 成立 | — | `IPFieldAudit.mida_fixes` |
| `mid_spec` | `obs_fields`、`obs_raw kall` | 不成立 | 原始值相等：读方去掉值两端 OWS；见证是读方实际接受的写出 `w_ows`（值 ` 1`）。本轮只给反例，没有证明「值两端无 OWS 且无 SP 串」是充分条件 | `IPFieldAudit.mida_not_raw` |
| `ngx_spec hostv` | `obs_method`、`obs_target`、`obs_body`、`obs_version`、`obs_trailers`、`obs_fname x`（`x` 被保留）、`obs_preserve ngx_kept` | 全部不成立 | 恰好是 `Preserve ngx_kept`：`Conforms = obs_O ngx_kept ∧ NgxAuth`（`IPFieldAudit.ngxa_guar`）；`NgxAuth` 对输入只看正文长度 | `IPFieldAudit.ngxa_not_fixes`（同一对见证 `aN`、`cN`；并且 `aN`、`cN` 不 `Conforms`） |
| `chain_spec hv (ngx_spec hv') sim_spec` | `obs_preserve ngx_kept` | 不成立 | 同上：组合授权不固定保持集合，`Conforms` 必须另带 `Preserve` | `IPFieldAudit.chain_not_fixes` |

结论：`sim_spec`、`mid_spec` 是 IP-III-B 意义下「授权只改不受保护的东西」的规约，`Conforms` 退化为 `auth`；`ngx_spec` 相反，`auth` 只描述输出形状，全部保持责任在 `keep`。这与 `IPAuthBridge.conforms_fixed` 的前提相对应：`ngx_spec` 不满足它。

## 8. IP107：具体 nginx 组合策略下的最终保证

```
NgxFinal hostv c :=
  req_version c = (1, 1) /\ fnorm (field_values s_host (req_fields c)) = fnorm [hostv] /\
  ((fnorm (TE c) = fnorm [s_chunked] /\ CL c = []) \/ (TE c = [] /\ exists n, fnorm (CL c) = fnorm [dec n])) /\
  (forall nm, In nm ngx_removed -> field_values nm (req_fields c) = []) /\ req_trailers c = []

ngxa_conf_final h1 h2 r c :
  Conforms (chain_spec h1 (ngx_spec h2) sim_spec) r c -> oeq (obs_O ngx_kept) r c /\ NgxFinal h2 c
```

- 证明直接复用 `SDChainInt.chain_final_auth`（版本、`host`、移除、尾部四项），成帧形状另行从组合授权的第三跳 `NgxAuth` 与第四跳 `req_sim` 推出。
- `IPFieldAudit.ngxa_chain_keep`：组合策略的保持集合 `((ngx_kept && true) && ngx_kept) && true` 就是 `ngx_kept`。
- `IPFieldAudit.ngxa_final`：经 `EConf`，同一个解码请求 `r` 同时给出 `Dec e r`、`obs_O ngx_kept` 等价、组合授权与 `NgxFinal`。
- `IPFieldAudit.ngxa_final_gen`：任意 `P2`、`P3` 下只剩方法、目标、正文与 `ngx_kept && keep P2 && keep P3` 上的字段。
- 非空：`IPFieldAudit.ngxa_chain_witness`：具体的 `rin`（`(2,0)`、`host: evil`、`connection: close`、尾部字段、`x: 1`）与 `cfin`（`(1,1)`、`host: b`、`content-length: 0`、`x: 1`）满足 `Conforms (chain_spec hv (ngx_spec hv') sim_spec)`；中间经过一个 HTTP/1.1 读方实际接受的写出 `w0`（`IPFieldAudit.w0_ok`，由计算验证 `qw_ok_ws_rt`）。
- **成帧缺口**：`IPFieldAudit.ngxa_framing_gap`：`rE`（空正文）与 `cE`（`content-length: 2`、空正文）满足同一组合策略的 `Conforms` 与 `NgxFinal`。中间写出 `w1` 是 `chunked` 的、正文 `zz`：第一跳 `NgxAuth` 不联系输出正文与输入正文，第三跳 `NgxAuth` 把 `content-length` 设为中间请求的正文长度，而 `seq` 不保留中间请求与最终请求之间的正文相等。所以 `NgxFinal` 只给出成帧**形状**，不给出「`content-length` = 最终正文长度」。单跳 `Conforms (ngx_spec …)` 给出它（`IPFieldAudit.ngxa_cl_consistent`）。主线实际执行中每一跳都实际 `Conforms`（前提 `HF`），但 `EConf (chain_spec …)` 这一端到端策略不记录它；要得到它需要 IP-IV-C 的「实际中间消息作见证」层次（`IPMultiBridge.level2_not_level3`）。

## 9. IP108：目标 B

`IPFieldChain.fsem_h2`（section 前提与 `SDChainInt.h2_joint_chain_integrity` 逐字相同，只是 `P2 := ngx_spec hostv'`、`P3s := sim_spec`，即 `HF : ∀ q, Conforms (ngx_spec hostv') q (cv3 (fwd q))`、`HR3 : ∀ c w, P3 w → R3 c (view3 w) → Conforms sim_spec (cv3 w) c`）：

```
fsem_h2 K h : ReachH _ (k0 hj (hinit hp)) KS K h -> rt_ok (h_ws (fst K)) ->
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
        (forall i', OriginP B2 s i' j -> i' = i) /\
        (forall j' c', nth_error Y j' = Some c' -> OriginP B2 s i j' -> j' = j) /\
        (forall x', Dec2 e x' -> x' = x)
```

`IPFieldChain.fsem_h3`：同形，`g3`/`J3TS`/`gs2`/`gw`/`ca3`/`Dec3 reject`。

- 每个合取项都关于同一个 `i`（实际归属的来源位置，`OriginP B2 s` 与 IP-V-A 中逐字相同）、同一个 `e`（该位置的源条目）和同一个 `x`（`e` 的唯一解码）。这是 IP-II、IP-III 的「共享见证」在具体协议层的形式：不会出现方法来自一个解码、字段来自另一个解码的拆分。证明由 `IPH23Bridge.h2lin_witness`（单一见证）与 `IPFieldAudit.ngxa_conf_final`（经 `IPFieldChain.fsem_one`）组成。
- `AuthorizedRewrite` 在这里是两部分：关系 `auth (chain_spec …) x c`（源请求到最终请求的组合授权）与它对最终请求的具体推论 `NgxFinal hostv' c`。
- `IPFieldChain.fsem_h2_gen`、`IPFieldChain.fsem_h3_gen`：任意 `P2`、`P3s`（满足主线的 `HF`、`HR3`）时，同一共享见证上只有方法、目标、正文与 `ngx_kept && keep P2 && keep P3s` 上的字段，以及组合授权关系。
- 非空：`IPFieldChain.fsem_h2_nonempty`、`IPFieldChain.fsem_h3_nonempty`。在 SD140 的两个具体联合执行上（前端 `hostv_h2`/`hostv3`，nginx 作中间方且 `hostv' = hostv_h2`/`hostv3`，RFC 后端），后端两条提交都满足完整结论，来源 `i0 ≠ i1`。

## 10. IP109：语义覆盖表

本表只描述形式化模型中 `fsem_h2`/`fsem_h3`（具体 nginx 组合策略）能推出什么。「依赖」一栏的「组合策略」指 `P2 = ngx_spec hostv'`、`P3s = sim_spec`；「主线」指 `h2_joint_chain_integrity`/`h3_joint_chain_integrity` 的全部前提。

| HTTP 语义 | 保证类型 | 依赖策略与假设 | 定理名 |
| --- | --- | --- | --- |
| 方法 | 原始相等 | 主线；任意 `P2`、`P3s` | `IPFieldChain.fsem_h2`、`IPFieldChain.fsem_h2_gen`、`IPFieldObs.fobs_preserve_split` |
| 请求目标 | 原始相等 | 同上 | 同上 |
| 正文（传输解码后的内容） | 原始相等 | 同上 | 同上 |
| `ngx_kept`（∩ `keep P2` ∩ `keep P3s`）中的字段 | 规范化相等（小写名；同名值的顺序与行数保持；值两端 OWS、值内 SP 串不计） | 主线；保持集合之交 | `IPFieldChain.fsem_h2`、`IPFieldAudit.ngxa_conf_final`、`IPFieldObs.fobs_blind_ows`、`SDAudit.sim_not_raw` |
| 同名字段的逗号列表与多行 | 规范化相等，按行比较（列表语义相同而行不同的请求被区分） | 同上 | `IPFieldObs.fobs_lines_seen` |
| `host` | 授权改写：最终 `fnorm host = fnorm [hostv']`，与源 `host`/`:authority` 无关 | 组合策略 | `IPFieldAudit.ngxa_conf_final`、`IPFieldAudit.ngxa_chain_witness`、`IPFieldAudit.ngxa_needs_p2` |
| HTTP 版本 | 授权改写：最终 `(1,1)`；`Preserve` 不观察 | 组合策略 | `IPFieldAudit.ngxa_conf_final`、`IPFieldObs.fobs_blind_version`、`IPFieldAudit.ngxa_needs_p3` |
| `connection`、`proxy-connection`、`te`、`keep-alive`、`expect`、`upgrade` | 明确移除：最终不出现 | 组合策略 | `IPFieldAudit.ngxa_conf_final`、`IPFieldAudit.ngxa_hop_witness` |
| `content-length`/`transfer-encoding` | 授权改写：只保证形状（`chunked` 且无 CL，或无 TE 且 CL 为单个十进制数） | 组合策略 | `IPFieldAudit.ngxa_conf_final` |
| CL 与最终正文长度一致 | 单跳：成立；组合策略：**不保证** | 单跳 `Conforms (ngx_spec …)` | `IPFieldAudit.ngxa_cl_consistent`、`IPFieldAudit.ngxa_framing_gap` |
| 尾部字段 | 授权改写（最终为空）；`Preserve` 不观察 | 组合策略 | `IPFieldAudit.ngxa_conf_final`、`IPFieldObs.fobs_blind_trailers` |
| 保持集合外、非重新生成、非移除的名字 | 不存在：`ngx_req_hidden` 恰为移除 ∪ 重新生成 | — | `IPFieldAudit.ngxa_hidden_split` |
| 不同名字之间的顺序 | 未建模（`Preserve` 不观察；`req_sim` 观察） | — | `IPFieldObs.fobs_blind_order` |
| 字段名大小写 | 未建模（按小写名比较；大写 `keep` 名退化） | — | `IPFieldObs.fobs_blind_case`、`IPFieldObs.fobs_upper_degenerate` |
| 原始字段值表示 | 未建模（只有规范化相等；读方 `mid_spec` 与 `sim_spec` 都不固定原始值） | — | `IPFieldObs.fobs_blind_ows`、`IPFieldAudit.mida_not_raw`、`IPFieldAudit.sima_not_raw` |
| 伪首部（`:method`、`:scheme`、`:authority`、`:path`）与最终请求的对应 | 未建模：`request` 没有伪首部分量；解码器 `Dec2`/`Dec3` 在 nginx 段处理中消化它们，`EConf` 从解码结果 `x` 开始比较 | 解码器是模型定义（函数：`IPH23Bridge.dec2_fun`、`IPH23Bridge.dec3_fun`） | 结构性事实；`:authority`→`host` 的结果被组合策略改写为 `hostv'`（`IPFieldAudit.ngxa_chain_witness`） |
| 字段之间的整体关联 | 只有 `NgxFinal` 中的成帧形状；成帧与正文的关联被组合策略丢失 | 组合策略 | `IPFieldAudit.ngxa_framing_gap` |
| 被前端拒绝的流 | 未建模：不出现在源日志中，`LinearSound` 不要求覆盖 | — | `IPLinear.linear_not_complete` |
| 解码本身的正确性（RFC 9113/9114） | 不在范围 | — | — |

## 11. IP110：假设、依赖、非空与总结

### 11.1 假设审计

| 前提 | 出现在 | 能否去掉 | 依据 |
| --- | --- | --- | --- |
| `P2 = ngx_spec hostv'` | `IPFieldAudit.ngxa_conf_final`、`IPFieldChain.fsem_h2`/`fsem_h3` 的 `NgxFinal` | 否 | `IPFieldAudit.ngxa_needs_p2`：中间方取平凡授权时组合策略接受版本 `(2,0)`、无 `host` 的最终请求 |
| `P3s = sim_spec` | 同上 | 否 | `IPFieldAudit.ngxa_needs_p3`：后端取平凡授权时同样 |
| 保持集合有限 | `IPFieldObs.fobs_finite_meets` | 否 | `IPFieldObs.fobs_not_finite` |
| 单一见证（`EConf` 的 `∃ rin`） | `IPFieldChain.fsem_h2`/`fsem_h3` 的「共享」 | 对歧义解码器不可拆分 | `IPAuthBridge.econf_not_split`；主线解码器是函数（`IPH23Bridge.dec2_fun`、`IPH23Bridge.dec3_fun`），所以 `x` 唯一 |
| `AFixes (obs_preserve (keep P)) (auth P)` | `IPAuthBridge.conforms_fixed` | 对 `ngx_spec`、`chain_spec` 不成立 | `IPFieldAudit.ngxa_not_fixes`、`IPFieldAudit.chain_not_fixes` |
| 主线 `h2_joint_chain_integrity`/`h3_joint_chain_integrity` 的全部前提 | 目标 B | 不讨论：逐字保留；具体规约下可满足 | `IPFieldChain.fsem_h2_nonempty`、`IPFieldChain.fsem_h3_nonempty`（用 `SDChainInt.hf_ngx_spec`、`SDChainInt.hr3_sim_spec`） |

### 11.2 哪些结论接近定义

接近定义（展开、对称或已有引理的直接组合）：`IPFieldObs.fobs_preserve_split`、`IPFieldObs.fobs_preserve_iff`、`IPFieldObs.fobs_same`、`IPFieldObs.fobs_ieq`、`IPFieldObs.fobs_raw_split`、`IPFieldAudit.ngxa_guar`、`IPFieldAudit.ngxa_fields`、`IPFieldAudit.mida_iff`、`IPFieldAudit.sima_conforms`、`IPFieldAudit.mida_conforms`、`IPFieldAudit.ngxa_chain_keep`、`IPFieldAudit.ngxa_final_gen`，以及目标 B 本身（`IPH23Bridge.h2lin_witness` 加 `IPFieldAudit.ngxa_conf_final`）。

有独立内容的部分：`IPFieldObs.fobs_not_finite`（名字族不可有限化）、`IPFieldObs.fobs_sim_ker`（`req_sim` 恰为一个有序投影的核）、`IPFieldObs.fobs_upper_degenerate`、第 4.2 节的见证、`IPFieldAudit.ngxa_conf_final` 的成帧推导、`IPFieldAudit.ngxa_not_fixes` 与 `IPFieldAudit.chain_not_fixes`、`IPFieldAudit.mida_not_raw`（经读方实际接受的写出）、`IPFieldAudit.ngxa_framing_gap`（组合策略丢失成帧与正文的关联）、两个下游规约的必要性，以及目标 B 的非空实例。

### 11.3 证明依赖

```
IPFieldObs:   fobs_preserve_split ← SDSemPolicy.Preserve（展开）
              fobs_preserve_iff ← fobs_preserve_split, IPFamily.obs_meets
              fobs_ieq ← IPRefine.ieq_self
              fobs_finite_meets ← IPFamily.meets_oeq
              fobs_sim_ker ← fobs_fs_sim_nview ← SpRun.fs_sim
              fobs_sim_finer ← SDSemPolicy.sim_preserve
IPFieldAudit: ngxa_guar ← fobs_preserve_iff
              mida_fixes ← mida_iff, SDSemPolicy.trim_preserve, sim_preserve, fobs_fs_sim_nview
              mida_conforms ← IPAuthBridge.conforms_fixed
              ngxa_conf_final ← SDChainInt.chain_final_auth, SpRun.field_values_sim, SDSemPolicy.preserve_mono
              ngxa_chain_witness, ngxa_framing_gap, ngxa_needs_p2/p3 ← w0_ok / w1_ok（计算）、pres_hidden ← NgxPolicy.kept_neq
IPFieldChain: fsem_h2 / fsem_h3 ← IPH23Bridge.h2lin_witness / h3lin_witness, fsem_one ← ngxa_conf_final
              fsem_h2_gen / fsem_h3_gen ← IPH23Bridge.h2lin_witness / h3lin_witness, ngxa_final_gen
              fsem_h2_nonempty / fsem_h3_nonempty ← IPH23Instance.h2lin_nonempty / h3lin_nonempty, fsem_h2 / fsem_h3,
                                                    SDChainInt.hf_ngx_spec, SDChainInt.hr3_sim_spec
```

### 11.4 阶段总结

| 阶段 | 内容 | 状态 |
| --- | --- | --- |
| IP-I | 抽象意图保持 | ✅ |
| IP-II | 观察者组合与有限族刻画 | ✅ |
| IP-III | 非对称保持与授权改写 | ✅ |
| IP-IV | 多消息身份、SD 等价与资源匹配 | ✅ |
| IP-V-A | H2/H3→H1 联合执行实例化 | ✅ |
| IP-V-B | HTTP 字段语义与授权策略审计 | ✅（本轮） |
| IP-VI | 主线统一、理论总结与闭合 | 待推进 |

IP-V 合起来回答了：在主线 H2/H3→H1 联合执行上，后端每个提交有唯一、不复用的前端来源（层次 1），与该来源的唯一解码请求满足组合策略（层次 2），并且这一组合策略在 HTTP 语义上的含义逐项如第 10 节所列（层次 3 的形式化部分）。**不能**由此说完整的 HTTP 字段语义被保持：版本、`host`、成帧、尾部字段是被授权改写的；原始表示、跨名顺序、名字大小写不被观察；伪首部不在 `request` 中；成帧与正文的一致性不在组合策略中。

### 11.5 IP-VI 的开放项

1. **成帧缺口的修复方式。** 用「实际中间消息作见证」的层次（`IPMultiBridge.level2_not_level3`）代替 `seq`，在主线执行上证明最终 `content-length` 等于最终正文长度；或把这一一致性写进 `sim_spec`/后端规约。本轮只给出缺口。
2. **`mid_spec` 固定原始值的充分条件**（值两端无 OWS 且无 SP 串时 `MidR` 是否固定 `obs_fields`）：只有反例，没有充分性证明。
3. **伪首部与 `host` 的对应**需要把 `Dec2`/`Dec3` 的 nginx 段处理（`:authority` 与 `host` 的合并）作为观察者写出，属于解码器模型，本轮不做。
4. **与主线统一**：IP-V 的三层结论与 `SDChainInt.ChainIntegrity3` 的统一陈述、端到端与逐跳完整性的精确差；`FCompleteEq` 的结构刻画（[`ip-v10.md`](ip-v10.md) 第 9 节、[`ip-v9.md`](ip-v9.md) 第 15 节）。
