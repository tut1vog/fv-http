# 意图保持（IP）：第五阶段 A 报告（IP91–IP100）：H2/H3→H1 联合执行上的资源敏感意图保持

> **IP v1.0 — Frozen**（IP-VI-B）：本报告是冻结基线的一部分，原文保留；总结、信息损失表、假设审计与开放问题登记见 [`intent-preservation-summary.md`](intent-preservation-summary.md)。

问题：IP-IV-D 证明了 `RequestIntegrity ⇔ LinearSound`（`IPLinearBridge.ri_linear`）。这个抽象等价能否落到 fv-http 已有的 HTTP 模型上——nginx 把 HTTP/2 或 HTTP/3 请求翻译为 HTTP/1.1、经中间方到后端的联合执行（`SDChainInt.h2_joint_chain_integrity`、`SDChainInt.h3_joint_chain_integrity`）——并且归属关系必须是模型**实际**的归属，而不是为证明方便另选的关系？

回答（限定在形式化模型与明确前提之内）：

- **能，且不需要任何新前提。** 在主线两条链级完整性定理的全部前提下（不增加、不删减），每个可达联合执行满足
  `LinearSound (EConf Dec2 (chain_spec hostv P2 P3s)) (h_log S) (s_got (snd K)) (OriginP B2 s)`（H2，`IPH23Bridge.h2lin_sound`）与
  `LinearSound (EConf (Dec3 reject) (chain_spec hostv P2 P3s)) (glog X) (s_got (snd K)) (OriginP B2 s)`（H3，`IPH23Bridge.h3lin_sound`）。
  `R = OriginP B2 s` 中的 `B2`、`s` 逐字是主线定理里的后端跳与复合来源映射；它恰是两段 HTTP/1.1 连接各自实际归属的关系复合（`IPH23Bridge.originp_chain2`）。内容列表就是主线的源日志与后端最终提交序列：主线的 `ca2 S`、`ca3 X` 定义为 `nth_error (h_log S)`、`nth_error (glog X)`，`cf` 本来就是 `nth_error (s_got (snd K))`，表示条件是定义上成立的。
- **通用桥接只需要两个条件。** SD 的 `RequestIntegrity ⇒ LinearSound`（`IPH23Bridge.ri_lsound`）只要求：源内容在有定义处是 `X` 的条目、`length Y ≤ length (hr Hn)`。不需要 `WellAnchored`，不需要 `X` 的长度。两个条件各有反例（`IPH23Instance.lsound_needs_ly`、`IPH23Instance.lsound_needs_rep`）。在主线上两条长度都是等式、`WellAnchored` 也成立，于是 `ChainIntegrity3` **恰好**分解为三跳边界完整性 ∧ `LinearSound` ∧ 迹性质（`IPH23Bridge.cilin_iff`），`LinearSound` 就是其中端到端部分的全部内容。
- **计数、不复用与单一见证。** 最终提交数 ≤ 源日志条数（`IPH23Bridge.h2lin_count`、`IPH23Bridge.h3lin_count`）；实际归属排他且唯一，任何匹配都被迫等于实际来源函数（`IPH23Bridge.h2lin_excl`、`IPH23Bridge.h3lin_excl`）；每个最终提交的来源位置、源条目、解码见证 `rin` 与授权内容关系落在**同一个**源位置上，且它是唯一被归属的来源、没有其他最终提交归属于它、解码见证由条目唯一决定（`IPH23Bridge.h2lin_witness`、`IPH23Bridge.h3lin_witness`）。
- **非空。** 主线 SD140 的两个具体联合执行（nginx 作中间方、RFC 后端）上后端提交两条请求，匹配是两个不同源条目上的实际单射（`IPH23Instance.h2lin_nonempty`、`IPH23Instance.h3lin_nonempty`）。
- **范围。** 这是层次 1（归属与计数）与层次 2（授权内容：`EConf` 与 `chain_spec`）的结论。`LinearSound` 的内容保证**恰好**是 `chain_spec` 的保持集合与授权关系所给出的，不多于此；完整 HTTP 语义（方法、目标、字段、正文之外的东西，以及保持集合之外的字段）是否保持不在本轮（第 9 节）。

新文件 `theories/IPH23Bridge.v`、`theories/IPH23Instance.v` 是桥接文件，已加入 `scripts/check-ip.sh` 的白名单。**SD 文件与主线文件未修改**（`scripts/check-sd.sh` 通过）。

## 0. 结论摘要

| 问题 | 回答 | 定理 | 前提 |
| --- | --- | --- | --- |
| `RequestIntegrity ⇒ LinearSound`（通用） | 成立 | `IPH23Bridge.ri_lsound` | 表示条件、`length Y ≤ length (hr Hn)` |
| `ChainIntegrity3 ⇒ LinearSound`（通用） | 成立 | `IPH23Bridge.cilin_sound` | 同上 |
| `ChainIntegrity3` 的精确分解 | 边界 ∧ `LinearSound` ∧ `CommitOnce` ∧ `CommitCover` | `IPH23Bridge.cilin_iff` | `WellAnchored`、两个长度等式 |
| 归属是复合来源映射下的实际归属吗 | 是：`OriginP B2 (srcN (src3 s0 s1) own 1) = acomp (OriginP B1 s0) (OriginP B2 s1)` | `IPH23Bridge.originp_chain2` | `OwnerFaithful`（中间跳） |
| 源/目标长度、后端良锚定（主线局部断言） | 成立 | `IPH23Bridge.h2a_len`、`IPH23Bridge.h3a_len`、`IPH23Bridge.hop2_len`、`IPH23Bridge.hop2_wa` | 可达、后端 `Exec` |
| H2→H1 实例 | 成立，含上面全部 | `IPH23Bridge.h2lin_sound` | 主线 `h2_joint_chain_integrity` 的全部前提 |
| H3→H1 实例 | 成立，含上面全部 | `IPH23Bridge.h3lin_sound` | 主线 `h3_joint_chain_integrity` 的全部前提 |
| 最终提交数 ≤ 源消息数 | 成立 | `IPH23Bridge.h2lin_count`、`IPH23Bridge.h3lin_count` | 同实例 |
| 来源不复用；匹配不是选择 | `OExcl`、`OUnique`；任何匹配 = 实际来源函数 | `IPH23Bridge.h2lin_excl`、`IPH23Bridge.h3lin_excl`、`IPH23Bridge.lmatch_forced` | 同实例 |
| 单一见证 | 来源、条目、解码、授权同一位置，唯一 | `IPH23Bridge.h2lin_witness`、`IPH23Bridge.h3lin_witness`、`IPH23Bridge.ri_witness` | 同实例 |
| 非空 | 两条后端提交，两个不同源条目 | `IPH23Instance.h2lin_nonempty`、`IPH23Instance.h3lin_nonempty` | 无（具体执行） |

## 1. 文件与检查

| 文件 | 类别 | 内容 |
| --- | --- | --- |
| `theories/IPH23Bridge.v` | 桥接 | IP92–IP98：通用桥接、复合归属、唯一性与见证的通用结论、主线长度与良锚定事实、H2/H3 两个实例及其推论 |
| `theories/IPH23Instance.v` | 桥接 | IP99–IP100：两个非空实例；通用桥接两个前提的反例 |

`scripts/check-ip.sh`：所有 IP 文件中的结论（共 1015 条，其中本阶段 26 条）在 `Print Assumptions` 下闭合；桥接白名单增加 `IPH23Bridge.v`、`IPH23Instance.v`；本文引用的名字都存在。主线定理 `SDChainInt.h2_joint_chain_integrity`、`SDChainInt.h3_joint_chain_integrity` 本身也在全局上下文下闭合（`Print Assumptions` 输出 `Closed under the global context`），本阶段两个实例定理与两个非空实例同样闭合。

## 2. IP91：主线模型审计

| 对象 | 定义位置 | 含义 | 在本阶段中的角色 |
| --- | --- | --- | --- |
| `KStep`、`k0`、`ReachH` | `SDTransJoint`、`SDTransRun` | 前端（H2：`HStep`；H3：`J3TS`）与 HTTP/1.1 后端的联合步进；`K = (前端状态, 后端状态)`，`h` 是历史 | 实例的出发点，与主线相同 |
| `rt_ok (h_ws S)`、`rt_ok (gw X)` | `H2Chain`、`SDTransH23` | 前端写出的每条 HTTP/1.1 写可往返 | 主线前提，保留 |
| `h_log S`（H2） | `H2Chain` | 前端提交日志：第 `i` 条是 `(流号, 流输入 sin)` | 源内容列表 `X` |
| `glog X`（H3） | `SDObsH23` | 前端提交日志：第 `i` 条是 `(流号, QPACK 连接状态, 字节)` | 源内容列表 `X` |
| `ca2 S`、`ca3 X` | `SDTransH23` | `nth_error (h_log S)`、`nth_error (glog X)` | 主线的 `c0`；与 `X` 的表示关系**定义上**成立 |
| `h2A`、`h3A` | `SDTransH23` | 跳 A：前端读写投影，读方位置 = 前端提交位置 | 源跳 `H0`；`length (hr A) = length log`（`IPH23Bridge.h2a_len`、`IPH23Bridge.h3a_len`） |
| `h2B`、`h3B`（= `B1`） | `SDTransH23` | 跳 1：nginx 到中间方的 HTTP/1.1 连接 | 中间跳；其所有者映射 `idown` 忠实（`SDTransJoint.h1_owner`） |
| `hop2 wb3 me3 (snd K) t3`（= `B2`） | `SDTransJoint` | 跳 2：中间方到后端的 HTTP/1.1 连接 | 最终跳 `Hn`；`length (hr B2) = length (s_got (snd K))`、`WellAnchored`（`IPH23Bridge.hop2_len`、`IPH23Bridge.hop2_wa`，来自 `SDTransJoint.h1_bridge`） |
| `s_got (snd K)` | `CompTrace` | 后端最终提交的请求序列 | 最终内容列表 `Y`；主线的 `cf = nth_error (s_got (snd K))` |
| `srcw (h_ws S)`、`srcw (gw X)`（= `s0`） | `SDTransH23` | 跳 1 的写方 `j` 来自跳 A 的提交 `j`（`j < 写数`） | 段 0 的来源映射 |
| `srcw (s_fwd (snd K))`（= `s1`） | `SDTransH23` | 跳 2 的写方 `j` 来自跳 1 的提交 `j` | 段 1 的来源映射 |
| `idown (length (s_got (h_s2 S)))` | `SDTransJoint` | 跳 1 的提交位置 `p` 由写方 `p` 拥有（`p` 有效时） | 复合时用的所有者映射 |
| `s = srcN (src3 s0 s1) own 1` | `SDTransMulti`、`SDTransJointH` | 跳 2 的写方 → 跳 1 的提交 → 跳 1 的写方 → 跳 A 的提交 | 主线的复合来源映射；`R = OriginP B2 s` |
| `Dec2 e rin`、`Dec3 reject e rin` | `SDSemJoint` | H2：`h2_req (snd e) = Some rin`；H3：`H3Req`（帧解析、QPACK 解码、nginx 段处理、伪首部）给出 `rin` | 解码；两者都是函数（`IPH23Bridge.dec2_fun`、`IPH23Bridge.dec3_fun`） |
| `EConf Dec P e c` | `SDChainInt` | `∃ rin, Dec e rin ∧ Conforms P rin c` | 内容策略 `Q` |
| `chain_spec hostv P2 P3` | `SDChainInt` | `seq (seq (seq (ngx_spec hostv) mid_spec) P2) P3` | 组合转换规约 |
| `ChainIntegrity3` | `SDChainInt` | 三跳边界完整性 ∧ `RequestIntegrity A B2 s c0 cf Pol` ∧ `CommitOnce` ∧ `CommitCover` | 桥接的输入 |

主线 `SDTransH23.h2_h1_translation` 与 `h3_h1_translation` 中 `length (hr A) = length log` 只是证明内部的 `assert`（`LA`），没有导出；本阶段在 `IPH23Bridge.h2a_len`、`IPH23Bridge.h3a_len` 中用同样的引理（`SDObsH23.h2_joint`、`H2Chain.hreach_inputs`、`SDGenericH2T.hreach_timed`；`SDObsH23.h3_joint`、`SDTransH23.g3_front_facts`、`SDGenericH3.j3t_inv`）重新证明为可复用的定理，没有修改 `SDTransH23.v`。

## 3. IP92：通用桥接

```
ri_lsound :
  (∀ i a, c0 i = Some a → nth_error X i = Some a) → length Y ≤ length (hr Hn) →
  RequestIntegrity H0 Hn s c0 (nth_error Y) Pol → LinearSound Pol X Y (OriginP Hn s)
```

- 证明：`CommitSemIntegrity` 对每个最终位置 `j < length (hr Hn)` 给出写方、来源 `i`、源内容与授权；有限选择（`IPLinear.fin_choice`）得到 `f`；`f` 的单射性就是 `E2EExclusive`（`IPSDBridge.e2e_exclusive_iff`）。
- **表示条件**只要求单向：源内容有定义处它是 `X` 的条目。`X` 可以比源跳长；不需要 `length X = length (hr H0)`。
- **不需要 `WellAnchored`**：唯一性由 `CommitSemIntegrity` 最后一个子句直接给出（`IPH23Bridge.ri_ounique`）。
- 反方向（`LinearSound ⇒ RequestIntegrity`）才需要 `WellAnchored` 与两个长度等式（`IPLinearBridge.ri_linear`；必要性见 `IPInstance9.ri_linear_needs_wa`、`IPInstance9.ri_linear_needs_lx`、`IPInstance9.ri_linear_needs_ly`）。

`IPH23Bridge.cilin_sound` 是 `ChainIntegrity3` 版本（经 `SDChainInt.chain_e2e`）。

`IPH23Bridge.cilin_iff`：在 `WellAnchored (hw H2)`、`length X = length (hr H0)`、`length Y = length (hr H2)` 下

```
ChainIntegrity3 H0 H1 H2 s (nth_error X) (nth_error Y) Pol tr ⇔
  (∀ k ≤ 2, HopSI (H3f H0 H1 H2 k) ∧ Exclusive (hr (H3f H0 H1 H2 k))) ∧
  LinearSound Pol X Y (OriginP H2 s) ∧ CommitOnce tr ∧ CommitCover (H3f H0 H1 H2) tr 1
```

这是 `IPLinearBridge.ri_linear` 替换 `ChainIntegrity3` 中 `RequestIntegrity` 这一合取项，证明只有一行；它的价值在于说明主线链完整性的端到端部分**整个**是一个资源敏感授权保持性质。

**归属是实际的复合归属**（`IPH23Bridge.originp_chain2`）：若中间跳的所有者映射忠实（`OwnerFaithful (H3f H0 H1 H2) own 1`），

```
OriginP H2 (srcN (src3 s0 s1) own 1) i p ⇔ ∃ q, OriginP H1 s0 i q ∧ OriginP H2 s1 q p
```

即最终提交 `p` 归属于源提交 `i`，当且仅当存在跳 1 的提交 `q`，`q` 实际来自 `i`、`p` 实际来自 `q`。证明复用 `IPMultiBridge.e2e3_srcN` 与 `IPMultiBridge.e2ep_acompN`。主线上 `OwnerFaithful` 由 `SDTransJoint.h1_owner` 给出（实例内部证明）。

## 4. IP93–IP96：两个实例

H2（`IPH23Bridge.h2lin_sound`）。在 `SDChainInt.h2_joint_chain_integrity` 的全部前提下（section 变量与假设逐字相同：`Hhost`、`Hpart`、前端 HTTP/1.1 读方的 `faithful_tr`、`accept_stable`、`MsgFaithful`、非空写，后端的同样四项，`HF : ∀ q, Conforms P2 q (cv3 (fwd q))`、`HR3 : ∀ c w, P3 w → R3 c (view3 w) → Conforms P3s (cv3 w) c`）：

```
h2lin_sound K h : ReachH _ (k0 hj (hinit hp)) KS K h → rt_ok (h_ws (fst K)) →
  ∃ hx t1 t3, ReachH _ (hinit hp) Stp (fst K) hx ∧
    Exec … wb qw_ok_ws_rt mr2 (h_s2 (fst K) :: t1) ∧ Exec … wb3 P3 mr3 (snd K :: t3) ∧
    let S := fst K
        A  := h2A hp S (ghost _ (hinit hp) hl _ hk hx S)
        B1 := h2B wb me S t1
        B2 := hop2 wb3 me3 (snd K) t3
        s0 := srcw (h_ws S); s1 := srcw (s_fwd (snd K))
        s  := srcN (src3 s0 s1) (fun _ => idown (length (s_got (h_s2 S)))) 1
        tr := ktrace hj h_s2 ncm2 (fun c => nth c (h_cm S) 0) h K
        Pol := EConf Dec2 (chain_spec hostv P2 P3s)
        Y  := s_got (snd K) in
    ChainIntegrity3 A B1 B2 s (ca2 S) (nth_error Y) Pol tr ∧
    length (h_log S) = length (hr A) ∧ length Y = length (hr B2) ∧ WellAnchored (hw B2) ∧
    (∀ i j, OriginP B2 s i j ⇔ acomp (OriginP B1 s0) (OriginP B2 s1) i j) ∧
    LinearSound Pol (h_log S) Y (OriginP B2 s) ∧
    (ChainIntegrity3 … ⇔ 三跳边界 ∧ LinearSound Pol (h_log S) Y (OriginP B2 s) ∧ CommitOnce tr ∧ CommitCover … tr 1)
```

H3（`IPH23Bridge.h3lin_sound`）：相同形状，`hj`/`HStep`/`h_s2`/`h_ws` 换成 `g3`/`J3TS`/`gs2`/`gw`，`A := h3A X`、`B1 := h3B wb me X t1`、`ca3 X`、`glog X`、`Pol := EConf (Dec3 reject) (chain_spec hostv P2 P3s)`，前提逐字为 `SDChainInt.h3_joint_chain_integrity` 的前提（含 QPACK 初始表 `t0`）。

**`R` 是什么**：`OriginP B2 s i j := ∃ w, Own B2 j w ∧ s w = Some i`。`B2` 与 `s` 与主线定理中的同名 `let` 逐字相同（同一个存在见证 `hx t1 t3`），没有选择任何关系；第 5 个合取项说明它就是两段 HTTP/1.1 连接各自实际归属（`srcw` 加 `Own`）的关系复合。见证 `hx t1 t3` 直接取自主线定理的存在量词，所以 `ChainIntegrity3` 与 `LinearSound` 说的是同一组跳。

**内容表示**：源内容不是 `option`，而是日志条目本身（H2 是 `nat * sin`，H3 是 `nat * qconn * bytes`），最终内容是 `request`；两种类型不同，`IPLinear.LinearSound` 本来允许。`ca2 S`、`ca3 X` 在主线中就定义为日志的 `nth_error`，所以表示条件不是额外假设。

## 5. IP97：计数与来源不复用

| 结论 | 定理 |
| --- | --- |
| `length (s_got (snd K)) ≤ length (h_log (fst K))` | `IPH23Bridge.h2lin_count` |
| `length (s_got (snd K)) ≤ length (glog (fst K))` | `IPH23Bridge.h3lin_count` |
| `OExcl (OriginP B2 s)`：两个最终提交不共享来源 | `IPH23Bridge.h2lin_excl`、`IPH23Bridge.h3lin_excl`（经 `IPH23Bridge.ri_oexcl`） |
| `OUnique (OriginP B2 s)`：每个最终提交只有一个来源 | 同上（经 `IPH23Bridge.ri_ounique`） |
| 任何满足 `LMatch Pol log Y (OriginP B2 s)` 的 `f` 在 `j < length Y` 上等于实际来源 | 同上（经 `IPH23Bridge.lmatch_forced`） |

计数是 `IPLinear.linear_le`（匹配上的鸽巢）；由于 `length (h_log S) = length (hr A)`，它也是「最终提交数 ≤ 前端提交数」。计数推论的陈述不含任何存在量词或 `let`：它只说可达联合执行的两个列表。

最后一行说明「存在单射匹配」在主线上不会退化为陷阱（`IPLinear.linear_trap`）：实际归属唯一，匹配只能是实际的来源函数。

## 6. IP98：单一见证

`IPH23Bridge.h2lin_witness`（H3 同形：`IPH23Bridge.h3lin_witness`）：对后端每个提交 `Y[j] = c`，存在 `i e rin` 使

- `OriginP B2 s i j`（实际归属）；
- `ca2 S i = Some e`（源条目在同一位置 `i`）；
- `Dec2 e rin`（解码见证来自这个条目）；
- `Conforms (chain_spec hostv P2 P3s) rin c`（授权内容关系用这个 `rin`）；
- 唯一性：`∀ i', OriginP B2 s i' j → i' = i`；
- 不复用：`∀ j' c', Y[j'] = c' → OriginP B2 s i j' → j' = j`；
- 解码唯一：`∀ rin', Dec2 e rin' → rin' = rin`（`IPH23Bridge.dec2_fun`；H3 用 `IPH23Bridge.dec3_fun`）；
- 匹配被迫：`∀ f, LMatch Pol log Y (OriginP B2 s) f → f j = i`。

所以不会出现「归属指向一个源、解码见证来自另一个源、授权关系又用第三个请求」这样的拆分：位置、条目、解码请求与授权的输入请求是同一个，并且都被唯一确定。通用形式：`IPH23Bridge.ri_witness`（任意 `EConf Dec P`）。这里与 `IPAuthBridge.econf_asound` 的共享见证一致：`EConf` 的 `∃ rin` 落在匹配选出的那一个源条目上。

## 7. IP99：非空实例

`IPH23Instance.h2lin_nonempty`：复用 `SDChainInt.h2_joint_chain_nonvacuous`（SD140 的 HTTP/2 联合执行：`p_lenient`、`RServer`、`hostv_h2`、`part_h2`、`Hpack.p_std`，nginx 作中间方 `fwd_of hostv_h2 true part_h2`，RFC 后端 `spec_full_mr strict`，`P2 = ngx_spec hostv_h2`、`P3s = sim_spec`）。存在 `K h`：可达、`rt_ok`、`length (s_got (snd K)) = 2`、`2 ≤ length (h_log (fst K))`，并存在 `t3` 与 `f` 使 `LMatch (EConf Dec2 (chain_spec hostv_h2 (ngx_spec hostv_h2) sim_spec)) (h_log S) (s_got (snd K)) (OriginP B2 s) f` 且 `f 0 ≠ f 1`。

`IPH23Instance.h3lin_nonempty`：同样复用 `SDChainInt.h3_joint_chain_nonvacuous`（`reject3`、`H3Msg.p_h3`、`Qpack.q_impatient`、`sget3`、`QpackH3.ex_t0`），列表为 `glog`。

两个实例的匹配都来自 `IPH23Bridge.cilin_sound` 作用于主线的 `ChainIntegrity3`，归属是同一个 `OriginP B2 s`；`f 0 ≠ f 1` 说明两条后端请求来自两个不同的前端提交。

## 8. H2/H3 对照

| 项 | H2→H1 | H3→H1 |
| --- | --- | --- |
| 前端状态与步进 | `hj`、`HStep p r limit early hostv buffering part hp ch wb mr2` | `g3`、`J3TS lim early reject mp qpf sget promised hostv buffering part wb mr2` |
| 初始状态 | `hinit hp` | `g3init t0` |
| 源列表 `X` | `h_log S : list (nat * sin)` | `glog X : list (nat * qconn * bytes)` |
| `c0` | `ca2 S = nth_error (h_log S)` | `ca3 X = nth_error (glog X)` |
| 源跳 `A` | `h2A hp S (ghost … hx S)`（依赖前端历史 `hx`） | `h3A X`（标签已在状态中，不依赖 `hx`） |
| 源长度 | `IPH23Bridge.h2a_len` | `IPH23Bridge.h3a_len` |
| 中间跳 `B1` | `h2B wb me S t1` | `h3B wb me X t1` |
| `s0` | `srcw (h_ws S)` | `srcw (gw X)` |
| 后端跳、`s1`、`Y`、长度、`WellAnchored` | `hop2 wb3 me3 (snd K) t3`、`srcw (s_fwd (snd K))`、`s_got (snd K)`、`IPH23Bridge.hop2_len`、`IPH23Bridge.hop2_wa` | 相同 |
| 解码 | `Dec2 e rin := h2_req (snd e) = Some rin` | `Dec3 reject e rin := H3Req reject …`（帧、QPACK、nginx 段、伪首部） |
| 解码是函数 | `IPH23Bridge.dec2_fun` | `IPH23Bridge.dec3_fun` |
| 实例 | `IPH23Bridge.h2lin_sound` | `IPH23Bridge.h3lin_sound` |
| 计数 / 排他 / 见证 | `IPH23Bridge.h2lin_count`、`IPH23Bridge.h2lin_excl`、`IPH23Bridge.h2lin_witness` | `IPH23Bridge.h3lin_count`、`IPH23Bridge.h3lin_excl`、`IPH23Bridge.h3lin_witness` |
| 非空 | `IPH23Instance.h2lin_nonempty` | `IPH23Instance.h3lin_nonempty` |
| 主线来源 | `SDChainInt.h2_joint_chain_integrity` | `SDChainInt.h3_joint_chain_integrity` |

两条实例的证明结构完全相同，差别只在源跳长度引理与解码器。

## 9. 范围：三个层次

| 层次 | 目标 | 本轮状态 | 依据 |
| --- | --- | --- | --- |
| 1. 归属与计数 | 每个最终提交有不同的源消息；数量不增；来源唯一 | ✅ | `IPH23Bridge.h2lin_count`、`IPH23Bridge.h2lin_excl` 及 H3 对应 |
| 2. 授权内容 | 每个最终请求与其唯一源条目的解码请求满足 `Conforms (chain_spec hostv P2 P3s)` | ✅（恰为 `EConf` 与 `chain_spec` 所规定的内容） | `IPH23Bridge.h2lin_witness`、`IPH23Bridge.h3lin_witness` |
| 3. 完整 HTTP 语义 | 方法、目标、全部字段、正文、版本、尾部字段的保持程度 | ❌ 本轮不处理（IP-V-B） | — |

**`LinearSound` 的内容保证不超过内容策略。** `Conforms P a c := Preserve (keep P) a c ∧ auth P a c`，`Preserve k a c` 要求方法、目标、正文相同，且对 `k nm = true` 的字段名 `field_values nm`（经 `fnorm` 规范化）相同。`chain_spec hostv P2 P3 = seq (seq (seq (ngx_spec hostv) mid_spec) P2) P3`，`seq` 的保持集合是交集、授权是关系复合。逐项：

| 组成 | `keep` | `auth` |
| --- | --- | --- |
| `ngx_spec hostv` | `ngx_kept`：除 `Pair.ngx_req_hidden`（`host`、`connection`、`proxy-connection`、`content-length`、`transfer-encoding`、`te`、`keep-alive`、`expect`、`upgrade`）外的所有名字 | `NgxAuth hostv`：版本 `(1,1)`；`host` 恰为 `[hostv]`；`transfer-encoding: chunked` 且无 `content-length`，或无 `transfer-encoding` 且 `content-length` 是原正文长度；`ngx_removed` 中的名字不出现；无尾部字段 |
| `mid_spec` | 全部名字 | `MidR`：中间方 HTTP/1.1 读方的读出关系（`req_sim` 加写可接受） |
| `P2`、`P3s`（参数） | 由调用者给出；主线前提 `HF`、`HR3` 要求实际转发满足它们 | 同左；非空实例中 `P2 = ngx_spec hostv`、`P3s = sim_spec`（全部名字、`req_sim`） |

因此在本轮实例中可以说的是：方法、请求目标、正文在整条链上不变；`ngx_req_hidden` 之外（再与 `P2`、`P3s` 的保持集合求交）的字段值序列在 `fnorm` 规范化下不变；`host`、成帧字段、逐跳字段、版本、尾部字段只受各跳 `auth` 约束（例如 `host` 被 nginx 改写为 `hostv`），**不是**保持。**不能**由 `LinearSound` 推出：
- 被隐藏字段（`host`、`content-length`、`transfer-encoding` 等）的原值保持——它们是被授权改写的；
- 字段顺序、重复字段的原始分隔、大小写、空白——`Preserve` 只比较 `fnorm` 后的值序列；
- 版本号——H2 源请求版本为 `(2,0)`、H3 为 `(3,0)`，最终请求由 `auth` 约束；
- 尾部字段——H2/H3 源请求的尾部为空，最终请求只受 `auth` 约束；
- 伪首部 `:authority`、`:scheme` 与 `host` 的对应——解码器 `Dec2`/`Dec3` 在 nginx 段处理中消化了它们，`EConf` 只从 `rin` 开始比较；
- 被前端拒绝的流——合法拒绝不出现在 `h_log` 中，`LinearSound` 不要求覆盖（`IPLinear.linear_not_complete`），也不说明拒绝是否正确；
- 解码本身的正确性——`Dec2`、`Dec3` 是主线定义的模型，`EConf` 以它为准。

## 10. 假设审计

| 前提 | 出现在 | 能否去掉 | 依据 |
| --- | --- | --- | --- |
| 表示条件 `c0 i = Some a → X[i] = Some a` | `IPH23Bridge.ri_lsound` | 否 | `IPH23Instance.lsound_needs_rep`（`Hna` 上 `RequestIntegrity` 成立，`X = []` 时 `LinearSound` 不成立）；主线上定义成立 |
| `length Y ≤ length (hr Hn)` | `IPH23Bridge.ri_lsound` | 否 | `IPH23Instance.lsound_needs_ly`（空跳上 `RequestIntegrity` 空真，`Y = [tt]` 无来源）；主线上由 `IPH23Bridge.hop2_len` 为等式 |
| `WellAnchored (hw H2)`、两个长度等式 | `IPH23Bridge.cilin_iff` | 否（逆方向需要） | `IPInstance9.ri_linear_needs_wa`、`IPInstance9.ri_linear_needs_lx`、`IPInstance9.ri_linear_needs_ly`；主线上由 `IPH23Bridge.hop2_wa`、`IPH23Bridge.h2a_len`/`IPH23Bridge.h3a_len`、`IPH23Bridge.hop2_len` 给出 |
| `OwnerFaithful` | `IPH23Bridge.originp_chain2` | 否 | `IPInstance8.srcN_needs_faithful`（`srcN` 与 `Path` 不一致）；主线上由 `SDTransJoint.h1_owner` 给出 |
| `OUnique R` | `IPH23Bridge.lmatch_forced` | 否 | `IPLinear.linear_trap`（全关系上两个不同匹配）；主线上由 `IPH23Bridge.ri_ounique` 给出 |
| `length Y ≤ length (hr Hn)` | `IPH23Bridge.ri_witness` | 否 | 同 `IPH23Instance.lsound_needs_ly` |
| 主线 `h2_joint_chain_integrity`/`h3_joint_chain_integrity` 的全部前提 | 两个实例及推论 | 不讨论：逐字保留，没有新增 | 主线文档（`docs/smuggling-core-v19.md`，SD168–SD169）对它们的说明 |
| `ReachH`、`rt_ok` | 实例 | 同上 | 同上 |

无公理、`Admitted`、`Parameter`；无经典逻辑、函数外延、命题外延、证明无关（`scripts/check-ip.sh`）。`ca2 S` 与 `nth_error (h_log S)` 的等同靠 η 转换（定义展开），不用函数外延。SD 与主线文件未修改。

**哪些接近定义展开**：`IPH23Bridge.cilin_iff`（`ri_linear` 改写一个合取项）、`IPH23Bridge.ri_oexcl`（`e2e_exclusive_iff` 一侧）、`IPH23Bridge.hop2_len`、`IPH23Bridge.hop2_wa`（`h1_bridge` 的投影）、`IPH23Bridge.dec2_fun`、计数推论（`linear_le` 的应用）。非平凡的部分是：`IPH23Bridge.ri_lsound`（不需 `WellAnchored` 与源长度，直接从 `CommitSemIntegrity` 构造匹配）、`IPH23Bridge.originp_chain2`（复合来源映射 = 实际两段归属的关系复合）、`IPH23Bridge.h2a_len`/`IPH23Bridge.h3a_len`（从主线局部断言提取）、`IPH23Bridge.ri_witness`（四种见证同位且唯一）。实例定理本身的数学内容主要来自主线 `ChainIntegrity3` 与 IP-IV-D 的 `ri_linear`；本阶段的贡献是把它们对齐到**同一组**实际对象上，并给出主线未导出的长度、良锚定与复合归属事实。

## 11. 证明依赖

```
SDChainInt.h2_joint_chain_integrity ─┐
SDChainInt.h3_joint_chain_integrity ─┤
                                     ├─ IPH23Bridge.h2lin_sound / h3lin_sound
IPH23Bridge.h2a_len / h3a_len ───────┤     ├─ h2lin_count / h3lin_count   (IPLinear.linear_le)
   (SDObsH23.h2_joint, H2Chain.hreach_inputs, SDGenericH2T.hreach_timed;
    SDObsH23.h3_joint, SDTransH23.g3_front_facts, SDGenericH3.j3t_inv)
IPH23Bridge.hop2_len / hop2_wa ──────┤     ├─ h2lin_excl / h3lin_excl     (ri_oexcl, ri_ounique, lmatch_forced)
   (SDTransJoint.h1_bridge)          │     └─ h2lin_witness / h3lin_witness (ri_witness, dec2_fun / dec3_fun)
IPH23Bridge.originp_chain2 ──────────┤
   (IPMultiBridge.e2e3_srcN, IPMultiBridge.e2ep_acompN, SDTransJoint.h1_owner)
IPH23Bridge.cilin_iff ───────────────┘
   (IPLinearBridge.ri_linear ← IPSDBridge.ri_lists_min, IPSDBridge.wa_ounique, IPLinear.linear_lists_iff)

IPH23Bridge.ri_lsound ← IPLinear.fin_choice, IPSDBridge.e2e_exclusive_iff
IPH23Bridge.cilin_sound ← ri_lsound, SDChainInt.chain_e2e
IPH23Bridge.ri_witness ← ri_lsound, ri_ounique, ri_oexcl, lmatch_forced

IPH23Instance.h2lin_nonempty ← SDChainInt.h2_joint_chain_nonvacuous, hop2_len, cilin_sound, IPLinear.linear_le
IPH23Instance.h3lin_nonempty ← SDChainInt.h3_joint_chain_nonvacuous, hop2_len, cilin_sound, IPLinear.linear_le
IPH23Instance.lsound_needs_rep ← IPInstance9.ip9_nonvacuous
```

## 12. 定理表（新增）

| 定理 | 内容 |
| --- | --- |
| `IPH23Bridge.ri_lsound`、`IPH23Bridge.cilin_sound`、`IPH23Bridge.cilin_iff`、`IPH23Bridge.originp_chain2` | IP92 |
| `IPH23Bridge.hop2_len`、`IPH23Bridge.hop2_wa`、`IPH23Bridge.h2a_len` | IP93 |
| `IPH23Bridge.h2lin_sound` | IP94 |
| `IPH23Bridge.h3a_len` | IP95 |
| `IPH23Bridge.h3lin_sound` | IP96 |
| `IPH23Bridge.ri_ounique`、`IPH23Bridge.ri_oexcl`、`IPH23Bridge.lmatch_forced`、`IPH23Bridge.h2lin_count`、`IPH23Bridge.h3lin_count`、`IPH23Bridge.h2lin_excl`、`IPH23Bridge.h3lin_excl` | IP97 |
| `IPH23Bridge.ri_witness`、`IPH23Bridge.dec2_fun`、`IPH23Bridge.dec3_fun`、`IPH23Bridge.h2lin_witness`、`IPH23Bridge.h3lin_witness` | IP98 |
| `IPH23Instance.h2lin_nonempty`、`IPH23Instance.h3lin_nonempty` | IP99 |
| `IPH23Instance.Hemp`、`IPH23Instance.lsound_needs_ly`、`IPH23Instance.lsound_needs_rep` | IP100 |

## 13. 未覆盖的语义

- 第 9 节列出的全部 HTTP 字段语义（层次 3）。
- 前端拒绝：被拒绝的流不进 `h_log`；`LinearSound` 不要求覆盖，因此本轮不说明拒绝的正确性，也不说明 `h_log` 本身完整记录了所有应被接受的流。
- 合并与拆分：主线模型中一条前端提交对应恰好一个 HTTP/1.1 写（`srcw` 是恒等映射的截断），所以单射匹配足够；若翻译器合并或拆分请求（一个 H2 流对应多条 H1 消息或相反），需要多对一/一对多的资源模型。
- 时间与调度：`ReachH` 只给出可达状态上的静态归属；顺序（`OrderPres`）、时序与连接状态不在 `LinearSound` 中（ES 分支）。
- 中间方：`B1` 的完整性只以 `ChainIntegrity3` 的边界部分出现；中间方自己的 `LinearSound`（段 0、段 1 各自的资源敏感保持）没有单独陈述。
- 只覆盖 nginx 作前端（H2、H3）的两个模型；其他前端实现没有实例化。

## 14. 开放问题

**IP-V-B：HTTP 字段语义与授权策略审计。**

1. `HopSpec` 的表达能力：`Preserve` 只能表达「名字集合上的值相等（`fnorm` 后）」与「方法、目标、正文相等」；字段顺序、多值合并、伪首部到 `host` 的映射、版本降级都只能放进 `auth`，`auth` 是任意关系。需要逐项审计 `ngx_spec`、`mid_spec`、`sim_spec` 的 `auth` 约束了什么、放过了什么。
2. `Preserve` 的保持集合：`chain_spec` 的保持集合是各跳交集，`ngx_req_hidden` 中的名字被整体排除；能否证明「保持集合之外的每个名字都被某一跳的 `auth` 精确约束」，或给出被授权而未约束的字段清单。
3. 授权策略与 IP-III-B 的 `AFixes`：逐跳检查 `seq` 是否与关系复合重合（`IPMultiBridge.seq_level2_fixed`），从而 `chain_spec` 的授权是否就是实际中间请求见证的复合（层次 3 与层次 1 的差）。
4. 解码器 `Dec2`/`Dec3` 本身与 RFC 9113/9114 的对应（伪首部、`cookie` 拆分、`:authority` 与 `host`）。

**IP-VI：主线统一及闭合。**

5. 把本阶段的实例与 `IPMultiBridge.chain_ri`、`IPLinearComp.linear_N` 合并：逐段 `LinearSound`（前端 → 中间方、中间方 → 后端）组合为本阶段的端到端 `LinearSound`，并说明与主线 `ChainIntegrity3` 的边界部分的关系。
6. 其他前端（HAProxy 等）与 HTTP/1.1 → HTTP/1.1 链的同一实例化。
7. IP 与 SD 主线定理的整体对照表与闭合检查。
