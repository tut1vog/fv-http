# SR3：读者安全的刻画

SR2 证明了 `BoundaryContentOn ResponseDomain` 足以推出 `XSafe`。SR3 研究反过来的问题：读者要满足什么，才是**必要**的。

结论是一条充要条件。它在请求/响应模型（RR）里、对每个部署成立：

```coq
Theorem safety_characterization early hostv part prof rp xr :
  S.HostCfg hostv -> (forall b, concat (part b) = b) ->
  RRSafeIn early hostv part prof xr <->
  ObservableBoundaryContentOn (EnabledRead early hostv part prof xr) xr rp.
```

各部分的含义如下：

- **左边 `RRSafeIn`：** 读者 `xr` 的每个可达状态、每条打开的连接上，原来的 `XSafe` 都成立。
- **右边的适用范围 `EnabledRead`：** 只看这个读者自己的运行**真正会执行的读取**的输入。
- **右边 `ObservableBoundaryContentOn`：** 在这些输入上，RFC 读者读出同样的响应（`rsp_sim` 意义下），并留下**同样长度**的剩余字节。

用户提出的猜想 ReaderSafe ⟺ ObservableBoundaryContentOn(EnabledReads) 在 RR 模型中成立。在部署实例（`ImplBi`）上只证明了充分方向，必要方向是开放项，见「逻辑缺口」。

冻结的定义（`XSafe`、`VResp`、`rsp_sim`、`ResponseDomain`、`ExchangeRefinesOn`、`SafeRefinesOn`、`BoundaryContentOn`）都没有改动。新的合同和观察都用了新名字。

代码在 `implementations/nginx/bridge/ImplSR3.v`；`ImplRR.v`、`ImplSD.v`、`ImplEA.v` 中带 `_rc` 后缀的定理是这次的推广（见 SR3-06）。

本模型的后端不建模连接关闭和协议切换（只有 `r_fin`），这一范围限制与 RR、SR、SR2 相同。

## 结论

| 编号 | 内容 | 定理 | 状态 |
| --- | --- | --- | --- |
| SR3-01 | 统一运行模型 | RR：`RRSafeIn`、`RRReaderSafe`；Bi：`ImplSR2.ReaderSafe`；`rr_bi_safe`；`short_not_rrsafe`、`drop_not_rrsafe`、`boundary_indispensable_rr`、`content_indispensable_rr` | 已证 |
| SR3-02 | `EnabledRead` | `EnabledRead`、`rpost`、`enabled_read_step`、`read_step_enabled`、`enabled_reach_read` | 已定义、已证 |
| SR3-03 | 字节后缀相等与剩余长度相等 | `ObservableBoundaryContentOn`、`XSuffixOn`、`bc_obs`、`xpad`、`xpad_obs`、`xpad_not_bc` | 已证 |
| SR3-04 | 真实后缀条件下两者等价 | `suffix_len_eq`、`obs_bc_iff`（用 `exchange_suffix`）、`xsuffix_on` | 已证 |
| SR3-05 | 观察层的边界与内容合同 | `ReadObs`、`SameObs`、`sameobs_ok`、`rrstep_obs`、`rrreach_obs`、`rrsafe_obs` | 已证 |
| SR3-06 | 观察合同的充分性 | `ImplRR.ReadContractOn`、`ciy_read_at`、`ci_reach_rc` 等 `_rc` 定理；`xnorm`、`xnorm_obs`、`xnorm_bc`、`rc_xsafe`、`obs_sufficient`、`obs_dom_sufficient` | 已证 |
| SR3-07 | 从可达状态的 `XSafe` 提取响应对应 | `obs_necessary` 的证明（不假设任何读者合同） | 已证 |
| SR3-08 | 可执行读取上的必要性 | `obs_necessary` | 已证；结构性假设见下文 |
| SR3-09 | 充要条件 | `safety_characterization`、`safety_characterization_bytes`、`reader_characterization`、`obs_reader_safe`、`byte_boundary_unnecessary`；出错关闭：`ReaderSafeErr`、`reader_safe_err`、`obs_reader_safe_err` | RR 中已证；Bi 中必要方向开放 |
| SR3-10 | 审计 | `check-assumptions.sh` 的 SR3 段（52 条） | 已完成 |

## SR3-01：统一运行模型

SR2 中的定义分布在两个模型上：`ReaderSafe` 定义在 Bi（`ImplBi.BStep`，观察 `boix x`）上，`RRUnsafe` 和 `ReachRead` 定义在 RR（`ImplRR.RRStep`，观察 `xo s u`）上。SR3 把两者分开定义，然后用模拟连起来：

| 模型 | 安全性 | 定义 |
| --- | --- | --- |
| RR | `RRSafeIn early hostv part prof xr` | 每个可达状态 `s`、每条满足 `DepRR u s` 的连接 `u`，都有 `XSafe (xo s u)` |
| RR | `RRReaderSafe xr` | 在所有满足 `HostCfg` 和 `part` 前提的部署中都有 `RRSafeIn` |
| Bi | `ImplSR2.ReaderSafe xr`（SR2，未改动） | 每个可达的 `BStep` 状态 `x` 上，`DepB x` 推出 `XSafe (boix x)` |

`rr_bi_safe : RRReaderSafe xr -> ReaderSafe xr`。证明沿用 EA3 的前向模拟（`ea3_transfer`、`bi_fsim`）。

SR2 的两个反例现在也写成 RR 中的不安全性。`env14` 证明见证状态满足部署前提 `Env`（`Bound`、`Scope`）：

- `short_not_rrsafe : ~ RRReaderSafe xshort`
- `drop_not_rrsafe : ~ RRReaderSafe xdrop`

据此，`boundary_indispensable_rr` 与 `content_indispensable_rr` 用 `~ RRReaderSafe` 取代了 SR2 中的 `RRUnsafe`。

## SR3-02：`EnabledRead`

```coq
Definition EnabledRead early hostv part prof xr eof up m x : Prop :=
  exists s u k ks i, RRReach .. xr s /\ Env s /\ u < p_nu (r_p s) /\
    r_bad (r_u s u) = false /\ r_pend (r_u s u) = k :: ks /\ r_dead (r_u s u) = false /\
    u_lease (p_up (r_p s) u) = LBusy i /\
    eof = r_fin (r_u s u) /\ up = offers_upgrade (fr .. k) /\ m = req_method (fr .. k) /\
    x = skipn (r_pos (r_u s u)) (r_in (r_u s u)).
```

SR2 的 `ReachRead` 缺三项，这里分别处理如下：

| 缺项 | 处理 |
| --- | --- |
| `r_dead = false` | 已加入 |
| `u_lease = LBusy i` | 已加入 |
| 读者返回 `Ok` | 作为合同的前提：`ObservableBoundaryContentOn` 只在读者返回 `Ok (rs, c) x'` 时提要求 |

精确对应读取转换的使能条件：

- `enabled_read_step`：这些前提加上读者返回 `Ok`，就是一步 `RRead`，到达状态 `rpost s u k i ks rs c x'`。
- `read_step_enabled`：反过来，任何使事件表变长的 `RRStep` 都是这样一步读取。

`enabled_reach_read`：`EnabledRead ⊆ ReachRead`。

还有两个前提：

- `Env s`：沿用 `DepRR` 的部署范围。
- `r_bad = false`：后端写过非应答字节时，`VResp` 的前提为假，`XSafe` 对这条连接什么都不要求。

## SR3-03/04：两种边界合同

RR 的 `RRead`（以及 Bi 的 `BRead`）只用到剩余字节的长度 `length x'`：读位置置为 `length (r_in y) - length x'`，事件记录 `e_t` 也取这个值。因此新定义一个只比较长度的合同：

```coq
Definition ObservableBoundaryContentOn D xr rp :=
  forall eof up m x rs c x', D eof up m x -> xr eof up m x = Ok (rs, c) x' ->
    exists rs' c' x'', spec_exchange rp eof up m x = Ok (rs', c') x'' /\
      length x'' = length x' /\ Forall2 rsp_sim rs rs'.
```

两者的关系：

| 关系 | 定理 |
| --- | --- |
| 字节相等推出长度相等 | `bc_obs : BoundaryContentOn D xr rp -> ObservableBoundaryContentOn D xr rp` |
| 读者读的是前缀时两者等价 | `obs_bc_iff : XSuffixOn D xr -> (ObservableBoundaryContentOn D xr rp <-> BoundaryContentOn D xr rp)` |
| 一般情况下不能反向 | `xpad_obs`、`xpad_not_bc` |

`obs_bc_iff` 的证明：RFC 读者的剩余是输入的后缀（`exchange_suffix`），读者的剩余也是（`XSuffixOn`）。同一个列表的两个等长后缀相等（`suffix_len_eq`）。

反例 `xpad rp` 读出 RFC 读者的结果，但把剩余字节倒序交回。它满足任何 `D` 上的观察合同，却在 `ResponseDomain` 的一个两应答输入上违反字节合同。由于它安全（下文），`byte_boundary_unnecessary` 说明：字节边界对 `XSafe` 不是必要的，长度边界才是模型能观察到的边界。

## SR3-05/06：观察层与充分性

**观察。** `ReadObs` 把读者结果映为 `Some (rs, c, length x')`，非 `Ok` 映为 `None`。`SameObs xr1 xr2` 表示两个读者在每个输入上观察相同，这时：

- `rrstep_obs`：`xr1` 的每一步都是 `xr2` 的一步；
- `rrreach_obs`：可达状态相同；
- `rrsafe_obs`：安全性相同。

这与现有安全观察一致：`XSafe` 只读 `xo s u`，读者只通过 `RRead` 进入状态。

**规范化读者。** `xnorm rp xr` 在 RFC 读者的剩余与 `xr` 的剩余等长时，换用 RFC 读者的剩余，否则原样返回。它与 `xr` 观察相同（`xnorm_obs`），并把任何 `D` 上的观察合同变成字节合同（`xnorm_bc`）。

**只在使能读取处的合同。** SR2 的不变量证明只在 `ciy_read` 一处使用合同，而这一处正是一次使能的读取。SR3 把这一点写成前提：

```coq
Definition ReadContractOn early hostv part prof rp xr : Prop :=
  forall s u k ks i, RRReach .. xr s -> Bound (r_p s) -> Scope (r_p s) -> u < p_nu (r_p s) ->
    r_bad (r_u s u) = false -> r_pend (r_u s u) = k :: ks -> r_dead (r_u s u) = false ->
    u_lease (p_up (r_p s) u) = LBusy i ->
    BoundaryContentOn (PointD (r_fin ..) (offers_upgrade (fr .. k)) (req_method (fr .. k)) (skipn ..)) xr rp.
```

`PointD` 是这一个输入与 `ResponseDomain` 的交集。`ciy_read_at` 是 `ciy_read_bc` 的单点版本，`ciy_read_bc` 现在由它推出。

`ImplRR` 的 `Content` 节、`ImplSD` 的 `Resp` 与 `Int` 节、`ImplEA` 的 `Safe` 节现在都假设 `ReadContractOn`，节内定理改名为 `_rc`。SR2 的 `_bc` 名字保留为实例，语句不变，经 `bc_rc : BoundaryContentOn ResponseDomain xr rp -> ReadContractOn ..` 得到。原来的名字（`ci_reach`、`int_safe` 等）仍经 `_bc` 得到，下游文件没有改动。

**充分性。** `obs_sufficient` 的推理链：

1. 观察合同在 `EnabledRead xr` 上成立。
2. 由 `xnorm_bc`，`xnorm` 满足 `EnabledRead xr` 上的字节合同。
3. 由于观察相同，`EnabledRead (xnorm ..) ⊆ EnabledRead xr`，所以 `xnorm` 满足 `ReadContractOn`（`enabled_rc`）。
4. 由 `rc_xsafe`，`xnorm` 的可达状态上 `XSafe` 成立。
5. 由于观察相同，`xr` 的可达状态与 `xnorm` 的相同，所以 `xr` 的可达状态上 `XSafe` 也成立。

`obs_dom_sufficient` 是 `ResponseDomain` 上观察合同的同一结论。

## SR3-07/08：必要性

`obs_necessary : RRSafeIn early hostv part prof xr -> ObservableBoundaryContentOn (EnabledRead ..) xr rp` 对任何 `rp` 成立，不需要 `HostCfg`、`part` 前提，也不假设任何读者合同。因此它不会循环依赖原来的精化合同。

证明：取一个使能读取，设读者返回 `Ok (rs, c) x'`。

1. 执行这一步，得到可达状态 `s' = rpost ..`。读取不改变池，所以 `DepRR u s'` 成立。
2. 由 `XSafe (xo s' u)` 的 `VResp`（`r_bad = false`），新事件 `e` 在某个位置 `j` 上有后端请求 `a`、应答 `ans`，并且：
   - 读取消耗的字节是应答的字节：`firstn (e_t e - e_s e) (skipn (e_s e) r_in) = concat (map rser ans)`；
   - `server_ok a ans`；
   - `Forall2 rsp_sim ans rs`。
3. 由 `IdsExact`，第 `j` 个 id 是 `k`。由 `ids_on_map` 与 `lent_back`，日志第 `j` 项就是 `nth k p_log`，所以 `req_sim a (fr .. k)`。因此 `offers_upgrade` 与方法相同。
4. `server_ok` 使应答非空（`server_ok_ne`）。所以输入分解为 `concat (map rser ans) ++ y`，且 `length y = length x'`。
5. `server_exchange_roundtrip` 使 RFC 读者在这个输入上读出 `ans`（`rsp_sim` 意义下），停在 `y`。内容由 `rs ~ ans ~ rs'` 得到。

所需的结构性假设：

| 假设 | 理由 |
| --- | --- |
| 只看 `EnabledRead` | 运行不到的输入上，读者可以任意 |
| `r_bad = false` | 否则 `XSafe` 对该连接没有要求 |
| `Env` | 部署范围，与 `DepRR` 相同 |
| 边界只能以长度给出 | 状态只记录 `length x'`；字节形式另需 `XSuffixOn`（`safety_characterization_bytes`） |

由于 `server_exchange_roundtrip` 对任何 profile 成立，必要方向对任何 `rp` 成立。所以 `EnabledRead` 上的观察合同对一个 `rp` 成立，当且仅当它对所有 `rp` 成立。

## SR3-09：充要条件与逻辑缺口

已证明：

```
RRSafeIn xr  ⟺  ObservableBoundaryContentOn (EnabledRead xr) xr rp          (safety_characterization)
RRSafeIn xr  ⟺  BoundaryContentOn (EnabledRead xr) xr rp，若 XSuffixOn      (safety_characterization_bytes)
RRReaderSafe xr ⟺ 所有部署中的上述合同                                         (reader_characterization)
RRReaderSafe xr ⟹ ReaderSafe xr（Bi）                                         (rr_bi_safe)
```

合同之间的蕴含（箭头左边推出右边）：

```
ExchangeRefinesOn RD ⇒ SafeRefinesOn RD ⇒ BoundaryContentOn RD ⇒ ObservableBoundaryContentOn RD
                                                                  ⇓ (EnabledRead ⊆ RD 时)
                                         ObservableBoundaryContentOn (EnabledRead) ⟺ RRSafeIn ⇒ ReaderSafe (Bi)
```

其中 `RD` 指 `ResponseDomain`。`ObservableBoundaryContentOn RD ⇒ RRSafeIn` 本身已直接证明（`obs_dom_sufficient`）。

| 命题 | 状态 |
| --- | --- |
| RR 中的充要条件 | 已证明 |
| 字节合同不必要 | 已证明（`byte_boundary_unnecessary`） |
| `ReaderSafe`（Bi）⟹ RR 中的观察合同 | **开放**。`ea3_transfer` 只有 Bi 到 RR 的前向模拟。Bi 只观察连接 0，它的可达状态是 RR 的一个子集，所以 Bi 的安全可能更弱。要闭合这一方向，需要在 Bi 上定义使能读取并重做 SR3-07，或者给出 RR 到 Bi 的反向模拟 |
| `RRSafeIn ⟹ ObservableBoundaryContentOn ResponseDomain` | **不期望成立，未证反例**。安全读者在运行不到的 `ResponseDomain` 输入上不受约束 |
| 带出错关闭的模型（`BStepE`） | **已证明（SR3 复审后补充）**。`BEErr` 与 `BEWait` 到达同一状态，错误码不进入状态。SR 的模拟（`drel_reach`、`drel_xsafe`，两侧取同一读者）直接给出 `reader_safe_err : ReaderSafe xr <-> ReaderSafeErr xr`，不需要扩展观察；`obs_reader_safe_err` 是观察合同下的结论。错误码被记录或发送之后的安全性需要更丰富的模型，不在本范围内 |

## SR3-10：审计

`scripts/check-assumptions.sh` 的 SR3 段列出 52 条定理（`ImplSR3` 的全部定理，以及 `ImplRR`、`ImplSD`、`ImplEA` 新增的 `_rc` 定理、`bc_mono`、`ciy_read_at`、`bc_rc`），全部 closed under the global context（无公理、无 Admitted）。

`impl-deps` 的根没有变化：SR3 的定理是读者参数化的刻画，不是新的实现实例。主线的 `int_safe` 等现在经 `_bc`、`_rc` 到达同一组引理。

SR3 之后，合同理论阶段性收束。下一步回到 C caller 组合、缓冲区重读与实现层 TCB。
