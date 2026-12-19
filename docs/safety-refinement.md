# SR：安全相关精化

RI 证明了 nginx 的交换读者不满足 `ExchangeRefinesOn ResponseDomain`（`ImplRI.ngx_not_refines_on`）。这个合同是 `XSafe` 的**充分**条件，所以「不满足合同」推不出「不安全」。SR 研究 `XSafe` 实际用到合同的哪些部分。

结论：
- 合同可以分成三部分：边界、内容、连接状态。
- `XSafe` 需要边界和内容。两者各有见证：去掉其中一项，在可达状态上 `XSafe` 不成立。
- 连接状态只需要单向：读者保持连接的地方，RFC 读者也保持。读者在 RFC 读者保持的地方关闭，不影响 `XSafe`。
- 据此定义的 `SafeRefinesOn` 严格弱于原合同，并且足以得到**原来的** `XSafe`。nginx 的 `Connection` 子串偏离（`x-close`）因此不再需要拒绝。

`XSafe`、`rsp_sim`、`ResponseDomain`、`ExchangeRefinesOn` 的定义都没有改。新的、较弱的合同用新名字 `SafeRefinesOn`。

代码在 `implementations/nginx/bridge/ImplSR.v` 与 `implementations/nginx/bridge/ImplSRWit.v`。

## 结论

| 编号 | 内容 | 定理 | 状态 |
| --- | --- | --- | --- |
| SR01 | 覆盖性与可执行性的缺口 | `ImplSR.reach_read_enabled_on`、`ciy_ans_tail`、`CoverAns`、`guarded_read_enabled` | 已证 |
| SR02 | `Err`、`More` 的状态转换 | `bstep_ev`、`err_no_read`、`BStepE`、`err_xsafe`、`guarded_xsafe_err` | 已证 |
| SR03 | 合同分解 | `XBoundaryOn`、`XContentOn`、`XConnOn`、`refines_on_iff` | 已证 |
| SR04 | `XSafe` 的依赖 | `xsafe_cnorm`；矩阵见下文 | 已证 |
| SR05 | 安全相关观察关系 | `XConnMonoOn`、`SafeRefinesOn`、`safe_on_single`、`single_safe` | 已定义 |
| SR06 | 完整精化蕴含安全相关精化 | `refines_safe` | 已证 |
| SR07 | 充分性：传到 `XSafe` | `safe_xsafe`、`safe_xsafe_err`（经 `xstar`、`drel_reach`、`drel_xsafe`） | 已证 |
| SR08 | 不可删除性 | `ImplSRWit.short_unsafe`、`drop_unsafe`、`xshort_parts`、`xdrop_parts`；`ImplSR.safe_not_refines`、`relaxed_safe`、`relaxed_not_refines` | 已证（一项开放，见下文） |
| SR09 | 新旧保证的关系 | `relaxed_xsafe`、`relaxed_adequate`、`guarded_relaxed`、`relaxed_reads_x`、`ir_lift` | 已证 |
| SR10 | 审计 | `check-assumptions.sh` 的 SR 段；`impl-deps.py`、`impl-deps-term.py` 加入根 `relaxed_xsafe` | 已完成 |

## SR01：覆盖性与可执行性

RI 文档说 `guarded_adequate` 加上 `reach_read_enabled` 就能得到可执行性。这个说法不对。`reach_read_enabled` 要求在整个 `ResponseDomain` 上 adequate，而受限读者只在子集 `CoverDomain` 上 adequate；子集上的覆盖推不出整个集合上的覆盖。`docs/response-implementation.md` 已改正。

`reach_read_enabled_on D` 只要求在 `D` 上 adequate，另加一个前提：当前状态未读的字节在 `D` 里。

`guarded_read_enabled` 把这个前提换成只关于后端下一个回答的部署条件 `CoverAns`：只有一个最终响应、请求不是 CONNECT、两种 Connection 读法一致、Content-Length 可解析。证明用到 `ciy_ans_tail`：可达状态上，下一个回答之后的字节满足 `BTail`。结论仍然只是**可执行**（enabledness），不是最终一定执行。

## SR02：`Err` 与 `More`

| 情形 | nginx | 模型（`BStep`） | SR 之后 |
| --- | --- | --- | --- |
| 读者返回 `Ok` | 交出响应 | `BRead` | 不变 |
| 读者返回 `Err`（畸形响应） | 给客户端 502，关闭上游连接 | **没有步**：连接一直等待 | `BStepE` 的 `BEErr`：上游连接置为关闭（`setdead`） |
| 读者一直返回 `More`（超时） | 给客户端 504，关闭上游连接 | 没有步 | `BEWait`：同上 |

- `bstep_ev`、`err_no_read`：模型中每个交出响应的步都是读者返回 `Ok` 的 `BRead`。等待中的 id 上读者返回 `Err` 或 `More` 时，任何一步都不交出响应。
- `err_xsafe`：在加入关闭步的模型 `BStepE` 中，满足原合同的读者仍得到 `XSafe`。`guarded_xsafe_err` 是 RI10 的对应版本。
- 证明方法：关闭只改变连接的 dead 标志，`XSafe` 不观察它（`drel_obs`）；dead 只会禁用 `BAccept`、`BRelease`、`BRead`。所以加入关闭步的运行，被不加关闭步的运行模拟（`drel_step`、`drel_reach`）。

对用户提出的五个问题：

1. 错误响应如何产生：nginx 自己生成 502/504。模型不记录这个响应，`XSafe` 的观察里只有后端响应的交付事件。
2. 连接是否关闭：是（`setdead`）。
3. 等待中的请求如何处理：留在 `r_pend`，此后不会再有响应。这是活性问题，安全性质不涉及。
4. 失败后能否复用：不能。`bidle` 要求 dead 为假，所以关闭后 `BAccept` 与 `BRelease` 都不可执行。
5. 错误路径是否保持安全不变量：是（`err_xsafe`）。

没有覆盖的：nginx 生成的 502/504 不在观察里；本模型只有一条上游连接，客户端在新连接上的后续请求不在 `ImplBi` 内。

## SR03、SR05：合同分解

对读者读出的 `Ok (rs, c) x'`，各部分要求 RFC 读者 `spec_exchange rp` 在同一输入上：

| 性质 | 要求 |
| --- | --- |
| `XBoundaryOn`（边界） | 读出某个交换，停在同一字节 `x'` |
| `XContentOn`（内容） | 读出 `rs'`，`Forall2 rsp_sim rs rs'` |
| `XConnOn`（连接，完全一致） | 连接状态同为 `c` |
| `XConnMonoOn`（连接，单向） | `is_keep c = true → is_keep c' = true` |

- `refines_on_iff`：`ExchangeRefinesOn D xr rp ↔ XBoundaryOn ∧ XContentOn ∧ XConnOn`。`spec_exchange` 是函数，三个存在量词指的是同一次读取。
- `SafeRefinesOn := XBoundaryOn ∧ XContentOn ∧ XConnMonoOn`。定义只用 `spec_exchange`，与 nginx 无关。

## SR04：`XSafe` 依赖什么

`XSafe = BSafe ∧ OutExact ∧ IdsExact ∧ NoDup`，`BSafe = VReq ∧ VResp`。只有 `VResp` 与 `IdsExact` 读响应事件。

| `XSafe` 的组成 | 读事件的哪些字段 | 依赖合同的哪一部分 | 证据 |
| --- | --- | --- | --- |
| `VReq`、`OutExact` | 不读响应事件 | 不依赖 | 定义 |
| `VResp` 的 `SDSafe (rends ans) vce vce` | `e_t` | 边界 | 没有单独见证 |
| `VResp` 的字节对齐 `firstn (e_t - e_s) ... = concat (map rser ans)` | `e_s`、`e_t` | 边界 | `short_unsafe` |
| `VResp` 的 `Forall2 rsp_sim ans (e_rs e)` | `e_rs` | 内容 | `drop_unsafe` |
| `IdsExact`、`NoDup` | `e_id` | 不依赖读者 | 定义 |
| 任何部分 | `e_c`（连接状态） | **不读** | `xsafe_cnorm` |

连接状态影响的不是观察，而是后续运行：读者保持连接时，下一个请求会在这条连接上发送。

## SR07：充分性

```coq
Theorem safe_xsafe early hostv part prof rp xr x :
  S.HostCfg hostv -> (forall b, concat (part b) = b) -> SafeRefinesOn ResponseDomain xr rp ->
  IR bst binit (BStep early hostv part (spec_full_mr prof) xr) x -> DepB x ->
  XSafe early hostv part prof (boix x).
```

`safe_xsafe_err` 是加入关闭步（`BStepE`）后的同一结论。证明不重做不变量，而是归约到 RC 的 `bi_impl_secure_exact_on`：

- `xstar xr rp` 读出 `xr` 的响应与边界。在 RFC 读者边界相同、并且至少同样保持连接时，它采用 RFC 读者的连接状态。
- `xstar_refines`：`SafeRefinesOn` 推出 `xstar` 满足原合同。
- `xstar_keep`、`drel_reach`：`xr` 的每次运行，被 `xstar` 的一次运行模拟。两者只差事件的连接状态，以及连接的 dead 标志（`xr` 一侧关得更早）。
- `drel_xsafe`：由 `xsafe_cnorm` 把 `XSafe` 传回。

## SR08：不可删除性

（SR2 修订：下表的「必要」应读作「不可删除」：去掉该部分、保留其余部分，存在不安全的读者。这比「每个安全读者都满足该部分」弱。见 `docs/minimal-contract.md`。）

| 合同部分 | 结论 | 证据 |
| --- | --- | --- |
| 边界 | **必要** | `xshort` 只错开边界（比 RFC 早停一个字节），内容与连接都和 RFC 一致（`xshort_parts`）。在可达状态 `sh15` 上，后端只写了合规回答，`XSafe` 不成立（`short_unsafe`）。RR09 的 `naive_leak` 也违反边界（同时违反内容） |
| 内容 | 对 `XSafe` **必要** | `xdrop` 只丢掉中间响应，边界与连接都和 RFC 一致（`xdrop_parts`）。在 `dr15` 上 `XSafe` 不成立（`drop_unsafe`） |
| 连接：读者关闭、RFC 保持 | **冗余** | `safe_xsafe`；`safe_not_refines` 给出满足 `SafeRefinesOn` 但不满足原合同的读者 |
| 连接：读者保持、RFC 关闭 | **冗余**（SR2） | `ImplSR2.bc_xsafe`：只要求边界与内容就推出 `XSafe`；`bc_not_safe`。适用范围见 `docs/minimal-contract.md` |

`drop_unsafe` 是一个关于 `XSafe` 本身强度的发现。`xdrop` 把客户端 0 自己的最终响应交给客户端 0，没有把一个请求的字节交给另一个客户端；但 `XSafe` 要求交出全部中间响应，所以仍判为不安全。nginx 丢弃 103 正是这种情况。要把它纳入保证，需要一个比 `XSafe` 弱的新性质（只比较最终响应），并且必须换用新名字。本阶段没有做。

## SR09：新旧保证的关系

| | RI（`ngx_guarded`） | SR（`ngx_relaxed`） |
| --- | --- | --- |
| 拒绝的输入 | 1xx、CONNECT、两种 Connection 读法不一致（双向） | 1xx、CONNECT、nginx 保持而 RFC 关闭（单向） |
| 满足的合同 | `ExchangeRefinesOn`（`guarded_refines_on`） | 只满足 `SafeRefinesOn`（`relaxed_safe`、`relaxed_not_refines`） |
| 覆盖 | `CoverDomain` | 至少同样多（`guarded_relaxed`、`relaxed_adequate`），另读 `x-close`（`relaxed_reads_x`） |
| 运行模型 | `BStep` | `BStepE`（含出错关闭），包含 `BStep` 的全部运行（`ir_lift`） |
| 结论 | `XSafe`（`guarded_xsafe`、`guarded_xsafe_err`） | **同一个** `XSafe`（`relaxed_xsafe`） |

保留的保证：`XSafe` 的全部内容。减少的只有前提：合同更弱，覆盖更大，模型多了一种步。没有任何保证被削弱。

仍然不在保证内的：
- 1xx 的处理（`ngx_reads_100`、`ngx_drops_103`），见 SR08 第二行；
- CONNECT/101；
- 「nginx 保持、RFC 关闭」这一方向，`ngx_relaxed` 仍然拒绝它；
- `NgxResp` 的头部行与头部处理仍是人工建模；
- 读取步只证明可执行，不证明最终执行。

## SR10：审计

- `scripts/check-assumptions.sh` 的 SR 段：`ImplSR.v`、`ImplSRWit.v` 的全部定理不依赖公理。
- `scripts/impl-deps.py`、`impl-deps-term.py` 把 `ImplSR.relaxed_xsafe` 加为根：21 条桥接引理都在其证明项中。
- 非空性：`ngx_relaxed` 读出 RI 的非空见证（`RI.guarded_not_vacuous` 与 `guarded_relaxed`），并在 `CoverDomain` 上 adequate（`relaxed_adequate`）；见证 `short_unsafe`、`drop_unsafe` 的运行都是可达状态，后端字节合规（`r_bad = false`）。
