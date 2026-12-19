# SR2：边界与内容合同

SR 证明了：只要求连接状态单向一致的合同 `SafeRefinesOn`，就足以推出原来的 `XSafe`。SR2 更进一步，把连接状态的比较完全去掉，只保留边界与内容，定义为 `BoundaryContentOn`（`ImplRR.v`）。结论如下：

- **充分：** `BoundaryContentOn` 足以推出原来的 `XSafe`。在加入 nginx 出错关闭步的模型上也成立（`ImplSR2.bc_xsafe`、`bc_xsafe_err`）。
- **更弱：** 它严格弱于 `SafeRefinesOn`（`bc_not_safe`）。
- **SR08 的开放问题：** 「读者保持、RFC 关闭」这一方向，对**本模型的** `XSafe` 不是必需的。

冻结的定义（`XSafe`、`VResp`、`rsp_sim`、`ResponseDomain`、`ExchangeRefinesOn`、`SafeRefinesOn`）都没有改动，原有定理的名字和语句也都保留，见下文 SR2-04 至 SR2-06。

代码在 `implementations/nginx/bridge/ImplSR2.v`，以及 `ImplRR.v`、`ImplSD.v`、`ImplEA.v` 中带 `_bc` 后缀的定理。SR3 起，这些节只假设使能读取处的合同 `ReadContractOn`（`_rc` 定理），`_bc` 定理是它们的实例，语句不变（`docs/safety-characterization.md`）。

## 结论

| 编号 | 内容 | 定理 | 状态 |
| --- | --- | --- | --- |
| SR2-01 | 区分充分性、不可删除性与必要性 | `Sufficient`、`Indispensable`、`ReaderSafe`、`bc_sufficient`、`boundary_indispensable`、`content_indispensable` | 已定义、已证 |
| SR2-02 | `BoundaryContentOn` | `ImplRR.BoundaryContentOn`、`refines_bc`、`ImplSR2.bc_iff`、`safe_bc` | 已证 |
| SR2-03 | 连接状态在原证明中的使用 | 见下文 | 已审计 |
| SR2-04 | 弱合同版本的 `ciy_read` | `ImplRR.ciy_read_bc` | 已证 |
| SR2-05 | 推广到 `ci_reach`、`ce_reach` | `ImplRR.ci_reach_bc`、`rr_e2e_indexed_bc`、`rr_e2e_bc`、`rr_deliver_bound_bc`，`ImplSD.ce_reach_bc`、`rr_sd_k3_resp_bc`、`rr_sd_k5_resp_bc` | 已证 |
| SR2-06 | 推广到 `int_secure`、`int_safe` | `ImplSD.int_secure_bc`、`ImplEA.int_safe_bc` | 已证 |
| SR2-07 | 推广到 `bi_impl_secure_exact` 与 `BStepE` | `ImplSR2.rr_model_secure_bc`、`rr_model_xsafe_bc`、`bc_xsafe`、`bc_xsafe_err` | 已证 |
| SR2-08 | 可达输入与全输入域 | `ReachRead`、`reach_read_dom` | 已定义、已证（强必要性开放） |
| SR2-09 | 合同强弱与不可删除性矩阵 | `bc_not_safe`、`xkeep_bc`、`min_bc`、`min_xsafe`、`relaxed_min` | 已证 |
| SR2-10 | 审计 | `check-assumptions.sh` 的 SR2 段；`impl-deps` 加入根 `min_xsafe` | 已完成 |

## SR2-03：连接状态在原证明中的使用

| 使用方式 | 位置 | 结论 |
| --- | --- | --- |
| 观察依赖 | `XSafe` 的各组成 | 不读事件的 `e_c`（`ImplSR.xsafe_cnorm`） |
| 状态转换依赖 | `RRead`/`BRead` 把连接的 dead 标志置为 `negb (is_keep c)`；dead 为假时，这条连接还能接收新请求（`RAccept`）并回到池中（`RRelease`） | 不变量 `CIy` 不约束 dead 标志，所以对任何 dead 取值都成立 |
| 证明技巧依赖 | SR 的模拟（`xstar`、`drel_reach`）把读者的运行映到满足原合同的读者上。这种映射只允许读者一侧更早关闭连接，所以需要单向条件 | 直接证明不变量时不需要这个条件 |

合同进入证明链只有一个入口：`ciy_read`。它的证明使用 RFC 读者读取成功、剩余字节相同和 `Forall2 rsp_sim`，从未使用连接状态相等。上层的 `ci_reach`、`ce_reach`、`int_secure`、`int_safe` 只通过 `ci_reach` 使用合同。

## SR2-04 至 SR2-07：推广的方式

`ImplRR` 的 `Content` 节、`ImplSD` 的 `Resp` 与 `Int` 节、`ImplEA` 的 `Safe` 节，现在都假设 `BoundaryContentOn`，节内定理改名为 `_bc`。原名字保留为实例，语句与原来完全相同：

```coq
Definition ci_reach early hostv part prof rp xr Hc Hp (Hx : ExchangeRefinesOn ResponseDomain xr rp) :=
  ci_reach_bc early hostv part prof rp xr Hc Hp (refines_bc _ _ _ Hx).
```

`int_secure`、`int_safe`、`rr_e2e` 等定理同样如此。所有下游文件（ImplEA3、ImplExact、ImplBi、ImplRC、ImplRI、ImplSR）没有改动，编译通过。

`Deploy` 记录没有改动。`ImplSR2` 在 `Model` 节里，以三个前提（`HostCfg`、`part`、`BoundaryContentOn`）重新给出 `rr_model_secure`、`rr_model_xsafe`，以及 `ImplBi` 实例上的 `bi_impl_secure_exact`：

```coq
Theorem bc_xsafe early hostv part prof rp xr x :
  S.HostCfg hostv -> (forall b, concat (part b) = b) -> BoundaryContentOn ResponseDomain xr rp ->
  IR bst binit (BStep early hostv part (spec_full_mr prof) xr) x -> DepB x ->
  XSafe early hostv part prof (boix x).
```

`bc_xsafe_err` 是加入出错关闭步（`BStepE`）后的同一结论。证明用 SR 的模拟，两个读者都取 `xr`。

## SR2-09：合同的强弱

证明了的蕴含（箭头左边推出右边）：

```
ExchangeRefines ⇒ ExchangeRefinesOn ResponseDomain ⇒ SafeRefinesOn ⇒ BoundaryContentOn ⇒ XSafe
                 (refines_on)                       (refines_safe)   (safe_bc)           (bc_xsafe)
```

| 蕴含 | 能否反向 | 证据 |
| --- | --- | --- |
| `ExchangeRefinesOn ⇒ SafeRefinesOn` | 不能 | `ImplSR.safe_not_refines`（`ngx_relaxed`） |
| `SafeRefinesOn ⇒ BoundaryContentOn` | 不能 | `bc_not_safe`（`xkeep`：读出 RFC 的响应与边界，总是保持连接；在 `Connection: close` 的响应上违反单向条件） |
| `BoundaryContentOn ⇒ XSafe` | 不能（SR3） | `ImplSR3.byte_boundary_unnecessary`（`xpad`：剩余字节倒序，长度相同，安全但不满足字节合同）；必要条件的刻画见 `docs/safety-characterization.md` |

nginx 读者的三个版本：

| 读者 | 拒绝 | 满足 | 结论 |
| --- | --- | --- | --- |
| `ngx_guarded`（RI） | 1xx、CONNECT、Connection 读法不一致（双向） | `ExchangeRefinesOn` | `guarded_xsafe` |
| `ngx_relaxed`（SR） | 1xx、CONNECT、nginx 保持而 RFC 关闭 | `SafeRefinesOn` | `relaxed_xsafe` |
| `ngx_min`（SR2） | 1xx、CONNECT | `BoundaryContentOn`（`min_bc`） | `min_xsafe` |

后一个读者能读出前一个读出的每一个交换，并且读法相同（`guarded_relaxed`、`relaxed_min`）。三者的结论是同一个 `XSafe`。

**这个结论的适用范围。** 模型中的后端，不管上一个回答是否带 `Connection: close` 或 101，都会按 `server_ok` 回答后续请求，也可能任意时刻关闭（`RFin`）。nginx 在 RFC 要求关闭时仍保持连接，在模型里只会让下一个请求等到一个合规回答或连接关闭，不会把字节错配。真实后端关闭连接或切换协议后，nginx 在这条连接上发送的请求得不到 HTTP 回答。这属于协议一致性与可用性问题，模型和 `XSafe` 都不刻画它。所以这个结论只说明本模型的 `XSafe` 不需要连接条件，不说明真实连接管理可以忽略协议的关闭要求。

## SR2-01、SR2-08：三种「需要」

| 概念 | 定义 | 本项目的结果 |
| --- | --- | --- |
| 充分 | `Sufficient P`：满足 `P` 的每个读者，所有可达状态都满足 `XSafe` | `BoundaryContentOn` 充分（`bc_sufficient`） |
| 不可删除 | `Indispensable Keep Drop`：存在满足其余部分、不满足该部分的读者，在某个可达状态上 `XSafe` 不成立 | 边界（`boundary_indispensable`）、内容（`content_indispensable`） |
| 必要 | 每个所有可达状态都满足 `XSafe` 的读者都满足 `P` | **未证明**，见下文 |

SR08 里的「必要」应读作「不可删除」，`docs/safety-refinement.md` 已据此改正。

**可达输入与全输入域。** `ReachRead early hostv part prof xr eof up m x` 指在 `xr` 自己的某个可达状态上，读者被给出的输入。它依赖读者本身。`reach_read_dom` 证明：读者满足 `BoundaryContentOn` 时，这些输入都在 `ResponseDomain` 内。反方向没有证明：`ResponseDomain` 允许任意满足 `server_ok` 的请求，其中有一些（例如 CONNECT）nginx 在 `Scope` 下不会转发。读者在这些不可达输入上可以与 RFC 不同，而任何运行都不会发现。所以「每个安全读者都在整个 `ResponseDomain` 上满足 `BoundaryContentOn`」可能不成立；本阶段没有构造反例，也没有证明。

开放的猜想（更精确的必要性）是：所有可达状态都满足 `XSafe` 的读者，在每个可达读取上都满足边界与内容。思路是，读取之后的状态满足 `XSafe` 时，`VResp` 对新事件要求字节恰好等于第 j 个回答的序列化、响应与之 `rsp_sim`，这正是边界与内容。但要对运行做归纳，证明前一状态的不变量 `CIy` 成立，而 `CIy` 目前由合同推出，需要改为由 `XSafe` 推出。本阶段没有完成。
