# RC：响应读者合同的收窄

主线模型里，nginx 读上游响应用的是参数 `xr`。到 IC 为止，安全定理假设全称合同 `ExchangeRefines xr rp`：对**任意**输入，`xr` 读出的交换，RFC 读者在 profile `rp` 下也读出同样的交换，并停在同一字节。RC 把这个假设收窄到良构后端能产生的输入上，同时保持结论不变。

代码在 `implementations/nginx/bridge/ImplRR.v`（定义与链上的定理）、`ImplSD.v`、`ImplEA.v`（链上的定理改用受限前提），以及 `ImplRC.v`（新增的定理）。

## 结论

| 编号 | 内容 | 定理 | 状态 |
| --- | --- | --- | --- |
| RC01 | IC08 的结论区分已证与条件性；`bi_impl_secure_exact` 加入依赖审计的根 | 见下文「RC01」 | 已完成 |
| RC02 | 响应输入域 `ResponseDomain`，不依赖 `xr` | `ImplRR.ResponseDomain`、`Interims`、`BTail` | 已定义 |
| RC03 | 受限合同 `ExchangeRefinesOn D xr rp` | `ImplRR.ExchangeRefinesOn` | 已定义 |
| RC04 | 全称合同蕴含受限合同 | `ImplRR.refines_on`、`refines_on_full`、`refines_on_mono`、`ImplEA.deploy_universal`、`ImplRC.bi_impl_secure_exact_universal` | 已证 |
| RC05 | 良构后端的可达读取状态落在输入域内 | `ImplRR.ciy_dom`、`ImplRC.reach_dom`、`reach_read_dom` | 已证 |
| RC06 | `XSuffix` 与语义精化分离 | `ImplRC.XSuffixOn`、`refines_on_suffix`、`suffix_on`、`on_not_suffix` | 已证 |
| RC07 | 受限合同下的 `ciy_read`、`ci_reach` | `ImplRR.ciy_read`、`ci_reach`（前提已改） | 已证 |
| RC08 | 受限合同下的 `int_secure`、`int_safe` | `ImplSD.ce_reach`、`rr_sd_k3_resp`、`rr_sd_k5_resp`、`int_secure`，`ImplEA.int_safe`（前提已改，结论不变） | 已证 |
| RC09 | 受限合同传到 `XSafe` 与 `bi_impl_secure_exact` | `ImplEA.Deploy.d_reader` 改为受限合同；`ImplRC.bi_impl_secure_exact_on` | 已证 |
| RC10 | 非空性、覆盖性、假设与依赖审计 | `ImplRC.dom_nonempty`、`dom_spec_reads`、`adequate_on_reads`、`reach_read_enabled`、`never_on_vacuous`、`refuse_not_adequate`、`spec_on`、`ngx_witnesses_outside`、`ngx_witnesses_on`；脚本检查见文末 | 已证 |

## RC01：IC08 结论的准确表述

IC08 的四条 `ngx_not_refines_*` 形状是

```coq
accepts_r (ngx_resp lim0 eof get w) /\ (xr eof up get w = Ok (rs, c) x' -> ~ ExchangeRefines xr rp)
```

前一半已证：nginx 的单响应模型 `NgxResp.ngx_resp` 在见证 `w` 上读出响应，而任何 RFC profile 都读不出（`NgxResp.ngx_resp_dev_*`）。后一半是条件性的：**如果**完整交换读者 `xr` 在 `w` 上返回 `Ok`，它就不满足全称合同。没有定理把单响应模型 `ngx_resp` 与完整交换读者 `xr` 联系起来，所以「nginx 真实读者不满足全称合同」只在「真实读者在见证上的行为与 `ngx_resp` 一致」这个未证前提下成立。`docs/impl-closure.md` 的 IC08 与 IC10 已按此改写。

RC 之后，这些反驳与主定理无关：四个见证都不在 `ResponseDomain` 内（`ngx_witnesses_outside`），而在四个见证上都读出东西的读者 `xngx rp` 仍满足 `ExchangeRefinesOn ResponseDomain`（`ngx_witnesses_on`）。

依赖审计：`scripts/impl-deps.py` 与 `scripts/impl-deps-term.py` 的根加入了 `ImplExact.bi_impl_secure_exact`（共十个根），`docs/assurance-closure.md` 的表多了一列。

## RC02：响应输入域

```coq
Definition Interims (a : request) (cur : list response) : Prop :=
  Forall (fun r => interim (rsp_status r) = true /\ one_ok a r = true) cur.

Definition BTail (y : bytes) : Prop :=
  exists l cur, y = W l ++ concat (map rser cur) /\
    Forall (fun rs => exists a, server_ok a rs = true) l /\ exists a, Interims a cur.

Inductive ResponseDomain (eof up : bool) (m : bytes) : bytes -> Prop :=
| RDAns a ans y : server_ok a ans = true -> offers_upgrade a = up -> req_method a = m -> BTail y ->
    ResponseDomain eof up m (concat (map rser ans) ++ y)
| RDInt a cur : offers_upgrade a = up -> req_method a = m -> Interims a cur ->
    ResponseDomain eof up m (concat (map rser cur))
| RDNil : ResponseDomain eof up m [].
```

nginx 为请求 `a` 读响应时（`up`、`m` 是 `a` 的 Upgrade 提议与方法），输入是以下三种之一：

- 对 `a` 合规的一个回答（`server_ok`，RFC 9110）的序列化，后面跟着若干合规回答和下一个回答的临时响应；
- 只有对 `a` 合规的临时响应；
- 空。

定义只用到后端规则（`server_ok`、`one_ok`）、序列化 `rser` 和协议状态（`a` 的 Upgrade 与方法），不提任何读者。所以输入是否在域内与 `xr` 无关，不存在「用实现与规格一致来定义域」的循环。`eof` 不受限制。

## RC03、RC04：受限合同

```coq
Definition ExchangeRefinesOn D xr rp : Prop :=
  forall eof up m x rs c x', D eof up m x -> xr eof up m x = Ok (rs, c) x' ->
    exists rs', spec_exchange rp eof up m x = Ok (rs', c) x' /\ Forall2 rsp_sim rs rs'.
```

与 `ExchangeRefines` 的唯一区别是多了 `D eof up m x` 这个前提。边界（同一个剩余 `x'`）、连接状态（同一个 `c`）与响应等价（`rsp_sim`）的要求都保留。

`refines_on`：全称合同蕴含任意域上的受限合同。`refines_on_full`：全域上的受限合同就是全称合同。`refines_on_mono`：域越小合同越弱。已有的全称实例（`rfc_refines`、`refines_spec`，以及 `ImplEAWit`、`ImplSDWit` 的实例）都经 `refines_on` 继续使用；`ImplEA.deploy_universal` 由全称合同构造 `Deploy`。

## RC05：可达读取状态在域内

`ciy_dom`：连接不变式 `CIy` 成立且后端只写了回答（`r_bad = false`）时，读者在当前位置拿到的字节 `skipn (r_pos y) (r_in y)` 在 `ResponseDomain` 内。`a` 取后端接下来要回答的请求。

`reach_dom`：在 `pool_secure` 的适用范围内（`HostCfg`、`part`、`Bound`、`Scope`），对每个可达状态、每个 `r_bad = false` 且有请求在等待的连接，nginx 的读取输入在域内。这里用到的 `up`、`m` 取自 nginx 为队首 id 写出的请求 `fr k`，由 `ctx_head` 与 `offers_upgrade_sim` 连到后端读到的请求。

这条定理以 `ExchangeRefinesOn ResponseDomain xr rp` 为前提，原因是读位置 `r_pos` 由此前的读取决定，要靠归纳说明此前每次读取都停在回答边界。这是对运行的归纳，不是循环定义：域的定义里没有 `xr`。`reach_read_dom` 是推论：模型实际执行的每次读取都满足受限合同的前提。

## RC06：字节后缀与语义精化分开

| 前提 | 用到它的定理 |
| --- | --- |
| `ExchangeRefinesOn ResponseDomain xr rp` | `ciy_read`、`ci_reach`、`rr_e2e`、`rr_e2e_indexed`、`rr_deliver_bound`、`ce_reach`、`rr_sd_k3_resp`、`rr_sd_k5_resp`、`int_secure`、`int_safe`，以及经 `Deploy` 的 `rr_model_secure`、`rr_transfer`、`rr_model_xsafe`、`xr_transfer`、`bi_impl_secure`、`bi_impl_secure_exact` |
| `XSuffix xr`（全称，纯字节性质） | `tile_of_read`、`rr_resp_tiles`、`rr_instance_resp`、`rrlate_fin_drained`、`rrlate_fin_no_delivery`、`rrlate_accept_unanswered`（响应区间与关闭后的冻结；不在安全链上） |
| `ExchangeRefines xr rp`（全称） | 只剩 `rr_exchange_shape_xr`（任意连接上一次交换的形状，包括 `r_bad = true` 的连接），以及 `refines_complete_agree` 等 RRC 的合同代数 |

安全链上没有一条定理需要 `XSuffix`。`refines_suffix`（全称合同推出 `XSuffix`）保留。受限合同只在域内给出后缀性质（`refines_on_suffix`），推不出 `XSuffix`：`on_not_suffix` 中的读者 `xstall` 在 `w_sp_code` 上什么也不消费就返回 `Ok`，却满足受限合同。所以需要 `XSuffix` 的定理保留它作为单独的前提。对真实读者来说，它是「只消费缓冲区前缀、且至少一个字节」这样的字节性质，与语义无关。

## RC07–RC09：链上的定理

`ImplRR` 的 `Content`、`ImplSD` 的 `Resp` 与 `Int`、`ImplEA` 的 `Safe` 这几节，假设 `Hx` 都从 `ExchangeRefines xr rp` 改成 `ExchangeRefinesOn ResponseDomain xr rp`。`ImplSD.rr_sd_k5_resp`、`rr_sd_free_resp` 的显式前提同样改了。`ciy_read` 的证明先用 `ciy_dom` 说明输入在域内，再用受限合同。其余证明没有改动，因为它们只经 `ci_reach` 使用读者合同。

结论没有变：`IntSafe`、`BSafe`、`XSafe`、`OutExact`、`IdsExact` 的定义一字未改，定理的结论部分也一字未改。前提变弱，所以每条定理都比原来强。本阶段**没有任何削弱**，因此没有要单独记录的研究发现。

`Deploy` 的 `d_reader` 现在是 `ExchangeRefinesOn ResponseDomain xr rp`。所以 `ImplEA3.rr_model_secure`、`rr_transfer`，`ImplExact.rr_model_xsafe`、`xr_transfer`、`bi_impl_secure_exact`，以及 `ImplBi.bi_impl_secure` 都只依赖受限合同。`ImplRC.bi_impl_secure_exact_on` 把三条部署前提逐条写出，结论是 `XSafe`，其中包括完整写出 `OutExact` 和全局 id 性质 `IdsExact`、`NoDup x_ids`。

## RC10：非空性与覆盖性

受限合同只约束成功的读取，所以永不成功的读者也满足它（`never_on_vacuous` 前一半）。覆盖性与安全分开，单独证明。覆盖性用的是已有的 `ExchangeAdequate xr rp D`：在 `D` 上，RFC 读者成功时 `xr` 也成功，剩余与连接状态相同。

| 定理 | 内容 |
| --- | --- |
| `dom_nonempty` | 域里有非空输入（`ImplRRWit` 的回答 `rB`），任何 profile 的 RFC 读者都能把它完整读完 |
| `dom_spec_reads` | 域里的每个回答，任何 profile 的 RFC 读者都读出它（`rsp_sim` 意义下），并停在它的末尾 |
| `spec_on` | RFC 读者既满足受限合同，又在域上 adequate |
| `adequate_on_reads` | 满足受限合同且在域上 adequate 的读者，读出域里的每个回答，停在它的末尾，读出的响应与回答 `rsp_sim` |
| `never_on_vacuous` | 永不成功的读者满足受限合同，但在域上不 adequate |
| `refuse_not_adequate` | 更一般地，只要在域里某个回答上不按边界读出，读者就不 adequate；永远拒绝的读者因此被排除 |
| `reach_read_enabled` | 在可达状态上，连接的后端已写出 nginx 尚未读的回答、且 nginx 正在等它时（有等待的 id，连接未停用，租约忙），满足两条合同的读者使读取步 `RRead` 可以执行；它读出那个回答，并停在回答末尾 |

所以「受限合同 + 域上 adequate」排除了空域，也排除了永远拒绝的平凡实例。`reach_read_enabled` 进一步说明，这两条合同在模型的可达状态上确实推动响应交付。

## 假设与依赖审计

- `scripts/check-assumptions.sh` 新增 RC 块，29 条定理全部闭合（无公理）。
- `scripts/impl-deps.py`（源码级）与 `scripts/impl-deps-term.py`（证明项级）：十个根（加入 `bi_impl_secure_exact`）。`ExchangeRefines` 列入「未用到」：任何根的依赖闭包都不含全称合同。脚本在 CI 里检查这一点。
- 部署前提的清单：`HostCfg hostv`、`concat (part b) = b`、`ExchangeRefinesOn ResponseDomain xr rp`。环境前提：`Bound`、`Scope`。逐连接前提：`r_bad = false`。

## 还没有做的

- nginx 真实读者在 `ResponseDomain` 上的精化（头部行走 `allow_underscores`、上游处理函数 `uhandle`、1xx 处理）。状态行已有 C 级证据（IC08）。下一阶段是「响应实现精化」。
- `NgxResp.ngx_resp_dev_1xx`（1xx 带 Content-Length）的输入是否在域内，本阶段没有分析。
- `rr_exchange_shape_xr` 仍用全称合同，因为它对 `r_bad = true` 的连接也下结论。它不在安全链上。
