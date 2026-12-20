# PS-III-B：HTTP 组合定理实例化（PS51–PS60，PS-F13、PS-F14）

PS-III-A 的 HTTP 实例只有一半：`PSH1Compose` 的跳类型是 `qwrite → fview`，即后端读到什么；下一跳的输入仍是 `qwrite`。要得到多跳 HTTP 组合保证，还需要说明中间组件怎样把已经读到的请求重新写出，以及这一步满足什么合同。PS-III-B 把中间组件写成「读方 + 写方」，把 PS-III-A 的 `integ_comp`、`integ_chain` 实例化到 HTTP/1.1 的实际消息类型上，并用已有的读方忠实性与写方正确性证明给出非空实例。

| 文件 | 内容 |
| --- | --- |
| `theories/PSH1Chain.v`（新） | PS51–PS59：中间组件 `relay`、两条义务 `RwOk`（写出类包含）与 `RwPres`（视图保持）、两跳与有限链的 HTTP 组合定理、RFC 参考模型与 nginx、HAProxy 函数模型的认证中继、非空实例、两条义务的独立性 |
| `theories/PSCompose.v`（PS-F13 增补） | 受限版本 `KeepsOn`、`keeps_keepson`、`integ_policy_on`、`keepson_not_keeps`；`keeps_iff_all_hops` 的右端改为 `KeepsOn W`；`outputs_comp`、`outputs_chain` |

计数（`scripts/check-ps.sh` 的规则）：`PSH1Chain` <!-- ps-count: PSH1Chain = 23 --> 23 条，`PSCompose` 增加 5 条，本阶段新增 28 条；PS 累计 <!-- ps-count: PSDefs PSH1 PSConform PSH1Conform PSAdequacy PSH1Adequacy PSRealize PSH1Realize PSCompose PSH1Compose PSH1Chain = 275 --> 275 条。全部在全局上下文下闭合，没有 `Admitted`、公理或参数。PS-II 的冻结定义与陈述没有改动。

## PS-III-A 表述修正

- **PS-F13（全局 `Keeps` 与受限 `Keeps`）。** `Keeps P P' R` 对所有 `n m` 要求 `R n m → P m → P' n`；`keeps_iff_all_hops` 的必要方向只给出对 `W` 中的 `m` 成立。新增 `PSCompose.KeepsOn W P P' R`，`keeps_needed`、`keeps_iff_all_hops` 的结论改为 `KeepsOn W`；`integ_policy_on` 说明 `KeepsOn W` 已经充分；`keepson_not_keeps` 给出 `KeepsOn W` 成立而 `Keeps` 不成立的见证，所以不受限的 `Keeps` 只是充分条件。`docs/ps-v5.md` 的 PS44、PS46、PS50 及入口文档已同步。
- **PS-F14（充分条件与必要条件）。** `Refine.compose` 证明的是 L2 ∧ L3 ⇒ G1，没有证明 G1 ⇒ L2 ∧ L3；`integ_comp_needs_outputs` 证明去掉 `Outputs` 后一般组合定理不成立，没有证明每个安全系统都必须满足当前形式的 `Outputs`。`docs/ps-v5.md` 的 PS46、PS47、PS48、PS49、PS50 中「需要」「不能省」统一改为：L2 与 L3 是已经证明的充分条件，其必要性及更弱的替代合同仍需独立评价。本报告同样只陈述充分条件，必要性一律未证明。

## PS51 HTTP 组合接口盘点

| 类型 | 定义 | 含义 |
| --- | --- | --- |
| `bytes` | `Bytes` | 连接上的字节 |
| `qwrite` | `ReqFwd.qwrite`：`qw_hx`、`qw_m`、`qw_t`、`qw_fs`、`qw_fr`、`qw_body` | 一个组件写出的一条请求（方法、目标、字段、分帧方式、内容） |
| `view` | `bytes * bytes * bytes` | 读方返回的方法、目标、内容；`Refine.obs` 与之相同 |
| `fview` | `TwoHop.fview`：方法、目标、字段、内容 | 带字段的读方视图 |
| `request` | `Spec.request` | 参考语义中的完整请求 |

| 转换 | 方向 | 已有正确性 |
| --- | --- | --- |
| `qw_bytes`、`qstream` | `qwrite → bytes` | `qser_roundtrip` |
| `be_spec q`、`be_ngx lim`、`be_hap`（经 `be_stream`） | `bytes → view` | `faithful_spec`、`faithful_ngx`、`faithful_hap`：在 `qw_ok` 写出上忠实 |
| `qw_view` | `qwrite → view` | 定义 |
| `TwoHop.fbe_spec`、`fbe_ngx` | `bytes → fview` | `ffaithful_spec`、`ffaithful_ngx`（字段相差 `fs_sim` 或 `nview`） |
| `Pair.ngx_fwd`、`Pair.hap_fwd_req` | 读到的请求部件 → `qwrite` | `ngx_fwd_is_qser`、`hap_fwd_is_qser`：写出在 `qw_ok` 内，方法、目标、内容不变 |

缺的一环是 `view → qwrite`：PS52 用已有写方补上。

## PS52 中间转发合同

中间组件 `relay_t = (r_be, r_fuel, r_rw)`：用读方 `r_be` 读上一跳的字节，得到 `view` 列表，再用写方 `r_rw : view → qwrite` 逐条写出（`PSH1Chain.relay`）。最后一个组件只读（`wire`）。链 `run_http chain be fuel` 是依次经过各中继再由 `be` 读取。

它对应 PS-III-A 的跳：中继是 `hop qwrite qwrite`，末端是 `hop qwrite view`。`MidChain.v` 已有执行语义层面的中间组件框架（`mid_trace_safe`：交错执行下后端提交是前端写出的 `R_mid` 前缀）；本阶段是流层面的列表模型，两者之间的形式对应没有建立（PS-Open-10）。

## PS53 输入域与输出域

输入域是 `qw_ok`：`qser` 的写出条件，已有的读方都在这个类上忠实。中间组件的写出类闭合义务是

> `RwOk rw`：对每个 `qw_ok` 的写出 `w`，`rw (qw_view w)` 仍是 `qw_ok`。

`relay_outputs`：读方忠实且 `RwOk` 时，中继满足 `PSCompose.Outputs qw_ok qw_ok`。`RwOk` 只要求写方对**读到的视图**正确，不要求对任意视图正确。

## PS54 语义关系复合

重新编码前后保持的请求属性是视图（方法、目标、内容）：

> `RwPres rw`：对每个 `qw_ok` 的写出 `w`，`qw_view (rw (qw_view w)) = qw_view w`。

逐跳关系取 `ViewEq w' w := qw_view w' = qw_view w`，它自反、传递，所以沿链复合仍是 `ViewEq`；与末端读方的关系 `o = qw_view w'` 复合后，端到端关系是 `o = qw_view w`。

**不保持的属性。** 字段（包括 Host）、分帧方式（Content-Length 或 chunked）与连接相关字段都不在视图内，本阶段的中继也不转发客户端字段。依赖这些属性的策略不由本阶段的定理覆盖（PS-Open-08）。

## PS55 RFC 参考模型实例

`canon_relay q hostv fuel`：任一 RFC profile `q` 的读方 `be_spec q`，加上规范的 Content-Length 写方 `rw_ngx hostv`（`Pair.ngx_fwd` 在不转发客户端字段、缓冲开启时的形状）。`canon_relay_ok`：`hostv` 是合法 Host 值（`NgxHostOk`）时，它满足 `HopCertified` 与 `InterfaceOK`。

## PS56 已有实现模型连接

| 中继 | 读方 | 写方 | 复用的证明 | 证据范围 |
| --- | --- | --- | --- | --- |
| `canon_relay q` | `be_spec q`（任一 profile） | `rw_ngx hostv` | `faithful_spec`、`ngx_fwd_is_qser` | 参考模型 |
| `ngx_relay lim` | `be_ngx lim` | `rw_ngx hostv` | `faithful_ngx`、`ngx_fwd_is_qser` | nginx 函数模型 |
| `hap_relay` | `be_hap` | `rw_hap hostv`（自带 Host 字段） | `faithful_hap`、`hap_fwd_is_qser` | HAProxy 函数模型 |

三个中继都是函数模型层面的结论。nginx 读方另有源码层面的桥接（`vst-link.md`），本阶段没有使用；写方没有源码精化。真实部署中代理会转发客户端字段、可能使用 chunked、受配置影响，这些都不在本阶段内。

可以直接采用的已有保证：读方忠实性（三个读方在 `qw_ok` 上）与写方正确性（`ngx_fwd_is_qser`、`hap_fwd_is_qser`：`ngx_fwd_ok`、`hap_fwd_ok` 成立时写出在 `qw_ok` 内，方法、目标、内容不变）。`ReqFwdDev` 中更宽的写出类 `qw_ok_dev`、`qw_ok_ctl` 上也有忠实性（`faithful_dev_ngx`、`faithful_ctl_spec`），但对应的中继写方没有实例化，记为 `UNKNOWN`。

## PS57 `Outputs` 实例化

`rw_ngx_ok`、`rw_hap_ok`：在 Host 值合法的条件下，两个写方都满足 `RwOk` 与 `RwPres`。证明只用 `qw_ok` 中 `qser_ok` 的方法、目标部分（`qser_ok_parts`）和已有的 `ngx_fwd_is_qser`、`hap_fwd_is_qser`。由 `relay_outputs` 得到三种中继的 `Outputs qw_ok qw_ok`。这部分解决了 PS-Open-07：在视图层面、`qw_ok` 类上、函数模型中，nginx 与 HAProxy 写方的写出类落在三种读方的忠实类中。

## PS58 两跳 HTTP 组合定理

```coq
Theorem http_two_hop r be fuel :
  HopCertified r -> InterfaceOK r -> faithful be ->
  PSCompose.Integ qw_ok (fun o w => o = qw_view w) (fun ws => wire be fuel (relay r ws)).
```

前端写出 `qw_ok` 的请求，中继读后重新写出，末端读方读到的是前端转发请求视图的前缀。证明是 `PSCompose.integ_comp` 的实例：`relay_integ` 给出第一跳，`relay_outputs` 给出 `Outputs`，`wire_integ`（`ReqFwd.be_stream_prefix`）给出第二跳。

## PS59 多跳 HTTP 组合归纳

```coq
Theorem http_chain_integrity (chain : list relay_t) be fuel :
  Forall HopCertified chain -> Forall InterfaceOK chain -> faithful be ->
  PSCompose.Integ qw_ok (fun o w => o = qw_view w) (run_http chain be fuel).
```

- 初始类 `ValidInitialClass` 是 `qw_ok`，已有的前端写出类都在其中（`Pair.ngx_front_ok`、`hap_front_ok`）。
- `CertifiedHop` 是 `HopCertified`：读方忠实且写方保持视图，两者都是局部性质，不提整条链，也不提端到端性质。
- `InterfacesCompatible` 是 `InterfaceOK`：写出类包含。本阶段所有接口都是 `qw_ok`，所以兼容性逐个中继陈述即可。
- 证明是 `PSCompose.integ_chain`（`ViewEq` 自反传递）、`outputs_chain` 与 `integ_comp` 的组合，没有把端到端安全写入前提。
- `http_chain_policy`：对视图上的策略，前端逐条满足时末端读到的每条都满足。
- **非空。** `chain_nonempty`：`[canon_relay strict; ngx_relay 4096; hap_relay]` 三个中继都满足前提，一条 `GET /` 请求经过它们后被 `be_spec strict` 读出，等于原请求的视图。
- **前提独立。** `rwok_independent`：保持视图但丢掉 Host 字段的写方满足 `RwPres`、不满足 `RwOk`；`rwpres_independent`：写出合法但丢掉内容的写方满足 `RwOk`、不满足 `RwPres`。两个前提互不蕴含，所以都不是多余的。这只说明前提不冗余，不说明违反前提的系统不安全，也不构造攻击。

## PS60 HTTP 组合保证矩阵

| 组合 | 已证结论 | 显式合同 | 证据范围 | 未完成义务 |
| --- | --- | --- | --- | --- |
| 前端 → RFC 读方（单跳） | 视图前缀（`wire_integ`） | 前端写出在 `qw_ok` | 参考模型 | — |
| 前端 → 任意认证中继链 → 忠实读方 | 视图前缀（`http_chain_integrity`） | 每个中继 `HopCertified ∧ InterfaceOK`；末端忠实 | 模型 | 必要性未证明 |
| 参考中继链（`canon_relay`） | 同上，前提已证 | `hostv` 合法 | 参考模型 | — |
| nginx、HAProxy 作为中继 | 同上，前提已证（`ngx_relay_ok`、`hap_relay_ok`） | `hostv` 合法；不转发客户端字段；Content-Length 分帧 | 函数模型 | 转发客户端字段的写方；chunked 写方；源码精化 |
| 视图上的策略沿链保持 | `http_chain_policy` | 同上 | 模型 | — |
| Host 及其他字段上的策略沿链保持 | — | — | — | `UNKNOWN`（PS-Open-08，`fview` 层面的链） |
| 更宽写出类（`qw_ok_dev`、`qw_ok_ctl`）上的链 | — | — | — | `UNKNOWN`（PS-Open-07 剩余部分） |
| 流层面链与执行语义层面 `MidChain` 的对应 | — | — | — | `UNKNOWN`（PS-Open-10） |
| HTTP/2、HTTP/3 中继 | — | — | — | 不在本阶段 |

**开放问题。**

| 编号 | 问题 | 状态 |
| --- | --- | --- |
| PS-Open-07 | HTTP 组件之间的写出类闭合 | **部分解决**：视图层面、`qw_ok` 类、函数模型、不转发客户端字段时已证（PS57）。转发客户端字段、chunked 写方与更宽写出类为 `UNKNOWN` |
| PS-Open-08 | Host 以外的策略保持 | `UNKNOWN`；需要 `fview` 层面的中继 |
| PS-Open-09 | 防御合同的最弱形式 | `UNKNOWN` |
| PS-Open-10 | 本阶段的流层面链与 `MidChain` 执行语义层面中间组件框架之间的形式对应 | `UNKNOWN` |

无法建立的组合保持 `UNKNOWN`，不解释为系统不安全。
