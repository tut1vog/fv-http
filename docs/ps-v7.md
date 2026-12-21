# PS-III-C1：字段感知的 HTTP 组合与策略保持（PS61–PS70）

PS-III-B 的有限链定理只保持视图 `(Method, Target, Body)`。前端对 Host 或其他字段做过的校验，经过中继的解析、重新编码与转发之后，在什么条件下仍对后端有效？PS-III-C1 把观察扩展到字段，给出四类字段保持合同、字段感知中继的义务、单跳与多跳的字段策略保持定理，并以 Host 为例给出参考模型链的非空正面实例。

| 文件 | 内容 |
| --- | --- |
| `theories/PSH1Field.v`（新） | PS62–PS69：字段观察及其到视图的投影；四类字段合同；字段感知中继与三条义务；有限链上的字段级组合与策略保持；Host 转发与 Host 改写中继；非空参考链 |

计数（`scripts/check-ps.sh` 的规则）：`PSH1Field` <!-- ps-count: PSH1Field = 41 --> 41 条，本阶段新增 41 条；PS 累计 <!-- ps-count: PSDefs PSH1 PSConform PSH1Conform PSAdequacy PSH1Adequacy PSRealize PSH1Realize PSCompose PSH1Compose PSH1Chain PSH1Field = 316 --> 316 条。全部在全局上下文下闭合，没有 `Admitted`、公理或参数。PS-II 冻结定义与陈述、此前各阶段的 PS 文件都没有改动。

本报告的所有组合结论都是充分条件；必要性只在 `PSCompose.keeps_iff_all_hops` 的量词下成立，本阶段没有新增必要性结论。

## PS61 字段语义盘点

| 已有对象 | 位置 | 含义 | 在本阶段的角色 |
| --- | --- | --- | --- |
| `fview = bytes * bytes * list field * bytes` | `TwoHop` | 读方报告的方法、目标、字段、内容 | 字段观察 `V_F` |
| `fbe_spec q`、`fbe_ngx lim` | `TwoHop` | 报告字段的 RFC 读方与 nginx 读方 | 中继与末端的读方 |
| `ffaithful_on P R be` | `TwoHop` | 在写出类 `P` 上，读到的字段与写出的字段满足 `R` | 读方的局部合同 |
| `fs_sim`（`SpRun`）：名字相同、值经 `sq` 后相同 | `ffaithful_spec` | RFC 读方在 `qw_ok_ctl` 上的字段关系 | 规范化保持 `FNorm sq` |
| `nview_rel`：读到的是 `NgxHeaders.nview` 过滤后的列表 | `ffaithful_ngx` | nginx 只保留名字全由字母、数字、`-` 组成的字段 | 对这些名字原样保持，其余丢弃 |
| `fs_sim_values`、`nview_values`、`nview_hides` | `TwoHop` | 按名字取值时的上述关系 | 读方的字段合同（PS66） |
| `sees_host_spec`、`sees_host_ngx`、`pair_hosts`、`validation_each_safe` | `TwoHop` | Host 的单跳保持与 Host 校验 | PS66 的单跳基础 |
| `IPFieldAudit.ngxa_guar`、`ngxa_fields` | IP | nginx 的 IP 层合同：保留 `ngx_kept` 名字的字段，Host 改为配置值，删除 `ngx_removed` | 完整 nginx 写方的字段合同（IP 模型；与 `qwrite` 中继的连接未建立） |
| `IPCompose.comp` | IP | 关系复合 | 合同沿链复合 |
| `PSCompose.KeepsOn`、`integ_policy_on` | PS-III-A/B | 受限的策略保持条件 | PS67 |

## PS62、PS63 字段感知观察与观察精化

- 字段观察 `V_F = fview`，遗忘字段的投影 `fproj : V_F → V`。`sees_proj`：读方对写出 `w` 的字段观察，投影后就是 `qw_view w`。
- `field_view_integ`：字段级完整性 `Integ P (sees R) h` 推出视图级完整性 `Integ P (o = qw_view w) (map fproj ∘ h)`。这是 PS-III-B 的结论关系，所以字段级结果覆盖原有结果（经 `integ_map`）。
- `spec_proj`、`ngx_proj`：两个字段读方投影后恰是 PS-III-B 使用的 `be_spec q`、`be_ngx lim`。
- 与 PS-II-C 的连接：`obs_finer`：字段观察 `fobs` 比视图 `qw_view` 更细（`PSRealize.factor_finer`）。`host_not_view_expressible`：「Host 等于 `a`」在 `qw_ok` 上对视图不可表达（`PSRealize.UnrepW` 与 `unrepw_not_expressible`）。两个 `qw_ok` 写出视图相同、Host 不同，所以任何 Host 策略都不能在 PS-III-B 的观察上陈述，必须扩展观察。

## PS64 字段保持合同

`fkind` 给出四类合同，`fk_rel k seen written` 说明一步之后的字段值 `seen` 与之前的 `written` 的关系：

| 合同 | `fk_rel` | 策略保持条件（`VKeeps T P P'`：`T a b ∧ P b ⇒ P' a`） | 依据 |
| --- | --- | --- | --- |
| `FExact` | `seen = written` | 任何 `P` 原样保持 | `exact_keeps` |
| `FNorm N` | `map N seen = map N written` | 只依赖 `map N` 的策略保持 | `norm_keeps` |
| `FRewrite f` | `seen = f written` | ⇔ 对每个 `b`，`P b ⇒ P' (f b)`；前后策略可以不同 | `rewrite_keeps_iff` |
| `FFree` | 无约束 | 仅用 `FFree` 合同推理时：前端策略可满足的条件下，⇔ `P'` 对一切值成立（这是对合同的刻画，不是对具体写方的刻画；具体写方是否满足更强的字段合同需要独立证明，PS-F16） | `free_keeps_iff` |

复合（`IPCompose.comp T2 T1`：先 `T1` 后 `T2`）：`FExact` 是两侧单位元（`fk_comp_exact_l`、`fk_comp_exact_r`）；`FRewrite g ∘ FRewrite f = FRewrite (g ∘ f)`（`fk_comp_rewrite`）；`FNorm N` 对自身封闭（`fk_comp_norm`）；任何合同与 `FFree` 复合后蕴含 `FFree`（`fk_comp_free`；这是单向蕴含，不是等价，也不说明复合关系不能满足更强的合同，PS-F16）。

Host 是 `FRewrite` 的典型例子：固定 Host 重写不保证原始 Host 值保持，不能声称「原始 Host 始终保持」。这不排除策略保持（PS-F15）：对固定值 `h`、在 `P` 可满足时，`rewrite_keeps_iff` 化为 `P' [h]`。若后端策略对配置的 Host 成立，则可以获得相应的策略保证，该保证可能独立于前端校验（见 [`ps-v8.md`](ps-v8.md) 的 PS75、PS76）。

## PS65 字段感知中继

中继 `frelay = (fr_be, fr_R, fr_fuel, fr_rw)`：读方 `fr_be` 以字段关系 `fr_R` 忠实，写方 `fr_rw : fview → qwrite`。对写出类 `W` 与字段名 `n`，三条义务都是局部的，不提整条链：

| 义务 | 定义 | 含义 |
| --- | --- | --- |
| `FCertified W r` | 读方在 `W` 上忠实；写方保持读到的视图 | 局部正确性 |
| `FIfaceOK W r` | 对 `W` 中写出读到的观察，写方的输出仍在 `W` 中 | 写出类闭合（`Outputs`） |
| `FContract W n T r` | 输出的 `n` 字段值与原写出的 `n` 字段值满足 `T` | 字段合同 |

`frelay_integ`：前两条与字段合同给出 `Integ W (FRel n T)`，其中 `FRel n T w' w` 是视图相等且 `n` 字段值满足 `T`。`frelay_outputs`：给出 `Outputs W W`。

## PS66 Host 策略保持

- 写出类 `WH`：`qw_ok_ctl`，并且 Host 值能写成字段行（`field_ok (host_hdr (w_host w))`，即 `Pair.ngx_fwd_ok` 对 Host 的要求）。
- 两个写方，都是 nginx 函数模型写方 `Pair.ngx_fwd`，不转发其他客户端字段，Content-Length 分帧：
  - `rw_hfwd`：转发读到的 Host（相当于 `proxy_set_header Host $host`）。`hfwd_ok`：满足三条义务，Host 合同为 `FExact`。
  - `rw_hset hostv`：写配置的 Host。`hset_ok`：`hostv` 合法时满足三条义务，Host 合同为 `FRewrite (fun _ => [hostv])`。
- 读方条件 `HostSeen R`：读方看到的 Host 经 `sq` 后等于写出的 Host。`host_seen_spec`、`host_seen_ngx`：两个读方都满足（来自 `TwoHop.sees_host_spec`、`sees_host_ngx`）。
- 末端读方的字段合同：`spec_reader_norm`（任意名字，`FNorm sq`）；`ngx_reader_exact`（名字全为字母、数字、`-` 时 `FExact`）；`ngx_reader_hides`（其他名字读到的值为空，对这些名字是 `FFree` 的特例：丢弃）。
- 单跳的 `TwoHop.validation_each_safe` 是这一框架在零个中继、末端为 RFC 或 nginx 读方时的情形；PS-III-A 的 `PSH1Compose.validation_each_safe_integ` 已从 `integ_policy` 推出。

## PS67 通用字段策略保持

`field_policy`：对字段名 `n`，若中继链满足 `FChainOK`（每个中继三条义务），末端读方忠实且有字段合同 `Tr`，并且复合合同把前端策略 `P` 带到后端策略 `P'`（`VKeeps (comp Tr (tcomp Ts)) P P'`），则前端逐条满足 `P` 的请求，被末端读到时逐条满足 `P'`。证明经 `PSCompose.integ_policy_on`，所需的正是 `KeepsOn` 的形式。`P` 与 `P'` 可以不同，只要在声明的复合合同下兼容。

`host_policy_hfwd`：任意多个 Host 转发中继（每个读方忠实且 `HostSeen`），末端为任一 RFC 读方时，任何只依赖 `sq` 规范化 Host 值的策略都端到端保持。Host 值没有空格，`sq` 不改变它（`TwoHop.qw_ok_ctl_host`）。

## PS68 多跳字段策略组合

- `fchain_integ`：有限链上 `Integ W (FRel n (tcomp Ts))` 与 `Outputs W W`。`tcomp` 是各中继字段合同按顺序的 `IPCompose.comp`。
- `http_field_chain`：再接一个忠实的末端读方，端到端关系 `E2E`：投影视图等于原视图，且末端读到的 `n` 值与原写出值满足 `comp Tr (tcomp Ts)`。
- 证明只组合已有的 `PSCompose.integ_comp`、`outputs_comp`、`integ_rel_mono` 与各中继的局部结论，没有把端到端性质写入前提。

## PS69 非空正面实例

`host_chain_nonempty`：中继链为 `[RFC strict 读方 + Host 转发写方；nginx 读方 + Host 转发写方]`，末端为 `fbe_spec strict`。三条义务对两个中继都成立；一条 `GET /`、Host 为 `a` 的请求经过后，末端读出的 Host 值为 `[a]`、视图为原请求的视图。这是一个具有明确字段保持保证（Host 为 `FExact`，末端 `FNorm sq`）的参考模型链。

## PS70 字段策略保证矩阵

| 字段 | 中继写方 | 合同 | 已证保证 | 额外合同 | 证据范围 | 未完成义务 |
| --- | --- | --- | --- | --- | --- | --- |
| Method、Target、Body | `rw_hfwd`、`rw_hset`、PS-III-B 写方 | 视图相等 | 有限链上保持（`http_field_chain`、`PSH1Chain.http_chain_integrity`） | `WH` 或 `qw_ok` | 函数模型 | — |
| Host | `rw_hfwd` | `FExact` | 任意 `sq` 不变的 Host 策略端到端保持（`host_policy_hfwd`）；非空（`host_chain_nonempty`） | `WH`；读方 `HostSeen` | 函数模型；末端 RFC 读方 | 末端为 nginx 读方时的 Host 策略推论未单独陈述（`ngx_reader_exact` 已给出合同；PS-III-C2 已陈述，见 [`ps-v8.md`](ps-v8.md) PS78） |
| Host | `rw_hset hostv` | `FRewrite (fun _ => [hostv])` | 不保证原始 Host 值保持；前端策略可满足时，策略保持 ⇔ 后端策略对 `[hostv]` 成立（`rewrite_keeps_iff`）。此时保证来自配置值，可能独立于前端校验（PS-F15，见 `ps-v8.md`） | `hostv` 合法 | 函数模型 | — |
| 其他字段 | 本阶段两个写方（不转发客户端字段） | `FFree`（仅为推理时使用的合同） | 仅使用 `FFree` 合同推理时，前端策略可满足的条件下只能保证普遍成立的后端策略（`free_keeps_iff`）；具体写方是否满足更强的字段合同需要独立证明（PS-F16） | — | 函数模型 | 转发客户端字段的写方：`UNKNOWN` |
| 名字含 `alnum_dash` 以外字符的字段 | 末端 nginx 读方 | 丢弃 | 读到的值为空（`ngx_reader_hides`） | — | 函数模型 | — |
| 完整 nginx 写方的字段合同 | `IPFieldAudit` 的 `ngx_spec` | 保留 `ngx_kept`、Host 改写、删除 `ngx_removed` | IP 模型中已证（`ngxa_guar`、`ngxa_fields`） | IP 的请求表示 | IP 模型 | 与 `qwrite` 中继的连接：`UNKNOWN`（PS-Open-11） |
| Trailer、HTTP 版本 | — | — | 未建立 | — | — | `UNKNOWN` |
| 所有请求都送达 | — | — | 只有前缀保证 | — | — | `UNKNOWN` |

**开放问题。**

| 编号 | 问题 | 状态 |
| --- | --- | --- |
| PS-Open-07 | HTTP 组件之间的写出类闭合 | 视图层面（`qw_ok`）与 Host 字段层面（`WH`）已证；转发客户端字段的写方、chunked 写方仍为 `UNKNOWN` |
| PS-Open-08 | Host 以外的策略保持 | **部分解决**：四类合同与通用迁移定理已给出；Host 已有正面实例；其他字段需要转发客户端字段的写方，`UNKNOWN` |
| PS-Open-09 | 防御合同的最弱形式 | `UNKNOWN` |
| PS-Open-10 | 流层面链与 `MidChain` 的对应 | `UNKNOWN` |
| PS-Open-11 | `IPFieldAudit` 中完整 nginx 写方的 IP 合同与 `qwrite` 层字段中继合同的对应 | `UNKNOWN` |

无法建立的策略保证保持 `UNKNOWN`，不解释为系统不安全。本阶段没有新增攻击实例。
