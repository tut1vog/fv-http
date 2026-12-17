# 可信基收缩（E06）

本文是 End-to-End Composition & Proof Migration 阶段第 E06 项：对顶层定理的每个前提分类，目标是逐渐减少「未建立」，并写清每个外部假设的证据边界。它承接 [`assurance-e2e.md`](assurance-e2e.md) 的 P/M/X 三分法，把 M 中「本应由定理给出、但目前还没有」的部分单独列为 U。

本项目只做形式化证明和模型中的见证，不在真实软件或真实环境中复现。

## 0. 四类前提

| 类别 | 含义 | 判定 |
| --- | --- | --- |
| **Proved** | 已由其他 Rocq 定理消去 | 在 Rocq 里由引用的定理推出，CI 检查不依赖公理 |
| **Model** | 模型明确要求的条件 | 是定理陈述的范围选择（profile 档、写出类、整段输入），不打算证明 |
| **External** | 对模型外实现或部署的假设 | 只能靠代码层证明、精化、实测或读源码；证据等级沿用 L1–L4 |
| **Unresolved** | 两个模型层之间尚未建立的连接 | 两边都在 Rocq 里，但中间缺一条定理；目标是把它变成 Proved |

## 1. 本阶段新增的顶层定理

### 1.1 `E2E.e2e_system`（E05）

`WellFormed ∧ LocalSafety ∧ Compatible ∧ IdentityPreserving ∧ LifecycleSafe ⇒ EndToEndSafe`，抽象组件模型，任意个中间件。

| 前提 | 类别 | 说明 |
| --- | --- | --- |
| WellFormed（各组件的列表是其事件轨迹的 `committed`） | Model | 由陈述的形状给出 |
| `LocalSafety`（每一跳 `prefix_by R`） | Model（抽象层） | 实例中由单跳定理给出，见 1.2 |
| `Compatible`：`R` 传递 | Model | 实例中证明（`E2E.h1eq_trans`）；`E2E.e2e_trans_needed` 说明不能去掉 |
| `Compatible`：`RelayAll` | Model | 实例中是外部假设，见 1.2；`E2E.e2e_relay_needed` 说明不能去掉 |
| `IdentityPreserving`（两端身份唯一） | Model | 实例中证明：H1 按位置（`E2E.h1_ids_unique`），H2/H3 由 `CompIdent.Gen` |
| `LifecycleSafe`（之后的事件都是临时事件） | Model | `CompSpec.committed_ignores_provisional` |

**非循环。** 每个前提只谈一跳或一个组件；结论谈（首发送方, 末接收方）这一对，它只在 `LocalSafety` 的首尾两项里分别出现一次。`e2e_relay_needed`、`e2e_trans_needed` 给出「其余前提成立、结论不成立」的系统，所以结论没有藏在前提里。

### 1.2 `E2E.h1_chain_full`（E05 的 HTTP/1.1 实例）

两跳 RFC 后端，观察 `H1Eq`：来源、内容（方法、target、版本、内容）、Authority 与全部字段（在 SP 串长度下）。身份与边界是单跳内的名字，不跨跳比较。

| 前提 | 类别 | 证据 |
| --- | --- | --- |
| `Forall qw_ok ws1`、`Forall qw_ok ws2` | Model；推到真实前端是 External | nginx、HAProxy、HAProxy 位置写出器、Pingora 的写出类已证明在 `qw_ok` 内（Proved，`Legacy.rfc_pair_full`）；真实写出器属于写出类：nginx 默认配置 L4，其余 L1 |
| 单跳 1、单跳 2 的 `Full` | **Proved** | `InstH1.h1_full_indep` |
| 两跳的来源记录一致 | External（A13） | 线上没有来源字段；`InstH1.h1_identity_origin` 说明它是 `Identity` 的必要条件 |
| B 的中继：`prefix_by H1Eq (h1_sent ws2) (h1_read ws1)` | External + **U2** | 中间件按读入顺序转发、不改写观察到的维度；对 nginx 是 `assurance-e2e.md` E3 行的同一缺口 |
| 两端身份唯一 | **Proved** | `E2E.h1_ids_unique` |
| `H1Eq` 传递 | **Proved** | `E2E.h1eq_trans` |

### 1.3 `CrossId.h3x_h1_identity`（E04）

H3 请求流 → 降级前端 → H1 后端，store-and-forward 档。结论：H1 后端的 `Full` 前缀，位置 → 流号映射单射，每个位置对应一个已开、已提交、Data Recvd、在提交时刻的 QPACK 状态上被接受且最终状态给出同一请求的流，来源等于该流的来源，内容是该流的翻译。

| 前提 | 类别 | 证据 |
| --- | --- | --- |
| `H3X` 运行 | Model；真实 H3 栈按 `H3X` 运行是 External | RFC 9000/9114/9204 的转写（L1） |
| `early = false` | Model | 档位选择；early 档用 `InstIdent.h3x_commit_header` |
| `Forall qw_ok ws` | 同 1.2 | |
| `DowngradeOrder tr cm rb ws`：第 i 个写出是第 i 个已提交流的翻译 | **Proved**（U1 已消去）+ Model | `DownOrder.h3xf_downgrade_order`：在 `DownOrder.H3XF`（提交步同时写出翻译）上成立；`DownOrder.h3xf_h1_identity` 是去掉此前提的版本，见 1.5 |
| 后端来源记录与流来源一致 | External（A13） | |
| 位置 → 流号映射单射、定义域完整 | **Proved** | `CrossId.h3x_downgrade_id`（由 `h3x_reach_gen` 与 `CompIdent.commit_once`）。旧的 `CompMux.h3_downgrade_id` 把 `NoDup sids` 作为前提、读者是不看 QPACK 状态的 `h3_requests`；这里不再需要这两点 |
| 提交时刻接受、最终状态一致 | **Proved** | `InstIdent.h3x_commit_accepted` |

### 1.4 `ProfileRefine.profile_update_keeps`（E03）

| 前提 | 类别 | 证据 |
| --- | --- | --- |
| `profile_le p q` | Model | 两个 Profile 记录之间的可判定关系 |
| 对 `q` 的单跳前缀性质 | Proved（若引用的定理对 `q` 成立） | 例如 `InstH1.h1_full` 对任意 `q` |

### 1.5 `DownOrder.h3xf_h1_identity`、`h2f_h1_identity`、`ngx_h3_downgrade`（U1）

降级前端的写出序列不再是任意的 `ws`：`H3XF` / `H2ReachF` 在 `H3X` / `H2Reach` 的运行上加一个写出列表，提交一个流的那一步同时写出它的翻译 `fwd`，其余步骤不写。

| 前提 | 类别 | 证据 |
| --- | --- | --- |
| `H3XF` / `H2ReachF` 运行 | Model；真实前端「提交即转发、一条后端连接、不写别的」是 External（X8） | 去掉写出就是 `H3X` / `H2Reach` 运行（`DownOrder.h3xf_h3x`、`h2f_h2`），所以它们的定理都适用 |
| 写出顺序 = 提交顺序 | **Proved** | `DownOrder.h3xf_log`（提交日志与写出逐项 `Forall2`，两档都成立）、`h3xf_downgrade_order`（store-and-forward 档，提交后流字节不变）、`h2f_downgrade_order` |
| 每个已提交流恰好一个写出 | **Proved** | `length ws = length cm`，同上 |
| nginx 的写出在 `ngx_h3_front` 里 | **Proved**，配置条件是 Model | `DownOrder.ngx_h3_writes`、`ngx_h3_downgrade`：翻译 `ngx_h3_fwd` 是提交时 QPACK 状态解码字段节后的 `ngx_v2_fwd NgxH3.ngx3_section`；Host 合法、`part` 切分内容 |
| `Forall qw_ok ws`、来源记录 | 同 1.3 | |
| 前提不空 | **Proved** | `DownOrder.downgrade_order_not_free` |

## 2. 未建立的连接（Unresolved）

| 编号 | 两端 | 缺什么 | 影响的定理 |
| --- | --- | --- | --- |
| ~~U1~~ | `InstIdent.H2Reach` / `H3X` 的提交日志 ↔ 降级写出器的写出序列 | **已消去**（1.5）：在「提交即转发」的模型上证明；剩下的是 X8，以及 H2 侧 nginx 的翻译（`H2Reach` 不带字段块）还没接上 `ngx_h2_front` | — |
| U2 | 中间件读到的请求 ↔ 它写出的请求 | 中继定理（`Relay`）；nginx 的写出器有 VST 证明，但「读入 → 写出」这一步没有 | `CompInst.h1_chain_ngx_hap`、`E2E.h1_chain_full` |
| U3 | 实现后端（nginx、HAProxy、llhttp、Pingora…）↔ `Full` 的 Authority 与字段维度 | 字段一致定理（现在只有 方法/target/内容） | 137 条 C 类配对定理（[`legacy-proof-audit.md`](legacy-proof-audit.md)） |
| U4 | nginx 真实写出 `qw_bytes_sp` ↔ `Full` | `h1_full` 在 `qw_bytes_sp` 上的版本 | `ReqFwdSp.pair_*_sp` |
| U5 | `CompTrace` 轨迹 ↔ Profile 精化 | `Traces(Impl) ⊆ Traces(Profile)` 形式的轨迹精化；现在只有整段输入的 `RefinesBy` | Profile 更新时轨迹层结论的复用 |
| U6 | 写出类 `qw_ok_vis`、`qw_ok_ctl`、`qw_ok_dev`、`qw_ok_ws_rt` ↔ `h1_full` | 这些类上的 `qser_roundtrip` 接到 `hop_safe_ends` | Apache、Envoy、Go、带控制字符的 nginx 前端对 RFC 后端的 `Full` |

## 3. 外部假设的证据边界

| 编号 | 假设 | 证据边界 |
| --- | --- | --- |
| X1 | 真实前端写出的字节属于模型写出类 | nginx 默认配置：L4（`create_request_bridge`）；其余写出器：L1，只读源码 |
| X2 | 真实后端读法等于模型 | nginx 解析器 L4；HAProxy L3（部分 L4）；llhttp L3；Pingora L3；Envoy、Tomcat、httpd L2；Go L1 |
| X3 | 未知行为的后端属于后端类（`go_be` 等） | 只读源码，加有限差分（Go 没有） |
| X4（= A13） | 相邻组件的来源记录一致 | 部署层，无证据 |
| X5 | 真实 H2/H3 栈按 `H2Reach` / `H3X` 运行 | RFC 转写，h2spec 与 RFC 9204 附录 B 的独立用例对照（`validation/xcheck`），不运行实现 |
| X6 | QPACK 表无关解析器 `rawof` / `secof` | 验证驱动中的 OCaml 解析器，未验证 |
| X7 | 中间件按读入顺序转发、不改写观察维度 | 部署与实现层；与 U2 同一缺口的实现一侧 |
| X8（= `assurance-e2e.md` A14） | 降级前端在提交一个流时转发它，只用一条后端连接，连接上不写别的 | 无；nginx 为每个请求从上游连接池取连接 |

## 4. 本阶段收缩了什么

- **D → Proved**：`CompMux.h3_downgrade_id` 的两点——读者 `H3Wire.h3_requests`（不看 QPACK 连接状态）和前提 `NoDup sids`——在 `CrossId.h3x_downgrade_id` 里都不再需要：单射与定义域完整由 `H3X` 运行经 `Gen` 推出；H2 同样（`CrossId.h2_downgrade_id`）。
- **C → Proved**：四条 RFC 后端配对定理（`Pair.pair_ngx_rfc`、`pair_hap_rfc`、`HapFwdPos.pair_hapx_rfc`、`PingoraFwd.pair_pg_rfc`）经 `Legacy.rfc_pair_full` 升到 `Full`。
- **Unresolved 被命名**：「降级写出顺序 = 流提交顺序」原来只在 `assurance-e2e.md` 里用文字写着「没有定理」，现在是一个 Rocq 定义 `CrossId.DowngradeOrder`，出现在它所支撑的定理的前提里，可以逐项消去。
- **身份唯一从前提变成定理**：`E2E.e2e_system` 的 `IdentityPreserving` 在 H1 实例中由 `E2E.h1_ids_unique` 证明。

U1 已在后续一步消去（1.5，`theories/DownOrder.v`）：`DowngradeOrder` 是「提交即转发」模型上的定理，H3 一侧接上了 nginx 的翻译与 `ngx_h3_front` 写出类。下一步最值得做的是 U2（中继）与 U3（实现后端的字段一致）。
