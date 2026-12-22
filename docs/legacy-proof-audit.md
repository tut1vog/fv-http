# 旧证明迁移审计（E01、E02）

本文是 End-to-End Composition & Proof Migration 阶段的第 E01 项（旧证明分类）与 E02 项（新旧观察关系桥接）。基线是 main 上的 `3540ecc`（PR 175 之后），基础形式化语义（`Comp*.v`、`Inst*.v`、`QpackH3.v`）在本阶段冻结，本文与 `theories/Legacy.v` 不改动任何已有定义。

要回答的问题只有一个：过去证明的安全结论，在新的、更严格的一致性定义（`CompSpec.lreq` 上的 `Full`、`Identity`、`UniqueIds`，`CompObs.ObsBy`，`CompTrace` 的执行历史）下，还保留了多少证明能力。旧证明能通过 Rocq 编译，只说明它对旧陈述成立；它对应新规范的哪一部分，要逐条看陈述。

本项目只做形式化证明和模型中的见证，不在真实软件或真实环境中复现。下表「外部假设」一列沿用 [`assurance.md`](assurance.md) 第 4 节的 L1–L4。

## 0. 统计口径

- **配对定理**：`theories/` 下名字以 `pair_`、`rpair_`、`trans_pair_` 开头的 `Theorem`/`Lemma`/`Corollary`，按限定名计数，共 **180 条**。[`composition.md`](composition.md) 第 3.2 节的 178（阶段三）与 179（第 4 节接入后）是按短名合并计数的（`Pair.pair_ngx_rfc` 与 `Expect.pair_ngx_rfc` 同名，被算作一条），按限定名就是 180。
- **其他顶层定理**：配对定理之外，另列 32 条在新体系里作为基础依赖、组件引理或语义已变的定理（ABNF、解析器可靠完备、roundtrip、HPACK/QPACK 局部性质、旧的连接级引理、链式定理、QPACK 与多路复用身份相关的旧定理）。
- 清单 [`scripts/legacy-proof-manifest.txt`](../scripts/legacy-proof-manifest.txt) 每行一条，共 212 条；第 3 节的表由它生成。`scripts/check-legacy.sh` 保证清单覆盖全部配对定理（新增一条配对定理而不登记，CI 失败）。

## 1. 分类规则

| 类 | 判定条件 | 迁移工作 |
| --- | --- | --- |
| **A 直接保留** | 定理谈论的定义在新体系里没有实质变化，且新规范在这一层没有更强的目标：ABNF、解析器可靠完备、roundtrip、前缀稳定、增量解析、HPACK/QPACK 局部状态；以及**响应方向**的配对定理（`rpair_*`）——新规范的 `lreq` 只描述请求，响应方向没有对应的 `Full`，这些定理按原陈述保留，属于 E05 的范围之外 | 无 |
| **B 桥接迁移** | 结论经第 2 节的桥接定理成为新规范的一个特例，且在新体系里它的角色只需要这个特例：通用的连接级引理与组件定理（它们本来就是被组合的一环），以及前端写出类已证明落在 `qw_ok` 内、后端是 RFC profile 的四条配对定理——这四条经 `InstH1.h1_full` 直接升到 `Full` | 只写桥接，原证明不动 |
| **C 补充更强证明** | 桥接后得到 `ObsBy K_old`（身份、来源按位置，内容是 方法/target/内容），但作为顶层安全结论，新目标是 `Full`：还缺边界、Authority、字段、独立来源记录，跨协议的还缺身份与提交对应，按切分读的还缺切分无关性 | 旧结论作为组成部分保留，按「迁移」列补证 |
| **D 重新证明或重新定义** | 提交事件、解析结果、身份或名字的含义已经变了：旧定理依赖的定义被改写（按字节绑定 QPACK 字段节、整条流读出即提交），或名字比陈述宽 | 已重证的记录重证位置；未重证的给出重述 |

一条定理只取一个类：取「要达到新目标，最少还要做什么」。所有 C 类定理都先经过 B 类的桥接（第 3 节「桥接」列为 `shape` 的行，脚本机械检查结论形状），C 指的是桥接之后仍然缺的部分。

## 2. E02：旧观察关系与新规范的桥接（`theories/Legacy.v`）

旧的请求方向配对定理几乎都是一个形状：

```
exists k, k <= length l /\ out = map v (firstn k l)
```

`out` 是后端（经 `be_stream`、隧道读者、读循环或浏览器连接）读出的观察序列，`v` 是前端写出的观察（`qw_view`：方法、target、内容）。`Refine.NoSmuggle` 是同一陈述对写出类的全称。

### 2.1 旧观察是新观察的投影

- `Legacy.legacy_shape_prefix`：`LegacyShape v out l ⟺ prefix_by eq out (map v l)`。
- `Legacy.legacy_shape_obsby`：`LegacyShape v out l ⟺ ObsBy K_old (lift out) (lift (map v l))`。`lift` 把第 i 个观察提升为逻辑请求：身份 `IdH1 conn i`、来源 `orgs i`、内容槽放旧观察；`K_old` = {身份, 来源, 内容}。这就是用户提出的 `Safe_old(F,B) ⟺ ObsBy(K_old,B,F)`，对 147 条结论形状相符的配对定理逐字适用。
- `Legacy.legacy_prefix_by`、`Legacy.legacy_obsby`、`Legacy.legacy_pair_obsby`、`Legacy.obsby_of_legacy`：`be_stream`/`qstream` 这一最常见情形的专门版本；`Legacy.legacy_iff_nosmuggle`：对写出类全称的 `LegacyPrefix` 就是 `NoSmuggle`。

**K_old 中的身份与来源是构造性的。** `Legacy.legacy_origin_constructive`：只要长度不超，两边按位置提升后身份与来源总是相等。所以旧定理对「来源保持」不提供任何证据；独立来源记录的证据只在 `InstH1.h1_full_indep` 一处进入（审计 A13）。

### 2.2 新定理推出旧定理

- `Legacy.full_legacy`：`Full W_h1 N r s ⇒ ObsBy K_old (project r) (project s)`。`project` 忘掉边界、版本、Authority 与字段，内容取 方法/target/内容。
- `Legacy.h1_full_legacy`：把 `InstH1.h1_full` 读回旧陈述——对任意 profile，保留生命周期的读者 `CompInst.spec_view_mr` 读出的观察是写出观察的前缀（`project_read`、`project_sent` 把两边对上）。
- `Legacy.rfc_pair_full` 与四条实例 `Legacy.full_of_pair_ngx_rfc`、`full_of_pair_hap_rfc`、`full_of_pair_hapx_rfc`、`full_of_pair_pg_rfc`：前端写出类已证明在 `qw_ok` 内（`Pair.ngx_front_ok`、`hap_front_ok`、`HapFwdPos.hapx_front_ok`、`PingoraFwd.pg_front_ok`）时，对 RFC 后端直接得到 `Full`。这是 C → B 的唯一一批：其余写出类（`qw_ok_vis`、`qw_ok_ctl`、`qw_ok_dev`、`qw_ok_ws_rt`）的 `qser_roundtrip` 版本还没有接到 `hop_safe_ends`。

### 2.3 反方向不成立（独立性）

旧观察是内容维度的**投影**，不是 `CompObs.dim` 的一个子集，所以桥接是 `LegacyPrefix ⟺ ProjectedPrefix`，不是对某个维度集合 `K` 的 `ObsBy K`：

- `Legacy.legacy_not_full_auth`：只差 Host 值，`ObsBy K_old` 成立，`Full` 不成立；
- `Legacy.legacy_not_full_end`：只差边界；
- `Legacy.legacy_not_full_version`：只差 HTTP 版本——旧观察不含版本，新内容维度含版本。

### 2.4 终止约定

旧后端类型 `ReqFwd.backend = bytes → option (...)` 把等待、拒绝合并为 `None`，也没有关闭标志。

- `Legacy.view_prefix_legacy`：整段输入上，保留三种结果与关闭标志的读者 `spec_view_mr` 读出的是旧读者 `be_spec` 读出的前缀；`Legacy.legacy_to_view`：所以每条旧前缀定理对保留生命周期的读者也成立。
- `Legacy.legacy_reads_past_close`：一条带 `Connection: close` 的请求后面再跟一条请求，旧读者读出 2 条，保留关闭的读者读出 1 条。旧定理因此是关于「从不关闭」的后端的陈述：对会关闭的后端仍然可靠（只会更短），但它对关闭之后的行为什么也没说。生命周期列的 `merged` 指这一点。

## 3. 逐条记录

列的含义：语义版本 `v1` 是 `lreq` 之前的投影语义，`v1-trace` 是 `CompTrace` 上的投影语义，`v2-*` 是按出现身份或新提交事件重写过的；`base` 是基础定义。Profile 写成「协议:前端→后端」。观察 `MTB` = 方法、target、内容。边界 `no` 表示旧陈述不比较边界（整段读取，边界只隐含在「剩余字节」里）。身份 `pos` = 按位置；来源 `constr` = 构造性（2.1 节）。生命周期 `final,merged` = 整段输入、等待/拒绝/关闭合并；`abort→close` = 写出中止后关闭（`CompTrace` 的 `EAbort` 规则）；`read-cuts` = 结果依赖读的切分。组合 `hop` = 可以作为一跳进入 `CompCompose.safe_trans`；`no(cut-dependent)` = 不满足 `rloop_safe` 的前提，见 [`composition.md`](composition.md) 第 4 节。外部假设写写出器与读者的证据等级。桥接 `shape` = 结论形状由脚本核对，`Legacy.legacy_shape_obsby` 逐字适用；`manual` = 经一条命名引理（见 3.1 节）。

### 3.1 需要说明的行

**手工桥接（`manual`）。** `CompInst.pair_step_is_hop_safe` 的结论是 `prefix_by eq`，经 `Legacy.legacy_obsby` 即为 `ObsBy K_old`。`ReqFwd.be_stream_prefix`、`ReqFwdDev.be_stream_prefix_on`、`Expect.be_stream_prefix_close`、`TwoHop.fbe_stream_prefix` 是阶段三已改由 `CompRefine.hop_safe` 证明的连接级引理，结论是 `LegacyPrefix`（后一条在关系 `sees R` 下），经 `Legacy.legacy_prefix_by` 桥接。`Refine.compose` 的结论是 `NoSmuggle`，经 `Legacy.legacy_iff_nosmuggle` 桥接。

**D 类。**

| 定理 | 变化 | 现状 |
| --- | --- | --- |
| `QpackH3.h3_qpack_decides` | 解码器参数 `bind : bytes → nat` 按字节选字段节；新体系按（流号, 序号）的出现身份 | **已重证**（第六节、R06、N02）：前提改为「本流已有 1 或 2 个字段节到达」 |
| `QpackH3.dq_conn_sound` | 解析器参数 `secof` 不看表；I03 引入到达表 | **已被取代**：`InstQpack.dq_conn_sound_arrival`；旧定理是解析器不看表时的特例（`dq_conn_sound_free`） |
| `Observe.all_layers_well_behaved` | `h3q_reader` 参数由 `bind` 改为流号 | **已重证** |
| `CompMux.h3_downgrade_id` | 读者是 `H3Wire.h3_requests`：按整条流的字节读出一个请求，不看 QPACK 连接状态；新体系的提交是 `InstIdent.H3X` 的 `commit_ok`（提交时刻的连接状态上 `RequestAccepted`） | **已重证**（E04）：`CrossId.h3x_downgrade_id` 在 `H3X` 的提交日志上、`CrossId.h2_downgrade_id` 在 `H2Reach` 上证明位置→流号映射单射且定义域完整，不再需要 `NoDup sids` |
| `Grpc.grpc_server_profile_free` | 名字说「profile 无关」，陈述只对新连接（压缩状态为初始） | 保留，引用时用 `Grpc.grpc_server_st_profile_free`（任意状态） |

**H2/H3 降级配对的 D 审查结论。** 45 条请求方向的 `pair_v2_*`、`pair_h2_*`、`pair_h3_*`、`trans_pair_h2*`（43 条 C、2 条通用 B）逐条看过：

- QPACK：`NgxH2Pair.ngx_h3_front` 等写出类以**已解码的字段列表**为输入（`NgxH3.ngx3_section`、`hap_h3`、`env_h3`），不含 `bind` 或按字节的字段节选择，旧的字节绑定问题不影响它们；「这个字段列表就是这条流的那个字段节」是陈述外的前提，由 `InstQpack.dq_conn_sound_arrival` 与 `InstIdent.h3x_commit_accepted` 在另一层给出，两者之间的连接在 E04。
- 提交：写出器从一条**完整的**消息生成写出（`ngx_v2_fwd` 等取整条消息体），与 store-and-forward 档的提交一致，与 early-forwarding 档不一致。陈述本身不涉及提交事件，所以不需要重证；缺的是「降级写出顺序 = 流提交顺序」的对应（审计 `assurance-e2e.md` 第 3 节的未决项），归入 C 的「跨协议身份/提交对应」。

所以它们是 C，不是 D。

### 3.2 示意表的核实

用户给出的示意表逐项核对（PR 175 之后）：

| 定理 | 示意 | 核实后 | 说明 |
| --- | --- | --- | --- |
| `qser_roundtrip` | A | A | `ReqFwd.qser_roundtrip`，写出定义未变 |
| `spec_prefix_accept` | A | A | `Prefix.spec_prefix_accept`，是 `accept_stable` 的依据 |
| `be_stream_prefix` | B | B | `ReqFwd.be_stream_prefix`，桥接见 3.1 |
| `pair_ngx_hap_sp` | C | C | nginx 真实写出 `qw_bytes_sp`，`qw_bytes_sp` 上没有 `Full` 版本，HAProxy 后端只有 MTB |
| `pair_v2_ngx_hap` | C | C | 另缺跨协议身份与提交对应 |
| `h1_chain_ngx_hap` | C | C | `CompInst.h1_chain_ngx_hap` 的 `Relay` 是外部前提，nginx 读入→写出对应无定理；通用的 `CompInst.h1_chain` 是 B |
| 旧 H3 字节绑定相关 | D | D（3 条已重证/取代） | `h3_qpack_decides`、`dq_conn_sound`、`all_layers_well_behaved` |
| 旧流提交相关 | D | D（已在 E04 重证） | `CompMux.h3_downgrade_id` → `CrossId.h3x_downgrade_id`；H2/H3 降级配对经审查为 C |

### 3.3 结论：保留了多少证明能力

- 180 条配对定理中，32 条是响应方向（A，新规范未覆盖）；148 条请求方向中 **147 条结论形状相符，每条都有一个由 Rocq 内核检查的桥接实例**（`theories/LegacyBridge.v`，第 4 节第 8 项），剩下一条（`CompInst.pair_step_is_hop_safe`）经一条引理桥接。没有一条请求方向的配对定理需要重新证明。
- 其中 **4 条已经是 `Full`**（B，经 `h1_full`），7 条是通用组件（B）；**137 条是 C**：它们保留的是「后端按位置读到的观察是前端写出的前缀」，即 `K_old`。按观察类型分：124 条是 方法/target/内容（MTB），12 条是 MTB 加隧道结论，1 条（`TwoHop.pair_hosts`）观察的是 Host 值而不是 MTB；而新目标 `Full` 中的边界、Authority、字段、独立来源记录对实现后端都还没有证明。
- 生命周期：148 条请求方向配对里，133 条是整段输入且合并了等待/拒绝/关闭，7 条是「中止后关闭」，2 条是提前关闭的后端，1 条按位置换 profile，1 条是读循环，4 条依赖读切分（不可组合）。没有一条覆盖 `CompTrace` 意义上的任意交错。
- 换句话说，旧定理在新定义下保留的是 `Full` 七个维度中的一个半：内容的投影（不含版本）与按位置的身份；来源只是构造性的。补齐的主要工作量在 Authority 与字段（实现后端的字段一致定理）和跨协议的提交对应，而不在重证旧结论。

## 4. 机械检查

`scripts/check-legacy.sh`（CI 中运行，在 `check-e2e.sh` 之后），复用 `check-e2e.sh` 的快照与指纹机制：

1. 每条配对定理在清单中有一行，清单每行都对应一条存在的定理；
2. 每行 13 列，类别是 A/B/C/D；
3. 每条清单定理不依赖公理（CI 中由 `scripts/check-axioms.py` 对整库检查，本脚本核对名单在其中）；
4. 当前陈述与 [`legacy-statements.txt`](legacy-statements.txt) 逐字一致；
5. 桥接列为 `shape` 的行，结论确实是旧形状（打印出的陈述上的正则检查，是语法检查）；
6. 下面的生成块（分类计数与逐条表，含陈述指纹）是当前的；
7. D 类与手工桥接的定理在正文中有说明；
8. `theories/LegacyBridge.v` 由 `scripts/gen-legacy-bridge.py` 从清单生成，每条 `shape` 行一个定义 `b_<模块>__<名字>`：把该定理经 `Legacy.legacy_shape_obsby` 推成 `ObsBy K_old`（同样的前提，对任意来源类型、连接与来源记录）。生成用的策略 `lift_shape` 只在结论是旧形状时成功（允许 `let`、长度取自被映射前的列表、隧道定理多一个合取项、两个形状的合取），所以 `dune build` 编译这个文件就是由内核逐条检查 147 条桥接；脚本核对文件与清单一致、条数等于 `shape` 行数，且每个实例不依赖公理。

第 5 项与第 8 项的区别（评审 R05）：第 5 项只看打印文本，第 8 项是证明。旧版本只有第 5 项，所以「147 条机械迁移」当时只是语法检查加一条通用等价定理；现在每一条都是一个编译过的 Rocq 项。

它不检查分类本身是否正确：分类由评审看 `--update` 的 diff 决定。

## 5. 逐条表

<!-- legacy-audit:begin (generated by scripts/check-legacy.sh --update) -->

| 类别 | 全部条目 | 其中配对定理 |
|---|---|---|
| A | 50 | 32 |
| B | 18 | 11 |
| C | 139 | 137 |
| D | 5 | 0 |
| 合计 | 212 | 180 |

| 定理 | 类 | 语义版本 | Profile | 观察 | 边界 | 身份 | 来源 | 生命周期 | 组合 | 外部假设 | 桥接 | 迁移 | 陈述指纹 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `ApachePair.pair_ap_rfc` | C | v1 | h1:ap→rfc | MTB | no | pos | constr | final,merged | hop | writer L1; reader spec | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `3ea6baff8bd5` |
| `ApachePair.pair_ap_ngx` | C | v1 | h1:ap→ngx | MTB | no | pos | constr | final,merged | hop | writer L1; reader L4 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `739300d28e93` |
| `ApachePair.pair_ap_hap` | C | v1 | h1:ap→hap | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `88045ef16122` |
| `ApachePair.pair_ap_tomcat` | C | v1 | h1:ap→tomcat | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `c27c4f82f0b1` |
| `ApachePair.pair_ap_env` | C | v1 | h1:ap→env | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `fa377033dc34` |
| `ApachePair.pair_ap_ap` | C | v1 | h1:ap→ap | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `97824d454b39` |
| `ApachePair.pair_ngx_ap` | C | v1 | h1:ngx→ap | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `335053b01841` |
| `ApachePair.pair_hap_ap` | C | v1 | h1:hap→ap | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `c81ec4083dfb` |
| `ApachePair.pair_pg_ap` | C | v1 | h1:pg→ap | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `ff4c27a5e7e2` |
| `ApachePair.pair_env_ap` | C | v1 | h1:env→ap | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `2fbfabde40fb` |
| `ApachePair.pair_ngx_ws_ap` | C | v1 | h1:ngx→ap | MTB+tunnel | no | pos | constr | final,merged | hop | writer L1; reader L2 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `6c4fafee1198` |
| `ApachePair.pair_ap_ws_rfc` | C | v1 | h1:ap→rfc | MTB+tunnel | no | pos | constr | final,merged | hop | writer L1; reader spec | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `6060e6f9bdf0` |
| `ApachePair.pair_ap_ws_ap` | C | v1 | h1:ap→ap | MTB+tunnel | no | pos | constr | final,merged | hop | writer L1; reader L2 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `ab3203d258d2` |
| `ApacheResp.rpair_ap_ngx` | A | v1 | h1:ap→ngx | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `f3c69413a8de` |
| `ApacheResp.rpair_ap_hap` | A | v1 | h1:ap→hap | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `b2b0ca1e4c64` |
| `ApacheResp.rpair_ap_tomcat` | A | v1 | h1:ap→tomcat | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `73737716a996` |
| `ApacheResp.rpair_ap_ap` | A | v1 | h1:ap→ap | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `779c1f4625d0` |
| `ApacheResp.rpair_ngx_ap` | A | v1 | h1:ngx→ap | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `b95870e1c9d6` |
| `ApacheResp.rpair_hap_ap` | A | v1 | h1:hap→ap | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `928bfdbca416` |
| `ApacheResp.rpair_pg_ap` | A | v1 | h1:pg→ap | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `a6be631fc705` |
| `BodyDev.pair_ngx_xspec` | C | v1 | h1:ngx→xspec | MTB | no | pos | constr | final,merged | hop | writer L1; reader spec+dev | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `ca3a3fb8f9fb` |
| `Browser.pair_browser_on` | B | v1 | h1:browser→on | MTB | no | pos | constr | final,merged | hop | writer L1; reader any | shape | 通用定理/组件：结论经 Legacy.legacy_shape_obsby 即为 ObsBy K_old | `46384829f3f2` |
| `Browser.pair_browser_spec` | C | v1 | h1:browser→spec | MTB | no | pos | constr | final,merged | hop | writer L1; reader spec | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `fea4744c13f4` |
| `Browser.pair_browser_ngx` | C | v1 | h1:browser→ngx | MTB | no | pos | constr | final,merged | hop | writer L1; reader L4 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `0a235659bf61` |
| `Browser.pair_browser_hap` | C | v1 | h1:browser→hap | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `f09efd5b1ba1` |
| `Browser.pair_browser_node` | C | v1 | h1:browser→node | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `163a9fcf5e37` |
| `Browser.pair_browser_close` | C | v1 | h1:browser→close | MTB | no | pos | constr | final,merged | hop | writer L1; reader spec | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `6544ae6259d9` |
| `Browser.pair_browser_eclose` | C | v1 | h1:browser→eclose | MTB | no | pos | constr | early-close,merged | hop | writer L1; reader spec | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `8aa2ff4072e3` |
| `Browser.pair_browser_tomcat` | C | v1 | h1:browser→tomcat | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `e5420c493674` |
| `Browser.pair_browser_xspec` | C | v1 | h1:browser→xspec | MTB | no | pos | constr | final,merged | hop | writer L1; reader spec+dev | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `fdf983e7e304` |
| `CompInst.pair_step_is_hop_safe` | B | v1 | h1:step→is | MTB | no | pos | constr | final,merged | hop | writer L1; reader ? | manual | 通用定理/组件：结论经 Legacy.legacy_shape_obsby 即为 ObsBy K_old | `49d4fb9b7c49` |
| `ConnState.pair_ngx_xspec_sched` | C | v1 | h1:ngx→xspec | MTB | no | pos | constr | per-position,merged | hop | writer L1; reader spec+dev | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `7c04f5e9490d` |
| `EnvoyPair.pair_env_rfc` | C | v1 | h1:env→rfc | MTB | no | pos | constr | final,merged | hop | writer L1; reader spec | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `3b5975e5f138` |
| `EnvoyPair.pair_env_ngx` | C | v1 | h1:env→ngx | MTB | no | pos | constr | final,merged | hop | writer L1; reader L4 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `e3e1146e68ab` |
| `EnvoyPair.pair_env_hap` | C | v1 | h1:env→hap | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `b18aa8fafdb6` |
| `EnvoyPair.pair_env_tomcat` | C | v1 | h1:env→tomcat | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `5e465f2f9aa3` |
| `EnvoyPair.pair_env_env` | C | v1 | h1:env→env | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `b5f16972427d` |
| `EnvoyPair.pair_ngx_env` | C | v1 | h1:ngx→env | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `87e4563fd67f` |
| `EnvoyPair.pair_hap_env` | C | v1 | h1:hap→env | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `8e2ce95a39a3` |
| `EnvoyPair.pair_pg_env` | C | v1 | h1:pg→env | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `31819e45f678` |
| `EnvoyPair.pair_ngx_ws_env` | C | v1 | h1:ngx→env | MTB+tunnel | no | pos | constr | final,merged | hop | writer L1; reader L2 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `2e6936c9086a` |
| `EnvoyPair.pair_env_ws_rfc` | C | v1 | h1:env→rfc | MTB+tunnel | no | pos | constr | final,merged | hop | writer L1; reader spec | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `0efa9a238724` |
| `EnvoyPair.pair_env_ws_env` | C | v1 | h1:env→env | MTB+tunnel | no | pos | constr | final,merged | hop | writer L1; reader L2 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `a42155b08650` |
| `EnvoyPair.pair_env_abort` | C | v1 | h1:env→rfc | MTB | no | pos | constr | abort→close,merged | hop | writer L1; reader spec | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `7602f5ce2ff4` |
| `Expect.pair_ngx_eclose` | C | v1 | h1:ngx→eclose | MTB | no | pos | constr | early-close,merged | hop | writer L1; reader spec | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `9d84e1b6fa67` |
| `Expect.pair_ngx_rfc` | C | v1 | h1:ngx→rfc | MTB | no | pos | constr | final,merged | hop | writer L1; reader spec | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `7b151a9c53a1` |
| `GoPair.pair_go_rfc` | C | v1 | h1:go→rfc | MTB | no | pos | constr | final,merged | hop | writer L1; reader spec | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `756e2932a627` |
| `GoPair.pair_go_ngx` | C | v1 | h1:go→ngx | MTB | no | pos | constr | final,merged | hop | writer L1; reader L4 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `80472e1feb52` |
| `GoPair.pair_go_hap` | C | v1 | h1:go→hap | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `e803c9ad23cc` |
| `GoPair.pair_go_tomcat` | C | v1 | h1:go→tomcat | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `3a3a5c5312e5` |
| `GoPair.pair_go_env` | C | v1 | h1:go→env | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `95c58761a65a` |
| `GoPair.pair_go_go` | C | v1 | h1:go→go | MTB | no | pos | constr | final,merged | hop | writer L1; reader L1 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `89a13cab8162` |
| `GoPair.pair_ngx_go` | C | v1 | h1:ngx→go | MTB | no | pos | constr | final,merged | hop | writer L1; reader L1 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `8328f75d55da` |
| `GoPair.pair_hap_go` | C | v1 | h1:hap→go | MTB | no | pos | constr | final,merged | hop | writer L1; reader L1 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `4488fc44f69a` |
| `GoPair.pair_pg_go` | C | v1 | h1:pg→go | MTB | no | pos | constr | final,merged | hop | writer L1; reader L1 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `10d9759e7724` |
| `GoPair.pair_env_go` | C | v1 | h1:env→go | MTB | no | pos | constr | final,merged | hop | writer L1; reader L1 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `05f7404194fb` |
| `GoPair.pair_go_ws_rfc` | C | v1 | h1:go→rfc | MTB+tunnel | no | pos | constr | final,merged | hop | writer L1; reader spec | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `5828f26d42e2` |
| `GoPair.pair_go_ws_go` | C | v1 | h1:go→go | MTB+tunnel | no | pos | constr | final,merged | hop | writer L1; reader L1 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `4f362068b559` |
| `GoPair.pair_ngx_ws_go` | C | v1 | h1:ngx→go | MTB+tunnel | no | pos | constr | final,merged | hop | writer L1; reader L1 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `7383e7ae58cc` |
| `GoResp.rpair_go_ngx` | A | v1 | h1:go→ngx | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `c7e833b469c8` |
| `GoResp.rpair_go_hap` | A | v1 | h1:go→hap | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `f834fad81937` |
| `GoResp.rpair_go_tomcat` | A | v1 | h1:go→tomcat | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `be2c2d48e468` |
| `GoResp.rpair_go_env` | A | v1 | h1:go→env | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `5d78f24188e6` |
| `GoResp.rpair_go_go` | A | v1 | h1:go→go | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `21f5b2da0cf1` |
| `GoResp.rpair_ngx_go` | A | v1 | h1:ngx→go | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `dd1f23a52180` |
| `GoResp.rpair_hap_go` | A | v1 | h1:hap→go | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `68e32ceb15e1` |
| `GoResp.rpair_pg_go` | A | v1 | h1:pg→go | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `b02c2845fdb5` |
| `HapEnvH2Pair.pair_v2_hap_ngx` | C | v1 | v2:hap→ngx | MTB | no | pos | constr | final,merged | hop | writer L1; reader L4; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `9b21b13d9cd4` |
| `HapEnvH2Pair.pair_v2_hap_hap` | C | v1 | v2:hap→hap | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `d15a1ca5caa0` |
| `HapEnvH2Pair.pair_v2_hap_rfc` | C | v1 | v2:hap→rfc | MTB | no | pos | constr | final,merged | hop | writer L1; reader spec; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `142aef87a3e2` |
| `HapEnvH2Pair.pair_v2_hap_tomcat` | C | v1 | v2:hap→tomcat | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `2a60d1cb0b71` |
| `HapEnvH2Pair.pair_v2_hap_abort_rfc` | C | v1 | v2:hap→rfc | MTB | no | pos | constr | abort→close,merged | hop | writer L1; reader spec; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `47907d9c5cda` |
| `HapEnvH2Pair.pair_h2_hap_ngx` | C | v1 | h2:hap→ngx | MTB | no | pos | constr | final,merged | hop | writer L1; reader L4; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `05cf90f8441d` |
| `HapEnvH2Pair.pair_h3_hap_ngx` | C | v1 | h3:hap→ngx | MTB | no | pos | constr | final,merged | hop | writer L1; reader L4; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04)、QPACK 出现身份(D 审查已通过) | `f79ee0dba054` |
| `HapEnvH2Pair.pair_h2_hap_hap` | C | v1 | h2:hap→hap | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `5202eb1f596f` |
| `HapEnvH2Pair.pair_h3_hap_hap` | C | v1 | h3:hap→hap | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04)、QPACK 出现身份(D 审查已通过) | `5b2ae2cf846e` |
| `HapEnvH2Pair.pair_h2_hap_rfc` | C | v1 | h2:hap→rfc | MTB | no | pos | constr | final,merged | hop | writer L1; reader spec; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `ef8047be758c` |
| `HapEnvH2Pair.pair_h3_hap_rfc` | C | v1 | h3:hap→rfc | MTB | no | pos | constr | final,merged | hop | writer L1; reader spec; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04)、QPACK 出现身份(D 审查已通过) | `ab56a580f452` |
| `HapEnvH2Pair.pair_h2_hap_tomcat` | C | v1 | h2:hap→tomcat | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `42731a49febb` |
| `HapEnvH2Pair.pair_h3_hap_tomcat` | C | v1 | h3:hap→tomcat | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04)、QPACK 出现身份(D 审查已通过) | `d9da0bcd74c4` |
| `HapEnvH2Pair.pair_v2_env_ngx` | C | v1 | v2:env→ngx | MTB | no | pos | constr | final,merged | hop | writer L1; reader L4; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `f6ae179713ca` |
| `HapEnvH2Pair.pair_v2_env_hap` | C | v1 | v2:env→hap | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `dd406c5693af` |
| `HapEnvH2Pair.pair_v2_env_rfc` | C | v1 | v2:env→rfc | MTB | no | pos | constr | final,merged | hop | writer L1; reader spec; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `8eafa8b83433` |
| `HapEnvH2Pair.pair_v2_env_tomcat` | C | v1 | v2:env→tomcat | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `2a32ffaaadd3` |
| `HapEnvH2Pair.pair_v2_env_abort_rfc` | C | v1 | v2:env→rfc | MTB | no | pos | constr | abort→close,merged | hop | writer L1; reader spec; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `30ad0d2dc69a` |
| `HapEnvH2Pair.pair_h2_env_ngx` | C | v1 | h2:env→ngx | MTB | no | pos | constr | final,merged | hop | writer L1; reader L4; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `313191124807` |
| `HapEnvH2Pair.pair_h3_env_ngx` | C | v1 | h3:env→ngx | MTB | no | pos | constr | final,merged | hop | writer L1; reader L4; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04)、QPACK 出现身份(D 审查已通过) | `0f9776899136` |
| `HapEnvH2Pair.pair_h2_env_hap` | C | v1 | h2:env→hap | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `969111a9061b` |
| `HapEnvH2Pair.pair_h3_env_hap` | C | v1 | h3:env→hap | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04)、QPACK 出现身份(D 审查已通过) | `491a1650a968` |
| `HapEnvH2Pair.pair_h2_env_rfc` | C | v1 | h2:env→rfc | MTB | no | pos | constr | final,merged | hop | writer L1; reader spec; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `61269889ffe2` |
| `HapEnvH2Pair.pair_h3_env_rfc` | C | v1 | h3:env→rfc | MTB | no | pos | constr | final,merged | hop | writer L1; reader spec; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04)、QPACK 出现身份(D 审查已通过) | `419ddf41df73` |
| `HapEnvH2Pair.pair_h2_env_tomcat` | C | v1 | h2:env→tomcat | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `2254a26bdcfe` |
| `HapEnvH2Pair.pair_h3_env_tomcat` | C | v1 | h3:env→tomcat | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04)、QPACK 出现身份(D 审查已通过) | `f9eb979e3726` |
| `HapFwdPos.pair_hapx_ngx` | C | v1 | h1:hapx→ngx | MTB | no | pos | constr | final,merged | hop | writer L1; reader L4 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `5857e398c08b` |
| `HapFwdPos.pair_hapx_hap` | C | v1 | h1:hapx→hap | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `dae66aaefd4a` |
| `HapFwdPos.pair_hapx_rfc` | B | v1 | h1:hapx→rfc | MTB | no | pos | constr | final,merged | hop | writer L1; reader spec | shape | 前端类 ⊆ qw_ok：已由 Legacy.full_of_pair_hapx_rfc 升到 Full | `dced937a142d` |
| `HapFwdPos.pair_hapx_pg` | C | v1 | h1:hapx→pg | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `d947a696a4c5` |
| `HapFwdPos.pair_hapx_node` | C | v1 | h1:hapx→node | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `9cc4cf7299b9` |
| `NgxH2Pair.pair_v2_ngx_ngx` | C | v1 | v2:ngx→ngx | MTB | no | pos | constr | final,merged | hop | writer L1; reader L4; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `d3b66ea6bd7b` |
| `NgxH2Pair.pair_v2_ngx_hap` | C | v1 | v2:ngx→hap | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `17678d9a4f15` |
| `NgxH2Pair.pair_v2_ngx_rfc` | C | v1 | v2:ngx→rfc | MTB | no | pos | constr | final,merged | hop | writer L1; reader spec; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `9cb55fdefe54` |
| `NgxH2Pair.pair_v2_ngx_tomcat` | C | v1 | v2:ngx→tomcat | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `829e6d3e741a` |
| `NgxH2Pair.pair_v2_ngx_env` | C | v1 | v2:ngx→env | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `d51f194e05a1` |
| `NgxH2Pair.pair_v2_ngx_node` | C | v1 | v2:ngx→node | MTB | no | pos | constr | read-cuts | no(cut-dependent) | writer L1; reader L3; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04)、切分无关性 | `3e9acdbdd0ec` |
| `NgxH2Pair.pair_v2_ngx_pg` | C | v1 | v2:ngx→pg | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `1664bbd796cd` |
| `NgxH2Pair.pair_v2_ngx_abort_ngx` | C | v1 | v2:ngx→ngx | MTB | no | pos | constr | abort→close,merged | hop | writer L1; reader L4; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `5d81fcbe1856` |
| `NgxH2Pair.pair_v2_ngx_abort_rfc` | C | v1 | v2:ngx→rfc | MTB | no | pos | constr | abort→close,merged | hop | writer L1; reader spec; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `7df20995a847` |
| `NgxH2Pair.pair_h2_ngx_ngx` | C | v1 | h2:ngx→ngx | MTB | no | pos | constr | final,merged | hop | writer L1; reader L4; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `ba341506f639` |
| `NgxH2Pair.pair_h3_ngx_ngx` | C | v1 | h3:ngx→ngx | MTB | no | pos | constr | final,merged | hop | writer L1; reader L4; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04)、QPACK 出现身份(D 审查已通过) | `15811ad0751c` |
| `NgxH2Pair.pair_h2_ngx_hap` | C | v1 | h2:ngx→hap | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `9ca1eb41b543` |
| `NgxH2Pair.pair_h3_ngx_hap` | C | v1 | h3:ngx→hap | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04)、QPACK 出现身份(D 审查已通过) | `d4a071b93cb1` |
| `NgxH2Pair.pair_h2_ngx_rfc` | C | v1 | h2:ngx→rfc | MTB | no | pos | constr | final,merged | hop | writer L1; reader spec; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `20a77f464467` |
| `NgxH2Pair.pair_h3_ngx_rfc` | C | v1 | h3:ngx→rfc | MTB | no | pos | constr | final,merged | hop | writer L1; reader spec; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04)、QPACK 出现身份(D 审查已通过) | `3917f343e180` |
| `NgxH2Pair.pair_h2_ngx_tomcat` | C | v1 | h2:ngx→tomcat | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04) | `bda613bcde99` |
| `NgxH2Pair.pair_h3_ngx_tomcat` | C | v1 | h3:ngx→tomcat | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2; HPACK/QPACK decode | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、跨协议身份/提交对应(E04)、QPACK 出现身份(D 审查已通过) | `e50a68807de8` |
| `NgxH2Pair.trans_pair_on` | B | v1 | h1:on→any | MTB | no | pos | constr | final,merged | hop | writer L1; reader ? | shape | 通用定理/组件：结论经 Legacy.legacy_shape_obsby 即为 ObsBy K_old | `f9673920ad70` |
| `NgxH2Pair.trans_pair_h2` | B | v1 | h2:any→faithful | MTB | no | pos | constr | final,merged | hop | writer L1; reader ?; HPACK/QPACK decode | shape | 通用定理/组件：结论经 Legacy.legacy_shape_obsby 即为 ObsBy K_old | `10c0ecac14fc` |
| `NgxH2Pair.trans_pair_h2_chunked` | B | v1 | h2:chunked→any | MTB | no | pos | constr | final,merged | hop | writer L1; reader ?; HPACK/QPACK decode | shape | 通用定理/组件：结论经 Legacy.legacy_shape_obsby 即为 ObsBy K_old | `129bc78b87cf` |
| `NgxH2Pair.rpair_v2_ngx_ngx` | A | v1 | v2:ngx→ngx | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile; HPACK/QPACK decode | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `7eafb24e4258` |
| `NgxH2Pair.rpair_v2_ngx_hap` | A | v1 | v2:ngx→hap | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile; HPACK/QPACK decode | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `06a9bcd7ac8e` |
| `NgxH2Pair.rpair_v2_ngx_tomcat` | A | v1 | v2:ngx→tomcat | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile; HPACK/QPACK decode | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `a5f430020c1a` |
| `NgxH2Pair.rpair_v2_ngx_node` | A | v1 | v2:ngx→node | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile; HPACK/QPACK decode | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `bc9acd0ea366` |
| `NgxNgx.pair_ngx_ngx_x` | C | v1 | h1:ngx→ngx | MTB | no | pos | constr | final,merged | hop | writer L1; reader L4 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `dcf797c378f3` |
| `NgxNgx.pair_ngx_ngx_reads` | C | v1 | h1:ngx→ngx | MTB | no | pos | constr | abort→close,merged | hop | writer L1; reader L4 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `b012888188ff` |
| `NgxNgx.pair_ngx_ws_ngx` | C | v1 | h1:ngx→ngx | MTB+tunnel | no | pos | constr | read-loop | hop | writer L1; reader L4 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `751878292fbf` |
| `NgxNode.pair_ngx_node_reads` | C | v1 | h1:ngx→node | MTB | no | pos | constr | read-cuts | no(cut-dependent) | writer L1; reader L3 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、切分无关性 | `fe50016774ac` |
| `NgxNode.pair_ngx_ws_node_listener` | C | v1 | h1:ngx→node | MTB | no | pos | constr | read-cuts | no(cut-dependent) | writer L1; reader L3 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、切分无关性 | `21e0fd8abd28` |
| `NgxNode.pair_ngx_ws_node_cuts` | C | v1 | h1:ngx→node | MTB | no | pos | constr | read-cuts | no(cut-dependent) | writer L1; reader L3 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录、切分无关性 | `03ad3264977c` |
| `NgxNode.pair_node_ngx` | C | v1 | h1:node→ngx | MTB | no | pos | constr | final,merged | hop | writer L1; reader L4 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `b81eb5376d75` |
| `NgxTomcat.pair_ngx_tomcat` | C | v1 | h1:ngx→tomcat | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `966d930802ca` |
| `NgxTomcat.pair_ngx_ws_tomcat` | C | v1 | h1:ngx→tomcat | MTB+tunnel | no | pos | constr | final,merged | hop | writer L1; reader L2 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `ace5f8729342` |
| `NgxTomcat.pair_ngx_tomcat_abort` | C | v1 | h1:ngx→tomcat | MTB | no | pos | constr | abort→close,merged | hop | writer L1; reader L2 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `1bc7ab02158c` |
| `NgxTomcat.pair_tomcat_ngx` | C | v1 | h1:tomcat→ngx | MTB | no | pos | constr | final,merged | hop | writer L1; reader L4 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `0746c5e6e4de` |
| `NgxTomcat.pair_ngx_tomcat_vis` | C | v1 | h1:ngx→tomcat | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `0a9c402f3dca` |
| `NgxTomcat.pair_ngx_tomcat_relaxed` | C | v1 | h1:ngx→tomcat | MTB | no | pos | constr | final,merged | hop | writer L1; reader L2 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `5c17ff895058` |
| `NgxTomcat.pair_ngx_ws_tomcat_relaxed` | C | v1 | h1:ngx→tomcat | MTB+tunnel | no | pos | constr | final,merged | hop | writer L1; reader L2 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `b6e037a996d6` |
| `NgxUri.pair_ngx_uri_hap` | C | v1 | h1:ngx→hap | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `01be273ee9d9` |
| `NgxUri.pair_ngx_uri_ngx` | C | v1 | h1:ngx→ngx | MTB | no | pos | constr | final,merged | hop | writer L1; reader L4 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `98f4b853f4c5` |
| `NgxUri.pair_ngx_uri_rfc` | C | v1 | h1:ngx→rfc | MTB | no | pos | constr | final,merged | hop | writer L1; reader spec | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `ad2ed38377ff` |
| `NgxUri.pair_ngx_uri_pg` | C | v1 | h1:ngx→pg | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `c2c4283e10bd` |
| `NgxUri.pair_ngx_uri_node` | C | v1 | h1:ngx→node | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `65ef5cc7d27f` |
| `Pair.pair_ngx_hap` | C | v1 | h1:ngx→hap | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `3ea98ef47d2d` |
| `Pair.pair_hap_ngx` | C | v1 | h1:hap→ngx | MTB | no | pos | constr | final,merged | hop | writer L1; reader L4 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `70dd59e5d702` |
| `Pair.pair_ngx_ngx` | C | v1 | h1:ngx→ngx | MTB | no | pos | constr | final,merged | hop | writer L1; reader L4 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `b39d8932df0c` |
| `Pair.pair_hap_hap` | C | v1 | h1:hap→hap | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `8f2b3c23b821` |
| `Pair.pair_ngx_rfc` | B | v1 | h1:ngx→rfc | MTB | no | pos | constr | final,merged | hop | writer L1; reader spec | shape | 前端类 ⊆ qw_ok：已由 Legacy.full_of_pair_ngx_rfc 升到 Full | `55b3e410c726` |
| `Pair.pair_hap_rfc` | B | v1 | h1:hap→rfc | MTB | no | pos | constr | final,merged | hop | writer L1; reader spec | shape | 前端类 ⊆ qw_ok：已由 Legacy.full_of_pair_hap_rfc 升到 Full | `dcaddf80146f` |
| `PingoraFwd.pair_pg_ngx` | C | v1 | h1:pg→ngx | MTB | no | pos | constr | final,merged | hop | writer L1; reader L4 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `3094ae7d647b` |
| `PingoraFwd.pair_pg_hap` | C | v1 | h1:pg→hap | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `876263d3ec4a` |
| `PingoraFwd.pair_pg_rfc` | B | v1 | h1:pg→rfc | MTB | no | pos | constr | final,merged | hop | writer L1; reader spec | shape | 前端类 ⊆ qw_ok：已由 Legacy.full_of_pair_pg_rfc 升到 Full | `84241d19a330` |
| `PingoraFwd.pair_pg_pg` | C | v1 | h1:pg→pg | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `1ed7289f6dbb` |
| `PingoraFwd.pair_ngx_pg` | C | v1 | h1:ngx→pg | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `fb41c9c680f6` |
| `PingoraFwd.pair_hap_pg` | C | v1 | h1:hap→pg | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `9dd32ecd89ce` |
| `PingoraFwd.pair_pg_node` | C | v1 | h1:pg→node | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `a1718966686a` |
| `PingoraFwd.pair_ngx_node` | C | v1 | h1:ngx→node | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `9bc4f431aeb4` |
| `PingoraFwd.pair_hap_node` | C | v1 | h1:hap→node | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `05cd3bf9c077` |
| `RPairs.rpair_gen` | A | v1 | h1:gen→any | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向通用定理，保留 | `201939d110d3` |
| `RPairs.rpair_rfc_reader` | A | v1 | h1:rfc→reader | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向通用定理，保留 | `640c3eedc979` |
| `RPairs.rpair_ngx_hap` | A | v1 | h1:ngx→hap | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `1d44025153bc` |
| `RPairs.rpair_hap_ngx` | A | v1 | h1:hap→ngx | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `166c12ac28a6` |
| `RPairs.rpair_ngx_ngx` | A | v1 | h1:ngx→ngx | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `a682f178d4b6` |
| `RPairs.rpair_hap_hap` | A | v1 | h1:hap→hap | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `e3c4c9062150` |
| `RPairs.rpair_pg_ngx` | A | v1 | h1:pg→ngx | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `40e243cab90d` |
| `RPairs.rpair_pg_hap` | A | v1 | h1:pg→hap | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `bc3dacdc5413` |
| `RPairs.rpair_node_ngx` | A | v1 | h1:node→ngx | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `cbf3d659195a` |
| `RPairs.rpair_ngx_node` | A | v1 | h1:ngx→node | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `1d439c5da19f` |
| `RPairs.rpair_hap_node` | A | v1 | h1:hap→node | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `d6ce96860a42` |
| `RPairs.rpair_pg_node` | A | v1 | h1:pg→node | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `a61e3f6b9e4c` |
| `RPairs.rpair_ngx_tomcat` | A | v1 | h1:ngx→tomcat | resp(status,content) | no | pos | constr | final,merged | resp-only | upstream rwrite ⊇ real; reader per profile | - | 响应方向：新规范没有响应侧 lreq，定义未变，按原结论保留 | `9943301a07dd` |
| `ReqFwd.pair_ngx_backend` | B | v1 | h1:ngx→backend | MTB | no | pos | constr | final,merged | hop | writer L1; reader any | shape | 通用定理/组件：结论经 Legacy.legacy_shape_obsby 即为 ObsBy K_old | `7d9de31d4db0` |
| `ReqFwd.pair_hap_backend` | B | v1 | h1:hap→backend | MTB | no | pos | constr | final,merged | hop | writer L1; reader any | shape | 通用定理/组件：结论经 Legacy.legacy_shape_obsby 即为 ObsBy K_old | `cc10d0847d82` |
| `ReqFwdDev.pair_dev_ngx_hap` | C | v1 | h1:ngx→hap | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `f3fa982193a5` |
| `ReqFwdDev.pair_dev_hap_ngx` | C | v1 | h1:hap→ngx | MTB | no | pos | constr | final,merged | hop | writer L1; reader L4 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `b3043a3261cb` |
| `ReqFwdDev.pair_dev_ngx_ngx` | C | v1 | h1:ngx→ngx | MTB | no | pos | constr | final,merged | hop | writer L1; reader L4 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `797d45f1de5e` |
| `ReqFwdDev.pair_dev_hap_hap` | C | v1 | h1:hap→hap | MTB | no | pos | constr | final,merged | hop | writer L1; reader L3 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `3c57c778850a` |
| `ReqFwdDev.pair_dev_ngx_rfc` | C | v1 | h1:ngx→rfc | MTB | no | pos | constr | final,merged | hop | writer L1; reader spec | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `8353a6960ccc` |
| `ReqFwdSp.pair_ngx_ngx_sp` | C | v1 | h1:ngx→ngx | MTB | no | pos | constr | final,merged | hop | writer L4; reader L4 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `2144bc3bc7df` |
| `ReqFwdSp.pair_ngx_hap_sp` | C | v1 | h1:ngx→hap | MTB | no | pos | constr | final,merged | hop | writer L4; reader L3 | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `8b48c801be3c` |
| `ReqFwdSp.pair_ngx_rfc_sp` | C | v1 | h1:ngx→rfc | MTB | no | pos | constr | final,merged | hop | writer L4; reader spec | shape | B 桥接后为 ObsBy K_old；缺 边界、Authority、字段、来源记录 | `fc8e44231668` |
| `TwoHop.pair_hosts` | C | v1 | h1:hosts→any | Host | no | pos | constr | final,merged | hop | writer L1; reader ? | shape | 已含 Authority（Host，sq 改写）；缺边界、内容以外字段、来源记录 | `778863de3591` |
| `Abnf.matchb_spec` | A | base | - | grammar | - | - | - | - | - | - | - | ABNF 判定过程可靠完备；定义未变 | `71ad5430922b` |
| `Viable.viable_spec` | A | base | - | grammar | - | - | - | - | - | - | - | 可延展前缀判定；定义未变 | `43d49249be18` |
| `Main.spec_sound` | A | base | rfc | parse | yes | - | - | final | - | OCaml 抽取 | - | 解析器可靠性；定义未变 | `2e7ccb9bfc2b` |
| `Main.spec_complete` | A | base | rfc | parse | yes | - | - | final | - | OCaml 抽取 | - | 解析器完备性；定义未变 | `1b0c49a0c18c` |
| `Ambiguity.req_unique` | A | base | rfc | parse | yes | - | - | final | - | - | - | 边界唯一；W_h1 的依据 | `318267eab16a` |
| `Prefix.spec_prefix_accept` | A | base | rfc | parse | yes | - | - | prefix | - | - | - | 接受对追加稳定；trace 层的 accept_stable 依据 | `868294c2dcc4` |
| `Stream.stream_fuel_comparable` | A | base | rfc | MTB | yes | pos | - | final | - | - | - | 跨 profile 前缀一致；已是 mstream_comparable 实例 | `306ea19dde7d` |
| `ReqFwd.qser_roundtrip` | A | base | - | request | yes | - | - | - | - | - | - | 写出/读回 roundtrip | `3359cd001b37` |
| `ReqFwd.qser_all_profiles` | A | base | rfc | MTB | yes | - | - | - | - | - | - | 任意 profile 读回写出 | `ebf9ab6d5134` |
| `H1Ser.ser_roundtrip` | A | base | - | request | yes | - | - | - | - | - | - | 序列化 roundtrip | `b89250787904` |
| `RSer.rser_roundtrip` | A | base | - | response | yes | - | - | - | - | - | - | 响应序列化 roundtrip | `4e5afea26d27` |
| `H2Enc.hencode_roundtrip` | A | base | - | HPACK | - | - | - | - | - | - | - | HPACK 编解码 roundtrip（局部状态） | `b38ecc6b9ade` |
| `H3Send.qencode_roundtrip` | A | base | - | QPACK | - | - | - | - | - | - | - | QPACK 编解码 roundtrip（局部状态） | `6cff41069c28` |
| `Hpack.decode_max_monotone` | A | base | - | HPACK | - | - | - | - | - | - | - | HPACK 表容量单调 | `af2c504d63c8` |
| `Qpack.qsch_run_inv` | A | base | - | QPACK | - | - | - | - | - | - | - | QPACK 调度不变量 | `cc8f5da871d3` |
| `NgxNgx.ngx_req_ext` | A | base | ngx | parse | yes | - | - | prefix | - | ngx 解析器 L4 | - | nginx 解析器不往后看 | `b83aa4d4dc20` |
| `NgxNgx.ngx_rd_prefix` | A | base | ngx | MTB | yes | pos | - | read-loop | hop | ngx 解析器 L4 | - | 读切分无关（增量解析）；已是 rloop_safe 实例 | `d097e3859477` |
| `ReqFwd.be_stream_prefix` | B | v1 | h1:any→faithful | MTB | no | pos | constr | final,merged | hop | - | manual | 连接级归纳已由 hop_safe 替代；结论经 legacy_prefix_by 为 prefix_by eq，经 legacy_obsby 为 ObsBy K_old | `b43a4e51b0eb` |
| `ReqFwdDev.be_stream_prefix_on` | B | v1 | h1:any→faithful_on | MTB | no | pos | constr | final,merged | hop | - | manual | 同上，写出类参数化 | `c1def6ff50d7` |
| `Expect.be_stream_prefix_close` | B | v1 | h1:any→faithful_close | MTB | no | pos | constr | final,merged | hop | - | manual | 同上，允许读后关闭 | `517ce7c6c646` |
| `TwoHop.fbe_stream_prefix` | B | v1 | h1:any→faithful(sees R) | MTB+fields(R) | no | pos | constr | final,merged | hop | - | manual | 关系参数化版本 | `02b3122f78af` |
| `Refine.compose` | B | v1 | h1:F→gamma W | MTB | no | pos | constr | final,merged | hop | - | manual | NoSmuggle = ∀ws.LegacyPrefix（legacy_iff_nosmuggle） | `1fc6e4916185` |
| `CompInst.h1_trace_safe` | B | v1-trace | h1:qw_ok→rfc | MTB | open-conn | pos | constr | trace | hop | - | - | 已被 InstH1.h1_trace_semantic（Semantic 全维度）覆盖 | `6d527558fc91` |
| `CompInst.ngx_trace_safe` | C | v1-trace | h1:qw_ok→ngx | MTB | open-conn | pos | constr | trace | hop | ngx 解析器 L4 | - | 实现后端只有 MTB；缺 Authority、字段 | `45d481137c84` |
| `CompInst.h1_chain` | B | v1 | h1:faithful→faithful | MTB | no | pos | constr | final,merged | chain | Relay | - | safe_trans 实例；Relay 是前提 | `9dbe7f11c020` |
| `CompInst.h1_chain_ngx_hap` | C | v1 | h1:qw_ok→ngx→hap | MTB | no | pos | constr | final,merged | chain | Relay(nginx) 未证 | - | 需审查 Relay 前提：nginx 读入→写出的对应无定理；缺 Full 维度 | `94461a61b1b5` |
| `QpackH3.h3_qpack_decides` | D | v2-qpack | h3:qpack | decision | - | (sid,ord) | - | reach | - | secof 解析器 | - | 已重证：bind:bytes→nat 改为按（流号,序号）的出现身份（R06/N02） | `229182cca017` |
| `QpackH3.dq_conn_sound` | D | v2-qpack | h3:qpack | decode | - | (sid,ord) | - | reach | - | secof 解析器 | - | 被 InstQpack.dq_conn_sound_arrival 取代；仅在解析器不看表时成立（dq_conn_sound_free） | `cf88c3ba5533` |
| `Observe.all_layers_well_behaved` | D | v2-qpack | h1/h2/h3 | reader | - | sid | - | prefix | - | - | - | 已重证：参数 bind 改为流号 | `22b3dc63649b` |
| `CompMux.h3_downgrade_id` | D | v1-mux | h3→h1 | identity | - | sid→pos | - | whole-stream | downgrade | - | - | 读者是 H3Wire.h3_requests（无 QPACK 连接状态、按整条流读），前提 NoDup sids；提交事件已改为 H3X.commit_ok。已在 E04 重证：CrossId.h3x_downgrade_id、h2_downgrade_id（单射与定义域由 Gen 推出） | `798aa6ce4f95` |
| `Grpc.grpc_server_profile_free` | D | v1-grpc | grpc | status | - | - | - | new-conn | - | - | - | 名称宽于含义：只对新连接；任意压缩状态用 Grpc.grpc_server_st_profile_free | `dba09e4a8be4` |
| `Grpc.grpc_server_st_profile_free` | A | v2-grpc | grpc | status | - | - | - | any-state | - | - | - | 替代上一行；定义未变 | `7218fde3f52d` |

<!-- legacy-audit:end -->
