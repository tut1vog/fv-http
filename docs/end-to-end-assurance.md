# 端到端可信保证（EA）

接在 INT（`docs/integration.md`）之后。这一轮不加新的协议或实现，而是审计整条论证：从实现行为到模型、从模型到安全谓词、从安全谓词到 SD 定义，每一步靠什么成立。

新文件 `implementations/nginx/bridge/ImplEA.v`、`ImplEAWit.v`。全部无公理（`scripts/check-assumptions.sh` 的「EA end-to-end assurance」一块）。

EA2（第 5 节，`ImplEA2.v`、`ImplEA2Wit.v`）补上 EA07 的逻辑缺口：`impl_secure` 的结论落在相关的模型状态上，仅有覆盖关系推不出实现自身安全。EA3（第 6 节，`ImplEA3.v`、`ImplBi.v`、`ImplEA3Wit.v`）把状态覆盖换成带模型步的前向模拟，并把传递推广到两个方向。

| 编号 | 工作 | 结果 |
| --- | --- | --- |
| EA01 | 修正 RR 与 SD 的逻辑依赖表述 | `docs/integration.md` 已改：证明的是 H ⟹ RR 安全、H ⟹ SD 安全、H ⟹ 联合对应，不是 RR 安全 ⟹ SD 安全 |
| EA02 | 独立的消息终点与消费终点 | `exact_msgfaithful`、`exact_me_ce`、`pool_sd_me` |
| EA03 | 观察充分性的定义 | `Sufficient`、`sufficient_factor` |
| EA04 | 当前投影的充分性 | `off_sufficient_k1/k3/k5/free`、`off_not_sufficient_k4`、`off_not_sufficient_owner`、`off_own_sufficient_owner`、`pool_record_function` |
| EA05 | 统一安全谓词 | `SDSafe`、`ReqSafe`、`RespSafe`、`IntSafe`；`pool_req_safe`、`int_safe` |
| EA06 | 参数化的实现行为精化 | `CoveredRR`（覆盖关系）、`FSim`（前向模拟）、`sim_covered`、`self_fsim` |
| EA07 | 覆盖下的安全性传递 | `impl_secure` |
| EA08 | 部署与环境假设 | `Deploy`（`HostCfg`、`part`、`ExchangeRefinesOn ResponseDomain`，RC 起；原为全称 `ExchangeRefines`）、`Env`（`Bound`、`Scope`）；`r_bad = false` 是 `RespSafe` 内的逐连接前提 |
| EA09 | 非空实例与依赖清单 | `ImplEAWit.ea_sat`；单连接实现模型 `ImplRaw` 的请求方向 `raw_req_safe` |
| EA10 | 端到端 Assurance Matrix | 本文第 4 节 |

## 1. EA01：共同前提 H

```
H := 执行模型（ImplPool、ImplRR）
   ∧ 部署假设 Deploy：HostCfg hostv、concat (part b) = b、ExchangeRefinesOn ResponseDomain xr rp（RC）
   ∧ 环境 Env：Bound（客户端连接短于 10^64 字节）、Scope（nginx 提交的请求在 RawScope 内）
   ∧ 后端读请求用 spec_full_mr prof（精确、稳定）
   ∧ 响应方向逐连接：r_bad = false（后端只写回答）

H ⟹ RR 安全        rr_e2e_indexed
H ⟹ SD 安全        pool_sd_k3 / pool_sd_free / pool_sd_k5，rr_sd_k3_resp / rr_sd_free_resp / rr_sd_k5_resp
H ⟹ 联合对应       pool_sd_instance，ce_reach，int_secure 第 3 项
IntSafe = 三者合取  int_safe
```

「RR 安全 ⟹ SD 安全」作为谓词间的一般蕴含没有证明，也不按现在的形式成立（`rr_e2e_indexed` 在没有投递事件时空成立）。

## 2. EA02–EA05

**EA02。** INT 的配置是 (`req_cs`, `es`, `es`)，消息终点直接取消费记录。EA02 把消息终点作为独立的观察：SD 的 `MsgFaithful me` 说 `me` 报告的是读者取走的那条消息在哪里结束。`exact_me_ce`：对精确读者，任何满足 `MsgFaithful` 的 `me` 在每次执行 `h` 上给出的消息记录 `recm me h` 都等于消费记录 `recf h`，且第 `j` 项是第 `j` 次写出的终点。`pool_sd_me`：在池上，后端有执行；在每次执行上、对每个这样的 `me`，`recf h = es`、`recm me h = es`，配置 (`req_cs`, `recf h`, `recm me h`) 不违反 K3。`exact_msgfaithful` 给出一个这样的 `me`（消费终点 `cons_end`）。

| 层次 | 主线中的对象 | 定理 |
| --- | --- | --- |
| 写入终点 `cs` | nginx 在 `u` 上各次写出的终点 `req_cs` | `pool_secure`：`u_out` 就是这些写出的拼接 |
| 消费终点 `ce` | 后端执行的消费记录 `recf h`（= `RunRec` 的记录） | `exact_runrec` |
| 消息终点 `me` | 任何 `MsgFaithful` 的观察 `recm me h` | `exact_me_ce`、`pool_sd_me` |

响应方向上，nginx 的读者直接返回剩余字节，消息终点就是 `|r_in| - |x'|`；`RespTileS` 把它绑定到连接上实际存在的字节，没有单独的「丢弃」概念。

**EA03、EA04。** `Sufficient pi P`：观察相同的两个对象在 `P` 上一致。用带归属的 SD 配置 `ACfg`（`cs hs ce me gs` 加每条请求的客户端）回答评审的问题：

| 性质 | 偏移观察 `off`（INT 投影） | 需要的额外信息 | 定理 |
| --- | --- | --- | --- |
| K1 `Desync`、K3、K5、`SmugglingFree` | 充分 | — | `off_sufficient_k1/k3/k5/free` |
| K4 `RefViolation` | **不充分** | 头部边界 `hs`、`gs` | `off_not_sufficient_k4` |
| 消息属于哪个客户端 | **不充分** | 请求身份 | `off_not_sufficient_owner`；加上归属后充分（`off_own_sufficient_owner`） |
| 响应交给谁 | 不在偏移里 | 响应归属（`r_ev` 的 `e_cl`） | `RespSafe` 直接携带，`int_secure` 第 3 项证明 |
| 是否需要完整执行历史 | 不需要：后端记录是状态的函数 | — | `pool_record_function`；对不稳定读者需要（`SDMsg.runrec_not_unique`） |

所以 `IntSafe` 把偏移以外需要的信息（请求身份、客户端来源、响应归属、字节内容）都写进了谓词，而不是指望偏移来判定。

**EA05。** `SDSafe cs ce me := SmugglingFree ∧ ¬Swallowed ∧ ¬Desync`。`ReqSafe p u es`：`es` 是唯一的后端记录，请求配置 `SDSafe`，消息 `j` 的字节恰是为 `u` 上第 `j` 条记录写出的，来自该记录的客户端的字节（`FromWire`），后端读成它的像。`RespSafe s u es`：`r_bad = false` 时响应配置 `SDSafe`，且每个投递事件满足 `int_secure` 第 3 项。`IntSafe s`：每个上游连接都有 `es` 同时满足两者。`int_safe`：在 H 下 `IntSafe` 成立。

## 3. EA06–EA09：实现行为

**EA06。** 实现给成任意状态类型 `Sig`、可达集合 `IReach` 与到模型状态的关系 `Rel`。`CoveredRR`：每个可达的实现状态都与某个可达的模型状态相关。通常用前向模拟建立：`FSim`（初始状态与 `rinit` 相关；每个实现步对应零步或多步模型步，`RRStar`），`sim_covered` 证明 `FSim` 推出覆盖。

**EA07。**

```
impl_secure : Deploy → CoveredRR → IReach x → (∀ s, Rel x s → Env s)
              → ∃ s, Rel x s ∧ RRReach s ∧ IntSafe s
```

结论是：实现的每个可达状态 `x` 都有一个与之相关、满足 `IntSafe` 的可达模型状态 `s`。`IntSafe` 作用在 `s` 上，不是 `x` 上。只要 `Rel` 不保留安全相关的观察，这个结论可以是空的：`Rel x s := s = rinit` 对任何实现都满足 `FSim`（零步模型匹配），而 `IntSafe rinit` 因为没有上游连接而空真（EA2-02，`ImplEA2.degenerate_*`）。实现自身的安全由第 5 节的 `ea2_transfer` 给出，它另需观察保持。

**EA08。** 部署假设集中在 `Deploy`；环境假设在 `Env`；后端读者是模型的一部分；后端合规是 `RespSafe` 的前提。

**EA09。**

- `self_fsim`：模型自身是一个实现（`Rel = eq`）。`ImplEAWit.ea_sat`：`rr_sat` 的末状态满足 `impl_secure` 的全部前提，`IntSafe` 成立；连接 0 上后端读了两条请求、nginx 读了两次交换，结论不空。
- `raw_req_safe`：单连接实现模型 `ImplRaw`（请求处理精化到 C 模型，`impl_raw_secure`）的每个可达状态都嵌入一个可达的池状态（`raw_embeds`），在 `impl_raw_secure` 的范围内（连接短于 10^64 字节、提交的请求在 `RawScope` 内）其请求方向满足 `ReqSafe`。`ImplRaw` 没有响应方向，所以这里只有 `ReqSafe`。`ea_sat` 是模型对自身的实例（自模拟）；`ImplRaw` 自己的非空运行与直接作用于 `ImplRaw` 状态的结论见第 5 节（`raw_impl_secure`、`ImplEA2Wit.ea2_sat`）。
- 依赖清单：`int_safe` 加入 `scripts/impl-deps.py` 与 `scripts/impl-deps-term.py` 的根；它在证明项中用到的精化引理与其他根相同（17 条）。

## 4. EA10：端到端 Assurance Matrix

每一行是结论链上的一环。「机器证明」指本仓库 Rocq 定理，无公理；「外部证明」指在别的仓库或工具里完成、这里按哈希引用的证明；「人工假设」指没有机器证明支撑、由人核对或作为前提写进定理的条件；「未覆盖」指既没有证明也没有作为前提出现。

| 环节 | 结论 | 类别 | 依据 |
| --- | --- | --- | --- |
| RFC 语义 | `Spec`、`Response.spec_exchange`、`RSer` 是 RFC 9110/9112 的形式化 | 人工假设（解释的准确性） | `docs/rfc-coverage.md`、`docs/rfc-requirements.md` |
| nginx 请求解析的 C 代码 | 六个 C 函数计算 `implementations/nginx/model/` 的 `Spec*` 模型 | VST 证明（`implementations/nginx/proofs/`，Rocq 9.1.1 工具链；被调方合同、CompCert Clight 语义、`base_aligned8` 等参数为假设） | `docs/impl-refinement.md` T1、`docs/nginx-bridge.md` |
| C 模型与 fv-http 模型 | 六条桥接定理、`lowcase_key`、target | 机器证明 | T2、T4、T6 |
| 调用方组合与跨读循环 | `c_req` 一次从头判定等于 nginx 的调用顺序 | 人工假设（续读等价已证，调用方循环与缓冲区搬移未证） | T3、T7 |
| 头部处理函数 | `t_handle`、`t_close` | 人工假设 | T5 |
| 单连接实现模型 | `impl_raw_secure`：任意字节客户端下 hop 2 安全 | 机器证明 | `ImplRaw` |
| 连接池与复用 | `pool_isolation`；`raw_embeds` | 机器证明 | CP |
| 请求/响应关联 | `rr_e2e_indexed`、`rr_resp_tiles_strong` | 机器证明 | RR、RRC |
| nginx 的上游响应读者 | 满足 `ExchangeRefinesOn ResponseDomain`（RC 起只要求在良构后端字节流上；见 `response-contract.md`） | **人工假设**；单响应模型在 1xx 上与 RFC 读者不同（`NgxResp.ngx_resp_dev_1xx`），该输入是否在域内未分析 | `Deploy.d_reader` |
| 后端 | 读请求用 `spec_full_mr prof`；只写回答（`r_bad = false`） | 人工假设（环境） | 模型参数、`RespSafe` 前提 |
| 部署配置 | `HostCfg`、默认 `proxy_pass` 等 | 人工假设（部署） | `Deploy.d_host`、T9 |
| 环境与输入范围 | `Bound`、`Scope`（`RawScope q = S.TargetFieldsOk (T.fwq q) && negb (U.em_of (D.bs (D.c_t q)))`：nginx **转发的** target（`fwq`）与字段在 RFC 范围内，且原 target 不是 `empty_path_in_uri` 的绝对形式；不要求原请求是 origin-form） | 人工假设（环境），部分由定理拆分 | `Env`、`DepI`、`docs/input-domains.md` |
| SD 投影 | 请求方向 ¬K1、¬K3、¬K5；响应方向同；消息终点独立观察 | 机器证明 | INT、EA02 |
| SD 定义本身 | K3 是请求走私的结构核心 | 人工假设（定义的外部有效性，SD 分支评估中） | `docs/smuggling-definition-v6.md`、`smuggling-assurance.md` |
| 统一谓词与传递 | `int_safe`、`impl_secure`（结论在相关的模型状态上） | 机器证明 | EA05、EA07 |
| 观察保持的传递 | `ea2_transfer`：步覆盖（`StepCoverage`，与覆盖等价）∧ 观察保持 ∧ 模型安全 ∧ 部署假设传递 ⟹ 实现自身安全；`ea3_transfer`：同上，换成带模型步的前向模拟 `FSimStd` | 机器证明 | EA2-03–06、EA3-02–03 |
| `ImplRaw` 自身安全 | `raw_impl_secure`：每个满足 `DepI` 的可达 `ImplRaw` 状态，其自身观察 `oi c` 满足 `SafeObs`；`raw_impl_secure_exact` 另加全部写出字节恰为转发序列（`OutputExact`）；`ea2_sat` 给出非空运行 | 机器证明（请求方向） | EA2-08、EA2-09、EA3-04、EA3-05 |
| 双向实现模型自身安全 | `bi_impl_secure`：`ImplBi`（独立状态的单客户端单连接双向模型）的每个满足 `DepB` 的可达状态，其自身的双向观察 `boi x` 满足 `BSafe`（等价于该连接上的 `IntSafe`）；`ea3_sat` 给出非空运行 | 机器证明（模型级，不是 C 实现级） | EA3-06–09 |
| 实现被模型覆盖 | 真实 nginx 的执行都对应模型执行 | **部分**：请求处理经 T1–T7（外部证明 + 人工假设）；连接层是对模型的全称前向模拟；事件循环、内存、超时、调度未建模 | T10、T11 |
| FIN 的延迟观察 | 晚到的请求得不到响应 | 机器证明（`RRLate`）；`RRLate` 下的 `rr_e2e` 未重证 | `docs/request-response.md` |
| K4 / 头部语法一致性 | — | 未覆盖（投影没有头部边界，`off_not_sufficient_k4`） | |
| 第一跳的 SD 配置 | — | 未覆盖（客户端没有写入意图） | |
| `proxy_request_buffering off`、流水线、超时 | — | 未覆盖 | T10、T11 |
| 非干扰、响应内容保密 | — | 未覆盖 | `docs/request-response.md` |
| HTTP/2、HTTP/3 上游 | — | 本链未覆盖（有单独的语义模型） | `docs/h2-h3-design.md` |

**能说的结论。** 在 `Deploy`、`Env`、后端合规与上表列出的人工假设下：

- nginx 的 HTTP/1.1 连接池模型的每个可达状态满足 `IntSafe`：两个方向都没有 K1、K3、K5 违反，后端读到的每条请求来自唯一客户端的一段连续字节，每个响应交给发出对应请求的客户端，内容是后端对那条请求的回答。
- 对一般的实现（EA07）：每个满足覆盖与环境条件的实现可达状态，都存在一个与之关联的、满足 `IntSafe` 的模型可达状态。实现自身安全性质的传递还要求证明关联关系保持相关安全观察（`ea2_transfer`）。
- 对 `ImplRaw`（EA2-08）：这一要求已证明（`Emb` 保持 `RObs` 观察），所以每个满足 `DepI` 的可达 `ImplRaw` 状态，其自身的客户端字节、nginx 接受的请求、写往上游的字节与后端读者状态满足 `SafeObs`（请求方向的 K1、K3、K5 与来源、字节对应），且写往上游的全部字节恰是转发序列（EA3-05）。
- 对 `ImplBi`（EA3-09）：每个满足 `DepB` 的可达状态，其自身的双向观察满足 `BSafe`：请求方向同上，响应方向在后端只写回答时没有 K1、K3、K5 违反，每个交给客户端的响应是后端对同位置请求的回答。这是两个模型之间的精化，`ImplBi` 本身没有 C 实现级的证明。

**不能说的结论。** 真实 nginx 部署没有请求走私。差距在上表的人工假设与未覆盖项里，最主要的是：nginx 上游响应读者在 `ResponseDomain` 上的精化未证（单响应模型有已知的 1xx 偏差）、调用方循环与事件层没有机器证明、真实执行被模型覆盖只在请求解析与连接状态机上有证据。

## 5. EA2：性质保持精化

新文件 `implementations/nginx/bridge/ImplEA2.v`、`ImplEA2Wit.v`；`ImplPool.raw_step_emb`（`raw_embeds` 的单步形式）。全部无公理（`scripts/check-assumptions.sh` 的「EA2 property-preserving refinement」一块）。

| 编号 | 工作 | 结果 |
| --- | --- | --- |
| EA2-01 | `OwnedBy` 越界语义 | `OwnedBy j c x := nth_error (a_own x) j = Some c`；`owned_by_out_of_range`：越界时没有任何客户端（包括 0）拥有消息 `j` |
| EA2-02 | 退化 `Rel` 反例 | `degenerate_fsim`、`degenerate_intsafe`、`degenerate_covered_raw`、`degenerate_impl_secure`、`degenerate_not_preserving` |
| EA2-03 | 与实现、模型都无关的安全观察 | `RObs`、`SafeObs` |
| EA2-04 | 分别定义实现观察与模型观察 | `oi : ImplRaw.rst → RObs`、`om : pst → RObs` |
| EA2-05 | 观察保持 / 安全反射契约 | `ObsPreserved`、`SafetyReflected`、`obs_reflects` |
| EA2-06 | 通用传递定理 | `transfer`、`transfer_reflect`、`stepcov_covered`、`ea2_transfer`；`fsim_stepcov`（EA06 的 `FSim` 是其实例） |
| EA2-07 | RR 执行观察上的充分性 | `pi_rr`、`canon`、`int_safe_canon`、`rr_obs_sufficient` |
| EA2-08 | 非自模拟实例：`ImplRaw` → 池 | `raw_stepcov`、`emb_obs`、`raw_obs_preserved`、`raw_model_secure`、`raw_deploy_transfer`、`raw_impl_secure` |
| EA2-09 | 非空跨模型运行 | `ImplEA2Wit.ea2_sat` |
| EA2-10 | 依赖与矩阵 | 第 4 节已改；`raw_impl_secure` 加入依赖清单的根 |

**EA2-02。** `Rel x s := s = rinit`。初始状态相关；每个实现步由零步模型步匹配，所以 `FSim` 对任何实现成立（`degenerate_fsim`），`ImplRaw` 的每个可达状态都被覆盖（`degenerate_covered_raw`）；`rinit` 没有上游连接，`IntSafe rinit` 空真（`degenerate_intsafe`）。于是 `impl_secure` 对这个关系成立（`degenerate_impl_secure`），但什么也没说。它不保持观察：`ImplRaw` 发送一个字节后客户端字节已与 `rinit` 的不同（`degenerate_not_preserving`）。

**EA2-03–06。** 观察类型 `RObs` 是纯数据：客户端字节、nginx 接受的请求、写往上游的字节、后端读者的四个字段。`SafeObs o`：按这些请求计算出 nginx 应写的字节 `ows o`，后端从 `o` 的读者状态读它们的记录 `es` 存在且唯一，`SDSafe (ends (ows o)) es es`，并且第 `j` 条消息是第 `j` 条被接受的请求、取自客户端自己的字节（`FromWire`）、后端读成它的像（`req_sim`），写出字节的第 `j` 段恰是它的转发字节。

通用定理放在任意实现 `Im`、模型 `M`、观察 `O` 上：

```
Covered      := ∀ x, IReach x → ∃ s, MReach s ∧ Rel x s
ObsPreserved := ∀ x s, IReach x → MReach s → Rel x s → oi x = om s
ModelSecure  := ∀ s, MReach s → DepM s → SafeO (om s)
DeployTransfer := ∀ x s, IReach x → MReach s → Rel x s → DepI x → DepM s
ImplSecure   := ∀ x, IReach x → DepI x → SafeO (oi x)

ea2_transfer : StepCoverage → ObsPreserved → ModelSecure → DeployTransfer → ImplSecure
```

`ImplSecure` 直接作用于实现状态 `x` 的观察。`SafetyReflected`（模型观察安全推出实现观察安全）是更弱的契约，`transfer_reflect` 用它。退化关系满足 `StepCoverage` 而不满足 `ObsPreserved`，所以它不能用来推出 `ImplSecure`。

**EA2-07。** `pi_rr` 把 RR 状态投影到 `IntSafe` 读取的分量：客户端字节与提交、转发记录、每个上游连接的写出字节与后端状态、交出的响应事件、后端写回的字节与回答、`r_bad`。`int_safe_canon`：`IntSafe s` 与 `IntSafe (canon (pi_rr s))` 定义上相同（`canon` 补上空缓冲、空闲租约、零位置、空标记），所以 `rr_obs_sufficient : Sufficient pi_rr IntSafe` 对任意状态成立，与可达性无关。租约、客户端缓冲与位置、`r_pos`、`r_pend`、`r_mk` 不影响 `IntSafe`。只用 SD 偏移不够（`off_not_sufficient_owner`、`off_not_sufficient_k4`）。

**EA2-08。** 实现是 `ImplRaw`（`rinit` 与 `RStep`），模型是池（`PReach`），关系是 `Emb`。

- `raw_stepcov`：初始状态由 `emb_init` 相关，每个 `ImplRaw` 步由 `raw_step_emb` 匹配到池步（接受请求时是提交加归还连接两步）。
- `emb_obs`：`Emb c p → oi c = om p`，客户端 0 的字节、上游连接 0 的请求、写出字节、后端状态原样保留。
- `raw_model_secure`：池在 `DepM`（一个客户端、至少一个连接、`Bound`、`Scope`）下对 `om` 安全，由 `pool_req_safe` 与 `pool_log` 得到（上游连接 0 的第 `j` 条记录就是 `u_fq` 的第 `j` 项）。
- `raw_deploy_transfer`：`DepI`（线上字节短于 10^64、接受的请求在 `RawScope` 内）经 `Emb` 推出 `DepM`。
- `raw_impl_secure : RReach c → DepI c → SafeObs (oi c)`。

**EA2-09。** `ImplEA2Wit`：`ImplRaw` 自己的一次运行，客户端发送带正文的 POST（`ImplPool.Witness.b0`），网络送达，nginx 读入、接受并写往上游，后端收到并读出一条请求，共六步。`ea2_sat`：末状态可达、满足 `DepI`、`SafeObs (oi c6)`；它嵌入一个可达池状态且两边观察相同；接受了一条请求、后端读了一条、上游字节非空。

**仍然成立的限制。** `ImplRaw` 只有请求方向，`SafeObs` 不含响应。RR 层的一般实现仍只有 EA07 的形状，除非给出它自己的观察保持证明。真实 nginx 被 `ImplRaw` 覆盖这一步仍按第 4 节的外部证明与人工假设。

## 6. EA3：行为精化与双向传递

新文件 `implementations/nginx/bridge/ImplEA3.v`、`ImplBi.v`、`ImplEA3Wit.v`；`ImplPool.raw_step_emb_gen`；`ImplEA2` 里 `FwdSim` 改名 `StepCoverage`。全部无公理（`scripts/check-assumptions.sh` 的「EA3 behavioural refinement」一块）。

| 编号 | 工作 | 结果 |
| --- | --- | --- |
| EA3-01 | `FwdSim ↔ Covered`，改名 | `StepCoverage`（原 `FwdSim`）、`covered_stepcov`、`stepcov_iff_covered`；`stepcov_not_fsim`：步覆盖严格弱于前向模拟 |
| EA3-02 | 带模型步与传递闭包的前向模拟 | `MR`、`MStar`、`FSimStd` |
| EA3-03 | 前向模拟推出覆盖 | `fsim_std_covered`、`fsim_std_stepcov`、`ea3_transfer` |
| EA3-04 | `raw_step_emb` 显式保留模型执行关系 | `ImplPool.raw_step_emb_gen`；`raw_step_star`、`raw_fsim_std` |
| EA3-05 | `OutputExact` | `OutputExact`、`raw_model_secure_exact`、`raw_impl_secure_exact` |
| EA3-06 | 双向公共观察类型 | `BObs`、模型观察 `bo s u` |
| EA3-07 | `IntSafe` 分解到观察上 | `VReq`、`VResp`、`BSafe`；`req_safe_iff`、`resp_safe_iff`、`int_safe_decomp` |
| EA3-08 | 双向传递定理 | `rr_model_secure`、`rr_transfer` |
| EA3-09 | 非自模拟双向实例与非空见证 | `ImplBi`：`BStep`、`BEmb`、`bi_step`、`bi_fsim`、`boi`、`bi_obs_preserved`、`bi_deploy_transfer`、`bi_impl_secure`；`ImplEA3Wit.ea3_sat` |
| EA3-10 | 依赖与矩阵 | 第 4 节已改；`bi_impl_secure` 加入依赖清单的根 |

**EA3-01。** `StepCoverage` 要求每个实现步之后存在某个可达的相关模型状态，但不要求它从当前模型状态走到。覆盖推出它时根本不用当前模型状态（`covered_stepcov`），所以两者等价（`stepcov_iff_covered`）。`stepcov_not_fsim` 是一个小例子：模型从 0 分叉到 1 和 2，实现 `false → true`，`false` 对应 1、`true` 对应 2；每个实现状态都被覆盖，但 2 不能从 1 走到，所以不是前向模拟。

**EA3-02、03。** 模型给成初始状态 `minit` 与步关系 `mstep`，`MR` 是可达集合，`MStar` 是自反传递闭包。

```
FSimStd := (∃ s0, MStar minit s0 ∧ Rel init s0)
         ∧ ∀ x x' s, IR x → MR s → Rel x s → step x x' → ∃ s', MStar s s' ∧ Rel x' s'
fsim_std_covered : FSimStd → Covered
ea3_transfer     : FSimStd → ObsPreserved → ModelSecure → DeployTransfer → ImplSecure
```

初始配对允许先走几步模型步（池要先连接客户端、打开上游连接）。EA06 的 `ImplEA.FSim`（用 `RRStar`）是同一形状。

**EA3-04。** `raw_step_emb_gen` 对任意在池步下封闭的状态集合 `P` 成立；取 `P` 为从嵌入状态 `p` 出发可达的状态，得到 `raw_step_star`：一步 `ImplRaw` 由从 `p` 出发的池步匹配。`raw_fsim_std`：`Emb` 是 `ImplRaw` 到池的 `FSimStd`（`pinit` 经连接、开上游两步到 `p0`，`Emb rinit p0`）。

**EA3-05。** `OutputExact o := bs (o_out o) = flat_map qw_bytes_sp (ows o)`：写往上游的全部字节，不只是后端已经消费的部分，恰是 nginx 为已接受的请求写出的序列。由池不变式 `pu_reach` 得到；`raw_impl_secure_exact` 经 `FSimStd` 给出 `SafeObs ∧ OutputExact`。

**EA3-06、07。** `BObs` 是一个上游连接两个方向的纯数据观察：客户端数；连接上每条转发记录的客户端、请求、该客户端的字节与提交；转发队列、写出字节、后端读者；连接上交出的响应事件、后端写回的字节、回答、`r_bad`。`bo s u` 是模型的观察。`BSafe o := ∃ es, VReq o es ∧ VResp o es`，两部分逐项对应 `ReqSafe`、`RespSafe`，只是把模型的全局记录换成观察里的连接记录。`req_safe_iff`、`resp_safe_iff`：两者对每个 `es` 等价；`int_safe_decomp : IntSafe s ↔ ∀ u < p_nu, BSafe (bo s u)`。

**EA3-08。** `rr_transfer`：对任何实现（状态类型、初始状态、步关系），若它以 `FSimStd` 模拟到 RR 模型（`rinit`、`RRStep`），关系保持连接 `u0` 的双向观察，部署假设可传递到 `Env ∧ u0 < p_nu`，则在 `Deploy` 下每个满足部署假设的可达实现状态，其自身观察满足 `BSafe`。模型安全由 `int_safe` 与 `int_safe_decomp` 内部给出。

**EA3-09。** `ImplBi` 是一个单客户端、单上游连接的双向实现模型，状态是自己的：`ImplRaw` 状态、响应侧 `rup`、交出的响应列表、租用位。没有池、没有转发记录、没有客户端编号；请求 id 就是在 `n_reqs` 里的位置，nginx 为 id `k` 写出的请求由 `n_reqs` 重新算出（`bfr`）。

- `BStep`：不接受请求的 `ImplRaw` 步；在空闲连接上接受请求并租用；归还；后端的中间回答、最终回答、其他字节、关闭；nginx 为最早等待的 id 读一次交换。没有 nginx 主动关闭上游连接、没有 `empty_path_in_uri` 的接受。
- `BEmb`：模型有一个客户端、一个上游连接，客户端状态、请求、写出字节、后端就是实现的；转发记录是请求列表（全部来自客户端 0、走连接 0）；连接 0 的响应侧与交出的响应是实现的。
- `bi_step`：每个实现步由从相关模型状态出发的一步 RR 步匹配（`RPool`、`RAccept`、`RRelease`、`RAnsI`、`RAnsF`、`RJunk`、`RFin`、`RRead`）；`bi_fsim : FSimStd`。
- `bi_obs_preserved`：在可达状态上 `boi x = bo s 0`（用到实现不变式：交出的响应都在连接 0 上）。
- `bi_impl_secure : Deploy → IR x → DepB x → BSafe (boi x)`。

`ImplEA3Wit.ea3_sat`：`ImplBi` 自己的九步运行。客户端发带 `Expect` 与正文的 POST，nginx 接受并租用连接，后端收到并读出一条请求，回答 100 与 200，nginx 用 RFC 读者读出这次交换交给客户端。末状态可达、满足 `DepB`、`BSafe (boi x9)`；前向模拟给出的模型状态与它观察相同；一条请求、一个由两个响应组成的回答、一个交给客户端 0 的事件、后端只写了回答。

**仍然成立的限制。** `ImplBi` 是模型级实例：它与 RR 模型状态表示不同、观察分别定义，但没有 C 实现级证明；真实 nginx 的事件循环、上游响应读取（`d_reader`，RC 后为 `ResponseDomain` 上的合同）仍按第 4 节。`BObs` 足以判定 `IntSafe`（`int_safe_decomp`），没有证明它是最小的，也没有证明真实系统能提供全部字段。
