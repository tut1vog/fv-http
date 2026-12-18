# 端到端可信保证（EA）

接在 INT（`docs/integration.md`）之后。这一轮不加新的协议或实现，而是审计整条论证：从实现行为到模型、从模型到安全谓词、从安全谓词到 SD 定义，每一步靠什么成立。

新文件 `bridge/theories/ImplEA.v`、`ImplEAWit.v`。全部无公理（`scripts/check-assumptions.sh` 的「EA end-to-end assurance」一块）。

| 编号 | 工作 | 结果 |
| --- | --- | --- |
| EA01 | 修正 RR 与 SD 的逻辑依赖表述 | `docs/integration.md` 已改：证明的是 H ⟹ RR 安全、H ⟹ SD 安全、H ⟹ 联合对应，不是 RR 安全 ⟹ SD 安全 |
| EA02 | 独立的消息终点与消费终点 | `exact_msgfaithful`、`exact_me_ce`、`pool_sd_me` |
| EA03 | 观察充分性的定义 | `Sufficient`、`sufficient_factor` |
| EA04 | 当前投影的充分性 | `off_sufficient_k1/k3/k5/free`、`off_not_sufficient_k4`、`off_not_sufficient_owner`、`off_own_sufficient_owner`、`pool_record_function` |
| EA05 | 统一安全谓词 | `SDSafe`、`ReqSafe`、`RespSafe`、`IntSafe`；`pool_req_safe`、`int_safe` |
| EA06 | 参数化的实现行为精化 | `CoveredRR`（覆盖关系）、`FSim`（前向模拟）、`sim_covered`、`self_fsim` |
| EA07 | 覆盖下的安全性传递 | `impl_secure` |
| EA08 | 部署与环境假设 | `Deploy`（`HostCfg`、`part`、`ExchangeRefines`）、`Env`（`Bound`、`Scope`）；`r_bad = false` 是 `RespSafe` 内的逐连接前提 |
| EA09 | 非空实例与依赖清单 | `ImplEAWit.ea_sat`；单连接实现模型 `ImplRaw` 的请求方向 `raw_req_safe` |
| EA10 | 端到端 Assurance Matrix | 本文第 4 节 |

## 1. EA01：共同前提 H

```
H := 执行模型（ImplPool、ImplRR）
   ∧ 部署假设 Deploy：HostCfg hostv、concat (part b) = b、ExchangeRefines xr rp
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

这就是评审期望的形状：实现行为包含在模型行为里（经 `Rel`）、部署假设、模型安全，推出实现的每个可达状态对应一个安全的模型状态。`IntSafe` 经 `Rel` 读回实现时说的是什么，取决于 `Rel` 保留了哪些字段；对 `ImplRaw` 的 `Emb`，客户端字节、nginx 的提交、写出字节、后端状态都是原样保留的。

**EA08。** 部署假设集中在 `Deploy`；环境假设在 `Env`；后端读者是模型的一部分；后端合规是 `RespSafe` 的前提。

**EA09。**

- `self_fsim`：模型自身是一个实现（`Rel = eq`）。`ImplEAWit.ea_sat`：`rr_sat` 的末状态满足 `impl_secure` 的全部前提，`IntSafe` 成立；连接 0 上后端读了两条请求、nginx 读了两次交换，结论不空。
- `raw_req_safe`：单连接实现模型 `ImplRaw`（请求处理精化到 C 模型，`impl_raw_secure`）的每个可达状态都嵌入一个可达的池状态（`raw_embeds`），在 `impl_raw_secure` 的范围内（连接短于 10^64 字节、提交的请求在 `RawScope` 内）其请求方向满足 `ReqSafe`。`ImplRaw` 没有响应方向，所以这里只有 `ReqSafe`；`ImplRaw` 的非平凡具体运行尚未构造，非空性由 `ea_sat` 在池模型上给出。
- 依赖清单：`int_safe` 加入 `scripts/impl-deps.py` 与 `scripts/impl-deps-term.py` 的根；它在证明项中用到的精化引理与其他根相同（17 条）。

## 4. EA10：端到端 Assurance Matrix

每一行是结论链上的一环。「机器证明」指本仓库 Rocq 定理，无公理；「外部证明」指在别的仓库或工具里完成、这里按哈希引用的证明；「人工假设」指没有机器证明支撑、由人核对或作为前提写进定理的条件；「未覆盖」指既没有证明也没有作为前提出现。

| 环节 | 结论 | 类别 | 依据 |
| --- | --- | --- | --- |
| RFC 语义 | `Spec`、`Response.spec_exchange`、`RSer` 是 RFC 9110/9112 的形式化 | 人工假设（解释的准确性） | `docs/rfc-coverage.md`、`docs/rfc-requirements.md` |
| nginx 请求解析的 C 代码 | 六个 C 函数计算 fv-nginx 的 `Spec*` 模型 | 外部证明（VST，fv-nginx；CompCert Clight 语义；`base_aligned8` 等参数） | `docs/impl-refinement.md` T1、`docs/nginx-bridge.md` |
| C 模型与 fv-http 模型 | 六条桥接定理、`lowcase_key`、target | 机器证明 | T2、T4、T6 |
| 调用方组合与跨读循环 | `c_req` 一次从头判定等于 nginx 的调用顺序 | 人工假设（续读等价已证，调用方循环与缓冲区搬移未证） | T3、T7 |
| 头部处理函数 | `t_handle`、`t_close` | 人工假设 | T5 |
| 单连接实现模型 | `impl_raw_secure`：任意字节客户端下 hop 2 安全 | 机器证明 | `ImplRaw` |
| 连接池与复用 | `pool_isolation`；`raw_embeds` | 机器证明 | CP |
| 请求/响应关联 | `rr_e2e_indexed`、`rr_resp_tiles_strong` | 机器证明 | RR、RRC |
| nginx 的上游响应读者 | 满足 `ExchangeRefines` | **人工假设，且已知有偏差**（`NgxResp.ngx_resp_dev_1xx`：真实 nginx 在 1xx 上与 RFC 读者不同） | `Deploy.d_reader` |
| 后端 | 读请求用 `spec_full_mr prof`；只写回答（`r_bad = false`） | 人工假设（环境） | 模型参数、`RespSafe` 前提 |
| 部署配置 | `HostCfg`、默认 `proxy_pass` 等 | 人工假设（部署） | `Deploy.d_host`、T9 |
| 环境与输入范围 | `Bound`、`Scope`（`RawScope`：target 与字段在 RFC 范围内、origin-form） | 人工假设（环境），部分由定理拆分 | `Env`、`docs/input-domains.md` |
| SD 投影 | 请求方向 ¬K1、¬K3、¬K5；响应方向同；消息终点独立观察 | 机器证明 | INT、EA02 |
| SD 定义本身 | K3 是请求走私的结构核心 | 人工假设（定义的外部有效性，SD 分支评估中） | `docs/smuggling-definition-v6.md`、`smuggling-assurance.md` |
| 统一谓词与传递 | `int_safe`、`impl_secure` | 机器证明 | EA05、EA07 |
| 实现被模型覆盖 | 真实 nginx 的执行都对应模型执行 | **部分**：请求处理经 T1–T7（外部证明 + 人工假设）；连接层是对模型的全称前向模拟；事件循环、内存、超时、调度未建模 | T10、T11 |
| FIN 的延迟观察 | 晚到的请求得不到响应 | 机器证明（`RRLate`）；`RRLate` 下的 `rr_e2e` 未重证 | `docs/request-response.md` |
| K4 / 头部语法一致性 | — | 未覆盖（投影没有头部边界，`off_not_sufficient_k4`） | |
| 第一跳的 SD 配置 | — | 未覆盖（客户端没有写入意图） | |
| `proxy_request_buffering off`、流水线、超时 | — | 未覆盖 | T10、T11 |
| 非干扰、响应内容保密 | — | 未覆盖 | `docs/request-response.md` |
| HTTP/2、HTTP/3 上游 | — | 本链未覆盖（有单独的语义模型） | `docs/h2-h3-design.md` |

**能说的结论。** 在 `Deploy`、`Env`、后端合规与上表列出的人工假设下，nginx 的 HTTP/1.1 连接池模型的每个可达状态，以及任何被它覆盖的实现的每个可达状态，满足 `IntSafe`：两个方向都没有 K1、K3、K5 违反，后端读到的每条请求来自唯一客户端的一段连续字节，每个响应交给发出对应请求的客户端，内容是后端对那条请求的回答。

**不能说的结论。** 真实 nginx 部署没有请求走私。差距在上表的人工假设与未覆盖项里，最主要的是：nginx 上游响应读者不满足 `ExchangeRefines`（已知 1xx 偏差）、调用方循环与事件层没有机器证明、真实执行被模型覆盖只在请求解析与连接状态机上有证据。
