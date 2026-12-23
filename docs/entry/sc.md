<!-- 语义对应 SC：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1260 -->
- **语义对应 SC-I（SC01–SC10）。** SC 检查 TD、SD 1.0 与 HS 三套语义之间的对应，第一轮只处理 TD-L2 的四项主张与 HS-IV-A 的冻结协议域。TD-Σ 的 MDEV/MPAIR 成员谓词 `TSCand.SD_pair`（读方视图是转发视图的前缀）**不是**冻结的 SD 1.0：在一般 PAIR 系统空间上、经固定观察映射 `HSDomain.pi`，两者互不蕴含（`SCPair.sdpair_sd10_incomparable`：应答后关闭的后端满足前者、违反后者，分帧正确而报错方法的后端反之），共同的只是一个充分核心——在写方类上忠实的后端同时满足两者（`SCPair.core_both`）；MPAIR、MDEV 各自可构造系统子域上的关系仍待独立审查。四项主张的请求边界现象都能在冻结的 SD 1.0 上证明：L2-1 在 v0.6 见证上 SD 1.0 边界违例当且仅当偏差跳过 POST /x 的内容（`SCL2.sc01_iff`，是违例与一个行为属性的等价，不是两个安全谓词的等价），L2-2 的逐步转发输出被协议族内的 RFC 后端读成两条、截断后为一条（`SCL2.sc02_violation`、`sc02_capped_safe`），L2-3 代理一跳违例、服务器一跳安全（`SCL2.sc03_proxy_violation`、`sc03_server_safe`），L2-4 被 RFC 后端与 nginx 后端都读成两条（`SCL2.sc04_violation`、`sc04_violation_ngx`）；L2-3 的历史后果（响应归属与缓存）不是请求边界性质，也不在模型内。HS 的 `hs_proto_no` 精确迁移到协议合规子域（写方字节是 `SpecSends`、后端在 `ProtoRecv`）：执行覆盖与性质迁移都已证明（`SCHS.sc07_cover`、`SCHS.sc07_transfer_pi`），覆盖只用到「剩余字节是输入的后缀」（`SCHS.spec_suffix`，由 `Spec.Req` 的定义证明）。有边界违例的观察不是当前冻结 `ProtoExec` 中任何执行的观察（`SCHS.sc07_nogo`；这不说明它在完整形式化协议或 RFC 之外），于是 HS 对四个违例见证给出归因（`SCL2.sc07_attribution`）：L2-1、L2-3 的后端在形式化接收方族之外，L2-2、L2-4 经 RFC 后端 `be_spec strict` 推出写方输出不是规范报文（nginx 接收方的 `ProtoRecv` 成员资格未证）。没有一项被证明是 SD 1.0 的表达限制；路线裁决为证据不足、暂不选择：已有的公共部分是统一观察与共同充分条件，还没有被两种性质共同蕴含的公共安全性质。86 条结果全部不含公理。见 [`sc-i-v1.md`](sc-i-v1.md)。

<!-- entry results-proved 1440 -->
- SC01–SC07（SC-I）：TD-Σ 的 `SD_pair` 与 SD 1.0 互不蕴含及其共同充分核心；四项 TD-L2 主张在 SD 1.0 上的实例结论（L2-1 双向，L2-2 截断对照，L2-3 两跳对照，L2-4 两种后端）与安全侧的族结论；RFC 接收方剩余字节的后缀性质；局部执行到 HS 冻结协议执行的覆盖构造、`hs_proto_no` 的迁移、违例观察的不可覆盖性与写方或读方归因；`kw` 与 L2-3 客户端请求是 `SpecSends`。全部不含公理。

<!-- entry roadmap-done 2060 -->
| 语义对应 SC-I（SC01–SC10） | 四项 TD-L2 主张与 SD 1.0、HS-IV-A 冻结域的逐项对应：局部谓词与 SD 1.0 的关系（互不蕴含、共同充分核心）、实例与族结论、观察语义保持审查、HS 执行覆盖与性质迁移、违例的不可覆盖与归因、原因归属、复用审计、对四条路线的阶段性裁决（证据不足，暂不选择）；`scripts/check-sc.sh` | [`sc-i-v1.md`](sc-i-v1.md) |

<!-- entry theorems-lines 3600 -->

## 语义对应 SC-I（SC01–SC10）

见 [`sc-i-v1.md`](sc-i-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `SCPair.core_both`、`SCPair.core_both_sys` | 在写方类 `W` 上忠实的后端同时满足 `TSCand.SD_pair` 与 SD 1.0 | `faithful_on W be` |
| `SCPair.sdpair_not_sd10`、`SCPair.sd10_not_pair`、`SCPair.sdpair_sd10_incomparable` | 一般 PAIR 系统空间上 `SD_pair` 与 SD 1.0（经 `HSDomain.pi`）互不蕴含 | 具体反例；MPAIR、MDEV 可构造子域未审 |
| `SCL2.sc01_iff`、`SCL2.sc01_both` | L2-1 见证上 SD 1.0 边界违例当且仅当偏差跳过 POST /x 的内容（违例与行为属性的等价）；跳过时两谓词同时失败 | 固定输入、任意偏差 |
| `SCL2.sc01_family`、`SCL2.sc01_rfc_family`、`SCL2.sc04_safe_family` | 安全侧的 SD 1.0 族结论 | 写方类上的忠实性 |
| `SCL2.sc02_violation`、`SCL2.sc02_capped_safe`、`SCL2.sc03_proxy_violation`、`SCL2.sc03_server_safe`、`SCL2.sc04_violation`、`SCL2.sc04_violation_ngx` | L2-2、L2-3、L2-4 的 SD 1.0 实例结论 | 固定实例 |
| `SCHS.spec_suffix` | RFC 接收方留下的剩余字节是输入的后缀 | `spec q x = OAccept r rest c` |
| `SCHS.sc07_cover`、`SCHS.sc07_transfer`、`SCHS.sc07_transfer_pi` | 写方是 `SpecSends`、后端在 `ProtoRecv` 的局部执行被一跳 `ProtoExec` 执行精确覆盖，由 `hs_proto_no` 得 SD 1.0 安全 | 协议合规子域 |
| `SCHS.sc07_nogo`、`SCHS.sc07_writer_or_reader`、`SCL2.sc07_attribution` | 违例观察不被当前 `ProtoExec` 中任何执行产生；四个见证的归因 | 只到当前冻结域 |

<!-- entry limitations-scope 3500 -->
- **语义对应（SC-I）**：只处理 TD-L2 的四项主张与 HS-IV-A 的冻结协议域。SD 1.0 上的结论对 L2-1 是固定输入上任意偏差的双向结论，对其余三项是固定实例；族结论只在安全侧（由写方类上的忠实性推出）。观察映射是 HS-I 的 `HSDomain.pi`：写方报文取组件本意发送的那条报文，读方报文按后端留下的剩余字节计算消费；它不含内容（方法、目标、正文），并把关闭时丢弃的字节算作消费（SC-O6）。HS 的迁移只到协议合规子域；TD 写方类是否落在 `SpecSends` 内未证（SC-O1），MPAIR、MDEV 可构造子域上 `SD_pair` 与 SD 1.0 的关系未证（SC-O2），读方统一已由 TD #605 的 `CompStream.mstream` 给出，但 `mstream` 条数与 `rends` 边界观察的一般对应未证（SC-O3b）。违例执行只证明了不在当前 `ProtoExec` 中，不说明它在完整协议或 RFC 之外。L2-3 的响应后果能否由 SD 1.0 表达未定（SC-O5）。见 [`sc-i-v1.md`](sc-i-v1.md) 第 13 节。

<!-- entry architecture-graph 2600 -->
    SC["语义对应 SC<br/>SD_pair ⇄ SD 1.0、HS 复用"] -->|已证：sdpair_sd10_incomparable、core_both、sc01_iff| H
    HS -->|复用：hs_proto_no（sc07_cover、sc07_transfer）| SC

<!-- entry architecture-relations 7100 -->
| TD-Σ 成员谓词 `SD_pair` ⇄ SD 1.0（SC-I） | 已证：一般 PAIR 系统空间上互不蕴含（`SCPair.sdpair_sd10_incomparable`），共同充分核心（`SCPair.core_both`）；L2-1 实例上边界违例与跳过行为双向（`SCL2.sc01_iff`） | `theories/SCPair.v`、`theories/SCL2.v` | MPAIR、MDEV 可构造子域上的关系（SC-O2） |
| 局部 PAIR 执行 → HS 冻结协议执行（SC-I） | 已证（协议合规子域）：`SCHS.sc07_cover`、`SCHS.sc07_transfer_pi`；违例观察不在当前 `ProtoExec` 中：`SCHS.sc07_nogo` | `theories/SCHS.v` | TD 写方类与 `SpecSends` 的包含（SC-O1）、关系型接收方（SC-O4） |

<!-- entry guide-paths 8500 -->

### 语义对应 SC

<!-- entry guide-paths 8510 -->

1. [`sc-i-v1.md`](sc-i-v1.md)：SC-I 报告。第 0 节是结论，第 1 节是结果矩阵，第 2 节是共同的观察映射，第 3–6 节逐项对应 L2-1 到 L2-4，第 8 节是观察语义保持审查，第 9 节是 HS 复用，第 10 节是原因归属，第 12 节是路线裁决与三个研究问题的回答。定理从 `theories/SCPair.v` 的 `SD10`、`core_both`、`sdpair_sd10_incomparable` 读起，再读 `theories/SCHS.v` 的 `sc07_cover`、`sc07_nogo` 与 `theories/SCL2.v` 的 `sc01_iff`、`sc07_attribution`。
