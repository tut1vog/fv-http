# HF 最终目标与验收标准

本文记录 HTTP 协议形式化（HF）的最终目标，由项目负责人确定。四个层次写作 HF-L1 至 HF-L4，与其他研究线的 L1–L3 证据等级无关。

HF 与 SD 同属 FS 支线。安全问题所用的部署与协议基线、总裁决，以及交给 FS 的义务，见[统一目标与总裁决](research-goals.md#统一目标与总裁决)，FS 不另设目标范围。

## 1. 最终目标

建立一套完整、准确、自洽的 HTTP 形式化规约，使开发者无需查阅原始 HTTP RFC，仅依据 fv-http 的形式化规约及明确声明的外部依赖，即可独立实现符合相应协议要求的 HTTP 客户端、服务器及代理。

## 2. 四个验收层次

| 层次 | 名称 | 定义 | 是否必须 |
| --- | --- | --- | --- |
| HF-L1 | 规范追溯（Specification Traceability） | 每条 RFC 规范要求都有明确归属，要么已经形式化，要么明确写出其依赖的外部假设或不形式化的理由 | 必须 |
| HF-L2 | 语义完整性（Semantic Completeness） | 形式化定义完整、准确地描述协议规定的义务、禁止行为、许可行为及实现自由度 | 必须 |
| HF-L3 | 实现充分性（Implementation Sufficiency） | 开发者无需查阅原始 RFC，仅依赖形式化规约及明确声明的外部依赖，即可独立实现符合相应 RFC 要求的软件 | 必须 |
| HF-L4 | 可执行规约（Executable Specification） | 能够直接从形式化定义中提取可运行的参考实现 | 可选 |

## 3. 终止条件

HF 最终至少达到 HF-L3，同时满足 HF-L1、HF-L2、HF-L3 的全部要求。

- HF-L1 要求规范处理覆盖率达到 100%。
- HF-L2 要求保留 RFC 允许的合法实现选择，不强制协议具有唯一确定的行为。
- HF-L3 要求任何影响合规实现的协议义务，都不能仅通过登记不形式化的理由来满足终止条件。
- HF-L4 不作为 HF 闭合的必要条件。

形式化规约可以采用不可直接执行的数学关系定义，但必须为实现者提供足够完整的行为约束和外部接口契约。

## 4. 独立实现验证

HF-VIII 应开展独立实现实验，验证 HF-L3 实现充分性。

客户端、服务器和代理的实施方仅允许使用 fv-http 形式化规约及明确许可的外部依赖，独立评价方依据原始 RFC 和独立合规测试进行验收。

实验中发现的每一个必须回到 RFC 才能解决的协议语义问题，都应登记为规约缺口，完成修正并重新验证。

独立实现实验是 HF-L3 的重要实证依据，但不能替代规范翻译的独立审查。

## 5. 里程碑

最终目标不变，推进分为两个里程碑（2026-12-24 确定）。

| 里程碑 | 目标 | 达成条件 |
| --- | --- | --- |
| HF-M1 | 支持协议安全性证明 | HS 与 SD-II 具备开展联合证明所需的协议语义 |
| HF-M2 | 完整形式化 HTTP | 规范条目 100% 处置，达到 HF-L1、HF-L2、HF-L3 |

HF-M1 按协议版本分别完成，后面的版本不阻塞 HTTP/1.1：

| 子里程碑 | 范围 |
| --- | --- |
| HF-M1-H1 | HTTP/1.1 |
| HF-M1-H2 | HTTP/2 |
| HF-M1-H3 | HTTP/3 |
| HF-M1-Translation | 版本之间的转换 |

HF-M1-H1 由 HF-III 完成：

| 阶段 | 任务 | 内容 |
| --- | --- | --- |
| HF-III-A | HF91–HF100 | 消息与双向执行基础（[`hf-iii-a-v1.md`](hf-iii-a-v1.md)） |
| HF-III-B | HF101–HF110 | 增量读取与流式传输（[`hf-iii-b-v1.md`](hf-iii-b-v1.md)） |
| HF-III-C | HF111–HF120 | 持久连接与连接的生命周期（[`hf-iii-c-v1.md`](hf-iii-c-v1.md)） |
| HF-III-D | HF121–HF130 | 多个请求与响应的关联（[`hf-iii-d-v1.md`](hf-iii-d-v1.md)） |
| HF-III-E | HF131–HF140 | Expect 与提前响应 |
| HF-III-F | HF141–HF150 | 代理执行与合法改写 |
| HF-III-G | HF151–HF160 | CONNECT、Upgrade 与隧道 |
| HF-III-H | HF161–HF170 | HF-M1-H1 集成 |

RFC 9110 其余条目的收尾（含全部勘误的核查）、完整的缓存语义与独立实现实验归 HF-M2。HF-L4 仍是可选的后续目标。

各研究线的分工不变：HF 定义 RFC 允许与要求的行为，SD-II 定义安全性质，HS 证明标准的安全性，IV 证明实现符合。HF 不为了让安全性质更容易证明而收窄 RFC 允许的行为。

## 6. 现状

[技术验收记录](hf-acceptance.md)汇总七份 RFC 和已声明外部契约范围内的 HF-L1、HF-L2、HF-L3 通过意见及复现方法。项目负责人已于 2026-12-26 批准 HF-M2，全部里程碑关闭，HF 转入[维护模式](hf-acceptance.md#最终批准)。[最终角色入口清单](hf-role-entry.md)说明四个角色各自必须使用的规约，[最终复核记录](hf-final-review.md)说明补写接口由谁复核。早期报告所列缺口按后续来源映射、角色审查和独立复验追踪。新增反例仍须按原标准处理。

## 7. 各轮验证记录

[来源核对](hf-trace.md)记录七份 RFC 的 1305 个规范关键词位置、742 个章节入口和 36 条勘误的声明映射。[角色审查](hf-review.md)已覆盖以上位置，严格检查通过。后续结合独立实现复核[请求定界的兼容范围](hf-ingress.md)等跨模块行为。[HF-VIII 预实验](../experiments/hf-viii/README.md)记录 HTTP/1.1 三个独立实现的有限互操作结果及待复验问题。两者均不构成最终验收。

[多版本流实验](../experiments/hf-viii/streams/README.md)记录三方共同识别的 QUIC 流号规约缺口、补发材料及九种代理组合的有限复验。

[共享缓存复验](../experiments/hf-viii/cache/README.md)通过独立评价定位了日期解释冲突，记录了两轮规约修订和复验结果。

[经典 CONNECT 实验](../experiments/hf-viii/handoff/README.md)发现并复验了跨版本长度语义、分块拒绝和切换前字节归属问题。

[QPACK 实验](../experiments/hf-viii/qpack/README.md)补充了指令流分片和标记交付规约，并复验双端重排。

[HPACK 双端实验](../experiments/hf-viii/hpack/README.md)复核多次调整容量的逐出语义和两种压缩格式间的标记保留。

[H1 事务复核](hf-ingress-transaction.md)连接字段行、Expect、完整读取、逐次复用和客户端错误归属。

[角色语义审计](hf-review.md)将原文位置与具体行为分开统计。剩余 partial 和 gap 不能计为已完成。

[双向增量复验](../experiments/hf-viii/duplex/README.md)验证分块请求与 Expect 的组合、错误后终止、条件请求及 426 转发。

[独立抽查后的组合要求](hf-role-composition.md#独立抽查后的组合要求)记录对缓存、转发与推送入口的修正。[三方流实验](../experiments/hf-viii/streams/assessment.md)还检出了三个角色共享的设置解释问题。完整角色实现及外部依赖复核仍是 HF-L3 的验收条件。

[共用语义依赖](hf-contract-common.md)和[传输与转换依赖](hf-contract-transport.md)区分外部实现证据和仍需由 HTTP 规约约束的组合条件。[目标来源复验](../experiments/hf-viii/streams/assessment.md#authority-follow-up)包含只收到 CONNECT 头部时的拒绝路径。

[带时钟的三方缓存复验](../experiments/hf-viii/streams/assessment.md#clocked-cache-transactions)覆盖三种直连和九种代理组合，核对验证请求、304 与 200 的选择、Age 和写入失效。实验限定单个未完成事务与单一表示。

[日期比较复验](../experiments/hf-viii/streams/assessment.md#civil-clock-follow-up)把原始修改时间、公开验证器和源站条件结果关联起来。[缓存复验](../experiments/hf-viii/cache/assessment.md#civil-comparisons)另查验证生成、304 目标、HEAD 更新和闰秒前后变体的选择。

[尾部字段复验](../experiments/hf-viii/streams/assessment.md#trailer-fields)将请求的 TE 声明与响应尾部的保留义务关联。代理选择不承诺上游完整保留，客户端分别记录接收字段和应用结果。该实验限定一种自定义列表字段。

[持续会话集成](../experiments/hf-viii/streams/assessment.md#persistent-service)用同一组角色和连接交错执行跨版本缓存、尾部字段、闰秒日期、写入和范围请求。30 个串行会话包含 618 个已完成事务。并发写入、多源选择及一般范围语义不在这组实验内。

[二进制范围复验](../experiments/hf-viii/streams/assessment.md#binary-ranges)覆盖 528 个持续会话事务。另用原始 HTTP/1.1 输入复验代理移除逐跳字段时的条件冲突、206 元数据丢失和缺失 Date。本轮修订限于 /file，其他路径见下一轮。

[HTTP/3 取消复验](../experiments/hf-viii/streams/assessment.md#quic-cancellation)使用带错误码的双向事件，复核收到 STOP 后由哪一层发送 RESET、部分处理后禁止拒绝以及跨跳请求归属。实验假定无丢包，未与连接关闭并发。

[三方集成复验](../experiments/hf-viii/streams/assessment.md#integrated-service)使用同一组入口重复持久会话和范围实验，并把缺失 Date、冲突条件检查扩展至五条应用路径。复验发现取消写入后仍可能对旧标签返回 304。[状态接收规约](../theories/HFCacheStatusDelivery.v)和客户端、代理修订已通过复测。仍限定已验证的单一来源与串行写入。

[独立合规复审](../experiments/hf-viii/streams/assessment.md#independent-service-review)对三方集成入口分版本测试并复验。条件字段合并、取消码的方向及通知前序的译规问题分别见[转发复核](hf-independent-relay-status.md)和[关停复核](hf-independent-cancel.md)。最终复验包可由 streams/reproduce.sh 恢复到 civil/reviewed。
