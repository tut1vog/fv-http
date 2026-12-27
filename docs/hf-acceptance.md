# HF 技术验收记录

2026-12-26，分支 `codex/hf-integration`。根据[既定目标](hf-goals.md)，独立评价智能体在已登记的七份 RFC 和声明的外部契约范围内给出 HF-L1、HF-L2、HF-L3 通过意见。最后一个复现的阻碍是带关闭选项的 103 信息响应，客户端和代理均已修订并通过复验。HF-L4 为可选项，本次未执行程序提取。

## 最终批准

2026-12-26，项目负责人审阅 PR #729 的提交 `ef3c28bf`（包含 PR #725 的全部成果）后，批准 HF-M2，并接受 HF-F114 至 HF-F117。HF-M1-H1、HF-M1-H2、HF-M1-H3、HF-M1-Translation 与 HF-M2 均已关闭。

批准的含义是：在登记的七份 RFC、固定勘误及声明的外部契约范围内，形式化规约足以独立指导 HTTP 客户端、服务器和代理的实现。依据是规范追溯、语义审查、机器检查与独立实现实验。批准同时确认了[负窗口的默认解释](hf-role-entry.md#6-http2-负窗口的判定口径)。

以下三点没有得到证明：

- 自然语言的 RFC 与 Rocq 定义完全等价。
- 三个独立的 Python 实现完全精化形式化规约。
- HTTP 协议不存在请求走私或其他语义失步。

HF 转入维护模式，不再主动扩展研究范围。发现具体的翻译偏差或语义遗漏时，定向重开相关义务，并检查对其他研究线的影响，结果记入[维护记录](hf-maintenance.md)。HF-L4 留作以后独立的研究项目。

## 验收对象

规约输入是 RFC 7541、9110、9111、9112、9113、9114、9204 及[固定勘误快照](hf-trace.md)。实施者使用剥离注释的 Rocq 包、应用与事件接口、自己的实现和明确许可的依赖。最终复核包有 372 个模块，清单 SHA-256 为 `e1dd4a987e95573766fe4ea8c84c306d53d44af2a3e7f618f3904da2f8ca11b8`。已在独立目录核对清单并从头构建全部模块。

四个角色各自必须使用的规约入口以[最终角色入口清单](hf-role-entry.md)为准，清单中的名字由 Rocq 核对。合规实现须把[通用外部契约](hf-contract-common.md)和[传输契约](hf-contract-transport.md)绑定到真实输入。比如证书身份、接收时刻、当前表示、上游请求归属、处理历史和首条关闭通知到达时的分配数都须按同一执行取值。各层声明的组合顺序见[角色处理入口](hf-role-composition.md)。局部证明中的策略参数不得擅自作为所有实现的义务。

### 版本与历史材料

规约的验收基线是 PR #725 的提交 `99dac0b6f946cbaf7f8c4e0920f0e74f518e7177`。最终整改（HF-F114 至 HF-F117）在此基础上只新增 [HFH2DebtHistory](../theories/HFH2DebtHistory.v) 与 [HFReviewCompose](../theories/HFReviewCompose.v)，基线中已有的 `theories/HF*.v` 只有一处改名：`HFFieldPolicySyntax.pair_unique` 改为 `quoted_pair_unique`，陈述与证明不变（`pair_` 前缀由旧证明审计保留给双实现定理）。前者把负窗口的严格读法定为默认判定，因此合规判断比基线更严。三个独立实现的发送路径都通过了按这一读法编写的随机交错测试。之后的 [HS-O52](hf-iii-d-v1.md#hs-o52分帧一致条件的局部版本) 在 HFMulti 中增加了较弱前提的引理，原定义与原定理的陈述不变，不影响合规判定。

各轮实验的规约输入连同基线版本都存入[固定输入归档](../experiments/hf-viii/frozen/README.md)，全新检出即可重建，不依赖 Git 历史或当前规约。

## 判定依据

| 层次 | 结果 | 证据 |
| --- | --- | --- |
| HF-L1 | 登记范围内 100% 处置 | [来源清单](hf-trace.md)中的 1305 个关键词位置、742 个章节入口、36 条勘误全部关联，共 2083 个位置。另列 45 个编辑性入口。142 项 ABNF 产生式一致。 |
| HF-L2 | 经逐项审查、独立复核及[定向复核](hf-final-review.md)通过 | [角色审查](hf-review.md)有 2495 条已核对规则和 113 条背景记录，无 partial 或 gap。Rocq 解析 4202 个关联声明，6159 条定理、引理和例子均在全局上下文下闭合。独立复核的依据与修订见下表。 |
| HF-L3 | 三方独立实现与复验通过 | 实施者分别实现[客户端](../experiments/hf-viii/streams/client_service.py)、[服务器](../experiments/hf-viii/streams/server_service.py)和[代理](../experiments/hf-viii/streams/proxy_service.py)。评价方使用原文和独立字节样例。35 个专项验收方法及 47 个集成重放方法全部通过，另有[关闭矩阵](../experiments/hf-viii/streams/test_accept_close_matrix.py)覆盖 344 组交付。 |

HF-VIII 全套回归运行 325 个 unittest 方法，另含三方自测。统计由不同检查产生，存在重叠。来源位置覆盖率不表示测试覆盖率。独立评价与负例复测提供实现充分性的实证，不能从编译成功或条目计数单独推出这一结论。

| 范围 | 译规复核或契约 | 独立实现证据 |
| --- | --- | --- |
| HTTP/1.1 | [接收与响应归属](hf-ingress-transaction.md)、[关闭](hf-h1-close-audit.md) | [语法、分帧和关闭](../experiments/hf-viii/streams/accept-h1.md)、[双向交互](../experiments/hf-viii/duplex/README.md) |
| HTTP/2 与 HPACK | [帧、状态、压缩](hf-independent-h2.md) | [协议复验](../experiments/hf-viii/streams/accept-h2.md)、[压缩双端](../experiments/hf-viii/hpack/README.md) |
| HTTP/3 与 QPACK | [消息与压缩](hf-independent-h3.md)、[取消与关停](hf-independent-cancel.md) | [协议复验](../experiments/hf-viii/streams/accept-h3.md)、[压缩双端](../experiments/hf-viii/qpack/README.md) |
| 版本转换 | [跨版本字段及消息](hf-review-translation.md)、[转发条件](hf-independent-relay-status.md) | [三种直连与九种有序代理组合](../experiments/hf-viii/streams/assessment.md#integrated-service)、[隧道](../experiments/hf-viii/handoff/README.md) |
| 共享语义与缓存 | [通用语义](hf-independent-common.md)、[状态接收与失效](hf-independent-relay-status.md) | [缓存复验](../experiments/hf-viii/streams/accept-cache.md)、[条件与范围](../experiments/hf-viii/streams/assessment.md#binary-ranges) |

## 缺口处置

- QUIC 流号、民用时刻与闰秒、尾部字段承诺、取消时的错误码及复位责任等问题均有修订及再次交付记录。实际输入以[各轮清单](../experiments/hf-viii/streams/reproduce.sh)为准。最后一次独立译规复核另查条件行合并、错误码方向、真实通知前序，三方以 civil/reviewed 复核本角色。
- 规约已有规则而实施方遗漏的行为单独修复。包括折行展开、等待 100 时的转发、未标记表示的条件、取消写入后的旧副本、只匹配代理新增标签的 304、禁止的尾部区段及 103 的关闭时点。[独立复审记录](../experiments/hf-viii/streams/assessment.md#independent-service-review)保留最初失败和复测结果。
- 抽查后补写的接口由他人[定向复核](hf-final-review.md)。RFC 9113 §6.9.2 负窗口按严格读法判定，另一种读法及理由一并保留。
- 本轮无已知仍需查原始 HTTP RFC 才能解决的未结语义问题。发现新反例时须按相同标准重开对应义务、修订并重新独立验证。

## 适用边界

三方集成实验使用预建立的可信通道、单一 HTTPS 来源和串行写入，普通请求另有并发、流量控制和关闭交错测试。隔离依靠独立会话与材料限制，共享文件系统，无法排除模型已有知识。测试未穷尽任意并发调度、资源上限、扩展或部署配置。其他来源、生产 TLS/QUIC 栈及外部库的正确性须在具体接入时另行验证。代理采用的本地错误码、是否重试和提前淘汰均为实现选择。此记录不认证某一产品，不给出 HS 或 SD-II 的安全结论。

## 复现

在仓库根目录执行以下命令，`RFC_DIR` 指向[固定源文件](hf-trace.md)所在目录。原文核对只由评价方执行。

```sh
python3 scripts/hf-trace.py --report --require keyword --require section --require erratum --sources "$RFC_DIR"
python3 scripts/hf-abnf.py "$RFC_DIR/rfc9110.xml"
python3 scripts/hf-review.py --strict
bash scripts/check-hf.sh
bash experiments/hf-viii/reproduce-all.sh
bash scripts/check-hf-viii.sh
```

独立构建步骤见[材料说明](../experiments/hf-viii/streams/README.md#独立评价与复现)。重建早期录入材料只读取固定输入归档。归档与原提交的逐字节比较由 `freeze.py compare` 给出，这一项需要保留原提交。
