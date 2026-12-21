# AR-III：实证证据登记与生命周期管理（AR21–AR30）与 AR-F03、AR-F04

本阶段不新增定理，不改任何 Rocq 源文件，不改其他研究分支的理论定义，也不做新的实测。它把各研究线已经收集的外部证据（EV 冻结的事实与评价、规范验证、nginx 差分测试、CI 与本地机器检查）登记成可以机器核对的记录，并对每条记录回答八个问题：来自哪里、支持或反驳什么主张、适用于哪个版本与配置、依赖哪些其他证据和假设、是否独立、是否仍有效、能否独立复核、有没有冲突证据。登记表是 [`registry/evidence/external.json`](../registry/evidence/external.json)，校验器是 `scripts/ar-evidence.py`；任一条可用 `python3 scripts/ar-evidence.py explain AREV-PG-CVE-2025-4366`（证据）或 `explain ARCL-PG-FIX`（主张）查看。

同一轮还修正了 AR-II 的两处不足：精化关系的条件完整性（AR-F03）与没有假设节点的 8 条信任项（AR-F04）。

## 0. 结论

1. **精化关系的条件不再能被删掉而升级。**（AR-F03，第 1 节）`REFINES` 边的必要条件由证明它的登记条目的信任项推出，与边上写的 `conditional_on` 逐项比对；缺少、替换、缩减都报错；无法确认条件完整时状态为 UNKNOWN，不会自动成为无条件的 PROVED。
2. **8 条信任项都有了处置，且不能从摘要中消失。**（AR-F04，第 2 节）2 条关联到新登记的假设节点，1 条是适用范围说明，1 条由另外两个登记条目消除（但其中一个是 UNKNOWN，所以仍保留在摘要中），4 条是尚未解决的 UNKNOWN。校验器核对每条信任项在摘要中恰好出现一次。
3. **34 条证据、27 条主张、2 条冲突登记完毕**（AR21–AR29），覆盖 EV 冻结记录中与 31 条试点资产相关的部分。每条证据有稳定编号、来源、类型、引用位置与内容指纹、适用版本与配置、采集方式、可复现状态、生命周期与对各主张的关系。
4. **主张的状态由校验器计算，不写在文件里。**（第 4、6 节）27 条主张中：SUPPORTED 4、SINGLE_SOURCE 6、NOT_INDEPENDENT 3、CONDITIONAL 2、SCOPE_LIMITED 2、UNKNOWN 1、REFUTED 4、UNSUPPORTED 5。没有 PROVED 这一档，依赖图里的假设仍是 ASSUMED。
5. **独立性按共同来源计算。**（第 6 节）Cloudflare 的公告、CVE-2025-4366（CNA 也是 Cloudflare）与修复提交算一个来源，所以「Pingora 0.5.0 修复了该问题」只有 SINGLE_SOURCE，与 EV 的 UNKNOWN 一致；K3 与走私的对应、Pingora 案例是 Hidden 一类，其支持都建立在同一份 SD 人工编码之上，记为 NOT_INDEPENDENT；规约用自己抽取的解析器复核见证不计入独立支持。
6. **矛盾证据保留并解释。**（第 7 节）Node.js 2022-07 公告的修复声明保留为 SUPERSEDED，与之后的更正、CVE 记录、EV 的 REFUTED 一起登记在冲突 CONF-01 中；桥接前的模型差分（两处不一致）与之后的桥接证明登记在 CONF-02 中。
7. **对 AR-II 的两处更正。**（第 8 节）AR-II 把「CI 作业通过」列为「被调合同成立」的证据，把「写出器模型在 `qw_ok` 内」列为「真实写出器属于写出类」的证据。前者只说明在合同假设下证明通过，后者只关于模型；现在两者的关系都是 IRRELEVANT，相应假设不再显示为有支持。

## 1. AR-F03：精化关系的条件完整性

问题：AR-II 中删掉 `REFINES` 边上的 `conditional_on`，状态会变成 PROVED。原因是条件只从边上读，没有独立依据。

现在必要条件有独立依据：证明这条精化的登记条目（`proved_by`）自己的信任项。

- **定理本身的逻辑前提**：该条目的显式前提（`PREMISE`、`SECTION_HYPOTHESIS`、`TYPECLASS`）中属于模型语义的部分。它们是定理陈述的一部分，记为 `logical_premises`，使状态至多为 CONDITIONAL。
- **把定理用于实现所需的对应前提**：该条目中类别为 `IMPL_CORRESPONDENCE` 或 `EXTERNAL_EVIDENCE` 的信任项。处置为 LINKED 的项，其 `ref` 指向的假设构成 `required_conditions`；处置为 UNRESOLVED 或没有处置的项使条件集合不完整（`conditions_complete: NO`）。范围说明与已消除的项不进入条件集合。

`scripts/ar-graph.py` 比对 `required_conditions` 与边上写的 `conditional_on`：边上少了一个必要条件报「omits the necessary condition」；边上多出的、在条目信任项中没有依据的条件报「has no basis（a replaced or invented condition）」。状态计算：证明本身不够强（未编译、内核未检查、公理未审计或证据不新鲜）、条件缺失或多余、条件集合不完整、从外部对象出发却没有任何条件时，一律为 UNKNOWN；其余有条件或逻辑前提时为 CONDITIONAL；只有条件集合确认完整且为空时才是 PROVED。

nginx 请求行三段精化的当前状态：C → `SpecRequestLine.parse` 为 UNKNOWN（VST 单元的内核检查与公理审计没有运行；条件集合完整）；`parse` → `ngx_reqline` 为 CONDITIONAL（条件 `A:NGX-BRIDGE-SHARED-SOURCE`、`A:NGX-SHIM-LAYOUT`）；`ngx_reqline` → `NgxRL` 为 PROVED。

负向测试：删去一个条件、删去全部条件、用无关假设替换、缩减 C 段的条件集合，都被拒绝；删去条件后边的状态不是 PROVED；条件依据未解决时为 UNKNOWN（`scripts/test_ar_graph.py`）。

## 2. AR-F04：信任项的处置

AR-II 中有 8 条信任项没有假设节点。现在凡是类别为实现对应或外部证据、或形式为 `SCOPE` / `OBLIGATION` 的信任项都必须写明处置（`disposition`），由 `scripts/ar-check.py` 核对：

| 处置 | 含义 | 规则 | 这 8 条中 |
|---|---|---|---|
| `LINKED` | 已关联的可信假设 | 必须有 `ref`，指向依赖图中的假设节点 | 2：`AR-PROF-0002#t2`（观察来自实现，`A:OBSERVATION-SOURCE`）、`AR-SD-0003#t0`（人工归约，`A:CATEGORY-REDUCTION`） |
| `SCOPE_NOTE` | 只描述适用范围 | 不得有 `ref` | 1：`AR-SD-0004#t0`（见证只在模型上成立） |
| `DISCHARGED` | 已由其他证明消除 | `discharged_by` 必须是登记条目；若其中任何一条证明不够强，该项仍留在未证明假设中，并列入 UNKNOWN | 1：`AR-IMPL-0001#t0`（由 `AR-IMPL-0002`、`AR-IMPL-0004` 给出；后者为 UNKNOWN，所以仍保留） |
| `UNRESOLVED` | 尚未解决 | 列入 UNKNOWN | 4：`AR-IMPL-0003#t4`（HostCfg 与环境模型 T10）、`AR-COMP-0003#t2`–`t4`（中继与来源记录） |

`ar-graph.py` 另外核对：每条资产的每条信任项（公理除外）在摘要中恰好出现一次，作为显式前提、未证明假设、范围说明或已消除项之一；缺少报「trust items missing from the summary」，重复报「counted twice」。

## 3. 证据登记表（AR21–AR22）

**盘点（AR21）。** 生成的表（第 10 节）按集合列出现有证据与其中已登记或已关联的条数：EV 的来源、事实、主张与各轮评价，规范验证的方法目录，nginx 单元的差分测试，桥接前的模型差分，CI 作业记录与本地机器证据。没有登记的集合逐项列出。本轮只登记与 31 条试点资产及其假设有关的证据；EV 的其余事实与评价保持原样，留在 EV 的文件中，不复制。

**Schema（AR22）。** [`registry/evidence/external.json`](../registry/evidence/external.json)（`ar-external-evidence/1`）由人工维护，含六类对象：

| 对象 | 编号 | 内容 |
|---|---|---|
| 来源 | `ORIG-` | 谁产生了这条记录；同一发布方的公告、CVE 记录与提交算一个来源 |
| 解释 | `INT-` | 模型或评价标准所依据的人工解释（本项目对 RFC 的阅读、SD 的人工编码） |
| 模型 | `M:` | 可能用来生成检查用例的模型（用于识别「模型检查自己」） |
| 主张 | `ARCL-` | 分层的主张，见第 4 节 |
| 证据 | `AREV-` | 类型；引用 `ref`（`path` 加上 `key` 原文、`id` 或 JSON `pointer`）与内容指纹 `fingerprint`；来源与 EV 来源编号；派生关系；适用性；采集方式；可复现性；生命周期；对主张的关系 |
| 冲突 | `CONF-` | 相互矛盾的证据、解释、处理（EXPLAINED / UNRESOLVED）与读法 |

指纹是引用内容的 sha256：`key` 引用取原文所在的整行，`id` 与 `pointer` 引用取该 JSON 对象的规范序列化。`python3 scripts/ar-evidence.py pin AREV-…` 只在重新阅读之后记录新指纹。

**证据类型与强度分开。** 类型是 `FORMAL_PROOF`、`MACHINE_CHECK`、`MODEL_COMPUTATION`、`SPEC_CONFORMANCE`、`SOURCE_INSPECTION`、`DIFFERENTIAL_TEST`、`IMPLEMENTATION_OBSERVATION`、`PUBLISHED_CASE`、`INDEPENDENT_REPLICATION`、`MODEL_DISCREPANCY`、`EXPERT_JUDGEMENT`、`VERSION_RECORD`。它们之间不排名次。类型只决定它**能支持哪一层的主张**：形式证明与机器检查支持 FORMAL、MODEL；规范一致性检查与模型计算只支持 MODEL；源码阅读、差分测试支持 MODEL、IMPLEMENTATION；版本记录只支持 IMPLEMENTATION；公开案例支持 IMPLEMENTATION、SYSTEM；模型差异只能反驳。反驳、限定范围、未知与无关对任何类型都开放。AR-I 的 L1–L4、EV-R、EV-IA 等级不在这里出现，保持原义。

## 4. 证据与主张（AR23）

**主张分层。** 每条主张属于一层：

```
FORMAL（形式化命题）→ MODEL（模型层主张）→ IMPLEMENTATION（实现层主张）→ SYSTEM（系统层主张）
```

主张可以从低层派生到高层，不能反过来；跨层派生必须写明依据（`basis`）与条件（`conditions`），条件中以 `A:` 开头的必须是依赖图的假设节点。例：`ARCL-NGX-C-REFINES-SPEC`（部署的 nginx 请求行解析符合规格）由 `ARCL-F-NGX-VST`（VST 证明）派生，条件是被调合同、CompCert ABI、源码版本、shim 布局四个假设；`ARCL-SYS-NGINX-COMPOSED`（系统层组合安全）再由它派生，条件包括部署配置等于 T9 默认配置，没有任何部署证据。依赖图的每个假设节点都有一条主张（`assumption` 字段）。

**关系。** 每条证据对每条相关主张写一个关系：`SUPPORTS`、`REFUTES`、`LIMITS_SCOPE`（说明主张不覆盖某处）、`IRRELEVANT`（看起来相关但不相干，须写理由）、`UNKNOWN`，并写明依据。引用 EV 评价时写 `ev_result`，校验器核对：EV 的 SUPPORTED / REFUTED / OUT_OF_SCOPE / UNKNOWN 分别只能对应 SUPPORTS / REFUTES / LIMITS_SCOPE / UNKNOWN；该 EV 结果评价的就是这条主张对应的 EV 主张（`ev_claim`）。

**主张的状态（计算）。**

| 状态 | 条件 |
|---|---|
| `CONTESTED` | 当前有效的支持与反驳同时存在（无论冲突记录是否已解释） |
| `REFUTED` | 当前有效的证据中有反驳、无支持 |
| `SUPPORTED` | 支持来自至少两个独立来源组；或 FORMAL / MODEL 层主张有计入的形式证明或机器检查 |
| `SINGLE_SOURCE` | 计入的支持只来自一个来源组 |
| `NOT_INDEPENDENT` | 有支持，但都因共同解释、模型自生成或循环前提而不计入 |
| `CONDITIONAL` | 没有自己的支持，由有支持的主张派生，条件未确立；同时记下派生的等级（例如 CONDITIONAL（SINGLE_SOURCE）），见第 7a 节 |
| `SCOPE_LIMITED` | 只有限定范围的证据 |
| `UNKNOWN` | 只有关系为未知的证据 |
| `UNSUPPORTED` | 没有任何当前有效的证据，派生来源也不成立 |

只有 VALID 的证据计入当前状态；SUPERSEDED、EXPIRED、WITHDRAWN 的证据作为历史列出。冲突记录不参与状态计算（AR-F05，第 7a 节）。校验器还要求主张状态不推翻 EV 冻结的最终评价：EV 为 REFUTED 的主张只能是 REFUTED 或 CONTESTED，为 UNKNOWN 的不能是 SUPPORTED，为 OUT_OF_SCOPE 的必须有限定范围的证据。要表达与 EV 不同的看法，只能登记冲突并写出解释。

## 5. 适用性与可复现性（AR24–AR25）

**适用性。** 每条证据写明适用的版本列表、配置、平台、模型版本与成立前提，可选地指向依赖图的外部对象（生成 `VALID_FOR_VERSION` 边）。支持或反驳一条主张时，证据的版本必须与主张的版本有交集，否则报「across versions」。系统层主张的支持还必须来自写明部署平台与配置的证据。可选的 `valid_until` 过期后，VALID 的记录报错。

**可复现性。** 状态分为 `REPRODUCIBLE`（在 CI 或 Makefile 中重跑，`rerun` 指明文件与命令，校验器核对该文件确实运行该命令）、`REPRODUCIBLE_LOCALLY`（工具在仓库中，需本地运行）、`ARCHIVED`（原始材料已存档，不能重跑）、`NOT_REPRODUCIBLE`、`UNKNOWN`。前三种列出的材料必须存在。例：ABNF 等价、RFC 示例与文法生成在 CI 的 `validation` 作业中每次重跑；Lean 对照与 HTTP Garden 只有存档；Apache 写出器模型的读源码没有逐行记录，是 NOT_REPRODUCIBLE；EV 的记录由 `freeze.json` 的哈希冻结，是 ARCHIVED。

## 6. 独立性（AR26）

每条证据的**根来源**是它自己的来源加上它 `derived_from` 的所有记录的根来源。一条主张的计入支持按根来源合并成组：根来源有交集的记录属于同一组。另外三种情况不计入独立支持（但仍列出）：

| 标记 | 识别 | 本轮的例子 |
|---|---|---|
| `SHARED_INTERPRETATION` | 证据的评价标准与主张所依据的人工解释是同一份 | SD 的人工编码既定义 K3 的类别，又是 EV 判断「这是哪一类」的标准；HTTP Garden 的分诊用的就是写规约时对 RFC 的阅读 |
| `SELF_GENERATED` | 检查用例或判决由被检查的模型生成 | 规约缺陷见证由规约自己抽取的解析器复核 |
| `CIRCULAR_PREMISE` | 证据依赖的未证明假设，正是主张本身或其派生条件中的假设 | 本轮没有登记的实例；负向测试构造了「差分测试与派生共同依赖 shim 布局」 |

此外：`DERIVED` 标出派生记录（它的根来源已并入原记录，不会多算一组）；`SHARED_SAMPLE` 标出与另一条证据共用输入的记录（Lean 对照用的是本项目生成的报文，但判决来自独立实现，所以仍计入）；`INDEPENDENT_REPLICATION` 必须写明它重复的是哪条证据，且根来源与之不相交。`derived_from` 有环报「circular derivation」。

几个结果：规约忠实于 RFC 有两组独立支持（本项目的三种规范一致性检查；独立的 Lean 实现）；Pingora 的缺陷与修复只有 Cloudflare 一组；Node.js 2022-07 修复声明的反驳来自 Node.js 与 CVE 记录两个发布方，但 CVE 记录是否独立判断 EV 没有确认，登记表照此注明。

## 7. 生命周期与冲突（AR27–AR28）

**生命周期。** 状态为 `VALID`、`EXPIRED`、`SUPERSEDED`、`WITHDRAWN`、`UNKNOWN`。允许的转换：新记录可进入任何状态；UNKNOWN 可转为其余四种；VALID 可转为 EXPIRED、SUPERSEDED、WITHDRAWN；EXPIRED 可回到 VALID（重新核对后）或转为 SUPERSEDED、WITHDRAWN；SUPERSEDED 与 WITHDRAWN 是终态。每次转换记录日期与理由，当前状态必须是历史的终点；SUPERSEDED 必须指明取代它的记录。时效检查：引用内容的指纹变了而记录仍为 VALID 报错（需重新阅读后再 `pin`，或改为 EXPIRED / UNKNOWN）；机器证据（CI 作业、本地采集）的新鲜度由 AR-F02 的规则计算，不是 FRESH 却标 VALID 报错；`valid_until` 已过报错。

**冲突。** 同一主张同时有支持与反驳的证据（WITHDRAWN 以外，包括已取代的历史记录）时，必须有冲突记录列出全部这些证据，否则报错；冲突记录引用的证据不得删除。已解释的冲突写出解释当时的读法。该读法只是历史记录，不决定主张状态（AR-F05）：状态始终由当前有效的证据计算；读法与当前计算结果不一致时，校验器提示该解释需要复核。不自动用新证据覆盖旧结论：旧记录保留，只改变生命周期。

## 7a. AR-F05、AR-F06：审查后的修正

**AR-F05 冲突解释不覆盖证据生命周期。** 审查发现：已解释冲突的 `reading` 被直接当作主张状态，因此 `ARCL-F-BRIDGE` 唯一的机器证据过期或撤回后仍为 SUPPORTED；多条冲突时取登记顺序的第一条。现在状态只由当前有效证据计算，冲突记录只保存解释及解释当时的读法；读法与当前结果不一致时提示复核（警告，不是错误，因为主动降级是允许的研究行为）。回归测试：机器证据 EXPIRED、WITHDRAWN 时桥接主张不再被支持且提示复核；在冲突表首尾各加一条相反读法的冲突，状态不变；支持与反驳两侧都有效时为 CONTESTED，不论解释怎么写；未解决的冲突中一侧已被取代时，按剩下的有效证据计算。

**AR-F06 派生主张的组合规则。** 审查发现：派生主张取各前提状态在枚举中的最小下标，SUPPORTED 排在最前，等于取最强的前提。现在派生的前提都是必要的，组合按显式规则（`compose()`），不把状态当作线性顺序：

| 必要前提 | 派生结果 |
|---|---|
| 有一个 REFUTED | 推导路径不成立：本路径给出 UNSUPPORTED，并写明「主张本身没有被反驳」 |
| 有一个 CONTESTED 或 UNKNOWN | UNKNOWN，列出未解决的前提 |
| 有一个 UNSUPPORTED 或 SCOPE_LIMITED | UNSUPPORTED |
| 其余 | 等级取 SUPPORTED > SINGLE_SOURCE > NOT_INDEPENDENT 这条链上最弱的一个；条件为各前提的条件与本次派生条件之并；有条件时为 CONDITIONAL 并保留该等级 |

回归测试覆盖上表各行（含 CONDITIONAL 前提携带的条件与等级），以及两个端到端变异：给 `ARCL-NGX-C-REFINES-SPEC` 加一个 SINGLE_SOURCE 前提后为 CONDITIONAL（SINGLE_SOURCE）；加一个 REFUTED 前提后路径断开，而依赖它的系统层主张仍按自己的 EV 证据为 REFUTED。当前登记数据的 27 条状态没有因这两项修正而改变。

## 8. 与依赖图的连接（AR29）与对 AR-II 的更正

依赖图的证据节点与证据边现在只来自本登记表：每条证据成为 `E:AREV-…` 节点（CI 作业与本地采集沿用 `E:CI:<job>`、`E:AR-LOCAL`）；某个假设的主张上的 SUPPORTS / REFUTES / LIMITS_SCOPE 关系分别成为 `SUPPORTED_BY`、`CHALLENGED_BY`、`SCOPE_LIMITED_BY` 边，带主张编号与生命周期；语义层（`registry/graph/semantic.json`）不再接受证据节点与这三种边。假设节点仍为 ASSUMED，旁边显示其主张的计算状态。`ar-graph.py explain` 的第 6 问因此改为列出每条证据的关系、类型、生命周期、是否同一版本；只有当前有效的支持才算「有独立证据」，否则列入 UNKNOWN。

迁移中更正了 AR-II 的两处：

- `A:NGX-CALLEE-CONTRACTS`：AR-II 以 CI 作业为其 `SUPPORTED_BY` 证据（附注「不说明合同成立」）。CI 作业证明的是「在这些合同之下 C 程序满足规格」，对合同本身是 IRRELEVANT；该假设现在没有支持。
- `A:WRITER-CLASS`：AR-II 以「写出器模型在 `qw_ok` 内」为其证据。这是模型层的形式证明，支持的是新的模型层主张 `ARCL-WRITER-MODELS-IN-QW`；「真实写出器属于写出类」由它派生，条件是每个模型对应其真实写出器，状态 CONDITIONAL。

因此 AR-II 统计中「有独立证据的假设」由 8 变为 7（K3 现在有证据，但计算状态为 NOT_INDEPENDENT）。

## 9. 校验与负向测试（AR30）

`python3 scripts/ar-evidence.py check`（CI 的 `asset-registry` 作业与 `make check-ar`）核对第 3–8 节的全部规则，并确认第 10 节的生成表是最新的。`scripts/test_ar_evidence.py` 在临时副本中故意破坏登记数据，共 66 个用例，包括：未知类型、来源与解释；引用原文不存在；指纹缺失；VALID 记录的引用内容被改；公开案例支持形式化主张、形式证明支持系统主张、模型差异当作支持、系统主张没有部署证据；跨版本支持与反驳；关系与 EV 评价不符、引用评价另一主张的 EV 结果、主张状态推翻 EV；跨层派生没有条件、向下派生、派生条件不是假设、派生环；证据派生环；复现与原记录同源；材料不存在、CI 并不重跑；已取代的记录复活、取代没有后继、状态不是历史终点、转换没有理由、过时的机器证据仍为 VALID、有效期已过；冲突未登记、冲突证据被删除、已解释冲突没有读法（AR-F05、AR-F06 的用例见第 7a 节，合计 66 个）；假设没有主张；生成表被手改。性质用例检查：同一发布方的三份记录算一组；派生记录不增加来源组；共用人工解释、模型自生成、共享未证明前提的支持不计入；撤回的证据不计入；冲突保留历史；EXPIRED 记录的内容变化只是警告；没有 PROVED 状态；每条证据都回答八个问题；系统层主张都没有支持。

`scripts/test_ar_graph.py`（依赖图）相应改为：语义层中的证据节点与 `SUPPORTED_BY` 边被拒绝；登记表不可读时报错；新增的支持不改变 ASSUMED；关于其他版本的支持不被沿用；只剩已取代支持的假设列入 UNKNOWN。

## 10. 生成的表

<!-- BEGIN ar-evidence (scripts/ar-evidence.py write) -->

### 盘点（AR21）

| 证据集合 | 类别 | 条目 | 已登记或已关联 |
|---|---|---|---|
| EV 来源（sources.json） | 外部来源 | 29 | 12 |
| EV 事实（facts*.json） | 外部事实 | 64 | 5 |
| EV 主张（claims.json） | 主张 | 81 | 8 |
| EV 结果（results.json 各轮） | 评价 | 81 | 8 |
| 规范验证方法（validation/ 子目录） | 规范验证、实现对照 | 9 | 4 |
| nginx 单元差分测试（implementations/nginx/difftest/） | 实现对应 | 12 | 1 |
| 桥接前的模型差分（bridge-difftest） | 差分验证 | 1 | 1 |
| CI 作业记录（ci-runs.json） | 机器检查 | 5 | 4 |
| 本地机器证据（ar-local.json） | 机器检查 | 1 | 1 |

- 未登记的规范验证方法：fields, nginx-grpc, nginx-h2h3, node, xcheck
- 未登记的nginx 单元差分测试：ngx_http_alloc_large_header_buffer-proof, ngx_http_parse_chunked-proof, ngx_http_parse_header_line-proof-1.31.9, ngx_http_parse_status_line-proof-1.31.10, ngx_http_process_connection-proof, ngx_http_process_request_header-proof, ngx_http_process_request_headers-proof, ngx_http_process_request_line-proof, ngx_http_process_unique_header_line-proof, ngx_http_read_request_header-proof, ngx_http_request_body_chunked_filter-proof
- 未登记的CI 作业记录：156504324477

### 主张（状态由 ar-evidence.py 计算）

| 主张 | 层 | 对应假设 | EV 主张 | 状态 | 支持 / 反驳 / 限定范围 / 未知 / 无关 | 独立来源组 | 被排除的支持 |
|---|---|---|---|---|---|---|---|
| ARCL-F-NGX-VST | FORMAL | — | — | SUPPORTED | 4 / 0 / 0 / 0 / 0 | 1 | AREV-CI-156577137887（SUPERSEDED）; AREV-CI-156531833059（SUPERSEDED）; AREV-CI-156393054984（SUPERSEDED） |
| ARCL-F-BRIDGE | FORMAL | — | — | SUPPORTED | 1 / 1 / 0 / 0 / 0 | 1 | — |
| ARCL-F-ONE-TERM | FORMAL | — | CLM-47 | REFUTED | 0 / 2 / 0 / 0 / 0 | 0 | — |
| ARCL-RFC-FIDELITY | MODEL | A:RFC-FIDELITY | — | SUPPORTED | 6 / 0 / 0 / 0 / 0 | 2 | AREV-VAL-GARDEN（SHARED_INTERPRETATION）; AREV-VAL-WITNESS-RECHECK（SELF_GENERATED） |
| ARCL-K3-IS-SMUGGLING | MODEL | A:K3-IS-SMUGGLING | — | NOT_INDEPENDENT | 2 / 0 / 0 / 0 / 0 | 0 | AREV-SD-CODING（SHARED_INTERPRETATION）; AREV-EV-RES-01（SHARED_INTERPRETATION） |
| ARCL-CATEGORY-REDUCTION | MODEL | A:CATEGORY-REDUCTION | — | NOT_INDEPENDENT | 1 / 0 / 0 / 0 / 0 | 0 | AREV-SD-CODING（SHARED_INTERPRETATION） |
| ARCL-WRITER-MODELS-IN-QW | MODEL | — | — | SUPPORTED | 1 / 0 / 0 / 0 / 0 | 1 | — |
| ARCL-PG-CASE-IS-HIDDEN | MODEL | — | CLM-01 | NOT_INDEPENDENT | 1 / 0 / 0 / 0 / 0 | 0 | AREV-EV-RES-01（SHARED_INTERPRETATION） |
| ARCL-PG-MODEL-COVERS-CVE | MODEL | — | CLM-04 | SCOPE_LIMITED | 0 / 0 / 1 / 0 / 0 | 0 | — |
| ARCL-O9 | IMPLEMENTATION | A:O9 | — | SCOPE_LIMITED | 0 / 0 / 1 / 0 / 0 | 0 | — |
| ARCL-EXTRACTION-TCB | IMPLEMENTATION | A:EXTRACTION-TCB | — | UNSUPPORTED | 0 / 0 / 0 / 0 / 0 | 0 | — |
| ARCL-OBSERVATION-SOURCE | IMPLEMENTATION | A:OBSERVATION-SOURCE | — | UNSUPPORTED | 0 / 0 / 0 / 0 / 0 | 0 | — |
| ARCL-WRITER-CLASS | IMPLEMENTATION | A:WRITER-CLASS | — | CONDITIONAL（SUPPORTED） | 0 / 0 / 0 / 0 / 1 | 0 | — |
| ARCL-AP-WRITER-CLASS | IMPLEMENTATION | A:AP-WRITER-CLASS | — | SINGLE_SOURCE | 1 / 0 / 0 / 0 / 0 | 1 | — |
| ARCL-PINGORA-SCOPE | IMPLEMENTATION | A:PINGORA-SCOPE | — | SINGLE_SOURCE | 1 / 0 / 2 / 0 / 0 | 1 | — |
| ARCL-NGX-CALLEE-CONTRACTS | IMPLEMENTATION | A:NGX-CALLEE-CONTRACTS | — | UNSUPPORTED | 0 / 0 / 0 / 0 / 3 | 0 | — |
| ARCL-NGX-SHIM-LAYOUT | IMPLEMENTATION | A:NGX-SHIM-LAYOUT | — | UNSUPPORTED | 0 / 0 / 0 / 0 / 0 | 0 | — |
| ARCL-COMPCERT-ABI | IMPLEMENTATION | A:COMPCERT-ABI | — | UNSUPPORTED | 0 / 0 / 0 / 0 / 0 | 0 | — |
| ARCL-NGX-SOURCE-VERSION | IMPLEMENTATION | A:NGX-SOURCE-VERSION | — | SINGLE_SOURCE | 2 / 0 / 0 / 0 / 0 | 1 | — |
| ARCL-NGX-BRIDGE-SHARED-SOURCE | IMPLEMENTATION | A:NGX-BRIDGE-SHARED-SOURCE | — | SINGLE_SOURCE | 1 / 0 / 1 / 0 / 1 | 1 | — |
| ARCL-NGX-C-REFINES-SPEC | IMPLEMENTATION | — | — | CONDITIONAL（SUPPORTED） | 0 / 0 / 0 / 0 / 0 | 0 | — |
| ARCL-PG-FLAW | IMPLEMENTATION | — | — | SINGLE_SOURCE | 2 / 0 / 0 / 0 / 0 | 1 | — |
| ARCL-PG-FIX | IMPLEMENTATION | — | CLM-06 | SINGLE_SOURCE | 3 / 0 / 0 / 1 / 0 | 1 | — |
| ARCL-PG-FIX-CACHE | IMPLEMENTATION | — | CLM-28 | UNKNOWN | 0 / 0 / 0 / 2 / 0 | 0 | — |
| ARCL-NODE-FIX-2022-07 | IMPLEMENTATION | — | CLM-12 | REFUTED | 1 / 3 / 0 / 0 / 0 | 0 | AREV-NODE-2022-07（SUPERSEDED） |
| ARCL-SYS-NGINX-COMPOSED | SYSTEM | — | CLM-58 | REFUTED | 0 / 1 / 0 / 0 / 0 | 0 | — |
| ARCL-SYS-DEPLOYMENT-INCREMENT | SYSTEM | — | CLM-59 | REFUTED | 0 / 1 / 0 / 0 / 0 | 0 | — |

### 证据

| 证据 | 类型 | 来源 | 派生自 | 生命周期 | 可复现性 | 指纹 |
|---|---|---|---|---|---|---|
| AREV-VAL-ABNF | SPEC_CONFORMANCE | ORIG-FVHTTP | — | VALID | REPRODUCIBLE | 一致 |
| AREV-VAL-RFC-EXAMPLES | SPEC_CONFORMANCE | ORIG-FVHTTP | — | VALID | REPRODUCIBLE | 一致 |
| AREV-VAL-GENERATED | SPEC_CONFORMANCE | ORIG-FVHTTP | — | VALID | REPRODUCIBLE | 一致 |
| AREV-VAL-LEAN | INDEPENDENT_REPLICATION | ORIG-PROVEN-COMMONS | — | VALID | ARCHIVED | 一致 |
| AREV-VAL-GARDEN | IMPLEMENTATION_OBSERVATION | ORIG-HTTP-GARDEN | — | VALID | ARCHIVED | 一致 |
| AREV-VAL-WITNESS-RECHECK | MODEL_COMPUTATION | ORIG-FVHTTP | — | VALID | REPRODUCIBLE_LOCALLY | 一致 |
| AREV-SD-CODING | EXPERT_JUDGEMENT | ORIG-FVHTTP | — | VALID | ARCHIVED | 一致 |
| AREV-AP-SOURCE-READING | SOURCE_INSPECTION | ORIG-FVHTTP | — | VALID | NOT_REPRODUCIBLE | 一致 |
| AREV-WRITER-PROOFS | FORMAL_PROOF | ORIG-FVHTTP | — | VALID | REPRODUCIBLE | 一致 |
| AREV-PG-CF-ADVISORY | PUBLISHED_CASE | ORIG-CLOUDFLARE | — | VALID | ARCHIVED | 一致 |
| AREV-PG-CVE-2025-4366 | PUBLISHED_CASE | ORIG-CLOUDFLARE | — | VALID | ARCHIVED | 一致 |
| AREV-PG-FDA3317 | SOURCE_INSPECTION | ORIG-CLOUDFLARE | — | VALID | ARCHIVED | 一致 |
| AREV-PG-MODEL-SCOPE | SOURCE_INSPECTION | ORIG-FVHTTP | — | VALID | ARCHIVED | 一致 |
| AREV-EV-RES-01 | EXPERT_JUDGEMENT | ORIG-FVHTTP | AREV-PG-CF-ADVISORY, AREV-PG-CVE-2025-4366 | VALID | ARCHIVED | 一致 |
| AREV-EV-RES-04 | EXPERT_JUDGEMENT | ORIG-FVHTTP | AREV-PG-MODEL-SCOPE, AREV-PG-CF-ADVISORY | VALID | ARCHIVED | 一致 |
| AREV-EV-RES-06 | EXPERT_JUDGEMENT | ORIG-FVHTTP | AREV-PG-CF-ADVISORY, AREV-PG-CVE-2025-4366 | VALID | ARCHIVED | 一致 |
| AREV-EV-RES-31 | EXPERT_JUDGEMENT | ORIG-FVHTTP | AREV-PG-FDA3317 | VALID | ARCHIVED | 一致 |
| AREV-NODE-2022-07 | PUBLISHED_CASE | ORIG-NODEJS | — | SUPERSEDED | ARCHIVED | 一致 |
| AREV-NODE-2022-09 | PUBLISHED_CASE | ORIG-NODEJS | — | VALID | ARCHIVED | 一致 |
| AREV-CVE-2022-32213 | PUBLISHED_CASE | ORIG-CVE-HACKERONE | — | VALID | ARCHIVED | 一致 |
| AREV-EV-RES-12 | EXPERT_JUDGEMENT | ORIG-FVHTTP | AREV-NODE-2022-09, AREV-CVE-2022-32213 | VALID | ARCHIVED | 一致 |
| AREV-NGX-SRC-HASH | VERSION_RECORD | ORIG-FVHTTP | — | VALID | REPRODUCIBLE | 一致 |
| AREV-NGX-REQLINE-DIFFTEST | DIFFERENTIAL_TEST | ORIG-FVHTTP | — | VALID | REPRODUCIBLE_LOCALLY | 一致 |
| AREV-NGX-BRIDGE-DIFFTEST | MODEL_DISCREPANCY | ORIG-FVHTTP | — | SUPERSEDED | REPRODUCIBLE_LOCALLY | 一致 |
| AREV-AR-LOCAL | MACHINE_CHECK | ORIG-FVHTTP | — | VALID | REPRODUCIBLE | 一致 |
| AREV-CI-156577137887 | MACHINE_CHECK | ORIG-FVHTTP | — | SUPERSEDED | REPRODUCIBLE | 一致 |
| AREV-CI-156584611213 | MACHINE_CHECK | ORIG-FVHTTP | — | VALID | REPRODUCIBLE | 一致 |
| AREV-CI-156531833059 | MACHINE_CHECK | ORIG-FVHTTP | — | SUPERSEDED | REPRODUCIBLE | 一致 |
| AREV-CI-156393054984 | MACHINE_CHECK | ORIG-FVHTTP | — | SUPERSEDED | REPRODUCIBLE | 一致 |
| AREV-EV-TERM-DEPS | MACHINE_CHECK | ORIG-FVHTTP | — | VALID | REPRODUCIBLE | 一致 |
| AREV-EV-RES-49 | EXPERT_JUDGEMENT | ORIG-FVHTTP | AREV-EV-TERM-DEPS | VALID | ARCHIVED | 一致 |
| AREV-EV-IA-E05 | SOURCE_INSPECTION | ORIG-FVHTTP | — | VALID | ARCHIVED | 一致 |
| AREV-EV-RES-60 | EXPERT_JUDGEMENT | ORIG-FVHTTP | AREV-EV-TERM-DEPS | VALID | ARCHIVED | 一致 |
| AREV-EV-RES-61 | EXPERT_JUDGEMENT | ORIG-FVHTTP | — | VALID | ARCHIVED | 一致 |

### 冲突（解释是历史记录，不决定当前状态）

| 冲突 | 主张 | 证据 | 处理 | 解释时的读法 | 当前计算状态 |
|---|---|---|---|---|---|
| CONF-01 | ARCL-NODE-FIX-2022-07 | AREV-NODE-2022-07, AREV-NODE-2022-09, AREV-CVE-2022-32213, AREV-EV-RES-12 | EXPLAINED | REFUTED | REFUTED |
| CONF-02 | ARCL-F-BRIDGE | AREV-NGX-BRIDGE-DIFFTEST, AREV-AR-LOCAL | EXPLAINED | SUPPORTED | SUPPORTED |

状态合计：SUPPORTED 4，SINGLE_SOURCE 6，NOT_INDEPENDENT 3，CONDITIONAL 2，REFUTED 4，SCOPE_LIMITED 2，UNKNOWN 1，UNSUPPORTED 5。

以上由 `python3 scripts/ar-evidence.py write` 生成，`check` 核对；不要手改。

<!-- END ar-evidence -->

## 11. 职责边界

- 本登记表只登记各研究线已经写下的证据与判断，引用其原文并以指纹核对；它不重新评价 EV 的结论，与 EV 不一致只能以冲突记录表达。
- 证据的类型与关系是登记时的人工判断；校验器检查它们彼此一致、与 EV 一致、与版本和层级一致，不检查判断本身是否正确。
- 没有新增或改动任何 Rocq 源文件与冻结定义。

## 12. 局限

- 只登记与 31 条试点资产有关的证据：EV 的 64 条事实中引用 5 条、81 条评价中引用 8 条；规范验证 9 个方法目录中登记 4 个；nginx 差分测试 12 个单元中登记 1 个（第 10 节列出未登记项）。
- 来源的独立性按发布方判断；同一发布方内部是否有独立复核、不同发布方是否引用了同一原始材料（例如 CVE 记录与厂商公告），只在 EV 已有结论时才写入 `derived_from`，其余写在备注中。
- 版本按字符串比对，不解析版本范围（「< 0.5.0」与「0.4.2」不会被识别为相交）。
- 日期粒度不一：部分历史转换只知道年份。
- `IRRELEVANT` 与 `LIMITS_SCOPE` 的区分是人工判断。
- 没有部署环境的证据，所有系统层主张都不被支持；这是项目范围的结果（不在真实环境复现），不是登记遗漏。

## 13. 交给下一阶段

1. 在 nginx 单元的 CI 作业中运行 `Print Assumptions` 与依赖采集，消除 `AR-IMPL-0004` 与 C 段精化的 UNKNOWN（同 AR-II 第 10 节）。
2. 为 SINGLE_SOURCE 与 NOT_INDEPENDENT 的主张标明缺少的是哪一类独立来源，供安全专家决定是否值得寻找。
3. 4 条 UNRESOLVED 的信任项（HostCfg 与 T10、中继与来源记录）需要研究线给出假设节点或确认它们是范围说明。
4. 决定是否扩大登记规模；扩大前先定登记表与语义层的维护分工。
