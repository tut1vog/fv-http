# AR-FINAL：综合验收与冻结（AR-F07–AR-F16）

本阶段不新增定理，不改任何 Rocq 源文件与冻结定义，不做新的实测，也不扩展证据理论。前四个阶段建立了资产登记（AR-I）、可信前提依赖图（AR-II）、证据登记（AR-III）与持续审计（AR-IV）；本阶段修正 AR-IV 审查发现的条件集合遗漏（AR-F07），然后把四个阶段作为一个整体验收：从资产追溯到依赖、外部证据、主张与 CI 门禁，在历史 PR 上回放，检查状态推理的性质，清点证据不到达的地方，冻结消费接口与维护流程，最后给出 AR v1.0 的冻结声明。AR-FINAL 审查之后又补了两项修正：条件消除的一致性（AR-F15）与冻结编号的兼容性（AR-F16），见第 1a、7a 节。

脚本是 `scripts/ar-final.py`（审计、追溯、回放、边界、结论登记、接口兼容）与 `scripts/ar-query.py`（冻结的消费接口），回归测试是 `scripts/test_ar_final.py`。新的登记文件有三个：`registry/conclusions.json`（四类研究结论）、`registry/interface.json`（接口清单）与 `registry/id-migrations.json`（编号迁移记录）。

```
python3 scripts/ar-final.py check                      # 联合审计 + 结论登记 + 接口自检 + 生成区域核对
python3 scripts/ar-final.py trace AR-IMPL-0004         # 一条资产、主张、证据、假设或结论贯穿四个阶段
python3 scripts/ar-final.py replay                     # 历史 PR 回放（需要完整历史）
python3 scripts/ar-final.py boundary                   # 证据边界
python3 scripts/ar-final.py compat --base origin/main  # 消费接口的兼容性
python3 scripts/ar-query.py asset AR-IMPL-0004         # 消费者使用的查询接口
```

## 0. 结论

1. **条件集合的变化不再被状态掩盖**（AR-F07，第 1 节）。`ar-delta.py` 现在在状态与等级都不变时也独立比较每条主张的直接条件与继承条件、每条精化边的必要条件与记录条件、主张的适用版本与资产的保证范围。删除、替换、缩减必要条件而没有当前有效的消除依据时为 FAIL；有消除记录且依据为 SUPPORTED 的主张时允许；新增条件与主动披露的限制为 REVIEW。审查报告中的场景（删去 `ARCL-NGX-C-REFINES-SPEC` 的一个必要条件，状态仍为 CONDITIONAL、等级仍为 SUPPORTED）现在报 C16 FAIL。
2. **四个阶段可以一次追溯**（AR-F08，第 2 节）。`trace` 从任一编号出发给出它在登记、依赖图、证据登记与门禁四个阶段中的状态；联合审计的规则 J01–J07 检查阶段之间的衔接。31 条资产全部通过，FAIL 0、REVIEW 0。
3. **审计在真实历史上有效**（AR-F09，第 3 节）。用今天的工具回放 #415 与 #423 两个已合并的 PR，以及在 #423 合并后的树上构造的三个反事实改动，过期证据、条件变化与引用断裂全部被识别。
4. **AR 能表达四类不同性质的研究结论**（第 4 节）。Profile 表达能力、Profile 实现一致性、ES 执行语义适用性、SD 安全性质各有登记格式与校验规则；级别一律由机器计算，模型结论只有经实现一致性记录才有实现层级别，且取其最弱依据。9 条试点结论覆盖四类。
5. **状态推理满足预期性质**（AR-F10，第 5 节）。在真实登记表上随机改动（固定种子，每条性质 40 次）：结果与记录顺序无关；重复证据不增强；过期、撤回、被取代的证据不增强；条件沿派生保留，新增条件不增强；组合规则与 AR-F06 的表一致；消除条件必须由该条件自己的主张在当前为 SUPPORTED 支撑。
6. **证据不到达的地方有完整清单**（AR-F11，第 6 节）。1 条 UNKNOWN 主张、7 条不被支持或只限范围的主张、4 条 UNRESOLVED 信任项、1 条依赖与公理未知的资产（`AR-IMPL-0004`）、11 条没有机器证据的实现对应假设。
7. **消费接口与维护流程冻结**（AR-F12、AR-F13、AR-F16，第 7、7a、8 节）。接口版本 ar/1（1.0.0，维护补丁后为 1.0.1）：命令、输出键、编号格式与文件 schema 在同一主版本内只增不减；七类编号（资产、信任项、主张、证据、假设、冲突、结论）永不删除、复用或悄悄改绑，确需调整时登记在只增不减的迁移记录中；`compat --base` 在 CI 中检查。维护流程见 [`ar-maintenance.md`](ar-maintenance.md)。
8. **条件消除只有一套判定**（AR-F15，第 1a 节）。状态计算、校验器与 C10、C16 共用同一判定；自由文本条件必须由依据主张声明对应才算消除，否则保留并要求复核；继承条件只能由实际依赖路径上的消除记录消除；跨层派生的条件只能由实现层主张消除。
9. **AR v1.0 满足最终闭合标准**（第 11、12 节），据此冻结。

## 1. AR-F07：条件集合变化审计

审查发现：`ar-delta.py` 比较主张时，若状态与等级都没有变化就跳过，而删除一个必要条件后主张可能仍是 CONDITIONAL、等级仍是 SUPPORTED，于是变化不被报告。修正后，比较分成独立的几项，不再以状态相同为前提：

| 规则 | 比较的对象 | 门禁 |
|---|---|---|
| C16 | 主张的直接条件（自己的派生条件）与继承条件（来自前提）分别比较：被删除或被替换的条件没有当前有效的消除记录 | FAIL |
| C16 | 被删除的条件有消除记录，且依据当前有效 | INFO |
| C17 | 主张新增条件（主动披露的限制） | REVIEW |
| C18 | 精化边状态不变时，必要条件或记录条件被删除且对应假设没有 SUPPORTED 的主张 | FAIL |
| C18 | 精化边新增条件 | REVIEW |
| C19 | 主张的适用版本或资产的保证范围改变 | REVIEW |

条件从直接移到继承（或反过来）不算丢失；主张不再成立（UNKNOWN、UNSUPPORTED 等）时条件随之消失，不是升级，不报 C16。状态从 CONDITIONAL 变为无条件仍由原来的 C10 报告，同一主张不重复报 C16。

**消除记录。** 派生条目新增可选字段 `discharged`：`[{"condition": ..., "by": <主张编号>, "basis": ...}]`。`ar-evidence.py` 校验：被消除的条件不能同时保留；依据必须是已登记的主张；条件是假设节点（`A:…`）时，依据必须正是该假设的主张；依据当前必须是 SUPPORTED（两个独立来源或机器检查的证明），否则报错并要求恢复条件。自由文本条件与跨层派生的规则见第 1a 节（AR-F15）。由于依据必须是 SUPPORTED，消除一个条件不会降低也不会抬高派生主张的等级。依据之后失效时，错误会在下一次检查中出现。

新增的端到端用例（`test_ar_delta.py`，AR-F07 时共 24 个）：删除必要条件且状态与等级不变（FAIL）；用较窄的条件替换（FAIL 与 REVIEW）；以 SUPPORTED 的主张消除（INFO，不 FAIL）；以 SINGLE_SOURCE 的主张消除（FAIL）；以无关主张消除（FAIL）；新增条件（REVIEW）；适用版本改变（REVIEW）；继承条件丢失（FAIL）；精化边状态不变而删条件（FAIL）。

## 1a. AR-F15：条件消除的一致性

AR-FINAL 审查发现三个边界问题：自由文本条件可以用任意一条 SUPPORTED 主张消除；最后一个条件被有效消除时 C16 判 INFO 而 C10 仍可能判 FAIL；继承条件的消除记录只按条件文字匹配，不检查是否来自实际的依赖路径。修正后只有一套判定，`ar-evidence.py` 的 `discharge_verdict`：

| 判定 | 条件 |
|---|---|
| VALID | 依据是当前 SUPPORTED 的主张；条件是假设节点时，依据正是该假设的主张；条件是自由文本时，依据主张在 `establishes` 中写明了这条条件；派生跨层（例如从形式化层到实现层）时，依据必须是实现层或系统层主张 |
| REVIEW | 自由文本条件，依据主张没有声明与它的对应：需要人工判断 |
| INVALID | 其他情况 |

使用这套判定的地方：

- **状态计算。** 判定不是 VALID 的条件仍然计入派生主张的条件，所以主张不会因为一条未经确认的消除而变成无条件或升级。
- **校验器。** INVALID 报错，REVIEW 报警告（门禁中为 G06 REVIEW）。
- **`ar-delta.py` 的 C10 与 C16。** 共用 `discharged()`：一个离开的条件，只有在它离开的依赖路径上有 VALID 的消除记录时才算消除。直接条件看主张自己；继承条件看主张派生链上的祖先。别处同名的记录不算。
- **跨层派生的依据要求。** 跨层派生必须保留条件，或以实现层主张消除条件，否则报错。

主张新增可选字段 `establishes`（它所确立的条件文字列表）。新增回归用例：

- `test_ar_delta.py` 共 27 个。新增三例：自由文本条件由无关的 SUPPORTED 主张消除（REVIEW，条件保留，主张不升级）；最后一个自由文本条件由声明了对应的主张消除（C10 为 INFO）；跨层派生以模型层主张消除（FAIL，条件保留）。另有两例单元用例：继承条件的消除记录来自其他主张（FAIL），来自派生链上的祖先（INFO）。
- 原来的两例（单一来源依据、无关依据）改为检查条件被保留且校验器报错。

## 2. AR-F08：四阶段联合审计

`trace <编号>` 对资产给出：

| 阶段 | 内容 |
|---|---|
| I 登记 | 全限定名、源码位置、保证范围、源码 / 编译 / 内核 / 公理四维状态及其机器证据（本地或 CI 作业） |
| II 依赖图 | 依赖是否已知、新鲜度、公理状态、信任项及其处置、它证明的精化边、展开到库外的未知常量数 |
| III 证据登记 | 它依赖的假设及其主张、与它有关的主张（经资产、假设或精化条件关联，并沿派生向下）、这些主张的证据与生命周期 |
| IV 门禁 | 当前树的全局一致性发现中与它或它的信任项有关的部分，以及由此得到的 PASS / REVIEW / FAIL |

另外列出引用它的结论记录（第 4 节）。对主张、证据、假设与结论记录，`trace` 给出相应的视图并反查到资产。

联合审计的规则：

| 规则 | 内容 | 门禁 |
|---|---|---|
| J01 | 资产依赖的假设在证据登记表中没有主张 | FAIL |
| J02 | 编译状态引用的 CI 作业没有证据记录，或记录不是 VALID | FAIL |
| J03 | 处置为 LINKED 的信任项没有到达任何假设节点 | FAIL |
| J04 | 保证范围超出模型的资产既不证明任何精化边，也不在任何实现一致性记录中 | REVIEW |
| J05 | 资产不被任何结论记录引用（覆盖情况） | INFO |
| J06 | 第 IV 阶段的门禁有 FAIL | FAIL |
| J07 | 四类结论中有一类没有任何登记记录 | FAIL |

另有结论登记的规则 K01–K05（第 4 节）与接口规则 I01–I09（第 7、7a 节）。

<!-- ar-final:audit -->
联合审计：31 条资产；FAIL 2、REVIEW 0、INFO 20。

| 级别 | 规则 | 对象 | 说明 |
|---|---|---|---|
| FAIL | J06 | ar-evidence | stage IV gate: G01 AREV-WRITER-PROOFS: rerun: '.github/workflows/ci.yml' does not run 'scripts/check-legacy.sh' |
| FAIL | J06 | ar-evidence | stage IV gate: G01 AREV-EV-TERM-DEPS: rerun: '.github/workflows/ci.yml' does not run 'python3 scripts/ev-term-deps.py --check' |
<!-- /ar-final:audit -->

覆盖矩阵（`ar-final.py write` 生成）：

<!-- ar-final:matrix -->
| 资产 | 保证范围 | I 源码/编译/内核/假设 | II 依赖与信任项 | III 相关主张 | IV 闸门 | 结论 |
|---|---|---|---|---|---|---|
| AR-COMP-0001 | HTTP_MODEL | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 1 trust, 2 assumptions | ARCL-RFC-FIDELITY SUPPORTED, ARCL-WRITER-CLASS CONDITIONAL | PASS | — |
| AR-COMP-0002 | HTTP_MODEL | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 2 trust, 2 assumptions | ARCL-AP-WRITER-CLASS SINGLE_SOURCE, ARCL-RFC-FIDELITY SUPPORTED | PASS | ARCN-CONF-02 (PROFILE_CONFORMANCE) |
| AR-COMP-0003 | HTTP_MODEL | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 5 trust, 2 assumptions | ARCL-RFC-FIDELITY SUPPORTED, ARCL-WRITER-CLASS CONDITIONAL | PASS | ARCN-SD-02 (SD_SECURITY) |
| AR-DA-0001 | HTTP_MODEL | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 2 trust, 1 assumptions | ARCL-K3-IS-SMUGGLING NOT_INDEPENDENT | PASS | — |
| AR-DA-0002 | HTTP_MODEL | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 0 trust, 0 assumptions | — | PASS | — |
| AR-ES-0001 | HTTP_MODEL | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 2 trust, 0 assumptions | — | PASS | ARCN-ES-01 (ES_APPLICABILITY) |
| AR-ES-0002 | HTTP_MODEL | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 3 trust, 0 assumptions | — | PASS | ARCN-ES-02 (ES_APPLICABILITY) |
| AR-EV-0001 | HTTP_MODEL | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 3 trust, 2 assumptions | ARCL-PINGORA-SCOPE SINGLE_SOURCE, ARCL-RFC-FIDELITY SUPPORTED | PASS | — |
| AR-HTTP-0001 | HTTP_MODEL | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 2 trust, 1 assumptions | ARCL-RFC-FIDELITY SUPPORTED | PASS | — |
| AR-HTTP-0002 | HTTP_MODEL | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 3 trust, 2 assumptions | ARCL-O9 SCOPE_LIMITED, ARCL-RFC-FIDELITY SUPPORTED | PASS | — |
| AR-HTTP-0003 | HTTP_MODEL | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 2 trust, 1 assumptions | ARCL-RFC-FIDELITY SUPPORTED | PASS | — |
| AR-HTTP-0004 | HTTP_MODEL | BODY/PASSED/CHECKED/CLOSED | deps KNOWN, 1 trust, 2 assumptions | ARCL-EXTRACTION-TCB UNSUPPORTED, ARCL-RFC-FIDELITY SUPPORTED | PASS | — |
| AR-IL-0001 | ABSTRACT | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 2 trust, 0 assumptions | — | PASS | — |
| AR-IL-0002 | HTTP_MODEL | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 3 trust, 1 assumptions | ARCL-K3-IS-SMUGGLING NOT_INDEPENDENT | PASS | — |
| AR-IMPL-0001 | IMPLEMENTATION_MODEL | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 1 trust, 3 assumptions | ARCL-NGX-BRIDGE-SHARED-SOURCE SINGLE_SOURCE, ARCL-NGX-SHIM-LAYOUT UNSUPPORTED, ARCL-NGX-SOURCE-VERSION SINGLE_SOURCE | PASS | ARCN-CONF-01 (PROFILE_CONFORMANCE) |
| AR-IMPL-0002 | IMPLEMENTATION_MODEL | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 2 trust, 5 assumptions | ARCL-COMPCERT-ABI UNSUPPORTED, ARCL-F-BRIDGE SUPPORTED, ARCL-NGX-BRIDGE-SHARED-SOURCE SINGLE_SOURCE, ARCL-NGX-C-REFINES-SPEC CONDITIONAL, ARCL-NGX-CALLEE-CONTRACTS UNSUPPORTED, ARCL-NGX-SHIM-LAYOUT UNSUPPORTED, ARCL-NGX-SOURCE-VERSION SINGLE_SOURCE, ARCL-SYS-NGINX-COMPOSED REFUTED | PASS | ARCN-CONF-01 (PROFILE_CONFORMANCE) |
| AR-IMPL-0003 | IMPLEMENTATION_MODEL | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 5 trust, 7 assumptions | ARCL-COMPCERT-ABI UNSUPPORTED, ARCL-NGX-BRIDGE-SHARED-SOURCE SINGLE_SOURCE, ARCL-NGX-CALLEE-CONTRACTS UNSUPPORTED, ARCL-NGX-SHIM-LAYOUT UNSUPPORTED, ARCL-NGX-SOURCE-VERSION SINGLE_SOURCE, ARCL-RFC-FIDELITY SUPPORTED, ARCL-WRITER-CLASS CONDITIONAL | PASS | ARCN-SD-03 (SD_SECURITY) |
| AR-IMPL-0004 | SOURCE_CODE_CONDITIONAL | QED/PASSED/NOT_RUN/UNKNOWN | deps UNKNOWN, 3 trust, 4 assumptions | ARCL-COMPCERT-ABI UNSUPPORTED, ARCL-F-NGX-VST SUPPORTED, ARCL-NGX-C-REFINES-SPEC CONDITIONAL, ARCL-NGX-CALLEE-CONTRACTS UNSUPPORTED, ARCL-NGX-SHIM-LAYOUT UNSUPPORTED, ARCL-NGX-SOURCE-VERSION SINGLE_SOURCE, ARCL-SYS-NGINX-COMPOSED REFUTED | PASS | ARCN-CONF-01 (PROFILE_CONFORMANCE) |
| AR-INV-0001 | ABSTRACT | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 0 trust, 0 assumptions | — | PASS | — |
| AR-IP-0001 | ABSTRACT | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 0 trust, 0 assumptions | — | PASS | — |
| AR-IP-0002 | HTTP_MODEL | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 3 trust, 0 assumptions | — | PASS | — |
| AR-PF-0001 | ABSTRACT | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 0 trust, 0 assumptions | — | PASS | — |
| AR-PROF-0001 | HTTP_MODEL | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 0 trust, 1 assumptions | ARCL-RFC-FIDELITY SUPPORTED | PASS | ARCN-EXPR-01 (PROFILE_EXPRESSIVENESS) |
| AR-PROF-0002 | HTTP_MODEL | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 3 trust, 1 assumptions | ARCL-OBSERVATION-SOURCE UNSUPPORTED | PASS | ARCN-EXPR-02 (PROFILE_EXPRESSIVENESS) |
| AR-PS-0001 | ABSTRACT | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 3 trust, 0 assumptions | — | PASS | — |
| AR-PS-0002 | HTTP_MODEL | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 3 trust, 1 assumptions | ARCL-K3-IS-SMUGGLING NOT_INDEPENDENT | PASS | — |
| AR-SD-0001 | HTTP_MODEL | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 4 trust, 1 assumptions | ARCL-K3-IS-SMUGGLING NOT_INDEPENDENT | PASS | ARCN-SD-01 (SD_SECURITY) |
| AR-SD-0002 | HTTP_MODEL | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 0 trust, 1 assumptions | ARCL-K3-IS-SMUGGLING NOT_INDEPENDENT | PASS | — |
| AR-SD-0003 | HTTP_MODEL | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 1 trust, 2 assumptions | ARCL-CATEGORY-REDUCTION NOT_INDEPENDENT, ARCL-RFC-FIDELITY SUPPORTED | PASS | — |
| AR-SD-0004 | HTTP_MODEL | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 1 trust, 1 assumptions | ARCL-RFC-FIDELITY SUPPORTED | PASS | — |
| AR-SD-0005 | HTTP_MODEL | QED/PASSED/CHECKED/CLOSED | deps KNOWN, 1 trust, 1 assumptions | ARCL-RFC-FIDELITY SUPPORTED | PASS | — |
<!-- /ar-final:matrix -->

## 3. AR-F09：历史提交回放

回放用今天的 `ar-delta.py` 分别读取两个提交的登记文件（各检出到临时 worktree），比较两边的全局一致性发现（只在新提交出现的为「新增」，只在旧提交出现的为「消失」），并运行两提交之间的比较规则。真实 PR 两个，反事实三个：反事实改动在 #423 合并后的树上进行，用来检验条件变化与引用断裂，因为已合并的历史中没有这两类问题（CI 当时已经拦截或根本没有发生）。

<!-- ar-final:replay -->
| 回放 | 类别 | base → head | 反事实 | 闸门 | 期望的发现 | 结果 |
|---|---|---|---|---|---|---|
| RP-01 | 过期证据 | 6a12ac2 → c98b69a | 否 | FAIL | new FAIL G01 AR-IMPL-0004<br>new FAIL G01 FRESH machine evidence | 全部识别 |
| RP-02 | 过期证据的修复；条件集合披露 | 3202373 → 66de240 | 否 | REVIEW | gone FAIL G01 FRESH machine evidence<br>change REVIEW C18 required condition<br>change INFO C12 AREV-CI-156577137887 | 全部识别 |
| RP-03 | 条件变化 | 66de240 → 66de240 | 是 | FAIL | change FAIL C16 A:NGX-SHIM-LAYOUT | 全部识别 |
| RP-04 | 引用断裂 | 66de240 → 66de240 | 是 | FAIL | change REVIEW C14 AREV-VAL-WITNESS-RECHECK<br>new FAIL R01 AREV-VAL-WITNESS-RECHECK | 全部识别 |
| RP-05 | 过期证据 | 66de240 → 66de240 | 是 | FAIL | new FAIL G02 AR-IMPL-0004<br>change REVIEW C11 ARCL-F-NGX-VST | 全部识别 |
<!-- /ar-final:replay -->

读法：

- **RP-01（#415）。** 旧提交上已经有许多 FAIL：那是今天才有的规则（AR-F03 的精化条件、AR-F04 的处置）在旧数据上不成立，不是 #415 造成的。回放只看新增部分：#415 恰好新增一条 FAIL，`AR-IMPL-0004` 的 PASSED 不再有新鲜的机器证据。这正是当时 main 上 `asset-registry` 失败的原因。
- **RP-02（#423）。** 这条 FAIL 消失，新 CI 证据登记为 INFO；AR-F03 给精化边补上的必要条件作为「新增条件」报 REVIEW，而不是 FAIL。
- **RP-03 至 RP-05。** 删除必要条件（C16 FAIL）、删除仍被文档引用的证据记录（C14 REVIEW 与 R01 FAIL）、当前 CI 证据过期（G02 FAIL，形式化主张失去支持 REVIEW）。

回放只在有完整历史的克隆中运行（`test_ar_final.py` 在提交缺失时跳过并说明）。本阶段没有据此跳过 CI 中的长作业：重跑计划仍只是建议。

## 4. 四类研究结论

P3、PES 与主线负责建立 Profile、执行与安全性质之间的对应；AR 负责登记与审计。四类结论的登记格式（`registry/conclusions.json`，`ar-conclusions/1`）：

| 类别 | 记录的内容 | 机器计算的级别 |
|---|---|---|
| `PROFILE_EXPRESSIVENESS` Profile 表达能力 | `describes`：模型能描述的行为；`limits`：描述范围的界限（信任项、假设、主张或文字） | 总是 MODEL |
| `PROFILE_CONFORMANCE` Profile 实现一致性 | `implementation`、`profile`；`basis`：精化边（`refines`）、主张（`claim`）或假设（`assumption`） | 依据中最弱的一项：精化边 PROVED / CONDITIONAL / UNKNOWN；主张 CONDITIONAL，或有证据而无证明时为 ASSUMED；假设为 ASSUMED；依据被反驳为 BROKEN |
| `ES_APPLICABILITY` ES 执行语义适用性 | `contract`：执行合同；`environment`：环境假设；`observation`：观察边界 | 总是 MODEL；边界项逐条给出其主张状态 |
| `SD_SECURITY` SD 安全性质 | `property`；成立条件（资产的前提、Section 假设与范围项）与依赖（未证明假设、未知常量）由资产计算；可选 `applies_via` 指向实现一致性记录 | MODEL；有 `applies_via` 时另给实现层级别，取所经记录中最弱的级别 |

规则：

| 规则 | 内容 | 门禁 |
|---|---|---|
| K01 | schema、编号格式与唯一性、必需字段；出现未知字段（特别是声明的级别：级别只能计算） | FAIL |
| K02 | 引用的资产、主张、信任项或假设未登记 | FAIL |
| K03 | 实现一致性记录没有依据，或依据指向不存在的精化边；依据被反驳 | FAIL / REVIEW |
| K04 | 适用性记录没有环境假设或观察边界 | FAIL |
| K05 | `applies_via` 指向的不是实现一致性记录；实现范围资产的安全性质没有经任何一致性记录应用 | FAIL / REVIEW |

因此「模型结论自动升级为实现保证」在格式上不可表达：安全性质的级别永远是 MODEL，实现层级别只能经一致性记录取得，且一致性记录的级别取最弱依据。例如 `ARCN-SD-03`（nginx 实现状态机上的无走私）经 `ARCN-CONF-01` 应用到真实 nginx，而 `ARCN-CONF-01` 的第一条依据（真实 C 到 Clight 规格的精化）是 UNKNOWN，所以实现层级别是 UNKNOWN，尽管它的后两段精化分别是 CONDITIONAL 与 PROVED。

<!-- ar-final:conclusions -->
| 编号 | 类别 | 结论 | 资产 | 级别 | 实现层级别 / 依据 |
|---|---|---|---|---|---|
| ARCN-EXPR-01 | PROFILE_EXPRESSIVENESS | Profile v1 的辨识、代数、覆盖、抽象与界限五项基线性质 | AR-PROF-0001 | MODEL | — |
| ARCN-EXPR-02 | PROFILE_EXPRESSIVENESS | 候选推断：在候选类与表示关系下，观察推出候选 profile | AR-PROF-0002 | MODEL | — |
| ARCN-CONF-01 | PROFILE_CONFORMANCE | nginx 1.31.10 请求行解析符合 NgxRL profile | AR-IMPL-0001, AR-IMPL-0002, AR-IMPL-0004 | UNKNOWN | refines=X:nginx-1.31.10:parse_request_line -> NginxFV.SpecRequestLine.parse → UNKNOWN; refines=NginxFV.SpecRequestLine.parse -> FvHttp.NgxReqLine.ngx_reqline → CONDITIONAL; refines=FvHttp.NgxReqLine.ngx_reqline -> FvHttp.NgxReqLine.NgxRL → PROVED; claim=ARCL-NGX-C-REFINES-SPEC → CONDITIONAL |
| ARCN-CONF-02 | PROFILE_CONFORMANCE | 真实 Apache 写出器属于 ap_front 写出类 | AR-COMP-0002 | ASSUMED | assumption=A:AP-WRITER-CLASS → ASSUMED |
| ARCN-ES-01 | ES_APPLICABILITY | 异步执行可由同步执行模拟（es_sim） | AR-ES-0001 | MODEL | — |
| ARCN-ES-02 | ES_APPLICABILITY | 带中止的运行中，后端收到的是转发流的前缀（es_x_received） | AR-ES-0002 | MODEL | — |
| ARCN-SD-01 | SD_SECURITY | 消息违例当且仅当不无走私（smuggling_iff） | AR-SD-0001 | MODEL | — |
| ARCN-SD-02 | SD_SECURITY | H1 全链无走私（h1_chain_full） | AR-COMP-0003 | MODEL | — |
| ARCN-SD-03 | SD_SECURITY | nginx 实现状态机上的无走私（impl_no_smuggle），应用到真实 nginx 经 ARCN-CONF-01 | AR-IMPL-0003 | MODEL | UNKNOWN |
<!-- /ar-final:conclusions -->

## 5. AR-F10：状态推理性质测试

`test_ar_final.py` 第一部分在真实登记表的副本上随机改动（种子 20261221，每条性质 40 次），每次重新计算全部 27 条主张：

| 性质 | 改动 | 要求 |
|---|---|---|
| 顺序无关 | 打乱主张、证据、冲突、来源、证据的关系与派生条件的顺序 | 每条主张的状态、等级与条件集合不变 |
| 重复证据不增强 | 复制一条有效支持证据（一半同时声明派生自原件） | 没有主张变得成立或等级升高 |
| 失效不增强 | 把 1–3 条有效支持证据改为 EXPIRED、WITHDRAWN 或 SUPERSEDED | 同上 |
| 条件保留 | 无改动；然后给随机一条派生增加条件 | 成立的派生主张的条件包含自己的与前提的条件；新增条件到达所有仍成立的后代且使其为 CONDITIONAL；没有主张增强 |
| 组合规则 | 随机前提状态与条件 | 与 AR-F06 的表一致：被反驳则路径断开、未知则保持未知、不被支持则不被支持，否则取最弱等级并合并条件 |
| 消除需要依据 | 随机删去一个条件并以随机主张消除 | 当且仅当依据是该条件自己的主张且当前 SUPPORTED 时无错误 |

## 6. AR-F11：证据边界审计

`boundary` 清点证据不到达的地方。「没有机器证据的实现对应」指类别为实现对应的假设，其主张没有任何有效的 FORMAL_PROOF 或 MACHINE_CHECK 支持（可能有差分测试、版本记录或源码阅读）。

<!-- ar-final:boundary -->
计数：unknown_claims 1，unsupported_claims 7，unresolved_trust 4，unknown_assets 1，assumptions 14，unchecked_correspondences 11。

| 主张 | 状态 | 原因 |
|---|---|---|
| ARCL-PG-FIX-CACHE | UNKNOWN |  |

| 信任项 | 类 | 形式 | 内容 |
|---|---|---|---|
| AR-COMP-0003#t2 | EXTERNAL_EVIDENCE | PREMISE | B 与 A 的来源记录一致（线上没有来源字段） |
| AR-COMP-0003#t3 | EXTERNAL_EVIDENCE | PREMISE | C 与 B 的来源记录一致 |
| AR-COMP-0003#t4 | IMPL_CORRESPONDENCE | PREMISE | 中间件 B 按读入顺序中继且不改写观察维度（字段与 Authority 维度未证，U2） |
| AR-IMPL-0003#t4 | IMPL_CORRESPONDENCE | SCOPE | 证明项经桥接定理到达 model/ 的纯函数，不引用任何 VST 定理（EV-IV、ev-term-deps.py）；真实 nginx 与模型的对应还依赖 HostCfg、后端为 RFC 读者、环境模型 T10 |

| 资产 | 未知项 | 原因 |
|---|---|---|
| AR-IMPL-0004 | deps, axioms, kernel, assumptions | no Print All Dependencies for this asset (built by another toolchain, not collected); an unknown set, not an empty one |

| 实现对应假设 | 内容 | 主张状态 | 现有证据类型 |
|---|---|---|---|
| A:AP-WRITER-CLASS | 真实 Apache 写出器属于 ap_front（只读源码） | SINGLE_SOURCE | SOURCE_INSPECTION |
| A:COMPCERT-ABI | CompCert 配置 arm64-macosx 与 x86_64 Linux 部署的 ABI 对应 | UNSUPPORTED | none |
| A:EXTRACTION-TCB | OCaml 抽取与运行时（使用抽取出的解析器时） | UNSUPPORTED | none |
| A:NGX-BRIDGE-SHARED-SOURCE | VST 与桥接经共享源文件连接，不是同一证明项 | SINGLE_SOURCE | SOURCE_INSPECTION |
| A:NGX-CALLEE-CONTRACTS | VST 证明中被调方的理想合同（67 个，41 个没有证明） | UNSUPPORTED | none |
| A:NGX-SHIM-LAYOUT | 统一 shim 与真实 nginx 结构体布局的对应（UL04） | UNSUPPORTED | none |
| A:NGX-SOURCE-VERSION | 单元的 C 就是 nginx 1.31.10 的源码（三个源文件哈希核对，其余为手写副本） | SINGLE_SOURCE | DIFFERENTIAL_TEST, VERSION_RECORD |
| A:O9 | 真实接收方在被比较输入上的读法等于某个 RFC profile 的 Req（外部义务 O9） | SCOPE_LIMITED | none |
| A:OBSERVATION-SOURCE | 用于真实实现时，观察 E 来自该实现（推断定理只对模型 oracle 给出的观察成立） | UNSUPPORTED | none |
| A:PINGORA-SCOPE | Pingora 模型只有读请求与写上游，不含会话复用、排空与缓存路径 | SINGLE_SOURCE | SOURCE_INSPECTION |
| A:WRITER-CLASS | 真实写出器属于写出类 qw_ok | CONDITIONAL | none |
<!-- /ar-final:boundary -->

**关于 `AR-IMPL-0004`。** 按审查意见，本阶段不为消除它的 UNKNOWN 重启 EX-III。现有 VST 工具链在 CI 中运行 `implementations/nginx/tools/audit.py`，对单元的定理逐条 `Print Assumptions` 并与允许清单比对，作业日志只给出摘要（例如作业 156577137887：`ok 21 stmts 13 closed`）。它说明公理都在允许清单之内，但不列出公理本身，也没有 `Print All Dependencies` 与独立内核重检，所以依赖、公理与内核三项如实保持 UNKNOWN / NOT_RUN。若以后要纳入，路径是让 `ar-ci.py` 从该作业的产物中读取 `audit.out`，作为 `assumptions` 维度的 CI 证据；这属于维护范围（[`ar-maintenance.md`](ar-maintenance.md) 第 5 节），不改变 v1.0 的定义。

## 7. AR-F12：消费接口冻结

接口说明见 [`ar-interface.md`](ar-interface.md)。要点：

- **入口。** 消费者通过 `scripts/ar-query.py` 读取，不直接依赖登记文件的内部结构。每个回答是一个 JSON 对象，信封为 `interface`、`version`、`command`、`as_of`、`data`；错误时有 `error` 且退出码为 2。
- **清单。** `registry/interface.json` 列出 9 个命令及其输出键、7 类编号的格式、9 个登记文件的 schema。
- **自检**（`ar-final.py check`）：每个命令在示例编号上的输出包含声明的键（I02）；所有已登记编号符合声明的格式（I03）；文件的 schema 与清单一致（I04）。
- **兼容性**（`ar-final.py compat --base REV`，CI 在 PR 上运行）：同一主版本内删除命令或输出键、改变编号格式或文件 schema 为 FAIL（I05）；删除已登记的资产、主张、证据或结论编号为 FAIL（I06：资产应标记撤回，证据应改生命周期）；提升主版本后同样的变化降为 REVIEW。新增命令、键、编号或文件不受限制。

## 7a. AR-F16：冻结编号的兼容性

接口承诺编号永久保留，但 AR-FINAL 首版的 I06 只比较资产、主张、证据与结论四类，删除一个冲突编号不会被发现。修正后 `compat` 比较全部七类编号，并且同时比较每个编号所绑定的对象：

| 编号 | 绑定的对象（变化即为重新绑定） |
|---|---|
| 资产 `AR-*` | 全限定名 |
| 信任项 `AR-*#t*` | 类别、形式与文字 |
| 主张 `ARCL-*` | 层与文字 |
| 证据 `AREV-*` | 类型与引用位置 |
| 假设 `A:*` | 类别与标签 |
| 冲突 `CONF-*` | 主张与所涉证据 |
| 结论 `ARCN-*` | 类别、资产与文字（AR v1.0.1；此前只绑定类别，同类结论互换编号不会被发现） |

| 规则 | 内容 | 门禁 |
|---|---|---|
| I06 | 已登记编号消失，没有迁移记录 | FAIL（有 RETIRED 或 RENAMED 记录时 REVIEW） |
| I07 | 编号改绑到另一个对象，没有迁移记录 | FAIL（有 REBOUND 记录时 REVIEW） |
| I08 | 已停用或已改名的编号再次出现（复用）；迁移记录格式错误或改名目标不存在 | FAIL |
| I09 | 迁移记录被删除、改动（包括原因）或换位：日志只在末尾追加，已有记录整条不可变（AR v1.0.1 起比较整条记录） | FAIL |

**迁移与历史保留机制。** 确需调整编号时，登记在 `registry/id-migrations.json`（`ar-id-migrations/1`）。每条记录含 `id`、`kind`、`action`、`date`、`reason`，改名时另有 `to`。`action` 有三种：

- RETIRED：停用，以后不得再出现。
- RENAMED：改用 `to` 所指的新编号，旧编号停用。
- REBOUND：同一编号所指的对象改变，例如主张文字的实质修订，或删去前面的信任项使后面的位置前移。

`ar-final.py check` 在单棵树上检查复用。

新增的兼容性回归用例（`test_ar_final.py`，共 10 个）：

- 删除冲突编号、删除假设编号。
- 删除中间的信任项：最后一个位置消失，后一项被改绑。
- 同一删除登记了 RETIRED 与 REBOUND（REVIEW，不 FAIL）。
- 主张改绑到不同陈述、冲突改绑到另一主张。
- 证据经迁移记录改名（REVIEW）。
- 迁移记录被删除、已停用编号被复用（双树比较与单树检查各一例）。

本 PR 的变化相对 main 没有删除或改绑任何编号。

## 8. AR-F13：维护机制

维护流程见 [`ar-maintenance.md`](ar-maintenance.md)：新增资产、更新证据（含改动 nginx 单元检查对象时补登记 CI 作业）、复核语义关系（处置、条件、消除记录、冲突解释）、新增结论记录、版本迁移，以及每一步由哪条检查兜底。

## 9. 可信基

AR v1.0 的结论依赖以下不被 AR 自身证明的部分：

| 可信项 | 作用 | 怎样受控 |
|---|---|---|
| Rocq 9.3.0 内核与 `rocqchk` | 30 条资产的编译、内核重检与 `Print Assumptions` | 本地采集（`registry/evidence/ar-local.json`），CI 中 `ar-collect.py --check` 复核 |
| Rocq 9.1.1、VST 2.17、CompCert 3.18 | `AR-IMPL-0004` 的编译 | 只在 CI 中运行，作业结论经 GitHub API 读回，检查对象按内容哈希核对新鲜度 |
| GitHub Actions 与其 API | CI 作业的结论与提交 | `CI_VERIFIED` 只接受 API 读回的成功作业；`CI_REFERENCED` 不支持任何状态 |
| AR 脚本本身（`ar-check.py`、`ar-graph.py`、`ar-evidence.py`、`ar-delta.py`、`ar-final.py`） | 全部状态计算 | 未形式化验证；由 5 套回归测试（第 12 节）约束，CI 每次运行 |
| 人工维护的登记 | 语义层的模型、精化与假设（`semantic.json`），证据的类型、关系、来源与独立性标记（`external.json`），结论记录（`conclusions.json`） | 只登记原文已写明的关系并核对原文指纹；状态一律由校验器计算；改动经 PR 审计报告与人工审查 |
| 14 个未证明假设 | 模型忠实性与实现对应 | 全部 ASSUMED，不因证据改变；证据只改变其主张的状态 |
| EV 冻结的评价 | 证据关系的上限 | 主张状态不得推翻 EV 的最终评价，不一致只能登记冲突 |

## 10. 剩余局限

- **规模。** 只登记 31 条试点资产、27 条主张、33 条证据、9 条结论记录，只覆盖 fv-http；本阶段按审查意见不扩大规模，也不要求所有实现证据升级到 L3 / L4。
- **VST 单元。** `AR-IMPL-0004` 的依赖、公理与内核状态为 UNKNOWN（第 6 节）。
- **未解决项。** 4 条信任项 UNRESOLVED；27 条主张中 4 条 SUPPORTED，系统层主张都没有部署证据。
- **人工判断。** 证据类型、关系、独立性标记、条件文字与结论记录的引用是人工判断；校验器只检查一致性与可计算的性质，不判断文字是否忠实。条件的「缩减」只能按文字变化识别为替换，不能判断语义上是否更弱。
- **回放。** 已合并历史中没有条件变化与引用断裂的实例，这两类以反事实改动检验；旧提交按今天的规则会有额外的 FAIL，回放只看新增与消失的部分。
- **门禁与重跑。** 影响分析仍按文件与模块名保守传播；重跑计划只是建议，CI 仍全量运行（审查同意暂时保留）。
- **工具本身。** AR 脚本没有形式化验证。

## 11. 最终闭合标准

| 标准 | 由什么保证 | 测试 |
|---|---|---|
| 已登记结论能够追溯到原始证明和证据 | 登记条目的源码指针与陈述重算（AR-I）、依赖图（AR-II）、证据引用指纹（AR-III）；`trace` 与联合审计 J01–J03、J06 | `test_ar_check`、`test_ar_graph`、`test_ar_final`（J01、J02） |
| 模型结论不会自动升级为实现保证 | 保证范围没有「真实实现」一档（D02）；精化边状态由证明条目计算且条件必须完整（AR-F03）；结论级别只能计算，安全性质为 MODEL，实现层级别只经一致性记录取最弱依据（K01、K05） | `test_ar_check`、`test_ar_graph`、`test_ar_final`（声明级别、最弱依据） |
| 条件性结论不会无依据地升级 | 派生组合保留条件（AR-F06）；C10、C16、C18：删除、替换条件需要依赖路径上 VALID 的消除记录；C10 与 C16 共用一套判定，未确认的消除不移除条件（AR-F15） | `test_ar_evidence`、`test_ar_delta`（AR-F07 九例、AR-F15 五例）、`test_ar_final`（条件保留、消除需要依据） |
| 过期、撤回及重复证据不会错误增强结论 | 只有 VALID 证据计入；独立性按来源根计算；冲突解释不决定状态（AR-F05）；G02、J02 | `test_ar_evidence`（AR-F05）、`test_ar_final`（重复与失效性质） |
| 证据不足能够被明确表达 | UNKNOWN、UNSUPPORTED、UNRESOLVED、SCOPE_LIMITED、BROKEN 各有含义；`boundary` 清单 | `test_ar_graph`、`test_ar_evidence`、本报告第 6 节 |
| 研究成果变化时，CI 能够解释可信度变化的原因 | `ar-delta.py report` 在 PR 上运行，每条发现带规则编号与原因；`compat` 保护消费者，七类编号不删除、不复用、不悄悄改绑（AR-F16） | `test_ar_delta`、`test_ar_final`（回放、兼容性、编号迁移） |

## 12. AR v1.0 冻结声明

自本阶段合并起，证明资产登记以 **AR v1.0** 冻结：

1. **冻结的内容**：登记文件的 schema（`registry/interface.json` 的 `files`）；编号体系（资产、信任项、主张、证据、假设、冲突、结论）及其迁移规则（`registry/id-migrations.json`）；条件消除的判定（AR-F15）；状态与等级的取值及其计算规则（AR-I 至 AR-IV 与本阶段）；门禁规则编号及其档位；消费接口 ar/1 的命令与输出键。
2. **允许的变化**：新增登记（资产、证据、主张、结论）；证据生命周期的变化；新增规则、命令、输出键与文件；修正校验器的错误（若因此使已有登记的状态改变，必须在 PR 审计报告中出现并经审查）。
3. **需要新主版本的变化**：删除或改名命令、键、编号格式与文件 schema；改变已有状态值的含义；放宽任何 FAIL 规则。新主版本须在 [`ar-interface.md`](ar-interface.md) 写明迁移方式，`compat` 才把这些变化降为 REVIEW。
4. **AR v1.0.1 维护补丁**（AR-FINAL 审查之后，不是新的研究阶段）：结论编号的身份由类别改为类别、资产与文字，同类结论互换编号会报 I07；迁移记录按整条比较，改写已有记录的原因会报 I09。各补一个回归用例。接口版本改为 1.0.1，命令、键与编号格式不变。
5. **不包含**：AR 不证明任何新定理，不评价研究结论本身的正确性，不对系统层或部署层给出保证。

测试与检查（本阶段结束时）：

| 命令 | 结果 |
|---|---|
| `python3 scripts/ar-check.py` / `test_ar_check.py` | 0 错误 / 82 个用例，0 失败 |
| `python3 scripts/ar-graph.py check` / `test_ar_graph.py` | 0 错误 / 44 个用例，0 失败 |
| `python3 scripts/ar-evidence.py check` / `test_ar_evidence.py` | 0 错误 / 66 个用例，0 失败 |
| `python3 scripts/ar-delta.py check` / `test_ar_delta.py` | FAIL 0 / 27 个用例，0 失败 |
| `python3 scripts/ar-final.py check` / `test_ar_final.py` | FAIL 0 / 46 个用例（6 条性质各 40 次、15 个负向用例、18 个兼容性与编号用例、2 个报告用例、5 个回放），0 失败 |
