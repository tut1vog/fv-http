# AR-I：统一证明资产登记（AR01–AR10）

本阶段建立一个机器可读的证明资产登记表，检验它能否准确表达各研究线已有的结论：每条结论的陈述、前提、证明状态、可信基、可计算性与已有的证据等级。本阶段不新增 Rocq 定理，不修改 `theories/` 与 `implementations/` 中的任何文件，也不改动任何冻结清单（SD、ES、INV、IL、IP、PS-II、PS-III、Profile v1/v2）。登记体系的规则见 [`asset-registry.md`](asset-registry.md)。

本项目只做形式化证明和模型中的见证。登记表里的每条结论都标明它在哪一层成立（第 4 节），没有任何字段把模型结论记成真实软件的保证。

## 1. AR01：现有证明资产审计

`scripts/ar-audit.py` 盘点仓库中记录 Rocq 结果的文件。下表的计数是该文件中以 `模块.名字` 形式出现、且确有其声明的名字（`check-assumptions.sh` 只计 `Print Assumptions` 行；只写短名的提法不计）。

| 索引 | 类型 | 记录内容 | 提到的源码声明数 |
| --- | --- | --- | ---: |
| `docs/theorems.md` | 人工索引 | 名字、结论摘要、条件 | 1982 |
| `docs/results.md` | 人工索引（生成区域） | 名字、陈述（coq 代码块由 check-readme-theorems.py 核对） | 622 |
| `docs/es-v1-freeze.txt` | 冻结清单 | 完整打印陈述与 sha256 | 986 |
| `docs/inv-v1-freeze.txt` | 冻结清单 | 完整打印陈述与 sha256 | 496 |
| `docs/il-v1-freeze.txt` | 冻结清单 | 完整打印陈述与 sha256 | 339 |
| `docs/ps-ii-freeze.txt` | 冻结清单 | 完整打印陈述与 sha256 | 225 |
| `docs/ps-iii-freeze.txt` | 冻结清单 | 完整打印陈述与 sha256 | 247 |
| `docs/ip-v1-freeze.txt` | 冻结清单 | 文件哈希与结果名 | 1137 |
| `docs/profile-v1-freeze.txt` | 冻结清单 | 文件与接口哈希 | 0 |
| `docs/profile-v2-freeze.txt` | 冻结清单 | 文件与接口哈希 | 0 |
| `docs/smuggling-candidates-frozen.txt` | 冻结清单 | SD 候选定义的打印文本与 sha256 | 270 |
| `docs/e2e-statements.txt` | 陈述快照 | 打印陈述 | 624 |
| `docs/legacy-statements.txt` | 陈述快照 | 打印陈述 | 419 |
| `scripts/assurance-manifest.txt` | 审计清单 | 名字（Print Assumptions） | 255 |
| `scripts/e2e-manifest.txt` | 审计清单 | 名字（Print Assumptions） | 254 |
| `scripts/legacy-proof-manifest.txt` | 审计清单 | 名字、A–D 分类、13 列审计属性 | 221 |
| `scripts/check-assumptions.sh` | 审计脚本 | Print Assumptions 名单 | 3384 |
| `docs/impl-closure-map.tsv` | 映射表 | C 函数 → VST → 桥接 → 模型、link 等级 | 28 |
| `docs/smuggling-evidence-levels.md` | 证据等级 | SD-L L0–L7 | 17 |
| `docs/assurance.md` | 证据等级 | ASSURE-L L1–L4 | 141 |
| `docs/trusted-base.md` | 前提分类 | Proved/Model/External/Unresolved | 133 |
| `evidence/ev/theorems.json` | EV 证据 | 范围、量词、前提、结论、不说什么、覆盖前提 | 55 |
| `evidence/ev/remediation.json` | EV 证据 | R1–R4 状态 | 17 |
| `evidence/ev/implementation-2.json` | EV 证据 | 实现层评级、R3a–R3d | 16 |
| `evidence/ev/statements-6.json` | EV 证据 | 主张与定理逐条核对 | 54 |
| `evidence/ev/term-deps.json` | EV 证据 | 证明项依赖 | 10 |
| `registry/assets.json` | AR 登记（本阶段） | 全部维度；陈述由校验器从源码重算 | 31 |

源码中可引用的声明（Theorem/Lemma/Corollary/Example/Definition/Fixpoint/Inductive/Record）：24581；被至少一个索引提到：8449。

| 被几个既有索引提到 | 声明数 |
| ---: | ---: |
| 0 | 2 |
| 1 | 6211 |
| 2 | 1469 |
| 3 | 407 |
| 4 | 286 |
| 5 | 48 |
| 6 | 12 |
| 7 | 9 |
| 8 | 3 |
| 9 | 1 |
| 10 | 1 |

**观察。**

1. **事实分散在 26 个文件中，没有统一的键。** 冻结清单以打印陈述与 sha256 为键，审计清单以名字为键，EV 证据以名字加自由文本为键，`theorems.md` 与 `results.md` 以人写的摘要为键。1,469 个声明在两个索引中出现，407 个在三个，最多的 `Ambiguity.req_unique` 在 10 个。
2. **陈述被复制了多份。** 打印陈述出现在冻结清单、`e2e-statements.txt`、`legacy-statements.txt` 中；结论摘要出现在 `theorems.md`、`results.md`、EV 的 `theorems.json` 中。各自有检查脚本（`es-freeze.py`、`check-e2e.sh`、`check-readme-theorems.py`、`check-ev.py`），但彼此不交叉核对。
3. **证明状态只有一种：「在 CI 的 Print Assumptions 名单里」。** `check-assumptions.sh` 显式列出 4,280 行 `Print Assumptions`；SD、DA、ES、PF、INV、IL、IP、PS 的检查脚本按文件模式审计整条研究线。没有一个索引区分「源码中有 Qed」「编译通过」「独立检查器重检」「公理审计」；EV 的 `implementation-2.json` 把 `dune build` 记为机器检查的证据（`machine_check.status = Established`），这与本阶段的「编译通过」对应，不是独立内核检查。仓库此前没有运行过 `rocqchk`。
4. **至少 9 个证据等级体系同时使用，含义互不相同。** SD46 的 L0–L7（`smuggling-evidence-levels.md`）、Assurance Matrix 的 L1–L4 与「规约层」（`assurance.md` 第 4 节）、EV 的范围（general / instance / witness）、修复保证 R1–R4、实现层评级与 R3a–R3d、旧证明审计 A–D、实现闭包的 used / off / manual、可信基的 Proved / Model / External / Unresolved。其中 SD-L 与 ASSURE-L 都有 L4，含义不同（前者是「由字节级读取器算出配置再判定」，后者是「模型与 C 代码之间有机器证明」）。
5. **同一结论在两个体系中的记录可以不同，而且都对。** `Kettle.cl0_needs_a_deviation` 在 SD-L 中是 L6（一般定理），EV-II 把它的范围更正为 instance（只对固定输入 `w_cl` 成立）。合并成一个等级会丢掉其中一条信息。

**结论。** 登记表不能再成为第 27 份事实来源。它只保存需要统一键的部分（编号、全限定名、源码指针、版本），陈述与等级都以引用加机械核对的方式复用现有记录（[`asset-registry.md`](asset-registry.md) 第 1 节）。

## 2. AR02–AR08：登记体系

| 任务 | 交付 | 位置 |
| --- | --- | --- |
| AR02 统一标识符 | 稳定编号 `AR-<研究线>-NNNN`、Rocq 全限定名、源码文件与行、编译库与模块路径、快照提交与两个陈述哈希 | `asset-registry.md` 第 2 节 |
| AR03 元数据 Schema | `registry/schema.json`：每层对象的必填与可选字段、12 组枚举及每个取值的含义、9 个证据体系、12 个审计脚本的覆盖范围、`x-` 扩展键与版本规则 | 第 8 节 |
| AR04 定理陈述 | 源码声明句、Section 上下文、内核打印陈述、机械读出的绑定组 / 前提 / 结论 | 第 3 节 |
| AR05 证明状态 | 源码、编译、独立内核检查、公理审计四个维度分开；强状态必须有机器证据 | 第 4 节 |
| AR06 可信前提 | 逻辑公理、模型假设、实现对应、外部证据（加 UNKNOWN）；五种形式；可引用可信基 TB 分类 | 第 5 节 |
| AR07 可计算性 | 构造性证明、求值见证、可执行定义、抽象存在、UNKNOWN；每条写明依据，机器条件由校验器核对 | 第 6 节 |
| AR08 证据等级 | 9 个体系原样引用，各自的 resolver 到原始文件核对 | 第 7 节 |

机器证据由 `scripts/ar-collect.py` 在 `nix develop` 中采集（Rocq 9.3.0，与 CI 同一 flake），写入 `registry/evidence/ar-local.json`：每条登记的 `Check @Q`（内核陈述）、`Print Assumptions Q`，以及一次对登记条目所在的 30 个模块的 `rocqchk -o`（31 条登记分布在 31 个 `.v` 文件中，VST 单元的那一个不由本地构建，不在其中）。

## 3. AR09：跨研究线试点

31 条登记覆盖 13 条研究线（HTTP、Profile、SD、DA、ES、INV、PF、IL、IP、PS、EV、组合、实现精化），选法是每条线取一到两条主干结论，并刻意包含会考验 Schema 的情形：Section 中的结论（11 条）、排中律作为前提（`DAExternal.bv_iff_readings`）、固定数据上的求值见证（3 条）、可执行定义（`Exec.spec`）、被两个体系记录不同的结论（`Kettle.cl0_needs_a_deviation`）、可信基逐前提分类的结论（`E2E.h1_chain_full`）、实现模型与代码层结论（4 条，其中 VST 单元由另一套工具链编译）。

| 编号 | 结果 | 保证范围 | 编译 / 内核 / 公理 | 可计算性 | 引用的证据等级 |
| --- | --- | --- | --- | --- | --- |
| AR-HTTP-0001 | `Main.spec_sound` | HTTP_MODEL | PASSED / CHECKED / CLOSED | CONSTRUCTIVE_PROOF | ASSURE-L 规约层 |
| AR-HTTP-0002 | `Ambiguity.req_unique` | HTTP_MODEL | PASSED / CHECKED / CLOSED | CONSTRUCTIVE_PROOF | SD-L L6、ASSURE-L 规约层、EV-SCOPE general、EV-R CONDITIONAL、EV-IA CONDITIONAL、LEGACY A |
| AR-HTTP-0003 | `H1Ser.no_smuggling_through_proxy` | HTTP_MODEL | PASSED / CHECKED / CLOSED | CONSTRUCTIVE_PROOF | — |
| AR-HTTP-0004 | `Exec.spec` | HTTP_MODEL | PASSED / CHECKED / CLOSED | EXECUTABLE_DEFINITION | — |
| AR-PROF-0001 | `ProfileV1.profile_v1_baseline` | HTTP_MODEL | PASSED / CHECKED / CLOSED | CONSTRUCTIVE_PROOF | — |
| AR-PROF-0002 | `Candidates.inference_sound` | HTTP_MODEL | PASSED / CHECKED / CLOSED | CONSTRUCTIVE_PROOF | — |
| AR-SD-0001 | `SDSpec.smuggling_iff` | HTTP_MODEL | PASSED / CHECKED / CLOSED | CONSTRUCTIVE_PROOF | — |
| AR-SD-0002 | `SDCore.no_smuggling_iff` | HTTP_MODEL | PASSED / CHECKED / CLOSED | CONSTRUCTIVE_PROOF | — |
| AR-SD-0003 | `SDBridge.bridge_cl0` | HTTP_MODEL | PASSED / CHECKED / CLOSED | COMPUTED_WITNESS | SD-L L4 |
| AR-SD-0004 | `BodyDev.cl0_backend_smuggles` | HTTP_MODEL | PASSED / CHECKED / CLOSED | COMPUTED_WITNESS | SD-L L5、EV-SCOPE witness |
| AR-SD-0005 | `Kettle.cl0_needs_a_deviation` | HTTP_MODEL | PASSED / CHECKED / CLOSED | CONSTRUCTIVE_PROOF | SD-L L6、EV-SCOPE instance |
| AR-DA-0001 | `DAExternal.bv_iff_readings` | HTTP_MODEL | PASSED / CHECKED / CLOSED | ABSTRACT_EXISTENCE | EV-SCOPE general |
| AR-DA-0002 | `DACompare.resource_not_si` | HTTP_MODEL | PASSED / CHECKED / CLOSED | COMPUTED_WITNESS | — |
| AR-ES-0001 | `ESSim.es_sim` | HTTP_MODEL | PASSED / CHECKED / CLOSED | CONSTRUCTIVE_PROOF | — |
| AR-ES-0002 | `ESAbort.es_x_received` | HTTP_MODEL | PASSED / CHECKED / CLOSED | CONSTRUCTIVE_PROOF | — |
| AR-INV-0001 | `INVCore.reach_strongest` | ABSTRACT | PASSED / CHECKED / CLOSED | CONSTRUCTIVE_PROOF | — |
| AR-PF-0001 | `PFDual.calib_dichotomy_lem` | ABSTRACT | PASSED / CHECKED / CLOSED | CONSTRUCTIVE_PROOF | — |
| AR-IL-0001 | `ILCore.ILw_unique` | ABSTRACT | PASSED / CHECKED / CLOSED | CONSTRUCTIVE_PROOF | — |
| AR-IL-0002 | `ILSD.il_sd_safe` | HTTP_MODEL | PASSED / CHECKED / CLOSED | CONSTRUCTIVE_PROOF | EV-SCOPE general |
| AR-IP-0001 | `IPPreserve.ip_exact_iff` | ABSTRACT | PASSED / CHECKED / CLOSED | CONSTRUCTIVE_PROOF | — |
| AR-IP-0002 | `IPLinearBridge.ri_linear` | HTTP_MODEL | PASSED / CHECKED / CLOSED | CONSTRUCTIVE_PROOF | EV-SCOPE general |
| AR-PS-0001 | `PSCompose.contract_compose` | ABSTRACT | PASSED / CHECKED / CLOSED | CONSTRUCTIVE_PROOF | — |
| AR-PS-0002 | `PSIdent.h1_ident` | HTTP_MODEL | PASSED / CHECKED / CLOSED | CONSTRUCTIVE_PROOF | — |
| AR-EV-0001 | `ExpectTiming.expect_timing_safe` | HTTP_MODEL | PASSED / CHECKED / CLOSED | CONSTRUCTIVE_PROOF | EV-SCOPE general、EV-R CONDITIONAL、SD-L L6 |
| AR-COMP-0001 | `InstH1.h1_full` | HTTP_MODEL | PASSED / CHECKED / CLOSED | CONSTRUCTIVE_PROOF | — |
| AR-COMP-0002 | `ApachePair.pair_ap_rfc` | HTTP_MODEL | PASSED / CHECKED / CLOSED | CONSTRUCTIVE_PROOF | LEGACY C |
| AR-IMPL-0001 | `NgxReqLine.ngx_reqline_refines` | IMPLEMENTATION_MODEL | PASSED / CHECKED / CLOSED | CONSTRUCTIVE_PROOF | — |
| AR-IMPL-0002 | `BridgeReqLine.reqline_bridge` | IMPLEMENTATION_MODEL | PASSED / CHECKED / CLOSED | CONSTRUCTIVE_PROOF | EV-SCOPE general、EV-IA CONDITIONAL、EV-R3 UNKNOWN、IMPL-LINK used |
| AR-IMPL-0003 | `ImplSecure.impl_no_smuggle` | IMPLEMENTATION_MODEL | PASSED / CHECKED / CLOSED | CONSTRUCTIVE_PROOF | EV-SCOPE general、EV-IA CONDITIONAL、EV-R3 CONDITIONAL |
| AR-IMPL-0004 | `Verif_request_line.body_ngx_http_parse_request_line` | SOURCE_CODE_CONDITIONAL | PASSED / NOT_RUN / UNKNOWN | UNKNOWN | EV-SCOPE general、EV-IA CONDITIONAL、EV-R3 UNKNOWN、IMPL-LINK used |
| AR-COMP-0003 | `E2E.h1_chain_full` | HTTP_MODEL | PASSED / CHECKED / CLOSED | CONSTRUCTIVE_PROOF | — |

完整记录在 [`registry/assets.json`](../registry/assets.json)。

## 4. 试点得到的结果

1. **30 条在本地独立重检通过。** `rocqchk` 重新检查了登记条目所在的 30 个模块及其全部依赖的 `.vo`（连同依赖共 1330 个模块），成功；30 条 `Print Assumptions` 都是 `Closed under the global context`。这是仓库第一次对这些结论运行独立检查器。
2. **`rocqchk` 的公理摘要与逐条审计说的是两件事。** 检查环境里有 3 个公理（`functional_extensionality_dep` 与 `ClassicalDedekindReals` 的两个），由所加载的依赖库带入（单独检查 `FvHttp.Ambiguity` 时为 `<none>`）；逐条 `Print Assumptions` 显示没有一条登记结论用到它们。登记表把两者分开记：`kernel` 引用 `rocqchk`，`assumptions` 引用 `Print Assumptions`，`rocqchk.summary` 原样保存在机器证据里。
3. **VST 单元如实标为未知。** `Verif_request_line.body_ngx_http_parse_request_line` 用 Rocq 9.1.1、VST 2.17、CompCert 3.18 编译，本阶段没有构建它：编译状态引用 CI 的 `nginx-unit` 作业（`ci-run`），内核为 `NOT_RUN`，公理与可计算性为 `UNKNOWN`。
4. **Section 让源码陈述不完整。** 11 条结论的源码声明句缺少关闭 Section 时补上的变量与假设（例如 `ImplSecure.impl_no_smuggle` 的 `Hh : hostv <> []`、`Hp : forall b, concat (part b) = b`）。Schema 为此要求 `section_context` 与内核打印陈述，并要求把节假设登记为 `SECTION_HYPOTHESIS`。
5. **机械读法对 31 条全部适用。** 41 个显式前提都逐条分类；顶层 `let`、`match`、`exists` 之后的部分留在结论里，没有被错读成前提。
6. **范围划分把模型与实现分开。** 22 条是 HTTP 模型上的结论、5 条是抽象理论、3 条是实现模型、1 条是条件化的代码层结论。实现层的 4 条都必须写出与真实实现之间的缺口（共 12 条 `IMPL_CORRESPONDENCE`），校验器拒绝没有写出缺口的实现层条目。

## 5. AR10：一致性检查与覆盖率

`scripts/ar-check.py` 的检查项见 [`asset-registry.md`](asset-registry.md) 与脚本开头；`scripts/test_ar_check.py` 在临时副本上运行：未改动的登记通过，59 个故意破坏的情形各自被拒绝，包括 JSON 损坏、未知字段、编号与重复、陈述删掉前提、源码中证明改为 `Admitted`、源码陈述被削弱、只凭 Qed 或审计脚本声称编译或公理审计、给没有 `rocqchk` 的单元声称内核检查、编造公理、未分类的前提、把排中律前提记成模型假设、在逻辑原则前提下声称构造性、没有求值策略却声称求值见证、把模型结论升为代码层或实现层却不写缺口、改动 SD-L/EV/旧审计/闭包映射/可信基中的取值、把两个体系的同名等级混用、篡改机器证据中的打印陈述与公理。

覆盖率（`python3 scripts/ar-check.py --report`）：

| 研究线 | 已登记（含 also_lines） | docs/theorems.md 该节引用的名字 | 其中已登记 |
| --- | ---: | ---: | ---: |
| HTTP | 4 | 8 | 3 |
| PROF | 2 | 12 | 2 |
| SD | 8 | 14 | 2 |
| DA | 3 | 22 | 2 |
| ES | 2 | 613 | 2 |
| INV | 1 | 345 | 1 |
| PF | 1 | 128 | 1 |
| IL | 2 | 406 | 1 |
| IP | 2 | 311 | 2 |
| PS | 2 | 457 | 2 |
| EV | 3 | 27 | 2 |
| COMP | 4 | 27 | 1 |
| IMPL | 4 | 100 | 1 |

已登记 31 条；theories/ 与 implementations/nginx/bridge/ 中共有 14675 个 Theorem/Lemma/Corollary 声明。

状态分布：

- compile: PASSED 31
- kernel: CHECKED 30、NOT_RUN 1
- assumptions: CLOSED 30、UNKNOWN 1
- computability: ABSTRACT_EXISTENCE 1、COMPUTED_WITNESS 3、CONSTRUCTIVE_PROOF 25、EXECUTABLE_DEFINITION 1、UNKNOWN 1
- guarantee_scope: ABSTRACT 5、HTTP_MODEL 22、IMPLEMENTATION_MODEL 3、SOURCE_CODE_CONDITIONAL 1
- trust: EXTERNAL_EVIDENCE 7、IMPL_CORRESPONDENCE 12、LOGICAL_AXIOM 1、MODEL_ASSUMPTION 41
- evidence_levels: ASSURE-L 2、EV-IA 4、EV-R 2、EV-R3 3、EV-SCOPE 10、IMPL-LINK 2、LEGACY 2、SD-L 5

这一批的目的是检验表达能力，覆盖率不是目标：31 条相对上面的声明总数很少。

**更正（AR-F02）。** 本报告初版写「对全部 31 个模块运行 `rocqchk`」，实际是 30 个：登记条数、条目所在的模块数、`rocqchk` 直接检查的模块数与连同依赖检查的模块数是四个不同的数，初版把前两者与第三者混为一谈。下表由 `scripts/ar-graph.py write` 从登记表与机器证据生成，`ar-graph.py check`（CI 的 asset-registry 作业）核对它与输入一致；正文中的手写数字以此表为准。

<!-- BEGIN ar-stats (scripts/ar-graph.py write) -->

| 统计 | 值 |
|---|---|
| 登记条目 | 31 |
| 登记条目所在的模块（不同的 .v 文件） | 31 |
| rocqchk 直接检查的模块 | 30 |
| rocqchk 连同依赖检查的模块 | 1330 |
| 登记条目的证明依赖所及模块（Print All Dependencies） | 353 |
| 有本地机器证据的条目 | 30 |
| 没有本地机器证据的条目（not_run） | 1 |
| 本地证据 FRESH / STALE / UNKNOWN | 30 / 0 / 1 |
| CI 作业记录（ci-runs.json） | 3 |
| 依赖已知 / UNKNOWN 的条目 | 30 / 1 |
| 定义展开图中的名字 | 1724 |
| 陈述展开后没有到达任何语义锚点的条目 | 10 |
| 假设节点（全部 ASSUMED） | 14 |
| 有独立证据的假设 | 8 |
| 节点（按种类） | ARTIFACT 13, ASSET 31, ASSUMPTION 14, CONSTANT 1992, EVIDENCE 12, PREMISE 61 |
| 边（按类型） | ASSUMES_CORRESPONDENCE 23, DEFINED_USING 9858, HAS_CONDITION 15, MODELS 10, PROOF_DEPENDS_ON 990, REFINES 3, REQUIRES_PREMISE 46, STATEMENT_DEPENDS_ON 352, SUPPORTED_BY 100, VALID_FOR_VERSION 21 |

| 资产 | 依赖 | 证据新鲜度 | 公理 | 显式前提 | 未证明假设（自身 + 经陈述） | 有独立证据 | UNKNOWN 项 |
|---|---|---|---|---|---|---|---|
| AR-HTTP-0001 | KNOWN（43 个仓库直接依赖） | FRESH | CLOSED | 1 | A:RFC-FIDELITY | A:RFC-FIDELITY | 0 |
| AR-HTTP-0002 | KNOWN（12 个仓库直接依赖） | FRESH | CLOSED | 2 | A:O9, A:RFC-FIDELITY | A:RFC-FIDELITY | 2 |
| AR-HTTP-0003 | KNOWN（18 个仓库直接依赖） | FRESH | CLOSED | 2 | A:RFC-FIDELITY | A:RFC-FIDELITY | 0 |
| AR-HTTP-0004 | KNOWN（8 个仓库直接依赖） | FRESH | CLOSED | 0 | A:EXTRACTION-TCB, A:RFC-FIDELITY | A:RFC-FIDELITY | 2 |
| AR-PROF-0001 | KNOWN（5 个仓库直接依赖） | FRESH | CLOSED | 0 | A:RFC-FIDELITY | A:RFC-FIDELITY | 0 |
| AR-PROF-0002 | KNOWN（5 个仓库直接依赖） | FRESH | CLOSED | 3 | A:OBSERVATION-SOURCE | — | 3 |
| AR-SD-0001 | KNOWN（8 个仓库直接依赖） | FRESH | CLOSED | 3 | A:K3-IS-SMUGGLING | A:K3-IS-SMUGGLING | 0 |
| AR-SD-0002 | KNOWN（3 个仓库直接依赖） | FRESH | CLOSED | 0 | A:K3-IS-SMUGGLING | A:K3-IS-SMUGGLING | 0 |
| AR-SD-0003 | KNOWN（14 个仓库直接依赖） | FRESH | CLOSED | 0 | A:CATEGORY-REDUCTION, A:RFC-FIDELITY | A:RFC-FIDELITY | 2 |
| AR-SD-0004 | KNOWN（23 个仓库直接依赖） | FRESH | CLOSED | 0 | A:RFC-FIDELITY | A:RFC-FIDELITY | 0 |
| AR-SD-0005 | KNOWN（21 个仓库直接依赖） | FRESH | CLOSED | 1 | A:RFC-FIDELITY | A:RFC-FIDELITY | 0 |
| AR-DA-0001 | KNOWN（10 个仓库直接依赖） | FRESH | CLOSED | 2 | A:K3-IS-SMUGGLING | A:K3-IS-SMUGGLING | 0 |
| AR-DA-0002 | KNOWN（22 个仓库直接依赖） | FRESH | CLOSED | 0 | — | — | 1 |
| AR-ES-0001 | KNOWN（26 个仓库直接依赖） | FRESH | CLOSED | 2 | — | — | 1 |
| AR-ES-0002 | KNOWN（29 个仓库直接依赖） | FRESH | CLOSED | 3 | — | — | 1 |
| AR-INV-0001 | KNOWN（6 个仓库直接依赖） | FRESH | CLOSED | 0 | — | — | 1 |
| AR-PF-0001 | KNOWN（11 个仓库直接依赖） | FRESH | CLOSED | 0 | — | — | 1 |
| AR-IL-0001 | KNOWN（11 个仓库直接依赖） | FRESH | CLOSED | 2 | — | — | 1 |
| AR-IL-0002 | KNOWN（32 个仓库直接依赖） | FRESH | CLOSED | 3 | A:K3-IS-SMUGGLING | A:K3-IS-SMUGGLING | 0 |
| AR-IP-0001 | KNOWN（10 个仓库直接依赖） | FRESH | CLOSED | 0 | — | — | 1 |
| AR-IP-0002 | KNOWN（16 个仓库直接依赖） | FRESH | CLOSED | 3 | — | — | 1 |
| AR-PS-0001 | KNOWN（5 个仓库直接依赖） | FRESH | CLOSED | 3 | — | — | 1 |
| AR-PS-0002 | KNOWN（13 个仓库直接依赖） | FRESH | CLOSED | 3 | A:K3-IS-SMUGGLING | A:K3-IS-SMUGGLING | 0 |
| AR-EV-0001 | KNOWN（21 个仓库直接依赖） | FRESH | CLOSED | 2 | A:PINGORA-SCOPE, A:RFC-FIDELITY | A:PINGORA-SCOPE, A:RFC-FIDELITY | 2 |
| AR-COMP-0001 | KNOWN（28 个仓库直接依赖） | FRESH | CLOSED | 1 | A:RFC-FIDELITY, A:WRITER-CLASS | A:RFC-FIDELITY, A:WRITER-CLASS | 0 |
| AR-COMP-0002 | KNOWN（8 个仓库直接依赖） | FRESH | CLOSED | 1 | A:AP-WRITER-CLASS, A:RFC-FIDELITY | A:AP-WRITER-CLASS, A:RFC-FIDELITY | 0 |
| AR-IMPL-0001 | KNOWN（5 个仓库直接依赖） | FRESH | CLOSED | 0 | A:NGX-BRIDGE-SHARED-SOURCE, A:NGX-SHIM-LAYOUT, A:NGX-SOURCE-VERSION（另有 1 条未建节点） | A:NGX-BRIDGE-SHARED-SOURCE, A:NGX-SOURCE-VERSION | 4 |
| AR-IMPL-0002 | KNOWN（62 个仓库直接依赖） | FRESH | CLOSED | 0 | A:NGX-BRIDGE-SHARED-SOURCE, A:NGX-SHIM-LAYOUT, A:COMPCERT-ABI, A:NGX-CALLEE-CONTRACTS, A:NGX-SOURCE-VERSION | A:NGX-BRIDGE-SHARED-SOURCE, A:NGX-CALLEE-CONTRACTS, A:NGX-SOURCE-VERSION | 4 |
| AR-IMPL-0003 | KNOWN（30 个仓库直接依赖） | FRESH | CLOSED | 4 | A:COMPCERT-ABI, A:NGX-BRIDGE-SHARED-SOURCE, A:NGX-CALLEE-CONTRACTS, A:NGX-SHIM-LAYOUT, A:NGX-SOURCE-VERSION, A:RFC-FIDELITY, A:WRITER-CLASS（另有 1 条未建节点） | A:NGX-BRIDGE-SHARED-SOURCE, A:NGX-CALLEE-CONTRACTS, A:NGX-SOURCE-VERSION, A:RFC-FIDELITY, A:WRITER-CLASS | 5 |
| AR-IMPL-0004 | UNKNOWN | UNKNOWN | UNKNOWN | 0 | A:COMPCERT-ABI, A:NGX-CALLEE-CONTRACTS, A:NGX-SHIM-LAYOUT, A:NGX-SOURCE-VERSION | A:NGX-CALLEE-CONTRACTS, A:NGX-SOURCE-VERSION | 8 |
| AR-COMP-0003 | KNOWN（19 个仓库直接依赖） | FRESH | CLOSED | 5 | A:RFC-FIDELITY, A:WRITER-CLASS（另有 3 条未建节点） | A:RFC-FIDELITY, A:WRITER-CLASS | 3 |

以上数字由 `python3 scripts/ar-graph.py write` 从登记表与机器证据生成，`ar-graph.py check` 核对；不要手改。

<!-- END ar-stats -->

## 6. 局限

- 登记表只引用 `tut1vog/fv-http` 一个仓库；`fv-picohttpparser`、`fv-httparse` 的结果没有登记。
- 机械读法只是语法层的：它把顶层 `->` 前件当作前提，不展开定义。像 `Full`、`EndToEndSafe` 这样把前提包在定义里的结论，前提分类只到定义名为止。
- `computability` 的机器条件只检查必要条件（无公理、证明中有求值策略、声明是定义）；「存在量词的见证能否从证明项算出」本身没有机器判定，靠 `basis` 写明理由。
- `ar-local` 证据记录的是采集时的源码（`source_sha256`）；源码改动后在重新采集之前只有警告。CI 的 `audit` 任务用 `ar-collect.py --check` 重新采集并比较，弥补这一点。
- `ci-run` 证据只核对格式（作业链接与提交），离线校验器不访问 GitHub。
- 覆盖率的分母是 `docs/theorems.md` 中各节引用的名字（包括定义名），只是粗略的参照。

## 7. 交给 AR-II 审查的问题

- Schema 的表达能力：Section 上下文与内核陈述是否足以代替源码陈述；`premises` 是否需要展开定义一层。
- 证据可信性：`kernel = CHECKED` 目前只来自本地采集与 CI 复核；是否把 `rocqchk` 作为 CI 的常规检查推广到全部研究线。
- 跨研究线兼容：EV-SCOPE 与 SD-L 的不一致（第 1 节第 5 条）要不要在原体系中协调，还是继续两者并存。
- 覆盖：先登记各冻结清单中的主陈述（ES 48、INV 17、IL 28、PS-III 95），它们已有打印陈述与哈希，适合批量导入。
