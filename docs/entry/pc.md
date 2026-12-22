<!-- Profile 符合性（PC）：入口文档中属于这条研究线的片段。
     scripts/entry-docs.py 按区域名与序号把各文件的片段拼进 README.md 与 docs/*.md 的生成区域；见 docs/entry/README.md。 -->

<!-- entry results-proved 1270 -->
- PC01–PC140：Profile 符合性定义为有限观察迹包含，并给出证明规则、组合、安全迁移与函数合同规则；联合 Profile 分解为 nginx 与后端两个组件（观察迹双向相等）；nginx 连接状态机单独符合 nginx 组件 Profile，后端可换成任何模拟后端 Profile 的实现；HAProxy 请求方向连接模型符合后端 Profile，与 nginx 组合后符合联合 Profile；实现证据框架给出初态对应、内部步保持、可见步模拟与环境假设四条充分（非必要）义务，推出实现符合 Profile，并实例化到 nginx、HAProxy 及其组合；nginx 的请求判定由调用方运行构造（不引用 `c_req`），在五个局部合同下包含于 `c_req` 的图并接入组件 Profile；nginx 调用方判定按控制流分类，除 chunked 请求体错误与缓冲区上限外都进入判定关系并等于 `c_req` 的判定；chunked 请求体错误经新的参考关系与调用方不变量也等于 `c_req` 的拒绝；请求行、头部、`Content-Length` 的等待与行、头部的缓冲区上限都发生在 `c_req` 等待的流上，等待不对应任何判定步；按阶段的实现侧连接模型（请求行、头部、请求体三个调用方状态机交替读入）对 nginx 连接模型满足初态、内部步、可见步与环境四条义务，因此在环境条件下符合 nginx 组件 Profile；；PC-F15 给出实现侧连接模型从初态出发、满足环境的非空运行（转发、增量读取加等待、keep-alive 第二个请求）；PC81–PC90 对 nginx 1.31.10 源码做了人工审计（函数 ↔ 阶段 ↔ `IStep` 构造子双向表，N5–N7 为人工审查），结论是条件性的；PC91–PC100 用同一套表格与检查器审计了 HAProxy 3.5.0 源码到 `HBStep` 的对应（H5–H7 为人工审查，H8 拆为函数合同与调用组合义务）；PC101–PC110 证明 HAProxy 的分段调用（头部完成前不消费、请求体按段消费）在不变式下组合成一次 `hap_req`（增量解析正确性，不是前缀稳定性），独立于 `HBStep` 的实现侧连接模型 `IStepH` 对 `HBStep` 的四条义务全部机器证明，有分段读取的非空运行，并与 nginx 的 `IStep` 组合符合联合 Profile；C 的调用循环就是 `IStepH` 是手工前提（H8j）；PC-F21–PC-F23 把终止拆成通用语义定理与 C 不返回时无可观察步的前提（H8h3），在组合层消去 `qw_ok`，并给出 nginx 与 HAProxy 实现侧模型的组合见证；PC111–PC120 把两个案例整理成统一的实现符合性方法：实现描述文件与检查器、通用案例接口 `PCEvidKit.Case`、分段解析接口 `PCStaged`、结构化的 `discharges` 列、证据依赖图与自动生成的可追溯报告；PC-F24–PC-F26、PC121–PC130 审计方法本身：证据表分开逻辑依赖、源码可信性、显式前提、非空性证据与辅助证据，组合结论 P3 依赖 P4 并以 P4w 为见证，消去只能由在组合路径上的已证机器行做，机器定理的显式前提逐条登记并双向核对，检查器的实现相关规则移入描述文件，一个合成中继组件（机器证明的 `Evidence` 与见证）不改检查器即可接入并生成独立报告，报告按层次列出可信基，依赖图与报告可逐字节复现，统一入口 `scripts/pc-accept.sh`；PC-F27、PC-F28、PC131–PC140（PC-FINAL）按证明文本核对机器行的依赖并改正 H16g 等登记，分开 R1/R2/R3 三个复现等级，生成 nginx、HAProxy 与组合三份条件性最终声明（保留开放义务 N13、N8n、H12、H8g、H8h1），把实现侧模型与组合读成 Profile 3.0 的有序观察包含（`PCFinal.pcf_ngx_p3`、`PCFinal.pcf_nh_p3`，单向），把 HAProxy 阶段证据代入 P3 的链实例（`PCFinal.pcf_p3o45`，关闭 P3-O45），写出与 Profile 3.0、MT 的接口，PC v1.0 阶段性闭合

<!-- entry roadmap-done 1905 -->
| Profile 符合性 PC01–PC140 | 完成（PC v1.0 闭合）：PC-FINAL（[`pc-final.md`](pc-final.md)）：依赖按证明文本双向核对（`pc-proof-deps.py`，PC-F27，H16g 改登记、N8 拆出 N8y）；复现等级 R1/R2/R3（PC-F28）；三份条件性最终声明 [`pc-statements.md`](pc-statements.md)（PC133–PC136）；Profile 3.0 读法 `PCFinal.pcf_ngx_p3`、`pcf_nh_p3`、`pcf_p3o45`（关闭 P3-O45）与已证、候选映射表（PC137）；与 MT 的四类接口（PC138）；复现、成本与接入（PC139）；最终审计与闭合声明（PC140）。开放义务 N13、N8n、H12、H8g、H8h1 保留，后续理论重心转到 MT。此前 PC-IV-B 证据可靠性与复现审计（[`pc-method.md`](pc-method.md#pc-iv-b)）：证据表加 `premises`、`witnesses`、`aux` 三列与前提登记表 `pc-premises.tsv`（87 行，双向核对定理的 Section 前提与陈述中的前提名）；P3 依赖 P4，P4w 为非空性证据，报告、依赖图与检查器用同一闭包（PC-F24）；消去只由组合路径上的已证机器行做，被消去的前提边不展开，其余前提保留（PC-F25、PC124）；标签、前提名、版本系列与审计类型由描述文件提供（PC-F26）；每行都被某个结论覆盖（PC121）；等级隔离（PC123）；合成中继组件 `PCSynth` 不改检查器即可接入并生成独立报告（PC125）；变异回归（PC126）；复现清单与两种哈希种子下的逐字节复现（PC127）；观察投影与见证登记（PC128）；可信基分层报告（PC129）；统一入口 `scripts/pc-accept.sh`（PC130）。没有新增真实实现，没有提升证据等级，N12、H11、P3 仍有条件；此前 PC-IV-A 方法标准化：十步流程（[`pc-method.md`](pc-method.md)）；实现描述文件 `impl.json` 与组合清单，由 `check-pc-impl.py` 检查；源码对应检查器从描述文件读配置；通用案例接口 `PCEvidKit.Case`（nginx、HAProxy 实例）与分段解析接口 `PCStaged`（HAProxy 实例）；证据表加 `discharges` 列；依赖图 `pc-evidence-graph.json` 分开逻辑依赖与可信性；报告 `pc-report.md` 自动生成并可追溯；两个案例上的回归测试；接入规范与成本度量。PC-F21 把 H8h2 限为通用语义定理，C 不返回时无可观察步登记为前提 H8h3；PC-F22 在 `IStep ‖ IStepH` 层消去 `qw_ok`；PC-F23 给出组合见证。没有提升任何证据等级，H11、P3 仍有条件。此前 PC-III-C2 的 HAProxy 分段执行：分段调用 `scall` 组合成 `hap_req`（`PCHapStage.stage_graph`，H8i 由 open 变为机器证明）；独立实现侧模型 `IStepH` 只由实际消费的字节更新影子历史，对 `HBStep` 的四条义务机器证明（`PCHapImpl.hap_stage_evidence`），三条非空运行；与 nginx `IStep` 组合（`PCNgxHapStage.nh_stage_profile`）；C 循环就是 `IStepH` 登记为前提 H8j；H14 拆为 H14a、H14b，H8h 拆为 H8h1（open）与 H8h2（终止不需要）；H12 不升级，H11、P3 仍有条件；新增 1006 行、51 条定理（nginx 对应 2210 行、81 条）；此前 PC-III-C1 的 HAProxy 源码审计：固定 HAProxy 3.5.0 的版本、配置与 13 个文件指纹，38 行源码对到 `HBStep`，H5–H7 改为人工审查，H8 拆为 5 个机器证明的函数合同、1 个审查与 3 个 open（含分阶段调用组合 H8i），观察选择登记为 H14、配置为 H15；源码映射检查器按实现参数化；给出 PC-III-C2 的最小补证方案（不建新状态机，主要补 H8i 与投影）。此前 PC-III-B-FINAL 的 nginx 源码审计：固定 nginx 1.31.10 的版本、构建、配置与 10 个文件指纹，写出函数 ↔ 阶段 ↔ `IStep` 构造子的双向表（40 行源码，22 个构造子有源码依据，3 个是环境），N5–N7 改为人工审查，找到 7 处不一致并登记为定理边界（N16 上限观察为关闭、N17 四种无对应拒绝步的拒绝、N18 上游失败）；`IStep` 有满足环境的非空运行（PC-F15）；nginx 方向到此停止，下一步 HAProxy。此前 PC-III-B3 的 nginx 连接层：实现侧连接模型 `IStep`（分阶段调用方状态机，等待、缓冲区搬移与阶段交接为内部步）对 `CNStep` 的四条义务全部机器证明，关闭的后继状态与 `NLClose` 一致；chunked 等待在这条路线上不再是义务；证据清单按 C→`IStep`、`IStep`→`CNStep`、`CNStep`→Profile 三条边分别记账，C 一侧仍未审查；覆盖义务改为逐行检查。此前 PC-III-B2 收尾：chunked 请求体错误证明到 `c_req`（原 `CRejBody` 前提不可满足，改用 `OInval`）；等待按阶段与输入流对应并证明 `c_req` 也等待，等待不产生判定步；接受路径直接引用调用方运行（定义复用，不计为独立覆盖）；控制流对应按阶段拆成五条阅读；缓冲区上限只给条件性定理，抽象交 P3 决定；下一步 PC-III-B3。此前 PC-III-B2 的 nginx 判定覆盖：调用方判定 `CallerDec` 按控制流列出接受、六类拒绝、等待与缓冲区上限；头部非法行、处理器拒绝、`process_request_header` 非成功三类拒绝补进判定关系；`CallerDec ⊆ IDecX ⊆ graph c_req`，未覆盖的恰为 chunked 错误与上限；HTTP/1.1 完整接受的见证；证据审计按实现分别检查并逐项检查 nginx 判定义务；EX-II 证据按入口可达、安全、返回则对应、终止未证四层表述。PC-III-B1：PC-III-B1 的 nginx 请求判定关系 `IDec`（请求行、头部、请求体取 CC、CH 的调用方运行，Host、处理器、`process_request_header`、目标、保活各一个局部合同），在合同下包含于 `graph c_req` 并接入 `ngx_contract_profile`；原 N8 拆成按单元登记的机器证据、三个受信合同、执行读法与拒绝覆盖缺口；PC-F05 补登 `DomH` 的 `qw_ok` 与 `EnvBack`，分开独立与组合前提；PC-F06 分开逻辑依赖与源码可信性依赖，规定真实实现结论的必需证据类别，加回归测试，写明各审计的范围。PC-III-A：PC-III-A 的实现证据框架：四条局部义务（初态对应、内部步保持、可见步模拟、环境向回封闭）推出实现符合连接模型，再经 PC-II 推出符合 Profile；被调方合同提升、环境加强与消去、并行组合；义务充分而不必要（反例）；nginx、HAProxy 与二者组合的实例；证据清单与依赖审计脚本（经验检查与人工阅读不算证明，真实 C 的结论保持有条件）；PC-F03 前提分类（`h_gave = false` 是运行条件，`tune.bufsize` 解读是人工假设）；PC-F04 组合可达见证。PC-II-B：PC-II-B 的 HAProxy 请求方向连接模型（字节流、内核队列、带删除的输入缓冲区、keep-alive、关闭、缓冲区满放弃）在自身域上符合后端 Profile；双侧带域的组件替换；nginx 与 HAProxy 两个连接模型组合符合联合 Profile，写入合法这一后端前提由 nginx 一侧消去；两请求可达见证。PC-II-A：PC-II-A 的跨实现证据矩阵与 `nginx_conforms` 适用条件登记；联合 Profile 按端口分解为 nginx 组件与参数化后端组件，观察迹双向相等；带域的组件替换定理；nginx 组件对自身 Profile 的符合性不依赖后端，任意后端替换与性质迁移（含 HAProxy 读者实例）。PC-I：审计 IC、RC、RI、SR、CL、UL、MC、SAT、EX 与符合性的关系；符合性定义为有限观察迹包含（带输入域），证明规则复用 `INVEvent.ObsFwdSim`，安全迁移即 PF 的覆盖；预序、同步并行组合、终止与发散不被观察、函数合同规则；nginx 的联合模型加事件标签，连接状态机在 `Fwdable` 域上符合它，只隐藏内核接收队列；事件顺序性质（关闭后不再读）迁移到实现；剩余假设逐段登记 | [`pc.md`](pc.md) |

<!-- entry limitations-scope 3150 -->
| Profile 符合性的对象 | `PCNginx.nginx_conforms` 的实现一侧是手写的连接状态机 `CStep`，不是 Clight 程序；C 调用方与事件循环到 `CStep` 没有证明，VST 结论只对请求行解析器的一次调用实例化到执行。联合模型已分解为组件（`PCComp`），nginx 与 HAProxy 有组件级符合性，对象都是手写连接模型；HAProxy 的结论带运行条件 `h_gave = false`，它由 `tune.bufsize` 保证只是人工假设，放弃条件 `hfull` 是参数；真实 nginx 与 HAProxy 的实现证据义务（初态、内部步、可见步、环境向回封闭）都未完成，对应结论在 `docs/pc-evidence.tsv` 中是有条件的；nginx 请求判定的受信块 `t_handle`、`t_target`、`t_close` 仍是合同假设，chunked 请求体的等待没有 `c_req` 定理，缓冲区上限处 nginx 回 414/494 并关闭而 `c_req` 等待（映射为关闭只是条件性定理，抽象由 P3 决定），调用方控制流列全是按阶段的人工阅读；HAProxy 的 C 到 `HBStep` 也只有人工审查（[`pc-haproxy-audit.md`](pc-haproxy-audit.md)），分阶段解析调用的组合在模型层已证（H8i），C 的调用循环就是实现侧模型 `IStepH` 只是前提（H8j），请求体函数（H8g）与 Content-Length 空值（H8h1）未证，H12 未处理；实现侧连接模型 `IStep` 到 `CNStep` 已证；C 代码到 `IStep` 只有人工审查（[`pc-nginx-audit.md`](pc-nginx-audit.md)），没有机器证明，C 程序停在环境里（N13）仍未处理；上限结束、复杂 URI 失败、`max_headers`、`client_max_body_size` 与提前的处理器拒绝都观察为关闭（N16、N17），上游失败的运行在定理外（N18）；Node.js、Pingora、curl 没有连接模型；只做了请求方向，端口是单向的；PC v1.0 只证单向包含，反向包含（profile 的观察都是实现的观察）与观察投影的充分性未证，推不出安全观察等价；证据依赖图按证明文本核对，不是从证明项抽取；复现只检查到 R2，上游源码与抽取（R3）只登记 | [`pc.md`](pc.md) 第 PC10 节、[`pc-final.md`](pc-final.md) |

<!-- entry architecture-relations 6900 -->
| nginx 实现 → nginx Profile（PC） | 已证（有限观察迹包含，域为已提交请求 `Fwdable`；实现一侧是连接状态机 `CStep`；组件版不依赖后端） | `PCNginxComp.nginx_comp_conforms`、`PCNginxComp.nginx_any_backend`、`PCComp.chain_par_traces`、`PCComp.subst_both_on`、`PCCore.conforms_sim`、`PCCore.conforms_on_sim`、`PCCore.conforms_covers`、`PCCore.par_sim_l`、`PCCore.contract_conforms`、`PCChain.jstepl_iff`、`PCChain.model_frozen`、`PCNginx.csiml`、`PCNginx.nginx_conforms`、`PCNginx.nginx_frozen` | 只隐藏内核接收队列（`PCNginx.nginx_keeps`）；隐藏全部事件时符合性平凡（`PCCore.conforms_hide`）；终止与进展不迁移（`PCCore.conforms_not_live`）；见 [`pc.md`](pc.md) |
| HAProxy 连接模型 → 后端 Profile（PC） | 已证（有限观察迹包含，域为收到的写都 `qw_ok` 且未因缓冲区满放弃；实现一侧是手写连接模型 `HBStep`，决策步取 `hap_req`） | `PCHap.hap_backend_conforms`、`PCHap.hap_witness`、`PCComp.subst_both_on2`、`PCNginxHap.nginx_hap_conforms` | 只隐藏内核队列（`PCHap.hap_keeps`）；放弃没有 Profile 对应（`PCHap.hap_giveup_unmatched`）；见 [`pc.md`](pc.md) |
| 任意实现 → 连接模型 → Profile（PC-III） | 已证（四条局部义务充分；不是必要条件） | `PCEvid.evidence_sufficient`、`PCEvid.evidence_to_profile`、`PCEvid.evidence_par`、`PCEvid.evidence_contract`、`PCEvidNginx.ngx_impl_profile`、`PCEvidHap.hap_impl_profile`、`PCEvidNginx.nh_impl_profile` | 真实 C 的义务未完成；`PCEvid.evidence_not_necessary`；清单 `docs/pc-evidence.tsv` 由 `scripts/check-pc-evidence.py` 检查；见 [`pc.md`](pc.md) |
| nginx 调用方运行 → `c_req` → nginx Profile（PC-III-B1） | 已证（在五个局部合同下；只覆盖接受与请求行、Host 拒绝） | `PCNgxDecide.idec_graph`、`PCNgxDecide.ngx_idec_profile`、`CallerHandoff.unified_c_req`、`CallerCompose.line_c_req` | 受信块各一个合同；拒绝覆盖缺口；见 [`pc.md`](pc.md) |
| nginx 调用方判定 → 判定关系 → `c_req`（PC-III-B2） | 已证（在五个局部合同下；不含 chunked 错误与缓冲区上限） | `PCNgxCover.caller_cover`、`PCNgxCover.idecx_graph`、`PCNgxCover.caller_graph`、`PCNgxCover.ngx_caller_profile` | `PCNgxCover.caller_uncovered` 列出未覆盖情形；见 [`pc.md`](pc.md) |
| nginx 实现侧连接模型 → `CNStep` → nginx Profile（PC-III-B3） | 已证（`IStep` 是手写的分阶段模型；环境为已提交请求 `Fwdable` 且连接累计收到字节不超过 `MAXOFF - 9`；五个局部合同） | `PCNgxConn.ngx_conn_evidence`、`PCNgxConn.ngx_conn_profile`、`PCNgxConn.conn_obs`、`PCNgxConn.conn_internal`、`PCNgxConn.close_state`、`PCNgxConnRun.conn_witness` | C 到 `IStep` 未证；N5–N7 人工审查，N13 未处理；见 [`pc.md`](pc.md) |
| nginx 1.31.10 源码 → `IStep`（PC-III-B-FINAL） | 人工审查，不是机器证明（函数 ↔ 阶段 ↔ 构造子双向表，检查器核对结构、指纹与行号；7 处不一致登记为边界 N16–N18） | `implementations/nginx/pc-source/source-map.tsv`、`istep-basis.tsv`、`scripts/check-pc-source-map.py` | 条件性结论见 [`pc-nginx-audit.md`](pc-nginx-audit.md) PC90 |
| HAProxy 3.5.0 源码 → `HBStep`（PC-III-C1） | 人工审查，不是机器证明（同格式的双向表，38 行源码；H8 拆为函数合同与组合义务） | `implementations/haproxy/pc-source/source-map.tsv`、`scripts/check-pc-source-map.py --impl haproxy` | 补证方案见 [`pc-haproxy-audit.md`](pc-haproxy-audit.md) PC100 |
| HAProxy 分段调用 → `hap_req`；实现侧模型 `IStepH` → `HBStep` → 后端 Profile（PC-III-C2） | 已证（`IStepH` 是手写的分阶段模型，不以 `HBStep` 为前提；环境为收到的写 `qw_ok` 且未放弃） | `PCHapStage.stage_graph`、`PCHapStage.sinv_go`、`PCHapImpl.hap_stage_evidence`、`PCHapImpl.hap_stage_profile`、`PCHapImpl.ihap_witness_chunk`、`PCNgxHapStage.nh_stage_profile` | C 循环到 `IStepH` 是前提 H8j；H12、H8g、H8h1 open；见 [`pc-haproxy-audit.md`](pc-haproxy-audit.md) |
| 实现符合性方法（PC-IV-A） | 已证的是接口与实例（`PCEvidKit.Case`、`PCStaged.StagedContract`）；描述文件、依赖图与报告由脚本检查，不是证明 | `PCEvidKit.case_conforms`、`PCEvidKit.case_profile`、`PCStaged.staged_graph`、`PCHapStagedInst.hap_staged`、`PCCases.hap_case_profile`、`PCNgxHapStage.nh_stage_profile_dis`、`PCNgxHapStageRun.nh_stage_witness` | 自动化不提升证据等级；见 [`pc-method.md`](pc-method.md)、[`pc-report.md`](pc-report.md) |
| 实现符合性方法的可靠性审计（PC-IV-B） | 合成组件的符合性已证（`PCSynth` 是合成中继，不是 HTTP 实现）；证据表的闭包、显式前提、消去、见证与复现由脚本检查，不是证明 | `PCSynth.synth_evidence`、`PCSynth.synth_conforms`、`PCSynth.synth_case_conforms`、`PCSynth.synth_witness` | 前提检查读源码文本，不是 Rocq 类型检查；见 [`pc-method.md`](pc-method.md#pc-iv-b)、`scripts/pc-accept.sh` |
| PC 最终声明与 Profile 3.0 读法（PC-FINAL） | 已证（实现侧模型与组合的有序观察包含，单向；C 程序的声明仍有条件）；依赖按证明文本核对，不是从证明项抽取 | `PCFinal.pcf_ngx_p3`、`PCFinal.pcf_nh_p3`、`PCFinal.pcf_p3o45`、`P3PC.conforms_oobs` | 反向包含与观察充分性未证；与 MT 的接口见 [`pc-final.md`](pc-final.md) PC138 |
| nginx 按阶段的调用方判定 → `c_req`（PC-III-B2 收尾） | 已证（在五个局部合同下；含 chunked 错误；等待对应 `CMore`；chunked 等待与上限的观察未定） | `PCNgxFinal.idecy_graph`、`PCNgxFinal.caller_classify`、`PCNgxFinal.wait_sim`、`PCNgxFinal.chunked_err_at`、`PCNgxFinal.ngx_caller_profile2` | 控制流列全是按阶段的阅读（N8o1–N8o5）；`PCNgxFinal.limit_abs_close` 是条件性定理；见 [`pc.md`](pc.md) |

<!-- entry guide-concepts 6000 -->
| Profile 符合性 | `PCCore.FinTrace`、`PCCore.Conforms`、`PCCore.ConformsOn`、`PCCore.Keeps`、`PCChain.obs` | 实现的每条有限观察迹都是 Profile 的有限观察迹；观察映射可以把内部步投为空，但必须保留目标性质依赖的事件；带域的版本只看满足前提的运行 |
| 组件与端口 | `PCComp.PSync`、`PCComp.NStep`、`PCComp.BStep`、`PCComp.subst_both_on` | 组件之间只在端口上同步（发送与同一消息的接收）；一个组件的实现模拟它自己的 Profile，就能在任何组合里替换它 |
| 实现证据 | `PCEvid.Evidence`、`PCEvid.InitCorr`、`PCEvid.InternalPres`、`PCEvid.ObsStepSim`、`PCEvid.EnvBack` | 投影、事件标签、不变式与环境四样东西加四条局部义务，推出实现符合连接模型；最终的符合性是定理，不是义务 |

<!-- entry theorems-lines 3000 -->

## 32. Profile 符合性 PC（PC01–PC140）

见 [`pc.md`](pc.md)。不修改任何已有定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `PCCore.conforms_sim`、`PCCore.conforms_on_sim` | 保持观察的前向模拟推出有限观察迹包含 | 带域时域在步上向回封闭 |
| `PCCore.conforms_hide` | 隐藏全部事件时任何实现都符合 | Profile 有初态 |
| `PCCore.conforms_trans_vis` | 符合性跨两个观察映射传递 | 中间系统事件全部可见 |
| `PCCore.par_sim_l`、`PCCore.par_sim_r` | 同步并行组合中一侧组件可换成符合它的实现 | Profile 事件全部可见；同步条件写在 Profile 事件上 |
| `PCCore.conforms_covers`、`PCCore.conforms_safe_pf` | 符合性就是 PF 的覆盖，安全性质迁移 | — |
| `PCCore.fintrace_prefix` | 有限观察迹前缀封闭 | — |
| `PCCore.conforms_not_live`、`PCCore.conforms_diverge` | 进展不迁移；内部发散不被观察 | — |
| `PCCore.contract_conforms`、`PCCore.contract_crash` | 部分正确合同推出调用方符合；被调方可崩溃时不成立 | 调用方步关系对结果单调 |
| `PCChain.jstepl_iff` | 带标签的联合步与 `JStep` 迁移相同 | — |
| `PCChain.model_frozen` | 联合模型的观察迹满足关闭后不再读 | — |
| `PCNginx.nginx_conforms` | nginx 连接状态机的观察迹是联合模型的观察迹 | 已提交请求 `Fwdable`；`hostv` 非空 |
| `PCNginx.nginx_frozen` | nginx 的运行里关闭后不再读 | 同上 |
| `PCComp.chain_par_traces` | 联合 Profile 与 nginx、后端两个组件的组合观察迹相同 | — |
| `PCComp.subst_both_on` | 两侧组件同时换成各自的实现，组合仍符合 | 左侧在向回封闭的域上模拟；Profile 事件全部可见 |
| `PCNginxComp.nginx_comp_conforms` | nginx 组件单独符合 nginx 组件 Profile | 已提交请求 `Fwdable`；`hostv` 非空；不依赖后端 |
| `PCNginxComp.nginx_any_backend` | nginx 与任何模拟后端 Profile 的实现组合后符合联合 Profile | 同上 |
| `PCNginxComp.nginx_conforms_via_comp` | 整机 `CStep` 的符合性可经组件重新得到 | 同上 |
| `PCComp.subst_both_on2` | 两侧组件各在自己的域上替换，组合在两个域上符合 | 两个域都在步上向回封闭 |
| `PCHap.hap_backend_conforms` | HAProxy 连接模型符合后端 Profile `BStep hap_full_mr` | 收到的写都 `qw_ok`；未因缓冲区满放弃 |
| `PCHap.hap_witness` | HAProxy 连接模型有一次收两个请求、都提交的可达运行 | — |
| `PCNginxHap.nginx_hap_conforms` | nginx 与 HAProxy 两个连接模型的组合符合联合 Profile | nginx 已提交请求 `Fwdable`；`hostv` 非空；HAProxy 未放弃 |
| `PCEvid.evidence_sufficient` | 四条局部义务推出实现在环境上符合连接模型 | 环境沿步向回封闭 |
| `PCEvid.evidence_to_profile` | 再与连接模型对 Profile 的符合性组合，实现符合 Profile | 环境推出模型一侧的域 |
| `PCEvid.evidence_par` | 两份证据在并行组合下组合 | 实现的同步与独立由标签决定 |
| `PCEvid.evidence_contract` | 用模型函数证出的证据对包含于其图的被调关系成立 | 实现步对被调关系单调 |
| `PCEvid.evidence_not_necessary` | 存在符合模型却没有任何证据的实现 | — |
| `PCEvidNginx.nh_impl_profile` | 分别有 nginx、HAProxy 证据的两个实现并排运行，符合联合 Profile | 环境推出 `AllFwdableN` 与 `h_gave = false`；`hostv` 非空 |
| `PCNginxHapRun.nginx_hap_witness` | nginx 与 HAProxy 组合有一次两请求转发并提交、留在两侧域内的可达运行 | — |
| `PCNgxDecide.idec_graph` | nginx 调用方运行得到的每个判定都是 `c_req` 的判定 | 五个局部合同（Host、处理器、`process_request_header`、目标、保活） |
| `PCNgxDecide.ngx_idec_profile` | 用该判定关系的 nginx 连接模型符合 nginx 组件 Profile | 同上；已提交请求 `Fwdable`；`hostv` 非空 |
| `PCNgxCover.caller_graph` | nginx 调用方的每个被覆盖判定都等于 `c_req` 的判定 | 五个局部合同；不含 chunked 错误与缓冲区上限 |
| `PCNgxCover.caller_uncovered` | 不被覆盖的调用方判定恰为 chunked 请求体错误与缓冲区上限 | — |
| `PCNgxFinal.crejbody_vacuous` | 原 `CRejBody` 的前提不可满足：chunked 解析器的返回码只有 `NGX_OK` 与 `NGX_AGAIN`，拒绝是 `OInval` | — |
| `PCNgxFinal.chunked_err_at` | chunked 解析器某次调用拒绝时，不管读入、等待、部分取数据与缓冲区复用，`c_read_body` 在流上给出 `BErr` | 字节在 0–255；流长不超过 `MAXOFF - 9` |
| `PCNgxFinal.idecy_graph` | 加入请求体拒绝的扩展判定关系包含于 `graph c_req` | 五个局部合同 |
| `PCNgxFinal.caller_classify` | 每个按阶段的调用方判定：有输出的等于 `c_req`；行、头部、`Content-Length` 的等待与行、头部的上限所在的流上 `c_req` 等待；无输出的都是等待或上限 | 五个局部合同 |
| `PCNgxFinal.wait_sim` | `c_req` 等待时，nginx 连接模型没有转发或拒绝步 | — |
| `PCNgxFinal.limit_abs_close` | 缓冲区上限由一步关闭模拟 | 抽象条件 `LimitAsClose`（由 P3 决定） |
| `PCNgxFinal.ngx_caller_profile2` | 用按阶段调用方判定的 nginx 连接模型符合 nginx 组件 Profile | 五个局部合同；已提交请求 `Fwdable`；`hostv` 非空 |
| `PCNgxConn.conn_internal` | 实现侧连接模型的内部步（等待的调用、缓冲区搬移与复用、请求体分段取数据、阶段交接）保持投影与不变式 | — |
| `PCNgxConn.conn_obs` | 实现侧连接模型的每个带标签步都是 nginx 连接模型到投影后继的一步 | 五个局部合同；连接累计收到字节不超过 `MAXOFF - 9` |
| `PCNgxConn.close_state` | 实现侧的关闭（含缓冲区上限）到达 `NLClose` 的后继 | — |
| `PCNgxConn.ngx_conn_profile` | 实现侧连接模型符合 nginx 组件 Profile | 五个局部合同；已提交请求 `Fwdable`；连接累计收到字节不超过 `MAXOFF - 9`；`hostv` 非空 |
| `PCNgxConnRun.conn_witness` | 实现侧连接模型有一条从初态出发、满足环境的可达运行：POST 带请求体被转发，请求行在两次接收之间等待一次，keep-alive 的第二个请求被转发后关闭 | 局部合同取函数模型；`early` 恒假；`full` 恒假 |
| `PCHapStage.stage_graph` | HAProxy 分段调用的每个结论（结束、错误、等待）都是 `hap_req` 在已消费历史加缓冲区上的结论；消费的调用保持不变式 | 不变式 `SInv` |
| `PCHapStage.kcall_go` | chunked 请求体按段读与整段 `hap_chunked` 一致 | — |
| `PCHapImpl.hap_stage_evidence` | 分阶段的 HAProxy 实现侧连接模型对 `HBStep` 满足四条义务 | 放弃条件 `hfull` 是参数 |
| `PCHapImpl.hap_stage_profile` | 该模型符合后端 Profile | 收到的写都 `qw_ok`；未放弃 |
| `PCHapImpl.ihap_witness_chunk` | 该模型有一条 chunked 请求分五次投递、六次静默调用后提交的可达运行 | — |
| `PCNgxHapStage.nh_stage_profile` | nginx 与 HAProxy 两个实现侧连接模型并排符合联合 Profile | nginx 五个局部合同；两侧环境 |
| `PCNgxHapStage.nh_stage_profile_dis` | 同上，HAProxy 一侧只需从未放弃：写入合法在组合中消去 | nginx 五个局部合同；nginx 环境；HAProxy 未放弃 |
| `PCNgxHapStageRun.nh_stage_witness` | 两个实现侧连接模型并排有一条可达运行：两次同步转发，HAProxy 分段读完并提交两个请求，两侧环境成立 | 局部合同取函数模型 |
| `PCEvidKit.case_profile` | 任何打包成案例的实现，其证据与连接模型的符合性推出它符合 Profile | 环境推出模型一侧的域 |
| `PCStaged.staged_graph` | 满足三条局部义务的分段解析，任何一串调用的结论都是整体解析器在已消费加缓冲区上的结论 | `StagedContract` |
| `PCNgxConnRun.conn_witness_profile` | 该运行的投影是带相同标签的 `CNStep` 运行 | 同上 |
| `PCNgxCover.idec_acc11` | 一个 HTTP/1.1 请求经请求行、头部、处理器、`process_request_header`、无请求体与保活决定被转发 | 局部合同取函数模型 |
| `PCSynth.synth_evidence`、`PCSynth.synth_conforms` | 合成中继的实现侧模型对其连接模型满足四条义务，因此在环境上符合（PC125，方法接入测试，不是 HTTP 实现） | 收到的字节都小于 256；累计不超过 `max` |
| `PCSynth.synth_witness` | 合成中继有一条两次内部搬移、观察为一次接收一次送出的可达运行 | — |
| `PCFinal.pcf_ngx_p3`、`PCFinal.pcf_nh_p3` | nginx 实现侧模型、nginx 与 HAProxy 实现侧模型的组合，在环境上的有序观察包含于 nginx 组件 profile、联合 profile（Profile 3.0 读法，PC137，单向） | 与 `ngx_conn_profile`、`nh_stage_profile_dis` 相同 |
| `PCFinal.pcf_p3o45` | P3 的链实例 `P3NgxChain.conn_hap_p3` 的 HAProxy 证据前提由 `hap_stage_evidence_gave` 代入（关闭 P3-O45） | 同上；HAProxy 未放弃（`IGave`） |
