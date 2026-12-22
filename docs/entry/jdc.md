<!-- 候选理论比较 JD-C（第二阶段）：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1197 -->
- **JD-C-I：候选理论空间（JDC01–JDC10）。** 规定候选理论的组成与三层比较（信息、性质、系统知识），登记 T₀ =（Profile v3，SD 1.0）与两个独立假说。T₁ 只保留写方各报文的区间和读方各报文的起点与终点，在 D1 上对两个主要目标都充分；凡是把两方分开观察的充分候选，都必须确定读方的报文起点与终点，并在写入字节数已知时确定写方边界，所以 T₁ 接近下限，读方报文终点也不是 T₀ 独有的缺口。T₀ 与 T₁ 的信息在完整接口上不可比较，在 `Exact` 子域上 T₁ 严格更少。T₂ 用上下界表示不完整的知识，给出同样知识下最强的可靠三值判定；只有精化上界的候选不能可靠地判「能够发生」，除非上界中每个观察都违反。答案编码在信息序上最小，但不是两侧观察，因此被排除。三个候选都没有历史解释成绩，不排名。见 [`jd-c-v1.md`](jd-c-v1.md)。

<!-- entry results-proved 1302 -->
- JDC01–JDC10（JD-C-I）：候选比较关系；D1 上两侧观察的信息下界与 T₁ 的充分性；T₀ 与 T₁ 在两个域上的比较；T₂ 三值判定的可靠性与最优性；按共享字节的键组合两侧抽象的精确条件与反例。全部不含公理。

<!-- entry roadmap-done 1998 -->
| 候选理论比较 JD-C-I（JDC01–JDC10） | 完成：候选的组成与适配层登记，三层比较关系，七种退化情形，T₀、T₁、T₂ 的登记与比较，五项剩余义务；`make check-jdc` | [`jd-c-v1.md`](jd-c-v1.md) |

<!-- entry limitations-scope 3323 -->
- **候选理论 T₁、T₂（JD-C-I）**：是研究假说。没有组件描述语言，没有接到实现证明，没有历史解释成绩。T₁ 要求给出读方的报文终点，没有说明它怎样得到（CO-01）；信息下界只针对把写方与读方分开观察的候选。见 [`jd-c-v1.md`](jd-c-v1.md) 第 9、11 节。

<!-- entry architecture-relations 6967 -->
| T₀、T₁ 的观察 → 同一接口上的比较（JD-C-I） | 定理：`JCCompare.info_inc`、`JCCompare.targets_strict`、`JCCompare.info_lt`、`JCCompare.targets_eq` | `theories/JCOrder.v`、`theories/JCLocal.v`、`theories/JCBound.v`、`theories/JCCompare.v`、`evidence/jd/candidates/registry.json` | 解释能力上的比较未决（CO-04）；读方报文终点的来源（CO-01） |

<!-- entry guide-paths 8155 -->
4. [`jd-c-v1.md`](jd-c-v1.md)：JD-C-I 报告，多个候选理论的比较。第 0 节是结论，第 4 节是比较关系，第 5 节是退化情形，第 6、7 节是三个候选。定理在 `theories/JCOrder.v`、`theories/JCLocal.v`、`theories/JCBound.v`、`theories/JCCompare.v`。

<!-- entry theorems-lines 3312 -->

## 候选理论比较 JD-C-I（JDC01–JDC10）

见 [`jd-c-v1.md`](jd-c-v1.md)。研究域与目标沿用 JD-II-A，不修改任何冻结定义。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JCOrder.info_prop`、`JCOrder.prop_all_info`、`JCOrder.prop_not_info` | 信息更多则性质不弱；逆命题对全部性质成立，对固定的性质族不成立 | — |
| `JCOrder.answer_least`、`JCLocal.answers_not_local` | 答案是信息最少的充分观察；它不是两侧观察的配对 | 后者在 D1 上 |
| `JCLocal.t1_exact` | T₁ 的观察上，两个目标各有布尔判定函数 | — |
| `JCLocal.writer_bound`、`JCLocal.reader_bound`、`JCLocal.t1_least` | 充分的两侧观察必须确定写方边界（写入字节数已知时）与读方报文的起点、终点 | D1；两侧分开观察 |
| `JCLocal.no_finite_side`、`JCLocal.no_finite_reader` | 只取有限多个值的单侧观察不充分 | 分别对 Q-CROSS、Q-END |
| `JCCompare.info_inc`、`JCCompare.targets_strict` | T₀ 与 T₁ 信息不可比较；对两个目标 T₁ 严格更强 | `CReach` |
| `JCCompare.info_lt`、`JCCompare.targets_eq`、`JCCompare.t0_cross`、`JCCompare.t0_not_end` | T₁ 信息严格更少，观察都充分；T₀ 的判定对 Q-CROSS 正确，对 Q-END 不正确 | `Exact` |
| `JCBound.t2_sound`、`JCBound.t2_best`、`JCBound.open_forced` | 三值判定可靠且最强；未决时有两个相容的系统答案相反 | 系统落在上下界之间；观察充分 |
| `JCBound.upper_never_yes`、`JCBound.lower_never_no` | 只有上界的可靠规则不答「能发生」，只有下界的不答「不能发生」 | 前者要求上界中有不违反的观察 |
| `JCBound.join_over`、`JCBound.join_exact`、`JCBound.join_spurious` | 按键连接两侧抽象是过度近似；读方只通过键依赖字节时精确；忘掉字节时产生虚假违反 | `Keyed` |

<!-- entry results-main 1197 -->
- **JD-C-II：从独立机制事实到充分抽象（JD-F15、JDC11–JDC20）。** 给 T₁ 一个合成的组件描述语言：写方是一列分段，读方只接收字节，说明下一条报文多长、消费多少、是否关闭。由此组合出的总是 D1 的合法执行，T₁ 的观察是两份描述的函数；只知道消费多少则两个目标都推不出。判断一条执行与把组件正确组合之间有严格的信息差距：执行只需写方的报文边界，组合在全部合法读方上要求写方观察区分只在字节上不同的写方（可区分性，不是存储成本），写方本身加读方在每个输入上的起点与终点就够；读方只通过键读字节时，键加边界就够。答案不能写成一对单侧谓词的合取；事实来源、参数选择与评价数据的独立性仍未建立。JD-F15：T₂ 的最强性在允许的系统类包含两个极端系统时成立；要求系统非空且下界为空时不成立，改用 `judge_ne`。见 [`jd-c-ii-v1.md`](jd-c-ii-v1.md)。

<!-- entry results-proved 1302 -->
- JD-F15、JDC11–JDC20（JD-C-II）：组件描述到 T₁ 观察的推导；组合充分性的写方、读方下界与键的充分条件；答案不是一对单侧谓词的合取；T₂ 在非空系统类上的修正判定；观察不充分时可靠规则只能未决。全部不含公理。

<!-- entry roadmap-done 1998 -->
| JD-C-II（JD-F15、JDC11–JDC20） | 完成：候选的五层接口，机制事实的准入，合成组件语言，执行与组合的信息差距，T₂ 适用范围，独立性审计与可推导性矩阵；`make check-jdc` | [`jd-c-ii-v1.md`](jd-c-ii-v1.md) |

<!-- entry limitations-scope 3323 -->
- **组件描述（JD-C-II）**：组件语言是合成的，一个写方一个读方顺序读取，不表达长度字段与多字节定界符；真实组件能否这样描述未决（CO-01）。受限读方类上键加边界不是最粗的（`TDContext.dsl_not_coarsest`），定界字节位置是否必须完整保留未决（CO-06，部分解决）；组件合法的系统类上 T₂ 的最强性要逐类确认（CO-07）。见 [`jd-c-ii-v1.md`](jd-c-ii-v1.md) 第 11、12 节。

<!-- entry architecture-relations 6967 -->
| 组件描述 → T₁ 观察与组合（JD-C-II） | 定理：`JCComp.t1_derived`、`JCComp.comp_writer_bound`、`JCComp.comp_reader_bound`、`JCComp.keyed_comp` | `theories/JCComp.v`、`evidence/jd/candidates/registry.json` | 真实组件的描述（CO-01）；键的必要性（CO-06） |

<!-- entry guide-paths 8155 -->
5. [`jd-c-ii-v1.md`](jd-c-ii-v1.md)：JD-C-II 报告。第 0 节是结论，第 1 节是 T₂ 的适用范围，第 7 节是执行与组合的信息差距。定理在 `theories/JCComp.v` 与 `theories/JCBound.v`。

<!-- entry theorems-lines 3312 -->

## 从机制事实到充分抽象 JD-C-II（JD-F15、JDC11–JDC20）

见 [`jd-c-ii-v1.md`](jd-c-ii-v1.md)。组件语言是合成的。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JCComp.sys_legal`、`JCComp.t1_derived` | 组件描述组合出 D1 的合法执行；T₁ 的观察是两份描述的函数 | 写方分段非空；读方合法 |
| `JCComp.consumption_not_enough` | 只知道读方消费多少，两个目标都推不出 | — |
| `JCComp.comp_writer_bound` | 组合充分的写方观察在至少两条报文的写方上是单射（可区分性要求，不是存储成本） | Q-CROSS；全部合法读方 |
| `JCComp.comp_reader_bound` | 组合充分的读方观察确定每个输入上的起点与报文终点 | Q-END；没有报文结束在输入末尾 |
| `JCComp.all_keyed`、`JCComp.comp_gap` | 写方本身与读方的起点终点足够；只有边界不够 | — |
| `JCComp.keyed_comp`、`JCComp.dsl_keyed`、`JCComp.dsl_needs_delims` | 读方只通过键读字节时键与边界足够；合成语言的键是长度与定界字节位置；只有边界仍不够 | 读方类受限 |
| `JCComp.answer_not_rect` | 违反目标的系统不是一对单侧谓词的合取；不推出其他形式的独立性 | — |
| `JCBound.best_in`、`JCBound.best_nonempty`、`JCBound.empty_lo_gap`、`JCBound.class_matters` | T₂ 最强性的适用范围 | 系统类 |
| `JCBound.judge_ne_sound`、`JCBound.judge_ne_best` | 非空系统类上的修正判定可靠且最强 | 上界非空 |
| `JCComp.insufficient_unsound`、`JCComp.open_rule_sound`、`JCComp.merged_open`、`JCComp.t2_if2_unsound`、`JCComp.if2_open`、`JCComp.t2_t0_exact` | 观察不充分时 T₂ 形式的判定不可靠；总答未决的规则可靠，任何可靠规则在合并的观察上只能未决；T₀ 完整接口上如此，`Exact` 上 T₂ 可靠 | — |

<!-- entry results-main 1197 -->
- **JD-C-III：现实解释能力的准入审查（JDC21–JDC30）。** 冻结第一版候选评价接口与各层的数据依赖；规定机制事实的证据等级（规范、实现证明、独立观察、同源、假设）及各自能支持的界；给出 T₁ 组件描述忠实性的充分条件与受限必要条件：描述与真实读方在每个输入上报文起止相同；证据只给出一族可能系统时，下界取交、上界取并，T₂ 才可靠，取并作下界会错答「能发生」；审计 IV 成果对组件事实的支持与每个非通用参数的来源。准入矩阵的结论：T₀、T₁、T₂ 都还不能接受第一轮独立的现实评价。见 [`jd-c-iii-v1.md`](jd-c-iii-v1.md)。

<!-- entry results-proved 1302 -->
- JDC21–JDC30（JD-C-III）：T₁ 组件描述忠实性的充分与必要条件；证据给出可能系统族时上下界的可靠取法、错误取法与保守的代价。全部不含公理。

<!-- entry roadmap-done 1998 -->
| JD-C-III（JDC21–JDC30） | 完成：评价接口 `jdc-if/1`，证据等级，表示忠实性，IV 适用性，参数来源审计，组合证据要求，保守判断，与 EVAL-FINAL 对齐，解释能力准入矩阵（三个候选均未准入）；`make check-jdc` | [`jd-c-iii-v1.md`](jd-c-iii-v1.md) |

<!-- entry limitations-scope 3323 -->
- **现实解释准入（JD-C-III）**：三个候选都没有达到独立现实评价的准入条件；T₁ 没有真实组件的描述，合成语言表达不了按长度字段读的读方（CO-08）；证据等级是决策，不是定理。见 [`jd-c-iii-v1.md`](jd-c-iii-v1.md) 第 9、11 节。

<!-- entry architecture-relations 6967 -->
| 真实读方 → T₁ 描述的忠实性；证据 → T₂ 上下界（JD-C-III） | 定理：`JCReady.faithful_enough`、`JCReady.faithful_needed`、`JCReady.epist_sound` | `theories/JCReady.v`、`evidence/jd/candidates/registry.json` | 真实组件的描述与 IV 事实的接入（CO-08）；独立评价材料（CO-04） |

<!-- entry guide-paths 8155 -->
6. [`jd-c-iii-v1.md`](jd-c-iii-v1.md)：JD-C-III 报告。第 0 节是结论与消除了哪些假设，第 9 节是解释能力准入矩阵。定理在 `theories/JCReady.v`。

<!-- entry theorems-lines 3312 -->

## 现实解释能力的准入审查 JD-C-III（JDC21–JDC30）

见 [`jd-c-iii-v1.md`](jd-c-iii-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JCReady.faithful_enough`、`JCReady.faithful_needed` | 描述与真实读方报文起止相同，则 T₁ 的两个判定对每个写方都正确；Q-END 判定都正确则要求起止相同（受限必要性） | 后者：两份记录都没有报文结束在输入末尾 |
| `JCReady.epist_fits`、`JCReady.epist_sound` | 下界取可能系统的交、上界取并，每个可能系统都相容，T₂ 可靠 | 观察充分 |
| `JCReady.union_lo_unsound`、`JCReady.epist_gap`、`JCReady.gap_ne_yes`、`JCReady.family_finer` | 下界取并会错答「能发生」；取交时原始 `Says` 可能丢掉「能发生」，`judge_ne` 在该例答「能发生」；上下界本身比系统族粗，任何在上下界上可靠的规则都可能只能未决 | 例子 |

<!-- entry results-main 1197 -->
- **CO-08：把 nginx 接进 T₁。** T₁ 的读方语言新增任意流式读者的形式，能表达按 Content-Length 或 chunked 定界的读方。nginx 的请求解析总留下真后缀，所以 T₁ 对 nginx 模型的读取与 nginx 的读循环在同一处切分，T₁ 的两个判定对每个写方都等于在 nginx 模型上的判定。从 IStep 连接模型到这个模型有机器证明；C 程序到 IStep 只有人工审查，这是链条卡住的一步。nginx 不满足只记录定界字节位置的组合键，长度字段的字节必须保留。见 [`jd-c-co08-v1.md`](jd-c-co08-v1.md)。

<!-- entry results-proved 1302 -->
- CO-08：流式读者作为 T₁ 的读方描述；nginx 请求解析的后缀性质、切分一致与判定忠实；长度字段读方不满足定界字节键。全部不含公理。

<!-- entry roadmap-done 1998 -->
| CO-08：nginx 接进 T₁ | 完成到 IStep：语言扩充、切分一致、判定忠实、组合键反例；C 到 IStep 依赖 IV-II-C2；`make check-jdc` | [`jd-c-co08-v1.md`](jd-c-co08-v1.md) |

<!-- entry limitations-scope 3323 -->
- **nginx 作为 T₁ 的读方（CO-08）**：只到 IStep 连接模型为机器证明，C 程序到 IStep 是人工审查（N5、N6、N7、N13），二进制到 C 没有证明；只覆盖可转发的请求流；写方一侧没有组件事实（CO-09）。见 [`jd-c-co08-v1.md`](jd-c-co08-v1.md) 第 3、7 节。

<!-- entry architecture-relations 6967 -->
| nginx 读方 → T₁ 描述（CO-08） | 定理：`JCNgx.ngx_cuts`、`JCNgx.ngx_t1`、`JCNgx.ngx_close_same`、`JCNgx.ngx_needs_field` | `theories/JCNgx.v`、`evidence/jd/candidates/registry.json` | C 到 IStep（IV-II-C2）；写方事实（CO-09） |

<!-- entry guide-paths 8155 -->
7. [`jd-c-co08-v1.md`](jd-c-co08-v1.md)：CO-08 报告，nginx 接进 T₁。第 3 节是从 C 程序到 T₁ 的链条与卡住的一层。定理在 `theories/JCNgx.v`。

<!-- entry theorems-lines 3312 -->

## nginx 接进 T₁（CO-08）

见 [`jd-c-co08-v1.md`](jd-c-co08-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JCNgx.desc_valid`、`JCNgx.desc_cuts`、`JCNgx.run_cuts` | 流式读者读成 T₁ 的合法描述；剩余字节为真后缀时切分与 `mstream` 一致 | `Shrinks` |
| `JCNgx.ngx_req_sfx`、`JCNgx.ngx_shrinks`、`JCNgx.ngx_cuts` | nginx 请求解析留下真后缀，T₁ 对 nginx 模型的切分一致 | — |
| `JCNgx.ngx_t1`、`JCNgx.ngx_close_same` | T₁ 的两个判定等于 nginx 模型上的判定；IV 精化到的读者给出同一描述 | nginx 模型，不是 C 程序 |
| `JCNgx.ngx_needs_field` | nginx 不满足只记录定界字节位置的组合键 | 键不含 Content-Length 的两个数字 |

<!-- entry results-main 1197 -->
- **JD-C-IV：从实现模型适配走向独立组件抽象（JDC31–JDC40）。** T₁ 第一次从两侧的组件事实推出系统结论：nginx 转发的请求作为写方、nginx 解析模型作为读方，两个目标都不违反，与已有配对定理一致。任何与 nginx 报文起止一致的描述都必须区分只差 Content-Length 一位数字的输入；现有的 nginx 读方描述就是完整解析器的包装（176 个定义，合成读方 11 个）。T₁ 的读方类型只能按剩余字节决定，表达不了有状态的读方。忠实性弱于模拟。对 JDC40 五个问题：只有「是否减少最终判定所需信息」为是，其余未决，系于 CO-10。见 [`jd-c-iv-v1.md`](jd-c-iv-v1.md)。

<!-- entry results-proved 1302 -->
- JDC31–JDC40（JD-C-IV）：读方描述类型的表达边界；忠实与模拟的区别；描述 nginx 的信息下界；nginx 到 nginx 的 T₁ 系统结论；候选无关的组件事实接口。全部不含公理。

<!-- entry roadmap-done 1998 -->
| JD-C-IV（JDC31–JDC40） | 完成：复杂度分解与描述依赖的度量，独立描述要求与非退化准则，写方证据（CO-09 模型层），候选无关的事实接口，知识表示差距，五个问题的回答；`make check-jdc` | [`jd-c-iv-v1.md`](jd-c-iv-v1.md) |

<!-- entry limitations-scope 3323 -->
- **T₁ 的组件抽象（JD-C-IV）**：不依赖实现解析器的描述只在正常请求类上被证明与 nginx 模型一致（CO-10）；读方描述不能表达有状态的读方；写方到 socket 只有人工审查。见 [`jd-c-iv-v1.md`](jd-c-iv-v1.md) 第 9–11 节。

<!-- entry architecture-relations 6967 -->
| 候选无关的组件事实 → T₁ 适配（JD-C-IV） | 定理：`JCIndep.fwd_safe`、`JCIndep.t1_adapt_legal`、`JCIndep.faithful_reads_field` | `theories/JCIndep.v`、`evidence/jd/candidates/registry.json` | 独立的长度字段描述（CO-10）；写方 socket 写出 |

<!-- entry guide-paths 8155 -->
8. [`jd-c-iv-v1.md`](jd-c-iv-v1.md)：JD-C-IV 报告。第 0 节是结论，第 9 节是五个问题的回答。定理在 `theories/JCIndep.v`。

<!-- entry theorems-lines 3312 -->

## 从实现模型适配走向独立组件抽象 JD-C-IV（JDC31–JDC40）

见 [`jd-c-iv-v1.md`](jd-c-iv-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JCIndep.rdesc_not_universal` | 有合法读取记录不由任何读方描述产生；描述不能记住此前读过的内容 | — |
| `JCIndep.sim_faithful`、`JCIndep.faithful_not_sim` | 模拟蕴含忠实，反之不成立 | — |
| `JCIndep.faithful_reads_field` | 与 nginx 模型忠实的描述必须区分只差 Content-Length 一个数字的输入 | `lim = 100` |
| `JCIndep.fwd_safe` | nginx 转发的请求与 nginx 读方组成的系统两个目标都不违反 | `qw_ok_dev`；序列化非空 |
| `JCIndep.t1_adapt_legal` | 候选无关的读方、写方事实经 T₁ 适配总得到合法执行 | — |

<!-- entry results-main 1197 -->
- **CO-10：不依赖 nginx 解析器的长度字段读方。** 只按 RFC 9112 报文长度规则写成的读方，在任意条正常请求组成的流上与 nginx 模型的读取记录完全相同，所以 T₁ 的两个判定也相同，写方分段任意；不以 nginx 接受为前提。读方依赖 25 个定义，nginx 解析模型的描述是 176 个，但两者适用域不同，这只说明描述规模能缩小。这说明 T₁ 的组件描述的定义可以独立于实现；研究域的选择并不独立（JD-C-V）；但正常请求上本来就没有分歧，分歧所在的输入见 CO-11。见 [`jd-c-co10-v1.md`](jd-c-co10-v1.md)。

<!-- entry results-proved 1302 -->
- CO-10：nginx 解析模型接受每条正常请求并在预期处结束；规范读方与它在正常请求流上记录一致、T₁ 判定一致；类外不一致的见证。全部不含公理。

<!-- entry roadmap-done 1998 -->
| CO-10：独立的长度字段读方 | 完成，限正常请求类；五个问题中第 2、4 问有条件肯定，第 3 问仍未决；下一步 CO-11；`make check-jdc` | [`jd-c-co10-v1.md`](jd-c-co10-v1.md) |

<!-- entry limitations-scope 3323 -->
- **独立的长度字段读方（CO-10）**：只在正常请求类上与 nginx 模型一致；不读 chunked；单独的 LF 见 CO-11；一致性针对模型，不是 C 程序。见 [`jd-c-co10-v1.md`](jd-c-co10-v1.md) 第 2、7 节。

<!-- entry architecture-relations 6967 -->
| RFC 长度字段读方 → nginx 模型（CO-10） | 定理：`JCLen.len_normal`、`JCLenNgx.ngx_normal`、`JCLenNgx.len_agrees`、`JCLenNgx.len_t1` | `theories/JCLen.v`、`theories/JCLenNgx.v`、`evidence/jd/candidates/registry.json` | 正常请求类之外的偏差（CO-11） |

<!-- entry guide-paths 8155 -->
9. [`jd-c-co10-v1.md`](jd-c-co10-v1.md)：CO-10 报告，不依赖 nginx 解析器的读方。第 2 节是正常请求类，第 5 节更新五个问题的回答。定理在 `theories/JCLen.v`、`theories/JCLenNgx.v`。

<!-- entry theorems-lines 3312 -->

## 不依赖 nginx 解析器的长度字段读方（CO-10）

见 [`jd-c-co10-v1.md`](jd-c-co10-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JCLen.len_valid`、`JCLen.len_normal`、`JCLen.len_run` | 规范读方是合法描述，在正常请求的末尾结束，在流上逐条切分 | 后两条：`Normal` |
| `JCLenNgx.ngx_normal` | nginx 解析模型接受每条正常请求，返回预期的内容与剩余字节 | `Normal` |
| `JCLenNgx.len_agrees`、`JCLenNgx.len_t1` | 两者的读取记录相同，T₁ 的两个判定相同，写方分段任意 | 正常请求流；nginx 不提前应答并关闭 |
| `JCLenNgx.normal_safe`、`JCLenNgx.split_end` | 写方按请求分段则两个目标都不违反；把两条当成一条则违反 Q-END | `Normal`；后者为例子 |
| `JCLenNgx.len_spec` | RFC 接收关系接受正常请求时，结束位置与规范读方相同 | `ngx_agree_profile` |
| `JCLenNgx.len_not_faithful`、`JCLenNgx.len_no_chunked` | 正常请求类之外两者不一致 | 例子 |

<!-- entry results-main 1197 -->
- **CO-11（第一部分）：单独的 LF 作为有独立来源的读方参数。** 单独的 LF 有三种 RFC 允许的读法：当行尾（RFC 9112 §2.2），拒绝，或换成空格（RFC 9110 §5.5）。CO-10 的读方加上这个参数后，三种读法在正常请求上结果相同；nginx 模型对应「当行尾」，并在每行可用 CRLF 或单独 LF 结尾的请求流上与读方记录一致。三种读法在同一条请求上切分不同：按「当行尾」定界、原样转发的写方，配「换成空格」的读方，T₁ 判出 Q-END 违反。这是 T₁ 第一次用两份都有独立来源的描述判出违反；但仓库里没有取「换成空格」的实现，nginx 作为前端也不原样转发，所以只是模型内的线索。见 [`jd-c-co11-v1.md`](jd-c-co11-v1.md)。

<!-- entry results-proved 1302 -->
- CO-11：单独 LF 的三种读法作为读方参数；在正常请求上不起作用；nginx 模型对应「当行尾」并在每行任意行尾的请求流上一致；三种读法切分不同，原样转发的写方配「换成空格」的读方违反 Q-END。全部不含公理。

<!-- entry roadmap-done 1998 -->
| CO-11（第一部分）：单独的 LF | 完成并停止：参数 PA-08 的三个取值出自 RFC；nginx 模型取「当行尾」；模型内的 Q-END 见证；不改变准入状态；chunked 不做，后续设计已转交 TD；`make check-jdc` | [`jd-c-co11-v1.md`](jd-c-co11-v1.md) |

<!-- entry limitations-scope 3323 -->
- **单独 LF 的读方参数（CO-11）**：只在模型内；没有取「换成空格」的已知实现，原样转发的写方也没有对应实现，所以 Q-END 见证不是已知的现实分歧；chunked 未做。见 [`jd-c-co11-v1.md`](jd-c-co11-v1.md) 第 0、7 节。

<!-- entry architecture-relations 6967 -->
| RFC 的单独 LF 读法 → T₁ 读方参数 → nginx 模型（CO-11） | 定理：`JCLf.lf_normal`、`JCLf.ngx_lnormal`、`JCLf.lf_agrees`、`JCLf.lf_pair` | `theories/JCLf.v`、`evidence/jd/candidates/registry.json` | 各实现取哪个值（IV 一侧的证据）；chunked |

<!-- entry guide-paths 8155 -->
10. [`jd-c-co11-v1.md`](jd-c-co11-v1.md)：CO-11 报告，单独的 LF 作为读方参数。第 1 节是参数的来源，第 4 节是见证。定理在 `theories/JCLf.v`。

<!-- entry theorems-lines 3312 -->

## 单独的 LF 作为读方参数（CO-11）

见 [`jd-c-co11-v1.md`](jd-c-co11-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JCLf.lf_valid`、`JCLf.lf_normal` | 三种读法都是合法描述，在 CO-10 的正常请求上结果相同 | 后者：`Normal` |
| `JCLf.lf_end_normal`、`JCLf.ngx_lnormal` | 「当行尾」与 nginx 模型都在每行任意行尾的正常请求末尾结束 | `LNormal` |
| `JCLf.lf_agrees`、`JCLf.lf_t1` | 流上记录相同，T₁ 判定相同，写方分段任意 | `LNormal`；nginx 不提前应答并关闭 |
| `JCLf.lf_modes`、`JCLf.lf_not_faithful` | 三种读法在同一请求上切分不同；只有「当行尾」可能与 nginx 模型忠实 | 例子 |
| `JCLf.lf_pair` | 按「当行尾」定界原样转发的写方，配「换成空格」的读方违反 Q-END；配另两种都不违反 | 例子，模型内 |

<!-- entry results-main 1197 -->
- **JD-C-V：候选理论的统一比较与评价契约（JDC-F10–F14、JDC41–JDC50）。** 发布第一版候选评价契约 `jdc-contract/1`：新候选最少给出十个字段（组件描述、观察、组合、安全定义、研究域与适用域、参数来源、六维复杂度、解释接口、五类独立性、已知限制），不要求沿用 T₀、T₁、T₂ 的类型。逐维度比较的规则有两条机器证明：「证据不足」以外的结论不因补充证据而改变；「证据不足」不能算作任何一方的缺陷。T₁ 的无状态描述连起止观察也不能一般表示。CO-10 的研究域 14 项限制中 9 项是看着 nginx 选的，定义独立不等于域选择独立。三个候选按契约试登记，没有排名。见 [`jd-c-v-v1.md`](jd-c-v-v1.md)、[`jdc-contract-v1.md`](jdc-contract-v1.md)。

<!-- entry results-proved 1302 -->
- JD-C-V：无状态读方描述不能一般表示起止观察；候选逐维度比较时结论的稳定性，证据不足的两种补全与不计为缺陷。全部不含公理。

<!-- entry roadmap-done 1998 -->
| JD-C-V（JDC-F10–F14、JDC41–JDC50） | 完成：评审修订，研究域与限制来源登记，表达限制分项，准入对象分开，候选评价契约第一版与试登记；JDC 进入等待候选提交；`make check-jdc` | [`jd-c-v-v1.md`](jd-c-v-v1.md) |

<!-- entry limitations-scope 3323 -->
- **候选评价契约（JD-C-V）**：契约本身是决策，机器证明只覆盖比较规则的两条性质；试登记多数维度为 OPEN；研究域限制的来源分类是人工判断；`rdesc` 对两个目标判定的可表示性未决（CO-15）。见 [`jd-c-v-v1.md`](jd-c-v-v1.md) 第 11、12 节。

<!-- entry architecture-relations 6967 -->
| 候选提交 → 统一比较（JD-C-V） | 定理：`JCContract.verdict_stable`、`JCContract.insufficient_open`、`JCContract.insufficient_not_defect`、`JCContract.marks_not_universal` | `theories/JCContract.v`、`docs/jdc-contract-v1.md`、`evidence/jd/candidates/registry.json` | 解释能力评价材料（CO-04）；同域规模比较（CO-13） |

<!-- entry guide-paths 8155 -->
11. [`jd-c-v-v1.md`](jd-c-v-v1.md)：JD-C-V 报告，候选的统一比较。第 2 节是研究域限制的来源，第 6 节是比较关系。提交新候选看 [`jdc-contract-v1.md`](jdc-contract-v1.md)。定理在 `theories/JCContract.v`。

<!-- entry theorems-lines 3312 -->

## 候选理论的统一比较 JD-C-V（JDC-F10–F14、JDC41–JDC50）

见 [`jd-c-v-v1.md`](jd-c-v-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JCContract.marks_not_universal` | 有合法读方，它的报文起止不等于任何无状态描述的起止 | — |
| `JCContract.verdict_stable` | 逐维度比较的结论不是「证据不足」时，任何补全证据的方式都给出同一结论 | — |
| `JCContract.insufficient_open`、`JCContract.insufficient_not_defect` | 「证据不足」有两种补全给出不同结论；对每一方都有补全使它不处于严格劣势 | — |

<!-- entry results-main 1197 -->
- **JDC-FINAL：评价契约的最后一轮修订与冻结（JDC-F15–F20）。** 契约修订为 `jdc-contract/1.1` 并冻结。比较结果分成关系（STRICT_A、STRICT_B、EQUAL、INCOMPARABLE、INSUFFICIENT）与适用范围（GLOBAL、SUBDOMAIN、CONDITIONAL）两部分，抽象层次不同的两方登记为 NOT_COMPARABLE。证据不足的含义改正并有新证明：已经优于对方的维度，任何补全都不会让对方严格占优。稳定性定理只保护补全证据，修订证据、候选或规则都可能改变结论。系统级候选、非组件式候选（C1、C3 可不适用）与联合观察按 TD 的四条接口建议进入同一流程。登记校验按集合核对并有回归测试。CO-06 部分解决：键加边界不是最粗的，定界字节位置是否必须保留未决。本轮没有解除阻碍现实解释的假设；JDC 进入等待候选提交。见 [`jdc-final-v1.md`](jdc-final-v1.md)。

<!-- entry results-proved 1302 -->
- JDC-FINAL：证据不足时已有的优势不会因补全而失去；EQUAL 恰为全部维度已知且相同；修订已知证据或增加维度可以改变结论。全部不含公理。

<!-- entry roadmap-done 1998 -->
| JDC-FINAL（JDC-F15–F20） | 完成：证据不足的表述，关系与适用范围分开，登记校验与回归测试，证据变化分类，数学比较与研究优先级分开，TD 接口 TI-01 至 TI-04；CO-06 部分解决；契约 `jdc-contract/1.1` 冻结，JDC 等待候选提交；`make check-jdc` | [`jdc-final-v1.md`](jdc-final-v1.md) |

<!-- entry limitations-scope 3323 -->
- **冻结的评价契约（JDC-FINAL）**：机器证明只覆盖逐维度比较规则的性质，不覆盖字段要求与决策规则；校验只核对登记的形式；证据补全是比较向量上的逻辑可能性，没有证明对应可实现的候选；CO-04、CO-08、CO-12 至 CO-16 保留。见 [`jdc-final-v1.md`](jdc-final-v1.md) 第 8、9 节。

<!-- entry architecture-relations 6967 -->
| 证据变化 → 比较结论（JDC-FINAL） | 定理：`JCContract.insufficient_one_sided`、`JCContract.equal_iff`、`JCContract.revision_unprotected` | `theories/JCContract.v`、`docs/jdc-contract-v1.md`、`evidence/jd/candidates/registry.json` | 新候选的提交（TD）；TQ-5 联合观察的准入（TD-F08） |

<!-- entry guide-paths 8155 -->
12. [`jdc-final-v1.md`](jdc-final-v1.md)：JDC-FINAL 报告，契约的最后一轮修订与冻结。第 2 节是关系与适用范围，第 4 节是证据变化，第 7 节是 CO-06。提交新候选看 [`jdc-contract-v1.md`](jdc-contract-v1.md)。

<!-- entry theorems-lines 3312 -->

## 评价契约的修订与冻结 JDC-FINAL（JDC-F15–F20）

见 [`jdc-final-v1.md`](jdc-final-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JCContract.insufficient_one_sided`、`JCContract.one_sided_example` | 一方已有优于对方的维度时，任何补全都不让对方严格占优 | — |
| `JCContract.equal_iff` | 结论为 EQUAL 当且仅当每个维度都已知且相同 | — |
| `JCContract.revision_unprotected` | 推翻已知维度或增加维度会改变已判出的结论；增加维度不是补全 | 例子 |

<!-- entry results-main 1197 -->
- **JDC 闭合与联合观察的准入判定（TD-F08）。** JDC-FINAL 验收通过，JDC 正式闭合。首次正式候选比较前的四项入口条件已登记（预登记维度集合等），现在不实现。TD-II-B 的联合观察作为整体不通过非循环性准入：它恰好是两个答案加上剩余部分，包含答案本身；整体最小性与解释独立性未成立。剩余部分（尚未读到的报文长度与位置）不需要标志就能续算，有条件地作为观察成分准入；两个标志是逐步计算的答案，不计为抽象能力。CO-06：合成语言上定界字节位置不必完整保留（TD24）。见 [`jdc-closure-v1.md`](jdc-closure-v1.md)。

<!-- entry results-proved 1302 -->
- JDC 闭合（TD-F08）：联合观察等于答案加剩余部分；剩余部分单独续算；标志是在剩余部分上逐步检查目标条件。全部不含公理。

<!-- entry roadmap-done 1998 -->
| JDC 闭合与 TD-F08 | 完成：闭合与冻结登记；首次正式比较的入口条件 FE-1 至 FE-4（未实现）；联合观察整体不通过准入，剩余部分有条件准入；CO-06 更新；`make check-jdc` | [`jdc-closure-v1.md`](jdc-closure-v1.md) |

<!-- entry limitations-scope 3323 -->
- **联合观察的准入（TD-F08）**：判定是决策，机器证明只给出分解；只针对 `TDJoint.joint`；首次正式比较的入口条件 FE-1 至 FE-4 尚未实现。见 [`jdc-closure-v1.md`](jdc-closure-v1.md) 第 2、5 节。

<!-- entry architecture-relations 6967 -->
| 联合观察 → 答案与剩余部分（TD-F08） | 定理：`JCAdmit.joint_split`、`JCAdmit.rest_ext`、`JCAdmit.flags_ext` | `theories/JCAdmit.v`、`evidence/jd/candidates/registry.json` | 不分两侧观察的一般准入条件（CO-05） |

<!-- entry guide-paths 8155 -->
13. [`jdc-closure-v1.md`](jdc-closure-v1.md)：JDC 闭合登记与联合观察的准入判定。第 3 节是 TD-F08，第 4 节是 CO-06。定理在 `theories/JCAdmit.v`。

<!-- entry theorems-lines 3312 -->

## 联合观察的准入判定（TD-F08）

见 [`jdc-closure-v1.md`](jdc-closure-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `JCAdmit.joint_split` | 联合观察等于两个答案加剩余部分 | 合法执行 |
| `JCAdmit.rest_ext` | 剩余部分不用标志即可续算 | — |
| `JCAdmit.flags_ext` | 标志是在旧剩余部分上逐步检查两个目标条件 | — |
