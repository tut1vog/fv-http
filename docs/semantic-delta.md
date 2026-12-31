# 语义差分：以标准语义为基准的研究架构

> 状态：2026-12-28 用户评审通过。 $\oplus$ 的可行性由[差分试点 IV-XI](iv-xi.md) 检验，用户裁决：技术上记为 A（限静止状态），处置按 B：保留架构，不主张证明更省。本文是架构说明，没有新增定理，也没有修改任何已有的定义、定理或冻结清单。

**决定。** 具体实现不再要求先映射到一个公共的 Profile 参数空间，而是写成它与 HTTP 标准语义的差异。Profile 降为可选的抽象：先有几个实现的差异，再看其中有没有值得提取的公共参数。

```math
\text{原来：}\ \mathrm{Profile}:I\to P
\qquad\qquad
\text{现在：}\ \mathrm{Sem}(I)\preceq H\oplus\Delta_I
```

**研究线的归属。** 现在分为 SK、DELTA 与 FS 三条支线，见[研究重点](research-goals.md#研究重点)。下文的 HS、IV、SD-II 等指已有研究线及其编号，归属按该处的对照表确定。新增差分语义的验收项目见[首次交付](research-goals.md#差分语义的首次交付)。

$H$ 是标准语义（HF 与 HF-X）， $\Delta_I$ 是实现 $I$ 的差异。 $\oplus$ 目前只是建模思路，[下文](#要成为严格定义还缺什么)说明它离严格定义还差什么。以后研究额外配置时，在 $H\oplus\Delta_I$ 上再加配置差分 $\Delta_C$ ，见[三层语义](architecture.md#layers)。

## 依据：现有成果依赖 Profile 吗

仓库里“Profile”指两种不同的东西，核对时必须分开：

| 名称 | 是什么 | 新架构中的位置 |
| --- | --- | --- |
| `Spec.Profile`、`RProfile` | RFC 允许接收方自行决定的选项，例如是否接受单个 LF、是否接受重复而相同的 `Content-Length` | **保留。** 它就是分帧这一层的合法选择 R，属于标准语义 |
| Profile v1、v2、v3 | 描述任意实现行为的公共抽象，以及建在上面的组合与判定 | 降为可选 |

因此“不依赖 Profile”只对第二种成立。HF、REF 与 IV-X 都使用第一种，例如 REF 的服务端读取参数 `RefCore.reader` 与 `lenient_req` 只差一项。

### 文件依赖

下表统计每条线的 Rocq 文件中，有多少个直接或间接加载了 Profile v1、v2、v3 的核心文件（`ProfileV1`、`ProfileV2`、`P3*`）。加载不等于证明用到，见下一节。

| 研究线 | 加载的文件数 / 文件总数 |
| --- | --- |
| HF、HF-X、REF | 0/338、0/51、0/131 |
| HS、RS、RT、SD-TR | 0/134、0/22、0/19、0/8 |
| SD 1.0、HCC v1 与 HCC-X | 0/46、0/58 |
| ES、DA、IL、IP、PS、INV、PF | 全部为 0 |
| IV 请求内容对应（`implementations/conformance`） | 0/6 |
| IV 连接与两跳（`implementations/lifecycle`） | **115/145** |
| IV 的 nginx 桥接（`implementations/nginx/bridge`） | 15/100 |
| MT、TD、TD-Σ、JD | 10/42、10/11、7/12、12/18 |
| PES、SC | 24/27、9/10 |

HF-X、HS、RS、RT、SD 的一些文件会加载 `ApacheProfile`、`GoProfile` 等单个软件的模型文件，原因是早期的公共引理文件（`NonVacuous`、`InferenceValidation`）引用了它们。

### 证明依赖

对下列主要定理，用 Rocq 的 `Print All Dependencies` 列出内核从证明中到达的全部常量，再查其中有没有 Profile v1–v3、MT、TD、JD、PC、PES、SC 的内容。

| 定理 | 到达的常量 | 其中属于上述候选理论的 |
| --- | --- | --- |
| IV-X 两跳总定理 `HccTwoFinal.two_hop_final`、`HccTwoFinal.chain_of_hops` | 11156 | 只有 `PCHapStage` 与 `PCNgxDecide` 两个文件，见下 |
| HAProxy 转发义务 `HapRules.forward_iff` | 441 | 无 |
| REF 符合性 `RefHFConforms.ref_conforms` | 5039 | 无 |
| RS 裁决 `RSFaithful.faithful_exact` | 2497 | 无 |
| RT 裁决 `RTOver.safe_exactly` | 2677 | 无 |
| SD-TR 双向定理 `TRRun.walk_exactly` | 2167 | 无 |
| HS 协议安全性 `HSProto.hs_proto_no` | 943 | 无 |
| HS 双请求流水线 `HSXPipe.two_xf_safe` | 549 | 无 |
| 对照：`MTHttp.h1_not_expressive` | 339 | 有（MT、PC 共 8 个文件），说明这种查法能查出依赖 |

`PCHapStage` 与 `PCNgxDecide` 虽然放在 PC 线的文件里，IV-X 用到的却是 HAProxy 的分阶段解析函数、nginx 的决策关系及其局部合同，也就是实现模型本身。这两个文件都不加载 Profile v1–v3。在基线提交上，IV 连接与两跳的 115 个文件虽然加载了 Profile v3，IV-X 的证明并没有用到它：加载来自 `HapMany` 引用 `SFOrigin`，再经 `SCChar`、`TSCand`、`JDCarrier`、`MTHttp` 到 `P3Core`。这条加载路径现已拆除：`HapMany`、`LifeHS`、`ConnHS`、`SFDiscard` 只用到区间重叠的判断 `ovl`，它移到了 `theories/Overlap.v`；`RespHead` 用到的 `Content-Length` 读数引理移到了 `theories/NgxLength.v`，不再经 `JCLen`、`JCLenNgx` 加载联合差异线。IV 的连接与两跳文件因此不再加载 Profile v3、MT、JD、TD-Σ 或 SC 的文件。

**方法与限制。** 基线是提交 `85f8215`，Rocq 9.3。对每个定理执行下面的命令，再按常量所在的文件归类；同时在打印出的类型中查找这些文件的名字，结果相同。它只说明证明用到了什么，不说明研究思路从哪里来。

```coq
From IVLife Require HccTwoFinal.
Set Printing Fully Qualified.
Print All Dependencies IVLife.HccTwoFinal.two_hop_final.
```

### 对原判断的核对

| 判断 | 核对结果 |
| --- | --- |
| REF 不经过 Profile v3 就能对应 HF | 成立。但 `RefHFConforms.ref_conforms` 是 HF 适用义务中**已证的部分**，不是完整符合性 |
| IV-X 完成了实现组合的安全证明，不依赖通用 Profile | 成立，证明中没有 Profile v1–v3。但它不是从命题 A 推出的，而是直接对两个函数模型的联合执行证明；范围是指定的 HTTP/1.1 执行域，不是一般的 HAProxy 与 nginx 部署 |
| HF-X 的事件可以作协议与实现之间的公共接口 | **具备条件，尚未统一。** REF 与 RT 的执行已另有到 HF-X 历史的对应（`HXRef.joint_history`、`HXRefH2.closed_execution`、`HXRtAbort.cut_history`）；具体软件的模型还没有，IV-X、RS、RT 的主定理也都不引用 HF-X |
| RS 把实现合规性与安全性质连了起来 | 成立，范围是 REF 的封闭系统：两端都是 REF 程序，不是任意实现 |
| 不立即重启 TD | 与现状一致。TD 在 [C1 评价](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/td-sigma-l2-iii-a.md)后已暂停，那次评价的 26 个单位中没有一个能实例化 |

### HF-X 的定位

用户在 HF-X 总验收（2026-12-28）中裁决：HF-X 具备成为公共执行语义接口的条件，但还没有与所有实现模型建立对应。HF-X 在收尾整改后冻结，后续分工是：

| 事项 | 归属 |
| --- | --- |
| 真实实现是否符合 HF-X 的端点义务（HFX-O6） | IV |
| 跨代理的响应归属（HFX-O7） | HS、SD-II、SD-TR |
| REF 执行到 HF-X 的逐事件投影（HFX-O4） | 暂缓 |

第一个实现对应由[差分试点 IV-XI](iv-xi.md) 给出，限于静止状态；它发现投影缺少读取进度（IV-O422）。如果试点发现接口缺少必要能力，再按具体需要恢复 HF-X 的维护。

## 三类差异

```math
H_I=\mathrm{Refine}(H,R_I)\oplus D_I\oplus E_I
```

| 类别 | 含义 | 对安全证明的作用 |
| --- | --- | --- |
| 选择 R | 标准允许多种做法，实现固定了其中一种 | 只减少行为，不增加行为 |
| 偏离 D | 实现有标准不允许的行为 | 协议层的安全结论不能直接沿用，需要另外证明 |
| 扩展 E | 标准没有规定的内部行为：调度、缓冲、转发关联、连接管理 | 本身不违规，但端到端结论通常要用到它 |

**这种划分的主要价值在证明复用。** 设命题 A 对执行域中的每条执行成立。如果一个组合里所有组件的 D 都为空，E 只涉及内部状态，而且组合后的每条执行都给出标准语义某条执行的同一份安全观察，那么命题 C 由命题 A 直接推出。需要单独证明的只剩下偏离部分。这是论证思路，不是已有定理；其中“同一份安全观察”这一条正是现在缺少的。

两点限制：

- 能这样继承的只有“没有违反”。“通信已经完成”要求某些事情发生，行为减少时不会自动保持。
- 如果把整个实现都写进 $\Delta_I$，命题 B 总能成立，却没有用处。所以每份差分都要说明哪些部分沿用了 $H$，哪些被替换。

### 实例：HAProxy 与 nginx 的函数模型

下表把已有定理按 R、D、E 归类。归类是人工的，对象是 HAProxy 3.5.0 与 nginx 1.31.10 的**函数模型**，不是对真实部署的结论。

| 类别 | 行为 | 依据 |
| --- | --- | --- |
| R | HAProxy 在文本允许保持连接时，仍可自行关闭后端连接 | `HapToNgxHFWit.silent_close` |
| R | HAProxy 按配置删除名字含下划线的字段（RFC 9110 §5.1 允许按配置屏蔽） | `HapRules.rule_fields` |
| D | HAProxy 转发请求时不加 `Via` | `HapRules.rule_via`、`HapRules.never_forwarded` |
| D | HAProxy 不检查也不更新 TRACE、OPTIONS 的 `Max-Forwards` | `HapRules.rule_max` |
| D | HAProxy 保留 `Connection` 点名的字段 | `HapRules.rule_named`、`HapRules.rule_keep_alive` |
| D | 请求先写 `close`、后写 `keep-alive` 时，nginx 继续读取下一个请求 | `HFWit.dev_kept_open` |
| D | 请求在流建立之前被拒绝时，HAProxy 对 `HEAD` 也写出带正文的错误响应（IV-F43，[HP11](delta-i.md)） | `DeltaOwnWit.head_refused`；写法来自阅读源码 |
| E | HAProxy 后端连接的附着、写入、发送、分离与复用 | `HapBack.bstep` |
| E | HAProxy 边接收正文边转发 | `HapFeed.sstep`（前提 IV-O414） |
| E | 哪条后端消息由哪个客户端请求生成 | `HccTwoFinal.two_hop_final` 的 `Recorded` |

HAProxy 转发一项的核对最完整：HF 的 18 项转发义务中，10 项已证，3 项有条件，4 项有差异，1 项不在执行域内（[IV-IX-B](iv-ix-b.md)）。上表的前三条 D 是 4 项差异中的三项；第四项是 `Host` 被 `Connection` 点名时仍保留，它只在输入本身已违规时出现。

**从这个实例可以看到三件事。**

1. **偏离标准不等于不安全。** nginx 的那条偏离执行在 SD 1.0 下没有走私，同时没有一条非代理的 HF 服务器运行与它对应（`SafeWit.dev_safe`）。所以 D 只表示“协议定理用不上”，不表示有漏洞。
2. **偏离是否要紧，取决于问的是哪项性质。** 缺少 `Via` 影响循环检测，不改变消息边界。
3. **E 不能省略。** 对调代理的转发记录，每条连接上的字节都不变，两跳各自仍判安全，整链却变为违反（`HccTwoFinal.hops_not_chain`）。只写协议规则，表达不了这条信息。

### 要成为严格定义还缺什么

| 缺口 | 现状 |
| --- | --- |
| **共同的执行描述。** 标准语义与实现要用同一套状态与事件 | IV-X 的执行 `HccTwoSeen.trun` 与 HF 的代理执行 `HFProxyRun.PRun`、HF-X 的 `HFXProxy.PRun` 是各自独立的定义。IV-X 的安全观察把来源标为 `External`，没有接到 HF 的执行 |
| **“替换”的含义。** R 要去掉行为，E 要增加状态，D 要先去掉一条规则再换上另一条 | HF 的规则没有可供单独替换的编号。`HFProxy.FwdReq` 是带 18 个字段的记录，可以逐项替换，是最接近的例子，但只覆盖请求转发 |
| **安全观察的保留。** 两边的观察函数要对对应的执行给出相同结果 | 请求方向的第二跳有结果：`HapToNgxHF.second_hop_run`，恰好两个请求。响应方向与完整两跳没有 |
| **与组合相容。** 单个组件的对应，放进组合之后仍要成立 | 没有一般定理。IV-X 直接对联合执行证明 |
| **差异是否列全** | 只有请求转发的 18 项逐条核对过。响应转发义务没有核对（IV-O386） |
| **从函数模型到程序** | 部分有 C 合同，其余靠阅读源码，见 [IV-X 总报告](iv-x-final.md#iv923) |

**不建立一般的差分代数。** 下一步只做一个实例，即下面的 IV-XI。

## 差分试点 IV-XI

用户已裁决：IV-XI 在 HCC-X v0.2 冻结、HS 当前阶段完成之后启动；两个条件都已满足。试点已完成，用户裁决：技术上记为 A（限静止状态），处置按 B：在静止状态上三项目标都已证明，但单个实例没有显示净节省。它把 IV-X 的两跳执行对应到带显式差分的 HF-X 代理执行，检验执行覆盖、观察保留与安全传递。目标路径的后半段已有定义：`UHfx2.hx2` 把 HF-X 执行投影成 HCC-X v0.2 候选的两跳观察，但响应未读完就转发时记录不到来源，不能预设两侧观察相等。任务、目标定理、假成功的防范与裁决标准见 [`iv-xi.md`](iv-xi.md)。

## 三个命题的现状

> 本节是写作时的历史汇总。部署目标与现行裁决见[统一目标与总裁决](research-goals.md#统一目标与总裁决)。

陈述见 [`research-goals.md`](research-goals.md#三个核心命题)。目前没有一个命题已在一般范围内得到证明；其中命题 A 在部分安全定义与执行域上已被否定，见下表。

### 命题 A：协议安全性

| 安全定义与执行域 | 状态 | 依据 |
| --- | --- | --- |
| SD 1.0；HS-Proto v1.0（HTTP/1.1，只看请求方向） | **已证**，除属于该域之外没有附加条件。这个域直接建在 `Spec` 的读取关系上，证明不引用 HF 的文件 | `HSProto.hs_proto_no` |
| HCC v1；`HSBoth.DomBoth` | **已否定**：有一条执行判为违反，其中最终响应的状态码是 042 | `HSLow.dom_both_viol` |
| HCC v1；加上状态码范围的 `HSFinal.DomRange` | **OPEN**；上面的反例不在这个域内 | `HSRegress.low42_not_range` |
| HCC-X v0.1；HTTP/1.1 单跳 | **已否定**：一条合规执行判为违反。SD-II 认定是定义过强，v0.2 候选已放宽 | `HSXHead.head_viol` |
| HCC-X v0.2 | **OPEN**；候选尚未冻结 | [`sd-ii-vi.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/sd-ii-vi.md) |
| HCC-X v0.1；HTTP/2 到 HTTP/1.1，选择正确的抽象代理 | **已证**没有冲突，流重置与上游关闭时也成立 | `RTAbortObs.abort_consistent` |
| 一般代理；HTTP/2 与 HTTP/3 的完整执行；重试、缓存、共享连接 | **OPEN** | — |

第四行说明，命题 A 不成立时要先分清是协议的问题还是定义的问题。这也是先冻结 SD 2.0、再裁决命题 A 的理由。

### 命题 B：实现语义对应

| 对象 | 状态 | 依据 |
| --- | --- | --- |
| nginx 接受的请求内容与边界 | **已证**，限于 HF 也能读出该请求的情形；反方向有反例 | `NgxHF.request_same`、`NgxHFWitness.accepts_more` |
| nginx 一条连接上的两个请求 | **已证**，充要条件是第一个请求允许保持连接 | `NgxTwoHF.ngx_two_taken_iff` |
| HAProxy 一条连接上任意多个请求的读取 | **已证**，以函数模型的合同为条件 | `HapServer.hap_conform` |
| HAProxy 的请求转发 | **部分**：18 项义务中有 4 项差异 | `HapRules.forward_iff` |
| REF | **部分**：适用义务中已证的部分 | `RefHFConforms.ref_conforms` |
| 响应方向与完整两跳到 HF 执行的对应 | **OPEN** | — |

### 命题 C：实现组合安全性

| 组合 | 状态 | 依据 |
| --- | --- | --- |
| HAProxy 到 nginx，HTTP/1.1 两跳，HCC-X v0.1 | **已证**，限于函数模型与 IV-X 的执行域 | `HccTwoFinal.two_hop_final` |
| REF 的 HTTP/1.1 封闭系统，两跳 | **已证**：每条可达执行都有忠实历史，任何忠实历史都判为 Safe 或 Gap，不判为违反 | `RSFaithful.faithful_exists`、`RSFaithful.faithful_exact` |
| REF 的 HTTP/2、HTTP/3 封闭系统，一跳 | **已证**没有违反 | `RSH2.h2_agrees`、`RSH3.h3_agrees` |
| 其他实现、其他组合 | **OPEN** | — |

这些结论都是直接对联合执行证明的，没有一条由命题 A 与 B 推出。

### 安全定义本身

三个命题的意义都取决于 SD 是否对应独立的安全事实。目前最直接的结果是 SD-TR：在单代理、两跳、一对一转发的域内，抽象事务机拒绝一条执行，当且仅当响应被交给了错误的请求（`TRRun.walk_exactly`）；HCC-X v0.1 的 `Safe` 蕴含 SD-TR 的 `Safe`（`TRHcc.v01_safe_sound`）。边界错误与内容转换错误还没有同样的双向结果。

## 代价

| 能力 | 变化 |
| --- | --- |
| 表达复杂的实现行为 | 增强 |
| 复用协议层成果 | 增强，但要先补上共同的执行描述 |
| 每个实现的建模成本 | 可能增加 |
| 大规模组合的自动判定 | 不再承诺 |
| 闭源实现 | 仍然困难。Profile v2 的有条件结论继续可用 |
| 一般可判定性 | 列为[长期开放问题](roadmap.md#长期开放问题通用-profile-与一般可判定性) |

## 已有 Profile 成果的适用范围

Profile v1、v2、v3 与 MT、PES、PC、JD、TD 的定理全部保留，陈述与冻结状态不变。它们仍然可以这样用：

- Profile v1、v2：闭源实现的有条件推断；
- Profile v3、PC、PES：在各自的观察域内，由契约推出 SD 1.0 的安全性；
- MT：判断一个抽象是否足以表达指定性质的标准，对差分模型的安全观察同样适用（`MTSufficiency.obs_sufficient_iff`）；
- JD、TD：候选抽象理论的比较规则与第一次评价的否定结果。

### 何时提取公共 Profile

满足以下全部条件时再提取，否则保留为各实现自己的差异：

1. 同一种差异在至少两个独立的实现中已经写明；
2. 有一条安全定理只依赖这种差异，不依赖实现的其余部分；
3. 用参数代替原来的差异后，这条定理对原有的每个实现仍然成立。
