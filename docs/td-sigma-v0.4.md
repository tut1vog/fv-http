# TD-Σ v0.4：实际候选能力与独立证据对应

本轮是 TD-Σ-II-E，任务 TDS61–TDS70，分两条线：A 收尾 EF-D1 的执行判定（ET-VERDICT），B 研究候选对实际组件能多说什么。B 线优先。没有新增成员、公共抽象或性质继承定理。

登记在 [`evidence/td-sigma/v04.json`](../evidence/td-sigma/v04.json)，样例记录在 [`evidence/td-sigma/et-verdict/records.json`](../evidence/td-sigma/et-verdict/records.json)，Rocq 在 [`theories/TSIV.v`](../theories/TSIV.v)（不含公理），由 `make check-td-sigma` 检查。本轮不进入正式 JDC 预审；没有接触 EB 封存材料，没有重新评分。

## 三个核心问题

- **TD-Q1：本轮产生或实质改善了哪个具体候选理论？** TD-Σ 增加了 TSIV：读方的接受满足 IV 的 Leaves 时，接受连成的 D1 读记录合法并被执行入口接受；满足 Settled 时记录唯一。EF-D1 的执行判定整理成了提交包。
- **TD-Q2：本轮对候选的现实解释能力获得了什么新证据？** 第一次接上已证明的独立组件语义：HAProxy 的 hap_leaves、hap_settled 与 nginx 的 ngx_leaves 经 TSIV 给出读记录的合法性与（HAProxy）唯一性，条件写明。没有新增历史解释；四项模型解释中只有 HC-05 能经候选接口表达，HC-04、HC-07、HC-10 只在独立模块中成立。
- **TD-Q3：距离候选能够接受独立评价还剩哪些具体阻碍？** ET-VERDICT：提交包已整理，交 JD/JDC 判断。ET-EXPLAIN：仍没有适配程序；对实际组件，候选还缺写方边界（MI-3）、非空消耗（MI-1）与 nginx 的分段无关性（MI-2，即 N8u2）。

| 任务 | 安排 | 内容 |
|---|---|---|
| ET-VERDICT | SUBMIT_PACKAGE | 把 ET-VERDICT-0.4 交给 JD/JDC 判断是否预审；TD 不自行进入 |
| ET-EXPLAIN | CONTINUE | 不预审。下一步向 IV 提出 MI-1、MI-2 的具体需求，并寻找写方边界的独立来源；拿不到时如实登记 |

## 1. 任务

| 编号 | 线 | 内容 | 依据 |
|---|---|---|---|
| TDS61 | A | 去标识化执行记录的输入格式及到 D1 执行的对应 | `TSOut.Out.explain_exec`、`TSOut.legalb_spec` |
| TDS62 | A | 执行判定路径的定义闭包审计（文本解析，检查器重算），明确独立性条件 | `scripts/check-td-sigma.py` |
| TDS63 | A | ET-VERDICT 最小提交包，交 JD/JDC 判断是否预审 | `docs/td-sigma-v0.4.md` |
| TDS64 | B | 四项模型解释与候选原生语义、输出接口的对应范围 | `evidence/td-sigma/v03.json` |
| TDS65 | B | 哪些已有模型结论能经候选接口原样表达，哪些只在独立数学模块中成立 | `TSEval.Pair.cl0_pair_out`、`LRSigma.h2_pair` |
| TDS66 | B | 接入 IV 的 Leaves、Settled：读方的接受给出合法且（HAProxy）唯一的 D1 读记录；登记缺的 IV 定理 | `TSIV.reads_legal`、`TSIV.reads_unique`、`TSIV.reads_explained` |
| TDS67 | B | 实际组件事实的来源、适用范围与证明前提的完整记录 | `docs/iv-final.md` |
| TDS68 | B | 现实主张所依赖的模型假设，分为已证、条件与未知 | `evidence/td-sigma/v02.json` |
| TDS69 | B | 从独立事实到候选判断的完整开发材料示例，结果为未决 | `TSIV.reads_explained`、`TSIV.one_two_messages`、`TSIV.one_one_message` |
| TDS70 | AB | 重答 TD-Q1–Q3，分别决定两类评价任务的后续安排 | `docs/td-sigma-v0.4.md` |

## 2. 从 IV 的接受到 D1 读记录（TDS66）

IV 在 `implementations/interfaces/IVBoth.v`（PR #584（未合入），claude/iv-iv-interfaces@38d83f6）中给出两个性质。IVBoth.v 在 IV 自己的环境中构建，不能在本仓库的 theories/ 中加载；这里按相同文本重述，检查器把两处定义逐字比较：

```coq
Definition Leaves {A X} (R : list A -> X -> list A -> Prop) : Prop := forall w x rest, R w x rest -> exists p, w = p ++ rest.
Definition Settled {A X} (R : list A -> X -> list A -> Prop) : Prop := forall w1 x1 rest1 w2 x2 rest2 z1 z2, R w1 x1 rest1 -> R w2 x2 rest2 -> w1 ++ z1 = w2 ++ z2 -> x1 = x2 /\ rest1 ++ z1 = rest2 ++ z2.
```

`TSIV.Reads`：读方接受一条请求，在剩下的字节上继续。每次接受写成一条 D1 读 (s, m, c)，m = c 是它停下的位置。

| 对应 | 实现 | IV 定理 | TD 定理 | 状态 | 给出什么 | 条件 |
|---|---|---|---|---|---|---|
| IVC-1 | HAProxy 3.5.0（请求方向，QuietReports：没有改写缓冲区的运行） | `IVBoth.hap_leaves`、`IVBoth.hap_settled` | `TSIV.reads_legal`、`TSIV.reads_unique`、`TSIV.reads_explained` | CONDITIONAL | 读方的接受连成的 D1 读记录合法，执行入口接受它，且记录由字节流唯一确定 | 每次接受至少消耗一个字节（IV 没有这条定理，见 MI-1）；写方报文边界另给，并首尾相接覆盖整条流（IV 没有写方，见 MI-3）；没有改写缓冲区；有改写时只有 hap_leaves_past；IV 的可信前提 H8k1、H8k2、H8k4、H8k5、H8k8 |
| IVC-2 | nginx 1.31.10（请求方向，WRun 的 RsAcc） | `IVBoth.ngx_leaves` | `TSIV.reads_legal`、`TSIV.reads_explained` | CONDITIONAL | 读记录合法，执行入口接受它；记录不一定唯一 | 每次接受至少消耗一个字节（MI-1）；写方报文边界另给（MI-3）；IV-F26 的五项使用条件；没有 Settled（N8u2），所以只是这条流的一份记录 |

缺的 IV 定理（IV 已冻结；这些是具体需求）：

| 编号 | 定理 | 实现 | 用于 | 现状 |
|---|---|---|---|---|
| MI-1 | 每次被接受的请求至少消耗一个字节：R w x rest → length rest < length w | nginx、HAProxy | TSIV.Reads 的 RStep | IVBoth.v 没有；ngx_leaves_used 只是一个例子 |
| MI-2 | nginx 的请求级分段无关性（Settled），即 N8u2 中请求结果唯一的部分 | nginx | TSIV.reads_unique | docs/iv-iv.md 的 IV155：登记的义务，不是反例 |
| MI-3 | 写方（proxy 转发）写出的报文边界 | nginx proxy 模块、HAProxy | TSIV.Writes，以及 v0.3 的 MC-1 | IV 只有请求接收方向 |
| MI-4 | 读方跳过字节（读到 c 而报文在 m < c 结束）的语义 | nginx、HAProxy | 表示 skip2 这类执行 | TSIV.reads_no_skip：由接受连成的记录总有 m = c |

## 3. 从独立事实到候选判断（TDS69）

### DX-1：HAProxy 的接受 → D1 读记录 → 候选判断

| 步骤 | 依据 | 内容 |
|---|---|---|
| INDEPENDENT_FACT | `IVBoth.hap_leaves` | IV：HAProxy 接受的请求之后剩下的是输入的末尾（claude/iv-iv-interfaces@38d83f6） |
| INDEPENDENT_FACT | `IVBoth.hap_settled` | IV：没有改写时，接受与到达方式无关 |
| RESTATEMENT | `TSIV.Leaves` | 同一定义在本仓库中的文本（检查器逐字比较） |
| CANDIDATE_THEOREM | `TSIV.reads_legal` | 读方的接受连成合法的 D1 读记录 |
| CANDIDATE_THEOREM | `TSIV.reads_unique` | 记录由字节流唯一确定 |
| CANDIDATE_OUTPUT | `TSIV.reads_explained` | 执行入口接受这份记录，给出输出记录 |
| MISSING | — | 写方报文边界（MI-3）与非空消耗（MI-1）没有来源 |
| ILLUSTRATION | `TSIV.one_two_messages` | 同一份读记录，写方写成两条报文时两个问题都回答 false |
| ILLUSTRATION | `TSIV.one_one_message` | 写成一条报文时都回答 true：答案由写方边界决定 |

**结果：UNDECIDED。** 对实际的 HAProxy，候选能说：只要每次接受都消耗字节，且给出写方的报文边界，它的读记录就合法、唯一，并可由执行入口判定。Q-CROSS 与 Q-END 的答案取决于写方边界，而写方边界没有独立来源，所以结果未决。

## 4. 组件事实（TDS67）

| 编号 | 组件 | 来源 | 等级 | 等级的条件 | 范围 | 前提 | 方向 |
|---|---|---|---|---|---|---|---|
| CF-HAP | HAProxy 3.5.0 | IV-III、IV-IV（PR #571、#578、#582、#584，未合入；IVBoth.v 于 claude/iv-iv-interfaces@38d83f6） | G-IMPL | 在已证明的层次上：C 程序到函数合同、合同到调用者仍有可信前提 | HTTP/1.1 请求方向；h1_process_demux；不含 HTTP/2、响应方向、隧道 | H8k1、H8k2、H8k4、H8k5、H8k8、QuietReports：没有改写 | EXACT（给定接受的请求与剩余字节）；唯一性由 hap_settled |
| CF-NGX | nginx 1.31.10 | IV-II、IV-IV（docs/iv-final.md 在 main；IVBoth.v 于 claude/iv-iv-interfaces@38d83f6） | G-IMPL | 条件性：两个循环的 VST 合同、处理函数的回答、散列表内容与配置 | HTTP/1.1 请求接收：请求行、头部与正文；默认配置；不含 proxy 模块的写出 | IV-F26 的五项使用条件、N8i3、HRel、Handled | EXACT（给定一次接受）；不唯一（N8u2） |

## 5. 模型假设（TDS68）

| 编号 | 主张 | 假设 | 状态 | 依据 |
|---|---|---|---|---|
| RA-1 | TSIV 的示例路径（TDS69） | 读方的接受满足 Leaves | PROVED | IVBoth.hap_leaves、IVBoth.ngx_leaves，在 IV 的可信前提下 |
| RA-2 | 同上 | HAProxy 的接受满足 Settled | CONDITIONAL | IVBoth.hap_settled，只在没有改写的运行上 |
| RA-3 | 同上 | nginx 的接受满足 Settled | UNKNOWN | N8u2 |
| RA-4 | 同上 | 每次接受至少消耗一个字节 | UNKNOWN | MI-1 |
| RA-5 | 同上 | 写方报文边界 | UNKNOWN | MI-3：没有来源 |
| RA-6 | HC-05 的模型解释 | 后端忽略全部请求的 Content-Length（AS-1） | CONDITIONAL | 比公开描述宽；G-SAME |
| RA-7 | 同上 | 前端是 nginx proxy 模块的模型（AS-2） | UNKNOWN | 模型读源码写成，没有实现符合性证明；IV 不覆盖 proxy 写出（MI-3） |
| RA-8 | 同上 | Kettle 的 CL.0 载荷（AS-3） | PROVED | Kettle.cl0_needs_a_deviation：在该载荷上 RFC 读法唯一 |
| RA-9 | 同上 | 一条连接、strict 读法（AS-4） | CONDITIONAL | 其他情形没有研究 |
| RA-10 | 系统入口（MTDA） | 实际系统的 TD-α 证据 | UNKNOWN | 没有任何实际系统的证据（v0.3 的 C6-SYS-W、C6-SYS-R） |

## 6. 模型解释与候选接口（TDS64、TDS65）

| 类别 | 成员 | 评价族 | 成员语义 | 接口 | 输出 | 说明 |
|---|---|---|---|---|---|---|
| HC-05 | MDEV | EF-PAIR | `TSCand.dev_refuted` | PROPOSITIONAL | `TSEval.Pair.cl0_pair_out` | 经 EF-PAIR 的命题结果表达为 CQ-PREFIX 回答 true；没有计算的记录 |
| HC-04 | MH2 | — | `LRSigma.h2_refuted` | NONE | — | MH2 不在评价族；成员的 SD 在 t_verbatim 上被否定，但没有共同问题能接收这一结论 |
| HC-07 | MTIME | — | `LRSigma.time_refuted` | NONE | — | MTIME 不在评价族；同上 |
| HC-10 | MBRW | — | `LRSigma.brw_refuted` | NONE | — | MBRW 不在评价族；同上 |

| 编号 | 结论 | 定理 | 经由 | 状态 | 说明 |
|---|---|---|---|---|---|
| EX-1 | nginx 模型前端接 cl0_all 后端时，后端读出的不是转发内容的前缀 | `TSCand.dev_refuted` | `TSEval.Pair.cl0_pair_out` | EXPRESSED | 原样表达为 CQ-PREFIX 回答 true |
| EX-2 | 后端读出 POST /x 与 GET /evil 两条请求 | `BodyDev.cl0_backend_smuggles` | — | NOT_EXPRESSIBLE | 接口只有布尔回答，读出了哪些请求不在输出中 |
| EX-3 | 合规写出类接 RFC 后端时不能读出前缀之外的内容 | `TSCand.rfc_backend_safe` | `TSEval.Pair.rfc_pair_out` | EXPRESSED | 原样表达为 CQ-PREFIX 回答 false（条件结论，见 v0.3 的 C6-RFC） |
| EX-4 | 照抄 content-length 的 HTTP/2 翻译不安全 | `LRSigma.h2_refuted` | — | MODULE_ONLY | 只在 LRSigma 与 TSCand 中成立；没有评价族 |
| EX-5 | 早答后跳过内容的服务器不安全 | `LRSigma.time_refuted` | — | MODULE_ONLY | 同上 |
| EX-6 | 后端对 POST 不读内容时浏览器页面可以走私 | `LRSigma.brw_refuted` | — | MODULE_ONLY | 同上 |
| EX-7 | D1 执行上的 Q-CROSS、Q-END | `TSEval.D1.d1_answer` | `TSOut.Out.explain_exec` | EXPRESSED | 经计算的输出记录表达 |

## 7. ET-VERDICT 收尾（TDS61–TDS63）

**记录格式 `td-sigma-exec-record/1`。** 键只有 wr、rd；对应 `JDDomain.Ex wr rd`；检查 TSOut.legalb（TSOut.legalb_spec：等价于 JDDomain.Legal）；拒绝 `TSOut.Out.explain_exec_refuses`。只有两列自然数：没有组件身份、版本、案例标识、结果标签或预期答案；检查器拒绝其他键。

| 键 | 类型 | 含义 |
|---|---|---|
| `wr` | `[[a, b], ...]` | 写方的报文：每条是写出字节流中的区间 [a, b)，按顺序首尾相接，从 0 开始 |
| `rd` | `[[s, m, c], ...]` | 读方的读：从 s 开始，在 m 处结束这条报文，读到 c 为止（c 之后是下一条读的起点） |

| 记录 | 定理 | 问题 | 判断 |
|---|---|---|---|
| ER-1 | `TSOut.Out.out_skip2` | CQC | V_ANSWER true |
| ER-1 | `TSOut.Out.out_skip2_end` | CQE | V_ANSWER false |
| ER-2 | `TSOut.Out.out_close4_end` | CQE | V_ANSWER true |
| ER-3 | `TSOut.Out.out_agree` | CQC | V_ANSWER false |
| ER-4 | `TSOut.Out.out_split4` | CQE | V_ANSWER true |
| ER-5 | `TSOut.Out.out_illegal` | CQC | REFUSED |
| ER-6 | `TSIV.one_two_messages` | CQC | V_ANSWER false |
| ER-6 | `TSIV.one_two_messages` | CQE | V_ANSWER false |
| ER-7 | `TSIV.one_one_message` | CQC | V_ANSWER true |
| ER-7 | `TSIV.one_one_message` | CQE | V_ANSWER true |

检查器在每条样例记录上重算合法性与目标，与登记的判断比较。

**定义闭包审计（TDS62）：CONDITIONAL。** 检查器从两个根出发，按名字在 theories/ 中找 Definition、Fixpoint、Inductive、Record 的定义体，跟随其中出现的名字（限定名按模块，未限定名先找本文件再找 Require 与 Import 的模块），直到闭包不再增长；然后核对闭包中没有目标、参考判定或案例标识。根：`TSOut.Out.explain_exec`、`TSOut.legal_dec`；不得出现：`JDDomain.QCross`、`JDDomain.QEnd`、`JDDomain.qcrossb`、`JDDomain.qendb`、`TSEval.truth`、`TSEval.decide`、`TSProto.truth`。条件：名字解析是文本上的启发式，不是内核层的依赖分析；同名定义可能解析到另一个模块；只审计执行入口；系统入口的证据项是提交方给出的证明，它们的来源见 C6；目标 QCross、QEnd 出现在 TSEval 的 truth 与定理陈述中，不在判定路径上。

**提交包 `ET-VERDICT-0.4`（PREPARED，交 JD/JDC）。** TD 只整理提交包，不自行进入预审；是否预审由 JD/JDC 判断。

| 项 | 依据 | 内容 |
|---|---|---|
| 入口 | `TSOut.Out.explain_exec` | 匿名执行到输出记录；不合法时拒绝 |
| 输入格式 | `evidence/td-sigma/et-verdict/records.json` | td-sigma-exec-record/1，七条样例记录 |
| 判断与目标 | `TSOut.Out.explain_correct`、`TSOut.Out.explain_iff`、`TSEval.D1.d1_answer` | 判断就是 EF-D1 的结果；回答为真；冲突不可达 |
| 逐成员 | `TSOut.Out.step_said`、`TSOut.Out.step_complete`、`TSOut.Out.sd_not_kept` | MT1、MTDB 的回答进入记录；MSD 保留原生语义，不贡献可计算回答 |
| 拒绝 | `TSOut.Out.explain_exec_refuses`、`TSOut.legalb_spec` | 恰好拒绝不合法的执行 |
| 实例 | `TSOut.Out.out_skip2`、`TSOut.Out.out_agree`、`TSOut.Out.out_illegal` | v0.3 的 OI-1 至 OI-6，与样例记录一一对应 |
| 定义闭包审计 | `scripts/check-td-sigma.py` | 判定路径不含目标与参考判定（CONDITIONAL） |
| 复杂度 | `evidence/td-sigma/v03.json` | v0.3 的 C7；legalb 为 O(m+n+mn) |

限制：只覆盖 EF-D1 的执行入口；系统入口与 EF-PAIR 不在包内；评价数据的独立性由评价方判断（C9「评价数据」OPEN）；样例记录都是本项目构造的；没有现实执行记录；MSD 不贡献可计算回答。

## 8. 局限

- IVBoth.v 不在本仓库的构建中；`Leaves`、`Settled` 是逐字重述，IV 的定理没有在这里重新检查。
- 由接受连成的记录总有 m = c，不能表示读方跳过字节的执行。
- 写方边界没有独立来源，所以对实际组件的 Q-CROSS、Q-END 结果未决。
- 定义闭包审计是文本上的，不是内核层的。

## 9. 复现

```sh
make check-td-sigma
dune build theories/TSIV.vo
```
