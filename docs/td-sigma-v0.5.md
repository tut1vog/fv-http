# TD-Σ v0.5：实际组件的语义对应

本轮任务 TDS71–TDS80。目标是至少一条从独立组件语义出发、经形式化对应、进入候选判断的证明链。没有新增成员，没有扩大通用评价框架；写方边界不补未经验证的假设。

登记在 [`evidence/td-sigma/v05.json`](../evidence/td-sigma/v05.json)，由 `make check-td-sigma` 检查；同一内核的证明在 [`implementations/td-sigma/TSIVLink.v`](../implementations/td-sigma/TSIVLink.v)，由 `scripts/check-td-sigma-iv.sh` 编译并审计公理（不含公理）。

## 五个核心问题（TD-L2 标准）

- **TD-Q1：本轮产生或实质改善了哪个具体候选理论？** TD-Σ 与独立实现语义的对应：IV 的读方定理在同一 Rocq 内核中证明 TSIV 的前提（TSIVLink），nginx 与 HAProxy 的读方各一个实例。
- **TD-Q2：本轮对已有历史研究的形式化解释获得了什么新证据？** 没有新增独立验证的历史解释结论；新增的是实现语义层面的证明依据。
- **TD-Q3：相比上一版本，哪些解释结论获得了更强的独立依据？** 三项解释前提的证据增强：接受后留下原输入后缀、接受至少消耗一个字节、完整接受记录唯一（见 strengthened）；HC-04、HC-05、HC-07、HC-10 的历史解释等级没有升级。
- **TD-Q4：哪些结论仍然只是描述、条件性解释或未经验证的假说？** 四项模型解释仍是 MODEL_EXPLANATION；完整读取链存在是 CONDITION；写方边界的实际对应、发送与传输一致是 OPEN；DX-2 没有具体判定实例；独立历史解释 OPEN（见 claims）。
- **TD-Q5：本轮新增数学工作解决了哪个实际存在的必要依赖？** v0.4 遗留的依赖：IV 证明的组件性质能否直接作为 TD-Σ 定理的前提，而不由研究者重新声明。TSIVLink 给出肯定的回答。
- **是否具备首项实现级条件解释？** PARTIAL。读方一侧具备：判断在同一内核中从 IV 的实现定理推出。完整的实现级条件解释还要写方边界接入（S0 合入并修正 IV-F53 后），所以尚不具备。


| 进展 | 数量 |
|---|---:|
| 新增候选成员 | 0 |
| 新增模型解释 | 0 |
| 新增实现语义桥接实例 | 2 |
| 新增完整实现级解释 | 0 |
| 新增独立历史解释 | 0 |

解释前提的证据增强：

| 主张 | 之前 | 现在 | 依据 |
|---|---|---|---|
| 接受后留下原输入后缀 | 文本对应 | IV 证明直接接入（同一内核） | `TSIVLink.ngx_leaves`、`TSIVLink.hap_leaves` |
| 接受至少消耗一个字节 | 外部假设（MI-1） | 实现语义定理 | `TSIVLink.ngx_consumes`、`TSIVLink.hap_consumes` |
| 完整接受记录唯一 | HAProxy 文本对应，nginx OPEN | 两者在明确条件下证明（nginx：Calls；HAProxy：QuietReports） | `TSIVLink.ngx_settled`、`TSIVLink.hap_settled` |

| 结论 | 状态 |
|---|---|
| 既有四项模型解释 | MODEL_EXPLANATION |
| nginx 读方语义对应 | PROVED，具有明确前提 |
| HAProxy 读方语义对应 | PROVED，限 QuietReports |
| 完整读取链存在 | CONDITION |
| 写方边界的实际对应 | OPEN |
| 发送过程与传输一致 | OPEN |
| DX-2 的实际系统判断 | NO_INSTANCE，尚无具体判定实例 |
| 独立历史解释成立 | OPEN |

## 评审整改（TDS-F32–TDS-F36）

| 编号 | 改动 | 依据 |
|---|---|---|
| TDS-F32 | 按 TD-L2 标准回答五个核心问题，登记进展统计、证据增强与结论状态；检查器对 v0.5 起要求五问 | `scripts/check-td-sigma.py` |
| TDS-F33 | DX-2 分层：参数化条件定理 PROVED；具体读取实例、系统输入与确定回答未建立；不计为现实实例 | `TSIVLink.ngx_chain` |
| TDS-F34 | 写方义务分开：W1 的数学充分性、实现来源、传输对应、语义范围 | `TSET.exec_verdict`、`TSIV.reads_legal` |
| TDS-F35 | 模型解释分开登记成员的原生解释能力与统一评价接口的表达能力 | `evidence/td-sigma/v04.json` |
| TDS-F36 | 补齐干净环境下的复现顺序；本地检查与 CI 检查的证据状态分开 | `scripts/check-td-sigma-iv.sh` |

## 1. 任务

| 编号 | 组 | 状态 | 内容 | 依据 |
|---|---|---|---|---|
| TDS71 | 1 | DONE | 固定 IV 接口版本（main@58a7011，含 IVBoth、IVConsume、IVSettled），以 nginx 的读方 ngx_accepts 为首个正式对应对象，HAProxy 的 QuietReports 为第二个 | `TSIVLink.ngx_chain` |
| TDS72 | 1 | DONE | 在同一内核中用 IV 的定理证明 TSIV 的前提：IV 的证明经定义展开就是 TSIV.Leaves、TSIV.Consumes、TSIV.Settled 的证明，由内核检查 | `TSIVLink.ngx_leaves`、`TSIVLink.ngx_consumes`、`TSIVLink.ngx_settled`、`TSIVLink.hap_leaves`、`TSIVLink.hap_consumes`、`TSIVLink.hap_settled` |
| TDS73 | 1 | DONE | 接受记录与原输入字节的连续消费对应：第 i 条读就是 IV 的读方在流的第 s 个字节起的接受，剩下第 c 个字节起的输入 | `TSIVLink.ngx_chain`、`TSIVLink.hap_chain`、`TSIV.reads_bytes` |
| TDS74 | 1 | DONE | 完整消费、部分消费、拒绝与关闭的适用范围（见 scope） | `TSIV.reads_scope`、`TSIV.consumes_reads` |
| TDS75 | 2 | DONE | 候选可接受的证明对象：TSIVLink.chain 对任意满足三条性质的读方给出字节对应、唯一性与执行入口的判断；ngx_chain、hap_chain 是它在两个实现上的实例 | `TSIVLink.chain` |
| TDS76 | 2 | DONE | 写方边界证据：哪条定理要用、W1 是否够用、保留发送前提后多得什么（见 writer） | `TSIV.reads_legal`、`TSET.exec_verdict` |
| TDS77 | 2 | DONE | 由具体组件证据产生的候选判断：DX-2，读方一侧机器证明，写方边界与读取存在性为前提；没有具体字节流的完整实例，结果为条件判断 | `TSIVLink.ngx_chain` |
| TDS78 | 2 | DONE | 四项模型解释在候选接口中的表达损失：缺输入、缺输出还是缺对应证明（见 losses） | `evidence/td-sigma/v04.json` |
| TDS79 | 3 | DONE | 整理并回应 JD/JDC 对 ET-VERDICT-0.4 的预审意见：有条件准入（AD-02），逐条回应三个条件与四项发现（见 jd_review） | `docs/jdc-et-verdict-0.4.md`、`evidence/jd/prereview/et-verdict-0.4.json` |
| TDS80 | 3 | DONE | 重答 TD-Q1–Q3，判断是否具备首项实现级条件解释 | `docs/td-sigma-v0.5.md` |

## 2. 同一内核中的 IV 对应（TDS71–TDS73、TDS75）

IV 的版本：main@58a7011（`58a701173a0a15fccca9f45fbad257ae52a732c6`），文件 `implementations/interfaces/IVBoth.v`、`implementations/interfaces/IVConsume.v`、`implementations/interfaces/IVSettled.v`。IV 的文件不导入候选；TSIVLink.v 同时导入 IV 的接口与 fv-http 的 theories，在同一个 Rocq 内核中编译。TSIV.Leaves、TSIV.Consumes、TSIV.Settled 与 IV 的定义同文，IV 的证明经定义展开直接是它们的证明。本地运行：需要先构建两份 IV 核心语义（tools/build-semantics.sh core，各约五分钟）；GitHub 的检查没有运行这个脚本，因为它要改 .github/workflows/。检查器另外逐字比较三处定义的文本。

接入等级：桥接 PROVED：TSIV 对任意读方证明；定义 KERNEL：同一内核按定义展开检查；实例化 PROVED：TSIVLink 把 IV 的定理代入（本地检查脚本）。

| 对应 | 实现 | IV 定理 | 候选定理 | 前提 |
|---|---|---|---|---|
| LK-NGX | nginx 1.31.10 读方（ngx_accepts） | `IVBoth.ngx_leaves`、`IVConsume.ngx_consumes`、`IVSettled.ngx_settled` | `TSIVLink.ngx_chain` | Calls：被调函数的关系（IVSettled.ngx_settled 的前提；ngx_settled_models 在函数模型下化为 RunTable）；固定的配置 C：两次接受用同一配置，不推出不同配置之间相同；IV 的可信前提（IV-F26 的五项使用条件、N8i3、HRel、Handled）；只有带头部的请求：HTTP/0.9 不在 ngx_accepts 内，TD 不把它当作接受 |
| LK-HAP | HAProxy 3.5.0 读方（QuietReports） | `IVBoth.hap_leaves`、`IVConsume.hap_quiet_consumes`、`IVBoth.hap_settled` | `TSIVLink.hap_chain` | IncOk、QuietOk；QuietReports 的运行：没有改写缓冲区、没有撤销已读的头部、等待时没有留下 Connection 标志；IV 的可信前提 H8k1、H8k2、H8k4、H8k5、H8k8 |

`TSIVLink.chain` 的结论有三部分：第 i 条读是这条流上第 s 个字节起的接受、剩下第 c 个字节起的输入；它是这条流上唯一的完整记录；配上写方边界后执行入口的判断是 `t1_judge q (t1_obs e)`。

## 3. 适用范围（TDS74）

| 编号 | 情形 | 状态 | 依据 | 说明 |
|---|---|---|---|---|
| SC5-1 | 读完整个输入的接受链 | COVERED | `TSIV.consumes_reads` | TSIV.Accepted 加 IV 的 Consumes 就是 TSIV.Reads |
| SC5-2 | 接受链的存在 | CONDITION | — | IV 只描述一个请求；“下一个请求从剩余字节读起”与“读到流的末尾”是 TSIV.Accepted 的假设，不是 IV 的定理 |
| SC5-3 | 接受若干条后停下、还有未读输入 | NOT_COVERED | `TSIV.reads_scope` | 没有 Reads 记录 |
| SC5-4 | 拒绝、等待更多输入 | NOT_COVERED | `TSIV.reads_scope` | IV 对接受与拒绝之间没有结论（N8u2 的剩余部分） |
| SC5-5 | 提前关闭 | NOT_COVERED | `TSIV.reads_scope` | TD-α 的 Closed 等结局不经这里 |
| SC5-6 | HTTP/0.9 | NOT_COVERED | — | 结果不带剩余字节，不在 ngx_accepts 内；TD 规定它不是接受 |
| SC5-7 | 跳过字节的读（MI-4） | NOT_COVERED | `TSIV.reads_no_skip` | UNSUPPORTED |

## 4. 写方边界（TDS76）

**哪条候选定理要用写方证据：**

- `TSIV.reads_legal`：前提 TSIV.Writes：写方报文首尾相接，从 0 开始，正好写完读方读到的整条流。
- `TSET.exec_verdict`：判断是 t1_judge q (t1_obs e)，t1_obs 含写方报文 wr。
- `TSIV.one_two_messages`：读记录相同、wr 不同时答案相反。

**需要的等级：W1。** 对 Q-CROSS、Q-END 够用：JDDomain.QCross、QEnd 只看写方区间与读的 (s, m)，不看内容与声明长度，所以 W2、W3 不进入这两条定理。

**保留发送前提后多得什么：** S0 的 w1_bounds、w1_all 给出 Writes 的两部分；与 ngx_chain 合起来，候选在 nginx 写、nginx 或 HAProxy 读的一条连接上给出确定的判断，条件是发送前提、传输对应与接受链的存在。

写方的义务分开登记（TDS-F34）：

| 编号 | 义务 | 状态 | 依据 | 说明 |
|---|---|---|---|---|
| WO-1 | W1 的数学充分性：对 Q-CROSS、Q-END，写方与读方的报文边界足够 | ACCEPTED | `TSET.exec_verdict` |  |
| WO-2 | 实现来源：区间来自指定实现的写出行为（TSIV.Writes 本身只要求连续并覆盖总长度，不说明来源） | OPEN | — | S0（#594）CONDITIONAL，未合入，未接入 |
| WO-3 | 传输对应：写方写出的字节就是读方观察的输入 | OPEN | — | S0 不提供 |
| WO-4 | 研究对象属于指定语义范围 | CONDITION | — | IV 与 S0 的适用范围 |

**MI-3 S0（PR #594（未合入））：CONDITIONAL。** 定理 `SpecUpstream.w1_bounds`、`SpecUpstream.w1_all`、`Verif_pcr_writer.body_pcr_writer`。引用时保留：发送过程：真实 C 程序满足 MI3-P1（未证明）；传输对应：对端收到写出的字节（未证明）；完整读取的存在性（TSIV.Accepted）。接入：OPEN：S0 尚未合入，body_pcr_writer 待 IV-F53 修正；合入后在 TSIVLink 中把 w1_all 接到 TSIV.Writes。不给出：连接末尾有未写完的请求时得不到 Writes，TD 登记为未决，不补末段；连接复用、发送失败与重试。

RA-7 更正：nginx 的请求组装已有机器证明（Verif_pcr_main.body_pcr，模型 SpecProxyRequest.v，桥接 BridgeProxyRequest.v，带前提）；缺的是发送到上游连接与连接复用。

## 5. 从组件证据到候选判断（TDS77）

### DX-2：nginx 的接受 → D1 读记录 → 候选判断（同一内核）

等级：条件性组件对应：读方机器证明，写方与读取存在性为前提。

| 步骤 | 依据 | 内容 |
|---|---|---|
| INDEPENDENT_FACT | `IVBoth.ngx_leaves` | 接受之后剩下的是输入的末尾 |
| INDEPENDENT_FACT | `IVConsume.ngx_consumes` | 每次接受至少消耗一个字节 |
| INDEPENDENT_FACT | `IVSettled.ngx_settled` | 接受与到达方式无关（前提 Calls） |
| KERNEL_LINK | `TSIVLink.ngx_settled` | 同一内核中是 TSIV.Settled 的证明 |
| CANDIDATE_THEOREM | `TSIVLink.ngx_chain` | 接受链是这条流上唯一的完整记录，执行入口的判断是 MT1 的回答 |
| PREMISE | `TSIV.Accepted` | 接受链存在并读到流的末尾 |
| PREMISE | `TSIV.Writes` | 写方边界（S0 合入后由 w1_all 提供，带发送与传输前提） |

**结果：CONDITIONAL_ANSWER**（参数化条件定理：对满足前提的任意字节流，判断等于 t1_judge 的值；不是一个已经回答的现实系统实例）。对任意满足两项前提的 nginx 字节流，判断由内核证明等于 t1_judge 的值，这是参数化的条件定理，不计为已经回答的现实系统实例；没有一条具体字节流的完整实例：IV 的例子 ngx_settled_used 在请求之后留下 "GET"，不是读完的流。

| 层次 | 状态 |
|---|---|
| 参数化条件判断定理 | PROVED |
| 读方实现语义接入 | PROVED，具有前提 |
| 具体非空完整读取实例 | NOT_ESTABLISHED |
| 具体系统评价输入 | NOT_ESTABLISHED |
| 具体系统的确定回答 | NOT_OBTAINED |
| 独立历史解释 | NOT_OBTAINED |

## 6. 模型解释的表达损失（TDS78）

原生解释能力与接口表达能力分开登记：四项模型解释都保留在成员自己的数学对象与定理中（native），没有因为评价接口而失去；损失只在统一评价接口（EF-D1、EF-PAIR）上。按用户 v0.5 评审第四节，局部解释今后不必都经 EF-D1 表达。

| 类别 | 成员 | 原生解释 | 原生定理 | 接口缺什么 | 说明 |
|---|---|---|---|---|---|
| HC-04 | MH2 | MODEL_EXPLANATION | `LRSigma.h2_refuted` | INPUT_AND_OUTPUT | MH2 不在评价族：没有共同问题接收它的输入（HTTP/2 帧到 HTTP/1 的翻译），也没有输出 |
| HC-05 | MDEV | MODEL_EXPLANATION | `TSCand.dev_refuted` | OUTPUT | EF-PAIR 只有命题结果 CQ-PREFIX 为真；后端读出了哪些请求不在输出中（EX-2） |
| HC-07 | MTIME | MODEL_EXPLANATION | `LRSigma.time_refuted` | INPUT_AND_OUTPUT | MTIME 不在评价族：早答与跳过内容需要时间与跳读（MI-4），D1 没有 |
| HC-10 | MBRW | MODEL_EXPLANATION | `LRSigma.brw_refuted` | INPUT_AND_OUTPUT | MBRW 不在评价族：浏览器一侧不在 D1 中 |

## 7. JD/JDC 对 ET-VERDICT-0.4 的预审（TDS79）

JD/JDC 对提交项 `TD-SIGMA-ETV-0.4` 的判断：**CONDITIONALLY_ADMITTED**（见 [`docs/jdc-et-verdict-0.4.md`](../docs/jdc-et-verdict-0.4.md)，PR #591）。

| 条件 | 内容 | 由谁 | 状态 | TD 的回应 |
|---|---|---|---|---|
| AD-02-1 | 581、586 合入 main 后，在合入提交上重跑 RUN-2 并登记散列，结果须相同 | JD | WITH_JD | 由 JD 在合入提交上重跑；TD 不改动 ET-VERDICT 的判定路径（TSOut、TSET、scripts/td-sigma-verdict.py），v0.5 只新增 TSIV 的 Consumes、Accepted、consumes_reads 与 TSIVLink，不在判定路径上 |
| AD-02-2 | 在非合成材料上作答前，补上 RQ-06 的 system 与 ref | TD | OPEN | OPEN。非合成材料上 system 要指明组合，ref 要指明它产生这条执行的已检查证据。TSIVLink.ngx_chain、hap_chain 是读方一侧的这种证据；写方边界（S0 未接入）与接受链的存在仍是前提，所以现在不在非合成材料上作答 |
| AD-02-3 | 评价数据的独立性由评价方登记（CO-04），封存材料在候选散列固定之后抽取 | JD | WITH_JD | 由评价方登记；TD 不接触封存材料 |

| 发现 | TD 的回应 |
|---|---|
| PF-1 | 接受：ET-VERDICT 的符合性由 TSET.exec_verdict 与 explain_correct 确定，运行结果只是实例 |
| PF-2 | 接受，作为观察登记，不作为新增证据 |
| PF-3 | 接受：ET-VERDICT 的成绩不计入 ET-EXPLAIN，不改变 TD-Σ 的证据等级；v0.5 的同一内核对应也不因准入而升级 |
| PF-4 | 接受：拒绝路径只由 td-sigma-exec-record/1 的夹具（ER-5）检查 |

## 8. 局限

- 接受链的存在是前提：IV 只描述一个请求，没有一条读完的具体字节流的实例。
- 写方边界是前提；S0 未合入，没有接入 TSIVLink。
- `scripts/check-td-sigma-iv.sh` 在本地运行，GitHub 的检查没有运行它。
- 接受与拒绝、等待之间没有结论；HTTP/0.9、跳过字节的读不在范围内。

## 9. 复现与检查状态（TDS-F36）

干净环境中依次运行：

```sh
nix develop
dune build theories/TSET.vo
implementations/nginx/tools/build-semantics.sh core
implementations/haproxy/tools/build-semantics.sh core
scripts/check-td-sigma-iv.sh
make check-td-sigma
```

| 检查 | 状态 | 由谁 | 说明 |
|---|---|---|---|
| 本地内核编译（scripts/check-td-sigma-iv.sh） | REPORTED_PASS | 作者 |  |
| 本地公理审计 | REPORTED_PASS | 作者 | 九项 closed |
| GitHub CI 对这一桥接的验证 | NOT_ESTABLISHED | — | 脚本不在 CI 中 |
| 评审者独立重新编译 | NOT_DONE | 评审者 |  |
| check-td-sigma 与检查器测试 | CI | GitHub checks 与本地 | 本地 0 错误，测试全部通过 |
