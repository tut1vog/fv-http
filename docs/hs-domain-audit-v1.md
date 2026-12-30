# HS 执行域完整性审计（HSD-I）

**本文不证明新的定理。** 它回答两件事：HS 的最终目标是什么、什么样的限制可以留在最终结论里；以及 HS 现有的 HTTP/1.1、HTTP/2、HTTP/3 执行域离这个目标还差什么。HS670、HS671 与 F354–F359 仍由 HS 主线完成，本文只引用它们的现状。

用户在 2026-12-30 给定了最终目标与可接受限制的标准（第一、二节），并要求不等具体见证做完，先完成执行域完整性审计（第三至五节）。编号 HSD 只在本审计中使用，不占用 HS 与 F 编号。

证据全部来自阅读 Rocq 源码与 RFC 正文。

## 一、最终目标

### 1.1 命题

SD 2.0 已冻结（[`sd2-freeze.md`](sd2-freeze.md)）。HS 不再以 SD 1.0 或 HCC-X 的判定作为主要目标，而是对每个协议版本分别研究：

$$\forall e\in Exec_{\mathrm{RFC}}^{v},\quad \neg Desync_{2.0}(e),\qquad v\in\{H1,H2,H3\}。$$

$Desync_{2.0}$ 指冻结的 `TRUnits.Desync_u`（含无来源消费），正式引用的等价式是 `TRFreePair.nine_units_core`。HCC v1 与 HCC-X 的判定保留为回归基线与历史登记，不再作为 HS 的终点。

### 1.2 三种执行域

每个版本给出三个二值结论。答案为 NO 时，再寻找必要的额外安全条件，并写明它的规范依据。

| 执行域 | 记号 | 对两端的要求 | 研究问题 |
| --- | --- | --- | --- |
| MUST 域 | $Exec_{\mathrm{MUST}}^{v}$ | 双端满足 RFC 的全部 MUST 级义务（含 MUST NOT、REQUIRED、SHALL） | 标准的强制要求是否足以保证没有失步 |
| SHOULD 域 | $Exec_{\mathrm{SHOULD}}^{v}$ | 在 MUST 域基础上，双端同时遵守 SHOULD 级建议 | 标准推荐的行为是否足以保证没有失步 |
| 接收方域 | $Exec_{\mathrm{RECV}}^{v}$ | 接收方满足 MUST 级义务，对端的输入是任意字节 | 标准规定的接收与处理行为能否独立提供安全保证 |

三点约定：

1. 包含关系是 $Exec_{\mathrm{SHOULD}}^{v}\subseteq Exec_{\mathrm{MUST}}^{v}$。接收方域对接收方的要求与 MUST 域相同，对发送方不作要求，所以执行集合上可以有 $Exec_{\mathrm{MUST}}^{v}\subseteq Exec_{\mathrm{RECV}}^{v}$。**但接收方域的安全谓词与前两个域不同**（见约定 2），因此它的 YES **不是**前两个域 YES 的加强：从 $\forall e\in Exec_{\mathrm{RECV}}^{v},\ \neg D_{\mathrm{recv}}(e)$ 推出 $\forall e\in Exec_{\mathrm{MUST}}^{v},\ \neg Desync_u(e)$，还需要先证明在 MUST 域上 $Desync_u(e)\Rightarrow D_{\mathrm{recv}}(e)$。这条蕴涵目前没有证明，登记为 HSD-X-05。九个结论各自独立，接收方域的一格回答的是它自己的命题（评审 HSD-F01）。
2. 接收方域里，发送方写出了哪些消息没有定义。沿用 IV-XIV-A 对“任意字节的客户端”已裁定的做法（丙），这一侧的安全谓词 $D_{\mathrm{recv}}$ 只针对接收方取用的那段字节下的失步类别（无来源消费、后续消费、归属与状态），不把“发送方不合文法”算作失步。接收方域分两个方向，各有自己的命题：
   - **服务器接收请求**（$Exec_{\mathrm{RECV\text{-}S}}^{v}$，谓词 $D_{\mathrm{recv}}^{S}$）：服务器满足 MUST 级义务，客户端写任意字节；问的是服务器取用的请求是否都有来源、归属是否正确。
   - **客户端接收响应**（$Exec_{\mathrm{RECV\text{-}C}}^{v}$，谓词 $D_{\mathrm{recv}}^{C}$）：客户端满足 MUST 级义务，服务器写任意字节；问的是客户端取用的响应是否都对应它发出的请求。
   这两个谓词都还没有写成定义，见 HSD-II-D（第九节）。
3. 每个结论都必须说清它属于哪一层执行域（第三节 3.1）。限定域上的定理是阶段性成果，不能替代上面的二值结论。

### 1.3 终止条件

HS 的终止条件是：对每个版本，回答 HTTP 标准自身在上述三种执行域上提供了哪些保证（YES／NO），以及答案为 NO 时，哪些保证需要额外条件、这些条件的规范依据是什么。只在限定域上成立的定理不满足终止条件。

## 二、可接受限制的标准

以下区分是 HS 的长期要求。每一条限制在登记时都要归入下表的一类，并写出 RFC 依据。

| 限制 | 能否作为最终前提 | 本文的记号 |
| --- | --- | --- |
| RFC 明确规定的协议义务 | 允许，须写出条款并区分 MUST 与 SHOULD | RFC-M、RFC-S |
| 协议版本、连接拓扑 | 允许，分开研究 | SCOPE |
| 额外的安全部署策略 | 只能用于条件安全结论 | POLICY |
| 只考虑正常完成的执行 | 不允许 | 不可接受 |
| 排除取消、重置、提前响应 | 不允许 | 不可接受 |
| 只考虑正文完整到达 | 不允许 | 不可接受 |
| 预设消息边界一致 | 不允许 | 不可接受 |
| 预设事务归属正确 | 不允许 | 不可接受 |
| HF 尚未表达的标准行为 | 必须登记为覆盖缺口 | GAP-HF |

此外还有两类不是“限制”、但同样要登记的项目：

| 类别 | 含义 |
| --- | --- |
| PROOF | 模型能表达，安全证明还没有覆盖；不改变执行域，只改变已证部分 |
| SD | 冻结的 SD 2.0 不能充分表达该行为，须提交 SD 维护评估，不在 HS 中自行补定义 |

忠实性要求：形式化合规域必须忠实覆盖标准允许的行为。一个执行域若排除了某个 RFC 允许的行为，而这种排除既不是 RFC-M／RFC-S 义务，也不是 SCOPE，就必须作为 GAP-HF 或“不可接受”登记，不能写成“标准排除了它”。

## 三、审计方法

### 3.1 执行域的层次

每个版本的现有结论都落在下面四层中的某一层。HTTP/3 的四层正是用户评审 PR 1006 时指出的那四层。

| 层 | 含义 |
| --- | --- |
| L0 | 标准允许的全部行为（目标） |
| L1 | HF／HF-X 能表达的执行 |
| L2 | 满足 HS 合规谓词的执行（HS 的“执行域”） |
| L3 | 满足 SD 2.0 对应定理前提、已接到冻结等价式的执行 |
| L4 | 已实际完成接入或判定的具体执行 |

L4 上的判定不能推广到 L3，L3 的不能推广到 L2，依此类推。L2 与 L0 之间的差距由第四节的“标准允许但模型未表达”与“额外安全前提”两项给出。

### 3.2 每个版本的六项

对 H1、H2、H3 分别给出：

1. 当前执行域的完整定义；
2. 每项限制及其 RFC 依据（按第二节归类）；
3. 标准允许但模型尚未表达的行为；
4. 为完成证明额外引入的安全前提；
5. 哪些限制可以由已有定理消除；
6. 哪些需要 HF 扩展协议语义（GAP-HF，写明缺什么、依据哪条 RFC）。

## 四、总表：九个二值结论的现状

| 版本 | MUST 域 | SHOULD 域 | 接收方域（独立命题，分两个方向） | 已有结论所在的最高层 |
| --- | --- | --- | --- | --- |
| H1 | **NO**（HSD-H1-C1，原批准解释下；见下） | **NO**（同左） | OPEN；域尚未定义（HSD-H1-11） | SD 1.0 请求方向的 NO 在 L2（`HSProto.ProtoExec`）；SD 2.0 一侧已接入（L3，`HSDOne.rfc_core`） |
| H2 | OPEN | OPEN | OPEN；域可直接写出（HSD-H2-09） | L2（`HSH2Origin.H2Normal`）上的协议事实；冻结等价式 `TRUnits2.src2_core` 对每条执行都适用（6.5），尚未写成 HS 的定理 |
| H3 | OPEN，有一个须先裁定是否合规的候选（HSD-H3-C1） | OPEN | OPEN；域可直接写出（HSD-H3-12） | L4：四条具体执行接到 `TRUnits3.src3_core`，判定是 HS670 |

**H1 两格的更新（2026-12-30）。** 本表其余各格是 HSD-I 完成时的状态。H1 的 MUST、SHOULD 两格在 HSD-II、HSD-F05、HSD-F09 之后由用户批准归档为 NO，见证是 `HSDClose.closed_`。这两格 NO 引用时必须同时写明四项限定：

1. 采用已批准的空闲 408 规范解释（[`hs-domain-ii-v1.md`](hs-domain-ii-v1.md) 第二节 2.4）；其他规范解释的统一结论仍为 OPEN。
2. 失步指冻结的 SD 2.0。
3. 源站有时钟、Date 与响应生成时间一致、用户代理向用户显示错误说明，是已接受的模型外事实，不是定理。
4. 完整 RFC 合规性包含人工规范审查，尚未全部转化为 Rocq 定理。

所有规范解释的统一结论仍为 OPEN，多解释判定见 [`hs-domain-iii-a-v1.md`](hs-domain-iii-a-v1.md) 与 [`hs-domain-f05-v1.md`](hs-domain-f05-v1.md) 第五节。

“NO 候选”（本文写成时 H1 的状态）只说明已有材料指向一条可能的失步执行，**没有在 HS 的执行域里构造，也没有证明它满足该域的全部义务**。它不改变任何一格的 OPEN。

**一条审计原则。** HS 的执行域与 RFC 合规域之间有两种偏差，后果不同：

| 偏差 | 含义 | 对 YES 的影响 | 对 NO 的影响 |
| --- | --- | --- | --- |
| 过宽 | 域里有 RFC 不允许的执行（例如没有检查消息格式） | 无害：YES 仍然成立 | NO 的见证须另外核对它满足相应的 RFC 义务 |
| 过窄 | 域排除了 RFC 允许的执行 | **YES 不能推到 RFC 合规域** | 无害 |

下面每一项都标出偏差方向。只有“过窄”的项会阻止最终的 YES。

## 五、HTTP/1.1

### 5.1 当前执行域的完整定义

HS 的 HTTP/1.1 结论分属两套互不包含的执行模型：

| 模型 | 定义 | 用于 | 层 |
| --- | --- | --- | --- |
| 请求方向报文流 | `HSProto.ProtoExec`（HS-Proto v1.0）：发送方是 `HSSpec.SpecSends`，接收方是 `ReqFwd.be_spec` 族，执行是 H1-v8 | SD 1.0 请求走私 NO | L2 |
| HF 双端连接 | `HFConn.JRun`：客户端 `HFClientConn.KStep` 与服务器 `HFServerConn.SStep` 交替，两端的字节互为前缀 | HCC v1、HCC-X 的判定 | L1 |

HF 双端连接上的各层执行域：

```
ExecBase  := HFConn.JRun c d jfresh (k, s)                                  (HSHccFix.ExecBase)
ExecRfc   := LimitsOk (k_lim d) ∧ 每个服务器步骤满足 RefusalStep           (HSHccFix.ExecRfc)
ExecPolicy:= ExecRfc ∧ 每个服务器步骤满足 CloseOn408                        (HSHccFix.ExecPolicy)
DomKeep   := ExecPolicy ∧ 每个客户端步骤满足 NoDriftStep                    (HSFixed.DomKeep)
DomShould := DomKeep ∧ 服务器级别为 Should                                  (HSFixed.DomShould)
DomBoth   := ExecRfc ∧ 两端级别都为 Should                                  (HSBoth.DomBoth)
DomRange  := DomBoth ∧ 每条响应状态码在 100–599                             (HSFinal.DomRange)
```

HF 的级别 `HFContext.level` 有 `Lax`、`Must`、`Should` 三档，`HFContext.obeys` 给出它们的次序。所以三种执行域在 HF 里有现成的对应物：

| 目标执行域 | 现有的最近对应 | 差别 |
| --- | --- | --- |
| MUST 域 | `ExecRfc`，两端级别 ≥ `Must` | 现有任何定义都没有单独写出它；`ExecRfc` 不约束客户端级别 |
| SHOULD 域 | `HSBoth.DomBoth` | 已冻结为 HS 的一个域；`DomRange` 再加状态码范围 |
| 接收方域 | 无 | 见 HSD-H1-11 |

**SD 2.0 一侧没有任何 HTTP/1.1 的桥。** HS 的 `theories/HS*.v` 中只有 `HSH3Core` 引用 TR 模块（HS 主线 2026-12-30 核对）。

### 5.2 每项限制及其依据

| 编号 | 限制 | 位置 | 类别 | 依据 | 偏差 |
| --- | --- | --- | --- | --- | --- |
| HSD-H1-01 | 一条连接，两端，没有代理 | `HFConn.JRun` | SCOPE | — | — |
| HSD-H1-02 | 服务器的拒绝只用限额规则允许的状态码，限额有依据 | `HFLimits.LimitsOk`、`HFLimits.RefusalStep` | RFC-M | RFC 9112 §2.2、§6.3 的拒绝义务（例如 §6.3 第 4、5 项 MUST 回 400 并关闭） | 无 |
| HSD-H1-03 | 408 之后关闭连接 | `HFLimits.CloseOn408` | POLICY | 已裁定为额外部署策略。RFC 9112 §9.5 只说超时 SHOULD 优雅关闭 | 过窄：凡用到它的结论只是条件结论 |
| HSD-H1-04 | 客户端每步不“漂移” | `HSClose.NoDriftStep`（`HSIdle.Drifts` 的否定） | RFC-S（候选） | 对应 RFC 9112 §9.2：没有未答请求时收到的数据 MUST NOT 当作有效响应，SHOULD 关闭连接；漂移是不关闭而丢弃。是否严格对应 SHOULD 未逐条核对 | 过窄，只允许用于 SHOULD 域 |
| HSD-H1-05 | 两端级别为 Should | `HFContext.obeys` | RFC-S | HF 的级别定义 | SHOULD 域的定义本身 |
| HSD-H1-06 | 状态码在 100–599 | `HSFinal.DomRange` | RFC-M | RFC 9110 §15 规定状态码为 100–599 的三位整数 | 无 |
| HSD-H1-07 | 客户端只写出规范写法的请求 | `HFClientConn.KStep` 的 `K_start` 要求 `ReqOctets strict` | GAP-HF（待核对） | RFC 9112 §2.2、§5 允许 OWS、chunk 扩展等多种写法；HS-II-A 的 `RfcSends` 比它宽，但不在双端模型里 | **过窄** |
| HSD-H1-08 | 只考虑客户端收全、已归档全部响应的执行 | `HSSides.ClientSeen` | 不可接受 | 属于“只考虑正常完成”。现在只出现在 HS-V-C 的条件定理里 | **过窄** |
| HSD-H1-09 | 两端分帧一致 | `HFMulti.Framings` | 不可接受 | 属于“预设消息边界一致”。`HSBoth.dom_should_framings_no` 已证明域推不出它 | **过窄**，只能作为证明方法 |
| HSD-H1-10 | 写方的写出声明是承诺，早于实际发送 | SD 2.0 对 HTTP/1.1 的提取 | SD | [`sd2-scope.md`](sd2-scope.md) 第五节 | — |
| HSD-H1-11 | 客户端不能写任意字节 | `JRun` 要求服务器读到的是客户端的输出 | PROOF | 接收方域需要；服务器一侧的 `SStep` 本身接受任意到达字节（`W_arrive`） | 接收方域无法表达 |

### 5.3 标准允许而模型尚未表达的行为

| 编号 | 行为 | RFC 依据 | 等级 | 现状 |
| --- | --- | --- | --- | --- |
| HSD-H1-G1 | 规范写法之外的合法请求写法 | RFC 9112 §2.2、§5、§7.1 | 发送方 MAY 的自由度 | 见 HSD-H1-07 |
| HSD-H1-G2 | 只用 LF 结尾的行 | RFC 9112 §2.2：接收方 MAY 把单独的 LF 当作行结束 | MAY | HS-II-C 的接收方族有 `lenient_req`；双端模型的客户端不写 |
| HSD-H1-G3 | 同时带 Transfer-Encoding 与 Content-Length 的请求 | RFC 9112 §6.1：服务器 MAY 拒绝或只按 Transfer-Encoding 处理，无论哪种 MUST 在响应后关闭连接；§6.3 第 3 项 | MUST（关闭） | 发送方不产生，接收方域里才会出现 |
| HSD-H1-G4 | 响应方向的边界承诺 | — | — | SD 2.0 未定义（[`sd2-desync.md`](sd2-desync.md) 第四节）；类别 SD |
| HSD-H1-G5 | 长度为零的消息 | — | — | SD 2.0 无法表达其边界；类别 SD |

HF 已有、只是 HS 还没有用到的：提前响应（`W_early`，RFC 9110 §10.1.1、RFC 9112 §9.3）、协议切换（`W_switch`，RFC 9110 §7.8）、1xx、以关闭定界的响应、流水线（RFC 9112 §9.3.2）、拒绝并跳过（`K_skip`）。这些属于 PROOF，不需要 HF 扩展。

### 5.4 为完成证明额外引入的安全前提

| 前提 | 用在 | 类别 |
| --- | --- | --- |
| `HFLimits.CloseOn408` | HS-IV 的冻结域 | POLICY |
| `HFMulti.Framings` | HS-IV、HS-V 的归属定理 | 不可接受，只作证明方法 |
| `HSSides.ClientSeen`、`SORead.STRun` 的稳定性 | HS-V-C 的运行级条件定理 | 不可接受（执行范围） |
| `HSExec.PrefixStable`、`HSLife.RestStable` | HS-III 的请求方向结论 | 后者在 HS-IV-A 冻结域上由接收方族推出，不再是附加前提 |

### 5.5 可以由已有定理消除的限制

| 限制 | 路径 | 状态 |
| --- | --- | --- |
| SD 2.0 一侧 L3 为空 | 见下面的“HTTP/1.1 接入冻结 SD 2.0 的路线” | PROOF；HSD-II-A |
| HSD-H1-09 `Framings` | HS-V-C 已证明排除 `Viol` 的五项义务不含它 | 在 SD 2.0 一侧需要重新确认 |
| HSD-H1-11 接收方域 | 服务器一侧单独的 `SRun`，输入任意 | PROOF；客户端消息的登记沿用第一节约定 2 |

**HTTP/1.1 接入冻结 SD 2.0 的路线（评审 HSD-F03）。** 冻结目标是 `TRUnits.Desync_u`，即 `Desync` 再加上无来源消费 `D_unsourced`。`TRDesync.core_is_no_desync` 与 `TRPledge.pledged_core` 的结论都只到 `Desync`，单独使用只能得到较弱的版本。完整接入需要依次核对并复用：

| 步 | 定理 | 得到什么 | 须核对的点 |
| --- | --- | --- | --- |
| 1 | `HFXRun.xlift_from`（推论 `HFXRun.xlift`） | `JRun` 的整段执行提升为一条 `XRun`，已有事件不变 | HS 的域（`HSHccFix.ExecRfc` 等）是否从 `jfresh` 出发 |
| 2 | `QARead.run_std`、`QABound.solid_std` | `XRun` 即 HF 读取规则下的 `QARead.Run`，规则满足 `Solid` | — |
| 3 | `TRShape.run_shape` | 执行满足 `Shape` | — |
| 4 | `TRPledge.pledged_core` | 含请求方向边界承诺：`Core (Wire_ t) ⇔ ¬Desync (deeds_ t)` | 承诺的读取规则是不是 HF 的标准规则 |
| 5 | `TRUnits1.sourced1`、`TRUnits1.asked1` | 在 `Shape` 下，客户端取用的单位都在服务器写出的某条消息里；服务器开始取用的请求都在某个已开始的请求里 | 这两条定理陈述在 `deeds1` 上，第 4 步在 `deeds_` 上，须确认两者的 `Used`、`Got` 事实相同 |
| 6 | `TRUnits.units_core` | 由第 4 步与第 5 步得到 `Core (With_units …) ⇔ ¬Desync_u` | HTTP/1.1 还没有 `With_units` 的实例（`Took`、`Unsent` 尚未定义），须新写；冻结文档 `docs/sd2-x.md` 说明 HTTP/1.1 一侧不登记无来源单位，因为第 5 步使它恒为空 |

完成时必须写明结论**同时覆盖**边界承诺（第 4 步）与无来源消费（第 5、6 步）。只完成第 1 到 4 步时，结论是 `Desync` 上的较弱版本，不能称为已接入冻结的 SD 2.0。另外，HF 的服务器按次序作答；任意次序作答的形式是 `TRMade.formal_exact`，本阶段不需要。

### 5.6 需要 HF 扩展的协议语义

| 编号 | 缺什么 | 依据 | 状态 |
| --- | --- | --- | --- |
| HSD-H1-07 | 双端模型里的客户端按 RFC 文法的全部写法写请求，而不只是规范写法 | RFC 9112 §2.2、§5、§7.1 | 先请 HF 线确认 `K_start` 的 `strict` 是有意的范围选择还是缺口 |

### 5.7 空闲超时的 408（HSD-H1-C1）：已归档为 NO

**结果（2026-12-30）。** 下面五项都已证明，报文与关闭义务也已核对，用户批准 H1 的 MUST、SHOULD 两格为 NO，限定见第四节。以下保留 HSD-I 时的分析与裁定。

| 项 | 内容 |
| --- | --- |
| 情形 | 服务器在没有收到任何请求字节时因超时写出 408；客户端恰有一个请求已经在途中。客户端把这条 408 当作该请求的响应 |
| RFC 9112 §9.2 | 第一段（没有 BCP 14 关键词）说明 HTTP/1.1 靠响应到达的次序与请求的次序对应。第二段的 MUST **只针对有多个未答请求的客户端**：按发送次序维护未答请求列表，把收到的响应关联到第一个尚未收到最终响应的请求。第三段：连接上**没有**未答请求时收到的数据，客户端 MUST NOT 当作有效响应，并 SHOULD 关闭连接 |
| 这对候选意味着什么 | 候选里的客户端恰有一个未答请求，第二段与第三段的 MUST 都不直接适用。客户端把 408 关联到那一个请求，依据只是第一段的次序对应，不是 MUST。因此不能写成“客户端按 MUST 关联”；MUST 域与 SHOULD 域里客户端是否**必须**、**可以**还是**不得**这样做，要先从第一段推出，这是 HSD-II-B 的第一项工作 |
| RFC 9110 §15.5.9 | 408 表示服务器在愿意等待的时间内没有收到完整请求。条文明确考虑了客户端有请求尚在传输中的情形，允许它重发（MAY），并说明 HTTP/1.1 下请求的边界丢失时当前连接不可再用 |
| RFC 9112 §9.5 | 超时 SHOULD 优雅关闭；没有条文禁止在空闲时写出 408 |
| SD 2.0 的判定 | 若客户端确实把 408 用作那个请求的答复，是归属失步：响应不是为它产生的。[`sd2-desync.md`](sd2-desync.md) 第三节以此为例 |
| 已有见证 | `TRKindEx.idle_astray`：**经过代理**的执行，源站用 HF 的标准规则。HS 的单连接域里没有这条见证 |

裁定（评审第三节）：在下面五项都完成之前，HSD-H1-C1 维持 OPEN，不称为“协议允许”：

1. 单连接执行可达；
2. 双端满足对应的 MUST 或 SHOULD 合规要求（含上面对 §9.2 第一段的判定）；
3. 冻结的独立失步定义 `Desync_u` 成立（经 5.5 的路线）；
4. 结论不依赖代理引入的额外行为；
5. 失步事实来自客户端实际**使用**这条响应，而不只是服务器产生或客户端收到 408。

若五项成立，MUST 域与 SHOULD 域的答案是 NO；“408 之后关闭”（HSD-H1-03）不能消除它，因为竞争发生在 408 写出之前。这条候选只涉及那一条连接本身。

## 六、HTTP/2

### 6.1 当前执行域的完整定义

```
H2Normal t s L := HFXH2Free.IRun t s ∧ ∀ e, HFXH2Into.Behaves (pol e) (limit e) e t (L e)
                                                                             (HSH2Origin.H2Normal)
```

`IRun` 只搬运字节：两端各自说出带含义的字节、写出、到达、读取，可以拒绝、停写、结束、离开；读方对字节的理解不由写方决定。`Behaves` 是一端自己的义务：说出与读到的都是合法的帧（`framed`），按 HF 的 HPACK 规则解码（`understand`），流状态按 HF 的状态机推进（`Speaks`、`Learns`），GOAWAY 的编号不上升。

HS-VI-B、HS-VI-C 在这个域上证明了流隔离、字段读取一致、消息切分给出的生命周期（`HSH2Core.subs_front` 等）。HS 里还没有接到 SD 2.0 的定理。**冻结的单连接入口已经存在**（评审 HSD-F02）：`TRUnits2.src2_core : Core (Src2 t) ⇔ ¬Desync2 t`，对任意 `t : list iev` 成立，不带前提；`H2Normal` 用的正是 `HFXH2Free` 的 `iev`，所以它直接适用于 `H2Normal` 的每条执行。`Desync2` 是 `TRUnits.Desync_u` 在 `TRFreeRun.free_deeds` 上的实例，已含无来源消费。

### 6.2 每项限制及其依据

| 编号 | 限制 | 位置 | 类别 | 依据 | 偏差 |
| --- | --- | --- | --- | --- | --- |
| HSD-H2-01 | 一条连接，两端 | `IRun` | SCOPE | — | — |
| HSD-H2-02 | 帧合法、HPACK 按序解码每个头块 | `Behaves`（`framed`、`understand`） | RFC-M | RFC 9113 §4.3：头块 MUST 作为整体按序处理，解码错误 MUST 当作连接错误；RFC 7541 §2.2 | 无。`HFXH2FreeEx.skipped` 说明漏解头块会造成静默读错 |
| HSD-H2-03 | 流状态按状态机推进 | `Speaks`、`Learns` | RFC-M | RFC 9113 §5.1 | 无 |
| HSD-H2-04 | GOAWAY 编号不上升 | `Learns` 的 `Le_bye` | RFC-M | RFC 9113 §6.8 | 无 |
| HSD-H2-05 | 没有流量控制、SETTINGS 内容、并发流数、优先级 | `IRun`、`Behaves` 不检查 | — | RFC 9113 §5.1.2、§6.5、§6.9 | 过宽 |
| HSD-H2-06 | 不检查消息格式（伪头部、`content-length` 与 DATA 长度之和） | `HFH2Message` 单独判断 | — | RFC 9113 §8.1.1、§8.3：格式错误 MUST 当作流错误，中间方 MUST NOT 转发，客户端 MUST NOT 接受 | 过宽；NO 的见证须核对 |
| HSD-H2-07 | 只有 HTTP/2 帧层的事实，HTTP/2 帧的线上格式不由 SD 检查 | SD 2.0 | SD | [`sd2-scope.md`](sd2-scope.md) 第三节 | — |
| HSD-H2-08 | 重置一致性条件要求两端都发或都不发 RST_STREAM | `HSH2Cond.Faithful` 的 `f_both_reset` | 不可接受 | 属于“排除取消、重置”。RFC 9113 §8.1 允许服务器答完后单方发送 RST_STREAM(NO_ERROR)，客户端 MUST NOT 因此丢弃响应 | **过窄**；目前只用在条件定理里 |
| HSD-H2-09 | 接收方域：一端 `Behaves`，另一端任意 | 可直接写成 `IRun t s ∧ Behaves … Server t (L Server)` | PROOF | — | 尚未定义 |

### 6.3 标准允许而模型尚未表达的行为

| 编号 | 行为 | RFC 依据 | 现状 |
| --- | --- | --- | --- |
| HSD-H2-G1 | 服务器推送 | RFC 9113 §8.4 | HF 有 `HFH2Push`，HF-X 的执行没有 PUSH_PROMISE |
| HSD-H2-G2 | CONNECT 与隧道 | RFC 9113 §8.5 | 执行里没有（`HSH2Core.no_tunnel`） |
| HSD-H2-G3 | 扩展 CONNECT | RFC 8441 | 没有 |
| HSD-H2-G4 | 请求被拒绝而未处理（REFUSED_STREAM、GOAWAY 之后的流） | RFC 9113 §8.7 | 错误码不用来区分结束原因（[`hf-x-iv-v1.md`](hf-x-iv-v1.md) 第九节） |
| HSD-H2-G5 | 响应的生成来源（为哪个请求生成） | RFC 9113 §8.1：响应在请求所在的流上发送 | 连接事件里只有流号与位置，没有生成原因；与 HTTP/3 同一问题，见 HSD-H3-G6 |

### 6.4 为完成证明额外引入的安全前提

| 前提 | 用在 | 类别 |
| --- | --- | --- |
| `HSH2Cond.Faithful` | HS647 条件定理 | 不可接受（HSD-H2-08） |
| “答完再重置”记作请求方向的中止 | HS-F305 未裁定的映射 | 尚未是前提；裁定前不能说 `Living` 误拒合法执行 |
| 切分与实际响应实例一致 | HS-F307 | PROOF，OPEN |

### 6.5 可以由已有定理消除的限制

| 限制 | 路径 | 状态 |
| --- | --- | --- |
| SD 2.0 一侧 L3 为空 | 直接实例化 `TRUnits2.src2_core`：`H2Normal t s L ⇒ (Core (Src2 t) ⇔ ¬Desync2 t)`。不需要经过代理的九种组合（`TRFreePair.nine_units_core`），也不需要先转换到 `WRun`（`HFXH2Into.into_run`） | PROOF；HSD-II-C。这只确认等价式适用，L3 因此不再为空，但 YES 或 NO 仍要判定 `¬Desync2` 本身 |
| HSD-H2-05 过宽 | 不必消除：只影响 NO 的见证 | — |

### 6.6 需要 HF 扩展的协议语义

| 编号 | 缺什么 | 依据 |
| --- | --- | --- |
| HSD-H2-G1 | HF-X 执行中的 PUSH_PROMISE 与推送流 | RFC 9113 §8.4 |
| HSD-H2-G2、G3 | CONNECT 与扩展 CONNECT 的隧道字节 | RFC 9113 §8.5、RFC 8441 |
| HSD-H2-G4 | RST_STREAM 与 GOAWAY 的错误码进入结束原因 | RFC 9113 §7、§8.7 |
| HSD-H2-G5 | 待 HS671 对 HTTP/3 的裁决；若裁定为 HF 缺口，HTTP/2 同样登记 | RFC 9110 §3.4、RFC 9113 §8.1 |

## 七、HTTP/3

以 PR 1006 的分支为准。F357 的更正由 HS 主线在同一 PR 中完成：B 阶段拿不到传输层结束通知 `CEnd`，而 HTTP 读方的完整声明 `CDone` 只要求存活，仍可提前发生。

### 7.1 当前执行域的完整定义

```
H3Dom t s      := HFXH3Free.XRun t s ∧ 执行触及的每个流号合法                  (HSH3Dom.H3Dom)
H3Fit t s c b d e :=
     H3Dom t s
   ∧ H3Budgeted AtClient t c b d e        (* 客户端：编码器 (c, b)，解码器 (d, e) *)
   ∧ H3Budgeted AtServer t d e c b                                            (HSH3Fit.H3Fit)
H3Budgeted w t c b d e :=
     Out（写方）∧ In_（读方）∧ Final ∧ OneControl
   ∧ 宣告 (d, e) ∧ 采纳 (c, b) ∧ EarlyStatic                                    (HFXBudget.H3Budgeted)
```

接入 SD 2.0 时，执行再加上两端的声明 `CEnd`、`CDone`，成为 `HFXH3End.CRun` 的连接（`HSH3Core.lift_ends`）。四层的现状：

| 层 | 内容 |
| --- | --- |
| L1 | `HFXH3Free.XRun`，加声明后为 `HFXH3End.CRun` |
| L2 | `HSH3Fit.H3Fit` |
| L3 | 满足 `TRExact3.Full_frames`、`TRExact3.One_way`、`TRExact3.Done_then` 的连接，冻结的 `TRUnits3.src3_core` 适用 |
| L4 | `HSH3Fit.fit_t`、`HSH3Part.par_t`、`HSH3Mix.mix_t`、`HSH3Cut.cut_t` 四条，`HSH3Core.fit_core_iff` 等四条等价式 |

### 7.2 每项限制及其依据

| 编号 | 限制 | 位置 | 类别 | 依据 | 偏差 |
| --- | --- | --- | --- | --- | --- |
| HSD-H3-01 | 一条连接，两端 | `XRun` | SCOPE | — | — |
| HSD-H3-02 | 流号在 62 位之内 | `HSH3Dom.H3Dom` | RFC-M | RFC 9000 §2.1 | 无 |
| HSD-H3-03 | QPACK 编码器与解码器的义务 | `HFXH3Plays.Out`、`In_` | RFC-M | RFC 9204 §2.1.1、§2.1.2、§2.2.2.1、§2.2.2.2、§4.4 | 无 |
| HSD-H3-04 | 放弃一条流后不再读它的字段块 | `HFXH3Joint.Final` | RFC（无关键词） | RFC 9204 §2.2.2.2 的操作含义，没有独立的 MUST NOT（[`hf-x-vii-v1.md`](hf-x-vii-v1.md) 第八节）。`HFXH3JointEx.final_needed` 说明缺它会读错 | 须登记它不是 BCP 14 义务 |
| HSD-H3-05 | 每端只有一条控制流 | `HFXConform.OneControl` | RFC-M | RFC 9114 §6.2.1 | 无 |
| HSD-H3-06 | 容量与阻塞上限由 SETTINGS 宣告并采纳 | `HFXBudget.H3Budgeted` | RFC-M | RFC 9204 §3.2.3、§5；RFC 9114 §7.2.4 | 无 |
| HSD-H3-07 | 读到对端 SETTINGS 之前只用静态表 | `HFXBudget.EarlyStatic` | RFC-M | RFC 9204 §3.2.3（1-RTT） | 排除 0-RTT，见 HSD-H3-G1 |
| HSD-H3-08 | 不检查消息格式（帧序、Content-Length 与 DATA 长度之和） | F356 已把它与消息结构分开 | — | RFC 9114 §4.1：帧序错误 MUST 当作连接错误；§4.1.2：格式错误 MUST 当作流错误，客户端 MUST NOT 接受 | 过宽 |
| HSD-H3-09 | 服务器发起的双向流不当作错误 | `HSH3Dom` 不禁止 | — | RFC 9114 §6.1：客户端 MUST 当作连接错误 H3_STREAM_CREATION_ERROR | 过宽 |
| HSD-H3-10 | 写出的帧不为空 | `TRExact3.Full_frames`，现为逐条执行验算 | PROOF | SD 2.0 的 `Good3` 条件之一 | 见 7.5 |
| HSD-H3-11 | 声明 `CEnd`、`CDone` 人工选定，排在全部字节事件之后 | `HSH3Core.acts` | 不可接受（作为最终前提） | 证明的是“存在满足要求的声明扩展”，不是“参与方实际发生的全部声明”（HS-F359） | **过窄**：任意位置、任意允许的声明没有覆盖 |
| HSD-H3-12 | 接收方域：一端 `H3Budgeted`，另一端任意 | 可直接写出 | PROOF | — | 尚未定义 |
| HSD-H3-13 | 响应归属由流号给定 | `TRConn3.N_for`，附 `TRConn3.Unasked_at` 的时序条件 | 待 HS671 裁定 | RFC 9114 §4.1：响应在请求所在的流上发送 | 若裁定为预设，属“预设事务归属正确”，不可接受 |
| HSD-H3-14 | 同一条流的多个最终响应 | SD 2.0 的提取不能表达 | SD | RFC 9114 §4.1：最终响应之后的另一条响应 MUST 当作格式错误 | 合规两端不产生；接收方域里会出现 |

### 7.3 标准允许而模型尚未表达的行为

| 编号 | 行为 | RFC 依据 | 现状 |
| --- | --- | --- | --- |
| HSD-H3-G1 | 0-RTT：客户端按记住的 SETTINGS 编码 | RFC 9204 §3.2.3；RFC 9114 §7.2.4.2 | `EarlyStatic` 只描述 1-RTT；HFX-O5 条件闭合 |
| HSD-H3-G2 | 服务器推送 | RFC 9114 §4.6 | 没有 |
| HSD-H3-G3 | CONNECT 与扩展 CONNECT | RFC 9114 §4.4；RFC 9220 | 没有 |
| HSD-H3-G4 | GOAWAY 及其后被拒绝的请求 | RFC 9114 §5.2、§4.1.1（H3_REQUEST_REJECTED 只用于未处理的请求） | 执行有帧，没有连接关闭与拒绝的语义 |
| HSD-H3-G5 | 读方在流结束前提前宣告消息完整 | RFC 9114 §4.1：流的关闭表示最终消息的结束；端点 SHOULD 在收到足够内容时开始处理部分消息 | `HFXH3End.done_anywhere` 允许任意时刻插入 `CDone`。它是否属于 MUST 域没有条文直接回答，判定是 HS670 与 F357 的任务；在裁定前它让 MUST 域过宽 |
| HSD-H3-G6 | 响应的生成来源 | RFC 9110 §3.4；RFC 9114 §4.1 | HS671 第三问：现有 HF-X 若缺生成来源，登记为 HF 的表达能力缺口 |

### 7.4 为完成证明额外引入的安全前提

| 前提 | 用在 | 类别 |
| --- | --- | --- |
| `TRExact3.Full_frames` | 四条等价式 | PROOF（HS-F358 建议由域推出） |
| `HSH3Core.one_way_pair` 要求两端使用相同的预算与解析限制 | `One_way` | 可消除（HS-F358：`HSH3Core.one_way_in` 足以支持分别的参数） |
| 声明位置与清单（HSD-H3-11） | `Prompted`、`Done_then` 按构造成立 | 不可接受，HS670 须分别研究声明存在性与任意允许声明下的安全性 |

### 7.5 可以由已有定理消除的限制

| 限制 | 路径 | 状态 |
| --- | --- | --- |
| `Full_frames` | `HFXH3Plays.Out` 的每个写出分支都要求 `read_unit` 成功，`HFXH3Units.unit_nonempty` 排除空输入上的成功解析 | HS-F358，HS 主线负责 |
| `one_way_pair` 的同参数要求 | `HSH3Core.one_way_in` | HS-F358，HS 主线负责 |
| L4 到 L3、L2 | 四条执行的判定不能推广；推广的目标是第一节的三种执行域 | HS670 之后 |

### 7.6 需要 HF 扩展的协议语义

| 编号 | 缺什么 | 依据 |
| --- | --- | --- |
| HSD-H3-G1 | 0-RTT 两个阶段之间的连续执行与容量切换 | RFC 9204 §3.2.3 |
| HSD-H3-G2 | 推送流与 PUSH_PROMISE | RFC 9114 §4.6 |
| HSD-H3-G3 | CONNECT 的隧道字节 | RFC 9114 §4.4、RFC 9220 |
| HSD-H3-G4 | GOAWAY 与请求拒绝的语义 | RFC 9114 §5.2、§4.1.1 |
| HSD-H3-G6 | 待 HS671 裁定 | RFC 9110 §3.4 |

### 7.7 须先裁定是否合规的候选：响应先于请求（HSD-H3-C1）

| 项 | 内容 |
| --- | --- |
| 情形 | 服务器在读到该流请求的任何内容之前开始写响应，客户端把它当作答复 |
| SD 2.0 的判定 | 归属失步（`TRDesyncThree.ahead1_astray`；`TRAhead3.attributed_is` 说连接上的归属失步只有这一种） |
| 传输层 | 客户端尚未创建该流时，RFC 9000 §19.8 要求以 STREAM_STATE_ERROR 结束连接，所以不会被读作答复。客户端已创建流、服务器尚未读到请求时，传输层不排除（[`sd2-desync.md`](sd2-desync.md) 第七节） |
| HTTP/3 | RFC 9114 §4.1 允许服务器在请求全部到达之前给出完整响应，条件是响应不依赖尚未收到的部分。不依赖请求的任何部分是否满足这个条件，条文没有直接回答 |
| 须区分的三种情形 | 评审第三节：（甲）请求尚未全部收到；（乙）服务器尚未开始读取该流的请求；（丙）响应实际上没有任何请求来源。§4.1 的条文直接覆盖（甲）；能否延伸到（乙）、（丙）需要规范解释，三者不能等同 |
| 裁定 | 暂不判定为标准允许。规范审查交 HS671 与 HF 线共同处理（HS 主线负责），本文不再推进 |
| 之后 | 属于 MUST 域时，HTTP/3 的 MUST 域答案是 NO；不属于时，登记为接收方域的问题 |

## 八、跨版本的共同项

| 编号 | 项 | 类别 | 涉及 |
| --- | --- | --- | --- |
| HSD-X-01 | 接收方域里，任意字节的发送方写出了哪些消息 | SD | 三个版本；沿用第一节约定 2，不修改冻结定义 |
| HSD-X-02 | 长度为零的消息没有位置 | SD | 三个版本 |
| HSD-X-03 | 缓存复用与请求合并 | SCOPE（本阶段） | SD 2.0 的执行没有；授权关系 `May` 须来自规则 |
| HSD-X-04 | 代理与跨版本转换 | SCOPE | RT 线已有条件结论；HS 先按单连接研究 |
| HSD-X-05 | MUST 域上 $Desync_u$ 与接收方域谓词 $D_{\mathrm{recv}}^{S}$、$D_{\mathrm{recv}}^{C}$ 的关系 | PROOF | 三个版本；没有它，接收方域的 YES 不能推出 MUST 域的 YES（第一节约定 1） |

## 九、下一阶段的安排

用户在 PR 1009 的评审里排定了下一阶段（2026-12-30）。目标是九格中出现第一个有充分规范依据的 YES 或 NO；得到 NO 并写明需要什么额外条件，同样是 HS 要的结果。

| 优先级 | 任务 | 验收目标 | 承担 |
| --- | --- | --- | --- |
| P0 | HSD-II-A | HTTP/1.1 接入冻结的 SD 2.0（5.5 的路线，同时覆盖边界承诺与无来源消费） | 执行域审计线 |
| P0 | HSD-II-B | HTTP/1.1 空闲 408 的单连接规范判定（5.7 的五项） | 执行域审计线 |
| P0 | HS670 | HTTP/3 四条执行的实际安全判定 | HS 主线 |
| P0 | HS671 | HTTP/3 事务来源与流号归属的关系；HSD-H3-C1 的规范审查一并处理 | HS 主线 |
| P1 | HSD-II-C | 用 `TRUnits2.src2_core` 接入 HTTP/2（6.5） | 执行域审计线 |
| P1 | HSD-II-D | 写出三个版本、两个方向的接收方域及对应谓词（第一节约定 2，HSD-X-05） | 执行域审计线 |

HSD-H1-07 仍须请 HF 线确认，HF 扩展的优先级按 5.6、6.6、7.6 排。

HS670、HS671、F354–F359 不在本文范围，由 HS 主线完成。
