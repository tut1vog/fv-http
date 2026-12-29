# fv-http 的研究目标

## 研究范围

fv-http 研究两类请求走私成因。

- **协议设计与规范限定不足。** 即使各组件都遵守规范，协议设计、语义歧义或规范留给实现的选择是否仍会影响组合后的安全性质？
- **实现偏差。** 组件对 HTTP 规则的误解、不完整实现或兼容性处理如何影响这些性质？

**区分协议交互与程序缺陷。** 正常并发、流式处理和事件先后顺序只要影响 HTTP 行为，就属于研究范围。若某个现象只有在内存破坏、数据竞争或其他程序级未定义行为发生时才会出现，原则上将其排除。判断依据是现象成立所需的条件，单凭实现使用多线程或问题出现在 C 代码中无法决定归属。

每项研究在选择候选前明确执行范围及所需的程序正确性假设。这些假设不能预先要求实现完全遵守 HTTP 规范，否则会排除要研究的实现偏差。具体定理的适用域可以更窄，须单独说明。

## 核心目标

> 建立具有现实解释能力的 HTTP Desync 形式化安全定义，在统一的 HTTP 协议与通信执行语义上，研究协议本身以及具体实现组合能够提供哪些安全保证，并以经过验证的语义差异解释实现行为与协议保证之间的关系。

核心研究对象是 HTTP 协议语义（HF）、通信执行语义（HF-X）与安全定义（SD）。具体实现通过与标准语义的差异接入，见[语义差分](semantic-delta.md)。

**SD 的目标与 Desync 的定义。** HTTP Desync 是指，在实际发生的 HTTP 通信过程中，参与方已经作出的消息分界、协议状态、事务身份或消息归属解释，无法共同成立于同一条符合实际通信因果关系的事务历史中。定义适用于已建立忠实历史对应的执行域；没有这种对应的执行登记为域外或建模缺口。内容、表示或授权错误本身不是 Desync，由独立的完整性性质处理。已冻结的 SD v1.0 与 HCC-X 不因此改变。见 [SD-TR-V-D](sd-tr-v-d.md)。SD 2.0 的前一版候选为 `TRCore.Core`：每项义务从相应解释不可撤回的时刻起生效，归属按八位组的实际来源判断。`TRWhen.Sync2` 保留作对照。候选暂不冻结，见 [SD-TR-V-E](sd-tr-v-e.md)；充分性的检验结果与剩余缺口见 [SD-2.0-I](sd2-i.md)。以事务生命周期修订后的 `TRDown.Core2` 已采用为主候选并固定为研究基线，见 [SD-2.0-II](sd2-ii.md)；它与实际执行的对应、以及它看不到的客户端归档错误，见 [SD-2.0-III](sd2-iii.md)。补上客户端归档之后的 `CoreD` 已采用为主候选，见 [SD-2.0-IV](sd2-iv.md)；它的修订（`TRMend.CoreN`）、完整代理执行上的形式，见 [SD-2.0-V](sd2-v.md)。这些结果汇总为 [SD 2.0 的 HTTP/1.1 实例](sd2-h1.md)；SD 2.0 的目标是对任意受支持的 HTTP 版本及其跨版本代理组合给出统一的事务安全性质，在 HTTP/2、HTTP/3 与跨版本组合验证之前保持候选状态。不依赖具体版本的核心见 [SD-2.0-VI](sd2-vi.md)。

### 三个核心命题

记 $H$ 为标准语义， $\mathrm{Viol}$ 为安全定义判定的违反， $H\oplus\Delta_I$ 为实现 $I$ 的差分模型。 $\oplus$ 目前是建模思路，没有一般定义。

**命题 A（协议安全性，HS）。** 若无条件的形式不成立，就寻找附加条件 $C$。 $C$ 必须有独立于安全定义的依据，不能由“没有违反”反推。

```math
\forall e\in\mathrm{Exec}(H),\quad C(e)\Rightarrow\neg\mathrm{Viol}(e)
```

**命题 B（实现语义对应，IV、REF）。** 实现的相关执行都被差分模型覆盖，并且安全观察如实保留。

```math
\mathrm{Sem}(I)\preceq H\oplus\Delta_I
```

**命题 C（实现组合安全性，IV、RS、RT）。** 对给定的实现组合，研究它是否成立，以及成立所需的条件。不要求有判定任意组合的统一算法。

```math
\forall e\in\mathrm{Exec}(H_{I_1}\parallel\cdots\parallel H_{I_n}),\quad\neg\mathrm{Viol}(e)
```

命题 A 与 C 说的是“没有违反”，不包括“通信已经完成”。命题 B 说的是语义对应与观察保留，本身不要求实现安全。安全定义与独立安全事实之间的对应，是每项安全结论的前提：只证明“没有判为违反”，不能说明定义没有漏判。各命题哪些已证、哪些开放，见[三个命题的现状](semantic-delta.md#三个命题的现状)。

### 研究重点

| 优先级 | 研究目标 | 研究线 |
| --- | --- | --- |
| P0 | 安全定义的现实解释能力与独立安全意义 | SD-II、SD-TR |
| P0 | 协议语义与通信执行语义的完整性 | HF、HF-X |
| P0 | 协议本身能够提供的安全保证（命题 A） | HS |
| P1 | 具体实现的语义对应与差分建模（命题 B） | IV、REF |
| P1 | 具体系统的组合安全证明（命题 C） | RS、RT、IV |
| P2 | 从已有差分中提取公共 Profile | 暂无，条件见[语义差分](semantic-delta.md#何时提取公共-profile) |
| P3 | 受限域内的自动判定 | 暂无 |
| 长期开放 | 通用 Profile 的存在性与一般可判定性 | MT（冻结） |

优先级不改变各研究线自己的冻结与重启条件。IV 与 RT 已闭合，TD 已暂停，这张表不表示重新启动它们；IV 的差分试点 IV-XI 已于 2026-12-28 启动，其余 IV 方向仍冻结，见 [`iv-xi.md`](iv-xi.md)。

# 候选抽象理论的研究目标

以下各节针对“用公共 Profile 加统一判定算法”的候选理论，也就是项目前两个阶段的目标。定义、编号与比较规则保持不变，继续约束 [第二阶段](phase-2.md) 与已冻结的评价；它们不再是项目整体的前提。

## 研究优先级

**解释能力 > 表达能力 > 可判定性 > 可靠性与完备性（SD 与独立标准的完整等价）。**

这个顺序用于候选抽象理论之间的比较，不是项目整体的优先级。优先检验候选能否在独立历史材料上解释已知现象，再看同一抽象能否在研究域内统一保留所需信息。随后考察统一算法适用的范围，最后评价 SD 与独立标准的双向对应。下文沿用原有定义编号。

**可靠性是声称安全保证的前提。** 对于下文的安全谓词，若要由 SD 推出独立标准 $Q_s$ 下的安全性，必须在声明的范围和假设下证明

```math
\forall t\in W,\quad \mathrm{SDsafe}(\alpha(t))\Rightarrow Q_s(t).
```

只证明这一方向时，可以报告相应的单向保证，不能声称完整等价。历史案例上的高覆盖率不能代替该证明。将模型保证用于具体实现还需证明相应的实现符合性。

**联合命题仍要求同一候选同时满足四项条件。** 优先级用于处理阶段性取舍，不改变联合命题的真值条件，也不预设四项不可兼得。

## 四项研究目标

先固定研究域（实现、合法组合与环境假设）、独立安全标准族 $\mathcal Q$、历史评价集 $\mathcal H$ 和评价规则。候选模型应在同一研究域内同时满足以下四项要求。

$W$ 是研究域中所有合法实现组合的执行， $\alpha$ 把执行映射到抽象观察，Profile 空间 $\mathcal P$ 给出抽象语义， $\mathrm{SDsafe}$ 是抽象观察上的走私安全定义。

**1. Security Expressiveness（安全表达能力）** 抽象是否保留了判断每项指定安全性质所需的信息？

```math
\forall Q\in\mathcal Q,\;\exists F_Q,\;\forall t\in W,\quad Q(t)\iff F_Q(\alpha(t))
```

$F_Q$ 对研究域中的所有实现统一，不随实现改变。这等价于：观察相同的执行，在 $Q$ 上真值相同（`MTSufficiency.obs_sufficient_iff`）。

**2. Soundness & Completeness（可靠性与完备性）** 对指定的走私安全标准 $Q_s\in\mathcal Q$，SD 是否就是正确的抽象谓词？ $Q_s$ 与 SD 各自独立提出，互不由对方定义；从右到左是可靠性，从左到右是完备性。

```math
\forall t\in W,\quad Q_s(t)\iff\mathrm{SDsafe}(\alpha(t))
```

**3. Guarantees & Decidability（抽象保证与可判定范围）** 若实现组合 $C(\mathbf I)$ 的观察都是 Profile 组合 $C(\mathbf P)$ 的观察，SD 的可靠性就把抽象语义上的安全证明迁移到实现。其中哪些组合 $\mathcal D$ 存在统一的、保证终止且正确的判定算法 $D$？

```math
\forall(C,\mathbf P)\in\mathcal D,\quad
D(C,\mathbf P)=\mathrm{true}
\iff\forall o\in\mathrm{Obs}(C(\mathbf P)),\;\mathrm{SDsafe}(o)
```

要求判定域及其编码明确，目标是确定 $\mathcal D$ 的边界，空的 $\mathcal D$ 不算回答。Profile 个数有限，不意味着状态空间有限。

**4. Explanatory Adequacy（历史解释能力）** 从公开材料提取事实后，能否只用冻结的 Profile 和 SD 解释案例，无需在推理时查阅产品源码或加入案例专属规则？

对每个案例 $h$，用 $A_h(\mathcal P)$ 表示符合已记录事实的合法抽象解释集合。事实编码与待核对的独立结论 $y_h$ 分开，禁止把结论作为建模前提。令 $V_{\mathrm{SD}}(a)$ 为按统一规则从解释 $a$ 得到的判定，无法判定不计作一致。以 $K(h)$ 表示有明确的独立结论，缺失时两种解释均不成立。

```math
\begin{aligned}
\mathrm{Weak}(h) &\iff K(h)\land\exists a\in A_h(\mathcal P),\quad V_{\mathrm{SD}}(a)=y_h \\
\mathrm{Strong}(h) &\iff K(h)\land A_h(\mathcal P)\ne\varnothing
\land \bigl(\forall a\in A_h(\mathcal P),\quad V_{\mathrm{SD}}(a)=y_h\bigr)
\end{aligned}
```

弱解释表明至少一种解释与历史结论相容。强解释还要求所有符合事实的解释都支持该结论。对预先固定的非空有限评价集和阈值 $0<\tau\leq 1$，我们提出以强解释覆盖率衡量历史解释能力。

```math
\mathrm{Explanatory}_{\tau}(\mathcal P,\mathrm{SD},\mathcal H)
\iff
\frac{|\{h\in\mathcal H\mid\mathrm{Strong}(h)\}|}{|\mathcal H|}\geq\tau
```

缺少独立结论的案例留在分母中，单列为证据不足，不计入强解释。评价时分别报告证据不足、无合法表示、解释分歧与结论不符。机器证明可以核对编码后的推论，历史材料的真实性和代表性仍需独立审查。

## 联合目标与研究进展

在预先指定的非空判定域 $\mathcal D$ 上，我们研究下列联合命题。 $\alpha$ 由候选抽象方案给出， $D$ 必须在该域上可计算且总是终止。

```math
\begin{aligned}
\exists\,\mathcal P,\alpha,\mathrm{SD},D,\quad
&\mathrm{Expressive}_{\mathcal Q}(\mathcal P,\alpha)\\
{}\land{}&\mathrm{Adequate}_{Q_s}(\alpha,\mathrm{SD})\\
{}\land{}&\mathrm{Decidable}_{\mathcal D}(\mathcal P,\mathrm{SD},D)\\
{}\land{}&\mathrm{Explanatory}_{\tau}(\mathcal P,\mathrm{SD},\mathcal H)
\end{aligned}
```

[路线图中的原始终极命题](roadmap.md)要求准确表达全部安全相关行为，并对任意有限合法组合可判定。这里把表达要求限定到指定性质，单独研究可判定范围，并增加历史评价约束。两种目标的结论不能直接互推。

**四项要求尚未同时得到验证。** [Profile v3](p3-final.md) 与 [SD v1.0](smuggling-core-v1.md) 是当前候选。[此前的独立评价](ev-v6.md)仅支持部分历史解释，尚不能据此给出两者的联合强解释覆盖率。

| 研究线 | 主要任务 |
| --- | --- |
| MT | 研究安全性质的保留、SD 与独立标准的对应及可判定范围 |
| EVAL | 独立评价历史解释能力，记录证据来源、分歧和局限 |
| JD | 第二阶段主线：规定[怎样检验解释能力](phase-2.md)，据此决定候选的保留、修订或重新设计 |
| EB | 建设[与候选无关的评价基准](eb-v1.md)，区分候选不足与历史证据不足 |
| 主线 | 验证具体实现与 Profile 的符合性，明确模型保证传递到实现所需的前提 |

## HTTP 协议形式化的目标

HF 研究线独立于上面的联合命题。它的目标是一套完整、准确、自洽的 HTTP 形式化规约，使开发者无需查阅原始 HTTP RFC，仅依据形式化规约及明确声明的外部依赖，即可独立实现合规的客户端、服务器及代理。最终验收必须同时满足规范追溯（HF-L1）、语义完整性（HF-L2）与实现充分性（HF-L3）；可执行规约（HF-L4）可选。影响合规实现的协议义务，不能仅凭登记不形式化的理由关闭。独立实现实验归 HF-VIII。全文见 [`hf-goals.md`](hf-goals.md)。这些层次与其他研究线的 L1–L3 证据等级无关。
