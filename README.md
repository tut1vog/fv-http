# fv-http

fv-http 使用 Rocq 研究 HTTP 请求走私。我们用 **Profile** 描述组件的安全相关行为，用 **SD** 定义请求边界与归属的完整性，并研究如何把组合模型中的安全保证传递给具体实现。

> 能否用同一套 Profile 和 SD 解释有代表性的历史请求走私现象？在什么条件下，仅凭这些抽象就能可靠、完备地判断指定的安全性质，并对组合系统给出保证终止的判定算法？

本仓库研究形式化定义、数学证明、实现建模、模型内见证和已公开的历史研究。真实软件的漏洞挖掘、复现及利用研究不在项目范围内。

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

[路线图中的原始终极命题](docs/roadmap.md)要求准确表达全部安全相关行为，并对任意有限合法组合可判定。这里把表达要求限定到指定性质，单独研究可判定范围，并增加历史评价约束。两种目标的结论不能直接互推。

**四项要求尚未同时得到验证。** [Profile v3](docs/p3-final.md) 与 [SD v1.0](docs/smuggling-core-v1.md) 是当前候选。[此前的独立评价](docs/ev-v6.md)仅支持部分历史解释，尚不能据此给出两者的联合强解释覆盖率。

| 研究线 | 主要任务 |
| --- | --- |
| MT | 研究安全性质的保留、SD 与独立标准的对应及可判定范围 |
| EVAL | 独立评价历史解释能力，记录证据来源、分歧和局限 |
| 主线 | 验证具体实现与 Profile 的符合性，明确模型保证传递到实现所需的前提 |

## 核心贡献

| 研究方向 | 核心贡献 |
| --- | --- |
| HTTP Semantics | RFC 9112 的关系式主规范与可执行参考解析器；HTTP/2、HTTP/3 的线格式、帧层、HPACK/QPACK 与降级翻译；异步、连接池、多路复用与流式转发的执行语义 |
| Smuggling Definition | 与协议无关的请求走私定义：在良构 HTTP/1.1 上与经典定义等价，并能从五个独立的安全原则重新推出 |
| Implementation Profiles | 把 RFC 允许的实现差异写成参数化 profile；nginx、HAProxy、Node.js、Pingora、curl 的函数模型，以及 Envoy、Tomcat、Apache、Go 等的 profile |
| Compositional Security | 前端写出、后端读入的配对不走私定理，统一在一个组合定理下；覆盖 H2/H3 降级、WAF、连接池与流式转发 |
| Implementation Refinement | nginx 请求解析与上游写出的 VST 证明经桥接定理连到函数模型；HAProxy、curl 的部分 C 代码证明 |
| Assurance & Validation | L1–L4 证据等级、逐条假设审计与冻结清单；可以否定结论的独立评价；用 h2spec、RFC 附录等独立用例对照抽取的模型 |

## 理论架构

实线是 Rocq 中已证的关系，虚线是概念对应（人工形式化、读源码或审计）。逐条关系见 [`docs/architecture.md`](docs/architecture.md)。

```mermaid
flowchart TD
    A["HTTP RFCs"] -.->|人工形式化 + 规约验证| B["Formal Semantics"]
    B -->|已证| C["Implementation Profiles"]
    F["Implementation Code"] -->|VST 证明| G["Refinement Proofs"]
    G -->|已证：精化| C
    C -->|已证| D["Composition & Traces"]
    S["Smuggling Definition"] --> E["Security Properties"]
    D -->|已证| E
    H["Empirical Evidence"] -.-> I["Assurance Assessment"]
    E -.-> I
    G -.-> I
```

## 已证明的结果与局限

以下都是 Rocq 定理，`theories/` 中不含 `Admitted`，不依赖公理：

1. **RFC 选择不产生接受时的边界歧义。** 任何两个 RFC profile 接受同一输入时切出相同的边界（`Ambiguity.req_unique`）；参考解析器留在 RFC 关系内（`Main.spec_sound`）。
2. **走私定义是保守扩展。** 协议无关的定义在良构 HTTP/1.1 上与经典定义等价（`SDConsolidate.h1_msg_boundary`）。
3. **组合不走私。** 配对、H2/H3 降级与实现状态机层面的链级安全（`ImplSecure.impl_chain_secure`）。
4. **黑盒观测有上限。** 观测只能缩小候选 profile，不能独立确立实现语义（`UpperEvidence.consistency_not_coverage`）。

```coq
(* 同一输入上，任何两个 profile 接受时切出的边界相同；请求只在字段值的 SP 串长度上可能不同 *)
Theorem req_unique : forall p q x r1 rest1 c1 r2 rest2 c2,
  Req p x r1 rest1 c1 -> Req q x r2 rest2 c2 -> req_sim r1 r2 /\ rest1 = rest2.
```

**关键假设。** 结论都关于模型。推到真实程序要求模型与实现一致：除 nginx 的部分函数有代码层证明外，多数实现是函数模型或读源码写的 profile，配对定理大多只到 L1。模型内见证不说明真实软件存在漏洞。详见 [`docs/limitations.md`](docs/limitations.md) 与 [`docs/assurance.md`](docs/assurance.md)。

## 覆盖范围

| 对象 | 语义 / 函数模型 | Profile | 精化证明 | 代码级证明 |
| --- | :-: | :-: | :-: | :-: |
| HTTP/1.1（RFC 9112） | ✓ | ✓ | — | — |
| HTTP/2、HTTP/3 | ✓ | ✓ | — | — |
| nginx | ✓ | ✓ | ✓ | ✓ VST（部分函数） |
| HAProxy、curl | ✓ | ✓ | ✓ | ✓ VST（部分函数） |
| Node.js、Pingora | ✓ | ✓ | ✓ | — |
| Envoy、Tomcat、Apache、Go | — | ✓ | — | — |

## 快速开始

```sh
nix develop
dune build
dune test --force
python3 scripts/check-axioms.py
```

代码层证明的工具链与 CI 说明见 [`CONTRIBUTING.md`](CONTRIBUTING.md)。

## 文档导航

| 文档 | 用途 |
| --- | --- |
| [`docs/results.md`](docs/results.md) | 完整研究成果 |
| [`docs/architecture.md`](docs/architecture.md) | 理论架构 |
| [`docs/theory-guide.md`](docs/theory-guide.md) | 理论阅读指南 |
| [`docs/theorems.md`](docs/theorems.md) | 定理索引 |
| [`docs/limitations.md`](docs/limitations.md) | 假设与局限 |
| [`docs/roadmap.md`](docs/roadmap.md) | 后续研究方向 |
| [`docs/structure.md`](docs/structure.md) | 源码结构 |
| [`CONTRIBUTING.md`](CONTRIBUTING.md) | 开发与贡献规范 |
