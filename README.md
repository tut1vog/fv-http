# fv-http

fv-http 是一个使用 Rocq 对 HTTP 协议语义、报文分帧与请求走私安全性质进行形式化研究的开源项目。

项目旨在建立机器可验证的 HTTP 安全理论基础，为协议设计、实现验证、安全评估及独立的安全研究提供理论依据。

本仓库专注于形式化定义、数学证明、实现建模、模型内见证及公开研究成果的理论分析。针对真实软件的漏洞挖掘、漏洞复现及利用研究不属于本仓库的研究范围。

## Why fv-http?

请求走私涉及 HTTP 组件之间的请求边界完整性失效，经典情形是两个组件对同一串字节切出不同的请求边界。fv-http 试图回答一个关于 HTTP 安全形式化的核心科学问题：

> 是否存在一个具有充分安全表达能力的 HTTP 行为抽象体系，以及一个可靠、完备的形式化请求走私定义，使得在明确的研究域与假设下，能够仅依赖抽象语义建立指定的安全保证，并确定这些保证的有效可判定范围？

研究域（实现、合法组合方式与假设）和独立安全标准族 $\mathcal Q$ 在选择候选之前确定，不随候选缩小。 $W$ 是研究域中所有合法实现组合的执行， $\alpha$ 把执行映射到抽象观察，Profile 空间 $\mathcal P$ 给出抽象语义， $\mathrm{SDsafe}$ 是抽象观察上的走私安全定义。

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

目标是确定 $\mathcal D$ 的边界，空的 $\mathcal D$ 不算回答。Profile 个数有限，不意味着状态空间有限。

**更强的目标。** 终极命题进一步要求 Profile 空间准确表达每个实现的全部安全相关行为，并对任意有限组合可判定。指定的安全保证一般不需要这么强的表达能力，但它仍是本项目保留的理论目标，陈述与进展见 [`docs/roadmap.md`](docs/roadmap.md)。

**当前研究状态。** [Profile v3](docs/p3-v1.md)（[已冻结](docs/p3-final.md)）与 [SD v1.0](docs/smuggling-core-v1.md) 是当前的候选抽象模型与候选安全定义；冻结的是定义与陈述，不是它们满足上述性质的结论。各方向已有部分结果（[`docs/results.md`](docs/results.md)），但**核心问题与终极命题都尚未解决**，也尚未证明这两个候选对一般 HTTP 研究域中的走私安全标准充分。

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
scripts/check-assumptions.sh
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
