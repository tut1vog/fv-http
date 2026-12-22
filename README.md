# fv-http

fv-http 是一个使用 Rocq 对 HTTP 协议语义、报文分帧与请求走私安全性质进行形式化研究的开源项目。

项目旨在建立机器可验证的 HTTP 安全理论基础，为协议设计、实现验证、安全评估及独立的安全研究提供理论依据。

本仓库专注于形式化定义、数学证明、实现建模、模型内见证及公开研究成果的理论分析。针对真实软件的漏洞挖掘、漏洞复现及利用研究不属于本仓库的研究范围。

## Why fv-http?

请求走私涉及 HTTP 组件之间的请求边界完整性失效，经典情形是两个组件对同一串字节切出不同的请求边界。fv-http 试图回答一个关于 HTTP 安全形式化的核心科学问题：

> 是否存在一个具有充分表达能力的 HTTP 实现 Profile 空间，以及一个可靠、完备的请求走私形式化定义，使得对于该空间中任意有限 Profile 组合，其请求走私安全性均可被有效判定？

```math
\exists\,\mathcal P,\mathrm{SD},D,\quad
\mathrm{Expressive}(\mathcal P)
\;\land\;\mathrm{Adequate}(\mathcal P,\mathrm{SD})
\;\land\;\mathrm{Decidable}(\mathcal P,\mathrm{SD},D)
```

其中 $\mathcal P$ 为 HTTP 实现的 Profile 空间，$\mathrm{SD}$ 为形式化请求走私安全定义，$D$ 为安全判定算法。实现域 $\mathcal I$、合法组合方式 $\mathcal C_n$、独立安全标准 $Q$ 及观察要求在选择候选 $\mathcal P$ 之前确定，不随候选模型缩小；命题相对于它们成立与否，是本项目的研究对象。

**1. Expressiveness（可表达性）** 研究范围内的任意 HTTP 实现，能否由某个 Profile 准确表示其安全相关行为？$\approx_{\mathrm{sec}}$ 要求在任意合法组合上下文中保持对应，而不只是单体行为一致。

```math
\forall I\in\mathcal I,\;\exists P\in\mathcal P,\quad I\approx_{\mathrm{sec}}P
```

**2. Soundness & Completeness（可靠性与完备性）** 对任意合法的 Profile 组合，形式化走私定义能否准确刻画其所有可能执行中的走私安全性质？$Q$ 是独立于 SD 提出的安全标准（不由 SD 定义），$\alpha$ 是执行轨迹到 SD 观察模型的抽象映射。

```math
\forall n\geq1,\;\forall\mathbf P\in\mathcal P^n,\;\forall C\in\mathcal C_n,\;
\forall t\in\mathrm{Traces}(C(\mathbf P)),\quad
Q(t)\iff\mathrm{SDsafe}(\alpha(t))
```

**3. Decidability（可判定性）** 对具有有效编码的任意有限 Profile 组合，是否存在统一的、保证终止且正确的判定算法？这里的 $D$ 就是顶层命题中存在量化的算法。逐轨迹的等价不自动给出系统级可判定性；有限个 Profile 也不意味着组合系统的状态空间有限。

```math
\mathrm{TotalComputable}(D)\;\land\;
\forall n\geq1,\;\forall\mathbf P\in\mathcal P^n,\;\forall C\in\mathcal C_n,\;
\bigl(D(C,\mathbf P)=\mathrm{true}
\iff\forall t\in\mathrm{Traces}(C(\mathbf P)),\;\mathrm{SDsafe}(\alpha(t))\bigr)
```

**当前研究状态。** [Profile v3](docs/p3-v1.md)（Profile 3.0，已于 P3-FINAL 冻结，见 [`docs/p3-final.md`](docs/p3-final.md)）与 [SD v1.0](docs/smuggling-core-v1.md) 是当前的候选实现模型与候选安全定义；冻结的是 Profile 3.0 的定义与陈述，不是它满足终极命题三个性质的结论。项目在三个方向上已有部分形式化结果（见下文与 [`docs/results.md`](docs/results.md)），**尚未证明完整的终极命题**，也不主张这两个候选已满足全部三个性质。元理论分支 MT 研究这些候选的理论能力与适用边界，以及三个性质之间的关系，包括表达能力与可判定性之间可能的权衡，和不同受限模型下能获得的理论保证。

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
