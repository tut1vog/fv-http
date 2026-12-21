# fv-http

fv-http 是一个使用 Rocq 对 HTTP 协议语义、报文分帧与请求走私安全性质进行形式化研究的开源项目。

项目旨在建立机器可验证的 HTTP 安全理论基础，为协议设计、实现验证、安全评估及独立的安全研究提供理论依据。

本仓库专注于形式化定义、数学证明、实现建模、模型内见证及公开研究成果的理论分析。针对真实软件的漏洞挖掘、漏洞复现及利用研究不属于本仓库的研究范围。

## Why fv-http?

请求走私源于两个 HTTP 组件对同一串字节切出不同的请求边界。它已被大量实测发现，但缺少严格的理论。本项目尝试回答：

- HTTP 请求走私能否被严格地形式化定义？
- HTTP/1.1 的歧义是否具有必然性？
- 能否证明特定 HTTP 组件组合满足安全性质？
- 如何衡量形式化模型与真实实现之间的差距？
- 在缺少源码的情况下，还能获得哪些安全保证？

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
