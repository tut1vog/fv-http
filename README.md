# fv-http

fv-http 用 Rocq 研究 HTTP Desync。沿着一条经过代理的通信，三方能否对消息在哪里结束、协议处于什么状态、每条响应究竟回答了哪个请求给出相容的解释？

例如，两次请求得到内容完全相同的响应。只比较字节，无法区分代理按正确顺序交付和交换两条响应的情况。判断事务归属还需要知道每条响应为谁生成，又被用作谁的答复。

## 从哪里开始

| 研究问题 | 入口 |
| --- | --- |
| RFC 允许哪些行为，执行中记录了哪些事实？ | [协议形式化目标](docs/hf-goals.md) · [HTTP/3 响应来源](docs/hf-x-g10.md) |
| 什么算失步？ | [SD 定义](docs/sd2-definition.md) · [SD 2.0 冻结范围](docs/sd2-freeze.md) · [SD 2.1 发布记录](docs/sd2-1-release.md) · [SD 2.2 发布记录](docs/sd2-2.md) · [SD 2.3 发布记录（当前正式版本）](docs/sd2-3.md) · [历史评价](docs/sd2-x-a-report.md) |
| 实现如何选择、偏离或扩展标准语义？ | [语义差分](docs/semantic-delta.md) · [部署和配置](docs/delta-i.md) |
| 协议与具体组合分别能保证什么？ | [协议执行域](docs/hs-domain-audit-v1.md) · [HAProxy → nginx](docs/iv-xiv-a.md) · [nginx → nginx](docs/iv-xv.md) |
| 怎样核查一个结论？ | [定理](docs/theorems.md) · [前提与局限](docs/limitations.md) · [可信基](docs/assurance.md) |

## 核心成果

**HTTP/1.1 标准安全性。** 在已批准的空闲 408 规范解释下，即使双方遵守 MUST 和 SHOULD，仍可能出现 SD 2.0 定义的事务归属失步。失步见证已由 Rocq 证明，完整规范合规性还依赖人工审查和三项模型外事实。其他规范解释下的统一结论仍然开放。见[判定与依据](docs/hs-domain-f05-v1.md)。

**SD 2.1。** 保留统一的五项事务一致性条件和独立失步定义，进一步区分响应的生成来源、代理的实际取材与客户端的实际使用，支持 HTTP/1.1、HTTP/2、HTTP/3 及其九种代理组合。见[发布记录](docs/sd2-1-release.md)。

**SD 2.2。** 五项条件与独立失步定义不变，修正了两处判定：HTTP/1.1 响应的结束位置以实际写出的内容为准，HTTP/3 请求从流上第一个完整帧起存在。九种代理组合的核心等价已重新证明，与 SD 2.1 的差异有完整刻画。已有的 SD 2.0、SD 2.1 裁决保持原归属，不自动继承。见[发布记录](docs/sd2-2.md)。

**SD 2.3，当前正式版本。** 五项条件与独立失步定义不变，新增对 HTTP/2 与 HTTP/3 服务器推送的支持，并区分“没有失步”与“证据足以支持安全结论”。没有推送的九种代理组合继续支持；代理处理推送的情形没有覆盖。见[发布记录](docs/sd2-3.md)。

## 怎样读结论

以 nginx → nginx 为例。对报告指定的 HTTP/1.1 客户端、代理与源站函数模型，已证明给定执行域内没有 SD 2.0 意义下的失步。把结论用于真实程序，还要证明程序执行由模型覆盖，包括响应的生成来源。其他配置和其他版本的 SD 要分别核对。

[研究目标](docs/research-goals.md)区分协议安全、实现对应和组合安全，列出每一项的验收依据。本仓库不开展真实软件的漏洞挖掘、复现或利用研究，范围见[开发指南](CONTRIBUTING.md#研究范围)。

## 快速开始

```sh
nix develop
scripts/build.sh
dune test --force
scripts/check-assumptions.sh
```

代码层证明使用独立工具链，见[构建说明](CONTRIBUTING.md#构建)。[早期研究索引](docs/research-goals.md#历史基线)保留公共抽象与候选比较的原始结论及其限制。
