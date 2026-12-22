# fv-http

fv-http 用 Rocq 研究 HTTP 请求走私。当前端与后端处理同一段数据时，它们是否认同每条请求从哪里开始、在哪里结束，以及它属于哪次转发？

我们用 **Profile** 描述组件行为，用 **SD** 定义请求边界与归属的完整性。核心问题是，能否仅凭这些抽象判断组合系统的安全性，并解释已公开的请求走私现象？

## 研究目标

- **表达能力**　Profile 是否保留了判断指定安全性质所需的信息？
- **可靠性与完备性**　SD 与独立提出的安全标准是否等价？
- **可判定性**　在哪些组合上，统一算法能保证终止并给出正确判断？
- **解释能力**　同一套 Profile 和 SD 能解释多少历史案例，无需为个案添加规则？

## 当前进展

在 HTTP/1.1 模型中，我们已证明，两个符合模型中 RFC 规则的解析器若都接受同一输入，就会切出相同的请求边界。项目也已在部分组件组合上证明了有条件的安全保证。

[Profile v3](docs/p3-final.md) 与 [SD v1.0](docs/smuggling-core-v1.md) 是当前候选，四项目标尚未同时得到验证。现有证明受模型假设约束，尚未覆盖完整部署。[历史评价](docs/ev-v6.md)仅支持部分解释。

本仓库不开展真实软件的漏洞挖掘、复现或利用研究。

## 快速开始

```sh
nix develop
dune build
dune test --force
scripts/check-assumptions.sh
```

[研究目标与公式](docs/research-goals.md) · [已证结果](docs/results.md) · [假设与局限](docs/limitations.md) · [开发指南](CONTRIBUTING.md)
