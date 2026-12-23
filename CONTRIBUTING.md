# 开发与贡献规范

本文收录 fv-http 的开发规范（原在 README 中）。项目定位与核心贡献见 [`README.md`](README.md)，完整研究成果见 [`docs/results.md`](docs/results.md)。

## 研究范围

- 本仓库仅承载形式化研究及相关验证工作。
- 允许研究具有现实安全意义的理论问题，并明确说明研究成果的适用范围、证明前提及局限性。
- 严格区分模型内反例、实现层证据与现实安全结论。
- 不提交未公开漏洞信息、漏洞利用代码及相关敏感研究材料。
- 独立开展的应用安全研究由其所属项目自行管理，不构成本仓库的依赖或交付内容。

## 文档维护

- **研究阶段完成时同步入口文档。** 如果新增了核心理论成果、改变了证明边界或者消除了已有局限，就在同一个 PR 中同步更新相关入口文档：[`docs/results.md`](docs/results.md)、[`docs/architecture.md`](docs/architecture.md)、[`docs/theorems.md`](docs/theorems.md)、[`docs/limitations.md`](docs/limitations.md)、[`docs/roadmap.md`](docs/roadmap.md)、[`docs/theory-guide.md`](docs/theory-guide.md)，以及 [`docs/structure.md`](docs/structure.md) 中的文件说明。这样入口文档始终与源码一致，不需要周期性的集中整理。
- **按研究线增长的内容写在片段文件里。** 上述文档中按研究线增长的列表和表格由 [`docs/entry/`](docs/entry/README.md) 下的片段文件生成：只改自己研究线的片段文件，不要手改生成区域，合并后 main 自动汇总。
- **README 由人工维护。** 新增研究成果时不修改 README。README 只在项目定位、核心贡献或重大研究结论发生变化时更新，不出现内部研究批次编号。CI 会拒绝在 README 中加入生成区域（[`docs/entry/README.md`](docs/entry/README.md)）。
- **定理陈述与源码一致。** README、`docs/results.md` 与 `docs/theorems.md` 的 `coq` 代码块，以及入口文档中的 `模块.名字`，由 `scripts/check-readme-theorems.py` 在 CI 中与源码逐条比对。

## 证明

- `theories/` 与 `implementations/nginx/bridge/` 不含 `Admitted`，不依赖公理（`scripts/check-axioms.py`）；未完成的证明登记在对应文档中，不以 `Admitted` 留在源码里。
- 冻结的研究线（见 [`docs/architecture.md`](docs/architecture.md) 的冻结清单）不再修改其定义与陈述，新问题登记为开放问题。

## 构建

```sh
nix develop                    # Rocq 9.3、stdlib、stdpp、dune、OCaml（版本由 flake.lock 固定）
scripts/build.sh               # 编译全部证明与抽取（dune build，按内存限制并行）
dune test --force              # 回归语料
python3 scripts/check-axioms.py   # 没有 Admitted / 公理；全部检查：python3 scripts/pr-check.py

# 代码层证明（各自的工具链；CompCert 是非自由软件，需要 NIXPKGS_ALLOW_UNFREE=1 --impure）
nix develop --impure .#nginx   --command make -C implementations/nginx -j3
nix develop --impure .#haproxy --command make -C implementations/haproxy
nix develop .#vst --command bash implementations/curl/setup.sh && nix develop .#vst --command make -C implementations/curl
```

全部检查由 GitHub 在 PR 上和合入前运行；代码层证明在合入后的 main 上构建，每日再由 CI 全部重做一遍。三个实现的代码层证明（`nginx-vst`、`haproxy-vst`、`curl-vst`）与同一内核的端到端构建（`nginx-e2e`）从干净检出用各自的工具链构建，不依赖任何其他仓库（[`implementations/README.md`](implementations/README.md)）。代码层证明按目标增量构建：只构建输入指纹没有被 main 上的可信运行验证过的目标，nginx 每个单元一台 Runner；每日定时、手动触发和发布时全量构建（[`docs/ci.md`](docs/ci.md)）。

## 推送与合入 main

- **研究分支随时推送。** 每条研究线推送到自己的长期分支，推送前只跑与改动相关的检查（例如 `make check-td`、`pr-check.py <组>`）。不需要合并 main，不需要通过记录。
- **完整检查由 GitHub 运行。** 开发中的 PR 保持草稿，只跑约 1 分钟的 `fast`；阶段完成后标为可评审，GitHub 跑全部检查，评审和下一阶段的开发同时进行。
- **合入 main 用 `land` 工作流，不直接点合并。** 它把一个或几个 PR 合到当前的 main 上，对结果跑全部检查，再把这个提交推成 main；请求依次处理，所以不会因为别人先合入而重跑（[`docs/ci.md`](docs/ci.md) 第 11 节）。只在关键节点合入：阶段闭合或冻结、其他研究线需要这部分成果，或研究负责人要求。
- VST、`nginx-e2e` 与 `validation` 在合入后的 main 上运行：**改到它们的输入时，合入后要查看那次 main 运行；main 变红时先修好，再合入下一个改到同一处的 PR。**
- 新增文件在 [`docs/structure.md`](docs/structure.md) 中加一行说明。
