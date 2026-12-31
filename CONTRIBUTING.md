# 开发与贡献规范

本文收录 fv-http 的开发规范（原在 README 中）。项目定位与核心贡献见 [`README.md`](README.md)，主要研究成果见 [`docs/results.md`](docs/results.md)。

## 研究范围

- 本仓库仅承载形式化研究及相关验证工作。
- 允许研究具有现实安全意义的理论问题，并明确说明研究成果的适用范围、证明前提及局限性。
- 严格区分模型内反例、实现层证据与现实安全结论。
- 不提交未公开漏洞信息、漏洞利用代码及相关敏感研究材料。
- 独立开展的应用安全研究由其所属项目自行管理，不构成本仓库的依赖或交付内容。

## 任务登记

研究按安全问题组织，先提出问题，再决定需要的模型。新任务使用[统一编号](docs/research-goals.md#安全问题与编号)，写明它回答的安全问题、所属层次与优先级；启动一项证明前，先说明[缺少它会失去什么安全知识](docs/research-goals.md#哪些证明值得投入)；已有编号继续有效，不改写历史引用。验收标准见[如何验收](docs/research-goals.md#如何验收)。

目标与总裁决只在[统一登记](docs/research-goals.md#统一目标与总裁决)维护，SK、DELTA、FS 都引用它。研究 PR 要做到：

- **写明对应的行。** 在 PR 说明中引用问题、基线与判据，支撑工作写明它服务于哪一行、哪项义务。
- **同一 PR 更新登记。** 改变了裁决、首要义务、承接支线，或新增了计入某一行的证据时，同步更新登记表。没有改变时，在说明中写“总裁决不变”。
- **如实写局部交付。** 写出定理的真实前提、量化范围，以及它与目标执行之间还缺什么对应。局部结论可以通过验收，但不能写成整体 YES。
- **不自行改目标。** 模型表达不了、证明覆盖不到的可达行为登记为义务。修订基线须按[目标怎样确定](docs/research-goals.md#target-rules)写明差异与依据。
- **未合入的结果不计入。** 依赖其他未合入 PR 的结论，合入之后再更新裁决。

## 文档维护

- **按结论维护入口。** 改变证明范围、前提、判断或待解决的关键问题时，在同一 PR 更新受影响的[结果](docs/results.md)、[架构](docs/architecture.md)、[定理](docs/theorems.md)、[局限](docs/limitations.md)、[路线图](docs/roadmap.md)或[阅读路径](docs/theory-guide.md)。同一结论在同一执行域内演进时更新原条目。不同适用域、反例、冻结基线和未解除的前提分别保留。
- **详细过程留在 PR 中。** 只有复核结论必需的设计裁决、证据与证明说明才进入长期文档。更新 [docs/entry/](docs/entry/README.md) 中的源片段，生成区由合入流程重建。移出历史记录时给出固定提交链接，检查仍在使用的定理、证据、登记和构建入口。
- **退役的成果由历史提交保存。** 已经退役的研究成果，不再要求 HEAD 持续维护其构建、检查、登记和文档。只要能够通过固定历史提交完整复核，就满足历史保存要求。锁定提交和退役清单见 [docs/history.md](docs/history.md)。
- **留在 HEAD 的文件至少满足一项。** 它定义当前研究对象；证明当前仍然主张的结论；被这些定义或证明实际依赖；提供现行结论不可缺少的证据或验证；或者解释当前有效的设计决定、研究范围或未解决问题。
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

全部检查由 GitHub 在 PR 上和合入前运行；代码层证明在合入后的 main 上构建，手动发起的全量运行再全部重做一遍。三个实现的代码层证明（`nginx-vst`、`haproxy-vst`、`curl-vst`）与同一内核的端到端构建（`nginx-e2e`）从干净检出用各自的工具链构建，不依赖任何其他仓库（[`implementations/README.md`](implementations/README.md)）。代码层证明按目标增量构建：只构建输入指纹没有被 main 上的可信运行验证过的目标，nginx 每个单元一台 Runner；手动触发和发布时全量构建（[`docs/ci.md`](docs/ci.md)）。

## 推送与合入 main

- **研究分支随时推送。** 每条研究线推送到自己的长期分支，推送前只跑与改动相关的检查（例如 `make check-td`、`pr-check.py <组>`）。不需要合并 main，不需要通过记录。
- **完整检查由 GitHub 运行。** 开发中的 PR 保持草稿，只跑约 1 分钟的 `fast`；阶段完成后标为可评审，GitHub 跑全部检查，评审和下一阶段的开发同时进行。
- **合入 main 用 `land` 工作流，不直接点合并。** 它把一个或几个 PR 合到当前的 main 上，对结果跑全部检查，再把这个提交推成 main；请求依次处理，所以不会因为别人先合入而重跑（[`docs/ci.md`](docs/ci.md) 第 11 节）。只在关键节点合入：阶段闭合或冻结、其他研究线需要这部分成果，或研究负责人要求。
- VST、`nginx-e2e` 与 `validation` 在合入后的 main 上运行：**改到它们的输入时，合入后要查看那次 main 运行；main 变红时先修好，再合入下一个改到同一处的 PR。**
- 新增目录、模块入口或重要依赖变化时更新[目录说明](docs/structure.md)。同一目录下新增普通文件可在模块入口中说明，保留机器登记与检查要求。
