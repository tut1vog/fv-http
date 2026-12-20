# nginx 代码层证明移植到 fv-http

2026-12-19，fv-http 用到的 nginx 代码层证明从 fv-nginx 移植到 `implementations/nginx/`。移植完成后，fv-http 不再构建、导入或引用 fv-nginx，这些证明由 fv-http 维护。fv-nginx 继续存在，研究与 HTTP 无关的 nginx 程序验证，两个项目各自演进。

移植后 fv-http 的定位：一个独立、自包含的 HTTP 形式化验证框架，涵盖协议规范、实现模型、程序验证、语义精化、系统组合和安全性质证明。它只依赖 Rocq、VST、CompCert 这类通用基础设施，不依赖其他自行维护的验证仓库。

## 1. 结果

| 验收项 | 状态 | 依据 |
| --- | --- | --- |
| nginx 相关证明及必要依赖的选择性移植 | 完成 | 构建闭包的 14 个单元（第 2 节），`implementations/nginx/units.tsv` |
| nginx、HAProxy、curl 代码层验证采用统一的组织原则 | 完成 | `implementations/README.md`；HAProxy、curl 的目录只做了整体搬动 |
| 消除重复的纯模型定义 | 完成 | `implementations/nginx/model/` 是唯一一份；`check-port.py` 检查仓库里没有同名的第二份 |
| 消除对 fv-nginx 的构建、导入和证明依赖 | 完成 | 构建文件、脚本、CI 中没有 fv-nginx 检出或 `FV_NGINX`（`check-port.py` 第 3 项） |
| 不再需要跨仓库模型同步机制 | 完成 | `bridge/nginx/MANIFEST.sha256` 与 `check-impl-closure.py` 的 fv-nginx 侧检查已删除 |
| 移植前后定理、合同及公理依赖对照审计 | 完成，一致 | `tools/check-audit.py`、`audit-baseline.tsv` |
| 保留原始证明的来源及版本信息 | 完成 | `units.tsv`（每个文件的 fv-nginx 路径与 sha256）、`proofs/*/result.json`、`NOTICE` |
| 在不存在 fv-nginx 的干净环境中全量构建 | 完成 | CI 任务 `build`、`nginx-vst`、`haproxy-vst`、`curl-vst` |

## 2. 范围：传递依赖闭包

起点是 fv-http 实际用到的 nginx 证明：`docs/impl-closure-map.tsv` 的 M01–M19，每行指向 fv-nginx 的一个结果和其中的 VST 语句。闭包按 Rocq 的 `Require` 关系计算，不按文件名判断。

1. **构建闭包（已全部移植）**。每个 fv-nginx 结果自成一个 Rocq 工程（`-Q theories NginxFV`），它的证明只 `Require` 本结果 `theories/` 里的文件、clightgen 生成的 Clight，以及 VST、CompCert、Stdlib。所以闭包就是这 14 个结果的全部 `theories/*.v`（251 个文件，去重后 197 个）、生成 Clight 的 C 文件，以及唯一一个需要从发布源码切 C 的抽取脚本（`ngx_http_validate_host-proof`）。

2. **被调函数合同（不移植，列出）**。fv-nginx 的调用方证明以被调函数的合同（`result.json` 的 `uses`，称为 ideal）作为假设：调用方证明里写的是被调函数的 funspec，不导入任何被调函数的证明文件。`implementations/nginx/callee-contracts.tsv` 列出 14 个单元假设的 67 条合同：
   - 8 条由已移植的单元证明（例如 `ngx_http_request_body_chunked_filter-proof` 假设 `ngx_http_parse_chunked` 的合同，它由 `ngx_http_parse_chunked-proof` 证明）；
   - 18 条（14 个不同的合同）在 fv-nginx 中另有证明，例如 `ngx_hash_find`、`ngx_strlow`、`ngx_memcpy`、`ngx_log_error*`、`ngx_http_process_request_uri`、`ngx_http_set_virtual_server`。顺着它们的 `uses` 再展开，会到 regex、SSL、SNI、HTTP/3 的结果，共 49 个；
   - 41 条在任何地方都没有证明（内存分配、`ngx_recv` 等）。

   这些合同在移植前后都是调用方证明的假设，移植没有改变它们。把它们的证明也搬过来，并不会让任何 fv-http 定理少一个假设：要真正消掉一条假设，还需要机器检查调用方假设的合同被被调方证明的合同蕴含（`funspec_sub`）。目前 fv-nginx 里也没有这一步，`ngx_http_request_body_chunked_filter-proof` 的 `assumptions` 把它记为未完成的工作。这一步与移植无关，列在第 7 节。

3. **不移植的内容**：fv-nginx 的其余 462 个结果（mail、mp4、DAV、控制 API 等，以及不在 fv-http 证明路径上的其他 HTTP 结果）、研究文档、vault 元数据；以及 14 个单元里需要真实 nginx 构建或在真实软件上复现行为的文件（`findings/`、`*_repro.*`、`scripts/linux.sh`、`status_line_upstream.py`、`status_line_callers.sh`）。后一类按本项目「不在真实软件或环境中复现」的规则不移植，`units.tsv` 把它们记为 `not-ported`，并附原哈希。

## 3. 目录与组织

| fv-nginx（`results/<id>/`） | fv-http | 说明 |
| --- | --- | --- |
| `theories/Spec*.v`（只依赖 Stdlib、CompCert `Integers` 的纯模型） | `implementations/nginx/model/` | 17 个，各只有一个版本；dune 在 Rocq 9.3 下编译为 `NginxFV`，VST 单元构建时用同一份源文件 |
| 两个以上结果中逐字节相同的其余 `theories/*.v` | `implementations/nginx/proofs/_shared/` | 16 个 |
| 其余 `theories/*.v`（含同名不同内容的 `HdrDefs.v`、`PrhDefs.v`、`PrhLemmas.v`） | `implementations/nginx/proofs/<id>/` | |
| `result.json` | `implementations/nginx/proofs/<id>/result.json` | 原样，定理清单、假设、被调合同都在这里 |
| `c/*.c`、`scripts/extract.sh` | `implementations/nginx/clight/<id>/` | Clight 构建时生成，与 fv-nginx 相同 |
| `tests/`、差分测试脚本 | `implementations/nginx/difftest/<id>/` | 手写 C 副本的等价证据，不进 CI |
| `scripts/check.sh`、`tools/check-one.sh` | `implementations/nginx/tools/build-unit.sh`、`Makefile` | 步骤相同（第 4 节） |
| `tools/audit.py` | `implementations/nginx/tools/audit.py` | 除说明文字外原样 |
| fv-http `bridge/nginx/`（纯模型的固定副本与 `MANIFEST.sha256`） | 删除 | 由 `model/` 取代 |
| fv-http `bridge/theories/` | `implementations/nginx/bridge/` | 文件内容不变，dune theory 仍是 `FvNgxBridge` |
| fv-http `bridge/difftest/` | `implementations/nginx/bridge-difftest/` | |
| fv-http `bridge/compcert/` | `common/compcert/` | CompCert 整数库的副本，与实现无关 |
| fv-http `haproxy-c/`、`vst/` | `implementations/haproxy/`、`implementations/curl/` | 整体搬动；HAProxy 的 devShell 并入根目录 `flake.nix`（`.#haproxy`） |

Rocq 模块的逻辑名没有改变（`NginxFV.*`、`FvNgxBridge.*`、`FvHttp.*`），所以没有任何证明文件需要修改。`.v` 文件注释里的旧路径（如 `bridge/nginx/`）保持原样，避免改动 Profile 等冻结的文件；对应关系以上表为准。

**一份权威定义。** 纯模型只有 `model/` 里一份源文件。fv-http 的桥接证明（Rocq 9.3，dune）与 VST 证明（Rocq 9.1.1，`nix develop .#nginx`）引用同一个模块 `NginxFV.SpecX`，由两个工具链分别编译同一份源文件。两个工具链的统一（让 VST 也在 Rocq 9.3 上运行）是另一件事，见第 7 节。

## 4. 证明强度的保持

移植不使用以下任何手段：把证明换成公理，把已证明的合同改成外部假设，弱化前置或后置条件，删除组合证明需要的依赖，用简化模型替换真实的 Clight AST。逐项的依据：

1. **逐字节相同**。`units.tsv` 记录每个文件在 fv-nginx `6cc6359` 中的 sha256。`build-unit.sh` 把每个单元的文件放进 `_build/<id>/theories/` 时逐个核对哈希，所以每个单元编译的文件集合与 fv-nginx 中该结果的 `theories/` 完全相同：同样的文件、同样的字节。CI 中的 `scripts/nginx-port/check-port.py` 也核对一遍。
2. **同一个 Clight**。Clight 仍由 clightgen 从同一份 C 生成，工具链与 fv-nginx 检查时相同：CompCert 3.18，配置为 `arm64-macosx`，预处理器是目标为 `arm64-apple-macos11` 的 clang，不构建运行时库，与 fv-nginx 的 `docker/coq-compcert.3.18.opam` 一致。`ngx_http_proxy_create_request-proof` 按它的 `result.json` 使用 `x86_64-linux` 配置的 clightgen。
3. **同一组定理与假设**。每个单元的 `result.json` 原样保留，`tools/audit.py` 对其中每条定理运行 `Print Assumptions`。`tools/check-audit.py` 要求每个单元的结论、额外公理都与 fv-nginx 的记录（`audit-baseline.tsv`）相同。
4. **桥接不变**。`implementations/nginx/bridge/` 的文件内容不变，`check-assumptions.sh`、`impl-deps.py`、`impl-deps-term.py`、`check-impl-closure.py` 的检查内容不变，只改了路径。

移植过程中的改动，逐条披露：

| 改动 | 影响 |
| --- | --- |
| 工具链由 opam（Debian 容器）改为 nixpkgs 的同版本包：Rocq 9.1.1、VST 2.17、CompCert 3.18 | 版本相同；CompCert 的配置照 fv-nginx 的 opam 文件改写（第 4 节第 2 条） |
| VST 库编译在 `arm64-macosx` 配置的 CompCert 库上，与 fv-nginx 的容器相同。但 `ngx_http_proxy_create_request-proof` 原来用的是 `x86_64-linux` 配置的整套工具链，这里只有它的 clightgen 是 `x86_64-linux`，VST 库仍是 arm64 那一份 | Clight AST 与原来相同。两种配置在 CompCert `Archi` 里与这个证明有关的参数（`ptr64`、字节序、对齐）相同；CI 构建通过即说明证明在这个组合上成立 |
| `ngx_http_validate_host-proof`、`ngx_http_parse_chunked-proof` 的抽取源码改从 GitHub `nginx/nginx` 的 `release-1.31.10` 标签获取，不再从 nginx.org 的发布包获取 | 抽取脚本逐字切函数，与来源无关。所用三个源文件的哈希固定在 `tools/nginx-src.sha256` |
| `scripts/check.sh` 换成 `tools/build-unit.sh` | 步骤相同：解包或获取源码、抽取、clightgen、`rocq makefile`、编译全部 `.v` |
| 不移植真实环境复现相关的文件（第 2 节第 3 条） | 不进证明 |

## 5. 对照审计与干净环境构建

CI 在全新的 GitHub Actions 机器上检出本仓库并完成构建，环境里没有 fv-nginx（PR #274，提交 `ae9c854`，2026-12-19）。以下四项全部通过：

| 任务 | 内容 | 结果 |
| --- | --- | --- |
| `build` 与 9 个审计任务 | `dune build`（核心理论、nginx 纯模型、桥接），以及 `check-assumptions.sh`（其中包含 CC 的 117 条定理和 `check-port.py`）、`check-impl-closure.py`、`impl-deps.py`、`impl-deps-term.py`、`check-vacuous.py` 等 | 通过 |
| `nginx-vst` | 编译 14 个单元的全部 `.v`，对每个单元 `result.json` 中列出的定理逐条做 `Print Assumptions` | 14/14 通过，共 113 条定理 |
| `haproxy-vst` | HAProxy 的 VST 证明与 `check-assumptions.sh`；`h1/` 的 Clight 证明 | 通过（顺带补上了 `_CoqProject` 漏列的 `Viable.v`：这个项目以前不在 CI 里，`Spec.v` 依赖 `Viable.v` 之后一直无法构建） |
| `curl-vst` | curl 的 VST 证明 | 通过 |

逐单元对照（`tools/check-audit.py`，基准为 `audit-baseline.tsv`，即 fv-nginx 的 `build-status.tsv`）：

| 单元 | fv-nginx 记录 | 移植后 | 定理数 |
| --- | --- | --- | --- |
| `ngx_http_alloc_large_header_buffer-proof` | pass, ok | pass, ok | 14 |
| `ngx_http_parse_chunked-proof` | pass, ok | pass, ok | 6 |
| `ngx_http_parse_header_line-proof-1.31.9` | pass, ok | pass, ok | 12 |
| `ngx_http_parse_request_line-proof-1.31.10` | pass, ok | pass, ok | 14 |
| `ngx_http_parse_status_line-proof-1.31.10` | pass, ok | pass, ok | 15 |
| `ngx_http_process_connection-proof` | pass, ok | pass, ok | 3 |
| `ngx_http_process_request_header-proof` | pass, extra `Verif_hash_find.base_aligned8` | pass, extra `Verif_hash_find.base_aligned8` | 1 |
| `ngx_http_process_request_headers-proof` | pass, ok | pass, ok | 19 |
| `ngx_http_process_request_line-proof` | pass, ok | pass, ok | 15 |
| `ngx_http_process_unique_header_line-proof` | pass, ok | pass, ok | 2 |
| `ngx_http_proxy_create_request-proof` | 无记录（在 fv-nginx 那轮全量构建之后加入） | pass, ok | 5 |
| `ngx_http_read_request_header-proof` | pass, ok | pass, ok | 1 |
| `ngx_http_request_body_chunked_filter-proof` | pass, ok | pass, ok | 3 |
| `ngx_http_validate_host-proof` | pass, ok | pass, ok | 3 |

- **定理语句**：每个单元编译的文件与 fv-nginx 逐字节相同（`build-unit.sh` 与 `check-port.py` 都核对 sha256），定理清单就是原样保留的 `result.json`，所以语句与移植前相同。
- **公理**：「ok」表示 `Print Assumptions` 只给出 Stdlib、VST、CompCert 的公理。唯一的 extra 与 fv-nginx 的记录相同，没有新增公理，也没有消失的公理。`ngx_http_proxy_create_request-proof` 在 fv-nginx 没有全量构建记录，这次是它在干净环境中的第一次独立检查，审计为 ok。
- **依赖**：桥接层文件与移植前的 main 逐字节相同；`impl-deps.py` 的 USED/UNUSED 清单、`impl-deps-term.py` 的证明项检查、`check-impl-closure.py` 的对应表（19 行：7 条 used、7 条 off、5 条 manual）都没有变化。
- **源码哈希**：`ngx_http_validate_host-proof` 与 `ngx_http_parse_chunked-proof` 从 GitHub `release-1.31.10` 标签切 C 时用到的三个源文件，其哈希固定在 `tools/nginx-src.sha256`（取自这次 CI 的输出），此后每次构建都核对。

每个单元的 `audit.out` 和 `SUMMARY.tsv` 在 `nginx-vst` 任务上传的 `nginx-vst-logs` 中。

## 6. 构建隔离

- 修改 HTTP 理论：`dune build` 只编译核心理论、协议层模型、nginx 纯模型与桥接，不重编任何 VST 证明。
- 单个实现的代码层证明：`make -C implementations/nginx U=<单元>`、`make -C implementations/haproxy`、`make -C implementations/curl`，各用自己的工具链。
- 全量：上面各项之和，CI 中是 `build` 与三个 `*-vst` 任务并行。
- 复用：`tools/build-unit.sh` 给每个单元算一个输入戳（该单元在 `units.tsv` 中的全部行及其 sha256、`flake.lock`、`tools/nginx-src.sha256`、构建与审计脚本）。戳与上次通过的构建相同的单元不重编，直接复用它的审计行。CI 中 `nginx-vst` 在推到 main 时设 `FV_NO_REUSE=1`，全部单元从头构建并保存 `_build` 缓存；PR 恢复 main 的缓存，只重编它改到的单元。
- 合并规则（2026-12-20 起）：本仓库的 VST 证明 PR，在本地对所改单元做带审计的单元构建（`tools/build-unit.sh`，审计 ok 或与基准相同）且其余 CI 任务通过后即可合并；完整的 `nginx-vst` 由合并后推到 main 的那次运行补跑，失败按回归处理。

## 7. 维护与后续

- 今后对这些 nginx 证明的修改都直接在 `implementations/nginx/` 中进行，fv-http 承担完整的维护责任。新单元按同样的布局加入，并在 `units.tsv` 中登记（来源记为 `fv-http`）。`scripts/nginx-port/import.py` 只用于这次移植，CI 中不运行。
- **被调合同的蕴含**（第 2 节第 2 条）：对调用方证明在同一工具链下可达的被调合同，机械化地证明 `funspec_sub`，消掉对应的假设。这是证明强度的提升，不是移植的一部分。
- **工具链统一**：VST 2.17 目前在 Rocq 9.1/9.2 上运行，主理论在 9.3 上。VST 支持 9.3 后，纯模型可以只编译一次。
- HAProxy、curl 目录内部可以按 nginx 的子目录名（`clight/`、`proofs/`）重新排列；这次只做了整体搬动，以免在没有本地工具链的情况下改动它们的构建文件。
