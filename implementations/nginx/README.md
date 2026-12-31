# implementations/nginx：nginx 1.31.10 HTTP 代码的 VST 证明

fv-http 用到的 nginx 代码层证明。它们原在 fv-nginx，2026-12-19 从 fv-nginx 提交 `6cc6359` 移植过来（范围、对照审计与改动见 [`docs/nginx-port.md`](../../docs/nginx-port.md)）。移植后 fv-http 不再构建、导入或引用 fv-nginx，这里的证明由 fv-http 维护。fv-nginx 继续存在，研究与 HTTP 无关的 nginx 程序验证。

## 目录

| 目录 | 内容 |
| --- | --- |
| `model/` | nginx C 函数的纯函数模型（`Spec*.v`，只依赖 Stdlib 与 CompCert 的 `Integers`），全仓库唯一一份。dune 用 Rocq 9.3 编译为 `NginxFV`，供 `bridge/` 与 fv-http 的主定理使用；VST 证明在构建时用同一份源文件 |
| `clight/<单元>/` | 生成 Clight AST 的 C：手写的结构调整副本（文件头逐条列出与原函数的差别）或 `extract.sh` 从发布源码逐字切出的函数。Clight（`theories/X.v`）由 clightgen 在构建时生成，不提交，与 fv-nginx 相同 |
| `clight/_shared/` | 几个单元共用的结构体定义（UL02）：`ngx_http_shim.h` 是 8 条调用边所需字段的并集（最终布局），已由请求行处理、`parse_request_line`、`read_request_header`、头部处理、`parse_header_line`、`alloc_large_header_buffer`、`parse_chunked`、请求体 chunked 过滤器八个单元的 C 包含；`ngx_http_shim_env.c` 不是 nginx 代码，只把 21 个结构体放进一个对象，给出共享的复合类型环境（UL09，`proofs/_shared/ShimEnv.v`）。在 `units.tsv` 中以角色 `c` 登记到用它的单元，构建时放进 `c/` |
| `proofs/<单元>/` | 每个单元的 VST 合同与证明，及 fv-nginx 的元数据 `result.json`（定理清单 `statements`、被调合同 `uses`、假设 `assumptions`，原样保留） |
| `proofs/_shared/` | 两个以上单元逐字节相同的 VST 层文件（`VerifLib.v`、`Verif_header.v` 等），只存一份 |
| `bridge/` | fv-http 的 nginx 模型与这里的纯模型之间的桥接定理，以及实现精化（`Impl*.v`、`Caller*.v`），dune theory `FvNgxBridge` |
| `e2e/` | 七个接入组合定理的单元与 `impl_no_smuggle` 的全部依赖在同一个 Rocq 9.1.1 内核中的连接（VL，[`docs/vst-link.md`](../../docs/vst-link.md)）：`Link.v`（代码合同、从 funspec 读出的前置条件与返回值、决策每类调用的合同覆盖、端到端定理 `nginx_c_no_smuggle`）、`Joint.v`（`impl_sat` 的运行上两层前提联合满足，`nginx_c_sat`）、`Audit.v`；`units.txt` 是单元与前缀，`closure.txt` 是主定理一侧的源文件，`axioms.txt` 是允许的公理 |
| `difftest/<单元>/` | 手写 C 副本与原函数的差分测试（ASan/UBSan、随机用例），是 `assumptions` 里「手写 shim」一项的证据；不进 CI |
| `tools/` | 单元构建 `build-unit.sh`、公理审计 `audit.py`（fv-nginx 原样）、审计对照 `check-audit.py`、源码获取 `nginx-src.sh`、调用边结构体比较 `compare-shims.py`（CL02）、布局矩阵 `layout-audit.py`（UL01，输出 `layout-matrix.tsv`） |
| `units.tsv` | 每个单元的每个文件：角色、fv-nginx 原路径、移植后路径、sha256 |
| `audit-baseline.tsv` | fv-nginx 记录的各单元构建与审计结论，对照用 |

同名但内容不同的文件（`HdrDefs.v`、`PrhDefs.v`、`PrhLemmas.v` 各有两到三个版本）留在各自单元里。每个单元构建时，`build-unit.sh` 按 `units.tsv` 把 `model/`、`proofs/_shared/` 与本单元的文件放进 `_build/<单元>/theories/`，逐个核对 sha256，所以每个单元编译的文件集合与 fv-nginx 里该结果的 `theories/` 逐字节相同。

## 单元

| 单元 | impl-closure 编号 | 主合同 | 定理数 | 文件（model/shared/本单元） | C 文件 |
| --- | --- | --- | --- | --- | --- |
| `ngx_http_alloc_large_header_buffer-proof` | M15 | `Verif_alloc_large.body_alloc_large` | 14 | 2/0/21 | 1 |
| `ngx_http_create_request-proof` | M24、M25、M26、M27、M28 | `CreateRun.init_model`、`Handoff.hand_model`、`BodyModel.kept_model`、`BodyModel.copied_model`、`NextBuf.buf_model`（Clight 小步语义，不用 VST；IV-VI-D2 至 IV-VI-D5，在 fv-http 中写成；另有 IV-O606 的字段关联，见 [`iv-xvi.md`](../../docs/iv-xvi.md#o606)） | 41 | 5/0/18 | 0（`extract.sh` 切出） |
| `ngx_http_handler-proof` | M20 | `KaRun.ka_run_model`（Clight 小步语义，不用 VST；IV-II-A，在 fv-http 中写成） | 9 | 1/0/4 | 0（`extract.sh` 切出） |
| `ngx_http_parse_chunked-proof` | M05 | `Verif_chunked.body_ngx_http_parse_chunked` | 6 | 2/1/1 | 1 |
| `ngx_http_parse_header_line-proof-1.31.9` | M03、M09 | `Verif_header.body_ngx_http_parse_header_line` | 12 | 3/3/0 | 2 |
| `ngx_http_parse_request_line-proof-1.31.10` | M01、M10 | `Verif_request_line.body_ngx_http_parse_request_line` | 18 | 6/1/13 | 3 |
| `ngx_http_parse_status_line-proof-1.31.10` | M08 | `Verif_status_line.body_ngx_http_parse_status_line` | 15 | 2/1/1 | 1 |
| `ngx_http_process_connection-proof` | M07 | `Verif_conn.body_ngx_http_process_connection` | 3 | 4/15/5 | 4 |
| `ngx_http_process_host-proof` | M21 | `Verif_process_host.body_ngx_http_process_host`（IV-II-B3，在 fv-http 中写成） | 2 | 2/1/2 | 1 |
| `ngx_http_process_request_header-proof` | M04 | `Verif_prh_header.body_ngx_http_process_request_header` | 1 | 3/2/22 | 3 |
| `ngx_http_process_request_headers-proof` | M12、M18 | `Verif_prh.body_ngx_http_process_request_headers` | 20 | 4/6/29 | 3 |
| `ngx_http_process_request_line-proof` | M13 | `Verif_process_line.body_ngx_http_process_request_line` | 41 | 10/6/34 | 5 |
| `ngx_http_process_unique_header_line-proof` | M11 | `Verif_unique.body_ngx_http_process_unique_header_line` | 2 | 3/16/5 | 4 |
| `ngx_http_proxy_create_request-proof` | M06 | `Verif_pcr_main.body_pcr` | 5 | 1/0/15 | 1 |
| `ngx_http_read_request_header-proof` | M14 | `Verif_read_header.body_ngx_http_read_request_header` | 1 | 0/1/3 | 1 |
| `ngx_http_request_body_chunked_filter-proof` | M16、M19 | `Verif_rb_chunked.body_chunked` | 3 | 3/1/26 | 1 |
| `ngx_http_validate_host-proof` | M02 | `Verif_host.body_ngx_http_validate_host` | 3 | 1/1/2 | 0（`extract.sh` 切出） |

单元名沿用 fv-nginx 的结果 id，便于对照 `docs/impl-closure-map.tsv` 和 fv-nginx 的历史。

## 构建

```sh
NIXPKGS_ALLOW_UNFREE=1 nix develop --impure .#nginx   # Rocq 9.1.1、VST 2.17、CompCert 3.18（arm64-macosx 配置）
make -C implementations/nginx -j3                      # 全部单元，再与 fv-nginx 的审计对照
make -C implementations/nginx U=ngx_http_parse_chunked-proof
```

- 工具链与 fv-nginx 检查这些证明时相同：CompCert 配置为 `arm64-macosx`（`char` 有符号、Apple 的 `va_list`），预处理器是目标为 `arm64-apple-macos11` 的 clang；`ngx_http_proxy_create_request-proof` 按它的 `result.json` 用 `x86_64-linux` 配置的 clightgen（`clightgen-x86_64-linux`）。CompCert 是非自由软件（INRIA 非商业许可），所以要 `NIXPKGS_ALLOW_UNFREE=1 --impure`。
- `ngx_http_validate_host-proof` 与 `ngx_http_parse_chunked-proof` 的 `extract.sh` 从 nginx 1.31.10 源码逐字切函数。`tools/nginx-src.sh` 从 GitHub 的 `release-1.31.10` 标签取源码，并按 `tools/nginx-src.sha256` 核对用到的三个文件；`ngx_http_handler-proof` 的 `extract.sh` 另切出完整结构体，并自己核对它读取的 12 个文件，`ngx_http_create_request-proof` 的同样如此，核对 17 个文件；`make` 在 `NGINX_SRC` 未设置时自动调用它。
- 每个 `.v` 需要 1.5–2.5 GiB 内存；单独构建全部单元约 2.5 小时 CPU 时间（fv-nginx 的记录）。
- 构建隔离：根目录的 `dune build` 只编译 `model/` 与 `bridge/`（Rocq 9.3），不碰 VST；VST 证明只在 `make -C implementations/nginx` 与 CI 的 `nginx-vst` 任务中编译。
- 同一内核的端到端构建：`tools/build-e2e.sh`（同一工具链；CI 中是增量目标 `e2e/nginx`，构建任务 `e2e-unit`、汇总任务 `nginx-e2e`，见 `docs/ci.md`）。它把 `model/` 只编译一次，`e2e/units.txt` 的单元（主定理用到的七个，以及 `KeepLink.v`、`HandLink.v`、`HostLink.v`、`PrhLink.v`、`StateLink.v` 等用到的 `ngx_http_handler-proof`、`ngx_http_process_unique_header_line-proof` 与 `ngx_http_process_host-proof`；`TargetLink.v` 用的是主定理的单元 `RL`）按 `units.tsv` 复制（同样核对 sha256、同样的 clightgen）后挂在各自的前缀 `NginxFV.<Tag>` 下，再在同一环境里编译 `e2e/closure.txt` 列出的 fv-http 源文件（`Abbreviation` 写回 Rocq 9.1 的 `Notation`）与 `e2e/*.v`，最后用 `tools/check-e2e.py --audit` 核对公理。`E2E_PAR`（同时编译的单元数）、`UNIT_JOBS`、`MAKE_JOBS` 控制并行。它分层编译（模型、FvHttp、各单元、bridge、`e2e/`），设 `E2E_LAYER_CACHE=<目录>` 时取用其中键相同的已编译层，设 `E2E_LAYER_OUT=<目录>` 时把本次的各层打包留下（CI 中的用法见 `docs/ci.md` 第 3 节）。改动主定理依赖的文件后运行 `python3 tools/check-e2e.py --closure --write` 更新 `closure.txt`。

## 审计

`make` 的最后一步 `tools/check-audit.py` 把每个单元 `tools/audit.py` 的结论（对 `result.json` 里每条定理 `Print Assumptions`，非 Stdlib/VST/CompCert 的公理记为 extra）与 `audit-baseline.tsv` 对照：状态、结论、extra 公理都要相同。`scripts/nginx-port/check-port.py`（CI）核对 `units.tsv` 里每个文件的 sha256、模型只有一份、没有任何构建文件或脚本读取 fv-nginx。

已知的 extra 公理只有一条，与 fv-nginx 一致：`ngx_http_process_request_header-proof` 经 `VsHash` 导入的 `Verif_hash_find.base_aligned8`（`ngx_hash_find` 证明里的 `Parameter`）。

## 维护约定（新增与修改证明）

这里的证明由 fv-http 维护，新工作直接写在这里，不再经过 fv-nginx。

- **纯层证明**（Stdlib 与 fv-http 模型，Rocq 9.3）：放在 `bridge/`，dune 自动编译（theory `FvNgxBridge`）；在 `scripts/check-assumptions.sh` 对应的块里列出新定理，在 `scripts/impl-deps.py` 的 `USED`/`UNUSED` 里登记。新的纯模型（`Spec*.v`，只依赖 Stdlib 与 `compcert.lib`）放在 `model/`；没有 VST 单元使用的，登记在 `scripts/nginx-port/check-port.py` 的 `BRIDGE_ONLY`。
- **VST 证明加到已有单元**：文件放在 `proofs/<单元>/`，并在 `units.tsv` 加一行：`<单元>	unit	-	proofs/<单元>/<文件>	<sha256>`（`fv_nginx_path` 写 `-` 表示 fv-http 新增）。`_build/<单元>/theories/` 里能 `From NginxFV Require` 到本单元的全部文件和 `model/`。新定理要进入审计，就把它加到该单元 `result.json` 的 `statements`。
- **新单元**（新的 C 函数或新的 shim）：建 `proofs/<新单元>/`（含 `result.json`，格式同已有单元）、`clight/<新单元>/`，在 `units.tsv` 登记全部文件；`audit-baseline.tsv` 不加行，`check-audit.py` 要求它的审计为 `ok`。
- **修改移植来的文件**：直接修改，并把 `units.tsv` 里该行的 sha256 改成新值；`port-baseline.tsv` 不改，它保留移植时的记录，`check-port.py` 会列出与它不同的文件。
- 单元之间不能互相 `Require`（每个单元的 shim 结构体不同，各自是一个 Rocq 工程）。跨单元的组合在纯层（`bridge/`）完成：各单元把 VST 合同投影到 `model/` 里的纯状态机，`bridge/` 再组合这些状态机，CPJ 就是这样做的。

## 可信基

每个单元的 `proofs/<单元>/result.json` 的 `assumptions` 列出它的可信基：VST 与 Stdlib 的标准公理、CompCert Clight 语义与 clightgen、手写 C 副本（由 `difftest/` 的差分测试支撑），以及被调函数的合同（`uses` 里的 ideal，作为假设进入调用方的证明）。被调合同在 fv-http 里仍是假设，见 `docs/nginx-port.md` 第 3 节。
