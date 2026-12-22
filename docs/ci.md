# CI：增量的代码层证明

本文说明 CI 中三个实现的 VST 证明（`nginx-vst`、`haproxy-vst`、`curl-vst`）与同一内核的端到端构建（`nginx-e2e`，[`vst-link.md`](vst-link.md)）怎样只构建输入变了的部分，以及为什么没有重新构建的结果在当前提交下仍然成立。dune 部分（`build`、审计任务、`validation`）不受影响，每次照常运行。

## 1. 目标与指纹

代码层证明分成 18 个互相独立构建的目标（`scripts/vst/vstplan.py list`）：

| 目标 | 内容 | 构建命令 |
|---|---|---|
| `nginx/<单元>`（14 个） | `implementations/nginx/units.tsv` 的一个单元 | `make -C implementations/nginx <单元>` |
| `haproxy/main` | 块长度行、Content-Length 的 VST 证明 | `make -C implementations/haproxy` |
| `haproxy/h1` | `h1_headers_to_hdr_list` 的 Clight 证明 | `make -C implementations/haproxy/h1` |
| `curl/main` | curl 的 VST 证明 | `make -C implementations/curl` |
| `e2e/nginx` | `e2e/units.txt` 的 nginx 单元（十个）、`e2e/closure.txt` 的 fv-http 源文件与 `e2e/*.v` 在同一个 Rocq 9.1.1 内核中编译，审计端到端定理的公理 | `implementations/nginx/tools/build-e2e.sh` |

每个目标有一个**输入指纹**：对它的构建会读到的每个文件，按磁盘上的实际内容求 sha256，再对整张清单求 sha256（`vstplan.py inputs <目标>` 打印清单）。清单包括：

- 工具链：`flake.nix`、`flake.lock`，以及 `flake.nix` 引用的本地文件（目前是 `implementations/haproxy/compcert-8135de0.patch`）；
- 构建驱动：`scripts/vst/build-target.sh`、`scripts/vst/time.sh`；
- nginx 单元：该单元在 `units.tsv` 中的全部行；它编译时放入 `theories/`、`c/` 的每个文件（`model`、`shared`、`unit`、`c`、`extract`、`meta` 角色），按实际内容求哈希；`Makefile`、`tools/build-unit.sh`、`tools/audit.py`、`tools/nginx-src.sh`、`tools/nginx-src.sha256`。某个文件的实际 sha256 与 `units.tsv` 记录的不同时，清单多一行 `mismatch`，指纹与任何以前的都不同（构建本身也会拒绝它）；
- `e2e/nginx`：`implementations/nginx/e2e/` 与 `model/` 中 git 跟踪的全部文件；`e2e/closure.txt` 列出的每个 fv-http 源文件（`theories/`、`bridge/`）；`e2e/units.txt` 的每个单元在 `units.tsv` 中的全部行和它的全部复制文件（同 nginx 单元，含不符时的 `mismatch` 行）；`tools/build-e2e.sh`、`tools/check-e2e.py`、`tools/nginx-src.sh`、`tools/nginx-src.sha256`。其他单元的 `units.tsv` 行不进清单（`build-e2e.sh` 只读这些单元的行），所以只改别的单元不会重建它；改主定理依赖的理论文件、七个单元之一、模型或 `e2e/` 都会；
- haproxy、curl：实现目录中 git 跟踪的全部文件（`haproxy/main` 不含 `h1/`；`haproxy/h1` 含 `h1/`、`c/`、`scripts/`），以及 `_CoqProject` 或 `Makefile` 从 `theories/` 复制的 fv-http 模型文件。

不在清单里的文件改变，不会改变任何目标的构建：nginx 单元只编译 `units.tsv` 列出的文件；haproxy、curl 只复制 `_CoqProject`、`Makefile` 列出的模型文件，`Require` 了未列出的文件时构建会失败。`.github/workflows/ci.yml` 不在清单里，构建命令都在 `build-target.sh` 中。

清单确定不了时（例如 `git ls-files` 失败、`units.tsv` 中缺该单元），该目标直接构建。

## 2. 账本：可信的已验证结果

账本是按（目标，指纹）存放的已验证结果：`<实现>/<目标>/<指纹>/` 下有状态行、`audit.out`、逐文件计时和 `meta.json`（验证它的提交、运行号、事件、日期）。每个实现一份，存在 GitHub Actions 缓存中。

- **可信账本**（缓存键 `vst-ledger-v1-<实现>-*`）只由 main 上的运行（推送、定时、手动）写入，而且只在该实现本次构建的全部目标通过、`nginx-vst` 的全部审计（与 fv-nginx 审计对照、移植完整性、合约连接、布局矩阵）通过之后写入。失败、被取消或超时的运行不写入任何条目。
- **PR 账本**（`vst-prledger-v1-<实现>-<PR 号>-*`）记录一个 PR 自己的已验证结果，供同一 PR 的后续推送复用。GitHub 把 PR 产生的缓存限定在该 PR 的引用上，main 读不到；键前缀也不同。PR 的结果因此不会成为 main 的基线。
- 条目只有同时满足以下条件才被使用，否则该目标重新构建：账本格式版本一致；`meta.json` 中的目标与指纹与所查的一致；记录了验证它的提交（40 位哈希）和运行号；日期可解析，不在未来，且不超过 60 天；状态行为 `pass` 且属于这个目标；nginx 单元的状态行带有本单元完整的审计行（`nginx/<单元>`、结论、语句数），并且 `audit.out` 存在；`e2e/nginx` 也要求 `audit.out` 存在。超过 60 天的条目在写入时被删掉。
- 写入账本还要求该实现的构建矩阵结果为 success，或者矩阵因为没有要构建的目标而被跳过。矩阵失败或被取消时什么都不写，不管它留下了哪些结果文件。

## 3. 每次运行构建什么

`vst-plan` 任务恢复账本、计算全部指纹，为每个目标给出一个决定（写在运行摘要中）：

| 事件 | 构建 | 复用 | 不构建 |
|---|---|---|---|
| 推到 main | 指纹不在可信账本中的目标 | 指纹在可信账本中的目标 | 与引入这组输入的提交相同、而那个提交在 main 上的运行还没结束的目标（`defer`，见下文） |
| PR | 指纹既不在可信账本、也不在本 PR 账本中，且与 PR 基点（本次合并所基于的 main，即合并提交的第一父提交）的指纹不同的目标 | 指纹在两个账本之一中的目标 | 与 PR 基点指纹相同的目标（由 main 自己的运行验证） |
| 每日定时（UTC 18:17）、手动触发、发布 | 全部目标，不复用任何项目证明产物 | — | — |

main 的判断以可信账本为准，而不是以上一个提交为准。中间某次运行被取消或失败时，它的目标没有写入账本，下一次运行会重新构建它们。

**推迟（`defer`）**。以前，一次合并改了某个目标的输入，它的运行要构建一两个小时；这期间合并进来、根本没碰这个目标的提交，因为计划时账本里还没有这组输入，也会排进同一个目标的队列（main 上同一目标同时只构建一次），等前一次构建完再取用结果。这种运行自己什么都不编译，却要挂 60 分钟以上。现在推到 main 的运行在计划时（`vstplan.py plan --defer-in-flight`），对每个要构建的目标沿第一父提交往回找：这组输入是哪个提交引入的（最早的一个连续指纹相同的祖先，最多回看 30 个提交，回看范围内没有找到起点就照常构建）。如果那个提交在 main 上的 `ci.yml` 运行还没有结束（GitHub API，`vst-plan` 任务有 `actions: read` 权限），这个目标记为 `defer`，不进构建矩阵，汇总任务写明由哪次运行验证。那次运行已经结束（通过、失败或被取消）而账本里仍然没有这组输入时，照常构建，所以被取消或失败的中间运行仍然会由下一次运行补上。查询失败、拿不到令牌时也照常构建。`defer` 只在 main 推送中允许；PR 与全量运行的计划里出现它，汇总直接失败。它不写账本。

这样，一个绿色的 main 运行对 `defer` 的目标表示“同样的输入正由更早的那次运行验证”，与 PR 中的“不构建”同一性质；那次运行的结果在它自己的提交上可见，它失败时下一次改到同一目标（或没有改到时的下一次运行，因为账本里没有这组输入）会重新构建，每日全量运行也从头检查一遍。

**`e2e/nginx` 的分层缓存**。`e2e/nginx` 的输入包括 `e2e/units.txt` 的单元、闭包里的约 180 个理论文件、模型与 `e2e/*.v`，改到其中任何一个，指纹就变，以前整个目标在一台 Runner 上从头编译（70 到 150 分钟）。现在 `tools/build-e2e.sh` 分层编译：`md`（模型）、`fv`（FvHttp）、七个 `u.<Tag>`（各单元，建立在 `md` 上）、`br`（FvNgxBridge，建立在以上全部之上），最后是 `e2e/*.v` 与审计。除 `e2e/` 外每层有一个键：工具链标识（`rocq --version`、`rocq` 的实际路径、`rocq c -where`、`COQPATH`）、脚本自身、下层各层的键，以及本层每个暂存后的 `.v`（含 clightgen 生成的）的 sha256。`e2e-unit` 在推到 main 和 PR 的运行中恢复缓存 `e2e-layers-v1-<系统>-<flake 哈希>-*`：某层的 `<层>.<键>.tar` 在缓存中、而且它的下层也都取自缓存时，解包代替编译，解包出的文件统一打上晚于全部源文件的时间戳，`make` 认为它们是最新的；其余各层照常编译，依赖它们的层也随之重编。只改 `e2e/*.v` 时只编译 `e2e/`；只改一个单元时只编译这个单元、`br` 与 `e2e/`；改闭包里的理论文件时编译 `fv`、`br` 与 `e2e/`。

只有 main 上可信运行（推送、定时、手动）里通过的 `e2e/nginx` 构建、并且这次确实编译了某一层时，才保存新的缓存，内容正好是这次构建的全部层。PR 不写这个缓存，编译过的层存进自己的 `e2e-prlayers-v1-<系统>-<flake 哈希>-<PR 号>-*`，供同一 PR 的后续推送先行取用，main 读不到；各层在编译 `e2e/*.v` 之前导出，所以 `e2e/*.v` 或审计出错时，PR 已编译的层仍会保存。保存与恢复必须用同一个路径（`/tmp/e2e-layers`）：`actions/cache` 把路径算进缓存的身份，路径不同就永远不命中。定时、手动和发布运行不读这个缓存，每层都从头编译。缓存的键只决定是否解包；Rocq 加载一个 `.vo` 时还会核对它编译时所依赖的各库的摘要，不符时直接报错，不会悄悄使用旧的结果。`e2e/` 与 `Audit.v`（`Print Assumptions`）、`check-e2e.py --audit` 每次都运行。哪些层取自缓存写在构建日志开头和 `_build/e2e/layers.tsv` 中。只改 ES、INV、EV 等理论文件的合并，所有指纹不变，VST 部分只花 `vst-plan` 与四个汇总任务的几十秒；改到组合定理闭包内的理论文件时只重建 `e2e/nginx`。

连续合并时，后一次运行可能在前一次运行写完账本之前就做了计划。因此推到 main 和 PR 的运行里，每个要构建的目标在安装工具链、开始编译之前会再恢复一次最新的可信账本（`vstplan.py reuse`）。如果这时已经有可信运行验证过同样的指纹，就直接取用那条结果，不再编译。结果中附带 `reused.json`，写明原来是哪次运行、在哪个提交上验证的。汇总任务把这种情况标为“计划后复用”，并核对 `reused.json` 的格式版本、目标、指纹、提交和运行号，nginx 单元与 `e2e/nginx` 还要求 `audit.out` 存在，任何一项不符都判为失败。写账本时保留原来的来源，不记在本次运行名下。全量运行不做这一步。

可信账本由汇总任务在整个实现的全部目标都通过之后才写入，前一次运行要很久才写完。为了让连续合并不必等它，main 上的推送运行中，每个构建完成的目标还会**立即**单独记一笔（`vstplan.py record-one`），存进按（目标，指纹）精确命名的缓存 `vst-unit-v1-<目标>-<指纹>`。写入前核对：构建前后指纹不变；状态行是这个目标的通过行；不是计划后复用的结果；nginx 单元与 `e2e/nginx` 有 `audit.out`，nginx 单元的状态行还要单独通过 `tools/check-audit.py` 与基线的比对。计划后复用时同时查可信账本和这些单目标记录，取用时照常核对来源，汇总任务也照常检查。各实现的单元在 main 上按目标排队（同一目标同一时刻只构建一次），所以后到的运行在前一次运行的这个目标构建完之后马上就能复用它，不再整体重建。PR 不写也不读这些记录。

要构建的目标按 `scripts/vst/durations.tsv` 中的历史耗时从长到短排成矩阵：`nginx-unit`（每个单元一台 Runner，单元内部按 `.v` 依赖图用全部核并行）、`haproxy-unit`、`curl-unit`、`e2e-unit`（`e2e/nginx` 一台 Runner，同时编译两个单元，超时 6 小时）。全量构建的耗时由最慢的单元决定（目前是 `ngx_http_parse_request_line`）。每个目标在全新的检出上从头构建；CI 中构建的单元从不复用 `tools/build-unit.sh` 的本地输入戳（`FV_NO_REUSE=1`）。

## 4. 汇总与可信度

`nginx-vst`、`haproxy-vst`、`curl-vst`、`nginx-e2e` 是各实现的汇总任务。先核对计划本身：当前检出的每个目标在计划中恰好出现一次，没有多余的目标；每个目标的计划指纹等于当前检出重新计算的指纹；决定只能是该模式允许的（main 只能构建、复用或推迟，PR 只能构建、复用或不构建，全量只能构建，未知的决定或模式直接失败）。计划不合格时汇总失败，也不写账本。然后对每个目标：本次构建的必须有结果且通过，结果的状态行必须属于这个目标；复用的从账本取出原来的状态行，并写明是哪次运行、在哪个提交上验证的同一组输入；PR 中不构建的写明原因。然后 `nginx-vst` 对全部可得的状态行运行 `tools/check-audit.py`，并照常运行移植完整性、合约连接、布局矩阵三项检查；`nginx-e2e` 对本次构建或所复用条目的 `audit.out` 再运行一次 `check-e2e.py --audit`（公理都在 `e2e/axioms.txt` 中）。在 main 上，`nginx-vst` 成功表示 14 个单元对这个提交的输入全部验证过：或者在这次运行中构建并审计，或者在一次可信运行中对逐字节相同的输入构建并审计过，或者（`defer`）正由一次还没结束的 main 运行对逐字节相同的输入构建并审计。

这样做不降低检查的标准：

- 构建与审计的命令和以前相同（`make` 中的编译、`tools/audit.py` 的 `Print Assumptions`、haproxy 的 `check-assumptions*.sh`），不使用 `.vos`，不引入 `Admitted`；
- 复用的依据是输入完全相同，而 Rocq 的编译是确定的：同样的源文件、同样的工具链，得到同样的结果；`e2e/nginx` 的分层缓存也按同样的原则逐层取用，并由 Rocq 自己核对库摘要；
- 每日的全量构建不读账本，从头构建全部目标，独立检查一遍。

## 5. 计时

`build-target.sh` 把 `scripts/vst/time.sh` 作为 `TIMECMD` 传给 Rocq 生成的 Makefile（curl 的 `Makefile` 也在每次 `coqc` 前加了它），每个 `.v` 的耗时写进结果中的 `timing.tsv`。汇总任务在运行摘要中列出本次构建最慢的 20 个文件；每个目标的总耗时在其状态行中。全部日志、`audit.out` 和计时在 `nginx-vst-logs` 与各 `vst-result-*` 工件中。

## 6. 回归测试

`scripts/vst/test_vstplan.py`（`self-tests` 任务中运行，51 个用例，何时运行见第 10 节）在本仓库的副本上检查：理论文件、文档、`ci.yml` 的改动不改变任何指纹；单元文件、共享文件、模型文件、构建脚本、工具链的改动只改变依赖它们的目标；文件与 `units.tsv` 不符时指纹改变；main 上的增量、被取消或失败的中间运行、部分失败、改回原样、全量、PR（基点比较、PR 账本、main 读不到 PR 账本、没有基点时全部构建）、清单无法确定时构建、被改坏的账本条目不被使用、单目标立即记录（审计行不合基线、计划后复用的结果、构建中指纹改变时不记录）、汇总的判定、过期条目的清理；计划缺目标、目标重复、多出目标、模式不允许的决定、未知决定或模式、计划指纹与检出不符、结果属于别的目标时汇总失败；格式版本、提交、运行号、日期、状态行身份、审计行、`audit.out` 任何一项不合格的账本条目不被使用；计划不合格或缺 `audit.out` 时不写账本；计划后复用：取用已验证的结果、来源不被改写（丢失的条目按原来源补回）、没有已验证结果时不取用、来源不合格时汇总失败；`e2e/nginx` 的清单含闭包、七个单元与 `e2e/` 的每个文件，只改别的单元不改变它，`closure.txt` 中出现闭包外的路径时直接构建；推迟：找到引入这组输入的提交、只在它的运行还没结束时推迟、那次运行已结束时照常构建、账本中有结果时先复用、目标的输入再次改变时构建、汇总接受推迟且不写账本、PR 与全量的计划中出现推迟时汇总失败、没有令牌时不推迟。

## 7. 本地

`make -C implementations/nginx U=<单元>` 照旧。`tools/build-unit.sh` 在本地记录每个单元上次通过时的输入指纹，指纹未变时直接输出上次的审计行；设 `FV_NO_REUSE=1` 强制重编。

## 8. 公理检查与证明项审计

### 整库公理检查

`scripts/check-axioms.py` 对 `theories/`、`implementations/nginx/model` 与 `implementations/nginx/bridge` 的每一个常量检查公理。以前是对约一万三千条定理逐条 `Print Assumptions`，每条都重新遍历它依赖的全部证明；现在每批模块写成一个提到全部常量的项，只问一次，Rocq 对每个常量只访问一次。

- 常量名取自 Rocq 写在 `.vo` 旁边的 `.glob`，包括定义、归纳类型与嵌套模块中的定理，不靠源码文本猜测；`.glob` 中出现公理声明时直接失败。
- `theories/` 一批，约 40 秒，内存约 1.1 GB。nginx 桥接按编译闭包的大小分成几批，依次运行，每批约一分钟，内存约 9 GB；全部一次加载会超过 16 GB 的 Runner。
- `scripts/test_check_axioms.py` 用小型库确认：公理、`Admitted`（含嵌套模块中的）、关掉的 guard 检查、标准库的经典公理都会被查出。
- 失败时会列出公理的名字；本地用 `python3 scripts/check-axioms.py --each` 找出依赖它的定理。
- 其他脚本（`check-assumptions.sh` 与各研究线的 `check-*.sh`）在 CI 中以 `CLOSED_BY=check-axioms` 运行：只核对自己名单中的每个名字都在上述常量之中，定理改名或删除仍会失败；冻结清单、独立性、文档引用等其余检查照常运行。本地不设这个变量时仍逐条检查。

### 审计结果的复用

`check-vacuous.py`、`check-indep.py`、`check-blind.py` 三项审计会加载若干模块，用 `Set Printing All` 打印所有可达常量并沿名字展开。其中 `check-vacuous` 在剪枝前每次要跑 9 到 12 分钟。这些审计的结果只取决于它们加载的编译产物和脚本本身，所以按同样的思路复用（`scripts/audit-cache.py`）。CI 中 `check-indep` 与 `check-blind` 各只要十几到三十几秒，现在与其他命令同在一个任务里直接运行，不经账本：

`ar-collect.py --check` 也用这份账本。它额外核对 `scripts/ar_rocq.py`、`registry/assets.json`、`registry/evidence/ar-local.json` 和证据中 `source_sha256`、`deps.inputs` 列出的源码。即使只改注释、编译产物相同，相关源码的哈希变化也会触发重采集。重采集时，`rocqchk` 与条目查询、定义图展开并行执行，日志分别记录三项耗时。

PES 1.0 的冻结比对与依赖记录比对（`scripts/check-pes-frozen.sh`，由 `scripts/pes-audit.sh` 调用）也用这份账本，因为两者每次要跑约 6 分钟，而多数合并不改 PES 的依赖闭包。它的入口模块是 `PESFinal`、`PESNgxChain`、`PESNgxRfc`，另外还核对 `pes-freeze.py`、`pes-deps.py`、`PESFinal.v` 的源码、两份记录（`docs/pes-v1-frozen.txt`、`docs/pes-deps.txt`）、所读的其他研究线的冻结清单，以及记录中出现的每个项目模块所在的目录。改动其中任何一项都会重新比对，不一致就报错。`pes-audit.sh` 的其余部分（`check-pes.sh`、别名核对、比对程序的自检）每次照常运行；本地运行 `pes-audit.sh` 不经账本。

- **指纹**：覆盖以下内容。
  - 脚本本身。
  - 审计的入口模块。`check-vacuous` 的入口是 `theories/` 与 `implementations/nginx/bridge/` 中直接或间接 Require `ImplContract` 的全部模块，与脚本自己的算法相同；新模块加入这个集合时，指纹随之改变。
  - 入口模块按 Require 行求出的依赖闭包中，每个模块在 `_build/default` 下的 `.vo`。`.vo` 记录了它加载的库的摘要，即使某个依赖被 Require 扫描漏掉，它的改动也会反映到这里。
  - `implementations/nginx/model` 与 `common/compcert` 下的全部 `.vo`。
  - `flake.nix`、`flake.lock`。
  - 缺任何一个 `.vo` 时，视为不确定，直接运行审计。
- **账本**：缓存键为 `audit-ledger-v1-<审计>-*`。只有 main 上的推送、定时和手动运行会写入，而且要等审计退出码为 0、并且运行前后指纹不变之后才写。PR 只读这份账本，自己的结果写进 `audit-prledger-v1-<审计>-<PR 号>-*`，只供同一 PR 的后续推送复用，main 读不到，合并后由 main 重新验证。两份账本的条目都必须满足以下条件才会被采用，否则直接运行审计：格式版本、审计名、指纹都对得上；退出码为 0；记录了提交和运行号；日期不超过 60 天；保存了输出。
- **复用时**：打印原来的输出，并写明是哪次运行、在哪个提交上验证的。`check-vacuous` 的文本扫描（`--text-only`，几秒钟）每次照常运行。
- **全量**：定时、手动和发布运行一律重新跑，不复用。
- **测试**：`scripts/test_audit_cache.py` 共 24 个用例，在 `self-tests` 任务中运行（第 10 节）。

### check-vacuous 的遍历范围

脚本保留所有入口声明。对入口依赖闭包中其余的库，先在独立的 Rocq 进程中一起加载，确认此时 `Fail Check FvHttp.ImplContract.AcceptBound.` 成功，再加载 `ImplContract` 确认同一个 `Check` 成功。只有两步都通过，遍历才会在这些库的规范名称处停止。探测失败时自动完整遍历，未知来源的名称照常追踪。

每个 `Print`、`About` 进程只加载本批名称所在的模块，不加载全部入口模块。一个常量的定义体只能引用其所在模块依赖中的常量，加载这些模块就够了。PES 的 nginx 桥接（`PESNgxChain`、`PESNgxRfc`）把连接级模型（`PCNgxConn`、`PCNgxConnRun`）带进入口闭包后，一次加载全部入口模块需要约 14 GB，超过 16 GB CI 机器上两个并行进程的余量。分批时，编译闭包超过 `CHECK_HEAVY_MB`（默认 200 MB 的 `.vo`）的模块单独成批，且这类重批次之间不并行。本地完整遍历的峰值约 9.5 GB。

日志列出每批 `Print` 和 `About` 的名称数、进程数和耗时。在 `nix develop` 中完成 `dune build` 后，可分别运行 `python3 scripts/check-vacuous.py --list` 和 `python3 scripts/check-vacuous.py --no-prune --list` 对照命中列表。CI 还运行 `scripts/test_check_vacuous.py`，用小型编译样例比较两种遍历的结果，覆盖间接违规和源码扫描漏掉依赖时的回退。

## 9. 入口文档的片段

`docs/results.md` 与五个入口文档中按研究线增长的列表和表格（研究成果、已证结论、覆盖范围、路线图、局限、关系表、概念表、阅读路径、定理索引的各节）是生成区域，由 `docs/entry/` 下每条研究线一个的片段文件拼成，约定见 [`entry/README.md`](entry/README.md)。以前每个研究阶段的 PR 都要改这六个文件，而且常常改同一张表的相邻几行，几个分支同时开着时，后合并的总要解冲突、再跑一遍 CI。现在：

- PR 只改自己研究线的片段文件，不碰生成区域。不同研究线的分支改的是不同文件，不会在入口文档上冲突。
- 片段不手写由机器计算的数目，而写占位符（如 `{{ar.evidence}} 条证据`），生成时由 `scripts/ar-delta.py` 从登记表算出填入。登记一条证据不再需要改任何片段，两个各自登记证据的分支也不会在数目上冲突；`ar-delta.py` 的 D01 拒绝片段中手写的数目，即使数目正确。
- AR 报告中由脚本从登记表生成的区域（`docs/ar-i.md`、`ar-ii.md` 的统计，`ar-iii.md` 的证据表，`ar-final.md` 除历史回放外的生成部分）同样处理：`entry-docs.py generate` 一并重新生成，PR 不提交，合并后由 main 生成。CI 的 `asset-registry` 任务先在工作区中重新生成，再运行各项 AR 检查，所以检查的仍是登记表给出的文本。以前每登记一条 CI 作业或外部证据，这几张表都要在 PR 中重写，并行的分支总在同几行上冲突。
- `asset-registry` 任务检查片段能拼成入口文档，并且 PR 没有手改或提交生成区域与派生区域（与 PR 基点比较）；`scripts/test_entry_docs.py` 的 17 个用例在 `self-tests` 任务中运行（第 10 节）。生成时还检查仓库首页 `README.md` 没有生成区域：README 由人工维护，研究成果只进 `docs/results.md`。
- `build` 任务在检查入口文档中的定理陈述与模块名（`check-readme-theorems.py`）之前，先在工作区中按片段重新生成，所以检查的总是合并后会出现在 main 上的文本。
- 合并后，`.github/workflows/entry-docs.yml` 在 main 上重新生成并提交（提交者 `github-actions[bot]`）；派生区域依赖登记表、源码与证据，所以它在 main 的每次推送后都运行，没有变化时直接结束。用 `GITHUB_TOKEN` 推送的提交不会再触发 CI；它的内容就是这次合并的 `build` 已经检查过的文本。
- 片段拼接的结果逐字节等于拆分前的文档（迁移时已核对）。README 的四个生成区域迁到 `docs/results.md` 时，同样核对了片段拼出的文本与迁移后的文档一致。

## 10. Runner 与合并要等的检查

账户同时只有 20 台 Runner。以前一次运行至少占用 26 个任务（`build`、18 个审计、`validation`、计划、测试、四个汇总，加上要构建的 VST 目标），几个 PR 与 main 的运行同时进行时，一两分钟的审计要排队 5 到 15 分钟。现在：

- 审计合并成 5 个任务：`axioms`（整库公理检查与 `check-assumptions`）；`lines-1`（研究线 SD、DA、ES、PF、P3、MT）；`lines-2`（研究线 INV、IL、IP、PS、PES、IV，加旧证明、端到端与独立性审计）；`vacuous`；`records`（登记表、证据与文档，只报告）。每个任务的命令列在 `scripts/pr-check.py` 中，每条都运行；拦合并与只报告的划分见第 11 节。
- 检查器自己的回归测试（`self-tests`）与可执行程序的对照（`validation`）只在输入改变时运行，由 `scripts/ci-scope.py` 按 PR 改动的文件决定；`validation` 的输入包括被抽取程序的 Require 闭包中的理论文件。改动无法确定时全部运行。
- 推到 main 的运行不重复 PR 已经跑过的检查：保留 `build`、整库公理检查、全部冻结检查、`asset-registry`（一分钟内完成，含 EVAL 冻结）、`check-vacuous`、`ar-collect`（后两项写复用账本）与 VST；不跑 `self-tests`、`validation`，以及 `pr-check.py` 中标了 `pr` 的几条（端到端陈述快照与证明项依赖）。
- 每日定时、手动与发布运行全部检查。因此，上面移出的检查若漏判了影响范围，或两个各自通过的 PR 合在一起才出错，最多晚一天发现。
- 只关乎排版、不影响证明或证据的规则（例如 README 的字数）不放进 CI。
- VST 目标在 `build` 完成之后才开始，同一运行的快速检查先拿到 Runner；PR 的 `build` 失败时不再启动 VST 构建（main 与定时运行照常构建）。
- `nginx-unit` 同时最多 8 台（PR 上 4 台），给其他运行的快速检查留出 Runner。
- 同一个 PR 推送新提交时，旧运行整体取消（工作流级 `concurrency`）；main 上同一目标同时只构建一次。后到的运行如果没有改这个目标，推迟给正在构建它的运行，不再排队；改了它的才排队（第 3 节）。

没有设置分支保护，合并前看这次 PR 运行中拦合并的检查。按改动的内容，实际要等的是：

| PR 改动 | 实际要等的检查 | 通常耗时 |
| --- | --- | --- |
| 只改理论（`theories/`）与文档 | `build`、4 个审计、`asset-registry` 中的 EVAL 冻结（`records` 只报告，不必等）；改到被抽取的理论时另加 `validation`；VST 目标的指纹不变，`vst-plan` 与四个汇总几十秒就结束 | `check-vacuous` 闭包不变时几分钟，变了约 11 分钟 |
| 改到组合定理闭包内的理论文件 | 同上，另加 `e2e-unit`（`e2e/nginx`）；只重编 `fv`、`br` 与 `e2e/` 三层 | 按改动的层；最坏（全部层都要编译）2 到 3 小时 |
| 只改 `e2e/*.v` | 同上，另加 `e2e-unit`；其余各层取自缓存 | 安装工具链与编译 `e2e/` 的时间 |
| 改 VST 单元、构建脚本或工具链 | 同上，另加受影响的 VST 目标与其汇总 | 按 `durations.tsv` |

VST 汇总任务在 PR 中跳过的目标会写明原因，它们由合并后 main 的运行验证。审计、汇总与账本的规则都不因此放宽。

## 11. 哪些检查拦合并

一周的统计（2026-12-15 至 12-22）中，543 次 PR 运行有 44 次失败，其中只有 5 次是证明本身的问题，其余是名单和证据记录没同步、检查脚本出错、runner 内存耗尽等。因此只有与证明和冻结有关的检查才让 PR 失败：

| | 检查 |
| --- | --- |
| 拦合并 | 编译（`build`）与回归语料；整库公理检查；全部冻结清单（Profile v1/v2/3.0、SD、ES、INV、IL、IP、PS、PES、旧证明陈述、端到端陈述、EV 与 EVAL 的冻结项）；各研究线脚本；`check-vacuous`、独立性检查；输入改变了的 VST 目标、`nginx-e2e`、`validation` 与检查器自测 |
| 只报告 | 资产登记表与 CI 作业证据（`ar-*.py`，EVAL 除外）、`ar-collect`、入口文档片段、文档引用的定理陈述、EV 证据记录之间的一致性、PC 证据表（`pc-accept.sh`）、证明项依赖记录（`impl-deps-term`、`ev-term-deps`），以及这些检查器自己的测试 |

- 只报告的检查在 PR 和 main 上照常运行，失败时显示为警告，写进运行摘要，任务仍为绿色。每日定时、手动与发布运行中，它们失败就让运行失败。
- EV 证据的冻结由 `check-ev.py --frozen` 单独核对：已冻结的条目、文件和轮次被改动、删除或没有登记，仍然拦合并。

**本地用同一份清单。** 除 VST、`validation` 与检查器自测外，PR 上拦合并的检查都列在 `scripts/pr-check.py` 中，CI 按组调用它，本地一条命令全部运行：

```sh
nix develop --command python3 scripts/pr-check.py            # 先 dune build，再跑全部拦合并的检查
nix develop --command python3 scripts/pr-check.py --fast     # 同上，但把最慢的两项留给 CI
nix develop --command python3 scripts/pr-check.py --reports  # 另加只报告的检查
nix develop --command python3 scripts/pr-check.py axioms     # 只跑一组；--list 列出各组
```

命令逐条运行，单条最多占约 9.5 GB 内存；4 核机器上编译之后全部跑完约 45 分钟。PES 审计（`pes-audit.sh`）与 `check-vacuous` 在本地总是从头运行，占其中大部分；`--fast` 不跑 PES 审计，`check-vacuous` 只做文本扫描，其余约 9 分钟，这两项由 CI 完成（输入没变时复用 main 的结果，否则重新运行）。`scripts/test_pr_check.py` 核对冻结与公理检查都在拦合并的组里，并且 `ci.yml` 运行了每一组。本地通过不能代替 CI 的两点是：VST 与 `nginx-e2e` 使用另一套工具链；CI 检查的是与最新 main 合并后的结果。

## 12. 缓存配额

GitHub 给每个仓库 10 GB 缓存，超出时先删最久未用的。dune 缓存一份约 1.5 GB，以前每个 PR 的每次推送都存一份，几份就占满配额，把 VST 工具链（约 0.7 GB，重建要 14 到 19 分钟）和 `e2e/nginx` 的分层缓存挤掉。现在：

- **dune 缓存只由 main 保存**，键取自源码内容，源码没变就不再存。PR 从 main 最近的一份开始增量编译。
- **同一次运行内用工件传递**：`build` 把编译后的 dune 缓存打包成工件 `dune-cache`（保留一天，不占缓存配额），审计与 `validation` 任务用 `.github/actions/restore-dune-cache` 取出。取不到时给出警告并从头编译，结果不受影响。
- **`prune-caches`** 在 main 的运行中删除较旧的 dune 与 e2e 分层缓存，各留最新两份。只有这个任务有 `actions: write` 权限，它不在 PR 上运行。

新增大体积缓存之前先算配额：`gh api repos/{owner}/{repo}/actions/cache/usage`。
