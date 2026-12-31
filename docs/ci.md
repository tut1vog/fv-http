# CI：增量的代码层证明

本文说明 CI 中三个实现的 VST 证明（`nginx-vst`、`haproxy-vst`、`curl-vst`）与同一内核的端到端构建（`nginx-e2e`，[`vst-link.md`](vst-link.md)）怎样只构建输入变了的部分，以及为什么没有重新构建的结果在当前提交下仍然成立。其余检查（编译、公理、冻结、审计、登记表与文档）在 GitHub 上运行：PR 标为可评审后跑一遍，合入 main 之前对将要成为 main 的那个提交再跑一遍，手动与发布运行中全部重做（第 11 节）。

## 1. 目标与指纹

代码层证明分成 18 个互相独立构建的目标（`scripts/vst/vstplan.py list`）：

| 目标 | 内容 | 构建命令 |
|---|---|---|
| `nginx/<单元>`（14 个） | `implementations/nginx/units.tsv` 的一个单元 | `make -C implementations/nginx <单元>` |
| `haproxy/main` | 块长度行、Content-Length 的 VST 证明 | `make -C implementations/haproxy` |
| `haproxy/h1` | `h1_headers_to_hdr_list` 的 Clight 证明 | `make -C implementations/haproxy/h1` |
| `curl/main` | curl 的 VST 证明 | `make -C implementations/curl` |
| `e2e/nginx` | `e2e/units.txt` 的 nginx 单元（十个）、`e2e/closure.txt` 的 fv-http 源文件与 `e2e/*.v` 在同一个 Rocq 9.1.1 内核中编译，审计端到端定理的公理 | `implementations/nginx/tools/build-e2e.sh`，随后 `tools/build-semantics.sh program`（nginx 的独立语义，[`iv-v8.md`](iv-v8.md)） |

每个目标有一个**输入指纹**：对它的构建会读到的每个文件，按磁盘上的实际内容求 sha256，再对整张清单求 sha256（`vstplan.py inputs <目标>` 打印清单）。清单包括：

- 工具链：`flake.nix`、`flake.lock`，以及 `flake.nix` 引用的本地文件（目前是 `implementations/haproxy/compcert-8135de0.patch`）；
- 构建驱动：`scripts/vst/build-target.sh`、`scripts/vst/time.sh`；
- nginx 单元：该单元在 `units.tsv` 中的全部行；它编译时放入 `theories/`、`c/` 的每个文件（`model`、`shared`、`unit`、`c`、`extract`、`meta` 角色），按实际内容求哈希；`Makefile`、`tools/build-unit.sh`、`tools/audit.py`、`tools/nginx-src.sh`、`tools/nginx-src.sha256`。某个文件的实际 sha256 与 `units.tsv` 记录的不同时，清单多一行 `mismatch`，指纹与任何以前的都不同（构建本身也会拒绝它）；
- `e2e/nginx`：`implementations/nginx/e2e/` 与 `model/` 中 git 跟踪的全部文件；`e2e/closure.txt` 列出的每个 fv-http 源文件（`theories/`、`bridge/`）；`e2e/units.txt` 的每个单元在 `units.tsv` 中的全部行和它的全部复制文件（同 nginx 单元，含不符时的 `mismatch` 行）；`tools/build-e2e.sh`、`tools/check-e2e.py`、`tools/build-semantics.sh`、`layers.tsv`、`scripts/check-iv-layers.py`、`tools/nginx-src.sh`、`tools/nginx-src.sha256`。其他单元的 `units.tsv` 行不进清单（`build-e2e.sh` 只读这些单元的行），所以只改别的单元不会重建它；改主定理依赖的理论文件、七个单元之一、模型或 `e2e/` 都会；
- haproxy、curl：实现目录中 git 跟踪的全部文件（`haproxy/main` 不含 `h1/`；`haproxy/h1` 含 `h1/`、`c/`、`model/`、`scripts/`），以及 `_CoqProject` 或 `Makefile` 从 `theories/` 复制的 fv-http 模型文件。

不在清单里的文件改变，不会改变任何目标的构建：nginx 单元只编译 `units.tsv` 列出的文件；haproxy、curl 只复制 `_CoqProject`、`Makefile` 列出的模型文件，`Require` 了未列出的文件时构建会失败。`.github/workflows/ci.yml` 不在清单里，构建命令都在 `build-target.sh` 中，只有一处例外：`e2e-unit` 在它之后运行 `build-semantics.sh program`，失败时把该目标记为失败，不写账本。

清单确定不了时（例如 `git ls-files` 失败、`units.tsv` 中缺该单元），该目标直接构建。

## 2. 账本：可信的已验证结果

账本是按（目标，指纹）存放的已验证结果：`<实现>/<目标>/<指纹>/` 下有状态行、`audit.out`、逐文件计时和 `meta.json`（验证它的提交、运行号、事件、日期）。每个实现一份，存在 GitHub Actions 缓存中。

- **可信账本**（缓存键 `vst-ledger-v1-<实现>-*`）只由 main 上的运行（推送、手动）写入，而且只在该实现本次构建的全部目标通过、`nginx-vst` 的全部审计（与 fv-nginx 审计对照、移植完整性、合约连接、布局矩阵）通过之后写入。失败、被取消或超时的运行不写入任何条目。
- 条目只有同时满足以下条件才被使用，否则该目标重新构建：账本格式版本一致；`meta.json` 中的目标与指纹与所查的一致；记录了验证它的提交（40 位哈希）和运行号；日期可解析，不在未来，且不超过 60 天；状态行为 `pass` 且属于这个目标；nginx 单元的状态行带有本单元完整的审计行（`nginx/<单元>`、结论、语句数），并且 `audit.out` 存在；`e2e/nginx` 也要求 `audit.out` 存在。超过 60 天的条目在写入时被删掉。
- 写入账本还要求该实现的构建矩阵结果为 success，或者矩阵因为没有要构建的目标而被跳过。矩阵失败或被取消时什么都不写，不管它留下了哪些结果文件。

## 3. 每次运行构建什么

`vst-plan` 任务恢复账本、计算全部指纹，为每个目标给出一个决定（写在运行摘要中）：

| 事件 | 构建 | 复用 | 不构建 |
|---|---|---|---|
| 推到 main | 指纹不在可信账本中的目标 | 指纹在可信账本中的目标 | 与引入这组输入的提交相同、而那个提交在 main 上的运行还没结束的目标（`defer`，见下文） |
| PR | — | — | 全部：VST 不在 PR 上运行，由合并后的 main 构建（第 10 节） |
| 手动触发、发布 | 全部目标，不复用任何项目证明产物 | — | — |

main 的判断以可信账本为准，而不是以上一个提交为准。中间某次运行被取消或失败时，它的目标没有写入账本，下一次运行会重新构建它们。

**推迟（`defer`）**。以前，一次合并改了某个目标的输入，它的运行要构建一两个小时；这期间合并进来、根本没碰这个目标的提交，因为计划时账本里还没有这组输入，也会排进同一个目标的队列（main 上同一目标同时只构建一次），等前一次构建完再取用结果。这种运行自己什么都不编译，却要挂 60 分钟以上。现在推到 main 的运行在计划时（`vstplan.py plan --defer-in-flight`），对每个要构建的目标沿第一父提交往回找：这组输入是哪个提交引入的（最早的一个连续指纹相同的祖先，最多回看 30 个提交，回看范围内没有找到起点就照常构建）。如果那个提交在 main 上的 `ci.yml` 运行还没有结束（GitHub API，`vst-plan` 任务有 `actions: read` 权限），这个目标记为 `defer`，不进构建矩阵，汇总任务写明由哪次运行验证。那次运行已经结束（通过、失败或被取消）而账本里仍然没有这组输入时，照常构建，所以被取消或失败的中间运行仍然会由下一次运行补上。查询失败、拿不到令牌时也照常构建。`defer` 只在推到 main 的运行中允许；全量运行的计划里出现它，汇总直接失败。它不写账本。

这样，一个绿色的 main 运行对 `defer` 的目标表示“同样的输入正由更早的那次运行验证”，那次运行的结果在它自己的提交上可见，它失败时下一次改到同一目标（或没有改到时的下一次运行，因为账本里没有这组输入）会重新构建，手动全量运行也从头检查一遍。

**`e2e/nginx` 的分层缓存**。`e2e/nginx` 的输入包括 `e2e/units.txt` 的单元、闭包里的约 180 个理论文件、模型与 `e2e/*.v`，改到其中任何一个，指纹就变，以前整个目标在一台 Runner 上从头编译（70 到 150 分钟）。现在 `tools/build-e2e.sh` 分层编译：`md`（模型）、`fv`（FvHttp）、七个 `u.<Tag>`（各单元，建立在 `md` 上）、`br`（FvNgxBridge，建立在以上全部之上），最后是 `e2e/*.v` 与审计。除 `e2e/` 外每层有一个键：工具链标识（`rocq --version`、`rocq` 的实际路径、`rocq c -where`、`COQPATH`）、脚本自身、下层各层的键，以及本层每个暂存后的 `.v`（含 clightgen 生成的）的 sha256。`e2e-unit` 在推到 main 的运行中恢复缓存 `e2e-layers-v1-<系统>-<flake 哈希>-*`：某层的 `<层>.<键>.tar` 在缓存中、而且它的下层也都取自缓存时，解包代替编译，解包出的文件统一打上晚于全部源文件的时间戳，`make` 认为它们是最新的；其余各层照常编译，依赖它们的层也随之重编。只改 `e2e/*.v` 时只编译 `e2e/`；只改一个单元时只编译这个单元、`br` 与 `e2e/`；改闭包里的理论文件时编译 `fv`、`br` 与 `e2e/`。

只有 main 上可信运行（推送、手动）里通过的 `e2e/nginx` 构建、并且这次确实编译了某一层时，才保存新的缓存，内容正好是这次构建的全部层。保存与恢复必须用同一个路径（`/tmp/e2e-layers`）：`actions/cache` 把路径算进缓存的身份，路径不同就永远不命中。手动和发布运行不读这个缓存，每层都从头编译。缓存的键只决定是否解包；Rocq 加载一个 `.vo` 时还会核对它编译时所依赖的各库的摘要，不符时直接报错，不会悄悄使用旧的结果。`e2e/` 与 `Audit.v`（`Print Assumptions`）、`check-e2e.py --audit` 每次都运行。哪些层取自缓存写在构建日志开头和 `_build/e2e/layers.tsv` 中。只改 ES、INV、EV 等理论文件的合并，所有指纹不变，VST 部分只花 `vst-plan` 与四个汇总任务的几十秒；改到组合定理闭包内的理论文件时只重建 `e2e/nginx`。

连续合并时，后一次运行可能在前一次运行写完账本之前就做了计划。因此推到 main 的运行里，每个要构建的目标在安装工具链、开始编译之前会再恢复一次最新的可信账本（`vstplan.py reuse`）。如果这时已经有可信运行验证过同样的指纹，就直接取用那条结果，不再编译。结果中附带 `reused.json`，写明原来是哪次运行、在哪个提交上验证的。汇总任务把这种情况标为“计划后复用”，并核对 `reused.json` 的格式版本、目标、指纹、提交和运行号，nginx 单元与 `e2e/nginx` 还要求 `audit.out` 存在，任何一项不符都判为失败。写账本时保留原来的来源，不记在本次运行名下。全量运行不做这一步。

可信账本由汇总任务在整个实现的全部目标都通过之后才写入，前一次运行要很久才写完。为了让连续合并不必等它，main 上的推送运行中，每个构建完成的目标还会**立即**单独记一笔（`vstplan.py record-one`），存进按（目标，指纹）精确命名的缓存 `vst-unit-v1-<目标>-<指纹>`。写入前核对：构建前后指纹不变；状态行是这个目标的通过行；不是计划后复用的结果；nginx 单元与 `e2e/nginx` 有 `audit.out`，nginx 单元的状态行还要单独通过 `tools/check-audit.py` 与基线的比对。计划后复用时同时查可信账本和这些单目标记录，取用时照常核对来源，汇总任务也照常检查。各实现的单元在 main 上按目标排队（同一目标同一时刻只构建一次），所以后到的运行在前一次运行的这个目标构建完之后马上就能复用它，不再整体重建。

要构建的目标按 `scripts/vst/durations.tsv` 中的历史耗时从长到短排成矩阵：`nginx-unit`（每个单元一台 Runner，单元内部按 `.v` 依赖图用全部核并行）、`haproxy-unit`、`curl-unit`、`e2e-unit`（`e2e/nginx` 一台 Runner，同时编译两个单元，超时 6 小时）。全量构建的耗时由最慢的单元决定（目前是 `ngx_http_parse_request_line`）。每个目标在全新的检出上从头构建；CI 中构建的单元从不复用 `tools/build-unit.sh` 的本地输入戳（`FV_NO_REUSE=1`）。

## 4. 汇总与可信度

`nginx-vst`、`haproxy-vst`、`curl-vst`、`nginx-e2e` 是各实现的汇总任务。先核对计划本身：当前检出的每个目标在计划中恰好出现一次，没有多余的目标；每个目标的计划指纹等于当前检出重新计算的指纹；决定只能是该模式允许的（main 只能构建、复用或推迟，全量只能构建，未知的决定或模式直接失败）。计划不合格时汇总失败，也不写账本。然后对每个目标：本次构建的必须有结果且通过，结果的状态行必须属于这个目标；复用的从账本取出原来的状态行，并写明是哪次运行、在哪个提交上验证的同一组输入；然后 `nginx-vst` 对全部可得的状态行运行 `tools/check-audit.py`，并照常运行移植完整性、合约连接、布局矩阵三项检查；`nginx-e2e` 对本次构建或所复用条目的 `audit.out` 再运行一次 `check-e2e.py --audit`（公理都在 `e2e/axioms.txt` 中）。在 main 上，`nginx-vst` 成功表示 14 个单元对这个提交的输入全部验证过：或者在这次运行中构建并审计，或者在一次可信运行中对逐字节相同的输入构建并审计过，或者（`defer`）正由一次还没结束的 main 运行对逐字节相同的输入构建并审计。

这样做不降低检查的标准：

- 构建与审计的命令和以前相同（`make` 中的编译、`tools/audit.py` 的 `Print Assumptions`、haproxy 的 `check-assumptions*.sh`），不使用 `.vos`，不引入 `Admitted`；
- 复用的依据是输入完全相同，而 Rocq 的编译是确定的：同样的源文件、同样的工具链，得到同样的结果；`e2e/nginx` 的分层缓存也按同样的原则逐层取用，并由 Rocq 自己核对库摘要；
- 手动发起的全量构建不读账本，从头构建全部目标，独立检查一遍。

## 5. 计时

`build-target.sh` 把 `scripts/vst/time.sh` 作为 `TIMECMD` 传给 Rocq 生成的 Makefile（curl 的 `Makefile` 也在每次 `coqc` 前加了它），每个 `.v` 的耗时写进结果中的 `timing.tsv`。汇总任务在运行摘要中列出本次构建最慢的 20 个文件；每个目标的总耗时在其状态行中。全部日志、`audit.out` 和计时在 `nginx-vst-logs` 与各 `vst-result-*` 工件中。

## 6. 回归测试

`scripts/vst/test_vstplan.py`（51 个用例，何时运行见第 10 节）在本仓库的副本上检查：理论文件、文档、`ci.yml` 的改动不改变任何指纹；单元文件、共享文件、模型文件、构建脚本、工具链的改动只改变依赖它们的目标；文件与 `units.tsv` 不符时指纹改变；main 上的增量、被取消或失败的中间运行、部分失败、改回原样、全量、PR（基点比较、PR 账本、main 读不到 PR 账本、没有基点时全部构建）、清单无法确定时构建、被改坏的账本条目不被使用、单目标立即记录（审计行不合基线、计划后复用的结果、构建中指纹改变时不记录）、汇总的判定、过期条目的清理；计划缺目标、目标重复、多出目标、模式不允许的决定、未知决定或模式、计划指纹与检出不符、结果属于别的目标时汇总失败；格式版本、提交、运行号、日期、状态行身份、审计行、`audit.out` 任何一项不合格的账本条目不被使用；计划不合格或缺 `audit.out` 时不写账本；计划后复用：取用已验证的结果、来源不被改写（丢失的条目按原来源补回）、没有已验证结果时不取用、来源不合格时汇总失败；`e2e/nginx` 的清单含闭包、七个单元与 `e2e/` 的每个文件，只改别的单元不改变它，`closure.txt` 中出现闭包外的路径时直接构建；推迟：找到引入这组输入的提交、只在它的运行还没结束时推迟、那次运行已结束时照常构建、账本中有结果时先复用、目标的输入再次改变时构建、汇总接受推迟且不写账本、PR 与全量的计划中出现推迟时汇总失败、没有令牌时不推迟。

## 7. 本地

`make -C implementations/nginx U=<单元>` 照旧。`tools/build-unit.sh` 在本地记录每个单元上次通过时的输入指纹，指纹未变时直接输出上次的审计行；设 `FV_NO_REUSE=1` 强制重编。

## 8. 公理检查与证明项审计

### 整库公理检查

`scripts/check-axioms.py` 对 `theories/`、`implementations/nginx/model`、`implementations/nginx/bridge` 与 `implementations/haproxy/` 的 `model`、`bridge` 的每一个常量检查公理。以前是对约一万三千条定理逐条 `Print Assumptions`，每条都重新遍历它依赖的全部证明；现在每批模块写成一个提到全部常量的项，只问一次，Rocq 对每个常量只访问一次。

- 常量名取自 Rocq 写在 `.vo` 旁边的 `.glob`，包括定义、归纳类型与嵌套模块中的定理，不靠源码文本猜测；`.glob` 中出现公理声明时直接失败。
- `theories/` 一批，约 40 秒，内存约 1.1 GB。nginx 桥接按编译闭包的大小分成几批，依次运行，每批约一分钟，内存约 9 GB；全部一次加载会超过 16 GB 的 Runner。
- `scripts/test_check_axioms.py` 用小型库确认：公理、`Admitted`（含嵌套模块中的）、关掉的 guard 检查、标准库的经典公理都会被查出。
- 失败时会列出公理的名字；本地用 `python3 scripts/check-axioms.py --each` 找出依赖它的定理。
- 其他脚本（`check-assumptions.sh` 与各研究线的 `check-*.sh`）在 `pr-check.py`（本地与 CI）中以 `CLOSED_BY=check-axioms` 运行：只核对自己名单中的每个名字都在上述常量之中，定理改名或删除仍会失败；冻结清单、独立性、文档引用等其余检查照常运行。单独运行这些脚本、不设这个变量时仍逐条检查。

### 审计结果的复用

`check-vacuous.py` 与 `ar-collect.py --check` 的结果，只取决于它们加载的编译产物、所读的文件和脚本本身（`scripts/audit-cache.py` 列出每项的全部输入）。`scripts/pr-check.py` 在本地据此决定是否运行：

- 相对分出时的 main 没有任何输入改动时，跳过：main 的内容在合入前检查过，手动全量运行再查一遍。改动包括未提交与未跟踪的文件；有文件被删除、输入清单或改动无法确定时，照常运行。
- 有改动时运行，通过后记进这台机器自己的账本（`~/.cache/fv-http/audit-ledger`）；同样的输入再次检查时直接取用结果。
- `--full` 两样都不用。CI 没有这份账本；GitHub 上能省去哪些，见下面的“增量检查”。

`ar-collect.py --check` 额外核对 `scripts/ar_rocq.py`、`registry/assets.json`、`registry/evidence/ar-local.json` 和证据中 `source_sha256`、`deps.inputs` 列出的源码。即使只改注释、编译产物相同，相关源码的哈希变化也会触发重采集。重采集时，`rocqchk` 与条目查询、定义图展开并行执行，日志分别记录三项耗时。`rocqchk` 分成多份并行：每份用 `-norec` 只检查自己的库、其余只加载，每个库恰好在一份中，合起来与一次运行检查的内容相同（以前那一次要 8 到 10 分钟）。只加载的库里，封装模块的常量会被报成公理，所以公理以检查它所在库的那一份为准；`--check` 把合并结果与登记文件比较，不一致就失败。

- **指纹**：覆盖以下内容。
  - 脚本本身。
  - 审计的入口模块。`check-vacuous` 的入口是 `theories/` 与 `implementations/nginx/bridge/` 中直接或间接 Require `ImplContract` 的全部模块，与脚本自己的算法相同；新模块加入这个集合时，指纹随之改变。
  - 入口模块按 Require 行求出的依赖闭包中，每个模块在 `_build/default` 下的 `.vo`。`.vo` 记录了它加载的库的摘要，即使某个依赖被 Require 扫描漏掉，它的改动也会反映到这里。
  - `implementations/nginx/model` 与 `common/compcert` 下的全部 `.vo`。
  - `flake.nix`、`flake.lock`。
  - 缺任何一个 `.vo` 时，视为不确定，直接运行审计。
- **账本**：审计退出码为 0、并且运行前后指纹不变之后才写。条目必须满足以下条件才会被采用，否则直接运行审计：格式版本、审计名、指纹都对得上；退出码为 0；记录了提交和运行号；日期不超过 60 天；保存了输出。
- **复用时**：打印原来的输出，并写明是哪次运行、在哪个提交上验证的。`check-vacuous` 的文本扫描（`--text-only`，几秒钟）每次照常运行。
- **测试**：`scripts/test_audit_cache.py` 共 20 个用例（第 10 节）。

### 增量检查

PR、合入和推到 main 的运行只重跑输入变了的检查，手动与发布运行全部重跑。目前省去这几类：

- **检查器自己的测试**（`pr-check.py` 中带 `*_tests` 的命令）：它的脚本、所用的登记文件与报告都没有改动时不跑。范围在 `scripts/ci-scope.py` 的 `PATHS` 中。理论文件不算在内：检查器本身每次都在真实数据上运行，定理改名或删除由它报告。
- **长审计**：登记证据的重采集（`ar-collect.py --check`，含 `rocqchk`）、`check-vacuous.py`、`check-indep.py` 与 `check-blind.py`。输入清单由 `scripts/audit-cache.py` 给出，任何一个文件改动、删除，或清单无法确定时照常运行。
- **整库公理检查**：`check-axioms.py --since` 只检查改动的模块和直接或间接依赖它们的模块，其余模块的常量就是基准提交上检查过的那些。工具链、dune 文件或脚本本身有改动、有文件被删除时检查全部。
- **各研究线的脚本**（`pr-check.py` 的 `LINES`：`check-sd`、`es`、`p3`、`mt`、`inv`、`il`、`ip`、`ps`、`iv`、`iv-life`、`iv-xi`、`delta-i`、`iv-pair`、`ref`）：改动影响不到时不跑。输入不靠人登记，由 `scripts/line_scope.py` 从脚本文本中读出：脚本和它调用的脚本、它们点名的理论文件及其依赖、点名的冻结清单与报告。认不出用途的文件算作输入。`implementations/` 下建在理论库之上的各层（`LAYERS`：`conformance`、`lifecycle`、`delta`、`models`、`pair`、`conn`、`whole`、`hapconn`）从宽处理：这些目录里的任何改动都算作输入；点名其中一个目录的脚本，以全部各层 Require 的理论文件及其依赖为输入；提到这些层的库名、或与其中文件同名的理论文件也算。新加一层时要登记到 `LAYERS`，`test_line_scope.py` 会提醒。`check-legacy.sh` 读全部理论文件，每次都跑。
- **`pr-check.py` 自己的改动**：只增减或修改 `GROUPS` 中的命令时，新的命令一定运行，其余照上面的规则。多数研究阶段都要在这里登记自己的检查，以前每次都触发全部自测和研究线脚本。脚本的其他部分有改动时仍全部运行。

其余检查每次都跑。没有声明范围的命令（包括新加的测试）也每次都跑。

**与哪个提交比较。** `scripts/verified-base.py` 找 main 上最近一个通过了全部检查的提交，即提交状态 `checks` 为 success 的那个。`land.yml` 在推进 main 之后标记，`ci.yml` 在 main 上跑完检查之后标记。以下情况没有基准，全部检查照跑：

- 最近 60 个提交都没有标记；
- main 上最近一次全量运行没有通过检查；
- GitHub API 查询失败。

**风险与兜底。** 范围漏列了某个输入时，这项检查会被误跳过，要到下一次全量运行才发现。全量运行不定时，由仓库所有者手动发起，所以间隔越长，这类错误可能留得越久。全量运行失败之后，PR 与合入自动退回全部检查，直到有一次全量运行通过。新增检查时先不声明范围；它变慢了，再声明。

手动全量运行：在 GitHub 的 Actions 页选 build，在 main 上点 Run workflow，`before` 留空，或者执行

```sh
gh api -X POST repos/tut1vog/fv-http/actions/workflows/ci.yml/dispatches -f ref=main
```

它不看改动范围，全部检查重跑，VST 目标全部重建，占用多台 Runner 一到两个小时。适合在这几个时候各跑一次：

- 一批研究阶段合入之后，或一条研究线冻结、收尾时；
- 改动了 `scripts/line_scope.py`、`scripts/ci-scope.py`、`scripts/audit-cache.py` 或 `LINES`，合入之后；
- 对外引用 main 上的结论或打发布标签之前；
- 怀疑某项检查被误跳过时。只想复查一组，在本地运行 `python3 scripts/pr-check.py --full <组名>` 即可。

### check-vacuous 的做法

要确认的是：依赖 `ImplContract` 的模块里，除登记的几条外，没有常量用到互相矛盾的前提 `AcceptBound` 或空真的 `hap_contract`、`ngx_contract`。脚本与整库公理检查用同样的分批，每批写成一个提到全部常量的项，用 `Print All Dependencies` 让 Rocq 的内核一次给出它们（含不透明证明）的全部依赖，每个常量只访问一次。结果中没有目标名称，这一批就通过；出现时二分查找是哪个常量。登记的几条单独逐个查，它们必须确实用到前提，这同时说明这种查法看得见目标。

以前的做法是逐轮打印每个可达常量的全文、从文本中找出名称、再打印下一轮，要启动约 120 个 Rocq 进程，每个都重新加载同一批库，从头运行 25 到 31 分钟。旧做法保留为 `--walk`（加 `--no-prune` 则不剪枝），用于对照；`scripts/test_check_vacuous.py` 用小型编译样例核对三种结果一致，覆盖间接违规。

## 9. 入口文档的片段

`docs/results.md` 与五个入口文档中按研究线增长的列表和表格（研究成果、已证结论、覆盖范围、路线图、局限、关系表、概念表、阅读路径、定理索引的各节）是生成区域，由 `docs/entry/` 下每条研究线一个的片段文件拼成，约定见 [`entry/README.md`](entry/README.md)。以前每个研究阶段的 PR 都要改这六个文件，而且常常改同一张表的相邻几行，几个分支同时开着时，后合并的总要解冲突、再跑一遍 CI。现在：

- PR 只改自己研究线的片段文件，不碰生成区域。不同研究线的分支改的是不同文件，不会在入口文档上冲突。
- 片段不手写由机器计算的数目，而写占位符（如 `{{ar.evidence}} 条证据`），生成时由 `scripts/ar-delta.py` 从登记表算出填入。登记一条证据不再需要改任何片段，两个各自登记证据的分支也不会在数目上冲突；`ar-delta.py` 的 D01 拒绝片段中手写的数目，即使数目正确。
- AR 报告中由脚本从登记表生成的区域（`docs/ar-i.md`、`ar-ii.md` 的统计，`ar-iii.md` 的证据表，`ar-final.md` 除历史回放外的生成部分）同样处理：`entry-docs.py generate` 一并重新生成，PR 不提交，合入时生成。`pr-check.py` 先在工作区中重新生成，再运行各项 AR 检查，最后把生成的文本还原，所以检查的仍是登记表给出的文本。以前每登记一条 CI 作业或外部证据，这几张表都要在 PR 中重写，并行的分支总在同几行上冲突。
- `pr-check.py` 还检查片段能拼成入口文档，并且 PR 没有手改或提交生成区域与派生区域（与 PR 基点比较）；`scripts/test_entry_docs.py` 有 17 个用例（第 10 节）。生成时还检查仓库首页 `README.md` 没有生成区域：README 由人工维护，研究成果只进 `docs/results.md`。
- 检查入口文档中的定理陈述与模块名（`check-readme-theorems.py`）也在重新生成之后，所以检查的总是合并后会出现在 main 上的文本。
- 合入时由 `land.yml` 重新生成，和合并结果放在同一批提交里一起检查、一起进入 main（第 11 节）。以前是合并后由 `entry-docs.yml` 另推一个提交，每合并一个 PR，main 就变两次。`entry-docs.yml` 只在手动合并之后还起作用；它用 `GITHUB_TOKEN` 推送，不会再触发 CI。
- 片段拼接的结果逐字节等于拆分前的文档（迁移时已核对）。README 的四个生成区域迁到 `docs/results.md` 时，同样核对了片段拼出的文本与迁移后的文档一致。

## 10. Runner 与合并要等的检查

账户同时只有 20 台 Runner，标准机器只有 16 GB 内存。各次运行做的事：

| 任务 | PR | 合入之后的 main | 手动、发布 |
| --- | --- | --- | --- |
| `fast`：`pr-check.py` 的 `static` 组（只读源码与历史，不编译） | 运行，约 1 分钟；草稿 PR 只有这一项 | 不运行 | `static` 组在 `checks` 中运行 |
| `vst-plan`、VST 目标、`nginx-e2e` 与四个汇总 | 不运行 | 输入没有验证过的目标 | 全部，不复用 |
| `validation`（独立来源对照、真实 nginx 对照） | 不运行 | 输入改变时 | 运行 |
| `checks`（`checks.yml`：`pr-check.py` 的各组，短的几组合用一台） | 可评审的 PR 运行，检查的是与当前 main（叠加的 PR 则是它的目标分支）合并的结果 | 不运行，`land.yml` 已对同一个提交跑过；不经 `land.yml` 推到 main 的提交在这里补跑 | 运行 |

- 没有设置分支保护。合入 main 用 `land.yml`（第 11 节），不直接点合并。
- **main 变红时先修好，再合并下一个改到同一处的 PR。** VST、`nginx-e2e` 与 `validation` 的错误要到合并之后才看得到。改动这些目标输入的人在合并后查看那次 main 运行的结果，失败就马上修正或撤回。失败的目标不会写入账本，之后每次推送都会重新构建它，main 一直是红的，直到修好。
- 改到 VST 单元时，可以先在本地构建那个单元（第 7 节），避免把错误带进 main。`e2e/*.v` 中 Rocq 9.1 不支持的写法由 `static` 组中的 `check-e2e.py --closure` 直接拒绝。
- `validation` 的输入包括被抽取程序的 Require 闭包中的理论文件，由 `scripts/ci-scope.py` 按这次推送改动的文件决定；改动无法确定时运行。检查器自己的回归测试在本地和 GitHub 上都按改动决定是否运行，手动全量运行中全部运行（第 8 节“增量检查”）。
- 只关乎排版、不影响证明或证据的规则（例如 README 的字数）不放进 CI。
- `nginx-unit` 同时最多 8 台，给其他运行留出 Runner。
- 同一个 PR 推送新提交时，旧运行整体取消（工作流级 `concurrency`）；main 上同一目标同时只构建一次。后到的运行如果没有改这个目标，推迟给正在构建它的运行，不再排队；改了它的才排队（第 3 节）。

## 11. 分支、检查与合入 main

开发在分支上进行，检查在 GitHub 上进行，main 只由 `land.yml` 推进。三者互不等待。

| 阶段 | 做什么 | GitHub 运行什么 |
| --- | --- | --- |
| 研究分支，没有 PR | 随时推送；不需要合并 main，不需要通过记录 | 无 |
| 草稿 PR | 同上，用来展示进度 | `fast`，约 1 分钟 |
| PR 标为可评审（ready for review） | 评审与下一阶段的开发同时进行 | 全部检查，对象是与目标分支合并的结果；再次推送时取消旧的运行。叠在另一个 PR 上的 PR 也一样，不必等目标改成 main |
| 合入 | 请求 `land.yml`，可以一次合入几个 PR | 对候选提交跑全部检查，通过后把它推成 main |

**合入。** 在 Actions 页面运行 `land`，填 PR 编号；或者：

```sh
gh api -X POST repos/{owner}/{repo}/actions/workflows/land.yml/dispatches -f ref=main -f 'inputs[prs]=553 554'
```

加 `-F 'inputs[dry-run]=true'` 时只检查，不改 main。每次合入做三件事：

1. **候选提交**（`scripts/land.py`）：在当前的 main 上依次合并各 PR，生成入口文档，推到分支 `landing/candidate`。有冲突、是草稿、手改了生成区域时直接停下。
2. **检查**：对候选提交运行 `checks.yml` 的全部组。各 PR 自己的运行留下的 dune 缓存会先取来，编译过的证明不再编译；检查按第 8 节“增量检查”只重跑输入变了的部分。
3. **推进 main**：把**同一个提交**推成 main，不再合并一次。然后启动 main 的运行（VST、`nginx-e2e`、`validation`）。

任何一步失败，main 不变，各 PR 上会有一条说明。

**检查的耗时**由最慢的一组决定。2026-12-24 以前是 `records`，28 到 47 分钟，偶尔超过 60 分钟的上限：检查器自己的测试 `test_check_td_sigma.py` 对同一批源文件重复做同样的正则匹配，占 13 到 24 分钟；`ar-collect.py --check` 中的 `rocqchk` 又占 7 到 10 分钟，排在它后面。现在检查器按文本内容缓存匹配结果，用例一个不少；`ar-collect.py` 单独成组（`collect`），与 `records` 并行。新写的检查器测试如果要反复调用整个检查，也应这样缓存从源文件得出的结果。

**研究线的检查分成几组。** `lines-1 lines-2` 一度又成为最慢的一组：2026 年 12 月下旬 IV 与 DELTA 线的四个脚本（`check-iv-life`、`check-iv-xi`、`check-delta-i`、`check-iv-pair`）合计约 27 分钟，排在同一台 Runner 上，而且不论改了什么都运行，一次合入的检查从 6.5 分钟增加到 39 分钟。现在后三个各占一台 Runner（`lines-xi`、`lines-delta`、`lines-pair`），四个都按改动范围决定是否运行（第 8 节）。检查内容没有减少。今后某个脚本超过五分钟时，在 `pr-check.py` 紧接 `GROUPS` 的那张表和 `checks.yml` 中同样单独成组；各研究线仍在 `lines-2` 中登记脚本。

**参考实现单独一组。** `ref` 组运行 `scripts/check-ref.sh`：构建并提取 [REF](../ref/README.md)，用 `rocq check` 复查它和它依赖的全部模块，核对主要定理没有公理、HF 最终入口逐条有判定，再在本机回环上运行 HTTP/1.1、HTTP/2、HTTP/3 和跨版本转换的实验。它在自己的 Runner 上与其他组并行，另需 QUIC 传输库，由 `checks.yml` 按 `ref/quic-requirements.txt` 安装。改动影响不到 REF 及其依赖的 HF 时不跑。

叠加的 PR 不需要为了触发检查而手动运行 `ci.yml`：手动运行是全量运行，重建全部 VST 目标，占用多台 Runner 一到两个小时。

**已有的结果何时有效。** 检查结果只对它检查过的那个提交有效，这一点没有放宽。变的是顺序：合入请求排队，一次只处理一个，所以检查期间 main 不会变，结果到推送时一定还有效。分支上的检查结果只用来尽早发现问题，main 前进后不需要重跑，也不需要把 main 合并进分支；只有真的冲突时才需要。

以前，要合入的内容必须包含最新的 main，而检查在各自的机器上进行。一个 PR 合并后，其他 PR 都要重新合并 main、重新检查。2026-12-22 的 17 个 PR（535 至 551）共合并 main 26 次，从第一次为合入而合并 main 到真正合入，累计 10.1 小时，最长的一个 130 分钟。

**约定。**

- 合入用合并提交，不压缩。这样同一个长期分支可以继续开发，之后用新的 PR（或仍然开着的同一个 PR）再次合入，不会与自己已合入的内容冲突。
- 只在关键节点合入，几条线同时到达时一次合入。几个一起失败时逐个合入，找出出错的那个。
- **改动 `.github/workflows/` 的 PR 要手动合并**：`GITHUB_TOKEN` 无权推送工作流的改动。等它自己的检查通过、没有合入在进行时再合并；推到 main 后 `ci.yml` 会再检查一遍。
- 仓库属于个人账户，用不了 GitHub 自带的合并队列（只提供给组织的仓库），所以由 `land.yml` 实现。

**在本地**只需跑与改动有关的部分，尽早发现错误：

```sh
nix develop --command python3 scripts/pr-check.py axioms   # 只跑一组；--list 列出各组
nix develop --command python3 scripts/pr-check.py          # scripts/build.sh，再跑全部检查
nix develop --command python3 scripts/pr-check.py --full   # 同上，不跳过也不复用任何一项
```

| 在本地失败时 | 检查 |
| --- | --- |
| 脚本失败 | 编译与回归语料；整库公理检查；全部冻结清单（SD、ES、INV、IL、IP、PS、旧证明陈述、端到端陈述、EV 与 EVAL 的冻结项）；各研究线脚本；`check-vacuous`、独立性检查；计划、账本与 EVAL 检查器的自测 |
| 只列为“reported”，在 GitHub 上同样算失败 | 资产登记表与 CI 作业证据（`ar-*.py`，EVAL 除外）、`ar-collect`、入口文档片段、文档引用的定理陈述、EV 证据记录之间的一致性、PC 证据表（`pc-accept.sh`）、证明项依赖记录（`impl-deps-term`、`ev-term-deps`），以及这些检查器自己的测试 |

- 不在这份清单里的只有 VST、`nginx-e2e` 与 `validation`：前两者用另一套工具链（含非自由的 CompCert），编译以小时计；`validation` 要构建真实的 nginx。它们在合入后的 main 与手动全量运行中检查（第 10 节）。
- 全量运行用同一份清单从头检查一遍，不复用任何结果，约 1 到 2 小时。没有定时运行，需要时由仓库所有者手动发起：Actions 页面的 `build`，分支选 main，`before` 留空；或 `gh api -X POST repos/{owner}/{repo}/actions/workflows/ci.yml/dispatches -f ref=main`。冻结条目被就地改写要与旧提交比较才看得出，所以全量运行的 EVAL 检查以三天前的 main 为基准。
- `scripts/build.sh` 编译全部证明：`theories/` 用全部核；nginx 桥接中加载连接模型 `PCNgxConn` 的十几个文件各要 8 到 10 GB，每 12 GB 内存一个任务；其余桥接文件最多约 5.3 GB，每 6 GB 一个任务。直接 `dune build` 在 16 GB、4 核的机器上从零编译会耗尽内存。
- 命令逐条运行，单条最多占约 9.5 GB 内存；检查器自测只用 Python，并行运行。
- `scripts/build.sh` 与 `pr-check.py` 都把 `DUNE_CACHE` 设为 `enabled`，与 CI 相同，避免两种设置交替使用时重新编译。
- `scripts/test_pr_check.py` 核对：冻结与公理检查都会让脚本失败；`checks.yml` 包含每一组；`land.yml` 推到 main 的就是检查过的那个提交，检查没有通过就不推；跳过与复用的条件。`scripts/test_land.py` 核对候选提交的构造与拒绝条件。

## 12. 缓存配额

GitHub 给每个仓库 10 GB 缓存，超出时先删最久未用的。dune 缓存一份约 1.5 GB，以前每个 PR 的每次推送都存一份，几份就占满配额，把 VST 工具链（约 0.7 GB，重建要 14 到 19 分钟）和 `e2e/nginx` 的分层缓存挤掉。现在：

- **dune 缓存只由 main 上的运行（推送、手动与合入）保存**，键取自源码内容，源码没变就不再存。PR 的运行只读取它。main 上的 `validation` 从最近的一份开始增量编译。
- **同一次运行内用工件传递**：`build` 把编译后的 dune 缓存打包成工件 `dune-cache`（保留一天，不占缓存配额），审计任务和全量运行的 `validation` 用 `.github/actions/restore-dune-cache` 取出。取不到时给出警告并从头编译，结果不受影响。
- **PR 之间只传新增部分**：PR 的运行另存一份 `dune-new`（保留七天），只含它在 main 的缓存之外新编译出的文件，`land.yml` 取用它。以前每个 PR 都取整份缓存（约 1.2 GB），五个 PR 一起合入时，光下载就用了近 9 分钟。
- **`prune-caches`** 在 main 的运行中删除较旧的 dune 与 e2e 分层缓存，各留最新两份。只有这个任务有 `actions: write` 权限，它不在 PR 上运行。

新增大体积缓存之前先算配额：`gh api repos/{owner}/{repo}/actions/cache/usage`。
