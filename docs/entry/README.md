# 入口文档的片段

`docs/results.md` 与 `docs/` 下的五个入口文档（`architecture.md`、`theorems.md`、`limitations.md`、`roadmap.md`、`theory-guide.md`）中，按研究线增长的列表与表格是**生成区域**，夹在下面两行之间：

    <!-- BEGIN entry 区域名 -->
    ……
    <!-- END entry 区域名 -->

区域的内容由本目录下各研究线的片段文件拼成，每条研究线一个文件（`es.md`、`ps.md`、`impl.md` 等；`core.md` 放表头和不属于单条研究线的条目）。片段文件中的一个片段是

    <!-- entry 区域名 序号 -->
    片段正文，直到下一个片段标记或文件末尾

正文末尾的空行会去掉，开头的空行保留。生成时，同一区域的片段按序号从小到大排列，序号相同时按文件名排列，再用换行连接。现有片段的序号按 100 的间隔给出，在两条之间插入新条目时取中间的数即可（例如在 `2300` 与 `2400` 之间用 `2350`）。

## 数目写成占位符

片段中由机器计算的数目不手写，写成占位符，生成时填入从登记表算出的值（`scripts/ar-delta.py` 的 `entry_values`）：

| 占位符 | 值 |
|---|---|
| `{{ar.evidence}}` | 外部证据登记表中的证据条数 |
| `{{ar.claims}}` | 分层主张条数 |
| `{{ar.conflicts}}` | 冲突条数 |
| `{{ar.unresolved_trust}}` | 处置为 UNRESOLVED 的信任项条数 |
| `{{ar.supported_claims}}` | 当前 SUPPORTED 的主张条数 |
| `{{ar.assets}}` | 登记资产条数 |

例如 `{{ar.evidence}} 条证据、{{ar.claims}} 条分层主张`。登记新证据时不改片段，合并后 main 重新生成，数目自动更新；两个各自登记证据的分支不会在数目上冲突。未知的占位符让 `generate` 报错；片段中手写这些数目（即使正确）是 `ar-delta.py` 的 D01 FAIL。

## AR 报告的派生区域

`docs/ar-i.md`、`ar-ii.md` 的统计区域（`ar-stats`）、`docs/ar-iii.md` 的证据表（`ar-evidence`）和 `docs/ar-final.md` 中除历史回放（`replay`）外的生成部分，由 AR 脚本从登记表算出。`generate` 一并重写它们，规则与生成区域相同：PR 不提交，合并后 main 重新生成；CI 在运行 AR 检查前先在工作区中重新生成。本地运行 `make check-ar` 或 `python3 scripts/entry-docs.py generate` 后，提交前用 `reset` 恢复。

## 研究线的分支怎么改

1. 只改本目录下自己那条研究线的片段文件：修改已有条目、加新条目（新序号）、删条目。不同研究线的分支改的是不同文件，合并时不会在入口文档上冲突。
2. **不要**手改生成区域或派生区域，也不要提交重新生成后的文档。CI 的 `entry-docs` 检查会拒绝在 PR 中改动这些区域；改错了可以用
   `python3 scripts/entry-docs.py reset --base origin/main`
   把区域恢复成 main 上的样子，区域之外的修改都保留。
3. 想在本地看效果时运行 `python3 scripts/entry-docs.py generate`，看完用上面的 `reset` 恢复。
4. 生成区域之外的文字（标题、导语、段落）照常直接编辑。

PR 合并后，main 上的 `entry-docs` 工作流（`.github/workflows/entry-docs.yml`）重新生成入口文档并提交。CI 中读取入口文档的检查（`scripts/check-readme-theorems.py`）先在工作区中重新生成，再检查，所以检查的总是片段拼出来的文本。

项目规范中“同一个 PR 同步更新入口文档”的要求不变，只是改动写在片段文件里。

## 仓库首页 README 不是生成文档

仓库根目录的 `README.md` 完全由人工维护，没有生成区域。研究成果（原 README 的 `readme-results`、`readme-proved`、`readme-conditional`、`readme-coverage` 四个区域）已迁到 [`docs/results.md`](../results.md)，区域名改为 `results-main`、`results-proved`、`results-conditional`、`results-coverage`，片段写法不变。新增研究成果只改片段文件，不改 README；README 只在项目定位、核心贡献或重大研究结论发生变化时更新。

`generate` 会拒绝两种情况，所以 CI 的 `entry-docs` 任务会失败：README 中出现生成区域标记，或者 README 超过 5,000 个字符（`scripts/entry-docs.py` 的 `README_MAX`）。

`results-*` 区域里的链接相对于 `docs/` 目录书写（例如 `[ev-v1.md](ev-v1.md)`、`[../theories/Spec.v](../theories/Spec.v)`）。

## 新增区域

在入口文档中加一对 `BEGIN`/`END` 标记，并在片段文件中给出这个区域的片段。没有任何片段的区域、或者片段指向不存在的区域，`generate` 都会报错。
