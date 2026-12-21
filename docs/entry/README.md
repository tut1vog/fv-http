# 入口文档的片段

`docs/results.md` 与 `docs/` 下的五个入口文档（`architecture.md`、`theorems.md`、`limitations.md`、`roadmap.md`、`theory-guide.md`）中，按研究线增长的列表与表格是**生成区域**，夹在下面两行之间：

    <!-- BEGIN entry 区域名 -->
    ……
    <!-- END entry 区域名 -->

区域的内容由本目录下各研究线的片段文件拼成，每条研究线一个文件（`es.md`、`ps.md`、`impl.md` 等；`core.md` 放表头和不属于单条研究线的条目）。片段文件中的一个片段是

    <!-- entry 区域名 序号 -->
    片段正文，直到下一个片段标记或文件末尾

正文末尾的空行会去掉，开头的空行保留。生成时，同一区域的片段按序号从小到大排列，序号相同时按文件名排列，再用换行连接。现有片段的序号按 100 的间隔给出，在两条之间插入新条目时取中间的数即可（例如在 `2300` 与 `2400` 之间用 `2350`）。

## 研究线的分支怎么改

1. 只改本目录下自己那条研究线的片段文件：修改已有条目、加新条目（新序号）、删条目。不同研究线的分支改的是不同文件，合并时不会在入口文档上冲突。
2. **不要**手改生成区域，也不要提交重新生成后的入口文档。CI 的 `entry-docs` 检查会拒绝在 PR 中改动生成区域；改错了可以用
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
