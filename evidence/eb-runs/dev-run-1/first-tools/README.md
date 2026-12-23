# 第一编码者的工作脚本（原样归档）

P-EB 在 EB42–EB45 中做第一份编码时用的脚本与中间结果。它们与第一份编码一起封存，**揭盲之后才公开**，这里原样保留，没有改动，包括其中的容器内路径。

| 文件 | 用途 |
|---|---|
| `build.py` | 从迁移的第二轮编码出发，套用 `edits.py` 的逐条修改，生成 `first.json` |
| `edits.py` | 对照原文逐条修改的内容 |
| `units.py` | 各单元的研究域、结论、原因与充分性主张 |
| `results.py`、`results.json` | 第一份编码的本地统计，即报告第 5 节的数字 |

封存时与 `first.json` 放在一起的还有 `items.json`（条目编号）与 `digest`（承诺摘要）。前者可以用公开的盐重算：`python3 scripts/eb_freeze.py items RUN SALT`；后者登记在 `dev-run-1.json`。这两个文件不再单独归档。
