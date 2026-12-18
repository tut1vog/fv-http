# SD38：评估前的候选定义冻结

外部评估（SD39–SD44）要用一组定义去判一批公开研究。只有在判之前把定义固定下来，评估结果才有意义；否则任何不一致都可以通过事后修改定义来消除。本阶段的冻结有两层。

## 1. 机器冻结

`scripts/sd-freeze.py` 从下表 23 个候选出发，在 `Set Printing All` 下打印每个候选，以及它沿 SD 定义逐层展开时用到的全部定义，共 90 个。每个打印文本连同 SHA-256 写入 [`smuggling-candidates-frozen.txt`](smuggling-candidates-frozen.txt)。

`scripts/check-sd.sh` 每次运行 `sd-freeze.py --check`。下面两种改动都会让 CI 失败，并报出改动的定义名：

- 改动任何候选的数学内容；（**SD45 修订**：准确地说是改动了打印文本。文本变化不必然是语义变化；反过来，SD 之外定义的语义变化查不到。）
- 改动它们展开时依赖的任何定义。

证明、注释和新增定义不受影响，所以以后仍可以加定理，只是不能悄悄改定义。

冻结范围止于 SD 文件。`CompTrace.faithful_tr`、`accept_stable` 等主线定义由主线的审计负责，不在本快照内。

| 候选 | Rocq | 首次出现 | 在评估中的角色 |
| --- | --- | --- | --- |
| A 请求序列前缀 | `SDCorrespondence.PrefixFree` | v1 | 对照：位置即对应 |
| B 边界 / 失步 | `CBoundary`、`Desync` | v1 | 候选 `Desync` |
| C 来源完整性 | `ProvFree`（7 个合取项） | v1 | 背景：H1 上等价于 `AlmostBoundary` |
| 内容完整性 | `Integrity` | v1 | 负对照的归类：改写、截短 |
| 区间来源违反（已冻结） | `SDLayers.StructViolation` 作用于 `SDCarrier.ctrace` | v2 | 候选「消耗来源」 |
| H1 刻画 | `AlmostBoundary`、`P_h1` | v2 | 背景 |
| 消息来源 | `SDSyntax.MClean`；`SDControls.MsgViolation` | v3；v5 | 候选「消息来源」 |
| 二元语法参照 | `RefOK`、`RefViolation`、`HeadAgree` | v3 | 候选「参照」 |
| 截短与更细的参照 | `SDPoint.RefExact`、`RefTrunc`、`RefOK2`、`CWF` | v4 | 诊断 |
| 读取器契约 | `SDMsg.MsgFaithful`、`SDSynObs.HeadFaithful`、`WHead`、`SDUnique.StableOn` | v3、v4 | 契约执行的前提 |
| 吞请求 | `SDControls.Swallowed` | v5 | 候选「吞请求」（O18） |

`MsgViolation` 与 `Swallowed` 是本阶段新加的两个定义。前者只是把 v3 的 `MClean` 写成存在形式。后者是 O18 的第一个形式化。两者都在评估开始前加入快照。

## 2. 评估中使用的五个候选

SD41 的判定函数 `SDControls.classify` 对五个候选给出布尔判定，并由 `classify_sound` 证明与上面的 Rocq 定义一致：

| 记号 | 候选 | 定义 |
| --- | --- | --- |
| K1 | 失步 | `Desync cs ce` |
| K2 | 消耗来源违反（冻结的 `StructViolation`） | `StructViolation (ctrace cs ce)` |
| K3 | 消息来源违反 | `MsgViolation cs ce me` |
| K4 | 二元语法参照违反 | `RefViolation cs hs ce me gs` |
| K5 | 吞请求 | `Swallowed cs ce me` |

`separated` 证明这五个候选两两不同：每两个候选都至少在一个对照上判定不一致。

## 3. 不冻结的部分

- 请求走私的最终定义：这正是外部评估要回答的问题。
- 对照集（SD41）：以后可以增加对照。已有对照的判定由定理固定，改动会让证明失败。
- 参考文献集（SD39）：按协议增补，每次增补都要记录日期。
