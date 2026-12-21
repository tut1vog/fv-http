# AR 消费接口 ar/1（AR-F12）

其他研究线、脚本与审查者通过 `scripts/ar-query.py` 读取证明资产登记。登记文件的内部结构可以调整，这个命令的回答在同一主版本内只增不减。清单在 [`registry/interface.json`](../registry/interface.json)，阶段报告见 [`ar-final.md`](ar-final.md) 第 7 节。

## 1. 回答的格式

每次调用打印一个 JSON 对象：

```json
{"interface": "ar/1", "version": "1.0.1", "command": "claim", "as_of": "<提交>", "data": {...}}
```

编号未登记或参数不对时打印 `{"interface", "version", "command", "error"}`，退出码为 2。所有状态都是当场从登记文件计算的，`as_of` 是计算时所在的提交。

## 2. 命令

| 命令 | 参数 | `data` 中保证存在的键 |
|---|---|---|
| `asset` | 资产编号 | `id`、`type`、`stage_i`、`stage_ii`、`stage_iii`、`stage_iv`、`conclusions`、`gaps` |
| `claim` | 主张编号 | `id`、`type`、`layer`、`status`、`grade`、`conditions`（`direct`、`inherited`）、`derived_from`、`evidence`、`assets`、`why`、`stage_iv`、`conclusions` |
| `evidence` | 证据编号 | `id`、`type`、`kind`、`lifecycle`、`machine_freshness`、`fingerprint_ok`、`relations`、`assets`、`stage_iv` |
| `assumption` | 假设节点 | `id`、`type`、`claim`、`claim_status`、`assets`、`conditions_of` |
| `conclusion` | 结论编号 | `id`、`type`、`kind`、`text`、`assets`、`proof`、`level`（另有各类别自己的键） |
| `list` | `asset`、`claim`、`evidence`、`assumption`、`conclusion`、`conflict` | `kind`、`ids` |
| `boundary` | — | `unknown_claims`、`unsupported_claims`、`unresolved_trust`、`unknown_assets`、`assumptions`、`unchecked_correspondences`、`counts` |
| `matrix` | — | `rows`、`findings` |
| `status` | — | `assets`、`claims`、`evidence`、`conflicts`、`conclusions`、`claim_status`、`gate` |

`asset` 的四个阶段与 `ar-final.py trace` 相同（[`ar-final.md`](ar-final.md) 第 2 节）。`stage_iv.gate` 是当前树上与该对象有关的门禁结果：PASS、REVIEW 或 FAIL。

## 3. 编号

| 种类 | 格式 | 例 |
|---|---|---|
| 资产 | `AR-[A-Z]+-\d{4}` | `AR-IMPL-0004` |
| 信任项 | 资产编号加 `#t<序号>` | `AR-IMPL-0004#t2` |
| 主张 | `ARCL-…` | `ARCL-NGX-C-REFINES-SPEC` |
| 证据 | `AREV-…` | `AREV-CI-156577137887` |
| 假设 | `A:…` | `A:NGX-SHIM-LAYOUT` |
| 冲突 | `CONF-\d{2}` | `CONF-01` |
| 结论 | `ARCN-<类别>-\d{2}` | `ARCN-CONF-01` |

编号一经登记永不删除、永不复用，也不悄悄改绑到另一个对象（AR-F16）：资产不再适用时标记撤回（`withdrawn`），证据改变生命周期（EXPIRED、WITHDRAWN、SUPERSEDED），主张、假设、冲突、信任项与结论保留。

确需调整时，在 [`registry/id-migrations.json`](../registry/id-migrations.json) 中追加一条记录（只增不减）：

| `action` | 含义 | 要求 |
|---|---|---|
| RETIRED | 编号停用 | 以后不得再登记 |
| RENAMED | 改用新编号 | `to` 必须已登记；旧编号停用 |
| REBOUND | 同一编号所指的对象改变（主张文字的实质修订、信任项位置调整等） | 写明原因 |

每条记录含 `id`、`kind`、`action`、`date`、`reason`。各类编号绑定的对象见 [`ar-final.md`](ar-final.md) 第 7a 节。

## 4. 兼容性规则

| 变化 | 同一主版本 | 提升主版本后 |
|---|---|---|
| 新增命令、输出键、编号、登记文件 | 允许 | 允许 |
| 删除命令或输出键（I05） | FAIL | REVIEW |
| 改变编号格式（I05） | FAIL | REVIEW |
| 改变登记文件的 schema（I05） | FAIL | REVIEW |
| 删除已登记的编号（七类，I06） | FAIL；有 RETIRED / RENAMED 记录时 REVIEW | REVIEW |
| 编号改绑到另一个对象（I07） | FAIL；有 REBOUND 记录时 REVIEW | REVIEW |
| 复用已停用的编号；迁移记录格式错误（I08） | FAIL | FAIL |
| 删改已有的迁移记录（I09） | FAIL | REVIEW |

`python3 scripts/ar-final.py compat --base <提交>` 执行这些规则，CI 在 PR 上以目标分支为基准运行。`python3 scripts/ar-final.py check` 另外自检：每个命令在清单的示例编号上回答出声明的键，所有已登记编号符合格式，文件的 schema 与清单一致。

## 5. 迁移

提升主版本时：在 `registry/interface.json` 中改 `version` 的主版本，在本文件新增一节写明每项不兼容变化与消费者的改法，并在同一 PR 中更新 `scripts/ar-query.py` 的 `VERSION`。v1.0 之前没有需要迁移的消费者。
