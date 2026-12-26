<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBridge HSChain HSClose HSConn HSCons HSDomain HSDrift HSExec HSFixed HSFree HSGot HSHead HSIdle HSJoint HSKeep HSLife HSLimit HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStrong HSTail HSTimeout HSTrack HSTrip = 1197 -->

# HTTP 标准安全性 HS-IV-R（第四批）：客户端那一侧不再需要级别

机证在 `theories/HSDrift.v`（8 条，HS375–HS377）。没有新增执行域。

HS-F169 的第一项：`HSMinv.MixRun` 与 `HSTimeout.LocRun` 仍然要求客户端处于 `Should`，
而冻结的 `HSFixed.DomKeep`、`DomShould` 只要求客户端**不漂移**（`HSClose.NoDriftStep`）。
这一批把这个缺口补上。

## 1. 客户端那一步（HS375）

`HSDrift.client_step_idle_nodrift`：把 `HSIdle.client_step_nodrift`（不漂移版本）里的
`HFMulti.Framings` 换成 `HSMinv.IdleFramings`。

脚本是原来那一条的脚本，两处用到分帧条件的地方改走 `HSMinv` 的弱化引理
（`aheadc_client_fill_idle`、`crossing0_ahead_idle`）。
**原定理原封不动**——冻结的陈述不动，这是刻意的。

## 2. 不要级别的运行（HS376）

`HSDrift.MixRunD`：客户端那一步要求不漂移与 `IdleFramings`，服务器那一步仍要求完整 `Framings`。

- `HSDrift.mixrund_minvc`、`mixrund_strict`：**无条件**地给出不变量与严格归属，
  前提里**没有** `obeys (c_lv c) Should`。
- `HSDrift.mixrun_mixrund`：有级别的运行是它的实例（经 `HSIdle.should_no_drift`），
  所以去掉级别没有丢掉任何运行。

## 3. 接上 HS-O52 的接口（HS377）

`HSDrift.LocRunD` 在客户端那一侧同上，在服务器那一侧只要 `HSTimeout.ServerNeedsPre`。
于是 `locrund_minvc`、`locrund_strict`：在 `HSTimeout.ServerStepLocal` 这个**假设**之下，
不变量既不需要级别，也不需要全局分帧条件。

这仍然要求：客户端读到的每个序号上分帧一致，以及服务器答复的那个序号上分帧一致。
所以它**没有**解决末尾那一条。

## 4. 没有做的事

- **服务器那一步没有被弱化**。`MixRunD` 仍取完整 `Framings`，`LocRunD` 取的是假设。
  HS-O52 在 HF 那边。
- **HS-F169 的第二项没有解决**：`IdleFramings` 本身正是 `Idled` 与 HEAD 相遇时失败的那一条
  （`HSTimeout.idle_head_breaks_framings`）。本批只去掉级别，没有去掉这个条件。
- 第三批已经判定：携带完整 `MInvC` 的归纳不可能判定每一条满足性质的运行
  （`HSStrong.strict_without_minvc`）。本批仍在完整 `MInvC` 的框架里，
  所以它改善的是**前提**，不是**覆盖面**。

## 5. 判定表

| 问题 | 之前 | 现在 |
| --- | --- | --- |
| 客户端归纳是否需要 `Should` | 需要（`HSMinv.mixrun_minvc`） | **不需要**（`HSDrift.mixrund_minvc`，只要不漂移） |
| 去掉级别是否丢运行 | — | **不丢**（`mixrun_mixrund`） |
| 服务器那一步能否只要局部条件 | 未判定 | 仍是**假设**（`ServerStepLocal`，HS-O52） |
| `IdleFramings` 在 HEAD 重合时失败 | 已知 | 仍**未处理**（HS-F169 第二项） |
| 完整 `MInvC` 的覆盖面 | — | 第三批已判定**不足**，本批未改变 |

## 6. 检查

- `scripts/check-hs.sh`：46 个文件通过，本文的 `hs-count` 为 1197，冻结陈述未变。
- `scripts/check-readme-theorems.py`、`scripts/entry-docs.py check-pr`：通过。
