# K3 正式规范（v7，SD55）

本文固定 fv-http 对单跳 HTTP/1.1 请求走私的正式定义。用户在 PR #224 的评审中决定采用 K3（`MsgViolation`）；本文把它写成一个独立的规范名字，并写明适用范围与可信假设。之后对定义的任何修改都应当新开版本号，并经过 `sd-freeze.py` 的冻结检查。

## 1. 定义

对一次单跳交换，记：

- `R`：写方（前端）意图的报文边界，配置里的 `cs`（写出字节流上每条报文的结束位置，单调递增）；
- `M`：读方（后端）实际解析出的报文，`ce` 给出每条报文消耗到的位置，`me` 给出报文本身的结束位置；
- `start(m_j) = ms ce j = prev ce j`，`end(m_j) = me_j`；`start(r_i) = prev cs i`，`end(r_i) = cs_i`。

```
SDSpec.SmugglingFree(R, M)  ⟺  ∀ m ∈ M, ∃ r ∈ R:  start(m) = start(r)  ∧  end(m) ≤ end(r)
```

即：读方解析出的每条报文都从写方某条报文的起点开始，并且不越过那条报文的终点。走私（K3 违反）就是存在一条报文，它要么从写方报文的中间开始，要么吞进了写方下一条报文的字节。

**命名（SD-R23）**：仓库里还有 `SDRelations.SmugglingFree`，是 v1 的参数化来源完整性（`∀ e, Sys e → ProvFree P (Obs e)`），现在只作为历史候选保留，以维持旧证明。正式文档一律写完整限定名；不带模块名的 `SmugglingFree` 不再使用。

## 2. Rocq 中的对应

| 名字 | 文件 | 内容 |
| --- | --- | --- |
| `SDSpec.SmugglingFree cs ce me` | `theories/SDSpec.v` | `∀ j < |me|, MClean cs ce me j`；已加入冻结快照 |
| `SDSpec.smuggling_free_iff` | 同上 | 在 `UWF`、`DWF`、`InRange` 下，`SDSpec.SmugglingFree` 与第 1 节的公式（`∃ i < |cs|, ms ce j = prev cs i ∧ me_j ≤ cs_i`）等价 |
| `SDSpec.smuggling_iff` | 同上 | 同样前提下，`MsgViolation cs ce me ↔ ¬ SDSpec.SmugglingFree cs ce me`。K3 违反就是本规范的否定，不依赖经典逻辑（`MClean` 可判定） |
| `SDSpec.exec_smuggling_free` | 同上 | 执行模型中，只要读方忠实（`faithful_tr`）、接受稳定（`accept_stable`）、报文忠实（`MsgFaithful`），且每次写都非空，整个执行的 `(ends(fwd), recf, recm)` 满足 `SDSpec.SmugglingFree` |
| `SDControls.msgb_spec`、`classify_sound` | `theories/SDControls.v` | 有限配置上的可执行判定，与 `MsgViolation` 一致 |

`exec_smuggling_free` 不需要头部契约（`HeadFaithful`、`gs`、`hs`）。这与 `SDCausal.k3_head_invariant` 一致：K3 只看边界，不看头部解释。

## 3. 适用范围

- **单跳**：一个写方、一个读方、一条字节流。多跳组合由主线 INT 工作（`docs/integration.md`）把每一跳分别归约到本规范。
- **HTTP/1.1 字节载体**：报文边界由字节偏移给出。H2/H3 的帧边界、降级到 H1 的过程不在定义里；降级后的那一跳 H1 适用本定义。
- **请求方向**：本文的 `R` 是请求写方。响应方向用同一形式（写方为后端、读方为前端），主线的 `rr_sd_k3_resp` 走的就是这条路。
- **不包括**：K4 的语法一致性（头部被重新解释但边界一致，`HeadOnly`）、K5 的请求完整性（`Swallowed`）。二者作为诊断量保留，不作为走私的定义。K4 违反包含 K3 违反（`SDCausal.refviolation_split`），所以 K4_safe ⇒ K3_safe。
- **不包括**：缓存投毒、响应队列错位造成的危害本身；那是走私的后果，不是定义的一部分。

## 4. 可信假设

定理本身不依赖公理（`scripts/check-sd.sh`）。下面这些是定理之外、靠人判断或建模的部分：

| 编号 | 假设 | 在哪里出现 | 为什么不能证明 |
| --- | --- | --- | --- |
| A1 | 写方意图可观察：`cs` 就是写方认为的报文边界 | 定义本身 | 意图不是字节流的函数。负对照的误报只可能来自 A1 不成立，这一点仍是研究假设（`smuggling-negative-review.md`，SD-R21） |
| A3 | 读方的消耗与报文可以写成 `ce`、`me` 两条单调序列 | `DWF` | 建模选择；中途拒绝、连接关闭由 `n_reject`、`n_abort_last`、`n_tailclose` 等对照检查 |
| A5 | 读方接受稳定：已接受的前缀不因后续字节改变 | `exec_smuggling_free` 的 `accept_stable` | 对具体实现是否成立，要靠主线的实现精化（L7）逐个给出 |
| C1 | 读方报文契约 `MsgFaithful` | `exec_smuggling_free` | 同上 |
| C2 | 写入非空 | `exec_smuggling_free` | 模型前提；空写不改变字节流 |
| E | 外部证据的编码（L1）与归约（L2）由人完成 | `docs/review/coding-v5.csv`、`smuggling-eval-method.md` | 独立复核（O22）仍未完成，需要未看过结果的人来做 |

证据等级 L3–L7 是互补的不同种类证据，不是一条线性的可信度排序（`smuggling-evidence-levels.md`）。

## 5. 关闭说明

SD 分支到 v7 分阶段关闭：定义固定为本文的 K3；`SDSpec` 加入冻结快照；`sd-review.py` 有单元测试并进入 `check-sd.sh`。仍然开放的只有 O22（真正独立的复核）。主线与 K3 的关系见 `smuggling-assurance.md`。
