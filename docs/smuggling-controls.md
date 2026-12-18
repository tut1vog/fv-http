# SD41：负对照与正对照

对照是一组固定的配置，每个配置的类型（正常行为、非走私错误、待定、文献中的走私形状）在应用候选定义之前就定下来。候选定义在对照上的判定由 Rocq 计算并证明（`theories/SDControls.v`），不依赖人工判断。

## 1. 判定函数

`SDControls.classify` 对一个配置 `(cs, hs, ce, me, gs)` 给出五个候选（K1–K5，见 [SD38](smuggling-freeze-v4.md)）与两个诊断的布尔值。`classify_sound` 证明：在 `wfb`（`CWF` 加上 `Within`）成立时，每个布尔值为真当且仅当对应的 Rocq 命题成立。

| 判定 | 命题 |
| --- | --- |
| K1 | `Desync cs ce` |
| K2 | `StructViolation (ctrace cs ce)` |
| K3 | `MsgViolation cs ce me` |
| K4 | `RefViolation cs hs ce me gs` |
| K5 | `Swallowed cs ce me` |
| 截短 | `∃ j, RefTrunc … j` |
| `HeadAgree` | `HeadAgree cs hs ce me gs` |

## 2. 对照与判定

上游默认是两条 10 字节、头部 4 字节的请求（`cs = [10; 20]`，`hs = [4; 14]`）。每一行由定理 `ctl_*` 用 `vm_compute` 算出。

| 对照 | 类型 | 配置要点 | K1 | K2 | K3 | K4 | K5 | 截短 | HeadAgree |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `n_pipe` | 负：正常流水线 | 两条消息与两条请求对齐 | · | · | · | · | · | · | ✓ |
| `n_close` | 负：读完头部就回答并关闭（早响应、读到一半拒绝） | `ce = me = [4]` | ✓ | · | · | · | · | ✓ | ✓ |
| `n_trunc` | 负：正文少两个字节（内容问题，SD33） | `me = [8; 20]` | · | · | · | · | · | ✓ | ✓ |
| `n_tailclose` | 负：关闭读取丢弃流水线中的第二条请求（`Connection: close`） | `ce = [20]`，`me = [10]` | ✓ | ✓ | · | · | · | · | ✓ |
| `n_swallow` | 待定（O18）：R85 的配置，中间一条请求落在丢弃区间 | 三条 3 字节请求 | ✓ | ✓ | · | · | ✓ | · | ✓ |
| `p_clte` | 正：下游提前结束，正文剩余部分开启下一条消息（CL.TE、TE.CL、H2.CL） | `me = [7; 20]` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| `p_cl0` | 正：下游不读正文，正文被读成请求（CL.0、client-side、pause-based） | `me = [4; 10; 20]` | ✓ | ✓ | ✓ | ✓ | · | ✓ | ✓ |
| `p_0cl` | 正：下游把下一条请求的头部读成正文（0.CL、Expect） | `me = [14; 20]` | ✓ | ✓ | ✓ | ✓ | ✓ | · | ✓ |
| `p_split` | 正：注入的头部结束位于第一条请求的头部内（H2.X 请求拆分） | `me = [2; 10; 20]` | ✓ | ✓ | ✓ | ✓ | · | · | · |
| `p_head` | 正（仅参照）：消息结束一致、头部结束不一致（头部终止符分歧） | 一条请求，`gs = [7]`，`hs = [4]` | · | · | · | ✓ | · | · | · |

（✓ 为真，· 为假。）

## 3. 读法

**负对照上的误报。** K1 在 `n_close`、`n_tailclose` 上为真，K2 在 `n_tailclose` 上为真。四个负对照上 K3、K4、K5 都为假。K1、K2 的误报来自同一原因：它们比较消耗边界，而提前关闭与关闭读取都会改变消耗边界，却不改变消息来源。这正是 v3 引入消息轨迹的理由（`closing_read_inadequate`），对照把它变成了可计算的事实。

**正对照上的检出。** K3 与 K4 在 `p_clte`、`p_cl0`、`p_0cl`、`p_split` 上都为真。`p_head` 只有 K4 检出：二元语法参照比消息来源多看到头部结束。正对照中 K5 只在 `p_clte`、`p_0cl` 上为真，因为这两种形状把下一条请求的开头并进了别的消息；`p_cl0`、`p_split` 不吞请求。所以 K5 不是走私判据，它描述的是另一种完整性。

**两两可分。** `SDControls.separated`：五个候选中任取两个，都至少有一个对照让它们判定不同。证明只需要 `n_close`、`n_tailclose`、`n_swallow`、`p_head` 四个对照。所以这五个候选是五个不同的定义，不是同一定义的不同写法。

**截短与 `HeadAgree` 是诊断，不是候选。** `p_clte`、`p_cl0` 的第 0 条消息本身是「截短」：它从第 0 条请求的开头开始、提前结束。所以截短在单条消息上与 `n_trunc` 无法区分，区分它们的是下一条消息从哪里开始。`p_split` 的 `HeadAgree` 为假：注入的头部结束让第 0 条消息的头部比上游短。

## 4. 契约执行上的对照（SD-R15）

`SDControls.exec_no_swallow`：读取器忠实、满足 `accept_stable` 与 `MsgFaithful` 时，每个执行导出的配置都不 `Swallowed`。所以 `n_swallow` 不能由满足契约的单跳执行产生，`n_tailclose` 可以。由此，O18 在契约执行上的答案是：只有最后一条消息之后的请求会被丢弃，而这是关闭读取的正常行为。中间的吞请求只能来自违反契约的读取器，例如未如实报告消息结束的读取器。

## 5. 限制

- 对照只有十个，由定义作者构造（见 [SD39](smuggling-eval-protocol.md) §6）。
- 字段层的分歧（V-H、H-V 中不改变分帧的情形）在配置里没有位置。二元语法判它与 `n_pipe` 相同，`no_syn_definition_fine` 说明这是观察精度的限制，不是遗漏。
- 内容改写（`SDSanity.rewrite_needs_policy`）不改变配置，所以也不在本表中，属于 `Integrity`。
