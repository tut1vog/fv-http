# HF-X 补充：读取方承诺的两处对应（HF-F336、HF-F340）

G5 与 SD-TR 分别定义了“服务器已确定请求在哪里结束”；G4 又另立了一种执行。本文证明这些承诺之间的关系。证明在两个文件中，没有未完成的证明，不依赖公理；原有定义与定理没有改动。

| 文件 | 编号 | 内容 |
| --- | --- | --- |
| `theories/HXOrderPledge.v` | HFX130 | 回答次序可替换的执行（G4）中的读取方承诺 |
| `theories/HXPledgeTR.v` | HFX131 | 请求方向上与 SD-TR 的 `TRPledge.Held_here`、`TRPledge.Pledged` 的对应；写出方声明的差别 |

## 一、与 SD-TR 的承诺（HF-F336）

`HXPledge.Reader_pledge` 定义在五条规则都可替换的执行上，SD-TR 的承诺定义在只有服务器读取规则可替换的 `QARead.Run` 上。其余四条规则取标准值时（`HXPledgeTR.only`），两者讲的是相同的执行。SD-TR 有两种承诺：

| SD-TR 的定义 | 考虑哪些后续 | 用途 |
| --- | --- | --- |
| `TRPledge.Held_here` | 这一条执行的后续，客户端固定 | 说明与 `Pledged` 的差别 |
| `TRPledge.Pledged` | 对任何客户端、任何在服务器看来相同的历史，其后续都算 | 核心条件使用的承诺 |

`HXPledge.Reader_pledge` 对应前者。`HXPledgeTR.Firm_pledge` 在它之上加上与 `Pledged` 相同的量化，对应后者。

| 定理 | 结论 |
| --- | --- |
| `HXPledgeTR.pledge_tr` | `Reader_pledge` 从 `a` 到 `z`，推出长度为 `z - a` 的 `Held_here` |
| `HXPledgeTR.tr_pledge` | 服务器正在读请求正文时，反方向成立 |
| `HXPledgeTR.pledge_iff`、`pledge_hf` | 服务器正在读请求正文时，两者等价；后者是 HF 规则的情形 |
| `HXPledgeTR.firm_iff` | 服务器正在读请求正文时，`Firm_pledge` 与 `Pledged` 等价 |
| `HXPledgeTR.firm_tr` | 曾经成立的 `Firm_pledge` 推出 SD-TR 的 `Bound_in`，因此可以用于 `pledge_wrong` 等定理 |
| `HXPledgeTR.not_firm` | 有执行满足 `Reader_pledge`，但 `Firm_pledge` 与 `Pledged` 都不成立：服务器可以取任意长度，只是这个客户端不再发送，才只剩一个结束位置 |

所以把 HF 的承诺交给 SD 的核心条件时，应当使用 `Firm_pledge`，不能只证明 `Reader_pledge`。

**前提。** 以下都是请求方向，与 SD-TR 的定理相同。

- 服务器的规则满足 `QABound.Solid`。它有两部分：取走一个请求时至少取走一个八位组（`so_take`）；识别请求头部时，尚未取走的输入不为空（`so_head`）。HF 的规则满足它。
- 从 SD-TR 推回 HF 的方向，还要求服务器正在读请求正文（状态是 `Bodying`）。这是目前证明使用的前提，**它是否必要没有证明**。它的来由是：请求被拒绝或放弃、而没有取走任何八位组时，SD-TR 的账本仍记服务器停在该请求上，此时服务器已不在读正文；这些情形下 SD-TR 的承诺能否成立，没有结论。

**写出方。** SD-TR 在请求开始时就登记写出方的边界，`HXPledge.Sender_pledge` 要求至少写出一个八位组。

- `HXPledgeTR.sender_iff`：`Sender_pledge` 恰好是 SD-TR 登记的边界，加上“该位置已写出至少一个八位组”。两者的差别只有这一点。
- `HXPledgeTR.reader_sent`：服务器已形成承诺时，该位置必然已写出内容。所以比较双方的承诺时，这个差别不起作用。

## 二、回答次序可替换时的承诺（HF-F340）

`HXOrder.plain_run` 把 G4 的执行对应到放宽了响应规则的 `HRun`。放宽后可能的后续更多，而承诺要求对一切后续成立，所以不能直接搬用。`HXOrderPledge.OReader_pledge` 直接以 G4 执行的后续定义承诺，形成后保留且唯一（`opledged_kept`、`opledged_one`）。

| 定理 | 结论 |
| --- | --- |
| `HXOrderPledge.order_agrees` | 两种承诺都成立时，结束位置相同 |
| `HXOrderPledge.order_from_plain` | 放宽规则下的承诺，在 G4 的执行仍能取走该消息时，也是 G4 执行中的承诺 |
| `HXOrderPledge.order_pledge_std` | 取标准次序时，与规则相同的 `HRun` 中的承诺等价 |

两个方向的读取都适用（请求与响应）。

## 三、边界

- 没有证明 G4 执行中的承诺必定是放宽规则下的承诺。放宽后服务器可以给出原来不允许的响应，新增的后续可能在另一处结束。
- **G4 与 G9 的承诺没有跨客户端的保证（登记为后续接入事项）。** `HXOrderPledge.OReader_pledge` 与 `HXGrowFact.IReader_pledge` 只考虑当前执行的后续，与 `Reader_pledge` 同属较弱的一层，不能直接用作 SD 核心条件中的 `TRPledge.Pledged`。等 SD 或 IV 实际需要时，再按 `Firm_pledge` 的方式补上。
- 与 SD-TR 的对应只有请求方向；SD-TR 没有定义响应方向的承诺。
- 五条规则中另外四条也被替换时，没有与 SD-TR 的对应，因为 `QARead.Run` 不表达这些执行。
- 不判断执行是否失步。
