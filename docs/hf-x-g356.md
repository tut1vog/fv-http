# HF-X 补充：响应写出、边界承诺与最终性（G3、G5、G6）

用户批准了 [`hf-x-g1.md`](hf-x-g1.md) 第八节评估的三项。证明在 `theories/HXReply.v`（HFX99–HFX103）、`theories/HXPledge.v`（HFX104–HFX107）与 `theories/HXPledgeEx.v`（HFX108），没有未完成的证明，不依赖公理。

全部属于差分执行语义：HF、HF-X、QA、IV、SD 的定义与定理都没有改动，这里的执行不表示 RFC 允许。规则与事实都只描述执行，没有写入 SD 的安全要求，三个文件也不引用 SD 的核心条件。

## 一、五条可替换的规则

| 规则 | 决定什么 | 标准值 | 来源 |
| --- | --- | --- | --- |
| `wrule` | 客户端为一个请求写出哪些八位组 | `strictly` | G1 |
| `QARead.rule` | 服务器怎样读请求 | `std d` | QA |
| `QARecv.krule` | 客户端怎样读响应 | `kstd c` | QA |
| `HXReply.srule` | 服务器给出哪些响应、写成哪些八位组、是否随后结束连接 | `sstd d` | G3 |
| `HXReply.lrule` | 客户端把读到的响应是否当作最终响应 | `lstd` | G6 |

执行是 `HXReply.GRun`。五个响应相关的事件由新规则决定，其余事件直接就是 `HXWrite.WStep`。

| 定理 | 结论 |
| --- | --- |
| `HXReply.gstep_std`、`reply_std` | 后两条规则取标准值时，执行与 `HXWrite.WRun` 相同 |
| `HXReply.reply_hf` | 五条都取标准值时，执行与 `HFXRun.XRun` 相同 |
| `HXReply.reply_more`、`reply_gany` | 规则放宽，执行只增不减 |

## 二、G3：响应写出任意八位组

- `HXReply.reply_any`：轮到服务器回答时，规则允许的任何一组响应、任何八位组都可以给出，并且可以只写出其中任意一段前缀。
- 仍然固定的：按请求次序回答（G4 没有做）、上一组写完才开始下一组、响应的编号与位置。
- 任意规则下仍成立：写出与到达的八位组（`reply_octets`）、各消息首尾相接（`reply_lies`、`reply_one`）、每一端依次处理输入（`reply_before`、`reply_overs`）、请求与日志编号（`reply_nums`）、响应编号不重复（`reply_keys`）。
- 不再自动成立：响应文本非空，以及一切依赖响应合规的结论。

## 三、G6：最终性是执行中的事实

`HXReply.Client_final t i` 表示客户端已把某个响应当作请求 `i` 的最终响应；`HXReply.Server_done t i` 表示服务器已对请求 `i` 给出最终答复。两者各自从本方的事件读出，不看状态码，也不看对方怎样认为。

| 定理 | 结论 |
| --- | --- |
| `HXReply.finals_in_turn`、`dones_in_turn` | 任意规则下，每个请求在每一方至多结束一次，并按请求次序 |
| `HXReply.final_by_status` | 用标准规则时，客户端的判断恰好由状态码与升级请求决定 |
| `HXPledgeEx.final_early` | 有执行：客户端已把一个响应当作最终响应，而服务器还没有给出最终答复 |

## 四、G5：两种边界承诺

两种承诺分开命名，各自只说一方，不比较两者是否相同。

**发送方** `HXPledge.Sender_pledge v t a z`：一条从 `a` 开始的消息至少已写出一个八位组，写出方认定它在 `z` 结束。请求和响应两个方向都有。承诺在执行继续时保留（`sender_kept`），一条消息只有一个边界（`sender_one`），其他消息不占用这段位置（`sender_alone`）。

SD 的登记（`TRHop.Wire`）在 `XcStart` 时就记下写出方的边界，不要求已写出一个八位组；这里要求至少写出一个，更严格。读取方已读到头部时，写出方必然已写出内容，两者应当相同，这一点没有单独证明。

**读取方** `HXPledge.Reader_pledge v t a z`，口径与 SD-TR 对齐，三点同时成立：

1. 已读到从 `a` 开始的消息的头部，并停在其中；
2. 无论此后发生什么，只要取走这条消息，就在 `z` 结束；
3. 确有后续执行在 `z` 取走它。

单纯等待不满足第 2、3 点。承诺不表示一定会取走，读取方可以放弃。`HXPledge.Pledged` 表示承诺在某一时刻成立过：之后放弃也保留（`pledged_kept`），同一条消息不会有两个不同的承诺（`pledged_one`），以后取走时受它约束（`pledged_binds`）。

**充分条件。** `server_settled`、`client_settled`：读取规则在当前状态已确定消息长度时，第 2 点成立。用具体规则验证承诺时不必逐个检查后续执行。

**新事件。** 客户端原来没有“已读到响应头部”的事件，`HXPledge.HRun` 增加了 `HHead`。它不改变状态，可以在条件成立的任何时刻加入（`head_any`）；去掉它就是 `GRun` 的执行，反过来 `GRun` 的执行都在 `HRun` 中（`hrun_strip`、`strip_lift`）。规则都取标准值时，得到的正是 `XRun`（`hrun_hf`、`hf_hrun`）。

## 五、最小见证

见证中的请求、响应、八位组和长度都是变量，读取规则是“每条消息恰好 `n` 个八位组”。

| 定理 | 内容 |
| --- | --- |
| `HXPledgeEx.two_pledges` | 请求方向：写出方承诺在 `len u` 结束，服务器承诺在任意的 `n` 结束；此时服务器还没有取走任何请求，也没有响应 |
| `HXPledgeEx.two_pledges_back` | 响应方向的同样情形 |

`n` 可以等于写出方的边界，也可以不等。不等时，对应 PH-06 中“已实际形成互不相容的边界承诺”的阶段。是否构成失步由 SD 的定义判断，本文不作判断。

## 六、边界

- 只涉及 HTTP/1.1 的一条连接。代理的联合执行可以用 `QAPair.Joint` 组成，本文没有写出。
- 读取方承诺依赖读取规则，只看事件列表得不到。
- 读取方承诺以“后续所有可能的执行”定义，依赖模型允许哪些后续行为；第 2 点对放宽的规则更难成立。
- 请求方向与 SD-TR 的 `TRPledge.Pledged` 口径相同，一致性证明等双方合入后再做。
- 历史机制用哪条规则描述，由 X-A 与 SD-TR 选择。
- 模型中有执行，不说明任何真实软件会这样做。
