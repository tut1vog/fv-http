# HF-X 补充：响应写出、边界承诺与最终性（G3、G5、G6）

用户批准了 [`hf-x-g1.md`](hf-x-g1.md) 第八节评估的三项。证明在 `theories/HXReply.v`（HFX99–HFX103）、`theories/HXPledge.v`（HFX104–HFX107）、`theories/HXPledgeEx.v`（HFX108）、`theories/HXFinal.v`（HFX118）与 `theories/HXFinalEx.v`（HFX119），没有未完成的证明，不依赖公理。

全部属于差分执行语义：HF、HF-X、QA、IV、SD 的定义与定理都没有改动，这里的执行不表示 RFC 允许。规则与事实都只描述执行，没有写入 SD 的安全要求，各文件也不引用 SD 的核心条件。

## 一、五条可替换的规则

| 规则 | 决定什么 | 标准值 | 来源 |
| --- | --- | --- | --- |
| `wrule` | 客户端为一个请求写出哪些八位组 | `strictly` | G1 |
| `QARead.rule` | 服务器怎样读请求 | `std d` | QA |
| `QARecv.krule` | 客户端怎样读响应 | `kstd c` | QA |
| `HXReply.srule` | 服务器给出哪些响应、写成哪些八位组、是否随后结束连接 | `sstd d` | G3 |
| `HXReply.lrule` | 客户端把读到的响应是否当作最终响应；服务器把正文读完之前给出的响应是否当作最终响应 | `lstd` | G6 |

带头部事件的执行 `HXPledge.HRun` 另有第六条规则 `hrule`，决定客户端何时算读到一个响应头部，标准值是 `hstd`。

执行是 `HXReply.GRun`。五个响应相关的事件由新规则决定，其余事件直接就是 `HXWrite.WStep`。

| 定理 | 结论 |
| --- | --- |
| `HXReply.gstep_std`、`reply_std` | 后两条规则取标准值时，执行与 `HXWrite.WRun` 相同 |
| `HXReply.reply_hf` | 五条都取标准值时，执行与 `HFXRun.XRun` 相同 |
| `HXReply.reply_more`、`reply_gany` | 规则放宽，执行只增不减 |

## 二、G3：响应写出任意八位组

- `HXReply.reply_any`：轮到服务器回答时，规则允许的任何一组响应、任何八位组都可以给出，并且可以只写出其中任意一段前缀。
- 仍然固定的：按请求次序回答（放开次序的执行见 [`hf-x-g4.md`](hf-x-g4.md)）、上一组写完才开始下一组、响应的编号与位置。
- 任意规则下仍成立：写出与到达的八位组（`reply_octets`）、各消息首尾相接（`reply_lies`、`reply_one`）、每一端依次处理输入（`reply_before`、`reply_overs`）、请求与日志编号（`reply_nums`）、响应编号不重复（`reply_keys`）。
- 不再自动成立：响应文本非空，以及一切依赖响应合规的结论。

## 三、G6：最终性是执行中的事实

三个事实分开定义，都从本方的事件读出，不看对方怎样认为：

| 事实 | 含义 |
| --- | --- |
| `HXReply.Client_final t i` | 客户端已把某个响应当作请求 `i` 的最终响应 |
| `HXFinal.Server_final t i` | 服务器已给出它认定为最终的响应，包括在读完正文之前就给出的 |
| `HXReply.Server_done t i` | 服务器已**结算**第 `i` 条：不再为它给出任何内容，转到下一条 |

`Server_done` 不是最终性。服务器可以提前给出最终响应，等正文结束后才结算，两者之间 `Server_final` 成立而 `Server_done` 不成立（评审 HF-F334）。判断双方对最终性是否有分歧，要比较 `Client_final` 与 `Server_final`，不能用 `Server_done`。

**服务器自己的认定。** 提前给出的响应由事件 `HXPledge.HEarly x cl f` 给出，`f` 是服务器是否把它当作最终响应。允许哪些 `f` 由 `lrule` 的 `lr_early` 决定：标准值由状态码决定，放宽后服务器可以任意认定。`Server_last t i o` 进一步指出是哪一个响应。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HXReply.finals_in_turn`、`dones_in_turn` | 每个请求在客户端至多结束一次，在服务器至多结算一次，并按请求次序 | 任意规则 |
| `HXFinal.final_given`、`final_kept`、`final_or_done` | 认定为最终的响应确已给出；认定保留；它属于已结算的请求，或当前正在回答的请求 | 任意规则 |
| `HXFinal.final_pre` | 对当前请求，`Server_final` 恰好是原有的 `HFServerConn.pre_final` | `lr_early` 取标准值 |
| `HXFinal.final_vdone`、`settled_final` | `Server_final t i` 当且仅当 `i < HFServerConn.vdone`；已结算的必有最终响应 | 服务器的响应规则与 `lr_early` 取标准值 |
| `HXReply.final_by_status` | 客户端的判断恰好由状态码与升级请求决定 | 客户端的规则取标准值 |

**对照见证**（`HXFinalEx`）：

| 定理 | 内容 |
| --- | --- |
| `early_agreed` | 负例，全部规则取标准值：服务器在读完正文之前给出最终响应，客户端把它当作最终响应。`Client_final` 与 `Server_final` 都成立，没有分歧；`Server_done` 尚不成立 |
| `client_alone` | 正例：同一个响应，客户端当作最终响应，服务器认为最终响应还没有给出 |
| `server_alone` | 正例：服务器当作最终响应，客户端已完整读过它，仍等待下一个 |
| `each_says` | 两方的认定可以是四种组合中的任意一种；八位组与消息边界在两端始终相同，所以差别只在最终性 |

没有证明的：所有规则都取标准值时，两端对最终性的认定对每一条执行都相容。

## 四、G5：两种边界承诺

两种承诺分开命名，各自只说一方，不比较两者是否相同。

**发送方** `HXPledge.Sender_pledge v t a z`：一条从 `a` 开始的消息至少已写出一个八位组，写出方认定它在 `z` 结束。请求和响应两个方向都有。承诺在执行继续时保留（`sender_kept`），一条消息只有一个边界（`sender_one`），其他消息不占用这段位置（`sender_alone`）。

SD 的登记（`TRHop.Wire`）在 `XcStart` 时就记下写出方的边界，不要求已写出一个八位组；这里要求至少写出一个，更严格。读取方已读到头部时，写出方必然已写出内容，两者相同（`HXPledgeTR.sender_iff`、`HXPledgeTR.reader_sent`，见 [`hf-x-f336.md`](hf-x-f336.md)）。

**读取方** `HXPledge.Reader_pledge v t a z`，口径与 SD-TR 对齐，三点同时成立：

1. 已读到从 `a` 开始的消息的头部，并停在其中；
2. 无论此后发生什么，只要取走这条消息，就在 `z` 结束；
3. 确有后续执行在 `z` 取走它。

单纯等待不满足第 2、3 点。承诺不表示一定会取走，读取方可以放弃。`HXPledge.Pledged` 表示承诺在某一时刻成立过：之后放弃也保留（`pledged_kept`），同一条消息不会有两个不同的承诺（`pledged_one`），以后取走时受它约束（`pledged_binds`）。

**充分条件。** `server_settled`、`client_settled`：读取规则在当前状态已确定消息长度时，第 2 点成立。用具体规则验证承诺时不必逐个检查后续执行。

**新事件。** 客户端原来没有“已读到响应头部”的事件，`HXPledge.HRun` 增加了 `HHead`，是否允许由 `hrule` 决定。它不改变状态，可以在条件成立的任何时刻加入（`head_any`）。提前给出的响应改用 `HEarly`，多记一项服务器的认定（第三节）。去掉这两项记录就是 `GRun` 的执行；反过来，只要 `lr_early` 对每个响应至少允许一种认定，`GRun` 的执行都来自某个 `HRun` 的执行（`hrun_strip`、`strip_lift`）。五条规则都取标准值时，对应的正是 `XRun`（`hrun_hf`、`hf_hrun`）。

## 五、最小见证

见证中的请求、响应、八位组和长度都是变量，读取规则是“每条消息恰好 `n` 个八位组”。

| 定理 | 内容 |
| --- | --- |
| `HXPledgeEx.two_pledges` | 请求方向：写出方承诺在 `len u` 结束，服务器承诺在任意的 `n` 结束；此时服务器还没有取走任何请求，也没有响应 |
| `HXPledgeEx.two_pledges_back` | 响应方向的同样情形 |

`n` 可以等于写出方的边界，也可以不等。不等时，对应 PH-06 中“已实际形成互不相容的边界承诺”的阶段。是否构成失步由 SD 的定义判断，本文不作判断。

## 六、边界

- 只涉及 HTTP/1.1 的一条连接。代理的联合执行可以用 `QAPair.Joint` 组成，本文没有写出。
- **差分执行须完整保存。** 执行是 `HXPledge.exec`，包括五条基础规则、头部规则、双方配置与事件历史，即 `E = (g, hd, c, d, t)`；`Runs E b` 表示它可达。引用、导出或判断一条差分执行时，五条规则、头部规则、双方配置与事件都要给出，不能只给其中几条（评审 HF-F335）。同一串事件在不同规则下，读取方的承诺可以不同，因为承诺取决于以后还能发生什么；头部规则同样有影响：不允许任何头部事件时，响应方向不存在承诺（`head_matters`），而 `two_pledges_back` 中存在。没有证明哪一项可以省略。SD 的判断对象相应地是 `E`，不是事件列表。
- 读取方承诺以“后续所有可能的执行”定义，依赖模型允许哪些后续行为；第 2 点对放宽的规则更难成立。
- 请求方向与 SD-TR 的 `TRPledge.Held_here` 口径相同，其余规则取标准值、服务器正在读正文时两者等价；核心条件使用的 `TRPledge.Pledged` 更强，对应 `HXPledgeTR.Firm_pledge`（评审 HF-F336，见 [`hf-x-f336.md`](hf-x-f336.md)）。
- 历史机制用哪条规则描述，由 X-A 与 SD-TR 选择。
- 模型中有执行，不说明任何真实软件会这样做。
