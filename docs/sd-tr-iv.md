# SD-TR-IV：请求边界的充分性，与候选在具体执行上的成立

**状态：已验收，SD-TR-IV 闭合。** `TRBound.BoundaryOK` 是 SD-TR 的正式请求边界参考规约；`TRGround.Judge` 维持以写出为准。

本轮不扩大研究范围，只做四件事：独立定义请求结尾的正确性（TR31），检验 `BoundaryOK` 是否充分（TR32），在具体的 HTTP 执行上证明候选及登记的真实性（TR33），用 `Judge` 重跑回归执行（TR34）。

**结论：**

- `BoundaryOK` 与独立定义的“请求被解释错”等价，对任意执行成立，不要求网关正确。
- `RTSys` 的每个执行都对应一次如实登记的执行。登记的真实性在这里是定理，不再是前提。
- 在 `RTSys` 上，`Judge` 接受一次执行，当且仅当没有响应被交给错误的交换；`BoundaryOK` 总成立。
- `Judge` 与 `TREarly.v` 都没有改动。

| 编号 | 状态 | 结果 |
| --- | --- | --- |
| TR31 | 完成 | `TRBound.EndCorrect` |
| TR32 | 完成，得到等价 | `TRBound.bound_exactly` |
| TR33 | 完成：`RTSys` 与 REF（HTTP/1.1 封闭系统） | `TRReal.real_run`、`TRReal.real_judge`、`TRReal.real_bound`；`RSGround.ground_run`、`RSJudge.ground_all`；答复的三个时刻见 `theories/TRPlace.v` |
| TR34 | 完成：`RTSys` 上的中止与 502，REF 上的提前响应、合法中止与 502 | `TRReal.real_examples`、`TRBound.bound_runs`；`RSJudge.judge_again`、`RSJudge.unread_again` |

## 一、请求边界

`BoundaryOK := Starts ∧ Within ∧ EndCorrect`，三项各自独立，任何一项都不能由另外两项推出（`TRBound.three_apart`）。

| 分量 | 要求 | 违反时发生了什么 |
| --- | --- | --- |
| `Starts` | 每个请求都从某个已写出请求的起点开始 | 剩余内容被重新解释为另一条请求 |
| `Within` | 计入的内容不越过该请求的结尾 | 后一个请求的内容被并入前一个 |
| `EndCorrect` | 一旦宣告请求完整结束，宣告的位置就是它的真实结尾 | 读了一半就认定请求结束，或丢弃过多 |

**少读本身可以合法。** 源站没有读完请求就作答、停下，或把剩余部分丢弃到真实结尾，都不违反任何一项。违反 `Starts` 的是把剩余内容重新解释为另一条请求。`EndCorrect` 只约束作出了宣告的源站；没有宣告就没有要求。

### 独立定义的解释错误

`TRBound.Misread` 不使用起止区间，也不使用事实记录。写出者给每个八位组标明它是所在请求的第几个、请求共多长。读取者每计入一个八位组，就声称它是当前请求的第几个；宣告结束时，声称请求到此为止。只要有一项声称与写出者的标记不符，就是解释错误。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TRBound.bound_exactly` | `BoundaryOK` 当且仅当没有 `Misread` | `TRGround` 系统的任意执行，不要求登记属实 |
| `TRBound.misread_for_good` | 已发生的解释错误不会被后续动作修复 | 同上 |
| `TRBound.eok_bound` | `EOK` 成立时，`BoundaryOK` 与 `Within` 等价 | 同上 |
| `TRBound.bound_right` | `EOK` 与 `BoundaryOK` 蕴含响应归属正确 | 登记属实 |

### 与响应归属相互独立

| 执行 | `EOK` | `Judge` | `Right` | `BoundaryOK` |
| --- | --- | --- | --- | --- |
| 提前作答，读完剩余，再处理下一个请求 | 是 | 是 | 是 | 是 |
| 提前作答，把剩余丢弃到真实结尾，再处理下一个 | 是 | 是 | 是 | 是 |
| 提前作答，剩余未读 | 是 | 是 | 是 | 是 |
| 剩余被当作新请求 | 否 | 否 | 是 | **否** |
| 读过结尾后作答 | 是 | 否 | 否 | **否** |
| 作答之后才读过结尾 | 是 | 是 | 是 | **否** |
| 读了一半就宣告结束 | 否 | 否 | 是 | **否** |
| 丢弃越过结尾后宣告结束 | 否 | 否 | 是 | **否** |
| 边界全部正确，响应交给另一个交换 | 否 | 否 | **否** | 是 |

以上均由 `TRBound.bound_runs` 计算。两个方向的分离见 `TRBound.later_misread`（归属正确，边界错误）与 `TRBound.bound_alone`（边界正确，归属错误）。所以两者必须分开判定，不能以一方代替另一方。第 4、7、8 行还说明 `Judge` 不成立时响应归属可以是正确的。

## 二、`Judge` 的使用范围

`Judge` 作为响应归属的参考规约采用，但只在有限执行域内。使用时须保留三项限制：

1. **登记属实（`Run true`）要由具体执行证明。** 本轮在 `RTSys` 上证明了它（第四节）。其他系统须各自证明。
2. **等价依赖条件。** `TRGround.right_exactly` 要求 `Once`、`Shown`，以及除交付外的事实自洽。缺少条件时只有 `Judge` 蕴含 `Right`。不能把任意 `¬Judge` 都解释为响应归属错误。
3. **`Right` 是保守的八位组来源语义。** 它表示响应由哪些输入产生，没有证明与应用层的数据依赖等价。

## 三、选定、写出、收到

`Place` 可能指三个不同的时刻，`theories/TRPlace.v` 把它们分开：

| 时刻 | 含义 | 记录中的事实 |
| --- | --- | --- |
| 选定 | 网关已决定用什么回答交换 i | `Use`、`Swap`、`Own` |
| 写出 | 网关已在流上写出回答的一部分或全部 | `Place`（`TRPlace.place_emitted`） |
| 收到 | 客户端已取得写出内容的一段前缀，可以为空，也可以不完整 | 无，由 `TRPlace.Reaches` 表述 |

- 写出蕴含选定，收到蕴含写出（`TRPlace.emitted_selected`、`TRPlace.received_emitted`），反向都不成立（`TRPlace.chosen_unsent`、`TRPlace.sent_unread`）。
- **对 `Judge` 的影响：** REF 在选定时就登记 `Place`。`TRPlace.JudgeChoice` 是把 `Place` 移到选定时刻的判定。它蕴含 `Judge`（`TRPlace.choice_sound`），所以按提前登记通过的执行，按写出时登记也通过，已有结论不需要重做，`Judge` 不需要修改。
- 反向不成立（`TRPlace.choice_strict`）：选错了响应但什么都没有写出时，提前登记的判定会拒绝，而这不是错误。因此提前登记只能用来证明正确，不能单独用来证明错误。
- 收到的内容可能处处正确，已写出的内容却是错的（`TRPlace.unread_wrong`）。写出正确，当且仅当任何可能收到的前缀都正确（`TRPlace.right_got`）。判定以写出为准；选定不能表述为用户收到。

## 四、接入 `RTSys`

`RTSys` 与 `RTAbort` 是完整的 HTTP 执行：HTTP/2 客户端、可以任意选择回答的网关、HTTP/1.1 源站，按八位组任意切分，允许重置、关闭连接和网关自产的回答。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `TRReal.real_run` | 每个执行都对应 `TRGround` 的一次执行，登记属实，且记录就是该执行的事实序列 | 任意可达执行的任意时刻，不要求网关正确 |
| `TRReal.real_bound` | `BoundaryOK` 成立 | 同上 |
| `TRReal.real_judge` | `Judge` 成立，当且仅当没有响应错误归属（`TRRun.Misdelivered`） | 同上 |
| `TRReal.real_right` | `Right` 成立，当且仅当没有响应错误归属 | 另要求每个交换至多转发一次 |

`TRRun.Misdelivered` 在 SD-TR-I 中只用执行本身陈述，不涉及任何判定器，所以这是对 `Judge` 的独立对照。

用 `Judge` 重跑的执行（`TRReal.real_examples`）：

| 执行 | `Judge` | `BoundaryOK` |
| --- | --- | --- |
| 两个交换都正确完成 | 是 | 是 |
| 两个回答交叉并完成 | 否 | 是 |
| 正确开始后两条流都重置 | 是 | 是 |
| 交叉开始后两条流都重置 | 否 | 是 |
| 客户端中途放弃请求 | 是 | 是 |
| 源站未取走请求就关闭，网关自产 502 | 是 | 是 |

这个源站总是读完整个请求才作答，也不会读错边界。所以上表不涉及提前响应，`real_bound` 只说明 `BoundaryOK` 在正确的源站上不过严。它的区分能力来自第一节的等价。

提前响应的具体执行在 REF 上，已用 `Judge` 重新证明，没有沿用 RS-V 对 `EOK` 的结果。REF 的每条 HTTP/1.1 可达执行都有登记属实的对应状态，并满足 `Judge`、`Right` 与 `BoundaryOK`（`RSGround.ground_run`、`RSJudge.ground_all`）。源站没读完请求就作答而响应仍被转发的两条执行、残缺请求与三条 502 都在其中（`RSJudge.unread_again`、`RSJudge.judge_again`）。REF 的执行全部正确，所以这同样只说明规约不过严。见 [`rs-judge.md`](rs-judge.md)。

## 五、停止、关闭与剩余内容

以下动作含义不同，不能互相代替：

| 动作 | 能否排除剩余内容被重新解释 |
| --- | --- |
| 事务停止（`Halt`） | 不能。它不影响任何裁决（`TRConsume.rest_undecided`） |
| 网关停止写入 | 不能。已写出的剩余内容足以被重新解释（`TRConsume.rest_open`） |
| 关闭连接 | 仅知道连接已关闭时不能。已收到的内容可能还在处理 |
| 源站停止消费 | 能（`TRConsume.rest_sealed`） |
| 解除通信义务 | 是了结问题，与边界无关 |

`TRConsume.rest_sealed` 只是充分条件。继续消费到真实结尾，或有依据地丢弃到真实结尾，同样是合法处置（第一节表中第 1、2 行）。

| 已知情况 | 裁决 |
| --- | --- |
| 边界错误已经发生 | Viol |
| 已证明剩余内容得到合法处置，且其他义务已了结 | Safe |
| 仅知道连接已关闭 | Gap |
| 数学证明尚未完成 | OPEN，不属于执行裁决 |

## 六、限制

- `BoundaryOK` 的等价在 `TRGround` 中证明。那里一个请求一次写完，边界由写出者给定；它不判断写出者自己的报文是否合规。
- 仅从观察判断 `EndCorrect` 需要源站的宣告，近端不一定能看到。
- 边读边转发、上游多条连接和多源站不在 `RTSys` 的域内。
- `BoundaryOK` 的充要性在 `TRGround` 中证明。`RTSys` 上的结论只说明它不误拒正确行为。

## 七、验证

`theories/TRBound.v`、`theories/TRPlace.v`、`theories/TRReal.v` 构建通过，全部定理不依赖公理。
