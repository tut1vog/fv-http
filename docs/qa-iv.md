# QA-IV：一个实现实例的非静止状态（QA41–QA50）

**状态：完成，待用户评审。QA50 建议按结果 B 冻结：非静止覆盖、进度忠实、事实保持与一次安全证明复用都已完成，但范围是客户端到 HAProxy 的请求方向。响应、上行连接与两跳联合的执行仍有障碍，已逐项定位并登记承接方。**

只用 IV-XI 的一个实例，没有启动第二个，没有扩展 QA 的执行语义。范围是 HTTP/1.1 实例。HF、HF-X、IV、SD 的定义都没有修改。证明在 `implementations/delta/` 的六个文件里，不含公理和未完成的证明：

| 文件 | 内容 | 提到实现 |
| --- | --- | --- |
| `DeltaLead.v` | 一条带进度的执行随递增的计数延伸；SD-2.0 的单连接事实 | 否 |
| `DeltaBack.v` | 代理执行的归还条件 | 否 |
| `DeltaPart.v` | 已完成的往返之后接上下一个请求的一部分 | 否 |
| `DeltaOnward.v` | HAProxy 的读取计数只进不退 | 是 |
| `DeltaFollow.v` | 任意可达状态的对应，沿实现的执行延伸 | 是 |
| `DeltaAwait.v` | 下一个请求只到了一部分时，整个两跳观察的对应 | 是 |

## 三个问题

| 问题 | 本批的回答 |
| --- | --- |
| **Delta**：哪些此前无法表达的实现行为现在可以表达？ | HAProxy 停在一个请求的任何位置，包括正文中间；并且从一个状态继续运行到另一个状态时，用的是同一条执行。前面的往返都已完成时，整个两跳观察也有对应 |
| **SD**：哪些此前受阻的证明现在可以完成？ | SD-2.0 的单连接三项条件（`BoundaryB`、`HopB`、`Level`）第一次用在实现模型的任意可达状态上，并推出只用函数模型陈述的边界结论（`DeltaFollow.hap_cuts`） |
| **阻碍**：哪些下游证明仍受语义限制？ | 从实现推出 SD-2.0 的整体安全 `TRPairs.SafeW`，断点见[第五节](#gaps) |

## 一、四层命题

| 层次 | 结果 | 依据 |
| --- | --- | --- |
| 1. 执行覆盖 | **请求方向成立**：任意可达状态，不加 `Settled` | `DeltaFollow.follow_start` |
| 2. 进度忠实性 | **请求方向成立**，包括连续执行 | `DeltaFollow.follow_shows`、`DeltaFollow.follow_on` |
| 3. 安全事实保持 | **单连接三项成立**；归还条件在代理执行上成立 | `DeltaFollow.follow_facts`、`DeltaBack.straight_back` |
| 4. 证明复用 | **请求边界完成**；静止状态的两跳安全由 IV-XI 完成；非静止的整体安全没有完成 | `DeltaFollow.hap_cuts`、`DeltaFinal.state_safe` |

**执行域。** 状态由 IV-X 的 `trun` 可达，满足 `HccTwoFirst.Env2`，客户端只写给定的一串请求（`us = []`）。这一串请求可以比已写出的多，也可以只写到任何位置，所以这一条不要求写完。`Env2` 原样来自 IV-X，其中包含请求在 IV-X 的域内、HAProxy 没有报错或断开。

**关系。** `DeltaFollow.Follows t g`：`g` 是客户端到 HAProxy 这条连接上的一条带进度的 HF-X 执行（`QAPace.Paced`，规则取标准值），它的五个计数等于 `t` 的计数。这一方向上没有响应事件。

## 二、任务逐项

| 编号 | 结论 |
| --- | --- |
| QA41 | 复用 IV-XI：HAProxy 3.5.0 与 nginx 1.31.10 的函数模型，执行域同上 |
| QA42 | 见[下节](#progress)。进度全部取自 IV 已有的函数，没有为本批新写 |
| QA43 | 完成。`DeltaFollow.follow_shows` |
| QA44 | 完成。请求只到了一部分的可达状态都在域内，头部阶段与正文阶段都有 |
| QA45 | 完成。`DeltaFollow.follow_on` 不为每个状态另选执行 |
| QA46 | 见[第三节](#rules) |
| QA47 | 完成请求边界、进度与单连接事实；归属只到归还条件 |
| QA48 | 部分完成。请求边界已推出，整体安全的断点见第五节 |
| QA49 | IV-O422 与 IV-O423 都部分解决，见[第四节](#qa49) |
| QA50 | 建议结果 B，见[第六节](#final) |

<a id="progress"></a>
### 进度的定义（QA42）

| 位置 | 实现侧的来源 | QA 侧 |
| --- | --- | --- |
| 到达 | `HapFeedSrc.had`：HAProxy 收到的全部内容 | `ins ToServer` |
| 检查（头部阶段） | `HapTaken.upto`：请求起点加解析器的 `h1m->next` | `Looked` |
| 消费（正文阶段） | `HapTaken.upto`：收到的总量减去还留在缓冲区里的量 | `Eaten` |
| 已读完的请求 | `HapTaken.taken` | `XsTake` 的起止位置 |

`HapTaken.taking` 是一个字段，却有两种含义：头部阶段是检查到哪里，正文阶段是消费到哪里。`QAPace.at_hand` 按服务端所处的阶段取相应的一个，因此两边相等时，比较的是同一种位置。两种位置之间不需要次序，证明里也没有假设。

实现的计数是实现状态的函数，与 HF-X 无关。`DeltaOnward.front_ahead` 证明 HAProxy 的每一步都不会让这些计数倒退；它不提到 HF-X，也不要求内容是合法请求。

### 连续执行（QA45）

```math
\mathrm{Follows}(t,g)\ \wedge\ t\to^{*}t'\ \Rightarrow\ \exists d,\ \mathrm{Follows}(t',\,g\mathbin{+\!\!+}d)
```

因此一串相继的状态共用一条执行，后面的只在前面的末尾添加。`t` 与 `t'` 可以只差一步，所以每一步都有对应。两端都要在域内，中间的状态不要求。

### 事实与结论（QA47、QA48）

- `DeltaFollow.follow_facts`：`g` 满足 SD-2.0 的 `BoundaryB`、`HopB`、`Level`，而且 SD-2.0 账本里登记的请求（`TRBook.bk_got`）就是 HAProxy 自己的 `taken`。请求方向上没有读取响应，所以 `HopB` 在这里没有内容。
- `DeltaFollow.hap_cuts`：只用函数模型陈述。任意可达状态下，HAProxy 读走的每一段内容恰好是客户端写出的一个请求；正在读的一段是某个请求的开头，不越过它的末尾。前一半由 `BoundaryB` 推出，后一半由 `QAPace.hand_place` 推出。
- `DeltaFollow.hap_keeps`：已读请求的分界以后不变；检查或消费过的内容，在取走时归入同一个请求。
- `DeltaBack.straight_back`：满足差分条款 `Straight` 的代理执行都满足 SD-2.0 的归还条件 `TRPairs.GivenBack`。`DeltaAwait.await_cover` 与 `DeltaFinal.state_cover` 给出的执行因此都有这一事实。

**这次复用说明什么。** 链条完整走通：实现执行、带进度的执行、SD-2.0 的事实、实现上的结论。但构造对应时用到了 IV 自己的位置定理（`HapTaken.taken_at`、`HapTaken.taking_at`、`HapFeedSrc.front_reads`），其中已经包含请求边界的主要内容。所以 `hap_cuts` 检验的是接口能否承载并传回这一事实，不是对 IV 结论的独立确认。

<a id="rules"></a>
## 三、标准与差分执行的兼容性（QA46）

| 位置 | 规则 | 与标准的差别 |
| --- | --- | --- |
| 请求读取 | `QARead.std`，即 HF-X 的规则 | 无。用的是标准执行加进度，不是读错边界的偏差 |
| 进度 | `QAPace.by_text` | 只加进度步骤；擦去后就是 HF-X 的执行（`QAPace.pace_erase`） |
| 代理转发 | IV-XI 的 `Sends`、`Gives` 与 `Straight` | IV-XI 登记的差分，原样沿用 |

所依赖的前提：`HccTwoFirst.Env2`、`HeadStops`（IV-O411）、`FlagsSeen`（IV-O380）与 IV-X 的模型边界。

<a id="qa49"></a>
## 四、IV-O422 与 IV-O423（QA49）

| 问题 | 已解决 | 仍开放 |
| --- | --- | --- |
| **IV-O422**：投影没有读取进度 | 客户端到 HAProxy 的请求方向，任意可达状态。整个两跳观察：前面的往返都已完成、连接仍打开、恰好多开始一个请求的状态（`DeltaAwait.await_cover`，投影为 `twoP`） | nginx 停在请求中间（`DeltaFinal.part_back`）；其余非静止状态的整个观察 |
| **IV-O423**：没有逐步模拟 | 同一方向上，实现每走一步，同一条执行随之延伸 | 响应方向与上行连接；两条连接之间的先后；两跳联合的模拟 |

两项都不能登记为关闭。

`await_cover` 里的 `twoP` 与 IV-XI 的 `twoV` 只在下行请求方向不同：没有写完的请求，区间截到已写出处，内容记为“未知”；服务端正在读的请求，用 `QAPace.at_hand` 给出区间。等式是整个观察记录相等。它要求 `DeltaCover.Rested` 与 `DeltaAwait.Open`，每个状态给出一条执行，不沿执行延伸。

`DeltaCover` 里若干引理的前提由 `HccTwoSafe.Settled2` 放宽为 `Rested`，结论不变；公开定理的陈述都不变。

<a id="gaps"></a>
## 五、断点与缺口

**整体安全的断点。** 第四层要推出 `TRPairs.SafeW`，缺三处：

| 断点 | 已有 | 缺少 | 承接方 |
| --- | --- | --- | --- |
| 实现到两跳执行 | 静止状态与 `await_cover` 的状态 | 请求没有转发完、响应没有写完或没有读完时的两跳执行 | IV（IV-O423） |
| 每条连接的事实 | 只含请求事件的连接（`DeltaLead.own_down`） | 含响应事件时的 `BoundaryB` 与 `HopB`：SD2-48 给出的是等价条件，没有“标准规则下恒成立”的现成定理 | SD |
| 整条历史 | `TRPairs.GivenBack` | `FinalToo`、`Living` 与 `Consistent`：需要从 `Straight` 推出 | SD |

**没有对应的两跳状态。** 这些是阅读定义得到的定位，不是不可能性定理；已有定理的地方单独注明。

| 状态 | 缺少的东西 | 类别 | 承接方 |
| --- | --- | --- | --- |
| 请求正文没有读完，HAProxy 已经转发 | HF-X 有事件（`PHold` 可以拿着只有头部的请求）。缺的是规则：`Sends` 只联系两个完整的请求，而 `XcStart` 在开始时就要给出整个请求 | 对应关系 | IV。用户已把“未读完即转发”排除在当前域外 |
| nginx 只收到转发请求的一部分 | 进度有了，`QAPace` 对任何连接都成立。缺上行连接的对应；用原投影时没有对应（`DeltaFinal.part_back`） | 证明 | IV，需要时 |
| 响应已写出，对方还没有读到或只读到一部分 | 停在往返中途的构造 | 证明 | IV，需要时 |
| nginx 提前响应 | HF-X 有 `XsEarly`。缺与 IV-X 日志的对应 | 证明 | IV，需要时 |
| 客户端已写出两个以上未处理的请求 | 请求方向已覆盖。整个两跳观察要把 `part_run` 推广为一串请求 | 证明 | IV，需要时 |
| 前面的交换要求关闭连接，客户端仍继续写 | 标准的客户端不会再开始请求 | 前提 | 保留为适用条件 |

<a id="final"></a>
## 六、总验收（QA50）

| 结果 A 的条件 | 情况 |
| --- | --- |
| 非静止覆盖 | 请求方向完成；整个两跳部分完成 |
| 事实保持 | 请求边界与进度完成；归属只有归还条件 |
| 安全证明复用 | 请求边界完成；整体安全没有完成 |

三项都没有在整个两跳上完成，所以不是 A。接口能够承载目标实现，也没有找到反例，所以不是 C。

**建议：结果 B。** 登记第五节的下游义务后冻结 QA，转入按需维护。不开启 QA-V。是否冻结由用户裁决。

用户先前规定的五条停止条件：

| 条件 | 情况 |
| --- | --- |
| 1. HF-X 支持当前需要的局部差分 | 满足：请求读取、响应读取、读取进度 |
| 2. 规则取标准值时对应仍成立 | 满足：`QARead.run_std`、`QAPair.qa_pair_std`、`QARecv.recv_hf`、`QAPace.pace_erase` |
| 3. SD 实际使用 QA 的接口 | 满足：SD2-48 引用 `QAPair`、`QABound`、`QATold`、`QAKeep`，见 [`qa-iii.md`](qa-iii.md#qa39)。`QARecv` 没有使用方，`QAPace` 只由本文使用 |
| 4. 实现模型检验过差分接口，或已定位缺口 | 两者都有 |
| 5. 剩余限制登记了承接方 | 第五节与 [`qa-iii.md`](qa-iii.md#gaps) |

冻结后保持开放、不主动研究的问题：Q5、Q6，以及第五节各项。

## 七、限制

- `follow_on` 的执行里没有响应，所以它不说明响应与请求之间的先后。
- 每一步的对应是存在性的：给出后续事件，但没有规定与实现内部步骤一一对应。
- 没有给出满足全部前提、停在正文中间的具体实现执行作为例子。
- `Open` 是 `await_cover` 的附加前提，没有从实现的执行推出。请求方向的对应不需要它。
- IV-X 的模型边界原样沿用：指定版本的函数模型、定长或无正文、一条前端连接与一条后端连接。结论不是关于 C 程序的结论。
