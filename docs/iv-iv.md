# IV-IV：nginx 与 HAProxy 的跨实现接口审计（IV151–IV160）

> 两份实现语义都已冻结为 1.0。它们可以在同一个文件里引用，不需要加载 fv-http 的参考解析器、任何 Profile 或 SD。两者直接可比的是**被接受的请求与剩余字节**；结束方式、增量解析和限制各按自己的实现陈述，不能直接等同。

本报告只对照已有的结论。没有新的底层证明，没有新的可信前提，也没有设计统一的 Profile 或公共抽象；那是 TD 与 JD 的职责。

## 三个问题

**消除了哪些未经证明的假设？** “两份接口可以独立引用”原来只是各自构建的推论。现在有一个只加载两者的使用者，并由检查脚本编译和审计（IV159）。

**新增了哪些不可避免的可信前提？** 没有。

**距离真实程序语义还剩多少层？** 没有变化：nginx 两层（[`iv-final.md`](iv-final.md)），HAProxy 三层（[`iv-hap-final.md`](iv-hap-final.md)）。

<a id="iv151"></a>
## IV151：两份冻结的语义

| 项目 | nginx | HAProxy |
| --- | --- | --- |
| 版本 | 1.31.10，实现语义 1.0 | 3.5.0，实现语义 1.0 |
| C 证明的平台 | arm64，LP64 | x86-64，LP64 |
| 范围 | 明文，HTTP/0.9 至 HTTP/1.1，一条连接上的第一个请求 | 明文，`mode http`，前端连接上的一个请求 |
| 配置 | 参数 `conf`；`allow_underscores` 关闭，`ignore_invalid_headers` 打开 | H15；缓冲区大小 `cap` 是参数；头部之后的检查是参数（H8f） |
| 逐步的调用者 | `CStep` | `DStep` |
| 请求级关系 | `WRun`、`JRun` | `RSem`、`Reports`、`Returned`、`QuietReports` |
| 独立构建 | 核心 7 个文件，137 条结论 | 核心 13 个文件，158 条结论 |
| 报告 | [`iv-final.md`](iv-final.md) | [`iv-hap-final.md`](iv-hap-final.md) |

两份都不含：响应与转发、一条连接上的后续请求、终止性、一般的内存安全与并发安全。

<a id="iv152"></a>
## IV152：输入、请求与剩余字节

| 问题 | nginx | HAProxy | 能否直接对照 |
| --- | --- | --- | --- |
| 字节的类型 | `Z`，另需“每个元素是字节” | `byte` | 需要转换 |
| 输入 | `WRun w` 的 `w` 是整条流，含还没有读到的部分 | `Reports w` 的 `w` 是已收到的字节 | 可以，注意 `rest` 的含义不同，见下 |
| 方法 | 字节与代码 | 字节 | 字节可以 |
| target | 原始字节，另有规范化之前的 URI | `hl_u`，起始行中的字节 | 可以 |
| 版本 | 数值 | 字节 | 需要转换 |
| 头部字段 | 交给处理函数的行，按顺序；无效的行被跳过，不在其中 | 按顺序；Connection、Upgrade 的值可能已被改写 | 只在没有跳过、没有改写时 |
| 正文 | 去掉分块之后的数据 | 同左 | 可以 |
| 正文的界定方式 | `ob_body`：无、定长、chunked | 标志 `r_flags` 与 `HBody` | 可以，需要读标志位 |
| trailer | 读过并丢弃，观察中没有 | `r_tlrs` | 不能：nginx 一侧没有 |
| 关闭决策 | `ob_closes` | 只有 Connection 的标志，没有最终决策 | 不能 |
| 剩余字节 | `rest`：流中请求之后的全部字节，含还没有读到的 | `rest`：缓冲区中消息之后已收到的字节 | 可以：两者都是各自输入的末尾 |

“剩余字节是输入的末尾”：

- nginx：每个被接受、带头部的请求都成立（`IVBoth.ngx_leaves`）；
- HAProxy：没有改写与撤销时成立（`IVBoth.hap_leaves`）；有改写时，要求消息的结尾不早于 `m`（`IVBoth.hap_leaves_past`）。

**观察时点不同。** nginx 的 `RsAcc` 在正文读完之后。HAProxy 的 `Reports` 在解析完成时，调用可能还没有返回；头部与部分正文在这之前可能已经交给 stream。

<a id="iv153"></a>
## IV153：完成、等待、拒绝与资源退出

| 情形 | nginx | HAProxy |
| --- | --- | --- |
| 完成 | `EAcc`；HTTP/0.9 是 `E09` | `DBlk` |
| 等待更多字节 | 调用者停在某个阶段；`WRun` 没有结局 | `DGo`；`RHead` 或未完成的 `RReq` |
| 拒绝：起始行、头部 | `ELine`、`EHost`、`EHeader`、`EHand`、`EPrh`，都有 `WRun` 的结局 | `DRefuse`，带阶段与位置 |
| 拒绝：正文 | `EBody`，只在调用者一层；`WRun` 没有结局 | `DRefuse`；位置是过近似（H8k6） |
| 拒绝：trailer | 归入 chunked 正文 | `DRefuse MTlr` |
| 资源限制 | `CutCap`：请求行与头部的缓冲区，头部行数 | `DLimit`：任何阶段的缓冲区，HTX 空间 |
| 环境中断 | `CutRead`、`CutMem` | `DCut`；无法创建 stream 是 `DOther` |
| 没有描述的决定 | `CutUri`、`CutServer`、`CutAfter`（N8u3），可能包含拒绝 | 没有这一类 |
| 解析完成之后仍会失败 | 语义不描述（`CutAfter` 在完成之前） | 有：`DBlk` 之后 `DOther`（`end_final`） |

**不能等同的地方：**

1. **限制的精确程度相反。** nginx 的 `CutCap` 在循环合同中有事件作证。HAProxy 因 HTX 空间的退出是非确定性的过近似：阶段到达时就允许。
2. **拒绝的完整程度不同。** nginx 的一部分拒绝落在 `OUnknown`。HAProxy 头部之后的检查是参数，所以“HAProxy 拒绝某个请求”要先代入具体的检查。
3. **头部字段过多。** nginx 归入限制（`CutCap`）；HAProxy 的 C 代码把它与语法错误合并，归入拒绝。
4. 两边都没有“一个接受、另一个拒绝”的定理。本报告不从表格推出这样的结论。

<a id="iv154"></a>
## IV154：增量解析与缓冲区

| 问题 | nginx | HAProxy |
| --- | --- | --- |
| 分次到达时 | 请求行、每个头部行都从保存的解析状态继续 | 同左；头部段是一个单位 |
| 重新解析 | 没有 | 有：HTX 放不下时撤销头部段，从头再读；trailer 没有到齐时，下一次调用从 trailer 的开头再读 |
| 缓冲区的内容 | 语义中没有改写已读字节的步骤 | 等待与撤销时可能改写 Connection、Upgrade |
| 缓冲区的位置 | 未完成的行可以移到新的缓冲区，指针随之移动 | 正常返回时删去用掉的字节。以拒绝或限制返回时不删：调用直接结束，偏移之前的字节仍在缓冲区中 |
| 请求从什么读出 | 流本身 | 一个与输入等长的缓冲区，从 `m` 起与输入相同（`reports_history`） |
| 正文 | 正文过滤器；开始于空行之后的字节（`body_source`） | 同一次调用可以读完头部、正文与 trailer；部分正文可以不经过解析函数（`XFwd`） |
| 主要定理 | `line_continuity`、`target_continuity`、`body_source` | `inc_done_history`、`HPoint`、`demux_sem` |

nginx 的请求级语义直接以原始字节流为输入，无须额外引入缓冲区改写条件；HAProxy 一侧需要。被接受的带头部的请求由字节流唯一确定，这一点后来在 IV-V-A 中证明（[`iv-v-a.md`](iv-v-a.md)）；拒绝的结果是否唯一仍属于 N8u2。

<a id="iv155"></a>
## IV155：分段无关性

| 内容 | nginx | HAProxy |
| --- | --- | --- |
| 请求行 | 已证明：等于在整条流上的一次调用（`line_continuity`） | 已证明，`QuietReports` |
| 头部字段 | 给定已保存的头部行，后面的决策是它们的函数（`prh_input`）。头部行本身与到达方式无关：`IVSettled.hstar_hrun`（IV167） | 已证明，`QuietReports` |
| 正文 | 无正文、定长：内容与结束位置由流和起点决定（`body_source`）。chunked：内容与结束位置由流决定（`IVSettled.body_fun`，IV168） | 已证明，`QuietReports` |
| 停在同一个字节 | 已证明（`IVSettled.ngx_settled`，IV169） | 已证明（`quiet_same`） |
| 整个请求：两次接受结果相同 | 已证明，带头部的请求（`IVSettled.ngx_settled`，IV169） | 已证明（`quiet_same`；`IVBoth.hap_settled`） |
| 条件 | 单次调用的合同 `Calls`，函数模型都满足；不要求配置 | 等待时没有改写，没有留下 Connection 标志，没有撤销 |
| 一次接受、另一次拒绝或等待 | 没有结论 | 没有结论 |

IV-IV 完成时，nginx 一列没有请求级的定理，这是两份接口之间最明显的差距。TD-Σ 提出需要之后，IV-V-A 只重新打开了 N8u2 的这一部分并补上（[`iv-v-a.md`](iv-v-a.md)）。现在 nginx 的结论没有改写条件，因为它不改写缓冲区；HAProxy 的只覆盖没有改写的运行。

<a id="iv156"></a>
## IV156：C 证明的覆盖与可信前提

| 环节 | nginx | HAProxy |
| --- | --- | --- |
| 请求行、头部的解析函数 | VST；请求行另有执行证明 | Clight 执行证明，首次调用；恢复调用靠阅读（H8k5） |
| 头部字段的处理 | 处理函数与头部整理有 VST 证明 | Content-Length 有 VST 证明；五个字段值函数的合同是前提（H8k1）；之后的检查靠阅读（H8f） |
| 正文 | VST，过滤器与 chunk 解析 | VST，`h1_parse_msg_data`；所调用函数的规范是前提（H8k8） |
| trailer | 在 chunk 解析之内 | 从标签机开始；函数入口靠阅读（H8k2） |
| 调用循环 | 请求行与头部两个循环有 VST 合同，并接到 `CStep`；之后的顺序靠阅读（N8k2、N8o5） | 整个循环靠阅读（H8k4） |
| 合同读成执行关系 | N8h | 正文同样是合同；头部已由执行证明 |
| 循环之间、函数之间的连接 | N8i4、N8f4、N8j2 | H8k4 |
| 没有描述的结束 | N8u3 | — |
| 一个内核中的组合 | 有：`contracts_refine`，到头部循环结束 | 没有：标签机与 VST 在两次构建中检查 |
| 工具 | Rocq、CompCert、VST、抽取脚本 | 同左；另有去 goto 的改写 |

前提最集中的地方不同：nginx 在合同之间的连接，HAProxy 在 `h1_process_demux` 的循环（H8k4）。

两套 C 证明针对不同的平台，各用自己的 CompCert 配置，不能在一个内核中同时加载。跨实现的结论只能在实现语义这一层组合。

<a id="iv157"></a>
## IV157：可以直接复用的接口

| 用途 | nginx | HAProxy | 备注 |
| --- | --- | --- | --- |
| 被接受的请求与剩余字节 | `WRun … (RsAcc r body rest)` | `QuietReports w r rest` | 形状相同：输入、内容、剩余。使用者自己选择从 `obs`、`hreq` 中取什么 |
| 允许改写的完成 | 不需要 | `Reports`、`reports_history` | — |
| 请求内容的结构 | `obs_state`、`accepted_request` | `Reads` 中的 `HHead`、`HBody` | 都可以在自己的观察里展开 |
| 调用者的结束与原因 | `outcome_of`、`may_cut` | `end_cause`、`end_final` | 各用各的分类 |
| 逐步行为 | `CallerRun`、`caller_order` | `DRun`、`step_ground` | 用于需要读取与交付时机的候选 |

<a id="iv158"></a>
## IV158：无法直接对应的行为

| 行为 | 只在哪一侧 | 候选需要自己决定什么 |
| --- | --- | --- |
| 跳过无效的头部行，继续处理请求 | nginx | 被跳过的行是否属于观察 |
| HTTP/0.9 的完成 | nginx（`RsAcc09`） | 是否在适用范围内 |
| trailer 丢弃 | nginx | trailer 是否属于观察 |
| 虚拟服务器与服务器名 | nginx（长度自由，N8t2） | 不能依赖 |
| 关闭决策 | nginx | HAProxy 一侧没有对应的观察 |
| 等待时改写字段 | HAProxy | 观察是收到的字节，还是缓冲区中的内容 |
| 撤销后重新解析 | HAProxy | 中间的解析是否可见 |
| 头部、正文在请求完成之前交付 | HAProxy | 出错的请求是否已有可见的部分 |
| 解析完成而没有成功返回 | HAProxy | 是否关心某次具体运行的返回，见下 |
| 因 HTX 空间退出 | HAProxy，过近似 | 不能当作一定发生 |
| 正文的快速转发 | HAProxy（`XFwd`） | 只影响交付的时机 |

**`Reports` 与 `Returned`（IV-F50）。** 两者都只说“存在一次运行”，已经证明等价（`reports_returned`、`quiet_returned`）：选哪一个，得到的请求与剩余字节都相同。所以它们不能区分某次具体运行是否成功返回；同一条运行在解析完成之后仍可能没有 stream（`MachFinal.reported_not_returned`）。候选关心这一点时，要直接使用 `DRun` 和它的事件历史：`DReturn` 是返回，`DNoStream` 是无法创建 stream。

<a id="iv159"></a>
## IV159：独立引用

[`implementations/interfaces/IVBoth.v`](../implementations/interfaces/IVBoth.v) 是一个使用者：它自己提出两个问题，在两份语义上各自回答。

| 自己定义的问题 | nginx | HAProxy |
| --- | --- | --- |
| `Leaves`：剩余字节是输入的末尾 | `ngx_leaves`；`ngx_leaves_used` 说明不为空 | `hap_leaves`；有改写时 `hap_leaves_past`，保留这个输入与请求的解析历史 |
| `Settled`：两次接受结果相同，停在同一个字节 | `IVSettled.ngx_settled`（IV-V-A） | `hap_settled` |

    scripts/check-iv-clients.sh

检查内容：加载路径上只有 Rocq 标准库、CompCert 的整数库、`NginxFV` 的函数模型和两份语义；引用 `FvHttp` 会失败；脚本中列出的预期定理必须都在，且没有别的定理；全部封闭，没有公理。它由 `scripts/check-iv.sh` 在两次独立构建之后运行，所以接口改动会使它失败。

这两个问题只是例子。本文件没有说它们适合做某个 Profile，也没有说它们足够。

**引用时遇到的两个限制：**

1. HAProxy 的核心构建中没有完成一个请求的具体运行。见证在标签机的构建里（`MachFinal`，Rocq 9.1.1），不能与这个文件一起加载；
2. nginx 的字节是 `Z`，使用者要自己保留“每个元素是字节”。

<a id="iv160"></a>
## IV160：能力矩阵与结论

**有**：有定理。**有条件**：有定理，条件见所列的节。**阅读**：靠阅读源码。**—**：没有。

| 能力 | nginx | HAProxy | 见 |
| --- | --- | --- | --- |
| 独立于候选的语义，能与另一份同时引用 | 有 | 有 | IV159 |
| 接受的请求：内容 | 有条件 | 有条件 | IV152 |
| 接受的请求：剩余字节是输入的末尾 | 有 | 有条件（改写） | IV152 |
| 请求级的分段无关性 | 有（IV-V-A） | 有条件（没有改写） | IV155 |
| 拒绝的分类 | 有，部分落在“没有描述”（N8u3） | 有条件（H8f） | IV153 |
| 资源限制的原因 | 有 | 过近似（HTX） | IV153 |
| 环境中断的原因 | 有 | 有 | IV153 |
| 任意输入都有结果 | —（N8u2） | — | IV155 |
| trailer 的内容 | — | 有 | IV152 |
| 关闭决策 | 有条件（N8k3） | — | IV158 |
| 主要解析函数的 C 证明 | 有条件（N8h） | 有条件（H8k1、H8k2、H8k8） | IV156 |
| 恢复调用的 C 证明 | 有条件（在循环合同中） | 阅读（H8k5） | IV156 |
| 调用循环 | 头部循环结束之前有条件，之后阅读 | 阅读（H8k4） | IV156 |
| 非空的完整运行 | 有 | 有（标签机构建） | IV159 |
| 响应、转发、多个请求 | — | — | 不在范围内 |

**结论：IV 阶段性冻结（2026-12-23）。** 暂不启动 IV-V，下一次启动由具体候选的验证需求决定。理由：

- 两份语义都能被其他研究分支独立引用，并有检查防止接口悄悄改变；
- 剩余的差距都已登记，没有一项会让已有的结论失效；
- 哪一项差距值得补，取决于候选选择什么观察。现在继续加深，可能证明了没有人使用的性质。

**重新打开的条件**，任何一条成立时只处理那一条：

| 候选需要 | 重新打开 |
| --- | --- |
| nginx 的结果与到达方式无关 | 接受的请求已由 IV-V-A 完成；拒绝的部分仍在 N8u2 |
| nginx 对某个具体请求的拒绝 | N8u3 |
| HAProxy 对某个具体请求的拒绝 | H8f |
| HAProxy 改写之后字段的准确值 | 新的义务：等待时改写的内容 |
| HAProxy 的结论落到 C 循环 | H8k4，其次 H8k5 |
| 两个实现之间的转发 | 响应与转发的语义，两边都没有 |
| 更强的实现证据（JD） | 对应的 C 连接前提，见 IV156 |
| 通过独立评价的候选，验证实现是否符合它 | IV-V：实现适配 |
| 升级 nginx 或 HAProxy 的版本 | 对应的源码哈希与受影响的合同 |

第三个实现、连接上的多个请求，都不属于重新打开的范围，需要单独决定。
