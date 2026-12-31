# IV-XX：nginx + nginx 在任意时刻的正式 SD 2.1 结论（IV-O605 第二步）

**裁决：A**（2026-12-31）。IV-O605 关闭，限定为当前 nginx + nginx 函数模型执行域内的正式接口接入义务，见[下文](#o605)；余下的限制见[第五节](#rest)。流式执行首选引用 `PartWhole.ngx_link_part`。

> 在指定的函数模型及执行域内，客户端、nginx 代理、nginx 源站的任意长执行，在任何时刻都对应正式接口 `TRLinks.pledge1` 上的一个 `TRLink.JRun` 执行，登记齐全，没有 SD 2.1 的失步。响应不需要写完，连接不需要结束。

IV-XVI 的同一结论登记在专用接口 `ConnSide.conn_side` 上；IV-XVIII 只在交换满足 [`Closed_out` 完成条件](iv-xviii.md#closed-out)的连接上接到 `pledge1`。本阶段去掉这个条件，并把两条连接合成一个执行。IV-XVIII 的双向裁决等价要求没有不属于任何消息的到达字节（[`ss_loose`](iv-xviii.md#loose)），这个限制不变。

结论的条件是：两条连接再次使用时，前一个请求与响应允许持久连接（`PartText.Keeps_part`）；代理写给源站的请求须是严格的（`OverNgx.Writes`，含在 `asked_on` 中）。HF-X 的客户端只写严格的请求；这个条件以前隐含在执行域里（DELTA-O63）。

**依赖的新接口。** 客户端在响应读完之前就使用其中的内容，这件事在 `pledge1` 里没有对应的写法（IV1312、IV1313 证明了这一点）。SD 研究线为此增加了接口 `TRPart1`。它不改变失步的定义，没有部分读取时与 `pledge1` 相同，并已批准为 SD 2.1 在 HTTP/1.1 上的正式扩展接口。流式响应优先使用它。`ngx_link` 的陈述只提到正式接口 `pledge1`，但它的证明经过 `TRPart1` 上的中间引理；`ngx_link_part` 的陈述就在 `TRPart1` 上。

## 一、四个问题

| 问题 | 回答 |
| --- | --- |
| 得到了什么安全知识 | 边接收边转发不产生新的失步方式。代理在源站的响应还没有写完时就向客户端转发，客户端在响应还没有收完时就使用，归属仍然一致：客户端用于第 i 个请求的每个字节，取自源站为“代理替请求 i 发出的上游请求”生成的字节 |
| 适用于什么 | nginx 1.31.10 作代理与源站，`docs/delta-i.md` 的最小角色配置；按 RFC 9112 生成请求、读取响应的客户端，一条连接；响应可以未写完、被截断、只被读到一部分。执行域是 `ClientRun.Domain_w`，没有拒绝 |
| 哪些是证明，哪些不是 | 函数模型上的结论是数学证明，不使用公理。模型与 C 程序的对应来自源码审查，是前提（IV-O606） |
| 没有证明的假设会不会改变结论 | 会改变结论的是取材登记的真实性：登记取自模型中代理每一步从上游缓冲区取走的内容（模型层的真实性见 [IV-XXI](iv-xxi.md)），C 程序如果取用了别的内容，结论不再适用。连接保持条件 `Keeps_part` 只决定执行能否写成 `pledge1` 的形式；不满足时没有得出“有失步”，也没有得出“没有失步”，那时仍只有 `conn_side` 上的结论 |

<a id="review-b"></a>
### 与 PR 1072 评审所定“IV-XX-A、B、C”的对应

2026-12-31 对 IV-XVIII、IV-XIX 的评审给下一阶段定了三项，编号为 IV-XX-A、B、C。那时本报告与 [IV-XXI](iv-xxi.md) 已经写完，编号沿用原来的，与评审的编号不是一回事：

| 评审的编号 | 内容 | 在哪里 | 状态 |
| --- | --- | --- | --- |
| IV-XX-A | 真实来源义务 | [IV-XXI](iv-xxi.md#review-a) | 函数模型层已证明，裁决 A；C 程序一层没有证明（IV-O606） |
| IV-XX-B | IV-O605 第二步 | 本报告 IV-XX | 裁决 A，IV-O605 关闭，范围见下 |
| IV-XX-C | 拒绝执行迁移到 SD 2.1 | [IV-XXIV](iv-xxiv.md) | 裁决 A，限函数模型层；登记与实际取材都已证明（IV-F609–IV-F611 关闭）；IV-XIX 的 SD 2.0 结论保持独立 |

评审要求把 IV-XX-B 的两件事分开验收：

| 事项 | 已证明 | 没有证明 |
| --- | --- | --- |
| 裁决一致 | 没有结束的连接写成 `pledge1` 的执行后没有失步（`PartSeen.part_quiet`）。`conn_side` 上也没有失步（IV-XVI），所以域内的 nginx 历史两边结论相同 | 没有 `PledgeSame.same_verdict` 那样包含失步情形的双向等价。`PledgePart.part_blind` 说明，响应到齐之前的错误使用在 `pledge1` 上没有对应的执行，所以 `pledge1` 上不可能有完整的等价；`conn_side` 与 `TRPart1.part_side` 的双向等价也没有证明 |
| `JRun` 执行的存在 | `PartWhole.ngx_link`（`pledge1`）与 `PartWhole.ngx_link_part`（`TRPart1`），条件 `Domain_w` 与 `Kept` | 不满足 `Kept` 的历史 |

评审列出的四种情形：

| 情形 | 处理 |
| --- | --- |
| 正在传输的响应 | 在两个定理之内（`PartConn.Seen_so` 的 `so_open`） |
| 客户端已经使用部分内容的响应 | 使用事件只在 `ngx_link_part` 的执行里 |
| 中途停止与连接关闭 | 在内（`PartSeen.Part_seen` 的 `ps_shut`）；以关闭定界的响应不在模型里 |
| 多条连接的共同事件顺序 | 客户端连接与第一条上游连接合成一个执行。次序是满足因果条件的一种，不是实际先后，见[第四节](#order) |

<a id="o605"></a>
### IV-O605 的关闭范围

三个证明目标分别验收：

| 证明目标 | 状态 |
| --- | --- |
| 已完成交换的双向裁决等价 | 已完成，[IV-XVIII](iv-xviii.md) |
| 流式实现执行在正式接口上可表达，并保持安全结论 | 已完成，本报告 |
| 任意流式执行，包括失步执行的双向裁决等价 | 未完成，不是 IV-O605 的关闭条件 |

第三项不作为关闭条件，因为 `PledgePart.part_blind` 说明，在保留这些观察的要求下 `pledge1` 的表达能力有限，而 SD 已为此提供正式扩展接口 `TRPart1`。`conn_side` 与 `part_side` 对任意失步执行的双向等价保留为独立研究问题，不阻塞 IV 主线。

## 二、结论

| 定理 | 内容 | 条件 |
| --- | --- | --- |
| `PartWhole.ngx_link` | 任意时刻，存在 `TRLinks.engine1`（即 `pledge1`）上的 `TRLink.JRun` 执行：两条连接所见与历史相同，来源登记齐全，登记内容与 IV-XVI 逐步登记的相同，没有 `Link_desync` | `Domain_w`、`PartWhole.Kept` |
| `PartWhole.ngx_link_part` | 同上，接口为 `TRPart1.engine_part`。读到一部分的响应、以及客户端对这部分的使用也在执行里；使用的每个字节都有登记的来源，并且来源是为同一个请求发出的上游请求的响应 | 同上 |
| `PartLink.one_run`、`PartLink.one_record`、`PartLink.one_quiet`、`PartLink.one_source` | 不提实现的一般定理：两条连接各有执行，中间的一方取材与转发正确（`PartLink.Rightly`），则合成一个 `JRun`，没有失步 | `Lined`、`Firm`、`Rightly` |
| `PartConn.conn_part`、`PartNgx.ngx_part` | 每一条连接在任意时刻都有 `RRun` 与 `PRun` 的执行，没有失步 | `Keeps_part`；nginx 的其余条件都已证明 |
| `PledgePart.part_blind` | 一组具体事实：客户端在响应到齐之前把它用于错误的请求，`conn_side` 判为失步，而没有任何 `RRun` 执行与它所见相同。所以需要增加接口 | 具体事实 |
| `PartWit.part_two` | 见证：第二个响应 67 个字节只到了 64 个，客户端已知头部并等待其余部分。全部条件满足，客户端把到达的每个字节用于第二个请求，来源都在登记里 | 具体执行 |

`Rightly` 对 nginx 是证明出来的（`PartWhole.ngx_rightly`），不是前提。它由 IV-XVI 对代理每一步的取材结论得到。

`ngx_link` 使用正式接口，但客户端对未读完响应的使用在它的执行里没有事件。需要这部分结论时用 `ngx_link_part`。

## 三、`Kept` 的含义

| 条件 | 含义 |
| --- | --- |
| 端点配置 | 所构造执行的参数：允许持久连接，确定结尾按 `Must` 处理。它不是对 nginx 配置的限制 |
| `Keeps_part` 的请求 | 后面还有请求时，前一个请求没有声明关闭；服务器已经读走下一个请求时，前一个请求允许持久连接 |
| `Keeps_part` 的响应 | 后面还有响应时，前一个最终响应存在“保持连接”的读法 |

最后一个响应没有任何要求，所以它可以被截断。`PartText.keeps_part` 说明这组条件弱于 IV-XVIII 使用的 `Keeps`。

## 四、怎样证明

1. **一条连接**。`RRun` 要求写出响应之前全文已知。未写完的响应在事后可以选定一份全文，已写出的部分是它的开头，因此仍能表达（`PartText.cut_text`、`PartRun.partly_run`）。两个 nginx 与客户端的事实分别给出已经读走多少个请求、写出多少字节、读到哪里。
2. **合成**。登记的内容由历史决定：每个字节取自它被写出的那一步，每个上游请求取自它开始的那一步（`PartWhole.same_taken`、`PartWhole.same_sent`）。排列的次序是：客户端的请求，上游连接的全部事件，再是代理给客户端的响应与客户端的读取。
3. **裁决**。用冻结的 `TRLink.link_is` 把失步分为单条连接的失步与取材错误，逐项排除。

<a id="order"></a>
**关于排列。** 这是一个满足全部因果条件的次序，不声称是事件实际发生的先后。各连接内部的次序、每条连接所见的内容与每一项登记都与历史相同；SD 2.1 的裁决只取决于这些。

与实际时间的对应有三种强度，本阶段只证明第一种（IV-F607）：

| 说法 | 状态 |
| --- | --- |
| 任意给定历史都存在一个对应的联合执行 | 已证明（`PartWhole.ngx_link`、`PartWhole.ngx_link_part`） |
| 历史延长时，原有的联合执行能够原地延伸 | 没有证明。每个时刻的执行分别构造，较长历史的执行不一定以较短历史的执行为前缀；IV-XII 的逐步延伸结论针对另外的执行，不能用在这里 |
| 联合执行保持程序实际事件的全部先后次序 | 没有证明。构造时会重新排列两条连接之间的事件 |

<a id="rest"></a>
## 五、没有证明的

| 内容 | 说明 |
| --- | --- |
| 不满足 `Keeps_part` 的执行 | 例如客户端在声明 `Connection: close` 之后又发出请求。SD 2.1 的结论仍只在 `conn_side` 上 |
| 第一条以外的上游连接 | 模型里它们没有源站，代理没有从那里收到过任何字节（`PairInst.later_empty`）；代理在那里写出的请求不在合成的执行里 |
| 联合执行随历史延伸，或保持实际事件的全部先后 | 见[第四节](#order) |
| 含拒绝的执行 | 本阶段不包含；由 [IV-XXIV](iv-xxiv.md) 完成，含实际取材，裁决 A |
| 以关闭定界的响应、分块、101 与隧道、多条客户端连接 | 与 IV-XV 相同 |
| 取材登记与字节值的实际来源 | 登记等于模型每一步取走的内容；按字节值独立定义来源、并证明登记覆盖它，由 [IV-XXI](iv-xxi.md) 在模型层完成 |
| C 程序的请求对象、缓冲区与模型的对应 | IV-O606，保留的程序对应假设 |

`WholeSafe.whole_safe`（SD 2.0）与 `WholeLinks.whole_sd21`（`conn_side`）保持不变。

## 六、任务与文件

| 任务 | 文件 | 内容 |
| --- | --- | --- |
| IV1312–IV1313 | `PledgePart.v` | `pledge1` 的表达范围 |
| IV1314 | `PartRun.v` | 没有结束的连接是 `RRun` 的执行 |
| IV1315–IV1316 | `PartSeen.v` | 它与事实所见相同时没有失步 |
| IV1317–IV1318 | `PartFull.v` | 加上部分读取 |
| IV1319 | `PartText.v` | 写出的内容按请求分组，最后一个可以不完整 |
| IV1320 | `PartConn.v` | 一条连接的一般定理 |
| IV1321 | `PartHeld.v` | nginx 读走了多少个请求 |
| IV1322 | `PartNgx.v` | nginx + nginx 的两条连接 |
| IV1323–IV1325 | `PartLink.v` | 合成一个 `JRun` 的一般定理 |
| IV1326–IV1328 | `PartWhole.v` | nginx + nginx |
| IV1329 | `PartWit.v` | 见证 |

文件都在 `implementations/pair/`，由 `scripts/check-iv-pair.sh` 检查。`PartFull.v` 以后的文件需要 `theories/TRPart1.v`。
