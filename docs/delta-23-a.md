# DELTA-23-A：SD 2.3 接口适配与历史义务整理

**状态：已完成，待用户评审（2027-01-02）。总裁决不变，没有新的安全结论。**

> **现有的 HTTP/1.1 实现执行可以直接提供 SD 2.3 所需的事实，不需要重做历史证明。** 有三类执行 SD 2.3 还没有正式入口：多个客户端、客户端使用没有读完的响应、不符合严格文法的连接。它们的事实在 DELTA 中都保留着，缺的是定义一侧的接口，已移交 FS。

来自用户 2027-01-02 的裁决：DELTA 全面采用 [SD 2.3](sd2-3.md) 作为当前语义接口基准，P0 集中于不同实现的差分语义。本阶段是支撑工作。**不重做历史安全证明，不证明 `Sd23_safe`，不修改任何冻结的定义，也不等待 FS 完成迁移。**

| 验收项 | 结果 | 位置 |
| --- | --- | --- |
| DA23-01 实际依赖 | 完成 | [第一节](#deps) |
| DA23-02 三类区分 | 完成 | [第一节](#deps) |
| DA23-03 事实与字段对应表 | 完成 | [第二节](#map) |
| DA23-04 `Registers23_` 的复用范围 | 完成；HTTP/1.1 的情形有定理 `Fact23.facts23_registers` | [第三节](#reuse) |
| DA23-05 单客户端与多客户端的差距 | 完成 | [第四节](#many) |
| DA23-06 部分响应、中止、提前响应、失败与重试 | 完成；发现一处 SD 2.3 不登记的事实（`Fact23.part_facts23`） | [第五节](#kept) |
| DA23-07 三种身份 | 完成 | [第六节](#names) |
| DA23-08 提取实例 | 完成：`Fact23.read_facts23` | [第七节](#instance) |
| DA23-09 移交 | 完成 | [第八节](#handed) |
| DA23-10 目标、义务与交付标准 | 完成 | [研究目标](research-goals.md#delta-p0) |

<a id="deps"></a>
## 一、DELTA 对 SD 2.1 与 SD 2.2 的实际依赖（DA23-01、DA23-02）

清点的是 `implementations/` 中的 Rocq 文件实际引用的定义，不只看注释。本阶段以前，没有文件使用 SD 2.3 的定义。

| 类别 | 内容 | 以后怎样处理 |
| --- | --- | --- |
| **仍在使用的事实接口** | HTTP/1.1 的执行 `TRMade1.RRun` 与连接 `TRLinks.engine1`；代理执行 `TRLink.JRun`；实际取材与登记的对照 `TRLinkReal.Registers`、`FSTake.Registers22`；多客户端的构造 `TRMany.many`、`FSMany` | 继续使用。SD 2.3 的 HTTP/1.1 就是这些定义，没有另写一份 |
| | DELTA 自己的连接接口：`TRPart1.engine_part`、`ConnEngine.conn_engine`、`OuterConn.outer_engine` | 继续用来保存事实。它们不是 SD 2.3 的正式入口，见[第三节](#reuse) |
| | 与判据版本无关的执行事实：`PoolLoans`、`TryBook`、`OuterFacts`、`ChunkFacts`、`RefuseFacts`、`UpOuter`、`NgxServe` | 新模型以这一层为准 |
| **历史证明** | SD 2.1 的结论：`implementations/pair/` 中的 `PartWhole`、`RefuseNgx`、`PoolSeen`、`PoolTaken`，`implementations/conn/` 中的 `NgxBook`、`NgxReal`、`NgxAnyClient`，`implementations/whole/` 中的 `OneRegister`、`PoolBook`、`PoolWide`，`implementations/hapconn/` | 保留原有的版本归属，不改写，不扩展到新模型 |
| | SD 2.2 的比较与适用性核对：`implementations/whole/Fact*.v`（FS-V-B、FS-V-D），`OuterMany`、`OuterWit`、`OuterSeen`（DELTA-O72-A） | 同上。HTTP/1.1 上的三种状态可以按[历史兼容范围](sd2-3.md)迁移 |
| **已经过时的判定接口** | `TRLink.Link_desync`、`TRLinkReal.Real_desync`、`TRLinks.pledge1` 给出的响应终点；`FSFinalNine.Final_viol`、`Final_pending`、`Final_safe`；以 `END-2.1`、`SD-2.1`、`SD-2.2` 为目标的新证明 | 新工作不再以它们为目标 |

**`TRLinks.pledge1` 有两重身份。** 它的生成来源、使用归属与请求编号在 SD 2.3 中不变（`Fact23.same_uses`），过时的只有响应终点：SD 2.1 以生成的文本为准，SD 2.2 与 SD 2.3 以实际写出的内容为准。

<a id="map"></a>
## 二、SD 2.3 所需事实与执行字段的对应（DA23-03）

左栏是 SD 2.3 在 HTTP/1.1 上读取的事实，以一个代理为例。中栏是 nginx 联合执行（`ChunkWorld`、`OuterWorld`）中保存它的字段或读取定义。

| SD 2.3 的事实 | nginx 执行中的字段与定义 | 状态 |
| --- | --- | --- |
| 客户端开始了哪些请求，各在什么位置（`Asked`、`Put true`） | 客户端的事件 `o_ev`；严格客户端的 `ClientRun.starts_of`，任意客户端的 `OuterSeen.Own_marks` | 可提取。任意客户端可能没有这种边界 |
| 代理读完的请求占哪一段（`Got true`） | 代理一侧的 `s_lives`、`s_cur`、`s_got` | 可提取 |
| 代理写给客户端的响应：起点、终点、是否最终（`Put false`） | `s_resp` 与 `s_wire`，关闭见 `s_shut` | 可提取 |
| 客户端把每个字节用于哪个请求（`s_takes`） | 严格客户端的 `Paired`；任意客户端的 `OuterClient.uses` | 可提取。没有读完的响应见[第五节](#partial) |
| 每个响应字节为哪个请求生成（`s_for`、`s_none`） | 响应记录的请求编号 `e_no`；源站一侧另见 `RefuseWorld.or_refusal`、`ServeJoint.made_for` | 可提取 |
| 每个上游请求替谁发送（`r_sent`） | 每次尝试 `u_att` 的编号 `a_no`，连同客户端 `m_who`；`ChunkFacts.Attempt` | 可提取，客户端身份没有丢失 |
| 客户端得到的每个字节取自哪个上游字节（`r_took`） | 写出它的那一步：`RefuseFacts.gives`、`ChunkFacts.each_octet_c`、`UpOuter.octet_from` | 可提取 |
| 字节是代理自己产生的，还是没有登记 | `RefuseWorld.made_by` 取 `Self`；`TakenFrom.from` 取 `Own`；两者与“未知”分开 | 可提取 |
| 代理是否在上游请求开始之前就转交了它的响应（`r_soon`） | 执行的先后次序 | HTTP/1.1 上不会发生（`Fact23.never_soon`） |
| 有没有尚未确定的响应边界（`r_open`） | `s_shut`、已写出的长度与响应的状态 `e_upto` | 可提取。方法相关的完整性见 [FS-V-D](fs-v-d.md#evidence) |
| 推送的承诺（`Covered`） | HTTP/1.1 没有推送（`Fact23.all_covered`） | 自动满足 |

“可提取”说的是每个时刻都能从执行中读出这项事实，**不表示已经证明任意执行都满足 `Registers23_`**。后者只在[第三节](#reuse)列出的范围内成立。

<a id="haproxy"></a>
**HAProxy 一侧。** [DELTA-D3-B](delta-d3-b.md) 第六节按同一组事实核对过 HAProxy 与 nginx 静态文件源站的联合执行（用户评审 A−，已合入）。本阶段对照 main 上的定义与定理陈述复核了它，结论一致。没有重新核对 HAProxy 的源码。

| SD 2.3 的事实 | HAProxy 联合执行中的字段与定义 | 状态 |
| --- | --- | --- |
| 客户端开始了哪些请求 | 只有代理的解析：客户端状态的 `c_from`、`c_upto` | **缺**客户端自己的声明 |
| 代理读完的请求占哪一段 | `c_from`、`c_upto` | 可提取 |
| 代理写给客户端的响应：起点、终点、是否最终 | `cs_wr` 中每项的 `wv_at`、`wv_fin` | 可提取 |
| 客户端把每个字节用于哪个请求 | 没有客户端的读取模型 | **缺** |
| 每个上游响应为哪个请求生成 | 源站的 `s_resp` 与 `Made`；`HapFileFacts.made_traced` | 可提取 |
| 代理怎样切分上游的响应 | `u_rd` 中每项的 `rv_at`、`rv_no`、`rv_fin` | 可提取。与源站是否一致没有证明 |
| 每个上游请求替谁发送（`r_sent`） | `u_for`，起点见 `u_put`；源站读到的每个字节见 `HapFileFacts.read_owned` | 可提取，客户端身份没有丢失 |
| 客户端得到的字节取自哪里（`r_took`） | `wv_src` 与 `m_src`，以整条响应为单位；`HapFileFacts.own_pairing` | **缺**逐字节位置 |
| 代理自己产生的响应 | `wv_src` 为空（`HapPoolFacts.m_says` 的 `OwnMade`） | 可提取，同样以整条响应为单位 |
| 提前转交（`r_soon`） | 各时刻的状态里有次序 | **缺**事实与定理 |
| 尚未确定的边界（`r_open`） | `u_back`、`u_pos` 与源站的解析状态 | **缺**对应的定义 |
| 中止、失败与重试 | HAProxy 的 `l_gone`、`m_try`；源站的 `a_why`、`a_told` | **部分**：边收边发（DELTA-O97）与超时响应不在模型中 |

`m_src` 只记录一个请求最后一次发往哪条连接；以前的尝试仍在各连接的 `u_for` 中。提取重试的事实时应以 `u_for` 为准。

这些缺口由谁补充见[第八节](#gaps)。Node.js 与 Tomcat 随 D4、D5 给出。都使用同一张表，见[统一交付标准](research-goals.md#delta-standard)。

<a id="reuse"></a>
## 三、`Registers23_` 能复用什么（DA23-04）

`FS23Take.Registers23_` 就是 `FSTake.Registers22` 代入 SD 2.3 的事实读取。复用分三层：

| 层次 | 结论 | 依据 |
| --- | --- | --- |
| 来源对应的机制 | 完全复用，没有新的义务 | 定义相同 |
| 两侧都用 `TRLinks.engine1` 的已有证明 | **自动转为 SD 2.3。** 程序自己的“替谁发送”与“取自哪里”原样保留，只有响应终点重新读取 | `Fact23.facts23_registers`、`Fact23.facts23_source`；对 nginx 接 nginx 的历史见 `Fact23.ngx_facts23` |
| 使用其他连接的已有证明 | **不能直接代入。** `Registers23_` 把两侧的连接固定为三个版本的正式连接 | 下表 |

| 已有结果 | 使用的连接 | 能否代入 `Registers23_` |
| --- | --- | --- |
| `TakenLink.ngx_registers`：单客户端，严格文法，没有拒绝 | 两侧都是 `engine1` | 能，已证 |
| `RefuseTaken.both_registers`：两个 nginx 都可以拒绝 | `engine_part` | 不能，连接不同 |
| `OneRegister.one_registers`：上游请求不要求严格文法 | `engine_part` 与 `conn_engine` | 不能，连接不同 |
| `PoolWide.wide_registers`：多个客户端 | `TRMany.many engine_part` 与 `conn_engine` | 不能，连接不同，客户端也不止一个 |
| `OuterMany.mixed_registers`：含任意发送的客户端 | 含 `outer_engine` | 不能。它以对应成立为前提，也没有执行实例 |

`ngx_facts23` 沿用原定理的前提：单个客户端、`ClientRun.Domain_w`、连接保持条件 `PartWhole.Kept`、nginx 函数模型。`Fact23.sh_from` 说明用到的每个字节取自为同一个请求生成的上游字节，但这**不是** SD 2.3 的裁决：没有陈述 `Sd23_quiet` 或 `Sd23_safe`。

两侧的连接都取自登记的执行，这一点与原定理相同。独立来自程序的是替谁发送与取自哪里，以及由 `PartSeen.Part_seen` 说明的连接事实。

<a id="many"></a>
## 四、单客户端与多客户端（DA23-05）

| 问题 | 现状 |
| --- | --- |
| DELTA 能否保存多客户端的事实 | 能。`ChunkWorld` 与 `OuterWorld` 中客户端数目不限，每次尝试都带客户端身份 |
| SD 2.2 有没有多客户端接口 | 有，`FSManyNine.ManyRegisters`，见 [FS-S12](fs-s12.md) |
| SD 2.3 有没有 | **没有。** `engine23_of` 的组合只有一条客户端连接 |
| HAProxy 的多客户端执行 | 完整的执行事实有保留，受同一接口限制，见[第二节](#haproxy) |
| 缺的是什么 | 正式入口：`Registers23_`、`Covered`、`Sd23_safe` 的多客户端形式，以及单客户端时与现有版本一致的证明 |
| 是否有理由预期可以迁移 | 有。`FSMany` 的构造对连接的种类是参数化的，HTTP/1.1 的读取在两个版本中相同。这是判断，没有证明 |

**在 FS 完成之前：** DELTA 交付完整的多客户端事实，不拆成逐个客户端的结果；不自己定义替代的判据；也不把单客户端的结论合并成多客户端的结论，因为[反方向不成立](fs-s12.md#oneway)。

<a id="kept"></a>
## 五、几种行为的事实是否保留（DA23-06）

| 行为 | DELTA 执行中 | SD 2.3 的 HTTP/1.1 读取中 |
| --- | --- | --- |
| 响应只写出一部分 | 保留：`s_wire`、`e_upto` | 保留：终点以实际写出为准 |
| **客户端使用没有读完的响应** | 保留：`Got … SoFar` 与 `Paired`，任意客户端用 `uses` | **不保留**，见[下文](#partial) |
| 中止：服务器关闭或连接中断 | 保留：`s_shut`、`TryBook` 的 `FCut`、`FLeft` | 服务器关闭保留。中止的原因没有位置，也不影响判定 |
| 提前响应：请求没有到齐就回答 | 保留：源站读到哪里与回答了没有是两件事（`NgxServe.apart`；实例 `ServeTwo.serve_beside`） | 保留：生成来源只要求请求已经开始 |
| 失败 | 保留：每次尝试恰有一种结束方式（`TryBook.one_end`） | 没有单独的事实。失败的尝试得到的响应从不被取用（`UpOuter.failed_never`） |
| 重试 | 保留：同一请求的每次尝试都有自己的连接与编号（实例 `TryTwo.retry_beside`） | 保留：可以有多个上游请求登记为替同一个客户端请求发送 |
| 拒绝与代理自产的响应 | 保留：`RefuseWorld.px_refusal`、`RefuseWorld.or_refusal` | 保留：登记为没有取材，与未知不同 |
| 中间响应（1xx） | 客户端一侧保留；`ConnSide.conn_side` 不保留中间响应的终点 | 需要。已登记为 DELTA-O50-D |

<a id="partial"></a>
### 没有读完的响应（D23-F01）

`TRMade1.RRun` 的客户端只能使用已经读到终点的响应。客户端先把收到的部分交给应用，随后连接中断，这种使用在 SD 2.3 中没有记录。`Fact23.part_facts23` 在 nginx 的执行中给出实例：

- 客户端收到第二个响应的前 64 个字节，把状态码的首字节用于自己的第二个请求。
- 这个字节的来源仍可完整提取：它从上游连接复制而来，是源站为替第二个请求发出的上游请求生成的。
- 在对应的 SD 2.3 执行中，**没有任何登记说明客户端使用了它**。

**影响。** 如果这种使用用错了请求，SD 2.3 的登记看不见。本例中的使用是正确的；这里没有发现错误的使用，也没有声称存在。SD 2.1 的 HTTP/1.1 有同样的限制，当时以正式扩展 [`TRPart1`](sd2-1-part.md) 补上；这项扩展没有迁移到 SD 2.2 与 SD 2.3。移交 FS，见[第八节](#handed)。

<a id="names"></a>
## 六、三种身份是否独立保留（DA23-07）

| 身份 | DELTA 中的记录 | 由谁产生 |
| --- | --- | --- |
| 客户端声明：这个字节用于我的哪条消息 | `OuterClient.uses`、`OuterClient.claims` | 客户端自己 |
| 代理解析：这是连接上的第几个请求 | `s_lives` 的编号，尝试的 `a_no` | 代理的解析器 |
| 源站读取：这是上游连接上的第几个请求 | 源站自己的 `s_lives` | 源站的解析器 |

**在 nginx 的联合执行中三者独立。** 它们在不同的状态里，由不同的步骤写入。两两之间的对应是定理，不是定义：代理与源站之间是 `OuterFacts.three_names`、`ChunkFacts.origin_read`；客户端与代理之间只在起点相同时成立（`OuterSeen.takes_seen`），否则归属未知（`OuterSeen.vague_seen`）。

**HAProxy 一侧**（[第二节](#haproxy)）：代理解析的身份（`c_from`、`u_for`）与源站读取的身份（源站的 `s_lives`）在不同的状态里，由不同的步骤写入；两者的对应由 `HapFileFacts.read_owned` 按字节给出；客户端声明的身份没有记录，要由客户端模型补充，不能用代理的解析代替。

**在 SD 2.3 的正式连接中，代理一侧的编号没有单独的位置。** 响应“为哪个请求生成”以客户端开始的请求编号登记，代理实际读取的区间另外保留在 `Got` 中。对严格客户端，两种编号一致是已证的事实（`PartSeen.ps_take`、`PartSeen.ps_made`）。对任意客户端，不能先假设一致再填写登记。所以后续模型必须同时保存代理自己的编号与起点，不能只保存换算以后的结果。

<a id="instance"></a>
## 七、提取实例（DA23-08）

`Fact23.read_facts23`：一个客户端在同一条连接上先后发送 `HEAD` 与 `POST`，nginx 代理经同一条上游连接转发给 nginx 源站，两个响应都已读完。从这个执行中提取的 SD 2.3 事实：

| 事实 | 内容 |
| --- | --- |
| 执行 | SD 2.3 的代理执行，`Registers23_` 与 `Covered` 都成立 |
| 使用 | 客户端把第二个响应状态码的首字节用于自己的第二个请求 |
| 取材 | 这个字节从上游连接上的一个具体位置复制而来，登记与实际一致 |
| 生成 | 源站为某个上游请求生成了那个字节 |
| 发送 | 那个上游请求正是 nginx 替客户端的第二个请求发送的 |

`Fact23.part_facts23` 是同一字节在响应没有读完时的情形：后三行仍然成立，“使用”一行没有登记。两个实例都由 `ngx_facts23` 的一般定理得到，不是手工构造的登记。

<a id="handed"></a>
## 八、移交（DA23-09）

**交 FS：定义的表达能力。** 都不阻塞 DELTA，由项目负责人决定何时恢复定向维护。

| 编号 | 缺口 | 依据 |
| --- | --- | --- |
| FS-S16-O1 | SD 2.3 的多客户端组合接口 | [第四节](#many) |
| FS-S16-O2 | HTTP/1.1 客户端使用没有读完的响应 | `Fact23.part_facts23` |
| FS-S16-O3 | 不符合严格文法的 HTTP/1.1 连接：任意发送的客户端，以及代理写出的非严格请求 | `OuterSeenWit.never_strict`、`PoolWideWit.odd_strict`、`FactOut.odd_out` |

O3 须准确理解：DELTA-O72-A 已说明 SD 的**组合结构**能够接受这类连接，不必修改核心。缺的是 SD 2.3 的正式入口只列出三个版本的标准连接，没有说明怎样引用其他连接上的结论。

**交 SK：安全证明。**

| 义务 | 移交的部分 | DELTA 保留的部分 |
| --- | --- | --- |
| DELTA-O73-B | 每条上游连接的双向边界裁决，全部移交 | 无。O73-A 的成果保留 |
| DELTA-O70 | 含分块请求的执行没有失步 | 实际取材与登记的忠实性 |
| DELTA-O66-B | 拒绝执行没有失步 | 拒绝执行的事实提取 |
| DELTA-O72-B | 任意客户端的归属保证 | 任意客户端与任意执行前缀的事实提取 |

<a id="gaps"></a>
### 统一接口清单

两种代理合在一起，SD 2.3 所需事实的全部缺口如下。归属与优先级来自用户 2027-01-02 对 PR 1159 的评审。**本阶段只登记，不建模。**

| 缺口 | 登记 | 负责 | 安排 |
| --- | --- | --- | --- |
| 客户端声明的请求边界 | DELTA-O98-A | DELTA | P0，公共客户端语义 |
| 客户端读取、部分接收与中止 | DELTA-O98-B | DELTA | P0，公共客户端语义 |
| 响应正文逐字节取材（`r_took`） | DELTA-O97 | DELTA | P0，与边收边发一起 |
| 提前转交所需的事件次序（`r_soon`） | DELTA-O99-A | DELTA | 已登记，未排期 |
| 未定边界所需的解析状态（`r_open`） | DELTA-O99-B | DELTA | 已登记，未排期 |
| `Texts`：HAProxy 写出语义的不变量 | DELTA-O100 | DELTA | P1，不专门启动 |
| 多客户端的组合接口 | FS-S16-O1 | FS | 独立维护需求 |
| 没有读完的响应，不符合严格文法的连接 | FS-S16-O2、O3 | FS | 按需恢复定向维护 |
| `PairsAsMade` 是否普遍成立 | 不另立 DELTA 义务 | SK | 按安全研究的需要 |

**公共客户端语义只建一套，供 nginx 与 HAProxy 的执行复用。** 可以作为起点的是 `OuterClient`：它记录客户端自己的声明与使用，不依赖代理怎样解析。它能否直接接到 HAProxy 的执行上没有核对，属于 DELTA-O98。

O73-B 在停止以前只有一份没有编译的草稿，没有进入仓库，不构成任何结论。

## 九、没有说明的内容

- 没有证明任何执行没有 SD 2.3 意义上的失步。
- `Registers23_` 只对单客户端、严格文法、没有拒绝的 nginx 历史成立。[第二节](#map)的字段表对更宽的执行只说明事实可以读出。
- 已有模型的限制原样保留，包括 DELTA-O96 登记的覆盖缺口。
- HTTP/2 与 HTTP/3 没有实现模型，推送所需的三项信息不在本阶段。

## 十、四个基本问题

1. **新的安全知识。** 没有新的安全结论。得到一项证据边界：客户端在响应读完以前就使用它时，SD 2.3 的 HTTP/1.1 登记不包含这次使用，所以从这份登记得出的“没有失步”不能覆盖它。
2. **适用范围。** 转换定理适用于 SD 2.3 中两条 HTTP/1.1 连接之间的任意代理。实例是 nginx 1.31.10 作代理与源站，单个客户端。
3. **证明与依据。** 列出定理名的结论由 Rocq 证明，没有公理。依赖清点与字段对应是对仓库定义的人工核对。nginx 的规则沿用已有的源码阅读，没有新增，也没有做实验。
4. **哪些假设可能改变结论。** 转换定理不依赖实现假设。nginx 实例依赖函数模型的契约。多客户端可以迁移只是判断，不影响上面的结论。

## 十一、文件与复核

| 文件 | 内容 |
| --- | --- |
| `implementations/whole/Fact23.v` | 从 SD 2.1 的登记到 SD 2.3，nginx 历史上的一般结果，两个实例 |

`scripts/check-iv-whole.sh` 检查全部定理不依赖公理。
