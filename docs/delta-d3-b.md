# DELTA-D3-B：HAProxy 与 nginx 静态文件源站的联合执行

**状态：评审 A−（2027-01-02），D3-B-F01、F02 已整改。O94-B 关闭，DELTA-O94 整体关闭。** 承接 DELTA-O94-B，按用户 2027-01-02 的新版验收标准（[第二节](#seven)）。

> HAProxy 3.5.0 的共享连接池与 nginx 1.31.10 的静态文件源站，现在处在同一个执行里。源站带有传输、计时器、worker、次数与年龄上限，`keepalive_timeout` 是参数。对已建模的每个执行，源站读到的每个字节，都能对回唯一一个客户端的唯一一个请求；请求编号取自 HAProxy 对客户端输入的解析记录，客户端自身声明的请求身份及边界尚未建模。有一个具体执行：两个客户端先后使用同一条上游连接，随后这条连接空闲满 65 秒，由 nginx 关闭，并离开 HAProxy 的连接池。

本阶段是支撑工作，归入“可观察性与证据边界”。对象是 [`BL-HAP-NGX/1`](research-goals.md#baselines)。模型是两个程序 C 源码的人工转写，没有运行过真实软件，没有使用公理。

**没有新的安全结论，总裁决不变。** 双方对响应边界与对应关系是否一致没有证明，按验收标准也不要求在本阶段证明。

**覆盖限制。** 当前模型尚未覆盖所有响应生成与部分写出之间的交互。相关定理仅适用于已建模执行，不能据此断言真实程序的所有可达响应历史均满足相同性质（DELTA-O96，P0）。本阶段的模型也没有 HAProxy 边收边发的响应，后来由 [DELTA-O97](delta-o97.md) 在本模型之上补充（待评审，不含分块响应）。两项对基线结论的影响见[第八节](#open)。

<a id="model"></a>
## 一、执行模型

| 部分 | 内容 | 文件 |
| --- | --- | --- |
| HAProxy | [DELTA-D3-A](delta-d3-a.md) 的角色，步骤与规则没有改动 | `HapPool.mstep` |
| 源站 | 任意多条连接，每条是 [`NgxFileRole.file_role`](delta-o94-a.md) 的一个执行，外加到达与结束、worker、时钟、计时器、上限 | `NgxServer.sstep` |
| 连接 | 连接池的第 `c` 条连接就是源站的第 `c` 条连接，此外没有共同的状态 | `HapFileWorld.joint` |

联合执行的一步（`HapFileWorld.jstep`），要么是 HAProxy 的一步，要么是源站或线路的一步。两边的程序步骤都没有增加或改动。连接两边的只有线路上的条件：

- HAProxy 读过的，不超过已到达它那里的字节；已经知道对端失效时不再写出；只有 nginx 的结束已经到达，才能以“对端关闭”为由让连接离开连接池（`Hap_law`）。
- 到达源站的，是 HAProxy 已写出字节的开头部分；HAProxy 关闭以后，结束才能到达；源站只接受 HAProxy 用过的连接（`Srv_law`）。

这些条件只说到字节与结束，没有说双方对某条消息的看法相同。源站模型不提对端是谁。

<a id="seven"></a>
## 二、七项验收

| 问题 | 回答 | 依据 |
| --- | --- | --- |
| 1. 是否处于同一次联合执行 | 是。从任何一边看，联合执行都是那一边单独的一个执行 | `HapFileWorld.joint_hap`、`HapFileWorld.joint_srv`、`HapFileWorld.joint_hosts` |
| 2. 是否共享连接身份，各自解析与处理 | 是。共享的只有连接编号；双方各有自己的解析状态、消息编号与记录，没有任何条件要求两者一致 | `HapFileWorld.joint`、`HapFileWorld.fit_all` |
| 3. 客户端、上游尝试、源站请求之间的身份关系 | 源站读到的每个字节，属于 HAProxy 写出的唯一一条消息，因而属于唯一一个客户端的唯一一个请求，以后也不改变。源站处理过的每个请求，由它的第一个字节得到这样的身份。整个请求逐个对应，还需要一项条件，见[第三节](#who) | `HapFileFacts.read_owned`、`HapFileFacts.owner_kept`、`HapFileFacts.made_traced` |
| 4. 是否复用 D3-A 的连接池不变量 | 是，直接使用，没有重新证明。`first_new`、`line_all`、`m_paired` 与 `m_grows` 已在联合执行中写出 | `HapFileFacts.first_there`、`HapFileFacts.lent_there`、`HapFileFacts.own_pairing`、`HapFileFacts.hap_says_on` |
| 5. 是否有多客户端共享的非空实例 | 有 | `HapFileTwo.shared_then_closed`，[第五节](#run) |
| 6. 传输、计时器、worker、上限与 65 秒 | 全部在源站一侧的同一个步骤关系中，并有 65 秒的具体执行。HAProxy 一侧没有时钟，见[第四节](#life) | `NgxServer.sstep`、`NgxServerFacts.keep_65`、`HapFileTwo.shared_then_closed` |
| 7. 可以提供给 SD 2.3 的事实、缺失事实与接口限制 | 逐项列出 | [第六节](#sd23) |

<a id="who"></a>
## 三、源站的请求属于谁

本报告中“客户端的第几个请求”，编号都取自 HAProxy 对客户端输入的解析记录。客户端自身声明的请求身份及边界尚未建模。

三个层次须分开：

| 性质 | 状态 |
| --- | --- |
| 每个字节来自哪个客户端请求 | 已证明（`read_owned`） |
| 源站整个请求的所有字节来自同一个客户端请求 | 依赖 `Contracts` 与 `Texts`（`same_number`） |
| 源站生成的响应归属于正确的事务 | 另外依赖 `PairsAsMade`，交 SK |

**没有附加条件的部分。** 设源站在连接 `c` 上读过第 `p` 个字节。HAProxy 的记录说明这个字节属于它写出的第几条消息（`u_put`），以及这条消息是为哪个客户端的第几个请求写的（`u_for`）。这样的消息存在并且只有一条（`read_owned`）。所以源站给出的每个响应（`Made i n y`），只要不是由调用方或 `100 Continue` 产生，它回答的第 `n` 个请求的第一个字节，就对回唯一一个客户端请求（`made_traced`）。

这只说到字节从哪里来。它**没有**说源站眼中的请求与 HAProxy 眼中的消息边界相同；两者不同时，这个定理照样成立。

**有条件的部分。** 下表前两项写成定义，不是模型的前提，也没有一般的证明：

| 条件 | 内容 |
| --- | --- |
| `HapFileFacts.Texts` | HAProxy 在这条连接上写出的是一串完整请求，各自从它登记的位置开始 |
| `HapFileFacts.PairsAsMade` | 双方对每个响应的起点与所回答的请求编号看法相同 |
| `ReqAgree.Contracts` | nginx 读取请求的函数合同，与已有的请求一致定理相同；对实例已证（`HapFileTwo.cdk_contracts`） |

| 定理 | 全部条件 | 结论 |
| --- | --- | --- |
| `same_number` | `Contracts`；`Texts`；源站读完了第 `n` 个请求 | 它就是 HAProxy 的第 `n` 条消息，首尾相同，客户端也相同 |
| `delivered` | `Contracts`；`Texts`；`PairsAsMade`；HAProxy 写给客户端的是最终响应，并且记录了上游来源（不是 HAProxy 自己生成的） | HAProxy 写给客户端 `k`、作为对它第 `q` 个请求的最终响应，是源站为这个请求生成的 |

`delivered` 使用的是 HAProxy 的写出记录。客户端是否实际收到、怎样使用这个响应，没有模型。

`Texts` 是 HAProxy 写出语义的实现不变量，由 DELTA 保留为 P1，当前不专门启动证明（用户裁决）。`PairsAsMade` 是这个组合的安全问题本身，属于 SK（SK-Q3）。[第五节](#run)的执行同时满足两项条件，`Contracts` 也成立，所以这些条件不是空的。

<a id="life"></a>
## 四、生命周期与 65 秒

`NgxServer` 把 [D2-C2-B](delta-d2-c2-b.md) 与 [O93](delta-o93.md) 的规则写成不提对端的源站：

| 内容 | 结论（任意对端，任意不短于一秒的 `keepalive_timeout`，任意非零的次数上限） | 定理 |
| --- | --- | --- |
| 传输 | 读取 ≤ 到达 ≤ 写出；到达对端的结束确实发生过 | `NgxServerFacts.line_fits` |
| 计时器 | 保持连接的计时器触发时，从设置起至少过了 `keepalive_timeout`，其间没有新的请求开始 | `NgxServerFacts.keep_closes`、`NgxServerFacts.idle_since` |
| 次数 | 请求数不超过上限；对最后一个请求的响应不声明保持连接 | `NgxServerFacts.count_cap`、`NgxServerFacts.count_last` |
| 年龄 | 超过年龄以后至多再开始一个请求 | `NgxServerFacts.old_one_more` |
| 延迟关闭 | 丢弃内容开始以后，超过总时间就不再读取 | `NgxServerFacts.throws_end` |
| worker | 开始退出以后，用过的连接不再得到新的请求；终止以后不再读写 | `NgxServerFacts.quit_none`、`NgxServerFacts.dead_still` |

在联合执行中，HAProxy 因对端关闭而失去连接时，nginx 的结束已经到达（`HapFileFacts.ended_told`、`HapFileFacts.ended_why`）；如果关闭来自保持连接的计时器，那时至少已过 `keepalive_timeout`（`HapFileFacts.idle_end`）。

**HAProxy 一侧没有时钟。** 它何时清理空闲连接、何时超时，没有数值约束（COV-18）。因此第五节的执行说明模型允许连接空闲满 65 秒，不说明真实的 HAProxy 在默认配置下会让它空闲这么久。

<a id="timeout"></a>
### `keepalive_timeout` 参数化

指令默认值是 75 秒，nginx 自带的配置文件写的是 65 秒。这个时长现在是参数（`NgxTimes.times`），75 秒是 `NgxTimes.keep75`，65 秒是 `NgxTimes.keep65`。

- **75 秒的结论可以恢复。** `implementations/pair/` 中生命周期、上限与连接缓存的定理，现在对任意取值成立，取 `keep75` 就是原来的陈述。
- **65 秒有具体的联合执行**，见[第五节](#run)。
- **依赖数值关系的旧定理标明了条件**：

| 定理 | 一般形式 | 75 秒 | 65 秒 |
| --- | --- | --- | --- |
| `OldEnd.keep_gap` | 相差至少 `keepalive_timeout` − 60 秒；不长于 60 秒时没有内容 | 15 秒（`keep_gap_75`） | 5 秒（`keep_gap_65`） |
| `OldEnd.not_by_keep` | 要求 `keepalive_timeout` 长于 60 秒 | `not_by_keep_75` | `not_by_keep_65` |
| `LifeTime.idle_margin` | 代理的时钟落后超过 `keepalive_timeout` − 60 秒，加上源站较晚开始计时的时间 | `idle_margin_75` | `idle_margin_65` |

`LifeTwo` 的实例另外要求这个时长不短于 60 秒，两个取值都满足。其他 nginx 指令没有参数化，也没有新增部署组合。

<a id="run"></a>
## 五、联合实例

`HapFileTwo.shared_then_closed` 是从初始状态开始的一个执行，`keepalive_timeout` 为 65 秒，其他上限取默认值：

1. 客户端 0 发送一个请求。HAProxy 用新的连接 0 转发，nginx 的 worker 接受它，读完请求并返回文件。响应到达 HAProxy，由它写给客户端 0，连接 0 归还。
2. 客户端 1 发送第一个请求，得到新的连接 1，过程相同。
3. 客户端 1 发送第二个请求，取得连接 0。nginx 在这条连接上读到第二个请求并回答。
4. 此后 65 秒没有新的请求。nginx 的计时器到期，worker 关闭连接 0；结束到达以后，连接 0 离开 HAProxy 的连接池。连接 1 没有被关闭。

最后的状态（`HapFileTwo.Shared`、`HapFileTwo.Closed_65`）同时说明：HAProxy 写出的与 nginx 读到的是同一串字节，反方向也是；连接 0 上 nginx 的第 0、第 1 个响应，分别回答客户端 0 的第一个请求与客户端 1 的第二个请求；`Texts` 与 `PairsAsMade` 都成立；关闭的原因是保持连接的计时器，此时系统时间为 65 秒。

请求与文件内容是选定的。两个模型都有多于程序的执行（D3-A 的[六项近似](delta-d3-a.md#rules)、D2-FINAL 的 W1 至 W15），所以这个实例不直接说明程序可达。

<a id="sd23"></a>
## 六、可以提供给 SD 2.3 的事实

对照 SD 2.3 一个代理的登记（`FS23Take.Registers23_`，内容同 `FSTake.Registers22`）。本节只核对执行中有没有相应的信息，没有建立 `Registers23_` 的实例。

| SD 2.3 需要 | 联合执行中的来源 | 状态 |
| --- | --- | --- |
| 上游连接上 HAProxy 的请求及其起点 | `u_put`、`u_for`、`to_server` | **有** |
| 源站读到的请求与各自的起止 | `s_lives`，`Begins`、`Ends` 等事实 | **有** |
| 源站每个响应回答哪个请求 | `Made i n y`、`s_resp` | **有** |
| HAProxy 认为上游的每条响应从哪里到哪里、回答哪条消息 | `u_rd` | **有** |
| 上游的每个请求来自谁（`r_sent`） | `u_for`；读到的字节见 `read_owned` | **有** |
| HAProxy 写给客户端的每个响应取自哪条上游消息 | `cs_wr`、`m_src`、`own_pairing` | **有，以整条消息为单位** |
| 写给客户端的响应正文，逐字节取自上游的哪个位置（`r_took`） | 只记录整条消息。HAProxy 重写头部，正文逐字节的位置由 [DELTA-O97](delta-o97.md#six) 给出（`HapFlowSays.told_from`、`HapFlowWorld.whole_made`），没有写成公共事实 | **有**（DELTA-O97，待评审） |
| 响应字节先于请求到达（`r_soon`） | 各时刻的状态里有到达、读取与请求的次序，没有提取成事实，也没有定理 | **缺** |
| 是否有未定的边界（`r_open`） | 两侧的解析状态里有，没有对应的定义 | **缺** |
| 客户端声明的请求边界 | 只有客户端的字节与 HAProxy 的解析。客户端自己的声明没有记录，不能用代理的解析代替 | **缺** |
| 客户端怎样读取响应 | 没有客户端的读取模型，只有写给它的字节 | **缺** |
| 中止、部分响应与失败 | 源站：`Done`、`Silent`、`a_why`、`a_told`；HAProxy：`l_gone` 与重试次数。边收边发与中途断开见 [DELTA-O97](delta-o97.md)，超时响应不在模型中 | **部分** |

**三种请求身份的现状。** 代理解析的身份与源站读取的身份各自独立保留。客户端声明的身份没有，要由客户端模型补充。

**接口限制：**

- 正式的组合接口只有一条客户端连接（一个 `dn`）。联合执行有任意多个客户端，完整的执行事实都保留，但在 FS 完成多客户端迁移以前，不能直接交付给 SD 2.3。分别给出每个客户端的登记，不能代替整体的登记（[FS-S12](fs-s12.md#oneway)）。
- SD 2.3 的响应归属以创建响应时为准（HTTP/1.1）。`PairsAsMade` 所问的正是双方在这一点上是否一致。它是证明义务，不是可以提供的事实。

<a id="changed"></a>
## 七、对已有文件的改动

| 文件 | 改动 |
| --- | --- |
| `NgxTimes.v`、`NgxCaps.v`（新） | 计时器与上限的定义从 `LifeWorld.v`、`CapWorld.v` 移来，使源站不必依赖两个 nginx 的组合；`keepalive_timeout` 改为参数 |
| `implementations/pair/` 中的 `Life*`、`Cap*`、`Cache*`、`Old*` | 对参数一般化，上表的三个定理加上两个取值的推论 |
| `NgxBytes.v` | 结论加强：每个请求的第一个字节严格在它的结束以前（`first_life`、`first_open`）。`made_traced` 需要它 |
| `NgxFileRole.v` 等其他源站文件 | 没有改动 |
| `HapPoolTwo.v` | 实例的引理另外给出走到的那一步，并记录没有连接离开，使联合实例可以复用。`two_clients` 与 `alone_run` 的陈述不变 |

<a id="open"></a>
## 八、没有证明的内容

- **安全结论。** SK-Q3 在这条基线上仍为 `OPEN`。响应边界是否一致、事务归属是否安全，移交 SK。
- **响应生成与部分写出（DELTA-O96，P0）。** 按用户裁决在本阶段之后、D3-FINAL 以前处理，现已进入处理阶段。
- **边收边发（DELTA-O97，P0）。** 模型中的 HAProxy 读完最终响应才转发。真实程序可以先转发已收到的部分，这时上游中断会让客户端得到不完整的响应，连接的归还时机也不同。**这些执行不在第三节的定理范围内。** [DELTA-O97](delta-o97.md) 已给出包含它们的执行模型，并说明哪些定理可以沿用（待评审）；分块响应另登记为 DELTA-O102。
- **对目标基线的影响。** O96 与 O97 解决以前，`BL-HAP-NGX/1` 的 P0 建模不能宣布完整，也不能给出覆盖默认配置全部执行的 `YES`。对已建模的执行，可以陈述并证明结论，但要写明这个范围。
- **HAProxy 的时间与超时响应（COV-18）、HTTP/2 客户端（COV-32）、HAProxy 的重载、退出与分配失败（COV-44）**，仍为 OPEN。
- **客户端一侧的传输。** 客户端的字节在 HAProxy 读取时才出现，写给客户端的字节没有到达与丢失。
- **连接之间的资源。** 连接数上限与内存不足的相互影响没有表达。
- **`Texts` 对 HAProxy 的每个执行是否成立**没有证明。它只涉及 HAProxy 的写出，不涉及对端。
- **与 C 源码的对应**以人工阅读为依据，本阶段没有新的源码结论。

<a id="rulings"></a>
**评审裁决（用户，2027-01-02）。** 七项验收全部通过，其中第六项限于源站一侧。DELTA-O94-A、O94-B 与 O94 整体关闭。O96 进入处理阶段，O97 正式列为 P0，两者都在 D3-FINAL 以前。第六节缺口的归属：客户端声明的边界、客户端的读取与中止、正文逐字节取材归 DELTA（P0，最后一项与 O97 结合）；`r_soon` 与 `r_open` 所需信息的提取归 DELTA；多客户端组合接口归 FS；`PairsAsMade` 的普遍成立性归 SK。它们由 DELTA-23-A 统一登记。

## 九、四个基本问题

1. **新的安全知识。** 没有新的协议结论。本阶段把问题分成两半：源站读到的字节属于哪个客户端请求，可以无条件追溯（请求编号取自 HAProxy 对客户端输入的解析记录，客户端自身声明的请求身份及边界尚未建模）；双方对响应的看法是否一致（`PairsAsMade`）是剩下的那一半。已建模执行上，HAProxy 写给客户端的最终响应的归属，在 `Contracts` 与 `Texts` 成立时归结为这一个条件。
2. **适用范围。** HAProxy 3.5.0 默认配置，一个 `server`，HTTP/1.1；nginx 1.31.10 自带配置的静态文件源站，`keepalive_timeout` 65 秒；限于已建模的执行。
3. **证明与依据。** 列出定理名的结论由 Rocq 证明，对象是模型。两个程序的规则来自源码阅读。没有做实验。
4. **哪些假设可能改变结论。** O96 与 O97 所缺的执行可能改变响应一侧的结论。请求一侧的追溯只依赖 HAProxy 的写出记录与按序到达的字节。

## 十、文件与复核

| 文件（`implementations/models/` 下） | 内容 |
| --- | --- |
| `nginx/NgxTimes.v`、`nginx/NgxCaps.v` | 计时器与上限 |
| `nginx/NgxServer.v`、`nginx/NgxServerFacts.v` | 带生命周期的源站；它的定理 |
| `nginx/NgxServerTwo.v` | 实例的源站一侧 |
| `haproxy/HapOwner.v` | 上游字节属于哪个客户端请求 |
| `joint/HapFileWorld.v`、`joint/HapFileFacts.v` | 联合执行；它的定理 |
| `joint/HapFileTwo.v` | 联合实例 |

复核：`bash scripts/check-delta-i.sh`、`bash scripts/check-iv-pair.sh`、`python3 scripts/check-readme-theorems.py`。前者还检查源站模型不使用 HAProxy，HAProxy 模型不使用 nginx，联合执行的定理不使用任何安全定义。实际结果写在 PR 中，以同一提交的 GitHub 完整检查为准。
