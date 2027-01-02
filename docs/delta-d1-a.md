# DELTA-D1-A：多个客户端的拒绝语义

> 多个客户端共享上游连接时，代理与源站都可以拒绝请求。每个被拒绝的请求保留自己的身份，每个响应由谁产生、每个字节取自哪里，都能从执行的每个时刻读出。

本阶段是支撑工作，归入“可观察性与证据边界”。实例是 nginx 1.31.10 作代理、nginx 作源站，都是函数模型。没有运行过真实软件，没有使用公理。任务编号 D1-01 至 D1-10。范围与验收依据是用户给出的《DELTA 推进计划与验收标准》（2027-01-01）第 2 至 5 节。开工基准是 main `1e8e155`，已含 FS 最终交付（#1117）。

对应基线是 [`BL-NGX-NGX/1`](research-goals.md#baselines)：源站是只有 `return 200` 的最小角色。自带静态文件配置的 nginx 源站没有覆盖，两者的结论不能互换。D1 阶段的另一部分，分块的上游请求，不在本轮内，所以本轮是 D1 的部分交付。

**本阶段不声称拒绝执行没有失步。** 有关义务单独登记（[第七节](#open)）。

## 一、三个重点问题

| 问题 | 回答 |
| --- | --- |
| 被拒绝的请求是否仍有独立、可追踪的事务身份 | 有。身份是（客户端，请求次序）。代理拒绝时，错误页编号就是已读完的请求数（`RefuseWorld.px_refusal`）。源站拒绝时，被拒绝的请求在连接上的位置，恰好是代理借出记录中的一项，由此得到是哪个客户端的第几个请求（`RefuseWorld.or_refusal_of`）。**后一条是条件结论**，条件见[下文](#conditions) |
| 代理自产与源站自产的错误页，能否由实际执行步骤区分 | 能。`RefuseWorld.made_by` 只有两种值：代理自产，或者由某条连接上的第几个响应产生。每个最终响应恰好有一种（`RefuseWorld.made_known`、`RefuseWorld.made_one`）。两者状态码可以相同，都是 400，见两个实例 |
| 停在任意中间状态时，能否不依赖未来信息得到当时的事实 | 能。事实都是状态的函数，执行的任意前段仍是执行（`RefuseWorld.front`）。以后的步骤不会撤回已有的事实（`RefuseWorld.fact_stays`、`RefuseFacts.answered_stays`），响应出现以前也没有这项事实（`RefuseWorld.fact_when`、`RefuseFacts.not_yet`） |

<a id="conditions"></a>
### 源站拒绝时的身份：记录存在，与对应关系已证，是两件事

| 层次 | 内容 | 还需要的条件 |
| --- | --- | --- |
| 事务记录存在 | 代理每次借出连接，都记下替哪个客户端的第几个请求发出（`PoolRefuse.wide_loans`、`PoolRefuse.wide_asked`）。源站拒绝时写出的是这条连接的最后一个响应，编号由源站自己读完的请求数给出（`RefuseWorld.or_refusal`） | 不需要 `Passable`、`No_nine`，也不需要对源站当前请求的形式作要求 |
| 记录之间的对应已证 | 源站正在拒绝的第 j 个请求，就是借出记录的第 j 项；给出客户端、它自己的请求编号，以及代理读过的请求文本（`RefuseWorld.or_refusal_of`） | 下面三条，都还没有由模型推出 |

1. **`RefuseWorld.Passable` 约束所有客户端。** 它的定义是 `forall k, Reach hostv (as_one s k)`：每个客户端被代理读完的请求都在可转发的范围内。只知道被拒绝的那个请求可以转发，不足以使用这条定理。
2. **`PoolRefuse.No_nine` 同样约束所有客户端。** 没有任何客户端的请求以 HTTP/0.9 形式被读完。
3. **源站当前的请求不是 HTTP/0.9 形式**（`~ NE.Nine (w_or w c)`）。实现依据是代理转发时总是写 HTTP/1.1。这是源码阅读给出的理由，不是由模型推出的事实，在定理中是显式前提。

两行共同的前提是函数模型的合同、非空的上游名字与 `PoolView.Alone`，与 DELTA-V 相同。上面三条不成立时，记录仍然存在，只是不能断言源站拒绝的就是记录中同序号的那一项。推出这三条登记为 DELTA-O65。代理自己拒绝时的身份（`RefuseWorld.px_refusal`）不需要它们。

<a id="d1-01"></a>
## 二、现有模型的差异（D1-01）

| 步骤 | 单客户端 | 多客户端，本阶段之前 | 本阶段 |
| --- | --- | --- | --- |
| 代理拒绝并写出自己的错误页 | `NgxProxyWide.WRefuse` | 没有 | `PoolRefuse.Refuses` |
| 代理拒绝之后读到的字节被丢弃 | `NgxProxyWide.WDrain` | 没有 | 有 |
| HTTP/0.9 形式的请求与没有头部的响应 | `WNine`、`WHead9`、`WOwn9`、`WFail9`、`WNone9` | 没有 | 有 |
| 源站拒绝并写出错误页 | `NgxRefuse.WLast`，链路见 `BothRefuse`、`RefuseNgx` | 没有。`PoolWorld` 的源站只有 `RespAgree.sized_step` | 有 |
| 源站拒绝之后丢弃字节 | `NgxRefuse.WDrain` | 没有 | 有 |
| 拒绝页逐字节的来源 | `RefuseTaken.wide_wrote`，不含 HTTP/0.9 形式 | 没有 | `RefuseFacts.gives`，含 HTTP/0.9 形式 |
| 共享连接、借出记录、多个源站 | 没有 | `PoolView`、`PoolLoans`、`PoolWorld` | 沿用 |

`RefuseWorld.step_kinds` 说明新模型没有多出别的行为：一步要么是原来 `PoolWorld` 的步骤，要么是上表的拒绝、丢弃、HTTP/0.9 形式，而且这些步骤不改动任何客户端的状态与事件。

## 三、执行模型与源码依据

`RefuseWorld.phist_r` 是逐步的执行，一步是某个客户端、代理替某个客户端、或某条连接对面的源站做一步。与 `PoolWorld.phist_w` 相比，只把代理的步骤换成 `NgxProxyWide.pwide`，源站的步骤换成 `NgxRefuse.wide`。拒绝的规则与错误页的文本都沿用 [DELTA-III-B](delta-iii-b.md) 与 [IV-XXIV](iv-xxiv.md)（PR 1081），没有另写一份。各方仍只通过字节相连（`RefuseWorld.basic_wide`）。

| 行为 | 依据 |
| --- | --- |
| 何时可以拒绝、给出什么状态 | `NgxRefuse.refuses` 的十条规则。逐条的源码行号与依据强度见 [DELTA-III-B 第二节](delta-iii-b.md)：有的有函数证明，多数是源码阅读，三条来自函数合同，一条为覆盖而放宽。**模型允许拒绝，不表示程序在那里一定拒绝** |
| 错误页的文本，连接总是 `close` | `NgxRefuse.refusal`，源码阅读，见 [DELTA-III-A](delta-iii-a.md) |
| 源站拒绝代理已经接受的请求 | 同一行头部，客户端写 `x:v`，代理转发时写成 `x: v`，多一个字节，到达 8192 字节的上限（`RefusedLong`、`RefusedRun`） |
| 代理转发源站的错误响应 | 与其他响应相同的步骤 `NgxProxy.PHead`，没有单独的规则 |
| 一条连接正被一个客户端使用时，不替另一个客户端取用或改动 | 机制前提 `PoolView.Alone`，源码阅读，与 [DELTA-V](delta-v.md) 相同 |

没有一个步骤查看请求或响应属于谁，也没有因为响应交给了错误的客户端而排除任何执行。`scripts/check-iv-pair.sh` 检查 `phist_r`、`made_by`、`gives` 与 `Answered` 的全部依赖里没有安全判定。

<a id="records"></a>
### 差分记录

六条记录的共同范围：nginx `release-1.31.10`（`6c42faed`），`BL-NGX-NGX/1` 的配置。行号来自已有的源码审查，R 是 `src/http/ngx_http_request.c`，U 是 `src/http/ngx_http_upstream.c`，K 是 `ngx_http_upstream_keepalive_module.c`，P 是 `ngx_http_proxy_module.c`。没有标行号的，已有审查只给出函数或模型依据，本轮没有重新审查。

**DR-1　代理拒绝客户端的请求**

| 项 | 内容 |
| --- | --- |
| 角色及配置 | nginx 代理，默认上限（一行 8192 字节，1000 个字段） |
| 标准规则 | 服务器可以用 4xx、5xx 回答不合法或超出限制的请求（RFC 9110 15.5、RFC 9112 2.2、3） |
| 实现选择或替换 | 允许范围内的选择：何时拒绝、哪个状态码，拒绝后总是关闭。拒绝发生在借用上游连接以前 |
| 源码位置 | R 1187、1243、1269、1453、1468、1508、1587；逐条见 [DELTA-III-B 第二节](delta-iii-b.md) |
| 转移定义 | `NgxProxyWide.WRefuse`，池中为 `PoolRefuse.Refuses` |
| 可达证据 | `RefuseTwo.beside_a_refusal` |
| 可提取事实 | 事务编号、完整的最终响应、产生者是代理、没有上游尝试（`RefuseWorld.px_refusal`） |
| 未决假设 | 规则多数为源码阅读；模型允许拒绝，不表示程序必定拒绝 |

**DR-2　源站拒绝共享连接上的请求**

| 项 | 内容 |
| --- | --- |
| 角色及配置 | nginx 最小源站，默认上限 |
| 标准规则 | 同 DR-1。服务器可以不读完请求就作答并关闭（RFC 9112 9.6） |
| 实现选择或替换 | 允许范围内的选择：拒绝响应是这条连接的最后一个 |
| 源码位置 | 同 DR-1，实例使用 R 1468；错误页长度见 `ngx_http_special_response.c` 707 至 723 |
| 转移定义 | `NgxRefuse.WLast`，联合执行中为 `RefuseWorld.RwOrigin` |
| 可达证据 | `RefuseTwo.refused_by_origin` |
| 可提取事实 | 源站自己数出的请求编号（`RefuseWorld.or_refusal`），对应的客户端与请求（`RefuseWorld.or_refusal_of`） |
| 未决假设 | 同 DR-1；`or_refusal_of` 的前提见第四节。十条规则中哪些能由代理写出的请求触发，只对两条有结论（DELTA-O37） |

**DR-3　拒绝之后的丢弃与关闭**

| 项 | 内容 |
| --- | --- |
| 角色及配置 | nginx 代理与源站，默认的 `lingering_close` |
| 标准规则 | 关闭以前可以继续读取并丢弃，使对方能收到最后的响应（RFC 9112 9.6） |
| 实现选择或替换 | 允许范围内的选择：丢弃的字节不再当作请求 |
| 源码位置 | R 的 `ngx_http_set_lingering_close` 及其读取过程 |
| 转移定义 | `NgxProxyWide.WDrain`、`NgxRefuse.WDrain`、`NgxSide.NLinger`、`NgxSide.NLost`、`NgxSide.NShut` |
| 可达证据 | 两个实例都走到关闭。源站丢弃剩余字节见 `RefuseTwo.refused_by_origin` |
| 可提取事实 | 丢弃的区间与关闭在 `s_octs` 与 `s_shut` 中；不再有请求或响应（`PoolRefuse.refused_for_good`、`RefuseWorld.or_refused_for_good`） |
| 未决假设 | 滞留的时间上限没有建模，关闭随时可以发生，比程序宽 |

**DR-4　代理转发源站的错误响应**

| 项 | 内容 |
| --- | --- |
| 角色及配置 | nginx 代理，`proxy_intercept_errors` 保持默认的关闭 |
| 标准规则 | 代理转发最终响应，改写逐跳字段（RFC 9110 7.6） |
| 实现选择或替换 | 复用标准规则；头部重新写出，所以来源是转发与改写两类 |
| 源码位置 | P 2033 至 2040、2097 至 2115（定界与保持） |
| 转移定义 | `NgxProxy.PHead`、`NgxProxy.PData`，与其他响应相同 |
| 可达证据 | `RefuseTwo.refused_by_origin` |
| 可提取事实 | 连接、第几个响应、为哪次借用而读（`RefuseWorld.made_by`、`RefuseWorld.made_for`），逐字节来源（`RefuseFacts.gives`） |
| 未决假设 | 函数模型与 C 程序取材的对应没有证明（IV-O606） |

**DR-5　拒绝之后上游连接的处置**

| 项 | 内容 |
| --- | --- |
| 角色及配置 | nginx 代理，默认的上游连接缓存，不同客户端可以先后使用 |
| 标准规则 | 收到 `Connection: close` 的响应后，不再在这条连接上发请求（RFC 9112 9.6） |
| 实现选择或替换 | 复用标准规则。代理自己拒绝时没有借用连接，空闲连接不受影响 |
| 源码位置 | P 2197 至 2202；K 205 至 274（取用）、278 至 384（放回）、396 至 435（空闲） |
| 转移定义 | `NgxProxy.PReuse`、`NgxProxy.PKeep`、`NgxProxy.PClose` |
| 可达证据 | 两个实例：空闲连接继续使用，以及读完错误页后关闭 |
| 可提取事实 | 借出、归还、关闭的记录（`PoolLoans.deals`、`PoolRefuse.wide_loans`） |
| 未决假设 | `PoolView.Alone`；“源站拒绝之后从不放回”只有实例（DELTA-O67） |

**DR-6　HTTP/0.9 形式的请求**

| 项 | 内容 |
| --- | --- |
| 角色及配置 | nginx 代理，默认接受 |
| 标准规则 | HTTP/1.1 不要求支持，RFC 9112 没有规定它的语法 |
| 实现选择或替换 | 额外行为：响应只有正文，没有头部，随后关闭；转发时写 HTTP/1.1 |
| 源码位置 | `ngx_http_header_filter` 在看方法之前返回，见 [DELTA-III-B 第五节](delta-iii-b.md#delta55) |
| 转移定义 | `NgxProxyWide` 的 `WNine`、`WHead9`、`WOwn9`、`WFail9`、`WNone9` |
| 可达证据 | 本轮没有多客户端实例。单个代理的见证是 `NgxProxyVersions.proxy_nine` |
| 可提取事实 | 逐字节来源（`RefuseFacts.gives` 包含它） |
| 未决假设 | **联合执行中是否可达，尚未确定（DELTA-O68）。** 模型有这些步骤，单个代理有见证；联合执行中的客户端按严格文法发请求，既没有构造出见证，也没有证明不可达。随 D2 的任意输入建模核对 |

<a id="identity"></a>
## 四、拒绝、身份与连接处置（D1-02 至 D1-05）

| 定理 | 内容 |
| --- | --- |
| `PoolRefuse.refusal_apart`、`RefuseWorld.px_refusal` | 代理拒绝时给出一个完整的最终响应，属于读完的请求之后的那一个。来源登记为没有上游。不借用、不改动任何上游连接，其他客户端不变 |
| `RefuseWorld.px_refusal_free` | 代理拒绝随时可以发生，只要求这个客户端一侧的条件，不看其他客户端与连接 |
| `RefuseWorld.or_refusal` | 源站拒绝时给出一个完整的最终响应，是这条连接的最后一个，属于源站读完的请求之后的那一个 |
| `RefuseWorld.or_refusal_of` | 被源站拒绝的请求，是代理在这条连接上写出的同序号请求，也是借出记录中同序号的一项 |
| `PoolRefuse.wide_loans`、`PoolRefuse.wide_asked` | 借出记录确定每个上游请求为哪个客户端的哪个请求发出，拒绝不影响它 |
| `PoolRefuse.wide_from`、`PoolRefuse.wide_once` | 客户端得到的响应，来自为它自己这个请求借用的连接；同一个响应不会给两次。前提是 `Alone` |
| `RefuseFacts.on_its_way` | 请求已发出、等待响应时，状态给出连接、尝试在连接上的位置与客户端 |
| `PoolRefuse.refused_for_good` | 代理拒绝一个客户端以后，无论别人做什么，它不再得到连接，也不再得到响应 |
| `RefuseWorld.or_refused_for_good` | 源站拒绝以后，不再在这条连接上读入请求或给出响应 |

事务身份由四项组成：客户端、请求次序、上游连接、这条连接上的尝试次序。代理自产的错误页没有后两项，这本身就是一项事实。

**连接的处置。** 代理拒绝时，上游连接没有被借用，空闲的连接原样留下，其他客户端可以继续使用，实例 `RefuseTwo.beside_a_refusal` 就是如此。源站拒绝时，错误页带 `Connection: close`，源站关闭这条连接。在实例 `RefuseTwo.refused_by_origin` 中，代理读完错误页后关闭这条连接，没有放回连接池。没有证明一般定理“源站拒绝之后，代理从不放回这条连接”，登记为 DELTA-O67。

**`or_refusal_of` 的前提。**

| 前提 | 含义 | 来源 |
| --- | --- | --- |
| `Contracts`、上游名字非空 | 函数模型的合同与配置 | 与 DELTA-V 相同 |
| `Passable` | 每个客户端被代理读完的请求都在可转发的范围内，不只是被拒绝的那一个 | 本文没有从拒绝模型推出。不含拒绝时的对应结论是 `PoolWide.pool_domain` |
| `No_nine` | 没有客户端的请求以 HTTP/0.9 形式被读完 | 模型中的客户端按严格文法发请求，预期可以推出，尚未证明，DELTA-O65 |
| 源站的请求不是 HTTP/0.9 形式 | 代理转发时总是写 HTTP/1.1，这是实现依据。定理把它作为显式前提，没有由模型推出，DELTA-O65 |

## 五、来源事实（D1-06、D1-07）

`RefuseFacts.gives` 说明一步写给客户端的每个字节取自哪里，沿用 [IV-XXI](iv-xxi.md) 的三种来源。

| 类别 | 在模型中 | 定理 |
| --- | --- | --- |
| 自产 | `Own`。代理拒绝页的每个字节都属于这一类，文本是拒绝规则所定状态的错误页 | `RefuseFacts.refusal_own` |
| 转发 | `Copy q`。给出连接与位置，那里的字节与写出的字节相同 | `RefuseFacts.gives_copy` |
| 改写 | `Among qs`。由连接上若干位置的字节算出，例如重新写出的头部 | `TakenFrom.wrote` |
| 未知 | 模型中没有。每一步、每个字节都有上面三种之一的说明 | `RefuseFacts.gives_all`、`RefuseFacts.each_octet` |
| 尚未决定 | 事务还没有响应，没有产生者。等待连接或等待响应头部时就是如此 | `RefuseFacts.not_yet` |

“未知为空”只对函数模型成立。C 程序若有模型之外的取材，它属于未知，没有办法从本文得到。

源站自产的错误页，在源站一侧是自产，在代理一侧是转发与改写。判断“错误页由源站产生”要合用两步：`made_by` 给出它取自哪条连接的第几个响应，`or_refusal` 说明那个响应由源站拒绝产生。代理不知道对方为什么给出 400，模型也没有让它知道。

**四个时刻不能混同。**

| 事实 | 从哪里读出 |
| --- | --- |
| 源站已经生成错误页 | 源站的执行状态 `s_resp` |
| 代理已经读到错误页 | 代理的上游接收状态 `u_rd` |
| 代理已经开始向客户端写响应 | 代理写出的步骤与来源登记 `q_src`，即 `made_by` |
| 客户端已经使用响应内容 | 客户端自己的状态与事件 `w_cl`、`w_ev` |

**有限前缀。** 两个实例除客户端 0 完成交换的时刻外，各在四个时刻陈述事实：拒绝以前、拒绝的那一步之后、其他事情进行之中、终点。源站拒绝的实例中，错误页已经由源站写出而代理还没有读到时，这个事务仍然没有产生者；代理写出响应头部的那一步起，才有产生者。

## 六、非空执行与兼容性（D1-08、D1-09）

| 实例 | 内容 |
| --- | --- |
| `RefuseTwo.beside_a_refusal` | 三个客户端。客户端 0 完成一次交换；客户端 2 的请求行是小写的 `get`，代理拒绝并写出 400；随后客户端 1 使用客户端 0 用过的同一条连接，得到源站的响应 |
| `RefuseTwo.refused_by_origin` | 客户端 1 的请求有一行很长的头部，代理接受，经客户端 0 用过的连接转发；源站拒绝并写出 400；代理转发错误响应，两侧关闭这条连接。借出记录是 `[(0, 0); (1, 0)]`。源站先关闭的次序在现实中需要计时器或异常，先由代理关闭的执行见 [DELTA-O92](delta-o92.md#origin) |

两个实例都从初始状态开始，是 `phist_r` 的执行。两种行为互斥，所以分成两个实例。

**兼容性。** 旧执行原样嵌入：`PoolWorld.phist_w` 的每个执行都是 `phist_r` 的执行，状态相同（`RefuseWorld.phist_wide`、`PoolRefuse.run_wide`）。不需要语义修订，旧定理的陈述与含义都没有变。反方向，去掉拒绝以后，剩下的仍是原来模型的执行，连接、上游请求与所属客户端相同（`PoolRefuse.unrefused`，前提 `No_nine`）。

为了重用证明，`PoolView` 的视图引理改成对步骤关系参数化，`PoolTwo` 的第二次交换改成允许其他客户端处于任意静止状态。这些文件中原有定理的结论没有减弱。

<a id="sd22"></a>
## 七、SD 2.2 的六项接口（D1-10）

只核对本轮新行为涉及的部分。四栏依次是：能否表达、能否从执行中提取、有没有非空实例、一般对应是否已证。最后一栏不是本轮的验收内容，单独登记。

| 接口 | 表达 | 提取 | 实例 | 一般对应 |
| --- | --- | --- | --- | --- |
| `FSTake.Registers22` | **部分。** 单个客户端与它用到的连接可以。共享连接上替其他客户端发出的请求，接口没有位置可写，见下文 | 能。替谁发送：`wide_loans`、`made_for`；取材：`gives`、`each_octet`；两侧连接上写出与读到的内容：状态中的 `s_wire`、`s_got`、`s_lives`、`s_resp`、`u_att`、`u_rd` | 有，两个 | 未证，DELTA-O66-B |
| `FactConn.Own_tags` | 能。标签取自程序自己的记录，不由位置推算 | 能。源站为第几个请求作答：`or_refusal` 中的编号，由 `or_refusal_of` 对到客户端；客户端把响应记给哪个请求：客户端自己的事件 | 有，两个 | 未证。多客户端的 HF 执行没有构造 |
| `LineDuty.inter_ok` | 能。响应记录区分中间与最终（`e_final`） | 能。拒绝页在两侧都是最终响应（`px_refusal`、`or_refusal`） | 有，但没有中间响应，所以只在空的情形上满足 | 未证。代理收到 103 之外的中间响应，模型没有相应的步骤，是已有的限制 |
| `FactWhole.SeenW` | 能。需要请求的方法与已写出的部分 | 能。方法在源站状态的请求对象中，拒绝时是否按 `HEAD` 省去正文是 `refuses` 的一个分量；写出多少与是否关闭都在状态中 | 有。请求方法是 `GET`，错误页在关闭以前已经写完 | 未证。方法还没有读出就被拒绝时，源站与客户端对方法的认识可能不同，这正是 [SK-Q5](research-goals.md#q5) 的情形，接入时必须逐个核对 |
| `FSTake.r_soon` | 不涉及 | 上游是 HTTP/1.1，恒不成立（`FSTakeNine.timeless` 说明此时不需要它） | 不涉及 | 不涉及 |
| `FSPledge.Misbound` | 能 | 能。源站拒绝时没有读完请求，不产生边界，`s_lives` 不变（`NgxRefuse.last_at`）；看过的位置见 `RefusedLook` | 有。源站拒绝的实例中，请求没有读完 | 未证。允许拒绝的读取规则不是标准规则，不能引用标准规则下的结论；已知它满足 `Solid`（`RefuseRun.refusing_solid`） |

前三栏只说明事实存在并且可以取得，不说明它们已经组成 SD 2.2 的一个执行。

**产生事实的步骤与读取定义。**

| 接口需要的事实 | 产生它的步骤 | 读取定义 | 待证条件 |
| --- | --- | --- | --- |
| 实际取材与记录时刻 | 代理写出一段响应的每一步 | `RefuseFacts.gives`，带时刻的是 `RefuseFacts.Put_at`。取材由步骤定义，不引用登记 | 客户端使用的字节与写出字节的对应；登记包含全部取材 |
| 替谁代发 | 代理借出连接 | `PoolLoans.loans`，含义由 `PoolRefuse.wide_loans` 给出 | 多客户端的接口 |
| 为谁生成 | 源站作答或拒绝 | 源站 `s_resp` 中每项的编号 `e_no`，是源站自己读完的请求数 | 编号与连接上请求的对应，拒绝时为 `RefuseWorld.or_refusal_of` |
| 客户端用于谁 | 客户端读取响应 | 客户端自己的事件 `w_ev` 与状态 `w_cl` | 拒绝执行中与 `Own_tags` 的对应 |
| 自产、上游、没有来源、未定 | 代理作答 | `RefuseWorld.made_by`、`RefuseFacts.Answered`；没有响应时两者都不成立 | 无 |
| 中间或最终、响应起止 | 写出或读到头部与正文 | 源站与代理：`s_resp` 的 `e_final`、`e_upto`；代理读到的起止：`u_rd` 的 `r_beg`、`r_end` | `inter_ok` |
| 实际写出终点、关闭、读取位置 | 发送、关闭、读取 | 线上已写出的是 `s_wire`，尚未写出的是 `s_out`，不用生成文本的长度代替；关闭是 `s_shut`；代理读到 `u_used`，客户端读取位置在 `w_cl` | `SeenW` 的其余各项 |
| 按方法判断的完整性 | 生成响应 | 请求对象中的方法，与 `e_upto`（已完整、未结束、截断） | 双方对方法的认识一致 |
| 未定的一端 | 任意时刻 | `e_upto = Open`、`r_end = None`，或状态中正在处理的请求 `s_cur` | 与 `r_open` 的对应 |

读取接口应选用保留中间响应标记的 `IVPair.ConnSide.conn_side`，不用会丢失它的 `DMAttr.ConnSide.conn_side`。

**E1 至 E5**（[FS-S10-C](fs-s10-c.md)）：

| 事实 | 本轮的状态 |
| --- | --- |
| E1 响应编号所指的请求就是生成它时所在的请求 | 可提取。拒绝响应的编号由拒绝那一步的状态给出，之后不再读取请求，编号不会偏移。到 `FSCandAsk.Numbered` 的对应待证 |
| E2 没有 `Method_open` | 待证。模型没有空闲时的 408；请求已开始、方法还没有读出就被拒绝的情形须在报告中标明 |
| E3 没有 `Ill_formed` 的响应 | 待证。错误页的长度与正文一致是模型的前提（`NgxOrigin.resp_ok`），来自源码阅读。HTTP/0.9 形式的响应没有头部，不满足格式要求，是例外 |
| E4 代理自产与转发可以区分 | 已证：`RefuseWorld.made_one`、`RefuseWorld.not_both` |
| E5 读取规则满足 `Solid` | 允许拒绝的规则已证（`RefuseRun.refusing_solid`）；本模型的执行服从这条规则，待证 |

### 接口缺口

`FSTake.Registers22` 与它的执行 `JRun` 只有一条客户端连接，上游连接可以任意多条。替谁发送的取值只有“客户端的第 i 个请求”与“代理自己”。共享连接上为另一个客户端发出的请求两者都不是：写成“代理自己”会丢失身份，删去则连接的历史不完整。

本模型保留完整的多客户端历史，没有为了迁就接口而拆开。SD 2.1 一侧已有多客户端的结构 `TRMany`，它的结论不能直接继承到 SD 2.2。这与 [FS 最终交付](fs-final.md#open) 第七节“代理串联与任意多客户端到 SD 2.2 的迁移”是同一个缺口，符合[第八节](fs-final.md#restart)“多客户端成为实际研究需求”的触发条件。是否恢复由 FS 决定，本阶段不修改 SD 2.2。

给 FS 的最小说明：`RefuseTwo.refused_by_origin` 的上游连接上有两个请求，借出记录是 `[(0, 0); (1, 0)]`。取客户端 1 的一侧作为唯一的客户端连接时，第一个请求替客户端 0 的第 0 个请求发出，接口中没有对应的值。单独看客户端 1 时，共享连接上的第一个请求仍然必须保留。

**候选方案，是否足够由 FS 判断。** 把“替谁发送”的取值扩大到（客户端，请求）是合理的候选，本文没有证明它足够。还要核对：能否复用 `TRMany` 的扩展方式、各客户端自己的使用事实怎样保留、单客户端时是否与 SD 2.2 现有裁决一致、`Registers22`、提前转交与未定边界的对应是否仍然成立。评审意见是优先考虑 SD 2.2 的保守扩展，不启动 SD 2.3。

<a id="open"></a>
### 登记的义务

正式条目在[目标登记](research-goals.md#obligations)。

| 义务 | 内容 | 性质 |
| --- | --- | --- |
| DELTA-O65 | 由严格客户端推出 `No_nine` 与 `Passable`，以及源站当前的请求不是 HTTP/0.9 形式，使 `or_refusal_of` 只剩配置前提 | 证明，P1 |
| DELTA-O66-A | 多客户端的事实能否由 SD 2.2 的组合接口承载 | 接口维护，P0，FS 负责 |
| DELTA-O66-B | 所有拒绝执行满足完整的 `Registers22` 对应，以及其余各接口的一般对应 | 证明，P1，DELTA 负责，依赖 O66-A |
| DELTA-O67 | 源站拒绝之后，代理从不把这条连接放回连接池 | 证明，P1 |
| DELTA-O68 | HTTP/0.9 形式的请求在多客户端联合执行中是否可达 | 待核对，随 D2 的任意输入建模处理 |

下一位承接者：DELTA-O65、O67 由 DELTA 承接；DELTA-O66-A 由 FS 承接，不阻塞 D1-B；DELTA-O68 由 D2 承接。D1 余下的分块上游请求由 D1-B 承接。

仍不在模型内：任意字节的客户端（DELTA-O61）、分块的上游请求（DELTA-O52 的剩余部分）、C 程序与函数模型的对应（IV-O606，暂停）。

## 八、四个基本问题

1. **新的安全知识。** 连接池被多个客户端共享时，拒绝不会抹掉事务身份：实现自己的借出记录加上各方读完的请求数，足以确定错误页回答谁、由谁产生。只看错误页的内容做不到，两个实例中的错误页状态码相同。源站拒绝共享连接上的请求时，被拒绝的是为哪个客户端发出的请求，可以在拒绝的那一刻就确定，不必等到代理转发。
2. **适用范围。** nginx 1.31.10 作代理与源站，[DELTA-I](delta-i.md) 的最小角色配置，HTTP/1.1，配置了 `upstream` 连接缓存，客户端数量与上游连接数量没有上限，客户端按严格文法发请求。
3. **证明与依据。** 列出定理名的结论由 Rocq 证明。拒绝的规则、上限、错误页文本、`Alone`、函数模型与 C 程序的对应，来自源码阅读。没有做实验。
4. **哪些假设可能改变结论。** `Alone` 若不成立，一条连接可能在使用中被替别人取用，归属的结论不再有依据。C 程序若有模型之外的取材，逐字节来源对它不成立。`No_nine`、`Passable` 或“源站当前的请求不是 HTTP/0.9 形式”若不成立，只影响“源站拒绝的是谁的请求”，不影响代理自产与转发的区分。

## 九、评审问题

| 问题 | 回答 |
| --- | --- |
| 新增了哪些真实行为 | 多客户端共享连接池时：代理拒绝、源站拒绝、拒绝后的丢弃与关闭、HTTP/0.9 形式 |
| 源码依据是否充分 | 沿用已评审的规则，没有新增程序行为的假设。依据的强弱逐条不同，见第三节 |
| 能否独立地与其他角色组合 | 代理一层（`PoolRefuse`）不提源站；源站使用独立的 `NgxRefuse.wide`；两者只在 `RefuseWorld` 中通过字节相连。`or_refusal_of` 是 nginx 接 nginx 的结论 |
| 同一执行与它的前缀能否恢复事实 | 能，见第五节 |
| 目标域还缺什么 | 上一节末尾的各项，以及 SD 2.2 的多客户端接口 |

总裁决不变：[SK-Q3、SK-Q4](research-goals.md#verdicts) 的 `BL-NGX-NGX/1` 仍为 OPEN。本阶段关闭 DELTA-O52 中“拒绝请求纳入多客户端执行”的语义部分。拒绝执行没有失步、没有跨客户端错误交付，都还没有在 SD 2.2 下证明。

## 十、文件与复核

| 文件 | 内容 |
| --- | --- |
| `implementations/pair/PoolRefuse.v` | 共享连接池的代理，可以拒绝请求 |
| `implementations/pair/RefuseWorld.v` | 多个客户端、代理与多个源站的执行；拒绝、身份、产生者、前缀 |
| `implementations/pair/RefuseFacts.v` | 每个事务的状态；每个字节的来源 |
| `implementations/pair/RefuseLong.v` | 长请求的两个计算 |
| `implementations/pair/RefuseTwo.v` | 两个实例 |

复核：`bash scripts/check-iv-pair.sh`（新增两项独立性检查）、`bash scripts/check-iv-whole.sh`、`python3 scripts/check-readme-theorems.py`。实际结果与未跑的项目写在 PR 中，以同一提交的 GitHub 完整检查为准。
