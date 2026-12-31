# IV-XXIV：两个 nginx 的拒绝执行迁移到 SD 2.1（评审编号 IV-XX-C）

**裁决：A，限函数模型层**（2026-12-31）。登记层先按 B 通过；真实来源的补证 IV-F609、IV-F610、IV-F611 证明后关闭，见[下文](#open)，本阶段由 B 升为 A。C 程序一层仍由 IV-O606 承接；评审不要求继续做错误页对应的 C 级证明。

> 在指定配置、严格客户端和当前 HTTP/1.1 函数模型执行域内，即使 nginx 代理与 nginx 源站均允许拒绝请求，满足连接保持条件的历史在任意时刻都对应 SD 2.1 的一个 `TRLink.JRun` 执行；它登记齐全，实际取材都在登记之内，既没有 SD 2.1 失步，也没有实际来源上的失步（`¬Real_desync`）。

[IV-XIX](iv-xix.md) 的 SD 2.0 结论没有改动，也没有用到本阶段的任何结果，继续作为独立的对照。

**编号。** PR 1072 的评审把这项工作编为 IV-XX-C，PR 1075 的评审称为“IV-XXIII：拒绝执行迁移到 SD 2.1”。两者都指本报告，编号沿用 IV-XXIV。

**依赖的接口。** 使用 SD 2.1 在 HTTP/1.1 上的正式扩展接口 `TRPart1.part_side`，因为错误页可以在客户端读完之前就被使用。没有新增或修改任何安全定义。

## 一、四个问题

| 问题 | 回答 |
| --- | --- |
| 得到了什么安全知识 | 服务器可以在没有读完请求时就回答并停止读取，这不会造成响应错配。起作用的是两点：拒绝响应是最终响应并且是这条连接的最后一个；拒绝之后不再读取这条连接。这两点足够，没有证明它们必要。它是一条连接上的一般定理（`RefuseConn.conn_refused`），条件里没有 nginx 的规则 |
| 适用于什么 | nginx 1.31.10 作代理与源站，`docs/delta-i.md` 的最小角色配置；拒绝可以由任意一个 nginx、按任意一条规则、在请求的任何位置作出。客户端按 RFC 9112 生成请求、读取响应。不是任意输入，也不是真实默认部署 |
| 哪些是证明，哪些不是 | 函数模型上的全部结论是数学证明，不使用公理。模型与 C 程序的对应、拒绝规则与默认上限来自源码审查，是前提 |
| 没有证明的假设会不会改变结论 | 会改变结论的有：拒绝之后 nginx 不再把同一连接上的字节当作请求；错误页的长度与正文一致（`Paged`）；C 程序取材与模型的对应（IV-O606） |

<a id="review"></a>
### 与 PR 1075 评审六项要求的对应

| 要求 | 状态 | 依据与缺口 |
| --- | --- | --- |
| 1. 代理拒绝与源站拒绝接入 `TRPart1` | 已证 | `RefuseConn.conn_refused`、`RefuseNgx.near_run`；两种拒绝各有见证 |
| 2. 保留 IV-O608 的请求起点与响应归属证据 | 已证 | `both_link` 使用的事实就是 IV-XIX 的 `WideWhole.Both_all`，其中含两个服务器停在哪个请求起点的事实（`Stood_p`、`Stood_o`）。`WideWhole.both_looked`、`WideWhole.both_checked` 没有改动，它们是 SD 2.0 下的结论 |
| 3. 自产错误页与转发错误页的真实来源 | 已证 | 自产：错误页的每个字节都登记为没有上游来源，实际也没有取材于上游，一般定理（`RefuseTaken.own_page`）；错误页逐字节的值来源见[下文](#page)（`RefusePage.self_page`），产生它的那一步与上游连接无关（`RefusePage.self_step`）。转发：实际取材都在登记之内（`RefuseTaken.took_taken_b`），由源站为同一个请求生成（`RefuseTaken.both_registers`），并且落在源站同一条响应之内（`RefuseInstance.row_at_origin`）；由源站响应生成的响应，状态码第一位确实取自源站发来的字节（`RefuseTaken.passed_page`）。两种各有见证（`RefuseTakenWit`） |
| 4. 包含独立客户端的 `JRun` | 已证 | `RefuseNgx.both_link`，条件 `BDom` 与 `Kept_b` |
| 5. `Registers` 与 `¬Real_desync` | 已证 | `RefuseTaken.both_registers`，条件与 `both_link` 相同 |
| 6. 新旧 SD 版本的执行覆盖差异 | 已写明 | 见下表 |

| | SD 2.0（IV-XIX） | SD 2.1（本报告） | SD 2.1 的实际取材（IV-XXI） |
| --- | --- | --- | --- |
| 执行域 | `WideWhole.BDom` | `BDom`，另需 `Kept_b` | `Domain_w`，另需 `Kept` |
| 代理写给源站的请求是严格的（`OverNgx.Writes`，DELTA-O63） | 不需要 | 需要，含在 `Kept_b` 中 | 需要，含在 `Kept` 中 |
| 两个 nginx 的拒绝 | 包含 | 包含 | 不包含 |
| 不满足连接保持条件的历史 | 包含 | 没有结论 | 没有接到 `pledge1` 或 `TRPart1` |
| 结论 | 没有 `Desync_u` | 有 `JRun`，没有 `Link_desync`；满足 `Registers`，没有 `Real_desync` | 满足 `Registers`，没有 `Real_desync` |

**空的来源列表不能推出自产。** `both_link` 说：客户端使用的每个字节都有一份登记的来源列表，列表里的每个来源归属正确。列表可以是空的，那时后一句自动成立。仅凭这个结论，不能区分空列表表示代理自产，还是漏登了实际取材。`On_record` 也只说明每个字节都有列表，不说明列表完整。区分两者靠下面三项，它们都不以登记为依据。

<a id="open"></a>
### 真实来源的补证

| 编号 | 要求 | 状态 |
| --- | --- | --- |
| IV-F609 | 自产错误页的一般来源定理：对任意域内执行证明错误页的值从哪里来，区分固定文本、动态生成的字段与实际复制的数据；不能由登记列表为空推出 | 已证，关闭：`RefusePage.ann_text`、`self_step`、`self_page` |
| IV-F610 | 转发错误页的实际来源覆盖：复用 IV-XXI 的 `TakenFrom`、`SameHead`、`SameInstance`，证明实际取材包含于登记 | 已证，关闭：`RefuseTaken.took_taken_b`；`RefuseInstance.row_of`、`one_instance`、`row_at_origin` |
| IV-F611 | 组合定理：同一个执行上同时有 `JRun`、`Registers`、`¬Link_desync`、`¬Real_desync`，并保留代理拒绝与源站拒绝两个见证 | 已证，关闭：`RefuseTaken.both_registers`；`RefuseTakenWit.own_page_real`、`passed_page_real` |

<a id="page"></a>
### 自产错误页的值从哪里来（IV-F609）

| 种类 | 内容 | 值的来源 |
| --- | --- | --- |
| 固定文本 `Fixed` | `HTTP/1.1`、分隔符、换行、`Content-Length` 与 `Connection` 两个字段名，以及后者的值（两个固定词之一） | 每一页都相同 |
| 状态 `Status` | 状态码与原因短语 | 代理在这一步决定，状态码不小于 400 |
| 长度 `Counted` | `Content-Length` 的值 | 由正文算出 |
| 其他字段 `Field` | `Server`、`Date`、`Content-Type` 等，名与值 | 代理产生，模型允许任意合法取值 |
| 正文 `Body` | 错误页正文；HTTP/0.9 形式的回答全部是正文 | 代理产生，模型允许任意取值 |
| 复制的上游数据 | 没有 | 见下 |

去掉标记就是代理写出的文本（`ann_text`）。没有复制上游数据，依据是产生它的那一步，不是登记：把上游连接换成任何别的连接、连接上收到任何别的内容（只要代理正在使用的那条仍然存在），同一步仍然产生同一页（`Self` 的 `st_apart`）。对域内任意执行、代理自产的每一个响应都成立，包括拒绝请求、没有可用的上游连接、放弃一条上游连接三种情形。

这里没有证明错误页不含客户端请求的内容：`Field` 与 `Body` 的取值在模型里是任意的。

### 转发错误页的取材（IV-F610）

代理写给客户端的每个字节，只要实际取材于上游，就有以下事实：来源落在登记的那一条上游响应里（`row_of`）；同一个响应的头部与正文，不论在哪一步写出，都出自同一条（`one_instance`）；那一条就是源站在第一条上游连接上的一个响应，来源在它的文本范围之内，原样复制的字节等于源站在那个位置写出的字节（`row_at_origin`）。源站拒绝请求时，那一条就是源站的错误页。`TakenFrom.wrote` 与 `SameHead.wrote_row` 原样使用；新证明的是代理也可以拒绝时，来源记录在拒绝那一步和之后都保持不变。

## 二、规则 `refusing`

`TRPart1.part_side` 以服务器读取输入的规则为参数（`QARead.rule`）。以前的结论使用 `QARead.std`。`RefuseRun.refusing r` 在规则 `r` 之外多允许一件事：对正在读或正要读的请求，服务器可以停下来，记下一次拒绝，此后不再读取。拒绝用什么状态码、停在第几个字节都不限制。

规则只决定有哪些执行，不涉及什么是失步。它满足接口要求的条件（`RefuseRun.refusing_solid`），所以 SD 2.1 对任意这类规则的定理都适用。每条连接按自己有没有拒绝选用规则（`RefuseNgx.rule_b`）：没有拒绝的连接仍使用 `std`，与 [IV-XX](iv-xx.md) 相同。

## 三、结论

| 定理 | 内容 | 条件 |
| --- | --- | --- |
| `RefuseRun.sw_prun`、`RefuseRun.got_so`、`RefuseRun.sw_quiet` | 把“读完最后一个请求”换成“在中途拒绝它”，仍是接口的执行；此前的请求都读完了，被拒绝的只读了一部分；没有失步的仍没有失步 | 那是最后被读的请求，对它的响应是最终响应 |
| `RefuseConn.conn_refused` | 一条连接的事实里有一次拒绝时，它是 `TRPart1.PRun` 的执行 | `PairLined.Lined`、`ConnSide.Firm`、`PartConn.Seen_so`；除响应记录的格式外不提实现 |
| `RefuseTurn.near_turn` | nginx 在任意时刻：每个已读的请求都有结尾；回答过的请求都在已读之内，至多再多一个，那一个是被拒绝的，此后不再读取 | 域内 |
| `RefuseFirm.both_firm`、`RefuseSeen.near_seen` | 两条连接都满足一般定理的条件 | 域内 |
| `RefuseNgx.both_link` | 整条链路是一个 `TRLink.JRun`，登记齐全，没有 SD 2.1 失步，核心成立；客户端使用的每个字节都有登记，登记里的每个来源都由源站为同一个请求生成 | 域内；`RefuseNgx.Kept_b` |
| `RefuseNgx.both_verdicts` | SD 2.0 与 SD 2.1 的两个裁决并列给出，前者直接引用 IV-XIX | 同上 |
| `RefuseTaken.wide_all`、`RefuseTaken.wide_accounted` | 代理的每一步、写给客户端的每个字节都有取材说明，包括拒绝的那一步 | 历史属于两个 nginx 都可以拒绝的执行 |
| `RefuseTaken.took_taken_b` | 实际取材都在登记之内 | 同上 |
| `RefuseTaken.own_page` | 代理拒绝请求时，错误页的每个字节登记为没有来源，实际也没有来源 | 代理已经拒绝 |
| `RefuseTaken.passed_page` | 由源站响应生成的响应，状态码第一位取自源站发来的字节；例外是状态行在版本之后没有内容 | 响应登记为由源站响应生成 |
| `RefusePage.ann_text` | 代理自产响应的文本逐字节分为五种来源，去掉标记就是原文 | 无 |
| `RefusePage.self_step`、`RefusePage.self_page` | 自产响应在一步之内产生，与上游连接无关；它的每个字节登记与实际都没有来源 | 响应登记为代理自产 |
| `RefuseInstance.row_of`、`RefuseInstance.one_instance` | 实际取材落在登记的那一条上游响应里；同一个响应的头部与正文出自同一条 | 历史属于两个 nginx 都可以拒绝的执行 |
| `RefuseInstance.row_at_origin` | 那一条是源站的一个响应；原样复制的字节与源站写出的相同 | 域内 |
| `RefuseTaken.both_registers` | 登记满足 `TRLinkReal.Registers`，没有 `Real_desync`；客户端使用的每个字节，实际取材都由源站为同一个请求生成 | 与 `both_link` 相同 |

“域内”指 `WideWhole.BDom`，与 IV-XIX 相同。`Kept_b` 与 IV-XX 的 `Kept` 含义相同：连接再次使用时，前一次交换允许保持连接；最后一次交换没有要求，包括被拒绝的那一次。

## 四、见证

| 定理 | 执行 |
| --- | --- |
| `RefuseWit.proxy_refuses` | 代理拒绝客户端的请求。客户端连接的记录里有这次拒绝；客户端把错误页的每个字节都用于请求 0；这些字节登记的来源列表为空（不能由此推出自产，自产由 `RefusePage.self_page` 证明） |
| `RefuseWit.origin_refuses` | 源站没有读完就拒绝代理的请求。上游连接的记录里有这次拒绝；客户端把转发来的错误页的每个字节都用于请求 0；登记的来源都由源站为代理替同一个请求发出的上游请求生成，第一个字节确实登记了来源 |
| `RefuseTakenWit.own_page_real` | 代理拒绝。客户端使用错误页的每个字节，每个字节实际没有上游来源；满足 `Registers`，没有 `Real_desync` |
| `RefuseTakenWit.passed_page_real` | 源站拒绝。转发的错误页中，状态码第一位确实取自源站的字节，并且已经登记；满足 `Registers`，没有 `Real_desync` |

历史就是 IV-XIX 的两个见证，两者都满足 `both_link` 的全部条件。

<a id="rest"></a>
## 五、这个结论没有说什么

| 内容 | 说明 |
| --- | --- |
| 拒绝之前读了哪些字节 | 执行里记的是读了零个字节。nginx 的事实没有给出拒绝时读到了哪里，所以这一项只表示“没有登记读取”，不表示没有读过 |
| 请求什么时候到达 | 合成的执行里，请求的全文在拒绝之前就到达。它是满足因果条件的一个次序，不是实际的先后，见[下文](#order) |
| 不满足 `Kept_b` 的历史 | 仍有 IV-XIX 的 SD 2.0 结论，没有接到 SD 2.1 |
| 两个接口的双向等价 | 没有证明，与 IV-XX 相同 |
| 实际取材是什么意思 | 与 [IV-XXI](iv-xxi.md) 相同：由模型中产生字节的那一步定义，不是测量 C 程序得到的。自产错误页没有来源，依据是产生它的那一步与上游连接无关 |
| 自产错误页是否含有客户端请求的内容 | 没有证明，见[上文](#page) |
| 第一条以外的上游连接；发送任意字节的客户端（DELTA-O61，原 DELTA-O14 的客户端一侧）；分块、以关闭定界的响应、101 与隧道；多条客户端连接 | 与 IV-XIX、IV-XX 相同 |
| C 程序的请求对象、缓冲区与模型的对应 | IV-O606 |

### 各项证据的独立性

按 IV-F608 区分：

| 来源事实 | 当前证据 |
| --- | --- |
| 上游数据取材 | 登记取自模型每一步取走的内容，并证明满足 `PartLink.Rightly`（`RefuseNgx.both_rightly`）；实际取材另行定义，不使用登记（`RefuseTaken.real_took_b`），再证明在登记之内 |
| 请求转发身份 | 从代理的状态提取（`RefuseNgx.sent_b`、`RefuseTaken.real_sent_b`），并证明正确 |
| 两侧的生成与使用事实 | 来自构造的执行，与历史所见一致；没有另一套独立的提取 |
| C 程序中的真实数据依赖 | 尚未完成（IV-O606） |

<a id="order"></a>
### 联合执行与实际时间次序

与 [IV-XX](iv-xx.md#order)（IV-F607）相同，构造的 `JRun` 满足因果约束，但可以重新排列两条连接之间的事件。三件事要分开：

| 事项 | 状态 |
| --- | --- |
| 任意给定历史，在每个时刻都存在一个对应的联合执行 | 已证（`RefuseNgx.both_link`） |
| 历史延长时，原有的联合执行能够原地延伸 | 没有证明。不同时刻的执行是分别构造的，不能引用 IV-XII 的逐步延伸结论 |
| 联合执行保持程序实际事件的全部先后次序 | 没有证明，也不声称 |

## 六、怎样证明

1. **假定读完**。给历史的事实补上一项：被拒绝的请求，服务器也知道它在哪里结束（`RefuseConn.Held_for`）。补上以后仍满足原来的条件，于是 IV-XX 的定理给出一个执行，其中这个请求被读完并得到同一个响应。
2. **换成拒绝**。把这个执行里“读完它”的那一个事件换成拒绝。因为之后没有再读取，对它的响应又是最终响应，换过以后仍是执行（`RefuseRun.sw_run`）；补上的那一项也随之消失。写出、请求与使用的内容都没有变，所以仍与历史一致。
3. **nginx 满足条件**。`RefuseTurn`、`RefuseFirm`、`RefuseSeen` 由代理与源站的执行证明两条连接的事实。代理也可以拒绝时，使用 IV-XIX 的“旁边的执行”（`WideTwin.twins`）。
4. **合成**。用 IV-XX 的 `PartLink` 把两条连接合成一个 `JRun`。代理的登记正确是证明的（`RefuseNgx.both_rightly`），不是前提。
5. **实际取材**。没有拒绝的步骤沿用 IV-XXI 的 `TakenFrom.wrote`，不使用登记。代理拒绝时，新增的字节只有错误页，上游连接在这一步没有变化；此后不再向客户端写新的内容。于是每个字节的取材都落在产生它的那一步，与登记的时刻相同。
6. **自产错误页**。对代理的每一种步骤，证明新出现的自产响应只由代理自己的状态决定，再沿执行传到以后的每个时刻。
7. **同一条响应**。把 IV-XXI 中头部与正文出自同一条响应的证明，推过拒绝那一步以及之后的步骤，再用两端对响应位置的一致认识，对应到源站写出的那个响应。

## 七、任务与文件

| 任务 | 文件 | 内容 |
| --- | --- | --- |
| IV1368–IV1370 | `RefuseRun.v` | 规则 `refusing`，把读完换成拒绝 |
| IV1371–IV1372 | `RefuseConn.v` | 含一次拒绝的连接，一般定理 |
| IV1373 | `RefuseTurn.v` | nginx 在任意时刻读了、答了哪些请求 |
| IV1374 | `RefuseFirm.v` | 两端对请求边界一致 |
| IV1375 | `RefuseSeen.v` | 两条连接满足一般定理的条件 |
| IV1376–IV1378 | `RefuseNgx.v` | nginx + nginx |
| IV1379–IV1380 | `RefuseWit.v` | 两个见证 |
| IV1381–IV1387 | `RefuseTaken.v` | 实际取材、`Registers` 与 `¬Real_desync` |
| IV1388–IV1389 | `RefuseTakenWit.v` | 两种错误页实际取材的见证 |
| IV1390–IV1392 | `RefusePage.v` | 自产错误页的值来源（IV-F609） |
| IV1393–IV1395 | `RefuseInstance.v` | 实际取材落在源站同一条响应之内（IV-F610） |

文件都在 `implementations/pair/`，由 `scripts/check-iv-pair.sh` 检查。`PartRun.v`、`PartConn.v` 与 `implementations/models/joint/RefusedRun.v` 的几条引理多给出一些内容，原有的结论没有变。
