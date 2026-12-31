# IV-XVI：nginx 接 nginx 迁移到 SD 2.1（IV-O604）

**裁决：B，SD 2.1 接口的对应尚未完成。** 正式结论的写法是：

> nginx + nginx 在指定函数模型及执行域内，依据 `ConnSide.conn_side` 提取的通信事实，满足 SD 2.1 的无失步性质。

目前不能宣称已经完成 SD 2.1 正式接口的全面迁移。HTTP/1.1 的正式接口是 `TRLinks.pledge1`，它与 `ConnSide.conn_side` 的裁决，在交换满足 [`Closed_out` 完成条件](iv-xviii.md#closed-out)的连接上由 [IV-XVIII](iv-xviii.md) 证明一致；任意时刻的执行由 [IV-XX](iv-xx.md) 接到正式接口，条件是 `PartWhole.Kept`（IV-O605 已在限定范围内关闭，见[第四节](#pledge1)）。本报告与入口文档中其他地方说到的 SD 2.1 结论，都按上面这句话理解。

客户端、nginx 代理、nginx 源站的历史在函数模型上转换成 SD 2.1 的联合执行 `TRLink.JRun`，在每个时刻判断（`WholeLinks.whole_sd21`），来源登记齐全、指向正确的请求（`WholeLinks.whole_source`）。

**来源真实性在函数模型的步骤级成立，IV-O604 在这个范围内关闭。** 登记取自模型每一步实际做了什么：代理从哪条上游连接的缓冲区取走了哪些字节，哪个处理程序正在运行。登记正确是定理，不是执行的条件。两项限制：

1. 同一步生成的输出共用一个取材列表，没有逐字节证明精确的数据依赖。
2. 较早步骤已经进入缓冲区的数据可能不在当前的取材列表中，空列表不能单独证明响应为自产。

模型的步骤与 C 程序的对应仍是前提（IV-O606），列在第六节。

`WholeSafe.whole_safe` 不变，继续是 SD 2.0 的裁决。这里是另外命名的结论，两者互不替代。

## 一、结论

| 定理 | 内容 |
| --- | --- |
| `WholeLinks.whole_run` | 带登记的历史是 `TRLink.JRun` 的执行。观察的上游连接数 `N` 任意，至少一条 |
| `WholeLinks.whole_record` | 每个写出的八位组、每个发起的上游请求都有登记（`TRLink.On_record`） |
| `WholeLinks.whole_sd21` | 在历史的每个时刻，都没有 `TRLink.Link_desync`，连接取 `ConnSide.conn_side` |
| `WholeLinks.whole_core21` | 五项冻结核心在每个时刻成立 |
| `WholeLinks.whole_source` | 客户端用于第 `i` 个请求的每个八位组都有取材列表，其中每一个八位组都由源站为代理代表第 `i` 个请求发出的上游请求生成。列表不为空的八位组都属于登记为转发的响应（`ConnDrawn.step_drawn`） |
| `WholeLinks.source_first` | 转发的响应，第一个八位组的取材列表不为空，且取自登记的那条上游连接 |
| `JobNo.job_answer`、`JobNo.job_sent` | 响应与上游请求上记下的编号，等于处理程序已启动的次数减一。这个次数沿历史另外数出，不读编号、请求列表与响应 |

适用域是 `ClientRun.Domain_w`，前提与 [`iv-xv.md`](iv-xv.md) 第一节相同，没有增加。历史任意长，包括尚未完成、中止与放弃的交换。

## 二、转换

`TRLink.JRun` 的一个事件属于一条连接，并可附带登记。这里把每个时刻展开成各条上游连接的一个事件，再加下游连接的一个事件（`LinkRun.moment`）：

| SD 2.1 要的 | 从哪里来 | 位置 |
| --- | --- | --- |
| 一条连接的事件 | 连接的名字与实现当时的状态 | `ConnRun.conn_engine` |
| 什么算一条连接的执行 | 实现的步骤：起点、逐步、处于域内。不包含任何关于来源正确的条件 | `ConnRun.Goes_on` |
| 消息边界、读取、完整性 | 同一条连接的通信事实 `CommFacts.cfact` | `ConnSide.Conn_facts` |
| 八位组为哪个请求生成 | 写出时处理的请求（`Answer`） | `ConnSide.Made_c` |
| 八位组用于哪个请求 | 客户端自己的计数（`Paired`）；上游连接上是代理的计数 | `ConnSide.Used_c` |
| 代理的取材（`Rec_of`） | 这一步从各上游缓冲区取走的全部八位组 | `ConnDrawn.drawn`、`WholeLinks.taken_w` |
| 上游请求代表谁（`Sent_as`） | 建立上游请求时处理的客户端请求 | `WholeLinks.sent_w` |

`TRLink.Lawful` 要求的各项都已证明（`ConnRun.conn_lawful`、`WholeConn.front_lawful`、`WholeConn.rear_lawful`），所以 SD 2.1 的一般定理可以直接使用。`TRLinkDuty` 的三组义务对应如下：

| 义务 | 依据 |
| --- | --- |
| `du_wire`，每条连接自己没有失步 | `ConnRun.engine_quiet`，来自 `WholeLined.whole_lined` |
| `du_used`，用到的八位组是为所用的请求生成的 | `ConnSide.conn_right` |
| `du_drawn`，取材属于同一请求 | `ConnDrawn.step_drawn` 与 `WholeLinks.whole_chained` |

`LinkRun` 与 `ConnRun` 不提任何实现。另一个组合给出 `cfact` 的历史，并证明 `PairLined.Lined`、`ConnSide.Firm`、`LinkRun.Possible` 与 `LinkRun.Chained`，就能使用同样的定理。

### 授权与流关联

- 没有缓存，也没有共享获取，所以不使用授权 `May`。按没有授权判断是最严格的情形。
- HTTP/1.1 的连接没有流身份，“流属于另一请求”（`TRMade2.Crossed`）在这里没有对应。

## 三、来源登记为什么不是假设

登记可以写错，写错就会被判出。有三点保证它不是循环论证：

1. **取材只看缓冲区。** `drawn p p'` 比较代理一步前后各上游缓冲区已取走的位置，不看当前请求，不看响应的编号，也不看结论。取走的字节属于同一条响应，而且这条响应属于同一个请求，是 `step_drawn` 证明的。
2. **编号有独立的核对。** `JobNo.jobs` 只数处理程序启动了几次。模型记下的“为第几个请求而作”与它相等，所以编号不只是当前位置的名字。这回答了 [`iv-xv.md`](iv-xv.md#o604) 第 1 点的一部分：在一步之内为另一请求写出内容仍不在模型的步骤中，但可以说明写出发生在哪一次处理里。
3. **错误的登记也是执行。** `LinkWit.link_wrong`：同一段历史、每条连接的事件完全相同，只把第二条响应的取材登记成第一条响应的字节。它仍满足 `JRun` 与 `On_record`，但被判为失步；正确登记时没有失步。

`LinkWit.link_two` 说明结论不空：两次交换的历史中，客户端把第二条响应的第一个八位组用于第二个请求，它的取材列表不为空，且来自为第二个请求发出的上游请求。

<a id="pledge1"></a>
## 四、为什么没有使用 `TRLinks.pledge1`

SD 2.1 的裁决要求 HTTP/1.1 的正式结论统一通过 `TRLinks.pledge1`（SD21-F03）。`pledge1` 的执行建立在 `TRMade1.RRun` 上，其中响应的全文在第一个字节写出之前就已确定。nginx 边接收边转发，上游还可能中途关闭：写出响应头部时，后面有什么、会不会完整，都还没有定。所以这里的历史不能都写成 `pledge1` 的执行，只能对已写完的历史事后构造。

这里另给了连接 `ConnSide.conn_side`，同样满足 `TRLink.Lawful`。`pledge1` 被指定的理由是不漏判“服务器还在等待，但必然取走多少已经确定”的情形。这一点由下面的定理保证：

- `Decided` 事实在服务器确定结尾时就进入事实与行为，不等字节到达（`ConnSide.CF_bound`、`CD_bound`）；
- `ConnRun.bound_settled`：确定之后，执行无论怎样继续，这个请求只会按这个结尾完整读走，或者没有读走，不会出现另一个结尾。这是 `TRPledge.Pledged` 中“只有一个结尾”的要求；
- `WholeConn.firm_down`、`WholeConn.firm_up`：代理与源站确定的结尾，就是写方那条请求的结尾。

**本阶段没有证明的**：响应都已写完时，`conn_side` 与 `TRLinks.pledge1` 给出同样的裁决。登记为 IV-O605，已由 [IV-XVIII](iv-xviii.md) 完成这一步；还没有写完的执行由 [IV-XX](iv-xx.md) 接到正式接口，IV-O605 已在[限定范围](iv-xx.md#o605)内关闭。用户的裁决原则上允许 `conn_side` 作为流式执行的专用接口；本阶段自己的结论只登记为这个接口上的 SD 2.1 结论，不能写作“通过 `pledge1` 得到”，也不能写作已与 `pledge1` 统一。它用的失步定义 `TRLink.Link_desync` 与五项核心是 SD 2.1 冻结的，没有修改。

`Pledged` 还要求这个结尾对任何客户端都成立，并且确实存在读完的继续执行。`bound_settled` 对同一执行域内的所有继续执行成立，没有证明这两项。

## 五、响应随时间增长

一条响应先是未完，后来写完或者中止。`ConnSide.conn_grows` 证明较早时刻说过的事实与行为以后仍然在：写完之后，“到第 `n` 个字节为止、还没有完”的那条事实也保留。`whole_sd21` 对每个时刻成立，不只对最后的时刻。

## 六、仍是前提的

| 内容 | 说明 | 编号 |
| --- | --- | --- |
| C 程序写出响应时使用的请求对象，就是模型当时的请求 | 模型在一条连接上一个时刻只有一个请求对象，处理程序的一步就是它的一步。`JobNo` 核对的是模型内的编号，不涉及 C 程序的指针 | IV-O606 |
| 上游缓冲区只装有模型所记的字节 | 模型的缓冲区就是连接上收到的字节，取走多少由步骤给出。C 程序的缓冲区与它的对应由人工核对，没有证明 | IV-O606 |
| 源站的应用为请求生成了正确的内容 | 不在 HTTP 层。源站可以写出任何格式正确的响应 | — |
| 两个 nginx 的函数合同、`Host` 非空、100 的条件 | 与 IV-XV 相同 | — |

IV-O606 是从函数模型走到完整 C 程序的义务，优先级 P2，保留 OPEN。已有的局部证明见[第十节](#o606)，它们没有消去上表中的任何一项前提，证明完成之前表中标为 IV-O606 的两项仍是前提。IV-O604 按模型层的成果验收，结论中保留这项程序对应假设。假设的只是程序按模型所写的机制运行，响应归属正确是从机制证明的，没有被假设。范围限于与事务来源真实性直接相关的 C 程序行为。目前暂停推进，满足[重启条件](#o606-restart)之一时再恢复。

### 取材列表的精度

- 列表以代理的一步为单位：同一步写出的八位组共用一个列表，即这一步取走的全部上游字节。它没有把每个输出字节对应到恰好一个输入字节。整个列表都证明属于同一条响应，所以不影响归属。
- 列表只含当时这一步取走的字节。写出的八位组若依据较早一步已取走的内容，那些较早的字节不在它的列表中。没有取走字节时列表为空，与自产内容相同，所以**空列表不能单独说明内容是自产的**；是否自产由 `SelfMade` 与 `Source` 区分（`WholeBound.whole_apart`）。转发响应的第一个八位组一定有不空的列表（`source_first`）；在本执行域内，转发响应任何新增的八位组也是如此（`Forward.domain_nonempty`，[第十节](#o606)）。
- 逐字节的实际来源由 [IV-XXI](iv-xxi.md) 另行定义，并证明都在这个列表里：较早一步读入缓冲区的字节在写出的那一步才算取走，所以不会漏；较早一步取走的只有头部与分块长度行，它们不是正文字节值的来源。

## 七、范围

- 只在函数模型上成立，一个客户端、一条客户端连接、一个代理（IV-O601）；
- 拒绝之后的错误响应不在域内。上游一侧的 SD 2.0 判定见 [`iv-xvii.md`](iv-xvii.md)，没有迁移到 SD 2.1；
- 不含任意字节的客户端（DELTA-O61（原 DELTA-O14 的客户端一侧））、分块、以关闭定界的响应、101 与隧道；
- HAProxy 接 nginx 没有迁移到 SD 2.1。

## 八、遗留项

| 编号 | 内容 | 状态 |
| --- | --- | --- |
| IV-O604 | nginx 接 nginx 迁移到 SD 2.1，验证来源真实性 | 按模型层成果验收：在函数模型的步骤级来源真实性范围内关闭，两项限制见报告开头；保留程序对应假设；接口对应由 IV-O605 承接，C 程序一层由 IV-O606 承接 |
| IV-O605 | `ConnSide.conn_side` 上的结论接入 HTTP/1.1 的正式接口 | **关闭**（2026-12-31），限当前 nginx + nginx 函数模型执行域内的正式接口接入义务：交换满足 [`Closed_out` 完成条件](iv-xviii.md#closed-out)的连接由 [IV-XVIII](iv-xviii.md) 证明双向裁决等价，流式执行由 [IV-XX](iv-xx.md) 证明可在正式接口上表达并保持安全结论。任意流式执行（包括失步执行）的双向等价不是关闭条件，见 [IV-XX](iv-xx.md#o605) |
| IV-O606 | 请求对象与上游缓冲区从模型到 C 程序的对应 | OPEN，P2，暂停。已有局部证明，组合对应没有证明，见[第十节](#o606)；完成之前仍是前提；[重启条件](#o606-restart) |

## 九、任务与文件

| 任务 | 文件 | 内容 |
| --- | --- | --- |
| IV1245–IV1246 | `ConnSide.v` | 一条连接的事实、来源与使用；条件与增长 |
| IV1247–IV1248 | `ConnRun.v` | 连接的种类，满足 `TRLink.Lawful`；确定的结尾不再改变 |
| IV1249 | `ConnDrawn.v` | 每一步从上游缓冲区取走的八位组 |
| IV1250 | `FrontEnd.v` | 代理确定的结尾就是客户端请求的结尾 |
| IV1251–IV1252 | `WholeConn.v` | 客户端连接与上游连接满足条件 |
| IV1253–IV1254 | `LinkRun.v` | 各条连接合成 `JRun`；没有失步，来源正确；不提实现 |
| IV1255–IV1257 | `WholeLinks.v` | nginx 接 nginx 在 `conn_side` 接口上的 SD 2.1 结论 |
| IV1258–IV1259 | `JobNo.v` | 编号与处理程序启动次数一致 |
| IV1260–IV1261 | `LinkWit.v` | 正常执行与错误登记的见证 |

文件都在 `implementations/pair/`。`scripts/check-iv-pair.sh` 检查所有结果封闭，没有 `Admitted`，没有公理；`LinkRun` 不使用实现模型的常量，处理次数的定义不使用客户端的常量，结论不使用 HAProxy 的常量。

<a id="o606"></a>
## 十、IV-O606 的局部证明

这些结果收在这里，供以后恢复 IV-O606 时使用。它们之间没有连成 C 程序与模型的对应，不能据此关闭 IV-O606，也没有改变本报告的结论与前提。

| 层次 | 定理 | 已证明 | 没有证明 |
| --- | --- | --- | --- |
| 函数模型 | `Forward.domain_nonempty` | 在 `Domain`、两个函数合同、`Host` 非空与 100 的条件下，代理的一步为登记为转发的响应新增八位组时，这一步的取材列表不为空 | 逐字节的数据依赖，以及列表之外的控制依赖；从整段历史找回这一步的包装定理 |
| C，请求创建 | `InitRun.alloc_runs_identity`、`CreateRun.create_request_identity` | `ngx_http_create_request` 返回时，结果是 `NULL`，或一个 `connection` 为传入的连接、`main` 为自身的请求。内层的 `ngx_http_alloc_request` 返回时，`pool` 字段是分配器合同意义下一个在用的内存池；外层的定理只说这个字段读得出一个值。前提与 `CreateRun.create_request_init` 相同，包括分配器合同 | 请求就是从 `pool` 所指的内存池分配的；返回之后这些关联仍然保持；分配代次的唯一性；释放、重试与连接复用 |
| C，输出链 | `ChainFrame.chain_call_prefix`、`RecycleFrame.recycle_call_prefix` | 从调用入口起，`ngx_chain_update_sent` 与 `ngx_chain_update_chains` 的任意有限执行前缀都不改写调用者指定的保护区间。链、缓冲区的布局与分离是前提 | 保护区间就是尚未发送的字节；游标推进量与返回值；实际的 `recv` 与 `send` |
| 抽象借用模型 | `Loan.delivered`、`Loan.Busy.recv_legal` | 待发的地址不被改写时，发出的每个位置与入队时的值和来源相同 | C 执行满足这个模型的条件 |

<a id="o606-restart"></a>
**重启条件。** IV-O606 暂停。出现以下任何一种情况时恢复，并且只恢复与该情况有关的机制的证明：

1. 某项重要的安全结论高度依赖一个有争议的 C 程序行为，源码审查不足以确认。
2. 发现差分模型与实际程序的行为不一致，需要确定形式化结论的适用边界。
3. 项目准备把某项模型层的条件安全结论提升为源码级的安全保证。

完整关闭 IV-O606 要补的是三件事：请求的分配代次、上游 attempt 与回调之间的身份不变量；活动链覆盖实际待发字节，并由真实的 C 操作保持；C 执行前缀与模型执行的模拟，区分已承诺的输出与实际发送。细目与验收标准见[研究笔记](../experiments/iv-o606/README.md)。

请求创建一行由 `nginx-vst` 在合入后的 main 上构建，函数模型与借用模型由 `scripts/check-iv-pair.sh` 与 `scripts/check-iv-loans.sh` 检查。输出链一行不在 CI 中，用 `experiments/iv-o606/c-proof/check.sh` 手动复核。
