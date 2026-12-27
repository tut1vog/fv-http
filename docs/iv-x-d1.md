# IV-X-D1：请求与响应执行的实现对应（IV661–IV690）

> 在 nginx 1.31.10 与 HAProxy 3.5.0 的函数模型上，IV-O390、IV-O393 与 IV-O401b 三条**编号对应**不再是 HCC v1 主定理的前提。它们换成三条关于**当前对象与当前指针**的步骤前提：IV-O408、IV-O409、IV-O410。

- **建议取结果 B。** 按字面，三条都离开了主定理的前提；但取代它们的仍是由源码阅读得到的步骤，没有 C 合同，所以不取结果 A。
- **流对象与响应通道不携带请求来源编号。** 步骤只说“这条连接当前指向的对象”。读取步骤通过前端的解析进度取得当前请求的记录，这是按进度消费已有的记录，不是跨组件的来源编号。两侧请求与响应的编号对应由执行中的生命周期数出来，是定理的结论。
- **不是** C 程序的证明，也不是内存安全证明。

新文件在 `implementations/lifecycle/`：`NgxJoint.v`（nginx 的一次共同执行）、`HapPtr.v`（HAProxy 的指针模型）、`HccJoint.v`（合成与判定）、`HccJointWit.v`（HEAD 与 POST 的双向见证）。

## 验收问题

1. **消除了哪些尚未证明的假设？** IV-O390、IV-O393、IV-O401b 不再是主定理 `HccJoint.joint_observed` 的前提。它们分别由 `HapPtr.ptr_bound`、`HapPtr.ptr_relayed` 与 `NgxJoint.control` 推出。
2. **哪些新定理可以直接引用？** 见[引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** 见 [IV689](#iv689)。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** RFC 9112 §9.3.2：服务器必须按收到请求的次序发送对应的响应。这条义务先前已在带编号的模型上证明，前提是请求与响应对象的编号一致。本轮没有扩大它的范围，仍是两个请求；变化是编号一致改由对象的生命周期推出。

<a id="iv661"></a>
## IV661：起点

IV-X-C3 的结论是 `ImplExec(t) ∧ Domain(t) ∧ P1…P7 ∧ P9 ∧ P10 ∧ P11 ⟹ HCCv1.Safe(α t)`，其中 P10 是 IV-O406，P11 是 IV-O407（[`iv-x-c3.md`](iv-x-c3.md)）。执行域不变：一条客户端连接，一条后端连接，两个请求，HTTP/1.1，定长的单个最终响应，没有重试。HCC v1、HF、HS 与 SD-II 的定义没有改动，没有引入新的 Profile。

<a id="iv662"></a>
## IV662–IV669：nginx

**问题：请求解析的执行与响应控制的执行，能否作为同一个程序执行的两个投影？** 在函数模型上可以。

两套模型原来只以编号相连。它们共同的实现字段是（IV663）：

| 字段 | 请求执行 `IVNgxCaller` | 响应控制 `NgxClose` | 源码 |
| --- | --- | --- | --- |
| 请求对象 | `start_in … c_ph`，一次一个 | `n_obj` | `c->data`：`ngx_http_create_request`（545 行）建立，`ngx_http_set_keepalive`（3352 行）释放 |
| 进入处理器 | `SClose` | `NHand` | `ngx_http_handler` |
| `r->keepalive` | `rq_keep`，由 `SClose` 赋值 | 控制位 `k` | `ngx_http_core_module.c` 859–867 行 |
| 正文结束 | 阶段 `PEnd (EAcc …)` | `n_left` | 读取正文的结束 |
| 剩余字节 | `SE.kept` 的交接记录 | 无 | `ngx_http_set_keepalive` 的 `b->pos`、`b->last` |

缺少的是把两边放在一起的状态，所以建立了最小的共同执行 `NgxJoint.jrun`。它一次至多有一个请求对象，对象有地址、请求字段与响应字段。每个事件一条步骤：

| 步骤 | 内容 | 两个投影 |
| --- | --- | --- |
| `JNew` | 新对象，地址任取；从连接的起点开始，或从上一次交接留下的字节开始 | 新的一轮请求；`NNew` |
| `JReq` | 调用者在当前对象上走一步 | 请求执行的一步 |
| `JHand` | `ngx_http_handler`：同一个答案既是请求字段 `rq_keep`，也决定控制位 | `SClose`；`NHand` |
| `JBody` | 当前对象的请求被接受 | `EAcc`；`NBody` |
| `JHead` | 处理器为**当前对象保存的值**生成响应 | `NHead` |
| `JPass`、`JSend`、`JDrop`、`JClose` | 输出、清除控制位、结束 | 响应控制的步骤 |
| `JKeep` | `ngx_http_set_keepalive` 释放当前对象，留下交接记录 | 两次请求之间；`NKeep` |

**没有假设两个列表的第 `i` 项属于同一个对象（IV665、IV668）。** `JHead` 只有当前对象，没有序号，也不查找匹配的请求。`j_lives` 记录每个对象的生命周期，序号是它的长度。

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| IV664、IV665 | 每个生命周期是调用者的一次被接受的执行；除第一个外，都从前一个交接的字节开始 | `NgxJoint.requests` |
| IV666 | 对象放在任何地址，包括全部放在同一个地址，执行与生命周期都不变。地址不能充当身份 | `NgxJoint.any_place` |
| IV667、IV668 | 响应部分是 `NgxClose.crun` 的执行，第 `i` 个对象回答的是第 `i` 个生命周期保存的值 | `NgxJoint.control` |
| IV669 | 两个生命周期是 `NgxTwo` 的一次执行，`TwoExec`、`TwoRepr` 与 `Continuous` 都成立。因此 `NgxRespGen.gen_source` 与 `NgxServed.served_made` 直接适用 | `NgxJoint.two_exec` |
| 反方向 | 满足下列条件的 `NgxTwo` 执行是一次有两个生命周期的共同执行，两个生命周期的起点与终点就是原执行的 `e_s1`、`e_s2`，见下文 | `NgxJoint.all_lives_of`、`NgxJoint.all_lives` |

**反方向的条件。** 除 `TwoExec`、`TwoRepr` 与 `Continuous` 外，还要求：两个接受状态都有请求值（`Held`）；两个响应都在模型的范围内（`nresp_ok`）；第一个响应保持连接；第二个响应的保持决定与 `r->keepalive` 一致；第二个请求经过处理器入口。没有丢失执行只对满足这些条件的执行成立。

**IV670：IV-O401b 的去向。** “第 `i` 个对象持有第 `i` 个被接受的请求”现在是定理。剩下的是 **IV-O410：C 代码处理一个请求与它的响应时，用的是连接上的同一个请求对象，步骤如上表。** 它不说明值是什么，也不说明次序。响应内容与控制步骤仍是 IV-O401a、IV-O401c。

<a id="iv671"></a>
## IV671–IV680：HAProxy

**程序指针、逻辑流身份与历史变量分开（IV672）。**

| 类别 | 原模型 `HapRelay.yst` | 新模型 `HapPtr.pst` |
| --- | --- | --- |
| 程序持有 | 流以永不重用的编号表示 | 堆上的地址，`p_wait`、`p_fcur`、`p_bcur` 三个指针，流对象中的请求与响应两个通道 |
| 逻辑身份 | `y_own` 中的位置 | 没有 |
| 历史 | 请求编号 `x_who`、响应编号、`y_att`、`y_rd`、`y_wr` | 这些都没有。后端连接 `p_back` 沿用原来的 `HapBack.bst`，其中仍有交给它的消息 `b_log` 与已发送的字节 `b_sent` |
| 按进度查询 | 同右 | `PRead` 经 `Taken_in` 用解析进度 `p_got` 查询前端请求记录 `ends` 的第 `p_got` 项 |

`scripts/check-iv-life.sh` 沿依赖检查的范围是：`HapPtr.pstep` 不使用 `HapRelay.yst`、`HapOrigin.xst` 的状态、步骤与字段，也不使用 `HapClose.hrun`；同一项检查在 `HapClose.hrun` 上能找到这些字段。它不检查 `HapBack.bst` 与 `Taken_in` 中的记录。

**实现责任的拆分（IV671）。**

| 前提 | 步骤 | 源码 |
| --- | --- | --- |
| **IV-O408 流对象** | `PRead`：读完一个请求，建立一个流，地址是空闲的，前端指向它。`PTake`：等待的流附着到后端连接，写出的是**这个流的请求通道**。`PAway`：不使用这条连接。`PFree`：没有指针引用时才释放 | `h1c_frt_stream_new`、`stream_new`（`stream.c` 396 行）、`h1c_bck_stream_new`；`stream_free`（669 行）先执行 `sc_destroy(s->scb)` 与 `sc_destroy(s->scf)`（824、825 行），再执行 `pool_free`（844 行） |
| **IV-O409 响应通道** | `PResp`：后端读出的响应写入**后端连接当前指向的流**的响应通道。`PPut`：前端写出**前端连接当前指向的流**的响应通道 | `h1_rcv_buf`、`h1_snd_buf`；`sc_ic` 与 `sc_oc`（`sc_strm.h` 56–69 行）对后端输入与前端输出都给出 `strm->res` |
| 不变 | `PBack`、`PNext` 的条件是 IV-O394、IV-O395；`PDown` 与 `PPut` 的模式是 IV-O407 | 见 IV-X-C1、IV-X-C3 |

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| IV673 至 IV676、IV688 | 每次指针执行都能补上编号，成为 `HapClose.hrun` 的执行；写出的位置与是否回传由程序自己的写出记录 `plog` 给出 | `HapPtr.simulated_log`、`HapPtr.simulated` |
| IV677 | 等待附着的流不是后端连接当前指向的流 | `HapPtr.apart` |
| IV677 反例 | 若允许在后端仍指向流时释放它，同一地址可以给下一个请求使用。此时后端连接指向第二个请求的流，而它正在处理的是第一个请求 | `HapPtr.stale` |
| IV678 | 后端连接上的消息依次是客户端请求的转发决定，编号严格递增，都已读完 | `HapPtr.ptr_bound` |
| IV679 | 每次回传沿着转发记录到达对应的请求 | `HapPtr.ptr_relayed` |

`stale` 是模型的性质：去掉释放约束后，`HapPtr.apart` 不再成立，所以这条约束是必要的。它不说明 HAProxy 有这样的执行。上表中 `stream_free` 先分离两侧再释放的次序，是 IV-O408 的源码依据；没有证明所有生命周期路径都遵守它。

**IV680：不可消除的部分。** IV-O390 的五条规则中，“消息与记录的绑定”“不重复”“编号”已由指针模型推出。仍然直接假设的是：

- 前端读下一个请求时，前一个流已经离开前端，也不再等待后端；
- 后端连接上没有其他来源的附着，也就是没有共享连接池；
- 已附着的流不会再次等待，也就是没有重试；
- 后端读出的响应写入它当前所指的流，前端从它当前所指的流读取。

最后一条没有进一步拆开：它就是 `sc_ic`、`sc_oc` 与两个 `h1s->sd` 指针的含义，需要 C 层的合同。

<a id="iv681"></a>
## IV681–IV686：合成

`HccJoint.Joint` 汇总一次执行的条件：客户端连接（与 `HapToNgx.Hops` 相同）、`HapPtr.plog`、两个方向的字节、`NgxJoint.jrun`，以及 nginx 在这次执行中接受了两个请求。它不含编号，不含响应来源，也不含 HCC v1 的任何一项。

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| IV681 至 IV684 | 由 `Joint` 得到 `Hops`、`hrun`、`Holds`、`crun` 与 `Ans`，也就是 IV-X-C3 主定理的全部实现条件 | `HccJoint.joined` |
| IV685 | HCC v1 观察按原来的映射构造，结束标志来自控制记录；这样的观察存在 | `HccJoint.joint_observed` |
| IV686 | 良构、一致；满足下面的条件时是 `Safe`，不满足时是 `Gap` | `HccJoint.joint_observed` |
| 合并陈述 | 全部响应都回传、请求都能识别时，存在这次执行的观察，判定为 `Safe`，遵守关闭的客户端恰好读到 HAProxy 写出的前 `c` 个位置。结论中保留 `Hops`、前端执行、nginx 收到的字节、后端连接状态、`n_wire`、写出记录与原执行的关系 | `HccJoint.joint_safe_bound`；`HccJoint.joint_safe` 是去掉这些关系的推论 |

`Safe` 的条件与 IV-X-C3 相同，没有增加，也没有减少：全部响应都是回传的，客户端的后续请求都能识别。第一项现在写成 `HccJoint.Full`，只看程序写出时通道中有没有响应，不看编号；`HccJoint.log_full` 证明它与原来的 `HccLife.All_relayed` 等价。

编号是存在量词给出的：定理说明存在一组与程序执行一致的编号，没有证明它唯一，也没有证明所有编号的判定相同。

**三种观察要分开。**

| 观察 | 本轮的结论 |
| --- | --- |
| 满足 `HccJoint.Observed` 的任意观察 | 条件性判定：对恢复出的那组编号，良构、一致，并按回传与可识别的条件给出 `Safe` 或 `Gap` |
| 为证明非空而构造的观察 | 存在。构造时上游写方的记录取两个消息，两个未完成读取都取 `None` |
| 真实程序当前状态的观察 | 没有结论。`Observed` 允许 `None`，也允许把已到达的全部后续字节记为读取；哪一个符合程序的状态，本轮没有回答 |

因此 `HccJoint.joint_safe` 是存在性结论，IV-O391、IV-O392 没有消除。这两项由 IV-X-D2 在它的执行域内回答（[`iv-x-d2.md`](iv-x-d2.md)）。

<a id="iv687"></a>
## IV687：HEAD 与普通请求的双向见证

客户端在一条连接上先写 HEAD，再写 POST，两者都经同一条后端连接到达 nginx，都得到 200 与 `Content-Length: 2`。IV-X-C3 中登记的未完成项因此关闭。

| 结论 | 定理 |
| --- | --- |
| nginx 从 HAProxy 写出的字节中读出两个请求，中间经过一次对象交接 | `HccJointWit.ngx_head` |
| HAProxy 的指针执行；第二个流使用第一个流释放后的同一个地址 | `HccJointWit.hap_head` |
| 执行途中的三个状态：地址 3 上先是 HEAD 的流，然后为空，再是 POST 的流；两次后端连接都指向这个地址，当时处理的正是同一个请求的消息 | `HccJointWit.head_place` |
| `Joint` 的全部条件同时成立 | `HccJointWit.head_joint` |
| 只到达第一个响应，或两个都到达，判定都是 `Safe`；客户端按 HEAD、POST 读取，第二个响应正好从 HAProxy 写出它的位置开始。客户端的接收记录把请求 0 对应到第一个区间，请求 1 对应到第二个区间；第一个视图没有正文（`NoBody`），第二个是两个字节（`Len 2`） | `HccJointWit.head_both`、`HccJointWit.two_views` |
| 如果把第一个响应当作 POST 的响应读取，它会多取两个字节，后面读不出响应 | `HccJointWit.head_forgotten` |

这是函数模型的执行，没有把任何字节发送给真实程序。

<a id="iv688"></a>
## IV688：历史变量是否承担实现决定

| 模型 | 历史变量 | 结论 |
| --- | --- | --- |
| HAProxy | 流与响应的编号不在 `pst` 中 | 编号可以补到每次执行上（`HapPtr.simulated_log`），因此它们不限制执行，也不承担决定 |
| HAProxy | `p_got` 与 `ends`；`p_back` 中的 `b_log`、`b_sent` | `PRead` 用解析进度取得当前请求的记录。流对象中没有 `p_got`。后端连接沿用原有的状态，记录随它保留 |
| HAProxy | `plog` | 由相邻两个状态计算，任何执行都有一份（`HapPtr.log_any`） |
| nginx | `j_lives`、`o_beg`、`o_at`、`o_tb` | 生成响应、输出与进入处理器的步骤都不读取。例外是 `JKeep`，见下文 |

**`JKeep` 的例外。** 它要求交接记录 `x` 满足 `ExitAt s0 x`，其中 `s0` 是同一个对象进入处理器时的状态，并要求正文结束后读到的字节与那时相同。它承担的是**缓冲区交接正确**的证明责任，属于继承的交接合同与 `Continuous` 执行域，不选择后续请求的序号，也不根据响应寻找请求。但它确实限制了哪些交接能够发生，请求读取的证明仍然依赖它。所以不能说 nginx 的历史变量都不影响执行。

<a id="iv689"></a>
## IV689：可信前提的变化

| 前提 | IV660 | IV690 |
| --- | --- | --- |
| P1、P3、P4、P6、P7、P9、P10、P11 | 在 | 不变 |
| P2 IV-O390 请求编号与流 | 在 | **移出**，由 IV-O408 推出 |
| P2 IV-O393 流与通道的身份 | 在 | **移出**，由 IV-O409 推出 |
| P2 IV-O394、IV-O395 | 在 | 不变 |
| P5 IV-O401b 两套模型的编号对应 | 在 | **移出**，由 IV-O410 推出 |
| P5 IV-O401a、IV-O401c | 在 | 不变 |
| IV-O408、IV-O409、IV-O410 | 无 | 新增，都是单步的、关于当前对象的规则 |

| 问题 | IV-O408 | IV-O409 | IV-O410 |
| --- | --- | --- | --- |
| 直接假设响应来源正确？ | 否 | 否；只规定写入当前所指的流 | 否；只规定使用当前对象 |
| 直接假设回传对象正确？ | 否 | 否；是定理 `HapPtr.ptr_relayed` | 不涉及 |
| 提到请求编号或历史？ | 流与通道不携带来源编号；读取步骤按解析进度取前端的请求记录 | 否 | 不通过历史序号选择请求或响应的来源。释放阶段仍引用同一对象在头部出口保存的状态，用来验证缓冲区交接 |
| 去掉后哪些结论成立？ | IV-X-C3 的全部结论，IV-O390 重新成为前提 | 同左，IV-O393 重新成为前提 | 同左，IV-O401b 重新成为前提 |
| 依据 | 源码阅读；释放规则另有反例 `HapPtr.stale` | 源码阅读 | 源码阅读；对象创建、交接与正文结束三个函数已有 C 合同，但合同没有说明“同一个对象” |

**这是真正的缩小，还是换了名字？** 原前提要求考察整条连接：两个列表的每一项都要对应。新前提每条只涉及一次函数调用前后的几个指针，可以逐条用源码核对，也可以分别写成 C 合同。但它们合起来推出原前提，可信基础没有减少到零，这正是取 B 而不取 A 的理由。

**到 C 层还缺的最小函数合同。**

| 前提 | 合同 |
| --- | --- |
| IV-O410 | `ngx_http_create_request` 返回的对象写入 `c->data`；`ngx_http_finalize_connection` 与 `ngx_http_set_keepalive` 收到的 `r` 等于 `c->data`；子请求与内部重定向不替换主请求 |
| IV-O408 | `stream_new` 返回空闲地址；`stream_free` 返回时两侧的 `sc` 都已分离；`h1c_bck_stream_new` 之后 `h1c->h1s` 指向该流 |
| IV-O409 | `sc_ic`、`sc_oc` 返回所属流的通道；`h1_rcv_buf` 与 `h1_snd_buf` 不改变 `sc->app` |

<a id="iv690"></a>
## IV690：关口

| 验收项 | 结果 |
| --- | --- |
| 判断两次 nginx 执行能否作为同一执行的两个投影 | 通过：`NgxJoint.control` 与 `NgxJoint.two_exec` 是两个投影，`NgxJoint.all_lives_of` 说明在它的条件内没有丢失执行 |
| 没有假设两个列表的第 `i` 项属于同一对象 | 通过 |
| 重用地址时不同生命周期可以区分 | 通过：`NgxJoint.any_place`、`HapPtr.apart`、`HapPtr.stale` |
| 重新推出 `Bound` 与 `relay_forwarded` | 通过：`HapPtr.ptr_bound`、`HapPtr.ptr_relayed` |
| HCC v1 重新合成，条件没有变化 | 通过：`HccJoint.joint_observed` |
| HEAD 双向见证 | 通过：`HccJointWit.head_both` |
| 历史变量审查 | 通过，见 IV688；一处例外已列出 |
| 没有修改 HF、HS、SD-II 与 HCC v1 的定义 | 通过 |

**建议结果 B**：三条前提都拆成了局部状态转换，有源码依据，并且足以推出原来的对应。继续缩小需要 C 合同，不能靠再增加模型中的记录。

## IV-F171–IV-F177：整改

| 编号 | 处理 |
| --- | --- |
| IV-F171 | 结论改为“流对象及响应通道不携带跨组件的来源编号，读取步骤通过前端解析进度取得当前请求记录”；写明 `b_log` 仍在 `p_back` 中；检查脚本的说明与它检查的模块、字段一致 |
| IV-F172 | IV688 写明 `JKeep` 的证明责任，IV689 的表同步修改 |
| IV-F173 | 列出反方向的全部条件；新增 `NgxJoint.all_lives_of`，直接给出两个生命周期与 `e_s1`、`e_s2` 的对应 |
| IV-F174 | 新增 `HccJoint.joint_safe_bound`，存在性结论保留与原执行的全部关系 |
| IV-F175 | 区分三种观察，写明构造用的截面与 `None` |
| IV-F176 | 删除对实际缺陷的推测；释放次序只作为 IV-O408 的依据 |
| IV-F177 | `HccJointWit.head_both` 增加同一地址（`HccJointWit.one_place`）、两个响应各自的区间，以及 `NoBody` 与 `Len 2` 的视图 |

**裁决（IV690）：结果 B。** IV-O390、IV-O393、IV-O401b 在当前执行域内关闭，IV-O408 至 IV-O410 保留。下一阶段是未完成读取（IV691–IV720）。

<a id="limits"></a>
## 限制

- [`iv-x-c3.md`](iv-x-c3.md)中的限制全部保留，HEAD 未完成一项除外。
- `NgxJoint.jrun` 与 `HapPtr.prun` 不限制请求的数量；合成只对应 nginx 恰好接受两个请求的执行。
- 只有一个请求被接受的中间状态没有单独的判定；响应在两个请求都接受之后的任何阶段都包括在内。
- nginx 在正文结束之前生成的响应（IV-O402）、子请求、内部重定向不在 `jrun` 中。
- `HapPtr` 没有连接池、重试、压缩过滤器与快速转发；请求在读完后才形成消息（IV-O384）。
- 地址只是名字，没有证明内存安全，`stream_free` 的释放条件是前提。
- 没有证明 `HapPtr` 覆盖 `HapClose.hrun` 的全部执行，只证明了反方向。主定理只需要这个方向。

<a id="cite"></a>
## 引用清单

| 定理 | 内容 |
| --- | --- |
| `NgxJoint.control`、`NgxJoint.requests`、`NgxJoint.two_exec` | 一次 nginx 执行的响应投影与请求投影 |
| `NgxJoint.any_place`、`NgxJoint.all_lives_of` | 地址不影响执行；条件内的 `NgxTwo` 执行都是共同执行，状态相同 |
| `HapPtr.simulated_log` | 编号可以补到任何指针执行上 |
| `HapPtr.ptr_bound`、`HapPtr.ptr_relayed` | 请求来源与回传对应 |
| `HapPtr.apart`、`HapPtr.stale` | 流的身份与地址重用 |
| `HccJoint.joint_observed`、`HccJoint.joint_safe_bound` | 不含 IV-O390、IV-O393、IV-O401b 的判定 |
| `HccJointWit.head_joint`、`HccJointWit.head_both` | HEAD 与 POST 的双向见证 |

引用时必须注明：HCC v1 的固定提交；函数模型；P1、P3、P4、P6、P7、P9 至 P11，IV-O394、IV-O395、IV-O401a、IV-O401c、IV-O408 至 IV-O410；本文的限制。
