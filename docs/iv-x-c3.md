# IV-X-C3：连接关闭与复用（IV631–IV660）

> 在 nginx 1.31.10 与 HAProxy 3.5.0 的函数模型上证明：**宣布关闭的响应是它所在连接上的最后一个。** 两条连接各有一个定理，HCC v1 的主定理不再以 IV-O404 为前提。

- **取代它的是两条状态前提**：IV-O406（nginx 的 `r->keepalive`）与 IV-O407（HAProxy 的 `h1s->flags`）。它们说明一个程序状态如何取值、如何决定输出与复用，不提到任何先前的响应，也不提到响应的次序。
- **仍是有条件的成功（结果 B）。** 两条新前提来自源码阅读，没有 C 合同。本轮把一条关于结果的前提换成了可以逐行核对的状态规则；这些规则与源码的对应仍要靠阅读来相信。
- **不是** TCP 关闭的证明，也不是连接一定继续或一定关闭的证明。

新文件在 `implementations/lifecycle/`：`CloseRules.v`（三条规则的开关）、`NgxClose.v`、`HapClose.v`（两个控制模型）、`HccClose.v`（两侧 `Last_only` 与 HCC v1 的判定）、`HccCloseWit.v`（见证与反例）。

## 验收问题

1. **消除了哪些尚未证明的假设？** IV-O404（前提清单的 P8）。它现在是定理 `HccClose.last_up` 与 `HccClose.last_client`。
2. **哪些新定理可以直接引用？** 见[引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** P1 至 P7、P9 不变，另加 IV-O406 与 IV-O407，见 [IV658](#iv658)。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** RFC 9112 §9.6：发送了 `close` 的服务器不得再处理这条连接上之后收到的请求。本轮证明的是它在响应一侧的结果：之后不再生成下一个响应，也不再通过正常的复用转换开始下一轮。对 nginx 是 `NgxClose.ngx_last`，对面向客户端的 HAProxy 是 `HapClose.hap_last`。两者是函数模型的性质，响应的数量没有限制。没有证明的部分：发送后开始关闭连接的流程、剩余输入的处理，以及“处理请求”的全部事件与该义务的对应。

<a id="iv631"></a>
## IV631：起点

IV-X-C2 之二的结论固定为：`ImplExec(t) ∧ Domain(t) ∧ P1…P9 ⟹ HCCv1.Safe(α t)`（[`iv-x-c2-hcc.md`](iv-x-c2-hcc.md)）。本轮的目标是

```text
ImplExec(t) ∧ Domain(t) ∧ P1…P7 ∧ P9 ∧ IV-O406 ∧ IV-O407
  ⟹ Last_only(nginx 的响应) ∧ Last_only(HAProxy 写给客户端的响应)
```

`ImplExec` 中的两个响应执行换成带控制状态的执行：`NgxClose.crun` 代替 `nrun`，`HapClose.hrun` 代替 `zrun`。`NgxClose.crun_n` 与 `HapClose.hrun_z` 证明它们仍是原来的执行，所以 IV-X-C1、IV-X-C2 的全部定理继续适用。HCC v1、HF、HS 与 SD-II 的定义没有改动。

<a id="iv632"></a>
## IV632：四件不同的事

| 事实 | 在模型中 |
| --- | --- |
| 响应宣布关闭 | 响应头中的 `Connection: close`，由字节读出，视图的 `rclose` |
| 程序禁止复用 | 控制位为假 |
| 连接被复用 | 对象或流被释放、连接进入下一个请求：nginx 的 `n_obj` 由有到无，HAProxy 的 `y_fcur` 由有到无且 `y_fend` 为假 |
| 连接结束 | nginx 的 `n_over`，HAProxy 的 `y_fend`。没有对应到 TCP 的 `close` |

四者之间没有写成定义上的等价：

- 没有宣布关闭，不意味着连接继续：`HccCloseWit.keep_and_end`、`HccClose.may_end`；
- 最后一个响应没有宣布关闭，不意味着还有下一个响应：同上；
- 一侧关闭不要求另一侧关闭：`HccCloseWit.hops_differ`；
- 写方不再生成响应，不等于观察到 TCP 关闭：`HccClose.closed_other`。

<a id="iv633"></a>
## IV633–IV640：nginx

**共同状态是请求对象的一位 `r->keepalive`（IV-O406）。**

| 规则 | 源码 |
| --- | --- |
| 取值一次 | `ngx_http_handler`（`ngx_http_core_module.c` 850–870 行）按请求的版本与 Connection 赋值，条件是 `r->internal` 为假。整个 `http/` 目录中，只有这一处给它非零的值 |
| 此后只清除 `c_down` | `ngx_http_core_module.c` 1390–1422 行（`keepalive_timeout`、`keepalive_requests`、`keepalive_time` 等）、`ngx_http_special_response.c`、`ngx_http_upstream.c`、`ngx_http_chunked_filter_module.c`；内部重定向与子请求不重新赋值 |
| 响应头跟随它 `c_head` | `ngx_http_header_filter_module.c`：该位为真时写 `keep-alive`，否则写 `close` |
| 复用要看它 `c_use` | `ngx_http_finalize_connection`（`ngx_http_request.c`）只在该位为真时调用 `ngx_http_set_keepalive` |

`NgxClose.crun s k a` 是原来的步骤 `nstep` 加上当前位 `k`。`a` 是对过去的记录：每个响应生成头部时的 `k`。**没有任何步骤读取 `a`，也没有步骤读取先前的响应。**

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| IV635 | 第 `i` 个响应是在记录的第 `i` 位下生成的 | `NgxClose.ann_says` |
| IV636、IV637 | 位为假时生成头部后，对象留在原处，位保持为假，不能进入复用 | `NgxClose.last_state` |
| IV638 | 在位为假时生成的响应是最后一个 | `NgxClose.ngx_last` |
| IV639 | nginx 响应视图的 `Last_only` | `HccClose.last_up` |

证明分两段：响应头说明了当时的位；这一位在同一对象上不能重新变真，而换到下一个对象要求它为真。

**源码与模型的区别（IV-F165）。** 模型比源码允许更多的取值，这不影响结论：

| | 源码 | 模型允许 | 关闭证明使用的部分 |
| --- | --- | --- | --- |
| 初始值 | 对象全部清零，`ngx_http_handler` 按请求赋值 | 交给处理器时（`n_hand` 由假到真）可以取真，也可以取假；不要求与请求一致 | 只在这一步可以由假变真 |
| 后续变化 | 只清除 | 同一对象上，真可以保持或变假，假不能变真 | 全部 |

**`nr_keep` 的来源（IV634）。** 原来 `nr_keep` 是响应的一个自由参数。现在 `HccClose.Ans` 把它记在每个可能的响应旁边，规则 `c_head` 要求它等于当时的位。响应的文本仍由 IV-O401c 给出。

<a id="iv641"></a>
## IV641–IV650：HAProxy

**共同状态是前端流的模式 `h1s->flags`，取 `H1S_F_WANT_KAL` 或 `H1S_F_WANT_CLO`（IV-O407，`mux_h1.c`）。**

| 规则 | 源码 |
| --- | --- |
| 新的流从 `WANT_KAL` 开始 | `h1s_new`，975 行，唯一写入 `WANT_KAL` 的位置 |
| 此后只变为 `WANT_CLO` `c_down` | `h1_set_cli_conn_mode`（1594 行起）、`h1_make_eoh`（2934–2952 行）、`_h1_report_glitch`（538 行）。`WANT_TUN` 只用于 CONNECT 与升级，在域外 |
| 响应头跟随它 `c_head` | `h1_make_eoh` 先确定模式，再由 `h1_update_res_conn_value`（1757 行起）写出 |
| 留下连接要看它 `c_use` | `h1s_destroy`（1130–1143 行）只在 `WANT_KAL` 时让连接空闲等待下一个请求，否则关闭 |

- **源码与模型的区别（IV-F165）。** 源码中新的流一定从 `WANT_KAL` 开始；模型只**允许**模式在流创建时变为真，不要求它为真。此后模式只能保持或变假。关闭证明只使用后一部分，以及“由假变真只发生在流创建时”。
- **前端与后端分开（IV642）。** 一个流的两侧是两个 `h1s`。`h1_set_cli_conn_mode` 不读取服务器一侧的模式。服务器宣布的关闭记录在 `rp_close`，`HapClose.hrun` 没有任何步骤把两者联系起来。
- **`YNext` 与 `YEnd`（IV645、IV646）。** `YNext` 使 `y_fcur` 清空而 `y_fend` 为假，需要模式为真；`YEnd` 使 `y_fend` 为真，任何时候都可以发生。

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| IV643 | 回传的响应按当时的模式写出 | `HapClose.mode_says` |
| IV644、IV646 | 模式为假时写出响应后，连接或者停在原流，或者已经结束 | `HapClose.last_mode` |
| IV647 | 模式为假时写出的响应是最后一个。它是关于**控制状态**的结论，包含 HAProxy 自己生成的响应 | `HapClose.hap_last` |
| IV648 | HAProxy 输出视图的 `Last_only` | `HccClose.last_client` |
| IV649 | 遇到关闭就停止的客户端恰好读到前 `c` 个响应，不再需要关于关闭的条件 | `HccClose.client_reads` |

**两条结论的范围不同（IV-F166）。** `hap_last` 从控制状态得到次序，适用于全部响应。`mode_says` 把控制状态与响应的**文本**联系起来，它的条件是 `wr_from w = Some (m, r)`，只适用于回传的响应。HAProxy 自己生成的响应写出了什么 Connection 字段，没有文本层的证明。因此不能说“HAProxy 自己生成的响应一旦写出 `close` 就是最后一个”。它的视图仍是 `no_view`，`last_client` 对它没有要求，也没有补上取值。

**IV650（IV-F167 更正编号）。** 按 [IV-X-C1 的登记](iv-x-c1.md#iv569)，IV-O393 是流与响应通道，IV-O394 是后端连接的复用（`r_done`、`r_rest`），IV-O395 是前端连接的推进（`r_next`）。

- 新规则不涉及 IV-O393 与 IV-O394。
- `c_use` 与 `r_next` 约束同一个步骤 `YNext`，内容不同：`r_next` 要求当前响应已经写出，`c_use` 要求模式允许复用。两者都要满足，互不推出。`hrun` 保留 `r_next`，在它之外增加 `c_use`。源码中两者是 `h1s_destroy`（1130–1143 行）同一个判断的不同部分。
- IV-O395 没有因此消除，IV-O407 也没有包含它。

<a id="iv651"></a>
## IV651、IV652：结束标志从哪里来

IV-X-C2 之二的结束标志由最后一个视图计算。本轮的观察 `HccClose.hcc_ctl` 改为使用控制记录 `HccClose.ctl_end`：**最后一个响应生成头部时，控制位是否为假**。它不读取任何视图，由 `HccClose.end_ctl` 证明满足 `EndWF`。两条连接各用自己的记录。

**实际的连接结束不能充当这个标志。** `HccClose.closed_other`：如果最后一个响应没有宣布关闭，而观察把“连接已经结束”记为结束标志，那么 `EndWF` 不成立。`HccClose.may_end` 说明这种情况在模型中总是可能的，HAProxy 可以在宣布保持之后关闭空闲的连接。所以 HCC v1 的 `rend` 应理解为**响应方的结束决定**，不是套接字的状态。这是对冻结定义的使用说明，没有修改定义。

<a id="handover"></a>
### 结束标志语义的移交（IV-F169）

构造实现观察时，下面四件事必须分开记录：

| 事件 | 本轮的来源 | 能否作为 HCC v1 的 `rend` |
| --- | --- | --- |
| 响应方宣布关闭 | 响应的字节，视图的 `rclose` | 可以，前提是最后一个响应的视图已知，并且宣布关闭的响应确实是最后一个 |
| 实现决定禁止复用 | 控制状态 `ctl_end` | 可以，`HccClose.end_ctl` |
| 响应结束后进入连接关闭 | `n_over`、`y_fend` | 不可以：宣布保持之后也可能关闭，`HccClose.closed_other` 给出不良构 |
| 底层传输连接结束 | 没有模型 | 没有依据 |

已移交给 SD-II 与 HS 两条线。HCC v1 是冻结的，本线不要求修改它。

这个标志只影响良构：`HccClose.ctl_consistent` 与 `HccClose.ctl_complete` 证明，换用另一种标志不改变一致性与完整性。

<a id="iv653"></a>
## IV653–IV656：不含 IV-O404 的判定

| 结论 | 定理 |
| --- | --- |
| 良构 | `HccClose.ctl_wf`；沿用旧标志的观察也良构：`HccClose.closed_wf` |
| 一致性、完整性的充要条件，与 IV-X-C2 之二相同 | `HccClose.closed_consistent`、`HccClose.closed_complete` |
| `Safe`、`Gap`、`Viol` | `HccClose.closed_safe`、`HccClose.closed_gap`、`HccClose.closed_viol` |
| 合并的主定理 | `HccClose.closed_observed` |

`closed_observed` 的假设中没有 `Last_only`、`EndWF` 或 `HCCv1` 的任何一项。`HccLife.hcc_needs` 仍然成立：`Last_only` 是良构的必要条件，只是现在由程序状态推出。

<a id="iv657"></a>
## IV657：IV-F164 的见证

`HccCloseWit.closes` 是一族执行：两个相同的 POST，nginx 对第二个响应的决定 `b` 与 HAProxy 的决定 `b'` 任取，客户端收到全部或部分字节，另有或没有一个尚未读取的后续请求。全部前提同时成立，判定都是 `Safe`。

| IV-F164 要求 | 结果 |
| --- | --- |
| 第一个响应保持，第二个宣布关闭 | `HccCloseWit.first_keeps` |
| 两跳作出不同的合法决定 | `HccCloseWit.hops_differ`，两个方向都有 |
| 只有一个响应完整到达客户端 | `HccCloseWit.one_arrived`，第二个响应可以在任意位置截断 |
| 保留客户端尚未读取的后续请求 | `HccCloseWit.one_unread`：客户端写了三个请求，HAProxy 读取两个，判定仍是 `Safe` |
| HEAD 与带正文的响应 | **未完成**，不计入实现执行的见证。只有字节层的回归：`HccCloseWit.head_or_not`。同一份 nginx 响应头，按 HEAD 读取后面没有正文，按 POST 读取后面是两个字节；HAProxy 对 HEAD 的输出同样没有正文；两者的边界视图不同 |

**没有表示的部分。** HEAD 没有双向执行的见证。现有的两跳执行只有 POST 与 GET，新的 HEAD 执行需要重新计算 HAProxy 解析与 nginx 读取的运行，超出“不扩大执行域”的要求。通用定理没有排除 HEAD：方法只要求不是 CONNECT。

<a id="iv658"></a>
## IV658：剩余前提中有没有等价的关闭假设

**结论：两条新前提中没有任何一条单独等价于 IV-O404，但它们合起来推出 IV-O404。** 后者正是证明的内容。检查分四步。

1. **步骤不读取历史。** 规则的条件只涉及当前位与当前对象。`scripts/check-iv-life.sh` 沿全部依赖检查：两个控制模型及其 `Last_only` 不使用任何响应视图、`Last_only`、HCC v1 或 SD-II，也不使用另一个程序的模型。
2. **在当前模型中，其他规则不变时，单独去掉任何一条，剩余规则都不够。** 在下面每个执行中，宣布关闭的响应后面还有另一个响应：

| 去掉的规则 | nginx | HAProxy |
| --- | --- | --- |
| `c_head` 响应头跟随状态 | `HccCloseWit.ngx_no_head` | `HccCloseWit.hap_no_head` |
| `c_down` 状态只能清除 | `HccCloseWit.ngx_no_down` | `HccCloseWit.hap_no_down` |
| `c_use` 复用要看状态 | `HccCloseWit.ngx_no_use` | `HccCloseWit.hap_no_use` |

3. **三条规则都保留时，这些执行不可能出现。** nginx 见 `HccCloseWit.refused`；HAProxy 由 `HapClose.mode_says` 与 `HapClose.hap_last` 排除。
4. **规则可以分别用源码核对。** 每条规则对应少数几个写入或读取位置，IV-O404 则需要考察整条连接的历史。

三条规则合起来是充分的。没有证明它们对所有可能的实现都必要，或者是最弱的条件，这也不是研究目标。

这些反例是函数模型中的可能性，不是两个程序的缺陷。它们指出了值得审查的位置：第三方 nginx 模块在头部发送之后重新设置 `r->keepalive`，或自行写出 Connection 字段，就会离开本模型的前提。

**每条新前提的说明。**

| 问题 | IV-O406 nginx 控制位 | IV-O407 HAProxy 前端模式 |
| --- | --- | --- |
| 直接假设响应来源正确？ | 否 | 否 |
| 直接假设回传对象正确？ | 否 | 否 |
| 直接假设关闭之后没有响应？ | 否 | 否 |
| 去掉后哪些结论成立？ | IV-X-C2 之二的全部条件性结论，IV-O404 重新成为前提 | 同左 |
| 依据 | 源码阅读 | 源码阅读 |
| 不包含 | 第三方模块、HTTP/2、升级 | HTTP/2、CONNECT、升级 |

**剩余前提。**

| 前提 | 变化 |
| --- | --- |
| P1、P3、P4、P6、P7、P9 | 不变 |
| P2 IV-O390、IV-O393 至 IV-O395 | 不变，仍是优先缩小的对象 |
| P5 IV-O401a 至 IV-O401c | 不变，仍是优先缩小的对象。`nr_keep` 不再自由，由 IV-O406 决定 |
| P8 IV-O404 | **删除** |
| P10 IV-O406、P11 IV-O407 | 新增 |

<a id="iv659"></a>
## IV659：覆盖表的变化

IV-X-C2 之二的[覆盖表](iv-x-c2-hcc.md#iv629)中只有下面几行改变，其他行不变。

| HCC v1 义务 | 证明 | 特别依赖的前提 |
| --- | --- | --- |
| `EndWF`，nginx 一侧 | `HccClose.last_up`、`HccClose.end_ctl` | IV-O406、IV-O401c |
| `EndWF`，客户端一侧 | `HccClose.last_client`、`HccClose.end_ctl` | IV-O407、IV-O399a |
| 客户端的读取受关闭约束 | `HccClose.client_reads` | IV-O407、IV-O398 |
| HCC v1 良构 | `HccClose.ctl_wf` | 上述各项与 `IpOK` |
| 合并判定 | `HccClose.closed_observed` | P1 至 P7、P9 至 P11 |

<a id="iv660"></a>
## IV660：关口

| 验收项 | 结果 |
| --- | --- |
| IV-O404 离开主定理的前提 | 通过，`HccClose.closed_observed` |
| 没有把“先前没有宣布关闭”写进步骤 | 通过，见 IV658 |
| 关闭宣布与复用由同一个程序状态联系 | 通过，IV-O406、IV-O407 |
| 四种关闭事实保持分开 | 通过，见 IV632 |
| 新前提有独立依据并单独列出 | 通过，依据是源码阅读，没有 C 合同 |
| IV-F164 的见证 | 五项中四项是双向执行；HEAD 未完成，移到 IV687 |
| 没有修改 HF、HS、SD-II 与 HCC v1 的定义 | 通过 |

结论仍是结果 B，前提由 P1…P9 变为 P1…P7、P9…P11。

**评审裁决（2026-12-27）**：IV-X-C3 通过，IV-O404 正式关闭，维持结果 B，批准进入 IV-X-D1（IV661–IV690）。整改 IV-F165 到 IV-F170 只改变表述，没有改动定理：初始化的描述、本地响应的证据边界、IV-O394 与 IV-O395 的编号、RFC 义务的范围、结束标志的移交、HEAD 登记为未完成。

**后续**：[IV-X-D1](iv-x-d1.md) 把 IV-O390、IV-O393、IV-O401b 换成关于当前对象与指针的步骤前提，并补上 HEAD 与 POST 的双向见证（IV687）。本文保留当时的陈述。

## 限制

- [`iv-x-c2-hcc.md`](iv-x-c2-hcc.md#limits)中的限制除 IV-O404 外全部保留：两个请求、定长的单个最终响应、`Dom`、R-V-17、R-V-18。
- `NgxClose.ngx_last` 与 `HapClose.hap_last` 不限制响应的数量；与两跳执行合并后的结论限于两个请求。
- 没有证明宣布关闭之后连接一定会关闭，也没有 TCP 关闭与读取剩余字节的模型（RFC 9112 §9.6 的后半部分）。
- **IV-O405 不成立时可能是 `Viol`，不只是 `Gap`。** HCC v1 的 `qok` 比较整个目标视图：同一请求在一方能识别、在另一方不能识别时，判定是违反（SD-II 线的结论 F196，尚未合入）。本文的定理要求客户端请求都能识别（`Dom`），两跳共用环境参数，因此不受影响；`Gap` 中“后续请求的目标不能识别”只涉及客户端写出而没有任何一方读取的请求。
- 没有证明响应的保持决定符合请求中的 Connection 字段。

<a id="cite"></a>
## 引用清单

| 定理 | 内容 |
| --- | --- |
| `NgxClose.crun_n`、`HapClose.hrun_z` | 带控制状态的执行仍是原来的执行 |
| `NgxClose.ann_says`、`HapClose.mode_says` | 响应头说明当时的状态 |
| `NgxClose.ngx_last`、`HapClose.hap_last` | 宣布关闭的响应是最后一个 |
| `HccClose.last_up`、`HccClose.last_client` | 两条连接的 `Last_only` |
| `HccClose.client_reads` | 遵守关闭的客户端读到前 `c` 个响应 |
| `HccClose.end_ctl`、`HccClose.closed_other` | 结束标志来自控制记录；不能取自连接的结束 |
| `HccClose.ctl_wf`、`HccClose.closed_consistent`、`HccClose.closed_complete`、`HccClose.closed_observed` | 不含 IV-O404 的判定 |
| `HccCloseWit.closes` 及其特例 | IV-F164 的见证 |

引用时必须注明：HCC v1 的固定提交；函数模型；P1 至 P7、P9 至 P11；本文的限制。
