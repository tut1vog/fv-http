# IV-X-D2：未完成读取的实现语义（IV691–IV720）

> 在 HAProxy 3.5.0 与 nginx 1.31.10 的函数模型上，HCC v1 所需的两个未完成读取 `ip` 都由程序自己的状态算出。`IpOK` 与 `Fits` 是定理。观察者不再选择 `ip`，也不再选择 HAProxy 已写出多少消息。

- **IV720 的裁决是结果 A，限于下面写明的执行域。** 它只关闭 D2 的目标，不表示整个 IV-X 升级为 A：HCC v1 的实现级结论仍有其他可信前提。IV-O391、IV-O392 离开主定理的前提。
- **新增一条可信前提 IV-O411**（HAProxy）：仍在等待的头部解析没有越过第一个空行。它对头部解析函数的标签机已经证明。nginx 一侧没有新增前提。
- **`None` 有明确的依据：** 没有新的请求对象，或它的解析器还没有取得任何字节。仅有预读、尚未检查任何新请求字节时，可以为 `None`。
- **不是** C 程序的证明。被拒绝、被截断与分块正文的状态不在域内。

新文件在 `implementations/lifecycle/`：`HeadEnd.v`（头部区在哪里结束）、`HapPartial.v`、`NgxPartial.v`（两侧的部分读取）、`HccPartial.v`（合成与判定）、`HapStops.v`、`NgxPartialWit.v`、`HapPartialWit.v`、`HccPartialWit.v`（见证）。HAProxy 的合同在 `implementations/haproxy/bridge/HeadStop.v`，标签机的证明在 `implementations/haproxy/h1/bridge/MachStop.v`。

## 验收问题

1. **消除了哪些尚未证明的假设？** IV-O391 与 IV-O392。`HccPartial.partial_verdict` 不含关于 `ip` 的条件，也没有自由的写方截面。
2. **哪些新定理可以直接引用？** 见[引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** 见 [IV719](#iv719)。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 没有新的义务。结论涉及 RFC 9112 §2.2、§6 的消息边界：在执行域内，一个只读到一部分的请求，已读的字节全部属于写方的同一条消息，从它的第一个字节开始，不越过它的末尾。

## IV691、IV692：接口

`ip` 是读方的一个可选区间，表示一次已经开始、没有完成的读取。HCC v1 对它有两个要求：

| 名称 | 准确内容 | IV690 之前 |
| --- | --- | --- |
| `IpOK` | 区间非空 | 由观察者的选择得到 |
| `Fits` | 区间从写方的下一条消息的起点开始，不越过它的末尾 | 同上；只对“无”或“全部已到达字节”两种选择证明 |

起点是 IV690 的结论 `HccJoint.joint_observed`，它的 `Observed` 中两个 `ip` 是参数。HCC v1、HF、HS 与 SD-II 的定义没有改动。

<a id="iv693"></a>
## IV693–IV700：HAProxy

**五种事实分开（IV693）。**

| 事实 | 模型中的字段 | 是否算作读取 |
| --- | --- | --- |
| 收到 | `d_recvd` | 否 |
| 在缓冲区中 | `d_buf` | 否 |
| 解析器已检查 | 头部区中的 `h1m->next` | 是 |
| 正文已交出 | `body_len − curr_len` | 是 |
| 完成 | 状态 `DBlk`，请求进入 `ir` | 完成的读取，不是 `ip` |

`HapPartial.seen` 只用第三、四行（IV694）：头部区中是 `next`；头部区之后是 `next + (body_len − curr_len)`。头部区中字节还留在缓冲区，所以“已检查”（Examined）不等于“已消费”（Consumed）。这里取“已检查”，因为解析器的决定已经依赖这些字节。**引用时不能把 `ip` 当作消费记录。**

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| IV695 | `seen` 是 0，当且仅当还没有执行过头部解析的调用 | `HapPartial.seen_none` |
| IV696 | 头部区中，`seen` 严格小于请求的长度，不论缓冲区后面还有什么 | `HapPartial.partial` |
| IV697 | 定长正文中，`seen` 加上还缺的字节数恰好是请求的长度 | `HapPartial.partial` |
| IV698 | 区间从最后一个完成的请求的末尾开始，因此不与完成的读取重叠；非空 | `HapPartial.ahead_fits` |
| IV699 | 区间在客户端写出的下一条消息之内，也在已收到的字节之内 | `HapPartial.ahead_fits`、`HapPartial.ahead_received` |

`HapPartial.Ahead` 说明最后一个完成的请求之后发生了什么：原来的流还在，它的输入一侧已经停止，没有调用会读取缓冲区；或者已经建立了新的流，并给出它当前的状态。两种情况都由 `HapDemux` 的步骤到达，没有直接写出结论。

**为什么需要 IV-O411（IV696）。** 已有的 `MachCatch.mach_wait_not_done` 只适用于一次调用能够接受的头部。恢复的调用可能在一次调用会拒绝的地方继续等待（`MachIncWit.delayed`），所以它不能排除“等待时已经越过空行”。`HeadStop.HeadStops` 说的正是这一点，与头部是否合法无关。

**前提、证明与实例要分开（IV-F180）。**

| 层次 | 状态 | 依据 |
| --- | --- | --- |
| HAProxy 的通用函数模型：`HapPartial`、`HccPartial` 对任意头部阶段成立 | **以 `HeadStop.HeadStops` 为前提**，即 IV-O411 | 定理的假设 |
| `h1_headers_to_hdr_list` 的标签机 | 已证明满足它 | `MachStop.mach_stops`、`HeadInc.mach_inc_stops` |
| 实际 C 函数的多次调用与标签机的对应 | 依赖原有的可信基础，与 `HeadReads` 相同；本轮没有补 C 合同 | [`iv-hap-v4.md`](iv-hap-v4.md) |
| 二十种见证使用的参考头部阶段 `CF` | 已证明满足它。这是另一个实例，不是标签机 | `HapStops.cf_stops` |

**IV700：IV-O391 可以关闭**，条件是见 [IV719](#iv719) 的执行域。非空见证见 [IV718](#iv718)。

<a id="iv701"></a>
## IV701–IV710：nginx

`NgxJoint.jrun` 已经包含需要的状态（IV701）：两个请求完成之后，第三个请求对象可以存在并停在任何一步。执行域仍是两个已接受的请求，没有扩大。

位置是 `NgxLife.scan`，即 `b->pos`：最后一个被解析器或正文过滤器取走的字节之后。`NgxPartial.taken` 是当前位置减去对象创建时的位置（IV702）。

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| IV703 | `ip` 是 `None`，当且仅当没有正在读取的对象，或它还没有取走任何字节 | `HccPartial.silent_server` |
| IV704 | 请求行与头部区：没有越过第一个空行，位置在该请求之内 | `NgxPartial.line_scan`、`NgxPartial.head_scan`、`NgxPartial.partial_in` |
| IV705 | 定长正文：位置加剩余长度是该请求的末尾 | `NgxPartial.partial_in` |
| IV706 | 保持连接时交给下一个对象的，恰好是前一个请求之后已读入的字节 | `NgxPartial.carried` |
| IV707 | 第三个请求的读取从前两个请求的末尾开始 | `NgxPartial.third`、`NgxPartial.ngx_ip_in` |
| IV709 | 区间在 HAProxy 写出的第三条消息之内，也在 nginx 收到的字节之内 | `NgxPartial.ngx_ip_in`、`HccPartial.server_place` |

nginx 的解析器没有新增前提。“不越过第一个空行”直接在解析函数的模型上证明，对被接受与未被接受的头部都成立。

**`JKeep` 的约束（IV708）。** `JKeep` 要求交接记录与同一对象在头部出口的状态相符，并要求期间没有读入更多字节。第三个对象的起点由它推出，所以 `ngx_ip` 继承这个约束。它限制缓冲区交接，不涉及第三个请求读到哪里；`NgxPartial.carried` 把它的后果证明为一条关于字节的结论。

**IV710：IV-O392 可以关闭**，条件同样见 [IV719](#iv719)。

## IV711–IV717：合成

`HccPartial.Reading` 是在 `HccJoint.Joint` 之外增加的内容：

| 字段 | 内容 | 性质 |
| --- | --- | --- |
| `re_ahead` | HAProxy 的解析器由自己的步骤到达这个状态 | 执行的事实 |
| `re_wrote`、`re_texts` | HAProxy 收到的字节来自客户端写出的消息 | 客户端一侧，原有条件 |
| `re_next` | 客户端的下一个请求不是 CONNECT，没有 Transfer-Encoding | 执行域 |
| `re_going` | nginx 当前的对象没有被拒绝或截断，正文按长度读取 | 执行域 |

它没有指明正在读取的是哪一条消息，也没有说读取的位置合适。

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| IV712、IV713 | 两侧的 `IpOK` 与 `Fits` 由状态推出 | `HccPartial.client_reading`、`HccPartial.server_reading` |
| IV714 | nginx 正在读取的消息，已经有字节被内核取走。`HccPartial.on_wire` 是这样的消息的数量，它取代原来由观察者选择的截面 | `HccPartial.server_place`、`HccPartial.wire_cut`、`HccPartial.kernel_begun` |
| IV715 | `None` 的准确条件 | `HccPartial.silent_client`、`HccPartial.silent_server` |
| IV716 | 观察中的两个 `ip` 固定为程序状态给出的值；这样的观察存在 | `HccPartial.PObserved`、`HccPartial.partial_exists` |
| IV717 | 同一次执行的两组合法编号，给出相同的客户端写出与读取区间、相同的两个 `ip`，以及相同的 `Safe` 与 `Gap` | `HccPartial.numbers_free` |

IV717 没有比较 nginx 一侧完成的读取区间。IV690 留下的问题是“不同的合法编号是否影响判定”，回答是不影响。

<a id="iv718"></a>
## IV718：见证

客户端依次写 HEAD 与三个 POST。HAProxy 读完前三个并全部转发，nginx 读完并回答前两个。然后两侧各自停在下列位置，任意组合，共二十种状态：

| 状态 | HAProxy，第四个请求 | nginx，第三个请求 |
| --- | --- | --- |
| 旧的流还在，缓冲区中有 9 个字节 | `None` | 未列入；没有请求对象时同样是 `None` |
| 新对象已建立，没有读取 | `None` | `None`，缓冲区中有 20 个字节 |
| 部分头部 | 20 个字节 | 20 个字节 |
| 部分正文 | 除最后 3 个字节外 | 除最后 3 个字节外 |
| 完整读取，尚未结束该请求 | 整条消息 | 整条消息 |

每种状态下，`Joint` 与 `Reading` 的全部条件同时成立，两个 `ip` 是表中的值，判定是 `Safe`（`HccPartialWit.partial_run`）。前两行说明已到达的字节没有被当作读取。见证的头部阶段是 `CF`，所以它说明这些状态在函数模型中可以到达。真实 C 程序能否产生全部二十种交错，没有结论。没有把任何字节发送给真实程序。

<a id="iv719"></a>
## IV719：适用条件与可信前提

**`Safe` 与 `Gap`。** 观察总是良构、一致。它是 `Safe`，当且仅当全部已写出的响应都是回传的（`HccJoint.Full`），并且客户端后续请求的目标都能识别；否则是 `Gap`（`HccPartial.partial_verdict`）。两个条件与 IV690 相同，都与未完成的读取无关。

| 程序状态 | 结论 |
| --- | --- |
| HAProxy 没有开始读取、部分头部、部分定长正文、读完但未结束 | `ip` 由状态给出，适用上面的判定 |
| nginx 没有对象、对象未读取、部分请求行或头部、部分定长正文、读完但未结束 | 同上 |
| HAProxy 的下一个请求是 CONNECT，或有 Transfer-Encoding | 域外，没有结论 |
| nginx 正在读取分块正文，或正文长度接近 2^63 | 域外，没有结论 |
| 任一侧拒绝、超出限制或截断了当前请求 | 域外，属于 IV-X-D4 |

观察 HAProxy 的时刻是两次解复用调用之间。一次调用内部没有其他事件交错，所以没有单独的观察。

**前提的变化。**

| 前提 | IV690 | IV720 |
| --- | --- | --- |
| P1、P3、P4、P6、P7、P10、P11 | 在 | 不变 |
| P9 IV-O391、IV-O392 未完成读取 | 在 | **移出** |
| P9 其余：IV-O396、IV-O405 与 `Dom` | 在 | 不变 |
| IV-O394、IV-O395、IV-O401a、IV-O401c、IV-O408 至 IV-O410 | 在 | 不变 |
| **IV-O411** 等待的头部解析没有越过第一个空行 | 无 | 新增，对标签机已证明 |

| 问题 | IV-O411 |
| --- | --- |
| 直接假设响应来源正确？ | 否，不涉及响应 |
| 直接假设回传对象正确？ | 否 |
| 直接假设 `Fits`？ | 否。它只限制解析器检查过的位置，不提到写方的消息；`Fits` 还需要字节来源与请求文本的语法 |
| 去掉后哪些结论成立？ | nginx 一侧全部成立；HAProxy 一侧，正文中的读取与 `None` 的条件仍然成立；部分头部的 `Fits`，现有证明无法推出。没有给出独立的反模型，所以不能说它不成立 |
| 依据 | 标签机的证明，与 `HeadReads` 的证据等级相同 |

## IV720：关口

| 验收项 | 结果 |
| --- | --- |
| 没有把等待缓冲区中的全部字节当作读取 | 通过：`HapPartial.seen`、`NgxPartial.taken`；见证前两行 |
| `ip1`、`ip2` 是各自程序状态的函数 | 通过：`HapPartial.hap_ip`、`NgxPartial.ngx_ip`；检查脚本确认它们不使用另一侧、请求文本或 SD-II 的定义 |
| `IpOK`、`Fits` 由执行推出 | 通过 |
| `None` 有真实依据 | 通过：IV715 |
| 编号选择不影响判定 | 通过：`HccPartial.numbers_free` |
| 没有扩大 nginx 的完整请求数 | 通过：仍是两个已接受的请求 |
| 四种读取状态的见证 | 通过：二十种组合 |
| 没有修改 HF、HS、SD-II 与 HCC v1 的定义 | 通过 |

**裁决（IV720）：结果 A。** 在写明的执行域内，两个 `ip` 都是程序状态的函数，`IpOK` 与 `Fits` 是定理，IV-O391、IV-O392 离开主定理的前提。没有发现需要交给 SD-II 的接口差距。IV-O411 被接受为合理的实现精化前提，C 合同留给后续工作。下一阶段是信息性响应（IV-X-D3-A，IV721–IV740）。

## IV-F178–IV-F181：整改

| 编号 | 处理 |
| --- | --- |
| IV-F178 | `None` 的表述改为“仅有预读、尚未检查任何新请求字节时，可以为 `None`” |
| IV-F179 | “`Fits` 不成立”改为“现有证明无法推出 `Fits`” |
| IV-F180 | 区分通用前提、标签机上的证明、C 对应与见证使用的 `CF` 实例 |
| IV-F181 | 引用清单写明 `numbers_free` 保证的投影与判定，不表示观察唯一 |

<a id="limits"></a>
## 限制

- [`iv-x-d1.md`](iv-x-d1.md) 中的限制全部保留，“真实程序当前状态的观察没有结论”一项由本轮在执行域内回答。
- HAProxy 的请求在读完后才形成交给后端的消息（IV-O384）。流式转发下，正文读到一半时后端可能已经写出一部分，本轮不包括。
- `Joint` 没有要求 HAProxy 在写完前一个响应之后才开始读取下一个请求。模型因此允许更多的组合，结论对它们也成立。
- 客户端写出的后续请求 `vs`、客户端已收到的字节与环境参数仍是观察的参数，它们不是两个程序的状态。
- 没有提前响应与 1xx（IV-X-D3），没有 408、拒绝与异常终止（IV-X-D4）。

<a id="cite"></a>
## 引用清单

| 定理 | 内容 |
| --- | --- |
| `HapPartial.partial`、`HapPartial.ahead_fits` | HAProxy 的部分读取在客户端的下一条消息之内 |
| `NgxPartial.partial_in`、`NgxPartial.carried`、`NgxPartial.ngx_ip_in` | nginx 的部分读取在第三条消息之内；交接的剩余字节 |
| `HccPartial.partial_verdict`、`HccPartial.partial_exists` | 不以 IV-O391、IV-O392 为前提的判定，以及观察的存在 |
| `HccPartial.silent_client`、`HccPartial.silent_server` | `None` 的条件 |
| `HccPartial.numbers_free` | 两组合法编号之间不变的投影只有这些：客户端写出的区间 `iw`、HAProxy 完成的读取 `ir`、两侧的 `ip`，以及 `Safe` 与 `Gap` 两个判定。它不说明完整观察唯一：nginx 一侧完成的读取与各个响应视图没有比较 |
| `MachStop.mach_stops`、`HeadInc.mach_inc_stops` | IV-O411 对标签机成立 |
| `HccPartialWit.partial_run` | 二十种状态的见证 |

引用时必须注明：HCC v1 的固定提交；函数模型；[IV719](#iv719) 的前提与执行域；本文的限制。引用 `Safe` 只得到该观察上的 `¬F`，要对执行本身下结论，还需要观察忠实于执行等条件（SD-II 的 F210）。
