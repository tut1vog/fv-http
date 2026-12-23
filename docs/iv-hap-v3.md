# IV-III-B2：正文处理与阶段精化（IV-F33–IV-F35、IV111–IV120）

对象是 HAProxy 3.5.0 处理请求正文的 C 函数：`h1_parse_msg_data` 和它调用的 `h1_parse_msg_chunks`、`h1_parse_chunk`、`h1_parse_chunk_size`、`h1_skip_chunk_crlf`。本轮用 VST 证明：一次调用就是实现语义中有限的几步。C 写回的状态与剩余长度由这几步决定；没有出错时，返回的字节数与交付的正文也由它们决定。出错的调用返回 0，交付了什么另有说明（[IV-F36](#iv-f36)）。没有使用手写模型、Profile 或 TD-α。

核心结论的形状是：

> C 的一次调用从内存 `m` 到 `m'`，`m` 表示请求 `q`；那么存在事件序列 `ev` 与请求 `q'`，`q` 按 `HStage` 走 `ev` 到 `q'`，`m'` 表示 `q'`。

一次 C 调用可以对应多步，也可以一步没有。`ev` 不含“收到字节”，因为读取发生在调用之外。

## 三个问题

**消除了哪些未经证明的假设？** H8g 由未完成变为机器证明，条件是下面的六个被调函数规范。正文阶段对 `state`、`curr_len`、`body_len` 的赋值、没有出错时消费的字节数与正文字节的顺序，原来靠阅读（H8k4），现在都在 C 的后置条件里。缓冲区回绕不再是例外。头部标签机还多了一条结论：它不会同时留下定长与 chunked 两个标志（`mach_fit`），所以正文合同对头部阶段的要求不是新的前提。

**新增了哪些不可避免的可信前提？** 六个被调函数的规范是假设的，登记为 H8k8。其中最重的是 `h1_parse_full_contig_chunks`：它是连续 chunk 的快路径，规范说它与一般路径一样是有限步运行。`h1_parse_chunk` 去 goto 的改写由差分测试支持，没有证明。结构体 `h1m` 的枚举字段写成 `unsigned char`。

**距离真实程序语义还剩多少层？** 仍是三层，前两层继续变薄：

1. C 函数到函数合同：正文已证明，剩 H8k8；头部剩 H8k1、H8k2；
2. 函数合同到阶段调用：正文已证明（`BodyRun`）；头部剩续读（H8k5）与字段内容（H8k7）；
3. 阶段调用到真实的调用循环：`h1_process_demux` 仍靠阅读（H8j、H8k4）。

IV-F33–IV-F35 是对上一轮结论的收窄，已写进 [`iv-hap-v2.md`](iv-hap-v2.md#iv-f33)：从 C 到阶段结果分两步，第二步是数学定义；出错的位置写明来源；见证只是语义实例。

## IV-F36–IV-F38：证据边界的修正

三项都是 IV-III-B2 评审之后的更正。没有定理改变，改变的是对它们的说法。

<a id="iv-f36"></a>
### IV-F36：成功与出错时的正文交付

`BodySpecs.data_post` 按结束方式分三种。概括成“返回值是消费量，交付的正文与事件一致”只对第一种成立。

| 结束 | 返回值 | 真实的 HTX 内容 | 模型的字节记账 |
| --- | --- | --- | --- |
| `BOk` | `ev` 使用的字节数 | 恰好增加 `b_pay ev` | `ev` 的消费与返回值相等 |
| `BErr` | 0 | 不作承诺 | `ev` 仍记下出错之前走过的步骤与字节，返回值不反映它们 |
| `BLimit` | 0 | 不变 | 没有使用任何字节 |

所以出错之后，`BodyRun` 里的正文是模型的记账，不是 HTX 里真实有的内容。已经写进 HTX 的数据块可能留下，也可能被快路径删掉，合同不作区分。`BLimit` 是资源上限造成的退出，不是对消息格式的判断。`BodyObs.data_run` 本来就分三种陈述，不需要改。

<a id="iv-f37"></a>
### IV-F37：错误位置在证明内部构造，公共合同没有保证

`HapBody.br_size_err0`、`br_crlf_err0` 在证明中取位置 0，也就是出错元素的开头。但 `chunk_post`、`data_post` 的结论写成“存在位置 `p`”，调用者从公共合同得不到 `p = 0`。上一版说“一般路径已准确”，这不成立：准确的是证明内部的那次构造。公共合同中的位置，不论哪条路径，仍是过近似（H8k6）。这里只改登记，不加强合同，因为没有后续结论使用准确的位置。

<a id="iv-f38"></a>
### IV-F38：`body_len` 是模 2^64 的累计长度

`h1m` 把 `q_body` 经 `Int64.repr` 写进 C 字段。`run_fits` 保证 `q_curr < 2^64`，没有保证 `q_body < 2^64`。所以关于累计长度，已证明的是：

> `h1m->body_len` = `q_body` mod 2^64。

剩余长度 `curr_len` 是准确相等。chunked 正文的累计长度没有上界，超过 2^64 字节时 C 字段会回绕，模型中的自然数不会。不补证明：要去掉这个模，只能假设正文总长小于 2^64。

<a id="iv111"></a>
## IV111：审计

| C 函数 | 位置 | 做什么 | 本轮 |
| --- | --- | --- | --- |
| `h1_parse_msg_data` | `src/h1_htx.c` | 选择定长、chunked 或读到关闭；缓冲区满而没有进展时报错 | 证明 |
| `h1_parse_msg_chunks` | 同上 | 先试快路径，再逐个 chunk 循环 | 证明 |
| `h1_parse_chunk` | 同上 | 一个 size 行、一段数据、一个 CRLF，按状态进入 | 证明 |
| `h1_parse_chunk_size` | `h1.h` | size 行；跨越缓冲区末尾时先重新对齐再重试 | 证明 |
| `h1_skip_chunk_crlf` | `h1.h` | 数据后的 CRLF | 证明 |
| `b_peek` 等缓冲区函数 | `buf.h` | 偏移到指针，含回绕 | 证明 |
| `h1_parse_full_contig_chunks` | `src/h1_htx.c` | 连续内存上的快路径 | 假设 |
| `h1_copy_msg_data` | 同上 | 把数据放进 HTX 消息，可以交换两个缓冲区 | 假设 |
| `htx_used_space`、`htx_set_eom`、`buf_room_for_htx_data` | `htx.h` | HTX 的空间与结束标志 | 假设 |
| `b_slow_realign_ofs` | `src/buf.c` | 重新对齐 | 假设 |

读代码时的发现。它们都已写进合同，没有一处说明 HAProxy 接受了不该接受的消息。

| 发现 | 在合同中的位置 |
| --- | --- |
| 一般路径出错时，`err_pos` 是出错元素的开头，不是出错的字节；快路径记录的是字节本身。同样的字节，报告的位置取决于走了哪条路径 | 只在证明内部的构造里；公共合同写“存在一个位置”（IV-F37、H8k6） |
| 缓冲区已满、又从开头开始、出错的是 size 行时，`h1_parse_msg_data` 随后把 `err_pos` 改写为 0 | `data_post` 的 `BErr` |
| 一个还没有结束的 size 行占满整个缓冲区时，C 放弃并报错，语义只是等待 | `data_post` 的 `BLimit` |
| HTX 消息没有空间时，C 什么都不做，也不报错。语义没有对应的事件 | `BFull` |
| `h1_skip_chunk_crlf` 出错且指针已经回绕时，返回的数值偏差一个缓冲区大小。调用者只看正负 | `crlf_err` |
| 出错时，快路径会删掉已经写好的 HTX 数据块，所以出错的调用交付了什么，合同不作承诺 | `pay_rep` |
| C 先检查定长标志。两个标志同时存在时，会把 chunked 正文当作定长读取 | `HeadFit`；`mach_fit` 证明头部阶段不会留下这种状态 |

范围内没有的：只有 `H1_MF_XFER_LEN` 的正文与读到关闭的正文（请求不会出现）、响应、trailer（H8k2）。

<a id="iv112"></a>
## IV112：环形缓冲区

`Ring.v` 的 `ring b size l`：缓冲区 `b` 从 `head` 开始的内容是字节序列 `l`，是否回绕不出现在外面。合同都以 `l` 与偏移 `ofs` 陈述。`W l ofs` 是 `ofs` 之后的字节，它就是请求的缓冲区 `q_buf`。

重新对齐与交换缓冲区都可能改变 `head`，所以合同写的是：长度不变，`ofs + used` 之后的字节就是 `q'` 的缓冲区。已经消费的字节不作承诺（`BRep`）。

没有描述分配器，也没有描述 HTX 的内部布局。HTX 消息是一个抽象谓词，参数是它携带的正文。

<a id="iv113"></a>
## IV113–IV118：函数合同

代码在 `implementations/haproxy/theories/Verif/`，纯定义在 `model/HapBody.v`。

| 任务 | 定理 | 内容 |
| --- | --- | --- |
| IV113 | `Verif_buf.body_crlf` | 返回值满足 `CrlfRet`；指针可以在 CR 与 LF 之间回绕 |
| IV114 | `Verif_size.body_parse_chunk_size` | 整个函数（含重试循环）返回值满足 `SizeRet`，成功时 `*res` 是 size；字节序列不变 |
| IV115 | `BodySpecs.data_post`、`HapBody.BStop` | 结束方式的分类，见下表 |
| IV116 | `Verif_data.body_parse_msg_data` | 总合同：`BodyRun`、`BRep`、`data_post` |
| IV117 | 同上，经 `HapBody.br_data` | 定长正文的一次调用至多是一步 `SData`；长度减到 0 时状态变为 `MDone` |
| IV118 | `Verif_chunk.body_parse_chunk`、`Verif_chunks.body_parse_msg_chunks` | size 行、数据、CRLF 的状态传递；`curr_len` 与没有出错时的返回值逐一对上，`body_len` 对到模 2^64 |

**一次调用的结束方式。**

| 结束 | C 的表现 | 语义 | 位置与内容 |
| --- | --- | --- | --- |
| `BOk` | 返回使用的字节数，不改错误字段 | 没有错误；停在等待、没有空间、正文结束，或轮到 trailer | 交付的正文增加 `b_pay ev` |
| `BErr` | 返回 0，置错误标志，写 `err_state`、`err_pos` | 同一阶段的 `EvErr` | `err_pos` 是某个位置，或被改写为 0；真实交付的正文不作承诺 |
| `BLimit` | 同上 | 没有错误，请求在等待 | 只在 `ofs = 0`、没有使用任何字节时出现；HTX 内容不变 |

`BLimit` 是 C 与语义真正不同的一处。它是资源上限造成的拒绝，不是对消息格式的判断，所以语义没有把它写成错误。

<a id="iv119"></a>
## IV119：接到请求的运行

| 定理 | 内容 |
| --- | --- |
| `HapBodyObs.run_ready`、`run_fits` | 从请求开头的任何运行之后，只要请求在正文中，合同对它的要求都成立：两个标志恰有一个、状态与标志一致、`q_curr` 放得进 C 的字段。对 `q_body` 没有这个结论（IV-F38） |
| `MachObs.mach_fit`、`mach_ready` | 头部标签机满足上面两条定理对头部阶段的要求 `HeadFit`。前提是 `mcfg_ok`（H8k1） |
| `BodyObs.data_pre` | `h1_parse_msg_data` 的前置条件中，关于请求的部分由此前的运行推出 |
| `BodyObs.data_run` | 调用之后仍是同一个请求的运行：在模型的记账中，每个字节要么已消费，要么还在缓冲区；`HapObs` 的不变式保持；错误是最终的；`BLimit` 时运行以等待继续。真实 HTX 的内容按三种结束分别陈述 |
| `BodyObs.data_done` | 调用读完正文时，请求就是 `hrun_done` 描述的那一个，交付的内容就是它的正文 |

`mach_fit` 在 `h1/` 中证明，正文合同在 VST 中证明。两边使用同一份 `model/`，但是是两次构建，没有一个内核同时检查两者。

<a id="iv120"></a>
## IV120：审计

**非空性。** `ends_ok`、`ends_err`、`ends_limit` 给出三种结束各一个实例：前置条件的纯部分、运行与后置条件同时成立。第一个实例依次读完一个 size 行、三个字节的数据、CRLF，然后停在下一个 size 行。`wit_before` 说明这个起点由一次运行到达。这些实例用小的头部阶段 `toy_stages`，是语义实例，不是真实执行。

**假设的函数规范（H8k8）。**

| 函数 | 假设 | 影响 |
| --- | --- | --- |
| `h1_parse_full_contig_chunks` | 从 size 行开始，结果是 `BodyRun`，写回方式与一般路径相同 | 快路径上的一切结论 |
| `h1_copy_msg_data` | 交付所要求字节的一个前缀，后面的字节保留 | 正文内容与长度 |
| `b_slow_realign_ofs` | 字节序列不变，头部移到指定位置 | 回绕的 size 行 |
| `htx_set_eom` | 不改正文，不置错误标志 | 正文结束时的标志 |
| `htx_used_space`、`buf_room_for_htx_data` | 返回某个数，不改内存 | 只影响何时停下，不影响结论 |

**改写。** 正文函数中只有 `h1_parse_chunk` 需要去 goto。`same_buf`、`same_body` 证明其余函数在两份代码中的 Clight 相同。`scripts/difftest` 现在也比较 `h1_parse_chunk`：种子 1 跑 30 万例，种子 2 跑 10 万例，比较返回值、`h1m` 的全部字段、HTX 计数、交付的字节与缓冲区，没有差异；三个人为变异都在 10 例之内被抓到。

**公理。** `check-assumptions.sh semantics` 审计 24 条定理，只有 VST 自带的经典公理。`model/` 中的定理是封闭的。`check-assumptions-h1.sh` 审计 49 条。

**候选独立性。** 新文件只加载 CompCert、VST 与 `model/`，由 `check-iv-layers.py` 检查。`make semantics` 的加载路径上没有 fv-http。HAProxy 实现语义的版本由 0.2 升为 0.3。

| 行 | 本轮之前 | 现在 |
| --- | --- | --- |
| H8g 正文函数 | 未完成 | 机器证明，以 H8k8 为条件 |
| H8k4 阶段与调用的对应 | 未完成 | 未完成，缩小到 `h1_process_demux` 怎样调用与删除字节 |
| H8k6 正文错误的位置 | 未完成 | 未完成。公共合同的位置仍是过近似；一般路径在证明内部的构造取元素开头（IV-F37） |
| H8k8 六个被调函数 | 没有登记 | 未完成 |

**阶段覆盖矩阵。** 这是 IV-III-B2 结束时的状态。更新后的矩阵见 [`iv-hap-v4.md`](iv-hap-v4.md#iv130)。

| 阶段 | C 证明 | 接口 | 与 `HStage` 的连接 | 还差 |
| --- | --- | --- | --- | --- |
| 请求行与头部，全新的调用 | 有，带前提 | `WRES` | 机器证明 | H8k1、H8k2（入口）、H8k7 |
| 请求行与头部，等待之后的续读 | — | — | — | H8k5 |
| 头部之后的检查 | — | `mpost`，任意函数 | 机器证明，对任意检查 | H8f |
| size 行、chunk 数据、CRLF | 有，含回绕 | `SizeRet`、`CrlfRet`、`BodyRun` | 机器证明 | H8k8、H8k6（错误的位置） |
| 定长正文 | 有 | `BodyRun` | 机器证明 | H8k8 |
| trailer | — | `tlast` | 机器证明，从标签机开始 | H8k2 |
| 调用循环 | — | — | 阅读 | H8j、H8k4 |

全部是部分正确性：没有证明这些函数会返回（H8h3）。

**下一步。** IV-III-C1：等待之后的续读（H8k5）、请求状态与字段内容的保持（H8k7）。然后是 IV-III-C2（调用者与联合运行）与 IV-III-FINAL。
