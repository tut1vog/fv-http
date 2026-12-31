# IV-XIV-D2-C2：分块响应（IV1096–IV1103）

**结果（待评审）。** 在 HAProxy 3.5.0 与 nginx 1.31.10 的函数模型上，响应方向的分块进入了连续请求的执行模型：

1. **nginx 可以分块写出响应，HAProxy 边读边以自己的分块转发。** 每一时刻，HAProxy 读到的内容都是 nginx 写出内容的前段，位置在 nginx 的同一条响应之内；读完时恰好是全部内容（`DeltaMixJoint.now_in`）。
2. **响应的归属在传输过程中保持。** 每一个已写给客户端的字节，都属于为某个请求生成的响应；来源是 nginx 的哪一条响应也有记录（`DeltaMixAll.mix_going`、`DeltaMixAll.mix_passed`）。
3. **安全定理重新组合。** 连续请求、分块请求、按长度或分块的流式响应、HAProxy 的拒绝、客户端部分接收与连接关闭，可以出现在同一条历史中，没有 SD 2.0 失步（`DeltaMixSafe.mix_no_desync`、`DeltaRecv.recv_no_desync`、`DeltaCliRead.cli_no_desync`）。
4. **客户端读完整条响应已有登记**（IV-O464）。它读完的恰好是 HAProxy 的一条响应，从起点到末尾，属于客户端数到的请求；登记之后仍没有失步（`DeltaCliWhole.whole_there`、`DeltaCliWhole.whole_no_desync`）。

**三项最重要的限制：**

- **按目前阅读的源码，出厂的 `nginx.conf` 不会写出分块响应。** 出厂配置只提供静态文件与错误页面，两者都带 `Content-Length`。所以本阶段的分块响应扩大了模型的覆盖，但它在“软件的默认配置”之外，见[下文](#default)。这一点请评审时确认。
- 客户端读取的定理沿用 D2-C1 的两个未证明的前提（IV-O462、IV-O463）。
- 分块响应的 trailer 没有步骤。

仍然不能宣称默认配置的真实部署不存在请求走私。

<a id="texts"></a>
## IV1096、IV1097：文本与部分读取

| 内容 | 定理 |
| --- | --- |
| nginx 的分块响应：头部以 `Transfer-Encoding: chunked` 代替长度，内容分成任意大小的分块。不用于 `HEAD`、204、304 | `DeltaRespText.ngx_chk`、`DeltaRespText.Chk_resp` |
| HAProxy 的读取器恰好停在 nginx 写完的位置，得到相同的内容，不论后面接什么 | `DeltaRespText.one_chk` |
| HAProxy 写给客户端的文本，按严格语法恰好是一条响应 | `DeltaRespText.chk_strict` |
| 按长度读到的响应不会以分块写出，分块读到的不会按长度写出 | `DeltaRespText.len_not_chk`、`DeltaRespText.chk_not_out` |
| 只读到一部分时，取出的内容是 nginx 写出内容的前段；读到末尾时是全部 | `DeltaRespPart.front_read`、`DeltaRespPart.whole_read`、`DeltaRespPart.read_in` |

HAProxy 写出的分块不必与 nginx 的相同：nginx 的一个 5 字节分块，HAProxy 可以写成 2 字节与 3 字节两个。

<a id="steps"></a>
## IV1098：执行模型

没有新的程序模型，只在原有的步骤关系中增加构造子：

| 程序 | 新步骤 | 内容 |
| --- | --- | --- |
| nginx | `DeltaSeqNgx.SqChunked` | 以分块写出一条响应。何时允许回答、请求的方法与编号，条件与按长度的回答相同 |
| HAProxy | `DeltaMixHap.FOpenC` | 读到分块响应的头部，写出自己的头部 |
| HAProxy | `DeltaMixHap.FReadC` | 读入分块的一段：大小行、内容、行尾、最后的分块 |
| HAProxy | `DeltaMixHap.FPutC` | 写出自己的分块的一段。内容不得超过已经读到的；只有全部读完之后才能写最后的分块 |
| HAProxy | `DeltaSeqHap.XPutC` | 一次写出整条分块响应 |

读入与写出是两个独立的步骤，两者之间的差就是 HAProxy 已读未发的内容。中途停止沿用 `FStop`，没有与停止写出合并。

`XPutC` 没有要求请求的方法不是 `HEAD`，比程序允许得多。这不影响结论：结论对所有允许的执行成立。

总长未知时，表示分块响应的事实以“没有已知长度”（`BEnd`）记录边界。安全性判定不读取这个标记。

<a id="whole"></a>
## IV1100、IV1101：读完整条响应

D2-C1 只登记客户端的部分读取。原因是，响应的字节全部生成之后、传输步骤结束之前，模型仍把它记为“正在传输”；如果此时客户端一侧关闭，它会被记为“已放弃”，而客户端可能已经收到全部内容。

处理方法是修正记录，不修改程序的步骤：

- `DeltaClose.close`：字节全部生成的响应记为已经结束。这样的表仍满足全部条件，并随执行只增不改（`DeltaClose.sound_close`、`DeltaClose.on_close`）；
- `DeltaCliWhole.close_step`：字节全部生成之后，没有步骤再增加字节；传输步骤结束时，记录的文本就是这一条；
- `DeltaCliWhole.whole_there`：客户端读完的一条，恰好是 HAProxy 的一条响应，全部字节都已实际写出。

登记的内容是：整条响应的 `Got`（完整）、每个字节的 `Used`，以及客户端此后是否还等待同一请求的响应（`Then_`）。D2-C1 已登记的行为全部保留；唯一的变化是上述情形中 `Put` 的状态，由“已放弃”或“进行中”改为实际的状态（`DeltaCliWhole.whole_keeps`）。

<a id="witness"></a>
## IV1099、IV1103：见证

客户端发出一个分块的 `POST`，nginx 以分块回答，内容是一个 5 字节的分块。

| 时刻 | HAProxy 从 nginx 读到 | HAProxy 写给客户端 | 定理 |
| --- | --- | --- | --- |
| 部分转发 | 头部、大小行与 2 字节内容 | 自己的头部与一个 2 字节的分块；`Put` 为“进行中” | `DeltaRespWit.Halfway` |
| 转发完整 | 全部 | 再写 3 字节的分块与最后的分块；`Put` 为“已结束” | `DeltaRespWit.chunks_whole` |
| 另一条历史：中途停止 | 其余字节到达，但没有被读取 | 停在第一个时刻；`Put` 为“已放弃” | `DeltaRespWit.chunks_cut` |

客户端读取的见证沿用 D2-C1 的历史：第一条响应的 43 字节被完整读取，第二条被读到 7 字节后中断，两者都登记，没有失步（`DeltaCliWholeWit.reads_both`）。

这些是函数模型上的运行，没有向真实程序发送数据。

<a id="domain"></a>
## IV1102：扩大后的执行域

| 要求 | 依据 |
| --- | --- |
| 旧域包含在新域中 | 步骤关系只增加构造子，原有步骤没有改动。D2-B2 与 D2-C1 的定理以相同的陈述在扩大后的步骤上重新证明 |
| 有可达的新历史 | `DeltaRespWit.chunks_whole`、`DeltaRespWit.chunks_cut`；它们的响应不是按长度写出的（`DeltaRespWide.chunks_new`） |
| 旧历史上的观察不变 | 事实与行为的定义相同。nginx 没有以分块回答的历史中，HAProxy 任何时刻都不在分块响应之内（`DeltaRespWide.lengths_only`） |
| 安全性独立判断 | 上述无失步定理没有新增前提 |

第一项由步骤的定义直接得到，没有单独的嵌入定理。

<a id="default"></a>
## 默认配置下是否出现

nginx 在响应长度未知、HTTP/1.1、`chunked_transfer_encoding` 开启时写出分块（`ngx_http_chunked_header_filter`）。按出厂的 `conf/nginx.conf`：

| 来源 | 长度 |
| --- | --- |
| 静态文件（`location /`、`/50x.html`） | 已知 |
| 内置错误页面 | 已知 |
| `gzip`、`autoindex`、SSI、代理与 FastCGI | 出厂配置没有启用；启用后长度可能未知 |

这是阅读源码与配置得到的结论，没有机器检查的证明。HAProxy 的默认配置对分块响应没有限制，上游是别的程序时会遇到。

## 与 `part_side` 的关系

PR 1066 的裁决要求流式响应优先使用 `TRPart1.part_side`。IV 沿用 SD 2.0 的行为定义，没有直接使用它，也没有使用 `pledge1`。登记的方式与 `part_side` 相同：完整读取之前，已读到的字节就登记为实际消费。分块响应中同样如此，没有把消费推迟到响应读完。

## SD 2.1 的来源记录

| SD 2.1 需要的记录 | 模型中的位置 |
| --- | --- |
| 分块响应来自哪一次读取 | `n_rd`、`wv_src`，与按长度的响应相同 |
| 代理取用的内容 | `cp_d`（已读到的内容）与 `n_k`（消耗的字节） |
| 代理写出的内容 | `cp_w`，已证明是 `cp_d` 的前段（`DeltaMixHap.Chk_got`） |
| 客户端实际使用的字节 | `Half` 与 `c_whole` 的位置，来自客户端自己的解析 |

没有证明这些记录满足 SD 2.1 的 `Registers`，本阶段不作这个结论。

## 义务

| 编号 | 内容 | 状态 |
| --- | --- | --- |
| IV-O464 | 客户端读完整条响应登记为完整读取 | 已完成，建议关闭 |
| IV-O465（新） | 分块响应的 trailer：nginx 只在被要求时写出，HAProxy 转发它的步骤没有建模 | 未处理 |
| IV-O466（新） | 出厂配置下 nginx 不写出分块响应，只有源码阅读的依据 | 未证明 |

IV-O444、IV-O449、IV-O451、IV-O456、IV-O458、IV-O459、IV-O461、IV-O462、IV-O463 没有变化。IV-O456 的范围随之扩大：HAProxy 读取与写出分块响应的步骤同样由阅读源码得到，没有 C 级证明。

以下条件沿用，仍是未完成的覆盖义务：HTTP/1.0（D3），以关闭连接为末尾的响应与连续请求的组合，`CONNECT`、`Upgrade`、absolute-form，一条客户端连接与一条上游连接，连接上总字节数的上限。

全部定理没有公理。
