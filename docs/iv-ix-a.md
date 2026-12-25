# IV-IX-A：第二跳的 HF 连接运行（IV443–IV456）

IV442 的裁决是进入组合迁移，第一步只做第二跳：先把 nginx 到 HF 的定理推广到实际文本，再为 HAProxy 到 nginx 的连接构造一条 HF 运行。HF 与 HS 的定义没有改动。

**得到的结论。** 设 `HapToNgx.Hops` 成立（与 [IV413](iv-viii-c.md#iv413) 相同，没有增加条件）。

| 定理 | 内容 |
| --- | --- |
| `HapToNgxHF.second_hop_run` | HAProxy 与 nginx 之间的连接是一条 HF 连接运行 `JRun`。HF 客户端写出的恰好是内核从 HAProxy 接受的字节；HF 服务器从 HAProxy 的实际文本中依次取走两个请求，每次停在 nginx 停下的位置；这条运行的 SD 1.0 观察就是 `HapToNgx` 对 nginx 的观察 |
| `HapKeep.reused_persists` | 后端连接上，后面还附着了别的消息的每个请求，读出来都满足 RFC 9112 §9.3 的持久条件。对任意有限运行与任意多个消息成立 |
| `HapToNgxHF.both_hops_run` | 两跳各有一条 HF 连接运行，并列成立；第二跳取走的每个请求，追溯到第一跳取走的一个请求，内容对应，来源不同，次序保持 |

**没有得到的结论。**

- 这不是一条 HF 代理的运行。两条连接运行之间的联系是内容与来源的对应，没有陈述何时转发、怎样回答、响应怎样返回。
- 第一跳的部分沿用 `HapSafe.hap_safe` 的条件：连接模式的历史、标志字的读法，以及一个写出了已到达字节的客户端。第二跳不需要这些。
- 流的调度规则（IV-O390）与两个函数模型仍是前提。

## 每轮三问

1. **消除了哪些尚未证明的假设？** nginx 到 HF 的路线原来只适用于 `ser q`，现在适用于任意合法文本。它要求第一个请求持久，这一条在第二跳上不再是假设，由 HAProxy 复用连接这一事实推出。第二跳的 HF 客户端也由定理给出。
2. **哪些新定理可以直接引用？** 见[引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** 没有新增。见 [IV454](#iv454)。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 在模型与列出的前提之内：HAProxy 只有在自己写出的请求允许连接保持时，才在同一条后端连接上写出下一个请求（RFC 9112 §9.3；§9.6 规定客户端发送 `close` 之后不得再在该连接上发送请求）。

## 任意文本的读取（IV443、IV444、IV448）

`implementations/lifecycle/NgxTextHF.v`。`NgxTextHF.Text u q` 说严格 RFC 语法把 `u` 读成 HTTP/1.1 请求 `q`，不论 `u` 怎样写成。文本没有被改写或规范化。

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| IV443 | `NgxTextHF.ngx_texts_taken` | 对 nginx 的每个给定的连续双请求执行，HF 服务器有一条运行，经过每个中间状态，依次取走两个请求 |
| IV443 | `NgxTextHF.text_taken_ser` | 文本是 `ser q1`、`ser q2` 时，就是原来的 `NgxTwoHF.TwoTaken`。原定理与陈述都没有改动 |
| IV443 | `NgxTextHF.texts_taken_iff` | 第一个请求持久，当且仅当这样的运行存在 |
| IV444 | `NgxTextHF.texts_cover` | 对任何作为文本序列开头的字节串，都有一个 HF 客户端恰好写出它；除最后一个之外的请求不能说 `close` |
| IV448 | `NgxTextHF.ngx_texts_safe` | 客户端写出的字节覆盖到达的字节时，两端合成一条 `JRun`，它的观察等于 `NgxTwoSafe.ngx_obs`，没有链式走私，两个请求都已完整写出 |

HF 允许这样做的依据是 `HFClientConn.K_start`：客户端可以写出任何满足 `ReqOctets strict` 的文本，不限于 `ser`。

## 输出为什么持久（IV445–IV447）

`implementations/lifecycle/HapKeep.v`。HF 服务器不会读取一个不持久的请求后面的内容。直接假设 HAProxy 的第一段输出持久，就是把需要证明的内容写成前提，所以改为从连接复用推出。论证分四步：

1. `HapKeep.left_clean`（IV445）：HAProxy 重写 `Connection` 的值之后，剩下的元素中没有 `close`，也没有 `keep-alive`。元素按 RFC 9110 §5.6.1 的列表语法划分，引号内的逗号不算分隔。
2. `HapKeep.closes_iff_own`、`HapKeep.persists_iff_own`（IV446）：因此写出的请求不持久，当且仅当 HAProxy 自己加了一行 `connection: close`。
3. `HapKeep.open_done`、`HapKeep.open_closes`（IV447）：流写完时的模式是消息的函数，与缓冲区怎样腾出空间无关；模式没有变为关闭，就没有这一行。
4. `HapKeep.reused_open`（IV447）：连接只有在前一个流的模式没有变为关闭时才变为空闲（`HapBack.keeps`，取自 `h1s_destroy`），所以除最后一个外，每个消息的模式都没有变为关闭。

第 4 步看的是模式，不是文本。二者可以不同：`HapToNgxHFWit.silent_close` 中，后端要求关闭，而配置让 HAProxy 假装保持连接（`p_fake_ka`），文本里没有 `close`，读出来是持久的，但模式已经是关闭，后面不会再附着消息。反过来的情况，即模式没有关闭而文本说 `close`，由上面的定理排除。

## 第二跳与两跳并列（IV449–IV451）

`implementations/lifecycle/HapToNgxHF.v`。

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| IV449 | `HapToNgxHF.second_client` | 代表 HAProxy 一侧的 HF 客户端。它写出的恰好是 `b_sent`；它开始写的每个请求都是对应附着消息的文本，并与该消息的客户端请求对应 |
| IV450 | `HapToNgxHF.second_hop_run` | 与 nginx 的执行合成一条 `JRun`，结论见 `HapToNgxHF.Second` |
| IV451 | `HapToNgxHF.both_hops_run` | 与第一跳的 `JRun` 并列 |

**各层字节保持区分。** 客户端写出的是内核接受的字节 `b_sent`；到达的字节 `t_rcv` 是它的前缀；nginx 读入的字节又是 `t_rcv` 的前缀，HF 服务器收到的正是这一部分。三者没有被当作相等。第二个请求之后的字节保留在 HF 服务器的输入中。

**`HapToNgxHF.Follows12` 的内容。** 第二跳的第 `i` 个请求与第一跳的 `m` 号请求之间，有 `HapToNgx.Traced i m`（四条运行记录）与 `HapForward.FwdCorr`（方法、目标、版本、正文、保留字段）。来源由序号确定，不比较内容。

## 审查与见证（IV452、IV453）

**前提审查（IV452）。** 本轮没有给 `Hops` 增加字段。新定理的其余条件如下：

| 条件 | 说明 |
| --- | --- |
| `c_persist c = true` | HF 客户端的参数：它声明支持持久连接 |
| `k_proxy d = false` | HF 服务器一侧是 nginx，按源服务器读取。第一跳对这个参数没有限制 |
| 第一跳的 `ExeM`、`HeadFlags` 与客户端 | `HapSafe.hap_safe` 原有的条件，只用于 `both_hops_run` |

没有条件提到第二跳的 `ReqPersists`、消息边界或安全结论。

**见证（IV453）。** `HapToNgxHFWit.both_twice` 是两个完全相同的 POST，`HapToNgxHFWit.both_get` 是一个 POST 与一个 GET。两者都同时满足 `both_hops_run` 的全部条件，包括第一跳的连接模式历史，两跳的 HF 运行都存在。两个相同的 POST 写出相同的文本，来源仍分别是 0 与 1。它们是函数模型的运行，不是真实程序的运行。

`HapToNgxHFWit.left_ex` 给出 `Connection` 值重写的四个例子，包括引号内的 `close`。`HapToNgxHFWit.asked_close` 与 `HapToNgxHFWit.silent_close` 说明 `HapKeep.Open` 不是恒真。

<a id="iv454"></a>
## IV454：可信前提

没有新增义务。第二跳用到的是 IV-O380 到 IV-O390 与 nginx 的 IV-VI-D 清单，变化只有两处：

- IV-O387（连接模型）现在承担更多责任：输出持久的结论依赖其中 `keeps` 对 `h1s_destroy` 的转录，具体是“模式不是关闭”这一项。
- IV-O382（W 的模型）现在还通过 `Connection` 值的重写与 `h1_update_req_conn_value` 的转录支持持久性结论。

这两处是函数模型与真实代码之间尚未验证的证明义务：真实程序中，模式为关闭的流不会使连接变为空闲；模式确定之后，输出的 `Connection` 行不再变化。它们来自源码转录，没有 C 层的证明。

<a id="f118"></a>
## IV-F118 到 F121：评审整改

**范围不同的两个结论（IV-F118）。** `HapKeep.reused_persists` 对后端连接的任意有限运行、任意多个消息成立。`HapToNgxHF.second_hop_run` 只对 nginx 恰好接受的两个请求成立，因为 nginx 一侧的执行（`NgxTwo.TwoExec`）只有两个请求。前者的一般性不能转移给后者。

**第二跳的 HF 客户端是构造出来的（IV-F119）。** `HapToNgxHF.second_client` 说存在一个 HF 客户端运行，它写出的恰好是 `b_sent`。它没有说 HAProxy 后端的每个发送步骤对应 HF 客户端的一个步骤，也没有说两者在时间上对应。HAProxy 后端对 HF 客户端的逐步精化没有证明。

**三个事实要分开（IV-F120）。**

| 事实 | 性质 | 模型中的表达 |
| --- | --- | --- |
| 文本允许保持连接 | 协议语义 | `ReqPersists false a` |
| 实现决定保持连接 | 内部状态 | `HapKeep.Open` |
| 连接再次被使用 | 执行事件 | 日志中后面还有消息 |

已证的蕴含是：再次被使用推出模式没有关闭（`HapKeep.reused_open`），模式没有关闭推出文本允许保持（`HapKeep.source_persists`）。第二个蕴含的逆不成立，反例是 `HapToNgxHFWit.silent_close`；因此协议允许保持，不能推出实际复用。

**与 HF-III-H1 的兼容（IV-F121）。** #690 扩展了 HF 的服务器运行：状态多了字段 `s_pre`（在正文读完之前已经写出的响应），并多了步骤 `W_early`。复核结果：

- `NgxTextHF.v` 中两处写明状态的地方补上空的 `s_pre`，其余证明没有改动。定理的陈述没有改动，也没有增加前提。
- 本轮构造的服务器运行只有到达与读取的步骤，没有 `W_early`，`s_pre` 始终为空。
- 结论是存在这样的运行，因此新增的步骤不影响它。本轮没有说明 nginx 或 HAProxy 是否会在读完正文之前响应。

<a id="iv455"></a>
## IV455、IV456：下一步

**已具备的条件。** 请求方向上，两跳都有 HF 连接运行，内容与来源对应已证。

**离 HF 的完整代理定义还缺：**

1. 代理对单个请求的义务：删除 `Connection` 列出的字段、添加 `Via` 等。D 与 W 的模型已经给出输出，可以逐条核对，不需要新的执行语义。结果可能是符合，也可能是明确的差异。`Connection` 列出的字段是否被转发，目前登记在 IV-O386。
2. 响应方向：后端读取响应、向客户端写回，以及响应与请求的对应。没有任何模型，工作量最大。
3. 转发的时机与连接的结束。

**建议：** 下一步做第 1 项，作为 IV-IX-B：把 HAProxy 输出的请求与 HF 中代理转发请求的规则逐条核对，每条给出定理、反例或明确的开放项。不改 HF 的定义，不进入响应方向。

**裁决：** 通过，批准进入 IV-IX-B（IV457–IV486）。响应方向等 IV486 再决定。

<a id="cite"></a>
## 引用清单

| 定理 | 内容 |
| --- | --- |
| `HapToNgxHF.second_hop_run`、`HapToNgxHF.both_hops_run` | 第二跳的 HF 运行；两跳并列 |
| `HapToNgxHF.second_client` | 写出 HAProxy 实际字节的 HF 客户端 |
| `HapKeep.reused_persists`、`HapKeep.reused_open` | 被复用的连接上，前面的请求都持久 |
| `HapKeep.left_clean`、`HapKeep.persists_iff_own` | `Connection` 重写的结果；输出持久的充要条件 |
| `HapToNgxHFWit.silent_close` | 文本允许保持连接，而模式已经关闭；协议允许保持不能推出实际复用 |
| `NgxTextHF.ngx_texts_taken`、`NgxTextHF.texts_taken_iff`、`NgxTextHF.ngx_texts_safe` | nginx 对任意两个合法文本的 HF 运行 |
| `NgxTextHF.texts_cover` | 写出任意合法文本序列的开头的 HF 客户端 |

引用时必须注明：两个实现的函数模型，IV-O390 的调度规则，单客户端连接与单后端连接，请求方向，nginx 接受了两个请求。
