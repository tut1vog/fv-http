# DELTA-III-C2：分块正文执行域上的一般证明与通信事实

[DELTA-III-C](delta-iii-c.md) 把分块的请求正文放进了两个 nginx 角色的执行，但一般定理只有请求方向（DELTA-O39）。本阶段不增加软件，也不扩大协议范围，只把 DELTA-II-B、II-C 已有的结论接到新的执行域上。

| 问题 | 结果 |
| --- | --- |
| 响应方向在新执行域上成立吗 | 成立。源站给出的每个响应对应代理写出的同序号请求，代理读到的与源站给出的边界相同：`BodyAgree.body_gave`、`BodyAgree.body_response_agree` |
| 复用连接时，前一个事务结算了吗 | 结算了，两者的字节分开：`BodyAgree.body_settled` |
| 写给客户端的响应来自哪里 | 每个都可以追溯到自己的客户端请求，或者由代理自己生成：`BodyAgree.body_passed_on`、`BodyAgree.body_own_made` |
| 通信事实与到 SD 2.0 的映射能用吗 | 能用，仍是同一个接口，`cfact` 没有改动：`BodyFacts.jsays`、`BodySD.Facts_D`、`BodySD.Deeds_D` |
| 原来的执行域呢 | II-A 至 II-C 的执行域包含在新执行域内：`BodyAgree.old_domain_body`。III-B 中双方都可以拒绝的联合执行，每个可达状态在新的联合执行中可达（DELTA-F22）：`BodyAgree.both_is_body`；它不说这些状态满足 `BodyPair.BodyDomain` 的其他条件 |
| DELTA-O39 | 关闭 |

结论都是函数模型之间的，不是关于 C 程序的，也不是 SD 2.0 的安全结论。没有运行过真实软件。检查脚本是 `scripts/check-delta-i.sh`。

用户裁决 **A**（2026-12-30）。依据、裁决与余下的条件见[第八节](#delta80)。

<a id="delta71"></a>
## 一、执行域之间的关系（DELTA71、DELTA-F22）

| 执行域 | 客户端正文 | 拒绝 | 与新执行域的关系 |
| --- | --- | --- | --- |
| `ReuseAgree.Domain`（II-A、II-B、II-C） | 定长 | 没有 | `BodyAgree.old_domain_body`：每个状态都在新执行域内 |
| `BothRefuse` 的联合执行（III-B） | 定长 | 双方都可以 | `BodyAgree.both_is_body`：每个可达状态在新的联合执行中可达 |
| `BodyPair.BodyDomain`（新） | 定长或分块 | 双方都可以 | — |

嵌入在状态上是恒等的，所以通信事实逐项相同，不需要投影。对第一行的执行域，步骤与历史也对应：`BodyAgree.old_step_run`、`OldPair.old_hist`。

第二行只是可达状态的包含。它没有给出 `ChunkPass.Sent`，所以不能说 III-B 的所有执行或历史都已满足 `BodyPair.BodyDomain`；要对其中的一个状态使用本报告的一般定理，须另外给出这个条件。

新执行域的条件有两个，都是对一个状态说的：

| 条件 | 含义 | 归属 |
| --- | --- | --- |
| 可达 | 代理是 `NgxProxyChunk.nginx_proxy_body`，源站是 `NgxChunk.nginx_body`，二者只由字节传输连接 | — |
| `ChunkPass.Sent` | 正文若来自分块，内容长度小于 $2^{63}$。原来还要求带版本、头部能由严格的发送方写出，已由 [DELTA-III-D](delta-iii-d.md) 去掉 | DELTA-O41 |

第二条不约束客户端的其他请求：它们可以被拒绝、没有读完，或者不合文法。一个状态满足条件，则它之前的状态都满足（`BodyPair.body_domain_front`）。另外沿用 DELTA-II-A 的函数合同。

**响应正文的长度不是条件（DELTA-F30）。** 原来的第三个条件 `BodyPair.Counted` 说：凡能解释源站给出的某段响应文本的合法响应，正文长度都小于 $2^{63}$。DELTA-O13-D、O13-E 把长度的范围写进源站的规则之后，它是推出来的：

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `BodyPair.origin_counted` | 单独的源站角色（不含拒绝），每个可达状态满足 `Counted` | 没有，不涉及对端，也不用函数合同 |
| `BodyPair.body_counted` | 含分块与拒绝的联合执行，每个可达状态满足 `Counted` | `ChunkPass.Sent` 与原有的函数合同 |

源站的规则只约束它生成时的那个响应；文本相同的其他合法响应也受约束，因为相同的文本给出相同的正文长度（`BodyPair.text_length`）。

第二条仍然用到 `ChunkPass.Sent`，不是只由可达推出：它用来排除源站对 HTTP/0.9 形式的请求的回答（`NgxRefuse.LNine`）。那种回答没有头部，模型允许它是任意字节，碰巧读作一个更长的响应也不排除。代理写出的请求总带版本，但由 HTTP/0.9 形式的客户端请求产生的那些还没有证明（DELTA-O38）。`ChunkPass.Sent` 本来就是执行域的条件，所以删去 `Counted` 没有换来新的条件。只由可达推出 `Counted` 仍未证明，留到 DELTA-O38 再审。

**没有关于连接总字节数的条件。** DELTA-O13-B、O13-C 为定长请求去掉了它，这里对两个方向同样去掉，包括分块的请求。按长度读的正文，长度的范围由 nginx 的读取给出（`ChunkPass.held_length`）；由分块正文得到的长度是各块之和，模型对它没有上限，所以留下逐请求的条件。真实的 nginx 用 `off_t` 累计它，默认配置还会拒绝超过 1 MiB 的正文，但拒绝在模型中是允许，不是必然（DELTA-O37）。

这个逐请求的条件登记为 DELTA-O41（[第九节](#c3)）。

说到客户端**那一串消息**的两条定理（`ChunkPass.body_kept` 与 `ChunkReads.places`）原来另有条件：对每个以分块读取的请求，从它的第一个字节起，后面的全部字节在计数范围内。DELTA-F31 已把它删去，见 [`delta-ii-a.md`](delta-ii-a.md#delta-o13)。

<a id="delta72"></a><a id="delta73"></a>
## 二、响应的写方与读方（DELTA72、DELTA73）

源站的模型可以读分块的正文，但在这个组合里从来读不到。这不是假设，是推出来的：代理总是写 `Content-Length`，不写 `Transfer-Encoding`，于是源站从不对分块的正文起步（`BodyPair.sent_no_chunk`、`NoChunk.chunked_line`）。所以源站在任何时刻只有两种情形（`BodyPair.pair_inv`）：

- 它是原来的源站；
- 它拒绝了代理最后送来的那个请求，拒绝的响应就是对这个请求的回答，之后连接不再使用（`BodyPair.refusal_sent`）。

响应方向原来的证明只用到“源站的第 $n$ 个响应对应代理的第 $n$ 个请求”。把这一点单独提出来（`RespAgree.Linked`、`BodyPair.body_linked`），原来的证明就可以直接用在新的执行域上，没有为分块另写一套。

| 定理 | 内容 |
| --- | --- |
| `BodyAgree.body_gave` | 源站的第 $n$ 个响应对应代理写出的第 $n$ 个请求，方法相同 |
| `BodyAgree.body_response_agree` | 代理读完的第 $n$ 个响应与源站给出的第 $n$ 个，起点、终点与所属请求相同 |
| `BodyAgree.body_response_head` | 代理解释的响应头部，就是源站写的那个 |
| `BodyAgree.body_request_agree` | 源站读完的第 $n$ 个请求就是代理写出的第 $n$ 个 |

这里说的是响应属于哪个请求，不说这个响应对那个请求是否恰当。

<a id="delta74"></a>
## 三、事务结算（DELTA74）

| 定理 | 内容 |
| --- | --- |
| `BodyAgree.body_settled` | 一个请求放上连接时，它之前的每个请求都已 `ReuseAgree.Settled`，并且与它 `ReuseAgree.Separated` |
| `BodyAgree.body_settled_stays` | 结算之后一直如此 |
| `BodyAgree.body_idle`、`BodyAgree.body_moment` | 连接空闲、以及新请求放上去的那一刻，双方与网络中都没有剩余字节 |
| `BodyAgree.body_conserved` | 源站的每个响应，在代理一侧恰好是已回答、进行中、已放弃之一 |
| `BodySide.ends_body`、`BodyCause.request_fate` | 请求在服务器上的结束状态不会改变 |

双方都可以拒绝时，“读完的请求恰好与响应一样多”不再成立：拒绝之后多一个响应，被拒绝的请求没有读完。`BodySide.Numbered` 与 `BodySide.numbered_fate` 是对两种情形都成立的陈述。

<a id="delta75"></a>
## 四、响应的因果链（DELTA75）

| 定理 | 内容 |
| --- | --- |
| `BodyAgree.body_passed_on` | 写给客户端的响应若来自上游，则客户端请求、上游请求、源站响应、代理的读取、写给客户端的响应，每一环都在 |
| `BodyAgree.body_passed_same`、`BodyAgree.body_passed_apart` | 这条链以后不变；两个响应的来源不混 |
| `BodyAgree.body_own_made` | 代理自己生成的响应没有上游来源 |
| `BodyCause.gave_cause`、`BodyCause.passed_cause` | 同样的内容，用通信事实陈述 |
| `BodyCause.all_caused` | 每个写给客户端的最终响应，来源恰好记录为上游或代理自己 |

源站拒绝请求时，它没有持有这个请求的终点，所以因果链中“源站持有的终点”一环有两种形式（`BodyCause.Taken`）：持有正确的终点，或者这个请求被 `Quit`。

<a id="delta76"></a>
## 五、线路字节、内容字节与丢弃（DELTA76）

分块时，三个概念必须分开：

| 概念 | 说的是 | 用什么表示 |
| --- | --- | --- |
| 被取用的字节 | 连接上的字节属于读方取走的一条消息 | 事实 `Consumed` |
| 内容 | 消息正文中的一个内容字节 | `NgxBodies.ContentPresent` 与它的三类 |
| 编码 | 块大小、扩展、行尾、最后一块、trailer：随正文取用，但不是内容 | `BodyBytes.Framing` |
| 丢弃 | 不属于任何消息的字节 | 事实 `Dropped` |

`BodyBytes` 对代理的客户端一侧和源站同时证明：

- `BodyBytes.message_taken`：读完的请求，从第一个字节到最后一个字节都被取用，没有一个被丢弃；
- `BodyBytes.body_all`：正文的每个位置在连接上都有对应的字节。这个字节被取用、没有被丢弃，并且恰好是两种之一：内容，已处理或已丢弃内容；或者编码，不属于任何一类内容；
- `BodyBytes.open_all`：没有读完的正文，到读取位置为止同样成立。

因此一个字节不在解码后的正文里，不会使它成为 `Dropped`，也不会使它成为没有来源的字节。注意 `NgxBodies.RequestContentDiscarded`（程序不要这段内容）与事实 `Dropped`（字节不属于任何消息）是两回事。

“每个位置在连接上都有对应的字节”对第一个请求是显然的，对后面的请求依赖连接保持的函数合同：下一个请求开始时持有的字节，就是上一个正文之后剩下的那些（`NgxBytes.rooted_run`、`NgxBytes.body_place_there`）。

转发前后编码不同，内容相同：内容的对应是 `ChunkPass.body_kept`，本节只说一个读方自己的字节。

<a id="delta77"></a>
## 六、通信历史（DELTA77）

事实的读取函数、`says` 与 `cfact` 在两个执行域上是同一套，没有为分块增加构造子。含义上需要说明的只有两处：

- 分块的正文在读到最后一块之前，读方不知道它在哪里结束，所以此前没有 `Decided`（`BodyFacts.foreseen`）。定长时，处理函数得到请求时就有；
- HTTP/0.9 形式的客户端请求在它那一行的行尾结束（`BodyFacts.life_end`），读完之后有准确的 `Got`。它不会送往上游。

| 定理 | 内容 |
| --- | --- |
| `BodyFacts.says_grows`、`BodyFacts.lasting_along` | 持久的事实以后一直成立 |
| `BodyFacts.fact_moment` | 每个成立过的事实有唯一的首次时刻，历史延长不改变它 |
| `BodyFacts.lined_up`、`BodyFacts.octet_moments` | 代理与源站之间，一个字节依次被生成、写出、送达、到达、取用 |
| `BodyFacts.decided_right`、`BodyFacts.decided_moment` | 读方持有的终点就是写方的终点，并且不晚于读完 |
| `BodyStop.shut_for_ever`、`BodyStop.broken_never_whole` | 关闭之后不再有新的字节；没有写完的消息不会被当作完整的 |
| `BodyAll.quit_never_whole`、`BodyAll.stop_facts` | 放弃的请求不会读完；停止之前取用了多少，仍是历史中的事实 |
| `BodyAll.nothing_silent` | 没有新事实的一步，也没有增加字节、请求或响应 |

<a id="delta78"></a>
## 七、到 SD 2.0 的映射（DELTA78）

映射的规则是原来的：`BodySD.Said`、`BodySD.Did`、`BodySD.Took_D`、`BodySD.Unsent_D`，`PairSD` 中的名字就是它们。对新执行域：

| 定理 | 内容 |
| --- | --- |
| `BodySD.facts_d_kept`、`BodySD.deeds_d_kept` | 历史延长时，已有的事实与行为都保留 |
| `BodySD.none_unsent` | 代理与源站之间，读方没有收到过写方没有生成的字节 |
| `BodySD.exchange_told` | 任何完整通过的交换，每一环都出现在事实与行为之中 |

使用时的限定：

- **基线。** 使用的是冻结的 SD 2.0，没有改动它。
- **适用域。** nginx 接 nginx、HTTP/1、第一条上游连接，条件见第一节。
- **正文内容不在映射中。** SD 2.0 的事实按消息说，一条消息从第一个字节到最后一个，含编码在内。哪些字节是内容，由第五节另外给出。
- **被拒绝的请求。** 源站的拒绝也是回答，但映射要指出回答的是哪里开始的请求，这需要源站在某个时刻有过对它的 `Got`。源站还没有取用它的任何字节就拒绝时，映射中没有这条回答。通信事实中有：`Answer` 与 `Quit`。这不是新执行域带来的，规则本来如此。
- **来源前提。** 响应属于哪个请求，由角色模型给出：响应产生时，这个角色正在处理的那个请求。依据是阅读源码，没有对 C 程序的证明。事实一侧与行为一侧都从同一个 `Answer` 取得来源，所以**两侧互相一致不能说明来源忠实于实现**。这一点由 SD-2.1 研究，本阶段的定理都不含这个结论。

<a id="delta79"></a>
## 见证与回归（DELTA79）

`MixedRun` 是一个连续的执行：同一条客户端连接上，先是分块的 `POST`，得到响应之后再是带 `Content-Length` 的 `POST`；代理把两个请求依次放在同一条上游连接上，都写成定长。

| 定理 | 内容 |
| --- | --- |
| `MixedRun.mixed_run` | 执行本身，与两个请求之间的状态 |
| `MixedRun.mixed_fit` | 两个状态都在新执行域内；一般定理在其上的结论：请求与响应双向一致，分块的事务已结算并与后一个分开，两个响应各有自己的因果链 |
| `MixedRun.mixed_told` | 两个交换在 SD 2.0 映射中的全部各环，位置具体给出 |
| `MixedRun.mixed_octets` | 第一条消息的 66 个字节全部被取用，没有丢弃；内容只有第 57、58 两个位置；正文其余的位置是编码 |

原来的见证全部保留，陈述不变：`PairTwo.two_exchanges`、`PairSDWit.two_told`、`RefusedRun.refused_run`、`EarlyRun.early_answer`、`ChunkRun.chunk_exchange` 等。

### 原来的文件现在是推论

`PairFacts`、`PairCause`、`PairStop`、`PairAll`、`PairOctets`、`PairSD` 不再有自己的证明：定义就是 `Body*` 中的那些，定理由新执行域上的定理经 `OldPair` 推出。这样两个执行域不会各自演变。对使用者的影响：

| 改动 | 原因 |
| --- | --- |
| `PairFacts.req_at` 用 `life_end` 表示终点；带版本的请求上它等于 `end_of`（`PairFacts.life_whole`） | HTTP/0.9 形式的请求需要准确的终点 |
| `PairAll.requests_told`、`PairAll.nothing_silent` 多一个前提：状态在联合执行中可达 | 同上 |
| `PairAll.stop_facts` 的第一项加强为 `Quit`，不再有 HTTP/0.9 的例外；`PairAll.stop_seen` 多一个前提：状态在执行域内 | 源站从不得到 HTTP/0.9 形式的请求 |
| `PairCause.own_cause`、`PairCause.spans_apart` 多出代理的函数合同一个前提 | 由新执行域的定理推出 |
| `PassOn.PassAs` 多一个分量；响应头部写作 `PassOn.head_for`，带版本时就是原来的头部（`BodyAgree.head_there`） | HTTP/0.9 形式的客户端得到的响应没有头部 |

`implementations/pair/` 按此作了少量改动，结论不变。

<a id="delta80"></a>
## 八、验收与交接（DELTA80）

| 任务 | 结果 |
| --- | --- |
| DELTA71 | 第一节；DELTA-F22 关闭 |
| DELTA72、73 | 第二节 |
| DELTA74 | 第三节 |
| DELTA75 | 第四节 |
| DELTA76 | 第五节 |
| DELTA77 | 第六节 |
| DELTA78 | 第七节 |
| DELTA79 | 见证与回归 |
| 公理 | 全部封闭，无 `Admitted` |

**自评 A 的依据**：响应一致、事务结算、因果链、通信事实与 SD 2.0 映射都在新执行域上对任意可达状态或历史证明；原执行域的定理作为推论保留；定长与分块共同出现的连续事务有可达见证。

**DELTA-O39 关闭。** 它列出的四项（响应方向、`ReuseAgree`、`PassOn`、通信事实与映射）都已在 `BodyPair.BodyDomain` 上陈述并证明。没有留下属于它的部分。新执行域仍然带有的条件是原有的各项，没有因本阶段增加：

| 编号 | 内容 |
| --- | --- |
| DELTA-O41 | 来自分块的正文，内容长度的上限（原记在 DELTA-O13 之下）。连接的总字节数没有上限 |
| DELTA-O42 | 分块正文没有读完时的读取位置、消费与拒绝 |
| DELTA-O14 | 已由 [DELTA-III-D](delta-iii-d.md) 关闭。送往上游的请求，头部能由严格的发送方写出 |
| DELTA-O38 | 第一项已由 [DELTA-III-D](delta-iii-d.md) 关闭。由 HTTP/0.9 形式的请求产生的上游请求；包括不用 `ChunkPass.Sent`、只由可达推出 `BodyPair.Counted` |
| DELTA-O37 | 拒绝的条件只有阅读依据，模型说的是允许，不是必然 |
| DELTA-O9、O35 | 其他上游连接、多条客户端连接与连接池 |

没有证明正文最终会读完，也没有证明响应一定会给出。

**用户裁决（2026-12-30）：A，批准关闭 DELTA-O39 与 F22。** F22 的结论限于可达状态的包含关系（第一节）。后续义务：

| 编号 | 内容 | 状态 |
| --- | --- | --- |
| DELTA-F27 | `delta-iii-c.md` 第五节仍写 `ChunkPass.body_agree` 不需要代理的函数合同，与接入 O13-B、O13-C 之后的陈述不符 | 已改正，两条定理的陈述已重新核对 |
| DELTA-F30 | O13-D、O13-E 把响应长度写进源站的规则之后，由可达与 `ChunkPass.Sent` 推出 `BodyPair.Counted`，从执行域中删去它 | 用户验收通过（2026-12-30）：`BodyPair.body_counted`，见第一节；DELTA-O13-D、O13-E 批准关闭，DELTA-O38、O40 保持开放 |
| DELTA-F31 | 用不依赖总字节数的接受对应（PR 1052）消除 `BodyCount.Fits` 与 `ChunkPass.Countable` | 用户验收为 A，关闭（2026-12-31）：两个条件都已删去，没有换成别的条件，见 [`delta-ii-a.md`](delta-ii-a.md#delta-o13) 与[第九节](#c3) |

### 给 IV 的统一接口

| 需要 | 使用 |
| --- | --- |
| 执行域 | `BodyPair.BodyDomain`；从原执行域进入用 `BodyAgree.old_domain_body` |
| 源站换成 HAProxy 之后的同一个 nginx | `NgxChunk.nginx_body`，以及对任何对端成立的 `ChunkReads.places`、`NgxBodies.content_conserved`、`BodySide.body_numbered`、`NgxBytes.body_place_there` |
| 通信事实 | `BodyFacts.says`，与原来相同的 `cfact` |
| SD 2.0 的事实与行为 | `BodySD.Facts_D`、`BodySD.Deeds_D` |
| 正文的字节是内容还是编码 | `BodyBytes.body_all`、`BodyBytes.open_all` |

只对 nginx 接 nginx 成立、不能直接用于 HAProxy 接 nginx 的有：`BodyPair.sent_no_chunk`（HAProxy 会转发分块）、`BodySide.origin_never_nine`，以及以 `BodyPair.BodyDomain` 为前提的全部联合定理。

<a id="c3"></a>
## 九、长度专题收尾（DELTA-III-C3）

DELTA-F27 至 F31 都已关闭。**用户裁决（2026-12-31）：DELTA-F31 为 A，III-C3 的长度专题到此结束。**

得到的结论：在已有的函数合同、联合执行、转发条件与严格的客户端消息串之下，`ChunkPass.body_kept` 不再依赖整条连接的总字节数、分块请求之后剩余的字节数，也不依赖后续请求的数量与累计长度。一个已读完的请求，它的边界与内容不受以后通信量的限制。

保留的条件与归属：

| 条件 | 裁决 | 归属 |
| --- | --- | --- |
| `ChunkPass.Sent` 中，来自分块的正文内容长度小于 $2^{63}$ | 保留：单块的上限推不出累计的上限 | DELTA-O41 |
| `BodyCount.Goes` | 保留：没有读完的分块正文单独处理 | DELTA-O42 |
| PC 的环境条件 N15 | 保留：拒绝路径的对应没有完成 | DELTA-O42 |
| IV-X 等历史定理中的 `NgxHF.Short` | 暂不清理 | — |

新登记的两项义务，都没有开始：

| 编号 | 内容 | 现在已有 | 还缺 |
| --- | --- | --- | --- |
| DELTA-O41 | 分块正文的累计内容长度，与实现整数范围的对应 | 每一块小于 $2^{59}$（`CallerBody.small_step`）；真实的 nginx 用 `off_t` 累计 | 各块之和的范围，或者由角色的规则产生并说明与源码的对应，或者证明越过时不会转发。现在它是执行域的条件 |
| DELTA-O42 | 没有读完的分块正文：读取位置、消费与拒绝行为的对应 | 单个角色中，已到达的每个内容字节恰好是已处理、等待、已丢弃之一（`NgxBodies.content_conserved`） | 停在分块正文中间时的位置定理（去掉 `BodyCount.Goes`）；块长度过大时拒绝的时刻，`KStep` 与 C 程序不同（[`delta-ii-a.md`](delta-ii-a.md#delta-o13)）；拒绝一侧的 N15 |

编号说明：用户裁决中这两项写作 O40、O41。DELTA-O40 已用于另一件事，即 IV 与独立模型对**响应**长度的整数范围不同（[`delta-i.md`](delta-i.md)），仍然开放，所以这两项顺延为 O41、O42。

`check-delta-i.sh` 的静态检查只阻止已删去的几个名称重新出现，不能保证以后不会引入别的等价条件。

HAProxy 接 nginx 时，nginx 停在分块正文中间的问题由 IV 处理（IV-O455），不在 DELTA-O42 之内。多个客户端先后使用同一条上游连接的问题（DELTA-O9、O35）是下一个研究方向，不属于本专题。
