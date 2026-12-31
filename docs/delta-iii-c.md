# DELTA-III-C：分块的请求正文

本阶段回答：能否把分块的请求正文完整纳入已有的执行生命周期，同时保持对实现的忠实与角色的独立，并保留正文内容、读取进度、消息边界以及完成与放弃的事实。

| 问题 | 结果 |
| --- | --- |
| 两个 nginx 角色都有分块正文的生命周期吗 | 有。源站 `NgxChunk.nginx_body`，代理 `NgxProxyChunk.nginx_proxy_body`：读取、等待、读完、丢弃、拒绝、客户端离开、连接保持 |
| 正文在转发中保持吗 | 保持。`ChunkPass.body_kept`：源站得到的正文，就是客户端那条消息的内容，顺序相同 |
| 双方对请求的理解一致吗 | 一致。`ChunkPass.body_agree`：源站读完的第 $n$ 个请求，就是代理写出的第 $n$ 个 |
| 没有读完的正文怎么办 | 不会被当作读完，也不会产生上游请求：`NgxProxyChunk.unread_unsent` |
| 原来的执行还在吗 | 在，逐个状态相同：`ChunkPass.old_pair_is_body` |

结论都是函数模型之间的，不是关于 C 程序的，也不是 SD 2.0 的安全结论。没有运行过真实软件。检查脚本是 `scripts/check-delta-i.sh`。

自评 **A**；用户 2026-12-30 裁决 **A**，以完整检查通过为条件。理由与余下的部分见[第九节](#delta70)。

<a id="delta61"></a>
## 一、已有资产与缺口（DELTA61）

| 资产 | 本阶段开始时 | 现在 |
| --- | --- | --- |
| 分块解析器 `ngx_http_parse_chunked` 的函数模型 `SpecChunked` 与它对 C 函数的证明 | 有 | 沿用 |
| 读取循环 `SpecBodyCaller.KStep`：每次调用、取用、重置缓冲区 | 有，只到单个请求 | 沿用，接进连接的生命周期 |
| 单个请求中分块正文的读取与严格文法的关系（IV 的 `NgxHF.read_by_model` 等） | 有 | 沿用 |
| 处理函数拿到请求之后的步骤 | 只有定长正文：`NgxSide.NHandler` 要求 `by_length` | `NgxChunk.chunk` |
| 正文中途的拒绝 | 没有 | `NgxChunk.CRefuse` |
| 代理由分块正文生成上游请求 | 没有 | `NgxProxy.up_len`、`NgxProxy.body_octs` |
| 联合对应 | 只有定长正文 | `ChunkPass` |

源码中与控制有关的事实（`release-1.31.10`，默认配置），都是**阅读依据**，没有对 C 函数的证明：

| 位置 | 事实 | 模型 |
| --- | --- | --- |
| `ngx_http_request_body_chunked_filter` | 正文内容的累计不超过 `client_max_body_size`（1 MiB），否则 413 | `CutLarge` |
| 同上 | 已收到的字节除以 8，不超过内容加 1 MiB，否则 400；读完时也检查 | `CutFrames` |
| 同上 | 格式错误返回 400 | `CutBad` |
| `ngx_http_discard_request_body_filter` | 用同一个解析器，没有上面两种上限；丢弃器再次被调用时发现错误，按连接错误处理，不再有响应 | `within`、`spoiled` |
| `ngx_http_copy_pipelined_header` | 正文之后已在缓冲区中的字节交给下一个请求 | `Behind` |
| 特殊响应 | 400、413 之后连接不保持 | `CRefuse` 把保持标志清掉 |
| 代理，`proxy_request_buffering on`（默认） | 正文读完才生成上游请求；写 `Content-Length` 与解码后的内容，不写 `Transfer-Encoding` | `up_text` |

代理不把分块原样转发给上游，所以**这个组合中源站收到的总是定长正文**。源站读分块的步骤仍然需要：源站是独立的角色，对端可以是 HAProxy，HAProxy 会转发分块。

<a id="delta62"></a>
## 二、消息字节与内容字节（DELTA62）

分块编码下，承载正文的字节不是正文。`NgxContent` 只从字节出发把两者分开：

| 概念 | 含义 |
| --- | --- |
| `WireBytes` | 连接上的一段字节，含块大小、扩展、行尾、trailer |
| `ContentBytes` | 其中的内容 |
| `ContentOrigin` | 每个内容字节在连接上的位置 |

- `NgxContent.content_at`：内容恰好是这些位置上的字节；`NgxContent.origin_sorted`：位置严格递增；`NgxContent.content_app`：在任何一点切开，三者同时切开；
- `NgxContent.reads_star`：不论分几次读、缓冲区怎样重置，读取循环取到的就是它越过的字节中的内容；
- `NgxWire.wire_end`：逐字节的解码恰好在整段解析 `ngx_chunked` 认为结束的地方结束，内容相同。`NgxWire.grammar_end`：因此也是文法 `Deviation.XChunked` 的结束与内容，带 nginx 的两处偏离。这个文件在 `joint/`，因为文法一侧的文件会加载关于 HAProxy 的文件，角色目录不允许。

消息边界与正文内容是两件事。转发前后的 `WireBytes` 不同（`ChunkRun.forms_differ`），证明的是内容相同，不是编码相同。

<a id="delta63"></a><a id="delta64"></a>
## 三、源站的正文与守恒（DELTA63、DELTA64）

`NgxChunk` 没有改动原来的状态，也没有改动原来的步骤，只在旁边加了五种：处理函数得到带分块正文的请求；读取器或丢弃器前进；等待更多字节；拒绝；保持连接。其余步骤（调用读取器、正文结束、读错误、响应、结束、关闭）与正文的形式无关，沿用原来的。

`NgxBodies` 对**两个角色**的客户端一侧证明，定长与分块用同一组谓词：

$$
\mathrm{ReceivedContent} = \mathrm{Processed} \uplus \mathrm{Pending} \uplus \mathrm{Discarded}
$$

| 定理 | 内容 |
| --- | --- |
| `NgxBodies.content_conserved` | 每个已到达的内容位置（`NgxBodies.ContentPresent`）恰好属于三类之一 |
| `NgxBodies.absent_no_class` | 不是已到达的内容位置，三类都不属于 |
| `NgxBodies.present_came`、`NgxBodies.not_come_no_class` | 已到达的内容位置在正文起点之后、收到的字节之内；所以没有到达的位置不属于任何一类，既不算取用，也不算等待或放弃 |
| `NgxBodies.present_stays`、`NgxBodies.processed_stays`、`NgxBodies.discarded_stays` | 已到达、已处理、已丢弃，以后一直如此 |
| `NgxBodies.pending_behind` | 等待中的，恰好是读取位置之后的内容 |
| `NgxBodies.one_way` | 同一个请求的正文不会一部分交给处理函数、一部分丢弃 |
| `NgxBodies.completed_none_pending`、`NgxBodies.completed_taken`、`NgxBodies.content_whole` | 读完的请求没有等待中的内容，全部内容已处理或已丢弃；程序持有的正文就是全部内容位置上的字节 |
| `NgxBodies.abandoned_stays_pending` | 读取停止之后（被拒绝、客户端离开、延迟关闭、已关闭），等待的内容就是停止时已到达而没有取用的那些：以后不会被取用，也不会增加 |
| `NgxBodies.content_bounded` | 交给处理函数的内容不超过 1 MiB |

三类由真实的步骤决定：`Processed` 与 `Discarded` 需要读取器与丢弃器的步骤留下的记录，`Pending` 是已到达而没有这种记录。

**三类都以内容位置存在为前提（DELTA-F20）。** 原来的 `Pending` 只说“没有取用的记录”，没有到达的位置也满足它，与本节的说法不符。现在三个谓词都含 `NgxBodies.ContentPresent`：这个请求的正文已经开始，并且这个位置是已收到的字节中的内容。单独的否定式保留为辅助谓词 `NgxBodies.Untaken`，它不说明位置存在。`Processed` 与 `Discarded` 也加上了这个前提，因为取用的记录 `NgxBodies.Covered` 是按字节写的，包含块大小与行尾：这些字节被取用，但不是内容，不属于三类中的任何一类。它们也不是没有来源的字节，记录仍在 `Covered` 中，`NgxBodies.class_came` 说明有记录的字节都已到达。

`NgxChunk.body_text`、`NgxChunk.body_grows`：响应与连接的关系、通信事实的增长在新的执行上继续成立。拒绝正文之后的最终响应只能是相应的 400 或 413，并且连接不保持（`NgxChunk.Answers_error`）。

<a id="delta65"></a><a id="delta66"></a>
## 四、代理的正文与上游请求（DELTA65、DELTA66）

代理的客户端一侧用同一组步骤（`NgxProxyChunk.YChunk`），所以第三节的结论直接适用。上游请求不是假设的，是由代理的执行推出的：

- `NgxProxyChunk.sent_read`：每次上游尝试都对应一个已经读完的客户端请求；
- `NgxProxyChunk.sent_content`：写出的正文就是那个请求全部内容位置上的字节，长度字段等于它的长度；
- `ChunkPass.body_made`：写出的是严格文法下的一条完整消息，它在连接上的起点已给出；
- `NgxProxyChunk.unread_unsent`：正文被拒绝、或停在中途的请求，无论以后怎样，都不会有上游请求；
- `NgxProxyChunk.pbody_good`：原来的守恒（请求、上游尝试、响应来源）继续成立。

因此正文内容不会在没有读完时到达源站，也不会混入下一个请求。

<a id="delta67"></a><a id="delta68"></a>
## 五、从客户端到源站（DELTA67、DELTA68）

`ChunkReads.places` 是每个角色自己的结论，对定长与分块、对连续的多个请求同时成立：若连接上的字节是一串合法请求的前面一段，则程序读完的第 $n$ 个请求就是其中第 $n$ 条消息，起点、终点与内容都相同。

`ChunkPass.body_agree` 把 `ReqAgree.request_agree` 扩展到新的联合执行：源站读完的第 $n$ 个请求与代理写出的第 $n$ 个，起点、终点、方法、目标、版本、字段与正文相同。

`ChunkPass.body_kept` 从客户端开始。设客户端发出的是一串严格文法下的消息，定长或分块都可以。源站读完的第 $n$ 个请求来自代理的第 $n$ 次写出，它又来自客户端的某条消息 $m$，并且

$$
\mathrm{body}(\text{源站读到的}) = \mathrm{body}(m)
$$

trailer 不转发，源站读到的请求没有 trailer；块扩展也不转发。

**两条定理的执行域不同（DELTA-F21、F23、F27）。** 条件都写在定理里。下表是 DELTA-O13-B、O13-C 接入之后的陈述，按 Rocq 的 `Check` 与 `Print` 输出逐项核对（DELTA-F27）：

| 条件 | 含义 | `body_agree` | `body_kept` | 归属 |
| --- | --- | --- | --- | --- |
| `ChunkPass.Sent` 的第一部分 | 送往上游的请求带版本，不是 HTTP/0.9 形式 | 已去掉 | 已去掉 | DELTA-O38，[DELTA-III-D](delta-iii-d.md) |
| 同上，`ReqMade.InDomain` | 送往上游的请求，头部能由严格的发送方写出 | 已去掉 | 已去掉 | DELTA-O14，[DELTA-III-D](delta-iii-d.md) |
| 同上 | 正文若来自分块，内容长度小于 $2^{63}$。原来是写给源站的字节总数在计数范围内，已放宽 | 需要 | 需要 | DELTA-O41 |
| `ReqAgree.Contracts cd1` | 代理的函数合同，与 DELTA-II-A 相同 | 需要 | 需要 | — |
| `ReqAgree.Contracts cd2` | 源站的函数合同，与 DELTA-II-A 相同 | 需要 | 需要 | — |
| `hostv <> []` | 代理写给源站的 `Host` 值（`$proxy_host`）不为空 | 需要 | 需要 | — |
| 客户端的消息串 | 代理从客户端收到的**全部**字节，是一串消息的前面一段，每条严格或在 `NgxPassed.Passable` 之内（DELTA-III-D 放宽） | 不需要 | 需要 | DELTA-O14 |

DELTA-III-C 验收时，这两条定理都以 `NgxHF.Short` 为前提。DELTA-O13-B、O13-C 从正文按长度定界的执行域（`ReqAgree.Reach`、`ClientRun.Domain_w`）中删去了总字节数的前提，见 [`delta-ii-a.md`](delta-ii-a.md#delta-o13)；DELTA-III-C2 接入时，这里的两处也已删去。`body_kept` 当时另有条件 `Countable`，说的是客户端的每个分块请求，从它开始的全部剩余字节在计数范围内；DELTA-F31 已把它删去。留下的只有来自分块的正文的内容长度。

| 结论 | `body_agree` | `body_kept` |
| --- | --- | --- |
| 源站读到的请求就是代理写出的那个 | 有 | 有 |
| 源站读到的正文就是客户端那条消息的正文 | 没有 | 有 |

`body_agree` 现在也需要代理的函数合同。F23 裁决时不需要：那时代理写出的长度有界，来自写给源站的总字节数上限。DELTA-O13-B、O13-C 删去这个上限之后，定长请求的长度小于 $2^{63}$ 由代理自己的读取推出（`ChunkPass.held_length`），而这一步用到代理的函数合同。这是把执行域的一个前提换成了代理的合同。

`body_agree` 仍然不要求客户端的字节合于严格文法，只约束**送往上游**的请求：客户端的其他请求可以被拒绝、没有读完，或者不合文法。`body_kept` 另外约束客户端：没有读完的请求仍在它的域内，因为只要求收到的是前面一段；但只要客户端在这条连接上发过不合严格文法的字节，它就不适用，对这条连接上较早的请求也不给出结论。去掉这个条件归入 DELTA-O14。

<a id="delta69"></a>
## 六、见证与历史回归（DELTA69）

| 见证 | 执行 |
| --- | --- |
| `NgxChunkNormal.chunk_normal` | 源站读完分块正文，交给处理函数，回答，保持连接 |
| `NgxChunkNormal.chunk_partial`、`NgxChunkNormal.half_for_ever` | 内容两个字节，取用一个，一个等待，客户端离开；等待的那个以后也不会被取用。同一状态中，块大小的字节被取用而不属于任何一类，没有到达的位置没有记录，也不属于任何一类 |
| `NgxChunkNormal.chunk_refused` | 块之后没有行尾：拒绝，回答 400，不保持连接 |
| `NgxChunkNormal.chunk_discarded` | 处理函数不要正文，同样的字节全部归为丢弃，连接仍保持 |
| `ChunkRun.chunk_exchange` | 联合执行：客户端分块发送，代理读完后以 `Content-Length: 2` 写出，源站读完并回答，代理转发，三段连接都保持。途中有一个非静止时刻 `ChunkRun.Between` |
| `ChunkRun.chunk_exchange_fits` | 这个执行满足第五节两条定理的全部条件，并给出结论 |
| `ChunkRun.half_proxy` | 代理的客户端在正文中途离开：没有上游连接，以后也不会有这个请求 |

历史回归：源站 `NgxChunk.body_old`、代理 `NgxProxyChunk.old_is_body`、联合 `ChunkPass.old_pair_is_body`。嵌入是状态上的恒等，所以通信事实（`ngx_says` 等只依赖状态）逐项相同，不需要投影。原有的定理与见证没有改变陈述的含义，只有代理写出正文的函数增加了分块的分支，定长时的值不变。

<a id="coverage"></a>
## 七、限制清单的变化

编号见 [`delta-iii-a.md`](delta-iii-a.md) 第三节。

| 编号 | 内容 | 现在 |
| --- | --- | --- |
| L01 | 处理函数之后的分块正文 | 模型已有 |
| L02 | 代理转发分块的请求正文 | 模型已有，联合对应已证明 |
| L09 | 正文中途的拒绝 | 模型已有，单个角色有见证 |

<a id="open"></a>
## 八、仍然开放

| 编号 | 内容 | 类 |
| --- | --- | --- |
| DELTA-O39 | 已由 [`delta-iii-c2.md`](delta-iii-c2.md) 关闭。**新执行域上的响应方向与其余联合结论。** `RespAgree.response_agree`、`ReuseAgree`、`PassOn` 以及 DELTA-II-C 的通信事实与到 SD 2.0 的映射，都还在原来的联合执行上陈述。含分块正文的执行上已证明的是请求方向（第五节）与各角色自己的守恒；响应方向只有见证 `ChunkRun.chunk_exchange` | 证明 |
| DELTA-O14、O38、O41 | 第五节的条件。O41 是分块正文的累计内容长度，原记在 DELTA-O13 之下（[`delta-iii-c2.md`](delta-iii-c2.md#c3)） | 不变 |
| DELTA-O37 | 正文的拒绝（`CutLarge`、`CutFrames`）与头部的拒绝一样只有阅读依据，模型说的是允许，不是必然 | 合同障碍 |

另外：`client_max_body_size`、`proxy_request_buffering` 取其他值时不在模型中；没有证明正文最终会读完，也没有证明错误响应一定给出；HAProxy 一侧的分块由 IV 处理，不在这里。

<a id="delta70"></a>
## 九、验收与 IV 交接（DELTA70）

| 任务 | 结果 |
| --- | --- |
| DELTA61 | 第一节 |
| DELTA62 | 第二节 |
| DELTA63、64 | 第三节 |
| DELTA65、66 | 第四节 |
| DELTA67、68 | 第五节 |
| DELTA69 | 第六节 |
| 公理 | 全部封闭，无 `Admitted` |

**自评 A 的依据**：两个角色的分块正文都在生命周期之内；正常与部分执行都有可达见证；正文保持与请求方向的一般联合定理成立；原来的执行逐状态嵌入新的执行。DELTA-O33 建议关闭。没有计入的是 DELTA-O39：任务书要求的是请求方向，响应方向应在使用新执行域之前补上。

**用户裁决（2026-12-30）：A，以完整检查通过为条件。** 请求方向的一般定理满足本轮要求，DELTA-O39 不降低评级，由 DELTA-III-C2 处理。整改 F20（第三节，已关闭）与 F21、F23（第五节）已在本报告中；F22（旧执行域的包含关系）由 DELTA-III-C2 处理：第六节的历史回归只对 DELTA-II-A、II-B 的联合执行与单个角色成立，III-B 中双方都可以拒绝的联合执行是否包含在内，当时尚未核对；现在已证明它的每个可达状态在新的联合执行中可达（`BodyAgree.both_is_body`，见 [`delta-iii-c2.md`](delta-iii-c2.md)）。

### 给 IV 的接口

| 需要 | 使用 |
| --- | --- |
| 源站读分块的步骤 | `NgxChunk.body_step`；源站角色 `NgxChunk.nginx_body` |
| 某个状态下，正文读到哪里、内容有哪些位置 | `NgxChunk.place`、`NgxBodies.content_places` |
| 三类内容 | `NgxBodies.RequestContentProcessed`、`NgxBodies.RequestContentDiscarded`、`NgxBodies.RequestContentPending` 与 `NgxBodies.content_conserved`、`NgxBodies.absent_no_class`；三者都含 `NgxBodies.ContentPresent`，可以单独使用 |
| 被取用的字节，含分块的编码 | `NgxBodies.Covered`、`NgxBodies.class_came` |
| 模型的解码与文法之间 | `NgxWire.wire_end`、`NgxWire.wire_exact`、`NgxWire.wire_open`、`NgxWire.grammar_end` |
| 第 $n$ 个读完的请求在对端字节中的位置 | `ChunkReads.places`，对端可以是任何写出合法请求串的程序 |
| 放弃 | `NgxBodies.abandoned_stays_pending`、`NgxProxyChunk.unread_unsent` |

`cfact` 没有增加构造子。IV 若要把内容位置写成事实，可以由 `content_places` 与已有的取用、丢弃记录生成。

### 与 SD 2.0 的关系：适用域与来源前提

DELTA 以冻结的 SD 2.0 为基线，本阶段没有使用也没有改动它。以下三点限定了可以由此得出什么。

- **适用域。** 到 SD 2.0 的映射 `PairSD` 只对 DELTA-II-C 的执行域陈述：nginx 接 nginx、HTTP/1、第一条上游连接、定长正文。含分块正文的执行由 [`delta-iii-c2.md`](delta-iii-c2.md) 接入。第三至六节的结论不是 SD 2.0 的判定。
- **来源前提。** 响应属于哪个请求，由角色模型的执行给出：响应产生时，这个角色正在处理的那个请求（`NgxSide.now`）；代理转发的响应另有上游来源的记录。它不是由读取进度或位置推断的，所以正文没有读完时给出的响应也有确定的归属。但“响应由当前请求的处理过程产生”是模型的规则，依据是阅读源码，没有对 C 程序的证明。
- **共同依赖。** `PairSD` 的事实一侧与行为一侧都从同一个通信事实 `Answer` 取得来源。这个来源若不忠实，两侧会同时出错，两侧的一致不能当作来源正确的独立证据。

第二、三点是使用这个映射的前提，来源提取的忠实性由 SD-2.1 研究。

### 复用方法

给一个新角色加正文形式时，按这里的次序：先只从字节定义内容位置；再把已有的读取循环作为新步骤放在旧步骤旁边，状态不变；用两个角色共用的客户端关系（`NgxChunk.client`）证明守恒；最后才接组合。联合定理只用到“第 $n$ 个读完的请求是第 $n$ 条消息”，与正文的形式无关。
