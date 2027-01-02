# DELTA-O84：nginx 静态文件源站怎样决定响应

**状态：评审 B+（2027-01-02），DELTA-O84-F01、F02 已整改，待合入。**

> 默认配置的 nginx 源站对文件请求的响应，由方法、条件字段、范围字段与文件系统的结果决定。本阶段把这一过程写成函数，并证明：头部写出的长度总与计划发送的内容相同；条件请求与 RFC 9110 参考语义的判断，只在四种情形不同。在当前静态文件响应生成模型和已覆盖的发送规则内，所研究的条件请求及 `HEAD` 差分改变响应选择，但未造成模型中的响应定界不一致。

本阶段是支撑工作，归入“可观察性与证据边界”。对象是 nginx 1.31.10 与它自带的 `conf/nginx.conf`，即基线 [`BL-HAP-NGX/1`](research-goals.md#baselines) 的源站。模型是 C 源码的人工转写，没有运行过真实软件，没有使用公理。验收依据是用户对 [DELTA-D2-C1](delta-d2-c1.md) 的评审意见 F03：两种配置丢弃正文的机制相同，不等于静态文件配置的差分语义已经完整。

**本阶段没有任何“无失步”的结论**，也不宣布 nginx 默认配置的 P0 语义已经完成。

<a id="before"></a>
## 一、以前缺什么

[DELTA-D2-C1](delta-d2-c1.md#rules) 的静态文件配置（`NgxServe.Files`）只限定了响应的状态码，响应的其余部分任意。本阶段补上：

| 缺少的内容 | 本阶段 |
| --- | --- |
| 哪个请求得到哪个响应 | `NgxFile.reply`，[第二节](#reply) |
| 条件请求与标准的差别 | `NgxFileRfc.verdicts`，[第三节](#delta) |
| 响应送出时文件被改动、变短或读取出错 | `NgxFile.sends` 与 `NgxFileRun` 的 `Mute`，[第四节](#send) |
| 响应以后连接的去向 | `NgxFileRun` 的 `Last` 与 `FPage`，[第五节](#after) |

<a id="reply"></a>
## 二、响应怎样决定

依据是 nginx 1.31.10 的源码，人工逐行阅读，没有机器检查的对应。

| 源码 | 内容 | 模型 |
| --- | --- | --- |
| `ngx_http_static_module.c` 49–278 行 | 打开文件；目录返回 301；`POST` 返回 405；打开失败返回 403、404 或 500 | `NgxFile.static` |
| `ngx_http_index_module.c` 97–395 行 | 路径以 `/` 结尾时依次试 `index.html`、`index.htm` | `NgxFile.index` |
| `ngx_http_core_module.c` 1336–1350 行 | 没有处理程序接手时返回 403 或 404 | `NgxFile.pick` |
| `ngx_http_not_modified_filter_module.c` 55–256 行 | 四个条件字段，结果是 304、412 或继续 | `NgxFile.conds` |
| `ngx_http_range_filter_module.c` 147–960 行 | `Range` 与 `If-Range`，结果是 206（单段或多段）、416 或整个文件 | `NgxFile.ranges`、`single`、`multi` |
| `ngx_http_special_response.c` 424–780 行 | 错误页；500 使用 `50x.html` | `NgxFile.failed` |

`NgxFile.reply` 把这些合在一起。文件系统的每次结果是它的输入，所以权限错误、文件不存在、打开时的其他错误都在内。响应由状态码、头部写出的长度和一份**计划**组成；计划列出固定的字节与要发送的文件区间。

| 结论 | 定理 |
| --- | --- |
| 头部写出的长度等于计划的总长度，包括多段 206。源码分两处计算这两个数 | `NgxFile.reply_len`、`NgxFile.multi_len_is` |
| 每个区间都不空，都在文件之内 | `NgxFile.parts_ok` |
| 单段 206 的内容，就是 `Content-Range` 指明的那些字节 | `NgxFile.single_exact`、`NgxFile.single_field` |
| 状态码只有 200、206、301、304、403、404、405、412、416、500 | `NgxFile.reply_codes` |
| 206 与 416 只在有 `Range` 且条件通过时出现；304 与 412 恰好对应条件的两种结果 | `NgxFile.range_codes`、`NgxFile.cond_codes` |
| 错误页不再经过条件与范围的判断 | `NgxFile.error_code` |

同名字段重复时，`If-*` 在处理程序之前就以 400 结束；`Range` 有多行时 nginx 使用第一行。

<a id="delta"></a>
## 三、与 RFC 9110 的差分

比较对象是本项目的参考语义 `Conditional.eval_pre`（RFC 9110 第 13.2.2 节）与 `Range.range_decision`（第 14 节）。

**条件请求。** `NgxFileRfc.verdicts`：对 `GET` 与 `HEAD`，两者的判断相同，当且仅当下面四种情形都不出现。四种都有实例（`NgxFileRfc.all_four`）。

| 情形 | RFC 9110 参考语义 | nginx | 名称 |
| --- | --- | --- | --- |
| `If-Match` 成立，同时 `If-Unmodified-Since` 不成立 | 有 `If-Match` 就不看后者，继续 | 412 | `AlsoUnmod` |
| `If-Unmodified-Since` 不是合法日期 | 忽略这个字段，继续 | 412 | `BadDate` |
| `If-None-Match` 匹配，同时 `If-Modified-Since` 表示已修改 | 有 `If-None-Match` 就不看后者，304 | 发送文件 | `AlsoMod` |
| 只有 `If-Modified-Since`，且晚于文件的修改时间 | 304 | 发送文件（默认要求时间完全相同） | `LaterDate` |

定理的前提 `NgxFileRfc.Reads` 是两边对实体标签与日期的读取一致。它是假设，没有对两个读取函数证明。恰好写作 1969 年最后一秒的日期不在前提之内，因为 nginx 用同一个值表示非法日期。文件的修改时间不早于 1970 年。

**范围请求。**

| 情形 | 参考语义 | nginx | 依据 |
| --- | --- | --- | --- |
| 一段 `a-z`，起点在文件内 | 同一段 | 同一段 | `NgxFileRfc.asked_single` |
| `HEAD` 带 `Range` | 忽略 | 照常判断，可得 206 或 416 | `NgxFileRfc.head_range` |
| `5-2` 这样倒置的范围 | 忽略，返回整个文件 | 416；标准也允许 | `NgxFileRfc.backward` |
| `If-Range` 使用日期 | 日期须是强验证器 | 只要求与修改时间相同 | 源码阅读，没有对照定理 |

多段、后缀范围与 `If-Range` 没有一般的对照定理。

<a id="framing"></a>
**这些差分与消息边界。** 下面是三个不同的命题（评审 DELTA-O84-F01）：

| 命题 | 当前判断 | 依据 |
| --- | --- | --- |
| 条件请求与 `HEAD` 差分能改变响应的状态或内容 | 有模型证据 | `NgxFileRfc.all_four`、`NgxFileRfc.head_range` |
| 模型生成的响应，声明的长度与计划的正文一致 | 有条件地证明。前提是文件长度非负、多段边界为 20 个字节；`claimed` 另要求响应按计划生成（`NgxFileRun.Renders`） | `NgxFile.reply_len`、`NgxFileRun.claimed` |
| 真实程序所有可达的发送历史，双方对消息边界的看法一致 | **没有证明** | 无 |

`reply_len` 说的是计划，不是实际写出的字节。实际写出的部分见下一节，只限于已建模的发送规则。

<a id="send"></a>
## 四、发送时文件改变或出错

本节与下一节只说已建模的执行，限制见[第七节](#open)。长度在打开文件时确定，内容在发送时才读取。两者之间文件可以被别的程序改动。

| 结论 | 定理 |
| --- | --- |
| 发出的每个字节，是计划中的固定字节，或文件在某个时刻同一位置上的字节 | `NgxFile.sent_right` |
| 文件没有改变时，发出的是原内容的前一部分；发完就是全部 | `NgxFile.still_file` |
| 文件变短时，发送停止，发出的比声明的少，之后不再发送 | `NgxFile.short_is_less` |
| 写出失败以后，这条连接不再写出任何字节，也不再处理新的请求；响应永远不完整 | `NgxFileRun.mute_short`、`NgxFileRun.last_request` |
| 连接上的字节始终是各响应文本连接起来的前一部分 | `NgxFileRun.file_text` |

所以一个响应中可以混有同一文件不同时刻的内容，此时长度仍然正确，接收方无法从长度看出。文件变短则表现为响应不完整，随后连接关闭。

<a id="after"></a>
## 五、响应以后的连接

核对源码时发现两件事以前的模型没有写出：

1. **条件不成立的 412 总是最后一个响应。** `ngx_http_filter_finalize_request` 让连接结束，即使头部写的是 `Connection: keep-alive`。恰好只有这个 412 如此（`NgxFile.cut_is_412`），之后没有新的请求被读取（`NgxFileRun.last_still`、`NgxFileRun.last_request`）。以前的执行规则本来就允许在任何时刻关闭，所以这些执行没有超出以前的范围，只是现在写明了必须关闭。
2. **先选定错误页，再发现正文格式错误。** 例如对文件发送 `POST` 会得到 405，这时分块正文若格式错误，状态仍是 405，只是连接不再保持（`ngx_http_special_response.c` 481 行）。`NgxChunk.body_step` 要求这种情形回答 400，**不包含这个执行**（`NgxFileRun.FPage`、`NgxFileTwo.page_405`）。

第二件事更正 [DELTA-D2-C1](delta-d2-c1.md#rules) 的一句话：`NgxChunk.body_step` 并不比静态文件配置宽。受影响的只有“状态码是 400”这一点：

- 这一差别不涉及 `return 200` 源站，那里没有先选定的 301、403、404、405；
- 静态文件源站的每个执行仍是任意客户端规则 `NgxChunk.client_run` 的执行（`NgxFileRun.file_client`），所以不读取正文内容、字节守恒等结论继续适用（`NgxFileRun.file_discards`）；
- 没有走到这一步的执行，就是 D2-C1 的执行（`NgxFileRun.plain_old`）；
- 已有的联合执行使用 `body_step`，所以还不包含这种源站。登记为 [DELTA-O94](#open)。

**两个源站角色的结论不能互相替代**（评审 DELTA-O84-F02）。现有的通用源站模型没有证明覆盖静态文件配置的全部执行：

| 从 | 到 | 能否直接使用 |
| --- | --- | --- |
| 对 `NgxChunk.body_step` 的任意执行证明的结论 | 静态文件源站 | 不能。只有 `NgxFileRun` 中重新证明的，或只依赖 `NgxChunk.client_run` 的结论可以 |
| 本文关于静态文件源站的结论 | `return 200` 源站 | 不能。本文的执行规则只写了静态文件配置 |

<a id="witness"></a>
## 六、可达实例

都从初始状态开始，文件内容是 `hello`。字节是选定的，没有运行过程序。

| 实例 | 内容 |
| --- | --- |
| `NgxFileTwo.ends_412` | `If-Match` 不成立，412 写完，头部写着保持连接，连接随即关闭；此后没有第二个请求 |
| `NgxFileTwo.gives_206` | `Range: bytes=1-2`，得到 206 与 `el` |
| `NgxFileTwo.cut_short` | 200 声明长度 5，发出两个字节后写出失败，永远不完整 |
| `NgxFileTwo.page_405` | 分块正文格式错误而状态是 405，并证明它不是 `NgxServe.serves` 的步骤 |

<a id="open"></a>
## 七、没有证明的内容

- **接入联合执行（DELTA-O94，新）。** 静态文件源站还没有接入多客户端的联合执行。`BL-NGX-NGX/1` 的源站是 `return 200`，不受影响；`BL-HAP-NGX/1` 需要它，并且还缺 HAProxy 连接池的模型（COV-29）。用户裁决为 P0，分两步：O94-A 提供不依赖代理品牌的独立角色接口、执行状态与事实提取，见 [DELTA-O94-A](delta-o94-a.md)；O94-B 在 D3 中与 HAProxy 的联合执行接通。
- **响应生成与部分写出。** 当前模型尚未覆盖所有响应生成与部分写出之间的交互。相关定理仅适用于已建模执行，不能据此断言真实程序的所有可达响应历史均满足相同性质。这项限制同时适用于 `return 200` 源站（[DELTA-D2-C1](delta-d2-c1.md#open)）。本文的执行 `NgxFileRun.frun` 仍把响应一次给出，所以声明保留。[DELTA-O96](delta-o96.md) 在独立角色上补了分段交出的步骤；`NgxFileRun.claimed` 等关于响应全文的结论在那里只适用于 `planned` 执行。
- **抽象的部分。** 日期的解析、媒体类型、错误页的文字、路径对应哪个文件，都是参数。`NgxFileRun.Renders` 只规定响应的状态码、内容与 `Content-Range`，没有规定 `ETag`、`Last-Modified`、`Location` 与 `Allow` 等字段的值。
- **与 C 源码的对应**以人工阅读为依据。
- **不在范围内的。** 没有版本号的请求（HTTP/0.9）、其他配置、HTTP/2 与 HTTP/3。
- **安全结论**没有新增（DELTA-O70、O73）。

## 八、四个基本问题

1. **新的安全知识。** 静态文件源站的内容选择与 RFC 9110 有四处条件差分和一处 `HEAD` 差分，它们改变响应的选择；在当前模型和已覆盖的发送规则内，没有造成响应定界不一致。响应头部写着保持连接，不说明源站会继续使用它：412 以后一定关闭。收到 405 也不说明源站认为请求正文的格式正确。
2. **适用范围。** nginx 1.31.10，自带的 `conf/nginx.conf`，HTTP/1.1。
3. **证明与依据。** 列出定理名的结论由 Rocq 证明，对象是模型。模型与源码的对应、`If-Range` 日期一行，依据是人工阅读。没有做实验。
4. **哪些假设可能改变结论。** 转写有误会改变第二至第五节。`NgxFileRfc.Reads` 若不成立，第三节的“只有四种”不再成立，差分可能更多；它不影响计划中长度与内容一致。第四、五节的结论只对已建模的执行成立，[第七节](#open)列出的部分写出可能改变它们。

## 九、文件与复核

| 文件 | 内容 |
| --- | --- |
| `implementations/models/nginx/NgxFile.v` | 响应怎样决定；发送时的文件 |
| `implementations/models/nginx/NgxFileRun.v` | 源站的执行 |
| `implementations/models/nginx/NgxFileRfc.v` | 与 RFC 9110 参考语义的对照 |
| `implementations/models/nginx/NgxFileTwo.v` | 实例 |

`NgxServe.v` 只拆出一条引理（`dflt_step`），陈述没有改变。

复核：`bash scripts/check-delta-i.sh`、`python3 scripts/check-readme-theorems.py`。实际结果与未跑的项目写在 PR 中，以同一提交的 GitHub 完整检查为准。
