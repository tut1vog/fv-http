# HF-VIII A 客户端盲测记录

仅依据指定目录下的 Coq 定义和给定接口。下列引用省略文件扩展名 .v。选择 UA 角色，即使通过代理也仍是 UA。实现面向 Python 3.9+，仅用字节操作和标准队列。没有做形式化精化证明。

## 从规约到接口

- `Grammar.pchar/query`、`ClientReq.client_ok`、`H1Ser.ser`。直连发送路径和查询，代理发送带 http 与 authority 的绝对目标，Host 保留输入。空路径补斜杠。只接收普通 ASCII 域名与可选数字端口，端口限制 0–65535，不处理用户信息、片段或国际化转换。假定调用者已选好下一跳。同一连接固定直连或代理，直连按忽略域名大小写及省略默认 :80 判定同一目标，代理允许多目标。未判定 DNS、权限或跨源连接合并。
- `HFClient.ContentOk`、`ClientReq.client_ok`。没有 GET/HEAD 正文已获对端支持的信息，所以仅 POST 允许正文或分块。空 POST 默认显式发送长度 0。空正文拒绝 Expect。参数无效、路由不符、当前不能发时抛 ValueError，非字节输入抛 TypeError。规约没给出这些 API 选择。
- **初读疑问（补发规约后已解决）**。从 `HFExpect.CompliantXRun` 经 `HFClient.ClientReq`、`ClientReq.client_ok` 追到 `H1Ser.ser_ok` 会要求没有 Transfer-Encoding。补发的 `HFClientStream.v` 明确给出了另一条流式发送及等待路径，详见下文。
- `HFClientConn.K_start/K_write`、`HFPipe.Pace`。不做自动重试，假定不能恢复未完成的非幂等操作。GET/HEAD 后可接 POST，POST 等到最终响应。request 返回即当作已写出，除 Expect 留下的整段编码正文外不建模部分写入、背压或写失败。
- `HFExpect.X_go/X_timeout/X_stop/X_write`、`HFH1Lifetime.client_lifetime`。tick 只表示 Expect 等待到期，其他超时可传 lost。100 按队首归属释放正文一次，其他 1xx 不释放。按可见顺序处理，同一批 100 后接最终响应时可以先发正文，已知流结束或 100 自身带 close 则不发。等待时先收到完整最终响应头就取消正文、禁止复用，仍读完响应后关闭。规约允许停止，也没有唯一规定非关闭最终响应后是否继续写入。仅收到不完整头时 tick 仍可发送。417 不自动重试。
- `Response.interim_up`、`HFAssoc.A_interim/A_told`、`HFClientConn.K_interim`。未发 Upgrade 时把 101 作为 info 继续等，尽管 `Response.tunnel` 把 101 归为 CTunnel，`HFExpect.final_got` 也用不同的 interim 判据。没有隧道事件。1xx 带 close 时立即结束并报未完成。状态码原样报告三个十进制数字的整数值，未映射未知码。应用解释可另用 `HFStatus.recv_class/interpret`，其对范围外状态按服务端错误分类。
- `Response.StatusLine/strict_ua/RBody`、`Spec.Fields/Body/Chunked`。选 CRLF、状态码后必有空格、字段冒号前无空白，允许折行以空格展开。HEAD、1xx、204、304 优先无正文，忽略其长度元数据；205 仍按普通边界读。相同十进制长度可重复，忽略逗号列表空项，全空或冲突报错。正文分帧需要 TE 时拒绝同时有 CL、HTTP/1.0 TE 和单一 chunked 之外的编码。解析扩展语法并丢弃扩展及尾字段，尾字段永不改写边界。
- **传输解码与边界分层**。`Response.TeClose/RB_te_close` 允许末项非 chunked 的合法 TE 在 fin 完成，`HFH1TransferUse.no_offers/delivered` 区分愿意接受的编码及去块后的剩余编码。此接口无剩余编码元数据且没有解码器，故将不支持的 TE 作为应用错误提前关闭。这比可识别的线格式范围窄。未解码 Content-Encoding。
- `HFPersist.Persists`、`HFH1PersistenceReview.sendable`、`HFAssoc.Unowned`、`HFH1Receive.interrupted`。1.0 仅显式 keep-alive 时可持续，close 优先。无长度无 TE 时仅 fin 完成，lost 不补全。连接提前结束时以一次 error 概括尚未应答的队列，已完整的回复保留。无主字节一律报错关闭，关闭当次未读剩余字节丢弃。关闭后 feed/tick 返回空列表。
- **增量判错时机与资源**。`HFClientRead.ClientSays`、`Response.RHeadDead/RBodyDead`、`Spec.FieldsDead/ChunksDead` 描述某些不可延长前缀。代码提前检查状态前缀、控制字符、块大小首字节及数据分隔符，部分字段名或扩展错误会等到整行或流结束。未完整实现前缀可行性判定。长度和块大小以 2^63−1 为本地上限，未给总内存、行长或请求数设限，完整正文驻留内存。

## 补发 HFClientStream.v 后的复核

- `factor/fixed` 分离定长序列化条件和共同义务。`outgoing` 组合 `duties`、`HFSend.ReqStream` 和 `Ends`，由 `delivered` 得到严格的请求字节。`chunked_client` 显式证明示例可走 outgoing，且不满足旧 ClientReq。原问题是旧入口的适用范围，分块本身已有规约路径。
- `capable` 和 `HFSend.ReqFraming.qf_peer` 对所有等级都要求 knows=true，且 TE 和 CL 互斥、最终编码为 chunked。接口没有单独的版本知识参数，显式 chunked=True 约定调用者已知下一跳支持 HTTP/1.1，使用代理时指该代理。不能从本机写出 HTTP/1.1 推导这一知识。若未知或仅支持 1.0，应保持默认定长。该布尔事实如何获得或更新未在 outgoing 中规定，也未由代码验证。
- `HFContext.obeys` 和 `HFSend.ReqFraming.qf_length` 使等级选择独立于版本知识。本接口已收到完整 bytes，按 ahead=true 处理，包括空正文。默认定长符合 Should 的这一要求；强制单一 chunked 只按 Must 处理，不能套用 `chunked_client` 中 Should、knows=true、ahead=false 的实例。编码选择一个数据块加零块，空正文只有零块。
- `plan/exchange` 将 outgoing 接入 `HFExpect.PlanOk/XRun` 和 `HFRequestFields.WaitOk`。其中 w 包含头和数据块，v 为零块及尾段；等待的切分点在头后，留住所有数据块和 v。`expected` 要求非空的原始正文，零块本身不够。`held` 给出开始写正文的必要条件，100 或最终响应已收到，或等待已超时。此实现选择提前最终响应时放弃正文。等待有限，由调用者触发 tick。补发规约后只需明确接口前提，收发逻辑保持原样。

复验覆盖直连和代理，空正文、hello 及包含非 ASCII、零字节和换行的正文；检查 TE 与 CL 互斥、空正文禁止 Expect、103 继续等待、100 所有二段切分位置、重复 100、超时后迟到 100、提前 417 及正文和零块合并发送一次。均通过。

## 独立自测

以 Python 内联断言运行，未另存测试。覆盖 HEAD、分块 GET 和 Expect POST 连续三请求，响应含带引号扩展、尾字段和 100，枚举切分索引 0–199 并逐字节重放。另测复用、重复与冲突长度、TE 与 CL 共存、错误块分隔符、非法前缀、fin 与 lost、分块超时后迟到 100、提前最终头取消正文、代理目标、显式关闭和非法请求。均通过。没有外部对照或互操作测试。

## 评价反馈后的 HTTP/1.0 复核

初版错误地在无正文分支之后才检查 Transfer-Encoding 的版本限制，导致 HTTP/1.0 的 HEAD 响应带该字段且指定 keep-alive 时仍能复用。前文“忽略其长度元数据”仅指确定正文边界。根据 `HFH1Receive.old_transfer/after_response/client_fault` 和 `HFH1CoverageTransfer.Faulty10`，1.0 响应只要有该字段就必须标错并关闭。`HFH1Receive.empty_but_faulty` 直接展示了 204 的空正文和强制关闭可以同时成立。`stop_reading` 还禁止继续收取后续响应或发新请求。这些条件独立于 `HFPersist.Persists` 的 keep-alive 判定。

已将版本检查移至完整响应头解析后，先于临时响应、Expect 正文释放和无正文分支。选择以 error、close 表示故障，不交付该响应，不再解析余字节。1.1 仍按无正文语义确定边界。对无 Transfer-Encoding 的 1.0，未显式保活时禁止新请求；仅有临时响应时可继续等当前最终响应，明确 close 时立即结束。

独立断言复验 288 组组合，全部通过。覆盖 HEAD 200、GET 204/304、等待 Expect 的 POST 100、GET 101/103，分别搭配 1.0 或 1.1、无传输编码字段或 chunked 或空值、无 Connection 或 keep-alive 或 close 或两者兼有、整批或逐字节输入。追加响应并检查是否继续交付、能否新发请求及 tick 是否误发正文。
