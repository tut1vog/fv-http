# nginx 与 Node.js（llhttp）组合：请求走私

`theories/NgxNode.v`。所有定理不含 `Admitted`、不依赖公理（`scripts/check-assumptions.sh`）。

## 结论

| 组合 | 结论 | 定理 |
| --- | --- | --- |
| nginx → Node，默认配置（`Connection: close`）或 keep-alive 配置（`proxy_set_header Connection ""`） | **无走私**，对**任意**读切分、有无 `upgrade` 监听器都成立 | `pair_ngx_node_reads` |
| nginx → Node，WebSocket 配置（转发 `Upgrade`，`Connection: upgrade`），Node 有 `upgrade` 监听器 | **无走私**，任意读切分 | `pair_ngx_ws_node_listener` |
| nginx → Node，WebSocket 配置，Node **没有** `upgrade` 监听器 | **有条件**：Upgrade 请求的末尾不落在某次读的中间时无走私；否则**有走私见证** | `pair_ngx_ws_node_cuts`、`ngx_ws_split_smuggles` |
| Node（应用用 `http.request` 转发）→ nginx | 应用写出的头部按管道里的内容分帧时**无走私**；分帧不一致时 nginx 按头部切，见证 | `pair_node_ngx`、`node_cl_mismatch` |

「无走私」的形状与 `Pair.v` 相同：后端交给应用的请求序列是前端转发序列的**前缀**，逐个位置方法、target、内容都相同。

## 新的部分

`PingoraFwd.pair_ngx_node` 已经有一条 nginx → Node 的定理，但它把 Node 当作「一次拿到整条连接的字节」的函数（`be_node`），D16（升级请求之后、同一次读里的字节被丢掉）在那里表达不出来。这次换成 `NodeReq.node_feed`：Node 的读循环，以每次读到的缓冲区为输入。

1. **D18 的精确范围**（`node_req_agree_te`）：把 `LlhttpReq.node_req_agree` 的例外缩小到「Transfer-Encoding 不是空、也不恰好是单个 `chunked`」。没有 TE、或 TE 恰为 `chunked` 时，升级提前退出与任何 RFC profile 读出相同的（空）内容并停在同一字节。nginx 只写这两种 TE（它对其他 TE 回 501），所以 D18 经 nginx 不可能出现。
2. **llhttp 不往后看**（`ll_req_indep`）：llhttp 接受一条消息并剩下 `r` 时，把 `r` 换成任何字节结果都一样。由此读切分只在 D16 的丢弃处起作用。
3. **读循环**（`node_reads_prefix`）：对任何满足 `node_ok`（llhttp 若接受，就读出那一条转发请求并停在边界，且只在带 Upgrade 字段的请求上暂停）的写出类，任何读切分下应用看到的请求是前缀；有监听器时无条件，没有监听器时条件是 `cuts_ok`：带 Upgrade 字段的请求的末尾不严格落在一次读的内部。`node_ok_ctl`：严格写法加字段值里的 CTL（nginx 会转发，Node 会拒绝）都满足 `node_ok`。
4. **nginx 的两种写法**：`Pair.ngx_fwd`（丢掉客户端的 Connection、Upgrade 等逐跳字段）与 `ngx_fwd_x cv uv`（再加 `Connection: cv`、`Upgrade: uv`，涵盖默认的 `close`、WebSocket 的 `upgrade` 与 `map $http_upgrade` 写法）。`ngx_front_ctl_wider`：新的前端类包含 `Pair.ngx_front`。

## Node 的已知偏差逐条

| 偏差 | nginx → Node | 依据 |
| --- | --- | --- |
| D1–D11（语法上的接受分歧） | 不出现：nginx 写的是严格请求行与字段节 | `node_ok_ctl` |
| D12、D18（Upgrade 与 TE） | 不出现：nginx 只写空 TE 或单个 `chunked` | `node_req_agree_te` |
| D13–D15（HTTP/1.0 连接保持） | 不出现：nginx 写 HTTP/1.1 | `Pair.ngx_fwd` |
| D16（升级后丢掉同一次读的剩余字节） | 默认配置不出现（nginx 丢掉 Upgrade，`ngx_fwd_noupg`）；WebSocket 配置下有监听器时 Node 停止读 HTTP，无害；**无监听器时可挪动边界** | `pair_ngx_ws_node_cuts`、`ngx_ws_split_smuggles` |
| D17（`Connection: close` 后同一次读里的请求回 400） | 不挪边界：Node 在 close 处停下，序列仍是前缀 | `node_reads_prefix` |

## 证不出来的地方：WebSocket 配置、无监听器

`ngx_ws_split_smuggles` 是具体见证：nginx（WebSocket 头部配置）先转发一条带内容的 Upgrade 请求 `POST /u`，再在同一条保持的上游连接上转发 `POST /p`，其内容是一条完整的 HTTP 请求。读切分为「第一条的头部与部分内容 | 第一条剩余内容 + 第二条的头部 | 第二条的内容」时，Node（无监听器）把第二次读里升级请求之后的字节丢掉（D16），再把第三次读当作新请求：应用看到 `POST /u` 和 `GET /admin`，后者 nginx 从未转发。同样的读切分，有监听器时 Node 在第一条处停下（`ngx_ws_split_listener`）；按请求边界读时两条都正确（`ngx_ws_aligned`）。

这个切分为什么可能出现：Node 在头部解析完就发出 `request` 事件，应用可以在内容读完前回应；nginx 收到完整回应、且请求内容已全部写出后就把上游连接放回 keep-alive 池，下一条请求可能和上一条内容的尾部落进 Node 的同一次读。这一点是对时序的论证，没有在真实环境里复现；模型层的结论是定理。

规避：只在 WebSocket 的 location 上设 `Upgrade`/`Connection: upgrade`，或用 `map $http_upgrade $connection_upgrade` 并在后端注册 `upgrade` 监听器，或不对这类上游开 keep-alive。

## Node 在前

Node.js 本身不是代理。应用用 `http.request` 写出新请求时，Node 照抄给定的头部，按给定的 TE 决定是否 chunked，且默认不检查内容长度与 Content-Length 是否一致。所以分帧是否正确取决于应用给的头部。`pair_node_ngx`：只要写出的是 `qw_ok_ctl` 类（Content-Length 等于内容长度，或只有 `Transfer-Encoding: chunked`），nginx 读出的就是转发序列的前缀。`node_cl_mismatch` 说明这个条件不能去掉：头部写 `Content-Length: 0`、管道里却有内容时，nginx 按头部把内容当作下一条请求。任何「改写 Content-Length 却照样转发内容」的应用代码都落在这里，需要逐个检查。

## 范围

- 读循环模型 `node_feed` 来自 `NodeReq.v`（读源码 + 先前的实测）；本次没有新的实测。
- nginx 转发的 target 仍限于严格写法（`ReqFwdDev` 的 `slash_safe` 一类 target，Node 侧还没有对应的「target 不透明」引理）。
- 没有建模 CONNECT（nginx 不转发 CONNECT）。
