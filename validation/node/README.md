# Node.js 26.15.0 上的确认

`theories/NodeReq.v` 的偏差见证与 `node_profile` 的决策点，在真实的 Node.js 上复现。这里只做确认，结论来自 `theories/` 里的模型与定理（见 `docs/node-profile.md`）。

```sh
python3 validation/node/witnesses.py /path/to/node > validation/node/results.md
```

脚本启动两个 `server.js` 回显服务器（9101 没有 `upgrade` 监听器，9102 有），每条见证开一条新连接，按列出的分段逐次 `send`（间隔 150 ms），记录应用看到的请求（或 `clientError` 的错误码）和线上的状态码。`results.md` 是在 Node.js v26.15.0（llhttp 9.5.0，linux-x64 官方二进制）上的结果。

## 客户端方向

`theories/LlhttpResp.v` 的见证（读响应）用 `client_witnesses.js` 复现：

```sh
/path/to/node validation/node/client_witnesses.js > validation/node/client-results.md
```

每条见证起一个只回一次的 TCP 服务器，写出响应字节后关闭连接，由 `http.request`（按表里的方法）读取；记录 `information` 事件、最终状态码、客户端读到的内容，以及请求以 `end`、`connect`/`upgrade`（附交出的 head 字节）还是错误结束。`client-results.md` 是在 Node.js v26.15.0（llhttp 9.5.0）上的结果，与模型一致：`chunked;q=1` 和 `chunked,` 都读到连接关闭；对 CONNECT 的 407 不读内容，内容 `hiX` 作为隧道 head 交给 `connect` 事件；`Connection: close` 的 100 之后是 `HPE_CLOSED_CONNECTION`；101（请求未带 Upgrade）被当作最终响应交给应用，其后的 200 不再解析。
