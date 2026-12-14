# Node.js 26.15.0 上的确认

`theories/NodeReq.v` 的偏差见证与 `node_profile` 的决策点，在真实的 Node.js 上复现。这里只做确认，结论来自 `theories/` 里的模型与定理（见 `docs/node-profile.md`）。

```sh
python3 validation/node/witnesses.py /path/to/node > validation/node/results.md
```

脚本启动两个 `server.js` 回显服务器（9101 没有 `upgrade` 监听器，9102 有），每条见证开一条新连接，按列出的分段逐次 `send`（间隔 150 ms），记录应用看到的请求（或 `clientError` 的错误码）和线上的状态码。`results.md` 是在 Node.js v26.15.0（llhttp 9.5.0，linux-x64 官方二进制）上的结果。
