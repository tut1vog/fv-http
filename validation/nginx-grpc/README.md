# nginx `grpc_pass` 实测

`run.py` 在编译出的 nginx 1.31.10 上逐条复现 `theories/NgxGrpc.v` 的见证与一致定理的算例：

- 后端是用 `h2` 包写的假 gRPC 服务端（h2c），记下收到的字段与 DATA，按用例回应（普通响应、Trailers-Only、先发 `content-length: 0` 再发 trailers）；
- 前面是只配了 `grpc_pass grpc://127.0.0.1:18081;` 的 nginx（`http2 on`，h2c）；
- 客户端走 h2c，另有一条 HTTP/1.1 请求测 TE 规则。

```
python3 -m venv /tmp/venv && /tmp/venv/bin/pip install h2
/tmp/venv/bin/python validation/nginx-grpc/run.py /path/to/objs/nginx
```

nginx 用 `auto/configure --with-http_v2_module` 编译即可。任何一条与模型不一致时脚本以非零状态退出；CI 在 `validation/nginx-h2h3` 之后跑它。最近一次结果在 `results.md`。
