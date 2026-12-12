| # | 出处 | 类型 | 结果 | 说明 |
| --- | --- | --- | --- | --- |
| 0 | RFC 9112 §3.2.1 origin-form | request | ok | `GET /where?q=now HTTP/1.1`：ACCEPT GET /where?q=now |
| 1 | RFC 9112 §3.2.2 absolute-form | request | ok | `GET http://www.example.org/pub/WWW/TheProject.html HTTP/1.1`：加上正文给出的 Host: www.example.org；ACCEPT GET http://www.example.org/pub/WWW/TheProject.html |
| 2 | RFC 9112 §3.2.3 authority-form | request | ok | `CONNECT www.example.com:80 HTTP/1.1`：ACCEPT CONNECT www.example.com:80 |
| 3 | RFC 9112 §3.2.4 asterisk-form | request | ok | `OPTIONS * HTTP/1.1`：加上正文给出的 Host: www.example.org:8001；ACCEPT OPTIONS * |
| 4 | RFC 9112 §3.2.4 asterisk-form | request | ok | `OPTIONS http://www.example.org:8001 HTTP/1.1`：加上正文给出的 Host: www.example.org:8001；ACCEPT OPTIONS http://www.example.org:8001 |
| 5 | RFC 9112 §3.2.4 asterisk-form | request | ok | `OPTIONS * HTTP/1.1`：ACCEPT OPTIONS * |
| 6 | RFC 9112 §3.3 Reconstructing the Target URI | request | ok | `GET /pub/WWW/TheProject.html HTTP/1.1`：ACCEPT GET /pub/WWW/TheProject.html |
| 7 | RFC 9112 §3.3 Reconstructing the Target URI | request | ok | `OPTIONS * HTTP/1.1`：ACCEPT OPTIONS * |
| 8 | RFC 9112 §6.1 Transfer-Encoding | fields | ok | `Transfer-Encoding: gzip, chunked`：strict：501（不认识 gzip，RFC 9112 §6.1 SHOULD）；lenient：按 chunked 分帧接受 |
| 9 | RFC 9112 §7.4 Negotiating Transfer Codings | fields | ok | `TE: deflate`：3 行字段，均接受且值相同 |
| 10 | RFC 9112 §9.6 Tear-down | fields | ok | `Connection: close`：1 行字段，均接受且值相同 |
| 11 | RFC 9110 §3.9 Example Message Exchange | request | ok | `GET /hello.txt HTTP/1.1`：ACCEPT GET /hello.txt |
| 12 | RFC 9110 §3.9 Example Message Exchange | response | ok | `HTTP/1.1 200 OK`：ACCEPT 200，正文 51 字节，连接 keep |
| 13 | RFC 9110 §5.2 Field Lines and Combined Field Value | fields | ok | `Example-Field: Foo, Bar`：2 行字段，均接受且值相同 |
| 14 | RFC 9110 §5.5 Field Values | fields | ok | `Example-URIs: "http://example.com/a.html,foo",`：2 行字段，均接受且值相同 |
| 15 | RFC 9110 §6.6.1 Date | fields | ok | `Date: Tue, 15 Nov 1994 08:12:31 GMT`：1 行字段，均接受且值相同；Date = 784887151 |
| 16 | RFC 9110 §7.2 Host and :authority | request | ok | `GET /pub/WWW/ HTTP/1.1`：ACCEPT GET /pub/WWW/ |
| 17 | RFC 9110 §7.6.3 Via | fields | ok | `Via: 1.0 fred, 1.1 p.example.net`：1 行字段，均接受且值相同 |
| 18 | RFC 9110 §7.6.3 Via | fields | ok | `Via: 1.0 ricky, 1.1 ethel, 1.1 fred, 1.0 lucy`：1 行字段，均接受且值相同 |
| 19 | RFC 9110 §7.6.3 Via | fields | ok | `Via: 1.0 ricky, 1.1 mertz, 1.0 lucy`：1 行字段，均接受且值相同 |
| 20 | RFC 9110 §7.8 Upgrade | request | ok | `GET /hello HTTP/1.1`：ACCEPT GET /hello |
| 21 | RFC 9110 §7.8 Upgrade | response | ok | `HTTP/1.1 101 Switching Protocols`：ACCEPT 101，之后切换协议（tunnel），后续字节留在连接上 |
| 22 | RFC 9110 §8.3 Content-Type | fields | ok | `Content-Type: text/html; charset=ISO-8859-4`：1 行字段，均接受且值相同 |
| 23 | RFC 9110 §8.4 Content-Encoding | fields | ok | `Content-Encoding: gzip`：1 行字段，均接受且值相同 |
| 24 | RFC 9110 §8.5 Content-Language | fields | ok | `Content-Language: da`：1 行字段，均接受且值相同 |
| 25 | RFC 9110 §8.5 Content-Language | fields | ok | `Content-Language: mi, en`：1 行字段，均接受且值相同 |
| 26 | RFC 9110 §8.6 Content-Length | fields | ok | `Content-Length: 3495`：1 行字段，均接受且值相同 |
| 27 | RFC 9110 §8.8.2 Last-Modified | fields | ok | `Last-Modified: Tue, 15 Nov 1994 12:45:26 GMT`：1 行字段，均接受且值相同；Last-Modified = 784903526 |
| 28 | RFC 9110 §8.8.3 ETag | fields | ok | `ETag: "xyzzy"`：3 行字段，均接受且值相同 |
| 29 | RFC 9110 §8.8.3.3 Example: Entity Tags Varying on Content-Negotiated Resources | request | ok | `GET /index HTTP/1.1`：ACCEPT GET /index |
| 30 | RFC 9110 §8.8.3.3 Example: Entity Tags Varying on Content-Negotiated Resources | response | ok | `HTTP/1.1 200 OK`：ACCEPT 200，正文 70 字节，连接 keep |
| 31 | RFC 9110 §8.8.3.3 Example: Entity Tags Varying on Content-Negotiated Resources | response | ok | `HTTP/1.1 200 OK`：正文被 RFC 省略（"..."），Content-Length 未满足：MORE |
| 32 | RFC 9110 §9.3.6 CONNECT | request | ok | `CONNECT server.example.com:80 HTTP/1.1`：ACCEPT CONNECT server.example.com:80 |
| 33 | RFC 9110 §9.3.6 CONNECT | request | ok | `CONNECT server.example.com:443 HTTP/1.1`：ACCEPT CONNECT server.example.com:443 |
| 34 | RFC 9110 §10.1.1 Expect | request | ok | `PUT /somewhere/fun HTTP/1.1`：只给了头部，Content-Length 1234567890987 的内容还没到：MORE |
| 35 | RFC 9110 §10.1.2 From | fields | ok | `From: spider-admin@example.org`：1 行字段，均接受且值相同 |
| 36 | RFC 9110 §10.1.3 Referer | fields | ok | `Referer: http://www.example.org/hypertext/Overview.html`：1 行字段，均接受且值相同 |
| 37 | RFC 9110 §10.1.5 User-Agent | fields | ok | `User-Agent: CERN-LineMode/2.15 libwww/2.17b3`：1 行字段，均接受且值相同 |
| 38 | RFC 9110 §10.2.1 Allow | fields | ok | `Allow: GET, HEAD, PUT`：1 行字段，均接受且值相同 |
| 39 | RFC 9110 §10.2.2 Location | fields | ok | `Location: /People.html#tim`：1 行字段，均接受且值相同 |
| 40 | RFC 9110 §10.2.2 Location | fields | ok | `Location: http://www.example.net/index.html`：1 行字段，均接受且值相同 |
| 41 | RFC 9110 §10.2.3 Retry-After | fields | ok | `Retry-After: Fri, 31 Dec 1999 23:59:59 GMT`：2 行字段，均接受且值相同；Retry-After = 946684799 |
| 42 | RFC 9110 §10.2.4 Server | fields | ok | `Server: CERN/3.0 libwww/2.17`：1 行字段，均接受且值相同 |
| 43 | RFC 9110 §11.6.1 WWW-Authenticate | fields | ok | `WWW-Authenticate: Basic realm="simple", Newauth realm="apps",`：1 行字段，均接受且值相同 |
| 44 | RFC 9110 §12.5.1 Accept | fields | ok | `Accept: audio/*; q=0.2, audio/basic`：1 行字段，均接受且值相同 |
| 45 | RFC 9110 §12.5.1 Accept | fields | ok | `Accept: text/plain; q=0.5, text/html,`：1 行字段，均接受且值相同 |
| 46 | RFC 9110 §12.5.1 Accept | fields | ok | `Accept: text/*, text/plain, text/plain;format=flowed, */*`：1 行字段，均接受且值相同 |
| 47 | RFC 9110 §12.5.1 Accept | fields | ok | `Accept: text/*;q=0.3, text/plain;q=0.7, text/plain;format=flowed,`：1 行字段，均接受且值相同 |
| 48 | RFC 9110 §12.5.2 Accept-Charset | fields | ok | `Accept-Charset: iso-8859-5, unicode-1-1;q=0.8`：1 行字段，均接受且值相同 |
| 49 | RFC 9110 §12.5.3 Accept-Encoding | fields | ok | `Accept-Encoding: compress, gzip`：5 行字段，均接受且值相同 |
| 50 | RFC 9110 §12.5.4 Accept-Language | fields | ok | `Accept-Language: da, en-gb;q=0.8, en;q=0.7`：1 行字段，均接受且值相同 |
| 51 | RFC 9110 §12.5.5 Vary | fields | ok | `Vary: accept-encoding, accept-language`：1 行字段，均接受且值相同 |
| 52 | RFC 9110 §13.1.1 If-Match | fields | ok | `If-Match: "xyzzy"`：3 行字段，均接受且值相同 |
| 53 | RFC 9110 §13.1.2 If-None-Match | fields | ok | `If-None-Match: "xyzzy"`：5 行字段，均接受且值相同 |
| 54 | RFC 9110 §13.1.3 If-Modified-Since | fields | ok | `If-Modified-Since: Sat, 29 Oct 1994 19:43:31 GMT`：1 行字段，均接受且值相同；If-Modified-Since = 783459811 |
| 55 | RFC 9110 §13.1.4 If-Unmodified-Since | fields | ok | `If-Unmodified-Since: Sat, 29 Oct 1994 19:43:31 GMT`：1 行字段，均接受且值相同；If-Unmodified-Since = 783459811 |
| 56 | RFC 9110 §14.3 Accept-Ranges | fields | ok | `Accept-Ranges: bytes`：1 行字段，均接受且值相同 |
| 57 | RFC 9110 §14.3 Accept-Ranges | fields | ok | `Accept-Ranges: none`：1 行字段，均接受且值相同 |
| 58 | RFC 9110 §14.4 Content-Range | fields | ok | `Content-Range: bytes 42-1233/1234`：1 行字段，均接受且值相同 |
| 59 | RFC 9110 §14.4 Content-Range | fields | ok | `Content-Range: bytes 42-1233/*`：1 行字段，均接受且值相同 |
| 60 | RFC 9110 §14.4 Content-Range | fields | ok | `Content-Range: bytes */1234`：1 行字段，均接受且值相同 |
| 61 | RFC 9110 §14.4 Content-Range | fields | ok | `Content-Range: bytes 0-499/1234`：1 行字段，均接受且值相同 |
| 62 | RFC 9110 §14.4 Content-Range | fields | ok | `Content-Range: bytes 500-999/1234`：1 行字段，均接受且值相同 |
| 63 | RFC 9110 §14.4 Content-Range | fields | ok | `Content-Range: bytes 500-1233/1234`：1 行字段，均接受且值相同 |
| 64 | RFC 9110 §14.4 Content-Range | fields | ok | `Content-Range: bytes 734-1233/1234`：1 行字段，均接受且值相同 |
| 65 | RFC 9110 §14.6 Media Type multipart/byteranges | response | ok | `HTTP/1.1 206 Partial Content`：正文被 RFC 省略（"..."），Content-Length 未满足：MORE；已知例子问题：RFC 9110 §14.6 的例子本身不是 HTTP-date（缺年份，月份写成 "July"），http_date 必须拒绝 |
| 66 | RFC 9110 §15.3.7.1 Single Part | response | ok | `HTTP/1.1 206 Partial Content`：正文被 RFC 省略（"..."），Content-Length 未满足：MORE |
| 67 | RFC 9110 §15.3.7.2 Multiple Parts | response | ok | `HTTP/1.1 206 Partial Content`：正文被 RFC 省略（"..."），Content-Length 未满足：MORE |
| 68 | RFC 9110 §15.5.17 416 Range Not Satisfiable | response | ok | `HTTP/1.1 416 Range Not Satisfiable`：ACCEPT 416，正文 0 字节，连接 close |
| 69 | RFC 9110 §15.5.22 426 Upgrade Required | response | ok | `HTTP/1.1 426 Upgrade Required`：ACCEPT 426，正文 53 字节，连接 keep |
| 70 | RFC 9111 §5.2.3 Extension Directives | fields | ok | `Cache-Control: private, community="UCI"`：1 行字段，均接受且值相同 |
| 71 | RFC 9111 §5.3 Expires | fields | ok | `Expires: Thu, 01 Dec 1994 16:00:00 GMT`：1 行字段，均接受且值相同；Expires = 786297600 |
