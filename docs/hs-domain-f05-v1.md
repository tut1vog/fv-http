# HSD-F05：空闲 408 见证的 RFC 合规核对

PR 1015 的复验（2026-12-30）发现，`TRNeed.stray_` 的报文缺少 HF 模型之外的四项 RFC 义务。本阶段补一条满足这四项的见证，竞争时序与失步机制都和原来相同。没有引入公理（`HSDIdle2.idle2_verdict`、`idle2_both`、`idle2_fields` 的 `Print Assumptions` 都是 “Closed under the global context”）。

## 一、见证

`HSDIdle2.idle2_`：客户端 `HFMultiEx.cl2` 开始并写出请求 `qu`；服务器 `HFMultiEx.origin_idle` 什么也没读到，因空闲写出 408 并结束写；408 到达客户端，客户端把它读作唯一在途请求的响应。事件次序与 `TRNeed.stray_` 逐项相同，只换了两条报文：

```
GET /a HTTP/1.1
Host: a
User-Agent: hsd-witness/1

HTTP/1.1 408 Request Timeout
Date: Wed, 30 Dec 2026 05:00:00 GMT
Connection: close
Content-Type: text/plain; charset=utf-8
Content-Length: 185

Request Timeout: the server received no request on this connection within the time it was prepared to wait. This condition is temporary; the request may be repeated on a new connection.
```

## 二、四项义务

| 规范 | 要求 | 见证 | 定理 |
| --- | --- | --- | --- |
| RFC 9110 §6.6.1 | 有时钟的源站 MUST 为 2xx、3xx、4xx 生成 Date | `Date: Wed, 30 Dec 2026 05:00:00 GMT`（§5.6.7 的 IMF-fixdate） | `idle2_fields` |
| RFC 9110 §8.3 | 生成带内容的报文时 SHOULD 生成 Content-Type | `Content-Type: text/plain; charset=utf-8` | `idle2_fields` |
| RFC 9110 §10.1.5 | 用户代理 SHOULD 在每个请求中发送 User-Agent | `User-Agent: hsd-witness/1`，只有一个产品标识 | `idle2_fields` |
| RFC 9110 §15.5 | 除 HEAD 外，4xx SHOULD 带说明错误、并说明是临时还是永久的表示 | 正文说明未在等待时间内收到请求、这是临时情况、请求可以在新连接上重发 | `idle2_fields`（正文即 `why_v`，185 字节） |

模型表达不了两点，在此写明：Date 的值是否就是响应生成的时间（§6.6.1 中“最佳近似”的 SHOULD），以及服务器是否确实有时钟。前者在模型里只是一个形式合法的值。后者是对执行的假设：没有时钟的源站 MUST NOT 生成 Date，所以本见证对应的是有时钟的源站。

## 三、其余结论不变

| 项 | 定理 |
| --- | --- |
| 单连接执行可达 | `HSDIdle2.idle2_xrun`、`idle2_jrun` |
| 在 `DomBoth` 与 `ExecRfc` 中 | `HSDIdle2.idle2_both`、`idle2_rfc`（经 `HSDIdle.rfc_path`） |
| 冻结 SD 2.0 失步、核心不成立 | `HSDIdle2.idle2_desync1`、`idle2_not_core` |
| 失步机制 | `HSDIdle2.idle2_desync`：`DA_none`，即服务器在没有遇到请求时作出这条响应（`H_unasked`），客户端把它用作请求 0 的答复（`H_used`） |
| 五项与四项义务合在一起 | `HSDIdle2.idle2_verdict` |

## 四、请求复验

如果这条见证通过复验，完整 RFC 合规域上 HTTP/1.1 的 MUST、SHOULD 两格就可以从“NO 候选”改为 NO。改动等复验之后再做；在此之前，报告 [`hs-domain-ii-v1.md`](hs-domain-ii-v1.md) 的归档表保持不变。
