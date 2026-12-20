# INV-XXI：跨协议响应转换与实际交付的联合不变量（INV201–INV210）

INV-XX（[`inv-v20.md`](inv-v20.md)）是跨协议响应路由的不变量：转发一步只记下目标流与是否投递。本轮在 ES-VI-E3-B（[`execution-semantics-v32.md`](execution-semantics-v32.md)）的模型上建立不变量：代理把路由后的响应转换、分帧，用 ES240 的发送步骤发到目标流，客户端用 ES240 的接收步骤收帧并验证交付。不变量把“每个流发出的帧”与“代理为路由到它的条目发出的帧”逐帧对应，交付的来源由此推出。

新文件：`theories/ESRespConv.v`、`theories/ESXResp.v`、`theories/ESRespSrc.v`、`theories/ESXRespWitness.v`。INV01–INV200 的定义没有改动，IP v1.0 没有改动。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| INV201 响应转换的联合不变量 | `YInv`：联合状态可达（ES250）；转发项数不超过交出的响应数；第 n 个转发项是第 n 个交出响应的路由（`Entry`），已发送项的帧是它的转换与规范分帧；`SentLog`：每个 HTTP/2 流发出的帧恰是 `ylog` 中这个流的帧；`LogPlan`：那正是路由到它的已发送条目的帧，按顺序拼接 | `ESXResp.YInv`、`ESXResp.yinv_init` |
| INV202 转换保持提交身份与流身份 | 每个转发项的流是 `route` 给出的流；已发送项的帧都在这个流上（`pframes_sid`），槽位仍在这一代（`gen_ok`），于是发出的键就是路由的键 | `ESXResp.Entry`、`ESXResp.pframes_sid`、`ESXResp.gen_key`、`ESXResp.sends_run` |
| INV203 状态码保持 | 最终响应的 `:status` 是 HTTP/1.1 状态码，信息响应各自的状态码不变 | `ESRespConv.cv_status`、`ESRespConv.cv_preserved` |
| INV204 保留字段保持 | 保留字段恰是去掉 hop-by-hop、`Connection` 列出的字段、`Transfer-Encoding`、`Content-Length` 之后的全部，小写，顺序不变，无新增 | `ESRespConv.Kept`、`ESRespConv.kept_up` |
| INV205 正文与长度保持 | 正文原样或按无内容规则为空；转换结果没有 `content-length`；DATA 帧拼接就是正文；客户端交付的正文逐字节等于转换后正文 | `ESRespConv.norm_cvb`、`ESRespConv.cv_frames_body`、`ESXResp.deliv_source` |
| INV206 特殊响应遵守方法上下文 | 方法取自 `xmap` 中的原始请求；回答 HEAD 无正文；101、CONNECT 的 2xx 无翻译；交付按原始方法验证 | `ESRespConv.cv_head`、`ESRespConv.cv_none`、`ESRespConv.cv_info_101`、`ESXResp.DelivOK` |
| INV207 分帧不改变内容 | 规范分帧在编码与解码状态一致时重组回转换结果，再分帧不变 | `ESRespConv.cv_realize`、`ESMsgFrame.realize` |
| INV208 实际交付满足 ES310 路由 | 每个验证交付回答路由到这个流的唯一已发送最终条目，带完整身份链（所有者、派发位置、`JId`、后端位置） | `ESXResp.deliv_source`、`ESXResp.DelivOK` |
| INV209 有限执行保持不变量 | 每一步保持 `YInv`；每条有限执行满足 `YInv` | `ESXResp.yinv_step`、`ESXResp.yinv_reach` |
| INV210 ES320 复用 ES230、ES240、ES310 | ES320 合取 `YInv` 与 ES250 的 `XInv`；交付来源由 ES240 的 `bresp_sound`、ES228 的 `es228_step`、ES230 的 `canon` 与 ES310 的 `route_chain` 推出 | `ESXResp.Concl320`、`ESXResp.es320`、`ESXMain.x_inv` |

## 1. 证明结构

| 事件 | 改变 | 保持 `YInv` 的理由 |
| --- | --- | --- |
| `YJ e`（ES250 的一步，不是 `XSend`） | `yj` | `xmap`、交出的响应只变长（`entry_ext`）；不发送的步骤不改变已有流的 `sent`，新流的 `sent` 为空（`step_keep`、`xnew_sent`） |
| `YSSend` | `yj` 的 HTTP/2 部分、`yrt`、`yen`、`ylog` | `sends_run`：发出的帧恰好追加到目标流的 `sent`，其他流不变；`ylog` 追加同样的帧 |
| `YSDrop`、`YSNone` | `yrt` 追加 `(x, None)` | 没有帧，`sel` 为空 |

## 2. 依赖

| 结论 | 依赖 |
| --- | --- |
| `cv_preserved`、`cv_valid`、`cv_realize` | 无（纯函数）；`cv_realize` 要求编码与解码状态一致（`EncOK`） |
| `yinv_step`、`deliv_source`、`es320` | ES250 的全部前提（`ESXMain` 的节变量与假设） |
| `fb_source` | 同 ES310 |
| `st_source` | E2-C 的全部前提 |
| `yr_run`、`yr_deliv`、`h2_send` | 无（实例） |

## 3. 限制

- 交付的字段块等于转换结果依赖编码与解码状态同步，是桥接义务；
- 流式路径未连到 HTTP/2 帧（ES-VI-F）；
- 只有安全性，没有活性。
