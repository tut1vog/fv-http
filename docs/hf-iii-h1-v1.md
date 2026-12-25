# HTTP 协议形式化 HF-III-H1（进行中）：连接上一个请求的完整生命周期

HF 的最终目标、验收标准与里程碑见 [`hf-goals.md`](hf-goals.md)。本阶段属于里程碑 HF-M1-H1，是 HF-III-H 的第一个交付单元，接在 [`hf-iii-g-v1.md`](hf-iii-g-v1.md) 之后：多请求连接、Expect、提前响应与请求生命周期的整合，处理 HF-R3、HF-R4。本报告随开发更新，阶段完成时补齐三个问题、追溯、影响说明与入口文档。

HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCheck HFClient HFClientConn HFClientRead HFConditional HFConn HFConnEx HFContext HFDecode HFDuplex HFDuplexEx HFExact HFExchange HFExpect HFExpectEx HFField HFFlow HFFlowEx HFGenerate HFGiven HFIncr HFLife HFLookup HFMedia HFMessage HFMethod HFMulti HFMultiEx HFMultipart HFNegotiate HFNegotiated HFOctets HFOrigin HFPartial HFPercent HFPersist HFPipe HFProcessing HFProxy HFProxyRun HFProxyRunEx HFReceive HFRegress HFRelay HFRepr HFRequestFields HFResource HFResponseFields HFRole HFRouted HFSend HFSeq HFServerConn HFServerRead HFStatus HFSwitch HFSwitchEx HFSyntax HFTarget HFTargetUri HFTrailer HFTrip HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits = 2491 -->共 2491 条，全部不含公理。

## 0. 当前进展

| 项目 | 状态 | 位置 |
| --- | --- | --- |
| HF-R3：读完即关闭、读完即切换时的区间保持 | 已完成 | `HFLife.final_written`、`HFLife.final_kept` |
| HF-R4：Expect 与提前响应嵌入连接执行 | 设计中 | — |

### HF-R3

HF-III-D 的 `interval_kept` 从客户端仍在读取、该组已读完的状态出发。读到一条关闭连接（`after_final`）或切换协议（`CTunnel`）的最终响应时，那一步直接进入 `MClosed` 或 `MSwitched`，没有这样的中间状态。`final_written`：在读这条最终响应之前的状态上，只要它是自定界的（不是以关闭定界的 `CClose`），这一组已经全部写出（`Written`），客户端从开头收到的是前面各组的文本、接这一组的完整文本、接这条响应之后剩下的字节。`final_kept`：从那一刻起的任何运行（包括读这条响应的那一步，以及之后关闭、切换或服务器停止），两端的字节流仍以这两段开头，该组仍是已写出的。以关闭定界的最终响应保留 `HFMulti.final_interval` 的例外。
