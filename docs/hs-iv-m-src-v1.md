# HS-IV-M：登记 HS-O51——响应来源的四类区分

HF-III-H1 的评审（PR #690）第四节要求 HS 登记一项新义务：把响应的**来源**分成四类，并且让提前响应那一类具有独立身份。本文是这项登记，没有新的机证内容。

## 1. 义务的内容（HS-O51）

| 来源 | 含义 | 现在在模型里的位置 |
| --- | --- | --- |
| `Took` | 已完整消费并登记的请求 | `HFSeq.entry` 的 `Took`，在 `s_log` 里有条目 |
| `Refused` | 请求级拒绝 | `HFSeq.entry` 的 `Refused`，在 `s_log` 里有条目 |
| `Idled` | 连接级超时（那条 408） | `HFSeq.entry` 的 `Idled`，在 `s_log` 里有条目，`asked` 为 false |
| **提前响应** | 已开始处理、但尚未完整登记的请求 | HF-R4 的 `s_pre`，**在 `s_log` 里没有条目** |

**第四类必须有独立身份**：即使那个请求最后被放弃（永远不会生成 `Took`），也要能追溯它的提前响应属于哪一个请求实例。

## 2. 为什么它是 HS 的义务

HS 的归属命题一直以**序号**为来源依据：客户端在序号 `i` 上记下的响应，要对应服务器在序号 `i` 上决定的那一组（`HSParse.StrictAttrib`、`HSGot.SimAttrib`、`HSAttrib.RequestAttrib` 都是这个形状）。这套依据有两个前提：

1. 服务器决定的每一组都在 `s_said` 里按序号排好；
2. 每一组都能回到 `s_log` 的同一个序号上。

HF-R4 之后第 2 条不再普遍成立：提前响应进入 `vgroups`，而 `s_log` 里没有对应条目，`vdone` 也可能超过 `length (s_log s)`（见证是 `HFExpectConnEx.early_close`：`s_log x3 = []` 而 `vdone x3 = 1`）。于是——

- **`HFMulti.NoPre`（`s_pre s = []`）本轮作为前提接受**，按评审第四节的裁决，HS 不在本轮消除它。
- 但**记录级的命题在有提前响应的运行上不能当安全结论来读**：`RequestAttrib`、`ExceptionAttrib` 这类「序号 `i` 上有一条 `asked` 记录」的结论，只在 `NoPre` 下成立。
- 这一轮已经判定的结论不受影响：`HSIdle.strict_attrib_should`、`HSIdle.sim_attrib_head_should` 的来源依据是 `s_said`／`s_log` 的序号，`NoPre` 在它们的执行域里由 HF 的定义给出，**它们的陈述会在 #690 合入后按 `vgroups` 重写**（见第 3 节）。

## 3. 本项目这条线接下来要做的

1. **#690 合入后**：把 `theories/HSIdle.v` 里以 `nth_error (s_said s) i` 为来源依据的地方（`HSIdle.Crossing`、`HSIdle.Crossing0`、`HSIdle.AheadC`、`HSIdle.AheadI`、`HSIdle.MInvC`）改按 `vgroups`，并按 HF-R4 的新 `HFMulti.MInv`（含 `PreOk`、`c_owner k <= vdone s`）重写 `HSIdle.client_step_x1` 与 `HSIdle.server_step_free`。HF 已确认 `HSIdle` 这一侧由本线自己改。
2. **给第四类来源一个独立身份**：现在 `s_pre` 只带响应，不带它属于哪个请求实例。HS 这边需要的是一个「来源」关系，能对提前响应给出一个与 `s_log` 序号并列、但不依赖 `Took` 是否最终出现的标识。评审建议的 `AnsweredFor`（HF-F97）与这件事是同一个缺口的两端：HF 负责把义务绑到当前请求，HS 负责把归属绑到同一个请求实例。
3. **HS262 的收尾**：HF-R3 已正式关闭，`HFLife.final_written_closed` 与 `final_kept` 一族可以直接复用；HS262 剩下的那一段（客户端已收到 FIN 又关闭自己这一侧）等 #690 合入后接上。本文没有做，因为 `HFLife.v` 还不在 main 上。

## 4. 这项登记没有做什么

- 没有改动任何机证内容、冻结文本或已有陈述，只增加了 `docs/entry/hs.md` 的条目与本文。
- 没有给任何定理加 `NoPre`：HS 这一侧现有定理的陈述一字未动，`NoPre` 是 HF 在 #690 里加在它自己那些结论上的。
- 没有判定「提前响应被读走之后客户端的归属是否仍然成立」——那正是 HS-O51 要解决的问题，排在第 3 节第 1、2 两步之后。

Rocq 改动：无（本文只是登记）。HS 三十三个文件<!-- hs-count: HSAnswer HSAttrib HSBridge HSChain HSConn HSCons HSDomain HSExec HSFree HSGot HSHead HSIdle HSJoint HSKeep HSLife HSMain HSObl HSObs HSOct HSParse HSPartial HSPipe HSProto HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 882 -->共有 882 条定理、引理与推论，无公理、无未完成证明。
