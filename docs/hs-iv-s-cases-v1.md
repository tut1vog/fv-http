<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBridge HSCases HSChain HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFree HSGot HSHead HSHeadTail HSIdle HSJoint HSJudge HSKeep HSKeepBut HSLife HSLimit HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1267 -->

# HTTP 标准安全性 HS-IV-S（第四批）：三类情形由同一个谓词判定

机证在 `theories/HSCases.v`（HS398–HS400，10 条）。没有新增执行域。

HS-F170 留下三类状态，在冻结域内充分条件可能失败：**请求级 408**、
**`Idled` 与 HEAD 重合**、**读侧结束之后的 400**。
它们一直被当作三个问题。

**它们不是三个问题。** `HSFiled.run_file_strict` 在这样一个序号上闭合条款的条件，
是「响应的头部就决定了整个 `HFDuplex.SentAs`」，而这件事成立**当且仅当**
客户端留下的那条记录没有正文——那是方法与状态码的一个可判定性质，与别的无关。
所以三类情形是**同一个问题在三个状态码上问三遍**，答案是一张表。

## 1. 判定它的那个谓词（HS398）

`HSCases.HeadDecides m st` 就是 `run_file_strict` 对方法与状态码要的两件事：
这次交换不是隧道，而且记录不带正文。成立时头部即是 `SentAs` 的全部
（`HSHeadTail.sentas_of_head`）；不成立时正文那一半是**真的义务**，HS-IV-S 不解决它。

- `HSCases.decides_head`：HEAD 在**除 101 以外的每个状态码**上都判定。
- `HSCases.refusal_no_body`、`refusal_no_tunnel`、`refusal_decides_iff`：
  在一个拒绝上（状态码 ≥ 300 且不是 304），**HEAD 是唯一做到这件事的方法**。

304 虽然 ≥ 300 却不带正文，所以要单独剔出来——`HSCases.decides_304` 正是说
在 304 上**任何**方法都判定；`decides_204` 是 204 上的对应说法（排除 CONNECT）。

## 2. 三类情形各自的答案（HS399）

| 情形 | 头部是否决定 | 依据 |
| --- | --- | --- |
| 请求级 408 | **当且仅当方法是 HEAD** | `HSCases.case_408` |
| 读侧结束后的 400 | **当且仅当方法是 HEAD** | `HSCases.case_400` |
| `Idled` 与 HEAD 重合 | **是** | `HSCases.case_idle_head` |

第三类上**HEAD 对应的那一半正文义务**由此解决：那一类本来就是「记录为 HEAD 而定的」，而 HEAD 判定。
按 HS-F182，这不等于该类的完整运行层判定——`HSTimeout.keep400_cases` 的三类覆盖照旧保留，
一个待证分支都没有删。

## 3. 判定（HS400）

- `HSCases.run_file_strict_decides`：谓词成立时，该序号上的条款在**运行层**上闭合，
  归档与归档并推进两种步骤都覆盖（HS-F178）
  （即 `HSFiled.run_file_strict`，把它那两个条件换成这个谓词）。
- `HSCases.three_classes`：三行并成一条。

谓词不成立时，本开发**不**闭合它；而 HS-IV-R 第三批的 `HSStrong.strict_without_minvc`
正是一个可达状态，客户端在那里**确实**把一个拒绝的正文切错了。

## 4. 这一批没有做什么

- 没有证明那两类未判定的情形在 `HSFixed.DomKeep` 内**可达**且在该序号上有归档记录。
- 没有闭合它们。它说的是：**若**它们可达，那里要证的是 `SentAs` 的**正文那一半**，
  而 HS-IV-R 第五批那套纯头部论证够不着它。
- 缺的不是任何与分帧有关的东西。

## 5. 检查

- `scripts/check-hs.sh`：52 个文件通过，本文的 `hs-count` 见页首，冻结陈述未变。
- `scripts/check-readme-theorems.py`、`scripts/entry-docs.py check-pr`：通过。
