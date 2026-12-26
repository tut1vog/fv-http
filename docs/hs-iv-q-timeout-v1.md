<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBridge HSChain HSClose HSConn HSCons HSDomain HSExec HSFixed HSFree HSGot HSHead HSIdle HSJoint HSKeep HSLife HSLimit HSMain HSMinv HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTimeout HSTrack HSTrip = 1152 -->

# HTTP 标准安全性 HS-IV-Q（第六批）：两个冻结域上还剩什么

机证在 `theories/HSTimeout.v`（5 条，HS364）。没有新增执行域。

## 1. 缺口现在只剩一处，而且在末尾

把前几批串起来看：

- 读点与记录的对应已经不是待证项（HS355c、HS363，`theories/HSAhead.v`）。
- 不变量自己仍然要 `HFMulti.Framings`，而这个前提只在**服务器那一步的一个序号**上被用到
  （HS358，`HSMinv.ServerNeeds`；客户端那一步只要 `HSMinv.IdleFramings`）。
- `Framings` 在服务器已经读进请求行的地方由域自己的条件定下来
  （`HSFixed.refusal_line`：除限额状态与 408 外，每个拒绝都是在请求行读进之后作出的；
  `HSFixed.path_refusal_method` 与 `path_limit_method` 把它接到联合运行上）。

所以在 `HSFixed.DomKeep` 上剩下的只有超时造成的两种日志项：
`Refused 408 f`，以及客户端在该序号上发了 HEAD 的 `HFSeq.Idled m`。
这正是 `HSAlign.dom_keep_400_strict` 用假设排除掉的那两条。

## 2. 408 是日志的最后一条（HS364）

`HFLimits.late_halts` 已经说：在 `CloseOn408` 路径上，日志里只要出现 408 拒绝，
它就是最后一条，连接处于 `Halted` 且 `s_due = true`。
把它接到域上要一小步：域给的是 `HSClose.JPathG`，不是 `HFLimits.KeepPath`。
`HSTimeout.jpathg_keep` 把条件作为参数读出服务器那一侧的 `KeepPath`
（`HSLimit.jpath_refusal` 是它在 `RefusalStep` 上的特例），于是

- `HSTimeout.dom_keep_408_terminal`：`DomKeep` 上日志里的 408 是最后一条，连接已停、待关；
- `HSTimeout.dom_keep_408_no_more`：停下来的服务器此后不再写日志
  （`HFServerConn.server_shut`），所以它之后不再回答任何序号。

**这一条的意义**：缺口不只是「只剩一个序号」，而且那个序号在末尾之后再无响应。
超时项的框架即便与客户端不一致，它后面也没有可被挤占的响应——因为服务器不再写了。
至于那一条超时响应**自身**是否被正确归属，本批没有判定。

## 3. 域的判定写成二值的（HS364）

`HSTimeout.dom_keep_strict_or_timeout`：在 `HSAlign.DomKeep400` 上，
只要连接自己的超时项不落在客户端发了 HEAD 的序号上，就有

- 要么 `Framings`、`StrictAttrib` 以及（`live` 时）`SimAttrib`／`SimExact` 直接成立，
- 要么这条运行已经超时：日志以 408 结尾，连接 `Halted` 且待关。

`HSTimeout.dom_should_strict_or_timeout` 是同一句话在 `HSFixed.DomShould` 上的形式。
两条都没有新增域条件：408 的分支是由域自带的 `HFLimits.CloseOn408` 给出的。

## 4. 判定表

| 问题 | 之前 | 现在 |
| --- | --- | --- |
| `DomKeep`／`DomShould` 上的严格归属 | OPEN | 仍 **OPEN**，但缺口是二值的：不成立只可能是运行已超时（`dom_keep_strict_or_timeout`） |
| 超时项能否出现在中间 | 未判定 | **不能**，408 是日志最后一条（`dom_keep_408_terminal`） |
| 超时之后还会不会写出响应 | 未判定 | **不会**（`dom_keep_408_no_more`） |
| 超时那一条自身是否被正确归属 | 未判定 | 仍**未判定** |
| 剩余义务在哪 | 不清楚 | **一处**：把 `HFMulti.server_step_q` 从 `Framings` 减弱到 `HSMinv.ServerNeeds`，在 HF 的文件里 |

## 5. 这些结论说了什么、没说什么

- `dom_keep_strict_or_timeout` 的第二支**不是**「归属失败」，只是「本批没有判定」。
  不要把它读成模型里存在反例。
- 408 的终局性来自 `HFLimits.CloseOn408`，它按 HS-F143 的裁决**是一条策略，不是现行 RFC 的 SHOULD 合规要求**。
  域里本来就带着它，这里只是把它的后果读出来，没有把它说成规范义务。
- `HFSeq.Idled m` 落在客户端发了 HEAD 的序号上，这一类仍由假设排除。
  `HSFixed.but_not_enough` 的见证族正在这一类里，而那条运行的客户端不漂移，
  所以这一类不是靠漂移排除的——它是真正剩下的那一类。
- 剩下的那一处义务在 `HFMulti.server_step_q`，是 HF 的文件。HS 这边把它定位到一个序号为止
  （`HSMinv.ServerNeeds`、`mix_client_but`），减弱本身应当由 HF 收编。

## 6. 检查

- `scripts/check-hs.sh`：42 个文件通过，本文的 `hs-count` 为 1152，冻结陈述未变。
- `scripts/check-readme-theorems.py`、`scripts/entry-docs.py check-pr`：通过。
