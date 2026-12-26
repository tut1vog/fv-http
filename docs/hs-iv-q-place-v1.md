# HTTP 标准安全性 HS-IV-Q（第三、四批）：同一字节起点，与归纳里框架一致性的位置

<!-- hs-count: HSAlign HSAnswer HSAttrib HSBridge HSChain HSClose HSConn HSCons HSDomain HSExec HSFixed HSFree HSGot HSHead HSIdle HSJoint HSKeep HSLife HSLimit HSMain HSMinv HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 1140 -->

两件事，机证分别在 `theories/HSPlace.v`（7 条，HS353a、HS354a、HS355a–b）
与 `theories/HSMinv.v`（13 条，HS356–HS358）。都没有新增执行域。

## 1. 同一字节起点读出同一个头部（HS355a）

前三批把归属收缩成「客户端读出该记录的那一点，是不是服务器那条响应的起点」。
这一批证明：**只要起点相同，读出的就是同一个头部**，而且

- 不要求客户端的字节读到服务器那条响应的末尾，也不要求超过它；
- 不要求两侧用同一个解析 profile，也不要求对请求方法有共识；
- 完全不用 `HFMulti.Framings`。

`HSPlace.begins_common`：同一串字节的两个开头，总有一个是另一个的开头（`app_eq_app`）。
于是两侧的头部解析落在同一串字节的两个开头上，按哪一边更长分两种情形，
各用一次 `HSRHead.head_octets_close` 或 `HSRHead.rhead_prefix_one`，
得到 `HSPlace.head_same_start`：版本、状态码一致，字段语义相似，close 声明相同。

正文没有进来——这正是它不需要「读到末尾」的原因：
头部在正文之前就定下来了，客户端即使在正文中途停下、或者把后面的字节一起读进来，
读到的仍然是那条响应的头部。走私之所以可能，不在于头部读错，而在于**起点**选错。

## 2. 起点写成偏移量（HS355b、HS353a、HS354a）

`HSPlace.place_head` 把上面那条写成两侧的偏移量：
客户端在自己已收字节的 `length p1` 处开始读，服务器那条响应在已写字节的 `length p2` 处开始，
已收字节是已写字节的开头（`HFConn.conn_ends` 给出的 `Begins (c_all k) (s_out s)`），
两个偏移量相等时结论成立。等长前缀相同这一步是 `HSPlace.prefix_at_length`。

`HSPlace.GotAtOffset` 是带区间的条件，HS-F158 要的四项都在里面：
服务器响应组的起点与组内起点（后者用 SD-II 的 `SOResp.Piece`，`u` 就是组内那条响应自己的字节）、
客户端消费该记录时的读点（`c_all k = p1 ++ a`）、以及两者的偏移量关系（`length p1 = length p2`）。
`HSPlace.got_at_offset_head` 给出每条记录与**它自己那一条**组内响应在版本、状态码、
字段语义与 close 声明上一致；`got_at_offset_close`、`got_at_offset_stops` 接到
`HSClose.close_stops_client`：服务器声明的 close 就是客户端读到的 close，客户端此后不再归档。

和 `HSRHead.GotAtGroup` 比，这里不再是「存在一段满足两侧解析关系的字节」，
而是「那一段就在两侧各自的字节里、在这两个偏移量上」。
**仍然未证的是偏移量相等本身**，这正是客户端漂移会破坏的东西。

## 3. 归纳里框架一致性用在哪（HS356–HS358）

HS-F156 要求先调整归纳不变量，才能用上「豁免一个序号」。调整之前得先知道前提用在哪里。

`HSMinv.FramingsAt` 是逐序号的版本，`framings_at` 说全局条件就是它对所有序号成立。
`HSMinv.IdleFramings` 是只要求连接自身记录（`Idled`）那些序号的版本。

**客户端一侧只用到后者**。`HSIdle.idle_group_client` 把前提恰好用在一个序号上，而那个序号的记录是 `Idled`；
它上面的两条引理也一样。`HSMinv.idle_group_client_idle`、`crossing0_ahead_idle`、
`fill_framings_idle`、`aheadc_client_fill_idle` 是换成弱前提后的版本，
`HSMinv.client_step_idle` 是客户端那一步的不变量保持——证明脚本就是 `HSIdle.client_step_x1` 的，
只有前提与它那两处用法不同（`theories/HSIdle.v` 一个字没改，它的陈述照旧）。

`HSMinv.MixRun` 把这件事写成运行：客户端步只要求连接自身记录上的一致，服务器步要求全局的。
`mixrun_minvc`、`mixrun_strict` 说明这样的运行照样带着 `HSIdle.MInvC`，
因而照样给出严格归属。`HSIdle.jrun_minvc` 是每一步都要求全局条件的特例（`framings_idle`）。

**服务器一侧仍然要全局条件，但也只用在一个序号上**：它答复的那一个
（`HFMulti.group_client`，经 `HFMulti.server_step_q`）。`HSMinv.ServerNeeds` 把这一点写下来。
`HSMinv.mix_client_but` 则说明：被豁免的序号上只要没有连接自身的记录，客户端各步对它毫无要求。

所以「豁免一个序号」要清的障碍只剩一处：答复该序号的那一步。
把它也换成逐序号前提，需要 HS 自己接手那一步的证明——本批**没有**做。

## 4. 判定表的变化

| 命题 | 上一轮 | 本轮 |
| --- | --- | --- |
| 同一起点的两次读取给出同一个头部 | 未证 | **YES**（`HSPlace.head_same_start`，不需读到末尾） |
| 起点写成两侧偏移量后的归属与 close 保持 | 未写 | **YES**（`place_head`、`GotAtOffset`、`got_at_offset_head/close/stops`） |
| 偏移量相等本身 | 未证 | 仍**未证**（客户端漂移正是破坏它的东西） |
| 归纳的客户端一侧需要多强的框架一致性 | 未判定 | **只要连接自身记录那些序号**（`client_step_idle`、`MixRun`、`mixrun_strict`） |
| 归纳的服务器一侧 | 未判定 | 仍需全局条件，但只用在被答复的那个序号（`ServerNeeds`） |
| `DomKeep`／`DomShould` 严格归属 | OPEN | 仍 OPEN |

## 5. 这些结论说了什么、没说什么

- `GotAtOffset` 是**条件，不是定理**。本批证的是「在它之下归属与 close 保持成立」，
  以及它比 `HSRHead.GotAtGroup` 多记了位置。偏移量相等没有被证明，也没有被证伪。
- `head_same_start` 只管头部。正文的边界仍然看方法，走私仍然可能——
  它说的是走私不来自头部读错，而来自起点选错。
- `MixRun` 不是一个新的执行域，它是把「每一步各自需要多强的前提」写出来的记法；
  最终判定仍然针对冻结的 `HSFixed.DomKeep` 与 `DomShould`。
  本批没有给执行域添加任何限制。
- 服务器那一步的逐序号化**没有做**，所以「豁免一个序号 ＋ 别的终止条件 ⟹ 严格归属」
  仍未判定，HS337–HS340 的方向仍然只是方向。
- `client_step_idle` 的证明脚本是 `HSIdle.client_step_x1` 的副本（只改前提与两处用法），
  这是为了不动 HSIdle 已有的陈述；重复是刻意的。

## 6. 检查

- `scripts/check-hs.sh`：40 个文件通过，本文的 `hs-count` 为 1140。
- `scripts/check-readme-theorems.py` 与 `scripts/entry-docs.py`（`generate`／`reset`／`check-pr`）见 PR 描述。
