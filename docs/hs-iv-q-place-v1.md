# HTTP 标准安全性 HS-IV-Q（第三至五批）：同一字节起点、读点与组边界，与归纳里框架一致性的位置

<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBridge HSChain HSClose HSConn HSCons HSDomain HSExec HSFixed HSFree HSGot HSHead HSIdle HSJoint HSKeep HSLife HSLimit HSMain HSMinv HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 1147 -->

三件事，机证分别在 `theories/HSPlace.v`（7 条，HS353a、HS354a、HS355a–b）、
`theories/HSAhead.v`（7 条，HS355c、HS363）与 `theories/HSMinv.v`（13 条，HS356–HS358）。
都没有新增执行域。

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
读到的仍然是那条响应的头部。

准确的说法只有一句（HS-F163）：

> 在共同字节前缀上，从相同位置成功解析出的响应头具有一致语义。
> 方法相关的正文定界差异仍可能造成后续读取位置分离。

**不要**把它读成「走私只因起点选错」或者任何关于全部走私、全部语义失步的成因判定。
同一个起点上头部语义一致，并不妨碍两侧按不同的方法给正文定界
（HEAD 与非 HEAD 就是这样），而正文边界不同会让**下一次**读取的起点分开。
本批证的只是起点相同那一刻的头部，不是其后读点如何演化。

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

但 `GotAtOffset` 到此为止，还不是记录来源的完整刻画（HS-F164）：

- 其中存在量化的 `w`、`pp` **尚未**与服务器实际输出里该组的那一段区间绑定；
- 客户端的 `p1` 也**没有**绑定到产生这条历史记录的那次消费事件。

所以要分开说：**当前读点上的响应对应**已经在 `HSIdle.MInvC` 之下证明（第 4 节的
`HSAhead.minvc_read_case`），而**任意历史记录的实际区间来源**并没有由 `GotAtOffset`
单独证明。既然读点那一条已经够用，本轮不再扩展 `GotAtOffset`。

## 3. 读点就是组边界，除非在交叉态（HS355c）

上一节剩下的是「偏移量是否相等」。**归属定理背后的不变量本来就带着答案**，而且是二值的。

`HSIdle.MInvC` 说客户端消费掉的字节，就是服务器写出字节的同一段前缀（两侧同一个 `consumed`），
随后要么 `HFMulti.Ahead`——还没到的文本以当前组里客户端尚未归档的那部分开头——
要么 `HSIdle.Crossing0`，交叉态。
在第一支上两个偏移量按构造就是相等的：`HSAhead.wrote_first_head` 说一组的文本以它第一条响应的头部开头
（服务器写出的三种方式逐一验证），于是 `HSPlace.place_head` 直接适用，
得到 `HSAhead.aheadi_read_head` 与 `ahead_read_head`：
**客户端在读点上读到的，就是该组下一条尚未归档的响应的头部**。

`HSAhead.read_head_or_crossing` 是二值的形式：在不变量成立的运行上，
客户端读点上的响应就是该组下一条尚未归档的响应——**除非这条运行处在交叉态**。
整个陈述里没有任何分帧条件；交叉那一支就是走私本身（`HSIdle.lax_adrift` 是其中的一条运行）。

也就是说，在读点这一层上，归属缺的不是定理签名里的「分帧一致」这个前提，而是「不处在交叉态」。
这句话只管**定理签名**：不变量 `HSIdle.AheadC` 的内部仍然要求剩余响应组能按客户端请求的方法
解释为合法写出（`Wrote (req_method q) (offers_upgrade q) …`），所以签名上去掉 `Framings`
并不等于不变量内部不再要求方法分帧一致。这一点由 HS-IV-R 直接处理。

## 4. 交叉那一支自己会关掉（HS363）

上一节的二值结论里，交叉是唯一剩下的分支。它关掉的条件在库里已经有：
`HSIdle.crossing_no_read` 说交叉态在当前序号上**没有**客户端发出的请求
（`Crossing0` 的第一项就是 `nth_error (c_sent k) (c_owner k) = None`）。
而客户端要归档一条响应，这一步本身就要从 `c_wait` 取出一个请求，于是在当前序号上必有请求。

`HSAhead.minvc_aheadc` 把这件事写出来：在不变量成立的运行上，只要当前序号上有一个已发出的请求，
交叉那一支就不成立，剩下的只有 `HSIdle.AheadC`。由此

- `HSAhead.minvc_read_case`：客户端读出的那条记录，**就是该组下一条尚未归档的响应**
  （`SentAs r r'`，经 `HSIdle.read_case_c`）；
- `HSAhead.minvc_read_head`：同一件事在字节一层——读点上就是那条响应的头部。

两条的前提里都没有分帧条件，也没有「不处在交叉态」。

**但这不是说归属不再需要分帧一致。** 不变量 `HSIdle.MInvC` 本身仍然是由
`jrun_minvc`（`obeys (c_lv c) Should` ＋ `HFMulti.Framings`）或
`jrund_minvc`（不漂移 ＋ `Framings`）得到的。本节搬动的是缺口的位置：
读点与记录的对应**不再是**待证项，剩下的全部落在「如何在没有 `Framings` 的情况下建立 `MInvC`」上。
第 5 节说的就是这一条路现在走到哪。

## 5. 归纳里框架一致性用在哪（HS356–HS358）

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

## 6. 判定表的变化

| 命题 | 上一轮 | 本轮 |
| --- | --- | --- |
| 同一起点的两次读取给出同一个头部 | 未证 | **YES**（`HSPlace.head_same_start`，不需读到末尾） |
| 起点写成两侧偏移量后的归属与 close 保持 | 未写 | **YES**（`place_head`、`GotAtOffset`、`got_at_offset_head/close/stops`） |
| 偏移量相等本身 | 未证 | **在 `Ahead` 那一支上成立**（`HSAhead.ahead_read_head`）；剩下的是交叉态 |
| 读点上的响应是不是该组下一条尚未归档的响应 | 未判定 | **是，除非处在交叉态**（`HSAhead.read_head_or_crossing`，无任何分帧条件） |
| 当前序号上有已发出请求时交叉是否可能 | 未判定 | **不可能**（`HSAhead.minvc_aheadc`，由 `HSIdle.crossing_no_read`）；于是读点与记录的对应在 `MInvC` 之下无条件成立（`minvc_read_case`、`minvc_read_head`） |
| `MInvC` 能否在没有 `HFMulti.Framings` 的情况下建立 | 未判定 | 仍**未判定**——缺口整体移到了这里 |
| 归纳的客户端一侧需要多强的框架一致性 | 未判定 | **只要连接自身记录那些序号**（`client_step_idle`、`MixRun`、`mixrun_strict`） |
| 归纳的服务器一侧 | 未判定 | 仍需全局条件，但只用在被答复的那个序号（`ServerNeeds`） |
| `DomKeep`／`DomShould` 严格归属 | OPEN | 仍 OPEN |

## 7. 这些结论说了什么、没说什么

- `GotAtOffset` 是**条件，不是定理**。本批证的是「在它之下归属与 close 保持成立」，
  以及它比 `HSRHead.GotAtGroup` 多记了位置。偏移量相等在 `Ahead` 那一支上成立，
  在交叉态上不成立，而**交叉态是否能由不漂移的客户端达到，本批没有判定**。
- `HSAhead.minvc_read_case`、`minvc_read_head` 的前提里虽然没有分帧条件，
  但 `HSIdle.MInvC` 本身目前只能由 `jrun_minvc`／`jrund_minvc` 得到，两者都要 `HFMulti.Framings`。
  这两条**不是**「归属不需要分帧一致」，而是「读点与记录的对应不再是待证项」。
- `HSAhead.read_head_or_crossing` 只管**读点上的那一条**响应，
  不是对 `c_got k` 里每条记录的陈述；它也要求服务器已经决定了当前序号的那一组
  （`c_owner k < vdone s`），边界上那一支（`HFMulti.vopen` 里提前决定的响应）没有覆盖。
- `head_same_start` 只管头部。正文的边界仍然看方法，走私仍然可能——
  它说的是走私不来自头部读错，而来自起点选错。
- `MixRun` 不是一个新的执行域，它是把「每一步各自需要多强的前提」写出来的记法；
  最终判定仍然针对冻结的 `HSFixed.DomKeep` 与 `DomShould`。
  本批没有给执行域添加任何限制。
- 服务器那一步的逐序号化**没有做**，所以「豁免一个序号 ＋ 别的终止条件 ⟹ 严格归属」
  仍未判定，HS337–HS340 的方向仍然只是方向。
- `client_step_idle` 的证明脚本是 `HSIdle.client_step_x1` 的副本（只改前提与两处用法），
  这是为了不动 HSIdle 已有的陈述；重复是刻意的。

## 8. 检查

- `scripts/check-hs.sh`：41 个文件通过，本文的 `hs-count` 为 1147。
- `scripts/check-readme-theorems.py` 与 `scripts/entry-docs.py`（`generate`／`reset`／`check-pr`）见 PR 描述。
