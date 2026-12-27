<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBridge HSChain HSClose HSConn HSCons HSDomain HSExec HSFixed HSFree HSGot HSHead HSIdle HSJoint HSKeep HSLife HSLimit HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTimeout HSTrack HSTrip = 1173 -->

# HTTP 标准安全性 HS-IV-R（第一批）：不变量比要证的性质更强

机证在 `theories/HSNeed.v`（9 条，HS369–HS371）。没有新增执行域。

HS-F168 指出的问题是：「现有证明最后一次用到某个前提的位置」不等于
「安全性质最后一个缺失的条件」。这一批就从这里下手，把三件事在同一个状态上分开：

- `HFMulti.Framings`——归纳所取的分帧条件；
- `HSIdle.MInvC`——归纳所携带的不变量；
- `HSParse.StrictAttrib`——要证的性质。

## 1. 分帧条件不是状态的性质（HS369）

`HSFixed.but_not_enough` 的那条运行——两侧都在 `Should`、客户端从不漂移、
连接自己的 408 落在客户端发了 HEAD 的序号上——在 `HSClose.idle_head_breaks` 之下
`HFMulti.Framings` **失败**。

本批证明在同一个状态上：

- `HSNeed.idle_head_minvc`：`HSIdle.MInvC dk3 (ref_s2 m)` 成立（四项逐一按定义算出来：
  没有归档任何记录、没有写出任何字节、客户端自己的序号正是服务器已到的序号，
  于是 `HSIdle.aheadc_none` 给出前方文本）；
- `HSNeed.need_not_framings`：所以存在一条 `HSFixed.DomShould` 的运行，其上
  `~ Framings`、`~ HeadKnown`，而 `MInvC`、`GotInv` 与 `StrictAttrib` 全都成立。

也就是说：**分帧条件对不变量和严格归属都不是必要的**。
它是归纳走通所需要的东西，不是状态所满足的东西。

**这一条没有说**：归纳可以去掉它重做。一个状态不是一条运行，
而且 `HSIdle` 的客户端那一步在它读到的每个序号上都用到这个条件（HS-F169）。

## 2. 性质只用到不变量的第一项（HS370）

`HSNeed.strict_needs_only_gotinv`：`HSParse.StrictAttrib` 只需要 `HFMulti.GotInv`
（`HSIdle.gotinv_strict` 本来就是这个形状），`HSNeed.minvc_gotinv` 是投影。

`MInvC` 其余三项（`PreOk`、`c_owner k <= vdone s`、读点的析取）**不是性质要的，是步骤要的**。
`HSNeed.GotInvKept` 与 `gotinv_kept_of_minvc` 把这件事写成明确的形状：
如果能证「在运行上 `GotInv` 蕴涵 `MInvC`」，那么客户端那一步就只需保持 `GotInv`。
那个前提**不是白给的**——`idle_head_minvc` 只说它在空转-HEAD 那个状态上成立，
一般情形没有任何证据。这正是 HS-F168 要判的那件事，本文**不作判断**。

## 3. 哪些步骤才可能破坏 `GotInv`（HS371）

`GotInv` 只提到三样东西：服务器的响应组、客户端已归档的记录、客户端自己的序号。
所以三样都不变的步骤破坏不了它，不管它对字节做了什么：

- `HSNeed.gotinv_server_same`、`gotinv_server_quiet`：`vgroups` 不变（或 `s_said`、`s_pre` 都不变）则保持；
- `HSNeed.gotinv_client_same`：`c_got` 与 `c_owner` 都不变则保持。

于是要操心的只剩客户端的归档步骤（哪些是归档步骤见 `HSAlign.kstep_got`）
与服务器的答复步骤。这是 HS372–HS374「正常前缀与末尾特殊响应分离」的落脚点。

## 4. 判定表

| 问题 | 状态 |
| --- | --- |
| `Framings` 对 `MInvC` 是否必要 | **否**（`need_not_framings`，`DomShould` 上的见证） |
| `Framings` 对 `StrictAttrib` 是否必要 | **否**（同一见证） |
| `StrictAttrib` 是否需要完整 `MInvC` | **否**，只需 `GotInv`（`strict_needs_only_gotinv`） |
| 运行上 `GotInv` 是否蕴涵 `MInvC` | **未判定**（HS370 的核心前提，只在空转-HEAD 状态上验证过） |
| `GotInv` 单独是否对步骤封闭 | **未判定**；但不动组、记录、序号的步骤已证保持（HS371） |
| 归纳能否在没有 `Framings` 的情况下重做 | **未判定** |

## 5. 这些结论说了什么、没说什么

- 第 1 节是**一个状态**上的分离，不是对整条归纳的判定。不要读成「分帧一致可以去掉」。
- 第 2 节不是说 `MInvC` 的其余三项无用，而是说它们服务于步骤而不是结论；
  要去掉它们，得先判定「运行上 `GotInv` 是否蕴涵 `MInvC`」，本文没有判定。
- 第 3 节的三条是按 `GotInv` 的定义读出来的，本身不含任何协议内容，
  作用是把 HS372–HS374 的工作面缩到归档步骤与答复步骤。

## 6. 检查

- `scripts/check-hs.sh`：43 个文件通过，本文的 `hs-count` 为 1173，冻结陈述未变。
- `scripts/check-readme-theorems.py`、`scripts/entry-docs.py check-pr`：通过。
