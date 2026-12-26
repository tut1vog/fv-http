<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBridge HSChain HSClose HSConn HSCons HSDomain HSDrift HSExec HSFixed HSFree HSGot HSHead HSHeadTail HSIdle HSJoint HSJudge HSKeep HSKeepBut HSLife HSLimit HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStrong HSTail HSTimeout HSTrack HSTrip = 1239 -->

# HTTP 标准安全性 HS-IV-S（第一批）：分离后的条款能沿运行保持

机证在 `theories/HSKeepBut.v`（HS389–HS391，11 条）。没有新增执行域。

`HSTail.GotInvBut` 把 `HFMulti.GotInv` 拆成「正常前缀」加「一个豁免序号」，
但那只是对**一个状态**的拆分，没有任何结论说它过得了一步。
这一批给出归纳需要的两条保持性，服务器一条、客户端一条，**不多给**。

## 1. 一个序号上的条款对它那一组要求什么（HS389）

`HSTail.GotAt` 把客户端的记录对到组的**前缀**上，所以组至少和记录一样长
（`HSKeepBut.gotat_fits`）。这正是组变长时匹配仍然成立的原因：
取前缀的那个位置不会移动。

- `HSKeepBut.gotat_same`：组没变，条款直接过去。
- `HSKeepBut.gotat_grow`：组变长，记录仍对得上它的前缀；
  但**客户端已经做完的序号上组不许变长**，否则长度相等那一条会被破坏。

## 2. 服务器那一步（HS390）

`HSKeepBut.GroupsKeep` 是一步服务器动作给组留下的东西：客户端可能在对的每一组都还在，
可以更长，而客户端已经做完的序号原封不动。

- `HSKeepBut.groups_keep_same`、`groups_keep_append`：组不变、或末尾追加一组，都满足它。
- `HSKeepBut.gotinvbut_server`：这就足以把分离后的条款带过一步。
- `HSKeepBut.gotinv_server`：完整的 `GotInv` 也一样走（即 `HFMulti.gi_same` 放宽到允许组变长）。

## 3. 客户端那一步（HS391）

客户端一步最多归档一条记录，就在它当前拥有的那个序号上。
其他序号的记录没变，所以条款直接过去；它归档的那个序号上条款要重新建立，
**这就是这一步新增的唯一义务**。

- `HSKeepBut.gotinvbut_file`：归档一条，拥有者不动。
- `HSKeepBut.gotinvbut_advance`：拥有者前进一格。它**离开**的那个序号，
  条款从此要完整成立——记录必须对上整组，而不再只是前缀。
- `HSKeepBut.gotinvbut_file_advance`：两件事在同一步发生。

## 4. 这一批没有证明什么

`HSKeepBut.keepbut_obligations` 把两条并排写出来，也写明它们是什么形状：

- 归档那个序号上的条款、以及离开那个序号上的完整条款，在这里都是**前提**，不是结论。
  条款得从别处来。
- 豁免序号上根本不问——这正是拆分的用处；
  不是豁免序号时，本批**不说**条款从哪里来。
- `HSHeadTail.gotat_head_index` 是一个来源，但它自己还有三个要由实际运行建立的前提
  （组内只有一条响应、客户端只有一条记录、两侧解析有共同起点），这是 HS-F177 记下的未完成事项。

## 5. 检查

- `scripts/check-hs.sh`：49 个文件通过，本文的 `hs-count` 见页首，冻结陈述未变。
- `scripts/check-readme-theorems.py`、`scripts/entry-docs.py check-pr`：通过。
