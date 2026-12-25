# HS-IV-L C 组：一条运行跨过整条流水线（HS-F107 的缺口）

HS-F107 指出 A 组证明的是**当前队首**那条请求的响应组可以完整读取，「尚未证明从流水线初始状态经过前面所有响应组后，任意指定序号的响应组都能够正确读取」。B 组的 HS232（`HSTrack.group_run`）把一个组沿整条运行跟住了，但它给不出**交接状态**：该组读完、客户端正站在下一个组首字节的那个状态——而这正是让同一套论证对下一条请求再跑一遍所需要的东西。本轮补上交接，并沿组的序列迭代。

两句话的结论：

1. **交接存在**（`HSChain.group_hand`）：若客户端从某个组的首字节起步、该序号及其以上都还没有记录，而运行最终越过了这条请求，那么运行途中存在一个状态，在那里该组已经整组记下（逐条 `Response.rsp_sim`）、客户端正站在该组之后的字节上、归属序号恰好前进了一格、下一条请求名下还是空的。
2. **沿流水线迭代**（`HSChain.groups_run`）：若输入里排着的是 `qs` 这串请求各自的响应组，那么**每一条已越过序号的请求**，它名下的记录就是**它自己那个组**，顺序一致，逐条 `rsp_sim`。中间状态仍然没有任何附加前提。每组各自选择自己的收尾，所以「前两组 `CKeep`、第三组 `CClose`」这类正常序列在覆盖范围内；同一条结论也直接写在 `HFMulti.GTexts` 上（`HSChain.groups_run_gtexts`）。

Rocq 改动：新增 `theories/HSChain.v`（10 条结果）。HS 二十八个文件<!-- hs-count: HSAnswer HSBridge HSChain HSConn HSCons HSDomain HSExec HSHead HSJoint HSKeep HSLife HSMain HSObl HSObs HSOct HSParse HSPipe HSProto HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 711 -->共有 711 条定理、引理与推论，无公理、无未完成证明。SD 1.0 与 HS-Proto v1.0 冻结清单未改，HF 与 SD-II 的定义一行未动。

## 1. 两条关于记录的基本事实

沿途先证两条本身就该有的事实：

```coq
Lemma owner_mono c k k' : KRun c cfresh k -> KRun c k k' -> c_owner k <= c_owner k'.
Lemma got_keeps c k k' i : KRun c cfresh k -> KRun c k k' -> i < c_owner k ->
  got_of i (c_got k') = got_of i (c_got k).
```

归属序号沿运行不会倒退；已经落在更早请求名下的记录此后再也不会被动。两条都是对 `HFClientConn.KStep` 的十个构造子逐一检查：只有 `K_interim` 与 `K_final` 添记录，而且添在**当时的** `c_owner` 上；`K_start` 让 `c_sent` 与 `c_wait` 同时加一，序号不动；`K_final` 与 `K_skip` 让队列变短，序号只会前进；`K_extra` 要求队列为空。序号的算术用的是 `HFClientConn.KInv` 的 `ki_waits`。

## 2. 交接：`group_hand`

```coq
Theorem group_hand c k k' q os ws w z h : KRun c cfresh k ->
  c_wait k = q :: os -> c_in k = w ++ z -> Wrote (req_method q) (offers_upgrade q) ws w false h ->
  got_of (c_owner k) (c_got k) = [] -> KRun c k k' -> c_owner k < c_owner k' ->
  exists k1 y os1, KRun c k k1 /\ KRun c k1 k' /\ c_in k1 = z ++ y /\ c_wait k1 = os ++ os1 /\
    c_owner k1 = S (c_owner k) /\ Forall2 rsp_sim ws (got_of (c_owner k) (c_got k1)) /\
    got_of (c_owner k1) (c_got k1) = [].
```

不变量 `HSChain.ChainAt` 就是 `HSTrack.GroupAt`，只是把交接写进了它的第一支：组一读完，就把「读完时的那个状态」连同三件事一起记住——客户端站在哪里（`c_in k1 = z ++ y`，`y` 是读组期间到达的字节）、队列剩下什么（`c_wait k1 = os ++ os1`，`os1` 是读组期间新发出的请求）、下一个序号及其以上还是空的。这一支在后续任何一步下都原样成立，不需要分情况，这正是迭代便宜的原因。

三个细节：

- `y` 必须存在：读组期间可以有新字节到达，它们接在 `c_in` 尾部，所以交接时客户端前方是 `z ++ y` 而不是 `z`。
- `os1` 必须存在：读组期间可以发出新请求（HS-F109 要求不把这件事禁掉），它们排在队列尾部，所以交接时队列是 `os ++ os1`。
- 「下一个序号还是空的」沿读组的每一步保持：这期间添的记录都落在 `c_owner k` 上，落不到更高的序号去。前提只要求**当前序号**名下为空；更高序号不可能已有记录，这是 `HFClientConn.KInv` 的 `ki_owns` 的推论，本轮把它单独提出来（`HSChain.got_above`），不再写成前提（HS-F111）。

## 3. 沿流水线迭代：`groups_run`

```coq
Fixpoint WroteSeq (qs : list request) (wss : list (list response)) (w : bytes) : Prop :=
  match qs, wss with
  | [], [] => w = []
  | q :: qs', ws :: wss' => exists w1 w2 h, w = w1 ++ w2 /\ Wrote (req_method q) (offers_upgrade q) ws w1 false h /\ WroteSeq qs' wss' w2
  | _, _ => False
  end.

Theorem groups_run c k k' qs wss os' w z : KRun c cfresh k ->
  c_wait k = qs ++ os' -> c_in k = w ++ z -> WroteSeq qs wss w ->
  got_of (c_owner k) (c_got k) = [] -> KRun c k k' ->
  forall j ws, nth_error wss j = Some ws -> c_owner k + j < c_owner k' ->
    Forall2 rsp_sim ws (got_of (c_owner k + j) (c_got k')).
```

每一层各自给出自己的 `h`（HS-F110）：第一组可以 `CKeep`、第二组 `CKeep`、第三组 `CClose`，归纳本来就不依赖它们相同。这与 `HFMulti.GTexts` 允许的一样，两者的对应也证了：`HSChain.wrote_seq_snoc` 把一组接到序列尾部，于是 `HSChain.gtexts_wrote_seq` 把 `GTexts` 翻译成 `WroteSeq`，`HSChain.groups_run_gtexts` 把同一条结论直接写在 `GTexts` 上。

对请求列表归纳。第 0 条用 `HSTrack.group_run_passed` 直接得到；第 `j+1` 条先用 `group_hand` 走到交接状态 `k1`，那里 `c_owner k1 = S (c_owner k)`、`c_wait k1 = (qs' ++ os') ++ os1 = qs' ++ (os' ++ os1)`、`c_in k1 = (w2 ++ z) ++ y = w2 ++ (z ++ y)`、而且 `k1` 以上还没有记录——于是归纳假设在 `k1` 上原样适用，序号 `c_owner k + S j = c_owner k1 + j`。

队列尾 `os'`（流水线里排在这些组之后、还没有响应的请求）与读组期间新发的请求一起被吸收进归纳，所以结论对「边读边发」的流水线同样成立。

## 4. 前提与适用域

如实写清楚：

1. **响应字节要先到齐**：前提 `c_in k = w ++ z` 里的 `w` 是**所有**这些组的字节，也就是说在起始状态它们已经在缓冲区里了。读组**期间**新到达的字节是允许的（它们落进 `y`），但「第 j 个组的字节在客户端读到那里时才到」这种情形不在本轮结论里——那需要另外证明「从一个组首响应的真前缀上读不出响应，因此客户端只能等」，本轮没做。
2. **起点**：客户端要站在第一个组的首字节，且该序号及其以上都还没有记录。这比 A 组与 B 组的「该请求名下还没有记录」强一点（要求更高的序号也空），在流水线起点上是自然的。
3. **组本身**：每个组都是 `HFDuplex.Wrote` 的 `d = false`，即这个组**不是以连接关闭定界的**（不走 `W_close` 一支）；组内最后一条响应仍然可以带 `CClose`，各组也各自选择自己的收尾。以关闭定界的组（`ByClose`）不在本轮结论里。
4. **强度**：逐条 `Forall2 rsp_sim`，即 HS-O48b-1；字面相等（HS-O48b-2）仍然 OPEN。
5. **来源**：组仍然是作为前提给进来的；把它接到服务器自己的日志（`s_said`）上是 HS-O48a 与评审提出的「加强版 GI」那条路，本轮没有做。

## 5. 对 HS-O48b-1 与 HS-F107 的回答

| 命题 | 本轮之前 | 本轮之后 |
| --- | --- | --- |
| 队首请求的组能完整读回（A 组） | 已证 | 已证 |
| 一个组沿整条运行被原样记下（HS232，B 组） | 已证 | 已证 |
| 从流水线起点经过前面所有组，**任意已越过序号**的组都被语义一致地记录（HS-F107 指出的缺口） | **未证** | **已证**（`groups_run`，条件见第 4 节） |
| HS-O48b-1（语义一致） | 单请求 YES | 整条流水线 YES（在第 4 节的条件下） |
| HS-O48b-2（字面相等） | OPEN | OPEN |
| 记录与服务器日志 `s_said` 的对应 | OPEN | OPEN（评审的「加强版 GI」优先目标） |

## 5a. HS-F110 到 HS-F112 的整改

| 编号 | 要求 | 处理 |
| --- | --- | --- |
| HS-F110 | 去掉「所有响应组共享同一个 `h`」 | `WroteSeq` 的 `h` 移进每一层存在量词；并建立与 `HFMulti.GTexts` 的对应（`gtexts_wrote_seq`、`groups_run_gtexts`）。`d = false` 的含义也写准了（第 4 节第 3 条）：它说的是这个组不以连接关闭定界，不是说末条响应不能带 `CClose` |
| HS-F111 | 去掉「未来序号记录为空」这条冗余前提 | 前提收窄为 `got_of (c_owner k) (c_got k) = []`；更高序号不可能有记录由 `HFClientConn.KInv` 的 `ki_owns` 推出（`HSChain.got_above`） |
| HS-F112 | 区分安全性与推进性 | 全文改为「**任意已越过序号**的组均被语义一致地记录」。`c_owner k + j < c_owner k'` 是前提：本轮**没有**证明客户端一定能越过每一个请求，也不打算把推进性纳入安全性研究 |

## 6. 本轮没有做的事

- 没有改 `HFMulti` 或 HF 的任何定义、定理，也没有经过 `HFAssoc.Answers`。
- 没有碰 SD 1.0、SD-II、HS-Proto v1.0 的冻结文本。
- 没有把任何未证条件挪进执行域定义。
- 没有处理「响应字节分批到达」的情形（第 4 节第 1 条）。按评审的提示，下一轮的材料已经齐了：`HFDuplex.front_read` 的 `u ++ v = xs ++ b` 形式配上长度关系，说明收到的字节少于首条响应时读不出它；再配 `HFMulti.no_refuse` 处理拒绝跳过。这里不需要证明「客户端只能等待」——它仍可以做别的合法动作。
- 没有证明推进性（客户端一定越过每一个请求），也不把它纳入安全性研究（HS-F112）。
- 没有开始代理改写、多连接或 HTTP/2。

## 7. 复现

```
dune build theories/HSChain.vo
bash scripts/check-hs.sh
python3 scripts/check-readme-theorems.py
python3 scripts/entry-docs.py check-pr --base origin/main
```

## 8. RFC 条文

本轮没有引用规范条文：结论都是对 HF 既有定义与定理（`Wrote`、`front_read`、`KInv`、`got_of_snoc`）与本研究线既有结果（`HSPipe.group_no_skip`、`HSTrack.group_run_passed`）的组合。**本会话没有独立抓取 RFC 原文**（网络白名单不含 RFC 条文站点）。
