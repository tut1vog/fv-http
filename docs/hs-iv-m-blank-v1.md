# HS-IV-M：HS273c 的第一半——遵守 `Should` 的客户端取不走那条 408

HS273a（`docs/hs-iv-m-idle-v1.md`）留下两处没盖住的状态。第一处是：客户端先用 `K_extra` 取走那条 408 的一部分，之后又在同一序号登记请求，于是前方成了「头部已被丢掉的一组的真尾巴」。本文把这一处按执行域切开：**遵守 `Should` 的客户端根本取不走那一组的任何字节**，于是这一处对它们不存在；剩下的是宽松客户端那一半。

## 1. 写出的那一组前面不可能有非空的空白前缀

`K_extra` 要 `HFAssoc.Unowned (c_lv c) (c_in k) n` 且 `n <> CStop`，而 `Unowned` 只有三个构造子：`U_close` 给 `CStop`（被排除）、`U_blank` 要求输入是空白、`U_adrift` 要求客户端**不**遵守 `Should`。所以对遵守 `Should` 的客户端，被取走的只能是空白。而一组写出的响应前面不可能有非空的空白前缀：

```coq
Lemma pline_crlf p pos y : pline p pos (CR :: LF :: y) = LOk [] y.
Lemma statusline_nonempty rp ver st rs : ~ StatusLine rp [] ver st rs.
Lemma blank_rhead_nil rp u T ver st rs fs x' : blank u = true -> RHead rp (u ++ T) ver st rs fs x' -> u = [].
Lemma wrote_rhead m up ws x dd kk : Wrote m up ws x dd kk -> exists ver st rs fs x1, RHead rstrict x ver st rs fs x1.
Lemma blank_wrote_nil m up ws u T dd kk : blank u = true -> Wrote m up ws (u ++ T) dd kk -> u = [].
```

链条是：`blank u = true` 且 `u <> []` 时 `u` 以 CRLF 开头（`HFServerRead.blank` 的定义就是 CRLF 对），于是 `Spec.pline` 读出的第一行是空的；而状态行不可能是空的（严格那支里 `v ++ SP :: …` 本身非空，宽松那支里 `matches (RPlus lenient_ws) w1` 经 `Abnf.plus_charclass` 要求 `w1 <> []`）；`Response.RHead` 正是「第一行 ＋ 状态行 ＋ 字段」，所以矛盾。`wrote_rhead` 把它抬到一组的层面：三个构造子里 `W_final` 与 `W_interim` 都由 `HFOctets.RspOctets` 的 `Spells`（取 `z` 为空或为其后的文本）给出整段文本的 `RHead`，`W_close` 的 `HFOctets.ByClose` 定义里直接就有。

于是：

```coq
Lemma unowned_blank_nil c k n m up ws w dd kk v : obeys (c_lv c) Should -> Unowned (c_lv c) (c_in k) n -> n <> CStop ->
  Wrote m up ws w dd kk -> w = c_in k ++ v -> c_in k = [].
```

**这一步没有给任何定理加客户端前提**：它说的是「如果客户端遵守 `Should`，那么这一步取走的是空的」，宽松客户端那一半原样留着。

## 2. 收紧的不变量与客户端侧的保持

既然取不走，就可以把 HS273a 的情形收紧成「一点都没取走」，`Spent` 也就不需要了：

```coq
Definition Crossing0 (k : cconn) (s : sconn) (T : bytes) : Prop :=
  nth_error (c_sent k) (c_owner k) = None /\ S (c_owner k) = s_done s /\ got_of (c_owner k) (c_got k) = [] /\
  s_write s <> WOpen /\
  exists m ws r dd kk, nth_error (s_log s) (c_owner k) = Some (Idled m) /\ nth_error (s_said s) (c_owner k) = Some ws /\
    ws = [r] /\ rsp_status r = 408 /\ Wrote m false ws T dd kk.
Definition AheadX0 k s T : Prop := Ahead k s T \/ Crossing0 k s T.
Definition MInvX0 k s : Prop :=
  GotInv k s /\ (reads k -> exists consumed T, c_all k = consumed ++ c_in k /\ s_out s ++ s_left s = consumed ++ T /\ AheadX0 k s T).
```

`crossing0_crossing` 与 `minvx0_minvx` 把它接回 HS273a 的一般形式，`minvx0_fresh` 给初始状态。**HS273c 的主结论**：

```coq
Lemma client_step_x0 c d k k' s : obeys (c_lv c) Should -> JRun c d jfresh (k, s) -> KStep c k k' -> Framings k' s ->
  MInvX0 k s -> MInvX0 k' s.
```

**客户端的每一步都保持这个不变量，而且不带任何数量界。** 十个构造子里值得说的是三类：

- 读取步（`K_interim`、`K_final`、`K_skip`）在越过的情形下**不可能发生**，因为它们要求 owner 处有请求（`crossing_no_read`）。
- `K_start`：请求正好落在那个序号上（由 `nth_error (c_sent k) (c_owner k) = None` 与 `HFClientConn.KInv` 夹出 `c_owner k = length (c_sent k)`），于是那条 408 按新请求的方法读出来，情形退回 `HFMulti.Ahead` 本身（`crossing0_ahead`）。这里用的 `idle_group_client` 是 `HFMulti.group_client` 对这一种记录的论证，**不需要 `JRun`**（只要 `Framings`），而且保留原来的那个 `dd` 标志——原版返回的是一个新的存在量词，用在这里会接不上。
- `K_extra`：由第 1 节，遵守 `Should` 的客户端这一步取走的是空的，所以前方那段一字不少，情形原样保留。

## 3. 还差什么

- **宽松客户端那一半**（`U_adrift`）没有判定。按评审要求，如果宽松客户端确实使归属命题失效，应当保留该执行并正式判定 NO；本文**没有**把 `obeys … Should` 加到任何已有定理上，它只出现在 `client_step_x0` 与 `unowned_blank_nil` 这两条新结论里。
- **HS273b 仍只有一半**：从 `Crossing0` 出发的服务器步与 HS273a 里说的一样（会破坏它的那几步都要求 `s_write s = WOpen`），但**从 `Ahead` 走到 `Crossing0`** 的那一步在流水线情形下仍然卡在 `HFMulti.Later` 的推广上（HS273a 第 4 节第二条），本文没有做。
- 所以 **HS273d 一步未做**，`JRun ∧ HeadKnown → StrictAttrib` 仍然 OPEN。
- 没有改动任何冻结文本，也没有改 HF 的定义或语义。

Rocq 改动：`theories/HSIdle.v` 从 7 条增至 19 条。HS 三十三个文件<!-- hs-count: HSAnswer HSAttrib HSBridge HSChain HSConn HSCons HSDomain HSExec HSFree HSGot HSHead HSIdle HSJoint HSKeep HSLife HSMain HSObl HSObs HSOct HSParse HSPartial HSPipe HSProto HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSTrack HSTrip = 815 -->共有 815 条定理、引理与推论，无公理、无未完成证明。
