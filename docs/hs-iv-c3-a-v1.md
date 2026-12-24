# HTTP 标准安全性 HS-IV-C3-A（HS131–HS140）：规范生命周期与观察对应

前四轮（HS-IV-A 到 HS-IV-C2-R）里，「一条请求」在执行域中始终只是一个由协议关系承认的提交事件：`R (buf) m rest` 把缓冲区的一个前缀交出去，执行域对这个前缀**内部**的结构一无所知。响应事件（HS-IV-C1）和头部阶段（HS-IV-C2）都只是状态上的计数器，与形式化解析语义没有接口。交叉评审对这两处的判定（HS-F53：头部阶段标记不等于头部已完成；HS-F52：`strict` 守卫与 RFC 9112 §9.3 的对应没有建立）都源自同一个原因：**执行域里没有「请求头部」这个对象**。

**本版已按 PR #617 交叉评审的 HS-F61–F65 整改**（逐条见第 15 节）：Expect 见证的发送方义务、三类响应的统一关联规则、`NormalEnd` 的解释范围、源码里对 RFC 9112 §9.3 的声明、以及四处强于实际陈述的定理描述。

本轮补上这个对象，并在它之上重建一次生命周期：头部完成、请求身份、响应与对应请求的关联、临时响应／最终响应／请求完成三者的区分、Expect–100-continue、持久连接的正常终止。所有定义都接到仓库里已有的形式化 HTTP 语义上（`Spec.Head`、`Spec.Req`、`Exec.head_loop`、`Sound`／`Complete`／`Mono`／`Dead`），不再新造一个与解析器无关的计数器。

Rocq 文件是新增的 `theories/HSHead.v`（53 条结果，其中 14 条来自 HS-F61–F65 的整改）。HS 十五个文件<!-- hs-count: HSConn HSCons HSDomain HSExec HSHead HSKeep HSLife HSMain HSObs HSProto HSRecv HSRel HSResp HSSend HSSpec = 453 -->共有 453 条定理、引理与推论，无公理、无未完成证明。SD 1.0（`SDCore`、`SDGeneric`、`SDGenericH1`、`SDTrans`）一个字没有改动，HS-Proto v1.0 冻结清单未变，既有 HS 文件的定理陈述也没有改动。

## 0. 三问答复

**问一：形式化的 HTTP 协议本身是否保证不会发生请求走私？**
在本轮新建的规范生命周期执行域 `HSHead.NormExec` 与它自身的观察 `HSHead.nobs` 下：**是**，已形式化证明（`HSHead.hs_norm_no`、`HSHead.hs_norm_not_yes`）。这是第五个二值结论。对「完整的形式化 HTTP/1.1」这个问题本身：**仍然 OPEN**，见第 9 节的覆盖表与第 11 节的未解决问题。

**问二：如果不能，需要补充什么条件？**
本轮没有为安全结论补充任何新的协议准入条件。新域的提交侧条件与 HS-IV-B 完全相同（证明见 HS138），没有排除任何 HS-IV-B 允许的收发行为。新增的头部阶段不是条件而是**记录**：HS131 证明了协议关系承认的每一次提交，其缓冲区里本来就已经有一个完整头部（`HSHead.rel_rfc_head`），所以要求「提交之前先落一个头部事件」不排除任何执行。

**问三：是否已经形式化证明？**
是，在上述执行域与观察上。`scripts/check-hs.sh` 逐条检查了 453 条结果都闭合在全局上下文中（无公理、无 `Admitted`）。

**问四：原始命题是否已经回答？**
没有。`∀τ∈𝓔_HTTP, ¬ChainSmuggling(π(τ))` 的 `𝓔_HTTP` 仍然小于完整的 HTTP/1.1：本轮的域仍不含 CONNECT 隧道、协议升级、流水线请求之间的乱序响应、超时与 417，响应方向比 HS-IV-C1／C2 的域**更窄**（见第 11 节 HS-O23）。本轮的贡献是把请求方向的执行域与形式化解析语义接上，并且证明请求方向没有因此变窄。

## 1. HS131：基于已有形式化语义的「请求头部完成」

定义不新造语义，直接用 `Spec.Head`（请求行＋字段行＋空行）：

```coq
Definition HeadFull (x : bytes) (rl : reqline) (fs : list field) (h : nat) : Prop :=
  exists rest, Head lenient_req x rl fs rest /\ h + length rest = length x.
Definition HeadAt (x : bytes) (rl : reqline) (h : nat) : Prop := exists fs, HeadFull x rl fs h.
```

`h` 是头部在 `x` 中占的字节数。可判定的对应物是 `head_end`，它跑已有的解析器 `Exec.head_loop`，燃料给足：

```coq
Definition head_end (x : bytes) : option (reqline * list field * nat) :=
  match head_loop lenient_req (S (length x)) x with
  | Ok (rl, fs) rest => Some (rl, fs, length x - length rest)
  | _ => None
  end.
```

| 结果 | 内容 |
| --- | --- |
| `HSHead.head_end_sound` | `head_end x = Some (rl, fs, h) -> HeadFull x rl fs h`（经 `Sound.head_loop_sound`） |
| `HSHead.head_end_some` | `HeadAt x rl h -> exists fs, head_end x = Some (rl, fs, h)`（经 `Complete.head_loop_complete`；字段列表只相似不相等，故用 `exists fs`） |
| `HSHead.head_end_at` | **单向**：由 `head_end` 的返回值得到 `HeadAt`；完整的双向关系要把它与 `head_end_some` 合起来用（HS-F65 订正） |
| `HSHead.head_at_app` | 头部一旦完整，追加字节不改变它：`HeadAt x rl h -> HeadAt (x ++ y) rl h`（用 `ESBytesRFC.pline_app'`、`fields_app'`） |
| `HSHead.head_at_pos` | `HeadAt x rl h -> 0 < h`：头部至少一个字节，所以头部事件不是空事件 |
| `HSHead.head_end_app` | 可判定版本的追加不变性 |

`head_at_app` 是把头部完成接进连接模型的关键：连接上的字节是逐步到达的，若「头部完成」不是单调的，头部事件就会在后续字节到达后失效。

## 2. HS132：请求身份、方法、目标与完整头部的关系

本轮要回答的是：一次被协议关系承认的提交，其方法与目标是否由连接上的字节唯一确定，并且由**头部**确定。

| 结果 | 内容 |
| --- | --- |
| `HSHead.head_det` | 任意两个 profile 下解析同一字节串，得到的**请求行与剩余字节串相同**（经 `Mono.Head_mono` 归一到 `lenient`，再用两次完整性）。结论**不含**字段列表——字段列表之间只有 `Complete.head_loop_complete` 给出的相似关系（HS-F65 订正）。这一条意味着头部的边界与请求行不依赖 profile 的选择 |
| `HSHead.head_at_unique` | `HeadAt x rl1 h1 -> HeadAt x rl2 h2 -> rl1 = rl2 /\ h1 = h2`：请求行与头部长度由字节串唯一确定 |
| `HSHead.Chunked_length`、`Body_length`、`ReqBody_length` | 正文解析后的**剩余长度不超过输入长度**（分块、定长、无正文三种情形）。这是 `rel_rfc_head` 的位置算术需要的单调性，**不是**「消费量等于解析长度」（HS-F65 订正） |
| `HSHead.req_head` | `Req lenient_req x r rest close -> HeadAt x (req_method r, req_target r, req_version r) h` 且 `h + length rest <= length x`：**一条完整请求的方法与目标就是它头部的方法与目标** |
| `HSHead.rel_rfc_head` | `RelRfc x m rest -> exists t v h, HeadAt x (m, t, v) h /\ h + length rest <= length x`：协议关系承认的每一次提交，缓冲区里都已经有一个完整头部 |

`rel_rfc_head` 是 HS138 的全部依据：头部阶段不排除任何提交。

## 3. HS133–HS134：规范生命周期执行域

状态 `HSHead.nst` 在 HS-IV-B 的六个连接字段之外，记录四类生命周期信息：

```coq
Record nst := NS {
  n_sent : nat; n_deliv : nat; n_read : nat; n_pos : nat;
  n_ends : list nat; n_starts : list nat; n_open : bool;
  n_heads : list (reqline * list field * nat);
  n_prov : list nat; n_cont : list nat; n_fin : nat }.
```

- `n_heads`：**已完整解析的请求头部**，每项是请求行、字段列表和它在流中的结束位置。这不是计数器：每一项都由 `head_end` 从当时的缓冲区算出来，带着解析结果本身。
- `n_starts`：每条读方报文的**起点**，按 HS-IV-C2-R 的结论显式记录，不再用累计提交终点重建（本轮研究约束第一条）。
- `n_prov`／`n_fin`：临时响应（1xx）发给了哪些请求，以及已经收到最终响应的请求条数。
- `n_cont`：对哪些请求发过 100-continue。

事件与步骤关系 `HSHead.NStep` 有九个构造子。与前几轮相比，三处是新的：

1. **`NS_head`**：要求 `length (n_heads s) = length (n_ends s)`（没有正在解析的头部）并且 `head_end (nbuf ws s) = Some (rl, fs, h)`。**头部事件只有在解析器真的在缓冲区里读出一个完整头部时才能发生**，这正是 HS-F53 要求的收紧：上一轮的 `KS_head` 只要求缓冲区非空。
2. **`NS_commit`**：要求 `length (n_heads s) = S (length (n_ends s))`，即提交的是那条头部已经解析完的请求；同时把 `n_pos s` 记进 `n_starts`。
3. **`NS_prov` / `NS_final` / `NS_continue`**：响应事件带请求下标，`i < length (n_heads s)`，即**只能回应一个头部已经解析出来的请求**。`NS_prov` 不改变 `n_fin`，`NS_final` 把它加一，`NS_commit` 改变的是 `n_ends`／`n_starts`——三者在状态上互不重叠，这就是 HS134 要求的「临时响应、最终响应、请求完成事件」的形式区分。

不变量 `HSHead.n_inv`（经 `INVCore.ind_invariant`）给出：

```
length (n_ends s) <= length (n_heads s) <= S (length (n_ends s))
length (n_starts s) = length (n_ends s)
n_fin s <= length (n_heads s)
Forall (fun i => i < length (n_heads s)) (n_prov s ++ n_cont s)
0 < length (n_heads s) -> 0 < n_read s
```

由它直接得到 HS133 要的关联性：

| 结果 | 内容 |
| --- | --- |
| `HSHead.n_final_head` | 每个已发最终响应的下标都对应一个已解析的头部 |
| `HSHead.n_prov_head` | 临时响应同理 |
| `HSHead.n_resp_arrived` | 任何响应事件（临时或最终）发生过，就说明连接上已经读到过字节。**仅凭这一条不能断定对应请求的头部完整**（HS-F65 订正） |
| `HSHead.n_heads_sound`、`HSHead.n_resp_head` | HS-F65 新增的统一关联定理：响应事件指向的下标是 `n_fin s`，它的头部已记录，而且那条记录确实是流上从该请求起点开始的一个完整头部（`HeadAt (skipn a (xs ws)) rl (h - a)` 且 `a < h`） |

HS-F58 第四行（「请求头部已完整解析」）在**本域**内的回答是 `n_resp_head`，不是 `n_resp_arrived`：前者连头部记录的来源一起给出（`n_heads_sound`：第 j 条记录是流上从第 j 条请求起点开始的一个完整头部，起点对已提交的请求取 `n_starts`、对在途的那条取当前读位置），后者只说明连接上读到过字节。两者在更宽的 HS-IV-C1／C2 域里都不成立，见第 11 节。

### 3.1 三类响应的统一关联规则（HS-F62）

RFC 9112 §9.2 要求客户端把响应关联到**第一条尚未收到最终响应**的请求，§9.3.2 允许符合条件的请求并行处理，但要求响应按请求接收顺序发出。所以三类响应事件在本域里携带同一个下标 `n_fin s`：

| 结果 | 内容 |
| --- | --- |
| `HSHead.n_resp_first_unanswered` | 三类响应事件（`NContinue`／`NProv`／`NFinal`）的下标都等于 `n_fin s`，即第一条尚未拿到最终响应的请求；并且该下标小于已解析头部的条数 |
| `HSHead.n_final_advance` | 最终响应把计数推进一位 |
| `HSHead.n_prov_no_advance`、`HSHead.n_continue_no_advance` | 临时响应与 100-continue 不推进计数；100-continue 另外要求下标等于 `length (n_ends s)`，即那条请求的正文还没提交 |

初版把 `NS_continue` 的前提写成 `n_fin s <= i`，比另外两类宽，交叉评审（HS-F62）判定这与 §9.2 不一致，已收紧为 `i = n_fin s`。**模型约束的是线上响应顺序，不是内部处理顺序**：内部并行处理在本模型里没有表示，见第 11 节 HS-O24 的修订。

## 4. HS135：Expect 与 100-continue 的规范生命周期

```coq
Definition s_expect : bytes := [x65; x78; x70; x65; x63; x74].   (* 小写，按 field_values 的比较方式 *)
Definition ExpectsContinue (fs : list field) : Prop :=
  exists v, In v (field_values s_expect fs) /\ lower v = s_100_continue.
```

`NS_continue` 的前提是：连接开着、`i = length (n_ends s)`（回应的是**正在进行**的那条请求，即头部已解析但尚未提交的那条）、`nth_error (n_heads s) i = Some (rl, fs, h)`、`ExpectsContinue fs`、`n_fin s <= i`（还没给它发过最终响应）。这四条合起来是 RFC 9110 §10.1.1 的 100-continue 事件在本模型中的形状：**它只能针对一条头部已经解析完、正文尚未提交、还没拿到最终响应的请求发出**。

上一轮的教训（HS-F55：`ExpectWait` 在定理证明里根本没被用到）要求这里必须给出非空见证，否则这个分支可能是空的。见证是一条真实的字节串：

```coq
Definition l_expect : bytes := [x45; x78; x70; x65; x63; x74] ++ COLON :: s_100_continue.
Definition msg_exp : bytes := SpecHead s_GET_m [x2f] [l_host; l_expect].
```

| 结果 | 内容 |
| --- | --- |
| `HSHead.msg_exp_sends` | 它是一条合规的发送（`HSSpec.SpecSends`） |
| `HSHead.head_end_msg_exp` | 形式化解析器给出完整头部：请求行 `GET / HTTP/1.1`，字段 `Host: a` 与 `Expect: 100-continue`，头部长度 47 = 全长（无正文） |
| `HSHead.fs_exp_expects` | 解析出来的字段列表**确实**满足 `ExpectsContinue`（不是定义上的假设，是对解析结果求值得到的） |
| `HSHead.rel_rfc_msg_exp` | 协议关系承认把它整条提交，剩余为空 |

### 4.1 这条见证只是模型内部的非空性见证（HS-F61）

交叉评审指出：`msg_exp` 没有正文，而 RFC 9110 §10.1.1 **禁止**客户端在不含内容的请求里生成 100-continue 期待。所以 `msg_exp_sends`（它是一条 `SpecSends`）与 `hs_norm_nonvacuous`（这条执行可达）都成立，但「这条见证满足发送方的 Expect 义务」这个说法不成立，已撤回。这同时说明 `HSSpec.SpecSends` 还没有覆盖全部发送方语义义务——它只覆盖分帧相关的那些，Expect 的发送条件不在其中。

因此新增一条**符合发送方义务**的见证，并用它把三个阶段分开：

```coq
Definition l_cl5 : bytes := s_content_length ++ COLON :: [x35].
Definition msg_exp_c : bytes :=
  SpecHead s_POST_m [x2f] [l_host; l_cl5; l_expect] ++ b_body5.   (* 头部 66 字节，正文 5 字节 *)
```

| 结果 | 内容 |
| --- | --- |
| `HSHead.msg_exp_c_sends` | 它是一条合规的发送，正文按 Content-Length 分帧（`BB_length`，内容长度 5） |
| `HSHead.head_end_msg_exp_c` | 解析器给出完整头部：`POST / HTTP/1.1`，字段 `Host: a`、`content-length: 5`、`Expect: 100-continue`，头部 66 字节 |
| `HSHead.fs_exp_c_expects` | 解析出来的字段列表满足 `ExpectsContinue` |
| `HSHead.rel_rfc_msg_exp_c` | 协议关系承认把这 71 个字节整条提交，剩余为空 |
| `HSHead.nc_reach`、`HSHead.hs_norm_expect_conforming` | 九步可达执行，**头部完成（读了 71 字节里的 66 字节）→ 100-continue 发出（此时 `n_ends = []`，正文还没提交）→ 正文到达（读到 71）→ 提交**，然后最终响应、正常关闭 |

这三个阶段（头部完成、正文到达、正文提交）在状态上是分开的：`n_read` 记录到达，`n_heads` 记录头部完成，`n_ends` 记录提交。两条见证都保留：`msg_exp` 标注为模型内部非空性见证（它只说明 `NStep` 的 Expect 分支非空），`msg_exp_c` 是符合发送方义务的那条。

**本轮没有形式化的部分**（登记在 HS-O19，仍 OPEN）：模型不强制任何响应发生——没有活性，所以「服务器应当发 100 或一个最终状态」这条义务没有被形式化；417 与超时后客户端自行发送正文的规则也没有。**发送方一侧**的规范缺口（`SpecSends` 不要求「带 Expect 就要有内容」）也登记在 HS-O19 里。

## 5. HS136：持久连接与正常终止

```coq
Definition NormalEnd (s : nst) : Prop :=
  n_open s = false /\ length (n_heads s) = length (n_ends s) /\ n_fin s = length (n_ends s).
```

这三条**只**说：连接已关闭、状态里记录的每条头部都已提交、每条提交都有最终响应。初版报告把它读成「没有解析了一半的头部」，这一步超出了定义（HS-F63）：定义完全没有约束缓冲区里尚未被头部事件登记的字节。准确的读法是「没有留下未答复的**已登记**请求」。

| 性质 | 状态 |
| --- | --- |
| 已登记的请求全部提交 | 已证（定义第二条） |
| 已提交的请求全部应答 | 已证（定义第三条，`normal_end_answered`） |
| 缓冲区里不存在未完成的请求 | **未证**（HS-O25） |
| 发送方写出的内容全部有完整归属 | **未证**（HS-O25） |

| 结果 | 内容 |
| --- | --- |
| `HSHead.n_close_terminal` | 连接关闭后，任何一步都不再改变 `n_ends`、`n_heads`、`n_fin`、`n_starts`——关闭对请求方向是终止性的 |
| `HSHead.normal_end_answered` | 正常终止时每条已解析的请求都已被最终响应覆盖 |
| `HSHead.hs_norm_nonvacuous`、`HSHead.hs_norm_expect_conforming` | 正常终止是可达的（见第 9 节的两条见证执行） |

**本轮没有形式化的部分**：模型**不强制**正常终止——`NS_close` 没有任何前提，连接可以在任何时刻关闭。这是刻意的：服务器中止连接是 RFC 允许的行为，把它排除掉就会变成「以预设安全结论的方式定义协议准入条件」（本轮研究约束第四条）。因此本轮给出的是正常终止的**刻画与可达性**，不是义务。

## 6. HS137：新域观察映射的忠实性与良构性

HS-IV-C2-R 的结论是：观察映射用累计提交终点重建读方报文起点，这个重建只在「每次提交从上一条终点开始」时忠实。本轮的域直接记录起点：

```coq
Definition nfoot (s : nst) : list (rmsg nat) :=
  map (fun j => RM (nth j (n_starts s) 0) (iv (nth j (n_starts s) 0) (nth j (n_ends s) 0)))
      (List.seq 0 (length (n_ends s))).
Definition npi (ws : list bytes) (s : nst) : hop nat :=
  Hop (h1_w (firstn (xfull ws (n_sent s)) (xc ws))) (nfoot s).
```

| 结果 | 内容 |
| --- | --- |
| `HSHead.n_contiguous` | **在本域里连续性是定理**：`NReach ws R s -> forall j < length (n_ends s), nth j (n_starts s) 0 = ms (n_ends s) j`。提交总是从上一条的终点开始，因为 `n_pos` 只在提交时前进，且恰好前进到被消费的长度 |
| `HSHead.n_pos_last` | `n_pos s = prev (n_ends s) (length (n_ends s))`：当前读位置就是上一条的终点 |
| `HSHead.npi_cpi` | 由连续性得到：记录起点的观察与 H1 累计终点的观察**逐点相等** |
| `HSHead.npi_faithful` | 可达状态上无条件成立（把 `n_contiguous` 代入） |

也就是说，HS-IV-C2-R 定位的不忠实**在本域中不出现**，而且这一点是证明出来的，不是假设的。两种读法在这里重合，所以本域的结论既可以读成 H1 观察下的结论，也可以读成执行自身给出的足迹下的结论。

良构性（`SDCore` 的两项载体条件）：

```coq
Theorem n_boundary ws R s :
  Forall SpecSends ws -> ProtoRel R -> NReach ws R s ->
  HopSI (npi ws s) /\ Exclusive (hr (npi ws s)).
```

证明路径是 `npi_faithful` ＋ HS-IV-B 已有的 `cpi_boundary`，没有新的载体层假设，SD 1.0 未改。

## 7. HS138：旧执行域的行为没有被排除，观察也没有变

```coq
Theorem rreach_to_nreach ws R s :
  ProtoRel R -> RReach ws R s ->
  exists s', NReach ws R s' /\ nerase s' = s /\ length (n_heads s') = length (n_ends s').
Corollary rreach_to_nreach_obs ws R s :
  ProtoRel R -> RReach ws R s -> exists s', NReach ws R s' /\ npi ws s' = cpi ws s.
```

构造是：逐步模仿 HS-IV-B 的每一步，**在每次提交之前插进一个 `NS_head` 事件**。这一步之所以总能插，是因为 `rel_rfc_head`：协议关系承认的提交，其缓冲区里已经有一个完整头部，于是 `head_end_some` 给出 `head_end` 的具体返回值，`NS_head` 的前提被满足。反方向的抹除 `HSHead.nreach_erase`（`NReach -> RReach (nerase s)`）本轮也证了，所以请求方向上两个域是**互相嵌入**的：

- 新域没有排除任何 HS-IV-B 的收发行为（`rreach_to_nreach`）；
- 新域也没有引入 HS-IV-B 之外的收发行为（`nreach_erase`）；
- 观察在两边相等（`rreach_to_nreach_obs`、`npi_faithful`）。

这是对本轮研究约束「每次扩大执行域都必须直接尝试目标安全定理」的另一半回答：不仅证了新域的安全定理，还证了新域相对旧域在请求方向上没有变窄。

## 8. HS139：在新域上直接证明目标安全定理

```coq
Definition NormExec (t : nexec) : Prop :=
  forall k, k <= ne_n t ->
    Forall SpecSends (ne_ws t k) /\ ProtoRel (ne_R t k) /\ NReach (ne_ws t k) (ne_R t k) (ne_st t k).
Definition nobs (t : nexec) : forall k, hop nat := fun k => npi (ne_ws t k) (ne_st t k).

Theorem hs_norm_no : HSNo NormExec ne_n nobs.
Corollary hs_norm_not_yes : ~ HSYes NormExec ne_n nobs.
```

准入条件只有三条，与 HS-IV-B 相同：发送合规（`SpecSends`）、协议关系不超出 RFC 关系（`ProtoRel`）、状态可达。**没有把接收方边界正确性写成准入条件**，也没有排除任何 RFC 允许的收发行为。

## 9. HS140：非空性见证与第五个二值结论

### 9.1 见证执行

`HSHead.nw_reach` 给出一条完整的规范生命周期执行，字节是第 4 节那条带 Expect 的请求，八步：

```
NWrite 47 → NDeliver 47 → NRead 47 → NHead(GET / HTTP/1.1, [Host, Expect], 47)
→ NContinue 0 → NCommit GET → NFinal 0 → NClose
```

`HSHead.hs_norm_nonvacuous` 把它打包成一条 `NormExec` 执行并给出六项性质：域成立、终态是 `NormalEnd`、`n_cont = [0]`（100-continue 真的发生过）、`n_fin = 1`、观察里有一条读方报文、这条执行不是走私。

第二条见证（HS-F61 新增，`HSHead.nc_reach`、`HSHead.hs_norm_expect_conforming`）用的是满足发送方 Expect 义务的那条请求，九步：

```
NWrite 71 → NDeliver 71 → NRead 66 → NHead(POST / HTTP/1.1, [Host, content-length, Expect], 66)
→ NContinue 0 → NRead 5 → NCommit POST → NFinal 0 → NClose
```

它额外给出的性质是三个阶段的分离：头部完成时只读了 71 字节里的 66 字节、100-continue 发出时 `n_ends` 仍为空（正文未提交）、正文到达后才提交。

### 9.2 第五个二值结论与覆盖表

| 执行域 | 观察 | 结论 | 依据 |
| --- | --- | --- | --- |
| `HSProto.ProtoExec` | `cobs` | NO（无走私） | HS-IV-A |
| `HSRel.RelExec` | `robs` | NO | HS-IV-B |
| `HSResp.LifeExec` | `lobs` | NO | HS-IV-C1 |
| `HSKeep.KeepExec true` | `kobs` | NO | HS-IV-C2 |
| `HSObs.OKeepExec true` | `oobs` | NO | HS-IV-C2-R |
| **`HSHead.NormExec`** | **`nobs`** | **NO** | **本轮，`hs_norm_no`** |
| `HSKeep.KeepExec false` | `kobs` | NO，但观察映射存在已证误判（`MODEL_OBSERVATION_VIOLATION`） | HS-IV-C2-R |
| `HSObs.OKeepExec false` | `oobs` | OPEN | HS-O21 |
| 完整形式化 HTTP/1.1 | — | OPEN | 第 11 节 |

第五个二值结论：**在规范生命周期执行域 `NormExec` 与观察 `nobs` 下，形式化的 HTTP 协议已证明不会发生链式走私**；该域在请求方向上与 HS-IV-B 互相嵌入，观察在两域上相等，并且本域的观察忠实性是定理而非假设。

## 10. 本轮研究约束的遵守情况

| 约束 | 本轮做法 |
| --- | --- |
| 不再使用累计提交终点作为未经验证的通用观察表示 | `n_starts` 显式记录起点；`npi` 用记录值；与 H1 表示的相等由 `n_contiguous` 证明（`npi_cpi`、`npi_faithful`） |
| 不直接将上一轮的 `strict` 守卫视为 RFC §9.3 | 本轮完全没有引入 `strict` 守卫，也没有引用 §9.3 作为任何定义的依据；HS-O18 仍然开着 |
| 不修改 SD 1.0 | `SDCore`、`SDGeneric`、`SDGenericH1`、`SDTrans` 未改动；`n_boundary` 走已有的 `cpi_boundary` |
| 不以预设安全结论的方式定义协议准入条件 | 准入条件与 HS-IV-B 相同三条；`NS_close` 无前提；正常终止只给刻画不给义务 |
| 规范生命周期与观察忠实性分别验收 | 第 3–5 节（生命周期）与第 6 节（忠实性）互不依赖：忠实性只用 `n_contiguous`，与头部／响应字段无关 |
| 暂不将人为放宽域的反例搜索作为研究任务 | 本轮没有构造任何反例，`HSObs` 的放宽域未触碰 |
| 每次扩大执行域都必须直接尝试目标安全定理 | `hs_norm_no` 在新域上直接证明；并额外证明了新域相对旧域没有变窄（HS138） |

交叉评审（HS-F61–F65）之后补充的一条：**非空性见证必须同时满足发送方的规范义务**，否则只能标注为模型内部见证。本轮两条见证都保留，并各自注明适用范围（第 4.1 节）。

## 11. 未解决问题登记

| 编号 | 状态 | 内容 |
| --- | --- | --- |
| HS-O17a | 部分已证 | 「响应之前连接上已有字节到达」已证（本域 `n_resp_arrived`，旧域 HS-IV-C1）；「一般执行域中响应与对应请求到达的完整关系」待证明 |
| HS-O17c | 本域已证，一般域 OPEN | 「响应之前对应请求的头部已完整解析」在 `NormExec` 中已证（`n_resp_arrived`、`n_final_head`、`n_prov_head`，头部由 `head_end` 给出，`head_end_sound` 接到 `Spec.Head`）；在 HS-IV-C1／C2 的域中仍不成立 |
| HS-O18 | OPEN | `strict` 守卫（或任何模型约束）与 RFC 9112 §9.3 的准确对应；§9.3 对最终目标安全性质的必要性也未证 |
| HS-O19 | OPEN（缺口缩小，范围按 HS-F61 扩写） | Expect／100-continue：事件已形式化，且有一条符合发送方义务的非空见证（第 4 节）。仍缺：**义务侧（活性、417、超时后发送正文）未形式化**；**发送方一侧**的规范缺口——`HSSpec.SpecSends` 不要求「带 100-continue 期待就要有内容」（RFC 9110 §10.1.1 的禁止条款），所以模型内部的 `msg_exp` 虽是合规发送却不满足该条款 |
| HS-O20 | OPEN | `KS_abandon` 与真实接收方行为的对应 |
| HS-O21 | OPEN（优先级低于原始命题） | 放宽域 `OKeepExec false` 在忠实观察下是否安全 |
| HS-O22 | OPEN | 被放弃的字节不归入任何读方报文：`opi` 下的 YES 不排除整条报文被静默丢弃，这属于 `SDGeneric.Complete` 层面 |
| **HS-O23** | **新登记，OPEN** | **本域的响应方向比 HS-IV-C1／C2 更窄**：`NS_prov`／`NS_final`／`NS_continue` 要求 `i < length (n_heads s)`，即响应只能针对头部已解析的请求。这个限制的理由是 HS132（响应按它回应的请求来标识，而请求由头部标识），但它是**建模选择**，不是从标准条文推出的。HS-IV-C1／C2 的更宽响应域上的结论（`hs_resp_no`、`hs_keep_no`）仍然成立且未被本轮改动，所以安全覆盖没有丢失；但「响应可以先于任何头部解析」这一侧的生命周期语义本轮没有重建 |
| HS-O24 | 新登记，OPEN（范围按 HS-F62 修订） | 本域不含 CONNECT 隧道与协议升级。**原先把「流水线请求之间的乱序响应」列为待补的标准行为是错的**：RFC 9112 §9.3.2 要求响应按请求接收顺序发出，乱序响应不是合规行为。真正缺的是**内部处理顺序**——§9.3.2 允许并行处理安全方法的流水线请求，本模型没有表示处理阶段，只约束线上顺序。按评审安排，这些留给 HS-IV-C3-B |
| HS-O25 | 新登记，OPEN | 正常终止的更强性质（HS-F63）：`NormalEnd` 不蕴涵「缓冲区里没有未完成的请求」，也不蕴涵「发送方写出的内容全部有完整归属」。后者属于 `SDGeneric.Complete` 层面，与 HS-O22 同类 |

## 12. 距离最终目标还差什么

`∀τ∈𝓔_HTTP, ¬ChainSmuggling(π(τ))` 要求的是完整的 HTTP/1.1 执行域。按本轮的进展重新分解：

1. **请求方向**：已经接到形式化解析语义上（HS131、HS132），执行域与 HS-IV-B 互相嵌入（HS138），观察忠实性是定理（HS137）。剩下的缺口是正文方向的细节：分块扩展、trailer 的转发语义在执行域里仍然只是「被消费的字节数」。
2. **响应方向**：本轮建立了与请求的关联（HS133、HS134、HS-F62 的统一关联规则），线上响应顺序按 §9.2／§9.3.2 约束住了，但响应域比 HS-IV-C1／C2 窄（HS-O23），没有活性义务（HS-O19），也没有表示内部处理阶段（HS-O24）。
3. **连接方向**：正常终止有刻画无义务，而且刻画本身只覆盖已登记的请求（HS136、HS-O25）；CONNECT 与升级未建模（HS-O24）。
4. **观察方向**：H1 实例化的适用前提已经清楚（连续性），`SDGeneric.Complete` 层面的覆盖仍未处理（HS-O22）。

## 13. 复现

```
nix develop --command dune build theories/HSHead.vo
nix develop --command bash scripts/check-hs.sh
```

`check-hs.sh` 检查：HS 十五个文件无 `Admitted`、无公理声明；导入白名单（不得依赖任何实现 profile）；本报告的 hs-count 标记与实际计数一致；逐条 `Print Assumptions` 闭合在全局上下文；HS-Proto v1.0 冻结文本未变。

## 14. 关于 RFC 条文

本轮引用的条文（RFC 9110 §10.1.1 的 100-continue、RFC 9112 §9.3 的持久连接义务、§6.3 的正文长度规则）都来自仓库中既有的形式化与注释，**没有独立抓取条文原文**（本会话的网络白名单不含 RFC 站点）。涉及条文判读的结论一律按「尚未建立对应」登记，不作为已证事实。

## 15. HS-F61–F65 的整改

| 整改项 | 本轮做法 |
| --- | --- |
| **HS-F61**（P1）Expect 非空见证违反 RFC 的发送方要求 | 撤回「该见证符合 RFC 的 Expect 发送义务」这个说法。`msg_exp` 保留，并在源码与报告里标注为**模型内部非空性见证**（它只说明 `NStep` 的 Expect 分支非空）。新增 `msg_exp_c`：`POST / HTTP/1.1` 带 `content-length: 5` 与 5 字节正文，`msg_exp_c_sends` 证明它是合规发送，`nc_reach` 给出九步可达执行，`hs_norm_expect_conforming` 把头部完成、100-continue、正文到达、正文提交四件事分别写成状态性质（第 4.1 节）。`SpecSends` 未覆盖 Expect 发送条件这一点登记进 HS-O19。HS-O19 仍 OPEN |
| **HS-F62**（P1）100 Continue 的响应顺序约束不一致 | `NS_continue` 的前提由 `n_fin s <= i` 收紧为 `i = n_fin s`，三类响应事件现在携带同一个下标。新增 `n_resp_first_unanswered`（三类事件的下标都是第一条尚未拿到最终响应的请求）、`n_final_advance`、`n_prov_no_advance`、`n_continue_no_advance`。报告把「流水线乱序响应」从「待补的标准行为」里删掉——§9.3.2 要求响应按接收顺序发出——改为登记「内部处理顺序未表示」，HS-O24 范围已修订（第 3.1 节、第 11 节） |
| **HS-F63**（P1）`NormalEnd` 的文字解释超出定义 | 定义保留，解释收紧：删去「没有解析了一半的头部」，改为「没有留下未答复的**已登记**请求」，并在第 5 节列出四条性质的分别状态（两条已证、两条未证）。新登记 HS-O25。源码注释同步改写，并写明模型不要求连接以正常终止结束 |
| **HS-F64**（P1）源码对 §9.3 的声明与报告矛盾 | 删去源码里「这个域是接收方*遵守* §9.3 的那个域」的说法，改为：本域没有放弃事件是域的性质，不是对 §9.3 的读法；§9.3 还约束客户端一侧（复用前读完响应正文），那在本模型之外；对应关系仍是 HS-O18（OPEN）。README 与报告本来就把 HS-O18 保持为 OPEN，现在三处一致 |
| **HS-F65**（P2）若干定理的报告描述强于实际陈述 | 四处订正：`head_det` 的结论只含请求行与剩余字节串（不含字段列表）；`head_end_at` 是单向；`Chunked_length`／`Body_length`／`ReqBody_length` 给的是「剩余长度不超过输入长度」；`n_resp_arrived` 只给出「连接上读到过字节」。新增统一的响应—头部关联定理：`n_heads_sound`（第 j 条头部记录确实是流上从第 j 条请求起点开始的一个完整头部，起点对已提交请求取 `n_starts`、对在途那条取当前读位置）与 `n_resp_head`（覆盖 `NContinue`、`NProv`、`NFinal` 三类事件） |

整改后 `theories/HSHead.v` 共 53 条结果，HS 十五个文件 453 条，仍然无公理、无 `Admitted`，SD 1.0 与 HS-Proto v1.0 未改。
