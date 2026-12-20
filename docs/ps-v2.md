# PS-II-A：规范符合性与安全保证归属（PS11–PS20）

PS-I 证明的是 `Covered(P) ∧ Covered(Q) ⇒ Safe(P, Q)`，其中 Safe 指 PS-I 的条件分帧保证。PS-II-A 回答：**模型中证明的安全性质，在什么条件下可以归属于协议规范本身。** 结论按三类保证区分：协议内在的、带显式额外合同的、实现级的；并把它们实例化到 fv-http 已有的定义与证明上。

本轮同时完成 PS-I 审查的两处修正：

- **PS-F01**：`docs/ps-v1.md` 不再说四种差异「互相独立」，改为部分互斥、部分蕴含，并补了 6 条引理（`PSDefs.accept_diff_not_boundary` 等）。
- **PS-F02**：`docs/ps-v1.md` PS07、PS10 与 README 的「RFC 允许的差异全部是接受/拒绝之差」收窄为：在已形式化的请求解析片段内，任意两个 profile 共同接受同一输入时，剩余字节相同，且请求满足 `req_sim`；close 标志、`req_sim` 之外的差异、拒绝与等待的差异需要另行评价。另注明 `coaccept_unique_join` 的上界是抽象读方，不保证是 RFC profile，也不保证满足实现约束。

新增文件：

| 文件 | 内容 |
| --- | --- |
| `theories/PSConform.v` | 与协议无关：义务强度、符合性级别、角色；S/M/I 三个行为集合与迁移方向；三类保证的定义与关系、反例 |
| `theories/PSH1Conform.v` | fv-http 实例：`Allowed` 作为 S、profile 作为 M、nginx/HAProxy 函数模型作为 I；Expect/100-continue 的按角色、按强度的义务表 |

本阶段新增 47 条（PSConform 18、PSH1Conform 29），`theories/PS*.v` 累计 99 条（原文误写为 97，PS-F04 更正），全部 `Closed under the global context`（`scripts/check-ps.sh`）。没有修改任何已有定义。

<!-- ps-count: PSConform PSH1Conform = 47 -->
<!-- ps-count: PSDefs PSH1 PSConform PSH1Conform = 99 -->

## PS11 规范义务分类

`PSConform.strength`：`Must`、`Should`、`May`、`Unspec`（规范未规定）。MUST NOT、SHOULD NOT 写成对否定行为的 `Must`、`Should`。符合性级别 `level`：`LMust`（只要求 MUST）与 `LFull`（MUST 与 SHOULD）；`binds l s` 给出级别 `l` 是否强制强度 `s`。

- `may_irrelevant`：MAY 与未规定在任何级别都不约束行为，加入这样一条义务不改变符合的行为集合。二者的区别在于文档意义（明示的允许，还是沉默），不在行为集合。
- 对应关系：`docs/rfc-requirements.md` 已按 BCP 14 关键词逐条列出 RFC 9112、9110、9111 的句子与强度，PS 的义务表直接引用它的编号（`ob_ref`）。

## PS12 角色化符合性

`role`：`RSender`（发送方）、`RRecipient`（接收方）、`RConnMgr`（连接管理者：保持、复用、关闭连接的一方）。义务 `oblig` 记录编号、角色、强度与谓词。`Conforms l os r b`：角色 `r` 在级别 `l` 下的义务都成立；`SysConf`：每个角色都符合。

- `full_conf_must`：MUST+SHOULD 符合蕴含 MUST 符合。
- `sysconf_iff`：系统符合等价于所有被强制的义务成立，与角色的划分方式无关。角色的作用是说清**谁**承担义务，见 PS19 的 Expect 实例：同一条安全性质要两个角色共同承担。

## PS13 三层行为集合

| 集合 | 含义 | fv-http 中的对象（读方层面） |
| --- | --- | --- |
| S，规范允许 | 规范所允许的行为 | `PSH1Conform.RfcReader`：每个结果都在 `Spec.Allowed` 内 |
| M，模型表达 | 形式模型能表达的行为 | `ProfileReader`：某个 profile 的读方 `h1 p`；`ProfileReqReader` 另加 `ws_colon p = false` |
| I，实现 | 某个实现的行为 | 函数模型 `ReqFwd.be_ngx`、`be_hap`，按（方法、目标、内容、剩余）看 |

**S 本身是一层形式化。** `Allowed` 是 fv-http 对 RFC 9112/9110 的形式化；它与 RFC 原文一致，是规范充分性假设，由 `docs/validation.md` 的 ABNF 等价、RFC 示例检查支持，不由 Rocq 证明。下文的「协议内在」都指「相对 `Allowed` 的协议内在」。若要归属于 RFC 原文，还要加上这条假设。

## PS14 覆盖方向与安全迁移

| 定理 | 内容 |
| --- | --- |
| `PSConform.model_transfer` | S ⊆ M 且 M ⊨ φ ⇒ S ⊨ φ（过度近似迁移安全）。证明直接用 PF 的 `PFTransfer.safe_transfer`，抽象映射取恒等 |
| `PSConform.impl_transfer` | I ⊆ M 且 M ⊨ φ ⇒ I ⊨ φ |
| `PSConform.under_no_transfer` | 一般情形：M ⊆ S 且 M ⊨ φ 推不出 S ⊨ φ |
| `PSConform.down_transfer`、`down_transfer2` | S 只在 M 的向下闭包内（S ⊆ ↓M），且 φ 对该预序反单调时，安全仍然迁移；`down_transfer2` 是两个行为的性质（PS-I 的配对性质）的版本 |

在 fv-http 上的实例：

- **不足近似不迁移，用 fv-http 自己的定义。** `PSH1Conform.rfc_reject_breaks_model_property`：去掉 `ws_colon` 的 profile 读方都在 S 内（M_req ⊆ S，`profiles_in_rfc`，来自 `Main.spec_sound`），它们都接受 `GET / HTTP/1.1` + `Host: a`（`PSH1.h1_accepts_get`）。但一个总回 431 的读方也在 S 内（`Allowed` 在任何输入上都允许 413/414/431），它什么都不接受。所以关于拒绝或等待分支的模型性质，不能从 profile 迁移到规范。
- **PS-I 走的是向下闭包。** S ⊄ M（S 中有非确定的、只拒绝的读方），但 S ⊆ ↓M（见 PS15），而共同接受唯一性对 `Below` 反单调（`coaccept_antitone`）。所以 PS-I 的结论可以迁移到 S，见 PS16。

## PS15 审计 `Covered`

```
Theorem rfc_reader_covered mr : RfcReader mr -> Covered mr.
Theorem lenient_not_rfc_reader : Covered (h1 lenient) /\ ~ RfcReader (h1 lenient).
```

- **RFC 符合 ⇒ 被覆盖。** 接受分支上 `Allowed x (OAccept r rest c)` 就是 `Req lenient_req x r rest c`，`spec_complete` 把它变成 `lenient_req` 读方以相同剩余、`req_sim` 相同的请求接受。所以 `RFCConformant(P) ⇒ Covered(P)` 在模型内成立，覆盖的见证总可取 `lenient_req`。
- **逆不成立。** `Covered` 只约束接受分支：它不看拒绝的状态码、不看等待、不看 close 标志，也允许 `ws_colon`（只对响应合法的选择）。`lenient` 被覆盖，却在字段名与冒号之间有空白时接受请求，而 RFC 9112 §5.1 要求拒绝（`x_wsc`）。
- **与实现的关系**（PS18）：对一个后端，`ImplContract` 已有的两半 `AcceptBound`（凡它接受的，该 profile 也接受）与 `BoundaryAgree`（共同接受时读法相同）一起推出「在该 profile 之下」（`acceptbound_below`）；反过来，在其之下推出 `AcceptBound`（`below_acceptbound`）。

## PS16 协议内在安全

`PSConform.Intrinsic S φ := ∀ b, S b → φ b`。实例：

```
Theorem h1_intrinsic_framing :
  Sat2 RfcReader (CoAcceptUnique req_sim) /\
  (forall mr1 mr2, RfcReader mr1 -> RfcReader mr2 ->
     forall fuel x, comparable req_sim (mstream mr1 fuel x) (mstream mr2 fuel x)).
```

**任意两个符合 `Allowed` 的请求读方**（不限于 profile，可以非确定地选拒绝状态码、可以在允许时等待）在共同接受时剩余字节相同、请求满足 `req_sim`，同一连接上的请求序列可比。证明是 `down_transfer2` 的实例：`rfc_in_down`（S ⊆ ↓M）、`profiles_coaccept`（M 上成立，即 `PSH1.h1_coaccept_unique`）、`coaccept_antitone`。

它在什么级别上是内在的：`Allowed` 的接受分支 `Req lenient_req` 包含 RFC 给接收方的 MAY 选择，也包含接收方 SHOULD 的两种取值（例如 RFC 9112 §2.2「SHOULD 忽略请求行前至少一个空行」，`skip_leading_empty` 两种取值都在内），也排除了 MUST 禁止的读法。所以这是**相对 `Allowed` 的内在分帧性质**。将其归属于 RFC MUST 级符合性，需要额外的规范覆盖证明或明确的充分性假设。

> **PS-F05 更正（PS-II-B）。** 原文写「所以这是 MUST 级的内在性质」。这一推理不成立：`Allowed` 包含若干 MAY/SHOULD 选择，只说明它不比 MUST 级更严格**在这些点上**，并不说明它覆盖全部 MUST 符合行为。`RfcReader`/`Allowed` 与 `SysConf LMust` 之间目前没有形式桥梁。PS-II-B 进一步给出规范文本层面的反向证据：`Allowed` 拒绝 RFC 9112 §2.2（#10）、§3.2（#18）只以 SHOULD 要求拒绝的非文法输入（`PSH1Adequacy.allowed_rejects_ungrammatical`）；「MUST 级符合 ⊆ `Allowed`」因此记为 `UNKNOWN`（PS-F08）。桥梁的形式见 `PSH1Adequacy.must_framing_if_bridge`，见 [`ps-v3.md`](ps-v3.md) PS29。

## PS17 条件协议安全

`PSConform.Conditional S C φ := ∀ b, S b → C b → φ b`，`C` 是规范之外的、显式记录的额外防御合同。实例见 PS19 的 Expect：在 MUST 级符合下，合同「客户端继续发送内容」（模型中的 `ob82`，它是 #82 的强化版本，见下文 PS-F06）给出条件安全（`expect_conditional_must`）。

fv-http 已有的实现配对定理也属于这一类：前端写出受限（`qw_ok`、`qw_ok_ctl`、`qw_xok` 等写出谓词），后端在这个写出域上忠实（`faithful_on`）。这些写出谓词就是合同 `C`；PS-II-A 没有把它们逐条重写成 `Conditional`，只在 PS20 中这样归类。

## PS18 实现级安全

`PSConform.ImplSafe I φ`，以及 `impl_from_conditional`：I ⊆ S ∩ C 时，实现继承条件保证；这个包含关系就是实现精化证据。fv-http 中：

| 定理 | 内容 |
| --- | --- |
| `PSH1Conform.ngx_not_covered`、`hap_not_covered` | nginx、HAProxy 的函数模型不在任何 profile 之下：它们的 `AcceptBound` 对每个 profile 都已被否定（`BlindCompare.ngx_accept_bound_false`、`hap_accept_bound_false`）。所以 PS-I 的 `ps1_conditional_framing` 不能把 nginx 或 HAProxy 作为完整读方直接代入 |
| `PSH1Conform.ngx_not_accept_conform` | nginx 的模型在接受分支上不符合 `Allowed`（例如 `NgxReq.ngx_dev_host_pct`：Host 里的 `%zz` 被接受） |
| `PSH1Conform.ngx_coagree` | fv-http 对 nginx 实际拥有的是共同接受时的一致性：对每个 `ngx_agree_profile` 的 profile，二者共同接受时读法相同（来自 `ImplContract.ngx_boundary_agree`） |
| `PSConform.coagree_not_transitive` | 这种一致性不能传递：两个读方各自与第三个读方共同接受一致，彼此仍可不一致。所以「两个实现都与 RFC 参考共同接受一致」推不出「两个实现之间共同接受一致」；需要的是覆盖（`AcceptBound`），或者把输入限制在写出域上（PS17） |

## PS19 三类保证的关系

| 关系 | 结论 | 依据 |
| --- | --- | --- |
| 内在 ⇒ 条件（任意合同） | 成立 | `intrinsic_conditional` |
| 条件（合同恒真）⇔ 内在 | 成立 | `conditional_true` |
| 条件 ⇒ 内在 | 不成立 | `conditional_not_intrinsic`；HTTP/1.1 实例 `expect_conditional_must` 与 `expect_not_intrinsic_must` |
| 条件 ∧ I ⊆ S ∩ C ⇒ 实现安全 | 成立 | `impl_from_conditional` |
| 实现安全（I ⊆ S）⇒ 内在 | 不成立 | `impl_not_intrinsic` |
| MUST 级内在 ⇒ MUST+SHOULD 级内在 | 成立 | `intrinsic_level` |
| MUST+SHOULD 级内在 ⇒ MUST 级内在 | 不成立 | `level_not_intrinsic`；HTTP/1.1 实例 `expect_level` |

**Expect/100-continue 实例**（`PSH1Conform.v`）。行为是客户端的写出及每条的动作，加上服务器在每个位置的动作（`ExpectTiming` 的排程模型）。义务表只有三条，前两条取自 `docs/rfc-requirements.md`：

| 编号 | 角色 | 强度 | 原文 | 模型中的谓词 |
| --- | --- | --- | --- | --- |
| #82（RFC 9110 §7.5） | 发送方 | SHOULD | "A client that receives a response while it is still sending the associated request SHOULD continue sending that request unless it receives an explicit indication to the contrary" | 每条请求都完整发送（`CSend`）。**强化后的模型合同**：去掉了触发条件（发送期间收到响应）和例外（明确的相反指示），见 PS-F06 |
| #100（RFC 9112 §9.3） | 接收方 | MUST | "A server MUST read the entire request message body or close the connection after sending its response" | 服务器从不跳过内容后继续读（`≠ SFinalSkip`） |
| —（编号 0） | 发送方 | MUST | 发送方按文法生成报文 | 模型的写出谓词 `qw_ok_ctl`（是建模谓词，不是表中的单条要求） |

性质 `XSafe`：在任意燃料下，后端读到的是客户端完整发出的请求序列的前缀。

- `expect_intrinsic_full`：MUST+SHOULD 级符合时，在任意时机排程下成立（来自 `ExpectTiming.expect_timing_safe`）。
- `expect_not_intrinsic_must`：MUST 级符合时不成立。见证是客户端停发 POST 内容并在同一连接上发 `GET /evil`，服务器完全符合（读内容），只违反模型中的 `ob82`（`ExpectTiming.expect_abort_reuse_desyncs`）。`xbeh` 不记录客户端是否先收到了响应、是否收到相反指示，所以它是否违反 #82 原文，在这个载体上无法判断（PS-II-B：`PSH1Adequacy.r82_unrep`）。
- `expect_conditional_must`：MUST 级下以「客户端继续发送」为合同时成立。
- `expect_sender_not_enough`：发送方在 MUST+SHOULD 级完全符合，服务器跳过内容（违反 #100 的 MUST）时也不成立（`ExpectTiming.expect_skip_smuggles`）。所以这条保证需要两个角色共同承担。

> **PS-F06 更正（PS-II-B）。** `ob82` 比 RFC 9110 §7.5 原文更强：原文只在「发送请求期间收到响应」时适用，并且有「收到明确相反指示」的例外；`ob82` 要求每条请求在任何情况下都完整发送。`expect_intrinsic_full` 的数学结论不变，但它是**相对强化后的模型合同 `ob82`** 的内在性；`expect_level` 区分的是这张表的强化合同读法与 MUST-only 读法，**尚不能直接解释为 RFC MUST 与 SHOULD 的真实分界**。按原文的 #82，即使在 MUST+SHOULD 级，这条保证也不是内在的（`PSH1Adequacy.expect_full_not_intrinsic_rfc82`）。见 [`ps-v3.md`](ps-v3.md) PS27。

**限定。** 这些判断都**相对这张三条义务的表**。RFC 中是否还有别的条款（例如关于客户端停发内容后能否复用连接的 MUST）会改变 MUST 级的结论，这是 PS-II-B 的工作。所以对 PS01 的 K05，目前只能说：在这张表下，Expect 类 desync 的这一见证只违反 SHOULD；它是否违反某条 MUST 仍是 `UNKNOWN`。

## PS20 重新评价 PS-I

| PS-I 结论 | 原来的归属 | 现在的准确归属 |
| --- | --- | --- |
| `Ambiguity.req_unique`、`PSH1.h1_coaccept_unique` | 模型（任意两个 profile） | **相对 `Allowed` 的内在分帧性质**（PS-F05 更正：原文写「MUST 级」）：`h1_intrinsic_framing` 把它推广到任意两个符合 `Allowed` 的读方。归属于 RFC MUST 级符合性需要额外的规范覆盖证明或明确的充分性假设。归属到 RFC 原文还需要规范充分性假设（`Allowed` 的接受分支如实表达 RFC 9112 的请求文法、MAY 选择与 MUST 拒绝） |
| `Stream.stream_comparable` | 模型 | 同上（`h1_intrinsic_framing` 第二项） |
| `PSH1.ps1_conditional_framing` | 条件（前提 `Covered`） | 比内在结论适用面更大：`Covered` 严格弱于 RFC 符合（`rfc_reader_covered`、`lenient_not_rfc_reader`），所以它也覆盖某些不符合 RFC 的读方（例如接受 `ws_colon` 的读方） |
| `PSH1.ps1_ambiguity_needs_uncovered` | 条件 | 加强为：存在边界歧义的两个读方，不可能都符合 `Allowed`（由 `rfc_reader_covered` 立即得到） |
| `PSH1.cl0_reader_not_covered` | 模型见证 | 也说明它不符合 `Allowed`（`cl0_not_rfc`） |
| PS08 非空性 | 模型 | S 内也非空：`strict` 与 `lenient_req` 都符合 `Allowed`，并且接受的语言不同（`rfc_accept_diff`）。PS-I 的 `h1_accept_diff` 用的 `lenient` 不在 S 内 |
| 对 nginx、HAProxy 的分帧保证 | 未区分 | **实现级，经条件保证**：它们不被覆盖、nginx 不符合 `Allowed` 的接受分支，PS-I 的定理不能把它们当完整读方代入；fv-http 对它们的配对定理靠写出域的限制（PS17 的合同） |
| PS01 K03、K18 的数学成分 | 与模型一致 | 「RFC 允许的读法之间没有共同接受时的边界歧义」是**相对 `Allowed` 的协议内在**性质；模型中处理同一输入的歧义见证需要至少一方不符合 `Allowed`；转发、重新编码与多组件组合下的现实歧义不在这条结论内，为 `UNKNOWN`（PS-F11，交由 PS-III） |
| PS01 K05（Lie 2） | 一致；客户端动作的 RFC 地位 `UNKNOWN` | 在三条义务的表下：强化合同 `ob82` 读法下内在安全，MUST 级不内在，MUST 级加合同「客户端继续发送」后条件安全。`ob82` 是强化合同（PS-F06），按 #82 原文的重新评价见 [`ps-v3.md`](ps-v3.md) PS30 |

**这一阶段的结论。** 一条模型中证明的安全性质可以归属于协议规范本身，需要三个条件：

1. 规范允许的行为集合 S 已形式化，并且「形式化如实」作为显式假设列出；
2. S 在模型 M 的向下闭包内，并且性质对相应的序反单调（或者 S ⊆ M）；
3. 说明是在哪个符合级别上（MUST 或 MUST+SHOULD），以及义务由哪些角色承担。

PS-I 的分帧结论满足前两条，是相对 `Allowed` 的内在分帧性质。将其归属于 RFC MUST 级符合性，需要额外的规范覆盖证明或明确的充分性假设（PS-F05）。Expect 的结论在强化合同 `ob82` 的读法下是内在的，在 MUST 级不是；这不是 RFC 原文的 MUST/SHOULD 分界（PS-F06）。nginx、HAProxy 的结论不能归属到协议，只能是实现级、经条件保证的。

## 待办

- **PS-II-B**：已公开协议行为的规范义务审计。先做 K05：补全 Expect、提前响应、连接复用相关条款，判断 MUST 级的结论是否改变。
- 把 fv-http 已有的配对定理（`Pair.v`、`TwoHop.v`、`BodyDev.faithful_xspec`）逐条写成 `Conditional` 的实例，列出各自的合同 `C`。本轮只做了归类。
- 响应方向的 S（`RAllowed`，带角色参数 `rrole`）尚未接入。
