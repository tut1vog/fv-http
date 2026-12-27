# HS-V-C 第二十轮：`DomBoth` 上排除 `Viol` 判定为 NO（HS566–HS570）

## 结论

`HSLow.dom_both_viol`：存在一条 `HSBoth.DomBoth` 的执行，它按两侧自己的状态建出来的观察，被 HCC v1 判为 `HCCv1.Viol`。

```
Theorem dom_both_viol : exists m,
  DomBoth cl2 origin_idle (bk8 T42 R42, bs7 T42 R42 m) (ss_low T42 R42 m)
  /\ STRun cl2 origin_idle (l_low T42) (bk8 T42 R42, bs7 T42 R42 m)
  /\ ic_ev (l_low T42) = [(0, spA T42); (1, spB T42)]
  /\ forall g, HCCv1.Viol (one (olow T42 (qvf cxh g gq)) [] true
                              (sts_low T42 R42) (wv_low T42 R42) (rv_low T42 R42)).
```

这把进度表里的「`DomBoth` 上排除 `Viol`」从 OPEN 变成 **NO**。这是 HS566–HS570 三选一验收标准的第二项：一项全称义务被正式证伪，并写明影响。

这条结论必须分成两层来读（HS-F244）：

| 命题 | 判定 |
|---|---|
| 当前这套见证构造下，`DomBoth` 上全部排除 `Viol` | **NO** |
| 统一的忠实投影下，`DomBoth` 上全部排除 `Viol` | 待 F231／F233 闭合后确认 |

两层的差别在于：观察 `olow`、状态表 `sts_low`、两侧视图 `wv_low`／`rv_low` 都是手写的，接回两侧状态的是五条来源定理，而服务器写出的字节与区间之间仍然没有定理。与 #816 的正面见证相比，视图来源这一条本轮补上了（`HSLow.low_views_from_sides`，对应 `HSDomRun.after_views_from_sides`），区间布局两边都还缺。所以说「强度相当」是准确的，说「完全对称」则过头了。

## 怎么构造的

落点是协调者提的那个：一个最终状态码低于 200 的前缀，后面再接一个连接级 408。

`HSDomRun.after_path` 原来是一条 15 步的具体运行：客户端发一个 `GET`，服务器给出一个 200，客户端又发一个请求，但服务器一侧始终没有收到这些字节（`s_all` 一直是第一条请求的 `gu`）；服务器在空闲等待中超时，记下连接级 408（`Idled m`）并进入 `Halted`，然后把 408 响应写出、关闭连接。本轮把它的**第一条响应参数化**：

```
Section Low.
Variables (T : bytes) (R : response).
Hypothesis RE : resp_exec rstrict false 200 (B "GET") T = Ok (R, CKeep) [].
Hypothesis RF : interim (rsp_status R) = false.
Hypothesis R1 : rsp_status R <> 101.
Hypothesis RC : says_close (rsp_fields R) = false.
Hypothesis TN : T <> [].
```

也就是说：只要有一串字节 `T`，RFC 的写方把它读回成响应 `R`、`R` 不是临时响应、不是 101、不说关闭、字节串非空，那条 15 步运行就照样走得通（`HSLow.low_path_m`、`HSLow.low_dom_both_m`）。第二条交换、服务器的超时、连接级 408 都原样不动。

实例化用的 `R42` 是 HF 为 F235 交来的那个响应（`HSStatus.below`）：状态码 042。准确的说法是（HS-F243）：**它满足 HF 当前写方入口接受的三位数字语法，并被当前的 `DomBoth` 执行域接受，但它违反 RFC 9110 §15 对状态码取值范围的语义约束**（有效范围是 100–599，客户端收到范围外的状态码 SHOULD 当作 5xx 处理；RFC 9110 §2.1 要求合规性同时覆盖语法与所发送元素的语义）。所以上面五条假设成立（`HSLow.low42_dom_both`），而这条运行**不是**一条完全符合 RFC 的 HTTP 通信见证。

## 为什么它在 `DomBoth` 里

`HSBoth.DomBoth c d b ss := ExecRfc c d b ss /\ obeys (c_lv c) Should /\ obeys (k_lv d) Should`。三项分别由：`HFLimits.no_limits_ok` 给出 `LimitsOk`（配置宽松，这条运行什么都没拒绝）、`HSLow.low_path_m` 给出 `JPathG AnyStep RefusalStep`、两侧的 `Should` 由 `cl2` 与 `origin_idle` 的定义直接成立。

换句话说，这条运行不是靠放宽域得来的：它用的就是正面见证用的那个域，那个配置，那两个角色。

## 运行自己的标签

`HSLow.low_run_m` 把同一条运行按 `SORead.STRun` 再走一遍，拿到它自己的 `jlab` 序列

```
l_low = [JNone×7; JRec 0 0 (length T); JNone×6; JRec 1 (length T) (length T + length t408)]
```

`HSLow.low_dom_run` 把域成员资格与这条标签序列绑在**同一个** `m` 上（两边原来各自取存在量词，现在共用一个 `AnswersFor [] m`）。于是 `HSProjRead.ic_ev l_low = [(0, spA); (1, spB)]`（`HSLow.low_ic`）说的是这条运行归档了哪两个区间，而不是某个手写列表的性质。

## 忠实性，以及它缺什么

观察 `olow`、状态表 `sts_low`、两侧视图 `wv_low`/`rv_low` 都是手写的。把它们和运行接起来的是四条定理，与 `HSDomRun` 为正面见证写的那四条一一对应：

| 分量 | 定理 | 说的是 |
|---|---|---|
| `ig` 的标签 | `HSLow.low_ig_tags` | 观察里的标签列表等于服务器日志自己给出的标签（`tags_srv`） |
| 状态码 | `HSLow.low_responses_from_sides` | 表里的两个状态码来自两侧各自记下的那两条响应 |
| 方法 | `HSLow.low_methods_from_client` | 请求方法来自客户端自己发出的请求 |
| 两侧视图 | `HSLow.low_views_from_sides` | 每侧视图里的结束判断是那一侧自己的（服务器用 `HSEnd.said_rclose` 读自己的写状态，客户端用 `HSEnd.got_rclose` 读自己的归档）；非末尾那条响应上这个判断两边都是平凡的，与 #816 一样 |
| 区间编号 | `HSLow.low_ic` ＋ `HSLow.low_run_m` | 两个区间编号来自运行自己的归档标签 |

**仍然缺的**（HS-F233、F231、F244）：没有证明服务器写出的字节恰好落在 `spA`、`spB` 这两个区间上。区间的端点是按 `length T` 与 `length t408` 写的，看上去对，但「服务器确实把这些字节写在这些位置」这件事还是读出来的，不是证出来的。这就是本轮结论与正面见证共有的那条缝。

## 裁决为什么是 `Viol`

走的是 `HSNeeded.low_status_tail_viol`：它要十三个前提，本轮逐条给出（`HSLow.low_wf`、`HSLow.low_obswf`、`HSLow.low_resolves`、`HSLow.spl_neq` 等），最后由 `HSLow.low_viol` 在 `rsp_status R < 200` 下得出 `HCCv1.Viol`。

缺的那条前提是 `RResolve.FinalOK`：它要求所有更早请求的最后一条记录的状态码满足 `200 <= st`。这里更早的那个请求（序号 0）的最后一条记录状态码是 42。

按用户要求写明这条前提的地位：**`FinalOK` 缺失不只是「这条充分条件用不上」**。`HCCv1.Viol` 的判定本身就要求消解条件不成立——`HCCv1.verdicts_disjoint` 保证 `Safe`、`Viol`、`Gap` 互斥，而这条执行落在 `Viol` 一侧，不是落在「判不出来」的一侧。所以这里缺的前提是排除 `Viol` 所必需的那一类，不是可有可无的加强。

## 这条结论不说什么

- 它**不是**说 HTTP 标准允许请求走私。本轮没有提供这种证据：被判 `Viol` 的是这条执行的观察，而这条执行本身就违反 RFC 9110 §15 的状态码语义。
- 它**不是**说 HCC v1 误判。那要先回答「`Viol` 是否允许表达协议语义无效」这类定义适用域的问题，已交 SD-II 审查；在答复之前不改 HCC v1，也不为消除这条反例而放宽 `FinalOK`。
- 它**不是**说这条运行里服务器的每一步都合规。超时、记下连接级 408、关闭都是协议允许的，但主动生成 042 这个状态码不是；它只是被 HF 当前的写方入口与 `DomBoth` 接受。HF 在 F235 的答复里也确认范围约束属于角色入口层，而 `HFServerConn.SRun` 不检查它。
- 它**是**说：HF 当前的协议合规执行域对标准允许的行为做了过度近似，而这处过度近似足以改变 HCC 的最终安全裁决。
- 它**不是**对 `HSFinal.DomRange` 的判定。那个域额外要求每条响应的状态码落在 100–599，本轮这条执行正好被它排除，所以 `DomRange` 上「排除 `Viol`」仍是 OPEN。

换句话说：被证伪的是「HCC v1 在 `DomBoth` 上判不出 `Viol`」这个**全称命题**，证伪的方式是指出 HCC v1 的状态码范围前提在这个域里真的会落空，并且落空到会翻裁决的程度。这正是 HS-F235 当时保留显式前提而不改 HCC 的那个口子。

## 每个执行域的三项固定报告

### `HSBoth.DomBoth`

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e∈DomBoth, Safe(π(e))` | **NO** | 既有（第十七轮） |
| `∀e∈DomBoth, ¬Viol(π(e))` | **NO**（本轮改判） | `HSLow.dom_both_viol` |
| `∃e∈DomBoth, Gap(π(e))` | **YES** | `HSBoth.dom_both_safe_no`（此前已证，本报告先前漏登，HS-F245） |

另外仍然成立：`∃e∈DomBoth, Safe(π(e))`（#816）。

### `HSFinal.DomRange`

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e∈DomRange, Safe(π(e))` | **NO** | `HSRegress.dom_range_safe_no`：HS478 的 OPTIONS 星号目标见证确实在新域内（它只记下一条 408），不是从较大域的 NO 推下来的 |
| `∀e∈DomRange, ¬Viol(π(e))` | **OPEN** | 本轮的反例被 `DomRange` 排除；没有别的反例 |
| `∃e∈DomRange, Gap(π(e))` | **YES** | 同一条见证（`HSRegress.dom_range_safe_no`） |
| `∃e∈DomRange, Safe(π(e))` | **YES** | `HSRegress.dom_range_safe`：200 后接 408 的运行在新域内且仍判 `Safe` |
| 042 见证属于 `DomRange` | **NO** | `HSRegress.low42_not_range`；`HSRegress.dom_range_proper` 给出严格包含 |

## 新执行域的回归（HS-F245、F246）

切换首要命题到 `HSFinal.DomRange` 之前，要先把旧见证在新域里重新证一遍——**较小的域不会自动继承较大域的 NO**。`theories/HSRegress.v` 做的就是这件事：

| 定理 | 内容 |
|---|---|
| `HSRegress.after_dom_range` | 200 后接 408 的运行在新域内（两条响应的状态码分别是 200 与 408） |
| `HSRegress.dom_range_safe` | 该运行在新域内仍判 `HCCv1.Safe`，且不判 `Viol` |
| `HSRegress.opts_dom_range` | HS478 的 OPTIONS 星号目标见证也在新域内（它只记下一条 408） |
| `HSRegress.dom_range_safe_no` | 该见证在新域内仍判 `HCCv1.Gap` 且不判 `Safe`，于是新域上「全部 Safe」是 NO、「存在 Gap」是 YES |
| `HSRegress.low42_not_range` | 042 见证**不在**新域内 |
| `HSRegress.dom_range_proper` | `DomRange ⊊ DomBoth`，042 见证就是那个差集里的元素 |

`DomRange` 的定义保持 HF/本线此前的样子：`DomBoth` 加上「`vgroups` 里每条响应的状态码在 100–599」。不收窄到 200–599，否则会错误排除合法的 1xx。

## 四个问题

**1. 本轮从 HF 协议执行本身新增证明了什么？**

一条 15 步的 HF 执行，第一条响应只要满足五条字节层条件就能照走（`HSLow.low_path_m`、`HSLow.low_dom_both_m`、`HSLow.low_run_m`）。原来这条运行是钉死在一个具体 200 响应上的；现在它是一族运行，参数是任何被 RFC 写方读回的、非临时、非 101、不说关闭的响应。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

没有消除，是**证伪**：`RResolve.FinalOK` 的 `200 <= st` 这一支在 `DomBoth` 上不可能作为域的推论得到，因为域里有一条执行让它落空并翻掉裁决。第十九轮只证明了「域给不出状态码范围」（`HSFinal.dom_both_no_range`），本轮进一步证明了这个缺口会一路传到 HCC 的裁决上。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

是。`∀e∈DomBoth, ¬Viol(π(e))`：OPEN → **NO**（在当前这套见证构造下；统一忠实投影下的同名命题待 F231／F233 闭合）。另外补登记 `HSFinal.DomRange` 上的四项：全部 `Safe` 是 NO、存在 `Safe` 是 YES、存在 `Gap` 是 YES、排除 `Viol` 仍是 OPEN；并纠正 `DomBoth` 上「存在 `Gap`」的登记，它此前已由 `HSBoth.dom_both_safe_no` 证明，应为 YES。`JRun` 上 SD 1.0 请求方向安全仍是 YES，其余各行不变。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

1. F231／F233 的区间布局：服务器写出的字节与 `ig` 的区间之间还没有定理，正反两边的结论都压在这条缝上。
2. `HSFinal.DomRange` 上排除 `Viol` 的判定：要么构造出该域内的反例，要么把五项义务在该域上逐项闭合。
3. `RefRefusals.plainly` 与 `HFMulti.Steady` 两项前提在 `DomBoth` 上的来源（HS-F239、F234）。
4. `HSProjSeq.tables_of_run`、`HSProjSeq.gs_build` 与 `SOResp` 一族仍按 `HFMulti.Framings` 陈述；`HSPath` 只给出了可参数化的改写副本。
5. 两次运行分解的两种次序里哪一支成立（HS-F237），以及 `RResp5.Agree` 的运行侧。

## 本轮的定理

`theories/HSLow.v`（新增）：

| 名称 | 内容 |
|---|---|
| `HSLow.low_path_m` | 参数化的 15 步运行路径 |
| `HSLow.low_path` | 其存在量词形式 |
| `HSLow.low_dom_both_m` / `HSLow.low_dom_both` | 这条运行在 `DomBoth` 内 |
| `HSLow.low_run_m` / `HSLow.low_run` | 同一条运行的 `STRun` 形式与标签序列 |
| `HSLow.low_dom_run` | 域成员资格与标签序列绑在同一个运行上 |
| `HSLow.low_obswf` | 观察满足 `RHccI.XObsWF` |
| `HSLow.low_resolves` | 末尾 408 的消解条件 |
| `HSLow.low_wf` | HCC v1 的 `one_wf` 前提 |
| `HSLow.low_viol` | 第一条响应状态码低于 200 时裁决为 `Viol` |
| `HSLow.low_ig_tags` / `HSLow.low_responses_from_sides` / `HSLow.low_views_from_sides` / `HSLow.low_methods_from_client` / `HSLow.low_ic` | 五条来源定理 |
| `HSLow.low42_dom_both` / `HSLow.low42_dom_run` | 用 042 响应实例化 |
| `HSLow.dom_both_viol` | 本轮结论 |

`theories/HSRegress.v`（新增）：`range_said_two`、`range_said_one`、`after_dom_range`、`dom_range_safe`、`opts_dom_range`、`dom_range_safe_no`、`dom_range_no_safe_universal`、`low42_not_range`、`dom_range_proper`。

HF 的文件没有改动，其他研究线的文件也没有改动。`scripts/hs-freeze.py --check` 的冻结清单未变。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSConn HSCons HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSend HSShould HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1969 -->
