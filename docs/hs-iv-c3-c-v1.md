# HTTP 标准安全性 HS-IV-C3-C（HS151–HS155）：接入协议线与安全性质线的定义

交叉评审把 HS 的进度指标换了：不再要求每轮一个新的执行域、一个新的充分条件或者一个新的二值结论，而是看**正式 RFC 语义所覆盖的安全证明范围**。本轮按这个指标做三件事——核对协议线（HF）在 HS 脚下改了什么、把 HF 已经写好的定义接过来用而不是再建一遍、说清安全性质线（SD-II）的新性质需要 HS 提供什么——并完成 HS-F71 的整改。

本轮**没有**扩展任何执行域，**没有**为缺失的协议语义另建替代模型。

Rocq 改动：新增 `theories/HSBridge.v`（26 条结果），`theories/HSObl.v` 补 1 条（HS-F71）。HS 十七个文件<!-- hs-count: HSBridge HSConn HSCons HSDomain HSExec HSHead HSKeep HSLife HSMain HSObl HSObs HSProto HSRecv HSRel HSResp HSSend HSSpec = 524 -->共有 524 条定理、引理与推论，无公理、无未完成证明。SD 1.0 与 HS-Proto v1.0 冻结清单未改。新增 `scripts/hs-deps.py`，并接入 `scripts/check-hs.sh`。

## 0. 四问答复

**问一：形式化的 HTTP 协议本身是否保证不会发生请求走私？**
结论没有变化：在本项目已经写出的那几个执行域上**是**（已形式化证明）；对「完整的形式化 HTTP/1.1」**仍然 OPEN**。本轮新增的是同一条结论在**更强的发送方类**上的版本——发送方义务按 HF 的 Expect 读法陈述（`HSBridge.hs_norm_expect_l_no`，非空见证 `hs_norm_expect_l_nonvacuous`）。按评审要求，不再累计「第几个二值结论」。

**问二：如果不能，需要补充什么条件？**
本轮的答案是一份**依赖登记**（第 6 节）：还缺的不是 HS 自己能补的条件，而是协议语义本身——RFC 9112 §9（分帧与持久连接义务，含 §9.3）在 HF 侧还没有定义，HS 不再自行给出替代读法。已经可以接过来用的只有一处：Expect 字段的**列表读法**（HF 的 `expects`，由共享的 `Server.elems_lower` 写成），本轮已接入。

**问三：是否已经形式化证明？**
是。`scripts/check-hs.sh` 逐条检查 524 条结果都闭合在全局上下文中；新增的 `scripts/hs-deps.py` 另外检查 HS 的整个导入闭包里没有任何其他研究线尚未合入的模块。

**问四：原始命题是否已经回答？**
没有。本轮没有扩大 `𝓔_HTTP`，所以 `∀τ∈𝓔_HTTP, ¬ChainSmuggling(π(τ))` 仍然只在已写出的域上成立。按新的进度指标说：**正式 RFC 语义所覆盖的安全证明范围本轮没有增长**，只多了一处定义对接（Expect 列表读法）与一份明确的依赖清单。

## 1. HS151（HS-F71）：严格包含也在执行层成立

上一轮的报告同时写着「两域相等未证」和「已知包含是严格的」，而 `noskip_strictly_stronger` 只给了**状态层**的差异。补上执行层：

```coq
Definition t_part : kexec := KE 0 (fun _ => ws1) (fun _ => RelRfc) (fun _ => ks_part).
Theorem keep_strict_not_obl : KeepExec true t_part /\ ~ OblExec t_part.
```

因为 `KeepExec` 是逐状态的条件，那个状态本身就是带守卫域的一条执行，而 `OblExec` 把它排除在外。所以 `OblExec ⊊ KeepExec true` 在状态层与执行层都成立，报告两处措辞一致了。两域的**观察集合**是否相同仍未比较，`k_skip = 0` 仍不登记为协议义务。

## 2. HS152：HF 在 HS 脚下改了什么

`scripts/hs-deps.py` 算出 HS 十七个文件的**整个**导入闭包（不只是直接导入）：HS 之外 **229** 个模块。脚本做两件事：

1. 对着**基准提交**（默认 `origin/main`）报告闭包与基准的差异——判断依据是那个提交的文件清单，不是模块名的前缀（HS-F72：按研究线前缀永久禁止依赖是错的，HF 的定义一旦合入，HS 就应当可以直接导入）。**这是一份差异报告，不是「所有依赖都已合入」的保证**（HS-F72-R1）：工作区里有而基准里没有的模块只会被列出来，不会被拒绝——因为正在评审的分支本来就是这个样子，脚本也无法把它和别的线仍在携带的模块区分开；真正会被拒绝的只有项目里根本不存在的名字。基准提交不可用时，明确登记为**未检查**（`closure NOT CHECKED against it`），不作任何保证；
2. 用 `--changed` 列出别的线改动过的模块，报告闭包命中情况。

HF 各阶段的合入状态（2026-12-24 核对）：**#618 HF-I-A、#621 HF-I-B 已合入 main**（`HFProcessing`、`HFConditional`、`HFContext`、`HFRegress`、`HFMethod`、`HFStatus`、`HFExchange` 都在 main 上），**#622 HF-I-C、#626 HF-I-D、#629 HF-II-A 未合入**（`HFClient`、`HFProxy`、`HFReceive`、`HFTarget`、`HFUri`、`HFResource` 等仍在途）。HF-I-A 修了四处旧定义，分别在 `AuditFixes`、`CacheMore`、`Conditional`；HF-I-C／HF-I-D 把 `Client` 的一部分搬进新模块 `ClientReq` 并在 `Client` 里 `Export`。核对结果：

| 模块 | 是否在 HS 闭包内 | 影响 |
| --- | --- | --- |
| `AuditFixes`、`CacheMore`、`Conditional`、`HFProcessing` | 否 | HS 定理与 HF-I-A 的四处修正无关 |
| `ClientReq`（新） | 否（通过 `Client` 的 `Export` 间接可见） | — |
| **`Client`** | **是**（路径 `HSDomain → ReqFwd → NgxReq → Client`） | 搬迁保留了 `Client` 的接口，HS 不直接使用任何 `Client.` 限定名；实测重建通过 |

实测三次重建（都在本地，`dune build` 全部 HS 目标）：

| 基线 | 结果 |
| --- | --- |
| 当前 `main`（含 HF-I-A、SC-III、TD-L2 等） | 全部 HS 文件重建通过 |
| HF 在途链的最新一支 `claude/hf-ii-a`（含 `Client`→`ClientReq` 搬迁） | 全部通过 |
| SD-II 在途链的最新一支（`H1Joint` 等，均为新增文件） | 全部通过 |

所以 HS152 的答复是：**HF 当前的改动没有改变任何 HS 定理的内容，也没有让任何 HS 证明失效**；唯一需要盯住的共享模块是 `Client`。HS 现在也没有导入任何 HF 模块——已经合入的那几个（`HFProcessing` 等）是可以导入的，只是本轮用不到（要用的 `expects` 在未合入的 `HFProxy` 里，见第 3 节）。

## 3. HS153：接入 HF 的 Expect 读法

HS-F68 登记的缺口是：`HSHead.ExpectsContinue` 用**整个字段值**与 `100-continue` 相等来识别期待，而 §10.1.1 的 Expect 是一个 expectation **列表**。HF 的 `expects` 正是列表读法：

```coq
(* HF *)  Definition expects (q : request) : bool := mem s_100_continue (elems_lower s_expect (req_fields q)).
(* HS *)  Definition ExpectsContinueL (fs : list field) : Prop := mem s_100_continue (elems_lower s_expect fs) = true.
```

两边用的是同一个共享定义 `Server.elems_lower`（= `map lower (list_elems (field_values nm fs))`），所以这不是 HS 另写一套，而是把 HF 的读法原样接过来。HF 的 `expects` 本身在 `HFProxy`（PR #626，未合入），所以这里只能同形复用那个共享定义，等它合入后再直接引用。

| 结果 | 内容 |
| --- | --- |
| `HSBridge.expects_continue_list` | **单向关系成立**：整值读法蕴涵列表读法。证明要三个小引理——值里没有逗号、引号与 OWS（`plain_byte`，由 `lower v = s_100_continue` 推出，因为 `lower_byte` 固定这些字节），于是 `split_list` 不切、`trim` 不动（`split_list_plain`、`trim_plain`），单个值就是列表的一个元素（`elems_single`、`in_list_elems`） |
| `HSBridge.expects_continue_list_strict` | **反向不成立**：`fs_exp_list`（字段值 `100-continue, foo`）满足列表读法而不满足整值读法 |
| `HSBridge.expect_send_ok_l_implies` | 所以按列表读法陈述的发送方义务 `ExpectSendOkL` **蕴涵** HS 原来的 `ExpectSendOk`：义务更强 |
| `HSBridge.expect_send_ok_l_stronger` | 严格更强，有线上见证 `msg_exp_l`（`GET / HTTP/1.1` + `Host` + `Expect: 100-continue, foo`，无内容，47+5 字节）：它满足 `ExpectSendOk` 而违反 `ExpectSendOkL`。「满足」那一半覆盖**所有**解析：解析之间字段值只差空格的条数（`SpRun.fs_sim`），而合规的期待值里没有空格，所以 `sq` 下的比较足以排除（`sq_plain`、`fs_sim_values`、`expects_continue_sim`） |

**既有证明是否继续成立。** 这是本轮真正要回答的：

| 结果 | 内容 |
| --- | --- |
| `HSBridge.msg_exp_breaks_expect_obligation_l` | HS-IV-C3-A 的那条见证在列表读法下**照样**违反义务（它声明的是裸值，列表读法同样识别） |
| `HSBridge.msg_exp_c_meets_expect_obligation_l` | HS-F61 的那条见证在列表读法下**照样**满足义务（它有内容，与读法无关） |
| `HSBridge.spec_sends_expect_l_stronger` | 发送方类 `SpecSendsExpectL` 严格强于上一轮的 `SpecSendsExpect` |
| `HSBridge.hs_norm_expect_l_no`、`hs_norm_expect_l_not_yes` | 目标定理在这个更强的域 `NormExecEL` 上照旧成立（由单调性继承），非空见证 `hs_norm_expect_l_nonvacuous` 是 HS-F61 那条合规报文的等待式生命周期 |

所以 HS-F61 与 HS-F68 的判定都不依赖采用哪种读法。

**接入范围只到发送方一侧**（HS-F73）。列表读法进了发送方义务与由它定义的域，接收方那一侧没有动：

| 使用位置 | Expect 读法 |
| --- | --- |
| `HSBridge.ExpectSendOkL`、`SpecSendsExpectL`、`NormExecEL` 的发送方条件 | 列表 |
| `HSHead.NStep` 的 100-continue 准入前提（`NS_continue`） | 整个字段值 |

所以 HS-D1 只能登记为**发送方部分接入**，模型里现在并存两种读法；统一要等 HF 的对应定义合入，再一并处理发送方与接收方。另外，`hs_norm_expect_l_no` 是靠**缩小发送方集合**继承已有定理，并没有扩大协议执行的覆盖范围。

仍然**没有**覆盖的还有 §10.1.1 的另外两项：客户端「打算等就得先声明」的发送时序义务，以及 `req_body <> []` 与 §6.4 意义上内容存在性的对应。这两项仍交 HF（HS-O19）。

## 4. HS154：SD-II 的联合性质需要 HS 提供什么

SD-II-D（PR #628）把候选性质 `H1Integrity` 写在**联合执行**上：请求与响应两条字节流，响应方向有自己的字节与一条归属链（哪次写出、为哪次读取产生、那次读取来自哪个请求），再加上前端的检查纪律 R3int 与 R6。它自己的局限 U8 写着「HS 的 `ProtoExec` 与 HF 的请求语义没有接入」。

从 HS 这一侧看，缺的不是一点精度，而是整个响应方向：

```coq
Theorem npi_response_blind ws s ps cs f :
  npi ws (NS (n_sent s) (n_deliv s) (n_read s) (n_pos s) (n_ends s)
             (n_starts s) (n_open s) (n_heads s) ps cs f) = npi ws s.
```

规范生命周期域里**只要答复状态不同、请求方向相同，观察就完全一样**。所以 `H1Integrity` 的 R1resp 与 `actual` 链在 HS 现有的任何域上都无法求值，R3int／R6 更是前端的检查纪律，不在 HS 的建模范围内。HS 能为那条桥提供的是请求方向：发送方类 `SpecSends`（以及本轮强化的 `SpecSendsExpectL`），和接收方一侧已证的边界条件。

对应的需求登记为 HS-D5、HS-D6（第 6 节），与 SD-II-D 的 U8 是同一件事的两侧。

## 5. HS155：现在能直接证明的部分

把目标命题拆成「已有正式语义的部分」与「等语义的部分」：

| 部分 | 现状 |
| --- | --- |
| 请求方向的分帧义务（RFC 9112 §6、§7） | 已有形式化语义（本项目 `Spec`、`Grammar`、`Exec` 等），目标安全性质**已证**（HS-II 到 HS-IV 各域） |
| 发送方的 Expect 部分义务（§10.1.1 的「无内容不得声明期待」） | 已有定义，本轮按 HF 的读法强化后**仍已证**（`hs_norm_expect_l_no`） |
| 响应的归属与顺序（§9.2、§9.3.2 的线上顺序） | 模型里有事件层的约束与见证，但**响应内容没有字节**，所以只能在事件层陈述 |
| 持久连接义务（§9.3：读完内容或关闭、复用前读完响应） | **没有正式语义**，等 HF（HS-O18）。本轮不另建替代读法 |
| 方法语义、状态码语义 | HF 已有并**已合入 main**（`HFMethod`、`HFStatus`、`HFExchange`，PR #621）；HS 现阶段用不到，但已经可以导入 |
| 目标确定、URI、资源 | HF 已有但**在途**（`HFTarget`、`HFUri`、`HFResource`，PR #626／#629 未合入） |
| CONNECT、协议升级、HTTP/2、HTTP/3 | 两条线都没有 |

所以本轮没有新的域级结论可报，这与评审的安排一致：**缺协议定义的地方直接登记依赖，继续处理已有的可证明部分**。

## 6. 依赖登记（HS-D1–HS-D6）

| 编号 | 需要的定义 | 现状 | HS 这边会用它替换什么 |
| --- | --- | --- | --- |
| HS-D1 | Expect 字段的列表语义 | **部分接入**：发送方一侧已按列表读法（共享的 `Server.elems_lower`，与 HF 的 `expects` 同形）；接收方一侧（`HSHead.NS_continue`）仍是整值读法，HF 的 `HFProxy.expects` 未合入 | `HSHead.ExpectsContinue` 的整值读法 → `HSBridge.ExpectsContinueL`（目前只在发送方位置替换） |
| HS-D2 | §10.1.1 的完整发送方义务（发送时序；内容存在性与 §6.4 的对应） | 在途／未覆盖 | `ExpectSendOkL` 的两处未覆盖项（HS-O19） |
| HS-D3 | RFC 9112 §9.3 的正式语义（读完内容或关闭、复用前读完响应） | **没有** | `HSObl.NoGapConsume` 与 `HSObs.Contiguous` 都只是模型内部性质（HS-O18） |
| HS-D4 | 响应决策的规范语义（方法、状态码、条件、目标） | 方法、状态码、条件已合入 main（`HFMethod`、`HFStatus`、`HFProcessing` 等）；目标、URI、资源在途 | HS 各域里抽象的响应事件 |
| HS-D5 | 带响应字节的执行语义 | 没有（SD-II-D 自己的 U8 也指向这里） | `npi` 的响应盲区（`npi_response_blind`） |
| HS-D6 | 请求方向写方类的对应（`SpecSends` ⇄ SD-II 的 `qw_ok_ctl`） | 未建立 | HS 域与 SD-II 联合执行之间的桥 |

`scripts/hs-deps.py` 把依赖闭包与基准提交的差异报出来，并保证已合入的模块不会被脚本挡住。它**不**保证闭包里的每个模块都已经合入——那一点要看报告里列出的差异，或者评审时看 PR 的实际 diff。

## 7. 未解决问题登记

| 编号 | 状态 | 内容 |
| --- | --- | --- |
| HS-O18 | OPEN（本轮未动） | RFC 9112 §9.3 尚未形式化；正式语义等 HF（HS-D3）。上一轮的四行登记不变 |
| HS-O19 | OPEN（本轮细化） | Expect：列表读法已接入（HS-D1），仍缺发送时序义务与内容存在性的对应（HS-D2）；活性义务（必须回应、417、超时）完全不在模型内 |
| HS-O20 | OPEN | `KS_abandon` 与真实接收方行为的对应 |
| HS-O21 | OPEN | 忠实观察下 `NoGapConsume`／`Contiguous` 的充分性；`OblExec` 与带守卫域的观察集合是否相同（包含已知是严格的，`keep_strict_not_obl`） |
| HS-O22 | OPEN（已移交 SD-II） | 观察盲区：被放弃的字节、异常终止时已读未提交的请求，以及**整个响应方向**（`npi_response_blind`）。异常关闭本身可能完全合法，新定义需区分合法终止与语义一致性 |
| HS-O23 | OPEN | 规范域的响应方向比 HS-IV-C1／C2 窄（建模选择） |
| HS-O24 | OPEN | CONNECT、协议升级、流水线请求的内部并行处理未表示 |
| HS-O25 | OPEN | `NormalEnd` 的更强性质 |

## 8. 本轮没有做的事

- 没有扩展执行域，没有引入新的充分条件，没有宣布新的二值结论。
- 没有为 §9.3、响应字节、目标语义另建 HS 自己的替代定义。
- 没有导入任何 HF／SD-II 模块（本轮的 diff 里一个都没有；`hs-deps.py` 的差异报告也没有列出别的线的模块）。
- 没有在任何实现或真实环境中复现任何行为。

## 9. 复现

```
nix develop --command bash -c 'dune build theories/HSBridge.vo'
nix develop --command bash scripts/check-hs.sh
#   hs-imports: 17 files, 558 direct imports, none banned
#   hs-deps: 17 HS files, 229 modules in the closure outside HS
#   hs-deps: every module of the closure is in origin/main
#   hs-count: 524 results
#   hs-freeze: 149 frozen texts unchanged
#   ok: 524 http-standard-safety theorems closed under the global context
python3 scripts/hs-deps.py --changed Client,ClientReq,CacheMore,Conditional,AuditFixes,HFProcessing
#   hs-deps: changed and in the closure: Client
python3 scripts/check-readme-theorems.py
python3 scripts/entry-docs.py check-pr --base origin/main
```

## 10. 关于 RFC 条文

本轮引用的条文（RFC 9110 §10.1.1、§6.4、§5.6.1.2，RFC 9112 §9.2、§9.3、§9.3.2）均来自仓库中既有的形式化、注释与 HF／SD-II 的报告，**没有独立抓取条文原文**（本会话网络白名单不含 RFC 站点）。HF 的定义是从其分支的源码读到的，判断是 HS 这一侧作出的，没有第二人复核。
