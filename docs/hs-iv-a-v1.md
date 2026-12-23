# HTTP 标准安全性 HS-IV-A（HS81–HS90）：我们究竟在证明哪一个形式化协议？

H1-v1 到 H1-v8 的每个域都由一串条件定义，其中一部分条件其实是安全假设。本轮先回答前置问题：**不引用待证性质，形式化协议本身是什么**，以及在这样的域上安全定理长什么样。

Rocq 文件是新增的 `theories/HSProto.v`（10 条结果）。HS 十个文件<!-- hs-count: HSConn HSCons HSDomain HSExec HSLife HSMain HSProto HSRecv HSSend HSSpec = 298 -->共有 298 条定理、引理与推论。本轮证明没有引入额外公理，也没有未完成的证明（`scripts/check-hs.sh` 对每条逐一 `Print Assumptions`）。`HSProto` 只导入 RFC 层、RFC 写方、冻结的 SD 载体、`INVCore` 与 HS 自己的文件，没有 Profile v1–v3、TD、PC 或实现模型（`scripts/hs-imports.py`）。SD 1.0 与 `theories/Spec.v`、`theories/Grammar.v` 都没有修改。

## 0. 结论

1. **冻结的协议执行域里没有任何安全条件**（`ProtoExec`，HS83）。它只说三件事：发送方每条报文是字节层规范发送方 `HSSpec.SpecSends`；接收方是形式化 RFC 接收方族的成员 `ProtoRecv`（即某个 `Spec.Profile` 经 `ReqFwd.be_spec` 得到的分帧函数，容错开关自由，只要求禁止「字段名与冒号之间的空白」那一个开关关闭）；执行是 H1-v8 的执行（写入切碎、交付延迟、任意物理预读、分帧驱动的提交、中止、关闭）。定义里不出现 `HopSI`、`StructIntegrity`、`Exclusive`、`ChainSmuggling` 中的任何一个。
2. **H1-v8 的两条接收方前提在这个域上都是定理**（`proto_framing`，HS86、HS87）。`HSRecv.BoundaryOn` 来自 HS-II-C 的 `be_spec_frames` 与 `frames_on_iff`，`HSLife.RestStable` 来自 HS-III-A 的 `be_spec_prefix_stable`。接收方除了「属于该族」之外没有任何额外要求。
3. **在这个域上，无附加安全条件的安全定理成立**（`hs_proto_no`，HS89）：
   > 发送方合规 ∧ 接收方属于形式化 RFC 接收方族 ∧ 执行是 H1-v8 执行 ⟹ 每一跳的观察都不出现 SD 1.0 意义下的请求走私。

   域非空（`hs_proto_nonvacuous`，两跳、每跳两条请求、全部读入后提交两次）。
4. **执行模型没有把结论预设进去**（`proto_model_permits_violation`，HS84）。把一个不属于该族的分帧函数放进同一个模型——每五个字节切一刀的 `be_half`——就能到达一个观察不满足 `SDGeneric.StructIntegrity` 的可达状态，并且它确实违反分帧义务（`be_half_not_boundary`）。所以结论来自该族满足的分帧义务，不来自 `CStep` 的形状。
5. **这不是原始命题的答案**。`ProtoExec` 还不是「形式化 HTTP 协议允许的全部执行」：它没有响应方向、Expect 与提前响应、升级与 CONNECT、关闭与写入竞争；接收方族是否覆盖协议允许的全部接收方（HS-O9）、分帧驱动的消费语义是否覆盖全部合规执行（HS-O15）也都没有证明。**在这个冻结的域上不需要再添加任何安全假设**。但要把两种声明分开（HS-F40）：「冻结的 `ProtoExec` 上，除域成员关系外不需要额外安全假设」已经证明；「完整形式化 HTTP 协议不再需要任何额外安全条件、剩下的全部只是覆盖义务」**没有**证明——域扩大之后原来的安全定理是否仍然成立，是一个待证命题。见第 9.1 节的三行登记。

## 1. HS81：现有形式化 HTTP/1.1 协议定义的盘点

| 层 | 位置 | 内容 |
| --- | --- | --- |
| 语法 | `theories/Grammar.v` | RFC 9112 的 ABNF 规则（请求行、字段行、chunked 等） |
| 读方规范关系 | `theories/Spec.v` 的 `Req p x r rest close`、`Profile` | 在容错开关 `p` 下，字节 `x` 分帧出一条请求 `r` 并留下 `rest` |
| 读方规范关系（一跳形式） | `theories/HSDomain.v` 的 `Allowed` | HS-I 使用的 RFC 读方关系 |
| 写方（文法层） | `theories/HSSend.v` 的 `RfcSends` | 按 RFC 9112 文法定义的发送方 |
| 写方（字节层） | `theories/HSSpec.v` 的 `SpecSends` | 按 §2.1、§5.1、§6.3、§7.1 写出的规范发送方；`spec_sends_covered` 证明它被 `RfcSends` 覆盖 |
| 接收方分帧义务 | `theories/HSSpec.v` 的 `RfcFramesOn`、`RfcReads`；`theories/HSRecv.v` 的 `SpecFrames`、`BoundaryOn` | 字节层的分帧义务；`frames_on_iff` 给出它与局部边界正确性的等价 |
| 接收方表示 | `theories/ReqFwd.v` 的 `backend` 与 `be_spec` | 字节 → 可选的（报文、目标、正文、剩余） |
| 解析算法 | `theories/Exec.v`、`theories/SpRun.v`、`theories/Sound.v`、`theories/Complete.v` | 具体解析算法及其与规范关系的对应 |
| 执行模型 | `HSExec.XStep`、`HSLife.YStep`、`HSConn.ZStep`、`HSCons.CStep`（可达性用 `INVCore.Reach`） | 一条连接上的执行 |
| 安全载体 | SD 1.0（`SDCore`、`SDGeneric`、`SDGenericH1`、`SDConsolidate`，冻结） | `HopSI`、`Exclusive`、`ChainSmuggling` |

## 2. HS82：四件事必须分开

| 类别 | 例子 | 本轮的处理 |
| --- | --- | --- |
| 协议定义 | `Grammar`、`Spec.Req`、`SpecSends`、`SpecFrames`、`RfcFramesOn` | 进入 `ProtoExec` 的定义 |
| 解析算法 | `Exec.spec`、`SpRun`、`ReqFwd.be_spec` | **进入域定义**：`ProtoRecv be := ∃q, ws_colon q = false ∧ be = be_spec q`，接收方族由解析函数 `be_spec q` 给出，安全定理量化该族的**全部**成员；它与独立规范关系的覆盖与等价程度仍需核查（HS-O16） |
| 执行模型 | `CStep`（写入、交付、物理读取、提交、中止、关闭）与 `Reach` | 进入 `ProtoExec` 的定义，但它是「协议执行怎么发生」的模型，不是安全条件 |
| 安全假设 | `HSExec.PrefixStable`、`HSLife.CommitsComplete`、`HSConn.ClaimsComplete`、`HSConn.ConsumesClaim` | **全部不进入** `ProtoExec`：前两者在 H1-v8 之后不再需要，后两者在该域上是定理 |

如实记下这一点（HS-F38）：本轮的域**不是**只用解析算法说明非空性，而是直接用它定义接收方族。`ReqFwd.be_spec q x` 的定义是对解析算法 `Exec.spec q x` 的结果做一次投影：

```coq
Definition be_spec (q : Profile) : backend :=
  fun x => match spec q x with          (* spec = Exec.spec *)
           | OAccept r rest _ => Some (req_method r, req_target r, req_body r, rest)
           | _ => None
           end.
```

而 `Exec.spec p x = ` 对 `Exec.exec_fuel p (S |x|) x` 的结果分情况（`Ok` → `OAccept`，`Err` → `OReject`，`More`／`OutOfFuel` → `ONeedMore`）。所以 `hs_proto_no` 的量化范围精确地是「`Exec.spec q` 这一族解析函数」，不是「`Spec.Req` 这条规范关系允许的全部接收行为」。两者的关系由 `theories/Sound.v`、`theories/Complete.v` 的 soundness 与 completeness 定理承担，本轮没有审查它们的量化范围与前提，因此登记为新的开放义务 HS-O16，并作为 HS-IV-B 的首要任务（HS91、HS92）。这不影响 `hs_proto_no` 本身的正确性：该定理对它量化的那一族接收方成立，机器检查过。

界线问题（必须如实记下）：`CS_commit` 把「消费量 = 分帧判定归于该请求的字节数」写进了执行模型。它是一条**建模决定**，不是安全假设（它不提安全性质，也不能直接推出安全性质——见 HS84 的反面见证），但它是否覆盖全部合规执行仍是 HS-O15。

## 3. HS83：执行域与量化范围

```coq
Definition ProtoRecv (be : backend) : Prop :=
  exists q, ws_colon q = false /\ be = be_spec q.

Definition ProtoExec (t : cexec) : Prop :=
  forall k, k <= ce_n t ->
    Forall SpecSends (ce_ws t k) /\ ProtoRecv (ce_be t k) /\
    CReach (ce_ws t k) (ce_be t k) (ce_st t k).
```

量化范围：链上每一跳、每条报文序列、**任意**写入切分、**任意**交付时序、**任意**物理读取与预读、**任意**容错开关组合（`ws_colon` 除外）、每个可达状态。

不在量化范围内的：响应方向与响应内容、Expect 与提前响应、1xx、升级与 CONNECT、关闭与写入的竞争、不可靠或乱序交付、跳与跳之间的相互影响、`ws_colon = true` 的接收方。

## 4. HS84：协议定义是否隐含待证安全性质

两条证据：

1. `ProtoExec`、`ProtoRecv`、`SpecSends`、`be_spec`、`CStep` 的定义里都不出现 SD 1.0 的任何安全谓词。安全谓词只出现在结论里。
2. 同一个执行模型允许不安全的执行：`proto_model_permits_violation` 给出 `ws1 = [msg_get; msg_get]`、分帧函数 `be_half`（每五字节切一刀）、可达状态 `cs_half`，其观察不满足 `HopSI`；并且 `be_half_not_boundary` 证明它违反分帧义务。于是「安全」确实是从族的分帧义务推出的，不是模型自带的。

## 5. HS85：观察映射

`HSCons.cpi ws s = HSConn.zpi ws (z_of_c s)`：写方报文按**写入完成**计数（`xfull`），读方报文按**提交**计数（`c_ends`），读方报文条数恒等于提交次数（`cpi_reads`）。映射的忠实性仍是 HS-O5（非平凡性已闭合，写方观察时机 HS-O5b、提交点对应 HS-O5c 仍开放）。

## 6. HS86：H1-v8 全部安全前提的来源审计

| H1-v8 的前提 | 在冻结协议域里的地位 |
| --- | --- |
| `Forall SpecSends ws`（发送方合规） | **协议定义**。`SpecSends` 被文法层 `RfcSends` 覆盖已证（`HSSpec.spec_sends_covered`）；`RfcSends` 是否覆盖协议允许的全部发送行为仍是 HS-O1 余项 |
| `BoundaryOn SpecSends be` | **定理**（`be_spec_frames` + `frames_on_iff`，需 `ws_colon q = false`） |
| `RestStable be` | **定理**（`be_spec_prefix_stable` + `prefix_rest_stable`） |
| 报文非空 | **定理**（`HSSend.spec_sends_nonempty`） |
| 分帧驱动的逻辑消费 | **执行模型的一部分**（`CS_commit`）。不是安全假设，但覆盖性是 HS-O15 |
| 状态可达 | **模型定义** |
| `ws_colon q = false` | **实例条件**。规范理由是 RFC 9112 §5.1 禁止字段名与冒号之间出现空白、并要求服务器拒绝这类报文（人工对应，未形式化） |

## 7. HS87：可由既有协议语义推出的前提

`proto_framing : ProtoRecv be -> BoundaryOn SpecSends be /\ RestStable be`。

这一条把 H1-v8 的接收方前提**全部**解除：域里只剩「属于该族」。

## 8. HS88：仍无法由协议推出的独立证明义务

| 编号 | 义务 | 性质 |
| --- | --- | --- |
| HS-O1 余项 | `RfcSends` 覆盖协议允许的全部发送行为 | 覆盖义务 |
| HS-O9 | 形式化接收方族覆盖协议允许的全部接收方 | 覆盖义务 |
| HS-O15 | 分帧驱动的逻辑消费覆盖全部合规执行 | 覆盖义务（建模决定） |
| HS-O3、HS-O12 余项 | 响应方向与响应内容、Expect 与提前响应、升级与 CONNECT、关闭与写入竞争、不可靠交付 | 执行模型覆盖 |
| HS-O5b、HS-O5c | 写方观察时机、提交点与真实接收方交付应用层的点 | 观察忠实性 |
| HS-O6 | `theories/Grammar.v` 与 RFC ABNF 一致 | 形式化翻译的可信度 |
| HS-O13 | 其余容错开关对应的 RFC 许可；`ws_colon = false` 的条款理由 | 形式化翻译的可信度 |
| HS-O14 | 模型的逻辑消费位置与实现指针的对应 | 实现对应 |
| HS-O16（本轮新增） | `spec q` 这一族解析函数与规范关系 `Spec.Req` 允许的接收行为之间的覆盖与等价程度（`Sound.v`、`Complete.v` 的量化范围与前提未审查） | 协议定义 vs 解析算法 |

**这张表里没有一条是冻结域上欠下的安全条件**：对 `ProtoExec` 而言它们都是「域是否足够大」「形式化是否忠实」「协议定义与解析算法的关系」三类问题。这与 HS-III-C 的状态相比是实质变化：那时还欠一条独立的消费义务。

但不能由此得出「完整形式化协议也不需要安全条件」（HS-F40）。把域按这张表扩大之后，原来的安全定理是否仍然成立并没有证明；如果不成立，需要哪些附加条件也还没有研究。第 9.1 节把这三件事分开登记。

## 9. HS89：直接尝试无附加条件的安全定理

`hs_proto_no : HSNo ProtoExec ce_n cobs`，`hs_proto_not_yes` 是否定形式，`hs_proto_nonvacuous` 给出非空见证。证明路径：`proto_in_h1v8`（用 `proto_framing` 解除两条前提）→ `HSCons.hs_h1v8_no`。

**读法**：在冻结的形式化协议域上，答案是 **YES（无走私）**，并且这个 YES 除「属于该域」之外 **不依赖任何额外安全假设**。原始命题 `∀τ∈𝓔_HTTP, ¬ChainSmuggling(π(τ))` 仍未回答。

### 9.1 两种「无附加条件」必须分开（HS-F40）

| 命题 | 状态 |
| --- | --- |
| 冻结域 `ProtoExec` 上，除域成员关系外不需要附加安全条件 | **已证明**（`hs_proto_no`，无公理，非空） |
| 把域扩大到协议允许的全部执行之后，仍然不需要附加安全条件 | **待证明** |
| 如果扩大后的域不安全，需要哪些附加条件 | **待研究** |

第三行不是修辞上的保留：扩大域的每一步（关系型接收方、响应方向、Expect、升级与 CONNECT、关闭与写入竞争）都可能让某条现在是定理的性质重新变成假设。HS-III-A 已经出现过一次这种情况——完整输入上的分帧义务在报文流域里够用，到了动态执行域就不够用，必须再加一条充分条件。所以「剩下的只是覆盖义务」只能作为冻结域内部的描述，不能作为对完整形式化协议的判断。

## 10. 本轮没有做的事

- 没有重新发明协议定义，也没有新建 Profile（按本轮要求，优先复用已有形式化语义）。
- 没有扩展执行模型（响应方向、Expect、升级、CONNECT、关闭竞争仍未建模）。
- 没有证明接收方族的覆盖性（HS-O9），也没有证明消费语义的覆盖性（HS-O15）。
- 没有把 `ws_colon = false` 的条款理由形式化。
- 没有重新抓取 RFC 原文（网络白名单限制）；条款内容按评审方的独立核对与既有人工审计清单记录。
- 没有修改 SD 1.0、`theories/Spec.v`、`theories/Grammar.v`。

## 11. HS90：证明进展、剩余义务与下一阶段计划

### 11.1 三个验收问题

1. **形式化 HTTP 协议是否保证无 SD 1.0 请求走私？** 在本轮冻结的协议执行域 `ProtoExec` 上：**是**，无附加安全条件（`hs_proto_no`）。在包含响应方向、Expect 与提前响应、升级与 CONNECT、关闭与写入竞争的完整形式化协议上：**尚未回答**（域还不够大）。
2. **如果不能保证，增加哪些条件可以保证？** 在冻结域上**不需要**增加安全条件（第 8 节列出的全部是覆盖义务、形式化忠实性义务与「协议定义 vs 解析算法」义务）。对扩大后的域，这个问题还没有答案：既没有证明不需要附加条件，也没有确定需要哪些（第 9.1 节）。
3. **上述结论是否已经获得形式化证明？** 是：`HSProto.hs_proto_no`，机器检查，无公理，非空（`hs_proto_nonvacuous`）。

### 11.2 下一阶段：HS-IV-B（HS91–HS100）

**本节原先的 HS91 方案已被否决（HS-F39）。** 原方案是「把协议允许的接收方刻画为满足 `RfcFramesOn` 的任意 backend，于是 H1-v8 的前提立即满足」。这个推论是错的：

- HS-II-C 的 `frames_on_iff` 给出 `RfcFramesOn P be ⟺ BoundaryOn P be`；
- 但 H1-v8 需要的是 `BoundaryOn P be ∧ RestStable be`；
- 目前**没有** `RfcFramesOn P be ⟹ RestStable be`。HS-III-A 正是在这一点上证明了完整输入上的分帧义务不足以单独保证动态执行中的边界正确性（`HSExec.xreader_needs_prefix_stable`）。

所以「因此立即满足 H1-v8 的全部前提」这句话删除。此外，把 `RfcFramesOn` 直接当作协议接收方的准入条件，等于又一次把局部边界正确性写进域定义，这正是本轮要避免的做法。

修订后的 HS-IV-B 研究的是：仓库里**独立的形式化协议关系**能够表达哪些接收行为，以及它与 `ProtoExec` 是什么关系。设 `𝓔_ProtoExec` 为本轮冻结的域、`𝓔_FormalHTTP` 为规范关系允许的执行域，目标是证明 `𝓔_FormalHTTP ⊆ 𝓔_ProtoExec`，或给出保持 SD 观察的映射，使现有定理可以迁移；不要求完整行为等价。

| 编号 | 任务 |
| --- | --- |
| HS91 | 盘点 `Spec.Req`、`Allowed`、`spec`、`be_spec` 的准确数学关系 |
| HS92 | 审查已有 soundness 与 completeness 定理的量化范围及前提 |
| HS93 | 区分形式化规范关系允许的行为与解析函数实际选择的行为 |
| HS94 | 独立定义基于现有形式化协议关系的接收方执行语义 |
| HS95 | 审查该定义是否直接或间接预设边界安全结论 |
| HS96 | 建立协议关系与 `ProtoExec` 的观察对应 |
| HS97 | 审查动态执行所需条件能否从协议关系直接推出 |
| HS98 | 建立非空性及已有协议执行的覆盖证明 |
| HS99 | 直接尝试证明关系语义下的无附加条件安全定理 |
| HS100 | 发布第二个二值结论及剩余覆盖义务 |

约束：禁止把 `BoundaryOn`、`RfcFramesOn`、`RestStable` 用作新协议域的准入条件（允许作为中间定理）；不要求证明行为完全等价；不修改 SD 1.0；不因第一份无条件安全定理已经成立而提前关闭 HS。HS-IV-B 之后继续 HS-IV-C 的协议生命周期覆盖。

## 12. HS-F41：协议域的冻结登记

「冻结」不能只是报告里的说法。`ProtoExec` 的数学含义由一串别处的定义决定，即使 `HSProto.v` 一个字节都不改，改动这些依赖也会改变 `hs_proto_no` 的含义。本轮按 SD 1.0 已有的冻结机制（`scripts/sd-freeze.py`、`scripts/il-freeze.py`、`scripts/es-freeze.py`）加了一份同样形式的清单，不新建治理体系。

| 项 | 内容 |
| --- | --- |
| 版本标识 | **HS-Proto v1.0** |
| 清单文件 | [`hs-proto-v1-freeze.txt`](hs-proto-v1-freeze.txt)（11 条核心定义、`HSProto.v` 的 10 条陈述、63 条锚点，合计 149 段文本，每段带 SHA-256） |
| 生成与检查 | `scripts/hs-freeze.py --write` ／ `--check`；`--check` 已接进 `scripts/check-hs.sh`，CI 每次跑 |
| 基线提交 | 清单文件最后一次重新生成的提交：`git log -1 --format=%H -- docs/hs-proto-v1-freeze.txt` |
| 更新规则 | 语义变化时必须显式解冻：`--write` 重新生成、在本表里升版本号（HS-Proto v1.1、v2.0……）、并在报告里写明改了什么、为什么、对 `hs_proto_no` 的含义有什么影响。偷偷改依赖会被 `--check` 拦住 |

冻结的核心定义（HS83 的域定义及其直接依赖）：

| 常量 | 作用 |
| --- | --- |
| `HSProto.ProtoExec` | 执行域 |
| `HSProto.ProtoRecv` | 接收方族 |
| `HSSpec.SpecSends` | 字节层规范发送方 |
| `ReqFwd.be_spec`、`Exec.spec` | 接收方族由哪个解析函数给出（HS-F38） |
| `HSCons.CStep`、`HSCons.CReach` | 执行语义与可达性 |
| `HSCons.cexec`、`HSCons.cpi`、`HSCons.cobs` | 执行与 SD 观察映射 |
| `HSMain.HSNo` | 结论「NO」的形状 |

冻结的范围与它的界线（如实记下）：

- **按含义冻结，不按证明冻结。** 清单记的是 `Print`（`Set Printing All`）与 `Check` 的输出，不含证明脚本。重写证明不触发失败，改定义或改陈述会触发。
- **HS 内部跟到底。** 核心定义提到的每个 `HS*` 常量都被传递地展开并冻结。
- **HS 之外按一层锚定。** 出现在这些文本里的非 HS 项目常量（`Exec.exec_fuel`、`Spec.Profile`、`Grammar.*`、`SDTrans.HopSI`、`SDGenericH1.h1_w`／`h1_r`、`INVCore.Reach` 等 63 条）只冻结它们自己的打印文本，不再往下跟；再往下的依赖由基线提交锁定。所以这份清单能挡住「改了域的定义或它一层之内的依赖」，挡不住「只改了第二层以下的内部常量而上层文本不变」——SD 1.0 自己的 `sd-freeze.py --check` 覆盖 SD 一侧，`Grammar`／`Spec`／`Exec` 一侧仍以基线提交为准（HS-O6、HS-O16）。
- **这不是对 RFC 的冻结**，只是对形式化定义的冻结。

## 13. 每轮必答的四个问题

1. **本轮实际证明了哪一项 HTTP 标准安全性质？** 在不含任何安全条件的冻结协议执行域上（发送方规范、接收方属于形式化 RFC 接收方族、H1-v8 执行语义），每一跳的观察都保持 SD 1.0 的结构完整性与读方互斥性（`hs_proto_no`、`hs_proto_nonvacuous`）。
2. **距离最终 YES/NO 还剩哪些具体义务？** 第 8 节的表（含本轮新增的 HS-O16）。就**冻结域**而言其中没有欠下的安全条件；但域扩大之后是否需要附加安全条件，本身是第 9.1 节第二、三行的待证命题。
3. **本轮是否发现 HTTP 形式化语义或 SD 1.0 需要修订？** 都不需要修订，一个字节都没有改。一点记录：此前几轮把尚未证明的条件写进域定义，容易让人误以为原始命题已经成立；本轮把域定义与安全条件分开之后，这个风险消失了。
4. **本轮证明识别出了哪些能够被候选理论直接使用的协议语义事实？**
   - 形式化 RFC 接收方族的成员资格足以推出 H1-v8 的两条分帧前提（`proto_framing`）。
   - 执行模型本身不蕴含安全性：同一模型里换一个违反分帧义务的分帧函数就能到达不安全观察（`proto_model_permits_violation`、`be_half_not_boundary`）。
   - 安全结论对容错开关的组合是一致的（除 `ws_colon` 外全部自由）。

## 14. 复现

```sh
nix develop --command dune build theories/HSProto.vo
nix develop --command bash scripts/check-hs.sh
nix develop --command python3 scripts/hs-freeze.py --check
```

`scripts/check-hs.sh` 检查四件事：十个 HS 文件不含 `Admitted` 与公理声明、导入白名单、每条结果 `Print Assumptions` 为空，以及 HS-Proto v1.0 的冻结清单未变（最后一条就是上面第三行那个命令）。

## 15. 本轮整改（HS-F38–F41）

| 编号 | 要求 | 本轮改动 |
| --- | --- | --- |
| HS-F38（P0） | 纠正解析算法与协议域的依赖声明 | 第 2 节的表与其后一段：删掉「解析算法不进入域定义、只用来说明族非空」的说法，改为如实登记 `ProtoRecv` 由 `ReqFwd.be_spec q`（对 `Exec.spec q` 的投影）定义接收方族，安全定理量化该族全部成员，与规范关系的覆盖与等价程度未核查，新增开放义务 HS-O16（第 8 节），并列为 HS-IV-B 的首要任务；README 与入口文档同步；`hs_proto_no` 未改 |
| HS-F39（P0） | 纠正 HS91 的逻辑推论 | 第 11.2 节：写明 `RfcFramesOn ⟹ BoundaryOn`（`frames_on_iff`）成立、`RfcFramesOn ⟹ RestStable` 没有，删除「因此立即满足 H1-v8 的全部前提」，并说明把 `RfcFramesOn` 当作准入条件会重新把局部边界正确性写进域定义；换上评审给出的 HS91–HS100 |
| HS-F40（P0） | 区分两种无附加条件的声明 | 新增第 9.1 节的三行登记（冻结域已证明／扩大后待证明／不安全时的附加条件待研究）；第 0.5 节、第 8 节结尾、第 11.1 节与第 13 节的相应表述全部改为限定在冻结域上；README 与入口文档同步 |
| HS-F41（P1） | 真正冻结 `ProtoExec` 的定义依赖 | 新增第 12 节的冻结登记，以及 `scripts/hs-freeze.py` 与 [`hs-proto-v1-freeze.txt`](hs-proto-v1-freeze.txt)（版本标识 HS-Proto v1.0、11 条核心定义、10 条陈述、63 条锚点、149 段带哈希的文本），`--check` 接进 `scripts/check-hs.sh`；复用 SD 1.0 的机制，没有新建治理体系 |
