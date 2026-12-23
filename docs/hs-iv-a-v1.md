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
5. **这不是原始命题的答案**。`ProtoExec` 还不是「形式化 HTTP 协议允许的全部执行」：它没有响应方向、Expect 与提前响应、升级与 CONNECT、关闭与写入竞争；接收方族是否覆盖协议允许的全部接收方（HS-O9）、分帧驱动的消费语义是否覆盖全部合规执行（HS-O15）也都没有证明。**剩下的是覆盖义务，不是安全条件**——这是本轮最值得记录的一点：目前不需要再添加任何安全假设，需要的是把域扩大到协议允许的全部执行。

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
| 解析算法 | `Exec`、`SpRun`、`be_spec` 的算法部分 | 不进入域定义；只用它的**存在性**说明族非空 |
| 执行模型 | `CStep`（写入、交付、物理读取、提交、中止、关闭）与 `Reach` | 进入 `ProtoExec` 的定义，但它是「协议执行怎么发生」的模型，不是安全条件 |
| 安全假设 | `HSExec.PrefixStable`、`HSLife.CommitsComplete`、`HSConn.ClaimsComplete`、`HSConn.ConsumesClaim` | **全部不进入** `ProtoExec`：前两者在 H1-v8 之后不再需要，后两者在该域上是定理 |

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

**注意这张表里没有一条是安全条件**。它们都是「域是否足够大」「形式化是否忠实」两类问题。这与 HS-III-C 的状态相比是实质变化：那时还欠一条独立的消费义务。

## 9. HS89：直接尝试无附加条件的安全定理

`hs_proto_no : HSNo ProtoExec ce_n cobs`，`hs_proto_not_yes` 是否定形式，`hs_proto_nonvacuous` 给出非空见证。证明路径：`proto_in_h1v8`（用 `proto_framing` 解除两条前提）→ `HSCons.hs_h1v8_no`。

**读法**：在冻结的形式化协议域上，答案是 **YES（无走私）**，并且这个 YES **不依赖任何额外安全假设**。原始命题 `∀τ∈𝓔_HTTP, ¬ChainSmuggling(π(τ))` 仍未回答，差的是第 8 节列出的覆盖义务，而不是安全条件。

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
2. **如果不能保证，增加哪些条件可以保证？** 当前**不需要**增加安全条件。第 8 节列出的全部是覆盖义务与形式化忠实性义务。
3. **上述结论是否已经获得形式化证明？** 是：`HSProto.hs_proto_no`，机器检查，无公理，非空（`hs_proto_nonvacuous`）。

### 11.2 下一阶段建议（HS-IV-B／HS-IV-C）

| 编号 | 任务 | 为什么先做这一条 |
| --- | --- | --- |
| HS91 | 把「接收方族覆盖协议允许的全部接收方」（HS-O9）变成可证命题：先确定「协议允许的接收方」的形式化定义（候选：满足 `RfcFramesOn` 的任意 backend） | 这是域扩大的最短路径：如果协议允许的接收方被刻画为「满足分帧义务」，那么 H1-v8 的前提立即满足，域即可扩到全部合规接收方 |
| HS92 | 对该刻画重做 HS89，看安全定理是否仍然无附加条件 | 直接检验上一条 |
| HS93 | 把分帧驱动的消费语义（HS-O15）表述为协议层命题，或给出它不成立时的反面见证 | 这是唯一剩下的建模决定 |
| HS94–HS96 | 执行模型扩展：响应发送事件、连接复用决策、关闭与写入竞争 | HS-O3、HS-O12 的主体 |
| HS97–HS99 | Expect／100-continue、升级与 CONNECT | 剩余生命周期 |
| HS100 | 对扩展后的域重做最终安全命题 | HS-IV-D |

如果 HS91 的刻画成立，H1 的域就可以一次性扩到「满足分帧义务的任意接收方」，这比继续增加抽象条件更接近原始命题。

## 12. 每轮必答的四个问题

1. **本轮实际证明了哪一项 HTTP 标准安全性质？** 在不含任何安全条件的冻结协议执行域上（发送方规范、接收方属于形式化 RFC 接收方族、H1-v8 执行语义），每一跳的观察都保持 SD 1.0 的结构完整性与读方互斥性（`hs_proto_no`、`hs_proto_nonvacuous`）。
2. **距离最终 YES/NO 还剩哪些具体义务？** 第 8 节的表，全部是覆盖义务与形式化忠实性义务，没有安全条件。
3. **本轮是否发现 HTTP 形式化语义或 SD 1.0 需要修订？** 都不需要修订，一个字节都没有改。一点记录：此前几轮把尚未证明的条件写进域定义，容易让人误以为原始命题已经成立；本轮把域定义与安全条件分开之后，这个风险消失了。
4. **本轮证明识别出了哪些能够被候选理论直接使用的协议语义事实？**
   - 形式化 RFC 接收方族的成员资格足以推出 H1-v8 的两条分帧前提（`proto_framing`）。
   - 执行模型本身不蕴含安全性：同一模型里换一个违反分帧义务的分帧函数就能到达不安全观察（`proto_model_permits_violation`、`be_half_not_boundary`）。
   - 安全结论对容错开关的组合是一致的（除 `ws_colon` 外全部自由）。

## 13. 复现

```sh
nix develop --command dune build theories/HSProto.vo
nix develop --command bash scripts/check-hs.sh
```

`scripts/check-hs.sh` 检查三件事：十个 HS 文件不含 `Admitted` 与公理声明、导入白名单、以及每条结果 `Print Assumptions` 为空。
