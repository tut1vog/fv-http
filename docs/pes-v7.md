# PES-III-C1：协议转换 Profile 到 ES 合同的迁移（PES61–PES70，PES-F08、PES-F09）

本阶段把 Profile 3.0 的协议转换组件（编码器、解码器、完整缓冲翻译器，P3-III-C1 的 `theories/P3Codec.v`）接到 `ESE2E.E2EContracts` 的字段上。编解码器 Profile、同步关系与组件合同由 P3-III-C1 定义，本阶段只引用它们，不重新设计底层 HTTP 编解码语义。

新增文件：`theories/PESCodec.v`（PES61–PES64、PES68 的编解码部分）、`theories/PESCross.v`（PES65、PES67）、`theories/PESTrans.v`（PES66）、`theories/PESMigrate.v`（PES69），合计 34 条定理与引理，全部闭合。没有修改任何冻结定义（Profile v1/v2、ES v1.0 及 ES-FINAL 的策略、SD v1.0、INV v1.0、IL v1.0），也没有新增 ES 合同字段。

**本轮主要结论。** `c_sy_init` 与 `c_sy_step` 两项可以由**互不提及对方**的编码器、解码器组件合同完整推出，条件是编码器合同覆盖全部字段列表（`PESCodec.pes63`、`PESCodec.pes64`）。如果合法性谓词只覆盖部分输入，组件合同可以都成立而原合同不成立（`PESCodec.pes64_domain`），剩下的部分是额外的适用域义务。`c_info` 被分解为客户端判定 Profile 的投影、对共同规范的正确性与全性（DECOMPOSED，仍是对客户端的假设）；`c_ctx` 被分解为两个局部合同与一个独立的跨组件意图合同（DECOMPOSED，`PESCross.pes67_ctx_cross` 说明两个局部合同不够）；`c_hv` 只得到等价改写（EQUIVALENT）。这三项不计为假设的消除（PES-F08）。在此基础上，`PESMigrate.pes69_final` 由组件合同、Profile 前提和其余 7 项原样保留的 ES 字段恢复 `ESFinal.es_final` 的全部四项结论。完整缓冲翻译器 Profile 与 ES 完整缓冲路径之间只建立了输入消息层与抽象请求层的单向对应；接受与拒绝行为不一致（ES 会派发翻译器 Profile 拒绝的请求，`PESTrans.pes66_gap`），输出序列没有对应（PES-F09）。

## PES61：16 项合同字段与 P3 对象的关系（重新审计）

PES-I（[`pes-v1.md`](pes-v1.md) 的 PES06 表）按归属把 16 项字段分成 PROFILE、COMPOSITION、EXECUTION、ENVIRONMENT、MIXED、UNKNOWN。从那以后，P3 线建立了 `P3Core.SP`（带状态的组件）、`P3Compose.seq`（顺序组合）、`P3Refine` 的观察精化，以及 P3-III-B 的系统精化定理 `P3System.system_refines`、P3-III-C1 的编解码与翻译器对象（`P3Codec`）。下表按现在的 P3 对象重新审计每个字段：哪一个 P3 对象可以表达它，需要几个组件，是否涉及跨组件的一致性。

| # | 字段 | PES06 分类 | 涉及的组件 | 可表达它的 P3 对象 | 跨组件一致性 | 本轮状态 |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | `c_sy_init` | COMPOSITION | 代理编码器 × 客户端解码器 | 两个 `SP` 的初始状态（`EncP`、`DecP`）之间的关系 `Sy` | 是（两端初始状态） | `SyncOn` 的第一项（PES61）；由两个局部初始事实推出（PES63） |
| 2 | `c_sy_step` | COMPOSITION | 同上 | `P3Codec.SyncOn`；组件合同 `EncContract`、`DecContract` | 是（两端状态同步） | 与 `SyncOn` 等价（PES61）；由组件合同推出（PES64，合法性取全集时） |
| 3 | `c_info` | ENVIRONMENT | 客户端 | 单个 `SP` 的无状态判定（`P3Core.of_rel`） | 否（但要求客户端与 ES 的 `info_st` 一致） | 由客户端判定 Profile 对共同规范的正确性推出（PES65）；客户端仍是环境 |
| 4 | `c_faithful` | MIXED | 后端读取器 × 代理写出语言 | `PESState.SContract` + `CompatB` | 是（`CompatB`） | 条件已证（`PESH1.pes_faithful`；有状态版本 `PESObs.pes58`） |
| 5 | `c_stable` | PROFILE | 后端读取器 | Profile v1 `WellFormed` | 否 | 已证（`PESH1.pes_stable`） |
| 6 | `c_online` | COMPOSITION | 后端响应写出 × 代理响应读取 | 两个 `SP` 的顺序组合（响应方向） | 是 | 未建立：P3 尚无响应方向组件；本轮不处理 |
| 7 | `c_ctx` | COMPOSITION | 代理派发 × 后端读取 | 两个组件在同一请求上的上下文投影 | 是（`qctx`、`lctx` 来自不同组件） | 由两个局部合同加独立的跨组件意图合同推出（PES67） |
| 8 | `c_mono` | UNKNOWN | 代理流式翻译 | 增量 `SP`（`P3Inc`） | 否 | 属于 III-C2（流式翻译），本轮不处理 |
| 9 | `c_prefix` | UNKNOWN | 代理流式翻译 | 同上 | 否 | 同上 |
| 10 | `c_fin` | UNKNOWN | 代理最终验证 | 同上 | 否 | 同上 |
| 11 | `c_iv` | UNKNOWN | 代理增量验证 | 同上（依赖已收前缀） | 否 | 同上 |
| 12 | `c_lim` | EXECUTION | 代理扣留策略 | 不是组件行为，是执行策略参数 | 否 | 按 PES57 登记为执行策略假设，不从 Profile 推出 |
| 13 | `c_faith` | MIXED | 后端读取器 × 代理翻译输出 | `SContract` + `CompatB` + 翻译输出落在 `L` 中 | 是 | 条件已证（`PESH1.pes_faith`） |
| 14 | `c_stab` | PROFILE | 后端读取器 | Profile v1 `WellFormed` | 否 | 已证（`PESH1.pes_stab`） |
| 15 | `c_ef` | UNKNOWN | 后端提前响应 | 响应方向 `SP` | 否 | 未建立：P3 尚无响应方向组件 |
| 16 | `c_hv` | COMPOSITION | 代理流式前端 × 代理 HTTP/2 接收 | 同一实现的两个子模型（首部验证与 ES240 方法提取）之间的一致性 | 是（同一组件的两个层次） | 等价于前端验证器对首部解析的精化（PES67） |

审计结论：

- 本轮重点的五项中，`c_sy_init`、`c_sy_step` 是两个转换组件之间的状态同步，可以直接写成 P3 顺序组合上的不变量（下文 `pes61_sy_seq`）。`c_info` 是对系统外客户端的假设。`c_ctx` 是跨组件的一致性条件，单个组件的 Profile 不能推出它，需要一个独立的组合合同（PES67）。`c_hv` 是同一组件两个子模型之间的一致性，可以写成该组件内部的精化合同。这与“不预设五项都可以完全由 Profile 推出”的要求一致。
- `c_mono`、`c_prefix`、`c_fin`、`c_iv` 属于流式翻译，归 III-C2；`c_online`、`c_ef` 需要响应方向的组件，P3 目前没有；`c_lim` 是执行策略参数。
- 状态：没有字段的分类需要从 PES06 改判为“定义错误”。`c_sy_step` 从“需要有状态的两端描述”变成“已能在 P3 中表达”，并由 PES64 从组件合同推出。

### PES61 的形式化部分：编解码同步就是 P3 的 `SyncOn`

P3-III-C1 的 `SyncOn enc dec en0 d0 Ok Sy` 是：`Sy en0 d0`，并且对 `Ok` 中的每个 `f`，`Sy e d ⇒ ∃ d', dec d (snd (enc e f)) = Some (d', f) ∧ Sy (fst (enc e f)) d'`。`Tt` 是接受全部字段列表的合法性谓词。

| 结论 | 内容 | 方向 |
| --- | --- | --- |
| `PESCodec.pes61_sy_seq` | `c_sy_init ∧ c_sy_step`（按 `E2EContracts` 的原样陈述）⟺ `SyncOn … Tt Sy` | 等价 |
| `PESCodec.pes61_echo` | `SyncOn … Tt Sy` ⇒ `seq (EncP enc en0 Tt) (DecP dec d0)` 在每个有限输入序列上回显输入（经 `P3Codec.codec_complete`） | 单向（充分条件） |
| `PESCodec.pes61_http` | 已有 HTTP 编解码实例（`ESXSyncWitness`，一项动态表）满足 `SyncOn`，组合对象回显每个有限输入序列 | 实例 |

精化陈述 `DecodeProfile ∘ EncodeProfile ⊑ Identity` 由 P3-III-C1 的 `codec_identity`、`codec_eq` 给出；本节只把它与 ES 的两个字段对上。

## PES62：编解码器 Profile 到 ES 参数的投影

ES 的编解码参数是函数：`enc : Ex → list field → Ex × bytes`、`dec : D → bytes → option (D × list field)`，初始状态 `en0`、`d0`。P3 的组件是关系（`SP`）。

**规范 Profile。** P3-III-C1 的 `EncP enc en0 Ok` 的状态是 `Ex`，初始状态恰为 `en0`，迁移是 `Ok fs ∧ enc e fs = (e', b)`；`DecP dec d0` 类似。

**投影。** `ProjEnc P enc en0`：存在抽象 `a : sp_st P → Ex`，把 `P` 的每个初始状态映到 `en0`，把 `P` 的每一步 `s --fs/b--> s'` 映到 `enc (a s) fs = (a s', b)`。`ProjDec` 同理。这是“Profile 的每个行为都是 ES 参数的行为”（可靠性方向），抽象 `a` 不要求唯一。

| 结论 | 内容 | 方向 |
| --- | --- | --- |
| `PESCodec.pes62_enc_canon`、`PESCodec.pes62_dec_canon` | 规范 Profile 投影到它的 ES 参数 | 实例 |
| `PESCodec.pes62_enc_sobs` | `ProjEnc P enc en0` 时，`P` 的每个有限观察 `(xs, bs)` 满足 `bs = encs enc en0 xs` | 单向（可靠性） |
| `PESCodec.pes62_dec_sobs` | `ProjDec P dec d0` 时，`P` 的每个有限观察 `(bs, xs)` 满足 `decs dec d0 bs = Some xs` | 单向（可靠性） |
| `PESCodec.pes62_vacuous` | 没有任何迁移的 Profile 投影到每个编码器 | 边界（投影不给出全性） |
| `PESCodec.pes62_nondet` | 同一状态、同一输入下可以给出两种不同编码的 Profile 不投影到任何编码器 | 边界（投影要求函数性） |

投影的边界决定了 PES63/PES64 的做法：

1. 投影只给出可靠性。`c_sy_step` 要求解码**成功**，这是全性方向；`pes62_vacuous` 说明仅有投影推不出它。所以 PES64 不走投影，而用 P3-III-C1 的组件合同（`EncContract` 给出编码器输出在共同语义下可解释，`DecContract` 给出解码器在可解释的字节上一定成功）。
2. 函数性。ES 的 `enc` 是函数，所以编码器 Profile 必须在每个状态、每个输入上至多有一种输出（`pes62_nondet`）。实际编码器可以有选择（例如是否加入动态表）；把选择放进状态或输入而不是非确定迁移，是 PES-O26。
3. 不预设投影可以从观察恢复：`a` 可以不唯一。这与 PES-III-B 的 `pes56_nonunique` 一致。

## PES63：初始状态合同 `c_sy_init`

P3-III-C1 的组件合同把每一端分别对照一个共同参考语义：表内容类型 `T`、按表解释字节的 `interp`、按字段块更新表的 `upd`，以及两端各自的状态抽象 `ae : Ex → T`、`ad : D → T`（`P3Codec.EncContract`、`P3Codec.DecContract`）。同步关系取 `Sy := SyAbs ae ad`，即 `ae e = ad d`。

P3 的 `InitAgree`（`ae en0 = ad d0`）同时提到两端。PES63 把它拆成两个局部事实：编码器从参考初始表开始（`EncInit`：`ae en0 = t0`），解码器也从参考初始表开始（`DecInit`：`ad d0 = t0`）。

| 结论 | 内容 | 方向 |
| --- | --- | --- |
| `PESCodec.pes63` | `EncInit ∧ DecInit ⇒ SyAbs ae ad en0 d0`，即 `c_sy_init` | 单向（充分条件） |
| `PESCodec.pes63_agree` | `EncInit ∧ DecInit ⇒ InitAgree` | 单向 |

**证据来源。** 初始状态证据是两条局部陈述：每一端的初始状态在其抽象下等于参考初始表 `t0`。`t0` 是共同规范的一部分（HTTP/2 中对应 HPACK 的空动态表）。`P3Codec.sync_init_needed` 说明这一前提不能去掉：解码器初始状态不同步时恒等关系失败。

## PES64：单步正确性 `c_sy_step`

| 结论 | 内容 | 方向 |
| --- | --- | --- |
| `PESCodec.pes64_on` | `EncContract enc Ok … ∧ DecContract … ⇒` 对 `Ok` 中的 `fs`，`SyAbs e d ⇒ ∃ d', dec d (snd (enc e fs)) = Some (d', fs) ∧ SyAbs (fst (enc e fs)) d'` | 单向；不用初始状态 |
| `PESCodec.pes64` | 编码器合同的合法性取全集时，得到 ES 原合同（对所有 `list field` 量化） | 单向 |
| `PESCodec.pes64_fields` | 两个组件合同与两个初始事实 ⇒ `c_sy_init ∧ c_sy_step`，并且 `seq EncP DecP` 与恒等对象迹等价（经 `P3Codec.codec_eq`） | 单向 |
| `PESCodec.pes64_domain` | 合法性只含空字段块时，两个组件合同与两个初始事实都成立，但原合同在 `[f1]` 上失败 | 反例 |
| `PESCodec.pes64_http` | 已有 HTTP 编解码实例（`ESXSyncWitness`）由 P3 的 `witness_components` 推出两项原合同，且 `SyAbs id id` 就是 `hsy` | 实例 |

**量化范围。** ES 合同对所有 `list field` 量化。只有编码器合同的合法性谓词覆盖全部字段列表时，PES64 才完整消解原合同。合法性为真子集时，`pes64_on` 只给出受限的版本，“编码器只收到合法输入”成为额外的适用域义务，需要从上游（HTTP/2 接收方对字段块的验证）另外证明。本轮没有证明这条义务，所以在这种情况下不宣称原合同已被消解。

**单步、后继同步与序列。** `pes64_on` 同时给出单步消息保持（解码结果等于原字段块）与后继状态同步（`SyAbs` 保持）。有限消息序列上的归纳由 P3 的 `codec_complete`、`sync_reach` 给出：从同步的初始状态出发，组合对象回显每个合法序列，所有可达状态都同步（`pes61_echo`、`pes64_fields`）。

**组件独立性。** `EncContract` 只提到编码器与共同语义，`DecContract` 只提到解码器与共同语义，两者互不提及。同步关系 `SyAbs` 是推出来的，没有作为前提。这正是用户要求的“从独立建立的 Profile 组件性质推出 ES 合同”。P3 的 `codec_not_product` 说明这种同步不能从状态乘积关系上的逐步模拟得到，所以不能直接用 `system_refines` 代替本节的推导。

## PES65：信息判定 `c_info`

`info` 是客户端对中间响应的判定（执行的参数），`info_st` 是共同参考判定（`ESMsgFrame.info_st`，由 `H2Resp.informational` 定义）。

| 结论 | 内容 | 方向 |
| --- | --- | --- |
| `PESCross.pes65_info` | 客户端判定 Profile 投影到 `info`（每一步输出 `info fs`）、对共同规范正确（每一步输出 `info_st fs`）、并在某个状态上全 ⇒ `c_info` | 单向 |
| `PESCross.pes65_info_total` | 没有迁移的判定 Profile 投影到任意判定并且“正确”，但 `c_info` 不成立 | 反例（全性不能去掉） |

**归属。** `c_info` 是客户端组件对共同规范的正确性，不是跨组件一致性：它只涉及客户端一个组件与参考判定。它仍然是对系统外客户端的假设（PES06 的 ENVIRONMENT 分类不变），因为客户端不在被验证的系统之内。

## PES66：完整缓冲翻译器的执行对应

P3-III-C1 的翻译器 `P3Codec.TransP p t` 读入一个完整 HTTP/2 消息（首部、DATA、尾部），当 `H2Msg.accept` 接受得到请求 `q` 且 `h1_ok t q` 时输出 `Some (serialize t q)`，否则输出本地拒绝 `None`。ES 的完整缓冲路径（`ESXHttp`）在执行 `J` 上派发请求。

| 结论 | 内容 | 方向 |
| --- | --- | --- |
| `PESTrans.pes66` | 可达执行的每个派发 `(g1, r)` 都来自一条消息 `m` 和请求 `q`：`r = h1_req t q`，`H2Msg.accept` 在 `m` 上得到 `q`，并且 `TransP` 在 `m` 上的一步观察是 `if h1_ok t q then Some (serialize t q) else None` | 单向（输入、请求层对应） |
| `PESTrans.pes66_pos` | 非空正实例：`H2Trans` 的基线 GET 被接受、`h1_ok` 成立、`TransP` 输出它的 HTTP/1.1 渲染 | 实例 |
| `PESTrans.pes66_gap` | 已有两请求执行（`ESXWitness`）派发了 `qp` 的降级请求，而在它的来源消息上 `TransP` 拒绝（`h1_ok t_base qp = false`） | 差异见证 |

**输入、输出与状态的对应。** 输入：`TransP` 的输入就是 ES 接受的消息（首部、单个 DATA 块、尾部）。请求：ES 派发的请求是 `TransP` 渲染的那个请求 `h1_req t q`。状态：两者都没有跨消息状态（`TransP` 是 `of_rel`，ES 的翻译是逐消息的函数）。输出字节：**不对应**。ES 后端读到的字节由转发器写出（`fwdx`、`qw_bytes`），不是 `serialize t q`。

**模型差异。** ES 派发 `h1_req t q` 时不检查 `h1_ok t q`，而翻译器 Profile 在 `h1_ok` 失败时拒绝。`pes66_gap` 在已有执行上给出这样的派发，因此翻译器 Profile 不是 ES 完整缓冲路径的投影。这是两个模型之间的差异，不是 ES 安全结论的反例：ES350 的结论陈述在 ES 自己的写出（`fwdx`）上，不依赖 `serialize`。

**四层对应（PES-F09）。** `pes66` 不是翻译器精化，`pes66_gap` 不是安全反例。下表把对应关系拆成四层：

| 层次 | 内容 | 已有定理 | 附加前提 | 状态 |
| --- | --- | --- | --- | --- |
| 输入消息对应 | ES 派发的每个请求都来自一条被接受的消息 `m`，`TransP` 的输入就是 `(mhead m, [mbody m], mtrail m)` | `PESTrans.pes66` | 执行可达；`minfo m = []` | 已证（单向：ES → `TransP`） |
| 抽象请求对应 | ES 派发的请求是 `h1_req t q`，`q` 是 `H2Msg.accept` 在 `m` 上的结果，也就是 `TransP` 渲染的请求 | `PESTrans.pes66` | 同上 | 已证（单向） |
| 接受与拒绝行为对应 | ES 派发 ⇒ `TransP` 输出渲染，这一方向**不成立**：`TransP` 还要求 `h1_ok t q` | `PESTrans.pes66_gap`（反方向的差异见证）、`PESTrans.pes66_pos`（`TransP` 接受的正实例） | — | 不对应；`TransP` 接受 ⇒ ES 派发也没有证明 |
| 输出序列对应 | ES 后端读到的字节由转发器 `fwdx` 与 `qw_bytes` 写出，`TransP` 输出 `serialize t q` | 无 | — | 未建立；开放（PES-O28） |

因此不能宣称 `ESBufferedExecution ⊑ TransP`。已建立的是前两层的单向对应；第三层已知不一致；第四层没有对应。这是模型对应范围的差异：ES350 的安全结论陈述在 ES 自己的写出上，不依赖 `TransP`，所以这一差异没有给出 SD 安全性质的违反，也不是具体软件的实现证据。对 F001 的补充评价：翻译器行为的表达能力已建立；输入与请求层对应 CONDITIONAL；完整翻译行为对应没有一般结论；具体实现版本对应 EVIDENCE_GAP；不需要重新打开 ES。

**翻译正确性与下游兼容性分开。** `P3Codec.trans_trspec` 是翻译器自身的行为正确性（输出要么拒绝，要么是被接受请求的渲染）；`P3Codec.trans_sem` 是下游读取器兼容性（以数据计算 content-length 时，每个 HTTP/1.1 profile 都把渲染读成降级请求），它需要 `tp_body t = BfClFromData`。二者都是关于 `TransP` 的字节；由于输出字节不对应，它们不迁移到 ES 路径的写出上。把 `TransP` 接入 ES 路径需要新的义务（PES-O28）。本轮不处理流式翻译。

## PES67：上下文与方法提取 `c_ctx`、`c_hv`

| 结论 | 内容 | 方向 |
| --- | --- | --- |
| `PESCross.pes67_ctx` | 派发方的局部合同（`lctx` 是其消息所载意图的上下文）、读取方的局部合同（`qctx` 同理）与跨组件意图合同 `XIntent`（沿 `Rv`，读到的可解释且与派发的意图在上下文观察下等价）⇒ `c_ctx`；经 `ESTermRFC.hcx_of_ieq` | 单向 |
| `PESCross.pes67_ctx_cross` | 两个局部合同都成立、`Rv` 恒真、上下文仍不同 | 反例（跨组件合同不能去掉） |
| `PESCross.pes67_hv` | `c_hv` ⟺ `HvRefines`：每个通过首部验证的字段列表都被 ES240 的 `req_head` 解析成方法为 `hm h` 的请求 | 等价 |
| `PESCross.pes67_hv_not_local` | 接受一切的验证器（全、确定、无状态）在空字段列表上违反 `c_hv` | 反例 |

**判断。** `c_ctx` 不能由组件语义单独推出：它需要一个独立的跨组件合同（意图等价），这与 IP 的 `hcx_of_ieq` 一致。已有 HTTP 实例由 `ESTermRFC.ht_hcx_ip` 给出。`c_hv` 是同一组件（代理的 HTTP/2 前端）两个子模型之间的精化关系：流式首部验证在方法观察上精化 ES240 的首部解析。它可以作为该组件的一项内部合同陈述，但不是任何单个子模型的性质（`pes67_hv_not_local`）。已有实例是 `ESXStreamWitness.hvc2`。

## PES68：合同在精化下的保持

| 精化方式 | 编解码合同（`c_sy_init`、`c_sy_step`） | `c_info` | `c_ctx` | `c_hv` |
| --- | --- | --- | --- | --- |
| `KTrace`（轨迹包含） | 可靠性投影保持（`PESCodec.pes68_dec_trace`、`PESCodec.pes68_enc_trace`）；回显不保持（`PESCodec.pes68_echo_lost`） | 判定正确性对实现的观察保持；全性不保持（同 `pes65_info_total` 的机制） | 不适用：跨组件合同，不是单组件精化的对象 | 对验证器的轨迹包含保持“通过验证 ⇒ 解析一致”的可靠性方向，不保持验证器接受的范围 |
| `KStep`（逐步模拟） | 同上：死解码器逐步模拟任何参考解码器，回显仍失败（`pes68_echo_lost`） | 同上 | 不适用 | 同上 |
| `KBy R`（放宽输出关系） | 只有 `R ⊆ =` 时保持往返等式；一般的 `R` 只给出相关输出，不给出 `dec … = Some (d', fs)` 中的等式。没有形式化 | 同左 | 不适用 | 同左 |
| `SImplContract`（完整行为精化，带 `FStable`、`PFStable`） | 是 HTTP/1.1 读取器的契约，不适用于编解码器对象 | 不适用 | 不适用 | 不适用 |
| `SImplPContract`（前缀行为精化） | 同上 | 不适用 | 不适用 | 不适用 |

分类：已证明的是可靠性方向在 `KTrace`、`KStep` 下保持；已有反例的是回显（因此 `c_sy_step`）在两种精化下都不保持；`KBy` 的条件与 `SImplContract`、`SImplPContract` 的适用性只做了审计，属于开放问题（PES-O29）。结论是：精化保持组件“可能做什么”，不保持“必须做什么”；`c_sy_step` 与 `c_info` 都含全性，所以需要在实现上单独建立全性证据。

## PES69：统一合同迁移定理

`PESMigrate.pes69`：

```
ProfileContracts            PContract I b ∧ CompatB b L ∧ tw 的两条前提（pes06_contracts 的 Profile 部分）
∧ CodecContracts            EncContract enc Tt … ∧ DecContract … ∧ EncInit ∧ DecInit（P3-III-C1 组件合同）
∧ InfoContracts             ProjInfo ∧ InfoCorrect ∧ TotalAt（客户端判定 Profile）
∧ CtxContracts              LCtxD ∧ LCtxR ∧ XIntent（两个局部合同 + 跨组件意图合同）
∧ HvContract                HvRefines（前端两个子模型）
∧ RemainingES               c_online、c_mono、c_prefix、c_fin、c_iv、c_lim、c_ef 原样
⇒ E2EContracts（Sy := SyAbs ae ad）
```

`PESMigrate.pes69_final` 随后给出 `ESFinal.es_final` 的全部四项结论：两条路径的端到端安全，以及两条路径上每个流至多一次有效最终交付。没有省略至多一次交付的结论。

满足的要求：前提中没有把 ES 字段改名放入 P3 合同（编解码、判定、方法三组是组件合同，上下文一组有一项是显式的跨组件合同）；ES-FINAL 的定义没有改动；有状态读取器的一般迁移没有进行（读取器仍是 `impl_mr I`，PES-O23 不变）。剩余的独立前提是 `RemainingES` 的 7 项与 `XIntent`。

## PES70：16 项合同的来源矩阵

`derivation_kind`（PES-F08）：DERIVED = 从独立的组件性质推出；DECOMPOSED = 分解为多个局部义务与组合义务（其中仍有假设）；EQUIVALENT = 与一个新的条件逻辑等价（改写，不消除假设）；ASSUMED = 保留原始假设；POLICY = 执行模型中的策略选择。

`evidence_level`：M = 机器证明的一般推导；M-inst = 机器证明的已有实例；A = 仍是假设。

重新分类的三项（PES-F08）：
- `c_info`：DECOMPOSED。`pes65_info` 把它分解为三项：判定 Profile 投影到客户端的 `info`、该 Profile 对共同规范 `info_st` 正确、在某个状态上全。客户端在系统之外，这三项仍是对客户端的假设，只是更细的形式；不计为假设的消除。
- `c_ctx`：DECOMPOSED。分解为两个局部解释合同与一个跨组件意图合同 `XIntent`；`XIntent` 是新的独立假设（PES-O27）。
- `c_hv`：EQUIVALENT。`pes67_hv` 是等价改写：`HvRefines` 与原字段逻辑等价，没有从更弱的组件性质推出它。

| contract_field | semantic_owner | source_profile | derivation_theorem | derivation_kind | additional_assumptions | refinement_preservation | status | evidence_level |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `c_sy_init` | 编码器 + 解码器（各自对共同语义） | `P3Codec.EncP`、`P3Codec.DecP`、`SyAbs` | `PESCodec.pes63` | DERIVED | 共同参考初始表 `t0` | 初始事实是状态性质，不由观察精化决定 | 由组件合同推出 | M；实例 M-inst（`pes64_http`） |
| `c_sy_step` | 编码器 + 解码器 | `P3Codec.EncContract`、`P3Codec.DecContract` | `PESCodec.pes64`、`PESCodec.pes64_fields` | DERIVED | 编码器合同覆盖全部字段列表；否则适用域义务（`pes64_domain`）；真子集合法域时 ES 响应成帧层由 `PESDomain.pes74_components` 得到，ES350 层仍需全称合同（PES-O30，PES80 更新） | `KTrace`、`KStep` 不保持（`pes68_echo_lost`） | 由组件合同推出（全集合法性时） | M；实例 M-inst |
| `c_info` | 客户端（对共同规范） | 判定 Profile `Pi` | `PESCross.pes65_info` | DECOMPOSED | 投影、正确性、一个全状态 | 可靠性保持，全性不保持 | 分解为三项客户端假设；客户端仍是环境 | M（条件）；客户端行为 A |
| `c_faithful` | 后端读取器 × 写出语言 | Profile v1 `PContract` + `CompatB` | `PESH1.pes_faithful`（有状态：`PESObs.pes58`） | DERIVED | `CompatB b L` | — | 条件推出（PES-I） | M |
| `c_stable` | 后端读取器 | Profile v1 `WellFormed` | `PESH1.pes_stable` | DERIVED | — | — | 推出 | M |
| `c_online` | 后端响应写出 × 代理响应读取 | 无（P3 没有响应方向组件） | — | ASSUMED | — | — | 保留为 ES 字段 | M-inst（`ESBytesRFC.rfc_online`） |
| `c_ctx` | 派发方 × 读取方 | 两个局部解释合同 + `XIntent` | `PESCross.pes67_ctx` | DECOMPOSED | 跨组件意图合同 `XIntent` | 不适用 | 分解为局部合同 + 独立组合合同 | M（条件）；实例 M-inst（`ESTermRFC.ht_hcx_ip`） |
| `c_mono` | 代理流式翻译 | 无（III-C2） | — | ASSUMED | — | — | 保留 | M-inst（`ESStreamLifeH2.contract2`） |
| `c_prefix` | 代理流式翻译 | 无（III-C2） | — | ASSUMED | — | — | 保留 | M-inst |
| `c_fin` | 代理最终验证 | 无（III-C2） | — | ASSUMED | — | — | 保留 | M-inst（`ESStreamLifeH2.fin2_ok`） |
| `c_iv` | 代理增量验证 | 无（III-C2） | — | ASSUMED | — | — | 保留 | M-inst（`ESStreamLifeH2.iv2_sound`） |
| `c_lim` | 执行策略 | 不是组件行为 | — | POLICY | — | — | 保留（执行策略假设，PES57） | M-inst（`ESStreamLifeH2.lim2_ok`） |
| `c_faith` | 后端读取器 × 翻译输出 | Profile v1 `PContract` + `CompatB` + `tw` | `PESH1.pes_faith` | DERIVED | 翻译输出落在 `L` 中 | — | 条件推出（PES-I） | M |
| `c_stab` | 后端读取器 | Profile v1 `WellFormed` | `PESH1.pes_stab` | DERIVED | — | — | 推出 | M |
| `c_ef` | 后端提前响应 | 无（P3 没有响应方向组件） | — | ASSUMED | — | — | 保留 | M-inst（`ESStreamRespH2.efc2`） |
| `c_hv` | 代理 HTTP/2 前端（两个子模型） | `HvRefines` | `PESCross.pes67_hv`（等价） | EQUIVALENT | — | 可靠性方向在验证器轨迹包含下保持 | 等价改写为验证器精化条件 | M；实例 M-inst（`ESXStreamWitness.hvc2`） |

计数（PES-F08）：DERIVED 6 项（`c_sy_init`、`c_sy_step`、`c_faithful`、`c_stable`、`c_faith`、`c_stab`；其中 `c_sy_step` 要求编码器合同覆盖全部字段列表，`c_faithful`、`c_faith` 另需组合前提 `CompatB`）；DECOMPOSED 2 项（`c_info`、`c_ctx`）；EQUIVALENT 1 项（`c_hv`）；ASSUMED 6 项（`c_online`、`c_mono`、`c_prefix`、`c_fin`、`c_iv`、`c_ef`）；POLICY 1 项（`c_lim`）。有替代推导或分解路径的是 9 项，但只有 DERIVED 的 6 项是从独立组件性质推出的；DECOMPOSED 与 EQUIVALENT 的 3 项不能计为独立信任假设的消除。所有结论都是模型中的推导；“实现满足这些组件合同”仍需要实现证据，本轮没有提供（真实 HPACK、QPACK 实现是否满足编解码组件合同属于 EVIDENCE_GAP）。

## 充分、必要与等价

- 等价：`pes61_sy_seq`（ES 的两个编解码字段 ⟺ `SyncOn` 取全集合法性）、`pes67_hv`。
- 充分（单向）：`pes63`、`pes64`、`pes64_on`、`pes64_fields`、`pes65_info`、`pes67_ctx`、`pes69`、`pes69_final`、`pes66`、`pes62_enc_sobs`、`pes62_dec_sobs`、`pes68_dec_trace`、`pes68_enc_trace`。
- 反例与边界：`pes64_domain`、`pes65_info_total`、`pes67_ctx_cross`、`pes67_hv_not_local`、`pes68_echo_lost`、`pes62_vacuous`、`pes62_nondet`、`pes66_gap`（模型差异，不是安全反例）。
- 没有证明必要性：PES63/PES64 的组件合同不是推出原合同的必要条件；其他组件分解也可能给出同样的字段。

## 未决义务

| 编号 | 内容 | 状态 |
| --- | --- | --- |
| PES-O25 | 编解码组件合同在合法性为真子集时的适用域义务：证明编码器只收到合法字段块（来自 HTTP/2 接收方的验证） | OPEN |
| PES-O26 | 编码器 Profile 的选择（非确定）如何投影到 ES 的函数参数（`pes62_nondet` 的边界） | OPEN |
| PES-O27 | `XIntent` 的来源：由 IP 的意图保持结论在 ES 执行上给出（现有实例 `ESTermRFC.ht_hcx_ip`） | OPEN |
| PES-O28 | 翻译器 Profile 与 ES 完整缓冲路径的字节层对应：ES 写出由转发器给出，不检查 `h1_ok`（`pes66_gap`） | OPEN |
| PES-O29 | `KBy` 放宽输出关系下编解码合同的保持条件 | OPEN |
| PES-O23 | 有状态读取器接入 ES-FINAL 合同记录 | 不变 |
