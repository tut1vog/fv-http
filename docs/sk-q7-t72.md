# SK-Q7-T72 至 T81　HTTP/3 服务器推送的事务身份与条件安全保证

**状态：有条件通过（2027-01-01 评审），本版完成 SK-Q7-F24 至 F26 整改后 E2-A 闭合；第六节按 PR 1140 评审的 SK-Q7-F27 更正了与 SD 2.2 关系的陈述；E2-B（T82–T91）见 [SK-Q7-T82](sk-q7-t82.md)。** 属于 [SK-Q7](research-goals.md#q7)，是 [SK-Q7-E2](research-goals.md#q7e) 的第一部分（E2-A），接续 HTTP/2 推送的 [SK-Q7-T52](sk-q7-t52.md) 与 [SK-Q7-T62](sk-q7-t62.md)。证明在 `theories/SKH3Push.v` 与 `theories/SKH3PushEx.v`，不依赖公理，没有未完成的证明。HF、HF-X、FS 与 SD 2.2 的冻结定义没有改动，传输仍是冻结的 `HFXH3End.CRun`。

**所用判据。** 本文关于推送的结论都使用 **SK 的候选接口**（事务身份 `tx`、登记执行 `QRun`、候选裁决 `QAstray`），不是 SD 2.2 的正式裁决，也不是 FS 的正式合规域。候选接口的名字与 FS-VI-B 对齐：FS 的正式定义（`theories/FSH3Push.v`、`theories/FSH3Push23.v`）沿用这里的 `tx`、`QMake`、`QPut`、`QConn`、`QTake` 与四种时刻解释，正式定义可用后由迁移阶段（E2-C）核对，核对项同 F23（见第九节）。结论已迁移到 SD 2.3 的正式接口，见 [SK-Q7-E2-C](sk-q7-e2-c.md)。

## 一、结论

**HTTP/3 推送的事务身份就是 Push ID。** 父请求集合不进入身份；同一 Push ID 在多个请求流上承诺，仍是同一个推送事务。在这个身份下：

1. **推送内容可以先于承诺到达，也可以先于承诺读到。** 只要客户端在读到承诺帧（含 Push ID）之后才把内容用作该推送的响应，候选来源判定就没有违反。接收、暂存、读取与丢弃本身都不进入判定。
2. **推送响应的创建时机不需要限制**（Q3 的回答）。在以“使用”为准的两种解释（`RUse`、`RTold`）下，固定客户端按流使用、服务器按流登记之后，失步恰好是：用到了客户端自己请求的响应，而它创建于请求开始之前；或者在承诺之前用了推送内容（`SKH3Push.timing_exactly3`）。推送响应何时创建不出现在其中。客户端先读承诺再使用时，第二项消失（`SKH3Push.push_untimed3`）。
3. **HTTP/2 的较晚解释不能直接搬到 HTTP/3。** 候选执行模型允许服务器先发送推送流、后发出承诺。RFC 9114 未发现明确禁止这一顺序的 MUST，完整的规范解释及合规实例仍待核对（F25，F-H3-5）。在候选模型中，按“承诺先于字节发送”（`RSend`）或“先于创建”（`RMake`）判定，这一顺序被判为违反（`SKH3PushEx.data_first_strict`），在 `RUse`、`RTold` 下不是（`SKH3PushEx.data_first_late`）。这说明了候选解释之间的差异，不是正式 RFC 合规行为的直接证据。

**判据与结论的层次（F25）。** 本文的“没有失步”都指候选来源判定：`push_safe3` 证明的是每个前缀都满足 `~ QAstray`。从候选来源判定迁移到完整的 SD 2.3 无失步结论（含边界与 Pending），还需要 FS 提供边界及正式提取的对应。

**时刻解释（用户裁决，2027-01-01）。** `RUse` 为 HTTP/3 推送的候选主解释，用于事务身份与来源判定；`RTold` 保留为客户端知情与使用的更强工程保证；`RSend`、`RMake` 保留为对照；`REver` 拒绝（不允许未来事件追溯修复违反）。这项裁决作为 SK 向 FS-VI-B 的正式意见，SD 2.3 的最终冻结由 FS 统一评估。

| 裁决对象 | 结果 |
| --- | --- |
| `BL-H3/1` 的无条件命题 | **OPEN**，不变 |
| HTTP/3 推送的事务身份 | Push ID；父请求只是关联（`SKH3Push.tx`、`SKH3Push.stands_blind`） |
| 推送响应的创建时机（`RUse`、`RTold`） | 无需限制（`SKH3Push.timing_exactly3`、`SKH3Push.push_untimed3`） |
| 推送响应的创建时机（`RMake`、`RSend`） | 需要服务器额外保证承诺在先，RFC 9114 不给 |
| 带推送的 HTTP/3 连接的条件保证 | 四种解释都成立，每个有限前缀满足 `~ QAstray`（`SKH3Push.push_safe3`）；到 SD 2.3 无失步的迁移待 FS |
| 没有推送的执行 | 执行恢复，候选裁决恢复 `TRMade3.Astray`（`SKH3Push.old_same3`）；这不是 SD 2.2 的完整裁决：SD 2.2 以 `Astray_open` 判定，普通请求的起点不同（第六节，F27） |

## 二、条文审计（T72）

逐条核对了 RFC 9114 §4.6、§5.2、§6.2.2、§7.2.3、§7.2.5、§7.2.7 与 §10.4。

| 条文 | 规定 | 分类 | 在本文的处理 |
| --- | --- | --- | --- |
| §4.6 | 每个推送由服务器分配唯一的 Push ID | Required | 身份 `TPush p` |
| §4.6、§7.2.7 | 客户端发出 MAX_PUSH_ID 之前不能推送；Push ID 不得超过上限 | Required | 不影响身份与归属，未建模，列为 FS 维护需求 |
| §4.6 | PUSH_PROMISE 在产生该推送的请求流上发送 | Required | `Promise_said` 记录父流；身份不依赖它 |
| §4.6、§7.2.5 | 同一 Push ID 的多个承诺，解压后的请求字段必须完全相同 | Required（服务器） | 候选义务 `SameFields` |
| §7.2.5 | 客户端 SHOULD 比较；检测到不一致时 MUST 报连接错误 | 决策点 | 不比较的客户端也合规，见第四节 |
| §4.6 | 关联“不影响协议的运行”，用户代理可以参考 | 说明 | 父请求不进身份 |
| §6.2.2 | 推送流以类型 0x01 开头，接着是 Push ID，然后是 HTTP/3 帧 | Required | 候选义务 `HeaderFirst` |
| §6.2.2 | 一个 Push ID 只能出现在一个推送流头中 | Required（服务器）；客户端检测到时 MUST 报错 | 候选义务 `OnceHeader` |
| §4.6 | 服务器 SHOULD 在引用被承诺响应的 HEADERS 或 DATA 之前发送 PUSH_PROMISE | Should | 约束父响应的内容，不约束推送流 |
| §4.6 | 由于重排序，推送流数据可能先于承诺到达；客户端可以暂存等待 | 说明 | 见第五节 |
| §4.6 | 客户端 SHOULD 在合理时间内没有处理到承诺时放弃并丢弃 | Should | 丢弃不进入判定 |
| §4.6 | 不可缓存、不安全或带内容的承诺，其响应 MUST NOT 被使用或缓存 | Required（客户端） | 支持 `ToldFirst` 的文本依据，见第五节 |
| §7.2.3 | CANCEL_PUSH：客户端表示不要；服务器表示不履行；不直接影响已有推送流 | Required / Should | 取消不进入判定（`SKH3PushEx.cancelled_safe`） |
| §5.2 | 收到 GOAWAY 后不得再作新承诺，已承诺的可以继续 | Required | 与 FS-VI-B 一致：HTTP/3 没有 HTTP/2 的 D12 歧义 |
| §10.4 | 可缓存的推送响应可以存储 | May | 存储与复用属于 E3 |

**关键发现：RFC 9114 没有“承诺先于推送流发送”的 MUST。** 唯一相关的是 §4.6 的 SHOULD，它约束的是父请求响应中引用推送资源的部分。HTTP/2 中“承诺先于推送响应帧”由流状态机推出（`SKH2PushServe.said_by_owner`），HTTP/3 没有对应的推出。FS-VI-B 的条文审计得到相同结论。

## 三、现有表达能力（T73）

| 层 | 能否表达 HTTP/3 推送 | 缺口 |
| --- | --- | --- |
| HF 传输 `HFXH3Free.XStep`、`HFXH3End.CRun` | 能。写、到达、读取对单元不作检查，PUSH_PROMISE、CANCEL_PUSH、推送流都能写出 | 无 |
| HF-X 单元 `HFXH3Units.read_unit` | 请求流上的 PUSH_PROMISE 可以读出；**推送流不能**（`Typed Pushed` 返回 `None`） | 推送流的单元切分，FS-VI-B 另文件定义 |
| FS 合规 `FSH3Local` | 明确排除推送：`no_push` 拒绝 CANCEL_PUSH、PUSH_PROMISE、MAX_PUSH_ID，`unit_ok` 拒绝类型 1 的流 | 带推送的合规域，FS-VI-B |
| SD 2.2 登记 `TRMade3.WRun`、`HXMade3.MRun` | 来源只能是请求流编号（`MMake (src : option nat)`，`Named` 要求请求流），推送流上的帧只能是 `MConn` | 推送事务身份，本文候选 `tx` |
| FS-VI-A 候选（HTTP/2） | 被承诺的请求以承诺的流编号命名，编号与客户端请求共用 | HTTP/3 的 Push ID 是独立编号空间，不能沿用 |

因此本阶段在冻结传输之上加一层候选登记，不改任何冻结定义。

## 四、事务身份与承诺一致性（T74、T75）

**身份。** `SKH3Push.tx` 有两种：客户端流 `i` 上的请求 `TReq i`，Push ID 为 `p` 的推送 `TPush p`。两者从构造上不同（`SKH3Push.tx_apart`），这是与 HTTP/2 的第一个区别：HTTP/2 需要证明被承诺的流上没有客户端自己的请求（`SKH2Push.promise_apart`），HTTP/3 的编号空间本来就分开。

**流与身份的对应。** 一个流的事务由流上的内容决定（`SKH3Push.stream_tx`）：请求流是它自己的请求，推送流是流头里的 Push ID。在 `OnceHeader` 下，一个事务只有一个承载它响应的流（`SKH3Push.tx_stream`）。

**父请求。** 四种解释对推送只看“哪些 Push ID 被承诺过、被读到过”，不看承诺在哪些请求流上、有几个（`SKH3Push.stands_blind`）。条件保证 `push_safe3` 对父请求没有任何前提，所以同一推送关联任意多个父请求时同样成立；`SKH3PushEx.two_parents_safe` 是一个两父请求的实例，`SKH3PushEx.two_parents_are` 确认两个关联都在。

**请求语义一致。** 在 `SameFields` 下，Push ID 的被承诺请求不依赖取哪个承诺（`SKH3Push.preq_one`）。这一条由服务器的 MUST 保证；客户端只是 SHOULD 比较。

**候选裁决看不到的两种违规。**

| 实例 | 违反的 MUST | 候选裁决 |
| --- | --- | --- |
| `SKH3PushEx.two_streams_unseen`：Push ID 0 出现在两个推送流头中，客户端两边都用 | §6.2.2 | 没有失步 |
| `SKH3PushEx.other_fields_unseen`：Push ID 0 的两个承诺字段不同 | §4.6、§7.2.5 | 没有失步 |

两者都是合规域之外的执行，候选裁决以 Push ID 为身份，看不出一个事务有两个响应、或者一个身份对应两个请求。这与 SD23-O1（身份冲突的域外裁决）同类，登记为 FS 维护需求 F-H3-3。

## 五、跨流顺序、暂存与使用（T76、T77）

执行中分开表达的事件：

| 事件 | 在模型中 |
| --- | --- |
| 服务器发出承诺 | `XSay AtServer i _ (UFrame (FPromise p _)) fs` |
| 服务器发出推送响应 | 推送流上的 `QPut k (XSay AtServer s _ _ _)` |
| 客户端收到（到达） | `XArrive AtServer s m`，每个流各自到达，流之间没有顺序 |
| 客户端读出（暂存） | `XRead AtClient s _ u`，读出而不使用 |
| 客户端读到承诺 | `XRead AtClient i _ (UFrame (FPromise p _))`（`Told3`） |
| 客户端丢弃 | `XStop AtClient s`（放弃读取），或读出后不使用 |
| 客户端交付使用 | `QTake s pos n` |
| 服务器创建响应 | `QMake (Some n)` |

四种时刻解释（`SKH3Push.Stands3`）：

| 解释 | 推送事务在何时“存在” | 由谁保证 |
| --- | --- | --- |
| `RMake` | 创建响应之前已发出承诺 | 服务器额外责任 `PromiseMade` |
| `RSend` | 该字节发出之前已发出承诺（HTTP/2 较晚解释的直接类比） | 服务器额外责任 `PromiseSent`，RFC 9114 不给 |
| `RUse` | 该字节被使用之前已发出承诺 | `SaidFirst`；客户端看不到，由 `ToldFirst` 推出（`SKH3Push.told_first_said`） |
| `RTold` | 该字节被使用之前客户端已读到承诺 | 客户端 `ToldFirst` |

解释之间：`RMake` 下正确的，在 `RSend` 下也正确（`SKH3Push.make_send`）；`RTold` 的责任推出 `RUse` 的责任。FS-VI-B 另有 `REver`（整条执行中有过承诺）只用来见证追溯修复，不作候选；本文的四种解释都只看使用之前的历史，失步不会被后续执行消除（`SKH3Push.qastray_stays`）。

**顺序实例：**

| 实例 | 顺序 | `RMake` | `RSend` | `RUse` | `RTold` |
| --- | --- | --- | --- | --- | --- |
| `normal` | 先承诺，再推送流；客户端先读承诺 | 安全 | 安全 | 安全 | 安全 |
| `came_first` | 先承诺，再推送流；推送数据先到、先读出，客户端等待承诺后使用 | 安全 | 安全 | 安全 | 安全 |
| `data_first` | 先推送流，后承诺；客户端读到承诺后使用 | **失步** | **失步** | 安全 | 安全 |
| `used_early` | 承诺已发出但未到；客户端先用了推送内容 | — | — | 安全 | **失步** |

`data_first` 说明候选模型允许的“先推送流、后承诺”在 `RMake`、`RSend` 下被判违反。RFC 是否明确允许服务器这样发送，证据尚不充分（F25、F-H3-5），所以它不单独决定解释的取舍。`used_early` 说明 `RUse` 与 `RTold` 不等价：`RUse` 问的是使用时事务身份是否已由服务器的承诺成立，`RTold` 还要求客户端已读到含该 Push ID 的承诺帧。按用户裁决，前者属于事务归属，后者属于接收方的安全决策与工程责任，不把信息不足与归属错误混入同一判据。

**Q2 的回答。** 评审提出的工程条件：“客户端可以提前接收并暂存推送内容，但在建立有效的承诺对应关系之前，不将其作为已确定事务的响应交付使用”，对应 `ToldFirst`（F24：`Told3` 只表示客户端已读取承诺帧与 Push ID，即 Received；它没有证明 QPACK 字段块已解码（Decoded），也没有证明客户端已完成可推送条件与权威性检查（Validated），所以不能说成“客户端已经知道被承诺的请求”。三个层次由 E2-B 的 T84 核对）。它足够：与按流使用、按流登记、普通请求的创建时机一起，给出四种解释中 `RUse` 与 `RTold` 下每个前缀满足 `~ QAstray`（`SKH3Push.push_safe3` 与 `SKH3Push.told_duty`）。它是否由 RFC 义务保证：没有逐字的 MUST。§4.6 要求不可缓存、不安全或带内容的承诺的响应 MUST NOT 被使用，客户端在读到承诺之前无法判断这一点，所以要遵守这条 MUST，就得先读到并解码、验证承诺再使用；这比 `ToldFirst`（只要求读到承诺帧）更强。这是推出的文本依据，不是逐字规定，按端点责任登记。

**暂存、丢弃与取消。** 条件保证的全部前提中，客户端一侧只约束 `QTake`（`ByTx`、`ToldFirst`），不约束到达、读出、放弃读取与取消。因此推送内容可以任意先到、先读、暂存或丢弃。实例：`came_first`（暂存后使用）、`cancelled`（取消后仍读到推送数据，放弃读取，不使用）都没有失步。

## 六、保守扩展（T78）

HTTP/3 的登记执行 `TRMade3.WRun`（SD 2.1 与 SD 2.2 共用）经 `SKH3Push.emb` 映射为候选执行：来源 `Some i` 变为 `Some (TReq i)`，使用 `WTake i p n` 变为 `QTake i p (TReq n)`。

- 裁决在四种解释下都与 `TRMade3.Astray` 相同，不需要任何前提（`SKH3Push.old_verdict3`）；
- 非请求流上没有消息帧时（`Pushless3`，即没有推送流），映射后仍是候选执行（`SKH3Push.old_run3`）；两者合起来是 `SKH3Push.old_same3`；
- `SKH3PushEx.pushless_same` 是一个实例。

**与 SD 2.2 的关系（SK-Q7-F27 更正）。** `TRMade3.Astray` 以 `Begun`（客户端已在该流上写出请求的消息帧）为普通请求的起点，在 `Read_out` 下与 SD 2.1 的失步等价（`FSH3Done.out21`）。SD 2.2 的正式 HTTP/3 判据是 `FSJoinGap.Astray_open`，起点是 `Opened`（该流上已有客户端写出的任意整帧）：原合规域上 `SKH3Duty.conf22_verdict` 给出的是 `Viol3 ↔ Astray_open`，不是 `Astray`。因此：

- `old_same3` 说明候选执行与裁决在没有推送时恢复 `TRMade3.Astray`，**不能称为与 SD 2.2 完整裁决等价**；
- 两个判据只有单向关系：`Astray_open` 推出 `Astray`（`SKH3PushServe.open_old`），所以候选下没有失步的无推送执行在 SD 2.2 下也没有失步（`SKH3PushServe.old_again_open`）；
- 反向不成立：`SKH3Duty.ahead_split` 的连接在 SD 2.1 下失步，在 SD 2.2 下每个前缀 `Safe3`；
- 候选接口对普通请求沿用 `Begun`，比 SD 2.2 更严，这一差异由 E2-C（T96）形式化；SD 2.2 自己的判定与条件保证（`SKH3Duty.open_safe`）不受本文影响。

此前本节写作“`Astray` 与 SD 2.2 的 `Viol3` 在原合规域上等价”，这是错误的，PR 1136 的评审也没有发现。FS 合规连接推出 `Pushless3`（`no_push` 与 `unit_ok` 排除了推送流，`placement` 只允许 HEADERS、DATA 在请求流与推送流上）这一步留给 FS-VI-B 的正式保守性定理，本文没有证明。

## 七、执行层条件保证（T79）

**前提。** 候选执行 `QRun`，候选协议义务（第九节的 F-H3-1、F-H3-2），以及：

| 责任 | 归属 | 可否逐步核对 |
| --- | --- | --- |
| `ByTx`：从哪个流读到的内容就用于哪个流的事务（请求流用于它的请求，推送流用于流头的 Push ID） | 客户端 | 能，看客户端已读到的内容 |
| `ToldFirst`：推送内容在读到含该 Push ID 的承诺帧之后才使用（Received，不含解码与验证） | 客户端 | 能 |
| `OwnTx`：每一帧登记为所在流的事务的响应 | 服务器 | 能，看服务器已写出的内容 |
| `TimelyReq`：为客户端请求创建响应之前已读到该请求的内容 | 服务器 | 能 |
| 推送响应的创建时机 | 无（`RUse`、`RTold`） | — |

**结论。** 上述责任与所选解释的推送责任（`PushDuty`）都满足时，执行的每个有限前缀都满足 `~ QAstray`（`SKH3Push.push_safe3`）。每个用到的字节都有正确的来源（`SKH3Push.right_of`）。

**去掉责任的实例**（都是模型中的执行，不是协议的 NO，不说明真实软件这样做）：

| 去掉的责任 | 实例 | 结果 |
| --- | --- | --- |
| `OwnTx`（推送响应登记成父请求的响应） | `SKH3PushEx.misfiled_desync` | 四种解释都失步 |
| `TimelyReq` | `SKH3PushEx.early_ask_desync` | 四种解释都失步 |
| `ToldFirst` | `SKH3PushEx.used_early_told` | `RTold` 失步；`RUse` 不失步（`used_early_use`） |
| 承诺先于发送（`RSend`、`RMake` 的额外责任） | `SKH3PushEx.data_first_strict` | 失步 |

## 八、非空性与回归（T80）

`SKH3PushEx.v` 的每条执行都由计算检查为 `QRun`（`qgo`），责任与裁决也由计算判定：

| 实例 | 覆盖 | 结果 |
| --- | --- | --- |
| `normal` | 正常推送与普通请求混合，两者都使用 | 四种解释都安全 |
| `came_first` | 推送数据先到、先读出 | 四种解释都安全 |
| `data_first` | 推送流先于承诺发送 | `RUse`、`RTold` 安全；`RMake`、`RSend` 失步 |
| `two_parents` | 一个 Push ID 两个父请求 | 四种解释都安全 |
| `cancelled` | 客户端取消，推送数据仍到达，放弃读取 | 四种解释都安全 |
| `misfiled`、`early_ask`、`used_early` | 去掉一项责任 | 见上表 |
| `two_streams`、`other_fields` | 合规域外 | 候选裁决没有失步，FS 需求 |
| `pushless` | 无推送的登记执行 | 候选裁决与 `TRMade3.Astray` 相同 |

## 九、阶段报告（T81）

**协议自身提供的保证：**

- 推送事务有独立于流编号的身份（Push ID），一个 Push ID 只有一个推送流（§6.2.2 MUST），重复承诺的请求字段相同（§4.6 MUST）。这些让“用推送流上的内容回答哪个请求”有唯一答案；
- 协议**不**保证承诺先于推送流发送，也**不**保证先于推送数据到达。HTTP/2 中由协议承担的发送顺序，在 HTTP/3 中没有对应物。

**端点责任：**

| 责任 | 归属 | 依据 |
| --- | --- | --- |
| 按流使用（含推送流头） | 客户端 | 与 HTTP/2 相同的应用契约 |
| 先读承诺再使用推送内容 | 客户端 | §4.6 的 MUST NOT 使用不合格承诺的响应，推出的要求 |
| 按流登记 | 服务器 | 对应假设：登记如实反映响应由哪个请求的处理产生 |
| 普通请求的创建时机 | 服务器 | 与 HTTP/2 相同 |
| 推送响应的创建时机 | 无 | `RUse`、`RTold` 下 |

**跨协议结论（Q3）。** HTTP/2（较晚解释）与 HTTP/3（`RUse`、`RTold`）都不需要限制推送响应的内部创建时刻。依据不同：HTTP/2 靠协议保证承诺先于发送；HTTP/3 靠事务身份独立于流，加上使用时已有相应承诺并正确匹配事务（`RUse`）。所以这项工程保证跨协议成立，但在 HTTP/3 中，它依赖的是客户端的一项责任，不是协议的发送顺序。

**FS 维护需求（交 FS-VI-B，已对齐）：**

| 编号 | 需求 |
| --- | --- |
| F-H3-1 | 推送流的单元切分与 `same_units`：把 `Sound3`（客户端读到的单元就是服务器写的）从正式合规推出，覆盖推送流与 PUSH_PROMISE。**批准，P0** |
| F-H3-2 | 推送流结构：`HeaderFirst`、`OnceHeader`、`SameFields` 作为服务器合规义务。**批准，P0** |
| F-H3-3 | 合规域外的身份冲突：两个推送流同一 Push ID、重复承诺字段不同时，候选裁决没有失步（第四节）。**批准，归入 SD23-O1，保留独立义务**；双方合规的 SK-Q7 先由正式合规域排除，不要求现在扩大 SD 定义 |
| F-H3-4 | 时刻解释：**`RUse` 为候选主解释**，保留 `RTold`、`RSend`、`RMake` 对照，拒绝 `REver`。**P0** |
| F-H3-5 | 承诺与推送流发送顺序的规范解释：RFC 9114 是否允许服务器先发推送流、后发承诺，给出完整的规范解释与合规实例。**新增，P0** |
| F-H3-6 | QPACK：承诺的读到（Received）、解码（Decoded）与验证（Validated）分开定义（F24）；MAX_PUSH_ID 上限未建模 |
| F-H3-7 | 正式保守性：FS 合规连接推出 `Pushless3` |

**迁移前提（F23 同样适用）。** 正式接入时核对：正式合规执行映射到候选执行；映射保持响应来源、使用事实与前缀判定；这两项支持 `push_safe3`、`timing_exactly3` 的迁移。本阶段没有服务器层与存在性定理，相应部分留给 E2-B。

**没有覆盖：** 独立服务器层、客户端局部责任（读取、解码、验证、使用）与登记存在性（E2-B，见 [SK-Q7-T82](sk-q7-t82.md)）；推送内容的存储、匹配与复用（E3）；代理转发推送；QPACK 动态表对承诺字段的影响；具体软件。

**四个问题：**

- **获得了什么新的安全知识。** HTTP/3 推送的事务身份可以只用 Push ID 确定，父请求与身份无关。推送数据先于承诺到达不影响候选来源判定，只要客户端读到承诺帧之后再使用；先于承诺发送在候选模型中同样如此，是否合规待 F-H3-5。推送响应可以在任何时刻准备，这一点与 HTTP/2 一致，但 HTTP/3 靠的是使用时已有承诺并正确匹配事务，而不是协议的发送顺序。HTTP/3 把推送事务身份与传输流分开之后，接收顺序不再能单独决定事务归属；客户端何时具有足够信息使用内容，成为需要单独证明的责任（E2-B）。
- **适用于哪些现实行为。** 启用推送的 HTTP/3 直连，包括数据先到、候选模型中承诺与推送流的任意发送顺序、多父请求、取消、与普通请求并存。没有核对任何具体软件、版本或配置。
- **哪些经过证明，哪些依赖其他依据。** 上文引用的定理都有机器检查的证明。条文分类来自对 RFC 9114 的人工阅读；`Sound3`、`HeaderFirst`、`OnceHeader`、`SameFields` 是候选协议义务，等 FS 从正式合规推出；登记如实是对应假设。
- **未证的假设能否改变结论。** 能。若正式合规不能推出 `Sound3`（例如推送流的单元切分与写出的不一致），`ByTx` 与 `OwnTx` 之间的联系就断了。若 FS 最终不采用 `RUse`、改选 `RSend`，推送的发送顺序会成为服务器责任。客户端若不遵守先读承诺再使用，`RTold` 下的保证不适用；`ToldFirst` 只到 Received 层，是否足以支撑“可以安全使用”的工程判断由 E2-B 核对。所有结论都是候选来源判定，迁移到 SD 2.3 无失步需要 FS 的边界与正式提取。

## 十、检查

在 `nix develop`（Rocq 9.3.0）中编译两个文件，并对主要定理共 25 条（`SKH3Push` 的 12 条、`SKH3PushEx` 的 13 条）运行 `Print Assumptions`，结果都是 “Closed under the global context”。完整检查以 GitHub 上同一提交的运行为准。
