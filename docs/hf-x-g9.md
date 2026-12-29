# HF-X 补充：响应增量生成语义（G9，来自 IV-O437）

IV 线在 IV980 中指出，HF-X 的服务器一次给出响应全文：响应写到一半时，下一个八位组已经固定，不能承载正在转发、正文尚未到达的响应。用户批准由 HF 实现。证明在六个文件中，没有未完成的证明，不依赖公理：

| 文件 | 编号 | 内容 |
| --- | --- | --- |
| `theories/HXGrow.v` | HFX120–HFX122 | 执行 `IRun`；嵌入；与原执行的对应；写出不超过已生成 |
| `theories/HXGrowStd.v` | HFX123 | HF 的响应规则下，正文内容不受限制 |
| `theories/HXGrowFact.v` | HFX124–HFX127 | 只追加；身份；三种结局；两种未来；边界承诺；最终性；截断 |
| `theories/HXGrowEx.v` | HFX128 | 全部标准规则下的实例 |
| `theories/HXGrowFrame.v` | HFX132–HFX133 | 定界标签与响应字段一致；标签正确的执行 `SRun`；已生成、已写出、对端已看到结束 |
| `theories/HXGrowFrameEx.v` | HFX134 | 定长响应发送后关闭连接；错误标签的反例 |

属于差分执行语义。HF、HF-X、QA、IV、SD 的定义与定理都没有改动，这里的执行不表示 RFC 允许。规则只描述执行，没有写入 SD 的安全要求。

**编号。** 本项在 HF-X 中登记为 G9。用户评审中使用的暂定名是 HF-X-G7，验收条件 G7-01 至 G7-06 依次对应下表的 G9-01 至 G9-06。原缺口清单中的 G7（多余的响应）是另一项，没有做。

## 一、验收条件

| 条件 | 结论 | 定理 |
| --- | --- | --- |
| G9-01 原有完整响应的执行可以嵌入 | 是。`HXPledge.HRun` 与 `HFXRun.XRun` 的每条执行都在其中；一次给出的响应，等于开始、按任意切法增加、结束，到达同一状态 | `HXGrow.grow_embed`、`HXGrow.grow_hf`、`HXGrow.answer_in_steps` |
| G9-02 只追加，不修改已生成的前缀 | 是。头部、定界与所答请求从开始起不变，正文恰好是此后依次增加的内容 | `HXGrowFact.open_from`、`HXGrowFact.finish_from`、`HXGrowFact.goes_on` |
| G9-03 写出不超过已生成 | 是。写出的内容是已生成内容的前缀，差额就是待写内容 | `HXGrow.grow_written`、`HXGrow.written_generated` |
| G9-04 同一未完成前缀承接两种正文 | 是。从**同一条**执行出发，每一种能完成它的正文都可以生成并写出；HF 的规则下，这包括任何等长的正文 | `HXGrowFact.all_futures`、`HXGrowFact.two_futures`、`HXGrowStd.any_length`、`HXGrowStd.any_close`、`HXGrowEx.open_to_all` |
| G9-05 完成、提前关闭、中止分开 | 是。见第四节 | `HXGrowFact.fate`、`HXGrowFact.not_both`、`HXGrowFact.shut_after`、`HXGrowFact.cut_stays`、`HXGrowEx.close_alike` |
| G9-06 接通响应写出规则、边界承诺与最终性 | 是。见第五节 | `HXGrowFact.frame_sender`、`HXGrowFact.iserver_settled`、`HXGrowFact.iclient_settled`、`HXGrowFact.grown_vdone` |

## 二、执行

执行 `HXGrow.IRun` 建立在 `HXPledge.HRun` 上，规则与双方配置相同，另加四个事件：

| 事件 | 含义 |
| --- | --- |
| `IStart op` | 开始一个响应。回答哪一条、状态与字段、头部八位组、定界方式、之后是否关闭连接，都在此时确定 |
| `IAppend k v` | 给编号为 `k` 的响应增加正文 `v`，此前没有任何事件提到 `v` |
| `IFinish op` | 按定界方式，响应已经完整 |
| `IAbort op` | 响应不完整，也不会再完整 |

`IEv e` 是原有的任何事件；写出仍用原来的 `XsWrite`。定界方式 `frame` 有三种：无正文 `FNone`、定长 `FLen n`、以关闭连接结束 `FClose`。响应可以回答已取走的请求，也可以在读完请求正文之前给出（`place`）。

**规则没有新增。** 允许哪些响应仍由 `HXReply.srule` 决定。`HXGrow.Completes g op u` 表示“已开始的响应加上余下的正文 `u` 是规则允许的响应”。开始和增加时只要求**存在**某个 `u`，事件不记录是哪一个；结束时要求不再缺少内容。

响应生成期间，双方的读取、到达、客户端的请求等事件照常发生；服务器不能同时给出另一个响应，也不能关闭连接，要先放弃（`HXGrowFact.shut_after`）。放弃之后不再生成任何内容（`HXGrowFact.stopped_stays`）。

**开始事件不携带正文。** `op_rsp` 只有状态与字段，正文与 trailer 必须为空（`Begun` 的 `bg_rsp`），所以从 `IStart` 看不出将来的正文（HF-F342）。

### 定界标签与响应字段一致（HF-F341）

`Fits` 只要求正文符合所选标签，不检查标签是否正确。服务器发完响应后关闭连接（`op_cl`），不等于响应以关闭连接定界。`HXGrowFrame.FrameAgrees m r f` 按 RFC 9112 §6.3 的次序（`HFOctets.rsp_kind`），由请求方法、状态码与响应字段决定标签：

| 标签 | 条件 |
| --- | --- |
| `FNone` | 该方法与状态码下没有正文 |
| `FLen n` | 有正文，没有 `Transfer-Encoding`，`Content-Length` 的值是 `n` |
| `FClose` | 有正文，只能以关闭连接结束 |

| 结论 | 定理 |
| --- | --- |
| 一致的标签至多一个，且与正文、是否关闭连接无关 | `HXGrowFrame.agree_one`、`HXGrowFrame.length_agrees` |
| 有 `Content-Length` 而没有 `Transfer-Encoding` 时，标签不可能是 `FClose` | `HXGrowFrame.length_not_close` |
| HF 的响应规则允许的每个非分块响应，都有一致的标签，正文也符合它 | `HXGrowFrame.label_fits`、`HXGrowFrame.right_label` |
| 标签一致时，它就是八位组实际结束的方式：`FClose` 对应 `ByClose`，其余自行结束 | `HXGrowFrame.right_octets`、`HXGrowFrame.finish_octets` |

标准执行域是 `HXGrowFrame.SRun`：`IRun` 的执行，且每个 `IStart` 的标签都一致。生成中、已结束、已中止的响应因此都有一致的标签（`right_under`、`right_end`），带 `Content-Length` 的响应不会以 `FClose` 出现（`no_false_close`）。原有执行都在其中（`srun_embed`）；标准规则下一次给出的非分块响应，都可以用一致的标签逐步生成，到达同一状态（`right_steps`）。

`IRun` 本身没有收紧，差分执行仍可以使用不一致的标签。`HXGrowFrameEx.mislabelled` 说明后果：同一个定长响应误标为 `FClose` 后，正文已经齐全仍可以中止；这条执行不在 `SRun` 中。**讨论标准行为时应当使用 `SRun`**，第四、五节关于 `FLen`、`FClose` 的结论只有在标签一致时才对应真实的分帧。

## 三、与原执行的对应

用户没有要求每条增量执行都投影回 `XRun`。结论分两种情形：

- **没有未完成的响应。** 对应到一条规则相同、终态相同的 `HRun` 执行；去掉“何时生成”之后事件逐项相同，生成的响应与最终性记录也相同（`HXGrow.grow_whole`）。规则取标准值时，它就是 `XRun` 的执行（`HXGrow.grow_hf_back`）。
- **有未完成或已放弃的响应。** 对**每一个**能完成它的 `u` 都有一条对应的执行（`HXGrow.grow_back`）。选出一条就是选定一个未来，所以这个对应只用于证明，不表示服务器事先知道全文。

原模型做不到的是 G9-04：在 `HRun` 中，只要有内容待写，下一个八位组在一切后续执行中都相同（`HXGrowFact.whole_fixed`）。`HXGrowEx.not_at_once` 用实例说明没有一条 `HRun` 执行能同时延续到两种正文。

## 四、三种结局

| 结局 | 从什么读出 | 性质 |
| --- | --- | --- |
| 完整结束 | `IFinish` | 正文符合定界方式（`HXGrowFact.ends_fit`） |
| 中止 | `IAbort` | 至少可能还缺内容；定长的响应中止后，连接上永远写不满（`HXGrowFact.never_whole`） |
| 连接提前关闭 | `HXGrowFact.Cut_off`：写方向已结束，已生成的内容没有写完 | 此后不再生成也不再写出（`HXGrowFact.cut_stays`）。这与响应是否已经生成完整无关 |

每个已开始的响应，要么仍在生成，要么已中止，要么已结束（`HXGrowFact.fate`），且至多结束一次（`HXGrowFact.end_once`、`HXGrowFact.not_both`）。

以关闭连接结束的响应，完整结束与中止在连接上完全相同，只有服务器自己的事件能区分（`HXGrowEx.close_alike`）。因此不能从连接上的内容推断是哪一种。

**实例的身份。** 每个响应由所答日志项的位置与其中的次序标识，在一条执行中唯一（`HXGrowFact.start_once`）。这回应了 HF-F339 在一次生成一个响应时的情形；与 G4 的错序写出合用时如何标识，还没有做。

## 五、边界承诺与最终性

- **发送方。** 有确定长度的响应写出第一个八位组后，结束位置已经确定，即使正文还没有生成（`HXGrowFact.Frame_pledge`）。它保留（`frame_kept`）；若响应结束，就结束在那里（`frame_finish`）；在每一条对应的原执行中，它正是 `HXPledge.Sender_pledge`（`frame_sender`）。以关闭连接结束的响应没有这种承诺，因为位置确实尚未确定。
- **读取方。** `HXGrowFact.IReader_pledge` 与 `HXPledge.Reader_pledge` 的三点相同，“此后”改指增量执行。形成后保留且唯一（`ipledged_kept`、`ipledged_one`），充分条件也相同（`iserver_settled`、`iclient_settled`）。没有证明它与原执行中的承诺相同，因为两者考虑的后续执行不同。
- **最终性。** `HXGrowFact.Grown_final` 在响应**生成结束时**成立，未完成或已中止的响应没有给出最终响应（`open_not_final`）。没有未完成的响应时，它就是 `HXFinal.Server_final`（`final_whole`），标准规则下与 `vdone` 一致（`grown_vdone`）。客户端的 `HXReply.Client_final` 读自连接上的事件，直接适用于 `HXGrow.wire t`。

### 三个不同的事实（HF-F343）

| 事实 | 定义 | 说明 |
| --- | --- | --- |
| 服务器已生成完整响应 | `IFinish`、`HXGrowFact.Grown_final` | 可能还没有写出 |
| 全部八位组已写出 | `HXGrowFrame.Written_out` | 客户端可能还没有收到 |
| 客户端已有的内容足以确定结束位置 | `HXGrowFrame.Seen_end` | 无正文或定长：收到该长度的八位组；以关闭结束：看到连接正常关闭 |

- 定长时，客户端看到结束，则全部八位组已写出，且响应没有被中止（`HXGrowFrame.seen_length`）。
- 以关闭结束时，客户端看到结束，则服务器已停止写出，写出的内容已全部到达，响应已结束**或已中止**（`HXGrowFrame.seen_close`）；客户端不能分辨是哪一种。
- 服务器刚结束这样一个响应时，客户端必定还没有看到结束（`HXGrowFrame.finish_unseen`）。
- 三者都不会被撤回（`HXGrowFrame.three_kept`）；`HXGrowFrameEx.three_apart` 说明它们依次成立，前一个成立时后一个可以不成立。

下游不能把 `Grown_final` 当作第三种事实。

## 六、实例

`HXGrowEx.half`：全部规则取标准值，服务器开始一个三字节的 200 响应，写出头部与第一个字节，客户端已收到。

| 定理 | 内容 |
| --- | --- |
| `half_run` | 它可达，且响应仍在生成 |
| `open_to_all` | 对**任何**两个字节，这条执行都能继续，客户端读到恰好以它们结尾的响应，双方都认为响应已是最终的 |
| `or_given_up` | 同一条执行也可以中止并关闭；此后连接上永远没有完整的响应，也没有最终响应 |
| `not_at_once` | 一次给出全文的执行不能同时延续到两种正文 |

`HXGrowFrameEx`：响应带 `Connection: close` 与 `Content-Length: 3`，发送后关闭连接，规则仍全部取标准值。

| 定理 | 内容 |
| --- | --- |
| `closing_right`、`closing_only` | 它的标签是 `FLen 3`，没有别的 |
| `closing_run` | 可达且属于 `SRun`；客户端在连接关闭之前已读到完整响应，之后服务器关闭写方向，客户端看到结束 |
| `mislabelled` | 误标为 `FClose` 时仍是 `IRun` 的执行，但不属于 `SRun` |

## 七、怎样使用

- 差分执行保存为 `HXGrowFact.gexec`：五条基础规则、头部规则、双方配置与带生成步骤的事件，`GRuns E x` 表示可达。原来的 `HXPledge.exec` 由 `of_exec` 嵌入（`gexec_embed`）。
- 描述标准行为时，用 `SRun` 并对每个 `IStart` 证明 `HXGrowFrame.Right`；实现的定界决策应当对应到 `FrameAgrees`，不能由“发送后关闭连接”推出 `FClose`。
- 描述正在转发的响应：用 `IStart` 确定头部，每收到上游一段就 `IAppend` 一次，用 `grow_on` 一次证明多段。
- 状态 `i_gen` 说明有没有未完成的响应；`HXGrow.generated t` 是已生成的八位组，`outs ToClient (wire t)` 是已写出的八位组。

## 八、边界

- 只有 HTTP/1.1 一条连接的响应方向，一次生成一个响应。没有 chunked（分块编码的响应没有一致的标签，不在 `SRun` 的非空性结论内）、HTTP/2、HTTP/3，也没有代理的联合执行；正文与上游到达内容的关系由使用者（IV-XII-E）建立。
- 响应的八位组是头部加正文。规则取标准值时，带 `Transfer-Encoding` 的响应不在 `HXGrowStd` 的定理范围内。
- 与 G2（写到一半放弃后，在同一连接上开始下一个）协同设计：`IAbort` 提供了“写出方知道自己没写完”这一事实。中止后仍不能开始下一个响应，G2 的这一部分没有做。
- 与 G4（`theories/HXOrder.v`）没有合并：这里仍按次序回答。
- 协议切换的响应仍一次给出。
- `HXGrowFact.IReader_pledge` 只考虑当前执行的后续，没有对一切客户端成立的保证，不能直接当作 SD 核心条件使用的承诺（见 [`hf-x-f336.md`](hf-x-f336.md) 第三节）。
- `HXGrowFrame.Seen_end` 只表示客户端收到的内容足以确定结束位置，不表示客户端已经解析、接受并归属了该响应；这些事实要从读取事件提取。
- 未引用 SD 的定义，不判断执行是否失步。
- 模型中有执行，不说明任何真实软件会这样做。
