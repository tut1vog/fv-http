# HTTP 协议形式化 HS-O51：请求限制与提前拒绝的规范充分性审查

HF 的最终目标、验收标准与里程碑见 [`hf-goals.md`](hf-goals.md)。本审查由 HS291 交叉评审（PR #706）第四节交给 HF，独立于 HS292 进行。审查只依据 RFC 原文，不以恢复 HS 的安全定理为目标。

HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCheck HFClient HFClientConn HFClientRead HFConditional HFConn HFConnEx HFContext HFDecode HFDuplex HFDuplexEx HFExact HFExchange HFExpect HFExpectConn HFExpectConnEx HFExpectEx HFField HFFlow HFFlowEx HFGenerate HFGiven HFIncr HFLife HFLimits HFLookup HFMedia HFMessage HFMethod HFMulti HFMultiEx HFMultipart HFNegotiate HFNegotiated HFOctets HFOrigin HFPartial HFPercent HFPersist HFPipe HFProcessing HFProxy HFProxyRun HFProxyRunEx HFReceive HFRegress HFRelay HFRepr HFRequestFields HFResource HFResponseFields HFRole HFRouted HFSend HFSeq HFServerConn HFServerRead HFStatus HFSwitch HFSwitchEx HFSyntax HFTarget HFTargetUri HFTrailer HFTrip HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits = 2643 -->共 2643 条，全部不含公理。

| 文件 | 内容 |
| --- | --- |
| `theories/HFDuplex.v` | 新定义 `MethodFixed`：已到达的字节确定了方法。`AnswersFor` 放宽：请求行未完整但方法已确定时，拒绝可以按这个方法定界 |
| `theories/HFServerConn.v` | `idle_framed` 的证明随之调整，陈述不变 |
| `theories/HFLimits.v`（新） | 限制的协议对象证据 `LimitBasis`、配置条件 `LimitsOk`；记录拒绝那一步的条件 `RfcEntry`；RFC 合规子域 `RPath`、`RfcServer`；定理与 HS291 配置的回归 |
| `theories/HSIdle.v` | `lax_crossing_run` 的一行证明改用 `HFServerConn.idle_framed`，陈述不变 |

## 0. 结论

HS291 的运行有三处依赖，审查结论是：两处是 HF 对 RFC 的过度近似，一处是 HF 的表达不足。

1. **限制没有协议对象（过度近似）。** `HFServerRead.limits` 是任意谓词，见证用的限制在只收到 `HE` 两个字节时就宣告请求目标超长。RFC 9112 §3 的 414 是对「收到的请求目标比它愿意解析的任何 URI 都长」的回应。长度阈值由服务器决定，但请求目标必须已经开始到达。
2. **方法已到时不能按它定界（表达不足）。** `HFDuplex.AnswersFor` 只从完整的请求行读方法。414 的典型情形恰好是请求行没有收完（目标太长），所以一个目标很长的 HEAD 请求，原模型只允许把 414 按「不是 HEAD」定界。这样定界的 414 一旦带正文，就违反 RFC 9110 §9.3.2（HEAD 的响应不得有正文）。原模型里没有任何符合 RFC 的选择可用，这是缺陷，不是过度近似。
3. **Should 等级没有包含 408 的关闭义务（过度近似）。** RFC 9110 §15.5.9：服务器 SHOULD 发送 close，「因为 408 意味着服务器决定关闭连接，而不是继续等待」。原模型在 `Should` 等级下允许 408 之后继续读（`E_goes`、`E_waits`）。从定义看，用 408 代替 414 也能满足 HS291 那条运行各步的条件；这一点没有写成见证，是未经证明的判断。

处置原则：

- 第 2 项改基础定义。这是一次放宽：原有运行全部仍是运行，原定理全部保持陈述。
- 第 1、3 项不改基础关系，改为在 HF 的运行上给出 RFC 合规子域 `RfcServer`，形式与 `HFExpectConn.EPath` 相同。
- #706 的原证明在 HF 域中继续成立，作为过度近似域上的回归材料保留。

在子域中：

- 413、414、431 都按已确定的方法定界。还能成为 HEAD 的报文，按 HEAD 定界，因而没有正文（`rfc_limit_framed`、`rfc_limit_head`）。
- `Should` 等级的 408 是最后一条记录，连接到期关闭，之后不再读取（`rfc_late_halts`）。
- HS291 的配置不在子域中（`short_not_ok`）。

**剩下的情形（O51d）。** 在任何方法确定之前就作出的拒绝，没有可以用来定界的方法，例如：

- 对已不可能合法的请求行开头回 400 或 301；
- `Should` 以下等级的 408。

它的正文是否违反 §9.3.2，取决于报文最终是什么，而服务器作决定时无从得知。所以这是对联合运行的条件，要拿客户端实际的请求来判断，不是对服务器那一步的条件。HS 的 `HSRefuse.HeadKnown` 就是这样一个条件。它比 §9.3.2 稍强：§9.3.2 只要求没有正文，`HeadKnown` 要求按 HEAD 定界。

### 0.1 逐项裁决

| 编号 | 问题 | 裁决 | 依据与形式化 |
| --- | --- | --- | --- |
| O51a | 任意 `limits` 是否过度近似 | **是，明确为过度近似并给出子域。** 基础关系不变；`LimitsOk lv lim` 要求每个限制都有它的协议对象 | RFC 9112 §3，RFC 9110 §5.4、§15.5.14、§15.5.15；`HFLimits.LimitsOk`、`no_limits_ok`（没有限制的服务器满足它，原有不用限制的运行都在子域中） |
| O51b | 414 是否需要已观察到请求目标与超限证据 | **需要请求目标已开始到达；阈值由服务器决定。** `Basis414`：方法已确定，其后有空白和至少一个目标字节。`Should` 等级还要求收到的请求行超过 8000 字节（§3「RECOMMENDED … 至少支持 8000 字节的请求行」） | `HFLimits.Basis414`、`TargetBegun`、`LineOver`、`should_414_long` |
| O51c | 413、414、431 是否分别需要证据 | **需要，各自对应自己的对象。** 431：请求行已完整，字段行已开始（`Basis431`；RFC 9110 §5.4 说的是请求头部字段）。413：头部已完整，并且它的定界表明有内容（分块，或非零的 Content-Length；`Basis413`）。三者都推出方法已确定 | `HFLimits.Basis431`、`Basis413`、`basis_fixed` |
| O51d | 方法未识别时，提前拒绝的正文与定界义务 | **方法已确定时，按这个方法定界**（RFC 9112 §6.3 第 1 项按请求的方法定界响应，RFC 9110 §9.3.2）：`RfcEntry` 的第一条。**方法未确定时，RFC 没有给服务器一条可在决定时检查的规则**，义务属于联合运行，见第 0 节「剩下的情形」 | `HFLimits.RfcEntry`、`rfc_limit_framed`、`rfc_limit_head`；联合条件 `HSRefuse.HeadKnown` |
| O51e | `AnswersFor` 对方法未知的抽象是否充分 | **不充分，已修正。** 原定义把「请求行未完整」等同于「方法未知」，排除了对目标很长的 HEAD 回应一个按 HEAD 定界的 414。新定义在请求行未完整时，允许按已确定的方法定界（`MethodFixed`：报文还能成为的每一个请求行都有这个方法）。原来的选择都保留 | `HFDuplex.MethodFixed`、`AnswersFor`；`HFLimits.rfc_answers`（子域要求的定界总是基础关系允许的）；`HFDuplex.refused_method`、`HFServerConn.idle_framed` 陈述不变 |
| O51f | `Should` 等级能否代表相关义务已全部满足 | **不能。** 本次审查范围内缺两条：408 的关闭（§15.5.9 SHOULD），以及请求行 8000 字节的 RECOMMENDED。两条都放进子域。复核过、不缺的一条：§2.2「不符合文法的字节 SHOULD 回 400 并关闭」，见第 2 节 | `HFLimits.RfcEntry` 的第二条、`rfc_late_halts`、`Basis414` 的 `Should` 条件 |
| O51g | 维持、修正或明确过度近似 | 见下表 | |

| 对象 | 处置 |
| --- | --- |
| `HFServerRead.limits`、`Refusal`、`Spec.Allowed` 的 413/414/431 分支 | 维持定义，明确为过度近似；子域条件 `LimitsOk` |
| `HFDuplex.AnswersFor` | 修正（放宽），新增 `MethodFixed` |
| `Should` 等级的 408 | 维持基础定义，明确为过度近似；子域条件 `RfcEntry` |
| 方法未确定时的拒绝正文 | 维持定义；义务登记为联合运行条件，由 HS 的 `HeadKnown` 承载 |

## 1. 规范原文

- RFC 9112 §3：「A server that receives a request-target longer than any URI it wishes to parse MUST respond with a 414 (URI Too Long) status code.」「It is RECOMMENDED that all HTTP senders and recipients support, at a minimum, request-line lengths of 8000 octets.」
- RFC 9110 §15.5.15：414 表示服务器拒绝服务这个请求，「because the target URI is longer than the server is willing to interpret」。
- RFC 9110 §5.4：「A server that receives a request header field line, field value, or set of fields larger than it wishes to process MUST respond with an appropriate 4xx (Client Error) status code.」
- RFC 9110 §15.5.14：413 表示「the request content is larger than the server is willing or able to process」。
- RFC 9110 §15.5.9：「The server SHOULD send the "close" connection option … since 408 implies that the server has decided to close the connection rather than continue waiting.」
- RFC 9110 §9.3.2：「The HEAD method is identical to GET except that the server MUST NOT send content in the response.」
- RFC 9112 §6.3 第 1 项：对 HEAD 请求的响应，在头部之后的第一个空行结束，不论其中有哪些字段。
- RFC 9110 §2.3（length requirements）与 §17.5：长度限制随部署而定；服务器可以拒绝目标过长或内容过大的报文。

这些文字给了服务器选择阈值的自由，没有给它在对象出现之前就宣告超限的自由。§9.3.2 的义务针对实际的 HEAD 请求，与服务器什么时候作决定无关。

## 2. 定义

### 2.1 方法已确定（`HFDuplex.MethodFixed`）

```
MethodFixed x m :=
  (exists y t v x1, ReqStart lenient_req (x ++ y) (m, t, v) x1) /\
  (forall y m' t v x1, ReqStart lenient_req (x ++ y) (m', t, v) x1 -> m' = m)
```

意思是：请求行还能到来，而且 `x` 还能成为的每一个请求行，方法都是 `m`。定义用的是 HF 自己的请求行关系（宽松档），不另写词法，所以与 `ReqStart` 一致：

- 请求行已完整时，它的方法就是确定的方法（`HFLimits.method_fixed_start`）；
- 只收到 `HE` 时，方法不确定，因为可以补成 HEAD，也可以补成 HEX（`HFLimits.he_unfixed`）。

`AnswersFor x m` 的第二条从「请求行读不出来，就不按 HEAD 或 CONNECT 定界」改为：请求行读不出来时，要么不按 HEAD 或 CONNECT 定界，要么 `x` 不是空白、且按已确定的方法 `m` 定界。原选项全部保留，所以这是放宽。用到 `AnswersFor` 的两条引理 `refused_method`、`idle_framed` 陈述不变：

- 空白输入的方法不可能确定；
- 方法确定时，它就是客户端请求的方法。

### 2.2 限制的对象（`HFLimits.LimitBasis`）

| 状态 | 证据 | 推出 |
| --- | --- | --- |
| 414 | `Basis414`：方法已确定；空行与空白之后，有方法、至少一个空白、至少一个目标字节（`TargetBegun`）；`Should` 时收到的请求行超过 8000 字节（`LineOver 8000`） | 方法已确定，输入不是空白 |
| 431 | `Basis431`：请求行已完整，其后第一个字节既不是 CR 也不是 LF（字段行已开始） | 同上 |
| 413 | `Basis413`：头部已完整；`req_kind` 不是 `KEmpty`；`KCount` 时有一个 Content-Length 值含非零数字 | 同上 |

`LimitsOk lv lim := forall st u, limit st -> lim st u -> LimitBasis lv st u`。这是对服务器配置的条件，不是对单步的条件。阈值仍是服务器的选择。证据只是必要条件：RFC 要求超限的对象已经出现，HF 不替服务器选阈值。

### 2.3 记录拒绝的那一步（`HFLimits.RfcEntry`）

`W_take` 记录 `Refused st f` 时，在当时的输入 `x` 上要求：

1. `x` 不是空白、且方法已确定为 `f'` 时，`f = f'`；
2. `st = 408` 且服务器的等级是 `Should` 时，这一步之后进入 `Halted`，连接到期关闭（`b = true`）。由 `HFServerConn.W_answer` 的关闭条件，到期的最后一组告诉客户端 close。

其他步骤不受约束（`rfc_quiet`）。`RPath c ss` 是每一步都满足 `RfcEntry` 的 `SStep` 运行（`rpath_srun`）；`RfcServer c ss := LimitsOk (k_lv c) (k_lim c) /\ RPath c ss`。

**§2.2 复核。** RFC 9112 §2.2 要求：服务器收到「除健壮性例外之外不符合 HTTP 报文文法」的字节时，SHOULD 回 400 并关闭。原模型在 `Should` 等级下已经排除了 `ST_adrift`（不知道下一条报文从哪里开始还继续读）。`ST_drain` 只在之后能读过这条报文（`Passed`，宽松档的头部）时成立，那时报文在健壮性例外内符合文法，不属于 §2.2 这句话的范围。所以这里不缺条件。

## 3. 定理

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFLimits.basis_fixed` | 有证据的 413、414、431，限制成立时方法已确定，输入不是空白 | `limit st` |
| `HFLimits.rfc_limit_framed` | 子域中日志里的 413、414、431，按报文还能成为的每一个请求行的方法定界 | `RfcServer` |
| `HFLimits.rfc_limit_head` | 报文还能成为 HEAD 时，按 HEAD 定界，响应没有正文（`no_body`） | 同上 |
| `HFLimits.rfc_late_halts` | `Should` 等级的 408 是最后一条记录，之后 `Halted`、到期关闭 | `RPath` |
| `HFLimits.should_414_long` | `Should` 等级的 414 证据要求输入超过 8000 字节 | `obeys lv Should` |
| `HFLimits.no_limits_ok`、`rfc_answers`、`rfc_quiet` | 没有限制的配置满足 `LimitsOk`；子域要求的定界总是 `AnswersFor` 允许的；不记录拒绝的步骤不受约束 | 无 |
| `HFLimits.he_unfixed`、`short_not_ok` | 只收到 `HE` 时方法不确定；在 `HE` 上成立的限制没有证据，配置不满足 `LimitsOk` | 无 |

## 4. #706 的回归材料

HS291 的见证（`HSIdle.lim_pre2`、`head_desync_run`、`should_head_desync`）在 HF 域中仍然成立：基础关系只放宽了，没有收窄。它作为过度近似域上的回归材料保留。

- 在子域中，它的配置被 `short_not_ok` 排除。HS 的 `pre2` 是 `firstn 2 (ser head_q)`，应当等于 `B "HE"`，HS 可以用一次计算确认后直接引用。
- `answers_pre2` 证明 `AnswersFor pre2 as_get` 的第二个分支，现在要先选左支。#706 合入新 main 时，这一行需要加一个 `left`，陈述不变。
- 用 408 代替 414 的同类运行（`E_waits` 加 `ST_drain`，`Should` 等级），从定义看在原模型中各步都允许，但本审查没有把它写成具体见证，这一点未经证明。即使可达，它在子域中也被 `RfcEntry` 的第二条排除（`rfc_late_halts`）。

所以 HS 的结论表应写成：HF 域中 `NO` 成立；RFC 合规子域中，这条运行的两种来源（限制、408）都被排除。子域中是否还有别的失步，是 HS309、HS310 的问题，本审查不作判断。

## 5. 影响说明

| 范围 | 变化 | 影响 | 处理 |
| --- | --- | --- | --- |
| `HFDuplex.AnswersFor` | 放宽：请求行未完整、方法已确定时，可以按这个方法定界 | 原有运行全部仍是运行；构造 `AnswersFor` 的证明在第二条加 `left`；拆开 `AnswersFor` 的证明要处理新分支 | `answers_for`、`refused_method`、`idle_framed` 已改，陈述不变；`SNConn.answers_of` 不需要改 |
| HS 文件 | `HSIdle.lax_crossing_run` 中一行证明改用 `idle_framed` | 陈述不变，HS 定理数目不变 | 已改；HS 的冻结文本不变 |
| #706（未合入） | `answers_pre2` 的第二分支要加 `left` | 陈述不变，见证在 HF 域中仍成立 | 交 HS 在合入新 main 时处理 |
| `HFServerRead.limits`、`Refusal`、`Spec.Allowed` | 不变 | 无 | 子域条件 `LimitsOk` |
| `HFServerConn.Ends`、`SStep` | 不变 | 无 | 子域条件 `RfcEntry` |
| SD-II、IV、实现模型 | 不变 | 不用新分支的证明不受影响 | 已编译 `HFDuplex` 的全部 58 个反向依赖 |

## 6. 合法性、充分性、可组合性

1. **合法性。** 子域条件都来自 RFC 原文的义务：413、414、431 的对象，408 的 close，HEAD 的正文。阈值和是否设限仍由服务器决定。放宽的 `AnswersFor` 允许的是 RFC 要求的选择（§9.3.2、§6.3 第 1 项）。没有为了让 HS 的定理成立而改基础语义：基础关系只放宽了。
2. **充分性。** 子域不拿走 RFC 允许的行为：
   - 没有限制的服务器在子域中（`no_limits_ok`）；
   - 子域要求的定界总是基础关系允许的（`rfc_answers`）；
   - 不记录拒绝的步骤不受约束（`rfc_quiet`）；
   - 有对象证据的限制都保留；
   - 方法未确定时的拒绝不受第一条约束。

   覆盖是部分的：方法未确定时拒绝的正文义务不在服务器一侧（第 0 节「剩下的情形」）；413 的证据不区分「声明的长度超限」与「已收到的内容超限」；431 只看头部字段，不看尾部字段。
3. **可组合性。**
   - `RPath` 是 `SStep` 的运行（`rpath_srun`），HF-III-C 到 HF-III-H1 关于 `SRun` 的结论全部继承。
   - `RfcEntry` 与 `HFExpectConn.ExpectStep` 约束的是不同的步骤，可以合取：前者只约束记录 `Refused` 的步骤，后者只约束记录 `Took` 的步骤。本审查没有写出合取后的路径。
   - 联合运行中，客户端一侧的条件仍由 HS 的 `HeadKnown` 表达。本审查没有改变它的地位，只说明它在 RFC 中的依据是 §9.3.2 与 §6.3 第 1 项。

## 7. 交给 HS

- HS309：`RfcServer` 是 RFC 合规子域在服务器一侧的部分。HS 在子域中重新判定 HS274、HS291 时，可以：
  - 用 `rfc_limit_head` 推出限制拒绝的 `HeadKnown`；
  - 用 `rfc_late_halts` 排除 408 之后继续读。
- HS310：HS274 是否用到限制或 408，由 HS 复核。没有用到的话，它在子域中的判定不受本审查影响。
- 方法未确定时的拒绝，仍需 `HeadKnown` 或与它等价的联合条件。
