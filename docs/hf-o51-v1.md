# HTTP 协议形式化 HS-O51：请求限制与提前拒绝的规范充分性审查

HF 的最终目标、验收标准与里程碑见 [`hf-goals.md`](hf-goals.md)。本审查由 HS291 交叉评审（PR #706）第四节交给 HF，独立于 HS292 进行。审查只依据 RFC 9110、RFC 9112 原文，不以恢复 HS 的安全定理为目标。规范义务按目标版本核对：RFC 7230–7235 中已删除或改变的要求不引用（第 0.2 节 HF-F103）。

HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCheck HFClient HFClientConn HFClientRead HFConditional HFConn HFConnEx HFContext HFDecode HFDuplex HFDuplexEx HFExact HFExchange HFExpect HFExpectConn HFExpectConnEx HFExpectEx HFField HFFlow HFFlowEx HFGenerate HFGiven HFIncr HFLife HFLimits HFLookup HFMedia HFMessage HFMethod HFMulti HFMultiEx HFMultipart HFNegotiate HFNegotiated HFOctets HFOrigin HFPartial HFPercent HFPersist HFPipe HFProcessing HFProxy HFProxyRun HFProxyRunEx HFReceive HFRegress HFRelay HFRepr HFRequestFields HFResource HFResponseFields HFRole HFRouted HFSend HFSeq HFServerConn HFServerRead HFStatus HFSwitch HFSwitchEx HFSyntax HFTarget HFTargetUri HFTrailer HFTrip HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits = 2650 -->共 2650 条，全部不含公理。

| 文件 | 内容 |
| --- | --- |
| `theories/HFDuplex.v` | 新定义 `MethodFixed`：已到达的字节确定了方法。`AnswersFor` 放宽：请求行未完整但方法已确定时，拒绝可以按这个方法定界 |
| `theories/HFServerConn.v` | `idle_framed` 的证明随之调整，陈述不变 |
| `theories/HFLimits.v`（新） | 超限的外部契约 `LimitExceeded` 与协议对象的必要条件 `LimitBasis`、配置条件 `LimitsOk`；请求行支持能力 `LineSupport`；记录拒绝那一步的条件 `RefusalEntry` 与路径 `RefusalPath`、`RfcRefusalPath`；按日志序号的来源定理；策略 `CloseOn408`；一条实际触发 414 的运行；HS291 配置的回归 |
| `theories/HSIdle.v` | `lax_crossing_run` 的一行证明改用 `HFServerConn.idle_framed`，陈述不变 |

## 0. 结论

HS291 的运行依赖两处：一处是 HF 对 RFC 的过度近似，一处是 HF 的表达不足。

1. **限制没有协议对象（过度近似）。** `HFServerRead.limits` 是任意谓词，见证用的限制在只收到 `HE` 两个字节时就宣告请求目标超长。RFC 9112 §3 的 414 是对「收到的请求目标比它愿意解析的任何 URI 都长」的回应。长度阈值和是否超限由服务器判断，但请求目标必须已经开始到达。
2. **方法已到时不能按它定界（表达不足）。** `HFDuplex.AnswersFor` 只从完整的请求行读方法。414 常常发生在请求行没有收完时（目标太长），所以一个目标很长的 HEAD 请求，原模型只允许把 414 按「不是 HEAD」定界。这样定界的 414 一旦带正文，就违反 RFC 9110 §9.3.2（HEAD 的响应不得有正文）。原模型里没有任何符合 RFC 的选择可用，这是缺陷，不是过度近似。

处置原则：

- 第 2 项改基础定义。这是一次放宽：原有运行全部仍是运行，原定理全部保持陈述。
- 第 1 项不改基础关系，改为在 HF 的运行上给出拒绝与限制的条件集合 `RfcRefusalPath`，形式与 `HFExpectConn.EPath` 相同。它只是本审查表达的那部分服务器侧 RFC 条件，不是完整的 RFC 合规服务器执行域（第 0.3 节列出没有纳入的条件）。
- #706 的原证明在 HF 域中继续成立，作为过度近似域上的回归材料保留。

在 `RfcRefusalPath` 上：

- 日志中第 `i` 条记录如果是拒绝，可以找到产生它的那一步和当时的输入。如果是限制拒绝，当时有超限判断和协议对象。那个输入还能成为 HEAD 时，这条拒绝按 HEAD 定界，因而没有正文（`refusal_source`、`rfc_limit_head`）。
- 有一条实际触发 414 限制的运行满足全部条件（`limit_run`）。
- HS291 的配置不满足 `LimitsOk`（`short_not_ok`）。

这只排除了 HS291 的那条反例。修正后的条件下，响应归属是否成立，`HeadKnown` 能否去掉，仍由 HS 独立判定（OPEN）。

**剩下的情形（O51d）。** 在任何方法确定之前就作出的拒绝，没有可以用来定界的方法，例如对已不可能合法的请求行开头回 400 或 301，或请求级的 408。它的正文是否违反 §9.3.2，取决于报文最终是什么，而服务器作决定时无从得知。所以这是对联合运行的条件，要拿客户端实际的请求来判断，不是对服务器那一步的条件。HS 的 `HSRefuse.HeadKnown` 就是这样一个条件。它比 §9.3.2 稍强：§9.3.2 只要求没有正文，`HeadKnown` 要求按 HEAD 定界。

### 0.1 逐项裁决（按首次评审修订）

| 编号 | 问题 | 裁决 | 依据与形式化 |
| --- | --- | --- | --- |
| O51a | 任意 `limits` 是否过度近似 | 是，明确为过度近似（已批准）。基础关系不变。超限判断是外部契约 `LimitExceeded`，HF 只要求协议对象存在（`LimitsOk`） | RFC 9112 §3，RFC 9110 §5.4、§15.5.14、§15.5.15；`HFLimits.LimitExceeded`、`LimitsOk`、`no_limits_ok` |
| O51b | 414 是否需要已观察到请求目标与超限证据 | 需要请求目标已开始到达、方法已确定（`Basis414`）。是否超限由服务器判断（`LimitExceeded`）。8000 字节是请求行的处理能力，不是 414 的必要条件，单独作为配置条件 `LineSupport` | `HFLimits.Basis414`、`TargetBegun`、`LineSupport` |
| O51c | 413、414、431 是否分别需要证据 | 各自需要自己的对象，作为必要条件：431 要求请求行已完整、字段行已开始；413 要求请求行已完整（不要求头部完整，也不要求已看到定界字段）。超限本身登记为外部契约 | `HFLimits.Basis431`、`Basis413`、`basis_fixed` |
| O51d | 方法未识别时，提前拒绝的正文与定界义务 | 方法已确定时，按这个方法定界（RFC 9112 §6.3 第 1 项，RFC 9110 §9.3.2）。方法未确定时，义务属于联合运行（已批准）。**审计状态（2026-12-30，HSD-III-B）：用户裁决以 H₁ 为完整 RFC 合规域的主要解释**，即 §9.3.2 对实际 HEAD 请求的响应一律适用；服务器知识解释 H₀ 保留为平行研究域，`AnswersFor` 不改；H₁ 的形式化及其与 `HeadKnown` 的关系未证（[`hs-domain-iii-b-v1.md`](hs-domain-iii-b-v1.md)） | `HFLimits.RefusalEntry`、`refusal_source`、`rfc_limit_head`；联合条件 `HSRefuse.HeadKnown` |
| O51e | `AnswersFor` 对方法未知的抽象是否充分 | 不充分，已修正（已批准） | `HFDuplex.MethodFixed`、`AnswersFor`；`HFLimits.rfc_answers` |
| O51f | `Should` 等级能否代表相关义务已全部满足 | 本审查范围内只发现一条：请求行至少支持 8000 字节（RFC 9112 §3 RECOMMENDED），作为配置条件 `LineSupport`，不进入默认条件集合。原报告列出的 408 关闭义务引用错误，已撤回（HF-F103）。复核过、不缺的一条：§2.2「不符合文法的字节 SHOULD 回 400 并关闭」，见第 2.4 节 | `HFLimits.LineSupport` |
| O51g | 维持、修正或明确过度近似 | 见下表 | |

| 对象 | 处置 |
| --- | --- |
| `HFServerRead.limits`、`Refusal`、`Spec.Allowed` 的 413/414/431 分支 | 维持定义，明确为过度近似；超限是外部契约，协议对象由 `LimitsOk` 要求 |
| `HFDuplex.AnswersFor` | 修正（放宽），新增 `MethodFixed` |
| 请求级 408 之后继续读 | 维持。RFC 9110 没有要求关闭；关闭是可选策略 `CloseOn408` |
| 连接级空闲 408（`HFSeq.Idled`） | 维持 HS-O44 已批准的建模：之后关闭 |
| 方法未确定时的拒绝正文 | 维持定义；义务登记为联合运行条件，由 HS 的 `HeadKnown` 承载 |

### 0.2 首次评审（17:05）的整改

| 编号 | 问题 | 整改 |
| --- | --- | --- |
| HF-F103（P0） | 「408 SHOULD 发送 close」引自 RFC 9110 §15.5.9，实际出自 RFC 7231 §6.5.7，RFC 9110 已删除。HS-O44d 已经裁决过一次 | 引用删除。核对 RFC 9110 §15.5.9 原文：只说明 408 的含义（服务器在愿意等待的时间内没有收到完整请求），以及客户端可以重发、连接不可用时用新连接。默认条件集合中不再要求请求级 408 关闭。原条件改为独立的策略 `CloseOn408`，对应定理 `late_halts`。连接级空闲 408 的关闭建模不变。RFC 9112 §9.3（读完正文或在响应后关闭）、§9.6（决定关闭的一方应当告知对端）推不出「请求级 408 在决定时就进入 `Halted`」，回复 408 后读完剩余请求的运行仍是合法运行 |
| HF-F104（P1） | 把 8000 字节请求行推荐值当作全部 414 的必要条件 | 删除。`Basis414` 只要求方法已确定、目标已开始。请求行支持能力单独作为配置条件 `LineSupport n lim`：在 `lim 414 u` 时，`u` 还能成为的每一个合法请求行都长于 `n` 字节。所以服务器可以在已收到的目标加上请求行剩余必需的结构必定超过 `n` 时提前拒绝 |
| HF-F105（P1） | 协议对象存在不等于已超限；`Basis413` 要求头部完整；`nonzero_cl` 未证明是合法的非零长度 | `LimitBasis` 只作必要条件。超限是外部契约 `LimitExceeded lim st u`：输入是状态码和已到达的字节，含义是服务器判断对象超过了它愿意处理的大小，可信边界是服务器的配置，HF 不检查。`Basis413` 改为请求行已完整，`nonzero_cl` 删除。充分性声明改正，见第 6 节 |
| HF-F106（P1） | `rfc_limit_head` 只给出某个存在的输入，没有连接到记录序号与产生它的步骤 | 新定理 `refusal_source`：日志第 `i` 条是 `Refused st f` 时，路径上有相邻的两个状态 `t`、`t'`，`SStep c t t'` 这一步把这条记录加在第 `i` 位，它在输入 `s_in t` 上满足 `MayRefuse`。方法已确定时按它定界。是限制拒绝时，`s_in t` 有一个前缀满足超限判断与协议对象，`s_in t` 还能成为的每一个请求行的方法都是 `f`。`rfc_limit_head` 改为由它推出。客户端请求与 `s_in t` 的对应留给 HS |
| HF-F107（P1） | `RfcServer` 的名字说多了；没有实际触发限制的见证 | 改名为 `RfcRefusalPath`（路径 `RefusalPath`，每步条件 `RefusalEntry`），没有纳入的条件列在第 0.3 节。见证 `limit_run`：服务器把 `HEAD /aaaa HTTP/1.1` 的目标判为超限，回 414，按 HEAD 定界，满足 `RfcRefusalPath` |

### 0.3 `RfcRefusalPath` 没有纳入的条件

- 完整的 Expect 合规（`HFExpectConn.EPath` 只是读内容那一步，两者没有合取）；
- 所有提前响应的决定依据（`HFExpectConn.EarlyDec` 是外部关系）；
- 完整的代理转发义务（`HFProxy.FwdReq`、`FwdResp` 不在单个服务器的运行上）；
- 完整的关闭与生命周期契约（`HFExpectConn.ConnSettled` 是完成契约，不证活性）；
- 方法未确定时的联合定界义务（第 0 节「剩下的情形」）；
- 请求行支持能力（`LineSupport`，单独的配置条件）。

## 1. 规范原文

- RFC 9112 §3：「A server that receives a request-target longer than any URI it wishes to parse MUST respond with a 414 (URI Too Long) status code.」「It is RECOMMENDED that all HTTP senders and recipients support, at a minimum, request-line lengths of 8000 octets.」
- RFC 9110 §15.5.15：414 表示服务器拒绝服务这个请求，「because the target URI is longer than the server is willing to interpret」。
- RFC 9110 §5.4：「A server that receives a request header field line, field value, or set of fields larger than it wishes to process MUST respond with an appropriate 4xx (Client Error) status code.」
- RFC 6585 §5：431 表示服务器因请求头字段过大而不愿处理这个请求；可用于字段总体过大，也可用于单个字段过大，后一种情形的响应 SHOULD 指出是哪个字段。§7.3：服务器不必使用 431，受到攻击时可以直接断开连接。
- RFC 9110 §15.5.14：413 表示「the request content is larger than the server is willing or able to process」。
- RFC 9110 §15.5.9：408 表示「the server did not receive a complete request message within the time that it was prepared to wait」；客户端有在途请求时可以重发，连接不可用时用新连接。没有关于 close 的要求（RFC 7231 §6.5.7 的那句已删除）。
- RFC 9110 §9.3.2：「The HEAD method is identical to GET except that the server MUST NOT send content in the response.」
- RFC 9112 §6.3 第 1 项：对 HEAD 请求的响应，在头部之后的第一个空行结束，不论其中有哪些字段。

这些文字给了服务器选择阈值、判断超限的自由，没有给它在对象出现之前就宣告超限的自由。§9.3.2 的义务针对实际的 HEAD 请求，与服务器什么时候作决定无关。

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

`AnswersFor x m` 的第二条从「请求行读不出来，就不按 HEAD 或 CONNECT 定界」改为：请求行读不出来时，要么不按 HEAD 或 CONNECT 定界，要么 `x` 不是空白、且按已确定的方法 `m` 定界。原选项全部保留。

### 2.2 超限与对象（`HFLimits.LimitExceeded`、`LimitBasis`）

`LimitExceeded lim st u := lim st u`，就是服务器配置给出的超限判断。

| 状态 | 必要条件 | 推出 |
| --- | --- | --- |
| 414 | `Basis414`：方法已确定；空行与空白之后，有方法、至少一个空白、至少一个目标字节（`TargetBegun`） | 方法已确定，输入不是空白 |
| 431（RFC 6585 §5） | `Basis431`：请求行已完整，其后第一个字节既不是 CR 也不是 LF（字段行已开始） | 同上 |
| 413 | `Basis413`：请求行已完整 | 同上 |

`LimitsOk lim := forall st u, limit st -> LimitExceeded lim st u -> LimitBasis st u`。

`LineSupport n lim`：`lim 414 u` 时，`u` 加上任何补全、跳过开头的空行之后，只要第一行是合法的请求行，它就长于 `n` 字节。

### 2.3 记录拒绝的那一步

- `RefusalEntry x a`：`a = Refused st f`，并且 `x` 不是空白、方法已确定为 `f'` 时，`f = f'`。
- `RefusalPath c ss`：每一步记录拒绝时都满足 `RefusalEntry` 的 `SStep` 运行（`KeepPath`，`keep_srun`）。
- `RfcRefusalPath c ss := LimitsOk (k_lim c) /\ RefusalPath c ss`。
- `CloseOn408`：可选策略，请求级 408 之后进入 `Halted`、连接到期关闭。不在 `RfcRefusalPath` 中。

不记录拒绝的步骤不受约束（`refusal_quiet`）。

### 2.4 §2.2 复核

RFC 9112 §2.2 要求：服务器收到「除健壮性例外之外不符合 HTTP 报文文法」的字节时，SHOULD 回 400 并关闭。原模型在 `Should` 等级下已经排除了 `ST_adrift`（不知道下一条报文从哪里开始还继续读）。`ST_drain` 只在之后能读过这条报文（`Passed`，宽松档的头部）时成立，那时报文在健壮性例外内符合文法，不属于这句话的范围。所以这里不缺条件。

## 3. 定理

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFLimits.basis_fixed` | 有对象的 413、414、431，方法已确定，输入不是空白 | `limit st` |
| `HFLimits.refusal_source` | 日志第 `i` 条拒绝：产生它的那一步、当时的输入、`MayRefuse`；方法已确定时按它定界；限制拒绝时有超限判断与协议对象，且输入还能成为的每一个请求行的方法都是 `f` | `RfcRefusalPath` |
| `HFLimits.rfc_limit_head` | 限制拒绝的输入还能成为 HEAD 时，按 HEAD 定界，没有正文（`no_body`） | 同上 |
| `HFLimits.limit_run` | 一条触发 414 限制、按 HEAD 定界、满足全部条件的运行 | 具体字节 |
| `HFLimits.late_halts` | 策略之下，请求级 408 是最后一条记录，之后 `Halted`、到期关闭 | `KeepPath CloseOn408` |
| `HFLimits.no_limits_ok`、`rfc_answers`、`refusal_quiet` | 没有限制的配置满足 `LimitsOk`；要求的定界总是 `AnswersFor` 允许的；不记录拒绝的步骤不受约束 | 无 |
| `HFLimits.he_unfixed`、`short_not_ok` | 只收到 `HE` 时方法不确定；在那里成立的限制没有对象 | 无 |

## 4. #706 的回归材料与 HS291 的判断

HS291 的见证（`HSIdle.lim_pre2`、`head_desync_run`、`should_head_desync`）在 HF 域中仍然成立：基础关系只放宽了，没有收窄。它作为过度近似域上的回归材料保留，需注明执行域。

- 它的配置被 `short_not_ok` 排除在 `LimitsOk` 之外。HS 的 `pre2` 是 `firstn 2 (ser head_q)`，应当等于 `B "HE"`，HS 可以用一次计算确认后直接引用。
- `answers_pre2` 证明 `AnswersFor pre2 as_get` 的第二个分支，现在要先选左支。#706 已合入 main，本 PR 合并 main 后在这一行加了一个 `left`，陈述不变。

| 命题 | 结论 |
| --- | --- |
| 原有宽松 HF 域中 HS291 的见证成立 | YES |
| 收到 `HE` 就触发目标长度限制有 RFC 依据 | NO |
| 原 HS291 配置满足 `LimitsOk` | NO |
| `AnswersFor` 原有定义过窄 | YES |
| RFC 9110 要求请求级 408 SHOULD close | NO |
| 修正后的条件下可以去掉 `HeadKnown` | OPEN，由 HS 判定 |

## 5. 影响说明

| 范围 | 变化 | 影响 | 处理 |
| --- | --- | --- | --- |
| `HFDuplex.AnswersFor` | 放宽：请求行未完整、方法已确定时，可以按这个方法定界 | 原有运行全部仍是运行；构造 `AnswersFor` 的证明在第二条加 `left`；拆开它的证明要处理新分支 | `answers_for`、`refused_method`、`idle_framed` 已改，陈述不变 |
| HS 文件 | `HSIdle.lax_crossing_run` 中一行证明改用 `idle_framed` | 陈述不变，HS 定理数目不变 | 已改；hs-freeze 的冻结文本不变 |
| #706（已合入 main） | `HSIdle.answers_pre2` 的第二分支加 `left` | 陈述不变，HS 定理数目不变 | 已改 |
| `limits`、`Refusal`、`Spec.Allowed`、`Ends`、`SStep` | 不变 | 无 | 条件集合 `RfcRefusalPath` |
| SD-II、IV、实现模型 | 不变 | 不用新分支的证明不受影响 | `HFDuplex` 的 58 个反向依赖已编译 |

## 6. 合法性、充分性、可组合性

1. **合法性。** 条件都来自规范原文的义务：413、414 的对象（RFC 9110、RFC 9112），431 的对象（RFC 6585 §5，RFC 9110 §5.4），HEAD 的正文（RFC 9110 §9.3.2）。阈值和超限判断仍由服务器决定。放宽的 `AnswersFor` 允许的是 RFC 要求的选择（§9.3.2、§6.3 第 1 项）。没有为了让 HS 的定理成立而改基础语义，基础关系只放宽了。
2. **充分性。** 证明的是条件的必要性与可满足性，不是「没有排除任何 RFC 允许的行为」：
   - 没有限制的配置在条件集合中（`no_limits_ok`）；
   - 要求的定界总是基础关系允许的（`rfc_answers`）；
   - 不记录拒绝的步骤不受约束（`refusal_quiet`）；
   - 至少有一条实际触发限制拒绝的运行满足全部条件（`limit_run`）。

   没有证明：`LimitBasis` 的三个对象条件恰好是 RFC 允许的最弱条件；`TargetBegun` 的词法与宽松档请求行关系一致（它与 `MethodFixed` 并列要求，没有互推）。覆盖是部分的：
   - 超限本身是外部契约；
   - 方法未确定时的正文义务不在服务器一侧；
   - 431 只看头部字段，不看尾部字段。
3. **可组合性。**
   - `RefusalPath` 是 `SStep` 的运行（`keep_srun`），HF-III-C 到 HF-III-H1 关于 `SRun` 的结论全部继承。
   - `RefusalEntry` 与 `HFExpectConn.ExpectStep` 约束的是不同的步骤，可以合取：前者只约束记录 `Refused` 的步骤，后者只约束记录 `Took` 的步骤。本审查没有写出合取后的路径。
   - `CloseOn408` 是另一种步骤条件，同样用 `KeepPath` 表达。
   - 联合运行中，客户端一侧的条件仍由 HS 的 `HeadKnown` 表达。

## 7. 交给 HS

- HS309：`refusal_source` 给出第 `i` 条拒绝的来源步骤与输入。HS 负责把这个输入与客户端第 `i` 个请求的字节区间对应起来，再用 `rfc_limit_head` 推出限制拒绝的 `HeadKnown`。
- HS310：在修正后的条件下重新判定 HS274、HS291。HS274 是否用到限制或请求级 408，由 HS 复核。请求级 408 之后继续读在 RFC 9110 下是允许的，不能用来排除运行；需要时可以显式加 `CloseOn408` 策略，并注明是策略而不是 RFC 义务。
- 方法未确定时的拒绝，仍需 `HeadKnown` 或与它等价的联合条件。
