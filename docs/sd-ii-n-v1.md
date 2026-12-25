# SD-II-N 报告：R3keep 在请求目标上的独立安全语义（第一轮）

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

本轮只研究请求目标（SD344–SD347 的目标部分）。源码是 `theories/SNTarget.v`，登记是 `evidence/sd-ii-n/target.json`，检查程序是 `scripts/check-sd-ii-n.py`。全部定理在全局上下文下闭合（Print Assumptions）。

## 0. 结论

研究问题是 $\neg R3keep(e) \Rightarrow IndependentSemanticViolation(e)$ 是否成立。对请求目标，两个方向都不成立，而且这是 `R3keep` 的实质缺陷，不是表示细节。

1. **违反不可靠。** 线路一跳上（不授予任何方面，`R3keep` 与 `R3sem` 等价）有四种 RFC 合法的规范化违反 `R3keep`，但最终资源身份不变：空路径的绝对形式目标改为 `/`（`empty_path_misjudged`，这是 RFC 9112 §3.2.1 的强制行为）、默认端口省略（`port_misjudged`）、点段去除（`dot_misjudged`）、查询中非保留字符的解码（`query_misjudged`）。一般形式是 `r3keep_not_violation`。
2. **保证不完整。** `http://a/x` 读成 `https://a/x` 满足 `R3keep` 与 `R3sem`，但按 RFC 9110 §4.2.2 指向另一个资源（`scheme_missed`，一般形式 `r3keep_not_guarantee`）。
3. **成立的部分。** 目标的三个规范形方面一致且方案一致时，资源身份一致（`keep_target_sound`）。所以在不授予目标方面的一跳上，`R3keep` 漏掉的身份改变只有方案（`keep_target_scheme`）。
4. **授权改写。** 授予了目标方面的一跳上，`R3keep` 对目标没有任何约束：`SMCore.gw_misdeclared` 把 `/a` 改成 `/b`，满足替换子句 `R3t`，违反按声明改变 `R3tdecl`（`gw_tdecl`）；`HIHttp.prefix_step` 的 "/app/" 网关两者都满足（`app_tdecl`）。
5. **候选替换。** `R3t`：目标方面（权威、路径、查询与 Host 字段）不再逐方面比较规范形，而在不授予目标方面时要求资源身份 `tid` 不变。四种合法规范化满足它，方案改变违反它（`r3t_fixes`）；`R3keep` 加方案不变推出它（`r3keep_r3t`）；它的目标部分的违反恰好是资源身份改变（`r3t_target`）；非目标方面的违反与 `R3keep` 相同（`r3t_differs`）。

这些表示缺口在 SD-II-C 已经登记为 `hnf` 的覆盖范围（`HITarget.coverage`）。SD-II-M 报告与入口文档的局限说明写的是“`R3keep` 的命题 A 没有找到 RFC 合法反例”，这与 `HITarget.coverage` 不一致，本轮改正。新的内容是：证明这些缺口对 `R3keep`、`R3sem` 判断的后果，指出其中一个是 RFC 强制行为，发现方案改变是漏判，并给出替换子句及其性质。

## 1. 独立陈述的保证（SD344）

`tid sc v` 只由 RFC 条款构造，不使用 `HIHttp.hnf` 的目标方面：

| 部分 | 构造 | 依据 |
| --- | --- | --- |
| 方案 | http(s) 绝对形式目标的方案，小写；否则是部署给本组件的方案 `sc` | RFC 9112 §3.3；RFC 9110 §4.2.2 |
| 权威 | 目标优先于 Host（`HIHttp.auth_of`），小写，省略默认端口与空端口 | RFC 9112 §3.2.2；RFC 9110 §4.2.3；RFC 3986 §6.2.3 |
| 路径 | 百分号编码规范化（`HIHttp.pnorm`），空路径视为 "/"，去除点段 | RFC 3986 §6.2.2.1–§6.2.2.3、§5.2.4；RFC 9110 §4.2.3 |
| 查询 | 百分号编码规范化 | RFC 3986 §6.2.2.2 |

RFC 9110 §4.2.3 说，规范化后等价的 URI 可以认为指向同一个资源。`TKept sa sb a b` 表示 `b` 指向 `a` 所指的资源。目标方面 `tgt` 包括 `HAuth`、`HPath`、`HQuery` 与 Host 字段，因为 Host 字段的含义只是权威（RFC 9110 §7.2）。

范围：类似 GET 的目标。OPTIONS 的 "*" 与 CONNECT 的权威形式不在范围内。

## 2. 具体 HTTP 消息（SD345）

全部在线路一跳上（策略 `hpol hid`，不授予任何方面，执行 `e2 a b`）。

| 定理 | 写出 | 读到 | `R3keep` | 身份 | 判断 |
| --- | --- | --- | --- | --- | --- |
| `scheme_missed` | `GET http://a/x` | `GET https://a/x` | 成立 | 改变 | 漏判 |
| `empty_path_misjudged` | `GET http://a` | `GET /`，Host a | 不成立 | 不变 | 误判（RFC 强制行为） |
| `port_misjudged` | Host `a:80` | Host `a` | 不成立 | 不变 | 误判 |
| `dot_misjudged` | `/a/../b` | `/b` | 不成立 | 不变 | 误判 |
| `query_misjudged` | `/x?a=%7E` | `/x?a=~` | 不成立 | 不变 | 误判 |
| `absolute_kept` | `GET http://A/x` | `GET /x`，Host a | 成立 | 不变 | 正确 |

这些规范化是否在某个实现中出现，不在本项目范围内。这里只证明定义对这些消息的判断。

## 3. 合法规范化与授权改写（SD346）

- 合法规范化：本身不改变资源身份，所以不需要授予，`R3t` 不把它当作违反（`r3t_fixes`）。
- 授权改写（Gateway 按部署声明映射路径）：改变资源身份，必须授予目标方面。此时 `R3t` 与 `R3keep` 一样不约束目标，`R3tdecl` 要求结果的身份是声明的改写结果的身份。`gw_tdecl` 是“允许修改”与“任意修改”的区别：`R3t` 成立，`R3tdecl` 不成立。

`R3tdecl` 是 `SMCore.AsDeclared` 在目标上按资源身份的形式。按 SD340 的裁决，`AsDeclared` 是策略执行正确性规约，不在核心中。本轮不改变这一点。是否让目标的 `R3tdecl` 进入核心，需要用户裁决（见第 6 节）。

## 4. 违反可靠性（SD347）

| 方向 | 结论 | 定理 |
| --- | --- | --- |
| $\neg R3keep \Rightarrow$ 身份改变 | 不成立 | `r3keep_not_violation` |
| $R3keep \Rightarrow$ 身份保持 | 不成立 | `r3keep_not_guarantee` |
| 目标方面一致且方案一致 $\Rightarrow$ 身份保持 | 成立 | `keep_target_sound`、`keep_target_scheme` |
| $\neg R3t$ 的目标部分 $\Leftrightarrow$ 身份改变（不授予目标方面时） | 成立 | `r3t_target`、`r3t_fixes` |

## 5. 历史覆盖回归

基线维持：研究范围 47，定义层覆盖 21，Kettle 子集 16/24，限定历史对应 4，条件性历史对应 1，直接依据 Kettle 事实的限定对应 2。

本轮只涉及 `R3keep`。SD-II-M 中依据 `R3keep` 的单元是 PH-10、PH-24、PH-29、PH-30，都是定义层判断。它们的差异在方法、内容或字段上，`R3t` 与 `R3keep` 对这些方面的判断相同（`r3t_differs`）。如果差异的字段是 Host，则 `auth_of` 不同，`tid` 也不同。四项依据保持，证据等级不变。限定历史对应与条件性历史对应只依据 `R1t` 与 `R7p`，不受影响。

## 6. 五个问题

1. **改善了哪项安全定义？** 请求目标的语义保证：`R3keep` 的目标部分换成资源身份 `tid`（候选 `R3t`）。
2. **哪种违反获得了新的独立安全意义？** `R3t` 目标部分的违反就是 RFC 9110 意义下的资源身份改变（`r3t_target`）。
3. **哪些正常行为误判得到解决或被发现？** 发现并解决四种合法规范化的误判，其中一种是 RFC 9112 §3.2.1 的强制行为；发现方案改变的漏判。
4. **新增了哪些严格历史对应？** 没有。
5. **HS 获得了哪些可以直接使用的成果？** `tid`、`TKept` 与 `R3t` 可以作为请求目标保持的证明目标。HF 的目标语义可以通过 `HITarget.tsem` 接口接入，但需要加入方案，这是 `HITarget` 已经指出的更宽接口。

需要用户裁决：

- `R3t` 是否替换 DCore v0.2 中 `R3keep` 的目标部分。建议替换，理由是第 0 节第 1、2、5 条。
- 授予目标方面的一跳上，是否把 `R3tdecl` 纳入核心。建议暂不纳入，保持 SD340 的分层，只在报告中说明此处核心不提供目标保证。

## 7. 局限

- `sc` 是外部给定的方案。TLS 终止后方案改变的情形没有建模。
- 不覆盖 OPTIONS "*" 与 CONNECT。
- 字段与消息内容两个方向本轮没有研究。
- HF 的目标语义尚未接入 `tid`。
- 规范化等价只采用 RFC 9110 §4.2.3 列出的方法。HTTP 不要求某一种等价方法，更粗的等价（例如大小写不敏感的路径）不在本轮范围内。

## 8. 任务状态

| 任务 | 状态 |
| --- | --- |
| SD344 独立陈述 R3keep 保护的语义保证（目标） | 完成 |
| SD345 具体 HTTP 消息 | 完成 |
| SD346 合法规范化与授权改写 | 完成（目标） |
| SD347 违反可靠性 | 完成（目标） |
| SD348 复用已有成果 | 部分：复用 `HITarget.coverage`、`HIHttp.prefix_step`、`SMCore.gw_misdeclared`、`SMCore.r3keep_wire` |
| SD341、SD342、SD343 | 未开始 |

SD-II-O 的 SD351、SD352、SD354 本轮没有开始。
