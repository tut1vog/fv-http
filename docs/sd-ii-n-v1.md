# SD-II-N 报告：R3keep 在请求目标上的独立安全语义（第一轮，第二次整改稿）

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

本轮只研究请求目标（SD344–SD347 的目标部分）。源码是 `theories/SNTarget.v`，登记是 `evidence/sd-ii-n/target.json`，检查程序是 `scripts/check-sd-ii-n.py`。全部定理在全局上下文下闭合（Print Assumptions）。第 9 节是两次评审（8b4ee5e、ddad677）的整改记录，第 11 节是评审裁决。

## 0. 结论

研究问题是 $\neg R3keep(e) \Rightarrow IndependentSemanticViolation(e)$ 是否成立。对请求目标，两个方向都不成立。

1. **违反不可靠。** 线路一跳上（不授予任何方面，`R3keep` 与 `R3sem` 等价），四种改变违反 `R3keep`，但改变前后的 URI 按 RFC 9110 §4.2.3 等价：空路径的绝对形式目标改为 `/`（`empty_path_misjudged`）、省略默认端口（`port_misjudged`）、去除点段（`dot_misjudged`）、查询中非保留字符的解码（`query_misjudged`）。一般形式是 `r3keep_not_violation`。这里说的是 URI 等价，不是代理都可以这样转发，第 3 节分开说明。
2. **保证不完整。** `http://a/x` 读成 `https://a/x` 满足 `R3keep` 与 `R3sem`，但按 RFC 9110 §4.2.2 指向另一个资源（`scheme_missed`，一般形式 `r3keep_not_guarantee`）。在首轮的 `tid` 下，不授予目标方面的一跳上，`R3keep` 漏掉的身份改变只有方案（`keep_target_scheme`）。
3. **修订后的候选 `R3tc`。** 它由三部分组成：来源存在 `SourceExists`、非目标语义保持 `NonTargetKept`、目标完整性 `TargetIntegrity`。目标身份用 HF 的目标 URI 与规范化（`hident`），并按方案、权威、路径、查询四个组成部分分别授权（`gT`）。
   - 五个首轮对照的判断全部改正：四种等价改变满足它，方案改变违反它（`r3tc_fixes`）。
   - 首轮的 `R3t` 授权过宽：只授予路径就使整个目标失去保护（`tgranted_too_wide`）。`R3tc` 修正了这一点：只改路径的 "/app/" 网关满足它（`app_r3tc`），途中没有任何一步被授予的组成部分在链的两端相同（`r3tc_chain`）。
4. **定义域。** 目标身份可确定（`IdentT`）与请求协议合规（`Compliant`）分开（`host_cases`）。本轮的结论只需要身份可确定，不需要合规，不合规的请求不从执行域中删除。源目标无法确定身份时，`TargetIntegrity` 空真成立，所以另设 `TargetJudged`：没有它时，`R3tc` 只表示“模型能判断的地方没有违反”（`unjudged`）。首轮的 `tid` 是全函数，会把两个都没有权威的请求判为同一身份（`noauth_collide`）。
7. **两个定义互不蕴含。** `R3keep` ⇒ `R3tc` 与 `R3tc` ⇒ `R3keep` 一般都不成立（`keep_tc_apart`：方案改变与点段去除两个对照）。SD347 只完成了旧 `R3keep` 在请求目标上的审查，不宣称 `R3tc` 的全部违反都已有独立安全后果证明。
5. **转发一致性单独形式化。** `fwd_ok` 按转发方向 `fdir` 表达 RFC 9110 §7.7 对代理转发路径与查询的限制。点段与查询两个对照违反它，空路径与端口两个对照满足它（`fwd_cases`）。所以 `R3tc` 接受这四种改变，不会掩盖代理不合规：那属于协议一致性（HF、HS），不属于 `R3tc`。
6. **按声明改变。** 按评审裁决，`R3tdecl` 保留为辅助规约，不进入核心。`gw_tdecl` 与 `app_tdecl` 保留为正式对照。

这些表示缺口在 SD-II-C 已经登记为 `hnf` 的覆盖范围（`HITarget.coverage`）。SD-II-M 局限说明中“`R3keep` 的命题 A 没有找到 RFC 合法反例”与它不一致，本轮已改正。

## 1. 资源身份与定义域（SD344、SDII-F86）

首轮的 `tid sc v` 只由 RFC 条款构造：

| 部分 | 构造 | 依据 |
| --- | --- | --- |
| 方案 | http(s) 绝对形式目标的方案，小写；否则是部署给的 `sc` | RFC 9112 §3.3；RFC 9110 §4.2.2 |
| 权威 | 目标优先于 Host（`HIHttp.auth_of`），小写，省略默认端口与空端口 | RFC 9112 §3.2.2；RFC 9110 §4.2.3；RFC 3986 §6.2.3 |
| 路径 | 百分号编码规范化，空路径视为 "/"，去除点段 | RFC 3986 §6.2.2、§5.2.4；RFC 9110 §4.2.3 |
| 查询 | 百分号编码规范化 | RFC 3986 §6.2.2.2 |

修订后的候选不再使用 `tid`，而复用 HF：`hident cx v` 由 `HFTargetUri.target_of`（按入站连接 `cx` 定方案，处理 Host 与默认权威）与 `HFOrigin.ident_of`（源、规范化路径、规范化查询）得到。`TKept` 与 `tid` 只服务于首轮定理。

`tclass_of cx v` 的三类（`tclass_cases`）：

| 类 | 条件 |
| --- | --- |
| `TUnsupported` | CONNECT、权威形式、星号形式（OPTIONS *），以及全服务器的 OPTIONS（absolute-form 空路径）；普通 OPTIONS 受支持 |
| `TNoAuth` | HF 给不出目标 URI 或源：没有唯一的 Host，也没有默认权威 |
| `TIdent` | 其余：模型能构造目标身份 |

`IdentT` 就是 `TIdent`，它不表示请求符合 HTTP/1.1。协议合规是另一个谓词 `Compliant`：请求目标满足 `Spec.target_ok`，且 Host 满足 `Spec.host_ok`（恰好一个、值合法）。`host_cases` 给出两者分开的对照：

| 请求 | `tclass_of` | `Compliant` |
| --- | --- | --- |
| origin-form，没有 Host，没有默认权威 | `TNoAuth` | 否 |
| origin-form，没有 Host，有默认权威 | `TIdent` | 否 |
| origin-form，两个 Host | `TNoAuth` | 否 |
| origin-form，Host 值非法（`a b`） | `TIdent` | 否 |
| absolute-form，两个 Host | `TIdent`（权威取自目标） | 否 |
| 正常 GET | `TIdent` | 是 |

结论所需的前提：`r3tc_chain`、`r3tc_fixes`、`app_r3tc`、`tgranted_too_wide`、`host_variants` 只需要身份可确定；本轮没有需要 `Compliant` 的结论。Host 错误等协议不合规属于 HF、HS 的一致性，不并入安全定义，也不把这些请求从执行域删除。

两个方向的含义不同。`hident` 相等，表示按 HF 选定的 RFC 9110 §4.2.3 规范化等价，可以认为指向同一资源。`hident` 不同，并不普遍推出实际资源不同，因为 RFC 9110 允许不同的等价方法，应用也可能把不同 URI 映射到同一资源。跨方案是例外：RFC 9110 §4.2.2 规定 HTTP 与 HTTPS 的资源不共享身份（`HFOrigin.scheme_separates`）。

## 2. 具体 HTTP 消息（SD345）

全部在线路一跳上（策略 `hpol hid`，执行 `e2 a b`）。`e2` 直接给出两个视图，没有证明它们来自同一个 HF 合法执行。

| 定理 | 写出 | 读到 | `R3keep` | URI 等价 | `R3tc` | 转发 `fwd_ok ToOrigin` |
| --- | --- | --- | --- | --- | --- | --- |
| `scheme_missed` | `GET http://a/x` | `GET https://a/x` | 成立 | 否 | 不成立 | — |
| `empty_path_misjudged` | `GET http://a` | `GET /`，Host a | 不成立 | 是 | 成立 | 成立 |
| `port_misjudged` | Host `a:80` | Host `a` | 不成立 | 是 | 成立 | 成立（只看路径与查询） |
| `dot_misjudged` | `/a/../b` | `/b` | 不成立 | 是 | 成立 | 不成立 |
| `query_misjudged` | `/x?a=%7E` | `/x?a=~` | 不成立 | 是 | 成立 | 不成立 |
| `absolute_kept` | `GET http://A/x` | `GET /x`，Host a | 成立 | 是 | 成立 | 成立 |

`R3tc` 一栏由 `r3tc_fixes` 证明，`fwd_ok` 一栏由 `fwd_cases` 证明。五个对照的源视图都是 `IdentT`。

## 3. URI 等价、接收方规范化、代理转发与网关改写（SD346、SDII-F84）

这四件事要分开：

| 层次 | 问题 | 本轮对象 |
| --- | --- | --- |
| URI 比较等价 | 两个 URI 是否指向同一资源 | `hident`、`TargetIntegrity` |
| 接收方内部规范化 | 接收方处理前怎样规范化 | 不在 DCore 中 |
| 代理转发 | 代理可以怎样改写转发的目标 | `fwd_ok`（RFC 9110 §7.7），协议一致性 |
| 授权网关改写 | 部署允许网关改变哪个组成部分 | `gT`、`R3tc`；按声明的映射是 `R3tdecl` |

四个对照在这几层上的判断：

| 对照 | URI 等价 | 普通代理能否这样转发 |
| --- | --- | --- |
| 空路径改为 "/" | 是 | 方法为 GET、以 origin-form 发往源服务器时必须这样做（RFC 9112 §3.2.1）；发往代理时用 absolute-form；OPTIONS 与 CONNECT 另有规则 |
| 省略默认端口 | 是 | 要结合目标形式与 Host 的生成规则，本轮没有建模 |
| 去除点段 | 是 | 不能只凭 URI 等价认定允许；RFC 9110 §7.7 不允许代理修改路径（`fwd_cases`） |
| 查询解码非保留字符 | 是 | 同上，不允许修改查询（`fwd_cases`） |

`fwd_ok dir` 带转发方向（`fdir`）：`ToProxy` 时以 absolute-form 原样保留路径与查询；`ToOrigin` 时用 origin-form，空路径改为 "/"。`fwd_cases` 的对照：

| 转发情形 | 方向 | 结果 |
| --- | --- | --- |
| absolute-form 空路径原样转发给下一代理 | `ToProxy` | 接受 |
| GET 空路径转为发往源服务器的 origin-form "/" | `ToOrigin` | 接受 |
| 擅自修改非空路径 | `ToOrigin`、`ToProxy` | 拒绝 |
| 省略默认端口（路径与查询不变） | `ToOrigin` | 接受 |
| 去除点段、查询解码 | `ToOrigin` | 拒绝 |

所以 `empty_path_misjudged` 只限于上面的方法与转发方向。首轮“四项都是合法规范化”的笼统说法撤回。安全定义接受 URI 等价的改变，代理是否合规由 `fwd_ok` 这一类协议一致性要求另行判断。

## 4. 按组成部分授权（SDII-F85）

首轮的 `tgranted k` 是“授予了任何一个目标方面”，`R3t` 只在没有授予时才要求身份保持。这样，只允许修改路径的网关也可以改变方案、权威与查询。`tgranted_too_wide` 证明：只授予路径的一步把 `http://a/x` 改成 `https://b/y`，满足 `R3t`，违反 `R3tc`。

`gT P k d` 是组成部分的授权映射：

| 组成部分 | 由哪个方面授予 | 说明 |
| --- | --- | --- |
| 方案 `CS` | 没有 | `ha` 中没有方案方面，方案改变不能被授权 |
| 权威 `CA`（主机与端口） | `HAuth` | 只授予 Host 字段（如 `HIHttp.host_step`）时权威必须保持 |
| 路径 `CP` | `HPath` | |
| 查询 `CQ` | `HQuery` | |

组成部分的相等是 `CompEq`。四个组成部分全部相等，当且仅当身份相等（`comps_ident`）。

`R3tc` 的三部分（SDII-F88）分别是：

| 部分 | 定义 | 含义 |
| --- | --- | --- |
| `SourceExists` | 每个读到的消息都有来源 | 与 `R3keep` 相同 |
| `NonTargetKept` | 目标以外没有被授予的方面不变 | 与 `R3keep` 在这些方面上相同 |
| `TargetIntegrity` | 身份可确定的目标在下一步仍可确定，没有被授予的组成部分不变 | 新的目标保证 |
| `TargetJudged` | 每一跳的源目标身份都可确定 | 区分“成立”与“无法判断”：`unjudged` 中 OPTIONS * 或没有权威的源后面读到任意目标，`TargetIntegrity` 都成立而 `TargetJudged` 不成立 |

本轮的四项交付：

1. 过宽对照 `tgranted_too_wide`。
2. 只改路径的网关 `app_r3tc`：`HIHttp.prefix_step` 的 "/app/" 网关满足 `R3tc`。
3. 保持定理 `r3tc_chain`：从身份可确定的目标出发，途中没有任何一步被授予组成部分 `d`，则链的终点仍是有效目标，且 `d` 与起点相同。
4. 回归 `r3tc_fixes`。

## 5. 违反可靠性（SD347、SDII-F88）

| 方向 | 结论 | 定理 |
| --- | --- | --- |
| $\neg R3keep \Rightarrow$ URI 不等价 | 不成立 | `r3keep_not_violation` |
| $R3keep \Rightarrow$ 身份保持 | 不成立 | `r3keep_not_guarantee` |
| 首轮：目标方面一致且方案一致 $\Rightarrow$ `tid` 一致 | 成立 | `keep_target_sound`、`keep_target_scheme` |
| 首轮：不授予目标方面且 `R3t` $\Rightarrow$ `TKept` | 成立 | `r3t_target` |
| 首轮：`R3keep` 与方案不变 $\Rightarrow$ `R3t`；非目标方面不同 $\Rightarrow \neg R3t$；五个对照 | 成立 | `r3keep_r3t`、`r3t_differs`、`r3t_fixes` |
| 非目标方面不同 $\Rightarrow \neg R3tc$ | 成立 | `r3tc_differs` |
| 组成部分无授权的链 $\Rightarrow$ 该组成部分保持 | 成立 | `r3tc_chain` |
| $R3keep \Rightarrow R3tc$，$R3tc \Rightarrow R3keep$ | 都不成立 | `keep_tc_apart` |

`r3t_target` 的逆否命题是“不授予目标方面且 `TKept` 不成立 ⇒ `R3t` 不成立”。反方向“不授予目标方面且 `R3t` 不成立 ⇒ `TKept` 不成立”对完整的 `R3t` 不成立，因为 `R3t` 也可能由于来源缺失或非目标方面改变而不成立。所以要把三部分分开说：

- `TargetIntegrity` 不成立，按定义就是有效性丢失，或者某个没有被授予的组成部分的 `hident` 改变。这是改写，不计为新的可靠性成果。
- 它的安全意义来自 RFC：方案改变指向不共享身份的资源（RFC 9110 §4.2.2），这是独立依据。权威、路径或查询的规范化结果改变，表示不再能依据 RFC 9110 §4.2.3 认为是同一资源，但不普遍推出实际资源不同（第 1 节）。
- `SourceExists` 与 `NonTargetKept` 的违反与 `R3keep` 相同，字段与内容两个方向留到下一轮。

## 6. 历史覆盖回归（SDII-F87、SDII-F92）

基线维持：研究范围 47，定义层覆盖 21，Kettle 子集 16/24，限定历史对应 4，条件性历史对应 1，直接依据 Kettle 事实的限定对应 2。限定与条件性历史对应只依据 `R1t` 与 `R7p`，不受影响。单元级基线中，PH-10、PH-30 只覆盖非 Host 变体。

首轮写的“如果差异的字段是 Host，则 `auth_of` 不同，`tid` 也不同”一般不成立，已撤回：`port_misjudged` 中 `auth_of` 不同而 `tid` 相同，absolute-form 目标也会优先决定权威。`r3tc_differs` 只用于满足 `~ tgt x` 的方面。

| 单元 | 发生差异的方面 | 依据 | 评审裁决 |
| --- | --- | --- | --- |
| PH-10 | 后端可见、前端不可见的字段 `HField nm`；非 Host 字段（如分帧字段）时 `~ tgt` | `r3tc_differs` | 非 Host 实例接受定义层对应；Host 变体为条件性 |
| PH-24 | 内容起点 `HContent`，`~ tgt` | `r3tc_differs` | 接受定义层对应 |
| PH-29 | 方法 `HMethod`（`:method` 中的空格使后端读到的方法不同），`~ tgt` | `r3tc_differs` | 接受定义层对应 |
| PH-30 | 成为续行的字段 `HField nm` 在后端消失；非 Host 字段时 `~ tgt` | `r3tc_differs` | 非 Host 实例接受定义层对应；Host 变体为条件性 |

Host 变体（读方多看到一个 Host）按目标形式与默认权威细分（`host_variants`）：

| 情形 | 读方身份 | `R3tc`（不授予目标方面） |
| --- | --- | --- |
| origin-form，没有默认权威 | 无法确定 | 不成立：身份丢失 |
| origin-form，默认权威等于写方的权威 | 不变 | 成立 |
| origin-form，默认权威不同 | 权威改变 | 不成立 |
| absolute-form，目标自带权威 | 不变 | 成立 |
| 源目标本身无法确定身份 | — | 不判断（`unjudged`） |

两个 Host 本身是协议错误，由 `Compliant` 判断，不等于目标身份改变。只有前一行和第三行才是身份层面的违反。

## 7. 五个问题（按 ddad677 的评审口径）

1. **改善了哪项定义？** 请求目标从不完整的规范形比较改为 HF 目标身份与按组成部分授权（`R3tc`）。
2. **新增了什么独立安全意义？** 未授权跨方案改变的资源身份意义（RFC 9110 §4.2.2），以及未授权组成部分的链式保持保证（`r3tc_chain`）。`TargetIntegrity` 与 `hident` 相等按定义对应，不计为新成果。
3. **修正了哪些误判？** 四项 URI 等价对照；尚未证明它们都是 HF 合法执行。点段与查询的改变由转发一致性 `fwd_ok` 发现。
4. **新增严格历史对应？** 没有。PH-10、PH-24、PH-29、PH-30 的定义层对应已接受，PH-10、PH-30 只覆盖非 Host 变体。
5. **HS 获得了什么？** 可以引用的 HF 目标身份接口（`hident`、`IdentT`、`TargetJudged`）与保持定理 `r3tc_chain`；尚无新的完整协议安全定理。

## 8. 局限

- `e2` 直接构造两个视图，尚未证明它们来自同一个 HF 合法执行。
- Host 的生成规则与省略默认端口在转发中的合法性没有建模。
- 不覆盖 CONNECT、OPTIONS *、全服务器的 OPTIONS 与权威形式；普通 OPTIONS 受支持。
- `gT` 中方案永不可授权只是本轮的限定策略，最终的 Desync 安全要求要结合部署上下文与 HF 的目标重建语义判断。
- `R3tc` 尚未接入联合定义；`DCore02`、`DCore02t` 不原地修改，DCore v0.3 不冻结。
- 字段与消息内容两个方向本轮没有研究。

## 9. 整改记录（评审 8b4ee5e、ddad677）

| 编号 | 整改 |
| --- | --- |
| SDII-F84 | 第 3 节分开 URI 等价、接收方规范化、代理转发与网关改写；`fwd_ok`、`fwd_cases`；`empty_path_misjudged` 限定方法与方向；撤回“四项均为合法转发”；说明 `e2` 的构造方式 |
| SDII-F85 | 按组成部分授权的 `gT` 与 `R3tc`；`tgranted_too_wide`、`app_r3tc`、`r3tc_chain`、`r3tc_fixes`、`comps_ident` |
| SDII-F86 | 复用 HF 的 `target_of`、`ident_of`（`hident`）；`tclass_of`、`identt_some`、`noauth_collide`；区分相等与不等两个方向的含义 |
| SDII-F87 | 撤回 Host 推导；四项逐项复核（第 6 节），登记为已提交复核 |
| SDII-F88 | `R3tc` 拆成 `SourceExists`、`NonTargetKept`、`TargetIntegrity`；第 5 节说明 `r3t_target` 的方向及其不计为新成果的部分 |
| SDII-F89 | `ValidT` 改为身份可确定 `IdentT`，协议合规另设 `Compliant`；`host_cases`；第 1 节列出各结论所需前提 |
| SDII-F90 | 普通 OPTIONS 受支持，OPTIONS * 与全服务器 OPTIONS 暂缓（`tclass_cases`）；`TargetJudged` 与 `unjudged` |
| SDII-F91 | `fwd_ok` 加转发方向 `fdir`；`fwd_cases` 含三个正常对照 |
| SDII-F92 | `host_variants`：按目标形式与默认权威细分 Host 变体；Host 协议错误与身份改变分开 |
| SDII-F93 | `keep_tc_apart`；SD347 的范围限定；PR 正文按五个问题重写 |

## 10. 任务状态

| 任务 | 状态 |
| --- | --- |
| SD344 独立陈述 R3keep 保护的语义保证（目标） | 完成 |
| SD345 具体 HTTP 消息 | 完成 |
| SD346 合法规范化与授权改写 | 完成（目标） |
| SD347 违反可靠性 | 完成：限于旧 `R3keep` 的请求目标审查 |
| SD348 复用已有成果 | 部分：复用 `HFTargetUri.target_of`、`HFOrigin.ident_of`、`HITarget.coverage`、`HIHttp.prefix_step`、`SMCore.gw_misdeclared`、`SMCore.r3keep_wire` |
| SD341、SD342、SD343 | 未开始 |

SD-II-O 的 SD351、SD352、SD354 本轮没有开始。

## 11. 评审裁决（ddad677）

| 对象 | 裁决 |
| --- | --- |
| `R3keep` | 保留为旧版本和回归基线 |
| `R3t` | 淘汰，不再作为主候选 |
| `R3tc` | 请求目标主候选，整改后接入联合定义 |
| `R3tdecl` | 辅助规约 |
| `fwd_ok` | 协议一致性研究 |
| `DCore02`、`DCore02t` | 保留原定义，不原地修改 |
| DCore v0.3 | 暂不冻结 |
