# SD-II-F：请求来源与处理授权的语义可靠性（SD251–SD260）

SD-II-E 的独立保证只在内容观察层面（SDII-F25）：两个方法、目标、内容相同的请求对它们是同一个。本轮把来源换成执行中的事件关系，并把同样的问题带到授权：

- 命题 D：$S_{\mathrm{content}}(e)\Rightarrow S_{\mathrm{origin}}(e)$？
- 命题 E：$\neg\mathrm{Gated}(e)\Rightarrow\neg S_{\mathrm{authorization}}(e)$？

定义与证明：`theories/SFOrigin.v`（来源）、`theories/SFAuth.v`（授权）。登记：`evidence/sd-ii-f/soundness.json`；检查：`make check-sd-ii-f`。

**基线。** SD-II-A 到 SD-II-E 已合入 main，本分支以 main 为目标。这是首轮的草稿：SD251–SD255、SD257–SD259 有定义与定理，SD256 与 SD260 只有分析。判断由实施 agent 一人作出，没有第二人复核。见证中的后端都是字节上的抽象函数；没有在任何实现或真实环境中复现任何行为。SD 1.0 及其他冻结数据没有修改。

## 0. 结论

1. **命题 D 不成立：内容一致推不出事件来源一致**（`content_not_origin`）。SD-II-E 的 `hidden_safe` 执行满足 `IsoSafe`，但它的第二次读取消费了两个写出的字节（`hidden_not_origin`）；`dupread_safe` 的读取不消费任何字节，没有来源（`dupread_not_origin`）。所以这两个 SD-II-E 的反例在事件层面确实是来源异常：内容观察看不出来，不等于来源安全。
2. **在 `ConsHonest` 下命题 D 成立**（`cons_origin`）：`ConsHonest` ∧ 写出属于 `W` ∧ `IsoSafe` ⇒ `OriginEv`。
3. **消费不是处理（SD255）。** SC 的 `be_close` 回答第一个请求后关闭，它消费了第二个请求的字节但只处理了第一个；它的读取有两个来源（`close_not_origin`）。PAIR 模型只记录消费，没有“丢弃”事件，所以 `OriginEv` 在这里把一次正常的关闭判为来源混合。在 `OriginEv` 能作为安全标准之前，需要一个区分丢弃与处理的事件。
4. **命题 E 不成立：R6 的检查缺失不推出授权失效**（`auth_not_gated`）。SD-II-D 的 `sel_control` 运行在一个“检查 `true` 对任何请求都不要求”的策略下：`AuthSafe`、`R3int`、`TransportIntegrity` 都成立，`Gated` 不成立，于是 `H1Integrity` 不成立。这是第一次在同一次运行上，由一个独立写出的授权保证说明当前候选的 R6 会把满足授权要求的行为判为违反。`AuthSafe` 本身是本轮写出的候选，它是否是恰当的授权标准没有证明。
5. **事件来源推出 SD 1.0（SD254）**：`origin_sd10`：$\mathrm{OriginEv}\Rightarrow SD_{1.0}$，对任意后端成立，不需要任何读取器前提。所以每个 SD 1.0 违反都是事件来源违反（`sd10_violation_origin`）：SD 1.0 对事件来源是可靠的。反方向不成立（`sd10_not_origin`）：读取边界与写出对齐、但报告的内容不是写出的内容的执行满足 SD 1.0，不满足 `OriginEv`。注意第 3 节：`OriginEv` 本身对合法关闭过强，所以这条可靠性只对“消费即处理”的读法成立。
6. **反方向（SD258）**：每个检查对每个请求都要求、并且通过的检查守卫后端执行的视图（`R3dec_strict`）时，R6 推出 `AuthSafe`（`gated_auth`）。所以 `Gated` 是 `AuthSafe` 在“全部检查全局强制”时的充分条件。

## 1. 事件来源（SD251、SD252）

连接上的每个字节由一个写出产生：写出 $i$ 产生字节 $[\mathrm{prev}\ cs\ i,\ cs_i)$，$cs$ 是 `cums 0 ws`。读取 $j$ 消费字节 $[\mathrm{prev}\ es\ j,\ es_j)$，$es$ 是 `pi_ends`，即读取器函数实际消费的字节。`srcs j` 是产生了读取 $j$ 所消费的某个字节的写出的列表（`ovl`：两段区间有公共字节）。

$$\mathrm{OriginEv}\iff\forall j,\ \exists i,\ \mathrm{srcs}\ j=[i]\land \mathrm{proc}_j=\mathrm{sent}_i,\quad\text{且不同读取的来源不同}$$

这里的来源是“字节由谁产生、被谁消费”这一事件关系，不是从内容相等反推出的，也不用 SD 1.0 的锚点：读取可以从一个写出的中间开始，只要它消费的字节都来自同一个写出。检查脚本核对 `OriginEv` 与 `srcs` 的正文不含 `Owns`、`HopSI`、`Exclusive`、`StructIntegrity`。

## 2. 内容一致与来源一致（SD253、SD254）

| 定理 | 执行 | `IsoSafe` | `OriginEv` | 原因 |
| --- | --- | --- | --- | --- |
| `hidden_not_origin` | SD-II-E 的 `hidden_safe` | 成立 | 不成立 | 第二次读取的来源是 `[0; 1]` |
| `dupread_not_origin` | SD-II-E 的 `dupread_safe` | 成立 | 不成立 | 第一次读取的来源是 `[]` |
| `close_not_origin` | SC 的 `be_close` | 成立 | 不成立 | 读取的来源是 `[0; 1]`；见第 3 节 |
| `cons_origin` | `ConsHonest` 的读取器 | 成立 | 成立 | 每次读取恰好消费对应的写出 |

SD254：在这三个执行上，SD 1.0 的违反读法（`Hidden`、`DupRead`、`Overread`）与 `OriginEv` 的违反同时出现，这不是巧合：

| 定理 | 内容 |
| --- | --- |
| `origin_sd10` | $\mathrm{OriginEv}\Rightarrow$ `SD10pos`，任意 `ws`、`be`、`fuel` |
| `sd10_violation_origin` | $\neg SD_{1.0}\Rightarrow\neg\mathrm{OriginEv}$ |
| `sd10_not_origin` | 反方向的反例：`be_blank` 恰好读完唯一的写出，报告空的方法与目标；SD 1.0 成立，`OriginEv` 不成立 |

证明（`origin_aligned`）：单一来源的读取有字节，所以读取不为空；不为空的读取只消费写出产生的字节（`rends_bound`，对任意后端，包括返回的剩余部分不是后缀的后端）；单一来源的读取落在那个写出之内（`within`）；读取是相继的，加上来源互不相同，读取 $j$ 的来源只能是写出 $j$，并且除最后一次外每次读取都结束在写出的终点，这就是 `SCChar.Aligned`，由 `sd10_aligned` 得到 SD 1.0。证明只用 `OriginEv` 的第一个与第三个条件（单一来源与单射），不用内容条件。

## 3. 消费、丢弃与处理（SD255）

`close_not_origin` 中，`be_close` 的读取器在回答后把剩余字节全部消费并丢弃。`pi` 忠实于读取器的消费，所以 `srcs` 把被丢弃的第二个请求算作来源。正常的关闭因此同时违反 SD 1.0 与 `OriginEv`。要把“合法关闭”与“把别人的字节当作自己的请求处理”区分开，需要执行中有丢弃事件；PAIR 模型与 `pi` 都没有。HS 的 `HSKeep` 有放弃字节的步骤（`KS_abandon`），可以作为这个事件的来源（SD256 的工作）。

## 4. 有效授权（SD257–SD259）

在 SD-II-D 的联合运行上：

$$\mathrm{AuthSafe}(Req)\iff\forall i,q,\ Req(q,\mathrm{back}_i)\Rightarrow\exists k\,i'\,v,\ \mathrm{anc}(k,i',1,i)\land \mathrm{chk}(k,i',v,q)\land g(q,k,\mathrm{back}_i)$$

后端读到的每个请求，只要策略对它要求检查 $q$（`Req` 是后端执行的请求的函数，不是前端检查列表的函数），就有一个它的祖先（事件关系 `anc`）上的 $q$ 检查，而且 $q$ 的守卫在后端执行的视图上成立。定义中没有 `Gated` 或 `GatedSel`。

| 定理 | 内容 |
| --- | --- |
| `gated_auth` | `R3dec_strict` ∧ ∀q `Gated` ⇒ `AuthSafe`（任意 `Req`） |
| `auth_not_gated` | 命题 E 的反例：`AuthSafe` ∧ `R3int` ∧ `TransportIntegrity` ∧ ¬∀q `Gated` ∧ ¬`H1Integrity` |

`auth_not_gated` 用 SD-II-D 的 `u0`（一个 GET、RFC 后端、204 回答）与前端判定 `negb`：只执行检查 `false`。策略的守卫为真、检查域为空，所以 `R3int` 平凡成立；这让反例简单，也意味着它没有说明非平凡守卫下的情形。

## 5. 未完成（SD256、SD260）

- **SD256**：HS 的不同观察映射对 `OriginEv` 的影响没有做。`HSObs.keep_yes_observation_artifact` 的两种观察对同一执行给出不同的 SD 1.0 判定；对 `OriginEv` 的同样问题，需要先有丢弃事件（第 3 节）。
- **SD260**：`HopSI`、`Exclusive`、R6 的最终候选定位，等丢弃事件接入后再裁决。$\mathrm{OriginEv}\Rightarrow SD_{1.0}$ 已证明（SD254），所以 SD 1.0 可以定位为事件来源的必要条件；它是否也是带丢弃事件的来源标准的必要条件取决于 SD256。目前的初步判断：`Gated` 保留为全局强制检查的特例；`AuthSafe` 与 `GatedSel` 是 R6 的候选；`Exclusive` 在 `pi` 上对应零长度读取，`dupread_not_origin` 说明这种读取在事件层面没有来源。

## 6. 局限

- 一跳、一条连接；来源只由字节的产生与消费定义，没有客户端身份与授权上下文。
- `OriginEv` 把消费当作处理（第 3 节），对合法关闭过强。
- `AuthSafe` 是候选；`auth_not_gated` 的策略很简单（守卫为真、检查域为空）。
- 见证都是小的抽象执行。
