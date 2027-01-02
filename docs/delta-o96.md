# DELTA-O96：响应的生成与写出

**状态：评审 A−（2027-01-02），O96-F01 已整改。两个源站角色的建模义务关闭，联合执行的剩余部分由 DELTA-O101（P0）承接。** 按用户 2027-01-02 的裁决，在 D3-B 之后、D3-FINAL 以前单独处理，P0。

> nginx 的两个源站角色，现在都把一个响应分成三件事：选定了什么，交出了什么，写出了什么。处理程序可以分多次交出一个响应，期间已交出的部分可以继续写出、等待或失败。静态文件源站与 HAProxy 的联合执行已经使用新的规则。`return 200` 源站有了同样的独立角色，但 nginx 与 nginx 的联合执行仍使用旧的源站，登记为 **DELTA-O101**。

本阶段是支撑工作，归入“可观察性与证据边界”。对象是 nginx 1.31.10 的两个源站角色：[`BL-NGX-NGX/1`](research-goals.md#baselines) 的 `return 200` 与 [`BL-HAP-NGX/1`](research-goals.md#baselines) 的静态文件。模型是 C 源码的人工转写，没有运行过真实软件，没有使用公理。

**没有新的安全结论，总裁决不变。**

<a id="verdict"></a>
## 一、对两个问题的回答

| 问题 | 静态文件（`BL-HAP-NGX/1`） | `return 200`（`BL-NGX-NGX/1`） |
| --- | --- | --- |
| 独立角色的响应生成与写出语义 | 已写进步骤，`NgxFileRole.file_role` | 已写进步骤，`NgxReturn.return_role` |
| 联合执行 | 已使用新的角色，[D3-B](delta-d3-b.md) 的定理陈述不变，适用的执行变多 | **仍是旧的源站** `NgxChunk.body_step`（DELTA-O101） |
| 原有的覆盖声明 | 独立角色与联合执行的声明都要调整，见[第四节](#claims) | 独立角色的声明要调整；联合执行的声明**原样保留** |

“已写进步骤”的依据是对写出机制的人工阅读（[第二节](#rules)），没有机器证明它与程序完全对应。

对 `BL-NGX-NGX/1` 的联合执行，以及所有把响应一次给出的旧模型，原来的声明仍然有效：当前模型尚未覆盖所有响应生成与部分写出之间的交互。相关定理仅适用于已建模执行，不能据此断言真实程序的所有可达响应历史均满足相同性质。

<a id="rules"></a>
## 二、规则

以前处理程序一次给出整个响应，然后逐段写出。现在状态里有三样东西，互不代替（`implementations/models/nginx/NgxHand.v`）：

| 内容 | 在哪里 | 知道什么 |
| --- | --- | --- |
| 选定的响应 | 角色的记录 | 状态码与字段，以及它的来由 |
| 交出的字节 | `e_text` | 头部最先交出，并且完整；后面的字节不作任何规定 |
| 写出的字节 | `s_wire` | 总是已交出字节的开头部分 |

在原有步骤旁边增加三种步骤（`NgxHand.handed`）：

| 步骤 | 内容 |
| --- | --- |
| `HsOpen` | 交出第一段，其中有完整的头部；后面还有 |
| `HsMore` | 再交出一段，可以是最后一段 |
| `HsPart` | `100 Continue` 只写出一部分，此后这条连接不再写出 |

各步之间，写出可以前进、等待或失败，客户端的字节可以到达，连接也可以关闭。

依据是下面几处一般的写出规则（1.31.10，人工阅读）：

| 源码 | 规则 |
| --- | --- |
| `ngx_http_write_filter` | 新交出的字节接在还没有写出的字节后面，从头开始写；出错以后既不接收也不写出 |
| `ngx_http_finalize_request`、`ngx_http_writer` | 还有字节在等待时不结束请求，以后继续写；所以只有全部写出才能复用连接 |
| `ngx_http_test_expect` | 单独发送 100，只发出一部分时视为出错 |

**规则比程序宽。** 模型只固定头部，后面各段不作规定，也不说明哪些执行是程序的执行。这样做对全称结论是安全的一侧，但模型中存在某个执行，不说明程序会这样做。它作为 W16 加入 [D2-FINAL 的清单](delta-d2-final.md#wider)。

<a id="facts"></a>
## 三、哪些结论保留，哪些收紧

**两个角色的任意执行都满足：**

| 结论 | 静态文件 | `return 200` |
| --- | --- | --- |
| 写出的是已交出字节的开头部分 | `NgxFileRole.role_text` | `NgxReturn.return_text` |
| 每个响应都以选定的头部开始 | `NgxFileRole.record_right` | `NgxReturn.return_record` |
| 一个请求最多一个最终响应 | `NgxFileRole.one_answer` | `NgxReturn.return_once` |
| 读取位置只增不减；正文不交给处理程序 | `NgxFileRole.reads_up`、`NgxFileRole.role_discards` | `NgxReturn.return_up`、`NgxReturn.return_discards` |
| 写出失败以后不再写出 | `NgxFileRole.silent_stays` | `NgxReturn.return_still` |
| 可以放进任意多条连接、任意对端的系统 | `NgxFileRole.file_fits` | `NgxReturn.return_fits` |

表中各项都在新角色的任意执行上证明。

**收紧的结论。** 以前响应一次给出，它的全文就是选定响应的文本。新的步骤只规定头部，所以**关于响应全文的结论，只对各段连起来就是选定文本的执行成立**，这样的执行称为 `planned`。

| 结论 | 静态文件 | `return 200` |
| --- | --- | --- |
| 旧模型的每个执行都在新角色中 | `NgxFileRole.whole_is_role`、`NgxFileRole.whole_planned` | `NgxReturn.returns_there`、`NgxReturn.return_planned` |
| 每个 `planned` 执行，补上还没有交出的部分，就是旧模型的一个执行，读到与写出的字节相同 | `NgxFileRole.planned_whole` | `NgxReturn.planned_return` |

所以旧模型上关于响应全文的定理（例如 `NgxFileRun.claimed`、`NgxFileRole.record_whole`），直接适用于 `planned` 执行，用到其他执行上需要新的证明。模型没有规定程序的执行是不是 `planned`。

`NgxFile.reply_len` 说的是计划，不受影响。

**不是空的。** 两个角色各有一个具体执行（`NgxHandTwo.files_take_turns`、`NgxHandTwo.return_takes_turns`）：200 的头部先交出并全部写出，此时没有字节在等待，响应仍未完成；随后交出并写出正文。旧模型没有这样的中间状态。这两个执行都是 `planned`。

<a id="joint"></a>
### 联合执行

- **HAProxy 与静态文件源站。** `HapFileWorld.joint` 直接使用静态文件角色，所以[七项验收](delta-d3-b.md#seven)的定理与 65 秒实例在新规则上重新通过检查，陈述与证明都没有改动。请求一侧的追溯（`HapFileFacts.read_owned`、`HapFileFacts.made_traced`）不依赖响应的内容。响应一侧仍以 `HapFileFacts.PairsAsMade` 为条件，将来证明它时要面对新规则下的全部执行，或者写明只限于 `planned` 执行。
- **nginx 与 nginx。** `implementations/pair/`、`conn/` 与 `whole/` 中的执行仍以 `NgxChunk.body_step` 为源站。它们的定理没有改变，也没有扩大到新的执行，包括 [DELTA-O73-A](delta-o73-a.md) 的响应对应。

<a id="claims"></a>
## 四、覆盖声明的调整

| 位置 | 原来 | 现在 |
| --- | --- | --- |
| 静态文件的独立角色（O94-A） | 没有覆盖所有交互 | 交互在步骤中；关于响应全文的结论只适用于 `planned` 执行 |
| HAProxy 与静态文件的联合执行（D3-B） | 同上 | 同上；边收边发（DELTA-O97）仍不在模型中 |
| `return 200` 的独立角色 | 同上 | 交互在步骤中；关于响应全文的结论只适用于 `planned` 执行 |
| 旧的执行模型（D2-C1 的 `NgxServe`、O84 的 `NgxFileRun`） | 同上 | 声明保留：响应一次给出 |
| nginx 与 nginx 的联合执行（D2 各层） | 同上 | **声明保留**，由 DELTA-O101 处理 |

<a id="closing"></a>
### 对关闭 DELTA-O96 的影响

D2-FINAL 给出的完成条件是“有独立依据说明不可达，或者写进源站的步骤”。本阶段选择后者。

| 范围 | 是否满足 |
| --- | --- |
| 两个独立的源站角色 | 满足 |
| `BL-HAP-NGX/1` 的联合执行 | 满足 |
| `BL-NGX-NGX/1` 的联合执行 | **不满足**，缺 DELTA-O101 |

**裁决（用户，2027-01-02）：关闭 O96 的源站角色建模义务，剩余的联合执行接入独立登记为 DELTA-O101，P0。** 验收标准见[下文](#o101)。**在 DELTA-O101 完成以前，`BL-NGX-NGX/1` 的 P0 建模不能宣布完成，也不能给出覆盖默认配置全部执行的 `YES`**。

<a id="open"></a>
## 五、没有证明的内容

- **DELTA-O101（新，P0）：** 把 `NgxReturn.return_role` 接入 nginx 与 nginx 的多客户端联合执行，并说明 D2 各层的定理哪些保留、哪些只适用于 `planned` 执行。
- **哪些执行在程序中可达。** 模型只给出较宽的范围，没有回答可达性。按 D2-FINAL 的引用规则，模型内的存在性结论不能直接说成程序可达。
- **代理自己生成的响应**（例如 502）仍然一次给出。它不属于 O96 所指的两个源站角色，这里只作说明。
- **与 C 源码的对应**以人工阅读为依据（IV-O606，P2，暂停）。
- **安全结论**没有新增。

<a id="o101"></a>
### DELTA-O101 的验收标准（用户，2027-01-02）

1. 将 `NgxReturn.return_role` 接入 nginx 双端多客户端执行。
2. 保留源站选定响应、交出字节和实际写出的独立状态。
3. 保留已有传输、时钟、连接上限与缓存选择规则。
4. 给出至少一个使用新交错步骤的联合执行。
5. 列出 D2 各层及 O73-A 的既有定理适用范围变化。
6. 更新 SD 2.3 事实提取清单，明确实际生成与写出记录的来源。
7. 将新增的模型额外执行纳入 W16 登记。

第 5 项要求完成适用范围审查。涉及安全性质的重新证明由 SK 决定是否开展。

## 六、四个基本问题

1. **新的安全知识。** 没有新的协议结论。得到一条证据边界：“写出的是已交出字节的开头部分”与“一个请求最多一个最终响应”不依赖响应怎样分段交出，在两个角色的全部已建模执行上成立；关于响应全文的结论需要 `planned`。
2. **适用范围。** nginx 1.31.10 的两个默认源站配置，HTTP/1.1；联合执行限于 HAProxy 3.5.0 与静态文件源站。
3. **证明与依据。** 列出定理名的结论由 Rocq 证明，对象是模型。第二节的写出规则是源码的人工阅读。没有做实验。
4. **哪些假设可能改变结论。** 写出规则的转写有误，会改变第二、三节。旧定理中使用响应全文的部分以 `planned` 为条件，这个条件没有从程序推出；响应一侧的安全结论若使用它们，须写明这个条件。

## 七、文件与复核

| 文件（`implementations/models/nginx/` 下） | 内容 |
| --- | --- |
| `NgxHand.v`（新） | 通用的交出步骤；`planned` 与旧执行的关系 |
| `NgxReturn.v`（新） | `return 200` 源站的角色 |
| `NgxHandTwo.v`（新） | 两个角色的实例 |
| `NgxFileRole.v` | 静态文件角色改用新的步骤；原来的角色改名为 `whole_role`，`role_file`、`role_all` 改名为 `whole_file`、`whole_all` |
| `NgxFileRoleTwo.v`、`NgxServer.v`、`NgxServerTwo.v` | 证明随之调整，定理的陈述不变 |

`NgxFileRole.v` 中陈述有变化的定理：

| 定理 | 变化 |
| --- | --- |
| `record_right`、`made_why` | 响应以选定的头部开始。原来的全文形式是 `record_whole`，只对 `whole_role` 成立 |
| `no_page_old` | 只对 `whole_role` 陈述 |
| `hosted_record` | 不再包含“是 O84 的执行”这一项；对 `planned` 执行见 `planned_whole` |
| `done_stays` | `Done` 以后响应的数目与编号不变；原来说的是响应记录整体不变 |
| `silent_stays` | `Silent` 以后写出与交出的字节都不再改变；并且还有字节没有写出，或者 100 没有写完 |

复核：`bash scripts/check-delta-i.sh`、`python3 scripts/check-readme-theorems.py`。实际结果写在 PR 中，以同一提交的 GitHub 完整检查为准。
