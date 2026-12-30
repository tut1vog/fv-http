# IV-X-FINAL：IV-X 总报告与冻结（IV921–IV930）

> **状态：已验收并冻结（用户 2026-12-28 裁决）。IV-X 闭合，IV 全线暂停主动扩展。**

> 在指定的 HTTP/1.1 函数模型、输入与配置范围内，客户端通过 HAProxy 与 nginx 通信时，对任意有限请求序列和任意可达的域内状态，从同一次联合执行提取的两跳通信观察及代理转发记录，在 HCC-X v0.1 下均良构且无冲突。整链判为 `Safe`，当且仅当程序状态满足完成条件；其余状态判为 `Gap`。在该执行域内，整链安全也等价于两跳分别安全。

IV-X 启动时的问题是：具体实现能否为安全定义要求的跨跳转发关联提供独立的实现证据？在本文的执行域内，**可以**。这不是“HAProxy 与 nginx 不存在请求走私”。

本阶段没有扩大执行域，没有新增前提，也没有修改任何安全定义。唯一的新文件 `implementations/lifecycle/HccTwoFinal.v` 合并已有结论，并补上单跳与整链关系的一条定理。

## 验收问题

1. **消除了哪些尚未证明的假设？** 本阶段没有。整个 IV-X 期间由定理取代的前提见 [IV922](#removed)。
2. **哪些新定理可以直接引用？** 统一入口 `HccTwoFinal.two_hop_final`；单跳与整链的关系 `HccTwoFinal.chain_of_hops`、`HccTwoFinal.hops_not_chain`。见 [IV929](#iv929)。
3. **到真实程序还剩哪些可信前提？** 见 [IV922](#iv922) 与 [IV923](#iv923)。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 没有新增。IV-X 整体在函数模型与执行域内证明的是：

- 响应与请求的对应，端到端（RFC 9112 §9.2）；
- 两条连接上的消息边界（RFC 9112 §6），以及复用时下一个请求从上一个的结尾开始（§9.3）；
- 宣布关闭的响应是它所在连接上的最后一个（RFC 9112 §9.6，IV-X-C3 的模型与域）；
- 转发前后请求与响应的含义一致（RFC 9110 §7.6），范围是 HCC-X 转换条件比较的内容。HF 的 18 项代理义务另有分类，见 [IV492](iv-ix-final.md#iv492)。

<a id="iv921"></a>
## IV921：最终主定理与量化范围

`HccTwoFinal.two_hop_final`：对域内执行的任一状态 `t`，下面两个记录都成立。

| `Judged` 的字段 | 内容 |
| --- | --- |
| `jg_views` | 两跳各有符合条件的内容 |
| `jg_well` | 对所有这样的内容，两跳观察良构，并且没有任何一类冲突 |
| `jg_viol` | 不是 `TViol` |
| `jg_safe` | 是 `TSafe`，当且仅当 `Settled2 t` |
| `jg_gap` | 是 `TGap`，当且仅当 `Settled2 t` 不成立 |

| `Recorded` 的字段 | 内容 |
| --- | --- |
| `rc_one`、`rc_made` | 每条后端消息由恰好一个客户端请求生成 |
| `rc_order` | 消息的次序与请求的次序相同 |
| `rc_back` | 每个写给客户端的响应由 nginx 的一个响应转来；那个响应回答的消息，由同一个客户端请求生成 |
| `rc_once` | nginx 的一个响应不会转给客户端两次 |

**对什么量化：**

| 对象 | 范围 |
| --- | --- |
| 执行与时刻 | `HccTwoSeen.trun` 的任意有限执行，任意状态，包括正文还在到达、响应提前写出、nginx 已关闭连接的状态 |
| 客户端请求 `qs` | 任意有限多个，满足 `HapMany.Plain`（HTTP/1.1，定长或无正文，没有 trailer，不是 CONNECT）与 `HccView.Dom`（字段名与目标的范围） |
| 客户端发送策略 `Cl` | 任意 |
| 客户端解析宽松度 `rp` | 任意 |
| 每次读写的字节数、三个程序的步骤次序 | 任意 |
| 内容 `v1`、`v2` | 所有符合 `HccTwoSeen.Views1`、`HccXSeen.Views` 的内容 |
| 解析器与 nginx 的被调用者 | 所有满足 [IV923](#iv923) 所列合同的 |

**域 `HccTwoFirst.Env2`：** 客户端写出的是合法请求序列的前缀；两个程序都没有拒绝当前请求；没有 HAProxy 自己生成的响应；缓冲区与总长度有上限。各字段见 [IV888](iv-x-d3b2c.md#iv888) 与 [IV919](iv-x-e1.md#iv919)。

**完成条件 `HccTwoSafe.Settled2`** 只有数量与编号：nginx 完成的请求个数、HAProxy 生成的消息个数、客户端开始写的请求个数三者相等；对每个编号，HAProxy 与客户端各自读到过最终响应。

**没有的结论：** 执行最终会完成；C 程序的每次执行都在模型中；HCC-X 的 `Safe` 对真实世界的安全是充分的。

<a id="iv922"></a>
## IV922：可信前提

编号沿用各阶段报告。没有一条的内容是响应归属、消息边界一致或安全判定。

| 对象 | 前提 | 性质 |
| --- | --- | --- |
| HAProxy，读取请求 | 解析合同 H8k1、H8f、H8k2、H8k4、H8k5、`At`、IV-O300-1（[IV353](iv-vii-final.md#iv353)）；IV-O380；IV-O411 | 见 [IV923](#iv923) |
| HAProxy，转发请求 | IV-O381、IV-O382、IV-O383a–d；IV-O387、IV-O388；IV-O414（流式） | 函数模型，源码阅读；IV-O388 是配置条件 |
| HAProxy，流、通道与连接 | IV-O394、IV-O395、IV-O407、IV-O408、IV-O409 | 函数模型，源码阅读 |
| HAProxy，响应 | IV-O399a、IV-O399b；IV-O412 | 函数模型，源码阅读 |
| nginx，读取请求 | `Calls`（[IV269](iv-vi-d.md#iv269) 的 C5）；请求创建、缓冲区交接与正文复制的记录；IV-O418 | 部分有 C 合同 |
| nginx，响应与连接 | IV-O400、IV-O401a、IV-O401c、IV-O406、IV-O410、IV-O413 | 处理器契约与源码阅读 |
| nginx，提前响应 | IV-O419、IV-O420b | 源码阅读，限于审查过的处理器 |
| 客户端 | 按 RFC 9112 读取自己请求的响应（[客户端证据](iv-x-e1.md#client)） | 客户端模型假设 |
| 传输 | 三段传输的收到字节都是写出字节的前缀（IV-O389、IV-O403，与客户端一侧）；IV-O420a | 环境假设 |
| 部署 | 两跳共用解释目标的环境参数（IV-O405） | 部署假设 |

IV-O420a 没有被证明用到，它说明模型为什么足以覆盖真实执行。

<a id="removed"></a>
**IV-X 期间由定理取代的前提：**

| 原来的前提 | 取代它的 | 阶段 |
| --- | --- | --- |
| 服务器按序回答，不超前回答（IV-O397a、IV-O397b） | nginx 控制模型的步骤 | C2 |
| 宣布关闭的响应是最后一个（IV-O404） | 两个程序的控制位 IV-O406、IV-O407 | C3 |
| 请求编号与流、流与通道、两套 nginx 模型的编号（IV-O390、IV-O393、IV-O401b） | 只关于当前对象的单步规则 IV-O408、IV-O409、IV-O410 | D1 |
| 未完成读取的记录（IV-O391、IV-O392） | 由程序状态定义 | D2 |
| 请求到齐才转发（IV-O384 的定长部分） | 流式模型，IV-O414 | D3-B1 |
| 正文晚到之后不能复用（IV-O416） | IV-O418 | D3-B1-R |
| 读完正文才回答（IV-O402） | 提前响应的模型，IV-O419、IV-O420b | D3-B2-A |
| 未完成请求的归属（IV-O415b） | `HccWhose.whose` | D3-B2-B |
| 第一跳客户端的读取（IV-O417a） | `HccClient.client_matches` | E1 |

多数取代不是无条件的：一条关于结果的前提，换成可以逐行核对的步骤规则。

<a id="iv923"></a>
## IV923：C 合同与源码阅读的界线

**总定理是关于函数模型的，不引用任何 C 证明。** 下表说明模型的哪些部分另有 C 层证据。C 证明在另外的 Rocq 环境中检查，通过共用的定义连接，没有一条定理同时引用两边。C 证明都是部分正确性。

| 部分 | 证据 | 剩余 |
| --- | --- | --- |
| nginx 请求行与头部的解析，`ngx_http_validate_host`、`ngx_http_process_request_header` | VST 合同，见 [`impl-closure.md`](impl-closure.md) | 分派、分段对应与两套工具链的对接，见 [IV269](iv-vi-d.md#iv269) |
| nginx 保持连接的判定（`ngx_http_handler`） | Clight 小步证明 | 同上 |
| nginx 新请求的创建、保持连接时的缓冲区交接、剩余字节的复制 | C 证明（IV-VI-D2 至 D4） | 内存分配等外部函数的合同；C 记录与模型状态的对应 |
| nginx 正文晚到、提前响应、延迟关闭、响应生成、控制位、`Expect` | **只有源码阅读** | 全部 |
| HAProxy 头部与正文解析的标签机 | 标签机与部分函数有 C 证明，见 [`iv-hap-final.md`](iv-hap-final.md) | H8k1 与 H8f 是未证明的函数合同；H8k2、H8k4、H8k5、`At` 靠源码阅读 |
| 等待的头部没有越过第一个空行（IV-O411） | 对标签机已证明（`MachStop.mach_stops`） | 总定理中仍是前提，因为标签机在另一次构建中 |
| HAProxy 的转发决定、写出、流、通道、后端连接、流式、响应 | **只有源码阅读** | 全部 |
| 客户端 | 没有对应的程序 | IV-O417b |

所以可以说“HAProxy 与 nginx 的函数模型满足”，不能说“HAProxy 与 nginx 的 C 程序已经证明满足”。

<a id="iv924"></a>
## IV924：从执行到两跳观察

| 记录 | 取自 | 定义 |
| --- | --- | --- |
| 客户端的请求 | 客户端已写出的字节；没写完的只列已写出的部分，不给内容 | `HccTwoSeen.c_places` |
| HAProxy 对请求的读取 | HAProxy 自己的计数 | `HapTaken.taken`、`HapTaken.taking` |
| HAProxy 写给 nginx 的消息，nginx 的读取 | 两个程序各自的记录 | `HccXSeen.seen` |
| nginx 的响应，HAProxy 的读取 | 同上 | `HccXSeen.seen` |
| HAProxy 写给客户端的响应，客户端的读取 | HAProxy 的写出事件；客户端自己的记录 | `HccTwoSeen.seen_front` |
| 请求转发与响应回传 | 生成消息与写出响应的那一步 | `HccTwoSeen.forwards`、`HccTwoSeen.relays` |

**忠实性的限制：**

| 项目 | 说明 | 影响 |
| --- | --- | --- |
| `External` 来源 | 两跳观察中的来源标为外部，没有对应到 HF 的执行 | 不能由此主张 HF 上的安全 |
| 关闭 | HAProxy 不知道后端何时关闭；它对客户端连接的关闭也没有记录 | 未完成的部分标为进行中 |
| 请求内容 | HAProxy 写出的请求按 HF 的严格文法读字节得到，不是读内部结构 | 依赖 HF 的文法 |
| 剩余正文的去向 | 处理与丢弃之分没有位置记录，另由 `HccOctets.where_is` 与 `HccXSafe.settled_means` 陈述 | 判定本身不反映 |
| 内容 | `views` 是参数，由 `Views` 条件限定；存在性已证 | 判定与选择无关 |
| 观察对执行是否忠实 | 是定义的选择，不是定理 | 引用 `TSafe` 时要另外说明 |

<a id="iv925"></a>
## IV925：单跳安全与整链安全

| 命题 | 范围 | 定理 |
| --- | --- | --- |
| 整链 `TSafe` ⇒ 两跳各自 `Safe` | 任意观察 | `XTwo.tsafe_hops` |
| 两跳各自 `Safe` ⇏ 整链 `TSafe` | 一般观察 | `HccTwoFinal.hops_not_chain` |
| 两跳各自 `Safe` ⇔ 整链 `TSafe` | **本文执行域内**的观察 | `HccTwoFinal.chain_of_hops` |

第二行与第三行不矛盾。一般的观察中，转发记录可以是任意的。执行域内的观察中，转发记录由同一次执行给出，`Recorded` 已经保证它正确，所以剩下的只有两跳各自是否完成。换句话说，**跨跳关联的证据正是逐跳验证之外缺少的那一部分**，IV-X 证明了这两个函数模型提供它。

第三行是本阶段新增的定理。它不表示逐跳检查对其他实现就够了。

<a id="iv926"></a>
## IV926：见证

| 情形 | 判定 | 定理 |
| --- | --- | --- |
| 先读完正文再回答 | `TSafe` | `HccTwoWit.plain_two` |
| 提前响应，正文还在客户端 | `TGap` | `HccTwoWit.early_two` |
| 提前响应，正文随后全部丢弃 | `TSafe` | `HccTwoWit.early_two` |
| 之后复用两条连接，完成内容相同的第二个请求 | `TSafe` | `HccTwoWit.early_two`、`HccTwoWit.reuse_two` |
| 第二跳已完成，客户端还没有读取响应 | `TGap` | `HccTwoWit.unread_gap` |
| 提前响应后带着未读正文关闭 | 第二跳是 `Gap`，域内的后续状态都是 `Gap` | `HccXSafeWit.closed_stays_gap` |
| 两个请求都等到 `100 Continue` 才发送正文 | HCC v1 的 `Safe` | `HccLateWit.both_wait` |

最后一行用的是较早阶段的 HCC v1 观察。关闭一行只有第二跳的见证；由 `XTwo.tsafe_hops`，第二跳不是 `Safe` 时整链也不是 `TSafe`。所有见证都是函数模型的执行，没有向真实程序发送任何字节。

<a id="iv927"></a>
## IV927：额外的关联信息为什么必要

| 去掉或改动的信息 | 结果 | 定理 |
| --- | --- | --- |
| 对调请求转发记录，其他一切不变 | 两跳仍各自 `Safe`，整链由 `TSafe` 变为 `TViol` | `HccTwoFinal.hops_not_chain`、`HccTwoWit.reuse_two` |
| 只看内容，不看编号 | 内容相同的两个请求与两个响应无法区分；按编号可以 | `HccXSafeWit.f_apart`、`HccWhose.whose_apart` |
| 漏列正在写的消息，却声明列表完整 | 单跳变为 `Viol` | `HccXRun.a_short` |
| 只在一侧保留 `Connection` 字段 | 单跳变为 `Viol` | `HccXRun.b_raw` |

第一行的两份观察中，每条连接上的全部字节相同。逐跳的通信记录因此不足以确定端到端的响应归属，代理内部的转发事实有独立的信息价值。

**对调后的记录没有本模型中的执行见证。** 上表证明的是判定的区分能力，不是 HAProxy 存在错配执行的证据。

<a id="iv928"></a>
## IV928：尚未解决的限制与开放义务

| 项目 | 状态 |
| --- | --- |
| IV-O415a 请求没写完时的 HCC v1 表达 | 开放，属于 HCC v1 的表达范围；HCC-X v0.1 能构造这种观察，判为 `TGap` |
| 提前响应后关闭的执行不能判为 `Safe` | IV-X-D3-B2-B 的结果 C，属于定义的完成性要求，已移交 SD-II |
| IV-O417b 客户端的关闭、`101`、未完成响应的解析进度、具体客户端程序 | 开放 |
| IV-O417c 发送决定与实际读到的内容之间的因果 | 开放 |
| HAProxy 自己生成或替换的响应 | 域外；仍成立的定理见 [IV919](iv-x-e1.md#local) |
| 分块正文、trailer、CONNECT、协议切换 | 域外 |
| 重试、连接池、多个客户端、HTTP/2 与 HTTP/3 | 域外 |
| 程序拒绝请求之后的状态 | 域外 |
| 活性：正文会到达，执行会完成，连接会关闭 | 没有证明 |
| 函数模型到 C 程序 | 见 [IV923](#iv923) |

**重启条件：**

| 重启方向（按优先级） | 触发条件 |
| --- | --- |
| HCC-X 后续版本迁移 | 新版本稳定，并存在明确的实现证据需求 |
| HTTP/2 到 HTTP/1.1 | 跨版本具体实现成为主线任务 |
| HAProxy 本地响应与响应替换 | 安全定义需要验证具体代理的处置行为 |
| 分块正文 | 定长限制直接阻碍新的主要研究结论 |
| C 合同精化 | 某项可信前提对核心结论产生实质影响 |

每次重启需要有具体的研究问题、预期定理与停止条件。

HTTP/2、HTTP/3 与跨版本代理仍是项目的长期目标。这里收尾的只是当前 HTTP/1.1 实现组合的研究阶段。

<a id="iv929"></a>
## IV929：统一引用入口与复现

**引用入口。** 新的引用从 `implementations/lifecycle/HccTwoFinal.v` 开始：

| 需要 | 引用 |
| --- | --- |
| 整链判定与转发记录，一条定理 | `HccTwoFinal.two_hop_final` |
| 单跳与整链的关系 | `HccTwoFinal.chain_of_hops`、`HccTwoFinal.hops_not_chain` |
| 只要第二跳，不要客户端模型 | `HccXSafe.never_viol`、`HccXSafe.safe_iff` |
| 只要响应归属，不要 HCC-X | `HccWhose.whose` |
| 前提能够满足，结论不是空真 | `HccTwoSafe.two_views`、`HccTwoWit.reuse_two` |
| 已完成的状态可以由客户端的读取达到 | `HccTwoSafe.rest_reached` |

引用时必须注明：HCC-X v0.1 的[固定版本](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/evidence/sd-ii-t/hccx-v01.json)；函数模型；[执行域](#iv921)；[可信前提](#iv922)。

**复现**（在仓库根目录）：

```sh
# 编译总定理和它依赖的全部文件
nix develop --command dune build ./implementations/lifecycle/HccTwoFinal.vo
# 公理、分层、前提依赖检查；需要先完成上面目录的全部编译
nix develop --command dune build ./implementations/lifecycle
nix develop --command bash scripts/check-iv-life.sh
```

检查脚本列出这个目录中每条定理的公理依赖，要求全部为空；还检查完成条件与执行域的定义不依赖任何安全定义（`TwoSettled`、`TwoDomain`）、转发记录不依赖 nginx 与判定（`ProxyRecords`）、每个文件加载了哪些研究线的定义。C 层证据的检查命令见 [`iv-hap-final.md`](iv-hap-final.md) 与 [`iv-vi-d.md`](iv-vi-d.md)。

<a id="iv930"></a>
## IV930：总验收与冻结

| 阶段 | 编号 | 成果 | 报告 |
| --- | --- | --- | --- |
| A | IV501–IV530 | 请求转发记录与 SD-II 的 `FwdC` 对应 | [`iv-x-a.md`](iv-x-a.md) |
| B | IV531–IV560 | 同一次执行上的逐跳请求一致性 | [`iv-x-b.md`](iv-x-b.md) |
| C1、C2、C3 | IV561–IV660 | 响应的生成、回传与归属；HCC v1 的判定；关闭与复用 | [`iv-x-c1.md`](iv-x-c1.md)、[`iv-x-c2.md`](iv-x-c2.md)、[`iv-x-c2-hcc.md`](iv-x-c2-hcc.md)、[`iv-x-c3.md`](iv-x-c3.md) |
| D1、D2 | IV661–IV720 | 归属由对象与指针的单步规则推出；未完成的读取 | [`iv-x-d1.md`](iv-x-d1.md)、[`iv-x-d2.md`](iv-x-d2.md) |
| D3-A、D3-B1、D3-B1-R | IV721–IV800 | `100 Continue`；流式转发；正文晚到后的复用 | [`iv-x-d3a.md`](iv-x-d3a.md)、[`iv-x-d3b1.md`](iv-x-d3b1.md)、[`iv-x-d3b1r.md`](iv-x-d3b1r.md) |
| D3-B2 | IV801–IV890 | 提前响应；未完成请求的归属；单跳的一般安全定理 | [`iv-x-d3b2a.md`](iv-x-d3b2a.md)、[`iv-x-d3b2b.md`](iv-x-d3b2b.md)、[`iv-x-d3b2c.md`](iv-x-d3b2c.md) |
| E1 | IV891–IV920 | 完整两跳的转发一致性与整链判定 | [`iv-x-e1.md`](iv-x-e1.md) |

**用户总验收（2026-12-28）：通过。** IV921–IV930 全部完成，IV-X 正式闭合，IV 全线（IV 至 IV-X）暂停主动扩展，不安排 IV931。

**冻结清单。** 名称与陈述保持不变；需要更强的结论时另立定理。

| 定理 | 用途 |
| --- | --- |
| `HccTwoFinal.two_hop_final` | 完整两跳最终定理 |
| `HccTwoFinal.chain_of_hops` | 执行域内逐跳与整链等价 |
| `HccTwoFinal.hops_not_chain` | 一般观察下逐跳安全不充分 |
| `HccXSafe.never_viol` | 第二跳一般无冲突 |
| `HccXSafe.safe_iff` | 第二跳完成条件的刻画 |
| `HccWhose.whose` | 独立于 HCC-X 的响应归属 |
| `HccTwoSafe.two_views` | 观察存在 |
| `HccTwoSafe.rest_reached` | 客户端可以完成读取 |
| `HccTwoWit.reuse_two` | 非空见证与关联错误对照 |

**引用时必须保留的边界：** HAProxy 3.5.0 与 nginx 1.31.10 的函数模型；指定的客户端响应读取模型；HTTP/1.1 到 HTTP/1.1；定长或无正文；一条前端连接与一条后端连接；任意有限多个请求；响应包括已建模的 `100` 与提前最终响应；HCC-X v0.1 冻结版本；C 层只有部分合同，其余是源码阅读前提，**IV-O414、IV-O418、IV-O419、IV-O420b 不得省略**；活性与真实部署的全面安全性没有证明。

**暂停期间：**

| 允许 | 不主动开展 |
| --- | --- |
| 修正已确认的证明错误 | 新的 nginx 或 HAProxy 底层 C 证明 |
| 修正报告中的事实或引用错误 | 新的请求与响应类型 |
| 维护构建与持续集成的兼容性 | 分块正文、重试与连接池建模 |
| 为其他研究线提供现有定理的引用说明 | 新的第三方实现 |
| 登记新的实现证据需求 | 新的元理论与评价体系；对未来安全定义的预先迁移 |

重启条件见 [IV928](#iv928)。
