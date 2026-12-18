# SD39：外部参照协议

本文规定外部评估用哪些公开研究作参照，以及如何从中取出评估单位。协议在应用候选定义（SD44）之前写定。按项目约定，评估只使用公开文献中的描述，不在真实软件或环境中复现任何技术。

## 1. 纳入标准

一项公开工作进入**主参照集**，必须同时满足以下四条：

1. James Kettle（PortSwigger Research）以请求走私或 desync 为主题的公开研究；或者是确立「HTTP Request Smuggling」这一术语的原始论文。后者作为锚点。
2. 有公开的论文、白皮书或研究文章，可以引用到具体段落。
3. 至少描述一类**技术**，即一种让两方对同一条连接上的报文划分或解释产生分歧的方式；而不只是一个产品漏洞。
4. 发表于 2026-12-18 之前。

## 2. 排除标准

| 排除项 | 理由 | 去向 |
| --- | --- | --- |
| 单个 CVE、单个产品的报告 | 评估单位是技术类别，单个实例由所属类别代表 | 不纳入 |
| 纯检测方法（时延探测、差分探测） | 它们判断有无分歧，本身不是一类分歧 | 在术语表中说明（SD40） |
| 纯影响或利用方式（缓存投毒、请求劫持、凭据窃取） | 影响属于 O5，不属于结构 | 记为「影响」，不作为类别 |
| 其他作者的工作：Klein 2020–2021 的 HTTP Request Smuggling 系列、TE.0（2024）、学术差分测试工作（如 T-Reqs）、2026 年 *CRLF-Powered Desync Attacks* 等 | 本轮按评审要求以 Kettle 为外部参照；其余作为次级参照集，留给下一轮 | 次级参照集，未评估 |
| HTTP Response Splitting（Klein 2004） | 应用把换行注入响应，是不同的术语和方向 | 只在术语表中区分 |

## 3. 主参照集

| # | 工作 | 年份 | 出处 |
| --- | --- | --- | --- |
| E0 | Linhart, Klein, Heled, Orrin, *HTTP Request Smuggling*（Watchfire） | 2005 | [Bugtraq 公告](https://seclists.org/bugtraq/2005/Jun/25) |
| E1 | Kettle, *HTTP Desync Attacks: Request Smuggling Reborn* | 2019 | [Black Hat EU 2019 讲稿](https://i.blackhat.com/eu-19/Wednesday/eu-19-Kettle-HTTP-Desync-Attacks-Request-Smuggling-Reborn.pdf) |
| E2 | Kettle, *HTTP/2: The Sequel is Always Worse* | 2021 | [PortSwigger Research](https://portswigger.net/research/http2) |
| E3 | Kettle, *Browser-Powered Desync Attacks* | 2022 | [PortSwigger Research](https://portswigger.net/research/browser-powered-desync-attacks) |
| E4 | Kettle, *HTTP/1.1 Must Die: The Desync Endgame* | 2025 | [PortSwigger Research](https://portswigger.net/research/http1-must-die) |

## 4. 评估单位：技术类别

从 E0–E4 中按文献自己的命名取出技术类别。同一机制的变体合并，例如 TE 头的各种混淆写法都算一类。

| # | 类别 | 出处 | 文献对它的定位 |
| --- | --- | --- | --- |
| C1 | CL.CL（两个 Content-Length） | E0、E1 | 请求走私 |
| C2 | CL.TE、TE.CL | E0、E1 | 请求走私 |
| C3 | TE.TE（混淆 Transfer-Encoding） | E1 | 达成 C2 的手段 |
| C4 | H2.CL | E2 | 降级上的 desync |
| C5 | H2.TE，含通过头部值、头部名、请求行注入实现的 H2.TE | E2 | 降级上的 desync |
| C6 | H2.X：经头部注入的请求拆分 | E2 | 降级上的 desync |
| C7 | 请求隧道（request tunnelling） | E2 | 「请求走私的一个变体」 |
| C8 | 响应队列投毒 | E2（顺带提及） | 走私的后果 |
| C9 | CL.0、H2.0 | E3 | desync |
| C10 | client-side desync | E3 | desync（浏览器作前端） |
| C11 | pause-based desync | E3 | desync（超时处理） |
| C12 | first-request validation | E3 | 「HTTP 处理异常」，连接状态攻击 |
| C13 | first-request routing | E3 | 同上；文中说它「本身不是漏洞」 |
| C14 | 0.CL（借助早响应 gadget） | E4 | desync |
| C15 | Expect 引起的 desync | E4 | desync |
| C16 | V-H、H-V 头部可见性分歧 | E4 | 解析分歧；常可转为 CL.0 |

E0、E1 中的缓存投毒、请求劫持、绕过规则等归为影响，不作为类别。E4 的 *Lie 2*（「HTTP/1.1 desync 只能由解析分歧引起」是错的）是对概念关系的陈述，在术语表中处理。

## 5. 编码规则

对每个类别先记录与候选定义无关的属性，再在 SD44 中应用候选定义：

| 属性 | 取值 |
| --- | --- |
| a1 分歧所在的跳 | 前端→后端；浏览器→服务器；H2→H1 降级后的 H1 跳；无（连接状态） |
| a2 方向 | 请求；响应 |
| a3 对报文划分的效果 | **E** 下游提前结束，其余字节开启下一条消息；**E_h** 提前结束发生在头部内；**L** 下游读进下一条请求；**H** 消息结束一致、头部结束不一致；**F** 只在字段层面分歧；**N** 划分不变 |
| a4 成因 | 解析分歧、超时、连接复用策略、头部注入、协议转换 |
| a5 文献定位 | 走私或 desync；相关但非走私；后果 |

a3 只取决于文献描述的报文划分，与成因无关。SD41 给出 a3 各取值的标准配置：**E** 为 `p_clte`、`p_cl0`，**E_h** 为 `p_split`，**L** 为 `p_0cl`，**H** 为 `p_head`，**N** 为 `n_pipe`。

## 6. 独立性声明

这一轮是**回顾性**评估，不是盲测：

- [`kettle-mapping.md`](kettle-mapping.md) 已经参与了此前的模型设计；
- 对照配置（SD41）由定义的作者在知道定义之后构造；
- 类别编码与评估由同一方完成。

缓解措施有三：定义已在评估前机器冻结（SD38）；编码规则写在评估之前（本节）；每个判定都可以由 `SDControls.classify` 重算。真正独立的检验需要另一方按本协议重新编码 C1–C16，或使用次级参照集，并与 SD44 的判定比对。
