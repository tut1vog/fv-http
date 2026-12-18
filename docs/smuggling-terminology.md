# SD40：术语审查

本文对照公开文献（[SD39](smuggling-eval-protocol.md) 的 E0–E4）中的用语与本仓库的形式化对象。文献里这些词多数没有给出形式定义。下表的「文献用法」是根据文中的使用方式归纳的，括号里注明出处；「形式化对象」是本仓库中最接近的定义。

## 1. 三层对象（回顾 SD04）

| 层 | 对象 | 本仓库的定义 |
| --- | --- | --- |
| 解析器对 | 两个解析器在一个输入上的行为 | `ParseDisc`、`AcceptDisc`、`BoundaryDisc` |
| 执行 | 一条连接上的写入、提交与来源 | `Desync`、`StructViolation`、`MsgViolation`、`RefViolation`、`Swallowed`、`Integrity` |
| 系统与外部策略 | 轨迹集合与安全后果 | 未形式化（O5） |

文献的用语跨越这三层。例如 E4 使用这些词的方式大致是一条因果链：parser discrepancy 是成因，desync 是连接状态，request smuggling 是建立在 desync 上的攻击。

## 2. 术语表

| 术语 | 文献用法 | 形式化对象 | 差别 |
| --- | --- | --- | --- |
| HTTP request smuggling | HTTP 设备对畸形请求的解析分歧被用来实施缓存投毒、绕过 WAF 等攻击（E0 的摘要）；建立在 desync 上的攻击（E1、E4） | `MsgViolation`、`RefViolation`（结构层） | 文献的用法包含利用与影响；形式化只判结构。E2 把 tunnelling 也算作「请求走私的一个变体」，而两者的区别只在影响 |
| desync / desynchronization | 前后端对请求边界的认识不再一致的连接状态（E1–E4） | 最接近 `MsgViolation`；`Desync` 是更弱的边界失配 | **用词冲突**：本仓库的 `Desync` 是「某次提交不在对应写入的末尾结束」，提前关闭（`n_close`）与关闭读取（`n_tailclose`）也满足它，而文献不会把这些叫作 desync。本文建议把 `Desync` 读作「边界失配」，文献意义上的 desync 对应消息来源违反 |
| parser discrepancy / parsing discrepancy | 链上两台服务器对同一请求读法不同（E4）；检测工具以此为对象 | `ParseDisc`（解析器对层） | 是成因，不是执行性质。E4 的 *Lie 2* 指出 desync 不一定来自解析分歧；本仓库与之一致：`H2Stream.ex_progressive_smuggles` 的走私全部取值都在 RFC 内（见 [`kettle-mapping.md`](kettle-mapping.md)） |
| CL.TE、TE.CL、CL.0、0.CL、H2.CL…… | 「前端用什么定长度.后端用什么定长度」的简记（E1–E4） | 成因的标签；效果对应 SD41 的 `p_clte`、`p_cl0`、`p_0cl` | 标签描述成因，配置描述效果；不同标签可以有同一效果，例如 CL.0 与 pause-based 都是 `p_cl0` 形状 |
| request splitting | 经头部注入，使一个请求在下一跳变成两个（E2 的 H2.X） | `MsgViolation`（`p_split`） | 需要假设 A1：写入方的请求边界由它的意图给出，而不是由重新解析它的输出给出（见 SD43） |
| request tunnelling | 前端不复用后端连接时的走私：只能影响攻击者自己的回应（E2） | 结构上与走私相同 | 形式化不区分 tunnelling 与 smuggling；区别在影响（O5） |
| response queue poisoning | 走私一条完整请求后，响应与请求错位（E2 顺带提及） | 请求方向：完整走私的 `p_cl0` 形状；响应方向未实例化 | 是后果，不是独立类别 |
| client-side desync | 浏览器作前端，服务器忽略内容长度（E3） | 写入方是浏览器的单跳；`p_cl0` | 写入方的身份不影响定义 |
| pause-based desync | 服务器超时后保留连接，剩余字节被读成新请求（E3） | `p_cl0` | 成因是时间，定义只看效果 |
| connection-state attack（first-request validation、routing） | 服务器假设同一连接上的请求共享属性（E3 称为「HTTP 处理异常」，并说 routing「本身不是漏洞」） | 划分不变（`n_pipe` 形状）；授权的有效期是 O10 | 结构性定义一律判为不违反，这与 E3 把它们与 desync 分开叙述一致 |
| early-response gadget | 让后端在内容到达前就回答的端点（E4） | 不是类别；它让 0.CL 可利用 | 无 |
| V-H、H-V | 前端可见、后端不可见的头部，或反之（E4） | 字段层分歧；二元语法看不到（`no_syn_definition_fine`），除非它改变了分帧（转为 CL.0 等）或头部结束（`p_head`） | 是检测对象与成因 |
| HTTP response splitting | 应用把换行注入响应头（Klein 2004，不在参照集内） | 不在模型内 | 方向与成因都不同；不要与 request splitting 混用 |
| cache poisoning、request hijacking | 走私的利用方式（E0、E1） | 影响（O5） | 无 |

## 3. 本仓库内部的用语调整

1. 中文文档里「失步」一直对应 `Desync`。为避免与文献的 desync 混淆，从 v5 起 `Desync` 的中文名改为**边界失配**；文献意义的 desync 写作「desync（文献）」。v1–v4 原文不改，在 v5 中说明。
2. 「请求走私」在本仓库中**不再指单一定义**。结构层的候选是消息来源违反（K3）与二元语法参照违反（K4）。文献意义的请求走私还包括利用与影响，见 v5 §5。
3. 「吞请求」（`Swallowed`，O18）是新的术语，不对应文献中的任何类别。
