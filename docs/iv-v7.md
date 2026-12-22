# IV-II-C1：同一份 HTTP 状态上的局部合同组合（IV-F11、IV-F12、IV61–IV70）

此前五个局部关系各自成立，也各自非空，但没有定理说它们的回答可以来自同一个请求。本轮定义一份最小的请求状态，让一个请求依次经过五个阶段，每个阶段从上一个阶段留下的状态出发。

**结论。** 目标从 ⋀∃sᵢ Rᵢ(sᵢ) 变成了一条状态链上的两个独立定理：

```
精化    JRun_c T ge s fs out  ⟹  out 就是参考决策的结局            StateLink.joint_refines_c
存在    解析器接受 s，头部值不以空格结尾  ⟹  ∃ out, JRun_c … s fs out   StateLink.joint_exists_c
```

`JRun_c` 是 Init(s₀) ∧ ⋀Rᵢ(sᵢ, sᵢ₊₁)：五个阶段的关系都从程序的合同读出，中间状态只有一份。精化定理对**每一条**这样的运行成立，拒绝的运行也在内；存在定理只说这样的运行不是空集。两者不能互相代替，最终的符合性目标是前者。

两个定理共同的前提只有散列表内容（N8i3）。环境条件（N8d3、N8f3）仍写在关系的定义里。

## 三个问题

**消除了哪些未经证明的假设？**

- N8i6，由人工审查改为机器证明。六个头部处理函数的 VST 合同都推出同一份共享内存上的合同：31 个头部字段、`connection_type`、`server`、`port` 与浏览器标志在一个内存谓词 `St` 里，没有写到的字段由框架规则保持不变。
- User-Agent 合同的参数。旧的非空性定理用固定的一个 NUL 作为值，与头部的实际值无关。现在参数就是这一行的字节加上调用者写入的 NUL（IV-F11）。
- N8f4、N8i4、N8j2、N8k2 四行各缩小一部分，见下表。它们没有被整行删除。

**新增了哪些不可避免的可信前提？** 没有新增的行。存在定理多了一个显式条件：头部值不以空格结尾。nginx 的头部调用者保存的每个值都满足它，这一点已证明（`IVNgxAgent.value_clean`、`IVNgxState.caller_lines`）。

**距离真实程序语义还剩多少层？** 层数没有变：VST 合同读成调用关系（N8h）仍是一层，C 源码的调用循环到连接模型 `IStep` 是另一层。变化在两层之间：阶段之间的状态传递原来整体靠读源码，现在只剩“调用者按这个顺序调用，并且在两次调用之间不写这些字段”。

## 剩余的人工前提

| 行 | 本轮证明的部分 | 剩下的部分 |
| --- | --- | --- |
| N8i6 | 全部：调用不改动别的字段与元素内容；返回后的内存就是模型的新状态 | — |
| N8i4 | 字段全为 NULL 的新请求就是初始状态（`new_state`）；每次调用看到的是上一次留下的状态（`lines_state`） | `ngx_http_alloc_request` 清零了请求；循环对每一行至多调用一次，两次调用之间不写这些字段 |
| N8f4 | 处理函数留下的状态满足 `AtHeaders`，由阶段推出，不再假设（`run_at_headers`）；字段中的指针为 NULL 当且仅当没有这一行（`first_value`） | 两个字段的初值 -1 与 0；这次调用紧跟在最后一行之后；两个单元的结构体按字段名对应 |
| N8j2 | 请求行函数交给头部读取的请求，字节、方法、版本与五个指针都是解析结果，Host 检查用的是同一份（`line_to_state`） | 一行分多次读入时两份合同的拼接；之后到使用 target 之前指针不变 |
| N8k2 | 头部整理之后，关闭判定要读的三个字段与同一个请求的状态一致（`prh_to_close`） | `ngx_http_process_request` 与 `ngx_http_read_early_body` 不写这些字段；入口处 `r->internal` 与 `r->keepalive` 为 0 |

不在本轮范围内：N8i3 保留为配置前提；N8d3、N8f3 保留为环境前提；N8d5 暂缓。通用的内存安全、并发安全与终止性不是目标。

<a id="iv-f11"></a>
## IV-F11：User-Agent 的合同参数

| 问题 | 结果 |
| --- | --- |
| 实际值与合同参数的对应 | `PrhLink.UaCall` 要求合同中的字节 `vb` 等于这一行的值加一个 NUL，长度参数等于值的长度 |
| 末尾空格 | 合同的前提。`ua_call_trim`：有回答的调用都在不以空格结尾的行上。`IVNgxAgent.value_clean`：头部调用者从初始状态出发保存的每个值都不以空格结尾 |
| NUL | 值中没有 NUL（同一个定理）；值之后的 NUL 由调用者写入，是合同的前提，写在内存谓词里 |
| 浏览器标志 | `ua_call_flags`：只有标志不同的两次调用，返回值与链表相同。标志不属于 Profile 的观察，`hst` 仍不保存它们 |

`hand_total_all` 因此增加了条件：每个值不以空格结尾。

<a id="iv-f12"></a>
## IV-F12：`seen` 的观察等价性

`PrhP` 用 `seen` 把 `keep_alive_n` 与虚拟服务器事件换成模型的值。需要的是一个关于下游的定理：换掉它们不影响任何决策。

观察函数是 `obs o = (返回值, content_length_n, chunked)`。`ObsIn R R'` 表示 R 的每个回答在 R' 中都有一个观察相同的回答。

| 定理 | 内容 |
| --- | --- |
| `IVNgxObs.body_at_obs`、`body_later_obs` | 正文读取只依赖 `obs` |
| `IVNgxObs.idec_obs`、`raw_decides` | 单次决策只依赖 `obs`；用未经替换的 `RawP` 得到同样的决策 |
| `IVNgxObsConn.step_obs`、`run_obs`、`raw_runs` | 连接模型的每一步与每条运行只依赖 `obs`，标签与投影都相同 |

这只说明当前的连接模型不读这两个字段，不说明它们对 nginx 没有影响：`keep_alive_n` 会改变连接超时。

<a id="iv61"></a>
## IV61：审计

| 状态 | 写入者 | 读取者 | 验证单元中的布局 |
| --- | --- | --- | --- |
| 请求行字节、解析器指针、`method`、`http_version` | 请求行解析 | Host 检查、target、头部整理、关闭判定 | `RL` |
| `headers_in` 的 31 个字段、`connection_type` | 六个处理函数 | 头部整理、关闭判定 | `Conn`、`Uniq`、`PHost`，三份完整布局 |
| `headers_in.server`、`port` | 请求行的 Host、Host 处理函数 | Host 处理函数、头部整理 | 同上 |
| `content_length_n`、`chunked`、`keep_alive_n` | 请求创建、头部整理 | 正文读取 | `Prh`，精简布局 |
| `r->keepalive` | 关闭判定 | 连接 | `Hnd` |

`StateCs.same_structs` 证明三个处理函数单元的结构体在请求、元素、连接与字符串上一致。`Prh`、`Hnd`、`RL` 的布局不同，只能按字段名对应，见 `layout-matrix.tsv`。

<a id="iv62"></a>
## IV62：共享状态

`IVNgxReqState.req` 有九个字段：请求行、解析器状态、版本、`server.len`、处理函数状态 `hst`、`content_length_n`、`chunked`、`keep_alive_n`、`keepalive`。表示关系：

- `Fresh`：请求创建之后的值；
- `Rec q x`：头部整理的一次调用的输入 `x` 就是状态 `q` 中的字段；
- `ka_of q`：关闭判定读取的字段；
- 内存一侧是 `StateMem.St`（处理函数）与 `StateLine.HeldLine`（请求行）。

`JRun` 的五个构造子对应五种结局：Host 检查拒绝、HTTP/0.9 请求、处理函数拒绝、头部整理拒绝、接受。定义不引用 `t_handle`、`t_target`、`t_close` 或 `c_host_ok`。

<a id="iv63"></a>
## IV63：请求行到 Host 与 target

`StateLine.line_to_state`：若请求行函数的合同到达头部读取，它交出的请求保存这一行的字节与解析结果，而且 Host 检查是在同一组指针与字节上通过的。陈述针对一次解析调用读完的行。模型一侧，`line_at` 与 `line_kept` 说明请求行的部分直到最后都不变，所以 target 取自同一行。

<a id="iv64"></a>
## IV64、IV65：处理函数

- `StateLink.new_state`：清零的字段就是 `St` 在初始状态 `hst0` 上的内存。`fresh_wf`：它满足处理函数合同需要的不变式。
- `StateMem.plain_state`、`conn_state`、`ua_state` 与 `StateMem2.unique_state`、`proxy_state`、`host_state`：已证明的合同推出 `St` 上的合同（VST 的 `funspec_sub`）。对应的 `…_body` 是函数体定理。
- `StateLink.lines_state`：程序关系的一次循环，经过的正是这些合同写明的状态。

两处边界。Proxy-Connection 的元素不进入任何字段，合同把它原样交还。`finalize` 之后的内存没有描述：请求已经结束，后面没有阶段使用它。

<a id="iv66"></a>
## IV66、IV67：头部整理的输入

`run_at_headers`：若一次调用的输入是状态中的字段（`Rec`），`AtHeaders` 成立。`run_prh` 把它与 `Rep`、`Env` 合并，得到模型输入上的 `PrhP`。`AtHeaders` 从此不是假设，而是阶段的结果。

<a id="iv68"></a>
## IV68：关闭判定的字段

`StateLink.prh_to_close` 从合同的后置条件读出：`method`、`http_version`、`connection_type` 不变，`content_length_n`、`chunked`、`keep_alive_n` 等于回答。`run_state_rep`：接受的请求满足 `StateRep`，所以 `KaRun` 的回答就是 `CloseK` 的回答。

<a id="iv69"></a>
## IV69：联合精化

| 定理 | 内容 |
| --- | --- |
| `IVNgxState.joint_local` | 接受的运行同时给出五个关系的回答，它们的行、解析状态、处理状态、方法与版本相同 |
| `IVNgxState.joint_refines` | 每条运行的结局等于参考决策，前提是单次调用的合同 |
| `IVNgxState.joint_idec` | 与三个调用者的运行合在一起，就是连接模型的一次决策 `IDec` |
| `StateLink.joint_refines_c`、`joint_idec_c` | 上面的定理取程序的关系 |

<a id="iv70"></a>
## IV70：审计

- **联合非空性。** `joint_exists_c` 的条件是：行的长度小于 2⁶⁴ − 1，每个元素是字节，解析器接受，头部值不以空格结尾。`joint_accepts_c`：参考读者接受时，存在接受的运行，而且每条运行都接受。
- **没有假设一致性。** 中间状态由关系给出，没有“五个结果相互一致”这样的前提。
- **见证的来源。** 存在定理中的调用取自合同的后置条件，不是一次真实执行的内存；关闭判定取自 `KaWit` 的 Clight 执行。所以它说明关系的组合不空，不说明 nginx 会走到某个状态。
- **公理。** 桥接文件对全局环境封闭；一体化构建的定理由 `e2e/Audit.v` 打印，与 `e2e/axioms.txt` 比较，没有新增公理。

| 行 | 内容 | 状态 |
| --- | --- | --- |
| N8i6 | 共享内存上的处理函数合同 | 机器证明（一体化构建），原为人工审查 |
| N8i10 | 头部值不以空格结尾、不含 NUL | 机器证明 |
| N8r | 同一状态上的联合精化与联合存在性 | 机器证明 |
| N8r1 | 同上，取程序的关系；阶段之间的交接 | 机器证明（一体化构建） |
| N8s | `seen` 的观察等价性 | 机器证明 |
| N8i4、N8f4、N8j2、N8k2 | 见“剩余的人工前提” | 人工审查，范围缩小 |

## 对后续任务的影响

IV-II-C2 的对象是调用循环：N8o1–N8o5 与上表右列。它们都是“调用者做什么”，不再有“被调函数留下什么”。IV-II-FINAL 汇总 nginx 的结论与可信基，之后转向 HAProxy。
