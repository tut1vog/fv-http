# IV-II-FINAL：nginx 阶段性闭合（IV-F20–IV-F27）

> fv-http 已经为 nginx 1.31.10 建立独立于候选 Profile 和 SD 的单请求 HTTP 实现语义，并在明确的配置、环境及调用合同假设下，机器证明了多个实际 C 函数与该语义之间的对应关系，以及适用范围内调用者运行的观察精化。

这句话不包含：任意真实执行都被覆盖；完整二进制符合性；一条连接上的多个请求；转发与响应；通用的终止性、内存安全与并发安全。

本轮之后，不再主动加深 nginx 的证明。剩余义务都登记在 [`pc-evidence.tsv`](pc-evidence.tsv)，由使用者按需要重新打开。

## 三个问题

**消除了哪些未经证明的假设？**

- 正常完成与协议拒绝不会被记成“提前结束”。原来 `CStep` 允许任何阶段随时提前结束，合同一侧也只说明“没有交给头部循环”。现在提前结束必须带原因，两个循环中只能发生在解析器还没有回答时，或在一行将要保存时；从合同推出的提前结束都有合同记录的最后一个事件作证（IV-F20）。
- 头部循环的调用顺序、“结束之后没有下一轮”、“没有处理函数的名字之后循环继续”、“一次保存恰好一行”，都只由循环合同推出，不再是 `head_steps` 的前提（IV-F21）。
- 两个循环的合同到 `WRun` 的组合现在是一条定理，剩下的连接条件写在它的前提里（IV-F22）。

**新增了哪些不可避免的可信前提？** 没有新增，但有两处原来没有写清楚，现在单独登记：

- 处理函数拒绝时循环在那里结束，没有拒绝时循环不在那里结束。循环合同同时允许两种结果，没有说明哪个返回值对应哪一种（归入 N8i4）。
- 有几种结束只记录了“发生了”，没有描述被调函数的决定（N8u3）。

**距离真实程序语义还剩多少层？** 仍是两层：VST 合同读成调用关系（N8h）；合同之间的连接（N8i4、N8f4、N8j2、N8k2、N8o5、N8u3）。

<a id="iv-f20"></a>
## IV-F20：结束的分类与覆盖

`IVNgxCaller.outcome_of` 把每种结束分为五类：

| 类别 | 结束方式 | 说明 |
| --- | --- | --- |
| 正常完成 | `EAcc`、`E09` | `Done` |
| 协议拒绝 | `ELine`、`EHost`、`EHeader`、`EHand`、`EPrh`、`EBody` | 除 `EBody` 外都是 `Done`。`WRun` 没有 chunked 正文格式错误的结局 |
| 配置上限 | `CutCap` | 414、494：缓冲区的大小或个数，头部行数 |
| 环境中断 | `CutRead`、`CutMem` | 读取失败（对端关闭、出错、读事件注册失败）；内存不足 |
| 未分类退出 | `CutUri`、`CutServer`、`CutAfter` | 见下 |

**调用者一侧。** `may_cut` 限定提前结束的位置：

| 位置 | 允许的原因 | 条件 |
| --- | --- | --- |
| 请求行循环 | `CutRead`、`CutMem`、`CutCap` | 解析器返回 `NGX_AGAIN` |
| Host 检查之前或之后 | `CutUri`、`CutMem`、`CutServer` | — |
| 头部循环 | `CutRead`、`CutMem`、`CutCap` | 解析器返回 `NGX_AGAIN` |
| 头部循环 | `CutMem`、`CutCap` | 刚结束的一行将要保存 |
| 头部循环之后 | `CutAfter` | —（靠阅读） |

`cut_line_waits`：没有调用任何函数就因读取失败或缓冲区上限结束时，已读的全部字节上，请求行解析器的回答是 `NGX_AGAIN`。所以完整的请求行与被解析器拒绝的请求行都不会这样结束。空行与格式错误的头部行也不在表中。

**合同一侧。** 每种提前结束都对应合同最后记录的事件（`LCut`、`HCut`）：

| 原因 | 请求行合同 | 头部循环合同 |
| --- | --- | --- |
| `CutRead` | 最后一次读取返回 `NGX_ERROR` | 同左 |
| `CutMem` | 以 500 关闭 | 同左 |
| `CutCap` | 以 414 结束 | 以 494 结束 |
| `CutUri` | `ngx_http_process_request_uri` 返回错误 | — |
| `CutServer` | `ngx_http_set_virtual_server` 返回 `NGX_ERROR` | — |

| 定理 | 内容 |
| --- | --- |
| `line_sure` | 合同把请求交给头部循环时，调用者就在头部循环；合同以 HTTP/0.9 交给 `ngx_http_process_request` 时，调用者以 `E09` 结束；没有上表的事件时，调用者已交给头部循环，或是 `Done` |
| `head_sure`、`empty_not_cut` | 最后一轮没有上表的事件时，调用者在头部整理之前，或已经拒绝；空行那一轮没有上表的事件 |

只看事件，读取失败与请求行格式错误可以同样以 400 结束。区分它们的是合同中最后一次读取的返回值，不是状态码。

**仍是人工前提的部分（N8u3）：**

- `ngx_http_process_request_uri` 的错误：它对无法规范化的 URI 返回 400，内存不足时返回 500。合同只给出返回值，所以这里可能包含对请求的拒绝；
- `ngx_http_set_virtual_server` 的错误：内存不足、正则匹配失败，或名字与 TLS 协商的不同；
- 头部循环之后语义没有描述的任何结束：`ngx_http_process_request` 的 TLS 检查、`client_max_body_size`、读取正文失败等；
- 读事件超时（408）：两个合同都在进入循环之前单独给出，不是 `CStep` 的步骤。

<a id="iv-f21"></a>
## IV-F21：`Answers` 的拆分

`Answers` 已删除。前提只剩 `SemCaller.Handled`。

| 性质 | 证据 |
| --- | --- |
| 每个保存的行是一行，在自己的那一轮查表、至多调用一个处理函数 | 机器证明：`loop_order`，只用循环合同 |
| 结束循环的一轮是最后一轮 | 机器证明：`loop_order` |
| 名字没有处理函数时，循环继续 | 机器证明：`loop_order` |
| 头部整理至多调用一次，在最后一轮，那一轮不保存行 | 机器证明：`loop_order` |
| 这次调用就是处理函数自己的合同描述的调用，作用在之前各次调用留下的状态上 | 前提：`Handled` 中的 `Handle1`（N8i4） |
| 有处理函数时，循环在这里结束，当且仅当处理函数拒绝 | 前提：`Handled`（N8i4） |
| 循环的表中没有处理函数的名字，在 `Handle1` 的查表中也没有 | 前提：`Handled`（N8i4、N8i3） |
| 各次回答已知后，全部头部行依次处理，结果是 `Lines`；有拒绝时循环在拒绝处结束 | 机器证明：`handled_lines` |

因此 N8o4 的机器证明现在只指顺序；N8o3 依赖 N8i4。

第二个前提来自循环合同的写法：处理函数的返回值没有记录在事件里（`PrhModel.PB_stored`）。要去掉它，需要修改合同并重新证明 `ngx_http_process_request_headers`。

<a id="iv-f22"></a>
## IV-F22：从合同到 `WRun` 的组合条件

    VST 合同 ──line_steps、head_steps──▶ CallerRun ──caller_refines_c──▶ WRun

`SemCaller.contracts_refine` 把三段合成一条定理：请求行合同的每次运行都是调用者的运行；交给头部循环后，头部循环合同的每次调用接着它继续；调用者 `Done` 时，在以已读字节开头的每条流上都有结局一致的 `WRun`。

| 条件 | 在哪一段 | 性质 |
| --- | --- | --- |
| VST 合同读成执行关系，部分正确性 | 之前 | 人工（N8h）；请求行解析函数已由执行证明（N8c） |
| 新请求：缓冲区从起点开始，解析状态为初值 | 请求行 | 前提；不含流水线中的后续请求 |
| `HRel`：头部循环从请求行留下的缓冲区、位置与解析状态开始 | 两个循环之间 | 人工：两个合同用两份结构体副本描述同一个请求（N8i4） |
| `allow_underscores` 关闭、`ignore_invalid_headers` 打开 | 头部循环 | 配置 |
| `Handled` | 头部循环 | 人工（N8i4） |
| 散列表保存静态的各行 | 头部循环、`WRun` | 人工（N8i3） |
| `Done` | 到 `WRun` | 适用范围，见 IV-F20 |
| `StreamOk`：元素是字节，长度小于 2^64 − 1 | 到 `WRun` | 适用范围 |
| 头部循环之后的调用顺序与正文过滤器的出口 | `CStep` 自身 | 人工（N8f4、N8k2、N8o5、N8u3）。合同没有覆盖这一段，`contracts_refine` 也只到头部循环结束 |

所以，以请求行错误、Host 拒绝、HTTP/0.9、头部行格式错误或处理函数拒绝结束的请求，已有从合同到 `WRun` 的完整定理；被接受的请求与头部整理的拒绝，还要加上最后一行的人工前提。

<a id="iv-f23"></a>
## IV-F23：剩余前提与可信基

**人工前提**（需要阅读源码才能相信）：

| 行 | 内容 |
| --- | --- |
| N8h | VST 合同读成执行上的关系 |
| N8i3 | 运行时散列表的内容与查找方式 |
| N8i4 | 初值为零；循环中的调用就是处理函数合同描述的调用；循环的结束与返回值一致；读取与换缓冲区不写共享字段 |
| N8f4 | `content_length_n`、`chunked` 的初值；两份结构体是同一个请求 |
| N8j2 | 交接之后，请求行的字节与指针不变 |
| N8k2、N8k3 | 关闭判定的三个输入在此之前不变；之后 `r->keepalive` 只会清零 |
| N8o5 | 正文过滤器没有别的出口，调用者对正文没有别的限制 |
| N8u3 | 只记录、没有描述的结束 |

**环境与配置前提：**

| 行 | 内容 |
| --- | --- |
| N8d3、N8f3 | 内存分配成功，能查到服务器；`allow_connect` 的取值是配置参数 |
| 构建 | nginx 1.31.10，arm64 LP64，合同所在单元的编译开关；明文，HTTP/0.9 至 HTTP/1.1 的主请求 |

**未证明**（当前结论不使用）：

| 行 | 内容 |
| --- | --- |
| N8d5、N8t2 | 服务器名的字节与长度 |
| N8u2 | 字节流运行的一般存在性，以及拒绝的结果是否唯一；接受的请求已由 [`iv-v-a.md`](iv-v-a.md) 证明唯一 |

**工具可信基：** Rocq 内核（9.3 与 9.1.1）；CompCert 的 Clight 语义与 `clightgen`；VST 的可靠性证明所依赖的公理，全部列在 `implementations/nginx/e2e/axioms.txt`；从 nginx 源码切取函数的脚本与版本哈希。

连接模型与候选适配层另有自己的前提（N5–N7、N8n、N8i5、N8j3、N8k4、N8d4、N8f5、N10–N18），使用独立语义时不需要它们。

<a id="iv-f24"></a>
## IV-F24：独立构建、依赖与公理

| 检查 | 命令 | 结果 |
| --- | --- | --- |
| 模块依赖 | `python3 scripts/check-iv-layers.py` | 实现语义 14 个文件，实现观察 4 个；都不加载参考解析器、连接模型、Profile v3、SD 与 PES |
| 不含候选的构建，核心部分 | `implementations/nginx/tools/build-semantics.sh core` | 7 个文件，全部定理对全局环境封闭 |
| 不含候选的构建，程序部分 | `implementations/nginx/tools/build-semantics.sh program` | 18 个文件，86 条结论，公理都在 `e2e/axioms.txt` 中 |
| 公理清单 | `scripts/check-assumptions.sh`、`e2e/Audit.v` | 本轮新增 4 条与 6 条 |

本轮没有增加公理，没有增加文件，也没有修改 VST 合同。程序部分在 main 上构建。

<a id="iv-f25"></a>
## IV-F25：覆盖矩阵

列的含义：**函数体**是 C 函数有 VST 证明；**合同到语义**是合同的运行都是 `CStep` 的步骤或 `Calls` 的关系；**观察**是到 `WRun` 的精化；最后一列是还差的行。“—”表示没有。

| 阶段 | 函数体 | 合同到语义 | 观察 | 还差 |
| --- | --- | --- | --- | --- |
| 请求行循环与解析 | 有 | `line_steps` | 有 | N8h |
| URI 规范化（`ngx_http_process_request_uri`） | — | 只有返回值 | — | N8u3 |
| Host 检查 | 有 | `line_steps`、`host_line` | 有 | N8h、N8d3 |
| 虚拟服务器选择 | — | 只有返回值 | — | N8d5、N8t2、N8u3 |
| 请求行到头部循环的交接 | — | `line_to_state_at` | 有 | `HRel`（N8i4） |
| 头部循环与解析 | 有 | `loop_order`、`head_steps` | 有 | N8h、N8i4 |
| 头部处理函数与查表 | 有 | `handlers_c` | 有 | N8i3、N8i4 |
| 头部整理 | 有 | `PrhCall` | 有 | N8f4、N8d3、N8f3 |
| target | 有 | `CTarget` | 有 | N8j2 |
| 关闭判定 | 有（函数中的一段） | `KaRun` | 有 | N8k2、N8k3 |
| 正文，定长 | 有 | 单元内的合同 | 有 | N8o5 |
| 正文，chunked | 有 | 单元内的合同 | 有，格式错误除外 | N8o5 |
| 头部循环之后的顺序 | — | —（阅读） | 有，按 `CStep` | N8k2、N8o5、N8u3 |
| 提前结束 | 合同中的事件 | `LCut`、`HCut` | 没有结局，按设计 | N8u3 |
| 任意字节流的运行存在、确定 | — | — | — | N8u2 |
| 多个请求、流水线 | — | — | — | 连接模型（N5–N7）；不在独立语义内 |
| 转发与响应 | — | — | — | 不在范围内 |

<a id="iv-f26"></a>
## IV-F26：给 JD、JDC、TD 的接口

三种用法，从抽象到具体，任选一种。它们都不加载现有候选，也不要求采用现有的观察。

| 需要什么 | 文件 | 主要入口 |
| --- | --- | --- |
| 一个请求的结果，不关心读取方式 | `IVNgxReqState`、`IVNgxSemCall`、`IVNgxSemRun` | `JRun`、`Calls`、`run_is_fun`、`run_exists` |
| 从字节流出发的结果与剩余字节 | `IVNgxSemObs` | `WRun`、`result`、`obs`、`obs_state`、`accepted_request` |
| 逐步行为：读取、调用顺序、指针、结束原因 | `IVNgxCaller`、`IVNgxCallerRun` | `CStep`、`CallerRun`、`outcome_of`、`caller_order`、`caller_refines` |
| 落到真实函数 | `e2e/SemLink`、`e2e/SemCaller` | `calls_c`、`contracts_refine` |

    From FvNgxBridge Require IVNgxReqState IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.

**自己定义观察。** `obs` 只是一种选择。候选可以从 `req`（请求状态）、`cst`（调用者状态，含调用记录 `c_tr` 与保存的行 `c_ls`）或 `JRun` 定义自己的观察。`line_continuity`、`caller_order`、`run_last`、`cut_where`、`body_source` 都不提到 `obs`。

**使用时必须保留的条件：**

1. `Calls` 或其中用到的合同，以及 `Done`、`StreamOk`；
2. 不能由 `CallerRun` 得出“每条流都有结果”或“结果唯一”（N8u2）；只有两次都接受时，结果唯一由 IV-V-A 给出；
3. 不能把 `OUnknown` 当作环境中断：其中可能有对请求的拒绝（N8u3）；`OLimit` 也会拒绝合法的请求；
4. 不能得出服务器名与虚拟服务器选择的结论（N8d5、N8t2）；
5. `JRun` 与 `WRun` 是过近似：服务器名的长度是自由的，`WHand` 只要求在某个已保存的前缀上拒绝。

**例子。** `IVNgxSemObs.wire_example` 一次读完；`IVNgxCallerRun.pieces_example` 分五次读取。

<a id="iv-f27"></a>
## IV-F27：版本基线

| 项目 | 内容 |
| --- | --- |
| 版本 | nginx 实现语义 1.0 |
| 对象 | nginx 1.31.10，源码哈希见 `implementations/nginx/tools/nginx-src.sha256` |
| 清单 | `implementations/nginx/iv-baseline.tsv`：前两层的 18 个文件与它们使用的 20 个 `model/` 文件，各有代码的 SHA-256。注释与字符串之外的空白不计，字符串字面量逐字节计入（IV-F28） |
| 算法 | 2。算法版本与语义版本分开：换算法用 `--rehash`，语义版本不变，见 [`iv-hap-v1.md`](iv-hap-v1.md#iv-f28) |
| 检查 | `python3 scripts/check-iv-layers.py`，每个 PR 的本地检查都运行 |
| 修改 | 代码变化后检查失败，需要用 `--baseline 新版本号` 登记，并在本节说明改了什么 |

基线不是冻结：可以修改，但修改对使用者可见。

| 版本 | 内容 |
| --- | --- |
| 1.0 | IV-II-C2-A、IV-II-C2-B 与本轮：`EEarly` 带原因，`SEarly` 受 `may_cut` 限制，`Handled` 取代 `Answers` |

## 路线

| 阶段 | 目标 |
| --- | --- |
| IV-III | HAProxy 的独立实现语义，优先复用已有的证明，不逐项重复 nginx 的过程。IV-III-A 见 [`iv-hap-v1.md`](iv-hap-v1.md) |
| IV-IV | 多实现观察与可复用接口的审计，见 [`iv-iv.md`](iv-iv.md) |
| IV-V | 根据 JD、TD 的候选进展决定后续适配 |
