# IV-II-B4：nginx 五个局部合同的程序侧实例化（IV-F09、IV-F10、IV51–IV60）

> **部分退役。** 报告中的双实现 PES 结论（`IVHapPES`、`IVNgxHap`、`IVNgx*PES`、`nh_pes*`）已移出 HEAD，由[固定提交](history.md)保存。组合到联合 Profile 的结论保留在 `IVNgxHapStage.nh_stage_i`。

本轮的对象是证据表中的 N8f 与 N8i2。此前五个局部关系中有四个取自程序，剩下的两类前提是：`process_request_header` 的关系 `PrhR` 可以任取，只要求它与函数模型一致；User-Agent 与 Proxy-Connection 两个处理函数的合同是假设。

**结论。** 五个局部关系现在都从 VST 合同或 Clight 执行读出，而且由同一个内核检查（`PrhLink.local_contracts_all`）：

```
散列表内容（RunTable on T）
  ⟹ LocalContracts HostLine (HandR_c T) PrhC CTarget (CloseK (KaRun ge))
```

定理本身只有散列表这一个前提。环境与内存表示的条件写在各个关系的定义里，因为它们说的是单次调用；下面的表把它们全部列出。

## 三个问题

**消除了哪些未经证明的假设？**

- `Lprh`，即 N8f 的“任意 `PrhR` 都与函数模型一致”。它在连接级定理中是显式前提，现在在一体化构建中是定理 `prh_contract_c`。
- N8i2，整行删除。两个处理函数有了函数体证明（N8i8、N8i9），`RestC2` 由 `last_two` 证明。
- 连接级证据 `conn_evidence_all` 与 Profile 结论 `conn_profile_all` 不再带有任何关于局部决策的任意前提。

**新增了哪些不可避免的可信前提？** 两条，内容此前都隐含在 `PrhR` 的假设中，现在分开写明。

- N8f3（环境）：选得出虚拟服务器；方法是 CONNECT 时 `allow_connect` 关闭。
- N8f4（表示）：调用时 `headers_in` 中的内容是处理函数留下的，两个没有处理函数写入的字段是请求创建时的初值。

`ngx_strstrn` 的合同是新的函数体证明所假设的被调合同，结论不使用它给出的浏览器标志。跨构建边界多一条 X5（N8f5），与前四条同类。

**距离真实程序语义还剩多少层？** 对五个局部决策各剩一层：VST 合同读成调用关系（N8h）；关闭决策是 Clight 执行，没有这一层。C 源码到 `IStep` 的调用组合、真实二进制到 C 源码两层没有变化。

## 剩余条件一览

| 关系 | 环境条件 | 表示条件 | 证据行 |
| --- | --- | --- | --- |
| `HostLine` | 小写副本有内存；选得出虚拟服务器 | 缓冲区保存请求行，两个指针在行内；解析之后指针不变 | N8d3、N8j2 |
| `HandR_c T` | Host 处理函数同上 | 初始字段为空；链表就是已存的行；调用不改动别的字段；Proxy-Connection 的版本小于 2000 | N8d3、N8i4、N8i6 |
| `PrhC` | 选得出虚拟服务器；CONNECT 时 `allow_connect` 关闭 | 输入与处理函数留下的内存一致 | N8f3、N8f4 |
| `CTarget` | 无 | 新请求；缓冲区不绕过地址空间末尾；指针不变 | N8j2 |
| `CloseK (KaRun ge)` | 之后的清零另计为 `early` | 三个字段在判定前不变 | N8k2、N8k3 |
| 分派 | 无 | 运行时散列表由静态表建成 | N8i3 |

<a id="iv-f09"></a>
## IV-F09：服务器名的两层结论

| 层 | 已证 | 没有证明 |
| --- | --- | --- |
| 参考读者 | `line_host_wins`、`header_host_else`：请求行有 Host 时由它决定服务器名，否则取头部的 Host | — |
| 单次调用的内存 | `server_bytes`：`ngx_http_process_host` 写入 `headers_in.server` 的长度与字节 | — |
| 两层之间 | — | 读完请求行与全部头部之后，`headers_in.server` 与 `port` 保存的就是上面选出的名字 |

处理状态 `hst` 没有 `server` 与 `port`，所以第三行目前无法在关系中陈述。它登记为 N8d5，状态是“未证明”。因此不能说服务器选择已经是完整的精化，只能说两层各自成立。连接模型的决策不读服务器名，现有结论都不依赖这一行。

<a id="iv-f10"></a>
## IV-F10：环境条件与非空性

“关系非空”有三种不同的含义，分开陈述：

| 含义 | Host 处理函数 | `process_request_header` |
| --- | --- | --- |
| 存在满足合同、环境成功的调用 | `SemHost.host_call_total` | `SemPrh.prh_call_total`、`prh_total_m` |
| 所有满足环境条件的调用，结果都符合模型 | `SemHost.host_call` | `SemPrh.prh_call`、`prh_contract_c` |
| 环境失败时不作结论 | `SemPrh.env_failure`：没有内存或选不出虚拟服务器时返回 `NGX_ERROR`，而模型接受这一行 | `SpecPrhCall.env_server`：选不出虚拟服务器时必定失败；`env_connect`：打开 `allow_connect` 后，nginx 接受模型拒绝的 CONNECT 请求 |

第三行的定理说明这些条件不能省略：去掉它们，精化不成立。我们没有证明资源分配总会成功。

<a id="iv51"></a>
## IV51：审计

| 项目 | 内容 |
| --- | --- |
| 源码 | `src/http/ngx_http_request.c`，`ngx_http_process_request_header` |
| 已有的合同 | `PrhDefs.ngx_http_process_request_header_spec`，证明是 `Verif_prh_header.body_…`（N8f2）。后置条件给出返回值、`headers_in` 的字段值与事件序列 |
| 旧的 N8f | 把“函数体证明”与“`PrhR` 与模型一致”写成一行，后者实际上是前提 `Lprh` |
| 模型的输入 | `c_prh_in`：没有服务器名、虚拟服务器成功、没有 Keep-Alive 值、`allow_connect` 为 0 |
| 缺的部分 | 真实调用的输入与 `c_prh_in` 不同，例如服务器名通常已经设置，Keep-Alive 头部可以存在。两者的关系此前没有写出 |

<a id="iv52"></a>
## IV52：程序侧关系 `PrhP`

`SpecPrhCall.PrhP Call i o`：存在一次输入为 `x`、回答为 `o'` 的调用，`x` 代表模型的输入 `i`，而 `o` 是从 `i` 的角度看到的 `o'`。`Call` 是参数，定义中没有 `spec_process_request_header`。

| 部分 | 内容 |
| --- | --- |
| `Rep x i` | 决定消息边界的八个字段相等：Host 是否存在、版本、Content-Length 与它的数值、Transfer-Encoding、`chunked`、`connection_type`、方法 |
| 不要求相等 | 服务器名长度、Keep-Alive 头部、`keep_alive_n` |
| `Env x i` | 两条环境条件（N8f3） |
| `seen i o'` | 返回值、`content_length_n`、`chunked` 与终止状态码取自 `o'`；连接模型不读的 `keep_alive_n` 与虚拟服务器事件按 `i` 填入 |

<a id="iv53"></a>
## IV53：从后置条件读出结果

`SemPrh.PrhCall` 的每一项都由 Ltac 从后置条件取出，不手抄：返回值 `prh_ret`、调用之后的 `headers_in`（`prh_hdrs`）、新增的事件 `prh_trace`。`prh_fields` 说明后两项正是 SEP 子句中的内容。终止请求的状态码是事件序列中位于被调函数事件之后的部分。

`IVNgxPrh.handed_over` 把处理函数的结果接到这次调用：若内存与处理函数留下的状态一致（`AtHeaders`），则这次调用的输入代表模型的输入。内存在两次调用之间不变，靠读源码（N8f4）。

<a id="iv54"></a>
## IV54：精化

| 定理 | 内容 |
| --- | --- |
| `SpecPrhCall.seen_spec` | 模型在 `i` 上的回答，等于从 `i` 看到的模型在 `x` 上的回答。这就是“三个不相等的字段不影响决策”的证明 |
| `SemPrh.prh_call` | 从后置条件读出的回答，等于模型在这次调用自己的输入上的回答 |
| `PrhLink.prh_contract_c` | `PrhC` 满足 `lc_prh` |
| `PrhLink.prh_total_m` | 连接模型给出的每个输入都有回答；方法码与版本在 64 位范围内 |

<a id="iv55"></a>
## IV55：`ngx_http_process_user_agent`

`Verif_ua.body_ngx_http_process_user_agent`：行追加到链表末尾，返回 `NGX_OK`，七个浏览器标志等于 `HdrModel.ua_flags`。证明包括三处内存问题：

- `msie + 7 < user_agent + len` 是同一数组内的指针比较；
- `msie[5]`、`msie[6]` 在值与其后的 NUL 之内；
- 搜索 `"SV1"` 从 `msie + 8` 开始，这个位置最多等于 NUL 的位置。

合同要求值的末尾不是空格，并且后面有一个 NUL。这两点由头部解析函数保证。标志不影响消息边界，处理状态 `hst` 不保存它们。

<a id="iv56"></a>
## IV56：`ngx_http_process_proxy_connection`

`Verif_proxy.body_ngx_http_process_proxy_connection`：版本低于 2000 时返回 `NGX_OK`，不改内存；从 HTTP/2.0 起以 400 结束请求。请求行解析函数接受的版本都低于 2000（`IVNgxSemCall.version_range`），所以关系 `ProxyCall` 只读这个范围内的调用。

两个函数的 C 副本现在与 Host 处理函数一样，由 `scripts/check-host-copy.py` 逐词与 nginx 1.31.10 比较。

<a id="iv57"></a>
## IV57、IV58：消除 `RestC2`，五个关系同时实例化

`CallR_c` 是六个处理函数的调用关系，不再有参数。`last_two` 证明 `RestC2`，`call_total_c` 与 `hand_total_all` 说明每个行列表都有回答；IV-F11 之后，条件是每个值不以空格结尾（[`iv-v7.md`](iv-v7.md#iv-f11)）。`local_contracts_all` 是开头的定理。

dune 构建中的对应版本是 `IVNgxPrh.local_contracts_p`，它以单次调用的合同为前提。

<a id="iv59"></a>
## IV59：接入

| 定理 | 内容 | 内核 |
| --- | --- | --- |
| `IVNgxPrhConn.conn_evidence_p`、`conn_profile_p` | 连接级证据与 Profile 符合性，`PrhR := PrhP PCall` | dune |
| `IVNgxPrhPES.nh_pes_p` | 双实现组合的 PES 结论，五个局部关系都在接口之后 | dune |
| `IVNgxPrhPES.nh_pes_pp` | 同上，取 `HostP V`、`TargetP`、`PrhP PCall` | dune |
| `PrhLink.conn_evidence_all`、`conn_profile_all` | 五个关系都取自程序 | 一体化构建 |

`PrhOf PrhC` 代入 `nh_pes_p` 跨越两个构建，登记为 X5 与 N8f5。Profile v3、SD、PES 的接口与 `IStep` 没有改动。

<a id="iv60"></a>
## IV60：审计

- **任意前提。** `local_contracts_all` 的假设只有 `RunTable on T`。`LocalContracts` 的五个参数都是具体定义。
- **非空性。** `host_line_total`、`hand_total_all`、`prh_total_m`、`c_target_total`、`accepted_closes` 分别给出五个关系的回答。它们各自成立，不等于一次完整执行同时给出五个回答。同一份状态上的组合由 IV-II-C1 证明（[`iv-v7.md`](iv-v7.md)）。
- **循环论证。** `PrhP`、`PrhCall`、`UaCall`、`ProxyCall` 的定义不引用 `spec_process_request_header`、`call_user_agent` 或 `call_proxy_connection`。VST 合同的后置条件本身用函数模型写成；函数体证明保证它是 C 代码的结果。
- **公理。** 桥接文件对全局环境封闭。`PrhLink` 的定理由 `e2e/Audit.v` 打印，与 `e2e/axioms.txt` 比较。没有本项目自己的公理。单元 `ngx_http_process_request_header-proof` 原有的 `Verif_hash_find.base_aligned8` 没有变化。
- **跨构建。** 五条边界 X1–X5 都只在把合同代入双实现 PES 定理时使用。

| 行 | 内容 | 状态 |
| --- | --- | --- |
| N8f | `PrhC` 满足合同 | 机器证明（一体化构建） |
| N8f1 | `PrhP` 的精化，处理函数结果到调用输入 | 机器证明 |
| N8f2 | 函数体（原来的 N8f） | 机器证明（单元） |
| N8f3 | 虚拟服务器与 `allow_connect` | 假设（环境） |
| N8f4 | 处理函数与这次调用之间的内存 | 人工审查 |
| N8f5 | 跨构建边界 X5 | 人工审查 |
| N8i2 | 删除 | — |
| N8i8、N8i9 | 两个处理函数的函数体 | 机器证明（单元） |
| N8q | 五个局部合同同时实例化 | 机器证明（一体化构建） |
| N8d5 | 服务器名的状态对应 | 未证明，现有结论不使用 |

## 对后续任务的影响

本节与上面的“剩余条件一览”记录本轮结束时的状态；N8i6、N8i4、N8f4、N8j2、N8k2 之后的变化见 [`iv-v7.md`](iv-v7.md)。

IV-II-C 的对象现在可以列全：N8f4、N8i4、N8i6、N8j2、N8k2，都是“两次调用之间内存不变”，以及 N8o1–N8o5 的调用循环。五个局部决策本身没有剩余工作。是否需要 N8d5，取决于 Profile 将来是否观察服务器名。
