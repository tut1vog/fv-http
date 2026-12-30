# IV-II-B3：nginx 的 Host 处理（IV-F07、IV-F08、IV41–IV50）

> **部分退役。** 报告中的双实现 PES 结论（`IVHapPES`、`IVNgxHap`、`IVNgx*PES`、`nh_pes*`）已移出 HEAD，由[固定提交](history.md)保存。组合到联合 Profile 的结论保留在 `IVNgxHapStage.nh_stage_i`。

本轮的对象是证据表中的 N8d，以及 N8i2 里关于 `ngx_http_process_host` 的部分。此前 `HostR` 是任意关系，它与参考决策一致（`HostR ⊆ graph c_host_ok`）是定理的前提；Host 头部的处理函数没有合同。

**结论。** nginx 在两处检查 Host，两处现在都是从 VST 合同读出的程序侧关系：

- 请求行：`HostLine s m b` ⟹ `HostP CheckC s m b` ⟹ `b = c_host_ok s m`（`SemHost.host_line`、`IVNgxHost.host_contract`）。
- Host 头部：`HostCall l s o` ⟹ `o = call_host l s`（`SemHost.host_call`），依据是本轮新证明的 `ngx_http_process_host` 函数体。

五个局部合同中，四个的关系都来自程序一侧。只有 `process_request_header`（N8f）仍以任意关系的形式作为前提。

## 三个问题

**消除了哪些未经证明的假设？**

- `HostR` 的合同（N8d）。它此前是连接级定理和 PES 定理的显式前提 `Lhost`，现在在一体化构建中是定理 `host_line_of`。
- N8i2 三个处理函数中的一个。`ngx_http_process_host` 的接受、拒绝与字段更新有了函数体证明；N8i2 只剩 User-Agent 与 Proxy-Connection。

**新增了哪些不可避免的可信前提？** 一条，内容不是新的。N8d3 登记两种由环境决定的结局：小写副本分配不到内存，以及选不出虚拟服务器。此前它们写在 N8i2 的一句话里，请求行一侧则没有写明。新的函数体证明用到一份 C 副本；它与源码只差三处写法，由脚本逐词核对，所以没有另设人工审查行。

**距离真实程序语义还剩多少层？** 与前几轮相同：对这两个合同，剩一层，即 VST 合同读成调用关系（N8h）。C 源码到 `IStep`、真实二进制到 C 源码两层没有变化。

<a id="iv-f07"></a>
## IV-F07：定理的适用域

| 定理 | 此前的摘要 | 实际的适用域 |
| --- | --- | --- |
| `IVNgxTarget.target_uri_of` | 只要求解析函数返回 `NGX_OK` | 还要求形式不是 authority（`f <> FAuthority`）。CONNECT 的 target 没有 URI |
| `SemTarget.c_target_total` | 每次成功的解析都有 target | 对象是从新请求的初始状态开始的一次调用，并且缓冲区不绕过地址空间末尾（`buf_ok`）。读到一半再继续的调用不在其内，由 N8j2 说明 |

`docs/iv-v4.md`、证据表的 N8j 与 N8j1、入口文档中的表格都已按此改写。

<a id="iv-f08"></a>
## IV-F08：局部证明与跨构建依赖

N8i5、N8j3、N8k4 说的是一件下游的事：一体化构建证明的接口，代入 dune 构建的 PES 定理时没有经过同一个内核。它们此前列在 N8i、N8j、N8k 的可信前提中，读起来像局部定理自身依赖它们。局部定理和连接级定理（`conn_profile_ct`、`conn_profile_ch`）都在一体化构建内完成，不经过这条边界。

- 三行从 N8i、N8j、N8k 的 `trust` 列移出，范围改为 `composed`。
- 它们与本轮的 N8d4 一起，成为组合结论 P3 的可信前提：把一体化构建的合同代入 dune 构建的组合定理，才需要这一步。nginx 单独的结论 N12 不再依赖它们。
- 新增一行 P5，登记双实现 PES 定理 `nh_pes_t`、`nh_pes_s` 本身。它是机器证明；四条边界是使用它时的可信前提。
- 自动报告的“分层结论”里，相应几层合并到 P3 之下的“局部合同代入组合定理”。

<a id="iv41"></a>
## IV41：审计

| 位置 | 源码（`src/http/ngx_http_request.c`） | 已有的合同 | 缺的部分 |
| --- | --- | --- | --- |
| 请求行 | `ngx_http_process_request_line`：`host_start` 与 `host_end` 都不为 NULL 时调用 `ngx_http_validate_host`，然后选择虚拟服务器 | M02（校验函数）、M13（调用方，事件关系 `Host`） | 从两份合同读出 `HostR` |
| Host 头部 | `ngx_http_process_host`：重复时拒绝；写入字段；校验；没有服务器名时选择虚拟服务器并写入 | 只有 M02 | 函数体的合同与证明 |
| 参考决策 | `NgxReq.rl_host`、`NgxReq.validate_host`、`handle` 的 host 分支 | `BridgeHost.validate_host_bridge` | — |

校验、虚拟服务器选择、内存分配是三件事，在 C 中由不同的返回路径体现，下文始终分开。

<a id="iv42"></a>
## IV42、IV43：程序侧关系与校验结果

| 定义 | 含义 |
| --- | --- |
| `SpecHostCheck.HostP V s m b` | 指针有一个为 NULL 时不检查，`b = true`；否则 `b` 是被调函数 `V` 对区间 `[host_start, host_end)` 的回答。定义中没有任何判定 Host 的函数，也不提到 Profile |
| `SpecHostCheck.HostCheck V` | 被调函数的合同，关于一个名字 |
| `SemHost.CheckC h b` | `V` 的实例：从 M02 后置条件的返回值读出。返回 `NGX_ERROR`（没有内存）时没有回答 |

`check_contract` 证明 `CheckC` 满足 `HostCheck`，`check_total` 说明每个名字都有回答。

<a id="iv44"></a>
## IV44：请求行的 Host

`HostLine` 从调用方合同的事件读出：到达头部读取或 `ngx_http_process_request` 是通过，以 400 结束是拒绝，其余结局没有回答。

| 定理 | 内容 |
| --- | --- |
| `SemHost.host_line` | 调用方交给校验函数的字节恰好是指针标出的区间，事件恰好是校验的回答 |
| `SpecHostCheck.host_seg` | 解析成功时，两个指针为空或者标出请求行之内的一段 |
| `SemHost.host_line_total` | 解析器接受的每一行都有回答 |
| `IVNgxHost.host_reference` | 回答等于参考读者从 method 与 target 取出的 Host 的校验结果 |

调用方对校验函数假设的合同，已经由请求行单元中的 `LinkHost`（CL06）用 M02 的证明满足；`same_ret_line`、`same_host_line`、`same_port_line` 说明两边使用同样的函数。`TargetLink` 提供的 `CTarget` 不变，最后的组合同时使用两者。

<a id="iv45"></a>
## IV45、IV46：`ngx_http_process_host`

`Verif_process_host.body_ngx_http_process_host` 是函数体的 VST 证明。合同列出六种结局（`SpecProcessHost.hout`）：

| 结局 | 条件 | 返回值与内存 |
| --- | --- | --- |
| `HoDup` | 字段已有值 | 400，`NGX_ERROR` |
| `HoBad` | 校验拒绝 | 400，`NGX_ERROR` |
| `HoMem` | 小写副本分配不到内存 | 500，`NGX_ERROR` |
| `HoKeep` | 校验通过，请求行已经给出服务器名 | `NGX_OK`；字段是这个元素；服务器名与端口不变 |
| `HoVs` | 校验通过，选不出虚拟服务器 | `NGX_ERROR`，被调函数已经结束请求 |
| `HoSet` | 校验通过，选出虚拟服务器 | `NGX_OK`；字段是这个元素；服务器名与端口取校验结果 |

- **外部调用前提。** `ngx_http_finalize_request`、`ngx_http_close_request`、`ngx_http_set_virtual_server` 与日志函数的合同是假设的，写在 `HostDefs.v`。`ngx_http_validate_host` 的合同与 M02 证明的那一份使用相同的函数（`same_ret_handler`、`same_host_handler`、`same_port_handler`）。
- **环境前提。** `HoMem` 与 `HoVs` 不是对名字的判断。`HostCall` 对它们没有回答，登记为 N8d3；`env_means` 写出它的确切含义。选中哪一个虚拟服务器、因而使用哪一份配置，没有建模。
- **C 副本。** 与源码有三处不同：变参日志宏、两处结构体整体赋值、`static`。`scripts/check-host-copy.py` 还原这三处，再与 nginx 1.31.10 的函数逐词比较。结构体声明不在比较范围内。

<a id="iv47"></a>
## IV47：两处 Host 的组合

| 定理 | 内容 |
| --- | --- |
| `IVNgxHost.handler_refines` | 环境没有中止时，Host 处理函数接受的恰好是 `NgxReq.handle` 接受的行 |
| `IVNgxHost.accepted_hosts` | 被接受的请求中，请求行的 Host（如果有）合法；Host 头部至多一个，并且值合法 |
| `IVNgxHost.line_host_wins` | 请求行有 Host 时，它决定服务器名，与 Host 头部的内容无关 |
| `IVNgxHost.header_host_else` | 请求行没有 Host 时，服务器名取自 Host 头部 |
| `IVNgxHost.two_hosts` | 见证：请求行是 `http://a.example:81/p`，Host 头部是 `b.example`。请求被接受，服务器名是 `a.example` |
| `SemHost.server_bytes` | 处理函数写入的长度与指针给出的正是这个名字的小写形式 |

两处名字不同时，nginx 不拒绝。这与 RFC 9112 第 3.2.2 节一致：收到 absolute-form 时以 target 中的 host 为准，忽略 Host 字段。

**Profile 的观察边界（单独登记，反馈给第二阶段主线）。** Profile v3 的请求观察包含 target 与头部字段，所以上面的服务器名可以由观察值算出（`IVNgxHost.server_name`）。本轮的精化因此不需要改动 Profile。以下三点 Profile v3 没有表达，本轮也没有结论：

1. 有效的服务器名不是单独的观察。两个实现对同一请求取不同的名字，只有把 target 与 Host 字段一起比较才能看出。
2. 选中哪个虚拟服务器，以及由此决定的转发配置，不在模型中。
3. 转发时写出的 Host 是常量 `hostv`（对应默认的 `$proxy_host`）。它与客户端 Host 的关系没有规定；`PES` 只比较 method、target、content，也不包括它。

是否需要增加这些观察，由 Profile 的设计决定，这里不固化。

<a id="iv48"></a>
## IV48：合同与剩余前提

- `host_line_of`：`HostLine` 满足 `HostOf`，也就是 `LocalContracts` 对 `HostR` 的要求。
- `hcall_rest`：剩余的前提从 `RestC` 的三项减为 `RestC2` 的两项（User-Agent、Proxy-Connection）。
- `HostCall` 仍由关系的定义直接写入的内容并入 N8i6：其他字段不变，元素保存的是当前行。处理函数还会改写 `headers_in.server` 与 `port`；处理状态 `hst` 没有这两个字段，所以关系中看不到。

<a id="iv49"></a>
## IV49：接入

| 定理 | 内容 | 内核 |
| --- | --- | --- |
| `IVNgxHost.local_contracts_s` | 五个局部合同，`HostR := HostP V` | dune |
| `IVNgxHostConn.conn_evidence_s`、`conn_profile_s` | 连接级证据与 Profile 符合性 | dune |
| `IVNgxHostPES.nh_pes_s`、`nh_pes_sp` | 双实现组合的 PES 结论。前者以接口 `HostOf` 为前提，后者取 `HostP V` | dune |
| `HostLink.local_contracts_ch`、`conn_evidence_ch`、`conn_profile_ch` | 四个关系都取自 VST 合同与 Clight 执行 | 一体化构建 |

`HostOf HostLine` 代入 `nh_pes_s` 跨越两个构建，登记为 X4 与 N8d4。Profile v3、SD、PES 的接口与 `IStep` 没有改动。

<a id="iv50"></a>
## IV50：审计

- **非空性。** `host_line_total`、`host_call_total`：解析器接受的每一行、每个 Host 值都有回答。`host_yes`、`host_no` 给出两种回答的具体请求行，`two_hosts` 给出被接受的请求。
- **循环论证。** `HostP`、`CheckC`、`HostLine`、`HostCall` 的定义都不引用 `c_host_ok`、`validate_host` 或 `call_host`。`HostCall` 用合同自己的结局函数 `outcome` 排除环境造成的结局。
- **公理。** 桥接文件对全局环境封闭（`scripts/check-iv.sh`、`scripts/check-assumptions.sh`）。`HostLink` 的定理由 `e2e/Audit.v` 打印，与 `e2e/axioms.txt` 比较。没有本项目自己的公理。
- **依赖。** 一体化构建新增一个单元 `PHost`，其余单元的文件没有改动。
- **证据拆分。**

| 行 | 内容 | 状态 |
| --- | --- | --- |
| N8d | `HostLine` 满足 Host 合同 | 机器证明（一体化构建） |
| N8d1 | `HostP` 的精化与组合语义 | 机器证明 |
| N8d2 | `ngx_http_validate_host`（原来的 N8d） | 机器证明（单元） |
| N8d3 | 内存分配与虚拟服务器选择 | 假设（环境） |
| N8d4 | 跨构建边界 X4 | 人工审查 |
| N8i7 | `ngx_http_process_host` | 机器证明（单元） |
| N8i2 | 缩减为 User-Agent、Proxy-Connection | 假设 |
| P5 | 双实现 PES 定理，四条跨构建边界归在这里 | 机器证明，可信前提另列 |

## 对后续任务的影响

- B4：`process_request_header`（N8f）已有 VST 合同，可以用同样的方法读成关系。User-Agent 与 Proxy-Connection 的 C 副本已经在 M11 的单元中，还没有合同证明；完成后 N8i2 可以关闭。
- IV-II-C：N8i4、N8i6、N8j2 仍是“两次调用之间状态不变”。N8d 也用到 N8j2：请求行的指针在校验之前没有改变。
