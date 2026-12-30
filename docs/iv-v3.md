# IV-II-B1：nginx 头部处理合同（IV-F03、IV-F04、IV21–IV30）

> **部分退役。** 报告中的双实现 PES 结论（`IVHapPES`、`IVNgxHap`、`IVNgx*PES`、`nh_pes*`）已移出 HEAD，由[固定提交](history.md)保存。组合到联合 Profile 的结论保留在 `IVNgxHapStage.nh_stage_i`。

本轮的对象是证据表中的 N8i。此前它是一条人工前提：nginx 的头部处理合起来就是模型函数 `t_handle`（`HandR ⊆ graph t_handle`，依据是读源码）。

**结论。** `HandR` 现在是一个逐行定义的程序关系 `HandP`：对每一行查一次处理函数表，至多调用一次处理函数，直到有一次返回错误。在下面列出的前提下，

`ProgramHandleAll(fs, o)`，即 `HandP (CCall Rest) (gDisp T) fs o` ⟹ `o = t_handle fs`（`HandLink.hand_contract_c`）。

`HandP` 与它用到的一切定义都不提到 `NgxReq.handle`、`c_handle_all` 或 `t_handle`。六个处理函数中，三个的行为从 VST 合同中读出，另外三个的合同仍是前提。

## 三个问题

**消除了哪些未经证明的假设？**

- `ngx_http_process_unique_header_line` 的合同（M11）与参考读者的重复检查一致。合同说的是字段是否为 NULL，参考读者记的是见过的名字；两者的对应现在是定理。
- 在散列表中查找与按名字分派一致，不在表中的名字不改变状态。
- 单次处理的结论可以沿整个头部列表组合，状态对应关系在每一步保持。
- 参考读者中“11 个不可重复的名字”与源码的表一致，由脚本与源码双向核对，再由 Rocq 计算得出。

**新增了哪些不可避免的可信前提？** 没有新增种类。原先合在 N8i 一句话里的内容拆成三行单独登记：三个处理函数的合同（N8i2）、运行时散列表的内容（N8i3）、处理循环与状态表示（N8i4）。它们都是原来 N8i 的一部分。N8k4 登记的是上一轮就存在的跨构建边界。

**距离真实程序语义还剩多少层？** 对这三个处理函数，剩一层：VST 合同读成调用关系（N8h），这一点对所有 VST 合同都一样。它与 N8k 不同，N8k 直接在 Clight 执行上证明。对整个头部处理，还有 N8i2、N8i3、N8i4 三处。对整个 nginx，C 源码到 `IStep`（N5–N7、N13、N8o1–N8o5）与真实二进制到 C 源码两层没有变化。

<a id="iv-f03"></a>
## IV-F03：跨构建边界

`KaRun ⟹ CloseK ⟹ nh_pes_k` 不是一个由同一内核检查的项。第一步是一体化构建（Rocq 9.1.1）中的定理，`nh_pes_k` 是 dune 构建中的定理，它以 `KeepaliveOf KR` 为前提。本轮的 `nh_pes_h` 同理。

- 登记：`docs/pc-cross-build.tsv` 有两行（X1、X2），证据表新增 N8k4（人工审查）。自动报告有“跨构建边界”一节。
- 检查：`scripts/check-cross-build.py` 核对接口只有一处定义；接口依赖的全部源文件都由两个构建从同一份检出编译；一体化构建对它们只改 `Abbreviation` 这个关键字的写法；提供方的定理与使用方的前提确实是这个接口。
- 没有检查的：两个 Rocq 版本对同一段文本的理解相同，以及最后一步代入。
- 没有把 `nh_pes_k` 放进一体化构建，它需要两个连接模型的全部文件。这件事留给 IV-IV；届时脚本会要求删去对应的行。

## IV-F04：局部结果与最终行为

`docs/pc-layers.tsv` 写明每个主题的分层，`scripts/pc-report.py` 生成报告中的“分层结论”。等级由证据表算出，不能手工填写。连接关闭分三层：

| 层 | 等级 |
| --- | --- |
| 局部 keep-alive 判定（N8k、N8k1） | 机器证明，只限本层 |
| 字段在判定前后的传递、保持与清零（N8k2、N8k3） | 人工审查。直接赋值清单不能代替完整的字段保持证明 |
| 最终连接关闭事件（N6、N7、N16、N17） | 人工审查与观察选择 |

## IV21：审计 N8i

| 成分 | nginx 源码 | 参考读者 | 本轮之前 | 本轮之后 |
| --- | --- | --- | --- | --- |
| 名称分派 | `ngx_hash_find` 查 `cmcf->headers_in_hash` | 对小写名字的分支 | 人工 | 查找与静态表一致是定理（`dispatch_static`）；表的建立为 N8i3 |
| 单项处理：不可重复的头部 | `ngx_http_process_unique_header_line` | `handle` 的 `unique_names` 分支 | 有 VST 合同，未接 | 已接（`unique_refines`、`unique_call`） |
| 单项处理：Connection | `ngx_http_process_connection` | `c_handle` 的 Connection 分支 | 连接类型已接（M07） | 返回值与字段更新也从合同读出（`conn_call`） |
| 单项处理：普通头部 | `ngx_http_process_header_line` | 不改变状态 | 人工 | 已接（`line_call`） |
| 单项处理：Host、User-Agent、Proxy-Connection | 各自的处理函数 | `validate_host`；不改变状态 | 人工 | 前提 N8i2 |
| 状态更新 | `headers_in` 的指针字段与 `connection_type` | `nix`，含见过的名字 | 人工 | 不变式 `Wf` 是定理；内存到状态的读法为 N8i4 |
| 列表组合 | `ngx_http_process_request_headers` 的循环 | `c_handle_all` | 人工 | 归纳是定理（`lines_refine`）；循环与 `Lines` 的对应为 N8i4 |

## IV22：源码、配置、处理函数表与字段

- 版本：nginx 1.31.10。[`headers-in-table.tsv`](../implementations/nginx/pc-source/headers-in-table.tsv) 登记 `ngx_http_headers_in[]` 的全部 32 行：名字、字段、处理函数、条件编译与行号，并固定五个源文件的 SHA-256。
- `scripts/check-headers-in-table.py` 核对三方一致：这张表、`SpecHeadersIn.headers_in_table`、源码数组。它还核对这个数组、由它建立的散列表，以及不可重复字段的直接赋值，只出现在登记的位置（HTTP/2、HTTP/3 与内嵌 Perl 除外）。检查按名字找直接使用，看不到经由其他指针的写入。
- 11 个名字用不可重复的处理函数，1 个是 Host，1 个是 Connection，1 个是 Proxy-Connection，1 个是 User-Agent，17 个只追加。
- 配置：10 行带有条件编译（gzip、headers、x_forwarded_for、realip、dav）。它们都是只追加的处理函数，所以定理对任意一组开关成立（参数 `on`）。
- 字段：每个 `ngx_table_elt_t *` 字段表示为它的 `next` 链上的行；NULL 对应空列表。`connection_type` 表示为整数。

## IV23：独立的程序关系

`model/SpecHeadersIn.v` 只依赖 Rocq 标准库与同目录的 `SpecHost`、`SpecHash`、`SpecConnType`。

| 定义 | 含义 |
| --- | --- |
| `hst` | 各字段上的行、`connection_type`，以及幽灵字段 `hist`（两个拒绝重复的处理函数已收下的名字） |
| `Call h f l s o`、`Disp k x` | 一次处理函数调用、一次查表的结果，都是参数 |
| `Handle1`、`Lines` | 一行的处理；按顺序处理各行，遇到第一次拒绝时停止 |
| `UniqueC`、`ConnectionC`、`LineC`、`HostC`、`UserAgentC`、`ProxyConnectionC`、`DispatchC` | 对每个处理函数与查表各一条合同 |

`hist` 只为写出参考读者的 `n_seen`。`call_hist_blind` 证明处理结果不依赖它。

## IV24、IV25：单次调用

| 定理 | 内容 | 内核 |
| --- | --- | --- |
| `SemHand.unique_call` | 按 VST 合同的返回值，字段为 NULL 时收下并返回 `NGX_OK`，否则拒绝 | 一体化构建 |
| `SemHand.unique_first` | 合同的后置条件说明，收下之后字段的链表只有这一个元素 | 一体化构建 |
| `IVNgxHand.unique_refines`（M11） | 在满足 `Wf` 的状态上，上述结果等于 `NgxReq.handle` 对这个名字的一步 | dune |
| `SemHand.conn_call`、`SemHand.conn_fields` | Connection 处理函数的返回值、追加与新的 `connection_type`，后者经 M07 等于 `SpecConnType.conn_type` | 一体化构建 |
| `IVNgxHand.connection_refines` | 等于 `BridgeConn.c_handle` 的一步 | dune |
| `SemHand.line_call` | 普通头部：追加，返回 `NGX_OK` | 一体化构建 |

这些关系中，哪些内容来自后置条件，哪些由定义写入，见 [`iv-v4.md`](iv-v4.md#iv-f06)（IV-F06）。

不变式 `Wf`：对每个拒绝重复的表项，字段为 NULL 当且仅当它的名字没有出现过。它成立是因为没有两个表项共用字段，这一点由计算得出（`slots_apart`）。

<a id="iv26"></a>
## IV26：分派

`SpecHeadersIn.dispatch_static`：如果散列表符合 `ngx_hash_init` 建表的形式，并且恰好保存编译进来的各行，那么用小写名字和它的散列值查找，结果就是静态表中的行。散列冲突不影响结论，因为查找比较整个名字。

依赖的运行配置有两处，合为 N8i3（人工审查）：

- 启动时 `ngx_http_init_headers_in_hash` 从静态表建表，之后没有代码改写它。建表代码 `ngx_hash_init` 没有机器证明。
- 查找使用的散列值就是小写名字的散列值。头部行解析器的合同给出它计算的散列；带有非法字符并且配置为不忽略的行，散列值可能不同，但这样的名字不在表中。

<a id="iv27"></a>
## IV27：状态保持与组合

`lines_app`、`lines_app_stop` 说明关系可以按列表的切分组合。`IVNgxHand.call_refines` 说明一行的处理与参考读者一致并保持 `Wf`，`lines_refine` 对列表归纳。

循环与 `Lines` 的对应是 N8i4（人工审查）：

- 新请求的各字段为 NULL，`connection_type` 为 0。
- 两次调用之间没有代码写这些字段。
- 每收下一行，循环查表一次，至多调用一次。这一点在循环的 VST 合同中（`PrhProps.P_known`），但那份合同不说明处理函数做了什么，所以没有直接接上。
- `max_headers` 与内存分配失败会在头部结束之前终止连接。它们不在 `HandR` 的范围内，由 N17 登记。

<a id="iv28"></a>
## IV28：条件性精化定理

`IVNgxHand.hand_contract`：每个处理函数与查表的合同成立时，`HandP Call Disp fs o ⟹ o = t_handle fs`。`HandLink.hand_contract_c` 用 VST 合同给出其中三个处理函数，用 `dispatch_static` 给出查表。

剩余的处理函数合同（N8i2，前提）：

| 处理函数 | 合同 | 已有的依据 |
| --- | --- | --- |
| `ngx_http_process_host` | 字段已设置或 `ngx_http_validate_host` 拒绝时返回错误，否则收下 | `ngx_http_validate_host` 有 VST 证明（M02）。它不因内存不足失败、`ngx_http_set_virtual_server` 成功，是合同的一部分。没有整个函数的合同 |
| `ngx_http_process_user_agent` | 追加，返回 `NGX_OK` | 本仓库有 VST 合同的陈述，没有函数体证明 |
| `ngx_http_process_proxy_connection` | 只从 HTTP/2.0 起拒绝 | 同上。HTTP/1 请求行解析器给出的版本小于 2000（`IVNgxSemCall.version_range`） |

## IV29：接入局部合同

| 定理 | 内容 |
| --- | --- |
| `IVNgxHand.local_contracts_h` | 五个局部合同，`HandR := HandP Call Disp`，`CloseR := CloseK KR` |
| `HandLink.local_contracts_c` | 同上，取 VST 合同与 `KaRun ge` |
| `HandLink.conn_evidence_c`、`HandLink.conn_profile_c` | `IStep` 的连接级证据与 Profile 符合性，`HandR` 与 `CloseR` 都来自程序一侧 |
| `IVNgxHandPES.nh_pes_h` | 双实现组合的 PES 结论，头部处理合同以 `HandlerContracts` 为前提 |

Profile v3、SD 与 PES 的接口没有改动，`IStep` 也没有改动。五个局部合同中仍完全作为前提的是 Host 检查、`process_request_header` 的读法（两者各有 VST 合同）与 target（N8j）。

## IV30：审计

- **非空性。** `IVNgxHand.ghand_graph`：取函数模型时，关系恰好是 `t_handle` 的图。五个例子分别给出接受、重复的 Transfer-Encoding、重复的 Host、非法的 Host，以及不改变状态的头部。`HandLink.hand_total_c`：三个调用取 VST 合同时，每个头部列表都有答案。`run_table_exists`：每组条件编译开关都有满足前提的散列表。
- **公理。** 桥接文件对全局环境封闭（`scripts/check-iv.sh`、`scripts/check-assumptions.sh`）。`HandLink` 的定理由 `e2e/Audit.v` 打印，与 `e2e/axioms.txt` 比较。没有本项目自己的公理。
- **指纹。** 表与源码双向核对；VST 单元的文件没有改动，一体化构建新增单元 `Uniq`，用的是已有的证明。
- **证据拆分。**

| 行 | 内容 | 状态 |
| --- | --- | --- |
| N8i | `HandP (CCall Rest) (gDisp T)` 满足头部处理合同 | 机器证明（一体化构建），以 N8i2、N8i3 为前提 |
| N8i1 | 单次调用、分派与列表组合的定理 | 机器证明 |
| N8i2 | Host、User-Agent、Proxy-Connection 的合同 | 前提 |
| N8i3 | 运行时散列表保存静态表 | 人工审查 |
| N8i4 | 循环与状态表示 | 人工审查 |

## 给后续任务的建议

- B2（N8j，target）可以沿用本轮的做法：先写独立的程序关系，再从已有合同读出单步。
- B3 处理 Host 时，应为 `ngx_http_process_host` 写整个函数的合同，它调用的 `ngx_http_validate_host` 已有证明。这同时缩小 N8i2。
- User-Agent 与 Proxy-Connection 的函数体证明是独立的小任务，合同已经写好。
- N8i4 需要加强循环的合同，使它带上处理函数的效果。这属于 IV-II-C。
