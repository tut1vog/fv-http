# IV-II-B2：nginx 的 request-target（IV-F05、IV-F06、IV31–IV40）

> **部分退役。** 报告中的双实现 PES 结论（`IVHapPES`、`IVNgxHap`、`IVNgx*PES`、`nh_pes*`）已移出 HEAD，由[固定提交](history.md)保存。组合到联合 Profile 的结论保留在 `IVNgxHapStage.nh_stage_i`。

本轮的对象是证据表中的 N8j。此前它是一条人工前提：nginx 记下的 target 就是参考读者读出的 target（`TgtR ⊆ graph t_target`）。

**结论。** `TgtR` 现在是一个程序侧关系，由 `ngx_http_parse_request_line` 留在请求结构体中的指针定义。请求行解析成功时，这些指针标出的字节区间就是完整的原始 target：

`CTarget s t` ⟹ `TargetP s t` ⟹ `t = t_target s`

第一步取 VST 合同的后置条件（`SemTarget.c_target`），第二步是桥接定理（`IVNgxTarget.target_contract`）。这是对完整 target 的精化，不是对 URI 的精化；对 absolute-form，两者不同，下文分开陈述。

## 三个问题

**消除了哪些未经证明的假设？**

- 整条 N8j。它现在是一体化构建中的定理，三种形式（origin、absolute、authority）都覆盖。
- `ImplTarget.c_uri_bridge` 原来以“参考决策接受了请求”（`c_req = CAcc …`）为前提。`target_uri_of` 只要求解析函数返回 `NGX_OK`，并且 target 不是 authority-form（`f <> FAuthority`）。
- 头部处理的调用关系原来直接写入“这一行追加到列表末尾”。现在这一点从后置条件中的链表推出（IV-F06）。

**新增了哪些不可避免的可信前提？** 没有新增种类。原先合在 N8j 一句话里、机器证明够不到的部分拆成两行：指针在解析之后到使用之前不变，以及多次读取时两份合同的拼接（N8j2）；跨构建边界（N8j3）。N8i5、N8i6 登记的是上一轮就存在、但没有单独写明的内容。

**距离真实程序语义还剩多少层？** 对这个合同，剩一层：VST 合同读成调用关系（N8h）。请求行解析函数是唯一另有执行层结论的单元（N8c），但那个结论只说返回值，没有说指针字段，所以这里仍按 N8h 登记。对整个 nginx，C 源码到 `IStep`（N5–N7、N13、N8o1–N8o5）与真实二进制到 C 源码两层没有变化。

<a id="iv-f05"></a>
## IV-F05：处理函数合同的跨构建边界

`SemHand.c_contracts` 是一体化构建的定理，`nh_pes_h` 是 dune 构建的定理，它以 `HandlerContracts` 为前提。这条边界（`docs/pc-cross-build.tsv` 的 X2）此前在证据表中没有对应的行。

- 证据表新增 N8i5（人工审查），当时列为 N8i 的可信前提，IV-F08 移到组合层（[`iv-v5.md`](iv-v5.md#iv-f08)）。自动报告的“分层结论”新增一层。
- N8k4 只描述 X1。
- 本轮的 X3 同样单独登记，为 N8j3。

三条边界各有一行。`scripts/check-cross-build.py` 核对接口的源文件，最后一步代入仍待 IV-IV。

<a id="iv-f06"></a>
## IV-F06：返回值、表示关系与状态更新

此前 `UniqueCall` 与 `LineCall` 只从后置条件读出返回值，返回 `NGX_OK` 时的新状态直接写成 `push_once`、`push`；`ConnCall` 另外读出了 `connection_type`。因此“这一行进入了字段”是关系的定义，不是证明的结果。

本轮改写了三个关系，没有新的 C 执行证明：

| 内容 | 来源 |
| --- | --- |
| 返回值 | 后置条件（`unique_ret`、`conn_ret`、`line_ret`） |
| 调用之后字段的链表由哪些元素组成 | 后置条件（`unique_ptrs`、`conn_ptrs`、`line_ptrs`）。它们与合同的内存子句一致，由 `unique_first`、`conn_fields`、`line_cells` 证明 |
| 调用之后的 `connection_type` | Connection 处理函数的后置条件（`conn_after`） |
| 字段上的行 | 表示关系：映射 `L` 给出每个地址上的元素保存的行，字段的行就是链表各地址的像 |
| 新的行位于末尾；不可重复字段只有这一行 | 定理（`grown`、`unique_call`、`conn_call`、`line_call`） |

仍由关系的定义直接写入的内容登记为 N8i6（人工审查）：

- 元素的名字与值在调用前后不变，传入的元素保存的是当前行。
- 调用不拥有的字段不变：其他头部字段；对不可重复字段与普通头部的处理函数，还有 `connection_type`。这是 VST 三元组的框架部分，关系只记录答案，看不到它。
- 幽灵字段 `hist` 的更新。`call_hist_blind` 说明处理结果不依赖它。

`elements` 说明每个行列表都有元素表示，所以改写后的关系仍然非空（`unique_call_total`、`conn_call_total`、`line_call_total`）。

## IV31：审计 N8j

“target”在三处含义不同：

| 对象 | nginx 中的位置 | origin `/p?q` | absolute `http://a/p` | absolute `http://a` | CONNECT `a:1` |
| --- | --- | --- | --- | --- | --- |
| 原始 target | 没有字段。由 `schema_start`、`host_start`、`host_end`、`uri_start`、`uri_end` 标出 | `/p?q` | `http://a/p` | `http://a` | `a:1` |
| URI | `r->unparsed_uri`，即 `uri_start` 到 `uri_end` | `/p?q` | `/p` | `/`（`://` 的第二个斜线） | 无 |
| Profile 的观察值 | 模型 `c_t`，即 `t_target` | `/p?q` | `http://a/p` | `http://a` | 请求被拒绝，没有观察 |

所以：

- N8j 说的是第一行与第三行相等。转发时写出的 URI 是第二行，它与第一行的关系是 `uri_of`。
- nginx 只为 URI 设字段，原始 target 在本模型中是幽灵观察。它的依据有两条，并且互相印证：指针标出的区间，以及解析器处于 target 状态时读过的字节。
- 只证明 URI 不能关闭 N8j。`absolute_uri` 证明对 absolute-form，URI 严格短于 target。

## IV32：程序侧关系

`model/SpecTarget.v` 只依赖 Rocq 标准库与同目录的模型，不提到 `t_target` 或 `NgxReqLine`。

| 定义 | 含义 |
| --- | --- |
| `Span m f a e` | 指针组合 `m` 按形式 `f` 标出区间 `[a, e)`，四种情形：origin、absolute 带路径、absolute 不带路径、authority |
| `TargetP s t` | 解析函数在 `s` 上返回 `NGX_OK`，`t` 是标出的字节 |
| `target_history s` | 幽灵观察：解析器状态属于 target 时读入的字节 |
| `TargetC c t` | 同一件事，从调用方自己的缓冲区与指针读出 |
| `CTarget s t`（`e2e/TargetLink.v`） | 不提到 `parse`：直接比较后置条件中五个字段的值与缓冲区地址 |

<a id="iv33"></a>
## IV33、IV34：指针、输入历史与字节区间

| 定理 | 内容 |
| --- | --- |
| `SpecTarget.target_hist` | 指针标出的区间等于输入历史 |
| `SpecTarget.target_delimited` | 区间恰好是方法之后与版本之前两个分隔符之间的极大区间 |
| `SpecTarget.target_total` | 返回 `NGX_OK` 时一定有 target |
| `SpecTarget.target_caller`、`IVNgxTarget.caller_contract` | 经过任意次读取与缓冲区移动（M13 的调用方状态机 `LStar`），结论不变 |
| `IVNgxTarget.reach_hist` | 输入历史就是参考读者逐字节累积的 target。证明复用 M01 的状态对应 `ReqLineStep.step_ok`，对每一行成立 |

仍靠读源码的是 N8j2：单次调用的合同（M01）与调用循环的合同（M13、N8b）的拼接；解析成功之后到使用请求行之前，指针与所指字节不变。

## IV35、IV36、IV37：三种形式

| 形式 | 定理 | 结论 |
| --- | --- | --- |
| origin | `origin_uri` | URI 等于 target，也等于 `t_target` |
| absolute | `absolute_uri` | target 由前缀、URI 与可能的后缀组成，前缀非空；URI 严格短于 target，不等于 `t_target` |
| origin 与 absolute | `target_uri_of` | 形式不是 authority 时（`f <> FAuthority`），URI 等于 `uri_of` 作用于 target；不要求请求被接受 |
| authority | `accepted_form` | 解析器收下 CONNECT 的 authority，`TargetP` 对它成立；但被接受的请求不会是这种形式，因为 `ngx_http_process_request_header` 拒绝 CONNECT |
| asterisk | `star_refused`、`star_connect_refused`、`no_star` | 解析器不返回 `NGX_OK`，所以不在定义域内 |

## IV38：完整精化

`target_contract`：`TargetP s t` ⟹ `t = t_target s`。关于 `s` 的假设只有两条，都在 `TargetP` 之内：函数返回 `NGX_OK`，缓冲区内是字节。`c_req` 是否接受不是前提。`target_graph` 给出反方向：在函数接受的每一行上，两者相同。

<a id="iv39"></a>
## IV39：接入局部合同

| 定理 | 内容 | 内核 |
| --- | --- | --- |
| `IVNgxTarget.local_contracts_t` | 五个局部合同，`HandR`、`TgtR`、`CloseR` 都来自程序一侧 | dune |
| `IVNgxTargetConn.conn_evidence_t`、`conn_profile_t` | 连接级证据与 Profile 符合性 | dune |
| `IVNgxTargetPES.nh_pes_t`、`nh_pes_tp` | 双实现组合的 PES 结论。前者以接口 `TargetOf` 为前提，后者取 `TargetP`，不留 target 前提 | dune |
| `TargetLink.local_contracts_ct`、`conn_evidence_ct`、`conn_profile_ct` | 取 VST 合同与 Clight 执行，`TgtR := CTarget` | 一体化构建 |

五个局部合同中，仍作为前提写出的是 Host 检查与 `process_request_header`，两者各有 VST 合同，没有换成从合同读出的关系。Profile v3、SD、PES 的接口与 `IStep` 没有改动。

## IV40：审计

- **非空性。** `target_total`：解析函数在一行上返回 `NGX_OK` 时有 target。`c_target_total`：同样的结论，对象是从新请求的初始状态（`fresh`）开始、缓冲区不绕过地址空间末尾（`buf_ok`）的一次调用；读到一半再继续的调用不在其内（N8j2）。`accepted_target`：参考决策接受的每个请求都有 target。`ex_abs_accepted` 与 `c_target_ex` 给出 absolute-form 的具体请求，`SpecTarget` 中每种形式各有一个例子。
- **循环论证。** `TargetP` 的定义不引用参考读者；`c_req = CAcc …` 只出现在 `accepted_form` 与 `accepted_target` 中，两者都不是精化定理的依据。
- **公理。** 桥接文件对全局环境封闭（`scripts/check-iv.sh`、`scripts/check-assumptions.sh`）。`TargetLink` 的定理由 `e2e/Audit.v` 打印，与 `e2e/axioms.txt` 比较。没有本项目自己的公理。
- **依赖。** 没有改动任何 VST 单元；一体化构建的单元列表不变，请求行解析函数的单元 `RL` 原来就在其中。
- **证据拆分。**

| 行 | 内容 | 状态 |
| --- | --- | --- |
| N8j | `CTarget` 满足 target 合同 | 机器证明（一体化构建） |
| N8j1 | `TargetP` 的性质与精化，URI 的投影关系 | 机器证明 |
| N8j2 | 合同的拼接，指针在使用前不变 | 人工审查 |
| N8j3 | 跨构建边界 X3；IV-F08 之后只作为组合结论的可信前提（[`iv-v5.md`](iv-v5.md#iv-f08)） | 人工审查 |
| N8i5 | 跨构建边界 X2；同上 | 人工审查 |
| N8i6 | 单次处理函数调用的框架条件与表示 | 人工审查 |

## 对后续任务的影响

- B3（Host）：`HostR` 可以用同样的方法从 M02 的后置条件读出，`host_start`、`host_end` 已在 `TargetLink` 中取出。
- IV-II-C：N8i4、N8i6、N8j2 都是“两次调用之间状态不变”。它们需要调用循环的合同带上内存中的字段，宜一起处理。
