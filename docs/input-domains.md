# 假设消解与输入域（AD）

接在实现精化（`docs/impl-refinement.md`，IR01–IR08）之后。IR 的安全定理 `ImplSecure.impl_chain_secure` 带一条整条执行的前提 `AllFwdable`：nginx 提交的每个请求都满足 `ok_of hostv`（即 `Pair.ngx_fwd_ok`），请求体短于 10^64 字节。此外 `ImplConn` 的客户端只能写完整、良构的请求（`CWrite`/`CAbort` 要求 `qw_ok`）。这一轮做两件事：

1. 把 `AllFwdable` 拆开，能从 nginx 自己的判定、配置和可达性推出的部分推出来，推不出的部分明确划出定理的适用范围（AD1、AD3）。准确地说，这是对 `AllFwdable` 的分解、部分消解与剩余假设分类，**不是**完全消除：转发前提里仍有部署前提 `HostCfg` 与适用范围 `TargetFieldsOk`、origin-form（或 `RawScope`）；
2. 去掉客户端的 `qw_ok` 约束，对任意字节流（含截断、分片、提前关闭）证明 hop 2 不走私（AD2），并把四类输入域各自得到的保证列清楚。

文件都在 `implementations/nginx/bridge/`，不含公理，由 `scripts/check-assumptions.sh` 的「assumption discharge and input domains」一块逐条 `Print Assumptions`（16 条）。IR2 之后 `ngx_req_method` 移到了 `ImplTarget.v`，`impl_raw_secure` 的前提由 `TargetFieldsOk` 换成 `RawScope`（见 `docs/impl-refinement.md` 的 IR2 一节）。AD2 把 `FromWire` 加强为真实字节区间，并加了提交按序消费的不变式 `Tiles`（`docs/assurance.md`）。

| 文件 | 内容 |
| --- | --- |
| `ImplScope.v` | AD1、AD3：`ok_of` 拆成配置部分与请求部分；nginx 判定推出 method 条件与长度关系；两个 nginx 接受但超出范围的见证；`impl_chain_secure_scoped` |
| `ImplRaw.v` | AD2：客户端发任意字节的连接机，`impl_raw_secure`、`raw_closed_frozen` |

## AD1：`AllFwdable` 拆成什么

`ok_of hostv q` 有五个合取项。`ok_of_split` 证明：在 nginx 接受的请求上它等价于

    HostCfg hostv  ∧  TargetFieldsOk q

| 合取项 | 去向 | 依据 |
| --- | --- | --- |
| method 是 `token` | **已推出** | `ngx_req_method`、`c_req_method_token`：`ngx_http_parse_request_line` 只接受大写字母与 `_`，都是 `tchar` |
| method 不是 CONNECT | **已推出** | 同上：配置 `allow_connect` 关时 nginx 拒绝 CONNECT（`NgxReq` 的方法表） |
| `proxy_pass` 主机构成合法 Host 字段 | **部署前提** `HostCfg` | 每个部署固定一次，与请求无关；空主机另外排除（`host_value` 允许空串，但 nginx 不会以空主机配置 `proxy_pass`） |
| target 是 RFC `request-target` 且形式与方法匹配 | **适用范围** `TargetFieldsOk` | 推不出：见证 `c_req_accepts_bad_target` |
| 转发的字段都是 `field_ok` | **适用范围** `TargetFieldsOk` | 推不出：见证 `c_req_accepts_ctl_value` |

两个见证都是在 C 侧模型上 `vm_compute` 求值的具体请求：

- `GET /a{b} HTTP/1.1`：nginx 的请求行解析放过 `{`、`}`（RFC 3986 之外的字节），`c_req` 提交，`TargetFieldsOk` 为假；
- 字段 `X-A: a\x01b`：nginx 的头部行解析放过值里的 CTL 字节 `0x01`，`c_req` 提交，`TargetFieldsOk` 为假。

所以「nginx 接受」严格大于「`TargetFieldsOk`」，这一项只能作为适用范围。模型里这类请求走 `JStop`（关闭不转发），nginx 实际仍会转发；要把它们纳入，需要换用 `ReqFwdDev` 的放宽类 `ngx_fwd_ok_dev` 并证明后端在这些请求上的行为，这是模型层面的后续工作。

## AD3：长度界从连接推出

`c_req_body_le`（经 `ngx_req_len`）：nginx 提交的请求，其请求体长度加剩余字节不超过它解析的字节数。`buf_inv` 证明可达状态下 nginx 的缓冲区正是客户端已写字节的一段，于是 `conn_body_le`：每个已提交请求的请求体不长于客户端写出的总字节数。请求体短于 10^64 的前提因此换成「这条连接上客户端写了少于 10^64 字节」，是物理上的界。

`fwdable_of_parts` 把这些拼起来：`HostCfg`、连接长度界、每个已提交请求 `TargetFieldsOk` 且 origin-form（`ImplTarget.is_origin`，IR2 加入），推出 `AllFwdable`。`impl_chain_secure_scoped` 是 `impl_chain_secure` 换成这组前提后的版本。

## AD2：任意字节的客户端

`ImplConn` 的客户端是联合模型里的客户端：它要发的是一串请求（`qw_ok`），可以在某个请求中途停下。hop 1 的结论（「后端的第 i 个请求就是客户端的第 i 个请求」）需要这样一个「有意图」的客户端。攻击者没有意图：它发任意字节，分任意片，任意时刻关闭。

`ImplRaw.v` 的连接机 `RStep` 里，客户端是这样的攻击者：`RSend` 追加任意字节，`RFin` 在任意时刻关闭写端；网络 `RNet` 任意推进；nginx 的 `RRecv`、`RAccept`、`RReject`、`RClose` 与 `ImplConn` 相同，只是 `RAccept` 对每个接受的请求都转发（没有 `JStop`）；后端的步与 `ImplConn` 相同。

`impl_raw_secure`：对任意可达状态，在 `HostCfg`、连接短于 10^64 字节、已提交请求都满足 `RawScope` 之下（`RawScope q`：nginx 实际转发的请求 `fwq q` 满足 `TargetFieldsOk`，且没有 `empty_path_in_uri`；IR2 前这一项是 `TargetFieldsOk q`），

- 上游连接上的字节就是 nginx 各次提交（换成实际转发的 target，`fwq`）经 `fwd_of` 后的 `qw_bytes_sp` 序列化，按序拼接；
- 后端读到的请求逐位置是这些写出的 `req_sim` 像（`prefix_by`）：不会读到 nginx 没发的请求，不会换序，不会有跨两个写出的请求；
- 后端未关闭时，它的读位置恰在第 `|got|` 个写出的末尾；
- 每个写出是 nginx 所提交请求的 `NgxPolicy` 像；
- 每个提交都是 nginx 的 C 侧判定 `c_req` 在客户端字节 `w` 的一个连续区间 `sl w a e` 上的结果（`FromWire`，AD2 起；此前的定义只要求存在一个长度不超过 `|w|` 的字节串，与 `w` 的内容无关，表达不了来源）；
- 各次提交消费的字节区间在 `w` 上首尾相接、按序、不重叠，从第 0 个字节一直铺到 `b->pos`（`ImplTiles.Tiles`，AD2）。

`raw_closed_frozen`：nginx 一旦关闭客户端连接，之后客户端无论发什么，都不再有提交、转发或写出。

模型里有三种关闭，结论各不相同：

| 关闭 | 模型里的步 | 之后 |
| --- | --- | --- |
| 客户端关闭写端 | `RFin`（`ImplRaw`）、`CAbort`（`ImplConn`，写到一半停下） | 客户端不再发字节；已送达 nginx 的字节照常处理，nginx 仍可提交、转发、写出。**不冻结** |
| nginx 关闭客户端连接 | `RReject`、`RClose`、提交时 `close` 位为真（`n_closed`） | 不再有提交、转发、写出（`raw_closed_frozen`、`ImplConn.cstar_closed_frozen`） |
| 后端关闭 | `RURej`、`RUClose`（`u_bclosed`） | 后端不再读；`impl_raw_secure` 的读位置条款只在后端未关闭时陈述，前缀条款（`prefix_by`）始终成立 |

不带 `RawScope` 的来源保证：`raw_tiles`、`raw_from_wire`、`raw_progress` 只要可达性，不要求 `RawScope`，也不要求长度界。任意字节连接上的**每一个**可达状态（包括 nginx 提交了超出范围请求的执行）里，已提交请求都铺满客户端字节的 `[0, b->pos)`，每次提交至少消费一个字节，提交数不超过 `b->pos`。hop 2 的安全结论仍只在 `RawScope` 下成立。

证明方法与 IR 相同：不变式 `RInv`（nginx 缓冲区是客户端字节的前缀、`b->pos` 不超过缓冲区、已提交请求铺满 `w[0, b->pos)`、上游字节是写出的序列化、提交即转发、hop 2 是 `CompTrace.Reach`），逐步保持（`rinv_reach`），再用 `CompTrace.trace_safe`。

## 输入域与各自的保证

| 输入域 | 在模型里 | 保证 | 定理 |
| --- | --- | --- | --- |
| D0 RFC 良构请求流（客户端每次写 `qw_ok` 的请求，可在中途停下） | `ImplConn.CStep` | 完整的 `ChainSecure1`：hop 1、hop 2 都不走私，边界与生命周期；要求 origin-form target（IR2：absolute-form 的 target 被 nginx 改写成 path） | `impl_chain_secure_scoped` |
| D1 实现接受的输入（nginx `c_req` 提交的请求） | 两个连接机的 `CAccept`/`RAccept` | 提交即 C 侧判定在客户端字节一个连续区间上的结果，各次提交按序消费、不重叠；method 合法；请求体不超出解析的字节。另需 `TargetFieldsOk` 且 origin-form 才得到 D0 的保证；另需 `RawScope` 才得到 D2 的保证 | `c_req_method_token`、`c_req_body_le`、`ImplScope.conn_from_wire`、`ImplScope.conn_tiles` |
| D2 任意字节流 | `ImplRaw.RStep` 的 `RSend` | 在 `RawScope` 下：hop 2 不走私、写出按序与边界对齐、策略像、每个提交来自客户端字节的连续区间且按序消费；**不给** hop 1 的「客户端意图」结论（任意字节没有意图）。IR2 起写出的是 nginx 实际转发的 target（`ImplTarget.fwq`），absolute-form 也覆盖，`empty_path_in_uri` 除外（`RawScope`） | `impl_raw_secure` |
| D3 截断、分片、提前关闭 | `RSend` 任意切分、`RFin`、`RNet` 任意推进；`ImplConn` 的 `CAbort`、`CRecv` 任意分片 | 同 D2。分片：`recv_any_split` 证明任意次 `recv()` 之后缓冲区都是已送达字节的前缀（字节重组一致）；模型里 `c_req` 每次在全部未消费字节上判定，所以判定只取决于送达了哪些字节，与怎么分片无关。nginx 实际是逐次续读，这与一次判定的等价只在解析器层证明（`ParseResume.parse_calls`、`chunked_calls`），调用方循环未证。关闭：见上表，只有 nginx 关闭客户端连接才冻结 | `impl_raw_secure`、`raw_closed_frozen`、`ImplConn.cstar_closed_frozen` |
| 超出范围：nginx 接受但 `TargetFieldsOk` 为假 | — | 无保证；已知存在 | `c_req_accepts_bad_target`、`c_req_accepts_ctl_value` |

剩下的前提：

| 前提 | 性质 |
| --- | --- |
| `HostCfg hostv` | 部署前提，每个部署检查一次 |
| 连接短于 10^64 字节 | 物理界 |
| 已提交请求 `TargetFieldsOk`（只对 `impl_chain_secure_scoped`） | 适用范围；见证说明它不能从 nginx 的判定推出 |
| 已提交请求 origin-form（只对 `impl_chain_secure_scoped`） | 适用范围（IR2）：nginx 把 absolute-form 改写成 path，联合模型的 `fwd_of` 不改写（`ImplTarget.c_req_abs_target`） |
| `RawScope`（只对 `impl_raw_secure`）：转发的 target 与字段 RFC 合法，且无 `empty_path_in_uri` | 适用范围（IR2） |
| `concat (part b) = b` | 写出器的分片函数不丢字节（与 IR 相同） |
| T1–T7、T9–T12 | 实现可信基，见 `docs/impl-refinement.md` |

## 构建与检查

`nix develop -c dune build implementations/nginx/bridge`；`scripts/check-assumptions.sh` 的「assumption discharge and input domains」一块检查 16 条定理不依赖公理。
