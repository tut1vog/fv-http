# 证明结论加强与组合闭合（AD2）

接在 AD（`docs/input-domains.md`）与 IR2（`docs/impl-refinement.md`）之后。前两轮的定理都没有公理、没有 `Admitted`，但有两处命题本身比文档说的弱：`FromWire` 没有表达来源关系，`lowcase_key` 的对应引理没有进入主定理的依赖链。这一轮修正命题，再把各层的组合情况列清楚。

文件都在 `implementations/nginx/bridge/`，不含公理，由 `scripts/check-assumptions.sh` 的「AD2 provenance and composition」一块逐条 `Print Assumptions`；`scripts/impl-deps.py` 检查组合关系（见 AD2-04）。

| 编号 | 工作 | 结果 |
| --- | --- | --- |
| AD2-01 | 加强 `FromWire`，建立真实字节区间对应 | 已完成：`ImplTiles.WireSlice` |
| AD2-02 | 提交序列与消费区间的有序关系 | 已完成：连接级不变式 `ImplTiles.Tiles` |
| AD2-03 | 同步定理前提与文档 | 已完成：`docs/input-domains.md`、`docs/impl-refinement.md` |
| AD2-04 | 精化引理是否被主定理直接使用 | `lowcase_key` 已接进主定理；其余逐条列出，由脚本检查 |
| AD2-05 | 续读等价推广到任意有限次 | 已完成：`parse_calls`、`chunked_calls`；chunked 的 `adjust` 前提已消去 |
| AD2-06 | 主定理的假设与依赖清单 | 见本文末节 |

## AD2-01、AD2-02：来源关系

**原来的问题。** AD 里的定义是

    FromWire w q := ∃ x r cl, c_req (zs x) = CAcc q r cl ∧ |x| ≤ |w|

`x` 与 `w` 之间只有长度关系，`from_wire_mono` 能把它搬到任何足够长的字节流上。它说的是「`q` 是 nginx 在某个不比 `w` 长的字节串上的判定」，而不是「`q` 来自 `w`」。

**现在的定义。**

    FromWire w q := ∃ a e r cl, a ≤ e ≤ |w| ∧ c_req (zs (sl w a e)) = CAcc q r cl

`sl w a e` 是 `w` 的第 `a` 到第 `e` 个字节。`from_wire_mono` 已删除，取而代之的是只对前缀扩展成立的 `tiles_ext`。

**连接级不变式。** `Tiles w a qs p`：请求 `qs` 从 `w` 的位置 `a` 起依次提交。第 i 个请求 `q_i` 是 `c_req` 在 `sl w a_i e_i` 上的判定（判定时 nginx 缓冲区里的 `b->pos .. b->last`），消费了 `sl w a_i a_(i+1)`，并且

    sl w a_i e_i = sl w a_i a_(i+1) ++ rest_i

最后一个停在 `p`。于是各次消费的区间首尾相接、按序、不重叠，恰好铺满 `w[a, p)`；判定可以看到 `e_i` 之前的后续字节（流水线请求），但只消费到 `a_(i+1)`。

| 引理 | 内容 |
| --- | --- |
| `ngx_req_suffix`、`c_req_suffix` | nginx 的请求解析剩下的字节是输入的后缀（对 nginx 读者就是 `CompAgree.mr_suffix`），所以一次判定消费的是缓冲区的前缀 |
| `tile_of`、`tiles_snoc`、`tiles_accept` | 在当前位置提交一个请求，就多铺一块 |
| `tiles_ext` | 客户端再发字节，已铺的块不变 |
| `tiles_slice` | 每个已提交请求都是 `w` 一个连续区间上的判定 |
| `ImplScope.buf_inv` | `ImplConn` 的可达状态上：缓冲区是 `w` 的前缀，`b->pos ≤ |缓冲区|`，已提交请求铺满 `w[0, b->pos)` |
| `ImplScope.conn_from_wire`、`ImplScope.conn_tiles` | 上面两条结论在 `ImplConn` 上的推论 |
| `ImplRaw.rinv_reach`、`ImplRaw.impl_raw_secure` | 任意字节客户端上同样的不变式；`impl_raw_secure` 多了 `Tiles` 这一合取项 |

hop 2 的前缀定理不受影响，`conn_body_le`、`fwdable_of_parts` 改为经 `conn_from_wire` 证明。

## AD2-04：精化引理是否进入主定理

**`lowcase_key`（IR2-T6）。** 原来 `ImplConn.cwrite` 直接用 `t_lowcase n = zs (lower (bs n))` 作每个字段的 key，`HeaderLowcase.hcaller_lowcase` 是一条独立的对应引理。现在：

- `HeaderLowcase.c_keys s`：按 C 模型算出的 key。先用 `SpecRequestLine.parse` 找到请求行末尾，再对其后的字节跑 `hcaller_lk`；
- `ImplConn.cwrite_k q ks`：写出器，第 i 个字段的 key 取 `ks` 的第 i 项；
- `CAccept`（`ImplConn`）、`RAccept`（`ImplRaw`）写出的是 `cwrite_k (set_t q (c_uri buf)) (c_keys buf)`，也就是 target 和 key 都取 C 模型算出的值；
- `c_keys_bridge`：nginx 提交的每个请求上，`c_keys` 逐字段等于名字的 `lower`；`cwrite_k_bridge` 据此把写出化回 `cwrite`，后面的证明不变。

所以 `t_lowcase` 不再是写出步的定义，只是证明里的中间量。

**其余引理。** `scripts/impl-deps.py` 在 `implementations/nginx/bridge` 的源码上，从两条主定理（以及 CP 的 `ImplPool.pool_isolation`、RR 的 `ImplRR.rr_e2e`、RRC 的 `ImplRR.rr_e2e_indexed` 、INT 的 `ImplSD.int_secure`、EA 的 `ImplEA.int_safe`、EA2 的 `ImplEA2.raw_impl_secure` 、EA3 的 `ImplBi.bi_impl_secure` 与 IC09 的 `ImplExact.bi_impl_secure_exact`（RC01 加入））出发沿声明之间的引用做闭包。它检查下表里「用到」的引理都能到达，「未用到」的都到不了；有变化时 CI 失败。这是源码级扫描，结果偏多（注释外同名的声明也算引用），所以「✓」是上界；但只要证明里写了某个引理的名字，就不会漏报。

| 引理 | `impl_chain_secure_scoped` | `impl_raw_secure` | `pool_isolation` | `rr_e2e` | `rr_e2e_indexed` | `int_secure` | `int_safe` | `raw_impl_secure` | `bi_impl_secure` | `bi_impl_secure_exact` | 说明 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `reqline_bridge`、`headers_bridge`、`chunked_bridge`、`prh_bridge`、`validate_host_bridge`、`host_ok_corr`、`create_request_bridge` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | VST 模型与 fv-http 函数模型的六条桥接（T1、T2） |
| `c_req_enc` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | `c_req` 由 C 模型组合而成 |
| `reqline_uri`、`c_uri_bridge` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | 转发 target（T4） |
| `parse_lowkey`、`hcaller_lk_eq`、`c_keys_bridge`、`cwrite_k_bridge` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | `lowcase_key`（T6，AD2-04） |
| `cwrite_bridge` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | C 写出等于 `fwd_of` 的序列化（IR06） |
| `recv_any_split` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | `recv()` 任意分片（IR04） |
| `ngx_req_suffix`、`tiles_accept` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | 来源与消费区间（AD2-01、02） |
| `conn_bridge`、`c_handle_all_eq`、`ngx_headers_nonul` | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | Connection 处理函数取 C 模型（IC04，`docs/impl-closure.md`） |
| `c_req_stable` | — | — | — | — | — | — | — | — | — | — | 模型每次在整个缓冲区上重新判定，不需要它 |
| `hcaller_lowcase` | — | — | — | — | — | — | — | — | — | — | 主路径上由 `c_keys_bridge` 取代 |
| `parse_two_calls`、`parse_calls`、`chunked_two_calls`、`chunked_calls` | — | — | — | — | — | — | — | — | — | — | 论证「`c_req` 一次调用」这一建模选择（T7）；C 侧没有调用方循环的规格可以组合 |
| `hreads_eq` | — | — | — | — | — | — | — | — | — | — | 头部行循环跨读取等于一次读完（IC05）；模型仍在整个缓冲区上判定 |
| `status_bridge` | — | — | — | — | — | — | — | — | — | — | 上游状态行（IC08）；模型读响应用参数 `xr`（`d_reader`），不用 `NgxResp` |
| `ExchangeRefines` | — | — | — | — | — | — | — | — | — | — | 全称读者合同（RC）；主定理只假设 `ExchangeRefinesOn ResponseDomain`，`refines_on` 由全称合同给出它（`docs/response-contract.md`） |

「未用到」的后几行是仍然存在的组合缺口：`ImplDecide.c_req` 把头部行和 chunked 解析器各调用一次，作用在已收到的全部字节上；nginx 则是每次 `recv()` 后续读。续读引理证明了两者对解析器本身给出相同结果，但 nginx 的调用方循环（`ngx_http_read_request_header`、`ngx_http_process_request_headers`、请求体过滤器）和缓冲区搬移（`ngx_http_alloc_large_header_buffer`）在 fv-nginx 里只有事件序列或指针形式的 VST 合同、没有可组合的纯函数规格（见 `docs/impl-closure.md` IC03），因此没有一个「调用方循环 = `c_req`」的机器检查定理。这仍是 T3、T7 的人工核对项。IC05 把头部行循环这一层证了出来（`HeaderReads.hreads_eq`：任意切分下的循环等于一次读完），但主定理的实现模型仍在整个缓冲区上判定，所以它不在证明项里（`docs/impl-closure.md`）。

## AD2-05：任意有限次续读

| 引理 | 内容 |
| --- | --- |
| `calls`、`parse_calls` | 字节先到 `buf`，之后分成任意多段 `ss` 到达。每段到达后，`ngx_http_parse_header_line` 从 `r` 里保存的状态（`resume`）续读，直到某次调用不再返回 `NGX_AGAIN`；后续调用没写的指针沿用之前的（`omerge`）。前提是 `Saved m`（从新一行开始时总成立，`parse_calls_fresh`）和 `0 ≤ pos ≤ |buf|`，此时结果等于一次调用读 `buf ++ concat ss` |
| `parse_prefix` | 在缓冲区结束前就停下的调用，换成更长的缓冲区结果不变 |
| `KInv`、`krun_inv`、`adjust_inv` | chunked：在 chunk-size 与数据之间的状态（`CExt`、`CExtAlmost`、`CData`）上 `ctx->size ≠ 0`，所以保存的状态上 `adjust` 不生效 |
| `chunked_saved_adjust` | IR2 中 `chunked_two_calls` 的前提 `adjust q1 sz1 = q1` 在每个保存的状态上成立 |
| `kcalls`、`chunked_calls`、`chunked_calls_finish` | `ngx_http_parse_chunked` 的任意次续读等于一次调用；前提 `KInv (adjust q sz) sz` 在请求体开始时（`sw_chunk_start`，size 0）成立（`kinv_start`） |

没有覆盖的部分与上一节最后一段相同：缓冲区搬移，以及调用方的循环本身。

## AD2-06：主定理的假设与依赖

两条主定理都是「Closed under the global context」：没有公理，没有 `Admitted`（`scripts/check-assumptions.sh`）。它们依赖的是下面这些前提与可信项。

### `ImplScope.impl_chain_secure_scoped`（输入域 D0：结构化请求流）

| 类别 | 项 |
| --- | --- |
| 定理前提（部署） | `HostCfg hostv`：`proxy_pass` 主机非空，且是合法 Host 字段值 |
| 定理前提（物理界） | 客户端在这条连接上写的字节少于 10^64 |
| 定理前提（适用范围） | 每个已提交请求 `TargetFieldsOk`；每个已提交请求的 target 是 origin-form（`is_origin`） |
| 定理前提（写出器） | `concat (part b) = b` |
| 模型选择 | 客户端写 `qw_ok` 的请求，可在中途停下（`CWrite`、`CAbort`）；后端是 RFC 读者 `spec_full_mr q` |
| 已证并在依赖链上 | 上表「用到」的全部引理；`buf_inv`（含 `Tiles`）、`fwdable_of_parts`、`ImplSecure.impl_chain_secure`、`ImplConn.creach_jreach` |
| 实现可信基 | T1（VST 证明，`implementations/nginx/proofs/`，被调方合同为假设）、T3、T5、T7 的调用方部分（人工核对）、T9 配置、T10 连接与事件、T11 实现上限、T12 后端读者；见 `docs/impl-refinement.md` |

### `ImplRaw.impl_raw_secure`（输入域 D2、D3：任意字节、截断、分片、提前关闭）

| 类别 | 项 |
| --- | --- |
| 定理前提（部署） | `HostCfg hostv` |
| 定理前提（物理界） | 客户端字节少于 10^64 |
| 定理前提（适用范围） | 每个已提交请求 `RawScope`：nginx 实际转发的请求 `fwq q` 满足 `TargetFieldsOk`，且没有 `empty_path_in_uri` |
| 定理前提（写出器） | `concat (part b) = b` |
| 模型选择 | 客户端任意字节、任意时刻关闭；后端是 RFC 读者 `spec_full_mr q` |
| 已证并在依赖链上 | 同上；`rinv_reach`（含 `Tiles`）、`CompTrace.trace_safe` |
| 实现可信基 | 同上 |

### 两个维度

`impl_raw_secure` 的客户端是任意字节，但结论仍然有条件。评审中的问法可以这样回答：

| 问题 | 回答 |
| --- | --- |
| 客户端能否输入任意字节？ | 能 |
| 能否任意分片？ | 能（`RSend`、`RNet`、`RRecv`） |
| 能否提前关闭？ | 能（`RFin`、`RClose`），关闭后冻结（`raw_closed_frozen`） |
| 是否要求客户端事先给出合法请求？ | 不要求 |
| 是否对所有可达执行无条件证明 hop 2 安全？ | 否 |
| 是否要求每个已提交请求满足 `RawScope`？ | 是。`RawScope` 不能从 nginx 的判定推出（见证 `c_req_accepts_bad_target`、`c_req_accepts_ctl_value`） |

## 验收后的补充

评审验收 AD2 后提出的三项：

| 项 | 结果 |
| --- | --- |
| 任意字节连接上与 `RawScope` 无关的来源保证 | `ImplRaw.rtiles_reach`、`raw_tiles`、`raw_from_wire`：只要 `RReach`，不要 `RawScope`、不要长度界 |
| 严格推进 | `ImplTiles.c_req_progress`：每个被接受的请求至少消费一个字节（请求行非空，`rrun_suffix`、`ngx_req_suffix` 现在给出非空前缀）；`tile_lt`：`a < a'`；`tiles_count`：`a + |qs| ≤ p`；`ImplScope.conn_progress`、`ImplRaw.raw_progress`：提交数 ≤ `b->pos` ≤ 已收字节数 |
| 证明项级依赖审计 | `scripts/impl-deps-term.py`，见下 |

### 证明项级依赖审计

`scripts/impl-deps.py` 扫的是源码。`scripts/impl-deps-term.py` 直接问 Rocq：对各条根定理（脚本中的 `ROOTS`，现为 13 条：两条主定理、`ImplPool.pool_isolation`、`ImplRR.rr_e2e`、`ImplRR.rr_e2e_indexed`、`ImplSD.int_secure`、`ImplEA.int_safe`、`ImplEA2.raw_impl_secure`、`ImplBi.bi_impl_secure`、`ImplExact.bi_impl_secure_exact`、`ImplRI.guarded_xsafe`、`ImplSR.relaxed_xsafe`、`ImplSR2.min_xsafe`）执行 `Print All Dependencies`，由内核列出从根出发经透明定义与不透明证明可达的全部常量（与 `Print Assumptions` 同一遍历，只是报告常量而非公理）；`Set Printing Fully Qualified` 下取其中 `FvNgxBridge.*` 的名字。一次 Rocq 运行做完全部根，构建后约 1 分钟。

早先的版本对每个常量用 `Print` 打印证明项（`Set Printing All`），用 `About` 把名字化成规范路径，逐层追到没有新的 `FvNgxBridge` 常量为止；每层要重新启动 Rocq 加载全部模块，CI 上到了约 20 分钟。两种做法给出的依赖表逐字相同（2026-12-19 在 `0d1c669` 上对比）。旧做法的闭包还含归纳类型、构造子与记录字段名（打印归纳类型时会列出），新做法只含证明项实际引用的常量，所以下面的常量数比旧数字小。

这样看到的正是内核里证明项引用的常量：自动化（`auto`、`eauto`、类型类）找到的引理也在内；只在注释里出现的名字、别处同名的声明不在内。它检查的引理表与源码扫描相同，结果也相同：17 条在七条根定理的证明项里，6 条不在。两条主定理各自的闭包约有 3700 个 `FvNgxBridge` 常量（旧做法连同归纳类型与构造子约 6100 个）。连接池的 `pool_isolation` 经 `pool_secure`、`pu_reach`、`pool_tiles` 用到同一组 17 条：池模型的每个上游连接复用单连接的写出与来源结论，没有绕开它们（`docs/connection-pool.md`）；`rr_e2e` 经 `pool_isolation` 用到同一组（`docs/request-response.md`）；`rr_e2e_indexed` 同样，`rr_e2e` 现在是它的推论；`int_secure` 经 `pool_sd_k3` 与 `rr_e2e_indexed` 用到同一组（`docs/integration.md`）；`int_safe` 经 `int_secure` 用到同一组（`docs/end-to-end-assurance.md`）。

三种检查的分工：

| 检查 | 保证 |
| --- | --- |
| `Print Assumptions`（`check-assumptions.sh`） | 证明不依赖公理，没有 `Admitted` |
| `impl-deps.py` | 源码中的引用路径（快，给评审看） |
| `impl-deps-term.py` | 证明项实际引用的常量 |

## 构建与检查

`nix develop -c dune build implementations/nginx/bridge`；`scripts/check-assumptions.sh` 的「AD2 provenance and composition」一块；`python3 scripts/impl-deps.py`（`--table` 打印上面的依赖表）；`nix develop -c python3 scripts/impl-deps-term.py`（构建后约 1 分钟）。
