# RI：nginx 响应读者的实现精化

RC 把部署前提收窄成 `ExchangeRefinesOn ResponseDomain xr rp`，但 `xr` 仍是参数。RI 给出 nginx 读上游响应的完整交换读者 `ngx_exchange`，研究它能否满足这个合同。结论是：**它不能满足**，有三处偏离，三处都有形式化见证。去掉这三处之后得到受限读者 `ngx_guarded`，它满足受限合同；它还满足一条独立的覆盖性合同，所以不是「永远拒绝」的平凡实现。最后把 `ngx_guarded` 代入端到端定理，得到 `XSafe`。

主线安全性质（`IntSafe`、`BSafe`、`XSafe`、`OutExact`、`IdsExact`）、`ResponseDomain`、`rsp_sim` 与 `ExchangeRefinesOn` 的定义都没有改动。

代码在 `implementations/nginx/bridge/ImplRI.v`。

## 结论

| 编号 | 内容 | 定理 | 状态 |
| --- | --- | --- | --- |
| RI01 | 语义覆盖矩阵 | 见下文「RI01」 | 已完成 |
| RI02 | nginx 完整交换读者 | `ngx_exchange`（只调用 `NgxResp.ngx_resp`、`srun`、`urun`，不调用 `spec_exchange`） | 已定义 |
| RI03 | 单响应模型与完整交换读者的对应 | `ngx_exchange_resp`、`resp_ngx_exchange`、`ngx_exchange_single`、`ngx_exchange_err` | 已证 |
| RI04 | 状态行、版本、状态码 | `srun_rser`、`c_status_rser`（经 `BridgeStatusLine.status_bridge` 接到 C）、`sl_reason_rser`、`final_line_rser` | 已证 |
| RI05 | 字段与内容 | `urun_ser`、`ngx_resp_rser`、`ngx_exchange_rser`、`ngx_exchange_rser_ok`、`spec_exchange_rser` | 已证 |
| RI06 | 连接状态与读取边界 | `uhandle_close`、`has_close`、`ngx_exchange_rser`（剩余字节 `y` 原样保留）、`resp_exec_conn` | 已证 |
| RI07 | 完整交换的组合 | `ngx_exchange_rser`、`spec_exchange_rser`；中间响应见见证 `ngx_reads_100`、`ngx_drops_103` | 已证 |
| RI08 | 受限精化合同 | `ngx_not_refines_on`（原读者不满足）、`ngx_guarded`、`guarded_refines_on`（受限读者满足） | 已证 |
| RI09 | 独立的覆盖性合同 | `CoverDomain`、`cover_sub`、`guarded_adequate`、`cover_nonempty`、`guarded_not_vacuous`、`cover_excludes_refuse`、`never_not_cover`、`guarded_refuses` | 已证 |
| RI10 | 端到端安全定理与依赖审计 | `guarded_xsafe`；`scripts/impl-deps.py`、`impl-deps-term.py` 加入此根 | 已证 |

## RI01：语义覆盖矩阵

「已证」指 Rocq 定理；「人工建模」指 `NgxResp` 里人工转写的 nginx 函数，没有 VST 证明把它接到 C；「未覆盖」指模型里没有。

| 响应语义 | 已证 | 人工建模 | 未覆盖 |
| --- | --- | --- | --- |
| 状态行：版本、状态码、行尾 | `srun_rser`；C 级：`c_status_rser`（`ngx_http_parse_status_line` 的 VST 证明 + `status_bridge`） | `srun` 本身与 C 等价，不再是人工建模 | 分段到达由 VST 证明单元中的 `parse_concat` 处理，本阶段只用一次整段调用 |
| 原因短语 | `sl_reason_rser`：从状态行字节观察得到，等于 `rsp_reason` | 观察函数 `sl_reason`、`final_line`（对应 `u->headers_in.status_line`） | — |
| 头部字段 | `urun_ser`：`field_ok` 字段原样读出（名字、值、顺序） | `urun`（`ngx_http_parse_header_line` 的上游调用） | 上游头部行没有 C 级证明（M17） |
| 头部处理（CL、TE、Connection） | `uhandle_ok`、`uhandle_close`、`ngx_exchange_rser_ok` | `uhandle`（`ngx_http_upstream_process_headers` 与 proxy 的头部回调） | C 级证明（M17） |
| 内容（CL 定界） | `ngx_resp_rser`、`ngx_exchange_rser_ok` | `ngx_resp_go` 的 CL 分支 | — |
| 内容（chunked） | 同上（`rframe_ok` 范围内） | chunked 分支；请求方向的 `chunked_bridge` 是同一 C 函数，但上游调用没有单独接 | 上游调用点 |
| 内容（无内容：204/304/HEAD） | 同上 | 同上 | — |
| 内容（读到关闭） | 同上 | 同上 | — |
| 尾部字段 | 域内没有（`rser_ok` 要求 `rsp_trailers = []`）；`ngx_exchange` 总给 `[]` | — | 域外的 trailers |
| 中间响应 1xx | 偏离：`ngx_reads_100`、`ngx_drops_103`；受限读者拒绝：`guarded_refuses` | 103 跳过、其他 1xx 当最终响应 | 正确处理 1xx 的实现模型 |
| 101 / CONNECT | 受限读者拒绝 CONNECT（`guarded_refines_on` 的第一步） | `NRTunnel` | 隧道的精化 |
| 连接状态 | `ngx_exchange_rser` 给出 `has_close`；`spec_exchange_rser` 给出 `persistent`；偏离：`ngx_conn_substring` | `has_close`（`ngx_strcasestrn` 子串匹配） | — |
| 读取边界（剩余字节） | `ngx_exchange_rser`、`guarded_refines_on`：停在同一字节，剩余字节原样 | — | — |
| HTTP/0.9 回退、空输入 | 空输入加 eof：`Err 502`（`ngx_exchange` 的定义）；0.9 回退的偏离见 IC08 见证（域外） | `ngx_resp_go` 的回退 | — |
| 一次交换多个响应 | `ngx_exchange_single`：总是一个 | — | — |
| 上限（`proxy_buffer_size`） | — | `ngx_lim := lim0` | 上限值的影响 |

## RI02、RI03：完整交换读者与单响应模型

`ngx_exchange eof up m x`：

- `x = []`：有 eof 时 `Err 502`（nginx 的 "upstream prematurely closed connection"），否则 `More`。这里与 `ngx_resp` 在空输入上的 0.9 回退不同，是有意的：nginx 在收到任何字节之前对端关闭，报错而不是回退。
- 否则调用 `NgxResp.ngx_resp ngx_lim eof m x`：`NRAccept ver st fs b r close` 变成 `Ok ([mkResponse ver st reason fs b []], if close then CClose else CKeep) r`；`NRTunnel` 变成 `CTunnel`；`NRErr`、`NRMore` 原样对应。

**观察结果与信息损失**（`ngx_exchange_resp`）。`ngx_resp` 不输出原因短语，`ngx_exchange` 用独立的观察函数 `sl_reason (final_line ...)` 从输入字节取回：

- 能否从执行中恢复：能。nginx 把状态行存在 `u->headers_in.status_line`，`final_line` 按 `ngx_resp_go` 的路径（跳过每个 103）重新运行 `srun`，取最终响应的状态行。`sl_reason_rser` 证明在域内它等于 `rsp_reason`。
- 安全性是否需要：`rsp_sim` 比较原因短语，所以要满足现有合同必须有它；`XSafe` 本身不看原因短语。按审阅意见，没有改 `rsp_sim` 去掉这一项。
- 独立观察映射：`sl_reason` 只读字节，不调用 `spec_exchange`。

`ngx_exchange` 也不输出中间响应：一次交换总是恰好一个响应（`ngx_exchange_single`）。这一项信息损失**不能**从 nginx 的执行中恢复（nginx 丢掉 103，把其他 1xx 当最终响应），所以在 RI08 用受限读者处理，而不是用观察映射补。

## RI04–RI07：域内单个最终响应

对 `rser_ok m r`、`200 ≤ st`、`m ≠ CONNECT` 的响应：

- `ngx_exchange_rser`：`ngx_exchange eof up m (rser r ++ y)` 在头部处理成功时等于 `Ok ([r], if has_close fs then CClose else CKeep) y`，失败时 `Err 502`。读出的响应与 `r` **相等**（不只是 `rsp_sim`），剩余字节就是 `y`。
- `ngx_exchange_rser_ok`：再加 `CLFits fs`（每个 Content-Length 值 nginx 都能解析），头部处理一定成功。`rframe_ok` 已经保证没有 TE、最多一个 CL。
- `spec_exchange_rser`：RFC 读者在同样字节上给出 `Ok ([r'], if persistent 1 fs then CKeep else CClose) y`，`rsp_sim r r'`。

所以两边的观察只在连接状态上可能不同：nginx 看 Connection 值里是否**包含**子串 "close"，RFC 看是否有 "close" 这个**选项**。

状态行的 C 级证据：`c_status_rser` 用 `BridgeStatusLine.status_bridge`（`implementations/nginx/proofs/` 中 `ngx_http_parse_status_line` 的 VST 证明），证明 C 函数在 `rser` 的状态行上返回 `NGX_OK`，位置、主次版本 1.1、状态码与 `srun_rser` 一致。

## RI08：受限合同

### nginx 读者不满足受限合同

三处偏离，都在 `ResponseDomain` 内：

| 见证 | 定理 | nginx 读出 | RFC 读者 |
| --- | --- | --- | --- |
| 100 后接最终响应 | `ngx_reads_100` | 无 eof 时 `More`；有 eof 时把 100 当最终响应，内容读到关闭（最终响应的字节成了内容） | 读出 `[100; 200]` |
| 103 后接最终响应 | `ngx_drops_103` | `Ok ([200], CKeep)`，103 丢掉 | 读出 `[103; 200]` |
| `Connection: x-close` | `ngx_conn_substring` | `CClose` | `CKeep` |

`ngx_not_refines_on rp : ~ ExchangeRefinesOn ResponseDomain ngx_exchange rp` 用第三个见证证明，对任意 profile 成立。这是**无条件**的结论（针对模型 `ngx_exchange`），取代了 IC08 中「如果真实读者与 `ngx_resp` 一致」的条件性表述。

这些是实现与 RFC 读者的偏离，不是安全定理的反例。按审阅意见，没有修改 `ResponseDomain`、`rsp_sim` 或任何安全性质来迁就它们。

### 受限读者

`ngx_guarded` 在 `ngx_exchange` 前后加三道拒绝（`Err 502`）：方法是 CONNECT；首个状态行是 1xx；读出的响应 `conn_agrees` 为假（`has_close fs` 与 `negb (persistent ver fs)` 不同）。其余情况与 `ngx_exchange` 完全相同。

`guarded_refines_on rp : ExchangeRefinesOn ResponseDomain ngx_guarded rp`，对任意 profile 成立。必要前提就是 `ExchangeRefinesOn` 的前提 `ResponseDomain eof up m x`，没有其他假设。证明按 `ResponseDomain` 的三个构造子：

- `RDAns`：回答序列首个响应若是 1xx 被拒绝；否则 `shape_ok` 推出序列只有一个最终响应，用 `ngx_exchange_rser` 与 `spec_exchange_rser`，`conn_agrees` 使连接状态一致。
- `RDInt`：只有中间响应，首个状态行是 1xx，被拒绝；空序列时输入为空，`ngx_exchange` 不返回 `Ok`。
- `RDNil`：输入为空。

## RI09：覆盖性合同

`CoverDomain eof up m x` 的定义只用请求、回答与 nginx 的解析函数，不引用 `ngx_guarded`：

```
server_ok a [r] = true, 200 ≤ rsp_status r, req_method a ≠ CONNECT,
conn_agrees r = true, CLFits (rsp_fields r), BTail y
→ CoverDomain eof (offers_upgrade a) (req_method a) (rser r ++ y)
```

- `cover_sub`：`CoverDomain ⊆ ResponseDomain`。
- `guarded_adequate rp : ExchangeAdequate ngx_guarded rp CoverDomain`：域内 RFC 读者读出的每个交换，受限读者以同一连接状态、同一剩余字节读出。
- `cover_nonempty`、`guarded_not_vacuous`：普通的 200 带 Content-Length 内容在域内，受限读者读出它。
- `cover_excludes_refuse`、`never_not_cover`：在 `CoverDomain` 上 adequate 的读者至少读出一个交换；RC 的永不读的读者 `xnever` 不 adequate。
- `guarded_refuses`：覆盖损失写成定理，三个偏离见证都在 `ResponseDomain` 内，受限读者对它们都返回 `Err 502`。

覆盖域没有包含的：中间响应、CONNECT/101、两种 Connection 读法不一致的响应、nginx 解析不了的 Content-Length 值。此外 `ResponseDomain` 本身是项目定义的子集：`rser_ok` 要求 HTTP/1.1、没有 Transfer-Encoding、没有 trailers、满足 `rframe_ok`。本阶段按审阅意见没有扩大它。

## RI10：端到端定理与证明路径

```coq
Theorem guarded_xsafe early hostv part prof x :
  S.HostCfg hostv -> (forall b, concat (part b) = b) ->
  IR bst binit (BStep early hostv part (spec_full_mr prof) ngx_guarded) x -> DepB x ->
  XSafe early hostv part prof (boix x).
```

证明路径：`NgxResp.ngx_resp`（人工建模的 nginx 单响应读者）→ `ngx_exchange`（RI02）→ `ngx_guarded`（RI08）→ `guarded_refines_on`（受限合同，profile 取 `rstrict`；合同对任意 profile 成立）→ `ImplRC.bi_impl_secure_exact_on` → `ImplExact.bi_impl_secure_exact` → `XSafe`。

依赖审计：`scripts/impl-deps.py` 与 `impl-deps-term.py` 把 `guarded_xsafe` 加为根。21 条 USED 桥接引理都在它的路径上。`status_bridge` 仍在 UNUSED：`ngx_exchange` 定义在 fv-http 的 `srun` 上，C 级一致性 `c_status_rser` 是平行的精化证据，不是 `guarded_xsafe` 证明项的一部分。`scripts/check-assumptions.sh` 的 RI 段检查 `ImplRI.v` 的全部定理不依赖公理。

### 这条定理没有说的

- `ngx_guarded` 是 nginx 的**受限**版本，不是 nginx 本身。真实 nginx 在三处偏离上的行为由 `ngx_reads_100`、`ngx_drops_103`、`ngx_conn_substring` 刻画，那些输入不在 `guarded_xsafe` 的保证范围内。
- `NgxResp` 的头部行与头部处理（`urun`、`uhandle`）仍是人工转写；只有状态行有 C 级证明。
- RC 的 `reach_read_enabled` 只证明读取步**可执行**（enabledness），不证明它最终会执行。并且它要求在整个 `ResponseDomain` 上 adequate，`guarded_adequate` 只在子集 `CoverDomain` 上成立，所以两者**不能直接组合**（本文早先的说法有误）。SR 阶段补上了受限版本 `ImplSR.reach_read_enabled_on` 与 `guarded_read_enabled`，见 `docs/safety-refinement.md`。
- 读者返回 `Err 502` 时模型没有步；SR 阶段加入 nginx 的出错关闭（`ImplSR.BStepE`），`guarded_xsafe_err` 在其上成立。
- 模型里的上限是 `lim0`；上限的值不在定理里。
