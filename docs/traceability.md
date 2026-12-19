# RFC 追溯表（请求方向，M1–M2）

每一行把 RFC 条款对应到 Rocq 定义。「自由点」一列指 `Profile` 里的哪个开关允许该宽松行为。

| RFC 条款 | 要求 | Rocq 定义 | 自由点 |
| --- | --- | --- | --- |
| RFC 5234 §2–4, App. B.1 | ABNF 语法与核心规则 | `Abnf.rule`, `Abnf.matches`, `Grammar.ALPHA` 等 | |
| RFC 9110 §5.6.2 | token / tchar | `Grammar.token`, `Grammar.tchar` | |
| RFC 9110 §5.6.3 | OWS / RWS / BWS | `Grammar.OWS`, `RWS`, `BWS` | |
| RFC 9110 §5.6.4 | quoted-string | `Grammar.quoted_string` | |
| RFC 9110 §5.6.1，§5.6.4 | 列表按逗号切分，但引号串内的逗号（含 `\"` 转义）不切 | `Bytes.split_list`，`Spec.list_elems` | |
| RFC 9112 §7 | transfer-parameter = token BWS "=" BWS ( token / quoted-string ) | `Grammar.transfer_parameter` | |
| RFC 9110 §5.5 | field-value 不含首尾空白 | `Grammar.field_value`, `Spec.flush`（`trim`） | |
| RFC 9110 §5.6.1.2 | 列表接收方：忽略空元素 | `Spec.list_elems` | |
| RFC 9112 §2.2 | 行结束符 CRLF | `Spec.next_line` | |
| RFC 9112 §2.2 | MAY 把裸 LF 当行结束（仅 start-line 与字段） | `Spec.next_line`；chunk 行固定用 `next_line false` | `bare_lf _ PStart` / `PFields` / `PTrailer`（按位置拆成三个决策点） |
| RFC 9112 §2.2 | SHOULD 忽略请求行前的空行 | `Spec.H_skip_empty` | `skip_leading_empty` |
| RFC 9112 §2.2 | start-line 后的空白行：MUST 拒绝或逐行消费 | `Spec.F_ws_line` | `consume_ws_lines` |
| RFC 9112 §2.3 | HTTP-version，主版本必须为 1 | `Grammar.HTTP_version`, `Spec.R_intro`（`maj = 1`），否则 505 | |
| RFC 9112 §3 | request-line = method SP request-target SP HTTP-version | `Spec.RL_strict` | |
| RFC 9112 §3.2，RFC 9110 §4.1，RFC 3986 §3 | request-target = origin-form / absolute-form / authority-form / asterisk-form，含 URI 的 scheme、authority（userinfo、IPv4、IPv6、IPvFuture、reg-name、port）、path、query | `Grammar.request_target`、`origin_form`、`absolute_URI`、`authority_form`、`IPv6address` 等 | |
| RFC 9112 §3 | MAY 按空白分词（SP/HTAB/VT/FF/裸 CR） | `Spec.RL_lenient` | `lenient_request_line` |
| RFC 9112 §3.2，RFC 9110 §7.2 | HTTP/1.1 恰好一个 Host；多于一个总是无效；Host 值必须是 `uri-host [ ":" port ]`，否则 MUST 回 400 | `Spec.host_ok`、`Grammar.host_value` | |
| RFC 9112 §5 | field-line = field-name ":" OWS field-value OWS；冒号前不得有空白 | `Spec.F_field`, `Grammar.field_line_rest` | |
| RFC 9112 §5.2 | obs-fold：MUST 拒绝或替换为 SP | `Spec.F_obs_fold` | `unfold_obs_fold _ PFields` / `PTrailer`（按位置拆成两个决策点） |
| RFC 9112 §6.1 | chunked 必须是最后一个编码，否则 400 | `Spec.B_chunked`（`last … = chunked`） | |
| RFC 9112 §6.1 | 不认识的编码 SHOULD 501 | `Spec.B_chunked`，`Exec.body_exec` 返回 501 | `other_codings` |
| RFC 9112 §6.1 | HTTP/1.0 中出现 TE：按分帧有误处理，处理后关闭 | `Spec.B_chunked`（`minor = 0`） | `te_in_http10` |
| RFC 9112 §6.3 | 同时有 TE 和 CL：MAY 拒绝或只按 TE 处理，之后 MUST 关闭 | `Spec.B_chunked`（强制关闭） | `te_with_cl` |
| RFC 9112 §6.3 | CL 无效则 400；无 TE/CL 的请求 body 长度为 0 | `Spec.B_length`, `Spec.B_none` | |
| RFC 9110 §8.6 | CL = 1*DIGIT；同值重复列表 MAY 拒绝或合并 | `Spec.B_length`；元素由 `Spec.cl_elems` 切分，空元素不忽略（`3,` 无效，M2 差分发现后修正） | `cl_duplicates` |
| RFC 9112 §7.1 | chunked-body、chunk-size、chunk-ext、last-chunk、trailer-section | `Spec.Chunked`, `Grammar.chunk_ext`, `Grammar.zeros` | |
| RFC 9112 §9.3 | 持久连接（非代理服务器） | `Spec.persistent`, `Spec.R_intro` | |
| RFC 9112 §9.6 | 任何时候都可以关闭连接 | `Spec.R_intro`（`close = true` 总是允许） | |

## 决策点按位置拆分（M3）

`Profile` 的自由点由 9 个全局开关改为 12 个按位置索引的决策点：行结束符与 obs-fold 各自在请求行、字段节、trailer 节分开取值（chunk 行不含自由度，固定要求 CRLF）。`theories/Catalogue.v` 把同一份数据表示为带类型的决策点目录 `Point`，`view` 与 `build` 互逆，`profile_le` 等价于目录上的逐点序。M2 差分里 nginx「头部接受裸 LF、trailer 结尾拒绝」「trailer 里接受 obs-fold、头部拒绝」这类行为现在可以用单个 profile 表达。枚举空间从 512 个 profile 变为 4096 个。

## 偏差层与 nginx chunk 精化（M3）

| 来源 | 内容 | Rocq | 类别 |
| --- | --- | --- | --- |
| nginx 1.31.10 `ngx_http_parse.c` `sw_chunk_size` / `sw_chunk_extension` | chunk-size 后遇到 `;`、SP、HTAB 进入扩展状态，跳过除 LF 外的任何字节直到 CR | `Deviation.ext_skip`，`NgxChunked.ext_skip_needed` | 偏差 |
| 同上 `sw_trailer` / `sw_trailer_header` | trailer 行不检查字段语法，跳到 CRLF；trailer 被丢弃 | `Deviation.trailer_skip`，`NgxChunked.trailer_skip_needed` | 偏差 |
| 同上 `sw_chunk_size` | `ctx->size > NGX_MAX_OFF_T_VALUE / 16` 时拒绝 | `Deviation.size_limit` | 实现上限 |
| 同上 `sw_trailer` | trailer 行的裸 LF 无效 | 与 `bare_lf_trailer = false` 一致 | RFC 内选择 |

| nginx 1.31.10 `ngx_http_parse_header_line` `sw_start` / `sw_name` | 名字里 `-`、数字、字母以外的字节置 `invalid_header`，调用方在 `ignore_invalid_headers on` 时丢弃该行 | `Deviation.ignore_bad_names`，`NgxHeaders.ngx_ignore_bad_names_needed` | 偏差（名字是 token 时属 RFC 允许的忽略） |
| 同上 `sw_value` | 值只排除 NUL、CR、LF，保留其他 CTL | `ctl_fields = true`，`NgxHeaders.ngx_value_ctl_rfc` | RFC 内选择（RFC 9110 §5.5 允许保留 CTL；S1a 之前误记为偏差） |
| 同上 `sw_almost_done` | CR 之后再来 CR 留在原状态 | `Deviation.cr_run`（精化里描述 nginx 的行读法），`NgxHeaders.ngx_cr_run_rfc` | RFC 内选择（RFC 9112 §2.2 允许把裸 CR 换成 SP，`bare_cr_fields = true` 给出同样的字段；S1a 之前误记为偏差） |
| 同上 `sw_space_before_value` / `sw_space_after_value` | 只跳过 SP，HTAB 进入值 | `Deviation.trim_sp_only`，`NgxHeaders.ngx_trim_sp_only_needed` | 偏差（只影响内容） |
| 同上 `sw_start` | 字段行以 SP/HTAB 开头时无效，空行和字段行都接受裸 LF | `unfold_obs_fold_fields = false`、`consume_ws_lines = false`、`bare_lf_fields = true` | RFC 内选择 |
| nginx 1.31.10 `ngx_http_parse_request_line` `sw_check_uri` / `sw_uri` | target 接受 `#` 和 0x80 以上的字节，只排除 CTL 和 SP | `NgxReqLine.NTarget`，`ngx_target_bytes_needed` | 偏差（不影响分帧） |
| 同上 `sw_minor_digit` | 次版本号可以有 1 到 3 位（不超过 999），主版本号只能是 1 | `NgxReqLine.NL_ver`，`ngx_version_digits_needed` | 偏差 |
| 同上 `sw_after_slash_in_uri` 等的 CR/LF 分支与 `sw_http_09` | 没有版本号的 `GET` 行按 HTTP/0.9 接受，其他方法拒绝 | `NgxReqLine.NL_09`，`ngx_http09_needed` | 偏差（影响分帧：没有头部） |
| 同上 `sw_start` | 方法前的任意 CR、LF 字节都被跳过，不要求成对 | `NgxReqLine.NgxRL`，`ngx_leading_crlf_needed` | 偏差 |
| 同上 `sw_spaces_before_uri` 等 | 方法、target、版本之间可以有多个 SP，版本后可以有 SP；只认 SP，不认 HTAB | 落在 `lenient_request_line = true` 内 | RFC 内选择 |

`NgxChunked.ngx_refines` 证明函数模型与 `XChunked (nginx_dev lim)` 等价；函数模型是按 C 源码手写的，它与 C 代码的一致性由 `implementations/nginx/bridge/` 接到 `implementations/nginx/proofs` 的 VST 证明上（`BridgeChunked.chunked_bridge`、`BridgeHeaders.headers_bridge`、`BridgeReqLine.reqline_bridge`、`BridgeHost.validate_host_bridge`，见 `docs/nginx-bridge.md`）。请求体的 `client_max_body_size` 检查属于实现上限，不在模型里。`NgxHeaders.ngx_headers_refines` 对头部行做同样的事；头部缓冲区大小（`large_client_header_buffers`）和 `max_headers` 是实现上限。`NgxReqLine.ngx_reqline_refines` 对请求行做同样的事，比较对象是偏差文法 `NgxRL`；请求行长度（`client_header_buffer_size`）是实现上限。

## HAProxy 3.5.0 的精化

| 来源（haproxy v3.5.0） | 内容 | Rocq | 类别 |
| --- | --- | --- | --- |
| src/h1.c `h1_headers_to_hdr_list` `H1_MSG_RQURI` | target 接受 0x21–0x7E 中除 `#` 外的字节 | `HapReqLine.uri_ok`，`hap_target_bytes_needed`，`HapReq.hap_dev_target` | 偏差（不影响分帧） |
| 同上 `H1_MSG_RQBEFORE` / `RQMETH` / `RQMETH_SP` / `RQURI_SP` | 前导 CRLF/LF 空行，SP/HTAB 串分隔，行尾 CRLF 或 LF | `hap_profile`：`skip_leading_empty`、`lenient_request_line`、`bare_lf_start` | RFC 内选择 |
| 同上 `H1_MSG_HDR_*` | 字段名是 token，值是 VCHAR/obs-text/SP/HTAB，拒绝 obs-fold、CTL、裸 CR | `HapHeaders.hap_headers_refines`，`hap_profile` | RFC 内选择 |
| 同上，名字含 `_` | 丢弃该字段（`DEL_USCORE_HDR_NAM`） | `HapHeaders.index`（`has_us`） | RFC 允许的忽略 |
| src/h1.c `h1_parse_xfer_enc_header` 与 src/mux_h1.c `h1_handle_headers` | 只识别 `chunked`，其他元素记为其他 coding，随后回 422 | `HapHeaders.te_parse`，`HapReq.mux_ok`，`hap_te_elem_rejected` | 限制（初版模型漏了 422，记为偏差；在二进制上复现时发现） |
| src/http.c `http_parse_cont_len_header` | 单个值，拒绝前导零与重复 | `HapHeaders.cl_parse`，`HapReq.cl_value` | 限制 |
| src/h1.c Host 处理 | 只查禁用字节；相同的重复行被丢弃 | `HapHeaders.index`，`HapReq.hap_dev_host_value`、`hap_dev_host_dup` | 偏差 |
| 同上 `H1_MSG_LAST_LF` 的 URI 检查 | asterisk 只对已知的非 OPTIONS 方法拒绝；absolute-form 与 Host 必须一致；CONNECT 要求 `host:port` | `HapReq.uri_check`，`hap_dev_asterisk` | 偏差（asterisk）/ 限制（其余） |
| 全部代码 | HTTP/1.1 不要求 Host | `HapReq.hap_dev_host_missing` | 偏差 |
| src/h1_htx.c `h1_process_req_vsn` | 只认 `HTTP/1.0`、`HTTP/1.1` | `HapReq.vsn_ok` | 限制 |
| src/h1_htx.c `h1_postparse_req_hdrs` | CONNECT 不读内容 | `HapReq.connect_body_agrees` | RFC 内（RFC 9110 §9.3.6，`Spec.ReqBody`） |
| src/mux_h1.c `h1_handle_headers` | HTTP/1.0 的 GET/HEAD/DELETE 带内容回 413；websocket 升级缺 24 字节的 key 回 400 | `HapReq.mux_ok` | 限制 |
| include/haproxy/h1.h `h1_parse_chunk_size` / `h1_parse_chunk_ext` | chunk-size 小于 2^52；扩展严格按 RFC 9112 §7.1.1 | `HapChunked.ext_refines`，`hap_chunked_refines` | 实现上限 / RFC 内 |
| src/http_htx.c `http_trailers_to_htx` | 禁止影响分帧或路由的 trailer 名 | `HapChunked.forbidden_tlr` | 限制 |

`HapReq.hap_req_agree` 证明：HAProxy 与任何 profile 都接受时分帧相同。偏差与限制的见证都在 haproxy 3.5.0 二进制上复现过（untrusted 加固集合）。

逐条的 RFC 条款基线（RFC 9112、9110、9111 全部 BCP 14 句子及其状态）见 [`rfc-requirements.md`](rfc-requirements.md)。

## 已知近似（M1 有意为之，后续收紧）

1. ~~**request-target 与方法的搭配**~~：S1c 已补上。`Spec.target_ok` 把形式和方法绑定（CONNECT 只用且必须用 authority-form，asterisk-form 只配 OPTIONS），http/https 的 absolute-form 要求非空 host（RFC 9110 §4.2.1、§4.2.2），userinfo 由新决策点 `userinfo_ok` 决定（§4.2.4）。原文：四种形式已按 RFC 3986 展开（M3 收紧，原先是 `1*VCHAR`），但没有把形式和方法绑定（RFC 9112 §3.2.3、§3.2.4：authority-form 只用于 CONNECT，asterisk-form 只用于服务器级 OPTIONS）。这只影响接受与否，不影响分帧。 之后补上：CONNECT 请求没有内容（RFC 9110 §9.3.6 "A CONNECT request message does not have content"），`Spec.ReqBody` 让它的 Content-Length 和 Transfer-Encoding 不参与定帧，头部之后的字节都留给隧道或下一个请求（此前 CONNECT 按 CL/TE 读 body，HAProxy profile 线程发现了这个缺口）。验证线程 V2、V13 之后，CONNECT 的端口必须是 1–65535（`port_ok`），host 必须非空（`target_ok` 里的 `host_of`：空 host 不指向任何隧道目标）。
2. ~~**transfer-parameter** 省略了 quoted-string 分支~~：M3 已补上，`list_elems` 改为引号感知的切分（`Bytes.split_list`）。Content-Length 的 `cl_pieces` 仍按逗号直接切分，因为它的文法里没有引号；验证线程 V10 之后 `cl_elems` 去掉空元素（RFC 9110 §5.6.1.2），`5,` 读作只有一个值 5 的列表，与 `5, 5` 一样属于列表形式，由 `cl_duplicates` 决定接受与否。
3. ~~**obs-fold** 只允许替换为恰好一个 SP~~：S1b 已收紧。`F_obs_fold` 替换为 `S k` 个 SP，个数由接收方选。字段值因此只确定到「SP 串长度」为止；`SpRun.v` 证明语义读字段值的每一处（trim、NUL 替换、字段值文法、列表切分、TE/CL/Host 文法、coding 名、小写）都与 SP 串长度无关，`spec_complete`、`req_unique`、`stream_comparable` 相应改为在 `req_sim`（SP 串等价）下陈述。可执行层取一个 SP。
4. ~~**裸 CR** 只建模了「无效」这一支~~：S1a 已加 `bare_cr_*` 决策点，替换为 SP 的一支也在 profile 里。
5. ~~**Host 与 absolute-form 的关系**~~：S1c 已定义 `Spec.effective_authority`，absolute-form 带 authority 时以它为准，否则取唯一的 Host 值（`effective_authority_host`）。原文：Host 值的语法已检查（M3 收紧，原先只数行数）。RFC 9112 §3.2.2 要求 absolute-form 时以 target 的 authority 为准、忽略 Host，这是语义层，没有建模，不影响分帧。
6. ~~**实现自定义的上限**（请求行长度、头部大小等）没有建模~~：验证线程 V5 之后，`Allowed` 对任意输入都允许 413、414、431（上限由服务器自定，关系不能排除任何输入）。
7. **`ONeedMore`** 的活性只约束到头部：验证线程 V6 之后，头部收齐（`HeadEnded`：跳过开头的空行后，请求行加字段行直到空行，按最宽的读法切行）以后只有头部被最宽的请求 profile 接受（`HeadValid`：请求行、字段、target、Host、Connection、分帧字段都合法）才允许等待。`Wait.exec_wait_head` 证明可执行层满足这一条，`spec_sound` 照旧成立；`Ambiguity.wait_cl_zz_not_allowed`、`wait_host_ws_not_allowed` 证明验证报告的两个见证不再允许等待。之后又收紧到行内与 chunk 内容（`HeadDead`、`BodyDead`，`Dead.exec_wait_not_dead`）：未结束的请求行、字段名（到第一个冒号）、chunk-size 行已没有任何补全符合该行的文法（`Viable.viable`，按最宽 profile 判定）、chunk 数据后不是 CR 时都不许等，可执行层立即回 400（`Ambiguity.wait_tls_not_allowed`、`wait_pct_not_allowed`、`wait_ver_not_allowed`、`wait_name_sp_not_allowed`、`wait_chunk_zz_not_allowed`、`wait_chunk_ext_not_allowed`、`wait_chunk_nocr_not_allowed`）。响应方向的 `RNeedMore` 有同样的约束（`Response.RHeadEnded`/`RHeadValid`/`RHeadDead`/`RBodyDead`，`resp_wait_live`，见证在 `RWait.v`）。头部收齐之前的语义检查也有约束（`HeadEarlyBad`：严格读出的请求行与完整字段行已显示主版本不是 1、target 无效、第二个或无效 Host、Connection 含 CTL，`Early.exec_wait_not_early`）。仍是近似的部分：`HeadEarlyBad` 只认严格读法（不含 obs-fold、裸 CR）；只对裸 LF 读法有效的头部也允许等待。
8. **拒绝状态码**：`Allowed` 在没有严格合法延长时允许任意 4xx/5xx；S1c 又加了两支：头部带 Transfer-Encoding 且无 Content-Length 时可回 411（RFC 9112 §6.3），请求行无效时可回 301（§3.2）。验证线程 V5 之后又加了：目标 URI 的 host 为空时可回 400（`EmptyHost`，RFC 9112 §3.3、RFC 9110 §4.2.1，见 `Ambiguity.empty_host_reject_allowed`），方法不是 GET/HEAD 时可回 501（`UnimplementedMethod`，RFC 9110 §9.1），以及上面第 6 条的 413/414/431。之后 `Must400` 把 RFC 9112 要求恰好 400 的三种请求收紧为只能回 400（以及与输入无关的 413/414/431 和上面几支）：缺少、重复或无效的 Host（§3.2），请求带 Transfer-Encoding 但最后一个编码不是 chunked（§6.3），没有 Transfer-Encoding 且 Content-Length 无效（§6.3）。之后通用分支从「任意 4xx/5xx」收紧为 RFC 给出的状态码：400；请求行的主版本号不是 1 时 505（RFC 9110 §15.6.6，`UnsupportedVersion`，请求行到达即可，不必等头部收齐）；Transfer-Encoding 以 chunked 结尾但不只是 chunked 时 501（RFC 9112 §6.1，`UnknownCoding`）；另加两支：Expect 含 100-continue 以外的成员时 417（RFC 9110 §10.1.1，`ExpectOther`），还没有完整的严格请求时 408（RFC 9110 §15.5.9，超时不是字节的性质）。`Ambiguity.reject_403_not_allowed`：403 不再被允许。可执行层只用 400、501、505，`Main.exec_fuel_err` 证明 505、501 只出现在上述情形。仍然宽松的一面只剩与输入无关的 413/414/431。
9. ~~**响应方向**不在 M1 范围内（M5）~~：S2a 已加 `Response.v`。长度按 RFC 9112 §6.3 由请求方法和状态码决定（HEAD、1xx、204、304 无内容；CONNECT 的 2xx 与 101 之后是隧道），没有长度字段时读到连接关闭，关系带 `eof` 参数。S2b 加了响应 profile `RProfile`：`rp_base` 沿用请求侧在同一位置的行、字段节与分帧决策点，另加 `lenient_status_line`（RFC 9112 §4 的按空白切词）；响应里的 obs-fold 两种取值都是 RFC 内的（用户代理必须替换，代理可以丢弃整条响应，§5.2）。reason-phrase 去掉首尾空白后记录。S2c 加了 `Exchange`：任意多个临时响应（1xx，101 除外）后接一个最终响应，并证明可执行层可靠、完备，跨 profile 切分唯一（`exchange_unique`）。S3a 加了 `RStream.v`：客户端按未完成请求的顺序读交换（RFC 9112 §9.2），没有请求在等时的数据不当作响应（§9.2、§6.3），并证明跨 profile 的响应流前缀一致。
10. **代理**的持久连接规则和转发义务：S4a 已加 `H1Ser.v`。`fwd` 删去 Connection 及其列出的选项、Keep-Alive、Proxy-Connection、TE、Transfer-Encoding、Upgrade 和 Content-Length，按解码后的内容长度重新生成 Content-Length，丢弃 trailer，加 Via，版本改为 HTTP/1.1；`ser_ok` 不成立时代理不转发（自己回 400/502）。`no_smuggling_through_proxy` 证明转发后任何后端 profile 都恰好读出一个请求。S4b 加 `RSer.v`，处理响应方向：`rfwd` 同样删去逐跳字段、加 Via、按内容长度重新分帧（读到连接关闭为止的响应也改为 Content-Length 分帧），HEAD/304 保留上游的 Content-Length，1xx/204/CONNECT 2xx 不带；`no_response_splitting_through_proxy` 证明任何客户端 profile 从转发后的字节里读出同一状态码、原因短语和内容，并恰好停在响应末尾。S4c 加 `Proxy.v`：absolute-form 请求转发前用目标的 authority 替换 Host（RFC 9112 §3.2.2），`proxy_host_agrees` 证明任何后端读到的 Host 都等于目标的 authority，按 Host 路由和按目标路由的后端因此一致；Max-Forwards（RFC 9110 §7.6.2、§9.3.7）为 0 时不转发，否则减一，没有就不生成，`mf_chain_ends` 证明值为 n 的 TRACE/OPTIONS 最多经过 n 个代理。S4c 还加了 `Server.v`：服务器响应的生成规则（1xx、101/Upgrade、426、100-continue、205），`server_exchange_roundtrip` 证明合规服务器的响应序列被任何客户端 profile 原样读回。S4d 加 `Client.v`：客户端发送方规则与流水线（`pipeline_roundtrip`，读回时用到新证的 `persistent_sim`：持久连接的判断不受 SP 串影响），以及 `fwd_end_to_end`。同时把只涉及等待时机、重试、部署配置或应用语义的条目（Expect 的等待时长、TRACE 回显内容、防火墙后的 Via 处理、环路保护等）标为范围外，所以范围内条目数从 445 变为 425。S4e 加 `LastHop.v`：最后一跳把 absolute-form 转成 origin-form（OPTIONS 且路径为空时发 "*"），给 HTTP/1.0 客户端的响应加 Connection: close 并证明客户端随后视连接为关闭。S4 还剩：client 在目标没有 authority 时发空 Host、同名字段只能用于列表字段、Connection 选项的一般发送规则、隧道关闭、代理对 100-continue 的义务。101 时代理转发 Upgrade 已由 `LastHop.rfwd_up` 补上。
11. **完备性只在接受分支成立**：`Ambiguity.allowed_accept_iff` 证明接受分支上 `Allowed` 恰好是所有 profile 的并；拒绝与等待分支上 `Allowed` 严格更宽，原因就是第 7、8 条（第 7 条在头部收齐之后已收紧）。`Ambiguity.allowed_reject_not_complete` 给出拒绝分支的反例（上限类的 431 被允许，没有 profile 产生）。等待分支的反例需要运行 `spec`，记在 `docs/differential.md` 里作为抽取层证据。
12. ~~**字段值里的 CTL** 一律拒绝~~：S1a 已加 `ctl_fields`/`ctl_trailer`（保留 CTL）与 `nul_sp_*`（NUL 换成 SP）决策点。验证线程 V11 之后，Connection 的值里不保留 CTL（`conn_noctl`，`Req` 的前提）：RFC 9110 §5.5 只允许在「安全上下文」保留，Connection 决定连接是否持久，不是安全上下文。Content-Length、Transfer-Encoding、Host 的文法本来就排除 CTL。HTTP/1.0 带 Transfer-Encoding（V12）的两种读法都必须关闭连接，`Spec.te_http10_closes` 证明任何 profile 接受时都关闭。
13. **响应接收者的角色**（验证线程 V7、V4）：`RAllowed` 带角色参数 `rrole`（用户代理或代理）。拒绝与等待以该角色必须接受的下限 `rfloor` 为准：用户代理必须展开 obs-fold（RFC 9112 §5.2），代理必须去掉字段名与冒号之间的空白后转发（§5.1，新决策点 `ws_colon`，请求侧仍必须 400，所以请求的接受上界是 `lenient_req`）。`spec_resp_sound` 要求解析器至少接受该下限；`RRole.v` 证明 `rstrict` 对两种角色都不合规。

## 抽取说明（M2）

测试和差分用的 OCaml 抽取把 `nat` 映射为 zarith 的 `Z.t`，加减乘比较映射到 `Z` 运算（`extraction/Extract.v`）。因此 Content-Length 与 chunk-size 不会在抽取层溢出；M1 的 `int` 抽取会把超大 chunk-size 回绕成小数。这些映射是可信基的一部分，Rocq 证明不依赖它们。

11. **条件请求**（RFC 9110 §5.6.7、§13）：S4b-1 加 `Conditional.v`。HTTP-date 三种格式都接受，rfc850 的两位年份按 50 年规则解析；实体标签列表单独解析，不复用通用的列表拆分（那个按 quoted-string 处理反斜杠转义，而 opaque-tag 里的反斜杠是普通字符）；前置条件按 §13.2.2 的顺序求值，If-Match 用强比较、If-None-Match 用弱比较。仍待做：发送方生成 IMF-fixdate、源服务器生成 ETag/Last-Modified 的规则（§8.8）、客户端的 If-Range 生成规则，以及资源不支持 Range 时忽略 If-Range。

12. **Range 请求**（RFC 9110 §14、§15.3.7）：S4b-2 加 `Range.v`。仍待做：multipart/byteranges 的生成、客户端合并多个 206（§15.3.7.3）、接收方拒绝重组无效 Content-Range。

13. **缓存**（RFC 9111）：S4b-3 加 `Cache.v`。缓存自身的选择放在 `cache_cfg`（共享或私有、有无时钟、是否断网、是否按扩展提供陈旧响应、启发式寿命、是否支持 Range）。原先的有意收紧（带参数的 no-cache 与 private 按无参数处理，日期按大小写敏感解析）已改为 `cache_cfg` 的选项，见第 17 条。S4b-3b 加 `CacheMore.v`，补上多份存储响应的选择、验证请求、缓存内的条件请求、304 与 HEAD 的更新、不完整响应、指令发送语法和代理透传。不合并多个部分响应已由 `Client206.combine` 补上；must-understand 见第 17 条。

14. **生成侧规则**（RFC 9110 §5.6.7、§6.6.1、§8.8、§13.1.5、§14.3–§14.5、§15.3.7、§15.4.5）：S4b-4 加 `Origin.v`。206 的头部去掉 200 的 Content-Length，由分帧按 206 自身内容的长度重新生成。客户端读取各段的 Content-Range、合并多个 206、生成多个范围的顺序与合并由 S4b-5 的 `Client206.v`、`Sender.v` 补上；把 multipart 正文按 boundary 切成各段属于 MIME（RFC 2046），不在本模型内。

15. **收尾**（RFC 9110 §4.2.3、§5.3、§7.6.1、§9.3.6、§10.1.1、§14.2、§15.3.7.3；RFC 9112 §3.2）：S4b-5 加 `Sender.v`、`Client206.v`。至此 RFC 9112、9110、9111 中范围内的条目没有待做；剩下的 6 条「有意近似」由第 17 条改为与 RFC 一致。

16. **发送方规则补全**（验证线程审计之后）：`SenderRules.v` 补上审计指出的 15 条。客户端不支持持久连接时每个请求带 close（`client_nonpersistent_close`），发出或收到 close、收到不带 keep-alive 的 HTTP/1.0 响应后不再发请求（`client_may_send`）；服务器端 `serve` 按顺序回答一条连接上的请求，不支持持久连接或决定关闭时最终响应带 close，带 close 的响应之后不再处理任何请求（`serve_nothing_after_close`）；request-target 直连源服务器用 origin-form（证明符合文法），经代理用 absolute-form（`request_target`）；列表不生成空元素（`join_list_elems`），quoted-pair 只用于必须转义的字符（`escape_minimal`、`escape_roundtrip`），Host 放第一个且不改变任何字段的值（`host_first_values`），没有内容且方法不预期内容时不发 Content-Length（`ua_cl`）。

17. **去掉 6 条有意近似**：
    - RFC 9112 §7.2 压缩编码（compress、x-compress、deflate、gzip、x-gzip）带参数：新决策点 `comp_params`（`Spec.comp_param`），为 false 时按错误处理（400），为 true 时照常接受；
    - §6.3 无效 Content-Length 的请求：并入第 8 条的 `Must400`，只能回 400（`Main.must400_status`）；
    - RFC 9111 的缓存选择放进 `cache_cfg`，都是 RFC 允许的取值：
      - `k_qualified`：用不用 no-cache 与 private 的限定形式。用的话，限定的 no-cache 不再强制验证，但提供时去掉列出的字段（`no_cache_fields_not_served`）；共享缓存遇到限定的 private 可以存储，但不存列出的字段（`stored_fields`、`private_fields_not_stored`）。
      - `k_date_ci`：日期是否不区分大小写匹配（`cache_date`、`date_case_insensitive`）。
      - `k_mu`：是否实现 must-understand，以及理解哪些状态码。实现且理解该状态码时忽略响应的 no-store（`mu_ignores_no_store`）；不理解时不存储（`mu_unknown_status_not_stored`）；不实现时 must-understand 是未知指令，no-store 照常生效（`no_store_without_mu`）。
