# PC 实现符合性报告（自动生成）

<!-- 由 scripts/pc-report.py 从 implementations/*/pc-source/impl.json、docs/pc-compositions.json、docs/pc-evidence.tsv 与源码对应表生成；不要手改，改源文件后重新生成。 -->

本报告只读取证据等级，不设定证据等级。每条结论都可以追溯到证据表的行号、定理名、源码版本或显式前提。方法见 [`pc-method.md`](pc-method.md)。

## HAProxy 3.5.0

- 角色：back end (hop 2 of the chain profile)；语言：C；描述文件：`implementations/haproxy/pc-source/impl.json`
- 源码：https://github.com/haproxy/haproxy，`v3.5.0`，提交 `cf7df90c5e5f6e0629cfe1626be938c5739a8385`；获取：`git clone --depth 1 --branch v3.5.0 https://github.com/haproxy/haproxy`；源码树变量 `HAPROXY_SRC`
- 构建：the tag the VST extraction pins (implementations/haproxy/scripts/upstream.sha256, upstream_h1.sha256); the audit reads the source, it does not build it
- 配置：C-H1..C-H4: mode http on a plain TCP bind, no ssl, proxy-protocol or h2/QUIC, option disable-h2-upgrade, http-hardening untrusted, no http-request rules, tune.bufsize, tune.maxrewrite and tune.http.maxhdr fixed（H15）
- 输入域：every write received is one a strict sender writes (alone only: discharged next to nginx)（H13）
- 运行环境：HAProxy never gave up on a full buffer (h_gave = false; hfull is a parameter)（H10）
- 源码可信性：extraction and goto removal of the parser agree with the source (difftest)（H9）
- 模型链：实现侧 `PCHapImpl.IStepH` → 连接模型 `PCHap.HBStep` → Profile `PCComp.BStep`；证据 `PCHapImpl.hap_stage_evidence`，Profile 符合性 `PCHapImpl.hap_stage_profile`，非空见证 `PCHapImpl.ihap_witness_chunk`

### 结论 `H11`：conditional

the C program conforms to the back-end profile（C -> BStep）。依赖的 33 行：

| 类别 | 行数 | 行 |
| --- | --- | --- |
| 机器证明 | 17 | G1 G3 H1 H12m H16 H2 H3 H5m H6m H7m H8a H8b H8c H8d H8e H8h2 H8i |
| 人工审查 | 5 | H5 H6 H7 H8 H8f |
| 经验检查 | 1 | H9 |
| 前提 | 7 | H10 H13 H14a H14b H15 H8h3 H8j |
| open | 3 | H12 H8g H8h1 |
| 合计 | 33 | |

**适用条件（前提）：**

- `H10`（haproxy，run condition）（docs/pc.md#pc-f03）：Env ⇒ h_gave = false: HAProxy never gave up on a full buffer; that tune.bufsize ensures it is a manual assumption (hfull is a parameter)
- `H13`（haproxy，received writes）（docs/pc.md#pc-f05）：PC-F05: Env ⇒ Forall qw_ok (h_ws (pi i)): every write HAProxy received is one a strict sender writes (the first half of DomH); needed when HAProxy stands alone
- `H14a`（haproxy 3.5.0，observation choice）（docs/pc-haproxy-audit.md#pc95）：PC95, PC-F20 commit point: HBStep and IStepH commit a request at the end of its message (HAcc, IDone), while haproxy 3.5.0 hands the header section to a new stream (h1s_new_sc, stream_new) before the body and streams the body. Condition: the theorem reads a request only when it is complete; a body error after the header section is HRej with no request read, although the stream had started. Depends on nothing proved; for P3/PES review
- `H14b`（haproxy 3.5.0，observation choice）（docs/pc-haproxy-audit.md#pc95）：PC95, PC-F20 resource refusals observed as close: a request beyond tune.http.maxhdr header lines is refused by the C program (h1_parse_msg_hdrs) but accepted by hap_req, so only HClose matches it (BClose, not BRead); a request larger than the buffer is HGive/IGive, observed as a close with the requests so far. Condition: the theorem does not tell these refusals from a close. Depends on H10 and H15 (the limits are configuration); for P3/PES review
- `H15`（haproxy，configuration）（docs/pc-haproxy-audit.md#pc91）：PC91, PC98: mode http on a plain TCP bind with no ssl, proxy-protocol or h2/QUIC; option disable-h2-upgrade (otherwise an HTTP/2 preface switches the connection to the h2 mux, outside HBStep); http-hardening untrusted (HTTP_HRD_UNTRUSTED_DEFAULT, the profile of HapReq); no http-request rules, no accept-unsafe-violations-in-http-request; tune.bufsize and tune.maxrewrite fixed (hfull, H10)
- `H8h3`（haproxy 3.5.0，callee）（docs/pc-haproxy-audit.md#pc-f21）：PC-F21: a call of a HAProxy stage function (h1_parse_msg_hdrs, h1_parse_msg_data, h1_parse_msg_chunks, h1_parse_msg_tlrs) that does not return produces no observable step for the request it is parsing: nothing is committed, forwarded or answered before it returns, so the run is one that stops (H8h2). Not proved for the C program; general termination of HAProxy is outside the research scope
- `H8j`（haproxy 3.5.0，callee）（docs/pc-haproxy-audit.md#pc107）：PC-F18 manual bridge: h1_process_demux (src/mux_h1.c) runs as PCHapImpl.IStepH: h1m->state is the phase, a stage call that consumes is ICall and b_del removes exactly the consumed bytes, the header stage (h1_parse_msg_hdrs) parses from the start of ibuf and consumes nothing until the section is complete, the end of the message is IDone, a parse error IErr, giving up on a full buffer IGive with hfull read on the request so far. Read from the source map, not proved

**开放义务：**

- `H12`（haproxy 3.5.0，C -> HBStep）：PC37 EnvBack: the implementation environment is closed backwards along C steps; PC98: the conditions and their sources are listed (docs/pc-haproxy-audit.md#pc98); that the C program stays inside them is not shown
- `H8g`（haproxy 3.5.0，callee）：PC96: h1_parse_msg_data, h1_parse_full_contig_chunks, h1_parse_msg_chunks, h1_skip_chunk_crlf and the outer loop of h1_parse_chunk_size (realign with b_slow_realign_ofs on wrap) compose the proved pieces into HapChunked's body reader; not proved; the README notes a position computed without wrap in h1_skip_chunk_crlf
- `H8h1`（haproxy 3.5.0，callee）：PC96, PC-F20: http_parse_cont_len_header on an empty value (len = 0) returns what HapHeaders.cl_parse gives (functional correctness only); not proved

**人工信任边界（人工审查与经验检查）：**

- `H5`（haproxy 3.5.0，C -> HBStep）（docs/pc-haproxy-audit.md#pc93）：PC33 InitCorr: a new stream projects to hinit; PC93: reviewed against haproxy 3.5.0 (implementations/haproxy/pc-source/source-map.tsv), config C-H2 (no h2 upgrade, no ssl, no proxy-protocol)
- `H6`（haproxy 3.5.0，C -> HBStep）（docs/pc-haproxy-audit.md#pc94）：PC34 InternalPres: scheduler, task and buffer-management steps leave the projection unchanged; PC94: reviewed against haproxy 3.5.0; the bytes moved from ibuf into the stream's HTX stay in h_buf until the request ends (FF)
- `H7`（haproxy 3.5.0，C -> HBStep）（docs/pc-haproxy-audit.md#pc95）：PC35 ObsStepSim: rcv_buf, h1_parse_msg_hdrs and the stream close are HBStep steps; PC95: reviewed against haproxy 3.5.0; the stream starts after the header section, HAcc commits at the end of the message (H14a)
- `H8`（haproxy 3.5.0，callee）（docs/pc.md#pc-f01）：PC96, PC106: the C parser is contained in graph HapReq.hap_req: the composition of H8a-H8j (five function contracts proved, one by reading; the staged composition proved on the model of the calls (H8i), the C loop being that model is a manual bridge (H8j); the body functions and the empty Content-Length value open; termination outside the claim (H8h2 the general theorem, H8h3 the premise that a C call that does not return makes no observable step))
- `H8f`（haproxy 3.5.0，callee）（docs/pc-haproxy-audit.md#pc96）：PC96: h1_process_req_vsn and h1_postparse_req_hdrs (src/h1_htx.c: only HTTP/1.0 and 1.1, CONNECT without body, the CL/TE decision) and the three checks of h1_handle_headers (HapReq.mux_ok) are what HapReq.hap_req does after the header section; transcribed by hand, the hap_dev witnesses were run on haproxy 3.5.0
- `H9`（haproxy 3.5.0，source）（implementations/haproxy/scripts/difftest）：extraction and goto removal of the parser agree with the source

**机器证明：**

- `G1`（closed）：`PCEvid.evidence_sufficient` `PCEvid.evidence_to_profile` `PCEvid.evidence_reach`
- `G3`（closed）：`PCEvid.evidence_contract` `PCCore.contract_sim` `PCCore.contract_crash`
- `H1`（closed）：`PCHap.hap_backend_conforms`
- `H12m`（closed）：`PCHapImpl.istep_envback`
- `H16`（closed）：`PCHapImpl.hap_stage_evidence` `PCHapImpl.hap_stage_profile` `PCHapImpl.hap_stage_conn` `PCHapImpl.hap_stage_evidence_gave` `PCHapImpl.igave_envback`
- `H2`（closed）：`PCEvidHap.hap_impl_profile`
- `H3`（closed）：`PCEvidHap.hap_contract_profile` `PCEvidHap.hbstepg_graph`
- `H5m`（closed）：`PCHapImpl.istep_init`
- `H6m`（closed）：`PCHapImpl.istep_internal`
- `H7m`（closed）：`PCHapImpl.istep_obs`
- `H8a`（hap:main）：`Verif_line.body_line` `Bridge.c_line_ok` `Bridge.c_line_complete`
- `H8b`（hap:main）：`Verif_hex2i.body_hex2i` `SameAsOriginal.same_hex2i`
- `H8c`（hap:main）：`Verif_ext.body_ext`
- `H8d`（hap:main）：`Verif_clen.body_clen`
- `H8e`（hap:h1）：`H1Main.body_ok` `H1Run.rq_hdrs_ok`
- `H8h2`（closed）：`PCCore.conforms_stop` `PCCore.conforms_diverge`
- `H8i`（closed）：`PCHapStage.stage_graph` `PCHapStage.sinv_go` `PCHapStage.stage_fin` `PCHapStage.stage_err` `PCHapStage.stage_wait` `PCHapStage.kcall_go` `PCHapStage.hap_req_head` `PCHapStage.lres_step`

**源码对应：** `implementations/haproxy/pc-source`，38 行源码（4 行 open），对到 `HBStep` 的构造子与 `HInitP`；审计文档 [`pc-haproxy-audit.md`](pc-haproxy-audit.md)；连接层行 H5 H6 H7 H12 不是机器证明。

## nginx 1.31.10

- 角色：front end (hop 1 of the chain profile)；语言：C；描述文件：`implementations/nginx/pc-source/impl.json`
- 源码：https://github.com/nginx/nginx，`release-1.31.10`，提交 `6c42faed5ed3b296074dfe59dea3d9312118702f`；获取：`implementations/nginx/tools/nginx-src.sh`；源码树变量 `NGINX_SRC`
- 构建：the CI's configure line: --with-http_ssl_module --with-http_v2_module --with-http_v3_module --without-http_rewrite_module --without-http_gzip_module, no --with-debug; the audited path does not depend on the ssl, v2 or v3 modules while the listener enables none of them
- 配置：C2: the listener has no ssl, http2, quic or proxy_protocol; proxy_request_buffering on; the Host value non-empty and body parts concatenate (Hh, Hp)（N11）
- 输入域：every committed request is Fwdable (chosen by the client); a connection receives at most MAXOFF - 9 bytes in total（N10 N15）
- 运行环境：every forward reaches the upstream whole (upstream failure is outside the theorem)（N18）
- 源码可信性：hand copies of nginx functions agree with the source (difftest)（N9）
- 模型链：实现侧 `PCNgxConn.IStep` → 连接模型 `PCNginxComp.CNStep` → Profile `PCComp.NStep`；证据 `PCNgxConn.ngx_conn_evidence`，Profile 符合性 `PCNgxConn.ngx_conn_profile`，非空见证 `PCNgxConnRun.conn_witness`

### 结论 `N12`：conditional

the C program conforms to the front-end profile（C -> NStep）。依赖的 42 行：

| 类别 | 行数 | 行 |
| --- | --- | --- |
| 机器证明 | 21 | G1 G3 N1 N13m N14 N2 N3 N5m N6m N7m N8 N8a N8b N8c N8d N8e N8f N8g N8l N8m N8p |
| 人工审查 | 9 | N5 N6 N7 N8h N8o1 N8o2 N8o3 N8o4 N8o5 |
| 经验检查 | 1 | N9 |
| 前提 | 9 | N10 N11 N15 N16 N17 N18 N8i N8j N8k |
| open | 2 | N13 N8n |
| 合计 | 42 | |

**适用条件（前提）：**

- `N10`（nginx，input domain）（docs/pc.md#pc-f03）：Env ⇒ AllFwdableN: every committed request is Fwdable (chosen by the client)
- `N11`（nginx，configuration）（docs/pc.md#pc-f03）：Hh (Host value non-empty), Hp (body parts concatenate), D.lim, proxy_request_buffering on
- `N15`（nginx，input domain）（docs/pc.md#pc78）：PC78, PC-F16: a connection receives at most MAXOFF - 9 bytes in total (length of n_in, every byte recv() returned since the connection opened, over all keep-alive requests; the chunked parser's off_t bound), part of PCNgxConn.Env
- `N16`（nginx，observation choice）（docs/pc.md#pc-f17）：PC-F17: lab maps ELimit to Some NClose: a connection that ends at a resource limit (header buffers exhausted) is observed as the ordinary close of CNStep. limit_close_state and close_state prove the successor state is the one NLClose gives; they do not prove that ending at a limit and closing are the same protocol behaviour. Whether this observation is adequate for the chain profile is decided with P3, not here
- `N17`（nginx 1.31.x，observation choice）（docs/pc-nginx-audit.md#pc85）：PC85, FA-FD: four refusals of nginx 1.31.10 have no IStep refusal: parse_complex_uri failing (400), more than max_headers header lines (494), a header handler failing before the end of the header (400 at that line, IStep refuses only at the end), client_max_body_size exceeded (413). Each ends the connection, so SClose matches it, observed as NClose instead of NMid; nothing is forwarded in any of them. The theorem therefore does not tell a refusal from a close for these four
- `N18`（nginx，upstream environment）（docs/pc-nginx-audit.md#pc87）：PC87, FF: every forward reaches the upstream whole (T10). When ngx_http_upstream_init or ngx_http_upstream_send_request fails, nginx 1.31.10 answers 502 or 504 and keeps the client connection, but no request was forwarded: no IStep step matches that (EAcc would claim a forward, SClose ends the connection the C program keeps). Runs with an upstream failure are outside the theorem
- `N8i`（nginx 1.31.x，callee）（docs/impl-refinement.md）：HandR ⊆ graph t_handle: the header handlers (Connection type computed by the C model, dispatch by name and other handlers read from the source; IR08)
- `N8j`（nginx 1.31.x，callee）（docs/impl-refinement.md）：TgtR ⊆ graph t_target: the target bytes as read (the forwarded part is ImplTarget.c_uri_bridge; IR08)
- `N8k`（nginx 1.31.x，callee）（docs/impl-refinement.md）：CloseR ⊆ graph t_close: the keep-alive decision (IR08)

**开放义务：**

- `N13`（nginx 1.31.x，C -> IStep）：PC78: the environment of the C program is PCNgxConn.Env (every committed request Fwdable, at most MAXOFF - 9 bytes received in total over the connection) on the IStep state it corresponds to; PC87: the sources of the conditions are listed (docs/pc-nginx-audit.md#pc87): AllFwdableN is the client's, the byte bound is stronger than the per-chunk check of ngx_http_parse_chunked, and an upstream that fails is outside (N18); that the C program stays inside Env is not shown
- `N8n`（nginx 1.31.x，callee）：PC57, PC67: NGX_AGAIN on a full buffer that cannot grow (large_client_header_buffers): nginx answers 414/494 and closes, while c_req waits on the same stream (caller_classify); limit_abs_close holds only under LimitAsClose, an abstraction P3 has to fix, and limit_not_reject shows a refusal cannot be matched; for the Profile branch; at the connection level the implementation's limit close ends in NLClose's successor (PCNgxConn.close_state, PC-F14), but which observation the limit has is P3's

**人工信任边界（人工审查与经验检查）：**

- `N5`（nginx 1.31.x，C -> IStep）（docs/pc-nginx-audit.md#pc83）：PC74: ngx_http_init_connection and the first ngx_http_wait_request_handler give PCNgxConn.IInit (empty buffer, request-line caller at its start); PC83: reviewed against nginx 1.31.10 (implementations/nginx/pc-source/source-map.tsv S01 S02), under config C2 (no ssl, http2, quic or proxy_protocol on the listener)
- `N6`（nginx 1.31.x，C -> IStep）（docs/pc-nginx-audit.md#pc84）：PC75: every C step other than recv, the decisions and close is an IStep internal step (a parser call that waits, ngx_http_alloc_large_header_buffer, a body filter take or buffer reuse, a phase hand-over) or leaves the IStep state unchanged (event loop, timers, allocation); PC84: reviewed against nginx 1.31.10 (source-map.tsv, rows with audit N6); Expect: 100-continue writes to the client and is silent here (FE)
- `N7`（nginx 1.31.x，C -> IStep）（docs/pc-nginx-audit.md#pc85）：PC77: recv, the refusals (ngx_http_finalize_request with an error), the forward (ngx_http_proxy_create_request) and the closes of nginx are the labelled IStep steps; IStep reads Host, method and target at the decision on the whole buffer (the C code at the end of the line); PC85: reviewed against nginx 1.31.10 (source-map.tsv, rows with audit N7); four refusals of the C program have no IStep refusal and are matched by SClose (N17)
- `N8h`（nginx 1.31.x，callee）（docs/ex.md）：a VST function contract read as a relation on executions: done by execution only for the request line (N8c); for the others it is a reading of partial correctness
- `N8o1`（nginx 1.31.x，callee）（docs/pc.md#pc-f12）：PC-F12 request line: ngx_http_process_request_line ends in NGX_OK, NGX_AGAIN with room (CWaitLine'), NGX_AGAIN on a full buffer (CLimitLine') or an error code (CRejLine'); that the C loop has no other exit is a reading of the source
- `N8o2`（nginx 1.31.x，callee）（docs/pc.md#pc-f12）：PC-F12 Host: after NGX_OK, ngx_http_validate_host either accepts (the header stage, or HTTP/0.9: CAcc09') or refuses (CRejHost'); a reading of the source
- `N8o3`（nginx 1.31.x，callee）（docs/pc.md#pc-f12）：PC-F12 header loop: each ngx_http_parse_header_line call ends a line with its fields (HLine), ends the header (OHDone), waits (CWaitHdr'/CLimitHdr') or refuses (CRejHdr'); a line ended without the four field offsets has no HStep and no CallerDec2 case (hcaller refuses it); that the parser always sets them on NGX_OK is a reading
- `N8o4`（nginx 1.31.x，callee）（docs/pc.md#pc-f12）：PC-F12 handlers and ngx_http_process_request_header: a handler refuses (CRejHand') or all pass, then process_request_header returns NGX_OK or not (CRejPrh'); a reading of the source
- `N8o5`（nginx 1.31.x，callee）（docs/pc.md#pc-f12）：PC-F12 body: no body, Content-Length (wait: CWaitLen; done: BALength) or chunked (kcall ends OK, AGAIN, done or OInval: kcall_rc proves the codes); that the filters take no other exit, and that no caller-side limit applies to the body, is a reading
- `N9`（nginx 1.31.x，source）（implementations/nginx/difftest）：hand copies of nginx functions agree with the source

**机器证明：**

- `G1`（closed）：`PCEvid.evidence_sufficient` `PCEvid.evidence_to_profile` `PCEvid.evidence_reach`
- `G3`（closed）：`PCEvid.evidence_contract` `PCCore.contract_sim` `PCCore.contract_crash`
- `N1`（closed）：`PCNginxComp.nginx_comp_conforms`
- `N13m`（closed）：`PCNgxConn.conn_envback`
- `N14`（closed）：`PCNgxConn.ngx_conn_evidence` `PCNgxConn.ngx_conn_profile`
- `N2`（closed）：`PCEvidNginx.ngx_impl_profile`
- `N3`（closed）：`PCEvidNginx.ngx_contract_profile` `PCEvidNginx.cnstepg_graph`
- `N5m`（closed）：`PCNgxConn.conn_init`
- `N6m`（closed）：`PCNgxConn.conn_internal`
- `N7m`（closed）：`PCNgxConn.conn_obs` `PCNgxConn.close_state`
- `N8`（closed）：`PCNgxDecide.idec_graph` `PCNgxDecide.ngx_idec_profile` `CallerHandoff.unified_c_req` `CallerCompose.line_c_req` `PCNgxCover.idecx_graph` `PCNgxCover.caller_graph` `PCNgxCover.ngx_caller_profile` `PCNgxFinal.idecy_graph` `PCNgxFinal.ngx_caller_profile2`
- `N8a`（unit:ngx_http_parse_request_line-proof-1.31.10）：`Verif_request_line.body_ngx_http_parse_request_line`
- `N8b`（unit:ngx_http_process_request_line-proof）：`Verif_process_line_proj.run_proj` `Verif_process_line_proj.run_headers_stream`
- `N8c`（e2e）：`ExE2E.nginx_c_exec_rl_ret`
- `N8d`（unit:ngx_http_validate_host-proof）：`Verif_host.body_ngx_http_validate_host`
- `N8e`（unit:ngx_http_process_request_headers-proof）：`Verif_prh.body_ngx_http_process_request_headers` `PrhHand.headers_entry` `PrhHand.headers_exit`
- `N8f`（unit:ngx_http_process_request_header-proof）：`Verif_prh_header.body_ngx_http_process_request_header`
- `N8g`（unit:ngx_http_request_body_chunked_filter-proof）：`RbHand.kcalls_proj`
- `N8l`（closed）：`PCNgxFinal.kcall_rc` `PCNgxFinal.crejbody_vacuous` `PCNgxFinal.kloope_step` `PCNgxFinal.body_err` `PCNgxFinal.chunked_err_at` `PCNgxFinal.idecy_graph`
- `N8m`（closed）：`PCNgxFinal.caller_cover2` `PCNgxFinal.caller_classify` `PCNgxFinal.caller_unproved` `PCNgxFinal.wait_line_more` `PCNgxFinal.wait_hdr_more` `PCNgxFinal.wait_len_more` `PCNgxFinal.wait_sim` `PCNgxCover.header_caller_err` `PCNgxCover.lh_split`
- `N8p`（closed）：`PCNgxConn.conn_internal`

**源码对应：** `implementations/nginx/pc-source`，40 行源码（4 行 open），对到 `IStep` 的构造子与 `IInit`；审计文档 [`pc-nginx-audit.md`](pc-nginx-audit.md)；连接层行 N5 N6 N7 N13 不是机器证明。

## 组合 nginx+haproxy

- 组成：nginx 1.31.10、HAProxy 3.5.0
- Profile `PCChain.JStepL`；组合定理 `PCNgxHapStage.nh_stage_profile_dis`；非空见证 `PCNgxHapStageRun.nh_stage_witness`
- 组合中消去的单独运行前提：H13（由 P0 P4 的 discharges 列给出）

### 结论 `P3`：conditional

依赖的 75 行：

| 类别 | 行数 | 行 |
| --- | --- | --- |
| 机器证明 | 39 | G1 G2 G3 H1 H12m H16 H2 H3 H5m H6m H7m H8a H8b H8c H8d H8e H8h2 H8i N1 N13m N14 N2 N3 N5m N6m N7m N8 N8a N8b N8c N8d N8e N8f N8g N8l N8m N8p P0 P1 |
| 人工审查 | 14 | H5 H6 H7 H8 H8f N5 N6 N7 N8h N8o1 N8o2 N8o3 N8o4 N8o5 |
| 经验检查 | 2 | H9 N9 |
| 前提 | 15 | H10 H14a H14b H15 H8h3 H8j N10 N11 N15 N16 N17 N18 N8i N8j N8k |
| open | 5 | H12 H8g H8h1 N13 N8n |
| 合计 | 75 | |

**适用条件（前提）：**

- `H10`（haproxy，run condition）（docs/pc.md#pc-f03）：Env ⇒ h_gave = false: HAProxy never gave up on a full buffer; that tune.bufsize ensures it is a manual assumption (hfull is a parameter)
- `H14a`（haproxy 3.5.0，observation choice）（docs/pc-haproxy-audit.md#pc95）：PC95, PC-F20 commit point: HBStep and IStepH commit a request at the end of its message (HAcc, IDone), while haproxy 3.5.0 hands the header section to a new stream (h1s_new_sc, stream_new) before the body and streams the body. Condition: the theorem reads a request only when it is complete; a body error after the header section is HRej with no request read, although the stream had started. Depends on nothing proved; for P3/PES review
- `H14b`（haproxy 3.5.0，observation choice）（docs/pc-haproxy-audit.md#pc95）：PC95, PC-F20 resource refusals observed as close: a request beyond tune.http.maxhdr header lines is refused by the C program (h1_parse_msg_hdrs) but accepted by hap_req, so only HClose matches it (BClose, not BRead); a request larger than the buffer is HGive/IGive, observed as a close with the requests so far. Condition: the theorem does not tell these refusals from a close. Depends on H10 and H15 (the limits are configuration); for P3/PES review
- `H15`（haproxy，configuration）（docs/pc-haproxy-audit.md#pc91）：PC91, PC98: mode http on a plain TCP bind with no ssl, proxy-protocol or h2/QUIC; option disable-h2-upgrade (otherwise an HTTP/2 preface switches the connection to the h2 mux, outside HBStep); http-hardening untrusted (HTTP_HRD_UNTRUSTED_DEFAULT, the profile of HapReq); no http-request rules, no accept-unsafe-violations-in-http-request; tune.bufsize and tune.maxrewrite fixed (hfull, H10)
- `H8h3`（haproxy 3.5.0，callee）（docs/pc-haproxy-audit.md#pc-f21）：PC-F21: a call of a HAProxy stage function (h1_parse_msg_hdrs, h1_parse_msg_data, h1_parse_msg_chunks, h1_parse_msg_tlrs) that does not return produces no observable step for the request it is parsing: nothing is committed, forwarded or answered before it returns, so the run is one that stops (H8h2). Not proved for the C program; general termination of HAProxy is outside the research scope
- `H8j`（haproxy 3.5.0，callee）（docs/pc-haproxy-audit.md#pc107）：PC-F18 manual bridge: h1_process_demux (src/mux_h1.c) runs as PCHapImpl.IStepH: h1m->state is the phase, a stage call that consumes is ICall and b_del removes exactly the consumed bytes, the header stage (h1_parse_msg_hdrs) parses from the start of ibuf and consumes nothing until the section is complete, the end of the message is IDone, a parse error IErr, giving up on a full buffer IGive with hfull read on the request so far. Read from the source map, not proved
- `N10`（nginx，input domain）（docs/pc.md#pc-f03）：Env ⇒ AllFwdableN: every committed request is Fwdable (chosen by the client)
- `N11`（nginx，configuration）（docs/pc.md#pc-f03）：Hh (Host value non-empty), Hp (body parts concatenate), D.lim, proxy_request_buffering on
- `N15`（nginx，input domain）（docs/pc.md#pc78）：PC78, PC-F16: a connection receives at most MAXOFF - 9 bytes in total (length of n_in, every byte recv() returned since the connection opened, over all keep-alive requests; the chunked parser's off_t bound), part of PCNgxConn.Env
- `N16`（nginx，observation choice）（docs/pc.md#pc-f17）：PC-F17: lab maps ELimit to Some NClose: a connection that ends at a resource limit (header buffers exhausted) is observed as the ordinary close of CNStep. limit_close_state and close_state prove the successor state is the one NLClose gives; they do not prove that ending at a limit and closing are the same protocol behaviour. Whether this observation is adequate for the chain profile is decided with P3, not here
- `N17`（nginx 1.31.x，observation choice）（docs/pc-nginx-audit.md#pc85）：PC85, FA-FD: four refusals of nginx 1.31.10 have no IStep refusal: parse_complex_uri failing (400), more than max_headers header lines (494), a header handler failing before the end of the header (400 at that line, IStep refuses only at the end), client_max_body_size exceeded (413). Each ends the connection, so SClose matches it, observed as NClose instead of NMid; nothing is forwarded in any of them. The theorem therefore does not tell a refusal from a close for these four
- `N18`（nginx，upstream environment）（docs/pc-nginx-audit.md#pc87）：PC87, FF: every forward reaches the upstream whole (T10). When ngx_http_upstream_init or ngx_http_upstream_send_request fails, nginx 1.31.10 answers 502 or 504 and keeps the client connection, but no request was forwarded: no IStep step matches that (EAcc would claim a forward, SClose ends the connection the C program keeps). Runs with an upstream failure are outside the theorem
- `N8i`（nginx 1.31.x，callee）（docs/impl-refinement.md）：HandR ⊆ graph t_handle: the header handlers (Connection type computed by the C model, dispatch by name and other handlers read from the source; IR08)
- `N8j`（nginx 1.31.x，callee）（docs/impl-refinement.md）：TgtR ⊆ graph t_target: the target bytes as read (the forwarded part is ImplTarget.c_uri_bridge; IR08)
- `N8k`（nginx 1.31.x，callee）（docs/impl-refinement.md）：CloseR ⊆ graph t_close: the keep-alive decision (IR08)

**开放义务：**

- `H12`（haproxy 3.5.0，C -> HBStep）：PC37 EnvBack: the implementation environment is closed backwards along C steps; PC98: the conditions and their sources are listed (docs/pc-haproxy-audit.md#pc98); that the C program stays inside them is not shown
- `H8g`（haproxy 3.5.0，callee）：PC96: h1_parse_msg_data, h1_parse_full_contig_chunks, h1_parse_msg_chunks, h1_skip_chunk_crlf and the outer loop of h1_parse_chunk_size (realign with b_slow_realign_ofs on wrap) compose the proved pieces into HapChunked's body reader; not proved; the README notes a position computed without wrap in h1_skip_chunk_crlf
- `H8h1`（haproxy 3.5.0，callee）：PC96, PC-F20: http_parse_cont_len_header on an empty value (len = 0) returns what HapHeaders.cl_parse gives (functional correctness only); not proved
- `N13`（nginx 1.31.x，C -> IStep）：PC78: the environment of the C program is PCNgxConn.Env (every committed request Fwdable, at most MAXOFF - 9 bytes received in total over the connection) on the IStep state it corresponds to; PC87: the sources of the conditions are listed (docs/pc-nginx-audit.md#pc87): AllFwdableN is the client's, the byte bound is stronger than the per-chunk check of ngx_http_parse_chunked, and an upstream that fails is outside (N18); that the C program stays inside Env is not shown
- `N8n`（nginx 1.31.x，callee）：PC57, PC67: NGX_AGAIN on a full buffer that cannot grow (large_client_header_buffers): nginx answers 414/494 and closes, while c_req waits on the same stream (caller_classify); limit_abs_close holds only under LimitAsClose, an abstraction P3 has to fix, and limit_not_reject shows a refusal cannot be matched; for the Profile branch; at the connection level the implementation's limit close ends in NLClose's successor (PCNgxConn.close_state, PC-F14), but which observation the limit has is P3's

**人工信任边界（人工审查与经验检查）：**

- `H5`（haproxy 3.5.0，C -> HBStep）（docs/pc-haproxy-audit.md#pc93）：PC33 InitCorr: a new stream projects to hinit; PC93: reviewed against haproxy 3.5.0 (implementations/haproxy/pc-source/source-map.tsv), config C-H2 (no h2 upgrade, no ssl, no proxy-protocol)
- `H6`（haproxy 3.5.0，C -> HBStep）（docs/pc-haproxy-audit.md#pc94）：PC34 InternalPres: scheduler, task and buffer-management steps leave the projection unchanged; PC94: reviewed against haproxy 3.5.0; the bytes moved from ibuf into the stream's HTX stay in h_buf until the request ends (FF)
- `H7`（haproxy 3.5.0，C -> HBStep）（docs/pc-haproxy-audit.md#pc95）：PC35 ObsStepSim: rcv_buf, h1_parse_msg_hdrs and the stream close are HBStep steps; PC95: reviewed against haproxy 3.5.0; the stream starts after the header section, HAcc commits at the end of the message (H14a)
- `H8`（haproxy 3.5.0，callee）（docs/pc.md#pc-f01）：PC96, PC106: the C parser is contained in graph HapReq.hap_req: the composition of H8a-H8j (five function contracts proved, one by reading; the staged composition proved on the model of the calls (H8i), the C loop being that model is a manual bridge (H8j); the body functions and the empty Content-Length value open; termination outside the claim (H8h2 the general theorem, H8h3 the premise that a C call that does not return makes no observable step))
- `H8f`（haproxy 3.5.0，callee）（docs/pc-haproxy-audit.md#pc96）：PC96: h1_process_req_vsn and h1_postparse_req_hdrs (src/h1_htx.c: only HTTP/1.0 and 1.1, CONNECT without body, the CL/TE decision) and the three checks of h1_handle_headers (HapReq.mux_ok) are what HapReq.hap_req does after the header section; transcribed by hand, the hap_dev witnesses were run on haproxy 3.5.0
- `N5`（nginx 1.31.x，C -> IStep）（docs/pc-nginx-audit.md#pc83）：PC74: ngx_http_init_connection and the first ngx_http_wait_request_handler give PCNgxConn.IInit (empty buffer, request-line caller at its start); PC83: reviewed against nginx 1.31.10 (implementations/nginx/pc-source/source-map.tsv S01 S02), under config C2 (no ssl, http2, quic or proxy_protocol on the listener)
- `N6`（nginx 1.31.x，C -> IStep）（docs/pc-nginx-audit.md#pc84）：PC75: every C step other than recv, the decisions and close is an IStep internal step (a parser call that waits, ngx_http_alloc_large_header_buffer, a body filter take or buffer reuse, a phase hand-over) or leaves the IStep state unchanged (event loop, timers, allocation); PC84: reviewed against nginx 1.31.10 (source-map.tsv, rows with audit N6); Expect: 100-continue writes to the client and is silent here (FE)
- `N7`（nginx 1.31.x，C -> IStep）（docs/pc-nginx-audit.md#pc85）：PC77: recv, the refusals (ngx_http_finalize_request with an error), the forward (ngx_http_proxy_create_request) and the closes of nginx are the labelled IStep steps; IStep reads Host, method and target at the decision on the whole buffer (the C code at the end of the line); PC85: reviewed against nginx 1.31.10 (source-map.tsv, rows with audit N7); four refusals of the C program have no IStep refusal and are matched by SClose (N17)
- `N8h`（nginx 1.31.x，callee）（docs/ex.md）：a VST function contract read as a relation on executions: done by execution only for the request line (N8c); for the others it is a reading of partial correctness
- `N8o1`（nginx 1.31.x，callee）（docs/pc.md#pc-f12）：PC-F12 request line: ngx_http_process_request_line ends in NGX_OK, NGX_AGAIN with room (CWaitLine'), NGX_AGAIN on a full buffer (CLimitLine') or an error code (CRejLine'); that the C loop has no other exit is a reading of the source
- `N8o2`（nginx 1.31.x，callee）（docs/pc.md#pc-f12）：PC-F12 Host: after NGX_OK, ngx_http_validate_host either accepts (the header stage, or HTTP/0.9: CAcc09') or refuses (CRejHost'); a reading of the source
- `N8o3`（nginx 1.31.x，callee）（docs/pc.md#pc-f12）：PC-F12 header loop: each ngx_http_parse_header_line call ends a line with its fields (HLine), ends the header (OHDone), waits (CWaitHdr'/CLimitHdr') or refuses (CRejHdr'); a line ended without the four field offsets has no HStep and no CallerDec2 case (hcaller refuses it); that the parser always sets them on NGX_OK is a reading
- `N8o4`（nginx 1.31.x，callee）（docs/pc.md#pc-f12）：PC-F12 handlers and ngx_http_process_request_header: a handler refuses (CRejHand') or all pass, then process_request_header returns NGX_OK or not (CRejPrh'); a reading of the source
- `N8o5`（nginx 1.31.x，callee）（docs/pc.md#pc-f12）：PC-F12 body: no body, Content-Length (wait: CWaitLen; done: BALength) or chunked (kcall ends OK, AGAIN, done or OInval: kcall_rc proves the codes); that the filters take no other exit, and that no caller-side limit applies to the body, is a reading
- `H9`（haproxy 3.5.0，source）（implementations/haproxy/scripts/difftest）：extraction and goto removal of the parser agree with the source
- `N9`（nginx 1.31.x，source）（implementations/nginx/difftest）：hand copies of nginx functions agree with the source

**机器证明：**

- `G1`（closed）：`PCEvid.evidence_sufficient` `PCEvid.evidence_to_profile` `PCEvid.evidence_reach`
- `G2`（closed）：`PCEvid.evidence_par`
- `G3`（closed）：`PCEvid.evidence_contract` `PCCore.contract_sim` `PCCore.contract_crash`
- `H1`（closed）：`PCHap.hap_backend_conforms`
- `H12m`（closed）：`PCHapImpl.istep_envback`
- `H16`（closed）：`PCHapImpl.hap_stage_evidence` `PCHapImpl.hap_stage_profile` `PCHapImpl.hap_stage_conn` `PCHapImpl.hap_stage_evidence_gave` `PCHapImpl.igave_envback`
- `H2`（closed）：`PCEvidHap.hap_impl_profile`
- `H3`（closed）：`PCEvidHap.hap_contract_profile` `PCEvidHap.hbstepg_graph`
- `H5m`（closed）：`PCHapImpl.istep_init`
- `H6m`（closed）：`PCHapImpl.istep_internal`
- `H7m`（closed）：`PCHapImpl.istep_obs`
- `H8a`（hap:main）：`Verif_line.body_line` `Bridge.c_line_ok` `Bridge.c_line_complete`
- `H8b`（hap:main）：`Verif_hex2i.body_hex2i` `SameAsOriginal.same_hex2i`
- `H8c`（hap:main）：`Verif_ext.body_ext`
- `H8d`（hap:main）：`Verif_clen.body_clen`
- `H8e`（hap:h1）：`H1Main.body_ok` `H1Run.rq_hdrs_ok`
- `H8h2`（closed）：`PCCore.conforms_stop` `PCCore.conforms_diverge`
- `H8i`（closed）：`PCHapStage.stage_graph` `PCHapStage.sinv_go` `PCHapStage.stage_fin` `PCHapStage.stage_err` `PCHapStage.stage_wait` `PCHapStage.kcall_go` `PCHapStage.hap_req_head` `PCHapStage.lres_step`
- `N1`（closed）：`PCNginxComp.nginx_comp_conforms`
- `N13m`（closed）：`PCNgxConn.conn_envback`
- `N14`（closed）：`PCNgxConn.ngx_conn_evidence` `PCNgxConn.ngx_conn_profile`
- `N2`（closed）：`PCEvidNginx.ngx_impl_profile`
- `N3`（closed）：`PCEvidNginx.ngx_contract_profile` `PCEvidNginx.cnstepg_graph`
- `N5m`（closed）：`PCNgxConn.conn_init`
- `N6m`（closed）：`PCNgxConn.conn_internal`
- `N7m`（closed）：`PCNgxConn.conn_obs` `PCNgxConn.close_state`
- `N8`（closed）：`PCNgxDecide.idec_graph` `PCNgxDecide.ngx_idec_profile` `CallerHandoff.unified_c_req` `CallerCompose.line_c_req` `PCNgxCover.idecx_graph` `PCNgxCover.caller_graph` `PCNgxCover.ngx_caller_profile` `PCNgxFinal.idecy_graph` `PCNgxFinal.ngx_caller_profile2`
- `N8a`（unit:ngx_http_parse_request_line-proof-1.31.10）：`Verif_request_line.body_ngx_http_parse_request_line`
- `N8b`（unit:ngx_http_process_request_line-proof）：`Verif_process_line_proj.run_proj` `Verif_process_line_proj.run_headers_stream`
- `N8c`（e2e）：`ExE2E.nginx_c_exec_rl_ret`
- `N8d`（unit:ngx_http_validate_host-proof）：`Verif_host.body_ngx_http_validate_host`
- `N8e`（unit:ngx_http_process_request_headers-proof）：`Verif_prh.body_ngx_http_process_request_headers` `PrhHand.headers_entry` `PrhHand.headers_exit`
- `N8f`（unit:ngx_http_process_request_header-proof）：`Verif_prh_header.body_ngx_http_process_request_header`
- `N8g`（unit:ngx_http_request_body_chunked_filter-proof）：`RbHand.kcalls_proj`
- `N8l`（closed）：`PCNgxFinal.kcall_rc` `PCNgxFinal.crejbody_vacuous` `PCNgxFinal.kloope_step` `PCNgxFinal.body_err` `PCNgxFinal.chunked_err_at` `PCNgxFinal.idecy_graph`
- `N8m`（closed）：`PCNgxFinal.caller_cover2` `PCNgxFinal.caller_classify` `PCNgxFinal.caller_unproved` `PCNgxFinal.wait_line_more` `PCNgxFinal.wait_hdr_more` `PCNgxFinal.wait_len_more` `PCNgxFinal.wait_sim` `PCNgxCover.header_caller_err` `PCNgxCover.lh_split`
- `N8p`（closed）：`PCNgxConn.conn_internal`
- `P0`（closed）：`PCNginxHap.nh_domh` `PCNginxHap.nh_writes`
- `P1`（closed）：`PCEvidNginx.nh_impl_profile` `PCNginxHap.nginx_hap_conforms`

## 成本（PC120）

| 实现 | Rocq 文件 | 行数 | 定理 | 任务 | 源码对应行 | 机器 | 审查 | 经验 | 前提 | open |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| HAProxy 3.5.0 | 4 | 1237 | 61 | 20 | 38 | 17 | 5 | 1 | 7 | 3 |
| nginx 1.31.10 | 5 | 2210 | 81 | 50 | 40 | 21 | 9 | 1 | 9 | 2 |

行数与定理数按描述文件 `evidence.rocq_files` 列出的文件计（定理为 Theorem、Lemma、Corollary）；任务数取描述文件的 `evidence.tasks`；证据行按结论依赖的行计。度量方法见 [`pc-method.md`](pc-method.md) 的 PC120 一节。
