# PC 最终条件性声明（自动生成，PC133–PC136）

<!-- 由 scripts/pc-report.py 从 docs/pc-evidence.tsv、描述文件与组合清单生成；不要手改。 -->

每条声明都是有条件的：只有下面列出的条件全部成立时，它才是关于源码的结论；否则它只是实现侧模型的结论（机器证明部分）。符合性指有限观察迹包含（`PCCore.ConformsOn`），不是等价，也不包括终止、活性或性能。

## `H11`：HAProxy 3.5.0

**声明。** 在下列条件下，HAProxy 3.5.0 the C program conforms to the back-end profile（C -> BStep，Profile `PCComp.BStep`）。状态：conditional。

依赖 47 行：机器证明 26，人工审查 5，经验检查 1，显式前提 7，开放义务 8。

| 条件类别 | 行 |
| --- | --- |
| 配置 | H15 |
| 输入域 | H13 |
| 运行条件 | H10 |
| 观察语义限制 | H14a H14b |
| 人工前提（函数模型与调用） | H8h3 H8j |
| 源码可信性（经验检查） | H9 |
| 人工审查 | H5 H6 H7 H8 H8f |
| 开放义务 | H12 H8h1 H8k1 H8k2 H8k4 H8k5 H8k6 H8k8 |

非空见证：H16w（`PCHapImpl.ihap_witness_cl`；`PCHapImpl.ihap_witness_chunk`；`PCHapImpl.ihap_witness_one`）。

## `N12`：nginx 1.31.10

**声明。** 在下列条件下，nginx 1.31.10 the C program conforms to the front-end profile（C -> NStep，Profile `PCComp.NStep`）。状态：conditional。

依赖 77 行：机器证明 51，人工审查 12，经验检查 1，显式前提 8，开放义务 5。

| 条件类别 | 行 |
| --- | --- |
| 配置 | N11 |
| 输入域 | N10 N15 N18 |
| 运行条件 | 无 |
| 观察语义限制 | N16 N17 |
| 人工前提（函数模型与调用） | N8d3 N8f3 |
| 源码可信性（经验检查） | N9 |
| 人工审查 | N5 N6 N7 N8f4 N8h N8i3 N8i4 N8j2 N8k2 N8k3 N8o5 N8u3 |
| 开放义务 | N13 N8d5 N8n N8t2 N8u2 |

非空见证：N14w（`PCNgxConnRun.conn_witness`；`PCNgxConnRun.conn_witness_profile`）。

分层：连接保持与关闭（局部 keep-alive 判定：机器证明（只限本层），字段在判定之前的传递与判定之后的保持或清零：没有机器证明，最终连接关闭事件：没有机器证明）；头部处理（单次处理函数调用：部分机器证明，处理函数分派：部分机器证明，整个头部列表：部分机器证明）；request-target（解析函数留下的指针：部分机器证明，指针在解析与使用之间：部分机器证明）；Host 检查（请求行 Host 的提取与校验：部分机器证明，请求行与头部两处 Host 的组合：部分机器证明）；头部整理结果（`ngx_http_process_request_header` 的一次调用：部分机器证明，处理函数留下的内存到这次调用的输入：部分机器证明）；五个局部合同（同时实例化：部分机器证明，同一份状态上的组合：部分机器证明）。局部机器证明不等于连接级结论，见 [`pc-report.md`](pc-report.md) 的“分层结论”。

Profile 3.0 读法（单向，辅助证据）：N14p3（`PCFinal.pcf_ngx_p3`）。

## `P3`：nginx 1.31.10 与 HAProxy 3.5.0

**声明。** 在下列条件下，nginx 1.31.10 与 HAProxy 3.5.0 the two C programs side by side conform to the chain profile（C ‖ C -> chain，Profile `PCChain.JStepL`）。状态：conditional。

依赖 130 行：机器证明 79，人工审查 22，经验检查 2，显式前提 14，开放义务 13。

| 条件类别 | 行 |
| --- | --- |
| 配置 | H15 N11 |
| 输入域 | N10 N15 N18 |
| 运行条件 | H10 |
| 观察语义限制 | H14a H14b N16 N17 |
| 人工前提（函数模型与调用） | H8h3 H8j N8d3 N8f3 |
| 源码可信性（经验检查） | H9 N9 |
| 人工审查 | H5 H6 H7 H8 H8f N5 N6 N7 N8d4 N8f4 N8f5 N8h N8i3 N8i4 N8i5 N8j2 N8j3 N8k2 N8k3 N8k4 N8o5 N8u3 |
| 开放义务 | H12 H8h1 H8k1 H8k2 H8k4 H8k5 H8k6 H8k8 N13 N8d5 N8n N8t2 N8u2 |

组合中消去、不再是条件的单独运行前提：H12m H13（由 P0 P4 消去）。

非空见证：P4w N14w（`PCNgxHapStageRun.nh_stage_witness`；`PCNgxHapStageRun.nh_stage_witness_dis`；`PCNgxConnRun.conn_witness`；`PCNgxConnRun.conn_witness_profile`）。

分层：局部合同代入组合定理（关闭决策（X1）：没有机器证明，头部处理（X2）：没有机器证明，request-target（X3）：没有机器证明，Host（X4）：没有机器证明，头部整理结果（X5）：没有机器证明）。局部机器证明不等于连接级结论，见 [`pc-report.md`](pc-report.md) 的“分层结论”。

Profile 3.0 读法（单向，辅助证据）：P4p3（`PCFinal.pcf_nh_p3` `PCFinal.pcf_p3o45`）。

## PC136：全部条件汇总

每一行列出它是哪些声明的条件。

### 配置

| 行 | 内容 | 声明 |
| --- | --- | --- |
| `H15` | PC91, PC98: mode http on a plain TCP bind with no ssl, proxy-protocol or h2/QUIC; option disable-h2-upgrade (otherwise an HTTP/2 preface switches the connection to the h2 mux, outside HBStep); http-hardening untrusted (HTTP_HRD_UNTRUSTED_DEFAULT, the profile of HapReq); no http-request rules, no accept-unsafe-violations-in-http-request; tune.bufsize and tune.maxrewrite fixed (hfull, H10) | H11 P3 |
| `N11` | Hh (Host value non-empty), Hp (body parts concatenate), D.lim, proxy_request_buffering on | N12 P3 |

### 输入域

| 行 | 内容 | 声明 |
| --- | --- | --- |
| `H13` | PC-F05: Env ⇒ Forall qw_ok (h_ws (pi i)): every write HAProxy received is one a strict sender writes (the first half of DomH); needed when HAProxy stands alone | H11 |
| `N10` | Env ⇒ AllFwdableN: every committed request is Fwdable (chosen by the client) | N12 P3 |
| `N15` | PC78, PC-F16: a connection receives at most MAXOFF - 9 bytes in total (length of n_in, every byte recv() returned since the connection opened, over all keep-alive requests; the chunked parser's off_t bound), part of PCNgxConn.Env | N12 P3 |
| `N18` | PC87, FF: every forward reaches the upstream whole (T10). When ngx_http_upstream_init or ngx_http_upstream_send_request fails, nginx 1.31.10 answers 502 or 504 and keeps the client connection, but no request was forwarded: no IStep step matches that (EAcc would claim a forward, SClose ends the connection the C program keeps). Runs with an upstream failure are outside the theorem | N12 P3 |

### 运行条件

| 行 | 内容 | 声明 |
| --- | --- | --- |
| `H10` | Env ⇒ h_gave = false: HAProxy never gave up on a full buffer; that tune.bufsize ensures it is a manual assumption (hfull is a parameter) | H11 P3 |

### 观察语义限制

| 行 | 内容 | 声明 |
| --- | --- | --- |
| `H14a` | PC95, PC-F20 commit point: HBStep and IStepH commit a request at the end of its message (HAcc, IDone), while haproxy 3.5.0 hands the header section to a new stream (h1s_new_sc, stream_new) before the body and streams the body. Condition: the theorem reads a request only when it is complete; a body error after the header section is HRej with no request read, although the stream had started. Depends on nothing proved; for P3/PES review | H11 P3 |
| `H14b` | PC95, PC-F20 resource refusals observed as close: a request beyond tune.http.maxhdr header lines is refused by the C program (h1_parse_msg_hdrs) but accepted by hap_req, so only HClose matches it (BClose, not BRead); a request larger than the buffer is HGive/IGive, observed as a close with the requests so far. Condition: the theorem does not tell these refusals from a close. Depends on H10 and H15 (the limits are configuration); for P3/PES review | H11 P3 |
| `N16` | PC-F17: lab maps ELimit to Some NClose: a connection that ends at a resource limit (header buffers exhausted) is observed as the ordinary close of CNStep. limit_close_state and close_state prove the successor state is the one NLClose gives; they do not prove that ending at a limit and closing are the same protocol behaviour. Whether this observation is adequate for the chain profile is decided with P3, not here | N12 P3 |
| `N17` | PC85, FA-FD: four refusals of nginx 1.31.10 have no IStep refusal: parse_complex_uri failing (400), more than max_headers header lines (494), a header handler failing before the end of the header (400 at that line, IStep refuses only at the end), client_max_body_size exceeded (413). Each ends the connection, so SClose matches it, observed as NClose instead of NMid; nothing is forwarded in any of them. The theorem therefore does not tell a refusal from a close for these four | N12 P3 |

### 人工前提（函数模型与调用）

| 行 | 内容 | 声明 |
| --- | --- | --- |
| `H8h3` | PC-F21: a call of a HAProxy stage function (h1_parse_msg_hdrs, h1_parse_msg_data, h1_parse_msg_chunks, h1_parse_msg_tlrs) that does not return produces no observable step for the request it is parsing: nothing is committed, forwarded or answered before it returns, so the run is one that stops (H8h2). Not proved for the C program; general termination of HAProxy is outside the research scope | H11 P3 |
| `H8j` | PC-F18 manual bridge: h1_process_demux (src/mux_h1.c) runs as PCHapImpl.IStepH: h1m->state is the phase, a stage call that consumes is ICall and b_del removes exactly the consumed bytes, the header stage (h1_parse_msg_hdrs) parses from the start of ibuf and consumes nothing until the section is complete, the end of the message is IDone, a parse error IErr, giving up on a full buffer IGive with hfull read on the request so far. Read from the source map, not proved. This row is about the candidate chain's model. In the implementation semantics the same loop is HapDemux.DStep, stated on HAProxy's own state (offset, b_del, congestion, a full buffer, EOS) and tied to a request by H8k10; no theorem relates DStep and IStepH | H11 P3 |
| `N8d3` | IV45, IV46: two ends of the Host check are the environment's and not decisions about the name: ngx_pnalloc gives no memory for the lower-case copy (NGX_ERROR, closed with 500), and ngx_http_set_virtual_server selects no server (it ends the request itself). HostLine and HostCall have no answer for such a run; in nginx both end the connection, which IStep matches by SClose (N17). Which virtual server is selected, and hence the configuration used, is not modelled | N12 P3 |
| `N8f3` | IV52, IV-F10: the environment's part of the header processing (SpecPrhCall.Env): when no server name was set, ngx_http_set_virtual_server finds a server; when the method is CONNECT, allow_connect is off (nginx's default). Where the first fails the call returns NGX_ERROR on every request (env_server), and with allow_connect on nginx accepts a CONNECT request that the model refuses (env_connect); PrhC has no answer there and nothing is concluded. The implementation's semantics takes both as its configuration (N8t3); this row is what the comparison with the connection model needs, which has no allow_connect | N12 P3 |

### 源码可信性（经验检查）

| 行 | 内容 | 声明 |
| --- | --- | --- |
| `H9` | extraction and goto removal of the parser agree with the source | H11 P3 |
| `N9` | hand copies of nginx functions agree with the source | N12 P3 |

### 人工审查

| 行 | 内容 | 声明 |
| --- | --- | --- |
| `H5` | PC33 InitCorr: a new stream projects to hinit; PC93: reviewed against haproxy 3.5.0 (implementations/haproxy/pc-source/source-map.tsv), config C-H2 (no h2 upgrade, no ssl, no proxy-protocol) | H11 P3 |
| `H6` | PC34 InternalPres: scheduler, task and buffer-management steps leave the projection unchanged; PC94: reviewed against haproxy 3.5.0; the bytes moved from ibuf into the stream's HTX stay in h_buf until the request ends (FF) | H11 P3 |
| `H7` | PC35 ObsStepSim: rcv_buf, h1_parse_msg_hdrs and the stream close are HBStep steps; PC95: reviewed against haproxy 3.5.0; the stream starts after the header section, HAcc commits at the end of the message (H14a) | H11 P3 |
| `H8` | PC96, PC106: the C parser is contained in graph HapReq.hap_req: the composition of H8a-H8j (five function contracts proved, one by reading; the staged composition proved on the model of the calls (H8i), the C loop being that model is a manual bridge (H8j); the body functions proved up to six callees (H8g, H8k8), their caller (its semantics is proved to give runs of a request, H8k10; that the C code runs so is H8k4) and the empty Content-Length value open, and for h1_headers_to_hdr_list its callees, its entry, a call that resumes after a wait and the octets of the fields open (H8k1, H8k2, H8k5, H8k7), its reading as a stage proved on the label machine (H8k3); termination outside the claim (H8h2 the general theorem, H8h3 the premise that a C call that does not return makes no observable step)) | H11 P3 |
| `H8f` | PC96: h1_process_req_vsn and h1_postparse_req_hdrs (src/h1_htx.c: only HTTP/1.0 and 1.1, CONNECT without body, the CL/TE decision) and the three checks of h1_handle_headers (HapReq.mux_ok) are what HapReq.hap_req does after the header section; transcribed by hand, the hap_dev witnesses were run on haproxy 3.5.0 | H11 P3 |
| `N5` | PC74: ngx_http_init_connection and the first ngx_http_wait_request_handler give PCNgxConn.IInit (empty buffer, request-line caller at its start); PC83: reviewed against nginx 1.31.10 (implementations/nginx/pc-source/source-map.tsv S01 S02), under config C2 (no ssl, http2, quic or proxy_protocol on the listener) | N12 P3 |
| `N6` | PC75: every C step other than recv, the decisions and close is an IStep internal step (a parser call that waits, ngx_http_alloc_large_header_buffer, a body filter take or buffer reuse, a phase hand-over) or leaves the IStep state unchanged (event loop, timers, allocation); PC84: reviewed against nginx 1.31.10 (source-map.tsv, rows with audit N6); Expect: 100-continue writes to the client and is silent here (FE) | N12 P3 |
| `N7` | PC77: recv, the refusals (ngx_http_finalize_request with an error), the forward (ngx_http_proxy_create_request) and the closes of nginx are the labelled IStep steps; IStep reads Host, method and target at the decision on the whole buffer (the C code at the end of the line); PC85: reviewed against nginx 1.31.10 (source-map.tsv, rows with audit N7); four refusals of the C program have no IStep refusal and are matched by SClose (N17) | N12 P3 |
| `N8d4` | IV49: HostLine => nh_pes_s is not one checked term: HostOf HostLine is a theorem of the one-kernel build (Rocq 9.1.1), nh_pes_s one of the dune build with the premise HostOf HostR (docs/pc-cross-build.tsv, X4). At HostR := HostP V the dune build supplies the interface itself (nh_pes_sp). Same limits as N8k4 | P3 |
| `N8f4` | IV53, IV66, IV67, IV81: by reading: content_length_n is -1 and chunked is 0 as ngx_http_alloc_request sets them, and nothing writes them before; the two units' structs name the same fields of the same request (layout-matrix.tsv). No longer by reading: that ngx_http_process_request_header is called right after the empty line, and only there (SemCaller.head_steps), and that the record it is called on is then the function of the stream and the stored lines (IVNgxCallerRun.prh_input). That the record meets IVNgxPrh.AtHeaders is IVNgxState.run_at_headers; what the shared memory holds in a field is SemLink.first_value | N12 P3 |
| `N8f5` | IV59: PrhC => nh_pes_p is not one checked term: PrhOf PrhC is a theorem of the one-kernel build (Rocq 9.1.1), nh_pes_p one of the dune build with the premise PrhOf PrhR (docs/pc-cross-build.tsv, X5). At PrhR := PrhP PCall the dune build supplies the interface itself (nh_pes_pp). Same limits as N8k4 | P3 |
| `N8h` | a VST function contract read as a relation on executions: done by execution only for the request line (N8c); for the others it is a reading of partial correctness | N12 P3 |
| `N8i3` | IV26: at run time cmcf->headers_in_hash is a table as ngx_hash_init builds it, holding exactly the rows of ngx_http_headers_in that the build compiles in, and is looked up with the lowercase name and its hash; the 32 rows and the uses of the array and the hash are compared with the source (pc-source/headers-in-table.tsv), ngx_http_init_headers_in_hash and ngx_hash_init are read by hand | N12 P3 |
| `N8i4` | IV23, IV27, IV64, IV65, IV81: what the handler calls in the header loop rest on by reading: ngx_http_alloc_request zeroes the request (that zeroed fields are the shared memory of SpecHeadersIn.hst0 is proved, SemLink.new_state); a handler call of the loop's contract is a call of that handler's contract on this element and this request (the loop's contract names the handler and the element, not what it did), and the loop ends at that call if and only if the handler refused (the contract has both ends and does not tie them to the return code), which are the premise SemCaller.Handled; a name without a handler in the loop's table has none in the lookup of Handle1; ngx_http_read_request_header and ngx_http_alloc_large_header_buffer, called between two lines, write none of the shared fields, and neither does a handler of a field it does not own. No longer by reading: one lookup and at most one call per stored line, in order, before the next call of the parser, with no iteration after the one that ends the loop (SemCaller.loop_order, from the loop's contract alone); that an iteration without a read leaves the fields (SemCaller.fields_kept); that each call finds what the one before left (SemLink.lines_state, N8i6). max_headers and allocation failures end the connection before the end of the header (N17) | N12 P3 |
| `N8i5` | IV-F05: SemHand.c_contracts => nh_pes_h is not one checked term: HandlerContracts at Call := CCall Rest, Disp := gDisp T is a theorem of the one-kernel build (Rocq 9.1.1), nh_pes_h one of the dune build with the premise HandlerContracts on Call Disp (docs/pc-cross-build.tsv, X2; scripts/check-cross-build.py compares the interface's files). That the two Rocq versions read them alike, and the application itself, are by review, until IV-IV | P3 |
| `N8j2` | IV31, IV33, IV63, IV81, IV83: nginx has no field for the target as received; the target is a ghost observation, read off the pointers and equal to the input history. For every run of the contract of ngx_http_process_request_line on a new request, the line read in any pieces and moved or not, the request handed to the header loop holds the line's bytes, method, version and pointers of one parse of the buffer, the Host check accepted on them, and the header loop's buffer and position are those (SemCaller.line_steps); on these bytes the target is that of the stream (IVNgxCallerRun.target_continuity). By reading: the bytes and the pointers do not change from there to the use of the target; the request starts at the start of its buffer (a pipelined request does not) | N12 P3 |
| `N8j3` | IV39: CTarget => nh_pes_t is not one checked term: TargetOf CTarget is a theorem of the one-kernel build (Rocq 9.1.1), nh_pes_t one of the dune build with the premise TargetOf TgtR (docs/pc-cross-build.tsv, X3). At TgtR := TargetP the dune build supplies the interface itself (nh_pes_tp). Same limits as N8k4 | P3 |
| `N8k2` | IV14, IV15, IV68, IV81, IV88: ngx_http_process_request and ngx_http_read_early_body, which run between ngx_http_process_request_header and ngx_http_handler, do not write r->headers_in.connection_type, r->http_version or r->method (read by hand; no direct assignment to the fields lies there, pc-source/keepalive-writes.tsv); at the entry r->internal is 0, r->keepalive is 0 and the connection log is a separate object. That ngx_http_process_request_header leaves in the request the three fields of the state it was called on is proved (SemKeep.prh_keeps, SemLink.prh_to_close), and that they are then the represented fields of the close decision (IVNgxState.run_state_rep). In the caller CStep, whose order of these calls is this reading, r->keepalive is then the decision on the method and version of the stream's line and the stored lines (IVNgxCallerRun.close_source) | N12 P3 |
| `N8k3` | IV18: after ngx_http_handler nothing sets r->keepalive again; 15 assignments clear it (keepalive_requests, keepalive_time, worker exit, error responses, ...; pc-source/keepalive-writes.tsv). Such an early close is the parameter early or an SClose step, which IStep allows in every state; when it happens is configuration, time or the response, not proved | N12 P3 |
| `N8k4` | IV-F03: KaRun => CloseK => nh_pes_k is not one checked term: the first implication is a theorem of the one-kernel build (Rocq 9.1.1), nh_pes_k one of the dune build with the premise KeepaliveOf KR. Both builds compile the same files for the interface (docs/pc-cross-build.tsv, scripts/check-cross-build.py); that the two Rocq versions read them alike, and the application itself, are by review, until IV-IV | P3 |
| `N8o5` | PC-F12, IV81, IV90 body: no body, Content-Length (wait: CWaitLen; done: BALength) or chunked (kcall ends OK, AGAIN, done or OInval: kcall_rc proves the codes); that these are all the answers of the chunk parser is proved (IVNgxCallerRun.chunk_cases), and that a caller in the body has a step or waits for bytes (caller_progress); that the filters take no other exit, and that no caller-side limit applies to the body, is a reading | N12 P3 |
| `N8u3` | IV-F20: endings that are recorded and not described (IVNgxCaller.outcome OUnknown): an error of ngx_http_process_request_uri (the contract gives the return code; the function refuses a URI it cannot normalise, with 400, and ends on no memory, with 500), an error of ngx_http_set_virtual_server (no memory, a failed regex, a name other than the one negotiated by TLS), and CutAfter, any end after the header loop that is not in the semantics (the checks of ngx_http_process_request, the phases, client_max_body_size, a failed read of the body). The timeout of the read event (408), which both contracts give before their loop, is no step of CStep at all. No result says which requests end so, so a refusal by one of them is not told from an interruption | N12 P3 |

### 开放义务

| 行 | 内容 | 声明 |
| --- | --- | --- |
| `H12` | PC37 EnvBack: the implementation environment is closed backwards along C steps; PC98: the conditions and their sources are listed (docs/pc-haproxy-audit.md#pc98); that the C program stays inside them is not shown | H11 P3 |
| `H8h1` | PC96, PC-F20: http_parse_cont_len_header on an empty value (len = 0) returns what HapHeaders.cl_parse gives (functional correctness only); not proved | H11 P3 |
| `H8k1` | IV91: the label machine's runs (H8e) take the contracts of five callees of h1_headers_to_hdr_list as hypotheses (te_ok, cl_ok, conn_ok, upg_ok, auth_ok and ccs_wf of h1/theories/HdCBase.v): h1_parse_xfer_enc_header, http_parse_cont_len_header, h1_parse_connection_header, h1_parse_upgrade_header, http_authority_has_forbidden_char. Each says that a call returns and what it writes. H8d does not give cl_ok: it is partial correctness (the call may not return), it is about values of length at least 1, and its C copy has http_harden fixed to 1 while h1/ has the rules and the counters. Reading the machine as a stage (H8k3) takes three facts about the same abstract functions: ccs_wf, ccs_len (Connection and Upgrade values are rewritten at their own length) and ccs_bits (which bits of h1m->flags each leaves alone, and that Transfer-Encoding sets H1_MF_CHNK only with H1_MF_XFER_ENC). IV128 adds ccs_cnt (MachCnt.v): what the Content-Length and Upgrade parsers return does not depend on the counters of http_hdng_chk; only HW_cnt and mcall_cnt use it. All are read from the C code, not proved. MachIncWit.conn_tr is a transcription of h1_parse_connection_header that no proof connects to the C code | H11 P3 |
| `H8k2` | IV91: h1_headers_to_hdr_list as a function: from the call (allocation of the locals, the initialisation at try_again, the switch on h1m->state) to the label from which H8e starts, for a request at H1_MSG_RQBEFORE; and the trailer call of h1_parse_msg_tlrs, which starts at the header labels with other flags. Also here: a call on an empty buffer waits, and the ending of a trailer section, which MachRun.tlast states from the C code (H1_MF_HDRS_ONLY) and no proof connects to it. For the trailer also the fields in memory (H8k7 is about a request) | H11 P3 |
| `H8k4` | IV95, IV119, IV131-IV137: h1_process_demux, with h1_recv, the calls from h1_process and h1_rcv_buf, and h1_fastfwd around it, runs as HapDemux.DStep says. That such runs are runs of HapState.HStage, that the offset stays in the buffer, what b_del leaves, and the way from one stage to the next are no longer read but proved of DStep (H8k10), and its body calls follow from the C contract of h1_parse_msg_data (H8g, DemuxObs). Open, by reading (docs/iv-hap-v5.md#iv131): that each pass of the C loop is the DStep named there: which function is called at which h1m->state (next_st: H1_MSG_DATA with H1_MF_CLEN is a counted body and without it the end), with ibuf at the offset total; that b_del removes total octets when the call does not fail; the flags for congestion, error and EOS; the output-full reset of h1_postparse_req_hdrs (rk); that a full ibuf (buf_room_for_htx_data = 0) is what makes a waiting stage an error, which for the body is what the C contract does not say (FULL, WAIT of DemuxObs); that at a body call the memory holds the caller's buffer and the HTX message has no error flag (Holds, clean; both proved after a call that ends BOk). The room in the HTX message is not in the state: the exits for want of it are nondeterministic (HapDemux.room: RmHead, RmUndo, RmHeadBig, RmTlr, RmTlrBig, and DNoStream for h1s_new_sc), and that they cover the C branches named there is read (docs/iv-hap-v5.md#iv-f42). For the header and trailer stages also H8k2 | H11 P3 |
| `H8k5` | IV101, IV121-IV130: the header call that resumes after a wait. The semantics of these calls is H8k9. Open: (1) that the C function, called with a saved h1m->state other than H1_MSG_RQBEFORE, does what MachInc.mcall says: the switch enters the label of the saved state at h1m->next with restarting and skip_update set, the labels then only check (srun), and goto restart parses the section again from start with h1m->flags masked by H1_MF_RESTART_MASK (H8e begins at a request-line label of a first call only), with the memory of H8k7 at its return; the caller passes the buffer and h1m as the last call left them in HapDemux (that the C caller does is H8k4), and a call that finds the parser at its start does not need this row (MachDemux.call_fresh); (2) for runs in which a waiting call rewrote Connection or Upgrade, or kept H1_MF_CONN_CLO or H1_MF_CONN_KAL, how the result relates to one call on the octets received: it can differ (MachIncWit.rewritten), so what is open is by how much. That the rewriting is idempotent, which this row asked for before, is false for the transcription conn_tr (conn_twice) | H11 P3 |
| `H8k6` | IV-F30, IV115: the position recorded with an error of a size line or of the CRLF after the data. HapState.SSizeErr and SCrlfErr allow any position a negative return value stands for: that there is an error is exact, where is an over-approximation. The public contracts of the body functions keep this over-approximation on every path (IV-F37): chunk_post and data_post say that there is a position, not which. Inside the proof of the general path (h1_parse_chunk) the position built is the start of the element that failed, not the octet (HapBody.br_size_err0, br_crlf_err0), and h1_parse_msg_data may then write 0 over it when the buffer is full and the size line failed; that construction is not in the conclusion. Open: a contract that gives the position, and h1_parse_full_contig_chunks, which records the octet itself (its specification is assumed, H8k8), so the position C reports for the same octets depends on which path read them. A parse error of the header section carries the position the C code writes (body_head, FErr); a refusal by the checks after the parser carries that of the parameter mpost (H8f) | H11 P3 |
| `H8k8` | IV111, IV120: the specifications assumed of the six functions that the body functions call. h1_parse_full_contig_chunks (the fast path on contiguous chunks) is a BodyRun like the general path, from a size line. h1_copy_msg_data appends to the HTX message a prefix of the octets asked for and keeps the octets that follow; it may lose those it took, since it can swap the two buffers. b_slow_realign_ofs puts the same octets at the offset asked for. buf_room_for_htx_data and htx_used_space return a number, of which nothing is assumed, and change nothing. htx_set_eom changes no payload and flags no error. The HTX message is an abstract predicate with its payload; its blocks are not described. Read from the C code (docs/iv-hap-v3.md#iv111), not proved | H11 P3 |
| `N13` | PC78: the environment of the C program is PCNgxConn.Env (every committed request Fwdable, at most MAXOFF - 9 bytes received in total over the connection) on the IStep state it corresponds to; PC87: the sources of the conditions are listed (docs/pc-nginx-audit.md#pc87): AllFwdableN is the client's, the byte bound is stronger than the per-chunk check of ngx_http_parse_chunked, and an upstream that fails is outside (N18); that the C program stays inside Env is not shown | N12 P3 |
| `N8d5` | IV-F09: the server name in r->headers_in.server and port. line_host_wins and header_host_else choose the effective name in the reference reader; server_bytes gives the bytes that one call of ngx_http_process_host stores. The handlers' state hst has neither field, so that the two stored fields are the chosen name after the request line and all the headers is not stated by any theorem, and the selection of the server is not a refinement. No conclusion of the connection model uses it: its decision does not read the server name | N12 P3 |
| `N8n` | PC57, PC67: NGX_AGAIN on a full buffer that cannot grow (large_client_header_buffers): nginx answers 414/494 and closes, while c_req waits on the same stream (caller_classify); limit_abs_close holds only under LimitAsClose, an abstraction P3 has to fix, and limit_not_reject shows a refusal cannot be matched; for the Profile branch; at the connection level the implementation's limit close ends in NLClose's successor (PCNgxConn.close_state, PC-F14), but which observation the limit has is P3's | N12 P3 |
| `N8t2` | IV-F15: the length of the server name in the request state (rq_srv) is free. HostStep and HeadStep leave any length that the rule Srv allows, and the instances take any_srv, which allows all. So the semantics over-approximates: every run with the length that nginx has is among its runs. The length is read by ngx_http_process_host, to keep a name already stored, and by ngx_http_process_request_header, to look for a server when there is none; no observation of JRun shows it, where the server lookup can only succeed and allow_connect has one value (result_det). To show: that the length nginx stores is line_host after the Host check and the Host line's otherwise (the rule srv_read, written from the source and not proved of it), with N8d5 the bytes too. Until then no result about the server's name or the choice of the server follows | N12 P3 |
| `N8u2` | IV-F19: not proved of the runs from bytes: that a stream has a run WRun or CallerRun that is done (run_exists and run_exists_c are about the stages JRun, on given header lines), and that two runs on one stream have the same result when one of them is a refusal or an HTTP/0.9 request. For two accepted requests with a header it is proved (IV169, IVSettled.ngx_settled in implementations/interfaces, from Calls alone): the same observation, body and rest, however the bytes came | N12 P3 |
