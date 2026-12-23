# PC 实现符合性报告（自动生成）

<!-- 由 scripts/pc-report.py 从 implementations/*/pc-source/impl.json、docs/pc-compositions.json、docs/pc-evidence.tsv 与源码对应表生成；不要手改，改源文件后重新生成。 -->

本报告只读取证据等级，不设定证据等级。每条结论都可以追溯到证据表的行号、定理名、源码版本或显式前提。方法见 [`pc-method.md`](pc-method.md#pc-iv-b)。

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

the C program conforms to the back-end profile（C -> BStep）。依赖的 47 行：

| 类别 | 行数 | 行 |
| --- | --- | --- |
| 机器证明 | 26 | G1 G3 H1 H12m H16 H2 H3 H5m H6m H7m H8a H8b H8c H8d H8e H8g H8h2 H8i H8k10 H8k11 H8k12 H8k3 H8k7 H8k9 H8l H8m |
| 人工审查 | 5 | H5 H6 H7 H8 H8f |
| 经验检查 | 1 | H9 |
| 前提 | 7 | H10 H13 H14a H14b H15 H8h3 H8j |
| open | 8 | H12 H8h1 H8k1 H8k2 H8k4 H8k5 H8k6 H8k8 |
| 合计 | 47 | |

**适用条件（前提）：**

- `H10`（haproxy，run condition）（docs/pc.md#pc-f03）：Env ⇒ h_gave = false: HAProxy never gave up on a full buffer; that tune.bufsize ensures it is a manual assumption (hfull is a parameter)
- `H13`（haproxy，received writes）（docs/pc.md#pc-f05）：PC-F05: Env ⇒ Forall qw_ok (h_ws (pi i)): every write HAProxy received is one a strict sender writes (the first half of DomH); needed when HAProxy stands alone
- `H14a`（haproxy 3.5.0，observation choice）（docs/pc-haproxy-audit.md#pc95）：PC95, PC-F20 commit point: HBStep and IStepH commit a request at the end of its message (HAcc, IDone), while haproxy 3.5.0 hands the header section to a new stream (h1s_new_sc, stream_new) before the body and streams the body. Condition: the theorem reads a request only when it is complete; a body error after the header section is HRej with no request read, although the stream had started. Depends on nothing proved; for P3/PES review
- `H14b`（haproxy 3.5.0，observation choice）（docs/pc-haproxy-audit.md#pc95）：PC95, PC-F20 resource refusals observed as close: a request beyond tune.http.maxhdr header lines is refused by the C program (h1_parse_msg_hdrs) but accepted by hap_req, so only HClose matches it (BClose, not BRead); a request larger than the buffer is HGive/IGive, observed as a close with the requests so far. Condition: the theorem does not tell these refusals from a close. Depends on H10 and H15 (the limits are configuration); for P3/PES review
- `H15`（haproxy，configuration）（docs/pc-haproxy-audit.md#pc91）：PC91, PC98: mode http on a plain TCP bind with no ssl, proxy-protocol or h2/QUIC; option disable-h2-upgrade (otherwise an HTTP/2 preface switches the connection to the h2 mux, outside HBStep); http-hardening untrusted (HTTP_HRD_UNTRUSTED_DEFAULT, the profile of HapReq); no http-request rules, no accept-unsafe-violations-in-http-request; tune.bufsize and tune.maxrewrite fixed (hfull, H10)
- `H8h3`（haproxy 3.5.0，callee）（docs/pc-haproxy-audit.md#pc-f21）：PC-F21: a call of a HAProxy stage function (h1_parse_msg_hdrs, h1_parse_msg_data, h1_parse_msg_chunks, h1_parse_msg_tlrs) that does not return produces no observable step for the request it is parsing: nothing is committed, forwarded or answered before it returns, so the run is one that stops (H8h2). Not proved for the C program; general termination of HAProxy is outside the research scope
- `H8j`（haproxy 3.5.0，callee）（docs/pc-haproxy-audit.md#pc107）：PC-F18 manual bridge: h1_process_demux (src/mux_h1.c) runs as PCHapImpl.IStepH: h1m->state is the phase, a stage call that consumes is ICall and b_del removes exactly the consumed bytes, the header stage (h1_parse_msg_hdrs) parses from the start of ibuf and consumes nothing until the section is complete, the end of the message is IDone, a parse error IErr, giving up on a full buffer IGive with hfull read on the request so far. Read from the source map, not proved. This row is about the candidate chain's model. In the implementation semantics the same loop is HapDemux.DStep, stated on HAProxy's own state (offset, b_del, congestion, a full buffer, EOS) and tied to a request by H8k10; no theorem relates DStep and IStepH

**开放义务：**

- `H12`（haproxy 3.5.0，C -> HBStep）：PC37 EnvBack: the implementation environment is closed backwards along C steps; PC98: the conditions and their sources are listed (docs/pc-haproxy-audit.md#pc98); that the C program stays inside them is not shown
- `H8h1`（haproxy 3.5.0，callee）：PC96, PC-F20: http_parse_cont_len_header on an empty value (len = 0) returns what HapHeaders.cl_parse gives (functional correctness only); not proved
- `H8k1`（haproxy 3.5.0，C -> callee）：IV91: the label machine's runs (H8e) take the contracts of five callees of h1_headers_to_hdr_list as hypotheses (te_ok, cl_ok, conn_ok, upg_ok, auth_ok and ccs_wf of h1/theories/HdCBase.v): h1_parse_xfer_enc_header, http_parse_cont_len_header, h1_parse_connection_header, h1_parse_upgrade_header, http_authority_has_forbidden_char. Each says that a call returns and what it writes. H8d does not give cl_ok: it is partial correctness (the call may not return), it is about values of length at least 1, and its C copy has http_harden fixed to 1 while h1/ has the rules and the counters. Reading the machine as a stage (H8k3) takes three facts about the same abstract functions: ccs_wf, ccs_len (Connection and Upgrade values are rewritten at their own length) and ccs_bits (which bits of h1m->flags each leaves alone, and that Transfer-Encoding sets H1_MF_CHNK only with H1_MF_XFER_ENC). IV128 adds ccs_cnt (MachCnt.v): what the Content-Length and Upgrade parsers return does not depend on the counters of http_hdng_chk; only HW_cnt and mcall_cnt use it. All are read from the C code, not proved. MachIncWit.conn_tr is a transcription of h1_parse_connection_header that no proof connects to the C code
- `H8k2`（haproxy 3.5.0，C -> callee）：IV91: h1_headers_to_hdr_list as a function: from the call (allocation of the locals, the initialisation at try_again, the switch on h1m->state) to the label from which H8e starts, for a request at H1_MSG_RQBEFORE; and the trailer call of h1_parse_msg_tlrs, which starts at the header labels with other flags. Also here: a call on an empty buffer waits, and the ending of a trailer section, which MachRun.tlast states from the C code (H1_MF_HDRS_ONLY) and no proof connects to it. For the trailer also the fields in memory (H8k7 is about a request)
- `H8k4`（haproxy 3.5.0，C -> callee）：IV95, IV119, IV131-IV137: h1_process_demux, with h1_recv, the calls from h1_process and h1_rcv_buf, and h1_fastfwd around it, runs as HapDemux.DStep says. That such runs are runs of HapState.HStage, that the offset stays in the buffer, what b_del leaves, and the way from one stage to the next are no longer read but proved of DStep (H8k10), and its body calls follow from the C contract of h1_parse_msg_data (H8g, DemuxObs). Open, by reading (docs/iv-hap-v5.md#iv131): that each pass of the C loop is the DStep named there: which function is called at which h1m->state (next_st: H1_MSG_DATA with H1_MF_CLEN is a counted body and without it the end), with ibuf at the offset total; that b_del removes total octets when the call does not fail; the flags for congestion, error and EOS; the output-full reset of h1_postparse_req_hdrs (rk); that a full ibuf (buf_room_for_htx_data = 0) is what makes a waiting stage an error, which for the body is what the C contract does not say (FULL, WAIT of DemuxObs); that at a body call the memory holds the caller's buffer and the HTX message has no error flag (Holds, clean; both proved after a call that ends BOk). The room in the HTX message is not in the state: the exits for want of it are nondeterministic (HapDemux.room: RmHead, RmUndo, RmHeadBig, RmTlr, RmTlrBig, and DNoStream for h1s_new_sc), and that they cover the C branches named there is read (docs/iv-hap-v5.md#iv-f42). For the header and trailer stages also H8k2
- `H8k5`（haproxy 3.5.0，C -> callee）：IV101, IV121-IV130: the header call that resumes after a wait. The semantics of these calls is H8k9. Open: (1) that the C function, called with a saved h1m->state other than H1_MSG_RQBEFORE, does what MachInc.mcall says: the switch enters the label of the saved state at h1m->next with restarting and skip_update set, the labels then only check (srun), and goto restart parses the section again from start with h1m->flags masked by H1_MF_RESTART_MASK (H8e begins at a request-line label of a first call only), with the memory of H8k7 at its return; the caller passes the buffer and h1m as the last call left them in HapDemux (that the C caller does is H8k4), and a call that finds the parser at its start does not need this row (MachDemux.call_fresh); (2) for runs in which a waiting call rewrote Connection or Upgrade, or kept H1_MF_CONN_CLO or H1_MF_CONN_KAL, how the result relates to one call on the octets received: it can differ (MachIncWit.rewritten), so what is open is by how much. That the rewriting is idempotent, which this row asked for before, is false for the transcription conn_tr (conn_twice)
- `H8k6`（haproxy 3.5.0，C -> callee）：IV-F30, IV115: the position recorded with an error of a size line or of the CRLF after the data. HapState.SSizeErr and SCrlfErr allow any position a negative return value stands for: that there is an error is exact, where is an over-approximation. The public contracts of the body functions keep this over-approximation on every path (IV-F37): chunk_post and data_post say that there is a position, not which. Inside the proof of the general path (h1_parse_chunk) the position built is the start of the element that failed, not the octet (HapBody.br_size_err0, br_crlf_err0), and h1_parse_msg_data may then write 0 over it when the buffer is full and the size line failed; that construction is not in the conclusion. Open: a contract that gives the position, and h1_parse_full_contig_chunks, which records the octet itself (its specification is assumed, H8k8), so the position C reports for the same octets depends on which path read them. A parse error of the header section carries the position the C code writes (body_head, FErr); a refusal by the checks after the parser carries that of the parameter mpost (H8f)
- `H8k8`（haproxy 3.5.0，C -> callee）：IV111, IV120: the specifications assumed of the six functions that the body functions call. h1_parse_full_contig_chunks (the fast path on contiguous chunks) is a BodyRun like the general path, from a size line. h1_copy_msg_data appends to the HTX message a prefix of the octets asked for and keeps the octets that follow; it may lose those it took, since it can swap the two buffers. b_slow_realign_ofs puts the same octets at the offset asked for. buf_room_for_htx_data and htx_used_space return a number, of which nothing is assumed, and change nothing. htx_set_eom changes no payload and flags no error. The HTX message is an abstract predicate with its payload; its blocks are not described. Read from the C code (docs/iv-hap-v3.md#iv111), not proved

**人工信任边界（人工审查与经验检查）：**

- `H5`（haproxy 3.5.0，C -> HBStep）（docs/pc-haproxy-audit.md#pc93）：PC33 InitCorr: a new stream projects to hinit; PC93: reviewed against haproxy 3.5.0 (implementations/haproxy/pc-source/source-map.tsv), config C-H2 (no h2 upgrade, no ssl, no proxy-protocol)
- `H6`（haproxy 3.5.0，C -> HBStep）（docs/pc-haproxy-audit.md#pc94）：PC34 InternalPres: scheduler, task and buffer-management steps leave the projection unchanged; PC94: reviewed against haproxy 3.5.0; the bytes moved from ibuf into the stream's HTX stay in h_buf until the request ends (FF)
- `H7`（haproxy 3.5.0，C -> HBStep）（docs/pc-haproxy-audit.md#pc95）：PC35 ObsStepSim: rcv_buf, h1_parse_msg_hdrs and the stream close are HBStep steps; PC95: reviewed against haproxy 3.5.0; the stream starts after the header section, HAcc commits at the end of the message (H14a)
- `H8`（haproxy 3.5.0，callee）（docs/pc.md#pc-f01）：PC96, PC106: the C parser is contained in graph HapReq.hap_req: the composition of H8a-H8j (five function contracts proved, one by reading; the staged composition proved on the model of the calls (H8i), the C loop being that model is a manual bridge (H8j); the body functions proved up to six callees (H8g, H8k8), their caller (its semantics is proved to give runs of a request, H8k10; that the C code runs so is H8k4) and the empty Content-Length value open, and for h1_headers_to_hdr_list its callees, its entry, a call that resumes after a wait and the octets of the fields open (H8k1, H8k2, H8k5, H8k7), its reading as a stage proved on the label machine (H8k3); termination outside the claim (H8h2 the general theorem, H8h3 the premise that a C call that does not return makes no observable step))
- `H8f`（haproxy 3.5.0，callee）（docs/pc-haproxy-audit.md#pc96）：PC96: h1_process_req_vsn and h1_postparse_req_hdrs (src/h1_htx.c: only HTTP/1.0 and 1.1, CONNECT without body, the CL/TE decision) and the three checks of h1_handle_headers (HapReq.mux_ok) are what HapReq.hap_req does after the header section; transcribed by hand, the hap_dev witnesses were run on haproxy 3.5.0
- `H9`（haproxy 3.5.0，source）（implementations/haproxy/scripts/difftest）：extraction and goto removal of the parser agree with the source

**机器证明：**

- `G1`（closed）：`PCEvid.evidence_sufficient` `PCEvid.evidence_to_profile` `PCEvid.evidence_reach`
- `G3`（closed）：`PCEvid.evidence_contract` `PCCore.contract_sim` `PCCore.contract_crash`
- `H1`（closed）：`PCHap.hap_backend_conforms`
- `H12m`（closed）：`PCHapImpl.istep_envback`
- `H16`（closed）：`PCHapImpl.hap_stage_evidence` `PCHapImpl.hap_stage_profile` `PCHapImpl.hap_stage_conn`
- `H2`（closed）：`PCEvidHap.hap_impl_profile`
- `H3`（closed）：`PCEvidHap.hap_contract_profile` `PCEvidHap.hbstepg_graph`
- `H5m`（closed）：`PCHapImpl.istep_init`
- `H6m`（closed）：`PCHapImpl.istep_internal`
- `H7m`（closed）：`PCHapImpl.istep_obs`
- `H8a`（hap:main）：`Verif_line.body_line` `Verif_line.line_post_ret` `Bridge.c_line_ok` `Bridge.c_line_complete`
- `H8b`（hap:main）：`Verif_hex2i.body_hex2i` `SameAsOriginal.same_hex2i`
- `H8c`（hap:main）：`Verif_ext.body_ext` `Bridge.c_ext_cand`
- `H8d`（hap:main）：`Verif_clen.body_clen` `Verif_clen.clen_post_ret` `Bridge.c_clen_cand`
- `H8e`（hap:h1）：`H1Main.body_ok` `H1Run.rq_hdrs_ok`
- `H8g`（hap:main）：`Verif_buf.body_crlf` `Verif_size.body_parse_chunk_size` `Verif_chunk.body_parse_chunk` `Verif_chunks.body_parse_msg_chunks` `Verif_data.body_parse_msg_data` `SameAsOriginal.same_buf` `SameAsOriginal.same_body` `BodyObs.data_pre` `BodyObs.data_run` `BodyObs.data_done` `BodyObs.ends_ok` `BodyObs.ends_err` `BodyObs.ends_limit` `DemuxObs.demux_body_pre` `DemuxObs.body_call` `DemuxObs.demux_body_step`
- `H8h2`（closed）：`PCCore.conforms_stop` `PCCore.conforms_diverge`
- `H8i`（closed）：`PCHapStage.stage_graph` `PCHapStage.sinv_go` `PCHapStage.stage_fin` `PCHapStage.stage_err` `PCHapStage.stage_wait` `PCHapStage.kcall_go` `PCHapStage.hap_req_head` `PCHapStage.lres_step`
- `H8k10`（closed）：`HapDemuxSem.demux_sem` `HapDemuxSem.point_account` `HapDemuxSem.inc_point` `HapDemuxSem.point_inc` `HapDemuxSem.qat_run` `HapDemuxSem.qat_done` `HapDemuxSem.offs_in` `HapDemuxSem.call_decr` `HapDemuxSem.call_next` `HapDemuxSem.step_ground` `HapDemuxSem.end_cause` `HapDemuxSem.end_final` `HapDemuxSem.demux_done` `HapDemuxSem.demux_quiet` `HapDemuxSem.demux_same`
- `H8k11`（hap:h1）：`MachDemux.mach_demux` `MachDemux.mach_comes_back` `MachDemux.mach_demux_done` `MachDemux.mach_demux_same` `MachDemux.call_fresh` `MachDemux.run_ok` `MachDemux.run_ok_recvd` `MachDemux.run_refused` `MachDemux.run_limited` `MachDemux.run_cut` `MachDemux.run_no_stream` `MachDemux.run_undone` `MachDemux.room_choice` `MachFinal.mach_reports` `MachFinal.mach_history` `MachFinal.mach_returned` `MachFinal.mach_quiet_exact` `MachFinal.mach_quiet_same` `MachFinal.in_one` `MachFinal.in_pieces` `MachFinal.counted` `MachFinal.no_body` `MachFinal.reported_not_returned` `MachFinal.body_refused` `MachFinal.trailer_refused` `MachFinal.body_limited`
- `H8k12`（closed）：`HapFinal.reports_history` `HapFinal.reports_buffer` `HapFinal.reports_rest` `HapFinal.reports_returned` `HapFinal.quiet_returned` `HapFinal.quiet_reports` `HapFinal.quiet_exact` `HapFinal.quiet_same`
- `H8k3`（hap:h1）：`MachStage.mach_ok` `MachStage.mach_total` `MachStage.mach_fun` `MachStage.HW_good` `MachStage.HW_own` `MachStage.TW_own` `MachStage.body_head` `MachObs.mach_result` `MachObs.mach_finished` `MachObs.mach_progress` `MachObs.mach_fit` `MachObs.mach_ready` `MachWit.wit_cfg` `MachWit.mach_head_ex` `MachWit.mach_live` `MachWit.mach_run`
- `H8k7`（hap:h1）：`MachBuf.HW_table` `MachBuf.fpost_buffer` `MachBuf.fields_read` `MachBuf.body_fields` `MachBuf.head_return`
- `H8k9`（hap:h1）：`MachInc.mach_inc_ok` `MachInc.mcall_cases` `MachCnt.HW_cnt` `MachCatch.mach_quiet_ok` `MachCatch.mach_catchup` `MachCatch.mach_wait_not_done` `MachCatch.mcall_total` `MachCatch.mcall_fun` `MachCatch.mcall_cnt` `MachIncWit.conn_cfg` `MachIncWit.wit_cnt` `MachIncWit.conn_twice` `MachIncWit.resumed` `MachIncWit.cut_in_line` `MachIncWit.delayed` `MachIncWit.not_prompt` `MachIncWit.rewritten`
- `H8l`（closed）：`HapClen.clen_scan_shape` `HapClen.clen_ret_ok` `HapClen.clen_ret_det` `HapChunk.size_line_shape` `HapChunk.size_ret_ok` `HapChunk.crlf_scan_ok` `HapObs.hrun_account` `HapObs.hrun_done` `HapObs.hrun_result` `HapObs.hrun_err_final` `HapObs.stage_err_keeps` `HapObs.stage_wait_keeps` `HapObs.hrun_streamed` `HapWit.toy_ok` `HapWit.wit_same` `HapWit.wit_count` `HapWit.wit_err` `HapObs.hstage_progress` `HapObs.hstage_kind` `HapWit.toy_total` `HapWit.toy_fun` `HapWit.mute_ok` `HapWit.mute_empty` `HapWit.mute_runs` `HapBodyObs.run_ready` `HapBodyObs.run_fits` `HapBodyObs.call_extends` `HapBodyObs.toy_fit` `HapBodyObs.wit_call` `HapInc.inc_account` `HapIncObs.inc_run` `HapIncObs.inc_done` `HapIncObs.inc_done_history` `HapInc.inc_rest` `HapInc.quiet_done` `HapIncObs.quiet_req` `HapIncObs.quiet_result` `HapInc.wait_not_done`
- `H8m`（closed）：`HapCandFns.xscan_cand` `HapCandFns.size_line_cand` `HapCandFns.clen_call_cand` `IVHapCand.cand_ok` `IVHapCand.run_hap_req` `IVHapCand.cand_witness`

**非空性证据（不计入依赖）：**

- `H16w`（haproxy，IStepH）（PCHapImpl.ihap_witness_cl PCHapImpl.ihap_witness_chunk PCHapImpl.ihap_witness_one）：PC108: reachable IStepH runs in IEnv that commit a request read in parts (Content-Length body over two deliveries, three silent calls; chunked body over five deliveries, six silent calls) and one read whole by one call

**辅助证据（不计入依赖）：**

- `H4`（haproxy，projection）（PCEvidHap.relh_gave PCEvidHap.relh_net）：PC32: RelH does not read h_gave and keeps holding when h_net moves within its bounds
- `H16g`（haproxy，IStepH -> HBStep -> BStep）（PCHapImpl.hap_stage_evidence_gave）：PC-F22, PC-F27: Evidence of the staged connection against HBStep on IGave (never gave up) alone, rebuilt from the local obligations (istep_init, istep_internal and istep_obs at IGave) and igave_envback: not obtained from H16 through evidence_weaken; the qw_ok half is left for a composition to discharge (P4); for HAProxy alone it is H16
- `G4`（any，I -> M）（PCEvid.evidence_weaken PCEvid.envback_and PCEvid.conforms_on_discharge）：PC37: strengthen, conjoin and discharge environment assumptions
- `G5`（any，I -> M）（PCEvid.evidence_not_necessary）：the obligations are sufficient, not necessary
- `G6`（any，I -> M）（PCEvidKit.case_conforms PCEvidKit.case_reach PCEvidKit.case_internal_pi PCEvidKit.case_profile PCCases.hap_case_profile PCCases.ngx_case_conn）：PC114: one case interface (PCEvidKit.Case: state, events, label, projection, invariant, environment, Evidence) with the generic conformance, reach and profile theorems; instances for nginx (PCCases.ngx_case) and HAProxy (PCCases.hap_case) give back the existing component theorems
- `G7`（any，callee）（PCStaged.staged_graph PCStaged.grun_inv PCStaged.sinvg_go PCStaged.sinvg_stop PCHapStagedInst.hap_staged PCHapStagedInst.hap_staged_graph PCHapStagedInst.hap_sinv_sinvg）：PC115: one staged-parsing interface (PCStaged.StagedContract: initial residual, consuming call, stopping call) gives that every decision of a run of stage calls is the whole-input parser's on history ++ buffer (incremental parsing correctness); HAProxy's scall is an instance (PCHapStagedInst.hap_staged)

**可信基与剩余假设（PC129）：**

| 层次 | 行 |
| --- | --- |
| 模型层（机器证明，对象是通用理论或手写模型） | G1 G3 H1 H2 H3 H8h2 H8i H8k10 H8k12 H8l H8m |
| 实现模型符合性（机器证明，对象是实现侧模型） | H12m H16 H5m H6m H7m |
| 源码层机器证明（对象是固定版本的源码或其 Clight） | H8a H8b H8c H8d H8e H8g H8k11 H8k3 H8k7 H8k9 |
| 源码对应（人工审查） | H5 H6 H7 H8 H8f |
| 经验检查（difftest，只作源码可信性） | H9 |
| 显式前提 | H10 H13 H14a H14b H15 H8h3 H8j |
| 开放义务 | H12 H8h1 H8k1 H8k2 H8k4 H8k5 H8k6 H8k8 |

机器证明依赖的公理：
- 无公理（Print Assumptions：Closed under the global context）：G1 G3 H1 H12m H16 H2 H3 H5m H6m H7m H8h2 H8i H8k10 H8k12 H8l H8m
- Clight 语义上的定理（h1 的 Print Assumptions 列表）（implementations/haproxy/scripts/check-assumptions-h1.sh）：H8e H8k11 H8k3 H8k7 H8k9
- VST 的公理（只允许 VST 的公理列表）（implementations/haproxy/scripts/check-assumptions.sh）：H8a H8b H8c H8d H8g

源码层结论只在上表的人工审查、经验检查与显式前提成立时才是源码的结论；否则它是实现侧模型的结论。

**观察投影（PC128）：** 标签 `PCHapImpl.ilab`，投影 `PCHapImpl.ipi`；投影行 H4，观察选择 H14a H14b。ilab sends IRecv, IKern, IRcv, IDone, IErr, IGive, IClose to HBStep labels and ICall to None; ipi is history ++ buffer, which RelH reads without h_gave (H4); the commit point and the resource refusals are observation choices (H14a, H14b)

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

the C program conforms to the front-end profile（C -> NStep）。依赖的 77 行：

| 类别 | 行数 | 行 |
| --- | --- | --- |
| 机器证明 | 51 | G1 G3 N1 N13m N14 N2 N3 N5m N6m N7m N8 N8a N8b N8c N8d N8d1 N8d2 N8e N8f N8f1 N8f2 N8g N8i N8i1 N8i10 N8i6 N8i7 N8i8 N8i9 N8j N8j1 N8k N8k1 N8l N8m N8o1 N8o2 N8o3 N8o4 N8p N8q N8r N8r1 N8s N8t N8t1 N8t3 N8t4 N8u N8u1 N8y |
| 人工审查 | 12 | N5 N6 N7 N8f4 N8h N8i3 N8i4 N8j2 N8k2 N8k3 N8o5 N8u3 |
| 经验检查 | 1 | N9 |
| 前提 | 8 | N10 N11 N15 N16 N17 N18 N8d3 N8f3 |
| open | 5 | N13 N8d5 N8n N8t2 N8u2 |
| 合计 | 77 | |

**适用条件（前提）：**

- `N10`（nginx，input domain）（docs/pc.md#pc-f03）：Env ⇒ AllFwdableN: every committed request is Fwdable (chosen by the client)
- `N11`（nginx，configuration）（docs/pc.md#pc-f03）：Hh (Host value non-empty), Hp (body parts concatenate), D.lim, proxy_request_buffering on
- `N15`（nginx，input domain）（docs/pc.md#pc78）：PC78, PC-F16: a connection receives at most MAXOFF - 9 bytes in total (length of n_in, every byte recv() returned since the connection opened, over all keep-alive requests; the chunked parser's off_t bound), part of PCNgxConn.Env
- `N16`（nginx，observation choice）（docs/pc.md#pc-f17）：PC-F17: lab maps ELimit to Some NClose: a connection that ends at a resource limit (header buffers exhausted) is observed as the ordinary close of CNStep. limit_close_state and close_state prove the successor state is the one NLClose gives; they do not prove that ending at a limit and closing are the same protocol behaviour. Whether this observation is adequate for the chain profile is decided with P3, not here
- `N17`（nginx 1.31.x，observation choice）（docs/pc-nginx-audit.md#pc85）：PC85, FA-FD: four refusals of nginx 1.31.10 have no IStep refusal: parse_complex_uri failing (400), more than max_headers header lines (494), a header handler failing before the end of the header (400 at that line, IStep refuses only at the end), client_max_body_size exceeded (413). Each ends the connection, so SClose matches it, observed as NClose instead of NMid; nothing is forwarded in any of them. The theorem therefore does not tell a refusal from a close for these four
- `N18`（nginx，upstream environment）（docs/pc-nginx-audit.md#pc87）：PC87, FF: every forward reaches the upstream whole (T10). When ngx_http_upstream_init or ngx_http_upstream_send_request fails, nginx 1.31.10 answers 502 or 504 and keeps the client connection, but no request was forwarded: no IStep step matches that (EAcc would claim a forward, SClose ends the connection the C program keeps). Runs with an upstream failure are outside the theorem
- `N8d3`（nginx 1.31.x，C -> callee）（docs/iv-v5.md#iv45）：IV45, IV46: two ends of the Host check are the environment's and not decisions about the name: ngx_pnalloc gives no memory for the lower-case copy (NGX_ERROR, closed with 500), and ngx_http_set_virtual_server selects no server (it ends the request itself). HostLine and HostCall have no answer for such a run; in nginx both end the connection, which IStep matches by SClose (N17). Which virtual server is selected, and hence the configuration used, is not modelled
- `N8f3`（nginx 1.31.x，C -> callee）（docs/iv-v6.md#iv-f10）：IV52, IV-F10: the environment's part of the header processing (SpecPrhCall.Env): when no server name was set, ngx_http_set_virtual_server finds a server; when the method is CONNECT, allow_connect is off (nginx's default). Where the first fails the call returns NGX_ERROR on every request (env_server), and with allow_connect on nginx accepts a CONNECT request that the model refuses (env_connect); PrhC has no answer there and nothing is concluded. The implementation's semantics takes both as its configuration (N8t3); this row is what the comparison with the connection model needs, which has no allow_connect

**开放义务：**

- `N13`（nginx 1.31.x，C -> IStep）：PC78: the environment of the C program is PCNgxConn.Env (every committed request Fwdable, at most MAXOFF - 9 bytes received in total over the connection) on the IStep state it corresponds to; PC87: the sources of the conditions are listed (docs/pc-nginx-audit.md#pc87): AllFwdableN is the client's, the byte bound is stronger than the per-chunk check of ngx_http_parse_chunked, and an upstream that fails is outside (N18); that the C program stays inside Env is not shown
- `N8d5`（nginx 1.31.x，C -> callee）：IV-F09: the server name in r->headers_in.server and port. line_host_wins and header_host_else choose the effective name in the reference reader; server_bytes gives the bytes that one call of ngx_http_process_host stores. The handlers' state hst has neither field, so that the two stored fields are the chosen name after the request line and all the headers is not stated by any theorem, and the selection of the server is not a refinement. No conclusion of the connection model uses it: its decision does not read the server name
- `N8n`（nginx 1.31.x，callee）：PC57, PC67: NGX_AGAIN on a full buffer that cannot grow (large_client_header_buffers): nginx answers 414/494 and closes, while c_req waits on the same stream (caller_classify); limit_abs_close holds only under LimitAsClose, an abstraction P3 has to fix, and limit_not_reject shows a refusal cannot be matched; for the Profile branch; at the connection level the implementation's limit close ends in NLClose's successor (PCNgxConn.close_state, PC-F14), but which observation the limit has is P3's
- `N8t2`（nginx 1.31.x，C -> callee）：IV-F15: the length of the server name in the request state (rq_srv) is free. HostStep and HeadStep leave any length that the rule Srv allows, and the instances take any_srv, which allows all. So the semantics over-approximates: every run with the length that nginx has is among its runs. The length is read by ngx_http_process_host, to keep a name already stored, and by ngx_http_process_request_header, to look for a server when there is none; no observation of JRun shows it, where the server lookup can only succeed and allow_connect has one value (result_det). To show: that the length nginx stores is line_host after the Host check and the Host line's otherwise (the rule srv_read, written from the source and not proved of it), with N8d5 the bytes too. Until then no result about the server's name or the choice of the server follows
- `N8u2`（nginx 1.31.x，callee）：IV-F19: not proved of the runs from bytes: that a stream has a run WRun or CallerRun that is done (run_exists and run_exists_c are about the stages JRun, on given header lines), and that two runs on one stream have the same result when one of them is a refusal or an HTTP/0.9 request. For two accepted requests with a header it is proved (IV169, IVSettled.ngx_settled in implementations/interfaces, from Calls alone): the same observation, body and rest, however the bytes came

**人工信任边界（人工审查与经验检查）：**

- `N5`（nginx 1.31.x，C -> IStep）（docs/pc-nginx-audit.md#pc83）：PC74: ngx_http_init_connection and the first ngx_http_wait_request_handler give PCNgxConn.IInit (empty buffer, request-line caller at its start); PC83: reviewed against nginx 1.31.10 (implementations/nginx/pc-source/source-map.tsv S01 S02), under config C2 (no ssl, http2, quic or proxy_protocol on the listener)
- `N6`（nginx 1.31.x，C -> IStep）（docs/pc-nginx-audit.md#pc84）：PC75: every C step other than recv, the decisions and close is an IStep internal step (a parser call that waits, ngx_http_alloc_large_header_buffer, a body filter take or buffer reuse, a phase hand-over) or leaves the IStep state unchanged (event loop, timers, allocation); PC84: reviewed against nginx 1.31.10 (source-map.tsv, rows with audit N6); Expect: 100-continue writes to the client and is silent here (FE)
- `N7`（nginx 1.31.x，C -> IStep）（docs/pc-nginx-audit.md#pc85）：PC77: recv, the refusals (ngx_http_finalize_request with an error), the forward (ngx_http_proxy_create_request) and the closes of nginx are the labelled IStep steps; IStep reads Host, method and target at the decision on the whole buffer (the C code at the end of the line); PC85: reviewed against nginx 1.31.10 (source-map.tsv, rows with audit N7); four refusals of the C program have no IStep refusal and are matched by SClose (N17)
- `N8f4`（nginx 1.31.x，C -> callee）（docs/iv-v9.md#iv81）：IV53, IV66, IV67, IV81: by reading: content_length_n is -1 and chunked is 0 as ngx_http_alloc_request sets them, and nothing writes them before; the two units' structs name the same fields of the same request (layout-matrix.tsv). No longer by reading: that ngx_http_process_request_header is called right after the empty line, and only there (SemCaller.head_steps), and that the record it is called on is then the function of the stream and the stored lines (IVNgxCallerRun.prh_input). That the record meets IVNgxPrh.AtHeaders is IVNgxState.run_at_headers; what the shared memory holds in a field is SemLink.first_value
- `N8h`（nginx 1.31.x，callee）（docs/ex.md）：a VST function contract read as a relation on executions: done by execution only for the request line (N8c); for the others it is a reading of partial correctness
- `N8i3`（nginx 1.31.x，C -> callee）（docs/iv-v3.md#iv26）：IV26: at run time cmcf->headers_in_hash is a table as ngx_hash_init builds it, holding exactly the rows of ngx_http_headers_in that the build compiles in, and is looked up with the lowercase name and its hash; the 32 rows and the uses of the array and the hash are compared with the source (pc-source/headers-in-table.tsv), ngx_http_init_headers_in_hash and ngx_hash_init are read by hand
- `N8i4`（nginx 1.31.x，C -> callee）（docs/iv-v9.md#iv81）：IV23, IV27, IV64, IV65, IV81: what the handler calls in the header loop rest on by reading: ngx_http_alloc_request zeroes the request (that zeroed fields are the shared memory of SpecHeadersIn.hst0 is proved, SemLink.new_state); a handler call of the loop's contract is a call of that handler's contract on this element and this request (the loop's contract names the handler and the element, not what it did), and the loop ends at that call if and only if the handler refused (the contract has both ends and does not tie them to the return code), which are the premise SemCaller.Handled; a name without a handler in the loop's table has none in the lookup of Handle1; ngx_http_read_request_header and ngx_http_alloc_large_header_buffer, called between two lines, write none of the shared fields, and neither does a handler of a field it does not own. No longer by reading: one lookup and at most one call per stored line, in order, before the next call of the parser, with no iteration after the one that ends the loop (SemCaller.loop_order, from the loop's contract alone); that an iteration without a read leaves the fields (SemCaller.fields_kept); that each call finds what the one before left (SemLink.lines_state, N8i6). max_headers and allocation failures end the connection before the end of the header (N17)
- `N8j2`（nginx 1.31.x，C -> callee）（docs/iv-v9.md#iv81）：IV31, IV33, IV63, IV81, IV83: nginx has no field for the target as received; the target is a ghost observation, read off the pointers and equal to the input history. For every run of the contract of ngx_http_process_request_line on a new request, the line read in any pieces and moved or not, the request handed to the header loop holds the line's bytes, method, version and pointers of one parse of the buffer, the Host check accepted on them, and the header loop's buffer and position are those (SemCaller.line_steps); on these bytes the target is that of the stream (IVNgxCallerRun.target_continuity). By reading: the bytes and the pointers do not change from there to the use of the target; the request starts at the start of its buffer (a pipelined request does not)
- `N8k2`（nginx 1.31.x，C -> callee）（docs/iv-v9.md#iv81）：IV14, IV15, IV68, IV81, IV88: ngx_http_process_request and ngx_http_read_early_body, which run between ngx_http_process_request_header and ngx_http_handler, do not write r->headers_in.connection_type, r->http_version or r->method (read by hand; no direct assignment to the fields lies there, pc-source/keepalive-writes.tsv); at the entry r->internal is 0, r->keepalive is 0 and the connection log is a separate object. That ngx_http_process_request_header leaves in the request the three fields of the state it was called on is proved (SemKeep.prh_keeps, SemLink.prh_to_close), and that they are then the represented fields of the close decision (IVNgxState.run_state_rep). In the caller CStep, whose order of these calls is this reading, r->keepalive is then the decision on the method and version of the stream's line and the stored lines (IVNgxCallerRun.close_source)
- `N8k3`（nginx 1.31.x，C -> IStep）（docs/iv-v2.md#iv18）：IV18: after ngx_http_handler nothing sets r->keepalive again; 15 assignments clear it (keepalive_requests, keepalive_time, worker exit, error responses, ...; pc-source/keepalive-writes.tsv). Such an early close is the parameter early or an SClose step, which IStep allows in every state; when it happens is configuration, time or the response, not proved
- `N8o5`（nginx 1.31.x，callee）（docs/pc.md#pc-f12）：PC-F12, IV81, IV90 body: no body, Content-Length (wait: CWaitLen; done: BALength) or chunked (kcall ends OK, AGAIN, done or OInval: kcall_rc proves the codes); that these are all the answers of the chunk parser is proved (IVNgxCallerRun.chunk_cases), and that a caller in the body has a step or waits for bytes (caller_progress); that the filters take no other exit, and that no caller-side limit applies to the body, is a reading
- `N8u3`（nginx 1.31.x，callee）（docs/iv-final.md#iv-f20）：IV-F20: endings that are recorded and not described (IVNgxCaller.outcome OUnknown): an error of ngx_http_process_request_uri (the contract gives the return code; the function refuses a URI it cannot normalise, with 400, and ends on no memory, with 500), an error of ngx_http_set_virtual_server (no memory, a failed regex, a name other than the one negotiated by TLS), and CutAfter, any end after the header loop that is not in the semantics (the checks of ngx_http_process_request, the phases, client_max_body_size, a failed read of the body). The timeout of the read event (408), which both contracts give before their loop, is no step of CStep at all. No result says which requests end so, so a refusal by one of them is not told from an interruption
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
- `N8`（closed）：`PCNgxDecide.idec_graph` `PCNgxDecide.ngx_idec_profile` `CallerHandoff.unified_c_req` `CallerCompose.line_c_req` `PCNgxCover.idecx_graph` `PCNgxCover.caller_graph` `PCNgxCover.ngx_caller_profile` `PCNgxCover.header_caller_err` `PCNgxCover.lh_split`
- `N8a`（unit:ngx_http_parse_request_line-proof-1.31.10）：`Verif_request_line.body_ngx_http_parse_request_line`
- `N8b`（unit:ngx_http_process_request_line-proof）：`Verif_process_line_proj.run_proj` `Verif_process_line_proj.run_headers_stream`
- `N8c`（e2e）：`ExE2E.nginx_c_exec_rl_ret`
- `N8d`（e2e）：`SemHost.check_contract` `SemHost.check_total` `SemHost.host_line` `HostLink.host_line_of` `SemHost.host_line_total`
- `N8d1`（closed）：`IVNgxHost.host_contract` `IVNgxHost.host_graph` `IVNgxHost.host_reference` `IVNgxHost.accepted_hosts` `IVNgxHost.line_host_wins` `IVNgxHost.header_host_else` `IVNgxHost.two_hosts`
- `N8d2`（unit:ngx_http_validate_host-proof）：`Verif_host.body_ngx_http_validate_host`
- `N8e`（unit:ngx_http_process_request_headers-proof）：`Verif_prh.body_ngx_http_process_request_headers` `PrhHand.headers_entry` `PrhHand.headers_exit`
- `N8f`（e2e）：`SemPrh.prh_fields` `SemPrh.prh_call` `SemPrh.prh_call_total` `PrhLink.prh_contract_c` `PrhLink.prh_total_m`
- `N8f1`（closed）：`IVNgxPrh.prh_contract_m` `IVNgxPrh.at_rep` `IVNgxPrh.handed_over` `IVNgxPrh.record_at`
- `N8f2`（unit:ngx_http_process_request_header-proof）：`Verif_prh_header.body_ngx_http_process_request_header`
- `N8g`（unit:ngx_http_request_body_chunked_filter-proof）：`RbHand.kcalls_proj`
- `N8i`（e2e）：`SemHand.unique_call` `SemHand.conn_call` `SemHand.line_call` `HandLink.hand_contract_c` `HandLink.hand_total_c` `SemHost.host_call` `SemHost.host_call_total` `HostLink.hand_contract_ch` `SemPrh.ua_call` `SemPrh.proxy_call` `SemPrh.last_two` `SemPrh.call_total_c` `PrhLink.hand_contract_all` `PrhLink.hand_total_all`
- `N8i1`（closed）：`IVNgxHand.unique_refines` `IVNgxHand.connection_refines` `IVNgxHand.lines_refine` `IVNgxHand.hand_contract`
- `N8i10`（closed）：`IVNgxAgent.value_clean` `IVNgxState.caller_lines` `IVNgxState.trim_zline`
- `N8i6`（e2e）：`StateMem.plain_state` `StateMem.conn_state` `StateMem.ua_state` `StateMem2.unique_state` `StateMem2.proxy_state` `StateMem2.host_state` `StateMem.plain_state_body` `StateMem.conn_state_body` `StateMem.ua_state_body` `StateMem2.unique_state_body` `StateMem2.proxy_state_body` `StateMem2.host_state_body` `StateCs.same_structs`
- `N8i7`（unit:ngx_http_process_host-proof）：`Verif_process_host.body_ngx_http_process_host`
- `N8i8`（unit:ngx_http_process_connection-proof）：`Verif_ua.body_ngx_http_process_user_agent`
- `N8i9`（unit:ngx_http_process_unique_header_line-proof）：`Verif_proxy.body_ngx_http_process_proxy_connection`
- `N8j`（e2e）：`SemTarget.c_target` `TargetLink.c_target_of` `SemTarget.c_target_total` `SemTarget.c_target_ex`
- `N8j1`（closed）：`IVNgxTarget.target_contract` `IVNgxTarget.target_graph` `IVNgxTarget.reach_hist` `IVNgxTarget.caller_contract` `IVNgxTarget.origin_uri` `IVNgxTarget.absolute_uri` `IVNgxTarget.target_uri_of` `IVNgxTarget.accepted_form`
- `N8k`（e2e）：`KeepLink.keepalive_close` `KeepLink.close_contract` `KeepLink.accepted_closes`
- `N8k1`（unit:ngx_http_handler-proof）：`KaRun.handler_runs` `KaRun.ka_run_model` `KaWit.ka_run_exact`
- `N8l`（closed）：`PCNgxFinal.kcall_rc` `PCNgxFinal.crejbody_vacuous` `PCNgxFinal.kloope_step` `PCNgxFinal.body_err` `PCNgxFinal.chunked_err_at`
- `N8m`（closed）：`PCNgxFinal.caller_cover2` `PCNgxFinal.caller_classify` `PCNgxFinal.caller_unproved` `PCNgxFinal.wait_line_more` `PCNgxFinal.wait_hdr_more` `PCNgxFinal.wait_len_more` `PCNgxFinal.wait_sim` `PCNgxFinal.ngx_caller_profile2`
- `N8o1`（e2e）：`SemCaller.line_steps` `SemCaller.line_sure`
- `N8o2`（e2e）：`SemCaller.line_steps` `SemCaller.line_sure`
- `N8o3`（e2e）：`SemCaller.head_steps` `SemCaller.head_sure` `SemCaller.empty_not_cut`
- `N8o4`（e2e）：`SemCaller.loop_order` `SemCaller.handled_lines`
- `N8p`（closed）：`PCNgxConn.conn_internal`
- `N8q`（e2e）：`PrhLink.local_contracts_all` `PrhLink.hand_contract_all` `PrhLink.hand_total_all`
- `N8r`（closed）：`IVNgxState.joint_local` `IVNgxState.joint_refines` `IVNgxState.joint_exists` `IVNgxState.joint_accepts` `IVNgxState.run_at_headers` `IVNgxState.run_prh` `IVNgxState.run_state_rep` `IVNgxState.head_wf` `IVNgxState.line_kept`
- `N8r1`（e2e）：`StateLink.joint_refines_c` `StateLink.joint_exists_c` `StateLink.wire_idec_c` `SemLink.new_state` `SemLink.call_state` `SemLink.lines_state` `SemLink.first_value` `SemLink.prh_to_close` `StateLine.line_to_state`
- `N8s`（closed）：`IVNgxObs.body_at_obs` `IVNgxObs.idec_obs` `IVNgxObs.raw_decides` `IVNgxObsConn.step_obs` `IVNgxObsConn.run_obs` `IVNgxObsConn.raw_runs`
- `N8t`（closed）：`IVNgxSemCall.dispatch_refines` `IVNgxSemRun.run_is_fun` `IVNgxSemRun.run_exists` `IVNgxSemRun.run_det` `IVNgxSemObs.obs_state` `IVNgxSemObs.accepted_request` `IVNgxSemObs.result_det` `IVNgxSemObs.wire_example`
- `N8t1`（e2e）：`SemLink.calls_c` `SemLink.run_is_fun_c` `SemLink.obs_state_c` `SemLink.accepted_request_c` `SemLink.result_det_c` `SemLink.run_exists_c`
- `N8t3`（closed）：`IVNgxReqState.jrun_mono` `IVNgxSemObs.connect_configured`
- `N8t4`（closed）：`IVNgxState.wire_idec` `IVNgxState.target_of_calls`
- `N8u`（closed）：`IVNgxCallerRun.line_continuity` `IVNgxCallerRun.lobs_continuity` `IVNgxCallerRun.host_continuity` `IVNgxCallerRun.target_continuity` `IVNgxCallerRun.caller_order` `IVNgxCallerRun.prh_input` `IVNgxCallerRun.body_source` `IVNgxCallerRun.close_source` `IVNgxCallerRun.line_cases` `IVNgxCallerRun.head_cases` `IVNgxCallerRun.chunk_cases` `IVNgxCallerRun.caller_progress` `IVNgxCallerRun.caller_refines` `IVNgxCallerRun.pieces_example` `IVNgxCallerRun.cut_where` `IVNgxCallerRun.cut_line_waits` `IVNgxCallerRun.done_outcome`
- `N8u1`（e2e）：`StateLine.line_to_state_at` `SemCaller.line_steps` `SemCaller.head_steps` `SemCaller.fields_kept` `SemCaller.caller_refines_c` `SemCaller.close_source_c` `SemCaller.contracts_refine`
- `N8y`（closed）：`PCNgxFinal.idecy_graph`

**非空性证据（不计入依赖）：**

- `N14w`（nginx，IStep (witness)）（PCNgxConnRun.conn_witness PCNgxConnRun.conn_witness_profile）：PC-F15: a reachable IStep run from IInit inside Env, with the five local relations at their function models (PCNgxDecide.gHost … gClose, lc_graph), early never true, full false: a POST with Content-Length is committed and forwarded, the request line waits once between two receives, and a second keep-alive request is committed before the close; its projection is a CNStep run with the same labels. Shows N14 is not vacuous; says nothing about the C program

**辅助证据（不计入依赖）：**

- `N8w`（nginx，IDec）（PCNgxDecide.idec_acc09 PCNgxDecide.idec_rej PCNgxCover.idec_acc11）：IDec is not empty: an HTTP/1.1 request forwarded through line, header, handlers, process_request_header, no body and keep-alive (PC-F09); an HTTP/0.9 acceptance; a request-line refusal; all at the function models (lc_graph)
- `N4`（nginx，projection）（PCEvidNginx.a1_reads）：PC32: a1 reads k_fwd, k_tail, k_fclosed, length of n_in, n_pos, n_reqs, n_closed
- `G4`（any，I -> M）（PCEvid.evidence_weaken PCEvid.envback_and PCEvid.conforms_on_discharge）：PC37: strengthen, conjoin and discharge environment assumptions
- `G5`（any，I -> M）（PCEvid.evidence_not_necessary）：the obligations are sufficient, not necessary
- `G6`（any，I -> M）（PCEvidKit.case_conforms PCEvidKit.case_reach PCEvidKit.case_internal_pi PCEvidKit.case_profile PCCases.hap_case_profile PCCases.ngx_case_conn）：PC114: one case interface (PCEvidKit.Case: state, events, label, projection, invariant, environment, Evidence) with the generic conformance, reach and profile theorems; instances for nginx (PCCases.ngx_case) and HAProxy (PCCases.hap_case) give back the existing component theorems
- `N14p3`（nginx，IStep -> NStep (Profile 3.0)）（PCFinal.pcf_ngx_p3）：PC137: N14 read in Profile 3.0: the ordered observations of IStep (P3PC.lsp, events classified by P3Chain.fio) are included in those of the nginx component profile on Env (P3PC.OObsLeOn), by P3PC.conforms_oobs; one-way, no converse

**可信基与剩余假设（PC129）：**

| 层次 | 行 |
| --- | --- |
| 模型层（机器证明，对象是通用理论或手写模型） | G1 G3 N1 N2 N3 N8 N8d1 N8f1 N8i1 N8i10 N8j1 N8l N8m N8r N8s N8t N8t3 N8t4 N8u N8y |
| 实现模型符合性（机器证明，对象是实现侧模型） | N13m N14 N5m N6m N7m N8p |
| 源码层机器证明（对象是固定版本的源码或其 Clight） | N8a N8b N8c N8d N8d2 N8e N8f N8f2 N8g N8i N8i6 N8i7 N8i8 N8i9 N8j N8k N8k1 N8o1 N8o2 N8o3 N8o4 N8q N8r1 N8t1 N8u1 |
| 源码对应（人工审查） | N5 N6 N7 N8f4 N8h N8i3 N8i4 N8j2 N8k2 N8k3 N8o5 N8u3 |
| 经验检查（difftest，只作源码可信性） | N9 |
| 显式前提 | N10 N11 N15 N16 N17 N18 N8d3 N8f3 |
| 开放义务 | N13 N8d5 N8n N8t2 N8u2 |

机器证明依赖的公理：
- 无公理（Print Assumptions：Closed under the global context）：G1 G3 N1 N13m N14 N2 N3 N5m N6m N7m N8 N8d1 N8f1 N8i1 N8i10 N8j1 N8l N8m N8p N8r N8s N8t N8t3 N8t4 N8u N8y
- VST 与 CompCert 的公理（tools/check-e2e.py 对照 e2e/axioms.txt）（implementations/nginx/e2e/Audit.v）：N8c N8d N8f N8i N8i6 N8j N8k N8o1 N8o2 N8o3 N8o4 N8q N8r1 N8t1 N8u1
- VST 的公理（单元构建对照基线：ok 或声明的额外公理）（implementations/nginx/audit-baseline.tsv，单元 ngx_http_handler-proof）：N8k1
- VST 的公理（单元构建对照基线：ok 或声明的额外公理）（implementations/nginx/audit-baseline.tsv，单元 ngx_http_parse_request_line-proof-1.31.10）：N8a
- VST 的公理（单元构建对照基线：ok 或声明的额外公理）（implementations/nginx/audit-baseline.tsv，单元 ngx_http_process_connection-proof）：N8i8
- VST 的公理（单元构建对照基线：ok 或声明的额外公理）（implementations/nginx/audit-baseline.tsv，单元 ngx_http_process_host-proof）：N8i7
- VST 的公理（单元构建对照基线：ok 或声明的额外公理）（implementations/nginx/audit-baseline.tsv，单元 ngx_http_process_request_header-proof）：N8f2
- VST 的公理（单元构建对照基线：ok 或声明的额外公理）（implementations/nginx/audit-baseline.tsv，单元 ngx_http_process_request_headers-proof）：N8e
- VST 的公理（单元构建对照基线：ok 或声明的额外公理）（implementations/nginx/audit-baseline.tsv，单元 ngx_http_process_request_line-proof）：N8b
- VST 的公理（单元构建对照基线：ok 或声明的额外公理）（implementations/nginx/audit-baseline.tsv，单元 ngx_http_process_unique_header_line-proof）：N8i9
- VST 的公理（单元构建对照基线：ok 或声明的额外公理）（implementations/nginx/audit-baseline.tsv，单元 ngx_http_request_body_chunked_filter-proof）：N8g
- VST 的公理（单元构建对照基线：ok 或声明的额外公理）（implementations/nginx/audit-baseline.tsv，单元 ngx_http_validate_host-proof）：N8d2

源码层结论只在上表的人工审查、经验检查与显式前提成立时才是源码的结论；否则它是实现侧模型的结论。

**观察投影（PC128）：** 标签 `PCNgxConn.lab`，投影 `PCNgxConn.pi`；投影行 N4，观察选择 N16 N17。lab sends recv, the refusals, the forwards and the closes to CNStep labels and every other event to None; pi keeps what a1 reads (N4); the limit close and four refusals are observed as a close (N16, N17)

**源码对应：** `implementations/nginx/pc-source`，40 行源码（4 行 open），对到 `IStep` 的构造子与 `IInit`；审计文档 [`pc-nginx-audit.md`](pc-nginx-audit.md)；连接层行 N5 N6 N7 N13 不是机器证明。

## 组合 nginx+haproxy

- 组成：nginx 1.31.10、HAProxy 3.5.0
- Profile `PCChain.JStepL`；组合定理 `PCNgxHapStage.nh_stage_profile_dis`（行 P4）；非空见证 `PCNgxHapStageRun.nh_stage_witness`（行 P4w）
- 组合中消去的单独运行前提：H12m H13（由 P0 P4 的 discharges 列给出；这些行在 `P3` 的逻辑依赖路径上，被消去的行不在 `P3` 依赖的行中）

### 结论 `P3`：conditional

依赖的 130 行：

| 类别 | 行数 | 行 |
| --- | --- | --- |
| 机器证明 | 79 | G1 G2 G3 H1 H12g H16g H2 H3 H5m H6m H7m H8a H8b H8c H8d H8e H8g H8h2 H8i H8k10 H8k11 H8k12 H8k3 H8k7 H8k9 H8l H8m N1 N13m N14 N2 N3 N5m N6m N7m N8 N8a N8b N8c N8d N8d1 N8d2 N8e N8f N8f1 N8f2 N8g N8i N8i1 N8i10 N8i6 N8i7 N8i8 N8i9 N8j N8j1 N8k N8k1 N8l N8m N8o1 N8o2 N8o3 N8o4 N8p N8q N8r N8r1 N8s N8t N8t1 N8t3 N8t4 N8u N8u1 N8y P0 P1 P4 |
| 人工审查 | 22 | H5 H6 H7 H8 H8f N5 N6 N7 N8d4 N8f4 N8f5 N8h N8i3 N8i4 N8i5 N8j2 N8j3 N8k2 N8k3 N8k4 N8o5 N8u3 |
| 经验检查 | 2 | H9 N9 |
| 前提 | 14 | H10 H14a H14b H15 H8h3 H8j N10 N11 N15 N16 N17 N18 N8d3 N8f3 |
| open | 13 | H12 H8h1 H8k1 H8k2 H8k4 H8k5 H8k6 H8k8 N13 N8d5 N8n N8t2 N8u2 |
| 合计 | 130 | |

**适用条件（前提）：**

- `H10`（haproxy，run condition）（docs/pc.md#pc-f03）：Env ⇒ h_gave = false: HAProxy never gave up on a full buffer; that tune.bufsize ensures it is a manual assumption (hfull is a parameter)
- `H14a`（haproxy 3.5.0，observation choice）（docs/pc-haproxy-audit.md#pc95）：PC95, PC-F20 commit point: HBStep and IStepH commit a request at the end of its message (HAcc, IDone), while haproxy 3.5.0 hands the header section to a new stream (h1s_new_sc, stream_new) before the body and streams the body. Condition: the theorem reads a request only when it is complete; a body error after the header section is HRej with no request read, although the stream had started. Depends on nothing proved; for P3/PES review
- `H14b`（haproxy 3.5.0，observation choice）（docs/pc-haproxy-audit.md#pc95）：PC95, PC-F20 resource refusals observed as close: a request beyond tune.http.maxhdr header lines is refused by the C program (h1_parse_msg_hdrs) but accepted by hap_req, so only HClose matches it (BClose, not BRead); a request larger than the buffer is HGive/IGive, observed as a close with the requests so far. Condition: the theorem does not tell these refusals from a close. Depends on H10 and H15 (the limits are configuration); for P3/PES review
- `H15`（haproxy，configuration）（docs/pc-haproxy-audit.md#pc91）：PC91, PC98: mode http on a plain TCP bind with no ssl, proxy-protocol or h2/QUIC; option disable-h2-upgrade (otherwise an HTTP/2 preface switches the connection to the h2 mux, outside HBStep); http-hardening untrusted (HTTP_HRD_UNTRUSTED_DEFAULT, the profile of HapReq); no http-request rules, no accept-unsafe-violations-in-http-request; tune.bufsize and tune.maxrewrite fixed (hfull, H10)
- `H8h3`（haproxy 3.5.0，callee）（docs/pc-haproxy-audit.md#pc-f21）：PC-F21: a call of a HAProxy stage function (h1_parse_msg_hdrs, h1_parse_msg_data, h1_parse_msg_chunks, h1_parse_msg_tlrs) that does not return produces no observable step for the request it is parsing: nothing is committed, forwarded or answered before it returns, so the run is one that stops (H8h2). Not proved for the C program; general termination of HAProxy is outside the research scope
- `H8j`（haproxy 3.5.0，callee）（docs/pc-haproxy-audit.md#pc107）：PC-F18 manual bridge: h1_process_demux (src/mux_h1.c) runs as PCHapImpl.IStepH: h1m->state is the phase, a stage call that consumes is ICall and b_del removes exactly the consumed bytes, the header stage (h1_parse_msg_hdrs) parses from the start of ibuf and consumes nothing until the section is complete, the end of the message is IDone, a parse error IErr, giving up on a full buffer IGive with hfull read on the request so far. Read from the source map, not proved. This row is about the candidate chain's model. In the implementation semantics the same loop is HapDemux.DStep, stated on HAProxy's own state (offset, b_del, congestion, a full buffer, EOS) and tied to a request by H8k10; no theorem relates DStep and IStepH
- `N10`（nginx，input domain）（docs/pc.md#pc-f03）：Env ⇒ AllFwdableN: every committed request is Fwdable (chosen by the client)
- `N11`（nginx，configuration）（docs/pc.md#pc-f03）：Hh (Host value non-empty), Hp (body parts concatenate), D.lim, proxy_request_buffering on
- `N15`（nginx，input domain）（docs/pc.md#pc78）：PC78, PC-F16: a connection receives at most MAXOFF - 9 bytes in total (length of n_in, every byte recv() returned since the connection opened, over all keep-alive requests; the chunked parser's off_t bound), part of PCNgxConn.Env
- `N16`（nginx，observation choice）（docs/pc.md#pc-f17）：PC-F17: lab maps ELimit to Some NClose: a connection that ends at a resource limit (header buffers exhausted) is observed as the ordinary close of CNStep. limit_close_state and close_state prove the successor state is the one NLClose gives; they do not prove that ending at a limit and closing are the same protocol behaviour. Whether this observation is adequate for the chain profile is decided with P3, not here
- `N17`（nginx 1.31.x，observation choice）（docs/pc-nginx-audit.md#pc85）：PC85, FA-FD: four refusals of nginx 1.31.10 have no IStep refusal: parse_complex_uri failing (400), more than max_headers header lines (494), a header handler failing before the end of the header (400 at that line, IStep refuses only at the end), client_max_body_size exceeded (413). Each ends the connection, so SClose matches it, observed as NClose instead of NMid; nothing is forwarded in any of them. The theorem therefore does not tell a refusal from a close for these four
- `N18`（nginx，upstream environment）（docs/pc-nginx-audit.md#pc87）：PC87, FF: every forward reaches the upstream whole (T10). When ngx_http_upstream_init or ngx_http_upstream_send_request fails, nginx 1.31.10 answers 502 or 504 and keeps the client connection, but no request was forwarded: no IStep step matches that (EAcc would claim a forward, SClose ends the connection the C program keeps). Runs with an upstream failure are outside the theorem
- `N8d3`（nginx 1.31.x，C -> callee）（docs/iv-v5.md#iv45）：IV45, IV46: two ends of the Host check are the environment's and not decisions about the name: ngx_pnalloc gives no memory for the lower-case copy (NGX_ERROR, closed with 500), and ngx_http_set_virtual_server selects no server (it ends the request itself). HostLine and HostCall have no answer for such a run; in nginx both end the connection, which IStep matches by SClose (N17). Which virtual server is selected, and hence the configuration used, is not modelled
- `N8f3`（nginx 1.31.x，C -> callee）（docs/iv-v6.md#iv-f10）：IV52, IV-F10: the environment's part of the header processing (SpecPrhCall.Env): when no server name was set, ngx_http_set_virtual_server finds a server; when the method is CONNECT, allow_connect is off (nginx's default). Where the first fails the call returns NGX_ERROR on every request (env_server), and with allow_connect on nginx accepts a CONNECT request that the model refuses (env_connect); PrhC has no answer there and nothing is concluded. The implementation's semantics takes both as its configuration (N8t3); this row is what the comparison with the connection model needs, which has no allow_connect

**开放义务：**

- `H12`（haproxy 3.5.0，C -> HBStep）：PC37 EnvBack: the implementation environment is closed backwards along C steps; PC98: the conditions and their sources are listed (docs/pc-haproxy-audit.md#pc98); that the C program stays inside them is not shown
- `H8h1`（haproxy 3.5.0，callee）：PC96, PC-F20: http_parse_cont_len_header on an empty value (len = 0) returns what HapHeaders.cl_parse gives (functional correctness only); not proved
- `H8k1`（haproxy 3.5.0，C -> callee）：IV91: the label machine's runs (H8e) take the contracts of five callees of h1_headers_to_hdr_list as hypotheses (te_ok, cl_ok, conn_ok, upg_ok, auth_ok and ccs_wf of h1/theories/HdCBase.v): h1_parse_xfer_enc_header, http_parse_cont_len_header, h1_parse_connection_header, h1_parse_upgrade_header, http_authority_has_forbidden_char. Each says that a call returns and what it writes. H8d does not give cl_ok: it is partial correctness (the call may not return), it is about values of length at least 1, and its C copy has http_harden fixed to 1 while h1/ has the rules and the counters. Reading the machine as a stage (H8k3) takes three facts about the same abstract functions: ccs_wf, ccs_len (Connection and Upgrade values are rewritten at their own length) and ccs_bits (which bits of h1m->flags each leaves alone, and that Transfer-Encoding sets H1_MF_CHNK only with H1_MF_XFER_ENC). IV128 adds ccs_cnt (MachCnt.v): what the Content-Length and Upgrade parsers return does not depend on the counters of http_hdng_chk; only HW_cnt and mcall_cnt use it. All are read from the C code, not proved. MachIncWit.conn_tr is a transcription of h1_parse_connection_header that no proof connects to the C code
- `H8k2`（haproxy 3.5.0，C -> callee）：IV91: h1_headers_to_hdr_list as a function: from the call (allocation of the locals, the initialisation at try_again, the switch on h1m->state) to the label from which H8e starts, for a request at H1_MSG_RQBEFORE; and the trailer call of h1_parse_msg_tlrs, which starts at the header labels with other flags. Also here: a call on an empty buffer waits, and the ending of a trailer section, which MachRun.tlast states from the C code (H1_MF_HDRS_ONLY) and no proof connects to it. For the trailer also the fields in memory (H8k7 is about a request)
- `H8k4`（haproxy 3.5.0，C -> callee）：IV95, IV119, IV131-IV137: h1_process_demux, with h1_recv, the calls from h1_process and h1_rcv_buf, and h1_fastfwd around it, runs as HapDemux.DStep says. That such runs are runs of HapState.HStage, that the offset stays in the buffer, what b_del leaves, and the way from one stage to the next are no longer read but proved of DStep (H8k10), and its body calls follow from the C contract of h1_parse_msg_data (H8g, DemuxObs). Open, by reading (docs/iv-hap-v5.md#iv131): that each pass of the C loop is the DStep named there: which function is called at which h1m->state (next_st: H1_MSG_DATA with H1_MF_CLEN is a counted body and without it the end), with ibuf at the offset total; that b_del removes total octets when the call does not fail; the flags for congestion, error and EOS; the output-full reset of h1_postparse_req_hdrs (rk); that a full ibuf (buf_room_for_htx_data = 0) is what makes a waiting stage an error, which for the body is what the C contract does not say (FULL, WAIT of DemuxObs); that at a body call the memory holds the caller's buffer and the HTX message has no error flag (Holds, clean; both proved after a call that ends BOk). The room in the HTX message is not in the state: the exits for want of it are nondeterministic (HapDemux.room: RmHead, RmUndo, RmHeadBig, RmTlr, RmTlrBig, and DNoStream for h1s_new_sc), and that they cover the C branches named there is read (docs/iv-hap-v5.md#iv-f42). For the header and trailer stages also H8k2
- `H8k5`（haproxy 3.5.0，C -> callee）：IV101, IV121-IV130: the header call that resumes after a wait. The semantics of these calls is H8k9. Open: (1) that the C function, called with a saved h1m->state other than H1_MSG_RQBEFORE, does what MachInc.mcall says: the switch enters the label of the saved state at h1m->next with restarting and skip_update set, the labels then only check (srun), and goto restart parses the section again from start with h1m->flags masked by H1_MF_RESTART_MASK (H8e begins at a request-line label of a first call only), with the memory of H8k7 at its return; the caller passes the buffer and h1m as the last call left them in HapDemux (that the C caller does is H8k4), and a call that finds the parser at its start does not need this row (MachDemux.call_fresh); (2) for runs in which a waiting call rewrote Connection or Upgrade, or kept H1_MF_CONN_CLO or H1_MF_CONN_KAL, how the result relates to one call on the octets received: it can differ (MachIncWit.rewritten), so what is open is by how much. That the rewriting is idempotent, which this row asked for before, is false for the transcription conn_tr (conn_twice)
- `H8k6`（haproxy 3.5.0，C -> callee）：IV-F30, IV115: the position recorded with an error of a size line or of the CRLF after the data. HapState.SSizeErr and SCrlfErr allow any position a negative return value stands for: that there is an error is exact, where is an over-approximation. The public contracts of the body functions keep this over-approximation on every path (IV-F37): chunk_post and data_post say that there is a position, not which. Inside the proof of the general path (h1_parse_chunk) the position built is the start of the element that failed, not the octet (HapBody.br_size_err0, br_crlf_err0), and h1_parse_msg_data may then write 0 over it when the buffer is full and the size line failed; that construction is not in the conclusion. Open: a contract that gives the position, and h1_parse_full_contig_chunks, which records the octet itself (its specification is assumed, H8k8), so the position C reports for the same octets depends on which path read them. A parse error of the header section carries the position the C code writes (body_head, FErr); a refusal by the checks after the parser carries that of the parameter mpost (H8f)
- `H8k8`（haproxy 3.5.0，C -> callee）：IV111, IV120: the specifications assumed of the six functions that the body functions call. h1_parse_full_contig_chunks (the fast path on contiguous chunks) is a BodyRun like the general path, from a size line. h1_copy_msg_data appends to the HTX message a prefix of the octets asked for and keeps the octets that follow; it may lose those it took, since it can swap the two buffers. b_slow_realign_ofs puts the same octets at the offset asked for. buf_room_for_htx_data and htx_used_space return a number, of which nothing is assumed, and change nothing. htx_set_eom changes no payload and flags no error. The HTX message is an abstract predicate with its payload; its blocks are not described. Read from the C code (docs/iv-hap-v3.md#iv111), not proved
- `N13`（nginx 1.31.x，C -> IStep）：PC78: the environment of the C program is PCNgxConn.Env (every committed request Fwdable, at most MAXOFF - 9 bytes received in total over the connection) on the IStep state it corresponds to; PC87: the sources of the conditions are listed (docs/pc-nginx-audit.md#pc87): AllFwdableN is the client's, the byte bound is stronger than the per-chunk check of ngx_http_parse_chunked, and an upstream that fails is outside (N18); that the C program stays inside Env is not shown
- `N8d5`（nginx 1.31.x，C -> callee）：IV-F09: the server name in r->headers_in.server and port. line_host_wins and header_host_else choose the effective name in the reference reader; server_bytes gives the bytes that one call of ngx_http_process_host stores. The handlers' state hst has neither field, so that the two stored fields are the chosen name after the request line and all the headers is not stated by any theorem, and the selection of the server is not a refinement. No conclusion of the connection model uses it: its decision does not read the server name
- `N8n`（nginx 1.31.x，callee）：PC57, PC67: NGX_AGAIN on a full buffer that cannot grow (large_client_header_buffers): nginx answers 414/494 and closes, while c_req waits on the same stream (caller_classify); limit_abs_close holds only under LimitAsClose, an abstraction P3 has to fix, and limit_not_reject shows a refusal cannot be matched; for the Profile branch; at the connection level the implementation's limit close ends in NLClose's successor (PCNgxConn.close_state, PC-F14), but which observation the limit has is P3's
- `N8t2`（nginx 1.31.x，C -> callee）：IV-F15: the length of the server name in the request state (rq_srv) is free. HostStep and HeadStep leave any length that the rule Srv allows, and the instances take any_srv, which allows all. So the semantics over-approximates: every run with the length that nginx has is among its runs. The length is read by ngx_http_process_host, to keep a name already stored, and by ngx_http_process_request_header, to look for a server when there is none; no observation of JRun shows it, where the server lookup can only succeed and allow_connect has one value (result_det). To show: that the length nginx stores is line_host after the Host check and the Host line's otherwise (the rule srv_read, written from the source and not proved of it), with N8d5 the bytes too. Until then no result about the server's name or the choice of the server follows
- `N8u2`（nginx 1.31.x，callee）：IV-F19: not proved of the runs from bytes: that a stream has a run WRun or CallerRun that is done (run_exists and run_exists_c are about the stages JRun, on given header lines), and that two runs on one stream have the same result when one of them is a refusal or an HTTP/0.9 request. For two accepted requests with a header it is proved (IV169, IVSettled.ngx_settled in implementations/interfaces, from Calls alone): the same observation, body and rest, however the bytes came

**人工信任边界（人工审查与经验检查）：**

- `H5`（haproxy 3.5.0，C -> HBStep）（docs/pc-haproxy-audit.md#pc93）：PC33 InitCorr: a new stream projects to hinit; PC93: reviewed against haproxy 3.5.0 (implementations/haproxy/pc-source/source-map.tsv), config C-H2 (no h2 upgrade, no ssl, no proxy-protocol)
- `H6`（haproxy 3.5.0，C -> HBStep）（docs/pc-haproxy-audit.md#pc94）：PC34 InternalPres: scheduler, task and buffer-management steps leave the projection unchanged; PC94: reviewed against haproxy 3.5.0; the bytes moved from ibuf into the stream's HTX stay in h_buf until the request ends (FF)
- `H7`（haproxy 3.5.0，C -> HBStep）（docs/pc-haproxy-audit.md#pc95）：PC35 ObsStepSim: rcv_buf, h1_parse_msg_hdrs and the stream close are HBStep steps; PC95: reviewed against haproxy 3.5.0; the stream starts after the header section, HAcc commits at the end of the message (H14a)
- `H8`（haproxy 3.5.0，callee）（docs/pc.md#pc-f01）：PC96, PC106: the C parser is contained in graph HapReq.hap_req: the composition of H8a-H8j (five function contracts proved, one by reading; the staged composition proved on the model of the calls (H8i), the C loop being that model is a manual bridge (H8j); the body functions proved up to six callees (H8g, H8k8), their caller (its semantics is proved to give runs of a request, H8k10; that the C code runs so is H8k4) and the empty Content-Length value open, and for h1_headers_to_hdr_list its callees, its entry, a call that resumes after a wait and the octets of the fields open (H8k1, H8k2, H8k5, H8k7), its reading as a stage proved on the label machine (H8k3); termination outside the claim (H8h2 the general theorem, H8h3 the premise that a C call that does not return makes no observable step))
- `H8f`（haproxy 3.5.0，callee）（docs/pc-haproxy-audit.md#pc96）：PC96: h1_process_req_vsn and h1_postparse_req_hdrs (src/h1_htx.c: only HTTP/1.0 and 1.1, CONNECT without body, the CL/TE decision) and the three checks of h1_handle_headers (HapReq.mux_ok) are what HapReq.hap_req does after the header section; transcribed by hand, the hap_dev witnesses were run on haproxy 3.5.0
- `N5`（nginx 1.31.x，C -> IStep）（docs/pc-nginx-audit.md#pc83）：PC74: ngx_http_init_connection and the first ngx_http_wait_request_handler give PCNgxConn.IInit (empty buffer, request-line caller at its start); PC83: reviewed against nginx 1.31.10 (implementations/nginx/pc-source/source-map.tsv S01 S02), under config C2 (no ssl, http2, quic or proxy_protocol on the listener)
- `N6`（nginx 1.31.x，C -> IStep）（docs/pc-nginx-audit.md#pc84）：PC75: every C step other than recv, the decisions and close is an IStep internal step (a parser call that waits, ngx_http_alloc_large_header_buffer, a body filter take or buffer reuse, a phase hand-over) or leaves the IStep state unchanged (event loop, timers, allocation); PC84: reviewed against nginx 1.31.10 (source-map.tsv, rows with audit N6); Expect: 100-continue writes to the client and is silent here (FE)
- `N7`（nginx 1.31.x，C -> IStep）（docs/pc-nginx-audit.md#pc85）：PC77: recv, the refusals (ngx_http_finalize_request with an error), the forward (ngx_http_proxy_create_request) and the closes of nginx are the labelled IStep steps; IStep reads Host, method and target at the decision on the whole buffer (the C code at the end of the line); PC85: reviewed against nginx 1.31.10 (source-map.tsv, rows with audit N7); four refusals of the C program have no IStep refusal and are matched by SClose (N17)
- `N8d4`（nginx 1.31.x，IStep -> PES）（docs/iv-v5.md#iv49）：IV49: HostLine => nh_pes_s is not one checked term: HostOf HostLine is a theorem of the one-kernel build (Rocq 9.1.1), nh_pes_s one of the dune build with the premise HostOf HostR (docs/pc-cross-build.tsv, X4). At HostR := HostP V the dune build supplies the interface itself (nh_pes_sp). Same limits as N8k4
- `N8f4`（nginx 1.31.x，C -> callee）（docs/iv-v9.md#iv81）：IV53, IV66, IV67, IV81: by reading: content_length_n is -1 and chunked is 0 as ngx_http_alloc_request sets them, and nothing writes them before; the two units' structs name the same fields of the same request (layout-matrix.tsv). No longer by reading: that ngx_http_process_request_header is called right after the empty line, and only there (SemCaller.head_steps), and that the record it is called on is then the function of the stream and the stored lines (IVNgxCallerRun.prh_input). That the record meets IVNgxPrh.AtHeaders is IVNgxState.run_at_headers; what the shared memory holds in a field is SemLink.first_value
- `N8f5`（nginx 1.31.x，IStep -> PES）（docs/iv-v6.md#iv59）：IV59: PrhC => nh_pes_p is not one checked term: PrhOf PrhC is a theorem of the one-kernel build (Rocq 9.1.1), nh_pes_p one of the dune build with the premise PrhOf PrhR (docs/pc-cross-build.tsv, X5). At PrhR := PrhP PCall the dune build supplies the interface itself (nh_pes_pp). Same limits as N8k4
- `N8h`（nginx 1.31.x，callee）（docs/ex.md）：a VST function contract read as a relation on executions: done by execution only for the request line (N8c); for the others it is a reading of partial correctness
- `N8i3`（nginx 1.31.x，C -> callee）（docs/iv-v3.md#iv26）：IV26: at run time cmcf->headers_in_hash is a table as ngx_hash_init builds it, holding exactly the rows of ngx_http_headers_in that the build compiles in, and is looked up with the lowercase name and its hash; the 32 rows and the uses of the array and the hash are compared with the source (pc-source/headers-in-table.tsv), ngx_http_init_headers_in_hash and ngx_hash_init are read by hand
- `N8i4`（nginx 1.31.x，C -> callee）（docs/iv-v9.md#iv81）：IV23, IV27, IV64, IV65, IV81: what the handler calls in the header loop rest on by reading: ngx_http_alloc_request zeroes the request (that zeroed fields are the shared memory of SpecHeadersIn.hst0 is proved, SemLink.new_state); a handler call of the loop's contract is a call of that handler's contract on this element and this request (the loop's contract names the handler and the element, not what it did), and the loop ends at that call if and only if the handler refused (the contract has both ends and does not tie them to the return code), which are the premise SemCaller.Handled; a name without a handler in the loop's table has none in the lookup of Handle1; ngx_http_read_request_header and ngx_http_alloc_large_header_buffer, called between two lines, write none of the shared fields, and neither does a handler of a field it does not own. No longer by reading: one lookup and at most one call per stored line, in order, before the next call of the parser, with no iteration after the one that ends the loop (SemCaller.loop_order, from the loop's contract alone); that an iteration without a read leaves the fields (SemCaller.fields_kept); that each call finds what the one before left (SemLink.lines_state, N8i6). max_headers and allocation failures end the connection before the end of the header (N17)
- `N8i5`（nginx 1.31.x，IStep -> PES）（docs/iv-v4.md#iv-f05）：IV-F05: SemHand.c_contracts => nh_pes_h is not one checked term: HandlerContracts at Call := CCall Rest, Disp := gDisp T is a theorem of the one-kernel build (Rocq 9.1.1), nh_pes_h one of the dune build with the premise HandlerContracts on Call Disp (docs/pc-cross-build.tsv, X2; scripts/check-cross-build.py compares the interface's files). That the two Rocq versions read them alike, and the application itself, are by review, until IV-IV
- `N8j2`（nginx 1.31.x，C -> callee）（docs/iv-v9.md#iv81）：IV31, IV33, IV63, IV81, IV83: nginx has no field for the target as received; the target is a ghost observation, read off the pointers and equal to the input history. For every run of the contract of ngx_http_process_request_line on a new request, the line read in any pieces and moved or not, the request handed to the header loop holds the line's bytes, method, version and pointers of one parse of the buffer, the Host check accepted on them, and the header loop's buffer and position are those (SemCaller.line_steps); on these bytes the target is that of the stream (IVNgxCallerRun.target_continuity). By reading: the bytes and the pointers do not change from there to the use of the target; the request starts at the start of its buffer (a pipelined request does not)
- `N8j3`（nginx 1.31.x，IStep -> PES）（docs/iv-v4.md#iv39）：IV39: CTarget => nh_pes_t is not one checked term: TargetOf CTarget is a theorem of the one-kernel build (Rocq 9.1.1), nh_pes_t one of the dune build with the premise TargetOf TgtR (docs/pc-cross-build.tsv, X3). At TgtR := TargetP the dune build supplies the interface itself (nh_pes_tp). Same limits as N8k4
- `N8k2`（nginx 1.31.x，C -> callee）（docs/iv-v9.md#iv81）：IV14, IV15, IV68, IV81, IV88: ngx_http_process_request and ngx_http_read_early_body, which run between ngx_http_process_request_header and ngx_http_handler, do not write r->headers_in.connection_type, r->http_version or r->method (read by hand; no direct assignment to the fields lies there, pc-source/keepalive-writes.tsv); at the entry r->internal is 0, r->keepalive is 0 and the connection log is a separate object. That ngx_http_process_request_header leaves in the request the three fields of the state it was called on is proved (SemKeep.prh_keeps, SemLink.prh_to_close), and that they are then the represented fields of the close decision (IVNgxState.run_state_rep). In the caller CStep, whose order of these calls is this reading, r->keepalive is then the decision on the method and version of the stream's line and the stored lines (IVNgxCallerRun.close_source)
- `N8k3`（nginx 1.31.x，C -> IStep）（docs/iv-v2.md#iv18）：IV18: after ngx_http_handler nothing sets r->keepalive again; 15 assignments clear it (keepalive_requests, keepalive_time, worker exit, error responses, ...; pc-source/keepalive-writes.tsv). Such an early close is the parameter early or an SClose step, which IStep allows in every state; when it happens is configuration, time or the response, not proved
- `N8k4`（nginx 1.31.x，IStep -> PES）（docs/iv-v3.md#iv-f03）：IV-F03: KaRun => CloseK => nh_pes_k is not one checked term: the first implication is a theorem of the one-kernel build (Rocq 9.1.1), nh_pes_k one of the dune build with the premise KeepaliveOf KR. Both builds compile the same files for the interface (docs/pc-cross-build.tsv, scripts/check-cross-build.py); that the two Rocq versions read them alike, and the application itself, are by review, until IV-IV
- `N8o5`（nginx 1.31.x，callee）（docs/pc.md#pc-f12）：PC-F12, IV81, IV90 body: no body, Content-Length (wait: CWaitLen; done: BALength) or chunked (kcall ends OK, AGAIN, done or OInval: kcall_rc proves the codes); that these are all the answers of the chunk parser is proved (IVNgxCallerRun.chunk_cases), and that a caller in the body has a step or waits for bytes (caller_progress); that the filters take no other exit, and that no caller-side limit applies to the body, is a reading
- `N8u3`（nginx 1.31.x，callee）（docs/iv-final.md#iv-f20）：IV-F20: endings that are recorded and not described (IVNgxCaller.outcome OUnknown): an error of ngx_http_process_request_uri (the contract gives the return code; the function refuses a URI it cannot normalise, with 400, and ends on no memory, with 500), an error of ngx_http_set_virtual_server (no memory, a failed regex, a name other than the one negotiated by TLS), and CutAfter, any end after the header loop that is not in the semantics (the checks of ngx_http_process_request, the phases, client_max_body_size, a failed read of the body). The timeout of the read event (408), which both contracts give before their loop, is no step of CStep at all. No result says which requests end so, so a refusal by one of them is not told from an interruption
- `H9`（haproxy 3.5.0，source）（implementations/haproxy/scripts/difftest）：extraction and goto removal of the parser agree with the source
- `N9`（nginx 1.31.x，source）（implementations/nginx/difftest）：hand copies of nginx functions agree with the source

**机器证明：**

- `G1`（closed）：`PCEvid.evidence_sufficient` `PCEvid.evidence_to_profile` `PCEvid.evidence_reach`
- `G2`（closed）：`PCEvid.evidence_par`
- `G3`（closed）：`PCEvid.evidence_contract` `PCCore.contract_sim` `PCCore.contract_crash`
- `H1`（closed）：`PCHap.hap_backend_conforms`
- `H12g`（closed）：`PCHapImpl.igave_envback`
- `H16g`（closed）：`PCHapImpl.hap_stage_evidence_gave`
- `H2`（closed）：`PCEvidHap.hap_impl_profile`
- `H3`（closed）：`PCEvidHap.hap_contract_profile` `PCEvidHap.hbstepg_graph`
- `H5m`（closed）：`PCHapImpl.istep_init`
- `H6m`（closed）：`PCHapImpl.istep_internal`
- `H7m`（closed）：`PCHapImpl.istep_obs`
- `H8a`（hap:main）：`Verif_line.body_line` `Verif_line.line_post_ret` `Bridge.c_line_ok` `Bridge.c_line_complete`
- `H8b`（hap:main）：`Verif_hex2i.body_hex2i` `SameAsOriginal.same_hex2i`
- `H8c`（hap:main）：`Verif_ext.body_ext` `Bridge.c_ext_cand`
- `H8d`（hap:main）：`Verif_clen.body_clen` `Verif_clen.clen_post_ret` `Bridge.c_clen_cand`
- `H8e`（hap:h1）：`H1Main.body_ok` `H1Run.rq_hdrs_ok`
- `H8g`（hap:main）：`Verif_buf.body_crlf` `Verif_size.body_parse_chunk_size` `Verif_chunk.body_parse_chunk` `Verif_chunks.body_parse_msg_chunks` `Verif_data.body_parse_msg_data` `SameAsOriginal.same_buf` `SameAsOriginal.same_body` `BodyObs.data_pre` `BodyObs.data_run` `BodyObs.data_done` `BodyObs.ends_ok` `BodyObs.ends_err` `BodyObs.ends_limit` `DemuxObs.demux_body_pre` `DemuxObs.body_call` `DemuxObs.demux_body_step`
- `H8h2`（closed）：`PCCore.conforms_stop` `PCCore.conforms_diverge`
- `H8i`（closed）：`PCHapStage.stage_graph` `PCHapStage.sinv_go` `PCHapStage.stage_fin` `PCHapStage.stage_err` `PCHapStage.stage_wait` `PCHapStage.kcall_go` `PCHapStage.hap_req_head` `PCHapStage.lres_step`
- `H8k10`（closed）：`HapDemuxSem.demux_sem` `HapDemuxSem.point_account` `HapDemuxSem.inc_point` `HapDemuxSem.point_inc` `HapDemuxSem.qat_run` `HapDemuxSem.qat_done` `HapDemuxSem.offs_in` `HapDemuxSem.call_decr` `HapDemuxSem.call_next` `HapDemuxSem.step_ground` `HapDemuxSem.end_cause` `HapDemuxSem.end_final` `HapDemuxSem.demux_done` `HapDemuxSem.demux_quiet` `HapDemuxSem.demux_same`
- `H8k11`（hap:h1）：`MachDemux.mach_demux` `MachDemux.mach_comes_back` `MachDemux.mach_demux_done` `MachDemux.mach_demux_same` `MachDemux.call_fresh` `MachDemux.run_ok` `MachDemux.run_ok_recvd` `MachDemux.run_refused` `MachDemux.run_limited` `MachDemux.run_cut` `MachDemux.run_no_stream` `MachDemux.run_undone` `MachDemux.room_choice` `MachFinal.mach_reports` `MachFinal.mach_history` `MachFinal.mach_returned` `MachFinal.mach_quiet_exact` `MachFinal.mach_quiet_same` `MachFinal.in_one` `MachFinal.in_pieces` `MachFinal.counted` `MachFinal.no_body` `MachFinal.reported_not_returned` `MachFinal.body_refused` `MachFinal.trailer_refused` `MachFinal.body_limited`
- `H8k12`（closed）：`HapFinal.reports_history` `HapFinal.reports_buffer` `HapFinal.reports_rest` `HapFinal.reports_returned` `HapFinal.quiet_returned` `HapFinal.quiet_reports` `HapFinal.quiet_exact` `HapFinal.quiet_same`
- `H8k3`（hap:h1）：`MachStage.mach_ok` `MachStage.mach_total` `MachStage.mach_fun` `MachStage.HW_good` `MachStage.HW_own` `MachStage.TW_own` `MachStage.body_head` `MachObs.mach_result` `MachObs.mach_finished` `MachObs.mach_progress` `MachObs.mach_fit` `MachObs.mach_ready` `MachWit.wit_cfg` `MachWit.mach_head_ex` `MachWit.mach_live` `MachWit.mach_run`
- `H8k7`（hap:h1）：`MachBuf.HW_table` `MachBuf.fpost_buffer` `MachBuf.fields_read` `MachBuf.body_fields` `MachBuf.head_return`
- `H8k9`（hap:h1）：`MachInc.mach_inc_ok` `MachInc.mcall_cases` `MachCnt.HW_cnt` `MachCatch.mach_quiet_ok` `MachCatch.mach_catchup` `MachCatch.mach_wait_not_done` `MachCatch.mcall_total` `MachCatch.mcall_fun` `MachCatch.mcall_cnt` `MachIncWit.conn_cfg` `MachIncWit.wit_cnt` `MachIncWit.conn_twice` `MachIncWit.resumed` `MachIncWit.cut_in_line` `MachIncWit.delayed` `MachIncWit.not_prompt` `MachIncWit.rewritten`
- `H8l`（closed）：`HapClen.clen_scan_shape` `HapClen.clen_ret_ok` `HapClen.clen_ret_det` `HapChunk.size_line_shape` `HapChunk.size_ret_ok` `HapChunk.crlf_scan_ok` `HapObs.hrun_account` `HapObs.hrun_done` `HapObs.hrun_result` `HapObs.hrun_err_final` `HapObs.stage_err_keeps` `HapObs.stage_wait_keeps` `HapObs.hrun_streamed` `HapWit.toy_ok` `HapWit.wit_same` `HapWit.wit_count` `HapWit.wit_err` `HapObs.hstage_progress` `HapObs.hstage_kind` `HapWit.toy_total` `HapWit.toy_fun` `HapWit.mute_ok` `HapWit.mute_empty` `HapWit.mute_runs` `HapBodyObs.run_ready` `HapBodyObs.run_fits` `HapBodyObs.call_extends` `HapBodyObs.toy_fit` `HapBodyObs.wit_call` `HapInc.inc_account` `HapIncObs.inc_run` `HapIncObs.inc_done` `HapIncObs.inc_done_history` `HapInc.inc_rest` `HapInc.quiet_done` `HapIncObs.quiet_req` `HapIncObs.quiet_result` `HapInc.wait_not_done`
- `H8m`（closed）：`HapCandFns.xscan_cand` `HapCandFns.size_line_cand` `HapCandFns.clen_call_cand` `IVHapCand.cand_ok` `IVHapCand.run_hap_req` `IVHapCand.cand_witness`
- `N1`（closed）：`PCNginxComp.nginx_comp_conforms`
- `N13m`（closed）：`PCNgxConn.conn_envback`
- `N14`（closed）：`PCNgxConn.ngx_conn_evidence` `PCNgxConn.ngx_conn_profile`
- `N2`（closed）：`PCEvidNginx.ngx_impl_profile`
- `N3`（closed）：`PCEvidNginx.ngx_contract_profile` `PCEvidNginx.cnstepg_graph`
- `N5m`（closed）：`PCNgxConn.conn_init`
- `N6m`（closed）：`PCNgxConn.conn_internal`
- `N7m`（closed）：`PCNgxConn.conn_obs` `PCNgxConn.close_state`
- `N8`（closed）：`PCNgxDecide.idec_graph` `PCNgxDecide.ngx_idec_profile` `CallerHandoff.unified_c_req` `CallerCompose.line_c_req` `PCNgxCover.idecx_graph` `PCNgxCover.caller_graph` `PCNgxCover.ngx_caller_profile` `PCNgxCover.header_caller_err` `PCNgxCover.lh_split`
- `N8a`（unit:ngx_http_parse_request_line-proof-1.31.10）：`Verif_request_line.body_ngx_http_parse_request_line`
- `N8b`（unit:ngx_http_process_request_line-proof）：`Verif_process_line_proj.run_proj` `Verif_process_line_proj.run_headers_stream`
- `N8c`（e2e）：`ExE2E.nginx_c_exec_rl_ret`
- `N8d`（e2e）：`SemHost.check_contract` `SemHost.check_total` `SemHost.host_line` `HostLink.host_line_of` `SemHost.host_line_total`
- `N8d1`（closed）：`IVNgxHost.host_contract` `IVNgxHost.host_graph` `IVNgxHost.host_reference` `IVNgxHost.accepted_hosts` `IVNgxHost.line_host_wins` `IVNgxHost.header_host_else` `IVNgxHost.two_hosts`
- `N8d2`（unit:ngx_http_validate_host-proof）：`Verif_host.body_ngx_http_validate_host`
- `N8e`（unit:ngx_http_process_request_headers-proof）：`Verif_prh.body_ngx_http_process_request_headers` `PrhHand.headers_entry` `PrhHand.headers_exit`
- `N8f`（e2e）：`SemPrh.prh_fields` `SemPrh.prh_call` `SemPrh.prh_call_total` `PrhLink.prh_contract_c` `PrhLink.prh_total_m`
- `N8f1`（closed）：`IVNgxPrh.prh_contract_m` `IVNgxPrh.at_rep` `IVNgxPrh.handed_over` `IVNgxPrh.record_at`
- `N8f2`（unit:ngx_http_process_request_header-proof）：`Verif_prh_header.body_ngx_http_process_request_header`
- `N8g`（unit:ngx_http_request_body_chunked_filter-proof）：`RbHand.kcalls_proj`
- `N8i`（e2e）：`SemHand.unique_call` `SemHand.conn_call` `SemHand.line_call` `HandLink.hand_contract_c` `HandLink.hand_total_c` `SemHost.host_call` `SemHost.host_call_total` `HostLink.hand_contract_ch` `SemPrh.ua_call` `SemPrh.proxy_call` `SemPrh.last_two` `SemPrh.call_total_c` `PrhLink.hand_contract_all` `PrhLink.hand_total_all`
- `N8i1`（closed）：`IVNgxHand.unique_refines` `IVNgxHand.connection_refines` `IVNgxHand.lines_refine` `IVNgxHand.hand_contract`
- `N8i10`（closed）：`IVNgxAgent.value_clean` `IVNgxState.caller_lines` `IVNgxState.trim_zline`
- `N8i6`（e2e）：`StateMem.plain_state` `StateMem.conn_state` `StateMem.ua_state` `StateMem2.unique_state` `StateMem2.proxy_state` `StateMem2.host_state` `StateMem.plain_state_body` `StateMem.conn_state_body` `StateMem.ua_state_body` `StateMem2.unique_state_body` `StateMem2.proxy_state_body` `StateMem2.host_state_body` `StateCs.same_structs`
- `N8i7`（unit:ngx_http_process_host-proof）：`Verif_process_host.body_ngx_http_process_host`
- `N8i8`（unit:ngx_http_process_connection-proof）：`Verif_ua.body_ngx_http_process_user_agent`
- `N8i9`（unit:ngx_http_process_unique_header_line-proof）：`Verif_proxy.body_ngx_http_process_proxy_connection`
- `N8j`（e2e）：`SemTarget.c_target` `TargetLink.c_target_of` `SemTarget.c_target_total` `SemTarget.c_target_ex`
- `N8j1`（closed）：`IVNgxTarget.target_contract` `IVNgxTarget.target_graph` `IVNgxTarget.reach_hist` `IVNgxTarget.caller_contract` `IVNgxTarget.origin_uri` `IVNgxTarget.absolute_uri` `IVNgxTarget.target_uri_of` `IVNgxTarget.accepted_form`
- `N8k`（e2e）：`KeepLink.keepalive_close` `KeepLink.close_contract` `KeepLink.accepted_closes`
- `N8k1`（unit:ngx_http_handler-proof）：`KaRun.handler_runs` `KaRun.ka_run_model` `KaWit.ka_run_exact`
- `N8l`（closed）：`PCNgxFinal.kcall_rc` `PCNgxFinal.crejbody_vacuous` `PCNgxFinal.kloope_step` `PCNgxFinal.body_err` `PCNgxFinal.chunked_err_at`
- `N8m`（closed）：`PCNgxFinal.caller_cover2` `PCNgxFinal.caller_classify` `PCNgxFinal.caller_unproved` `PCNgxFinal.wait_line_more` `PCNgxFinal.wait_hdr_more` `PCNgxFinal.wait_len_more` `PCNgxFinal.wait_sim` `PCNgxFinal.ngx_caller_profile2`
- `N8o1`（e2e）：`SemCaller.line_steps` `SemCaller.line_sure`
- `N8o2`（e2e）：`SemCaller.line_steps` `SemCaller.line_sure`
- `N8o3`（e2e）：`SemCaller.head_steps` `SemCaller.head_sure` `SemCaller.empty_not_cut`
- `N8o4`（e2e）：`SemCaller.loop_order` `SemCaller.handled_lines`
- `N8p`（closed）：`PCNgxConn.conn_internal`
- `N8q`（e2e）：`PrhLink.local_contracts_all` `PrhLink.hand_contract_all` `PrhLink.hand_total_all`
- `N8r`（closed）：`IVNgxState.joint_local` `IVNgxState.joint_refines` `IVNgxState.joint_exists` `IVNgxState.joint_accepts` `IVNgxState.run_at_headers` `IVNgxState.run_prh` `IVNgxState.run_state_rep` `IVNgxState.head_wf` `IVNgxState.line_kept`
- `N8r1`（e2e）：`StateLink.joint_refines_c` `StateLink.joint_exists_c` `StateLink.wire_idec_c` `SemLink.new_state` `SemLink.call_state` `SemLink.lines_state` `SemLink.first_value` `SemLink.prh_to_close` `StateLine.line_to_state`
- `N8s`（closed）：`IVNgxObs.body_at_obs` `IVNgxObs.idec_obs` `IVNgxObs.raw_decides` `IVNgxObsConn.step_obs` `IVNgxObsConn.run_obs` `IVNgxObsConn.raw_runs`
- `N8t`（closed）：`IVNgxSemCall.dispatch_refines` `IVNgxSemRun.run_is_fun` `IVNgxSemRun.run_exists` `IVNgxSemRun.run_det` `IVNgxSemObs.obs_state` `IVNgxSemObs.accepted_request` `IVNgxSemObs.result_det` `IVNgxSemObs.wire_example`
- `N8t1`（e2e）：`SemLink.calls_c` `SemLink.run_is_fun_c` `SemLink.obs_state_c` `SemLink.accepted_request_c` `SemLink.result_det_c` `SemLink.run_exists_c`
- `N8t3`（closed）：`IVNgxReqState.jrun_mono` `IVNgxSemObs.connect_configured`
- `N8t4`（closed）：`IVNgxState.wire_idec` `IVNgxState.target_of_calls`
- `N8u`（closed）：`IVNgxCallerRun.line_continuity` `IVNgxCallerRun.lobs_continuity` `IVNgxCallerRun.host_continuity` `IVNgxCallerRun.target_continuity` `IVNgxCallerRun.caller_order` `IVNgxCallerRun.prh_input` `IVNgxCallerRun.body_source` `IVNgxCallerRun.close_source` `IVNgxCallerRun.line_cases` `IVNgxCallerRun.head_cases` `IVNgxCallerRun.chunk_cases` `IVNgxCallerRun.caller_progress` `IVNgxCallerRun.caller_refines` `IVNgxCallerRun.pieces_example` `IVNgxCallerRun.cut_where` `IVNgxCallerRun.cut_line_waits` `IVNgxCallerRun.done_outcome`
- `N8u1`（e2e）：`StateLine.line_to_state_at` `SemCaller.line_steps` `SemCaller.head_steps` `SemCaller.fields_kept` `SemCaller.caller_refines_c` `SemCaller.close_source_c` `SemCaller.contracts_refine`
- `N8y`（closed）：`PCNgxFinal.idecy_graph`
- `P0`（closed）：`PCNginxHap.nh_domh` `PCNginxHap.nh_writes`
- `P1`（closed）：`PCEvidNginx.nh_impl_profile` `PCNginxHap.nginx_hap_conforms`
- `P4`（closed）：`PCNgxHapStage.nh_stage_profile_dis`

**非空性证据（不计入依赖）：**

- `P4w`（nginx+haproxy，IStep ‖ IStepH）（PCNgxHapStageRun.nh_stage_witness PCNgxHapStageRun.nh_stage_witness_dis）：PC-F23: non-emptiness evidence of P4 (registered as a witness of P3): a reachable run of IStep ‖ IStepH (function-model contracts, which satisfy LocalContracts) with two synchronised forwards, HAProxy reading the first request over two deliveries by stage calls and committing both, inside Env ∧ IGave
- `N14w`（nginx，IStep (witness)）（PCNgxConnRun.conn_witness PCNgxConnRun.conn_witness_profile）：PC-F15: a reachable IStep run from IInit inside Env, with the five local relations at their function models (PCNgxDecide.gHost … gClose, lc_graph), early never true, full false: a POST with Content-Length is committed and forwarded, the request line waits once between two receives, and a second keep-alive request is committed before the close; its projection is a CNStep run with the same labels. Shows N14 is not vacuous; says nothing about the C program

**辅助证据（不计入依赖）：**

- `P2`（nginx+haproxy，ParNH）（PCNginxHapRun.nginx_hap_witness PCNginxHapRun.nginx_hap_witness_frozen）：PC-F04: a reachable ParNH run in both domains with two forwarded and two committed requests
- `P4e`（nginx+haproxy，IStep ‖ IStepH -> chain）（PCNgxHapStage.nh_stage_profile）：PC109: the same composition on Env ∧ IEnv, before the discharge: HAProxy's side keeps qw_ok (H13) as a premise; not on the path of P3 (auxiliary)
- `N8w`（nginx，IDec）（PCNgxDecide.idec_acc09 PCNgxDecide.idec_rej PCNgxCover.idec_acc11）：IDec is not empty: an HTTP/1.1 request forwarded through line, header, handlers, process_request_header, no body and keep-alive (PC-F09); an HTTP/0.9 acceptance; a request-line refusal; all at the function models (lc_graph)
- `N4`（nginx，projection）（PCEvidNginx.a1_reads）：PC32: a1 reads k_fwd, k_tail, k_fclosed, length of n_in, n_pos, n_reqs, n_closed
- `H4`（haproxy，projection）（PCEvidHap.relh_gave PCEvidHap.relh_net）：PC32: RelH does not read h_gave and keeps holding when h_net moves within its bounds
- `G5`（any，I -> M）（PCEvid.evidence_not_necessary）：the obligations are sufficient, not necessary
- `G6`（any，I -> M）（PCEvidKit.case_conforms PCEvidKit.case_reach PCEvidKit.case_internal_pi PCEvidKit.case_profile PCCases.hap_case_profile PCCases.ngx_case_conn）：PC114: one case interface (PCEvidKit.Case: state, events, label, projection, invariant, environment, Evidence) with the generic conformance, reach and profile theorems; instances for nginx (PCCases.ngx_case) and HAProxy (PCCases.hap_case) give back the existing component theorems
- `G7`（any，callee）（PCStaged.staged_graph PCStaged.grun_inv PCStaged.sinvg_go PCStaged.sinvg_stop PCHapStagedInst.hap_staged PCHapStagedInst.hap_staged_graph PCHapStagedInst.hap_sinv_sinvg）：PC115: one staged-parsing interface (PCStaged.StagedContract: initial residual, consuming call, stopping call) gives that every decision of a run of stage calls is the whole-input parser's on history ++ buffer (incremental parsing correctness); HAProxy's scall is an instance (PCHapStagedInst.hap_staged)
- `P4p3`（nginx+haproxy，IStep ‖ IStepH -> chain (Profile 3.0)）（PCFinal.pcf_nh_p3 PCFinal.pcf_p3o45）：PC137: P4 read in Profile 3.0: the ordered observations of IStep ‖ IStepH (classified by P3Chain.jio) are included in those of the joint profile JStepL on Env ∧ IGave; one-way, no converse; P3-O45: the same with P3's instance P3NgxChain.conn_hap_p3, its HAProxy Evidence premise supplied by hap_stage_evidence_gave
- `P5`（nginx+haproxy，IStep ‖ IStepH -> PES）（IVNgxTargetPES.nh_pes_t IVNgxHostPES.nh_pes_s IVNgxPrhPES.nh_pes_p）：IV-F08, IV39, IV49, IV59: the PES properties of the two connection models side by side, with nginx's five local relations each behind the interface of the contracts it is read from (nh_pes_t, nh_pes_s, nh_pes_p; in the last no premise about a local decision is left). That the relations read off the C proofs satisfy the interfaces is proved in the other build: the five cross-build rows in this row's trust column are about this use only, not about the local contracts N8d, N8f, N8i, N8j and N8k

**可信基与剩余假设（PC129）：**

| 层次 | 行 |
| --- | --- |
| 模型层（机器证明，对象是通用理论或手写模型） | G1 G2 G3 H1 H2 H3 H8h2 H8i H8k10 H8k12 H8l H8m N1 N2 N3 N8 N8d1 N8f1 N8i1 N8i10 N8j1 N8l N8m N8r N8s N8t N8t3 N8t4 N8u N8y P0 P1 |
| 实现模型符合性（机器证明，对象是实现侧模型） | H12g H16g H5m H6m H7m N13m N14 N5m N6m N7m N8p P4 |
| 源码层机器证明（对象是固定版本的源码或其 Clight） | H8a H8b H8c H8d H8e H8g H8k11 H8k3 H8k7 H8k9 N8a N8b N8c N8d N8d2 N8e N8f N8f2 N8g N8i N8i6 N8i7 N8i8 N8i9 N8j N8k N8k1 N8o1 N8o2 N8o3 N8o4 N8q N8r1 N8t1 N8u1 |
| 源码对应（人工审查） | H5 H6 H7 H8 H8f N5 N6 N7 N8d4 N8f4 N8f5 N8h N8i3 N8i4 N8i5 N8j2 N8j3 N8k2 N8k3 N8k4 N8o5 N8u3 |
| 经验检查（difftest，只作源码可信性） | H9 N9 |
| 显式前提 | H10 H14a H14b H15 H8h3 H8j N10 N11 N15 N16 N17 N18 N8d3 N8f3 |
| 开放义务 | H12 H8h1 H8k1 H8k2 H8k4 H8k5 H8k6 H8k8 N13 N8d5 N8n N8t2 N8u2 |

机器证明依赖的公理：
- 无公理（Print Assumptions：Closed under the global context）：G1 G2 G3 H1 H12g H16g H2 H3 H5m H6m H7m H8h2 H8i H8k10 H8k12 H8l H8m N1 N13m N14 N2 N3 N5m N6m N7m N8 N8d1 N8f1 N8i1 N8i10 N8j1 N8l N8m N8p N8r N8s N8t N8t3 N8t4 N8u N8y P0 P1 P4
- VST 与 CompCert 的公理（tools/check-e2e.py 对照 e2e/axioms.txt）（implementations/nginx/e2e/Audit.v）：N8c N8d N8f N8i N8i6 N8j N8k N8o1 N8o2 N8o3 N8o4 N8q N8r1 N8t1 N8u1
- Clight 语义上的定理（h1 的 Print Assumptions 列表）（implementations/haproxy/scripts/check-assumptions-h1.sh）：H8e H8k11 H8k3 H8k7 H8k9
- VST 的公理（只允许 VST 的公理列表）（implementations/haproxy/scripts/check-assumptions.sh）：H8a H8b H8c H8d H8g
- VST 的公理（单元构建对照基线：ok 或声明的额外公理）（implementations/nginx/audit-baseline.tsv，单元 ngx_http_handler-proof）：N8k1
- VST 的公理（单元构建对照基线：ok 或声明的额外公理）（implementations/nginx/audit-baseline.tsv，单元 ngx_http_parse_request_line-proof-1.31.10）：N8a
- VST 的公理（单元构建对照基线：ok 或声明的额外公理）（implementations/nginx/audit-baseline.tsv，单元 ngx_http_process_connection-proof）：N8i8
- VST 的公理（单元构建对照基线：ok 或声明的额外公理）（implementations/nginx/audit-baseline.tsv，单元 ngx_http_process_host-proof）：N8i7
- VST 的公理（单元构建对照基线：ok 或声明的额外公理）（implementations/nginx/audit-baseline.tsv，单元 ngx_http_process_request_header-proof）：N8f2
- VST 的公理（单元构建对照基线：ok 或声明的额外公理）（implementations/nginx/audit-baseline.tsv，单元 ngx_http_process_request_headers-proof）：N8e
- VST 的公理（单元构建对照基线：ok 或声明的额外公理）（implementations/nginx/audit-baseline.tsv，单元 ngx_http_process_request_line-proof）：N8b
- VST 的公理（单元构建对照基线：ok 或声明的额外公理）（implementations/nginx/audit-baseline.tsv，单元 ngx_http_process_unique_header_line-proof）：N8i9
- VST 的公理（单元构建对照基线：ok 或声明的额外公理）（implementations/nginx/audit-baseline.tsv，单元 ngx_http_request_body_chunked_filter-proof）：N8g
- VST 的公理（单元构建对照基线：ok 或声明的额外公理）（implementations/nginx/audit-baseline.tsv，单元 ngx_http_validate_host-proof）：N8d2

源码层结论只在上表的人工审查、经验检查与显式前提成立时才是源码的结论；否则它是实现侧模型的结论。

## 分层结论（IV-F04）

每一层的等级由证据表算出，不能手工设定。一层的机器证明只说明这一层，不能当作下面各层的结论。“另依赖”是这一层的机器证明行直接登记的人工审查与前提。

### 连接保持与关闭（`N12`）

| 层 | 等级 | 依据 | 说明了什么 | 没有说明什么 |
| --- | --- | --- | --- | --- |
| 1. 局部 keep-alive 判定 | 机器证明（只限本层） | 机器证明 N8k N8k1；另依赖 N8k2 N8k3 | `ngx_http_handler` 从表示了请求字段的内存出发，运行到 `ngx_http_core_run_phases` 时，`r->keepalive` 等于模型公式 | 不说明入口内存的字段确实来自这个请求，也不说明这次调用之后的任何事情 |
| 2. 字段在判定之前的传递与判定之后的保持或清零 | 没有机器证明 | 人工审查 N8k2 N8k3 | 判定之前没有代码改写相关字段；判定之后 `src/http` 中对 `r->keepalive` 的直接赋值只有清零 | 依据是直接赋值清单与读源码。清单看不到经由其他指针的写入、整个结构体的复制和第三方模块，不能代替完整的字段保持证明；清零在什么时候发生没有结论 |
| 3. 最终连接关闭事件 | 没有机器证明 | 人工审查 N6 N7；前提 N16 N17 | 程序关闭连接的每一处都对应 `IStep` 的 `early` 标志或 `SClose` 步 | 第 1 层的机器证明不能推出连接一定保持或一定关闭。套接字何时关闭、是否等待后续请求，都不在机器证明之内 |

### 头部处理（`N12`）

| 层 | 等级 | 依据 | 说明了什么 | 没有说明什么 |
| --- | --- | --- | --- | --- |
| 1. 单次处理函数调用 | 部分机器证明 | 机器证明 N8i N8i1 N8i6 N8i7 N8i8 N8i9；人工审查 N8h；前提 N8d3；另依赖 N8i4 N8i3 | 六个处理函数的返回值，以及调用之后整块共享的头部状态，由 VST 合同给出；没有写到的字段由框架规则保持不变；结果与参考读者的一步处理一致 | 拒绝之后的内存没有描述；Host 处理函数因内存不足或选不出虚拟服务器而结束的情形没有回答 |
| 2. 处理函数分派 | 部分机器证明 | 机器证明 N8i1；人工审查 N8i3 | 在保存了静态表各行的散列表中查找小写名字，得到静态表中这个名字的行 | 运行时的散列表确实由静态表建成并且之后不变，靠读源码 |
| 3. 整个头部列表 | 部分机器证明 | 机器证明 N8i；人工审查 N8i4；另依赖 N8d3 N8i3 | 逐行处理的结果等于 `t_handle`，包括拒绝 | 请求创建时清零、循环对每一行至多调用一次、两次调用之间不写这些字段，靠读源码；每次调用从上一次留下的状态出发是定理；中途结束的连接不在此列 |

### request-target（`N12`）

| 层 | 等级 | 依据 | 说明了什么 | 没有说明什么 |
| --- | --- | --- | --- | --- |
| 1. 解析函数留下的指针 | 部分机器证明 | 机器证明 N8j N8j1 N8a；人工审查 N8h；另依赖 N8j2 | 请求行解析成功时，指针标出的字节区间就是完整的原始 target，与参考读者的 `t_target` 相同；三种形式都成立 | nginx 转发和路由用的 URI 不是原始 target；对 absolute-form，URI 的定理不能代替这里的结论 |
| 2. 指针在解析与使用之间 | 部分机器证明 | 机器证明 N8b；人工审查 N8j2 | 跨多次读取和缓冲区移动，指针仍指向同一段字节 | 单次调用的合同与调用循环的合同如何拼接、解析成功后指针不再改变，靠读源码 |

### Host 检查（`N12`）

| 层 | 等级 | 依据 | 说明了什么 | 没有说明什么 |
| --- | --- | --- | --- | --- |
| 1. 请求行 Host 的提取与校验 | 部分机器证明 | 机器证明 N8d N8d1 N8d2；人工审查 N8h；前提 N8d3；另依赖 N8j2 | 请求行解析成功时，交给校验函数的字节就是两个指针标出的区间；通过，或以 400 拒绝，恰好是参考读者对 Host 的判断 | 内存不足与选不出虚拟服务器的情形没有回答，是登记的环境前提 |
| 2. 请求行与头部两处 Host 的组合 | 部分机器证明 | 机器证明 N8d1 N8i7；前提 N8d3；open N8d5 | 被接受的请求中两处 Host 都合法，头部至多一个；请求行有 Host 时由它决定服务器名 | 两处名字不同不会被拒绝；选中哪个虚拟服务器、使用哪份配置没有建模；`headers_in.server` 与 `port` 最终保存的就是这个名字，还没有定理 |

### 头部整理结果（`N12`）

| 层 | 等级 | 依据 | 说明了什么 | 没有说明什么 |
| --- | --- | --- | --- | --- |
| 1. `ngx_http_process_request_header` 的一次调用 | 部分机器证明 | 机器证明 N8f N8f1 N8f2；人工审查 N8h；前提 N8f3；另依赖 N8f4 | 返回值、`content_length_n`、`chunked` 与终止请求的状态码由 VST 合同的后置条件给出，与模型在自己的输入上的回答一致 | 选不出虚拟服务器，或打开了 `allow_connect` 的 CONNECT 请求，没有结论；`keep_alive_n` 不在观察之内 |
| 2. 处理函数留下的内存到这次调用的输入 | 部分机器证明 | 机器证明 N8f1；人工审查 N8f4 | 内存与处理函数留下的状态一致时，这次调用的输入就代表模型使用的输入 | 这次调用紧跟在最后一行之后、两个字段的初始值，靠读源码；输入由状态得出是定理 |

### 五个局部合同（`N12`）

| 层 | 等级 | 依据 | 说明了什么 | 没有说明什么 |
| --- | --- | --- | --- | --- |
| 1. 同时实例化 | 部分机器证明 | 机器证明 N8q；人工审查 N8i3 | 五个局部关系都从 VST 合同或 Clight 执行读出，连接级证据与 Profile 结论不再含有关于局部决策的任意前提 | 散列表内容、环境与内存表示的条件仍在，分别登记 |
| 2. 同一份状态上的组合 | 部分机器证明 | 机器证明 N8r N8r1 N8s；人工审查 N8i4 N8f4 N8j2 N8k2；另依赖 N8d3 N8f3 N8i3 | 一个请求依次经过五个阶段的每条运行，结局都等于参考决策；解析器接受的每一行都有这样的运行 | 存在性指合同允许的调用，不是一次真实执行；调用者的调用顺序与两次调用之间不写字段，靠读源码 |

### 局部合同代入组合定理（`P3`）

| 层 | 等级 | 依据 | 说明了什么 | 没有说明什么 |
| --- | --- | --- | --- | --- |
| 1. 关闭决策（X1） | 没有机器证明 | 人工审查 N8k4 | 一体化构建证明的合同，正是 dune 构建中 `nh_pes_k` 作为前提的接口 | 最后一步代入跨越两个 Rocq 构建，没有由同一个内核检查；连接级的结论（N12）不经过这一步 |
| 2. 头部处理（X2） | 没有机器证明 | 人工审查 N8i5 | 一体化构建证明的处理函数合同，正是 `nh_pes_h` 作为前提的接口 | 最后一步代入跨越两个 Rocq 构建，没有由同一个内核检查；连接级的结论（N12）不经过这一步 |
| 3. request-target（X3） | 没有机器证明 | 人工审查 N8j3 | 一体化构建证明的 target 合同，正是 `nh_pes_t` 作为前提的接口 | 最后一步代入跨越两个 Rocq 构建，没有由同一个内核检查；连接级的结论（N12）不经过这一步 |
| 4. Host（X4） | 没有机器证明 | 人工审查 N8d4 | 一体化构建证明的 Host 合同，正是 `nh_pes_s` 作为前提的接口 | 最后一步代入跨越两个 Rocq 构建，没有由同一个内核检查；连接级的结论（N12）不经过这一步 |
| 5. 头部整理结果（X5） | 没有机器证明 | 人工审查 N8f5 | 一体化构建证明的调用合同，正是 `nh_pes_p` 作为前提的接口 | 最后一步代入跨越两个 Rocq 构建，没有由同一个内核检查；连接级的结论（N12）不经过这一步 |

## 跨构建边界（IV-F03）

下面的结论需要两次构建各提供一个定理：一体化构建（Rocq 9.1.1，含 VST）给出接口的实例，dune 构建的定理以这个接口为前提。两边编译同一份接口源码（`scripts/check-cross-build.py`），但没有同一个内核检查最后的代入。

| 编号 | 接口 | 一体化构建中的定理 | dune 构建中的定理 | 没有被同一内核检查的结论 |
| --- | --- | --- | --- | --- |
| X1 | `KeepaliveOf` | `SemKeep.keepalive_of` | `IVNgxClosePES.nh_pes_k` | `KR := KaRun ge` 时的 `nh_pes_k` |
| X2 | `HandlerContracts` | `SemHand.c_contracts` | `IVNgxHandPES.nh_pes_h` | `Call := CCall Rest`、`Disp := gDisp T` 时的 `nh_pes_h` |
| X3 | `TargetOf` | `TargetLink.c_target_of` | `IVNgxTargetPES.nh_pes_t` | `TgtR := CTarget` 时的 `nh_pes_t` |
| X4 | `HostOf` | `HostLink.host_line_of` | `IVNgxHostPES.nh_pes_s` | `HostR := HostLine` 时的 `nh_pes_s` |
| X5 | `PrhOf` | `PrhLink.prh_contract_c` | `IVNgxPrhPES.nh_pes_p` | `PrhR := PrhC` 时的 `nh_pes_p` |

## 成本（PC120）

| 实现 | Rocq 文件 | 行数 | 定理 | 任务 | 源码对应行 | 机器 | 审查 | 经验 | 前提 | open |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| HAProxy 3.5.0 | 4 | 1237 | 61 | 20 | 38 | 26 | 5 | 1 | 7 | 8 |
| nginx 1.31.10 | 5 | 2210 | 81 | 50 | 40 | 51 | 12 | 1 | 8 | 5 |

## 复现等级（PC-F28）

| 等级 | 含义 | 检查入口 | 状态 |
| --- | --- | --- | --- |
| R1 | 数据、证据图、报告与最终声明可以逐字节重新生成 | `scripts/pc-repro.py --check`（在 `scripts/pc-accept.sh` 中） | 检查 |
| R2 | 在固定的证明环境（`flake.lock`）中，Rocq 定理与公理审计可以重新通过 | `scripts/pc-accept.sh --with-proofs`（CI 的构建与 `check-assumptions.sh`） | 检查（由证明构建完成，复现清单只记录工具链与 Rocq 文件的哈希） |
| R3 | 固定的上游源码、抽取过程、工具链与完整证明从头复现 | 设置各描述文件的 `src_env` 后运行 `scripts/check-pc-source-map.py`（只核对哈希与行号） | 只登记（提交与指纹），源码树与抽取过程不由本方法提供 |

三个等级不能互相替代：R1 通过不说明证明可以重新检查，R2 通过不说明源码与抽取可以复现。

行数与定理数按描述文件 `evidence.rocq_files` 列出的文件计（定理为 Theorem、Lemma、Corollary）；任务数取描述文件的 `evidence.tasks`；证据行按结论依赖的行计。度量方法见 [`pc-method.md`](pc-method.md) 的 PC120 一节。
