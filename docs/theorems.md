# 主定理

`theories/` 下均不含 Admitted，且不依赖任何公理。下面都是关于模型的定理；它们推到真实程序时的等级见 [`assurance.md`](assurance.md)。本文件和 README 里 `coq` 代码块中的陈述由 `scripts/check-readme-theorems.py` 在 CI 中与源码逐条比对。

```coq
(* ws_colon p = false：字段名与冒号之间有空白时拒绝而不是去掉空白
   （RFC 9112 §5.1 的 MUST）；关掉这个决策点的 profile 不在 Allowed 内 *)
Theorem spec_sound : forall p x, ws_colon p = false -> Allowed x (spec p x).
Theorem spec_complete : forall p x r rest close,
  Req p x r rest close ->
  exists r' close', spec p x = OAccept r' rest close' /\ req_sim r r'.
Theorem spec_prefix_accept : forall p x y r rest close,
  spec p x = OAccept r rest close -> spec p (x ++ y) = OAccept r (rest ++ y) close.
Theorem spec_prefix_reject : forall p x y s,
  spec p x = OReject s -> spec p (x ++ y) = OReject s.

(* 接受分支上，Allowed 恰好是所有 profile 的并 *)
Theorem allowed_accept_iff : forall x r rest close,
  Allowed x (OAccept r rest close) <->
  exists p, RfcProfile p /\ ws_colon p = false /\ Req p x r rest close.

(* 同一输入上，任何两个 profile 接受时切出的边界相同；请求只在字段值的
   SP 串长度上可能不同（obs-fold 换成几个 SP 由接收方选，RFC 9112 §5.2）。
   结论不含 c1 = c2：两个 profile 对「这条请求之后是否关连接」可以不同，
   连接生命周期一致不由这条定理给出（见 Stream.v 的前缀定理） *)
Theorem req_unique : forall p q x r1 rest1 c1 r2 rest2 c2,
  Req p x r1 rest1 c1 -> Req q x r2 rest2 c2 -> req_sim r1 r2 /\ rest1 = rest2.

(* 拒绝的状态码只能是 RFC 为该情形给出的那些；403 之类不在其中 *)
Theorem reject_403_not_allowed : ~ Allowed [LF] (OReject 403).
(* 拒绝分支上 Allowed 仍严格更宽：上限类状态码 413、414、431 在任何输入上都被允许
   （实现自定上限，有意过度近似，Profile 里没有上限字段），但没有 profile 会产生；
   所以与 profile 并集相等的结论只对接受分支成立 *)
Theorem allowed_reject_not_complete :
  Allowed [LF] (OReject 431) /\ ~ exists p, RfcProfile p /\ spec p [LF] = OReject 431.
```

```coq
(* 一条连接上，任何两个 profile 切出的请求序列互为前缀 *)
Theorem stream_comparable : forall p q x,
  comparable (fst (stream p x)) (fst (stream q x)).
Theorem agree_all : forall p q, Agree p q.

(* 响应方向：可执行层留在 RFC 关系内，且任何两个 profile 对同一响应的切分相同 *)
(* ro 是读者角色（用户代理或代理），rfloor ro 是 RFC 要求该角色至少接受的下界；
   p 必须不比它更严 *)
Theorem spec_resp_sound : forall ro p eof m x,
  rprofile_le (rfloor ro) p -> RAllowed ro eof m x (spec_resp p eof m x).
(* 经 RFC 代理转发后，任何后端都恰好读出一个请求，方法、目标、内容与前端一致 *)
Theorem no_smuggling_through_proxy : forall p q x r rest c ps y,
  Req p x r rest c -> ser_ok (fwd ps r) = true ->
  exists f' c', spec q (ser (fwd ps r) ++ y) = OAccept f' y c' /\
    req_method f' = req_method r /\ req_target f' = req_target r /\ req_body f' = req_body r.
Theorem resp_unique : forall p q eof m x r1 rest1 c1 r2 rest2 c2,
  Resp p eof m x r1 rest1 c1 -> Resp q eof m x r2 rest2 c2 -> rsp_sim r1 r2 /\ rest1 = rest2.
```

```coq
(* 组合（前端 nginx、后端 HAProxy，以及反过来）：前端在一条后端连接上
   转发的请求序列 ws，后端切出的请求序列是它的前缀，逐位置方法、目标、
   内容一致——后端不可能看到一条前端没有转发过的请求 *)
Theorem pair_ngx_hap : forall fuel ws, Forall ngx_front ws ->
  exists k, k <= length ws /\ be_stream be_hap fuel (qstream ws) = map qw_view (firstn k ws).
Theorem pair_hap_ngx : forall lim fuel ws, Forall hap_front ws ->
  exists k, k <= length ws /\ be_stream (be_ngx lim) fuel (qstream ws) = map qw_view (firstn k ws).
(* 两端写出的字节都是通用发送器的输出；严格接收方原样读回并停在同一字节 *)
Theorem ngx_fwd_is_qser : forall hostv buffering part m t fs chunked body,
  ngx_fwd_ok hostv m t fs = true ->
  (chunked && negb buffering = true -> concat (part body) = body) ->
  qw_ok (ngx_fwd hostv buffering part m t fs chunked body) /\ ...
Theorem qser_roundtrip : forall hx m t fs fr body y, hx_ok hx ->
  qser_ok m t fs = true -> qfr_ok fs fr body ->
  Req strict (qser hx m t fs fr body ++ y) (mkRequest m t (1,1) fs body (qtr fr)) y
      (negb (persistent 1 fs)).
```

```coq
(* 不选偏差时，带偏差的 chunked 就是 RFC 的 chunked *)
Theorem xchunked_rfc_iff : forall p x d x',
  XChunked rfc_dev p x d x' <-> exists tr, Chunked p x d tr x'.
(* nginx chunk 解析器的函数模型恰好是带 nginx 偏差的 XChunked *)
Theorem ngx_refines : forall lim p x b r, bare_cr_chunk p = false ->
  ngx_chunked lim x = NDone b r <-> XChunked (nginx_dev lim) p x b r.
(* 两条偏差都被用到：nginx 接受、任何 RFC profile 都不接受 *)
Theorem ext_skip_needed : forall lim,
  ngx_chunked lim w_ext = NDone [] [] /\ forall p d tr x', ~ Chunked p w_ext d tr x'.
Theorem trailer_skip_needed : forall lim,
  ngx_chunked lim w_tr = NDone [] [] /\ forall p d tr x', ~ Chunked p w_tr d tr x'.
(* nginx 与 trailer 要求 CRLF、不替换裸 CR 的 RFC 接收方都接受时，边界相同 *)
Theorem nginx_rfc_agree : forall lim p x b r d tr x',
  ngx_chunked lim x = NDone b r -> Chunked p x d tr x' -> bare_lf p PTrailer = false ->
  bare_cr_chunk p = false -> bare_cr_trailer p = false ->
  b = d /\ r = x'.

(* 字段节：nginx 的函数模型恰好是带 nginx 偏差的 XFields *)
Theorem ngx_headers_refines : forall p x fs r, bare_lf p PFields = true ->
  ctl_ok p PFields = true -> nul_sp p PFields = false ->
  ngx_headers x = HDone fs r <-> XFields nginx_hdev p PFields x fs r.
(* 两边都读完字段节时停在同一个字节，字段只差被忽略的名字和 HTAB *)
Theorem nginx_fields_agree : forall p x fs x' fsn r,
  unfold_obs_fold p PFields = false -> consume_ws_lines p = false ->
  bare_cr p PFields = false -> nul_sp p PFields = false -> ws_colon p = false ->
  Fields p PFields None true x fs x' -> ngx_headers x = HDone fsn r ->
  r = x' /\ map (fun f => (fst f, trim (snd f))) fsn = nview fs.

(* 请求行：nginx 的函数模型恰好接受偏差文法 NgxRL 描述的行 *)
Theorem ngx_reqline_refines : forall x rl x',
  ngx_reqline x = LDone rl x' <-> NgxRL x rl x'.

(* HAProxy 3.5.0：字段节、chunked 的函数模型恰好是 hap_profile 下的 RFC 关系
   （加上逐字段索引、chunk 上限与 trailer 过滤这些只会拒绝的限制） *)
Theorem hap_headers_refines : forall tlr s x s' fs r first,
  hap_headers tlr s x = HDone s' fs r <->
  exists fs0, Fields hap_profile (hpos tlr) None first x fs0 r /\ index_all tlr s fs0 = Some (s', fs).
Theorem hap_chunked_refines : forall x b tr r, hap_chunked x = CDone b tr r <-> HapChunked x b tr r.
(* HAProxy 与任何 profile 都接受同一请求时，方法、target、body 和边界都相同 *)
Theorem hap_req_agree : forall q x m u v fs b tr r c rq r' c',
  hap_req x = RAccept m u v fs b tr r c -> Req q x rq r' c' ->
  req_method rq = m /\ req_target rq = u /\ req_body rq = b /\ r' = r.

(* Node.js 26.15.0 / llhttp 9.5.0：字段节恰好是 node_profile 下的 RFC 关系；
   与任何 profile 都接受时读法相同，唯一例外是升级提前退出（D18） *)
Theorem ll_headers_refines : forall tlr s x s' fs r first,
  ll_headers s x = HDone s' fs r <->
  Fields node_profile (lpos tlr) None first x fs r /\ lindex_all s fs = Some s'.
Theorem node_req_agree : forall q x m u v fs s b tr r e rq r' c',
  ll_req x = LAccept m u v fs s b tr r e -> Req q x rq r' c' ->
  req_method rq = m /\ req_target rq = u /\ v = Some (s_HTTP, fst (req_version rq), snd (req_version rq)) /\
  req_fields rq = fs /\
  (e <> MUpgrade \/ m = s_CONNECT -> req_body rq = b /\ req_trailers rq = tr /\ r' = r).

(* Pingora 0.9.1（默认配置，CONNECT 关闭）与任何 profile 都接受同一请求时，
   方法、字段、body 和边界都相同；没有发生 URI 转义时 target 也相同 *)
Theorem pg_default_agree : forall q x m u v fs b r c escd rq r' c',
  pg_req pg_default x = PAccept m u v fs b r c escd -> Req q x rq r' c' ->
  req_method rq = m /\ req_fields rq = fs /\ req_body rq = b /\ r' = r /\
  (escd = false -> req_target rq = u).
```

```coq
(* 组合（Refine.v）：前端只写 F 里的请求、F ⊆ W、后端对写出类 W 忠实，
   则后端按位置读出的（方法, target, 内容）序列是前端转发序列的前缀。
   n 个前端、m 个后端只需 n + m 个证明 *)
Theorem compose (F W : qwrite -> Prop) be :
  (forall w, F w -> W w) -> gamma W be -> NoSmuggle F be.

(* 一个实例：nginx 在前，任何落在 Envoy 后端类里的后端在后 *)
Theorem pair_ngx_env be fuel ws :
  envoy_be be -> Forall NgxTomcat.ngx_front_vis ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).

(* WAF（Waf.v）：内容完整检查、后端忠实时，后端执行的请求按位置
   就是规则检查并放行的请求 *)
Theorem waf_no_bypass (F P : qwrite -> Prop) be c rules fuel iws :
  (forall w, F w -> P w) -> faithful_on P be -> full c ->
  Forall (waf_front F c rules) iws ->
  exists k, k <= length iws /\
    be_stream be fuel (qstream (map snd iws)) = map iview (firstn k (map fst iws)) /\
    Forall (fun i => rules i = true) (firstn k (map fst iws)).
```

```coq
(* HTTP/3 请求流（H3Msg.v）：流结束后读法必有结论，不会停在等待；
   同一流上的第二个请求（第二个头部节解码后带伪头字段）是错误。
   这里的解码器 dec 只有「解出」「失败」两种回答；能回答「阻塞」的
   QPACK 解码器见 h3_outcome_q 与 h3_q_ended_outcomes *)
Theorem h3_outcome_progress reject dec p x :
  h3_outcome reject dec p true x <> OWait.
Theorem h3_second_request_is_error reject dec p x fs h :
  h3_frames reject x = HOk fs ->
  nth_error (headers_payloads fs) 1 = Some h ->
  (forall tr, dec h = Some tr -> existsb (fun f => is_pseudo (fst f)) tr = true) ->
  h3_outcome reject dec p true x = OFrameErr H3_FRAME_UNEXPECTED
  \/ h3_outcome reject dec p true x = ODecodeErr
  \/ h3_outcome reject dec p true x = OMalformed.

(* gRPC 客户端（Grpc.v）：读出状态，说明这条流是所选 H2 profile p 下
   H2Resp.accept_resp 接受的完整响应，或是带映射码的 RST_STREAM。
   这不直接等于「符合 RFC 9113」：后者还取决于 p 是否符合 RFC、以及
   accept_resp 是否忠实于 RFC（规范层，见 docs/assurance.md） *)
Theorem grpc_status_is_h2_valid p lim evs g :
  grpc_client p lim evs = GStatus g ->
  (exists hs data tr r, h2_resp_stream p evs = HrOk hs data tr
     /\ H2Resp.accept_resp p post_m hs data (trl tr) = Some r
     /\ grpc_read_resp lim hs data tr = Some g)
  \/ (exists e n, h2_resp_stream p evs = HrReset e /\ rst_to_grpc e = Some n
      /\ g = mkGResp n [] []).
```

```coq
(* QPACK 连接级调度（Qpack.v）：任意事件序列上，每个流已交付的字段节
   接着它仍在等待的字段节，恰好是这个流的到达顺序 *)
Theorem qsch_run_stream_order promised ins evs st k :
  qsch_run promised (qsc0 ins) evs = Some st ->
  of_stream k (arrivals evs) = of_stream k (qs_done st) ++ of_stream k (qs_pend st).

(* H3 请求流结束后：要么已决定，要么在等 QPACK 编码器流 *)
Theorem h3_q_ended_outcomes reject dq p x :
  h3_outcome_q reject dq p true x = OBlocked
  \/ (h3_outcome_q reject dq p true x <> OWait /\ h3_outcome_q reject dq p true x <> OBlocked).

(* H3 与具体 QPACK 连接（QpackH3.v）：dec_later 不再是假设。连接在任意
   事件之后，H3 看到的解码器保留之前每个不是「阻塞」的回答，所以已决定
   的请求流结论不变；字段节都已到达、插入到位后，结束的流必已决定 *)
Theorem qc_dec_later qpf sget promised sid c evs c' :
  qc_run qpf sget promised c evs = Some c' ->
  dec_later (dq_conn sid c) (dq_conn sid c').
Theorem h3_qpack_final_stable reject mp qpf sget promised sid c evs c' ended x :
  qc_run qpf sget promised c evs = Some c' ->
  h3_outcome_q reject (dq_conn sid c) mp ended x <> OBlocked ->
  h3_outcome_q reject (dq_conn sid c') mp ended x = h3_outcome_q reject (dq_conn sid c) mp ended x.

(* 重新解码则不同：同一字节在更晚的表上要么同样结果，要么 QdErr *)
Theorem qdec_sec_later_or_err qpf sget t t' s :
  tbl_later t t' -> qdec_sec qpf sget t s <> QdBlocked ->
  qdec_sec qpf sget t' s = qdec_sec qpf sget t s \/ qdec_sec qpf sget t' s = QdErr.

(* 统一的观察结果理论（Observe.v）：四层都是「行为良好的读者」——
   已决定的结果终局稳定、不等其他流的结果不随环境变、流结束后不等本流 *)
Theorem all_layers_well_behaved p mp lim reject qmp qpf sget promised sid :
  WellBehaved (h1_reader p) /\ WellBehaved (h2r_reader mp) /\ WellBehaved (grpc_reader mp lim)
  /\ WellBehaved (h3q_reader reject qmp qpf sget promised sid).

(* 通用组合理论的规范层（CompSpec.v）：边界一致不推出语义一致，
   语义一致也不推出边界一致；只看字节的字段节绑定不保持身份 *)
Theorem boundary_not_semantic :
  ~ (forall r s : list L, Boundary _ _ _ _ _ _ r s -> Semantic _ _ _ _ _ _ W all r s).
Theorem semantic_not_boundary :
  exists r s : list L, Semantic _ _ _ _ _ _ W all r s /\ ~ Boundary _ _ _ _ _ _ r s.
Theorem content_binding_not_injective {T} (bind : list nat -> T) :
  exists s1 s2, s1 <> s2 /\ bind (sec_bytes s1) = bind (sec_bytes s2)
    /\ well_named (fun s => s = s1 \/ s = s2)
    /\ ~ IdPreserving (fun s => s = s1 \/ s = s2) (fun s => bind (sec_bytes s)).

(* 阶段二：一致性在 Compatible 条件下传递（跨协议，四种请求类型） *)
Theorem safe_trans {X Y Z U} (R1 : Y -> X -> Prop) (phi : Y -> Z) (R2 : U -> Z -> Prop) (R3 : U -> X -> Prop)
    (sentA : list X) (recvB : list Y) (sentB : list Z) (recvC : list U) :
  Safe R1 recvB sentA -> Relay phi recvB sentB -> Safe R2 recvC sentB ->
  Compatible R1 phi R2 R3 -> Safe R3 recvC sentA.

(* 稳定不推出一致 *)
Theorem well_behaved_not_agree :
  exists stop1 stop2, WellBehaved (cut_reader stop1) /\ WellBehaved (cut_reader stop2) /\
    ~ Agree (cut_reader stop1) (cut_reader stop2) (fun e => e) (fun x => x) (fun a b => a = b).

(* 轨迹不变量：任意交错下的每个时刻，后端已提交的是前端已提交的前缀；
   后端的稳定性取自 Observe 的 WellBehaved *)
Theorem trace_safe_wb {A W Q Q'} (wbytes : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) P
    (mr : mreader Q' A) s :
  mr_suffix mr -> Observe.WellBehaved (mr_reader mr) -> faithful_tr wbytes view R P mr ->
  Reach A W Q' wbytes P mr s -> prefix_by R (s_got A W Q' s) (map view (s_fwd A W Q' s)).

(* 身份不是内容：同一连接上携带完全相同内容的两个请求，生成器给出不同身份 *)
Theorem same_content_distinct_ids (o : nat) (ct : nat) :
  exists a b, Gen nat nat nat nat nat [] [a; b] /\
    lr_org a = lr_org b /\ lr_end a = lr_end b /\ lr_content a = lr_content b /\
    lr_auth a = lr_auth b /\ lr_fields a = lr_fields b /\ lr_id a <> lr_id b.

(* 多路复用连接降级到 HTTP/1.1：HTTP/3 每个流至多一个请求，
   所以按转发位置命名的请求单射地对应流号，身份保持 *)
Theorem h3_downgrade_id reject ended sids fr :
  NoDup sids ->
  let r := mux_recv _ (H3Wire.h3_requests reject ended) sids fr in
  IdPreserving (fun i => i < length r) (fun i => nth i (map fst r) 0).

(* 条件进度（第五轮复审 5.2）：之后的事件不带流 k 的新字段节、Insert
   Count 达到流 k 等待的每个 RIC，则流 k 不再有等待的字段节 *)
Theorem qsch_run_clear promised ins evs1 st1 evs2 st2 k :
  qsch_run promised (qsc0 ins) evs1 = Some st1 ->
  qsch_run promised st1 evs2 = Some st2 ->
  of_stream k (arrivals evs2) = [] ->
  (forall x, In x (of_stream k (qs_pend st1)) -> qp_ric x <= qs_ins st2) ->
  of_stream k (qs_pend st2) = [].
```

这些定理的前提里，「前端写出的请求属于 F」「真实后端落在 `envoy_be`、`gamma W` 里」正是 `docs/assurance.md` 列为未验证假设的部分。

`req_unique` 的含义：在已形式化的片段里，RFC 没有留下分帧歧义。两个 RFC 内 profile 的分歧一定是「一方接受、一方拒绝」，不会是同一段字节被切成不同的请求。要构造走私，必须用到 RFC 之外的偏差。`stream_comparable` 把这条提升到整条连接：一方的请求序列总是另一方的前缀，提前停止的那一方是安全的。

`Allowed x o` 的含义：

- `OAccept`：存在某种 RFC 允许的宽松选择，使输入切出这条请求。
- `OReject`：输入的任何延长都不是严格合法的请求，状态码是 400；请求行的主版本号不是 1 时可回 505，Transfer-Encoding 列了 chunked 以外的编码序列时可回 501。另外几支：头部有 Transfer-Encoding、没有 Content-Length 时允许 411（RFC 9112 §6.3）；请求行无效时允许 301（§3.2）；host 为空时 400；方法不是 GET/HEAD 时 501；Expect 含 100-continue 以外的成员时 417；还没有完整请求时 408；与输入无关的上限 413/414/431（见已知近似第 8 条）。
- `ONeedMore`：输入中还没有完整的严格合法请求；头部收齐后头部必须有效；当前未结束的行（请求行、到第一个冒号的字段名、chunk-size 行）还有补全能符合该行的文法（`Viable.viable`），chunk 数据之后不是 CR 以外的字节（`HeadDead`、`BodyDead`）；已到达的请求行和完整字段行没有显示主版本不是 1、target 无效、第二个或无效 Host、Connection 含 CTL（`HeadEarlyBad`）。
