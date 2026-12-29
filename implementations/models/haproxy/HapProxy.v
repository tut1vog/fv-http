(** * DELTA05: HAProxy 3.5.0 as an HTTP/1.1 reverse proxy

    One client connection, one connection to a server, and the streams
    between them.  The state has what the program has: the demultiplexer of
    the client connection ([HapDemux]), stream objects at addresses with the
    pointers of the two connections to them, the server connection with its
    writer ([HapBack]), and the octets on both sides.  Records of the past
    stand in [h_log] and in the last field of a stream; no step is decided
    by them.

    Nothing here says what stands behind the server connection: [HRecv]
    takes any octets.  Which octets are there is for the composition to say
    ([DMCommon.Compose.covers]).  A response is what HAProxy's own parser
    reads in them ([reads_final], [reads_100]).

    The steps, by function (docs/delta-i.md has the source of each):
    - [HFeed]: h1_process_demux and the receive path, one step of [HapDemux];
    - [HStream]: h1s_new, stream_new: the message as far as it is there;
    - [HWait], [HMore]: more of the body, in a stream that waits for a server
      and in one that has it;
    - [HTake], [HAway]: connect_server gave the connection; the stream does
      not go there;
    - [HBack]: the server connection's own steps: write, send, fail, close,
      detach;
    - [HRecv], [HFinal], [HInterim]: octets from the server, a final response
      and a "100 Continue" read into the channel of the stream to which the
      server connection points;
    - [HPut], [HRelay], [HOwn]: written to the client from the channel of the
      stream to which the client connection points, or made by HAProxy;
    - [HDone], [HEnd], [HDown], [HFree]: h1s_destroy, close, the mode, and
      stream_free;
    - [HReuse]: the next request on the client connection.

    Outside, on purpose: a final response that is forwarded while it still
    arrives, responses that are chunked or end with the connection, interim
    responses but a bare 100, more than one server connection, retries and
    redispatch, and requests for which [so_far] is [None]: these get a
    stream without a message, and the model says nothing of why.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer HapReqLine HapHeaders HapReq.
From FvHttp Require HapResp HapFwd.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HapNext HapHtx HapEmit HapBack.
From DMCommon Require Import MsgText Facts Compose.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The request: a message in HTX, as far as it is there *)
Definition head_dom (r : hrec) : bool :=
  hflag F_VER_11 (hr_flags r) && negb (hflag F_CHNK (hr_flags r)) && negb (hflag F_XFER_ENC (hr_flags r)) &&
  negb (hflag F_CONN_UPG (hr_flags r) && hflag F_UPG_HDR (hr_flags r)) &&
  negb (is_connect (find_meth (hl_m (hr_line r)))) && plain_target (hl_u (hr_line r)).
Definition front_of (r : hrec) : list hblk :=
  BSl (hl_m (hr_line r)) (hl_u (hr_line r)) (hl_v (hr_line r)) (sl_of (hr_flags r) (hr_len r)) :: map (fun f => BHdr (fst f) (snd f)) (d_hdrs_out r).
Definition dat (x : bytes) : list hblk := if is_nil x then [] else [BData x].
Definition shape (pre : list hblk) (d : bytes) (e : bool) : htx := Htx (pre ++ BEoh :: dat d) e.
Definition meth_of (h : htx) : bytes := match hx_blks h with BSl m _ _ _ :: _ => m | _ => [] end.
Definition ver_of (h : htx) : bytes := match hx_blks h with BSl _ _ v _ :: _ => v | _ => [] end.
(** More of the body behind the blocks that wait. *)
Definition more (h : htx) (x : bytes) (s : strm) : strm := Strm (s_p s) h (fst (s_c s), snd (s_c s) ++ [BData x]) (s_put s).
Definition last_msg (h : htx) (l : list (phi * htx)) : list (phi * htx) := match rev l with (p, _) :: t => rev t ++ [(p, h)] | [] => [] end.
Definition more_back (h : htx) (x : bytes) (b : bst) : bst :=
  Bst (b_ph b) (option_map (more h x) (b_cur b)) (b_buf b) (b_err b) (b_put b) (b_sent b) (b_lost b) (last_msg h (b_log b)).
Definition attaches (v : bev) : Prop := match v with EAttach _ _ => True | _ => False end.

(** ** The response, as it is read *)
Record resp := Resp { rp_vsn : bytes; rp_code : nat; rp_fields : list field; rp_body : bytes; rp_trail : list field; rp_close : bool }.
Definition reads_final (q11 : bool) (m t rest : bytes) (r : resp) : Prop :=
  HapResp.hap_resp false q11 m (t ++ rest) = HapResp.HRAccept (rp_vsn r) (rp_code r) (rp_fields r) (rp_body r) (rp_trail r) rest (rp_close r) /\
  (exists v why x, HapResp.prun HapResp.PBefore (t ++ rest) = HapResp.PDone v (rp_code r) why x) /\ 200 <= rp_code r.
Definition reads_100 (t rest why : bytes) : Prop :=
  exists v x s, HapResp.prun HapResp.PBefore (t ++ rest) = HapResp.PDone v 100 why x /\ hap_headers false ix0r x = HapHeaders.HDone s [] rest /\ HapResp.head_ok 100 v s [] = true /\ HapReq.ver11 v = true.

(** ** The response, as it is written: mux_h1.c, http_get_reason *)
Definition reasons : list (nat * String.string) :=
  [(100, "Continue"); (101, "Switching Protocols"); (102, "Processing");
   (200, "OK"); (201, "Created"); (202, "Accepted");
   (203, "Non-Authoritative Information"); (204, "No Content"); (205, "Reset Content");
   (206, "Partial Content"); (207, "Multi-Status"); (210, "Content Different");
   (226, "IM Used"); (300, "Multiple Choices"); (301, "Moved Permanently");
   (302, "Found"); (303, "See Other"); (304, "Not Modified");
   (305, "Use Proxy"); (307, "Temporary Redirect"); (308, "Permanent Redirect");
   (310, "Too many Redirects"); (400, "Bad Request"); (401, "Unauthorized");
   (402, "Payment Required"); (403, "Forbidden"); (404, "Not Found");
   (405, "Method Not Allowed"); (406, "Not Acceptable"); (407, "Proxy Authentication Required");
   (408, "Request Time-out"); (409, "Conflict"); (410, "Gone");
   (411, "Length Required"); (412, "Precondition Failed"); (413, "Request Entity Too Large");
   (414, "Request-URI Too Long"); (415, "Unsupported Media Type"); (416, "Requested range unsatisfiable");
   (417, "Expectation failed"); (418, "I'm a teapot"); (421, "Misdirected Request");
   (422, "Unprocessable Content"); (423, "Locked"); (424, "Method failure");
   (425, "Too Early"); (426, "Upgrade Required"); (428, "Precondition Required");
   (429, "Too Many Requests"); (431, "Request Header Fields Too Large"); (449, "Retry With");
   (450, "Blocked by Windows Parental Controls"); (451, "Unavailable For Legal Reasons"); (456, "Unrecoverable Error");
   (499, "client has closed connection"); (500, "Internal Server Error"); (501, "Not Implemented");
   (502, "Bad Gateway or Proxy Error"); (503, "Service Unavailable"); (504, "Gateway Time-out");
   (505, "HTTP Version not supported"); (506, "Variant also negotiate"); (507, "Insufficient storage");
   (508, "Loop detected"); (509, "Bandwidth Limit Exceeded"); (510, "Not extended");
   (511, "Network authentication required"); (520, "Web server is returning an unknown error")].
Definition other_reason (c : nat) : String.string :=
  if c <? 100 then "Other" else if c <? 200 then "Informational" else if c <? 300 then "Success" else if c <? 400 then "Redirection" else if c <? 500 then "Client Error" else if c <? 600 then "Server Error" else "Other".
Definition std_reason (c : nat) : bytes := HapReqLine.s2b (match find (fun x => fst x =? c) reasons with Some x => snd x | None => other_reason c end).
Definition put_reason (c : nat) (why : bytes) : bytes := if is_nil why then std_reason c else why.
Definition put_fields (ka : bool) (r : resp) : list field :=
  HapFwd.hap_hdrs false true false false (map lower_hdr (rp_fields r)) ++ (if ka then [] else [(s_connection, s_close)]).
Definition final_text (ka : bool) (why : bytes) (r : resp) : bytes := msg_text (rp_code r) (put_reason (rp_code r) why) (put_fields ka r) (rp_body r).
Definition text100 (why : bytes) : bytes := msg_text 100 (put_reason 100 why) [] [].
(** Where [final_text] was read to be the function of the code: HTTP/1.1,
    one Content-Length that is right, no trailers. *)
Definition kept_field (f : field) : bool :=
  let n := lower (fst f) in field_ok f && (negb (has_us n) && negb (bytes_eqb n s_content_length) && negb (bytes_eqb n s_connection) && negb (bytes_eqb n HapHeaders.s_upgrade) && negb (bytes_eqb n s_host)) &&
    negb (bytes_eqb n s_transfer_encoding) && negb (bytes_eqb n (HapReqLine.s2b "te")).
Record out_ok (r : resp) : Prop := mkOutOk {
  oo_version : rp_vsn r = s_HTTP11; oo_code : 200 <= rp_code r < 600 /\ rp_code r <> 204; oo_trail : rp_trail r = [];
  oo_fields : exists a nm n b, rp_fields r = a ++ [(nm, dec n)] ++ b /\ lower nm = s_content_length /\ matchb field_name nm = true /\ forallb kept_field a = true /\ forallb kept_field b = true /\ (rp_body r = [] \/ n = length (rp_body r)) }.

(** ** The state *)
(** [struct stream] with its two channels: the request; the 100s that wait
    and the final response, each with its reason.  Records: from which read
    each is, and the number of the client's request. *)
Record stream := Stream { so_req : option htx; so_int : list bytes; so_resp : option (resp * bytes); so_lab : list nat; so_fin : option nat; so_no : nat }.
Definition heap := nat -> option stream.
Definition upd (h : heap) (a : nat) (o : option stream) : heap := fun b => if b =? a then o else h b.
Record prog := Pr {
  p_heap : heap;
  p_wait : option nat;                               (* waits for a server *)
  p_fcur : option nat; p_bcur : option nat;          (* from the client and the server connection to a stream *)
  p_fsent : bool; p_fend : bool; p_keep : bool;      (* the client side: response written; closed; the mode *)
  p_back : bst;                                      (* the server connection *)
  p_res : bool; p_in : bytes; p_pos : nat;           (* a final response was read; what arrived; how far it is parsed *)
  p_got : nat; p_out : bytes }.                      (* requests taken; octets written to the client *)
(** A message that was read from the server, or written to the client: for
    which request on that connection, its place, and for one that was
    written the number of the read it relays. *)
Record rd_ev := RdEv { rv_no : nat; rv_fin : bool; rv_at : nat * nat }.
Record wr_ev := WrEv { wv_no : nat; wv_fin : bool; wv_at : nat * nat; wv_src : option nat }.
Record log := Log {
  g_for : list nat;                                  (* message number i on the server connection is for this request *)
  g_put : list nat;                                  (* and begins at this octet *)
  g_whole : list (nat * nat);                        (* it was written whole, up to this octet *)
  g_rd : list rd_ev; g_wr : list wr_ev }.

Section RUN.
Variables (K : Type) (Sg : istages K) (kf : K -> N) (cap : nat).
Local Abbreviation Ds := (DStep K Sg (no_undo K) cap).
(** The client connection.  [c_had]: all octets that were received; [c_n]:
    requests behind which it went on.  Records: where each request begins,
    and where those that were read whole end. *)
Record client := Client { c_at : dloc * dst K; c_had : octs; c_n : nat; c_from : list nat; c_upto : list (nat * nat) }.
Record st := H { h_c : client; h_p : prog; h_log : log }.

Definition rec_now (w : dst K) (l : hline) : hrec := HRec l (d_hdrs K w) (d_flags K w) (d_body K w) (d_data K w).
Definition so_far (w : dst K) : option htx :=
  match d_line K w, d_st K w with
  | Some l, MData => let r := rec_now w l in if head_dom r && negb (refused r) then Some (shape (front_of r) (hr_data r) false) else None
  | Some l, MDone => match D (rec_now w l) with DFwd h => Some h | _ => None end
  | _, _ => None
  end.
Definition is_whole (w : dst K) : bool := match d_st K w with MDone => true | _ => false end.
(** How far a call of the parser is in the buffer. *)
Definition used_at (l : dloc) : nat := match l with LLoop t | LLeave t _ => t | _ => 0 end.
(** A step of the demultiplexer, with what it received. *)
Definition feed (c : client) (v : dev K) (y : dloc * dst K) : client :=
  let had := c_had c ++ dev_recv K v in
  Client y had (c_n c) (c_from c) (c_upto c ++ if negb (is_whole (snd (c_at c))) && is_whole (snd y) then [(c_n c, length had - length (d_buf K (snd y)) + used_at (fst y))] else []).
Local Abbreviation cur c := (snd (c_at c)).

Definition open_stream (p : prog) (a : nat) (rq : option htx) (kp : bool) : prog :=
  Pr (upd (p_heap p) a (Some (Stream rq [] None [] None (p_got p)))) (match rq with Some _ => Some a | None => None end) (Some a) (p_bcur p) false false kp (p_back p) (p_res p) (p_in p) (p_pos p) (S (p_got p)) (p_out p).
Definition with_heap (p : prog) (hp : heap) (b : bst) : prog :=
  Pr hp (p_wait p) (p_fcur p) (p_bcur p) (p_fsent p) (p_fend p) (p_keep p) b (p_res p) (p_in p) (p_pos p) (p_got p) (p_out p).
Definition no_msg (b : bst) : nat := pred (length (b_log b)).
Definition whole_put (b b' : bst) (v : bev) : list (nat * nat) := match v, b_ph b' with EDetach _, CIdle => [(no_msg b, length (b_put b))] | _, _ => [] end.

Inductive hstep : st -> st -> Prop :=
(** *** The client connection, and what it hands on *)
| HFeed c p g v y : Ds (c_at c) v y -> (p_got p = c_n c \/ so_far (snd y) = so_far (cur c)) -> hstep (H c p g) (H (feed c v y) p g)
| HStream c p g a kp : p_got p = c_n c -> p_wait p = None -> p_fcur p = None -> p_fend p = false -> p_heap p a = None -> d_st K (cur c) = MData \/ d_st K (cur c) = MDone ->
    hstep (H c p g) (H c (open_stream p a (so_far (cur c)) kp) g)
| HWait c p g v y h h' z a s : p_got p = S (c_n c) -> Ds (c_at c) v y -> so_far (cur c) = Some h -> so_far (snd y) = Some h' -> d_data K (snd y) = d_data K (cur c) ++ z -> z <> [] ->
    p_wait p = Some a -> p_fcur p = Some a -> p_heap p a = Some s -> so_req s = Some h ->
    hstep (H c p g) (H (feed c v y) (with_heap p (upd (p_heap p) a (Some (Stream (Some h') (so_int s) (so_resp s) (so_lab s) (so_fin s) (so_no s)))) (p_back p)) g)
| HMore c p g v y h h' z a : p_got p = S (c_n c) -> Ds (c_at c) v y -> so_far (cur c) = Some h -> so_far (snd y) = Some h' -> d_data K (snd y) = d_data K (cur c) ++ z -> z <> [] ->
    p_bcur p = Some a -> p_fcur p = Some a -> b_cur (p_back p) <> None ->
    hstep (H c p g) (H (feed c v y) (with_heap p (p_heap p) (more_back h' z (p_back p))) g)
| HReuse w had n fr up p g m d e m' w' : p_got p = S n -> p_fcur p = None -> rec_of K w <> None ->
    At K kf m w -> Next cap m d e m' -> At K kf m' w' -> length (d_buf K w ++ d) <= cap ->
    hstep (H (Client (LOut, w) had n fr up) p g) (H (Client (LOut, w') (had ++ d) (S n) (fr ++ [length had - length (d_buf K w)]) up) p g)
(** *** The server connection *)
| HTake c hp fc bc fs fe kp bk rs i got z g a s h ph b' : hp a = Some s -> so_req s = Some h -> bstep bk (EAttach ph h) b' ->
    hstep (H c (Pr hp (Some a) fc bc fs fe kp bk rs i (length i) got z) g)
      (H c (Pr hp None fc (Some a) fs fe kp b' false i (length i) got z) (Log (g_for g ++ [so_no s]) (g_put g ++ [length (b_put bk)]) (g_whole g) (g_rd g) (g_wr g)))
| HAway c hp a fc bc fs fe kp bk rs i pos got z g : hstep (H c (Pr hp (Some a) fc bc fs fe kp bk rs i pos got z) g) (H c (Pr hp None fc bc fs fe kp bk rs i pos got z) g)
| HBack c hp wt fc bc fs fe kp bk rs i pos got z g v b' : bstep bk v b' -> ~ attaches v ->
    match v with EDetach r => (rs_done r = true -> rs = true) /\ (rs_kal r = true -> length i = pos) | _ => True end ->
    hstep (H c (Pr hp wt fc bc fs fe kp bk rs i pos got z) g)
      (H c (Pr hp wt fc (match v with EDetach _ => None | _ => bc end) fs fe kp b' rs i pos got z) (Log (g_for g) (g_put g) (g_whole g ++ whole_put bk b' v) (g_rd g) (g_wr g)))
| HRecv c hp wt fc bc fs fe kp bk rs i pos got z g x : hstep (H c (Pr hp wt fc bc fs fe kp bk rs i pos got z) g) (H c (Pr hp wt fc bc fs fe kp bk rs (i ++ x) pos got z) g)
| HFinal c hp wt fc fs fe kp bk i pos got z g a s sv q11 t rest r v why x : hp a = Some s -> b_cur bk = Some sv -> s_put sv <> [] ->
    skipn pos i = t ++ rest -> t <> [] -> reads_final q11 (meth_of (s_h sv)) t rest r -> HapResp.prun HapResp.PBefore (t ++ rest) = HapResp.PDone v (rp_code r) why x ->
    hstep (H c (Pr hp wt fc (Some a) fs fe kp bk false i pos got z) g)
      (H c (Pr (upd hp a (Some (Stream (so_req s) (so_int s) (Some (r, why)) (so_lab s) (Some (length (g_rd g))) (so_no s)))) wt fc (Some a) fs fe kp bk true i (pos + length t) got z)
        (Log (g_for g) (g_put g) (g_whole g) (g_rd g ++ [RdEv (no_msg bk) true (pos, pos + length t)]) (g_wr g)))
| HInterim c hp wt fc fs fe kp bk i pos got z g a s sv t rest why : hp a = Some s -> b_cur bk = Some sv -> s_put sv <> [] -> HapReq.ver11 (ver_of (s_h sv)) = true ->
    skipn pos i = t ++ rest -> reads_100 t rest why ->
    hstep (H c (Pr hp wt fc (Some a) fs fe kp bk false i pos got z) g)
      (H c (Pr (upd hp a (Some (Stream (so_req s) (so_int s ++ [why]) (so_resp s) (so_lab s ++ [length (g_rd g)]) (so_fin s) (so_no s)))) wt fc (Some a) fs fe kp bk false i (pos + length t) got z)
        (Log (g_for g) (g_put g) (g_whole g) (g_rd g ++ [RdEv (no_msg bk) false (pos, pos + length t)]) (g_wr g)))
(** *** To the client *)
| HRelay c hp wt bc fe kp bk rs i pos got z g a s why l : hp a = Some s -> so_int s = why :: l ->
    hstep (H c (Pr hp wt (Some a) bc false fe kp bk rs i pos got z) g)
      (H c (Pr (upd hp a (Some (Stream (so_req s) l (so_resp s) (tl (so_lab s)) (so_fin s) (so_no s)))) wt (Some a) bc false fe kp bk rs i pos got (z ++ text100 why))
        (Log (g_for g) (g_put g) (g_whole g) (g_rd g) (g_wr g ++ [WrEv (pred got) false (length z, length z + length (text100 why)) (hd_error (so_lab s))])))
| HPut c hp wt bc fe kp bk rs i pos got z g a s r why : hp a = Some s -> so_int s = [] -> so_resp s = Some (r, why) -> out_ok r ->
    hstep (H c (Pr hp wt (Some a) bc false fe kp bk rs i pos got z) g)
      (H c (Pr (upd hp a (Some (Stream (so_req s) [] None (so_lab s) None (so_no s)))) wt (Some a) bc true fe kp bk rs i pos got (z ++ final_text kp why r))
        (Log (g_for g) (g_put g) (g_whole g) (g_rd g) (g_wr g ++ [WrEv (pred got) true (length z, length z + length (final_text kp why r)) (so_fin s)])))
| HOwn c hp wt bc fe kp bk rs i pos got z g a s t : hp a = Some s -> so_int s = [] -> so_resp s = None -> t <> [] ->
    hstep (H c (Pr hp wt (Some a) bc false fe kp bk rs i pos got z) g)
      (H c (Pr hp wt (Some a) bc true fe kp bk rs i pos got (z ++ t))
        (Log (g_for g) (g_put g) (g_whole g) (g_rd g) (g_wr g ++ [WrEv (pred got) true (length z, length z + length t) None])))
(** *** The ends *)
| HDone c hp wt bc fe bk rs i pos got z g a : hstep (H c (Pr hp wt (Some a) bc true fe true bk rs i pos got z) g) (H c (Pr hp wt None bc true fe true bk rs i pos got z) g)
| HEnd c hp wt fc bc fs fe kp bk rs i pos got z g : hstep (H c (Pr hp wt fc bc fs fe kp bk rs i pos got z) g) (H c (Pr hp wt None bc fs true kp bk rs i pos got z) g)
| HDown c hp wt fc bc fs fe kp bk rs i pos got z g : hstep (H c (Pr hp wt fc bc fs fe kp bk rs i pos got z) g) (H c (Pr hp wt fc bc fs fe false bk rs i pos got z) g)
| HFree c hp wt fc bc fs fe kp bk rs i pos got z g a : wt <> Some a -> fc <> Some a -> bc <> Some a ->
    hstep (H c (Pr hp wt fc bc fs fe kp bk rs i pos got z) g) (H c (Pr (upd hp a None) wt fc bc fs fe kp bk rs i pos got z) g).

(** Accepted, with the octets [B] in the first read. *)
Definition prog0 : prog := Pr (fun _ => None) None None None false false false b0 false [] 0 0 [].
Definition log0 : log := Log [] [] [] [] [].
Definition start (B : octs) : st := H (Client (LOut, set_buf K (dst0 K Sg) B) B 0 [0] []) prog0 log0.
Definition init (s : st) : Prop := exists B, s = start B.
Inductive hrun : st -> Prop :=
| HR0 s : init s -> hrun s
| HRS s s' : hrun s -> hstep s s' -> hrun s'.

(** ** The ports *)
Definition h_out (s : st) : bytes := p_out (h_p s).
Definition h_sent (s : st) : bytes := b_sent (p_back (h_p s)).
Definition client_port : port st := Port (fun s c => starts (c_had (h_c s)) c) h_out.
Definition server_port : port st := Port (fun s c => starts (p_in (h_p s)) c) h_sent.
Definition haproxy : proxy := Proxy st init hstep client_port server_port.
End RUN.
Arguments h_c {K}. Arguments h_p {K}. Arguments h_log {K}. Arguments H {K}. Arguments Client {K}. Arguments c_at {K}. Arguments c_had {K}. Arguments c_n {K}. Arguments c_from {K}. Arguments c_upto {K}.
