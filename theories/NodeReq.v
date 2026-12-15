(** * Node.js 26.15.0 [http.Server]: deviations from RFC 9112

    [Llhttp] models what llhttp 9.5.0 accepts with the flags Node.js sets
    by default; [LlhttpHeaders.ll_headers_refines] shows that its header
    section is exactly [Fields node_profile].  This file collects the
    places where llhttp, or the JavaScript layer above it
    (lib/internal/http/server.js, J below, and src/node_http_parser.cc,
    C below, at node v26.15.0, commit d818f1a8; T, U, K, N as in [Llhttp]), parts from every RFC profile.

    Each witness [w] comes with two facts:
    - what the model does with [w] (computed);
    - that no permission profile of the master spec accepts [w]
      ([HapReq.no_profile] through the executable [spec lenient]), or that
      every [Req] for [w] must close the connection.

    Every witness was also sent to a real Node.js 26.15.0 server
    ([validation/node/]); the behaviour seen there is the one the model
    predicts.  The docs (docs/node-profile.md) say for each one whether
    the conclusion comes from the source alone or was also observed. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts SpRun Exec Mono Main Client HapReqLine Llhttp.
From FvHttp Require HapReq HapConn LlhttpReq.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

Definition ll_accepts (o : lres) : Prop :=
  match o with LAccept _ _ _ _ _ _ _ _ _ => True | _ => False end.

Definition ll_end (o : lres) : option mend :=
  match o with LAccept _ _ _ _ _ _ _ _ e => Some e | _ => None end.

Definition ll_rest (o : lres) : option bytes :=
  match o with LAccept _ _ _ _ _ _ _ r _ => Some r | _ => None end.

Definition rfc_none (w : bytes) : Prop := forall p, ~ exists r rest c, Req p w r rest c.

Ltac witness := split; [vm_compute; exact I|unfold rfc_none; apply HapReq.no_profile; intros r rest c; vm_compute; discriminate].

(** ** Request line *)

(** D1. CR and LF before the request line: llhttp skips any mix of them
    ([start] T:276-277 matches CR and LF and stays in [start]); RFC 9112 §2.2 allows
    only empty lines (CRLF, or bare LF when the profile says so). *)
Definition w_lead_cr : bytes := [CR; CR; LF] ++ req_of ["GET / HTTP/1.1"; "Host: a"] [].
Theorem node_dev_lead_cr : ll_accepts (ll_req w_lead_cr) /\ rfc_none w_lead_cr.
Proof. witness. Qed.

(** D2. HTTP/2.0 in an HTTP/1 request line: llhttp takes versions 0.9,
    1.0, 1.1 and 2.0 for HTTP ([checkVersion], T:306); the spec answers
    505. *)
Definition w_h20 : bytes := req_of ["GET / HTTP/2.0"; "Host: a"] [].
Theorem node_dev_h20 : ll_accepts (ll_req w_h20) /\ rfc_none w_h20.
Proof. witness. Qed.

(** D3. A protocol name other than HTTP: llhttp parses RTSP and ICE
    lines in the same parser ([req_after_http_start], T:493-500). *)
Definition w_rtsp : bytes := req_of ["GET / RTSP/1.0"; "Host: a"] [].
Theorem node_dev_rtsp : ll_accepts (ll_req w_rtsp) /\ rfc_none w_rtsp.
Proof. witness. Qed.

(** D4. Target bytes outside request-target: [URL_CHAR] is every visible
    byte but '#' and '?' (K:374); a fragment is read and kept (U). *)
Definition w_target : bytes := req_of ["GET /a{b}#f HTTP/1.1"; "Host: a"] [].
Theorem node_dev_target : ll_accepts (ll_req w_target) /\ rfc_none w_target.
Proof. witness. Qed.

(** D5. A target starting with '*' followed by more bytes (U: [*] goes to
    the path state). *)
Definition w_star : bytes := req_of ["GET *x HTTP/1.1"; "Host: a"] [].
Theorem node_dev_star : ll_accepts (ll_req w_star) /\ rfc_none w_star.
Proof. witness. Qed.

(** D6. Two '@' in the authority of an absolute-form target. *)
Definition w_two_at : bytes := req_of ["GET http://a@b@c/ HTTP/1.1"; "Host: c"] [].
Theorem node_dev_two_at : ll_accepts (ll_req w_two_at) /\ rfc_none w_two_at.
Proof. witness. Qed.

(** D7. HTTP/0.9 request line ("GET /x" CRLF) followed by a header
    section: llhttp reads the fields and the body of a request whose line
    has no version (T: [req_http_complete] after a URL ended by CR/LF
    goes on to the headers); the spec answers 400. *)
Definition w_h09 : bytes := req_of ["GET /x"; "Host: a"; "Connection: keep-alive"; "Content-Length: 3"] (s2b "abc").
Theorem node_dev_h09 : ll_accepts (ll_req w_h09) /\ rfc_none w_h09.
Proof. witness. Qed.

Theorem node_h09_keep : ll_end (ll_req w_h09) = Some MKeep.
Proof. vm_compute. reflexivity. Qed.

(** ** Framing *)

(** D8. A Transfer-Encoding element that is not a token list: llhttp
    looks only for a final "chunked" (T:747-770); "a@b" is not
    transfer-coding. *)
Definition w_te_junk : bytes :=
  req_of ["POST / HTTP/1.1"; "Host: a"; "Transfer-Encoding: a@b, chunked"] (s2b "0" ++ crlf ++ crlf).
Theorem node_dev_te_junk : ll_accepts (ll_req w_te_junk) /\ rfc_none w_te_junk.
Proof. witness. Qed.

(** D9. Chunk extensions outside chunk-ext: an empty name, an empty value,
    a quote inside a token value ([chunk_extensions] and after, T:1011-1050). *)
Definition w_ext_noname : bytes :=
  req_of ["POST / HTTP/1.1"; "Host: a"; "Transfer-Encoding: chunked"]
    (s2b "1;=x" ++ crlf ++ s2b "a" ++ crlf ++ s2b "0" ++ crlf ++ crlf).
Theorem node_dev_ext_noname : ll_accepts (ll_req w_ext_noname) /\ rfc_none w_ext_noname.
Proof. witness. Qed.

Definition w_ext_novalue : bytes :=
  req_of ["POST / HTTP/1.1"; "Host: a"; "Transfer-Encoding: chunked"]
    (s2b "0;a=" ++ crlf ++ crlf).
Theorem node_dev_ext_novalue : ll_accepts (ll_req w_ext_novalue) /\ rfc_none w_ext_novalue.
Proof. witness. Qed.

Definition w_ext_quote : bytes :=
  req_of ["POST / HTTP/1.1"; "Host: a"; "Transfer-Encoding: chunked"]
    (s2b "0;a=b""c""" ++ crlf ++ crlf).
Theorem node_dev_ext_quote : ll_accepts (ll_req w_ext_quote) /\ rfc_none w_ext_quote.
Proof. witness. Qed.

(** D10. Host: llhttp does not look at Host, and the JavaScript layer
    only checks that HTTP/1.1 has one (J:1429,
    [requireHostHeader]); two Host lines pass both. *)
Definition w_two_host : bytes := req_of ["GET / HTTP/1.1"; "Host: a"; "Host: b"] [].
Theorem node_dev_two_host : ll_accepts (ll_req w_two_host) /\ rfc_none w_two_host.
Proof. witness. Qed.

(** D11. CONNECT with an origin-form target: llhttp pauses for upgrade on
    any CONNECT (N:11 [llhttp__before_headers_complete]); the target
    must be authority-form (RFC 9112 §3.2.3). *)
Definition w_connect_path : bytes := req_of ["CONNECT /x HTTP/1.1"; "Host: a"] [].
Theorem node_dev_connect_path : ll_accepts (ll_req w_connect_path) /\ rfc_none w_connect_path.
Proof. witness. Qed.

Theorem node_connect_upgrade : ll_end (ll_req w_connect_path) = Some MUpgrade.
Proof. vm_compute. reflexivity. Qed.

(** D12. Upgrade with an invalid Transfer-Encoding: when Upgrade and
    "Connection: upgrade" are present and the message has no body by
    llhttp's count (no chunked, Content-Length 0 or absent), llhttp pauses
    for upgrade before it checks Transfer-Encoding (N:36-60); the RFC
    rejects the final non-chunked coding. *)
Definition w_upg_te : bytes :=
  req_of ["GET / HTTP/1.1"; "Host: a"; "Upgrade: x"; "Connection: upgrade"; "Transfer-Encoding: gzip"] [].
Theorem node_dev_upg_te : ll_accepts (ll_req w_upg_te) /\ rfc_none w_upg_te.
Proof. witness. Qed.

Theorem node_upg_te_upgrade : ll_end (ll_req w_upg_te) = Some MUpgrade /\ ll_rest (ll_req w_upg_te) = Some [].
Proof. vm_compute. auto. Qed.

(** The same through CONNECT. *)
Definition w_connect_te : bytes :=
  req_of ["CONNECT a:1 HTTP/1.1"; "Host: a:1"; "Transfer-Encoding: gzip"] [].
Theorem node_dev_connect_te : ll_accepts (ll_req w_connect_te) /\ rfc_none w_connect_te.
Proof. witness. Qed.

(** ** Persistence

    RFC 9112 §9.3 lets an HTTP/1.0 connection persist only with a
    "keep-alive" connection option and no "close"; §6.1 forces a close
    after Transfer-Encoding in HTTP/1.0.  llhttp sets [F_CONNECTION_CLOSE]
    and [F_CONNECTION_KEEP_ALIVE] independently and, for a version other
    than 1.1, keeps the connection when [F_CONNECTION_KEEP_ALIVE] is set
    ([llhttp_should_keep_alive], N:153: it tests close only for 1.1);
    "Proxy-Connection" counts as "Connection" (K:505).  So for these
    inputs llhttp goes on to the next request where every [Req] closes. *)

Lemma is_nil_sim nm fs fs' : fs_sim fs fs' ->
  is_nil_list (field_values nm fs) = is_nil_list (field_values nm fs').
Proof.
  intros H. pose proof (field_values_sim nm fs fs' H) as E.
  destruct (field_values nm fs), (field_values nm fs'); try reflexivity; discriminate.
Qed.

Definition must_close (r : request) : bool :=
  negb (persistent (snd (req_version r)) (req_fields r)) ||
  ((snd (req_version r) =? 0) && negb (is_nil_list (field_values s_transfer_encoding (req_fields r)))).

(** If [spec lenient] reads [w] as a request that must close, every
    profile's reading of [w] must close. *)
Lemma close_forced w :
  (forall r rest c, spec lenient w = OAccept r rest c -> must_close r = true) ->
  forall p r rest c, Req p w r rest c -> c = true.
Proof.
  intros H p r rest c HR.
  destruct c; [reflexivity|exfalso].
  pose proof (Req_mono p lenient (profile_le_lenient p) _ _ _ _ HR) as HL.
  destruct (spec_complete lenient _ _ _ _ HL) as (r' & c' & E & Hs).
  specialize (H _ _ _ E).
  inversion HR as [x0 m t maj minor fs x1 body tr x' forced close Hh _ _ _ _ Hb Hcl]; subst.
  destruct (Hcl eq_refl) as [Hf Hp].
  destruct Hs as (_ & _ & Hv & Hfs & _).
  unfold must_close in H. cbn [req_version req_fields] in Hv, Hfs. rewrite <- Hv in H. cbn [snd] in H.
  rewrite <- (persistent_sim _ _ _ Hfs), <- (is_nil_sim _ _ _ Hfs) in H.
  rewrite Hp in H. cbn [negb orb] in H.
  pose proof (HapConn.reqbody_forced _ _ _ _ _ _ _ _ _ Hb) as Ef. rewrite Hf in Ef.
  destruct minor; [|discriminate]. cbn in H, Ef.
  rewrite H in Ef. destruct (is_nil_list (field_values s_content_length fs)); discriminate.
Qed.

Ltac keep_witness :=
  split; [vm_compute; reflexivity|apply close_forced; intros r rest c E; vm_compute in E;
          injection E as <- _ _; vm_compute; reflexivity].

(** D13. HTTP/1.0 with "Connection: keep-alive, close". *)
Definition w_ka_close : bytes := req_of ["GET / HTTP/1.0"; "Connection: keep-alive, close"] [].
Theorem node_dev_ka_close :
  ll_end (ll_req w_ka_close) = Some MKeep /\ forall p r rest c, Req p w_ka_close r rest c -> c = true.
Proof. keep_witness. Qed.

(** D14. HTTP/1.0 with "Proxy-Connection: keep-alive". *)
Definition w_proxy_ka : bytes := req_of ["GET / HTTP/1.0"; "Proxy-Connection: keep-alive"] [].
Theorem node_dev_proxy_ka :
  ll_end (ll_req w_proxy_ka) = Some MKeep /\ forall p r rest c, Req p w_proxy_ka r rest c -> c = true.
Proof. keep_witness. Qed.

(** D15. HTTP/1.0 with chunked and keep-alive (RFC 9112 §6.1: MUST close). *)
Definition w_h10_chunked : bytes :=
  req_of ["POST / HTTP/1.0"; "Connection: keep-alive"; "Transfer-Encoding: chunked"] (s2b "0" ++ crlf ++ crlf).
Theorem node_dev_h10_chunked :
  ll_end (ll_req w_h10_chunked) = Some MKeep /\ forall p r rest c, Req p w_h10_chunked r rest c -> c = true.
Proof. keep_witness. Qed.

(** The pipelined request after each of them is parsed and handed to the
    application (seen on Node.js 26.15.0: the handler runs, its response
    is never sent because the first response says "Connection: close"). *)
Example node_ka_close_next :
  length (fst (ll_stream (w_ka_close ++ req_of ["GET /2 HTTP/1.1"; "Host: a"] []))) = 2.
Proof. vm_compute. reflexivity. Qed.

(** ** The Node.js read loop

    [Parser::Execute] (C:897-930) hands llhttp one buffer per read.  When llhttp
    pauses with [HPE_PAUSED_UPGRADE] and the server has no listener that
    takes the upgrade ([shouldUpgradeCallback] is false: the default is
    [listenerCount('upgrade') > 0], J:626), the server resumes the parser
    ([llhttp_resume_after_upgrade]) but [Execute] returns the offset of the
    pause, and the bytes of that buffer after the request are never given
    to llhttp again.  The next read starts a new request.  So what the
    server sees depends on how the bytes were split into reads.

    [node_feed] runs the model over a list of reads, keeping an
    incomplete tail ([LMore]) for the next read as llhttp keeps its state. *)

Inductive nstop := NIdle | NErr | NClosed | NUpgrade (rest : bytes).

Fixpoint nloop (fuel : nat) (upg : bool) (x : bytes) : list lmsg * option bytes * option nstop :=
  (* (messages, tail to keep for the next read, stop) *)
  match fuel with
  | 0 => ([], Some x, None)
  | S f =>
      if only_crlf x then ([], Some [], None) else
      match ll_req x with
      | LErr => ([], None, Some NErr)
      | LMore => ([], Some x, None)
      | LAccept m u v fs _ b _ r e =>
          let msg := (m, u, v, fs, b) in
          match e with
          | MKeep => let '(ms, t, st) := nloop f upg r in (msg :: ms, t, st)
          | MClose => ([msg], None, Some NClosed)
          | MUpgrade =>
              if upg then ([msg], None, Some (NUpgrade r))
              else ([msg], Some [], None)            (* rest of this read dropped *)
          end
      end
  end.

Fixpoint node_feed (upg : bool) (pend : bytes) (reads : list bytes) : list lmsg * option nstop :=
  match reads with
  | [] => ([], if only_crlf pend then Some NIdle else None)
  | y :: ys =>
      let x := pend ++ y in
      let '(ms, t, st) := nloop (S (length x)) upg x in
      match st, t with
      | Some s, _ => (ms, Some s)
      | None, Some t' => let '(ms', st') := node_feed upg t' ys in (ms ++ ms', st')
      | None, None => (ms, Some NErr)
      end
  end.

Definition node_msgs (upg : bool) (reads : list bytes) : list lmsg := fst (node_feed upg [] reads).

(** D16. An Upgrade request followed by another request in the same read:
    without an upgrade listener the second request is dropped; in two
    reads it is answered.  The RFC reads the second request in both
    cases: a server MAY ignore Upgrade (RFC 9110 §7.8), and then the
    bytes after the request are the next request. *)
Definition w_upg : bytes := req_of ["GET /u HTTP/1.1"; "Host: a"; "Upgrade: x"; "Connection: upgrade"] [].
Definition w_next : bytes := req_of ["GET /n HTTP/1.1"; "Host: a"] [].

Theorem node_dev_upgrade_split :
  length (node_msgs false [w_upg ++ w_next]) = 1 /\
  length (node_msgs false [w_upg; w_next]) = 2 /\
  (exists r c, spec lenient (w_upg ++ w_next) = OAccept r w_next c /\ c = false).
Proof. vm_compute. repeat split; eauto. Qed.

(** The reads after the one that was cut go on as usual: the reply to
    the third request takes the place a front end expects for the
    second (response queue poisoning when the front end pipelines). *)
Example node_upgrade_next_read :
  map (fun '(_, u, _, _, _) => u) (node_msgs false [w_upg ++ w_next; req_of ["GET /3 HTTP/1.1"; "Host: a"] []])
  = [s2b "/u"; s2b "/3"].
Proof. vm_compute. reflexivity. Qed.

(** With a listener the rest of the read goes to the listener as [head]. *)
Example node_upgrade_listener :
  snd (node_feed true [] [w_upg ++ w_next]) = Some (NUpgrade w_next).
Proof. vm_compute. reflexivity. Qed.

(** D17. "Connection: close" (or a close found in a trailer section,
    which llhttp reads with the header states, T:1100) followed by a pipelined request in
    the same read: llhttp is in [closed] and reports
    [HPE_CLOSED_CONNECTION] on the next byte (T:1158).  Node.js answers
    400 for that error ([socketOnError], J:1021), and the 400 goes out before
    the response to the first request.  The RFC only says the server
    MUST NOT process the bytes after close (RFC 9112 §9.6). *)
Definition w_close_pipe : bytes :=
  req_of ["GET / HTTP/1.1"; "Host: a"; "Connection: close"] [] ++ w_next.
Example node_close_pipe : snd (ll_stream w_close_pipe) = LSDataAfterClose.
Proof. vm_compute. reflexivity. Qed.

Definition w_trailer_close : bytes :=
  req_of ["POST / HTTP/1.1"; "Host: a"; "Transfer-Encoding: chunked"]
    (s2b "0" ++ crlf ++ s2b "Connection: close" ++ crlf ++ crlf) ++ w_next.
Example node_trailer_close : snd (ll_stream w_trailer_close) = LSDataAfterClose.
Proof. vm_compute. reflexivity. Qed.

(** The RFC does not take trailer fields as connection options: [spec]
    reads this as a persistent request followed by [w_next]. *)
Example rfc_trailer_close :
  exists r c, spec lenient w_trailer_close = OAccept r w_next c /\ c = false.
Proof. vm_compute. eauto. Qed.

(** D18. Upgrade with a Transfer-Encoding llhttp does not count as
    chunked.  llhttp's Transfer-Encoding automaton ends in "chunked" only
    when nothing but OWS follows the last "chunked" (T:755-770); with a
    parameter ("chunked;x=1") the message is not chunked for llhttp, and
    with Upgrade and "Connection: upgrade" it has no body, so llhttp pauses
    for upgrade right after the header section (N:36).  A profile that
    takes parameters on chunked ([chunked_params]) reads a chunked body
    and the next request after it.  This is the one place where
    [LlhttpReq.node_req_agree] does not give the same boundary, and it is
    a real one: Node.js 26.15.0 hands the chunked body and the request
    after it to the 'upgrade' listener as [head], or drops them when there
    is none (seen). *)
Definition chunk_body : bytes := s2b "1" ++ crlf ++ s2b "Z" ++ crlf ++ s2b "0" ++ crlf ++ crlf.
Definition w_upg_chunked : bytes :=
  req_of ["GET /u HTTP/1.1"; "Host: a"; "Upgrade: x"; "Connection: upgrade"; "Transfer-Encoding: chunked;x=1"]
    chunk_body ++ w_next.

Theorem node_dev_upgrade_chunked :
  (match ll_req w_upg_chunked with
   | LAccept _ _ _ _ _ b _ r e => b = [] /\ e = MUpgrade /\ r = chunk_body ++ w_next
   | _ => False end) /\
  exists r c, Req lenient_req w_upg_chunked r w_next c /\ req_body r = s2b "Z".
Proof.
  split; [vm_compute; auto|].
  pose proof (spec_sound lenient_req w_upg_chunked eq_refl) as A.
  remember (spec lenient_req w_upg_chunked) as o eqn:E. vm_compute in E. subst o.
  cbn [Allowed] in A. eexists _, _. split; [exact A|vm_compute; reflexivity].
Qed.
