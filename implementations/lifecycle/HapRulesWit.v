(** * Requests for the forwarding rules, computed (IV483)

    Each is run through [HapDemux] with the reference's flags, so every
    premise of [HapRules] holds ([Goes_on]).

    Kept: [get_with_via], [post_with_via]: with one Via line behind it the
    output is one that HF allows, at the level that keeps every SHOULD.

    Not kept, and for no configuration of the proxy, unless it is named:
    - [trace_zero], [options_five]: Max-Forwards 0 is forwarded; 5 stays 5;
    - [keep_alive_left]: "Connection: keep-alive" with Keep-Alive;
    - [hop_differs]: two requests with "Connection: X-Hop" and two values;
    - [host_named]: "Connection: host" and Host stays;
    - [te_unnamed]: "TE: gzip, trailers" that Connection does not name goes on
      as "TE: trailers", neither the client's value nor announced;
    - [loop_goes]: a request that already carries the proxy's own name in
      Via, for an authority that is the proxy itself.
    Of another kind:
    - [length_zeros]: "Content-Length: 05" is a valid request that HAProxy
      refuses; so its output always has the text that HF asks for;
    - [underscore]: a name with an underscore is dropped, which HF allows if
      the proxy is configured to block it.

    Function models; no octet of these was sent to a real program.  No
    axiom. *)
From Stdlib Require String.
From Stdlib Require Import List Bool NArith ZArith Arith Lia.
From FvHttp Require Import HapHeaders HapReq.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser FwdSer Proxy ClientReq HFContext HFVia HFProxy.
From HapFV Require Import HapOct HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapHtx HapEmit.
From IVHF Require Import HapHF HapHFWitness HapHFConn.
From IVLife Require Import HapOutput HapForward HapForwardWit HapOptions HapRules.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation Q1 := (quiet_stages unit top CF).
Local Abbreviation done := (Completes unit top CF 1024).

(** What HAProxy sends for [q] when it holds [r]. *)
Definition out (r : hreq) (len : N) : request := fwd_request phi0 (rec_from r len).
Definition Goes_on (q : request) (r : hreq) (len : N) : Prop := done (ser q ++ more) r more /\ Sent phi0 (rec_from r len) q (out r len).
Lemma goes_on q r len h : ser_ok q = true -> req_method q <> m_connect -> done (ser q ++ more) r more -> FlagsOf q (r_flags r) -> D (rec_from r len) = DFwd h -> Goes_on q r len.
Proof. intros Ok Nc R F HD. split; [exact R|]. exact (forward_sent unit top top CF 1024 cf_ok cf_quiet cf_reads ltac:(lia) phi0 q more r more len h Ok Nc R F HD). Qed.
Ltac flags_w := split; [vm_compute; reflexivity|]; do 2 eexists; split; [vm_compute; reflexivity|]; repeat split; vm_compute; reflexivity.
Ltac head_only q hs fl := let R := fresh "R" in pose proof (DRun0 unit Q1 (no_undo unit) 1024 (ser q ++ more) ltac:(le_c)) as R; enter_f R; head_f R (length (ser q)) MDone fl 0%N q hs; fin_f R; report R.
Ltac goes_w R := eapply goes_on; [vm_compute; reflexivity|discriminate|exact R|flags_w|vm_compute; reflexivity].

Definition get (fs : list (String.string * String.string)) : request := mkRequest (b "GET") (b "/") (1, 1) ((b "Host", b "a") :: map (fun f => (b (fst f), b (snd f))) fs) [] [].

Definition q_ka := get [("Connection", "keep-alive"); ("Keep-Alive", "timeout=5")].
Definition q_h1 := get [("Connection", "X-Hop"); ("X-Hop", "1")].
Definition q_h2 := get [("Connection", "X-Hop"); ("X-Hop", "2")].
Definition q_nh := get [("Connection", "host")].
Definition q_te := get [("TE", "gzip, trailers")].
Definition q_lo := get [("Via", "1.1 p")].
Definition q_us := get [("X_A", "1")].
Definition q_tr := mkRequest (b "TRACE") (b "/") (1, 1) [(b "Host", b "a"); (b "Max-Forwards", b "0")] [] [].
Definition q_op := mkRequest (b "OPTIONS") (b "*") (1, 1) [(b "Host", b "a"); (b "Max-Forwards", b "5")] [] [].
Definition q_05 := mkRequest (b "POST") (b "/") (1, 1) [(b "Host", b "a"); (b "Content-Length", b "05")] (b "hello") [].

Definition r_ka := held q_ka [(b "Host", b "a"); (b "Keep-Alive", b "timeout=5")] 80.
Definition r_h1 := held q_h1 (req_fields q_h1) 16.
Definition r_h2 := held q_h2 (req_fields q_h2) 16.
Definition r_nh := held q_nh (req_fields q_nh) 16.
Definition r_te := held q_te (req_fields q_te) 16.
Definition r_lo := held q_lo (req_fields q_lo) 16.
Definition r_us := held q_us [(b "Host", b "a")] 16.
Definition r_tr := held q_tr (req_fields q_tr) 16.
Definition r_op := held q_op (req_fields q_op) 16.
Definition r_ge := held q_get (req_fields q_get) 16.
Definition r_po := held q_post (req_fields q_post) 17.

Lemma d_ka : done (ser q_ka ++ more) r_ka more. Proof. head_only q_ka [(b "Host", b "a"); (b "Keep-Alive", b "timeout=5")] 80%N. Qed.
Lemma d_h1 : done (ser q_h1 ++ more) r_h1 more. Proof. head_only q_h1 (req_fields q_h1) 16%N. Qed.
Lemma d_h2 : done (ser q_h2 ++ more) r_h2 more. Proof. head_only q_h2 (req_fields q_h2) 16%N. Qed.
Lemma d_nh : done (ser q_nh ++ more) r_nh more. Proof. head_only q_nh (req_fields q_nh) 16%N. Qed.
Lemma d_te : done (ser q_te ++ more) r_te more. Proof. head_only q_te (req_fields q_te) 16%N. Qed.
Lemma d_lo : done (ser q_lo ++ more) r_lo more. Proof. head_only q_lo (req_fields q_lo) 16%N. Qed.
Lemma d_us : done (ser q_us ++ more) r_us more. Proof. head_only q_us [(b "Host", b "a")] 16%N. Qed.
Lemma d_tr : done (ser q_tr ++ more) r_tr more. Proof. head_only q_tr (req_fields q_tr) 16%N. Qed.
Lemma d_op : done (ser q_op ++ more) r_op more. Proof. head_only q_op (req_fields q_op) 16%N. Qed.

Theorem all_go : Goes_on q_ka r_ka 0 /\ Goes_on q_h1 r_h1 0 /\ Goes_on q_h2 r_h2 0 /\ Goes_on q_nh r_nh 0 /\ Goes_on q_te r_te 0 /\ Goes_on q_lo r_lo 0 /\ Goes_on q_us r_us 0 /\
  Goes_on q_tr r_tr 0 /\ Goes_on q_op r_op 0 /\ Goes_on q_get r_ge 0 /\ Goes_on q_post r_po 5.
Proof.
  split; [goes_w d_ka|]. split; [goes_w d_h1|]. split; [goes_w d_h2|]. split; [goes_w d_nh|]. split; [goes_w d_te|]. split; [goes_w d_lo|]. split; [goes_w d_us|].
  split; [goes_w d_tr|]. split; [goes_w d_op|]. split; [goes_w get_done|goes_w post_done].
Qed.
Lemma sent q r len : Goes_on q r len -> Sent phi0 (rec_from r len) q (out r len). Proof. intros H. exact (proj2 H). Qed.

(** ** A configuration that suits the simple requests *)
Definition px0 : proxy := mkPx (b "p") (fun _ => false) (fun _ => false) 9 has_us (bytes_eqb s_close) (fun _ => []) (fun _ _ => false) false None.
Lemma no_us q n : forallb (fun f : field => negb (has_us (fst f))) (req_fields q) = true -> has_us n = true -> field_values n (req_fields q) = [].
Proof.
  intros H U. unfold field_values. induction (req_fields q) as [|f fs IH]; [reflexivity|]. cbn [forallb] in H. apply andb_true_iff in H as [Hf H]. cbn [filter].
  rewrite eqb_no; [exact (IH H)|]. intros E. rewrite <- E, has_us_lower in U. rewrite U in Hf. discriminate Hf.
Qed.
Ltac simple := constructor; [intros o I; vm_compute in I; repeat (destruct I as [<-|I]; [vm_compute; tauto|]); destruct I|
  intros n I; cbn [In] in I; repeat (destruct I as [<-|I]; [vm_compute; reflexivity|]); destruct I|vm_compute; first [reflexivity|discriminate]|intros n U; intros _; exact U|vm_compute; discriminate|vm_compute; reflexivity|vm_compute; reflexivity].
Lemma get_simple : Simple q_get px0. Proof. simple. Qed.
Lemma post_simple : Simple q_post px0. Proof. simple. Qed.
Theorem get_with_via : FwdReq Should px0 q_get (with_via px0 (out r_ge 0)).
Proof. apply (only_via phi0 (rec_from r_ge 0)); [apply sent, all_go|exact get_simple]. Qed.
Theorem post_with_via : FwdReq Should px0 q_post (with_via px0 (out r_po 5)).
Proof. apply (only_via phi0 (rec_from r_po 5)); [apply sent, all_go|exact post_simple]. Qed.

(** ** Rules that are not kept *)
Theorem trace_zero lv px : field_values s_max_forwards (req_fields (out r_tr 0)) = [b "0"] /\ ~ MfOk px q_tr (out r_tr 0) /\ ~ FwdReq lv px q_tr (out r_tr 0).
Proof.
  assert (S : Sent phi0 (rec_from r_tr 0) q_tr (out r_tr 0)) by (apply sent, all_go). assert (N : ~ MfOk px q_tr (out r_tr 0)) by (rewrite (rule_max _ _ _ _ px S); intros H; specialize (H eq_refl); vm_compute in H; discriminate H).
  split; [vm_compute; reflexivity|]. split; [exact N|]. intros F. exact (N (fq_max _ _ _ _ F)).
Qed.
Theorem options_five px : field_values s_max_forwards (req_fields (out r_op 0)) = [b "5"] /\ ~ MfOk px q_op (out r_op 0).
Proof.
  assert (S : Sent phi0 (rec_from r_op 0) q_op (out r_op 0)) by (apply sent, all_go). split; [vm_compute; reflexivity|]. rewrite (rule_max _ _ _ _ px S). intros H. specialize (H eq_refl). vm_compute in H. discriminate H.
Qed.
Theorem keep_alive_left lv px : req_fields (out r_ka 0) = [(b "host", b "a"); (b "keep-alive", b "timeout=5")] /\ ~ HopOk lv px remade_req (req_fields q_ka) (req_fields (out r_ka 0)).
Proof.
  split; [vm_compute; reflexivity|]. apply (rule_keep_alive phi0 (rec_from r_ka 0)); [apply sent, all_go|vm_compute; auto|vm_compute; discriminate].
Qed.
Theorem hop_differs lv lv' px : ~ (HopOk lv px remade_req (req_fields q_h1) (req_fields (out r_h1 0)) /\ HopOk lv' px remade_req (req_fields q_h2) (req_fields (out r_h2 0))).
Proof.
  apply (named_twice phi0 (rec_from r_h1 0) q_h1 _ phi0 (rec_from r_h2 0) q_h2 _ px lv lv' (b "x-hop")); [apply sent, all_go|apply sent, all_go| | |vm_compute; auto|vm_compute; auto|vm_compute; discriminate|vm_compute; discriminate|vm_compute; discriminate].
  - intros [X|X]; vm_compute in X; [discriminate X|]. repeat (destruct X as [X|X]; [discriminate X|]). exact X.
  - vm_compute. intros X. repeat (destruct X as [X|X]; [discriminate X|]). exact X.
Qed.
Theorem host_named lv px : In s_host (conn_options (req_fields q_nh)) /\ field_values s_host (req_fields (out r_nh 0)) = [b "a"] /\ ~ FwdReq lv px q_nh (out r_nh 0).
Proof.
  split; [vm_compute; auto|]. split; [vm_compute; reflexivity|]. intros F. apply (forward_iff phi0 (rec_from r_nh 0)) in F; [|apply sent, all_go]. destruct F as (_ & F & _). apply F. vm_compute. auto.
Qed.
Theorem te_unnamed lv px : field_values s_te_n (req_fields (out r_te 0)) = [b "trailers"] /\ ~ HopOk lv px remade_req (req_fields q_te) (req_fields (out r_te 0)).
Proof.
  split; [vm_compute; reflexivity|]. intros (_ & _ & H). destruct (H s_te_n ltac:(vm_compute; tauto)) as [X|[(_ & X)|(_ & X & _)]]; vm_compute in X; [discriminate X|destruct X as [X|[X _]]; [exact X|discriminate X]|discriminate X].
Qed.
(** The proxy "p" that is itself the authority "a", and sees its own name. *)
Definition px_self_a : proxy := mkPx (b "p") (fun _ => false) (bytes_eqb (b "a")) 9 has_us (bytes_eqb s_close) (fun _ => []) (fun _ _ => false) false None.
Theorem loop_goes : (exists h, D (rec_from r_lo 0) = DFwd h) /\ ~ LoopOk px_self_a q_lo.
Proof. split; [eexists; vm_compute; reflexivity|]. intros H. specialize (H ltac:(vm_compute; reflexivity)). vm_compute in H. discriminate H. Qed.

(** ** Of another kind *)
Theorem length_zeros : ser_ok q_05 = true /\ field_values s_content_length (req_fields q_05) = [b "05"] /\ index_all false ix0 (req_fields q_05) = None.
Proof. repeat split; vm_compute; reflexivity. Qed.
Theorem underscore : field_values (b "x_a") (req_fields q_us) = [b "1"] /\ field_values (b "x_a") (req_fields (out r_us 0)) = [] /\ FwdReq Should px0 q_us (with_via px0 (out r_us 0)).
Proof. repeat (split; [vm_compute; reflexivity|]). apply (only_via phi0 (rec_from r_us 0)); [apply sent, all_go|simple]. Qed.
