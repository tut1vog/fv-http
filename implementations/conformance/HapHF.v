(** * IV184, IV189: one request that HAProxy completed, as an HF request

    The same layer as [NgxHF], for HAProxy's semantics
    ([HapFV.HapFinal]: runs of the demultiplexer, the request parsed, the
    octets left).  The octets are those of HF, so there is no encoding.

    - [hap_request] (IV184): the map: the start line, fields, data and
      trailers as HAProxy stores them; the version's octets are split at
      the dot;
    - [hap_same]: HF reads [q], HAProxy completes a request: the same
      method, target, version and content, the same Host, and the same
      values of every field that HAProxy does not rewrite;
    [hap_ahead] (IV302): the same when the run has received only part of
    the octets that HF reads; so it received all of the request;
    - [hap_message] (IV189): the abstract message;
    - [hap_plain_same]: where HAProxy rewrites no field, the same HF
      request; [hap_client_means]: and so the client's message.

    The premise about HAProxy's header calls is [HeadSpec.HeadReads]: a
    call that finishes reads the section as the reference's own functions
    do.  It is proved for the label machine of [h1_headers_to_hdr_list]
    ([h1/bridge/HeadMain.v], IV295), given the contracts of the field-value
    functions and the checks after the parser.  Its two limits show here:
    the method is not CONNECT, and the input buffer's room [cap] is at most
    [Int.max_signed].  The trailer stage is not part of it: a request
    without Transfer-Encoding never gets there ([head_kind]).  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Deviation HapReqLine HapHeaders HapChunked HapReq FwdSer PCHapStage HapFull H1Ser SenderRules HFTargetUri HFRouted HFMessage.
From HapFV Require HapOct HapChunk HapState HapObs HapInc HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HapCandFns IVHapCand HeadSpec.
From IVHF Require Import HapCap.
Import HapOct HapChunk HapState HapObs HapInc HapDemux HapDemuxSem HapFinal ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** The map (IV184) *)

Definition hap_request (r : hreq) : request :=
  let l := r_line r in mkRequest (hl_m l) (hl_u l) (version_of (hl_v l)) (r_hdrs r) (r_data r) (r_tlrs r).

(** ** What the header calls read *)

(** The body stage that a finished section leads to.  Nothing is said of
    the flags: the code sets more of them than the reference has. *)
Definition kind_ok (k : bk) (st : hmst) (len : N) : Prop :=
  match k with BNone => st = MDone | BLen m => st = MData /\ len = N.of_nat m | BChunk => st = MSize end.

Lemma find_connect m : find_meth m = MConnect -> m = m_connect.
Proof.
  intros H. apply bytes_eqb_eq. revert H. unfold find_meth, m_connect.
  do 6 (match goal with |- (if ?b then _ else _) = _ -> _ => destruct b end; [intros H; discriminate H|]).
  destruct (bytes_eqb m (s2b "CONNECT")); [reflexivity|]. match goal with |- (if ?b then _ else _) = _ -> _ => destruct b end; intros H; discriminate H.
Qed.

(** [HeadIs], one function after the other, is [head_dec]. *)
Lemma is_head c st len l hs : HeadIs c st len l hs -> hl_m l <> m_connect ->
  exists t k, head_dec c = HdDone t k [] /\ kind_ok k st len /\ l = HLine (mm t) (mu t) (mv t) /\ hs = mfs t.
Proof.
  intros (x1 & s & fs & addh & E1 & E2 & Eu & -> & Ev & Em & B) Nc. unfold head_dec. rewrite E1, E2, Eu, Ev, Em. cbn [negb].
  assert (Ec : is_connect (find_meth (hl_m l)) = false) by (destruct (find_meth (hl_m l)) eqn:F; try reflexivity; exfalso; exact (Nc (find_connect _ F))).
  rewrite Ec. unfold body_is in B. destruct (ix_te s).
  - destruct B as (-> & -> & ->). cbn [andb negb]. do 2 eexists. split; [reflexivity|]. cbn. destruct l. auto.
  - cbn [andb]. destruct (ix_clen s) as [m|]; do 2 eexists; (split; [reflexivity|]); destruct l; cbn in *; [|auto].
    destruct B as (-> & ->). rewrite N2Nat.id. auto.
Qed.

(** The candidate's stages read so. *)
Lemma cand_reads : HeadReads cand_stages.
Proof.
  intros c x st fl len l hs H _. cbn [st_head cand_stages] in H. destruct (cand_head_at _ _ _ _ _ _ _ H) as (t & k & K & Hk & -> & ->).
  specialize (K []). rewrite app_nil_r in K. cbn [hl_m hl_u hl_v]. unfold head_dec in K. destruct (hap_reqline c) as [[[m u] v] x1| |] eqn:E1; try discriminate.
  destruct (hap_headers false ix0 x1) as [s fs x2| |] eqn:E2; try discriminate. destruct (uri_check _ _ _) as [addh|] eqn:Eu; [|discriminate].
  destruct (ix_te s && match ix_clen s with Some _ => true | None => false end) eqn:T1; [discriminate K|]. destruct (ix_te s && negb (ix_chnk s)) eqn:T2; [discriminate K|].
  destruct (vsn_ok v) eqn:Ev; cbn [negb] in K; [|discriminate K]. destruct (mux_ok _ _ _ _) eqn:Em; cbn [negb] in K; [|discriminate K].
  assert (El : mm t = m /\ mu t = u /\ mv t = v /\ mfs t = fs ++ addh /\ x2 = [] /\ (is_connect (find_meth m) = false -> body_is s st len)).
  { unfold body_is. destruct (is_connect _); [injection K as <- <- ->; repeat split; auto; discriminate|]. destruct (ix_te s).
    - injection K as <- <- ->. destruct Hk as (-> & _). cbn [andb] in *. destruct (ix_clen s); [discriminate|]. apply negb_false_iff in T2. repeat split; auto.
    - destruct (ix_clen s); injection K as <- <- ->; destruct Hk as (-> & _ & ->); repeat split; auto. rewrite N2Nat.id. reflexivity. }
  destruct El as (-> & -> & -> & -> & -> & Hb). split; [eexists; reflexivity|]. intros Nc. exists x1, s, fs, addh. repeat (split; [first [assumption|reflexivity]|]).
  apply Hb. destruct (find_meth m) eqn:F; try reflexivity. exfalso. exact (Nc (find_connect _ F)).
Qed.

(** In terms of the octets that the section takes, whatever follows. *)
Lemma head_at T c x st fl len l hs : HeadReads T -> st_head T (c ++ x) (HrDone (length c) st fl len l hs) -> (Z.of_nat (length c) <= 2147483647)%Z ->
  (forall y, exists x1, hap_reqline (c ++ y) = QDone (hl_m l, hl_u l, hl_v l) x1) /\
  (hl_m l <> m_connect -> exists t k, (forall y, head_dec (c ++ y) = HdDone t k y) /\ kind_ok k st len /\ l = HLine (mm t) (mu t) (mv t) /\ hs = mfs t).
Proof.
  intros R H B. destruct (R _ _ _ _ _ _ _ H B) as ((x1 & E1) & H2). split.
  - intros y. destruct (reqline_own _ _ _ E1) as (c1 & _ & -> & Y). eexists. rewrite <- app_assoc. apply Y.
  - intros Nc. destruct (is_head _ _ _ _ _ (H2 Nc) Nc) as (t & k & E & Hk). exists t, k. split; [|exact Hk]. intros y. exact (head_dec_app _ _ _ _ y E).
Qed.

(** ** The header section and HF's reading *)

(** The body that [head_dec] announces is chunked only with a
    Transfer-Encoding. *)
Lemma head_kind p x t z q y c : head_dec x = HdDone t BChunk z -> Req p x q y c -> field_values s_transfer_encoding (req_fields q) <> [].
Proof.
  unfold head_dec. destruct (hap_reqline x) as [[[m u] v] x1| |] eqn:E1; try discriminate.
  destruct (hap_headers false ix0 x1) as [s fs0 x2| |] eqn:E2; try discriminate.
  destruct (uri_check _ _ _); [|discriminate]. destruct (_ && _); [discriminate|]. destruct (_ && _); [discriminate|].
  destruct (negb _); [discriminate|]. destruct (negb _); [discriminate|]. destruct (is_connect _); [discriminate|].
  destruct (ix_te s) eqn:Te; [|destruct (ix_clen s); discriminate]. intros _ HR.
  apply hap_reqline_refines in E1. destruct (hap_fields_back false _ x1 ix0 [] s fs0 x2 E2) as (fsH & out & HX & Hi & _).
  inversion HR as [x0 mq tq maj minor fsq x1q body trq x' forced close Hhead _ _ _ _ _ _]; subst.
  destruct (hap_rl_agree p x m u v x1 _ fsq x1q E1 Hhead) as (_ & _ & _ & HF).
  destruct (hap_det p false x1 fsH x2 HX None true fsq x1q HF) as (o & Ho & -> & _). rewrite flush_none in Ho. injection Ho as <-.
  pose proof (index_all_te false _ ix0 s out Hi) as Ete. rewrite Te in Ete. intros N. cbn [app req_fields] in N, Ete. rewrite N in Ete. discriminate Ete.
Qed.

(** The method that the call read is HF's. *)
Lemma head_method T p c x st fl len l hs w q y cl : HeadReads T -> st_head T (c ++ x) (HrDone (length c) st fl len l hs) -> (Z.of_nat (length c) <= 2147483647)%Z ->
  Req p (c ++ w) q y cl -> hl_m l = req_method q.
Proof.
  intros R H B HR. destruct (proj1 (head_at _ _ _ _ _ _ _ _ R H B) w) as (x1 & E1). apply hap_reqline_refines in E1.
  inversion HR as [x0 mq tq maj minor fsq x1q body trq x' forced close Hhead _ _ _ _ _ _]; subst.
  destruct (hap_rl_agree _ _ _ _ _ _ _ _ _ E1 Hhead) as (Em & _). cbn [req_method]. congruence.
Qed.

(** A finished section and body, without the chunked coding, is an
    acceptance of the reference; used in proofs only. *)
Lemma reads_model T p c wb r rest q y cl : HeadReads T -> (Z.of_nat (length c) <= 2147483647)%Z -> Reads T c wb r -> Req p (c ++ wb ++ rest) q y cl -> req_method q <> m_connect ->
  field_values s_transfer_encoding (req_fields q) = [] ->
  r_tlrs r = [] /\ exists cl', hap_req (c ++ wb ++ rest) = RAccept (hl_m (r_line r)) (hl_u (r_line r)) (hl_v (r_line r)) (r_hdrs r) (r_data r) [] rest cl'.
Proof.
  intros HR Bc (st & len & (x & Hh) & B) RQ Nc NT. rewrite <- (head_method _ _ _ _ _ _ _ _ _ _ _ _ _ HR Hh Bc RQ) in Nc.
  destruct (proj2 (head_at _ _ _ _ _ _ _ _ HR Hh Bc) Nc) as (t & k & K & Hk & El & Ef).
  assert (NC : k <> BChunk) by (intros ->; exact (head_kind _ _ _ _ _ _ _ (K _) RQ NT)).
  rewrite hap_req_head, K, Ef, El. cbn [hl_m hl_u hl_v]. inversion B as [Es E1 E2 E3|d Es Ed E1 E2 E3|w d g t' x' ts Es _ _ _ E1 E2 E3]; subst;
    destruct k as [|n|]; cbn in Hk; try congruence; try (destruct Hk; congruence).
  - split; [reflexivity|]. eexists. reflexivity.
  - destruct Hk as [_ Hk]. assert (Em : n = length (r_data r)) by lia. subst n. split; [reflexivity|]. exists (mc t). cbn [body_whole]. unfold lres.
    replace (_ <? _) with false by (symmetry; apply Nat.ltb_ge; rewrite length_app; lia).
    rewrite firstn_app_l, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

(** ** Sections that HAProxy keeps as they are *)

(** Names without "_"; no Connection, Upgrade or Transfer-Encoding;
    Content-Length in the grammar of RFC 9110 §8.6, one number. *)
Definition hap_plain (f : field) : bool :=
  let n := lower (fst f) in
  negb (has_us n) && negb (bytes_eqb n s_connection) && negb (bytes_eqb n HapHeaders.s_upgrade) && negb (bytes_eqb n s_transfer_encoding) &&
  (negb (bytes_eqb n s_content_length) || (negb (is_nil (snd f)) && forallb is_dig (snd f))).

Lemma cl_digits_word f : forall first cl w x cl' w' r, forallb is_dig x = true -> cl_digits f first cl w x = Some (cl', w', r) -> r = [] /\ w' = rev w ++ x.
Proof.
  induction f as [|f IH]; intros first cl w x cl' w' r D H; cbn [cl_digits] in H; [discriminate|]. destruct x as [|b x].
  - destruct first; [discriminate|]. injection H as _ <- <-. rewrite app_nil_r. auto.
  - cbn [forallb] in D. apply andb_true_iff in D as [Db D]. rewrite Db in H.
    destruct ((cl =? 0)%N && negb first && rej_cl_lead_zero); [discriminate|]. destruct (_ <? cl)%N; [discriminate|]. destruct (_ <? _)%N; [discriminate|].
    destruct (IH _ _ _ _ _ _ _ D H) as [-> ->]. split; [reflexivity|]. cbn [rev]. rewrite <- app_assoc. reflexivity.
Qed.

Lemma dig_nolws b : is_dig b = true -> hap_lws b = false. Proof. destruct b; vm_compute; congruence. Qed.

Lemma cl_parse_word v cl w : v <> [] -> forallb is_dig v = true -> cl_parse None v = Some (cl, w, true) -> w = v.
Proof.
  intros N D. unfold cl_parse. destruct v as [|b v]; [contradiction|]. cbn [cl_loop]. pose proof D as D'. cbn [forallb] in D'. apply andb_true_iff in D' as [Db _].
  rewrite (dig_nolws b Db). destruct (cl_digits _ _ _ _ _) as [[[c0 w0] r]|] eqn:E; [|discriminate]. destruct (cl_digits_word _ _ _ _ _ _ _ _ D E) as [-> ->].
  cbn. intros H. injection H as _ <-. reflexivity.
Qed.

Lemma cl_parse_first v cl w b : cl_parse None v = Some (cl, w, b) -> b = true.
Proof. unfold cl_parse. destruct (cl_loop _ _ _) as [[? ?]|]; [|discriminate]. intros H. injection H as _ _ <-. reflexivity. Qed.

(** With at most one Host and one Content-Length, nothing changes. *)
Lemma index_all_same fs : forallb hap_plain fs = true -> forall s0 s out, ix_resp s0 = false ->
  (length (field_values s_host fs) <= 1 /\ (field_values s_host fs <> [] -> ix_host s0 = None)) ->
  (length (field_values s_content_length fs) <= 1 /\ (field_values s_content_length fs <> [] -> ix_clen s0 = None)) ->
  index_all false s0 fs = Some (s, out) -> out = fs.
Proof.
  induction fs as [|[n v] fs IH]; intros P s0 s out R (H1 & H2) (L1 & L2) H; cbn [index_all] in H; [injection H as _ <-; reflexivity|].
  cbn [forallb] in P. apply andb_true_iff in P as [Pf P]. unfold hap_plain in Pf. cbn [fst snd] in Pf. rewrite !andb_true_iff in Pf. destruct Pf as [[[[Pu Pc] Pg] Pt] Pl].
  apply negb_true_iff in Pu, Pc, Pg, Pt. rewrite has_us_lower in Pu.
  destruct (index false s0 (n, v)) as [[s1 o]|] eqn:Ei; [|discriminate]. destruct (index_all false s1 fs) as [[s2 out']|] eqn:Ea; [|discriminate]. injection H as _ <-.
  unfold field_values in H1, H2, L1, L2. cbn [filter fst] in H1, H2, L1, L2.
  unfold index in Ei. rewrite Pu, !ieq_lower, Pt in Ei. destruct (bytes_eqb (lower n) s_content_length) eqn:El.
  - assert (Nh : bytes_eqb (lower n) s_host = false) by (apply bytes_eqb_eq in El; rewrite El; reflexivity). rewrite Nh in H1, H2.
    cbn [negb orb] in Pl. apply andb_true_iff in Pl as [Pn Pd]. rewrite (L2 ltac:(discriminate)) in Ei.
    destruct (cl_parse None v) as [[[cl w] b]|] eqn:Ep; [|discriminate]. pose proof (cl_parse_first _ _ _ _ Ep) as ->.
    assert (w = v) as -> by (apply (cl_parse_word v cl w); [destruct v; [discriminate Pn|discriminate]|exact Pd|exact Ep]).
    injection Ei as <- <-. cbn [app]. f_equal. cbn [map length] in L1. refine (IH P (set_clen s0 cl) _ _ R (conj H1 H2) _ Ea).
    fold (field_values s_content_length fs) in L1. destruct (field_values s_content_length fs); [|cbn in L1; lia]. split; [cbn; lia|congruence].
  - rewrite Pc, Pg, R in Ei. cbn [negb andb] in Ei. destruct (bytes_eqb (lower n) s_host) eqn:Eh.
    + rewrite (H2 ltac:(discriminate)) in Ei. destruct (auth_forbidden v); [discriminate|]. injection Ei as <- <-. cbn [app]. f_equal.
      cbn [map length] in H1. refine (IH P (set_host s0 v) _ _ R _ (conj L1 L2) Ea).
      fold (field_values s_host fs) in H1. destruct (field_values s_host fs); [|cbn in H1; lia]. split; [cbn; lia|congruence].
    + injection Ei as <- <-. cbn [app]. f_equal. exact (IH P s0 _ _ R (conj H1 H2) (conj L1 L2) Ea).
Qed.

(** ** One request (IV189) *)

(** What the request that HF reads and the one that HAProxy holds share.
    Of the other names HAProxy rewrites Connection and Upgrade, writes
    Content-Length anew, and drops a name with "_". *)
Record HapCorresponds (q a : request) : Prop := mkHapCorr {
  hc_method : req_method a = req_method q;
  hc_target : req_target a = req_target q;
  hc_version : req_version a = req_version q;
  hc_body : req_body a = req_body q;
  hc_host : forall h, field_values s_host (req_fields q) = [h] -> field_values s_host (req_fields a) = [h];
  hc_fields : forall n, keep_hap n = true -> field_values n (req_fields a) = field_values n (req_fields q);
  hc_trailers : req_trailers a = []
}.

Section Hap.
  Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (cap : nat).
  Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq).
  Hypothesis HR : HeadReads (whole0 K C).
  Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.

  (** Some run of the demultiplexer that received [w], in any pieces,
      completed [r] and left [rest]; no waiting call rewrote the buffer
      and no finished section was undone. *)
  Definition Completes (w : bytes) (r : hreq) (rest : bytes) : Prop := QuietReports K Kq C cap w r rest.

  (** The section fits in the buffer ([HapCap.head_within]). *)
  Lemma completes_head w r rest : Completes w r rest -> exists c wb, w = c ++ wb ++ rest /\ Reads (whole0 K C) c wb r /\ length c <= cap.
  Proof.
    intros A. destruct (quiet_exact K Kok Kq C cap OK QOK w r rest A) as (c & wb & E & Rd). exists c, wb. split; [exact E|]. split; [exact Rd|].
    destruct A as (b & tr & o & s & R & G & Ew & _). destruct (demux_quiet K Kok Kq C cap OK _ _ _ _ R G) as (_ & _ & D). destruct Rd as (st & len & Hh & _). rewrite Ew in E.
    exact (head_within K Kok Kq C cap OK QOK _ _ _ _ _ _ _ _ _ _ _ R ltac:(intros k; rewrite D; discriminate) E Hh).
  Qed.

  (** [z]: octets of the stream that the run has not received.  That the
      request is received whole is not asked: it follows ([hap_ahead]). *)
  Lemma completes_ahead p w z r rest q y c : Completes w r rest -> Req p (w ++ z) q y c -> req_method q <> m_connect -> field_values s_transfer_encoding (req_fields q) = [] ->
    r_tlrs r = [] /\ exists cl, hap_req (w ++ z) = RAccept (hl_m (r_line r)) (hl_u (r_line r)) (hl_v (r_line r)) (r_hdrs r) (r_data r) [] (rest ++ z) cl.
  Proof.
    intros A H Nc NT. destruct (completes_head _ _ _ A) as (c0 & wb & -> & Rd & Lc). assert (Bc : (Z.of_nat (length c0) <= 2147483647)%Z) by lia.
    rewrite <- !app_assoc in *. exact (reads_model _ _ _ _ _ _ _ _ _ HR Bc Rd H Nc NT).
  Qed.

  Lemma completes_model p w r rest q y c : Completes w r rest -> Req p w q y c -> req_method q <> m_connect -> field_values s_transfer_encoding (req_fields q) = [] ->
    r_tlrs r = [] /\ exists cl, hap_req w = RAccept (hl_m (r_line r)) (hl_u (r_line r)) (hl_v (r_line r)) (r_hdrs r) (r_data r) [] rest cl.
  Proof. intros A H. pose proof (completes_ahead p w [] r rest q y c A) as X. rewrite !app_nil_r in X. exact (X H). Qed.

  Theorem hap_ahead p w z r rest q y c : Completes w r rest -> Req p (w ++ z) q y c -> req_method q <> m_connect -> field_values s_transfer_encoding (req_fields q) = [] ->
    (exists h, field_values s_host (req_fields q) = [h]) -> HapCorresponds q (hap_request r) /\ rest ++ z = y.
  Proof.
    intros A H Nc NT (h & Hh). destruct (completes_ahead _ _ _ _ _ _ _ _ A H Nc NT) as (T & cl & M).
    destruct (hap_req_agree _ _ _ _ _ _ _ _ _ _ _ _ _ M H) as (H1 & H2 & H3 & H4).
    destruct (hap_req_agree_full _ _ _ _ _ _ _ _ _ _ _ _ _ M H) as (H5 & s & out & addh & Hi & Hu & Hf).
    destruct (index_all_host1 _ h Hh ix0 s out eq_refl eq_refl Hi) as [Hs Ho]. rewrite Hs in Hu. rewrite (uri_check_host _ _ _ _ Hu), app_nil_r in Hf.
    split; [|congruence]. unfold hap_request. constructor; cbn [req_method req_target req_version req_fields req_body req_trailers]; [congruence..| | |exact T].
    - intros h' Hh'. rewrite Hf, Ho. congruence.
    - intros n Kn. rewrite Hf. exact (fv_index_all false n Kn _ ix0 s out Hi).
  Qed.

  Theorem hap_same p w r rest q y c : Completes w r rest -> Req p w q y c -> req_method q <> m_connect -> field_values s_transfer_encoding (req_fields q) = [] ->
    (exists h, field_values s_host (req_fields q) = [h]) -> HapCorresponds q (hap_request r) /\ rest = y.
  Proof. intros A H. pose proof (hap_ahead p w [] r rest q y c A) as X. rewrite !app_nil_r in X. exact (X H). Qed.

  (** The abstract message: control data, content, and the values of the
      names above. *)
  Theorem hap_message p w r rest q y c cx mq : Completes w r rest -> Req p w q y c -> req_method q <> m_connect -> field_values s_transfer_encoding (req_fields q) = [] ->
    (exists h, field_values s_host (req_fields q) = [h]) -> request_msg cx q = Some mq ->
    exists ma, request_msg cx (hap_request r) = Some ma /\ rest = y /\ ms_control ma = ms_control mq /\ ms_version ma = ms_version mq /\ ms_content ma = ms_content mq /\
      (forall n, keep_hap n = true \/ n = s_host -> field_values n (ms_headers ma) = field_values n (ms_headers mq)) /\ ms_trailers ma = [].
  Proof.
    intros A H Nc NT Hh M. destruct (hap_same p w r rest q y c A H Nc NT Hh) as [[E1 E2 E3 E4 E5 E6 E7] ->]. destruct Hh as (h & Hh).
    unfold request_msg in *. assert (T : target_of cx (hap_request r) = target_of cx q) by (unfold target_of, host_field; rewrite E1, E2, (E5 h Hh), Hh; reflexivity).
    rewrite T. destruct (target_of cx q) as [u|]; [|discriminate M]. injection M as <-. eexists. split; [reflexivity|]. split; [reflexivity|].
    cbn [ms_control ms_version ms_headers ms_content ms_trailers]. rewrite E1. repeat (split; [first [reflexivity|assumption]|]). split; [|exact E7].
    intros n [Kn| ->]; [exact (E6 n Kn)|rewrite Hh; exact (E5 h Hh)].
  Qed.

  (** Where HAProxy rewrites nothing: one HF request, so one message for
      every server context. *)
  Theorem hap_plain_same p w r rest q y c : Completes w r rest -> Req p w q y c -> req_method q <> m_connect -> forallb hap_plain (req_fields q) = true -> req_trailers q = [] ->
    (exists h, field_values s_host (req_fields q) = [h]) -> length (field_values s_content_length (req_fields q)) <= 1 ->
    hap_request r = q /\ (forall cx, request_msg cx (hap_request r) = request_msg cx q) /\ rest = y.
  Proof.
    intros A H Nc Pl Tr (h & Hh) L1.
    assert (NT : field_values s_transfer_encoding (req_fields q) = []).
    { unfold field_values. clear -Pl. induction (req_fields q) as [|f fs IH]; [reflexivity|]. cbn [forallb filter] in *. apply andb_true_iff in Pl as [P Pl].
      unfold hap_plain in P. rewrite !andb_true_iff in P. destruct P as [[_ P] _]. apply negb_true_iff in P. rewrite P. exact (IH Pl). }
    destruct (hap_same p w r rest q y c A H Nc NT (ex_intro _ h Hh)) as [[E1 E2 E3 E4 _ _ E7] ->]. destruct (completes_model _ _ _ _ _ _ _ A H Nc NT) as (_ & cl & M).
    destruct (hap_req_agree_full _ _ _ _ _ _ _ _ _ _ _ _ _ M H) as (_ & s & out & addh & Hi & Hu & Hf).
    destruct (index_all_host1 _ h Hh ix0 s out eq_refl eq_refl Hi) as [Hs _]. rewrite Hs in Hu. rewrite (uri_check_host _ _ _ _ Hu), app_nil_r in Hf.
    assert (E : req_fields (hap_request r) = req_fields q).
    { cbn [hap_request req_fields]. rewrite Hf. apply (index_all_same _ Pl ix0 s out eq_refl); [rewrite Hh; split; [cbn; lia|reflexivity]|split; [exact L1|reflexivity]|exact Hi]. }
    assert (X : hap_request r = q) by (destruct q, (hap_request r); cbn in *; congruence). rewrite X. auto.
  Qed.

  (** What a client means by the octets it sent. *)
  Theorem hap_client_means w u q cx y r rest : Sends ToOrigin w u q -> ser_ok q = true -> req_method q <> m_connect -> SchemeOf cx u -> forallb hap_plain (req_fields q) = true ->
    Completes (ser q ++ y) r rest ->
    hap_request r = q /\ rest = y /\ exists a, request_msg cx (hap_request r) = Some a /\ Means (meant_msg w u q) a.
  Proof.
    intros S O Nc Sc Pl A. pose proof O as O'. unfold ser_ok in O'. rewrite !andb_true_iff in O'. destruct O' as [[[[[_ Hh] _] Tr] Cl] _].
    apply host_one in Hh. assert (T : req_trailers q = []) by (destruct (req_trailers q); [reflexivity|discriminate Tr]).
    assert (L : length (field_values s_content_length (req_fields q)) <= 1).
    { unfold cl_ok in Cl. destruct (field_values s_content_length (req_fields q)) as [|v1 [|v2 vs]]; [cbn; lia|cbn; lia|discriminate Cl]. }
    destruct (hap_plain_same strict _ r rest q y _ A (ser_roundtrip q y O) Nc Pl T Hh L) as (E & _ & R).
    split; [exact E|]. split; [exact R|]. rewrite E. exact (read_means _ _ _ _ _ S (fun _ => Sc)).
  Qed.
End Hap.
