(** * V06 / U3 (HAProxy): the implementation back end on the full observation

    The HAProxy counterpart of [NgxFull].  [HapReq.hap_req_agree] gives
    agreement with the RFC on method, target and content; this file adds
    the version and the field section and lifts HAProxy as a back end to
    [CompSpec.Full].

    - [hap_req_shape]: what [hap_req] accepted came from the request line,
      the field loop, and [uri_check]; the fields it returns are the
      indexed ones ([HapHeaders.index_all]) followed by a Host field
      [uri_check] may add for an absolute-form target without Host.
    - [hap_req_agree_full]: the version HAProxy reads is the RFC's
      ([version_of]), and the indexed fields are the RFC's field section
      run through [index_all].
    - [fv_index_all]: [index_all] keeps every field whose name has no '_'
      and is not Content-Length, Connection, Upgrade or Host, values
      untouched ([keep_hap]); [index_all_host1]: one Host field is kept
      as is and recorded, so [uri_check] adds nothing ([uri_check_host]).
    - [hap_full_mr], [hap_full_exact], [hap_full]: behind any front end
      whose writes are in [qw_ok], HAProxy takes a [CompSpec.Full] prefix
      of them -- boundary, identity, origin, content with version, the
      Host values, and every header field in [N_hap] -- with the
      rewrites of [InstH1.W_h1].
    - [hap_drops_us]: a field named "x_a" (a valid token) is written and
      missing from HAProxy's request; Content-Length, Connection and
      Upgrade are rewritten by HAProxy (normalised, hop-by-hop tokens
      removed) and are outside [N_hap].
    - [hap_full_exact_sp], [hap_full_sp]: the same on the "name: value"
      bytes nginx writes ([ReqFwdSp.qw_bytes_sp]). *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts Deviation Exec Main Mono Complete Ambiguity
  HapReqLine HapHeaders HapChunked HapReq SpRun FwdSer H1Ser ReqFwd ReqFwdSp CompSpec CompStream CompRefine InstH1 SpFull.
Import ListNotations.

(** ** The shape of an accepted request *)

Lemma hap_req_shape x m u v fs b tr r c :
  hap_req x = RAccept m u v fs b tr r c ->
  exists x1 s fs0 x2 addh, hap_reqline x = QDone (m, u, v) x1 /\ hap_headers false ix0 x1 = HDone s fs0 x2 /\
    uri_check (find_meth m) u (ix_host s) = Some addh /\ fs = fs0 ++ addh.
Proof.
  intros H. unfold hap_req in H.
  destruct (hap_reqline x) as [[[m0 u0] v0] x1| |] eqn:E1; try discriminate.
  destruct (hap_headers false ix0 x1) as [s fs0 x2| |] eqn:E2; try discriminate.
  destruct (uri_check (find_meth m0) u0 (ix_host s)) as [addh|] eqn:E3; [|discriminate].
  destruct (ix_te s && match ix_clen s with Some _ => true | None => false end); [discriminate|].
  destruct (ix_te s && negb (ix_chnk s)); [discriminate|].
  destruct (vsn_ok v0); [|discriminate]. cbn [negb] in H.
  destruct (mux_ok (find_meth m0) v0 s (fs0 ++ addh)); [|discriminate]. cbn [negb] in H.
  assert (K : m0 = m /\ u0 = u /\ v0 = v /\ fs0 ++ addh = fs).
  { destruct (is_connect (find_meth m0)).
    - injection H as -> -> -> -> _ _ _ _. auto.
    - destruct (ix_te s).
      + destruct (hap_chunked x2) as [b1 tr1 r1| |]; try discriminate. injection H as -> -> -> -> _ _ _ _. auto.
      + destruct (ix_clen s) as [n|].
        * destruct (length x2 <? N.to_nat n); [discriminate|]. injection H as -> -> -> -> _ _ _ _. auto.
        * injection H as -> -> -> -> _ _ _ _. auto. }
  destruct K as (-> & -> & -> & <-). exists x1, s, fs0, x2, addh. auto.
Qed.

Theorem hap_req_agree_full q x m u v fs b tr r c rq r' c' :
  hap_req x = RAccept m u v fs b tr r c -> Req q x rq r' c' ->
  req_version rq = version_of v /\
  exists s out addh, index_all false ix0 (req_fields rq) = Some (s, out) /\
    uri_check (find_meth m) u (ix_host s) = Some addh /\ fs = out ++ addh.
Proof.
  intros H HR. destruct (hap_req_shape _ _ _ _ _ _ _ _ _ H) as (x1 & s & fs0 & x2 & addh & E1 & E2 & E3 & ->).
  apply hap_reqline_refines in E1.
  destruct (hap_fields_back false _ x1 ix0 [] s fs0 x2 E2) as (fsH & out & HX & Hi & Hfs).
  inversion HR as [x0 mq t maj minor fsq x1q body trq x' forced close Hhead Hmaj Ht Hh _ Hb0 Hcl]; subst.
  destruct (hap_rl_agree q x m u v x1 _ fsq x1q E1 Hhead) as (Erl' & _ & _ & HF).
  assert (Ev : (1, minor) = version_of v) by (clear -Erl'; congruence).
  destruct (hap_det q false x1 fsH x2 HX None true fsq x1q HF) as (o & Ho & -> & _).
  rewrite flush_none in Ho. injection Ho as <-. cbn [app rev] in *.
  cbn [req_version req_fields]. split; [exact Ev|]. exists s, out, addh. auto.
Qed.

(** ** What [index_all] keeps *)

Definition s_conn : bytes := s_connection.

Definition keep_hap (nm : bytes) : bool :=
  negb (has_us nm) && negb (bytes_eqb nm s_content_length) && negb (bytes_eqb nm s_connection) &&
  negb (bytes_eqb nm HapHeaders.s_upgrade) && negb (bytes_eqb nm s_host).

Lemma fv_app nm a b0 : field_values nm (a ++ b0) = field_values nm a ++ field_values nm b0.
Proof. unfold field_values. rewrite filter_app, map_app. reflexivity. Qed.

Lemma fv_other nm (f : field) : bytes_eqb (lower (fst f)) nm = false -> field_values nm [f] = [].
Proof. intros H. unfold field_values. cbn [filter]. rewrite H. reflexivity. Qed.

Lemma index_names tlr s f s1 o : index tlr s f = Some (s1, o) -> Forall (fun g => fst g = fst f) o.
Proof.
  destruct f as [n v]. unfold index.
  repeat match goal with
         | |- context [if ?b then _ else _] => destruct b
         | |- context [match te_parse ?s ?v with _ => _ end] => destruct (te_parse s v)
         | |- context [match cl_parse ?p ?v with _ => _ end] => destruct (cl_parse p v) as [[[? ?] [|]]|]
         | |- context [match ix_host ?s with _ => _ end] => destruct (ix_host s)
         | |- context [let (_, _) := ?e in _] => destruct e
         end;
    intros H; try discriminate; injection H as _ <-; repeat constructor.
Qed.

Lemma fv_names nm n o : Forall (fun g => fst g = n) o -> bytes_eqb (lower n) nm = false -> field_values nm o = [].
Proof.
  induction 1 as [|g o Hg _ IH]; intros Hn; [reflexivity|].
  change (g :: o) with ([g] ++ o). rewrite fv_app, IH by exact Hn. rewrite fv_other; [reflexivity|]. rewrite Hg. exact Hn.
Qed.

Lemma ieq_lower n s : ieq n s = bytes_eqb (lower n) s. Proof. reflexivity. Qed.

Lemma index_plain tlr s f s1 o : index tlr s f = Some (s1, o) -> keep_hap (lower (fst f)) = true -> o = [f].
Proof.
  destruct f as [n v]. cbn [fst]. unfold keep_hap. rewrite has_us_lower.
  intros H K. rewrite !andb_true_iff in K. destruct K as [[[[Hu Hcl] Hco] Hup] Hho].
  apply negb_true_iff in Hu, Hcl, Hco, Hup, Hho.
  unfold index in H. rewrite Hu in H. rewrite !ieq_lower in H.
  destruct (bytes_eqb (lower n) s_transfer_encoding).
  - destruct (te_parse s v); [injection H as _ <-; reflexivity|discriminate].
  - rewrite Hcl, Hco, Hup, Hho, andb_false_r in H. injection H as _ <-. reflexivity.
Qed.

Theorem fv_index_all tlr nm : keep_hap nm = true -> forall fs s0 s out,
  index_all tlr s0 fs = Some (s, out) -> field_values nm out = field_values nm fs.
Proof.
  intros K. induction fs as [|f fs IH]; intros s0 s out H; cbn [index_all] in H.
  - injection H as _ <-. reflexivity.
  - destruct (index tlr s0 f) as [[s1 o]|] eqn:Ei; [|discriminate].
    destruct (index_all tlr s1 fs) as [[s2 out']|] eqn:Ea; [|discriminate]. injection H as _ <-.
    change (f :: fs) with ([f] ++ fs). rewrite !fv_app, (IH _ _ _ Ea). f_equal.
    destruct (bytes_eqb (lower (fst f)) nm) eqn:En.
    + apply bytes_eqb_eq in En. rewrite (index_plain _ _ _ _ _ Ei) by (rewrite En; exact K). reflexivity.
    + rewrite (fv_names nm (fst f) o (index_names _ _ _ _ _ Ei) En), fv_other by exact En. reflexivity.
Qed.

(** ** Host *)

Lemma te_word_hr s w s' : te_word s w = Some s' -> ix_host s' = ix_host s /\ ix_resp s' = ix_resp s.
Proof.
  unfold te_word, set_te. cbv zeta.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    intros H; try discriminate; injection H as <-; auto.
Qed.

Lemma te_loop_hr f : forall s x s', te_loop f s x = Some s' -> ix_host s' = ix_host s /\ ix_resp s' = ix_resp s.
Proof.
  induction f as [|f IH]; intros s x s' H; cbn [te_loop] in H; [injection H as <-; auto|].
  destruct x as [|c x']; [injection H as <-; auto|].
  destruct (hap_lws c); [exact (IH _ _ _ H)|].
  destruct (fve false false (c :: x')) as [w r0].
  destruct r0 as [|b0 [|b1 r1]]; [| discriminate |];
    (destruct (te_word s (rtrim_lws w)) as [s1|] eqn:Ew; [|discriminate]);
    destruct (te_word_hr _ _ _ Ew) as [A B]; destruct (IH _ _ _ H) as [C D]; split; congruence.
Qed.

Lemma te_parse_hr s v s' : te_parse s v = Some s' -> ix_host s' = ix_host s /\ ix_resp s' = ix_resp s.
Proof.
  unfold te_parse. destruct (is_nil v); [discriminate|]. intros H. apply te_loop_hr in H. exact H.
Qed.

(** A field that is not Host leaves the recorded Host and the direction
    alone, and puts no Host field out. *)
Lemma index_nohost tlr s f s1 o :
  bytes_eqb (lower (fst f)) s_host = false -> index tlr s f = Some (s1, o) ->
  ix_host s1 = ix_host s /\ ix_resp s1 = ix_resp s /\ field_values s_host o = [].
Proof.
  intros Hn H. destruct f as [n v]. cbn [fst] in Hn.
  assert (Hfo : field_values s_host o = []) by exact (fv_names _ _ _ (index_names _ _ _ _ _ H) Hn).
  unfold index in H. rewrite !ieq_lower, Hn, andb_false_r in H.
  destruct (has_us n); [injection H as <- _; auto|].
  destruct (bytes_eqb (lower n) s_transfer_encoding).
  { destruct (te_parse s v) eqn:Et; [|discriminate]. injection H as <- _. apply te_parse_hr in Et. tauto. }
  destruct (bytes_eqb (lower n) s_content_length).
  { destruct (cl_parse (ix_clen s) v) as [[[cl w] [|]]|]; [injection H as <- _..|discriminate]; cbn; auto. }
  destruct (bytes_eqb (lower n) s_connection).
  { destruct (conn_parse (negb tlr) s v) as [s' v'] eqn:Ec.
    assert (K : ix_host s' = ix_host s /\ ix_resp s' = ix_resp s)
      by (unfold conn_parse in Ec; injection Ec as <- _; split; reflexivity).
    destruct (is_nil v'); injection H as <- _; tauto. }
  destruct (bytes_eqb (lower n) HapHeaders.s_upgrade).
  { destruct (upg_parse (negb tlr) s v) as [s' v'] eqn:Ec.
    assert (K : ix_host s' = ix_host s /\ ix_resp s' = ix_resp s)
      by (unfold upg_parse in Ec; injection Ec as <- _; split; reflexivity).
    destruct (is_nil v'); injection H as <- _; tauto. }
  injection H as <- _. auto.
Qed.

Lemma index_all_nohost tlr fs : field_values s_host fs = [] -> forall s0 s out,
  index_all tlr s0 fs = Some (s, out) ->
  ix_host s = ix_host s0 /\ ix_resp s = ix_resp s0 /\ field_values s_host out = [].
Proof.
  induction fs as [|f fs IH]; intros Hf s0 s out H; cbn [index_all] in H.
  - injection H as <- <-. auto.
  - change (f :: fs) with ([f] ++ fs) in Hf. rewrite fv_app in Hf. apply app_eq_nil in Hf as [Hf1 Hf2].
    destruct (index tlr s0 f) as [[s1 o]|] eqn:Ei; [|discriminate].
    destruct (index_all tlr s1 fs) as [[s2 out']|] eqn:Ea; [|discriminate]. injection H as <- <-.
    assert (Hn : bytes_eqb (lower (fst f)) s_host = false).
    { destruct (bytes_eqb (lower (fst f)) s_host) eqn:E; [|reflexivity].
      unfold field_values in Hf1. cbn [filter] in Hf1. rewrite E in Hf1. discriminate. }
    destruct (index_nohost _ _ _ _ _ Hn Ei) as (A & B & C). destruct (IH Hf2 _ _ _ Ea) as (D & E & F).
    rewrite fv_app, C, F. split; [congruence|split; [congruence|reflexivity]].
Qed.

Theorem index_all_host1 fs h : field_values s_host fs = [h] -> forall s0 s out,
  ix_host s0 = None -> ix_resp s0 = false -> index_all false s0 fs = Some (s, out) ->
  ix_host s = Some h /\ field_values s_host out = [h].
Proof.
  induction fs as [|f fs IH]; intros Hf s0 s out Hh Hr H; [discriminate|]. cbn [index_all] in H.
  destruct (index false s0 f) as [[s1 o]|] eqn:Ei; [|discriminate].
  destruct (index_all false s1 fs) as [[s2 out']|] eqn:Ea; [|discriminate]. injection H as <- <-.
  change (f :: fs) with ([f] ++ fs) in Hf. rewrite fv_app in Hf. rewrite fv_app.
  destruct (bytes_eqb (lower (fst f)) s_host) eqn:En.
  - (* the Host field *)
    unfold field_values at 1 in Hf. cbn [filter map] in Hf. rewrite En in Hf. cbn [map app] in Hf.
    injection Hf as Hv Hrest.
    destruct f as [n v]. cbn [fst snd] in En, Hv. subst v.
    assert (Hu : has_us n = false) by (rewrite <- has_us_lower; apply bytes_eqb_eq in En; rewrite En; reflexivity).
    unfold index in Ei. rewrite Hu, !ieq_lower, En in Ei. apply bytes_eqb_eq in En.
    rewrite En in Ei. cbn [bytes_eqb] in Ei. rewrite Hr, Hh in Ei. cbn [negb andb] in Ei.
    destruct (auth_forbidden h); [discriminate|]. injection Ei as <- <-.
    destruct (index_all_nohost false fs Hrest _ _ _ Ea) as (A & _ & C).
    rewrite A, C. split; [reflexivity|]. unfold field_values. cbn [filter map fst snd app]. rewrite En.
    replace (bytes_eqb s_host s_host) with true by (symmetry; apply bytes_eqb_eq; reflexivity). reflexivity.
  - rewrite fv_other in Hf by exact En. cbn [app] in Hf.
    destruct (index_nohost _ _ _ _ _ En Ei) as (A & B & C).
    rewrite C. cbn [app]. apply (IH Hf s1); [congruence|congruence|exact Ea].
Qed.

Lemma uri_check_host mt u h addh : uri_check mt u (Some h) = Some addh -> addh = [].
Proof.
  unfold uri_check. destruct u as [|c u']; [discriminate|].
  destruct (byte_eqb c x2a); [destruct mt; destruct (is_nil u'); intros H; try discriminate; injection H as <-; reflexivity|].
  destruct (byte_eqb c x2f); [destruct (is_connect mt); intros H; try discriminate; injection H as <-; reflexivity|].
  destruct (auth_forbidden _); [discriminate|]. destruct (negb _); [discriminate|].
  intros H. injection H as <-. reflexivity.
Qed.

(** ** HAProxy as a reader of whole requests *)

Definition hap_full_mr : mreader request byte := fun x =>
  match hap_req x with
  | RAccept m u v fs b tr r c => MAcc (mkRequest m u (version_of v) fs b tr) r c
  | RErr => MRej
  | RMore => MMore
  end.

Definition R_hap (rh rs : request) : Prop :=
  req_method rh = req_method rs /\ req_target rh = req_target rs /\
  req_version rh = req_version rs /\ req_body rh = req_body rs /\
  field_values s_host (req_fields rh) = field_values s_host (req_fields rs) /\
  forall nm, keep_hap nm = true -> field_values nm (req_fields rh) = field_values nm (req_fields rs).

Lemma host_one fs : host_ok 1 fs = true -> exists h, field_values s_host fs = [h].
Proof.
  unfold host_ok. destruct (field_values s_host fs) as [|h [|h' hs]]; cbn; try discriminate. eauto.
Qed.

Lemma hap_full_exact : faithful_exact byte qwrite request request qw_bytes qw_full R_hap qw_ok hap_full_mr.
Proof.
  split.
  - intros v r c E. unfold hap_full_mr in E. destruct faithful_hap as [Hn _]. unfold be_hap in Hn.
    destruct (hap_req []); discriminate.
  - intros [hx m t fs fr body] y v r c (Hx & Hok & Hfr) E. unfold hap_full_mr, qw_bytes in E.
    cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
    destruct (hap_req (qser hx m t fs fr body ++ y)) as [m' u' v' fs' b' tr' r' c'| |] eqn:Eh; try discriminate E.
    injection E as <- <- _.
    pose proof (qser_roundtrip hx m t fs fr body y Hx Hok Hfr) as HR.
    destruct (hap_req_agree _ _ _ _ _ _ _ _ _ _ _ _ _ Eh HR) as (Hm & Ht & Hb & Hr).
    destruct (hap_req_agree_full _ _ _ _ _ _ _ _ _ _ _ _ _ Eh HR) as (Hv & s & out & addh & Hi & Hu & ->).
    cbn [req_method req_target req_body req_version req_fields] in *. subst.
    unfold qser_ok in Hok. rewrite !andb_true_iff in Hok. destruct Hok as [[[[[_ _] _] _] Hho] _].
    destruct (host_one fs Hho) as [h Hh].
    destruct (index_all_host1 fs h Hh ix0 s out eq_refl eq_refl Hi) as [Hs Hout].
    rewrite Hs in Hu. rewrite (uri_check_host _ _ _ _ Hu), app_nil_r.
    split; [|reflexivity]. unfold R_hap, qw_full. cbn [req_method req_target req_body req_version req_fields].
    repeat split; [symmetry; exact Hv|rewrite Hout; cbn [qw_fs]; rewrite Hh; reflexivity|].
    intros nm K. cbn [qw_fs]. exact (fv_index_all false nm K fs ix0 s out Hi).
Qed.

(** On the "name: value" bytes nginx writes ([ReqFwdSp.qw_bytes_sp]):
    the same proof, through [ReqFwdSp.qser_sp_roundtrip]. *)
Lemma hap_full_exact_sp : faithful_exact byte qwrite request request qw_bytes_sp qw_full R_hap qw_ok hap_full_mr.
Proof.
  split.
  - intros v r c E. unfold hap_full_mr in E. destruct faithful_hap as [Hn _]. unfold be_hap in Hn.
    destruct (hap_req []); discriminate.
  - intros [hx m t fs fr body] y v r c (Hx & Hok & Hfr) E. unfold hap_full_mr, qw_bytes_sp in E.
    cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
    destruct (hap_req (qser_sp hx m t fs fr body ++ y)) as [m' u' v' fs' b' tr' r' c'| |] eqn:Eh; try discriminate E.
    injection E as <- <- _.
    pose proof (qser_sp_roundtrip hx m t fs fr body y Hx Hok Hfr) as HR.
    destruct (hap_req_agree _ _ _ _ _ _ _ _ _ _ _ _ _ Eh HR) as (Hm & Ht & Hb & Hr).
    destruct (hap_req_agree_full _ _ _ _ _ _ _ _ _ _ _ _ _ Eh HR) as (Hv & s & out & addh & Hi & Hu & ->).
    cbn [req_method req_target req_body req_version req_fields] in *. subst.
    unfold qser_ok in Hok. rewrite !andb_true_iff in Hok. destruct Hok as [[[[[_ _] _] _] Hho] _].
    destruct (host_one fs Hho) as [h Hh].
    destruct (index_all_host1 fs h Hh ix0 s out eq_refl eq_refl Hi) as [Hs Hout].
    rewrite Hs in Hu. rewrite (uri_check_host _ _ _ _ Hu), app_nil_r.
    split; [|reflexivity]. unfold R_hap, qw_full. cbn [req_method req_target req_body req_version req_fields].
    repeat split; [symmetry; exact Hv|rewrite Hout; cbn [qw_fs]; rewrite Hh; reflexivity|].
    intros nm K. cbn [qw_fs]. exact (fv_index_all false nm K fs ix0 s out Hi).
Qed.

(** ** The full observation *)

Definition N_hap (n : h1_name) : Prop := fst n = false /\ keep_hap (snd n) = true.

Section Hop.
  Variable O : Type.
  Variables (conn : nat) (orgs : nat -> O).

  Lemma hap_meaning i rh rs e e' :
    R_hap rh rs ->
    same_meaning _ _ _ _ _ _ W_h1 N_hap (h1_lreq_of conn orgs i rh e) (h1_lreq_of conn orgs i rs e').
  Proof.
    intros (Hm & Ht & Hv & Hb & Hh & Hf). unfold same_meaning, h1_lreq_of, h1_content, h1_auth, h1_fields, W_h1.
    cbn [lr_content lr_auth lr_fields lr_id lr_org rw_content rw_auth rw_field].
    split; [rewrite Hm, Ht, Hv, Hb; reflexivity|].
    split; [rewrite Hh; reflexivity|].
    split; [|split; reflexivity].
    intros [trl nm] [Htrl Hnm]. cbn in Htrl, Hnm. subst trl. rewrite (Hf nm Hnm). reflexivity.
  Qed.

  Definition hap_read (fuel : nat) (ws : list qwrite) : list (h1_lreq O) :=
    imap 0 (fun i re => h1_lreq_of conn orgs i (fst re) (snd re)) (mstream_at hap_full_mr fuel (qstream ws) 0).

  Theorem hap_full fuel ws :
    Forall qw_ok ws -> Full _ _ _ _ _ _ W_h1 N_hap (hap_read fuel ws) (h1_sent O conn orgs ws).
  Proof.
    intros Hws. unfold Full, hap_read, h1_sent.
    pose proof (hop_safe_ends _ _ _ _ qw_bytes qw_full R_hap qw_ok _ hap_full_exact ws Hws fuel 0) as H.
    refine (prefix_by_imap _ _ _ _ 0 _ _ _ H).
    intros i [r e] [w e'] [Hs He]. cbn in Hs, He |- *. split; [exact He|].
    apply hap_meaning. exact Hs.
  Qed.

  Definition hap_read_sp (fuel : nat) (ws : list qwrite) : list (h1_lreq O) :=
    imap 0 (fun i re => h1_lreq_of conn orgs i (fst re) (snd re)) (mstream_at hap_full_mr fuel (qstream_sp ws) 0).

  Theorem hap_full_sp fuel ws :
    Forall qw_ok ws -> Full _ _ _ _ _ _ W_h1 N_hap (hap_read_sp fuel ws) (h1_sent_sp O conn orgs ws).
  Proof.
    intros Hws. unfold Full, hap_read_sp, h1_sent_sp.
    pose proof (hop_safe_ends _ _ _ _ qw_bytes_sp qw_full R_hap qw_ok _ hap_full_exact_sp ws Hws fuel 0) as H.
    refine (prefix_by_imap _ _ _ _ 0 _ _ _ H).
    intros i [r e] [w e'] [Hs He]. cbn in Hs, He |- *. split; [exact He|].
    apply hap_meaning. exact Hs.
  Qed.
End Hop.

(** ** What HAProxy does not keep *)

Import String.StringSyntax.
Local Open Scope string_scope.

Definition b2 (s : String.string) : bytes := String.list_byte_of_string s.

Definition w_us : qwrite :=
  mkQw hex (b2 "GET") (b2 "/") [(b2 "Host", b2 "a"); (b2 "x_a", b2 "1")] QLen [].

Theorem hap_drops_us :
  qw_ok w_us /\
  field_values (b2 "x_a") (req_fields (qw_full w_us)) = [b2 "1"] /\
  exists rh r c, hap_full_mr (qw_bytes w_us) = MAcc rh r c /\ field_values (b2 "x_a") (req_fields rh) = [].
Proof.
  split; [|split; [reflexivity|]].
  - split; [apply hex_hx_ok|]. split; [vm_compute; reflexivity|].
    cbn [qfr_ok qw_fs qw_fr qw_body]. vm_compute. split; reflexivity.
  - vm_compute. do 3 eexists. split; reflexivity.
Qed.
