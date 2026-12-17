(** * U3 (nginx): the implementation back end on the full observation

    [InstH1.h1_full] proves [CompSpec.Full] for the RFC back end
    [Exec.spec q] of any profile.  The implementation model of nginx
    ([NgxReq.ngx_req]) had agreement with the RFC only on method, target
    and content ([NgxReq.ngx_req_agree]); its pair theorems stayed at the
    [(method, target, content)] projection.  This file lifts nginx as a
    back end to the full logical request of [InstH1].

    - [ngx_req_agree_full]: [ngx_req_agree] with two more conclusions:
      the version nginx reads is the RFC's ([ngx_rl_agree_ver], through
      [ngx_rl_exec_ver]: "HTTP/1." followed by one digit), and nginx's
      field section, values trimmed, is the RFC's minus the fields whose
      name is not letters, digits and '-' ([NgxHeaders.nview]; nginx's
      default [ignore_invalid_headers on]).
    - [ngx_full_mr]: nginx as a reader of whole requests (method, target,
      version, fields as nginx stores them, content; no trailers -- nginx
      discards them).  [ngx_full_exact]: on a write in [qw_ok] followed by
      anything, it either refuses or reads that write's request up to
      [R_ngx] and stops at its end.
    - [ngx_full]: nginx behind any front end whose writes are in [qw_ok]
      takes a [CompSpec.Full] prefix of them: boundary, identity, origin,
      content (method, target, version, content), authority (the Host
      values) and every header field whose name nginx keeps ([N_ngx]).
      The rewrites [W_ngx] allow, besides SP runs (as [InstH1.W_h1]),
      whitespace around a value in nginx's copy: it is not part of the
      field value (RFC 9110 §5.5).
    - The observation is not wider, with witnesses
      ([ngx_drops_fields]): a field named "x_a" (a valid token) that the
      front end sends reaches nginx's request as nothing, and so does a
      trailer field.  These are modelled deviations; they do not
      reorder or invent requests. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts Deviation Exec Main Mono Complete Ambiguity
  NgxChunked NgxHeaders NgxReqLine NgxReq SpRun FwdSer H1Ser ReqFwd CompSpec CompStream CompRefine InstH1.
From FvHttp Require HapChunked Client Response.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** The version nginx reads *)

Lemma version_dot_digit mi :
  matchb HTTP_version (http_1_dot ++ mi) = true -> version_of (http_1_dot ++ mi) = (1, decimal_value mi).
Proof.
  intros H. apply matchb_spec in H. pose proof (Response.fixed_len_sound _ _ H 8 eq_refl) as L.
  rewrite length_app in L. cbn [length http_1_dot] in L.
  destruct mi as [|d [|d' mi]]; cbn [length] in L; try lia.
  change (decimal_value [d]) with (decimal_value ([] ++ [d])). rewrite decimal_value_snoc. reflexivity.
Qed.

Lemma ngx_rl_exec_ver w c m t v rl :
  NgxReqLine.all is_lenient_ws w -> NgxLine c (m, t, v) -> reqline_exec lenient (w ++ c) = Some rl ->
  fst (fst rl) = m /\ snd (fst rl) = t /\ fst v = 1 /\ snd rl = v.
Proof.
  intros Hw Hc. unfold reqline_exec.
  inversion Hc as [m0 w1 t0 ue w2 mi w3 Hm0 Hm Hw10 Hw1 Ht Hw20 Hw2 Hmi0 Hmi Hmi9 Hw3
                  |w1 t0 ue w3 Hw10 Hw1 Ht Hw3 Hor]; subst.
  - destruct (target_ub _ _ _ Ht) as [Ht0 Htu].
    destruct (ne_head _ _ Hm0 Hm) as (bm & m' & Em & Hbm).
    destruct (ne_head _ _ Hw10 Hw1) as (b1 & w1' & Ew1 & Hb1).
    destruct (ne_head _ _ Ht0 Htu) as (bt & t' & Et & Hbt).
    destruct (ne_head _ _ Hw20 Hw2) as (b2 & w2' & Ew2 & Hb2).
    rewrite (span_app is_lenient_ws w) by (exact Hw || (rewrite Em; simpl; apply nlws_false, mc_nlws, Hbm)).
    rewrite (span_app not_lws m) by ((eapply all_imp; [exact mc_nlws|exact Hm]) || (rewrite Ew1; simpl; apply sp_nlws_false, Hb1)).
    rewrite (span_app is_lenient_ws w1) by ((eapply all_imp; [exact sp_lws|exact Hw1]) || (rewrite Et; simpl; apply nlws_false, ub_nlws, Hbt)).
    rewrite (span_app not_lws t) by ((eapply all_imp; [exact ub_nlws|exact Htu]) || (rewrite Ew2; simpl; apply sp_nlws_false, Hb2)).
    rewrite (span_app is_lenient_ws w2) by ((eapply all_imp; [exact sp_lws|exact Hw2]) || reflexivity).
    rewrite (app_assoc http_1_dot mi w3).
    rewrite (span_app not_lws (http_1_dot ++ mi)).
    2:{ apply all_app'. split; [repeat constructor|exact (all_imp _ _ _ dg_nlws Hmi)]. }
    2:{ destruct w3 as [|b3 w3']; [exact I|]. inversion Hw3; subst. apply sp_nlws_false. assumption. }
    rewrite (span_all' is_lenient_ws w3) by (eapply all_imp; [exact sp_lws|exact Hw3]).
    cbn [is_nil andb]. destruct (_ && _ && _ && _ && _ && _) eqn:Ec; [|discriminate].
    intros H. injection H as <-. cbn [fst snd]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    rewrite !andb_true_iff in Ec. destruct Ec as [[[[[_ _] Hver] _] _] _].
    exact (version_dot_digit mi Hver).
  - destruct (ntarget_ub _ _ Ht) as [Ht0 Htu].
    destruct (ne_head _ _ Hw10 Hw1) as (b1 & w1' & Ew1 & Hb1).
    destruct (ne_head _ _ Ht0 Htu) as (bt & t' & Et & Hbt).
    rewrite (span_app is_lenient_ws w) by (exact Hw || reflexivity).
    rewrite (span_app not_lws get_bytes) by (repeat constructor || (rewrite Ew1; simpl; apply sp_nlws_false, Hb1)).
    rewrite (span_app is_lenient_ws w1) by ((eapply all_imp; [exact sp_lws|exact Hw1]) || (rewrite Et; simpl; apply nlws_false, ub_nlws, Hbt)).
    rewrite (span_app not_lws t) by ((eapply all_imp; [exact ub_nlws|exact Htu]) ||
      (destruct w3 as [|b3 w3']; [exact I|]; inversion Hw3; subst; apply sp_nlws_false; assumption)).
    rewrite (span_all' is_lenient_ws w3) by (eapply all_imp; [exact sp_lws|exact Hw3]).
    cbn [span]. replace (matchb HTTP_version []) with false by (vm_compute; reflexivity).
    rewrite andb_false_r. cbn [andb]. discriminate.
Qed.

Theorem ngx_rl_agree_ver p x m t v x1 m' t' v' fs x2 :
  NgxRL x (m, t, v) x1 -> Head p x (m', t', v') fs x2 ->
  m' = m /\ t' = t /\ fst v = 1 /\ v' = v /\ Fields p PFields None true x1 fs x2.
Proof.
  intros (lead & c & eol & -> & Hld & Hc & He).
  destruct (ngxline_ncrlf _ _ Hc) as [Hcn Hca].
  remember (length lead) as n eqn:En. revert lead En Hld fs x2.
  induction n as [n IH] using lt_wf_ind. intros lead En Hld fs x2 H.
  destruct (crlf_split lead Hld) as [(k & l & -> & Hl & Hlen)|(k & ->)].
  - rewrite <- app_assoc in H. cbn [app] in H.
    inversion H as [x0 x1' rl0 fs0 x0' _ E0 Hh | x0 c0 x1' rl0 fs0 x0' E0 Hr HF]; subst.
    + apply pline_lead in E0 as [-> _]. exact (IH (length l) Hlen l eq_refl Hl _ _ Hh).
    + apply pline_lead in E0 as [-> Hw]. exfalso. exact (ReqLine_ws _ _ _ Hw Hr).
  - inversion H as [x0 x1' rl0 fs0 x0' _ E0 Hh | x0 c0 x1' rl0 fs0 x0' E0 Hr HF]; subst.
    + apply pline_straddle in E0 as [E0 _]; [|exact Hcn|exact Hca|exact He].
      apply (f_equal (@length byte)) in E0. rewrite length_app in E0. destruct c; [congruence|simpl in E0; lia].
    + apply pline_straddle in E0 as [-> ->]; [|exact Hcn|exact Hca|exact He].
      apply (ReqLine_mono p lenient (profile_le_lenient p)) in Hr. apply reqline_exec_complete in Hr.
      destruct (ngx_rl_exec_ver _ _ _ _ _ _ (wsv_lws p k) Hc Hr) as (Hm & Ht & Hv & Hv'). cbn in Hm, Ht, Hv'. auto.
Qed.

Theorem ngx_req_agree_full lim p x m t v fs b r c rq r' c' :
  ngx_agree_profile p -> ngx_req lim x = NAccept m t v fs b r c -> Req p x rq r' c' ->
  req_method rq = m /\ req_target rq = t /\ req_body rq = b /\ r' = r /\
  req_version rq = v /\ map tp fs = nview (req_fields rq).
Proof.
  intros (Hu & Hcw & Hcr & Hnu & Hw & Hlt & Hcc & Hct) H HR. unfold ngx_req in H.
  destruct (ngx_reqline x) as [[[m0 t0] v0] x1| |] eqn:Erl; try discriminate.
  apply ngx_reqline_refines in Erl.
  inversion HR as [x0 mq tq maj minor fsq x1q body trq x' forced close Hhead Hmaj Ht Hh _ Hb0 Hcl]; subst.
  destruct (ngx_rl_agree_ver p x m0 t0 v0 x1 mq tq _ fsq x1q Erl Hhead) as (-> & -> & Hv1 & Hvv & HF).
  destruct (match rl_host m0 t0 with Some h => negb (validate_host h) | None => false end); [discriminate|].
  rewrite Hv1 in H. cbn [Nat.eqb] in H.
  destruct (ngx_headers x1) as [fsn x2| |] eqn:Eh; try discriminate.
  destruct (nginx_fields_agree p x1 fsq x1q fsn x2 Hu Hcw Hcr Hnu Hw HF Eh) as [-> Hview].
  change (map (fun f => (fst f, trim (snd f))) fsn) with (map tp fsn) in Hview.
  destruct (handle_all nix0 fsn) as [s|] eqn:Ehs; [|discriminate].
  destruct (_ && ver11 v0); [discriminate|]. cbv zeta in H.
  destruct (match match n_cl s with Some u => Some (atoof u) | None => None end with Some None => true | _ => false end) eqn:Ecl0;
    [discriminate|].
  destruct (_ && negb (ver11 v0)); [discriminate|].
  destruct (match n_te s with Some u => negb (ieq u (s2b "chunked")) | None => false end); [discriminate|].
  destruct (match n_te s, n_cl s with Some _, Some _ => true | _, _ => false end) eqn:Etc; [discriminate|].
  destruct (bytes_eqb m0 (s2b "CONNECT") || bytes_eqb m0 (s2b "TRACE")) eqn:Ect; [discriminate|].
  apply orb_false_iff in Ect as [Ecn _].
  unfold ReqBody in Hb0. rewrite s_connect_eq, Ecn in Hb0. cbn [req_method req_target req_body req_version req_fields].
  pose proof (fv_agree s_te fsq fsn eq_refl Hview) as Vte. rewrite <- s_te_eq in Vte.
  pose proof (fv_agree s_cl fsq fsn eq_refl Hview) as Vcl. rewrite <- s_cl_eq in Vcl.
  destruct (handle_all_val0 s_te fsn s (or_intror eq_refl) Ehs) as [[Nte Fte]|(u & Nte & Fte)];
    rewrite n_val_te in Nte; rewrite <- s_te_eq in Fte; rewrite Fte in Vte; cbn [map] in Vte.
  - (* no Transfer-Encoding *)
    rewrite Nte in H.
    destruct (handle_all_val0 s_cl fsn s (or_introl eq_refl) Ehs) as [[Ncl Fcl]|(u & Ncl & Fcl)];
      rewrite n_val_cl in Ncl; rewrite <- s_cl_eq in Fcl; rewrite Fcl in Vcl; cbn [map] in Vcl; rewrite Ncl in H.
    + injection H as <- <- <- <- <- <- _.
      inversion Hb0 as [? ? ? ? Hte1 | ? n' ? ? Hte1 Hcl1 | ? Hte1 Hcl1]; subst.
      * congruence.
      * exfalso. apply Hcl1. rewrite Vcl. reflexivity.
      * repeat split; first [assumption|congruence|auto].
    + rewrite Ncl in Ecl0. destruct (atoof u) as [kn|] eqn:Ea; [|discriminate].
      destruct (length x1q <? N.to_nat kn) eqn:Elen; [discriminate|].
      injection H as <- <- <- <- <- <- _.
      destruct (atoof_spec u kn Ea) as (Hne & Hdg & Hk).
      inversion Hb0 as [? ? ? ? Hte1 | ? n' ? ? Hte1 Hcl1 Hall Hdec _ Ex Hlen | ? Hte1 Hcl1]; subst.
      * congruence.
      * rewrite Vcl, (cl_elems_digits u Hne Hdg) in Hdec. inversion Hdec as [|? ? He _]; subst.
        rewrite Hk, He. rewrite HapChunked.firstn_app_len, HapChunked.skipn_app_len. repeat split; first [assumption|congruence|auto].
      * rewrite Vcl in Hcl1. discriminate.
  - (* Transfer-Encoding: chunked *)
    rewrite Nte in H, Etc.
    destruct (n_cl s); [discriminate|].
    destruct (ngx_chunked lim x1q) as [b1 r1| |] eqn:Ech; try discriminate.
    injection H as <- <- <- <- <- <- _.
    inversion Hb0 as [? ? ? ? Hte1 _ _ _ _ _ _ _ _ Hch | ? ? ? ? Hte1 | ? Hte1 _]; subst.
    + destruct (nginx_rfc_agree lim p x1q b1 r1 body trq r' Ech Hch Hlt Hcc Hct) as [-> ->]. repeat split; first [assumption|congruence|auto].
    + rewrite Vte in Hte1. discriminate.
    + rewrite Vte in Hte1. discriminate.
Qed.

(** ** nginx as a reader of whole requests *)

Definition ngx_full_mr (lim : nat) : mreader request byte := fun x =>
  match ngx_req lim x with
  | NAccept m t v fs b r c => MAcc (mkRequest m t v fs b []) r c
  | NErr => MRej
  | NMore => MMore
  end.

(** nginx's request [rn] against the request [rs] the front end wrote:
    same method, target, version and content; for every name nginx
    keeps, the written values are nginx's, trimmed. *)
Definition R_ngx (rn rs : request) : Prop :=
  req_method rn = req_method rs /\ req_target rn = req_target rs /\
  req_version rn = req_version rs /\ req_body rn = req_body rs /\
  forall nm, forallb alnum_dash nm = true ->
    field_values nm (req_fields rs) = map trim (field_values nm (req_fields rn)).

Lemma ngx_full_exact lim : faithful_exact byte qwrite request request qw_bytes qw_full R_ngx qw_ok (ngx_full_mr lim).
Proof.
  split.
  - intros v r c E. unfold ngx_full_mr in E. destruct (faithful_ngx lim) as [Hn _]. unfold be_ngx in Hn.
    destruct (ngx_req lim []); discriminate.
  - intros [hx m t fs fr body] y v r c (Hx & Hok & Hfr) E. unfold ngx_full_mr, qw_bytes in E.
    cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
    destruct (ngx_req lim (qser hx m t fs fr body ++ y)) as [m' t' v' fs' b' r' c'| |] eqn:En; try discriminate E.
    injection E as <- <- _.
    destruct (ngx_req_agree_full lim strict _ _ _ _ _ _ _ _ _ _ _ strict_ngx_agree En
                (qser_roundtrip hx m t fs fr body y Hx Hok Hfr)) as (Hm & Ht & Hb & Hr & Hv & Hview).
    cbn [req_method req_target req_body req_version req_fields] in *. subst.
    split; [|reflexivity]. unfold R_ngx, qw_full. cbn [req_method req_target req_body req_version req_fields].
    repeat split. intros nm Hnm. exact (fv_agree nm fs fs' Hnm Hview).
Qed.

(** ** The full observation *)

Definition W_ngx : rewrites h1_cont (list bytes) h1_name bytes :=
  Rw _ _ _ _ eq (fun s r => map sq s = map sq (map trim r)) (fun _ s r => map sq s = map sq (map trim r)).

Definition N_ngx (n : h1_name) : Prop := fst n = false /\ forallb alnum_dash (snd n) = true.

Lemma host_alnum : forallb alnum_dash s_host = true. Proof. reflexivity. Qed.

Section Hop.
  Variable O : Type.
  Variables (conn : nat) (orgs : nat -> O).

  Lemma ngx_meaning i rn rs e e' :
    R_ngx rn rs ->
    same_meaning _ _ _ _ _ _ W_ngx N_ngx (h1_lreq_of conn orgs i rn e) (h1_lreq_of conn orgs i rs e').
  Proof.
    intros (Hm & Ht & Hv & Hb & Hf). unfold same_meaning, h1_lreq_of, h1_content, h1_auth, h1_fields, W_ngx.
    cbn [lr_content lr_auth lr_fields lr_id lr_org rw_content rw_auth rw_field].
    split; [rewrite Hm, Ht, Hv, Hb; reflexivity|].
    split; [rewrite (Hf s_host host_alnum); reflexivity|].
    split; [|split; reflexivity].
    intros [trl nm] [Htrl Hnm]. cbn in Htrl, Hnm. subst trl. rewrite (Hf nm Hnm). reflexivity.
  Qed.

  Definition ngx_read (lim fuel : nat) (ws : list qwrite) : list (h1_lreq O) :=
    imap 0 (fun i re => h1_lreq_of conn orgs i (fst re) (snd re)) (mstream_at (ngx_full_mr lim) fuel (qstream ws) 0).

  Theorem ngx_full lim fuel ws :
    Forall qw_ok ws -> Full _ _ _ _ _ _ W_ngx N_ngx (ngx_read lim fuel ws) (h1_sent O conn orgs ws).
  Proof.
    intros Hws. unfold Full, ngx_read, h1_sent.
    pose proof (hop_safe_ends _ _ _ _ qw_bytes qw_full R_ngx qw_ok _ (ngx_full_exact lim) ws Hws fuel 0) as H.
    refine (prefix_by_imap _ _ _ _ 0 _ _ _ H).
    intros i [r e] [w e'] [Hs He]. cbn in Hs, He |- *. split; [exact He|].
    apply ngx_meaning. exact Hs.
  Qed.
End Hop.

(** ** What nginx does not keep *)

Definition b2 (s : String.string) : bytes := String.list_byte_of_string s.

(** A field named "x_a" and a trailer "t": both written, neither in
    nginx's request. *)
Definition w_us : qwrite :=
  mkQw hex (b2 "POST") (b2 "/") [(b2 "Host", b2 "a"); (b2 "x_a", b2 "1"); (b2 "Transfer-Encoding", b2 "chunked")]
       (QChunk [b2 "x"] [(b2 "t", b2 "1")]) (b2 "x").

Theorem ngx_drops_fields :
  qw_ok w_us /\
  field_values (b2 "x_a") (req_fields (qw_full w_us)) = [b2 "1"] /\
  req_trailers (qw_full w_us) = [(b2 "t", b2 "1")] /\
  exists rn r c, ngx_full_mr 1000 (qw_bytes w_us) = MAcc rn r c /\
    field_values (b2 "x_a") (req_fields rn) = [] /\ req_trailers rn = [] /\
    req_body rn = b2 "x".
Proof.
  split; [|split; [reflexivity|split; [reflexivity|]]].
  - split; [apply hex_hx_ok|]. split; [vm_compute; reflexivity|].
    cbn [qfr_ok qw_fs qw_fr qw_body]. vm_compute. repeat split; reflexivity.
  - vm_compute. do 3 eexists. split; [reflexivity|]. split; [reflexivity|split; reflexivity].
Qed.
