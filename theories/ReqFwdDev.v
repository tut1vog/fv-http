(** * A request writer with deviations, and the pair theorems over it

    [ReqFwd.qser_ok] only lets a front end write what a strict sender
    can write.  Real front ends pass on more ([docs/pair-nginx-haproxy.md],
    assumption 2): nginx forwards a field value holding a CTL octet
    ([Pair.ngx_ctl_value_uncovered]), and both nginx and HAProxy forward a
    target with bytes outside RFC 3986 ([Pair.hap_target_byte_uncovered]).
    None of those bytes is CR, LF or part of a framing field, so the pair
    theorems ought to survive them.  This file proves that they do.

    The writer is the same [qser]; only its side condition is widened,
    along two independent axes:

    - field values may hold the CTL octets RFC 9110 §5.5 lets a recipient
      retain ([field_line_rest_ctl]: anything but NUL, CR and LF).  This
      is still RFC-internal for the reader: the profile [strict_ctl]
      (strict, with [ctl_fields]) reads such a request back
      ([qser_roundtrip_ctl]).
    - the target may be any origin-form-looking byte string: "/" followed
      by bytes that are not SP, HTAB, CR or LF ([slash_safe]).  No RFC
      profile accepts such a target, so the proof cannot go through an RFC
      receiver directly.  Instead each back end is shown to treat the
      target as an opaque word: on the same bytes with the target replaced
      by "/", it does exactly the same thing apart from the target it
      reports ([hap_req_twin], [ngx_req_twin]).  The twin *is* a strict
      write, so the existing agreement theorems apply to it.

    Results:
    - [faithful_dev_ngx], [faithful_dev_hap]: nginx and HAProxy as back
      ends are faithful on every write in the widened class;
      [faithful_ctl_spec]: every RFC profile is faithful on the
      CTL-widened class (an RFC profile never accepts a [slash_safe]
      target that is not in [request-target], so that axis is moot for it).
    - [be_stream_prefix_on]: the connection-level step, for any class of
      writes and any back end faithful on it.
    - [ngx_fwd_dev_is_qser], [hap_fwd_dev_is_qser]: the two forwarding
      models write a member of the class under the widened side
      conditions; [pair_dev_ngx_hap], [pair_dev_hap_ngx],
      [pair_dev_ngx_ngx], [pair_dev_hap_hap]: the pair theorems over it.
    - [ngx_ctl_value_covered], [hap_target_byte_covered]: the two inputs
      that fell outside [Pair] now fall inside.
    - [ngx_fwd_ok_dev_wider], [hap_fwd_ok_dev_wider]: the widened side
      conditions contain the old ones, so [Pair]'s theorems are special
      cases. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main
  H1Ser FwdSer Deviation NgxChunked NgxHeaders NgxReqLine NgxReq HapReqLine HapHeaders
  HapChunked HapReq ReqFwd Pair Ambiguity.
Import ListNotations.

(** ** The reading profile: strict, retaining CTL in field values *)

Definition strict_ctl : Profile :=
  mkProfile false false false false false false false false false false false false
            false false false false false false true false false false false false.

Lemma ctl_fields_strict_ctl : ctl_fields strict_ctl = true.
Proof. reflexivity. Qed.

Lemma pline_strict_ctl pos x : pline strict_ctl pos x = pline strict pos x.
Proof. destruct pos; reflexivity. Qed.

Lemma strict_ctl_ngx : ngx_agree_profile strict_ctl.
Proof. repeat split. Qed.

(** ** Field lines with CTL octets *)

(** CTL octets are allowed in field values, except in Connection, which
    every recipient parses (RFC 9110 §5.5 allows retaining CTL only in a
    safe context; [Spec.conn_noctl], validation V11). *)
Definition field_ok_ctl (f : field) : bool :=
  matchb field_name (fst f) && matchb field_line_rest_ctl (snd f) && bytes_eqb (trim (snd f)) (snd f) &&
  (negb (bytes_eqb (lower (fst f)) s_connection) || forallb no_ctl (snd f)).

Lemma field_ok_ctl_wider f : field_ok f = true -> field_ok_ctl f = true.
Proof.
  destruct f as [n v]. unfold field_ok, field_ok_ctl. cbn [fst snd].
  rewrite !andb_true_iff. intros [[Hn Hv] Ht]. repeat split; auto.
  - apply matchb_spec, flr_ctl_sub, matchb_spec, Hv.
  - apply orb_true_iff. right. apply forallb_forall. intros b Hb.
    apply matchb_spec in Hv. pose proof (alpha_ok_sound _ _ _ noctl_flr Hv) as A.
    rewrite Forall_forall in A. exact (A b Hb).
Qed.

Lemma conn_noctl_ctl fs : forallb field_ok_ctl fs = true -> conn_noctl fs = true.
Proof.
  intros H. unfold conn_noctl, field_values. apply forallb_forall. intros v Hv.
  apply in_map_iff in Hv as (f & <- & Hf). apply filter_In in Hf as [Hf Hc].
  eapply forallb_forall in H; [|exact Hf]. unfold field_ok_ctl in H.
  apply andb_true_iff in H as [_ H]. rewrite Hc in H. exact H.
Qed.

Lemma forallb_ctl_wider fs : forallb field_ok fs = true -> forallb field_ok_ctl fs = true.
Proof.
  induction fs as [|f fs IH]; [reflexivity|]. cbn [forallb].
  rewrite !andb_true_iff. intros [Hf Hfs]. split; [apply field_ok_ctl_wider|apply IH]; assumption.
Qed.

Lemma lff_flr_ctl : alpha_ok H1Ser.lff field_line_rest_ctl = true.
Proof. vm_compute. reflexivity. Qed.

Lemma flush_ctl_field n v : field_ok_ctl (n, v) = true ->
  flush strict_ctl PFields (Some (n, v)) = Some [(n, v)].
Proof.
  unfold field_ok_ctl. cbn [fst snd]. intros H. rewrite !andb_true_iff in H.
  destruct H as [[[_ Hv] Ht] _]. apply bytes_eqb_eq in Ht.
  unfold flush, fvalue, frule. cbn [nul_sp ctl_ok strict_ctl nul_sp_fields ctl_fields].
  rewrite Hv, Ht. reflexivity.
Qed.

Lemma ser_fields_ok_ctl fs : forall cur o first z,
  flush strict_ctl PFields cur = Some o -> forallb field_ok_ctl fs = true ->
  Fields strict_ctl PFields cur first (flat_map ser_field fs ++ CRLF_b ++ z) (o ++ fs) z.
Proof.
  induction fs as [|[n v] fs IH]; intros cur o first z Hf Hok.
  - simpl. rewrite app_nil_r. eapply F_end; [|exact Hf].
    rewrite pline_strict_ctl. exact (pline_strict PFields [] z (Forall_nil _)).
  - simpl in Hok |- *. apply andb_true_iff in Hok as [Hn Hfs].
    pose proof Hn as Hn'. unfold field_ok_ctl in Hn'. simpl in Hn'.
    rewrite !andb_true_iff in Hn'. destruct Hn' as [[[Hname Hval] _] _].
    apply matchb_spec in Hname, Hval.
    cbn [flat_map].
    replace ((ser_field (n, v) ++ flat_map ser_field fs) ++ CR :: LF :: z)
      with ((n ++ COLON :: v) ++ CR :: LF :: (flat_map ser_field fs ++ CR :: LF :: z))
      by (unfold ser_field, CRLF_b; cbn [fst snd]; rewrite <- !app_assoc; cbn [app];
          rewrite <- !app_assoc; reflexivity).
    change (o ++ (n, v) :: fs) with (o ++ ([(n, v)] ++ fs)).
    eapply F_field.
    + rewrite pline_strict_ctl.
      apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_name Hname)|].
      constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_flr_ctl Hval)].
    + exact Hname.
    + exact Hf.
    + exact (IH _ _ false z (flush_ctl_field n v Hn) Hfs).
Qed.

(** ** The writer's widened side condition, and the round trip *)

Definition qser_ok_ctl (m t : bytes) (fs : list field) : bool :=
  matchb method_r m && matchb request_target t && target_ok strict m t &&
  forallb field_ok_ctl fs && host_ok 1 fs && negb (bytes_eqb m s_CONNECT).

Lemma qser_ok_ctl_wider m t fs : qser_ok m t fs = true -> qser_ok_ctl m t fs = true.
Proof.
  unfold qser_ok, qser_ok_ctl. rewrite !andb_true_iff.
  intros [[[[[Hm Ht] Htg] Hfs] Hho] Hcn]. repeat split; auto using forallb_ctl_wider.
Qed.

(** The body half of [ReqFwd.qser_roundtrip], which does not look at the
    field values beyond the framing fields. *)
Lemma qser_body hx fs fr body y :
  hx_ok hx -> qfr_ok fs fr body ->
  Body strict 1 fs (qpayload hx fr body ++ y) body (qtr fr) y false.
Proof.
  intros Hx Hfr.
  destruct fr as [|cs tr]; cbn [qpayload qtr] in *.
  - destruct Hfr as [Hte Hcl]. unfold cl_ok in Hcl.
    destruct (field_values s_content_length fs) as [|v [|v' vs]] eqn:Ecl; try discriminate.
    + apply is_nil_true in Hcl. subst body. cbn [app]. apply B_none; assumption.
    + apply andb_true_iff in Hcl as [Hc Hn]. apply matchb_spec in Hc. apply Nat.eqb_eq in Hn.
      eapply B_length; auto; rewrite Ecl; rewrite ?(cl_elems_single v Hc), ?(cl_pieces_single v Hc).
      * discriminate.
      * constructor; [exact Hc|constructor].
      * constructor; [exact Hn|constructor].
      * simpl. lia.
  - destruct Hfr as (Hte & Hcl & Hcs & Htr). subst body.
    replace false with (negb (is_nil_list (field_values s_content_length fs)) || (1 =? 0))
      by (rewrite Hcl; reflexivity).
    apply B_chunked; rewrite ?Hte, ?te_chunked_elems.
    + discriminate.
    + discriminate.
    + constructor; [apply matchb_spec; reflexivity|constructor].
    + reflexivity.
    + intros HH; exfalso; apply HH; exact Hcl.
    + discriminate.
    + intros HH; exfalso; apply HH; reflexivity.
    + cbn. discriminate.
    + cbn. discriminate.
    + apply chunk_roundtrip; assumption.
Qed.

Lemma qser_split hx m t fs fr body y :
  qser hx m t fs fr body ++ y =
  (m ++ SP :: t ++ SP :: s_HTTP11) ++ CR :: LF ::
  (flat_map ser_field fs ++ CRLF_b ++ qpayload hx fr body ++ y).
Proof. unfold qser. repeat (cbn [app]; repeat rewrite <- app_assoc). reflexivity. Qed.

Theorem qser_roundtrip_ctl hx m t fs fr body y :
  hx_ok hx -> qser_ok_ctl m t fs = true -> qfr_ok fs fr body ->
  Req strict_ctl (qser hx m t fs fr body ++ y)
      (mkRequest m t (1, 1) fs body (qtr fr)) y (negb (persistent 1 fs)).
Proof.
  intros Hx Hok Hfr. unfold qser_ok_ctl in Hok. rewrite !andb_true_iff in Hok.
  destruct Hok as [[[[[Hm Ht] Htg] Hfs] Hho] Hcn].
  apply matchb_spec in Hm, Ht.
  assert (Hv : matches HTTP_version s_HTTP11) by (apply matchb_spec; reflexivity).
  pose proof (Body_mono strict strict_ctl (profile_le_strict strict_ctl) _ _ _ _ _ _ _
                (qser_body hx fs fr body y Hx Hfr)) as Hb.
  rewrite qser_split. eapply R_intro.
  - eapply H_start.
    + rewrite pline_strict_ctl.
      apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_method Hm)|].
      constructor; [reflexivity|]. apply Forall_app.
      split; [exact (alpha_ok_sound _ _ _ lff_target Ht)|].
      constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_version Hv)].
    + exact (RL_strict strict_ctl m t s_HTTP11 Hm Ht Hv).
    + exact (ser_fields_ok_ctl fs None [] true (qpayload hx fr body ++ y) eq_refl Hfs).
  - reflexivity.
  - exact (target_ok_mono strict strict_ctl (profile_le_strict strict_ctl) m t Htg).
  - exact Hho.
  - exact (conn_noctl_ctl fs Hfs).
  - unfold ReqBody. apply negb_true_iff in Hcn. rewrite Hcn. exact Hb.
  - intros Hc. split; [reflexivity|]. destruct (persistent 1 fs); [reflexivity|discriminate Hc].
Qed.

(** ** Cutting a byte string at its first separator *)

Lemma first_sep (P : byte -> bool) a a' s s' b b' :
  Forall (fun c => P c = false) a -> Forall (fun c => P c = false) a' ->
  P s = true -> P s' = true ->
  a ++ s :: b = a' ++ s' :: b' -> a = a' /\ s = s' /\ b = b'.
Proof.
  intros Ha. revert a' b'. induction Ha as [|c a Hc Ha IH]; intros a' b' Ha' Hs Hs' E.
  - destruct a' as [|c' a'].
    + cbn in E. injection E as -> ->. auto.
    + cbn in E. injection E as -> _. inversion Ha'; subst. congruence.
  - destruct a' as [|c' a'].
    + cbn in E. injection E as -> _. congruence.
    + cbn in E. injection E as -> E. inversion Ha'; subst.
      destruct (IH a' b') as (-> & -> & ->); auto.
Qed.

(** A run of separator bytes in front of a byte that is not one is empty. *)
Lemma sep_run_nil (P : byte -> bool) w c u v :
  Forall (fun d => P d = true) w -> P c = false -> w ++ u = c :: v -> w = [].
Proof.
  intros Hw Hc E. destruct w as [|d w]; [reflexivity|].
  inversion Hw; subst. cbn in E. injection E as -> _. congruence.
Qed.

(** The bytes a forwarded target may hold past its leading "/": anything
    but the separators of a request line. *)
Definition nosep (b : byte) : bool :=
  negb (byte_eqb b SP || byte_eqb b HTAB || byte_eqb b CR || byte_eqb b LF).

Definition slash_safe (t : bytes) : bool :=
  match t with b :: u => byte_eqb b x2f && forallb nosep u | [] => false end.

Lemma slash_safe_inv t : slash_safe t = true -> exists u, t = x2f :: u /\ Forall (fun b => nosep b = true) u.
Proof.
  destruct t as [|b u]; [discriminate|]. cbn. rewrite andb_true_iff. intros [Hb Hu].
  apply byte_eqb_eq in Hb. subst b. exists u. split; [reflexivity|].
  apply Forall_forall. apply (proj1 (forallb_forall _ _) Hu).
Qed.

Lemma nosep_method : alpha_ok nosep method_r = true.
Proof. vm_compute. reflexivity. Qed.

Lemma method_nonempty m : matches method_r m -> m <> [].
Proof.
  intros H ->. apply matchb_spec in H. vm_compute in H. discriminate.
Qed.

Lemma nosep_http11 : Forall (fun b => nosep b = true) s_HTTP11.
Proof. repeat constructor. Qed.

Ltac byte_fact := intros b; destruct b; vm_compute; intros H; first [discriminate H | reflexivity].

(** ** HAProxy reads the request line of a write as written *)

Lemma nosep_spht : forall b, nosep b = true -> hap_spht b = false. Proof. byte_fact. Qed.
Lemma meth_spht : forall b, meth_ok b = true -> hap_spht b = false. Proof. byte_fact. Qed.
Lemma uri_spht : forall b, uri_ok b = true -> hap_spht b = false. Proof. byte_fact. Qed.
Lemma ver_crlf : forall b, hap_ver b = true -> (byte_eqb b CR || byte_eqb b LF) = false. Proof. byte_fact. Qed.
Lemma nosep_crlf : forall b, nosep b = true -> (byte_eqb b CR || byte_eqb b LF) = false. Proof. byte_fact. Qed.

Lemma Forall_imp' (P Q : byte -> bool) u :
  (forall b, P b = true -> Q b = false) -> Forall (fun b => P b = true) u -> Forall (fun b => Q b = false) u.
Proof. intros H. apply Forall_impl. exact H. Qed.


(** The request line of a write is [m SP t SP HTTP/1.1 CRLF]; HAProxy's
    grammar reads it back as exactly that, whatever bytes [t] holds,
    provided they do not separate words. *)
Lemma hap_rl_write m t r rl x1 :
  m <> [] -> Forall (fun b => nosep b = true) m ->
  t <> [] -> Forall (fun b => nosep b = true) t ->
  HapRL (m ++ SP :: t ++ SP :: s_HTTP11 ++ CR :: LF :: r) rl x1 ->
  rl = (m, t, s_HTTP11) /\ x1 = r /\ HapReqLine.ne_all meth_ok m /\ HapReqLine.ne_all hap_ver s_HTTP11.
Proof.
  intros Hm0 Hm Ht0 Ht (lead & m' & w1 & u & w2 & v & eol & E & Hld & Hm' & Hw1 & Hu & Hw2 & Hv & He & ->).
  (* no leading empty line: the first byte is a method byte *)
  assert (Hl : lead = []).
  { destruct Hld as [|e l He' _]; [reflexivity|].
    exfalso. destruct m as [|c m]; [congruence|]. inversion Hm as [|? ? Hc _]; subst.
    destruct He' as [-> | ->]; cbn in E; injection E as Ec _; subst c; vm_compute in Hc; discriminate. }
  subst lead. cbn [app] in E.
  destruct Hw1 as [Hw1n Hw1]. destruct w1 as [|s1 w1]; [congruence|].
  inversion Hw1 as [|? ? Hs1 Hw1']; subst.
  cbn [app] in E.
  destruct (first_sep hap_spht m' m s1 SP (w1 ++ u ++ w2 ++ v ++ eol ++ x1)
              (t ++ SP :: s_HTTP11 ++ CR :: LF :: r)
              (Forall_imp' _ _ _ meth_spht (proj2 Hm')) (Forall_imp' _ _ _ nosep_spht Hm)
              Hs1 eq_refl (eq_sym E)) as (-> & _ & E1).
  destruct t as [|c t]; [congruence|]. inversion Ht as [|? ? Hc Ht']; subst.
  assert (Hw : w1 = []) by (exact (sep_run_nil hap_spht w1 c _ _ Hw1' (nosep_spht c Hc) E1)).
  subst w1. cbn [app] in E1.
  destruct Hw2 as [Hw2n Hw2]. destruct w2 as [|s2 w2]; [congruence|].
  inversion Hw2 as [|? ? Hs2 Hw2']; subst.
  destruct (first_sep hap_spht u (c :: t) s2 SP (w2 ++ v ++ eol ++ x1)
              (s_HTTP11 ++ CR :: LF :: r)
              (Forall_imp' _ _ _ uri_spht (proj2 Hu)) (Forall_imp' _ _ _ nosep_spht Ht)
              Hs2 eq_refl E1) as (-> & _ & E2).
  assert (Hw : w2 = []) by (exact (sep_run_nil hap_spht w2 x48 _ _ Hw2' eq_refl E2)).
  subst w2. cbn [app] in E2.
  destruct He as [-> | ->].
  - destruct (first_sep (fun b => byte_eqb b CR || byte_eqb b LF) v s_HTTP11 CR CR (LF :: x1) (LF :: r)
                (Forall_imp' _ _ _ ver_crlf (proj2 Hv)) (Forall_imp' _ _ _ nosep_crlf nosep_http11)
                eq_refl eq_refl E2) as (-> & _ & E3).
    inversion E3; subst. split; [reflexivity|split; [reflexivity|split; [exact Hm'|exact Hv]]].
  - exfalso.
    destruct (first_sep (fun b => byte_eqb b CR || byte_eqb b LF) v s_HTTP11 LF CR x1 (LF :: r)
                (Forall_imp' _ _ _ ver_crlf (proj2 Hv)) (Forall_imp' _ _ _ nosep_crlf nosep_http11)
                eq_refl eq_refl E2) as (_ & E3 & _).
    discriminate.
Qed.

(** ** The write, cut after its request line *)

Definition qrest (hx : nat -> bytes) (fs : list field) (fr : qfr) (body y : bytes) : bytes :=
  flat_map ser_field fs ++ CRLF_b ++ qpayload hx fr body ++ y.

Definition wline (m t r : bytes) : bytes := m ++ SP :: t ++ SP :: s_HTTP11 ++ CR :: LF :: r.

Lemma qser_wline hx m t fs fr body y :
  qser hx m t fs fr body ++ y = wline m t (qrest hx fs fr body y).
Proof. rewrite qser_split. unfold wline, qrest. rewrite <- !app_assoc. cbn [app]. rewrite <- !app_assoc. reflexivity. Qed.

(** The widened side condition: a strict request line, or one whose
    target is [slash_safe]; field values with retained CTL. *)
Definition qser_ok_dev (m t : bytes) (fs : list field) : bool :=
  matchb method_r m &&
  ((matchb request_target t && target_ok strict m t) || slash_safe t) &&
  forallb field_ok_ctl fs && host_ok 1 fs && negb (bytes_eqb m s_CONNECT).

Lemma qser_ok_dev_wider m t fs : qser_ok_ctl m t fs = true -> qser_ok_dev m t fs = true.
Proof.
  unfold qser_ok_ctl, qser_ok_dev. rewrite !andb_true_iff, orb_true_iff, !andb_true_iff.
  intros [[[[[Hm Ht] Htg] Hfs] Hho] Hcn]. tauto.
Qed.

(** The twin of a write: the same bytes with the target replaced by "/". *)
Lemma slash_request_target : matchb request_target [x2f] = true.
Proof. reflexivity. Qed.

Lemma slash_target_ok m : bytes_eqb m s_CONNECT = false -> target_ok strict m [x2f] = true.
Proof. intros H. unfold target_ok. rewrite H. reflexivity. Qed.

Lemma qser_ok_dev_cases m t fs : qser_ok_dev m t fs = true ->
  qser_ok_ctl m t fs = true \/
  (slash_safe t = true /\ qser_ok_ctl m [x2f] fs = true /\ matches method_r m /\
   bytes_eqb m s_CONNECT = false).
Proof.
  unfold qser_ok_dev, qser_ok_ctl. rewrite !andb_true_iff, orb_true_iff, !andb_true_iff.
  intros [[[[Hm [[Ht Htg]|Hs]] Hfs] Hho] Hcn].
  - left. repeat split; assumption.
  - right. apply negb_true_iff in Hcn.
    split; [exact Hs|]. split; [|split; [apply matchb_spec; exact Hm|exact Hcn]].
    repeat split; try assumption; try exact slash_request_target;
      try exact (slash_target_ok m Hcn); rewrite Hcn; reflexivity.
Qed.

Lemma method_nosep m : matches method_r m -> m <> [] /\ Forall (fun b => nosep b = true) m.
Proof. intros H. split; [exact (method_nonempty m H)|exact (alpha_ok_sound _ _ _ nosep_method H)]. Qed.

Lemma slash_nosep t : slash_safe t = true -> t <> [] /\ Forall (fun b => nosep b = true) t.
Proof.
  intros H. destruct (slash_safe_inv t H) as (u & -> & Hu). split; [discriminate|].
  constructor; [reflexivity|exact Hu].
Qed.

(** ** HAProxy treats the target of a write as an opaque word *)

Lemma hap_rl_twin m r :
  HapReqLine.ne_all meth_ok m -> hap_reqline (wline m [x2f] r) = QDone (m, [x2f], s_HTTP11) r.
Proof.
  intros Hm. apply hap_reqline_refines.
  exists [], m, [SP], [x2f], [SP], s_HTTP11, [CR; LF]. split.
  - unfold wline. reflexivity.
  - split; [constructor|]. split; [exact Hm|].
    split; [split; [discriminate|repeat constructor]|].
    split; [split; [discriminate|repeat constructor]|].
    split; [split; [discriminate|repeat constructor]|].
    split; [split; [discriminate|repeat constructor]|].
    split; [left; reflexivity|reflexivity].
Qed.

Lemma hap_rl_of_accept x m u v fs b tr r c :
  hap_req x = HapReq.RAccept m u v fs b tr r c -> exists rl x1, hap_reqline x = QDone rl x1.
Proof.
  unfold hap_req. destruct (hap_reqline x) as [rl x1| |]; [eauto|discriminate|discriminate].
Qed.

Lemma uri_check_slash mt u h : HapReq.is_connect mt = false -> uri_check mt (x2f :: u) h = Some [].
Proof. intros H. unfold uri_check. cbn [byte_eqb Byte.eqb]. simpl. rewrite H. reflexivity. Qed.

Definition hap_retarget (t : bytes) (o : rres) : rres :=
  match o with
  | HapReq.RAccept m _ v fs b tr r c => HapReq.RAccept m t v fs b tr r c
  | o => o
  end.

Lemma hap_req_twin m u r v :
  bytes_eqb m s_CONNECT = false ->
  hap_reqline (wline m (x2f :: u) r) = QDone (m, x2f :: u, v) r ->
  hap_reqline (wline m [x2f] r) = QDone (m, [x2f], v) r ->
  hap_req (wline m (x2f :: u) r) = hap_retarget (x2f :: u) (hap_req (wline m [x2f] r)).
Proof.
  intros Hcn E1 E2. unfold hap_req. rewrite E1, E2.
  destruct (hap_headers false ix0 r) as [s fs x2| |]; [|reflexivity|reflexivity].
  assert (Hc : HapReq.is_connect (find_meth m) = false) by (rewrite is_connect_find; exact Hcn).
  rewrite !(uri_check_slash _ _ _ Hc).
  destruct (ix_te s && match ix_clen s with Some _ => true | None => false end); [reflexivity|].
  destruct (ix_te s && negb (ix_chnk s)); [reflexivity|].
  destruct (negb (vsn_ok v)); [reflexivity|].
  destruct (negb (mux_ok (find_meth m) v s (fs ++ []))); [reflexivity|].
  rewrite Hc. destruct (ix_te s).
  - destruct (hap_chunked x2); reflexivity.
  - destruct (ix_clen s) as [n|]; [destruct (length x2 <? N.to_nat n)|]; reflexivity.
Qed.

Theorem hap_dev_write hx m t fs fr body y m' u' v' fs' b' tr' r' c' :
  hx_ok hx -> qser_ok_dev m t fs = true -> qfr_ok fs fr body ->
  hap_req (qser hx m t fs fr body ++ y) = HapReq.RAccept m' u' v' fs' b' tr' r' c' ->
  m' = m /\ u' = t /\ b' = body /\ r' = y.
Proof.
  intros Hx Hok Hfr Hh.
  destruct (qser_ok_dev_cases m t fs Hok) as [Hc | (Hs & Hc0 & Hm & Hcn)].
  - destruct (hap_req_agree strict_ctl _ _ _ _ _ _ _ _ _ _ _ _ Hh
                (qser_roundtrip_ctl hx m t fs fr body y Hx Hc Hfr)) as (Hm & Ht & Hb & Hr).
    cbn in Hm, Ht, Hb. auto.
  - destruct (method_nosep m Hm) as [Hm0 Hmn]. destruct (slash_nosep t Hs) as [Ht0 Htn].
    destruct (slash_safe_inv t Hs) as (u & -> & _).
    rewrite qser_wline in Hh. set (R := qrest hx fs fr body y) in *.
    destruct (hap_rl_of_accept _ _ _ _ _ _ _ _ _ Hh) as (rl & x1 & Erl).
    pose proof Erl as Erl'. apply hap_reqline_refines in Erl'.
    destruct (hap_rl_write m (x2f :: u) R rl x1 Hm0 Hmn Ht0 Htn Erl') as (-> & -> & Hmo & _).
    rewrite (hap_req_twin m u R s_HTTP11 Hcn Erl (hap_rl_twin m R Hmo)) in Hh.
    destruct (hap_req (wline m [x2f] R)) as [m0 u0 v0 fs0 b0 tr0 r0 c0| |] eqn:E0; try discriminate.
    cbn [hap_retarget] in Hh. injection Hh as <- <- <- <- <- <- <- <-.
    unfold R in E0. rewrite <- qser_wline in E0.
    destruct (hap_req_agree strict_ctl _ _ _ _ _ _ _ _ _ _ _ _ E0
                (qser_roundtrip_ctl hx m [x2f] fs fr body y Hx Hc0 Hfr)) as (Hm' & _ & Hb & Hr).
    cbn in Hm', Hb. auto.
Qed.

(** ** nginx treats the target of a write as an opaque word *)

Definition spcrlf (b : byte) : bool := b_is SP b || is_crlf b.

Lemma nosep_b_sp : forall b, nosep b = true -> b_is SP b = false. Proof. byte_fact. Qed.
Lemma mc_b_sp : forall b, method_char b = true -> b_is SP b = false. Proof. byte_fact. Qed.
Lemma nosep_spcrlf : forall b, nosep b = true -> spcrlf b = false. Proof. byte_fact. Qed.
Lemma ub_spcrlf : forall b, uri_byte b = true -> spcrlf b = false. Proof. byte_fact. Qed.
Lemma nosep_is_crlf : forall b, nosep b = true -> is_crlf b = true -> False.
Proof. intros b; destruct b; vm_compute; intros H1 H2; discriminate. Qed.
Lemma get_no_sp : Forall (fun b => b_is SP b = false) get_bytes. Proof. repeat constructor. Qed.
Lemma http11_dot : s_HTTP11 = http_1_dot ++ [x31]. Proof. reflexivity. Qed.

Lemma ngx_connect_rev m : NgxReqLine.is_connect (rev m) = bytes_eqb m s_CONNECT.
Proof.
  unfold NgxReqLine.is_connect, connect_rev.
  destruct (bytes_eqb m s_CONNECT) eqn:E.
  - apply bytes_eqb_eq in E. subst m. reflexivity.
  - destruct (bytes_eqb (rev m) (rev [x43; x4f; x4e; x4e; x45; x43; x54])) eqn:E'; [|reflexivity].
    apply bytes_eqb_eq in E'. apply (f_equal (@rev byte)) in E'. rewrite !rev_involutive in E'.
    subst m. discriminate E.
Qed.

(** After the target, either a run of SP or the line end. *)
Lemma after_target_head (w : bytes) eol x1 :
  NgxReqLine.all (b_is SP) w -> (eol = [CR; LF] \/ eol = [LF]) ->
  exists s z, w ++ eol ++ x1 = s :: z /\ spcrlf s = true.
Proof.
  intros Hw He. destruct w as [|s w].
  - destruct He as [-> | ->]; cbn; eexists; eexists; split; reflexivity.
  - inversion Hw as [|? ? Hs _]; subst. exists s, (w ++ eol ++ x1). split; [reflexivity|].
    unfold spcrlf. rewrite Hs. reflexivity.
Qed.

Lemma ngx_rl_write m t r rl x1 :
  m <> [] -> Forall (fun b => nosep b = true) m ->
  t <> [] -> Forall (fun b => nosep b = true) t ->
  NgxRL (wline m t r) rl x1 ->
  rl = (m, t, (1, 1)) /\ x1 = r /\ NgxReqLine.all method_char m.
Proof.
  intros Hm0 Hm Ht0 Ht (lead & c & eol & E & Hld & Hl & He).
  assert (Hlead : lead = []).
  { destruct lead as [|b lead]; [reflexivity|]. exfalso.
    destruct m as [|b' m]; [congruence|]. unfold wline in E. cbn in E. injection E as -> _.
    inversion Hld; inversion Hm; subst. eapply nosep_is_crlf; eauto. }
  subst lead. cbn [app] in E. unfold wline in E.
  destruct t as [|c0 t']; [congruence|]. pose proof Ht as Ht'. inversion Ht' as [|? ? Hc0 _]; subst.
  inversion Hl as [m' w1 t0 ue w2 mi w3 Hm'0 Hm' Hw10 Hw1 Htg Hw20 Hw2 Hmi0 Hmi Hmi9 Hw3 Ec Erl
                  | w1 t0 ue w3 Hw10 Hw1 Htg Hw3 _ Ec Erl]; subst c rl.
  - rewrite <- !app_assoc in E.
    destruct w1 as [|s1 w1]; [congruence|]. inversion Hw1 as [|? ? Hs1 Hw1']; subst.
    cbn [app] in E.
    destruct (first_sep (b_is SP) m' m s1 SP _ _ (Forall_imp' _ _ _ mc_b_sp Hm')
                (Forall_imp' _ _ _ nosep_b_sp Hm) Hs1 eq_refl (eq_sym E)) as (-> & _ & E1).
    assert (Hw : w1 = []) by exact (sep_run_nil (b_is SP) w1 c0 _ _ Hw1' (nosep_b_sp c0 Hc0) E1).
    subst w1. cbn [app] in E1.
    destruct (target_ub m t0 ue Htg) as [_ Hub].
    destruct w2 as [|s2 w2]; [congruence|]. inversion Hw2 as [|? ? Hs2 Hw2']; subst. cbn [app] in E1.
    destruct (first_sep spcrlf t0 (c0 :: t') s2 SP _ _ (Forall_imp' _ _ _ ub_spcrlf Hub)
                (Forall_imp' _ _ _ nosep_spcrlf Ht)
                (ltac:(unfold spcrlf; rewrite Hs2; reflexivity)) eq_refl E1) as (-> & _ & E2).
    assert (Hw : w2 = []) by exact (sep_run_nil (b_is SP) w2 x48 _ _ Hw2' eq_refl E2).
    subst w2. cbn [app] in E2. rewrite http11_dot, <- app_assoc in E2. apply app_inv_head in E2.
    destruct mi as [|d mi]; [congruence|]. inversion Hmi as [|? ? Hd Hmi']; subst. cbn [app] in E2.
    injection E2 as -> E3.
    assert (Hz : mi = []) by exact (sep_run_nil NgxReqLine.is_digit mi CR _ _ Hmi' eq_refl E3).
    subst mi. cbn [app] in E3.
    assert (Hz : w3 = []) by exact (sep_run_nil (b_is SP) w3 CR _ _ Hw3 eq_refl E3).
    subst w3. cbn [app] in E3.
    destruct He as [-> | ->]; cbn in E3; [|discriminate].
    injection E3 as ->. split; [reflexivity|split; [reflexivity|exact Hm']].
  - exfalso. rewrite <- !app_assoc in E.
    destruct w1 as [|s1 w1]; [congruence|]. inversion Hw1 as [|? ? Hs1 Hw1']; subst.
    cbn [app] in E.
    destruct (first_sep (b_is SP) get_bytes m s1 SP _ _ get_no_sp
                (Forall_imp' _ _ _ nosep_b_sp Hm) Hs1 eq_refl (eq_sym E)) as (_ & _ & E1).
    assert (Hw : w1 = []) by exact (sep_run_nil (b_is SP) w1 c0 _ _ Hw1' (nosep_b_sp c0 Hc0) E1).
    subst w1. cbn [app] in E1.
    destruct (ntarget_ub t0 ue Htg) as [_ Hub].
    destruct (after_target_head w3 eol x1 Hw3 He) as (s & z & Ez & Hs).
    rewrite Ez in E1.
    destruct (first_sep spcrlf t0 (c0 :: t') s SP _ _ (Forall_imp' _ _ _ ub_spcrlf Hub)
                (Forall_imp' _ _ _ nosep_spcrlf Ht) Hs eq_refl E1) as (_ & -> & E2).
    subst z. destruct w3 as [|s3 w3].
    + destruct He as [-> | ->]; cbn in Ez; injection Ez as Ez _; discriminate.
    + cbn in Ez. injection Ez as _ Ez. inversion Hw3 as [|? ? _ Hw3']; subst.
      destruct (after_target_head w3 eol x1 Hw3' He) as (s' & z' & Ez' & Hs').
      rewrite Ez' in Ez. injection Ez as Es _. subst s'. vm_compute in Hs'. discriminate Hs'.
Qed.

Lemma ngx_rl_twin m r :
  NgxReqLine.all method_char m -> m <> [] -> bytes_eqb m s_CONNECT = false ->
  ngx_reqline (wline m [x2f] r) = LDone (m, [x2f], (1, 1)) r.
Proof.
  intros Hm Hm0 Hcn. apply ngx_reqline_refines.
  exists [], (m ++ [SP] ++ [x2f] ++ [SP] ++ http_1_dot ++ [x31] ++ []), [CR; LF].
  split; [unfold wline; rewrite <- !app_assoc; reflexivity|].
  split; [constructor|]. split; [|left; reflexivity].
  change (1, 1) with (1, decimal_value [x31]).
  apply (NL_ver m [SP] [x2f] true [SP] [x31] []); try assumption; try discriminate;
    try (repeat constructor).
  rewrite ngx_connect_rev, Hcn. apply NT_path. constructor.
Qed.

Lemma ngx_rl_of_accept lim x m t v fs b r c :
  ngx_req lim x = NAccept m t v fs b r c -> exists rl x1, ngx_reqline x = LDone rl x1.
Proof.
  unfold ngx_req. destruct (ngx_reqline x) as [rl x1| |]; [eauto|discriminate|discriminate].
Qed.

Definition ngx_retarget (t : bytes) (o : nreq) : nreq :=
  match o with
  | NAccept m _ v fs b r c => NAccept m t v fs b r c
  | o => o
  end.

Lemma rl_host_slash m u : bytes_eqb m s_CONNECT = false -> rl_host m (x2f :: u) = None.
Proof. intros H. unfold rl_host. rewrite <- s_connect_eq, H. reflexivity. Qed.

Lemma ngx_req_twin lim m u r v :
  bytes_eqb m s_CONNECT = false ->
  ngx_reqline (wline m (x2f :: u) r) = LDone (m, x2f :: u, v) r ->
  ngx_reqline (wline m [x2f] r) = LDone (m, [x2f], v) r ->
  ngx_req lim (wline m (x2f :: u) r) = ngx_retarget (x2f :: u) (ngx_req lim (wline m [x2f] r)).
Proof.
  intros Hcn E1 E2. unfold ngx_req. rewrite E1, E2, !(rl_host_slash _ _ Hcn).
  destruct (fst v =? 0); [reflexivity|].
  destruct (ngx_headers r) as [fs x2| |]; [|reflexivity|reflexivity].
  destruct (handle_all nix0 fs) as [s|]; [|reflexivity].
  repeat match goal with
         | |- context [if ?c then _ else _] => destruct c
         | |- context [match ?e with Some _ => _ | None => _ end] => destruct e
         | |- context [match ngx_chunked ?l ?x with _ => _ end] => destruct (ngx_chunked l x)
         end; reflexivity.
Qed.

Theorem ngx_dev_write lim hx m t fs fr body y m' t' v' fs' b' r' c' :
  hx_ok hx -> qser_ok_dev m t fs = true -> qfr_ok fs fr body ->
  ngx_req lim (qser hx m t fs fr body ++ y) = NAccept m' t' v' fs' b' r' c' ->
  m' = m /\ t' = t /\ b' = body /\ r' = y.
Proof.
  intros Hx Hok Hfr Hn.
  destruct (qser_ok_dev_cases m t fs Hok) as [Hc | (Hs & Hc0 & Hm & Hcn)].
  - destruct (ngx_req_agree lim strict_ctl _ _ _ _ _ _ _ _ _ _ _ strict_ctl_ngx Hn
                (qser_roundtrip_ctl hx m t fs fr body y Hx Hc Hfr)) as (Hm & Ht & Hb & Hr).
    cbn in Hm, Ht, Hb. auto.
  - destruct (method_nosep m Hm) as [Hm0 Hmn]. destruct (slash_nosep t Hs) as [Ht0 Htn].
    destruct (slash_safe_inv t Hs) as (u & -> & _).
    rewrite qser_wline in Hn. set (R := qrest hx fs fr body y) in *.
    destruct (ngx_rl_of_accept _ _ _ _ _ _ _ _ _ Hn) as (rl & x1 & Erl).
    pose proof Erl as Erl'. apply ngx_reqline_refines in Erl'.
    destruct (ngx_rl_write m (x2f :: u) R rl x1 Hm0 Hmn Ht0 Htn Erl') as (-> & -> & Hmc).
    rewrite (ngx_req_twin lim m u R (1, 1) Hcn Erl (ngx_rl_twin m R Hmc Hm0 Hcn)) in Hn.
    destruct (ngx_req lim (wline m [x2f] R)) as [m0 t0 v0 fs0 b0 r0 c0| |] eqn:E0; try discriminate.
    cbn [ngx_retarget] in Hn. injection Hn as <- <- <- <- <- <- <-.
    unfold R in E0. rewrite <- qser_wline in E0.
    destruct (ngx_req_agree lim strict_ctl _ _ _ _ _ _ _ _ _ _ _ strict_ctl_ngx E0
                (qser_roundtrip_ctl hx m [x2f] fs fr body y Hx Hc0 Hfr)) as (Hm' & _ & Hb & Hr).
    cbn in Hm', Hb. auto.
Qed.

(** ** Faithfulness over a class of writes, and the connection step *)

Definition qw_ok_dev (w : qwrite) : Prop :=
  hx_ok (qw_hx w) /\ qser_ok_dev (qw_m w) (qw_t w) (qw_fs w) = true /\
  qfr_ok (qw_fs w) (qw_fr w) (qw_body w).

Definition qw_ok_ctl (w : qwrite) : Prop :=
  hx_ok (qw_hx w) /\ qser_ok_ctl (qw_m w) (qw_t w) (qw_fs w) = true /\
  qfr_ok (qw_fs w) (qw_fr w) (qw_body w).

Lemma qw_ok_ctl_dev w : qw_ok_ctl w -> qw_ok_dev w.
Proof. intros (H1 & H2 & H3). split; [exact H1|split; [apply qser_ok_dev_wider; exact H2|exact H3]]. Qed.

Lemma qw_ok_ctl_wider w : qw_ok w -> qw_ok_ctl w.
Proof. intros (H1 & H2 & H3). split; [exact H1|split; [apply qser_ok_ctl_wider; exact H2|exact H3]]. Qed.

Definition faithful_on (P : qwrite -> Prop) (be : backend) : Prop :=
  be [] = None /\
  forall w y, P w ->
    match be (qw_bytes w ++ y) with
    | Some (m, t, b, r) => m = qw_m w /\ t = qw_t w /\ b = qw_body w /\ r = y
    | None => True
    end.

Lemma faithful_dev_ngx lim : faithful_on qw_ok_dev (be_ngx lim).
Proof.
  split; [reflexivity|].
  intros [hx m t fs fr body] y (Hx & Hok & Hfr). unfold be_ngx, qw_bytes.
  cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
  destruct (ngx_req lim (qser hx m t fs fr body ++ y)) eqn:E; [|exact I|exact I].
  destruct (ngx_dev_write lim hx m t fs fr body y _ _ _ _ _ _ _ Hx Hok Hfr E)
    as (-> & -> & -> & ->). auto.
Qed.

Lemma faithful_dev_hap : faithful_on qw_ok_dev be_hap.
Proof.
  split; [reflexivity|].
  intros [hx m t fs fr body] y (Hx & Hok & Hfr). unfold be_hap, qw_bytes.
  cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
  destruct (hap_req (qser hx m t fs fr body ++ y)) eqn:E; [|exact I|exact I].
  destruct (hap_dev_write hx m t fs fr body y _ _ _ _ _ _ _ _ Hx Hok Hfr E)
    as (-> & -> & -> & ->). auto.
Qed.

(** Every profile, including those that reject CTL, is faithful on the
    CTL-widened writes: if it accepts, [req_unique] against [strict_ctl]
    fixes what it reads. *)
Lemma faithful_ctl_spec q : faithful_on qw_ok_ctl (be_spec q).
Proof.
  split; [unfold be_spec; rewrite spec_nil; reflexivity|].
  intros [hx m t fs fr body] y (Hx & Hok & Hfr). unfold be_spec, qw_bytes.
  cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
  destruct (spec q (qser hx m t fs fr body ++ y)) as [r rest c| |] eqn:E; try exact I.
  apply spec_accept in E.
  destruct (req_unique _ _ _ _ _ _ _ _ _ E (qser_roundtrip_ctl hx m t fs fr body y Hx Hok Hfr))
    as ((Hm & Ht & _ & _ & Hb & _) & ->).
  cbn in Hm, Ht, Hb. auto.
Qed.

Lemma faithful_on_mono (P Q : qwrite -> Prop) be :
  (forall w, P w -> Q w) -> faithful_on Q be -> faithful_on P be.
Proof. intros H [Hn Hf]. split; [exact Hn|]. intros w y Hw. apply Hf, H, Hw. Qed.

Theorem be_stream_prefix_on (P : qwrite -> Prop) be fuel : forall ws,
  faithful_on P be -> Forall P ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  induction fuel as [|fuel IH]; intros ws [Hnil Hf] Hok.
  - exists 0. split; [lia|reflexivity].
  - destruct ws as [|w ws].
    + exists 0. split; [lia|]. cbn [qstream flat_map be_stream]. rewrite Hnil. reflexivity.
    + inversion Hok as [|? ? Hw Hws]; subst.
      cbn [qstream flat_map be_stream].
      pose proof (Hf w (qstream ws) Hw) as Hstep. unfold qstream in *.
      destruct (be (qw_bytes w ++ flat_map qw_bytes ws)) as [[[[m t] b] r]|] eqn:E.
      * destruct Hstep as (-> & -> & -> & ->).
        destruct (IH ws (conj Hnil Hf) Hws) as (k & Hk & Hrec).
        exists (S k). split; [cbn; lia|]. cbn [firstn map]. unfold qw_view. rewrite Hrec. reflexivity.
      * exists 0. split; [lia|reflexivity].
Qed.

(** ** The two forwarding models under the widened side conditions *)

Definition ngx_fwd_ok_dev (hostv : bytes) (m t : bytes) (fs : list field) : bool :=
  matchb method_r m &&
  ((matchb request_target t && target_ok strict m t) || slash_safe t) &&
  negb (bytes_eqb m s_CONNECT) &&
  field_ok (host_hdr hostv) && matchb host_value hostv &&
  forallb field_ok_ctl (drop_names ngx_req_hidden fs).

Lemma ngx_fwd_ok_dev_wider hostv m t fs :
  ngx_fwd_ok hostv m t fs = true -> ngx_fwd_ok_dev hostv m t fs = true.
Proof.
  unfold ngx_fwd_ok, ngx_fwd_ok_dev. rewrite !andb_true_iff, orb_true_iff, !andb_true_iff.
  intros [[[[[[Hm Ht] Htg] Hcn] Hho] Hhv] Hfs].
  repeat split; auto using forallb_ctl_wider.
Qed.

Lemma ctl_drop_names ns fs : forallb field_ok_ctl fs = true -> forallb field_ok_ctl (drop_names ns fs) = true.
Proof.
  intros H. unfold drop_names. induction fs as [|f fs IH]; [reflexivity|].
  cbn in H. apply andb_true_iff in H as [Hf Hfs]. cbn [filter].
  destruct (negb _); [cbn; rewrite Hf; exact (IH Hfs)|exact (IH Hfs)].
Qed.

Theorem ngx_fwd_dev_is_qser hostv buffering part m t fs chunked body :
  ngx_fwd_ok_dev hostv m t fs = true ->
  (chunked && negb buffering = true -> concat (part body) = body) ->
  qw_ok_dev (ngx_fwd hostv buffering part m t fs chunked body) /\
  qw_m (ngx_fwd hostv buffering part m t fs chunked body) = m /\
  qw_t (ngx_fwd hostv buffering part m t fs chunked body) = t /\
  qw_body (ngx_fwd hostv buffering part m t fs chunked body) = body.
Proof.
  unfold ngx_fwd_ok_dev. intros H Hpart. rewrite !andb_true_iff in H.
  destruct H as [[[[[Hm Htt] Hcn] Hho] Hhv] Hfs].
  set (ds := drop_names ngx_req_hidden fs) in *.
  assert (Hnh : field_values s_host ds = []) by apply (drop_names_values _ _ _ ngx_hidden_host).
  assert (Hnc : field_values s_content_length ds = []) by apply (drop_names_values _ _ _ ngx_hidden_cl).
  assert (Hnt : field_values s_transfer_encoding ds = []) by apply (drop_names_values _ _ _ ngx_hidden_te).
  pose proof (field_ok_ctl_wider _ Hho) as Hho'.
  unfold ngx_fwd. fold ds.
  destruct (chunked && negb buffering) eqn:Ech; cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body].
  - split; [|auto].
    assert (Hq : qser_ok_dev m t (host_hdr hostv :: te_hdr :: ds) = true).
    { unfold qser_ok_dev. rewrite Hm, Htt, Hcn. cbn [forallb]. rewrite Hho', Hfs.
      replace (field_ok_ctl te_hdr) with true by reflexivity.
      rewrite (host_ok_cons hostv (te_hdr :: ds) Hhv
                 (eq_trans (fv_cons_other s_host te_hdr ds eq_refl) Hnh)).
      reflexivity. }
    split; [apply hex_hx_ok|]. split; [exact Hq|].
    cbn [qfr_ok qw_fs qw_fr qw_body]. split; [|split; [|split]].
    + rewrite (fv_cons_other s_transfer_encoding (host_hdr hostv) _ eq_refl),
              (fv_cons_same s_transfer_encoding te_hdr ds eq_refl), Hnt. reflexivity.
    + rewrite (fv_cons_other s_content_length (host_hdr hostv) _ eq_refl),
              (fv_cons_other s_content_length te_hdr ds eq_refl), Hnc. reflexivity.
    + exact (Hpart eq_refl).
    + reflexivity.
  - split; [|auto].
    assert (Hq : qser_ok_dev m t (host_hdr hostv :: cl_hdr (length body) :: ds) = true).
    { unfold qser_ok_dev. rewrite Hm, Htt, Hcn. cbn [forallb]. rewrite Hho', Hfs.
      rewrite (field_ok_ctl_wider _ (cl_hdr_ok (length body))).
      rewrite (host_ok_cons hostv (cl_hdr (length body) :: ds) Hhv
                 (eq_trans (fv_cons_other s_host (cl_hdr (length body)) ds eq_refl) Hnh)).
      reflexivity. }
    split; [apply hex_hx_ok|]. split; [exact Hq|].
    cbn [qfr_ok qw_fs qw_fr qw_body]. split.
    + rewrite (fv_cons_other s_transfer_encoding (host_hdr hostv) _ eq_refl),
              (fv_cons_other s_transfer_encoding (cl_hdr (length body)) ds eq_refl), Hnt. reflexivity.
    + unfold cl_ok.
      rewrite (fv_cons_other s_content_length (host_hdr hostv) _ eq_refl),
              (fv_cons_same s_content_length (cl_hdr (length body)) ds eq_refl), Hnc.
      rewrite cl_hdr_snd. destruct (dec_ok (length body)) as [Hd Hv].
      apply matchb_spec in Hd. rewrite Hd, Hv, Nat.eqb_refl. reflexivity.
Qed.

Definition hap_fwd_ok_dev (m u : bytes) (fs : list field) (chunked : bool) (tr : list field) : bool :=
  matchb method_r m &&
  ((matchb request_target u && target_ok strict m u) || slash_safe u) &&
  negb (bytes_eqb m s_CONNECT) &&
  forallb field_ok_ctl (drop_names hap_req_hidden fs) &&
  host_ok 1 (drop_names hap_req_hidden fs) &&
  (negb chunked || forallb field_ok tr).

Lemma hap_fwd_ok_dev_wider m u fs chunked tr :
  hap_fwd_ok m u fs chunked tr = true -> hap_fwd_ok_dev m u fs chunked tr = true.
Proof.
  unfold hap_fwd_ok, hap_fwd_ok_dev. intros H. rewrite !andb_true_iff in H.
  destruct H as [[[[[[Hm Hu] Htg] Hcn] Hfs] Hho] Htr].
  rewrite Hm, Hu, Htg, Hcn, Hho, Htr, (forallb_ctl_wider _ Hfs). reflexivity.
Qed.

Theorem hap_fwd_dev_is_qser part m u fs chunked body tr :
  hap_fwd_ok_dev m u fs chunked tr = true ->
  (chunked = true -> concat (part body) = body) ->
  qw_ok_dev (hap_fwd_req part m u fs chunked body tr) /\
  qw_m (hap_fwd_req part m u fs chunked body tr) = m /\
  qw_t (hap_fwd_req part m u fs chunked body tr) = u /\
  qw_body (hap_fwd_req part m u fs chunked body tr) = body.
Proof.
  unfold hap_fwd_ok_dev. intros H Hpart. rewrite !andb_true_iff in H.
  destruct H as [[[[[Hm Htt] Hcn] Hfs] Hho] Htr].
  set (ds := drop_names hap_req_hidden fs) in *.
  assert (Hnc : field_values s_content_length ds = []) by apply (drop_names_values _ _ _ hap_hidden_cl).
  assert (Hnt : field_values s_transfer_encoding ds = []) by apply (drop_names_values _ _ _ hap_hidden_te).
  unfold hap_fwd_req. fold ds.
  destruct chunked; cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body].
  - split; [|auto]. cbn [orb] in Htr.
    unfold qw_ok_dev. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body].
    split; [apply hex_hx_ok|].
    split.
    + unfold qser_ok_dev. rewrite Hm, Htt, Hcn, forallb_app, Hfs.
      rewrite (host_ok_app _ te_hdr eq_refl), Hho.
      replace (forallb field_ok_ctl [te_hdr]) with true by reflexivity. reflexivity.
    + cbn [qfr_ok qw_fs qw_fr qw_body]. split; [|split; [|split]].
      * rewrite fv_app_te, Hnt. reflexivity.
      * rewrite (fv_app_nil s_content_length _ te_hdr eq_refl), Hnc. reflexivity.
      * exact (Hpart eq_refl).
      * exact Htr.
  - split; [|auto].
    unfold qw_ok_dev. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body].
    split; [apply hex_hx_ok|].
    split.
    + unfold qser_ok_dev. rewrite Hm, Htt, Hcn, forallb_app, Hfs.
      rewrite (host_ok_app _ (cl_hdr (length body)) eq_refl), Hho.
      cbn [forallb]. rewrite (field_ok_ctl_wider _ (cl_hdr_ok (length body))). reflexivity.
    + cbn [qfr_ok qw_fs qw_fr qw_body]. split.
      * rewrite (fv_app_nil s_transfer_encoding _ (cl_hdr (length body)) eq_refl), Hnt. reflexivity.
      * unfold cl_ok. rewrite fv_app_cl, Hnc. cbn [app].
        destruct (dec_ok (length body)) as [Hd Hv]. apply matchb_spec in Hd.
        rewrite Hd, Hv, Nat.eqb_refl. reflexivity.
Qed.

(** ** The pair theorems over the widened writes *)

Definition ngx_front_dev (w : qwrite) : Prop :=
  exists hostv buffering part m t fs chunked body,
    w = ngx_fwd hostv buffering part m t fs chunked body /\
    ngx_fwd_ok_dev hostv m t fs = true /\
    (chunked && negb buffering = true -> concat (part body) = body).

Definition hap_front_dev (w : qwrite) : Prop :=
  exists part m u fs chunked body tr,
    w = hap_fwd_req part m u fs chunked body tr /\
    hap_fwd_ok_dev m u fs chunked tr = true /\
    (chunked = true -> concat (part body) = body).

Lemma ngx_front_dev_ok w : ngx_front_dev w -> qw_ok_dev w.
Proof.
  intros (hostv & buffering & part & m & t & fs & chunked & body & -> & Hok & Hp).
  exact (proj1 (ngx_fwd_dev_is_qser hostv buffering part m t fs chunked body Hok Hp)).
Qed.

Lemma hap_front_dev_ok w : hap_front_dev w -> qw_ok_dev w.
Proof.
  intros (part & m & u & fs & chunked & body & tr & -> & Hok & Hp).
  exact (proj1 (hap_fwd_dev_is_qser part m u fs chunked body tr Hok Hp)).
Qed.

(** The old front-end classes are inside the new ones. *)
Lemma ngx_front_dev_wider w : ngx_front w -> ngx_front_dev w.
Proof.
  intros (hostv & buffering & part & m & t & fs & chunked & body & -> & Hok & Hp).
  exists hostv, buffering, part, m, t, fs, chunked, body.
  split; [reflexivity|split; [apply ngx_fwd_ok_dev_wider; exact Hok|exact Hp]].
Qed.

Lemma hap_front_dev_wider w : hap_front w -> hap_front_dev w.
Proof.
  intros (part & m & u & fs & chunked & body & tr & -> & Hok & Hp).
  exists part, m, u, fs, chunked, body, tr.
  split; [reflexivity|split; [apply hap_fwd_ok_dev_wider; exact Hok|exact Hp]].
Qed.

Theorem pair_dev_ngx_hap fuel ws :
  Forall ngx_front_dev ws ->
  exists k, k <= length ws /\ be_stream be_hap fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply (be_stream_prefix_on qw_ok_dev); [apply faithful_dev_hap|].
  eapply Forall_impl; [|exact H]. exact ngx_front_dev_ok.
Qed.

Theorem pair_dev_hap_ngx lim fuel ws :
  Forall hap_front_dev ws ->
  exists k, k <= length ws /\ be_stream (be_ngx lim) fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply (be_stream_prefix_on qw_ok_dev); [apply faithful_dev_ngx|].
  eapply Forall_impl; [|exact H]. exact hap_front_dev_ok.
Qed.

Theorem pair_dev_ngx_ngx lim fuel ws :
  Forall ngx_front_dev ws ->
  exists k, k <= length ws /\ be_stream (be_ngx lim) fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply (be_stream_prefix_on qw_ok_dev); [apply faithful_dev_ngx|].
  eapply Forall_impl; [|exact H]. exact ngx_front_dev_ok.
Qed.

Theorem pair_dev_hap_hap fuel ws :
  Forall hap_front_dev ws ->
  exists k, k <= length ws /\ be_stream be_hap fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply (be_stream_prefix_on qw_ok_dev); [apply faithful_dev_hap|].
  eapply Forall_impl; [|exact H]. exact hap_front_dev_ok.
Qed.

(** Behind any RFC receiver, for front ends whose target is in
    [request-target]: CTL octets in field values are fine. *)
Definition ngx_front_ctl (w : qwrite) : Prop :=
  exists hostv buffering part m t fs chunked body,
    w = ngx_fwd hostv buffering part m t fs chunked body /\
    ngx_fwd_ok_dev hostv m t fs = true /\ matchb request_target t && target_ok strict m t = true /\
    (chunked && negb buffering = true -> concat (part body) = body).

Lemma ngx_front_ctl_ok w : ngx_front_ctl w -> qw_ok_ctl w.
Proof.
  intros (hostv & buffering & part & m & t & fs & chunked & body & -> & Hok & Ht & Hp).
  destruct (ngx_fwd_dev_is_qser hostv buffering part m t fs chunked body Hok Hp)
    as ((Hx & Hq & Hfr) & _).
  split; [exact Hx|split; [|exact Hfr]].
  revert Hq. unfold ngx_fwd. destruct (chunked && negb buffering); cbn [qw_m qw_t qw_fs];
  unfold qser_ok_dev, qser_ok_ctl; rewrite !andb_true_iff, orb_true_iff, !andb_true_iff;
  apply andb_true_iff in Ht as [Ht Htg]; intros [[[[Hm _] Hfs] Hho] Hcn]; repeat split; assumption.
Qed.

Theorem pair_dev_ngx_rfc q fuel ws :
  Forall ngx_front_ctl ws ->
  exists k, k <= length ws /\ be_stream (be_spec q) fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H. apply (be_stream_prefix_on qw_ok_ctl); [apply faithful_ctl_spec|].
  eapply Forall_impl; [|exact H]. exact ngx_front_ctl_ok.
Qed.

(** ** The two inputs [Pair] could not cover *)

Theorem ngx_ctl_value_covered :
  match ngx_req lim0 Pair.w_ctl with
  | NAccept m t _ fs _ _ _ => ngx_fwd_ok_dev ph m t fs = true
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

Theorem hap_target_byte_covered :
  match hap_req HapReq.w_target with
  | HapReq.RAccept m u _ fs _ tr _ _ => hap_fwd_ok_dev m u fs false tr = true
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

(** nginx accepts the same target, so it is covered as a front end too. *)
Theorem ngx_target_byte_covered :
  match ngx_req lim0 HapReq.w_target with
  | NAccept m t _ fs _ _ _ => ngx_fwd_ok_dev ph m t fs = true
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

(** End to end, computed: the CTL request through nginx to nginx, and the
    odd target through HAProxy to nginx.  (HAProxy refuses the CTL value
    as a back end, which the theorem allows.) *)
Example e2e_ctl_ngx_to_ngx :
  match ngx_req lim0 Pair.w_ctl with
  | NAccept m t _ fs b _ _ =>
      be_ngx lim0 (qw_bytes (ngx_fwd ph true one_chunk m t fs false b)) = Some (m, t, b, [])
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

Example e2e_ctl_ngx_to_hap :
  match ngx_req lim0 Pair.w_ctl with
  | NAccept m t _ fs b _ _ =>
      be_hap (qw_bytes (ngx_fwd ph true one_chunk m t fs false b)) = None
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

Example e2e_target_hap_to_ngx :
  match hap_req HapReq.w_target with
  | HapReq.RAccept m u _ fs b tr _ _ =>
      be_ngx lim0 (qw_bytes (hap_fwd_req one_chunk m u fs false b tr)) = Some (m, u, b, [])
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.
