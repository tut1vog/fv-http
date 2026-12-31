(** * IV1096 (file DeltaRespText): a response with content in chunks, as
      nginx writes it, as HAProxy reads it, and as HAProxy writes it on

    [ngx_chk m r o]: the text of the response [r] of nginx for the method
    [m] when the length is not known before (nginx 1.31.10,
    ngx_http_chunked_filter_module.c: [ngx_http_chunked_header_filter],
    [ngx_http_chunked_body_filter]): "Transfer-Encoding: chunked" in the
    place of the length, and the content in chunks, with any sizes.  Not for
    HEAD, 204 or 304.  nginx writes a trailer section only when it is asked
    to ([r->expect_trailers]); none is here.

    [chk_put]: what HAProxy 3.5.0 writes for one (src/mux_h1.c,
    [h1_make_stline], [h1_make_headers], [h1_make_data]): the fields that it
    holds, in lower case, and chunks of its own: any run of
    [DeltaChunkOut.cstep].

    - [one_chk]: HAProxy's reader stops where nginx ended the text, with the
      content of [r];
    - [chk_strict]: what HAProxy writes is one response by the strict
      grammar, whatever comes behind it.
    Statements on functions, read from the code; no run is here.  No axiom. *)
From Stdlib Require Import List Bool NArith Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Response H1Ser RSer HapReqLine HapHeaders HapChunked.
From FvHttp Require Import Deviation ReqFwdSp.
From FvHttp Require HapReq HapResp HapFwd DowngradeAgree ReqFwdSp Mono HFReceive.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxOrigin NgxSide.
From DMHaproxy Require Import HapProxy.
From DMJoint Require HapCorr.
From FvHapBridge Require Import HapHtx.
From IVLife Require RespText HapInterim HapRespSrc HapRespOut.
From IVLife Require Import HapOutput.
From IVDelta Require Import DeltaSeqRead DeltaChunkOut.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** nginx writes *)
Definition n_te : bytes := [x54; x72; x61; x6e; x73; x66; x65; x72; x2d; x45; x6e; x63; x6f; x64; x69; x6e; x67].  (* "Transfer-Encoding" *)
Definition chk_fields (r : O.resp) : list field :=
  O.r_pre r ++ [(n_te, s_chunked)] ++ O.r_mid r ++ [(O.n_connection, if O.r_keep r then O.v_keep else O.v_close)] ++ O.r_post r.
Definition ngx_head (r : O.resp) : bytes := head_text (O.r_code r) (O.r_why r) (chk_fields r).
Definition ngx_chk (r : O.resp) (o : bytes) : bytes := ngx_head r ++ o.
Record Chk_resp (m : bytes) (r : O.resp) (o : bytes) : Prop := mkChkResp {
  kr_meth : m <> s_HEAD; kr_code : O.no_body (O.r_code r) = false; kr_body : crun XSize o (O.r_body r) [] XDone }.
(** The two ways in which a response is written. *)
Inductive Wtext (m : bytes) (r : O.resp) (t : bytes) : Prop :=
| WLen : (N.of_nat (length (O.r_body r)) <= ullong_max)%N -> t = O.resp_text m r -> Wtext m r t
| WChk o : Chk_resp m r o -> t = ngx_chk r o -> Wtext m r t.

(** ** Its head, by HAProxy *)
Definition Frc (s : ix) : Prop := ix_te s = true /\ ix_tec s = true /\ ix_chnk s = true /\ ix_teo s = false /\ ix_clen s = None.
Lemma other_chk f s s' o : O.other_field f = true -> index false s f = Some (s', o) -> Frc s -> Frc s'.
Proof.
  destruct f as (n, v). unfold O.other_field. cbn [fst snd]. rewrite !andb_true_iff, !negb_true_iff. intros (((_ & N1) & N2) & N3) E T. unfold index in E. rewrite !ieq_lower, N1, N2, N3 in E.
  destruct (has_us n); [injection E as <- _; exact T|]. destruct (bytes_eqb (lower n) s_upgrade).
  - unfold upg_parse in E. repeat match type of E with context [let (_, _) := ?x in _] => destruct x end. destruct (is_nil _); injection E as <- _; exact T.
  - destruct (_ && _); [|injection E as <- _; exact T]. destruct (ix_host s); [destruct (ieq2 _ _); [injection E as <- _; exact T|discriminate E]|]. destruct (auth_forbidden v); [discriminate E|]. injection E as <- _. exact T.
Qed.
Lemma others_chk fs : forall s s' o, forallb O.other_field fs = true -> index_all false s fs = Some (s', o) -> Frc s -> Frc s'.
Proof.
  induction fs as [|f fs IH]; intros s s' o F E H; cbn [index_all forallb] in *; [injection E as <- _; exact H|]. apply andb_true_iff in F as (F1 & F2). destruct (index false s f) as [(s1, o1)|] eqn:E1; [|discriminate E].
  destruct (index_all false s1 fs) as [(s2, o2)|] eqn:E2; [|discriminate E]. injection E as <- _. exact (IH _ _ _ F2 E2 (other_chk _ _ _ _ F1 E1 H)).
Qed.
Definition Clean (s : ix) : Prop := ix_te s = false /\ ix_tec s = false /\ ix_teo s = false /\ ix_clen s = None.
Lemma other_clean f s s' o : O.other_field f = true -> index false s f = Some (s', o) -> Clean s -> Clean s'.
Proof.
  destruct f as (n, v). unfold O.other_field. cbn [fst snd]. rewrite !andb_true_iff, !negb_true_iff. intros (((_ & N1) & N2) & N3) E T. unfold index in E. rewrite !ieq_lower, N1, N2, N3 in E.
  destruct (has_us n); [injection E as <- _; exact T|]. destruct (bytes_eqb (lower n) s_upgrade).
  - unfold upg_parse in E. repeat match type of E with context [let (_, _) := ?x in _] => destruct x end. destruct (is_nil _); injection E as <- _; exact T.
  - destruct (_ && _); [|injection E as <- _; exact T]. destruct (ix_host s); [destruct (ieq2 _ _); [injection E as <- _; exact T|discriminate E]|]. destruct (auth_forbidden v); [discriminate E|]. injection E as <- _. exact T.
Qed.
Lemma others_clean fs : forall s s' o, forallb O.other_field fs = true -> index_all false s fs = Some (s', o) -> Clean s -> Clean s'.
Proof.
  induction fs as [|f fs IH]; intros s s' o F E H; cbn [index_all forallb] in *; [injection E as <- _; exact H|]. apply andb_true_iff in F as (F1 & F2). destruct (index false s f) as [(s1, o1)|] eqn:E1; [|discriminate E].
  destruct (index_all false s1 fs) as [(s2, o2)|] eqn:E2; [|discriminate E]. injection E as <- _. exact (IH _ _ _ F2 E2 (other_clean _ _ _ _ F1 E1 H)).
Qed.
Lemma te_chunked s : Clean s -> exists s', index false s (n_te, s_chunked) = Some (s', [(n_te, s_chunked)]) /\ Frc s'.
Proof. intros (T1 & T2 & T3 & T4). destruct s as [a b c d e f g i j k l n]. cbn in T1, T2, T3, T4. subst a b d e. destruct c; (eexists; split; [vm_compute; reflexivity|repeat split]). Qed.
Lemma chk_index r s o : O.resp_ok r -> index_all false ix0r (chk_fields r) = Some (s, o) -> Frc s.
Proof.
  intros [_ _ _ Pr Mi Po] E. unfold chk_fields in E. destruct (split_index _ _ _ _ _ E) as (s1 & o1 & o1' & A1 & B1). destruct (split_index _ _ _ _ _ B1) as (s2 & o2 & o2' & A2 & B2). destruct (split_index _ _ _ _ _ B2) as (s3 & o3 & o3' & A3 & B3). destruct (split_index _ _ _ _ _ B3) as (s4 & o4 & o4' & A4 & B4).
  assert (F1 : Clean s1) by (refine (others_clean _ _ _ _ Pr A1 _); repeat split).
  assert (F2 : Frc s2). { destruct (te_chunked _ F1) as (s' & X & F). cbn [index_all] in A2. rewrite X in A2. injection A2 as <- _. exact F. }
  pose proof (others_chk _ _ _ _ Mi A3 F2) as F3.
  assert (F4 : Frc s4).
  { cbn [index_all] in A4. set (v := if O.r_keep r then _ else _) in A4. change (index false s3 (O.n_connection, v)) with (let (s', v') := conn_parse true s3 v in if is_nil v' then Some (s', []) else Some (s', [(O.n_connection, v')])) in A4.
    unfold conn_parse in A4. repeat match type of A4 with context [let (_, _) := ?x in _] => destruct x end. destruct (is_nil _); injection A4 as <- _; exact F3. }
  exact (others_chk _ _ _ _ Po B4 F4).
Qed.
Lemma chk_fields_ok r : O.resp_ok r -> forallb field_ok (chk_fields r) = true.
Proof.
  intros [_ _ _ Pr Mi Po]. assert (G : forall l, forallb O.other_field l = true -> forallb field_ok l = true) by (intros l H; rewrite forallb_forall in *; intros f I; exact (other_ok f (H f I))).
  assert (C : forallb field_ok [(O.n_connection, if O.r_keep r then O.v_keep else O.v_close)] = true) by (destruct (O.r_keep r); vm_compute; reflexivity).
  apply G in Pr, Mi, Po. assert (J : forall a b : list field, forallb field_ok a = true -> forallb field_ok b = true -> forallb field_ok (a ++ b) = true) by (intros a b X Y; rewrite forallb_app, X; exact Y).
  assert (T : forallb field_ok [(n_te, s_chunked)] = true) by (vm_compute; reflexivity). unfold chk_fields. exact (J _ _ Pr (J _ _ T (J _ _ Mi (J _ _ C Po)))).
Qed.
Lemma ngx_text r z : ngx_head r ++ z = s_HTTP11 ++ SP :: st_bytes (O.r_code r) ++ SP :: O.r_why r ++ CR :: LF :: (flat_map ser_field_sp (chk_fields r) ++ CRLF_b ++ z).
Proof. unfold ngx_head, head_text. change field_line with ser_field_sp. repeat (cbn [app CRLF_b]; repeat rewrite <- app_assoc). reflexivity. Qed.
(** The octets begin with the head of [r]: HAProxy finds that head, and its
    end; and it reads a content in chunks. *)
Theorem chk_head r z v code why x s fs y : O.resp_ok r -> HapResp.prun HapResp.PBefore (ngx_head r ++ z) = HapResp.PDone v code why x -> hap_headers false ix0r x = HapHeaders.HDone s fs y ->
  v = s_HTTP11 /\ code = O.r_code r /\ why = O.r_why r /\ y = z /\ Frc s /\ index_all false ix0r (chk_fields r) = Some (s, fs).
Proof.
  intros Ok P H. pose proof (O.ro_code _ Ok) as Hc. rewrite ngx_text, (RespText.prun_line (O.r_code r) (O.r_why r) _ ltac:(lia) (O.ro_why _ Ok)) in P. injection P as <- <- <- <-.
  destruct (head_end _ _ _ _ _ (chk_fields_ok r Ok) H) as (-> & Ix). repeat split; try exact Ix; apply (chk_index r s fs Ok Ix).
Qed.

(** ** The whole of it, by HAProxy *)
Theorem one_chk q11 m t rest v r o y : O.resp_ok r -> Chk_resp m r o -> m <> s_CONNECT -> reads_final q11 m t rest v -> t ++ rest = ngx_chk r o ++ y -> t = ngx_chk r o /\ rp_body v = O.r_body r.
Proof.
  intros Ok [Nh Nb Bd] Nc (H & _ & Lc) E. rewrite E in H. enough (rest = y /\ rp_body v = O.r_body r) as (-> & ->) by (split; [exact (app_inv_tail _ _ _ E)|reflexivity]).
  unfold ngx_chk in H. rewrite <- app_assoc in H. unfold HapResp.hap_resp in H. cbn [HapResp.hap_resp_go] in H. pose proof (O.ro_code _ Ok) as Hc.
  destruct (HapResp.prun HapResp.PBefore (ngx_head r ++ (o ++ y))) as [v0 code why x| |] eqn:P; try discriminate H. destruct (hap_headers false ix0r x) as [s fs x2| |] eqn:Hh; try discriminate H.
  destruct (chk_head r _ _ _ _ _ _ _ _ Ok P Hh) as (-> & -> & -> & -> & (T & _) & _). destruct (negb (HapResp.head_ok _ _ _ _)); [discriminate H|]. replace (O.r_code r <? 200) with false in H by (symmetry; apply Nat.ltb_ge; lia). cbn [andb] in H.
  assert (Cn : HapReq.is_connect (HapReq.find_meth m) = false) by (rewrite HapReq.is_connect_find; destruct (bytes_eqb m s_CONNECT) eqn:Q; [apply bytes_eqb_eq in Q; contradiction|reflexivity]).
  rewrite Cn, T in H. replace (O.r_code r =? 101) with false in H by (symmetry; apply Nat.eqb_neq; lia). cbn [andb orb] in H. rewrite HapResp.is_head_find in H. fold (O.no_body (O.r_code r)) in H. rewrite Nb in H.
  replace (bytes_eqb m s_HEAD) with false in H by (symmetry; destruct (bytes_eqb m s_HEAD) eqn:Q; [apply bytes_eqb_eq in Q; contradiction|reflexivity]). cbn [orb] in H.
  destruct (hap_chunked (o ++ y)) as [b tr z| |] eqn:Cd; try discriminate H. injection H as _ _ _ Q1 _ Q2 _. apply hap_chunked_refines in Cd.
  destruct (hap_chunked_agree _ _ _ _ _ _ _ _ Cd (out_whole _ _ _ y Bd)) as (-> & ->). auto.
Qed.
Theorem one_any q11 m t rest v r x y : O.resp_ok r -> Wtext m r x -> m <> s_CONNECT -> reads_final q11 m t rest v -> t ++ rest = x ++ y -> t = x.
Proof. intros Ok [Le ->|o K ->] Nc R E; [exact (one_text _ _ _ _ _ _ _ Ok Le Nc R E)|exact (proj1 (one_chk _ _ _ _ _ _ _ _ Ok K Nc R E))]. Qed.
(** Its first line, whichever way. *)
Lemma any_line m r t : Wtext m r t -> exists x, forall z, t ++ z = s_HTTP11 ++ SP :: st_bytes (O.r_code r) ++ SP :: O.r_why r ++ CR :: LF :: (x ++ z).
Proof.
  intros [_ ->|o _ ->].
  - exists (flat_map ser_field_sp (O.resp_fields r) ++ CRLF_b ++ O.resp_body m r). intros z. unfold O.resp_text, msg_text. change field_line with ser_field_sp. repeat (cbn [app CRLF_b]; repeat rewrite <- app_assoc). reflexivity.
  - exists (flat_map ser_field_sp (chk_fields r) ++ CRLF_b ++ o). intros z. unfold ngx_chk. rewrite <- app_assoc, ngx_text. repeat (cbn [app CRLF_b]; repeat rewrite <- app_assoc). reflexivity.
Qed.
Lemma any_some m r t : Wtext m r t -> t <> [].
Proof. intros W E. destruct (any_line _ _ _ W) as (x & X). specialize (X []). rewrite E in X. discriminate X. Qed.

(** ** HAProxy writes *)
Definition chk_put (ka : bool) (r : resp) : list field := HapFwd.hap_hdrs true false false false (map lower_hdr (rp_fields r)) ++ (if ka then [] else [(s_connection, s_close)]).
Definition chk_text (ka : bool) (why : bytes) (r : resp) : bytes := head_text (rp_code r) (put_reason (rp_code r) why) (chk_put ka r).
Lemma chk_some ka why r : 0 < length (chk_text ka why r).
Proof. unfold chk_text, head_text. rewrite !length_app. cbn. lia. Qed.
(** Where [chk_text] was read to be the function of the code: HTTP/1.1, one
    Transfer-Encoding, no trailers. *)
Record chk_ok (r : resp) : Prop := mkChkOk {
  ck_version : rp_vsn r = s_HTTP11; ck_code : 200 <= rp_code r < 600 /\ rp_code r <> 204 /\ rp_code r <> 304; ck_trail : rp_trail r = [];
  ck_fields : exists a nm v b, rp_fields r = a ++ [(nm, v)] ++ b /\ lower nm = s_transfer_encoding /\ forallb kept_field a = true /\ forallb kept_field b = true }.

Lemma kept_skip f : kept_field f = true -> field_ok f = true /\ ieq (lower (fst f)) s_transfer_encoding = false /\ ieq (lower (fst f)) s_content_length = false.
Proof.
  unfold kept_field, ieq. rewrite lower2, !andb_true_iff, !negb_true_iff. tauto.
Qed.
Lemma chk_hdrs a : forall t b, forallb kept_field a = true -> HapFwd.hap_hdrs true false t false (map lower_hdr a ++ b) = map lower_hdr a ++ HapFwd.hap_hdrs true false t false b.
Proof.
  induction a as [|f a IH]; intros t b F; [reflexivity|]. cbn [forallb] in F. apply andb_true_iff in F as (F1 & F2). destruct (kept_skip f F1) as (_ & N1 & N2). cbn [map app]. unfold lower_hdr at 1. cbn [HapFwd.hap_hdrs]. rewrite N1, N2, (IH _ _ F2). reflexivity.
Qed.
Lemma chk_put_is ka r a nm v b : rp_fields r = a ++ [(nm, v)] ++ b -> lower nm = s_transfer_encoding -> forallb kept_field a = true -> forallb kept_field b = true ->
  chk_put ka r = map lower_hdr a ++ [(s_transfer_encoding, s_chunked)] ++ map lower_hdr b ++ (if ka then [] else [(s_connection, s_close)]).
Proof.
  intros E L Fa Fb. unfold chk_put. rewrite E, !map_app, chk_hdrs by exact Fa. unfold lower_hdr at 2. cbn [map app fst snd]. rewrite L. cbn [HapFwd.hap_hdrs]. change (ieq s_transfer_encoding s_transfer_encoding) with true. cbn [andb negb].
  pose proof (chk_hdrs b true [] Fb) as X. cbn [HapFwd.hap_hdrs] in X. rewrite !app_nil_r in X. rewrite <- app_assoc. f_equal. cbn [app]. f_equal. f_equal. exact X.
Qed.
Lemma chk_put_ok ka r : chk_ok r -> forallb field_ok (chk_put ka r) = true.
Proof.
  intros [_ _ _ (a & nm & v & b & E & L & Fa & Fb)]. rewrite (chk_put_is ka r a nm v b E L Fa Fb).
  assert (G : forall l, forallb kept_field l = true -> forallb field_ok (map lower_hdr l) = true).
  { intros l F. rewrite forallb_forall in *. intros f I. apply in_map_iff in I as (g & <- & I). apply HapRespOut.lower_field. exact (proj1 (kept_skip g (F g I))). }
  rewrite !forallb_app, (G _ Fa), (G _ Fb). destruct ka; vm_compute; reflexivity.
Qed.
Lemma chk_put_te ka r : chk_ok r -> field_values s_transfer_encoding (chk_put ka r) = [s_chunked].
Proof.
  intros [_ _ _ (a & nm & v & b & E & L & Fa & Fb)]. rewrite (chk_put_is ka r a nm v b E L Fa Fb).
  assert (G : forall l, forallb kept_field l = true -> field_values s_transfer_encoding (map lower_hdr l) = []).
  { induction l as [|f l IH]; intros F; [reflexivity|]. cbn [forallb] in F. apply andb_true_iff in F as (F1 & F2). destruct (kept_skip f F1) as (_ & N1 & _). cbn [map]. unfold lower_hdr at 1. rewrite HapFwd.fv_cons, N1. exact (IH F2). }
  rewrite !field_values_app, (G _ Fa), (G _ Fb). destruct ka; reflexivity.
Qed.
Lemma chk_put_cl ka r : field_values s_content_length (chk_put ka r) = [].
Proof. unfold chk_put. rewrite field_values_app, HapFwd.hdrs_cl_off. destruct ka; reflexivity. Qed.

Definition Strict (m t : bytes) (s : nat) : Prop := exists v c, rsp_status v = s /\ forall rest, Response.Resp rstrict false m (t ++ rest) v rest c.
Theorem chk_strict ka why m r o : chk_ok r -> RespText.reason_ok why = true -> m <> s_CONNECT -> m <> s_HEAD -> crun XSize o (rp_body r) [] XDone -> Strict m (chk_text ka why r ++ o) (rp_code r).
Proof.
  intros Ok W Nc Nh Bd. pose proof Ok as [_ (Hc & C2 & C3) _ _]. set (code := rp_code r) in *. set (w := put_reason code why). set (fs := chk_put ka r).
  assert (W' : RespText.reason_ok w = true) by exact (HapRespOut.put_reason_ok code why W). unfold RespText.reason_ok in W'. apply andb_true_iff in W' as [Hr Htr]. apply matchb_spec in Hr. apply bytes_eqb_eq in Htr. destruct (st_bytes_ok code ltac:(lia)) as [Hs Hsv].
  assert (Hv : matches HTTP_version s_HTTP11) by (apply matchb_spec; reflexivity).
  pose proof (SL_strict rstrict s_HTTP11 (st_bytes code) w Hv Hs Hr) as HSL. rewrite Hsv, Htr in HSL. change (version_of s_HTTP11) with (1, 1) in HSL.
  assert (Fa : forall a b, a <> b -> bytes_eqb a b = false) by (intros a b N; destruct (bytes_eqb a b) eqn:Q; [apply bytes_eqb_eq in Q; contradiction|reflexivity]).
  assert (Tn : tunnel m code = false) by (unfold tunnel; rewrite (Fa _ _ Nc); apply Nat.eqb_neq; lia).
  assert (Nb : no_body m code = false) by (unfold no_body; rewrite (Fa _ _ Nh), (proj2 (Nat.eqb_neq _ _) C2), (proj2 (Nat.eqb_neq _ _) C3); replace (code <? 200) with false by (symmetry; apply Nat.ltb_ge; lia); rewrite andb_false_r; reflexivity).
  exists (mkResponse (1, 1) code w fs (rp_body r) []), (if persistent 1 fs then CKeep else CClose). split; [reflexivity|]. intros rest.
  assert (E : (chk_text ka why r ++ o) ++ rest = (s_HTTP11 ++ SP :: st_bytes code ++ SP :: w) ++ CR :: LF :: (flat_map DowngradeAgree.lf fs ++ CRLF_b ++ o ++ rest)).
  { change (chk_text ka why r) with (head_text code w fs). unfold head_text. change field_line with ser_field_sp. rewrite (flat_map_ext _ _ ser_field_sp_lf fs). repeat (cbn [app CRLF_b]; repeat rewrite <- app_assoc). reflexivity. }
  rewrite E. assert (HH : RHead rstrict ((s_HTTP11 ++ SP :: st_bytes code ++ SP :: w) ++ CR :: LF :: (flat_map DowngradeAgree.lf fs ++ CRLF_b ++ o ++ rest)) (1, 1) code w fs (o ++ rest)).
  { eapply RH_intro; [|exact HSL|].
    - apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_version Hv)|]. constructor; [reflexivity|]. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_status Hs)|].
      constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_reason Hr)].
    - exact (DowngradeAgree.ser_fields_sp_ok fs None [] true (o ++ rest) eq_refl (chk_put_ok ka r Ok)). }
  eapply Rs_intro; [exact HH|reflexivity| |].
  - apply (RB_framed _ _ _ _ _ _ _ _ _ _ (negb (is_nil_list (field_values s_content_length fs)) || (1 =? 0))); auto; [left; unfold fs; rewrite chk_put_te by exact Ok; discriminate|].
    apply B_chunked; unfold fs; rewrite ?chk_put_te, ?chk_put_cl by exact Ok; try (vm_compute; congruence); [apply Forall_cons; [apply matchb_spec; vm_compute; reflexivity|apply Forall_nil]|exact (out_whole _ _ _ rest Bd)].
  - unfold fs. rewrite chk_put_cl. cbn. destruct (persistent 1 _); [right; auto|left; reflexivity].
Qed.

(** ** Which of the two HAProxy can write *)
(** A field that says chunked stays in the row that HAProxy keeps, and none
    comes in: so what was read with a length is written with one
    ([HapProxy.out_ok]), what was read in chunks in chunks ([chk_ok]). *)
Definition Says_te (fs : list field) : Prop := exists f, In f fs /\ lower (fst f) = s_transfer_encoding.
Lemma index_name s f s' o : index false s f = Some (s', o) -> forall g, In g o -> fst g = fst f.
Proof.
  destruct f as (n, v). unfold index. intros E g I.
  repeat match type of E with
  | context [if ?c then _ else _] => destruct c
  | context [let (_, _) := ?x in _] => destruct x
  | context [match ?x with _ => _ end] => destruct x
  end; try discriminate E; injection E as <- <-; cbn in I; destruct I as [<-|[]] || destruct I; reflexivity.
Qed.
Lemma index_names fs : forall s s' o, index_all false s fs = Some (s', o) -> Says_te o -> Says_te fs.
Proof.
  induction fs as [|f fs IH]; intros s s' o E (g & I & L); cbn [index_all] in E; [injection E as <- <-; destruct I|].
  destruct (index false s f) as [(s1, o1)|] eqn:E1; [|discriminate E]. destruct (index_all false s1 fs) as [(s2, o2)|] eqn:E2; [|discriminate E]. injection E as <- <-. apply in_app_or in I as [I|I].
  - exists f. split; [left; reflexivity|]. rewrite <- (index_name _ _ _ _ E1 g I). exact L.
  - destruct (IH _ _ _ E2 (ex_intro _ g (conj I L))) as (h & X & Y). exists h. split; [right; exact X|exact Y].
Qed.
Lemma other_silent l : forallb O.other_field l = true -> ~ Says_te l.
Proof.
  intros F (g & I & L). rewrite forallb_forall in F. specialize (F g I). unfold O.other_field in F. rewrite L in F. rewrite !andb_true_iff in F. destruct F as ((_ & F) & _). discriminate F.
Qed.
Lemma says_app a b : Says_te (a ++ b) -> Says_te a \/ Says_te b.
Proof. intros (g & I & L). apply in_app_or in I as [I|I]; [left|right]; exists g; auto. Qed.
Lemma len_silent r : O.resp_ok r -> ~ Says_te (O.resp_fields r).
Proof.
  intros [_ _ _ Pr Mi Po] H. unfold O.resp_fields in H.
  apply says_app in H as [H|H]; [exact (other_silent _ Pr H)|]. apply says_app in H as [H|H]; [unfold O.len_field in H; destruct (O.no_body _); destruct H as (g & I & L); cbn in I; [destruct I|destruct I as [<-|[]]; vm_compute in L; discriminate L]|].
  apply says_app in H as [H|H]; [exact (other_silent _ Mi H)|]. apply says_app in H as [H|H]; [destruct H as (g & [<-|[]] & L); vm_compute in L; discriminate L|exact (other_silent _ Po H)].
Qed.
Lemma index_join a b : forall s s1 o1, index_all false s a = Some (s1, o1) -> index_all false s (a ++ b) = match index_all false s1 b with Some (s2, o2) => Some (s2, o1 ++ o2) | None => None end.
Proof.
  induction a as [|f a IH]; intros s s1 o1 E; cbn [index_all app] in *; [injection E as <- <-; destruct (index_all false s b) as [(s2, o2)|]; reflexivity|].
  destruct (index false s f) as [(sa, oa)|]; [|discriminate E]. destruct (index_all false sa a) as [(sb, ob)|] eqn:Ea; [|discriminate E]. injection E as <- <-. rewrite (IH _ _ _ Ea). destruct (index_all false sb b) as [(s2, o2)|]; [rewrite app_assoc|]; reflexivity.
Qed.
Lemma chk_says r s o : O.resp_ok r -> index_all false ix0r (chk_fields r) = Some (s, o) -> Says_te o.
Proof.
  intros [_ _ _ Pr Mi Po] E. unfold chk_fields in E. destruct (split_index _ _ _ _ _ E) as (s1 & o1 & o1' & A1 & B1). destruct (split_index _ _ _ _ _ B1) as (s2 & o2 & o2' & A2 & B2).
  assert (F1 : Clean s1) by (refine (others_clean _ _ _ _ Pr A1 _); repeat split). destruct (te_chunked _ F1) as (s' & X & _).
  assert (G : exists k, o = o1 ++ (n_te, s_chunked) :: k).
  { rewrite (index_join _ _ _ _ _ A1) in E. cbn [app index_all] in E. rewrite X in E. destruct (index_all false s' _) as [(s9, o9)|]; [|discriminate E]. injection E as _ <-. exists o9. reflexivity. }
  destruct G as (k & ->). exists (n_te, s_chunked). split; [apply in_or_app; right; left; reflexivity|vm_compute; reflexivity].
Qed.
Lemma kept_silent l : forallb kept_field l = true -> ~ Says_te l.
Proof. intros F (g & I & L). rewrite forallb_forall in F. destruct (kept_skip g (F g I)) as (_ & N & _). rewrite L in N. discriminate N. Qed.
Lemma out_silent r : out_ok r -> ~ Says_te (rp_fields r).
Proof.
  intros [_ _ _ (a & nm & n & b & E & L & _ & Fa & Fb & _)] H. rewrite E in H. apply says_app in H as [H|H]; [exact (kept_silent _ Fa H)|]. apply says_app in H as [H|H]; [|exact (kept_silent _ Fb H)].
  destruct H as (g & [<-|[]] & X). cbn [fst] in X. rewrite L in X. discriminate X.
Qed.
Lemma chk_loud r : chk_ok r -> Says_te (rp_fields r).
Proof. intros [_ _ _ (a & nm & v & b & E & L & _)]. rewrite E. exists (nm, v). split; [apply in_or_app; right; left; reflexivity|exact L]. Qed.
(** The fields of a response that was read are those of its head. *)
Lemma read_fields q11 m t rest r : reads_final q11 m t rest r -> exists v why x s y, HapResp.prun HapResp.PBefore (t ++ rest) = HapResp.PDone v (rp_code r) why x /\ hap_headers false ix0r x = HapHeaders.HDone s (rp_fields r) y.
Proof.
  intros (H & (v & why & x & P) & Lc). unfold HapResp.hap_resp in H. cbn [HapResp.hap_resp_go] in H. rewrite P in H. destruct (hap_headers false ix0r x) as [s fs x2| |] eqn:Hh; try discriminate H.
  exists v, why, x, s, x2. split; [exact P|]. rewrite Hh. replace (rp_code r <? 200) with false in H by (symmetry; apply Nat.ltb_ge; lia).
  repeat match type of H with
  | context [if ?c then _ else _] => destruct c; try discriminate H
  | context [match HapReq.find_meth m with _ => _ end] => destruct (HapReq.find_meth m); try discriminate H
  | context [match hap_chunked x2 with _ => _ end] => destruct (hap_chunked x2); try discriminate H
  | context [match ix_clen s with _ => _ end] => destruct (ix_clen s); try discriminate H
  end; injection H; intros; subst; congruence.
Qed.
Theorem len_not_chk q11 m r y t rest v : O.resp_ok r -> t ++ rest = O.resp_text m r ++ y -> reads_final q11 m t rest v -> ~ chk_ok v.
Proof.
  intros Ok E R Ck. destruct (read_fields _ _ _ _ _ R) as (v0 & why & x & s & x2 & P & H). pose proof (O.ro_code _ Ok) as Hc.
  assert (Tx : O.resp_text m r ++ y = s_HTTP11 ++ SP :: st_bytes (O.r_code r) ++ SP :: O.r_why r ++ CR :: LF :: (flat_map ser_field_sp (O.resp_fields r) ++ CRLF_b ++ O.resp_body m r ++ y))
    by (unfold O.resp_text, msg_text; change field_line with ser_field_sp; repeat (cbn [app CRLF_b]; repeat rewrite <- app_assoc); reflexivity).
  rewrite E, Tx, (RespText.prun_line (O.r_code r) (O.r_why r) _ ltac:(lia) (O.ro_why _ Ok)) in P. injection P as _ _ _ <-.
  destruct (head_end _ _ _ _ _ (fields_ok r Ok) H) as (_ & Ix). exact (len_silent r Ok (index_names _ _ _ _ Ix (chk_loud v Ck))).
Qed.
Theorem chk_not_out q11 m r o y t rest v : O.resp_ok r -> t ++ rest = ngx_chk r o ++ y -> reads_final q11 m t rest v -> ~ out_ok v.
Proof.
  intros Ok E R Oo. destruct (read_fields _ _ _ _ _ R) as (v0 & why & x & s & x2 & P & H). unfold ngx_chk in E. rewrite <- app_assoc in E. rewrite E in P.
  destruct (chk_head r _ _ _ _ _ _ _ _ Ok P H) as (_ & _ & _ & _ & _ & Ix). exact (out_silent v Oo (chk_says r _ _ Ok Ix)).
Qed.
