(** * IV1054, third part (file DeltaChunkHead): the header section that HAProxy writes for
      a chunked request

    [HapEmit] has no chunked message in its domain, and [HapOutput] has the
    field lines of all others.  Here are those of a chunked one, read from the
    code (HAProxy 3.5.0, src/mux_h1.c, [h1_make_headers] and [h1_make_eoh]);
    that the C code writes them is not proved:

    - [outs]: each line as in [HapOutput.out1], but the first
      Transfer-Encoding becomes "chunked" and later ones are left out, and
      Content-Length is left out ([H1_MF_CLEN] is not set when the start line
      says chunked);
    - [chunk_lines]: then the Connection line of HAProxy's own, and then
      Transfer-Encoding if it was not there.

    [chunk_headed]: this is a header section as DeltaChunkMsg asks for, of a
    request with the method, the target and the Host of the one that was read.
    So [chunk_message]: what is written is one request with one end, and none
    before it, for each reader that follows the grammar.

    Premises, of the record that HAProxy holds: the lines are field lines,
    and [HapOutput.Sound], as for the messages with a length.  Outside: HTTP
    version 1.0, CONNECT, an upgrade.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser FwdSer ReqFwd ReqFwdSp HSSend HFOctets HapReqLine HapHeaders HapReq HapFull HapFwd.
From FvHttp Require DowngradeAgree.
From HapFV Require Import HapOct HapState HapDemux.
From FvHapBridge Require Import HapHtx HapEmit.
From IVLife Require Import HapOutput.
From IVDelta Require Import DeltaChunkOut DeltaChunkMsg.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Definition te_line : field := (s_transfer_encoding, s_chunked).
Fixpoint outs (b : bool) (hs : list field) : list field * bool := match hs with
  | [] => ([], b)
  | f :: hs => if bytes_eqb (fst f) s_transfer_encoding then (let (l, b') := outs true hs in (if b then l else te_line :: l, b'))
      else let (l, b') := outs b hs in (if bytes_eqb (fst f) s_content_length then l else out1 f ++ l, b') end.
Definition chunk_lines (p : phi) (r : hrec) : list field :=
  let hs := d_hdrs_out r in fst (outs false hs) ++ own_conn p hs ++ (if snd (outs false hs) then [] else [te_line]).
Definition chunk_head (p : phi) (r : hrec) : bytes :=
  hl_m (hr_line r) ++ SP :: hl_u (hr_line r) ++ SP :: s_HTTP11 ++ CRLF_b ++ flat_map ser_field_sp (chunk_lines p r) ++ CRLF_b.

Lemma outs_ok hs : forall b, forallb xfield_ok hs = true -> forallb xfield_ok (fst (outs b hs)) = true.
Proof.
  induction hs as [|f hs IH]; intros b H; [reflexivity|]. cbn [forallb] in H. apply andb_true_iff in H as (Hf & H). cbn [outs]. destruct (bytes_eqb (fst f) s_transfer_encoding).
  - specialize (IH true H). destruct (outs true hs) as [l b']. destruct b; exact IH.
  - specialize (IH b H). destruct (outs b hs) as [l b']. cbn [fst] in *. destruct (bytes_eqb _ s_content_length); [exact IH|]. rewrite forallb_app, (out1_ok f Hf). exact IH.
Qed.
Definition Low (hs : list field) : Prop := Forall (fun f : field => lower (fst f) = fst f) hs.
(** Once chunked, whatever stood there. *)
Lemma outs_te hs : Low hs -> forall b, field_values s_transfer_encoding (fst (outs b hs)) = if b then [] else if snd (outs b hs) then [s_chunked] else [].
Proof.
  induction 1 as [|f hs Lf L IH]; intros b; [destruct b; reflexivity|]. cbn [outs]. destruct (bytes_eqb (fst f) s_transfer_encoding) eqn:E.
  - specialize (IH true). assert (B : snd (outs true hs) = true) by (clear; induction hs as [|g hs IH]; [reflexivity|]; cbn [outs]; destruct (bytes_eqb (fst g) s_transfer_encoding); destruct (outs true hs); exact IH).
    destruct (outs true hs) as [l b']. cbn [fst snd] in *. subst b'. destruct b; [exact IH|]. change (te_line :: l) with ([te_line] ++ l). rewrite fv_app, IH. reflexivity.
  - specialize (IH b). destruct (outs b hs) as [l b']. cbn [fst snd] in *. destruct (bytes_eqb (fst f) s_content_length); [exact IH|]. rewrite fv_app, IH.
    pose proof (fv_out1_te [f] (Forall_cons _ Lf (Forall_nil _))) as O. cbn [flat_map] in O. rewrite app_nil_r in O. rewrite O. reflexivity.
Qed.
Lemma outs_cl hs : Low hs -> forall b, field_values s_content_length (fst (outs b hs)) = [].
Proof.
  induction 1 as [|f hs Lf L IH]; intros b; [reflexivity|]. cbn [outs]. destruct (bytes_eqb (fst f) s_transfer_encoding) eqn:E.
  - specialize (IH true). destruct (outs true hs) as [l b']. destruct b; exact IH.
  - specialize (IH b). destruct (outs b hs) as [l b']. cbn [fst] in *. destruct (bytes_eqb (fst f) s_content_length) eqn:C; [exact IH|]. rewrite fv_app, IH, app_nil_r.
    pose proof (fv_out1 s_content_length [f] ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) (Forall_cons _ Lf (Forall_nil _))) as O. cbn [flat_map] in O. rewrite app_nil_r in O. rewrite O.
    unfold field_values. cbn [filter]. rewrite Lf, C. reflexivity.
Qed.
(** Any other name but Connection and TE keeps its values. *)
Lemma outs_keeps n hs : n <> s_transfer_encoding -> n <> s_connection -> n <> s_te -> n <> s_content_length -> Low hs -> forall b, field_values n (fst (outs b hs)) = field_values n hs.
Proof.
  intros N1 N2 N3 N4. induction 1 as [|f hs Lf L IH]; intros b; [reflexivity|]. change (f :: hs) with ([f] ++ hs) at 2. rewrite fv_app. cbn [outs]. destruct (bytes_eqb (fst f) s_transfer_encoding) eqn:E.
  - specialize (IH true). destruct (outs true hs) as [l b']. cbn [fst] in *. apply bytes_eqb_eq in E. assert (Z : field_values n [f] = []) by (unfold field_values; cbn [filter]; rewrite Lf, E, (eqb_no _ _ (not_eq_sym N1)); reflexivity).
    rewrite Z. destruct b; [exact IH|]. change (te_line :: l) with ([te_line] ++ l). rewrite fv_app, IH. unfold field_values at 1. cbn [filter te_line fst]. change (lower s_transfer_encoding) with s_transfer_encoding. rewrite (eqb_no _ _ (not_eq_sym N1)). reflexivity.
  - specialize (IH b). destruct (outs b hs) as [l b']. cbn [fst] in *. destruct (bytes_eqb (fst f) s_content_length) eqn:C.
    + apply bytes_eqb_eq in C. unfold field_values at 2. cbn [filter]. rewrite Lf, C, (eqb_no _ _ (not_eq_sym N4)). exact IH.
    + rewrite fv_app, IH. f_equal. pose proof (fv_out1 n [f] N1 N2 N3 (Forall_cons _ Lf (Forall_nil _))) as O. cbn [flat_map] in O. rewrite app_nil_r in O. exact O.
Qed.

Lemma low_out r : Low (d_hdrs_out r). Proof. exact (lower_all _). Qed.
Section HEAD.
Variables (p : phi) (r : hrec).
Hypotheses (Gl : forallb xfield_ok (hr_hdrs r) = true) (S : Sound r) (Nc : hl_m (hr_line r) <> s_CONNECT).
Lemma lines_ok : forallb xfield_ok (chunk_lines p r) = true.
Proof.
  unfold chunk_lines. rewrite !forallb_app. apply andb_true_iff. split; [exact (outs_ok _ _ (lower_ok _ (post_ok (hr_flags r) _ Gl)))|]. apply andb_true_iff. split; [unfold own_conn; destruct (_ && _); reflexivity|destruct (snd _); reflexivity].
Qed.
Lemma lines_te : field_values s_transfer_encoding (chunk_lines p r) = [s_chunked].
Proof.
  unfold chunk_lines. rewrite !fv_app, (outs_te _ (low_out r)). assert (O : field_values s_transfer_encoding (own_conn p (d_hdrs_out r)) = []) by (unfold own_conn; destruct (_ && _); reflexivity). rewrite O. destruct (snd _); reflexivity.
Qed.
Lemma lines_cl : field_values s_content_length (chunk_lines p r) = [].
Proof.
  unfold chunk_lines. rewrite !fv_app, (outs_cl _ (low_out r)). unfold own_conn. destruct (_ && _), (snd _); reflexivity.
Qed.
Lemma lines_host : field_values s_host (chunk_lines p r) = field_values s_host (hr_hdrs r).
Proof.
  unfold chunk_lines. rewrite !fv_app, (outs_keeps s_host _ ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) (low_out r)), (d_keeps r s_host ltac:(discriminate) ltac:(discriminate)).
  unfold own_conn. destruct (_ && _), (snd _); apply app_nil_r.
Qed.
Lemma host_same : host_ok 1 (map trimf (chunk_lines p r)) = true.
Proof. destruct S as [_ _ _ H]. unfold host_ok in *. rewrite fv_trimf, lines_host, <- fv_trimf. exact H. Qed.
Theorem chunk_headed : Headed (chunk_head p r) (hl_m (hr_line r)) (hl_u (hr_line r)) (map trimf (chunk_lines p r)).
Proof.
  pose proof lines_ok as Lk. pose proof host_same as Ho. destruct S as [Sm St Sf _].
  assert (Es : map trimf (sp_values (chunk_lines p r)) = map trimf (chunk_lines p r)) by (unfold sp_values; rewrite map_map; reflexivity).
  assert (F : forallb xfield_ok (sp_values (chunk_lines p r)) = true).
  { rewrite forallb_forall in *. intros f Hf. unfold sp_values in Hf. apply in_map_iff in Hf as (g & <- & Hg). specialize (Lk g Hg). unfold xfield_ok in *. cbn [fst snd]. apply andb_true_iff in Lk as [H1 H2]. apply andb_true_iff. split; [exact H1|]. apply matchb_spec, DowngradeAgree.flr_sp, matchb_spec. exact H2. }
  constructor; [|exact Sf|exact Ho|exact (conn_noctl_trim _ Lk)|exact Nc|rewrite fv_trimf, lines_te; reflexivity|rewrite fv_trimf, lines_cl; reflexivity].
  intros z. rewrite <- Es. assert (X : xser_ok (hl_m (hr_line r)) (hl_u (hr_line r)) (sp_values (chunk_lines p r)) = true).
  { unfold xser_ok. rewrite Es, Sm, St, Sf, Ho, F. destruct (bytes_eqb _ s_CONNECT) eqn:E; [apply bytes_eqb_eq in E; destruct (Nc E)|reflexivity]. }
  pose proof (rs_head _ _ _ z X) as H. unfold chunk_head.
  assert (Q : flat_map ser_field_sp (chunk_lines p r) = flat_map ser_field (sp_values (chunk_lines p r))) by (unfold sp_values; rewrite flat_map_concat_map, flat_map_concat_map, map_map; reflexivity).
  rewrite Q. clear -H. repeat (rewrite <- ?app_assoc in *; cbn [app CRLF_b] in * ). exact H.
Qed.
Theorem chunk_message o d t s : crun XSize o d t s ->
  (s = XDone -> ReqOctets strict (chunk_head p r ++ o) (mkRequest (hl_m (hr_line r)) (hl_u (hr_line r)) (1, 1) (map trimf (chunk_lines p r)) d (map trimf t)) true) /\
  (s <> XDone -> forall q v w a c, chunk_head p r ++ o = v ++ w -> ~ ReqOctets q v a c).
Proof.
  intros R. split; [intros ->; exact (req_whole _ _ _ _ chunk_headed _ _ _ R)|]. intros N q v w a c E. exact (no_req_before _ _ _ _ chunk_headed q _ _ _ _ _ _ _ _ R N E).
Qed.
End HEAD.
