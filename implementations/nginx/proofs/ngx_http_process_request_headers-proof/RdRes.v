(** * The read_request_header postconditions, read by ngx_http_process_request_headers

    [rd_res]: the five postconditions of ngx_http_read_request_header
    (its own contract, [SpecReadHeader]) say, for the caller of CL07b,
    that the trace ends in finalize or close exactly on NGX_ERROR
    ([term_ev]), and otherwise how the request's buffer and flags were
    left ([rd_alive]).  Pure. *)

Require Import VST.floyd.proofauto.
From NginxFV Require SpecReadHeader.
Module V := SpecReadHeader.

(** What recv's contract guarantees of each call, kept in the trace. *)
Definition wf_ev (e : V.ev) : Prop :=
  match e with
  | V.EvRecv _ _ size n out rdy ts =>
      (n = V.NGX_AGAIN \/ n = V.NGX_ERROR \/ 0 <= n) /\ V.flag rdy /\ V.flag ts /\ Zlength out = size
  | _ => True
  end.

(** finalize and close take the request. *)
Definition term_ev (e : V.ev) : bool :=
  match e with V.EvFinalize _ _ _ | V.EvClose _ _ _ => true | _ => false end.

(** The request alive after the call: [c->error], [pos] and the bytes
    before [last] kept, the flags 0 or 1, [[start, end)] still [cap]
    values; and the three cases: bytes were pending (nothing changed),
    NGX_AGAIN ([last] kept), or [res] bytes read after [last]. *)
Record rd_alive (F : V.fx) (q : V.rq) (res : Z) (q' : V.rq) : Prop := {
  ra_err : V.q_err q' = V.q_err q;
  ra_rdy : V.flag (V.q_rdy q');
  ra_ts : V.flag (V.q_ts q');
  ra_pos : V.q_pos q' = V.q_pos q;
  ra_len : Zlength (V.q_cts q') = V.f_cap F;
  ra_pre : sublist 0 (V.q_last q) (V.q_cts q') = sublist 0 (V.q_last q) (V.q_cts q);
  ra_case :
    (V.q_pos q < V.q_last q /\ res = V.q_last q - V.q_pos q /\ q' = q) \/
    (V.q_pos q = V.q_last q /\ res = V.NGX_AGAIN /\ V.q_last q' = V.q_last q) \/
    (V.q_pos q = V.q_last q /\ 1 <= res <= V.f_cap F - V.q_last q /\
     V.q_last q' = V.q_last q + res /\
     exists bs, sublist (V.q_last q) (V.q_last q + res) (V.q_cts q') = map Vubyte bs) }.

Lemma rd_res (F : V.fx) (q : V.rq) (t : Z) (gv : globals) (res : Z) (tr' : list V.ev) (q' : V.rq) :
  V.pre_buffer F q -> V.flag (V.q_err q) -> V.flag (V.q_rdy q) -> V.flag (V.q_ts q) ->
  Forall wf_ev tr' ->
  V.post_pending F q res tr' q' -> V.post_read F q res tr' q' -> V.post_again F t q res tr' q' ->
  V.post_closed F gv q res tr' -> V.post_result res q' ->
  existsb term_ev tr' = (res =? V.NGX_ERROR) /\ (res <> V.NGX_ERROR -> rd_alive F q res q').
Proof.
  intros Hpb Ferr Frdy Fts Wf Ppend Pread Pagain Pclosed Pres.
  destruct q as [err rdy ts act pos last cts].
  unfold V.pre_buffer, V.post_pending, V.post_read, V.post_again, V.post_closed, V.post_result,
    V.again_start, V.rbuf, V.rsize, V.after_recv, V.set_ts in *.
  cbn [V.q_err V.q_rdy V.q_ts V.q_act V.q_pos V.q_last V.q_cts] in *.
  unfold V.NGX_OK, V.NGX_AGAIN, V.NGX_ERROR, V.NGX_LOG_INFO in *.
  destruct Hpb as (Hp & Hl & Hc & Hlen).
  unfold V.flag in Ferr, Frdy, Fts.
  assert (Hsl : Zlength (sublist 0 last cts) = last) by (rewrite Zlength_sublist; lia).
  destruct (Z_lt_le_dec pos last) as [Hlt | Hge].
  { (* bytes pending *)
    destruct (Ppend Hlt) as (Er & Et & Eq). subst tr' q'.
    split; [simpl; symmetry; apply Z.eqb_neq; lia|].
    intros _. constructor; cbn [V.q_err V.q_rdy V.q_ts V.q_pos V.q_last V.q_cts];
      unfold V.flag; auto. }
  assert (Heq : pos = last) by lia. clear Hge.
  destruct Frdy as [R0 | R1].
  { (* rev not ready: no recv *)
    specialize (Pagain Heq [] (V.RQ err rdy ts act pos last cts) tr'
                  (or_introl (conj R0 (conj eq_refl eq_refl))) eq_refl).
    destruct Pagain as (rc & Erest & Eres & Eq').
    cbn [V.q_ts V.q_err V.q_rdy V.q_act V.q_pos V.q_last V.q_cts] in *.
    split.
    { rewrite Erest, !existsb_app. rewrite Eres.
      destruct (ts =? 0), (rc =? 0); reflexivity. }
    intros Hne. destruct (Z.eq_dec rc 0) as [Hok | Hok];
      [|rewrite (proj2 (Z.eqb_neq rc 0) Hok) in Eres; contradiction].
    rewrite (Eq' Hok). rewrite Hok in Eres. simpl in Eres.
    constructor; cbn [V.q_err V.q_rdy V.q_ts V.q_pos V.q_last V.q_cts]; unfold V.flag; auto. }
  (* rev ready: recv is called *)
  destruct (Pread Heq R1) as (n & out & rdy' & ts' & rest & Etr & Hpos). subst tr'.
  inversion Wf as [|? ? Wh Wr]. destruct Wh as (Hn & Fr' & Ft' & Hout).
  assert (Hcts' : Zlength (sublist 0 last cts ++ out) = V.f_cap F)
    by (rewrite Zlength_app, Hsl, Hout; lia).
  assert (Hpre' : sublist 0 last (sublist 0 last cts ++ out) = sublist 0 last cts)
    by (rewrite sublist_app1 by lia; rewrite sublist_sublist00 by lia; reflexivity).
  destruct (Z_lt_le_dec 0 n) as [Npos | Nle].
  { (* n bytes read *)
    destruct (Hpos Npos) as (Er & Erest & Hcap & Eq' & Hsub & Hbs). subst res q'.
    rewrite Erest in *.
    split; [simpl; symmetry; apply Z.eqb_neq; lia|].
    intros _. constructor; cbn [V.q_err V.q_rdy V.q_ts V.q_pos V.q_last V.q_cts] in *; unfold V.flag in *; auto.
    right; right. split; [lia|]. split; [lia|]. split; [reflexivity|]. exact Hbs. }
  destruct Hn as [nA | Hn'].
  { (* NGX_AGAIN *)
    unfold V.NGX_AGAIN in nA. subst n.
    specialize (Pagain Heq [V.EvRecv (V.f_c F) (offset_val last (V.f_st F)) (V.f_cap F - last) (-2) out rdy' ts']
                  (V.RQ err rdy' ts' act pos last (sublist 0 last cts ++ out)) rest).
    destruct Pagain as (rc & Erest & Eres & Eq').
    { right. split; [exact R1|]. exists out, rdy', ts'. split; reflexivity. }
    { reflexivity. }
    cbn [V.q_ts V.q_err V.q_rdy V.q_act V.q_pos V.q_last V.q_cts] in *.
    split.
    { simpl. rewrite Erest, !existsb_app. rewrite Eres.
      destruct (ts' =? 0), (rc =? 0); reflexivity. }
    intros Hne. destruct (Z.eq_dec rc 0) as [Hok | Hok];
      [|rewrite (proj2 (Z.eqb_neq rc 0) Hok) in Eres; contradiction].
    rewrite (Eq' Hok). rewrite Hok in Eres. simpl in Eres.
    constructor; cbn [V.q_err V.q_rdy V.q_ts V.q_pos V.q_last V.q_cts]; unfold V.flag in *; auto. }
  (* 0 or NGX_ERROR: closed *)
  unfold V.NGX_ERROR in Hn'.
  assert (Hc0 : n = 0 \/ n = -1) by lia.
  destruct (Pclosed Heq R1 n out rdy' ts' rest eq_refl Hc0) as (Er & Erest).
  subst res. split.
  - simpl. rewrite Erest, existsb_app. simpl. rewrite Bool.orb_true_r. reflexivity.
  - intros Hne; contradiction.
Qed.
