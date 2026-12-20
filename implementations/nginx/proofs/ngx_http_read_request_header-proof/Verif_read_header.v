(** * VST proof: ngx_http_read_request_header (nginx-1.31.10). *)
Require Import VST.floyd.proofauto.
From NginxFV Require Import ngx_http_read_request_header SpecReadHeader ReadHeaderLemmas.

(** [last - pos] within one object. *)
Lemma sub_ptr_off {cs : compspecs} st cap a b :
  field_compatible (tarray tuchar cap) [] st ->
  0 <= b <= a -> a <= cap -> cap <= Int64.max_signed ->
  force_val (sem_binary_operation' Osub (tptr tuchar) (tptr tuchar)
               (offset_val a st) (offset_val b st)) = Vlong (Int64.repr (a - b)).
Proof.
intros FC ? ? ?. destruct st; try (destruct FC; contradiction).
unfold sem_binary_operation'. simpl.
unfold sem_sub_pp. rewrite peq_true. simpl.
destruct FC as (_ & _ & Hsz & _). simpl in Hsz. rewrite Z.max_r in Hsz by lia.
pose proof (Ptrofs.unsigned_range i).
assert (Ptrofs.sub (Ptrofs.add i (Ptrofs.repr a)) (Ptrofs.add i (Ptrofs.repr b)) = Ptrofs.repr (a - b)) as E.
{ unfold Ptrofs.sub, Ptrofs.add. apply Ptrofs.eqm_samerepr.
  eapply Ptrofs.eqm_trans; [apply Ptrofs.eqm_sub; apply Ptrofs.eqm_sym; apply Ptrofs.eqm_unsigned_repr|].
  replace (Ptrofs.unsigned i + Ptrofs.unsigned (Ptrofs.repr a) - (Ptrofs.unsigned i + Ptrofs.unsigned (Ptrofs.repr b))) with (Ptrofs.unsigned (Ptrofs.repr a) - Ptrofs.unsigned (Ptrofs.repr b)) by lia.
  apply Ptrofs.eqm_sub; apply Ptrofs.eqm_sym; apply Ptrofs.eqm_unsigned_repr. }
rewrite E. unfold Ptrofs.divs.
assert (Ptrofs.max_signed = Int64.max_signed) as MS by reflexivity.
rewrite (Ptrofs.signed_repr (a - b)) by (unfold Ptrofs.min_signed; rewrite MS; rep_lia).
change (Ptrofs.signed (Ptrofs.repr 1)) with 1. rewrite Z.quot_1_r.
unfold Vptrofs. simpl. f_equal.
unfold Ptrofs.to_int64. rewrite Ptrofs.unsigned_repr by (unfold Ptrofs.max_unsigned; rep_lia).
reflexivity.
Qed.

Lemma sub_pp_off {cs : compspecs} st cap a b :
  field_compatible (tarray tuchar cap) [] st ->
  0 <= b <= a -> a <= cap -> cap <= Int64.max_signed ->
  force_val (sem_sub_pp tuchar (offset_val a st) (offset_val b st)) = Vlong (Int64.repr (a - b)).
Proof.
intros. rewrite <- (sub_ptr_off st cap a b) by auto.
destruct st; try (destruct H; contradiction). reflexivity.
Qed.

Ltac sameblk st :=
  let Hptr := fresh in
  assert_PROP (isptr st) as Hptr by entailer!;
  entailer!; destruct st; try contradiction;
  try apply prop_right; simpl; unfold sameblock;
  match goal with |- context [peq ?b ?b] => destruct (peq b b); simpl; [exact I | congruence] end.

Lemma add_ptr_off {cs : compspecs} st l n : isptr st ->
  force_val (sem_add_ptr_long tuchar (offset_val l st) (Vlong (Int64.repr n))) =
  offset_val (l + n) st.
Proof.
intros. destruct st; try contradiction. simpl. f_equal.
rewrite Ptrofs.add_assoc. f_equal.
change (Ptrofs.repr 1) with Ptrofs.one. rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
unfold Ptrofs.of_int64. rewrite Ptrofs.add_unsigned.
apply Ptrofs.eqm_samerepr.
apply Ptrofs.eqm_add; [apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr|].
eapply Ptrofs.eqm_trans; [apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr|].
unfold Ptrofs.eqm. change Ptrofs.modulus with Int64.modulus.
apply Int64.eqm_sym, Int64.eqm_unsigned_repr.
Qed.

Ltac kill64 :=
  match goal with H : Int64.repr _ = Int64.zero |- _ =>
    apply (f_equal Int64.signed) in H;
    rewrite ?Int64.signed_repr in H by (unfold NGX_ERROR in *; rep_lia);
    change (Int64.signed Int64.zero) with 0 in H; unfold NGX_ERROR in *; lia end.

Ltac forward_if_t3 v :=
  match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?R))) _ _ =>
    forward_if (PROPx P (LOCALx (temp _t'3 v :: Q) (SEPx R))) end.

Section Proof.
Variable rec : list ev -> mpred.

Lemma body_ngx_http_read_request_header :
  semax_body Vprog (Gprog rec) f_ngx_http_read_request_header
             (ngx_http_read_request_header_spec rec).
Proof.
start_function.
match goal with H : Znth ci confs = cscf |- _ => rename H into Hcscf end.
match goal with H : pre_buffer _ _ |- _ =>
  unfold pre_buffer in H; destruct H as (Hp & Hl & Hcap & Hlen) end.
unfold req_at, conn_at, ev_at, log_at. Intros.
forward. forward.
forward. forward. forward. forward.
assert_PROP (field_compatible (tarray tuchar (f_cap F)) [] (f_st F)) as FC by entailer!.
forward.
{ entailer!. destruct FC as [Hptr _]. destruct (f_st F); try contradiction.
  apply prop_right. simpl. unfold sameblock. destruct (peq b b); [exact I | congruence]. }
rewrite (sub_ptr_off (f_st F) (f_cap F)) by (auto; lia).
forward_if.
{ (* pos < last: post-pending *)
  forward.
  match goal with H : Int64.signed (Int64.repr 0) < _ |- _ =>
    rewrite !Int64.signed_repr in H by rep_lia end.
  Exists (q_last q - q_pos q) (@nil ev) q.
  rewrite app_nil_r.
  replace (q_last q - q_pos q =? NGX_ERROR) with false
    by (symmetry; apply Z.eqb_neq; unfold NGX_ERROR; lia).
  pose proof (path_pending F t gv q ltac:(lia)) as (?&?&?&?&?).
  unfold req_at, conn_at, ev_at, log_at.
  entailer!. apply func_ptr'_emp. }
match goal with H : Int64.signed (Int64.repr 0) >= _ |- _ =>
  rewrite !Int64.signed_repr in H by rep_lia end.
assert (Hpl : q_pos q = q_last q) by lia.
forward.
forward_if (EX n : Z, EX pre : list ev, EX q1 : rq,
  PROP (step1 F q n pre q1)
  LOCAL (temp _n (Vlong (Int64.repr n)); temp _rev (f_rev F); temp _c (f_c F);
         gvars gv; temp _r (f_r F))
  SEP (rec (tr ++ pre); req_at sh F q1; func_ptr' (recv_spec rec) (f_fp F);
       dat shs t_mod (Vlong (Int64.repr ci)) (gv _ngx_http_core_module);
       dat shs (tarray (tptr tvoid) (Zlength confs)) confs (f_sc F);
       cscf_at shs t cscf;
       cstring shs msg_closed (gv _ngx_rrh_fmt_closed))).
{ (* rev->ready: recv *)
  assert (Hr1 : q_rdy q = 1).
  { destruct H1 as [E|E]; auto. rewrite E in *. contradiction. }
  forward. forward. forward. forward. forward. forward. forward.
  rewrite (split2_data_at_Tarray_tuchar sh (f_cap F) (q_last q)) by lia.
  assert (FA : field_address0 (Tarray tuchar (f_cap F) noattr) [ArraySubsc (q_last q)] (f_st F)
               = offset_val (q_last q) (f_st F)).
  { rewrite field_address0_offset by auto with field_compatible. simpl. f_equal. lia. }
  rewrite FA.
  change (Tarray tuchar (q_last q) noattr) with (tarray tuchar (q_last q)).
  change (Tarray tuchar (f_cap F - q_last q) noattr) with (tarray tuchar (f_cap F - q_last q)).
  forward_call (sh, f_c F, f_rev F, f_fp F, f_lg F, q_err q, q_rdy q, q_ts q, f_lvl F, q_act q,
                offset_val (q_last q) (f_st F), f_cap F - q_last q,
                sublist (q_last q) (f_cap F) (q_cts q), tr).
  { sameblk (f_st F). }
  { entailer!. rewrite (sub_pp_off (f_st F) (f_cap F)) by (auto; lia). reflexivity. }
  { unfold conn_at, ev_at. cancel. }
  { rewrite Zlength_sublist by lia. lia. }
  Intros vret. destruct vret as [[[n out] rdy'] ts']. simpl fst in *; simpl snd in *.
  forward.
  Exists n [EvRecv (f_c F) (rbuf F q) (rsize F q) n out rdy' ts'] (after_recv q out rdy' ts').
  unfold req_at, after_recv, conn_at, ev_at, log_at.
  cbn [q_err q_rdy q_ts q_act q_pos q_last q_cts].
  rewrite (split2_data_at_Tarray_tuchar sh (f_cap F) (q_last q)
             (sublist 0 (q_last q) (q_cts q) ++ out))
    by (rewrite ?Zlength_app, ?Zlength_sublist; lia).
  rewrite FA.
  rewrite sublist0_app1, sublist_app2 by (rewrite ?Zlength_sublist; lia).
  rewrite Zlength_sublist by lia.
  rewrite sublist_sublist00 by lia.
  replace (q_last q - (q_last q - 0)) with 0 by lia.
  replace (f_cap F - (q_last q - 0)) with (f_cap F - q_last q) by lia.
  rewrite (sublist_same 0 (f_cap F - q_last q) out) by lia.
  entailer!.
  right. split; auto. exists out, rdy', ts'. unfold rbuf, rsize. auto 10. }
{ (* rev not ready *)
  forward.
  assert (Hr0 : q_rdy q = 0).
  { destruct H1 as [E|E]; auto. rewrite E in *. discriminate. }
  Exists NGX_AGAIN (@nil ev) q.
  rewrite app_nil_r.
  unfold req_at, conn_at, ev_at, log_at.
  entailer!.
  left. auto. }
Intros n pre q1.
match goal with H : step1 _ _ _ _ _ |- _ => rename H into Hs1 end.
assert (Hq1 : q_pos q1 = q_pos q /\ q_last q1 = q_last q /\ flag (q_ts q1) /\ flag (q_rdy q1)
              /\ q_err q1 = q_err q /\ q_act q1 = q_act q).
{ match goal with H : step1 _ _ _ _ _ |- _ =>
    destruct H as [(_ & _ & _ & ->) | (_ & out & rdy & ts & _ & -> & _ & _ & _ & ? & ?)] end;
  simpl; auto 10. }
destruct Hq1 as (Hq1p & Hq1l & Hq1ts & Hq1r & Hq1e & Hq1a).
unfold req_at, conn_at, ev_at, log_at. Intros.
pose proof (step1_range F q n pre q1 Hs1 ltac:(unfold rsize; lia)) as Hnr.
forward_if.
{ (* NGX_AGAIN *)
  assert (Hn : n = NGX_AGAIN).
  { match goal with H : Int64.eq _ _ = true |- _ =>
      apply Int64.same_if_eq in H; apply (f_equal Int64.signed) in H;
      rewrite !Int64.signed_repr in H by rep_lia; exact H end. }
  subst n.
  forward.
  forward_if (PROP ()
    LOCAL (temp _rev (f_rev F); temp _c (f_c F); gvars gv; temp _r (f_r F))
    SEP (rec (tr ++ pre ++ (if q_ts q1 =? 0 then [EvAddTimer (f_rev F) t] else []));
         req_at sh F (set_ts 1 q1); func_ptr' (recv_spec rec) (f_fp F);
         dat shs t_mod (Vlong (Int64.repr ci)) (gv _ngx_http_core_module);
         dat shs (tarray (tptr tvoid) (Zlength confs)) confs (f_sc F);
         cscf_at shs t cscf;
         cstring shs msg_closed (gv _ngx_rrh_fmt_closed))).
  { (* timer not set *)
    assert (Hts0 : q_ts q1 = 0).
    { destruct Hq1ts as [E|E]; auto. rewrite E in *. discriminate. }
    forward. forward. forward.
    { rewrite <- Hcscf. unfold cscf_at. entailer!. }
    rewrite <- Hcscf. unfold cscf_at. forward.
    forward_call (sh, f_rev F, q_rdy q1, q_ts q1, t, tr ++ pre).
    { unfold ev_at. cancel. }
    rewrite Hts0, Z.eqb_refl.
    unfold req_at, set_ts, conn_at, ev_at, log_at.
    cbn [q_err q_rdy q_ts q_act q_pos q_last q_cts].
    rewrite <- app_assoc, <- Hcscf. unfold cscf_at. entailer!. }
  { (* timer set *)
    assert (Hts1 : q_ts q1 = 1).
    { destruct Hq1ts as [E|E]; auto; rewrite E in *;
      first [discriminate | contradiction |
             (exfalso; match goal with H : _ <> _ |- _ => apply H; reflexivity end)]. }
    forward.
    rewrite Hts1. change (1 =? 0) with false. rewrite app_nil_r.
    unfold req_at, set_ts, conn_at, ev_at, log_at.
    cbn [q_err q_rdy q_ts q_act q_pos q_last q_cts].
    rewrite <- ?Hcscf. entailer!. }
  unfold req_at at 1, ev_at. Intros.
  cbn [q_rdy q_ts set_ts].
  forward_call (sh, f_rev F, q_rdy q1, 1, 0,
                tr ++ pre ++ (if q_ts q1 =? 0 then [EvAddTimer (f_rev F) t] else [])).
  { unfold ev_at. cancel. }
  Intros rc.
  forward_if.
  { (* arming failed: close *)
    assert (Hrc : (rc =? NGX_OK) = false).
    { apply Z.eqb_neq. intro E. subst rc.
      match goal with H : Int64.repr _ <> Int64.repr _ |- _ => apply H; reflexivity end. }
    forward_call (sh, F, set_ts 1 q1, 500,
                  (tr ++ pre ++ (if q_ts q1 =? 0 then [EvAddTimer (f_rev F) t] else [])) ++
                  [EvHandleRead (f_rev F) 0 rc]).
    { unfold req_at, ev_at. cbn [q_err q_rdy q_ts q_act q_pos q_last q_cts set_ts]. cancel. }
    forward.
    Exists NGX_ERROR
      (pre ++ (if q_ts q1 =? 0 then [EvAddTimer (f_rev F) t] else []) ++
       [EvHandleRead (f_rev F) 0 rc] ++
       (if rc =? NGX_OK then [] else [EvClose F 500 (set_ts 1 q1)])) q.
    pose proof (path_again F t gv q pre q1 rc NGX_ERROR q Hpl Hs1 Hq1ts) as P.
    rewrite Hrc in P. specialize (P eq_refl ltac:(intro; subst; discriminate)).
    destruct P as (?&?&?&?&?).
    rewrite Hrc, Z.eqb_refl. rewrite <- !app_assoc.
    entailer!. apply func_ptr'_emp. }
  { (* armed: NGX_AGAIN *)
    assert (Hrc : rc = NGX_OK).
    { match goal with H : Int64.repr _ = Int64.zero |- _ =>
        apply (f_equal Int64.signed) in H; change Int64.zero with (Int64.repr 0) in H; rewrite !Int64.signed_repr in H by rep_lia;
        exact H end. }
    subst rc.
    forward.
    Exists NGX_AGAIN
      (pre ++ (if q_ts q1 =? 0 then [EvAddTimer (f_rev F) t] else []) ++
       [EvHandleRead (f_rev F) 0 NGX_OK] ++
       (if NGX_OK =? NGX_OK then [] else [EvClose F 500 (set_ts 1 q1)])) (set_ts 1 q1).
    pose proof (path_again F t gv q pre q1 NGX_OK NGX_AGAIN (set_ts 1 q1) Hpl Hs1 Hq1ts
                  eq_refl (fun _ => eq_refl)) as (?&?&?&?&?).
    change (NGX_OK =? NGX_OK) with true. change (NGX_AGAIN =? NGX_ERROR) with false.
    rewrite app_nil_r. rewrite <- !app_assoc.
    unfold req_at, ev_at. cbn [q_err q_rdy q_ts q_act q_pos q_last q_cts set_ts].
    entailer!. apply func_ptr'_emp. }
  }
(* not NGX_AGAIN: recv was called *)
assert (Hn2 : n <> NGX_AGAIN).
{ intro E; subst n. match goal with H : Int64.repr _ <> Int64.repr _ |- _ => apply H; reflexivity end. }
pose proof Hs1 as Hs1'.
destruct Hs1' as [(Hr0 & E & _) | (Hr1 & out & rdy & ts & Hpre & Hq1 & Hrange & Hzl & Hbs & Hfr & Hft)];
  [contradiction|].
assert (Hcase : n = 0 \/ n = NGX_ERROR \/ 0 < n) by (unfold NGX_AGAIN, NGX_ERROR in *; lia).
subst pre q1.
destruct Hcase as [Hn0 | [Hn1 | Hpos]].
- (* 0: closed *)
  subst n.
  forward_if (PROP ()
    LOCAL (temp _n (Vlong (Int64.repr 0)); temp _rev (f_rev F); temp _c (f_c F);
           gvars gv; temp _r (f_r F))
    SEP (rec (tr ++ [EvRecv (f_c F) (rbuf F q) (rsize F q) 0 out rdy ts] ++ (if (NGX_LOG_INFO <=? f_lvl F)
                            then [EvLog NGX_LOG_INFO (f_lg F) 0 (gv _ngx_rrh_fmt_closed)] else []));
         req_at sh F (after_recv q out rdy ts); func_ptr' (recv_spec rec) (f_fp F);
         dat shs t_mod (Vlong (Int64.repr ci)) (gv _ngx_http_core_module);
         dat shs (tarray (tptr tvoid) (Zlength confs)) confs (f_sc F);
         cscf_at shs t cscf;
         cstring shs msg_closed (gv _ngx_rrh_fmt_closed))).
  { forward. forward. forward_if.
    { forward.
      forward_call (sh, shs, NGX_LOG_INFO, f_lg F, f_lvl F, q_act q, 0,
                    gv _ngx_rrh_fmt_closed, msg_closed, tr ++ [EvRecv (f_c F) (rbuf F q) (rsize F q) 0 out rdy ts]).
      match goal with H : Int64.unsigned (Int64.repr (f_lvl F)) >= _ |- _ =>
        rewrite !Int64.unsigned_repr in H by rep_lia end.
      replace (NGX_LOG_INFO <=? f_lvl F) with true
        by (symmetry; apply Z.leb_le; unfold NGX_LOG_INFO; lia).
      rewrite <- app_assoc. unfold req_at, after_recv, conn_at, ev_at, log_at.
      cbn [q_err q_rdy q_ts q_act q_pos q_last q_cts]. entailer!. }
    { forward.
      match goal with H : Int64.unsigned (Int64.repr (f_lvl F)) < _ |- _ =>
        rewrite !Int64.unsigned_repr in H by rep_lia end.
      replace (NGX_LOG_INFO <=? f_lvl F) with false
        by (symmetry; apply Z.leb_gt; unfold NGX_LOG_INFO; lia).
      rewrite app_nil_r. unfold req_at, after_recv, conn_at, ev_at, log_at.
      cbn [q_err q_rdy q_ts q_act q_pos q_last q_cts]. entailer!. } }
  { exfalso. match goal with H : Int64.repr 0 <> _ |- _ => apply H; reflexivity end. }
  unfold req_at, after_recv, conn_at, ev_at, log_at.
  cbn [q_err q_rdy q_ts q_act q_pos q_last q_cts]. Intros.
  forward_if_t3 (Vint Int.one).
  { forward. entailer!. }
  { exfalso. match goal with H : Int64.repr 0 <> _ |- _ => apply H; reflexivity end. }
  forward_if.
  2: { exfalso. discriminate. }
  forward. forward. forward.
  forward_call (sh, F, RQ 1 rdy ts (gv _ngx_rrh_action) (q_pos q) (q_last q)
                          (sublist 0 (q_last q) (q_cts q) ++ out), 400,
                tr ++ [EvRecv (f_c F) (rbuf F q) (rsize F q) 0 out rdy ts] ++ (if (NGX_LOG_INFO <=? f_lvl F)
                              then [EvLog NGX_LOG_INFO (f_lg F) 0 (gv _ngx_rrh_fmt_closed)] else [])).
  { unfold req_at, conn_at, ev_at, log_at.
    cbn [q_err q_rdy q_ts q_act q_pos q_last q_cts]. cancel. }
  forward.
  Exists NGX_ERROR
    ([EvRecv (f_c F) (rbuf F q) (rsize F q) 0 out rdy ts] ++ (if (NGX_LOG_INFO <=? f_lvl F)
             then [EvLog NGX_LOG_INFO (f_lg F) 0 (gv _ngx_rrh_fmt_closed)] else []) ++
     [EvFinalize F 400 (RQ 1 rdy ts (gv _ngx_rrh_action) (q_pos q) (q_last q)
                          (sublist 0 (q_last q) (q_cts q) ++ out))]) q.
  pose proof (path_closed F t gv q [EvRecv (f_c F) (rbuf F q) (rsize F q) 0 out rdy ts] (after_recv q out rdy ts) 0
                (if (NGX_LOG_INFO <=? f_lvl F)
                 then [EvLog NGX_LOG_INFO (f_lg F) 0 (gv _ngx_rrh_fmt_closed)] else []) Hpl Hs1 (or_introl eq_refl)
                out rdy ts eq_refl eq_refl eq_refl) as (?&?&?&?&?).
  rewrite Z.eqb_refl. rewrite <- !app_assoc.
  entailer!. apply func_ptr'_emp.
- (* NGX_ERROR: closed *)
  subst n. unfold after_recv. cbn [q_err q_rdy q_ts q_act q_pos q_last q_cts].
  match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?R))) _ _ =>
    forward_if (PROPx P (LOCALx Q (SEPx R))) end.
  { exfalso. kill64. }
  { forward. entailer!. }
  forward_if_t3 (Vint Int.one).
  { exfalso. kill64. }
  { forward. entailer!. }
  forward_if.
  2: { exfalso. discriminate. }
  forward. forward. forward.
  forward_call (sh, F, RQ 1 rdy ts (gv _ngx_rrh_action) (q_pos q) (q_last q)
                          (sublist 0 (q_last q) (q_cts q) ++ out), 400, tr ++ [EvRecv (f_c F) (rbuf F q) (rsize F q) NGX_ERROR out rdy ts]).
  { unfold req_at, conn_at, ev_at, log_at.
    cbn [q_err q_rdy q_ts q_act q_pos q_last q_cts]. cancel. }
  forward.
  Exists NGX_ERROR
    ([EvRecv (f_c F) (rbuf F q) (rsize F q) NGX_ERROR out rdy ts] ++ [] ++
     [EvFinalize F 400 (RQ 1 rdy ts (gv _ngx_rrh_action) (q_pos q) (q_last q)
                          (sublist 0 (q_last q) (q_cts q) ++ out))]) q.
  pose proof (path_closed F t gv q [EvRecv (f_c F) (rbuf F q) (rsize F q) NGX_ERROR out rdy ts] (after_recv q out rdy ts) NGX_ERROR [] Hpl Hs1
                (or_intror eq_refl) out rdy ts eq_refl eq_refl eq_refl) as (?&?&?&?&?).
  rewrite Z.eqb_refl. rewrite app_nil_l, <- !app_assoc.
  entailer!. apply func_ptr'_emp.
- (* n > 0: read *)
  unfold after_recv. cbn [q_err q_rdy q_ts q_act q_pos q_last q_cts].
  match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?R))) _ _ =>
    forward_if (PROPx P (LOCALx Q (SEPx R))) end.
  { exfalso. kill64. }
  { forward. entailer!. }
  forward_if_t3 (Vint Int.zero).
  { exfalso. kill64. }
  { forward. entailer!. unfold Int64.cmp. rewrite Int64.eq_false; [reflexivity|].
    intro E. apply (f_equal Int64.signed) in E.
    rewrite !Int64.signed_repr in E by rep_lia. lia. }
  forward_if.
  { exfalso. match goal with H : Int.repr 0 <> Int.zero |- _ => apply H; reflexivity end. }
  forward. forward. forward. forward.
  rewrite add_ptr_off by (destruct FC; auto).
  forward.
  Exists n [EvRecv (f_c F) (rbuf F q) (rsize F q) n out rdy ts]
    (RQ (q_err q) rdy ts (q_act q) (q_pos q) (q_last q + n)
        (sublist 0 (q_last q) (q_cts q) ++ out)).
  pose proof (path_read F t gv q _ (after_recv q out rdy ts) n Hpl Hs1 Hpos out rdy ts
                eq_refl eq_refl Hlen Hl (proj1 Hp)) as (?&?&?&?&?).
  replace (n =? NGX_ERROR) with false by (symmetry; apply Z.eqb_neq; unfold NGX_ERROR; lia).
  unfold req_at, conn_at, ev_at, log_at.
  cbn [q_err q_rdy q_ts q_act q_pos q_last q_cts].
  entailer!. apply func_ptr'_emp.
Qed.
End Proof.

Print Assumptions body_ngx_http_read_request_header.
