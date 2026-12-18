(** * SD121-SD122 (file SDTransRun): the translation theorems on a run alone

    SD121 (SD-R50).  [SDTransH23.h2_h1_translation] and
    [h3_h1_translation] take, next to the run [h], a record [t] of the
    back end ([SDMsg.Exec]).  Here [t] is no premise: the run gives it
    ([h2_exec_of_run], [h3_exec_of_run], through [H2Chain.hreach_reach2],
    [H3Chain.j3reach_reach2] and [SDMsg.reach_exec]), and hop B is the
    same for every record ([h2B_indep], [h3B_indep]).
    [h2_translation_run], [h3_translation_run]: from [ReachH] and
    [rt_ok] alone, [TransSource], [TransInj], [E2EOrigin],
    [E2EExclusive], [SemFull] and [LifeSafe].

    SD122.  The premises are met by a run with two requests:
    [h2_translation_nonvacuous] on the run of [H2Run.chain_h2_witness],
    [h3_translation_nonvacuous] on the run of [H3Run.chain_h3_witness],
    with the RFC back end [spec_full_mr strict], its message end
    [me_sp] ([me_sp_faithful]) and no empty write ([qw_bytes_sp_ne]).
    On both runs hop A has 2 commits, hop B 2 writes and 2 reader
    messages. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstH1 SDGenericH1 SDGenericH2 SDGenericH2T
  NgxH2Pair H2Chain H3Chain SDMsg SDGeneric SDGenericH3 SDObsJoint SDObsInst SDObsH23 SDTrans SDTransChain SDTransH23 H2Run H3Run.
From FvHttp Require ReqFwdSp H2State Hpack H3Msg Qpack QpackH3.
Import ListNotations.

(** ** SD121 *)
Section H2R.
  Variables (p : H2State.sprofile) (r : H2State.role) (limit : nat) (early : bool).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes) (hp : Hpack.hprofile) (ch : nat -> bool).
  Hypothesis Hhost : H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true.
  Hypothesis Hpart : forall b, concat (part b) = b.
  Variables (wb : qwrite -> bytes) (mr2 : mreader request byte).
  Hypotheses (Hf2 : faithful_tr wb qw_full_ws req_sim qw_ok_ws_rt mr2) (Hs2 : accept_stable mr2).
  Variable me : list byte -> nat.
  Hypothesis Hmf : MsgFaithful byte qwrite request wb qw_ok_ws_rt mr2 me.
  Hypothesis Hne : forall w, qw_ok_ws_rt w -> wb w <> [].

  Local Abbreviation Stp := (HStep p r limit early hostv buffering part hp ch wb mr2).

  Theorem h2_exec_of_run S h : ReachH _ (hinit hp) Stp S h -> rt_ok (h_ws S) ->
    exists t, Exec byte qwrite request wb qw_ok_ws_rt mr2 (h_s2 S :: t).
  Proof.
    intros H Rt. apply reach_exec, (hreach_reach2 p r limit early hostv buffering part hp ch Hhost Hpart wb mr2 S); [|exact Rt].
    apply h2_joint_iff. eauto.
  Qed.

  Theorem h2_translation_run S h : ReachH _ (hinit hp) Stp S h -> rt_ok (h_ws S) ->
    let A := h2A hp S (ghost _ (hinit hp) hl _ hk h S) in let src := srcw (h_ws S) in
    exists t, Exec byte qwrite request wb qw_ok_ws_rt mr2 (h_s2 S :: t) /\
      (forall t', Exec byte qwrite request wb qw_ok_ws_rt mr2 (h_s2 S :: t') -> h2B wb me S t' = h2B wb me S t) /\
      let B := h2B wb me S t in
      TransSource A B src /\ TransInj B src /\ E2EOrigin A B src /\ E2EExclusive B src /\
      SemFull _ _ _ B src (ca2 S) (cb2 S) (Rel2 hostv) /\ LifeSafe (ctrace _ ncm2 ngot2 h S).
  Proof.
    intros H Rt A src. destruct (h2_exec_of_run S h H Rt) as (t & X). exists t. split; [exact X|].
    split; [intros t' X'; exact (h2B_indep wb mr2 Hf2 Hs2 me Hmf S t' t X' X)|].
    destruct (h2_h1_translation p r limit early hostv buffering part hp ch Hhost Hpart wb mr2 Hf2 Hs2 me Hmf Hne S h t H Rt X)
      as (_ & _ & TS & TI & EO & _ & EX & _ & SF & _ & LS & _).
    cbn zeta. auto 10.
  Qed.
End H2R.

Section H3R.
  Variables (lim : nat) (early : bool) (reject : nat -> bool) (mp : H2Msg.mprofile).
  Variables (qpf : Qpack.qprofile) (sget : nat -> option field) (promised : nat).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Hypothesis Hhost : H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true.
  Hypothesis Hpart : forall b, concat (part b) = b.
  Variables (wb : qwrite -> bytes) (mr2 : mreader request byte) (t0 : Qpack.dqtable).
  Hypotheses (Hf2 : faithful_tr wb qw_full_ws req_sim qw_ok_ws_rt mr2) (Hs2 : accept_stable mr2).
  Variable me : list byte -> nat.
  Hypothesis Hmf : MsgFaithful byte qwrite request wb qw_ok_ws_rt mr2 me.
  Hypothesis Hne : forall w, qw_ok_ws_rt w -> wb w <> [].

  Local Abbreviation Stp3 := (J3TS lim early reject mp qpf sget promised hostv buffering part wb mr2).

  Theorem h3_exec_of_run X h : ReachH _ (g3init t0) Stp3 X h -> rt_ok (gw X) ->
    exists t, Exec byte qwrite request wb qw_ok_ws_rt mr2 (gs2 X :: t).
  Proof.
    intros H Rt. apply reach_exec.
    apply (j3reach_reach2 lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 Hhost Hpart); [|exact Rt].
    apply h3_joint_iff. eauto.
  Qed.

  Theorem h3_translation_run X h : ReachH _ (g3init t0) Stp3 X h -> rt_ok (gw X) ->
    let A := h3A X in let src := srcw (gw X) in
    exists t, Exec byte qwrite request wb qw_ok_ws_rt mr2 (gs2 X :: t) /\
      (forall t', Exec byte qwrite request wb qw_ok_ws_rt mr2 (gs2 X :: t') -> h3B wb me X t' = h3B wb me X t) /\
      let B := h3B wb me X t in
      TransSource A B src /\ TransInj B src /\ E2EOrigin A B src /\ E2EExclusive B src /\
      SemFull _ _ _ B src (ca3 X) (cb3 X) (Rel3 reject hostv) /\ LifeSafe (ctrace _ ncm3 ngot3 h X).
  Proof.
    intros H Rt A src. destruct (h3_exec_of_run X h H Rt) as (t & Xe). exists t. split; [exact Xe|].
    split; [intros t' X'; exact (h3B_indep wb mr2 Hf2 Hs2 me Hmf X t' t X' Xe)|].
    destruct (h3_h1_translation lim early reject mp qpf sget promised hostv buffering part Hhost Hpart wb mr2 t0 Hf2 Hs2 me Hmf Hne X h t H Rt Xe)
      as (_ & _ & TS & TI & EO & _ & EX & _ & SF & _ & LS & _).
    cbn zeta. auto 10.
  Qed.
End H3R.

(** ** SD122: the back end of the witnesses meets every premise *)
Definition me_sp (x : bytes) : nat :=
  match spec_full_mr strict x with MAcc _ r _ => length x - length r | _ => 0 end.

Lemma me_sp_faithful : MsgFaithful byte qwrite request ReqFwdSp.qw_bytes_sp qw_ok_ws_rt (spec_full_mr strict) me_sp.
Proof.
  intros w y q r c Pw E. destruct (spec_full_exact_ws_sp strict) as [_ Hf].
  destruct (Hf w y q r c Pw E) as [_ ->]. unfold me_sp. rewrite E, length_app. lia.
Qed.

Lemma qw_bytes_sp_ne w : qw_ok_ws_rt w -> ReqFwdSp.qw_bytes_sp w <> [].
Proof.
  intros _ E. apply (f_equal (@length _)) in E. unfold ReqFwdSp.qw_bytes_sp, ReqFwdSp.qser_sp in E.
  rewrite length_app in E. cbn [length] in E. lia.
Qed.

Lemma part_ok (part : bytes -> list bytes) : (forall d, part d = [d]) -> forall b, concat (part b) = b.
Proof. intros E b. rewrite E. apply app_nil_r. Qed.

Theorem h2_translation_nonvacuous :
  let Stp := HStep H2State.p_lenient H2State.RServer 100 false hostv_h2 true part_h2 Hpack.p_std ch_ex
               ReqFwdSp.qw_bytes_sp (spec_full_mr strict) in
  exists S h t, ReachH _ (hinit Hpack.p_std) Stp S h /\ rt_ok (h_ws S) /\
    Exec byte qwrite request ReqFwdSp.qw_bytes_sp qw_ok_ws_rt (spec_full_mr strict) (h_s2 S :: t) /\
    let A := h2A Hpack.p_std S (ghost _ (hinit Hpack.p_std) hl _ hk h S) in
    let B := h2B ReqFwdSp.qw_bytes_sp me_sp S t in let src := srcw (h_ws S) in
    length (hr A) = 2 /\ length (hw B) = 2 /\ length (hr B) = 2 /\
    TransSource A B src /\ TransInj B src /\ E2EOrigin A B src /\ E2EExclusive B src /\
    SemFull _ _ _ B src (ca2 S) (cb2 S) (Rel2 hostv_h2) /\ LifeSafe (ctrace _ ncm2 ngot2 h S).
Proof.
  intros Stp. destruct chain_h2_witness as (S & HR & O & _ & Rt).
  apply h2_joint_iff in HR as (h & H).
  pose proof (part_ok part_h2 (fun _ => eq_refl)) as Hp.
  destruct (h2_exec_of_run _ _ _ _ _ _ _ _ _ hostv_h2_ok Hp _ _ S h H Rt)
    as (t & X).
  exists S, h, t. split; [exact H|]. split; [exact Rt|]. split; [exact X|].
  intros A B src.
  destruct (h2_h1_translation _ _ _ _ _ _ _ _ _ hostv_h2_ok Hp _ _ (spec_full_tr_ws_sp strict) (spec_full_stable strict) me_sp
              me_sp_faithful qw_bytes_sp_ne S h t H Rt X)
    as (_ & _ & TS & TI & EO & _ & EX & _ & SF & _ & LS & _).
  assert (HR : HRex S) by (apply h2_joint_iff; eauto).
  unfold hobserve in O. injection O as _ Ecm Lw Lg _ Elog.
  apply (f_equal (@length _)) in Elog. rewrite length_map in Elog. cbn in Elog.
  destruct (h2_joint _ _ _ _ _ _ _ _ _ _ _ S h H) as (K & _).
  destruct (hreach_timed _ _ _ _ _ _ _ _ _ _ _ S _ K) as (Lk & _).
  destruct (hreach_h2f _ _ _ _ _ _ _ _ _ _ _ S HR) as (_ & Ef & _).
  destruct (exec_facts _ _ _ _ _ _ _ _ _ (spec_full_tr_ws_sp strict) (spec_full_stable strict) me_sp me_sp_faithful _ _ X)
    as (Lm & _ & _).
  split; [unfold A, h2A, h2_r; cbn [hr]; rewrite length_map, length_combine, Ecm, Lk, Elog; reflexivity|].
  split; [unfold B, h2B, h1hop; cbn [hw]; rewrite length_h1_w, length_ends_q, Ef, Lw; reflexivity|].
  split; [unfold B, h2B, h1hop; cbn [hr]; rewrite length_h1_r, Lm, Lg; reflexivity|].
  auto 10.
Qed.

Theorem h3_translation_nonvacuous :
  let Stp3 := J3TS 100 false reject3 H3Msg.p_h3 Qpack.q_impatient sget3 1 hostv3 true part3 ReqFwdSp.qw_bytes_sp
                (spec_full_mr strict) in
  exists X h t, ReachH _ (g3init QpackH3.ex_t0) Stp3 X h /\ rt_ok (gw X) /\
    Exec byte qwrite request ReqFwdSp.qw_bytes_sp qw_ok_ws_rt (spec_full_mr strict) (gs2 X :: t) /\
    let A := h3A X in let B := h3B ReqFwdSp.qw_bytes_sp me_sp X t in let src := srcw (gw X) in
    length (hr A) = 2 /\ length (hw B) = 2 /\ length (hr B) = 2 /\
    TransSource A B src /\ TransInj B src /\ E2EOrigin A B src /\ E2EExclusive B src /\
    SemFull _ _ _ B src (ca3 X) (cb3 X) (Rel3 reject3 hostv3) /\ LifeSafe (ctrace _ ncm3 ngot3 h X).
Proof.
  intros Stp3. destruct chain_h3_witness as (S & HR & O & Rt).
  pose proof HR as HR'. apply h3_joint_iff in HR' as (X & h & <- & H).
  pose proof (part_ok part3 (fun _ => eq_refl)) as Hp.
  destruct (h3_exec_of_run _ _ _ _ _ _ _ _ _ _ hostv3_ok Hp _ _ _ X h H Rt) as (t & Xe).
  exists X, h, t. split; [exact H|]. split; [exact Rt|]. split; [exact Xe|].
  intros A B src.
  destruct (h3_h1_translation _ _ _ _ _ _ _ _ _ _ hostv3_ok Hp _ _ _ (spec_full_tr_ws_sp strict) (spec_full_stable strict) me_sp
              me_sp_faithful qw_bytes_sp_ne X h t H Rt Xe)
    as (_ & _ & TS & TI & EO & _ & EX & _ & SF & _ & LS & _).
  unfold j3observe in O. injection O as _ _ Ecm Lw Lg _.
  destruct (h3_joint _ _ _ _ _ _ _ _ _ _ _ _ _ X h H) as (K & _).
  destruct (j3t_alltags _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K) as (_ & Llt & _).
  destruct (g3_front_facts _ _ _ _ _ _ _ _ _ _ _ _ _ X HR) as (Ef & Em & _).
  apply (f_equal (@length _)) in Em. rewrite length_map in Em.
  destruct (exec_facts _ _ _ _ _ _ _ _ _ (spec_full_tr_ws_sp strict) (spec_full_stable strict) me_sp me_sp_faithful _ _ Xe)
    as (Lm & _ & _).
  split; [unfold A, h3A, h3_r; cbn [hr]; rewrite length_map, length_combine, Ecm, Llt; unfold glog in Em; rewrite Ecm in Em; cbn in Em; rewrite Em; reflexivity|].
  split; [unfold B, h3B, h1hop; cbn [hw]; rewrite length_h1_w, length_ends_q; rewrite Ef; unfold gw; rewrite Lw; reflexivity|].
  split; [unfold B, h3B, h1hop; cbn [hr]; rewrite length_h1_r, Lm; exact Lg|].
  auto 10.
Qed.
