(** * ES20 (file ESWitness2): one asynchronous run with its history, at three of its states

    The run of [ESWitness.es_witness] (counter front [s1w], nginx's
    forwarding [fww], the RFC back end on hop 2), now with its history
    ([ESTrace.ARunH]): two front commits, two enqueues, then interleaved
    writes, a front step, deliveries and two back-end reads.

    [es_witness2]:
    - committed, not enqueued ([a_pre], history [hs_pre]): [AsyncIntegrity]
      holds; two hop-1 commits, nothing enqueued, no write event;
    - enqueued, not written ([a_mid], [hs_mid] extends [hs_pre]): both in
      the queue, both [AEnq] events in [atrace], no write event;
    - drained ([a], [hs] extends [hs_mid]): [AsyncIntegrity], hop 2's back
      end has committed both requests, and the trace has the same events
      as the trace of a synchronous run reaching [a] ([es_drained_perm]);
    - but [gtrace hs a] is the trace of no synchronous run: the hop-1
      commit of request 0 is followed by the front commit of request 1,
      not by its own write ([ESSync.kt_immediate]).
    Model witness only; nothing is run against an implementation.

    [es_h2_async_nonvacuous]: the premises of [ESChainAsync.es_h2_async]
    hold on the H2 joint run of SD140, embedded ([ESSync.es_sync_trace]),
    with hop 2's back end having committed two requests. *)
From Stdlib Require Import List Bool Arith Lia Permutation.
From FvHttp Require Import Bytes Grammar Spec ReqFwd CompSpec CompStream CompTrace InstH1 SpFull ChainTrace H2Chain
  H2Run SDObsJoint SDTransRun SDTransMulti SDTransJoint SDTransJointH SDTransH23 SDObsH23 JointRun
  ESAsync ESSim ESWitness ESBlocks ESTrace ESSync.
From FvHttp Require ReqFwdSp.
Import ListNotations.

Local Abbreviation St := (CompTrace.st byte qwrite request).
Local Abbreviation ARunHW G := (ARunH nat 0 stpw (s1w G) fww ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)).
Local Abbreviation ARHSw G := (ARHS nat 0 stpw (s1w G) fww ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)).
Local Abbreviation ARH0w G := (ARH0 nat 0 stpw (s1w G) fww ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)).
Local Abbreviation ACw G := (AC nat stpw (s1w G) fww ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)).
Local Abbreviation AFw G := (AF nat stpw (s1w G) fww ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)).
Local Abbreviation AEw G := (AE nat stpw (s1w G) fww ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)).
Local Abbreviation ADw G := (AD nat stpw (s1w G) fww ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)).
Local Abbreviation ABw G := (AB nat stpw (s1w G) fww ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)).
Local Abbreviation ini := (CompTrace.init byte qwrite request).
Local Abbreviation fwds s := (s_fwd byte qwrite request s).
Local Abbreviation ncmw := (fun n : nat => n).
Local Abbreviation ow := (fun c : nat => c).
Local Abbreviation gtw G := (gtrace nat (s1w G) ncmw ow).
Local Abbreviation atw G := (atrace nat (s1w G) ncmw ow).

Lemma bd_w G hs a : Bd nat (s1w G) ncmw hs a.
Proof. intros Y _. cbn. rewrite length_firstn. lia. Qed.

Lemma nmono_w x x' : stpw x x' -> x <= x'.
Proof. unfold stpw. lia. Qed.

Local Abbreviation AIw G hs a := (es_async_integrity nat 0 stpw (s1w G) fww _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict)
                                   eq_refl ncmw eq_refl nmono_w ow a hs).

Theorem es_witness2 : exists r1 r2 s3 (hs_pre hs_mid hs : list (ast nat * list (obs nat))),
  let G := [r1; r2] in
  let a_pre := AS 2 [] 0 ini in let a_mid := AS 2 [r1; r2] 2 ini in let a := AS 3 [] 2 s3 in
  (* committed, not enqueued *)
  ARunHW G a_pre hs_pre /\ AsyncIntegrity nat (s1w G) fww ncmw ow hs_pre a_pre /\
  lv nat (s1w G) ncmw 1 a_pre = 2 /\ an nat a_pre = 0 /\
  (forall t j i, nth_error (gtw G hs_pre a_pre) t <> Some (GStart 2 j i)) /\
  (* enqueued, not written *)
  ARunHW G a_mid hs_mid /\ (exists ext, hs_mid = hs_pre ++ ext) /\ AsyncIntegrity nat (s1w G) fww ncmw ow hs_mid a_mid /\
  aq nat a_mid = G /\ (exists t t', nth_error (atw G hs_mid a_mid) t = Some (AEnq 0) /\ nth_error (atw G hs_mid a_mid) t' = Some (AEnq 1)) /\
  (forall t j i, nth_error (gtw G hs_mid a_mid) t <> Some (GStart 2 j i)) /\
  (* drained, after interleaving *)
  ARunHW G a hs /\ (exists ext, hs = hs_mid ++ ext) /\ Drained nat (s1w G) a /\ AsyncIntegrity nat (s1w G) fww ncmw ow hs a /\
  length (s_got _ _ _ s3) = 2 /\
  (exists h, ReachH _ (k0 nat 0) (KStep nat stpw (s1w G) fww ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)) (3, s3) h /\
     Permutation (gtw G hs a) (ktrace nat (s1w G) ncmw ow h (3, s3))) /\
  (* not the trace of any synchronous run *)
  ~ Imm (gtw G hs a) /\ (forall h K, gtw G hs a <> ktrace nat (s1w G) ncmw ow h K).
Proof.
  destruct h2_joint_run as (S & s3 & _ & _ & Ok & _ & L1 & F & L3).
  pose proof (part_ok part_h2 (fun _ => eq_refl)) as Hp.
  destruct (s_got _ _ _ (h_s2 S)) as [|r1 [|r2 [|r3 l]]] eqn:EG; cbn in L1; try discriminate L1. clear L1.
  cbn [forallb] in Ok. apply andb_true_iff in Ok as [O1 Ok]. apply andb_true_iff in Ok as [O2 _].
  pose proof (ChainTrace.fwd_of_ok _ true _ _ Hp O1) as Q1. pose proof (ChainTrace.fwd_of_ok _ true _ _ Hp O2) as Q2.
  fold fww in Q1, Q2. fold fww in F. set (G := [r1; r2]) in *.
  set (sa := CompTrace.St byte qwrite request [fww r1] [] false 0 [] 0 false).
  set (d1 := length (wire _ _ _ ReqFwdSp.qw_bytes_sp sa)).
  set (sb := CompTrace.St byte qwrite request [fww r1] [] false d1 [] 0 false).
  set (sc := CompTrace.St byte qwrite request [fww r1; fww r2] [] false d1 [] 0 false).
  set (d2 := length (wire _ _ _ ReqFwdSp.qw_bytes_sp sc)).
  unfold hop2_fin in F. destruct (rd3 (hop2_s1 G fww)) as [s2|] eqn:E1; [|discriminate F].
  assert (Wa : CompTrace.Step _ _ _ ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) ini (EWrite qwrite (fww r1)) sa)
    by (apply (SWrite _ _ _ _ _ _ ini); [exact Q1|reflexivity]).
  assert (Db : CompTrace.Step _ _ _ ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) sa (EDeliver qwrite d1) sb)
    by (apply (SDeliver _ _ _ _ _ _ sa); [apply Nat.le_0_l|apply le_n]).
  assert (Wc : CompTrace.Step _ _ _ ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) sb (EWrite qwrite (fww r2)) sc)
    by (apply (SWrite _ _ _ _ _ _ sb); [exact Q2|reflexivity]).
  assert (Le : d1 <= d2).
  { unfold d1, d2, sa, sc, wire, CompRefine.carrier. cbn [s_fwd s_tail flat_map]. rewrite !app_nil_r, length_app. lia. }
  assert (Dd : CompTrace.Step _ _ _ ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) sc (EDeliver qwrite d2) (hop2_s1 G fww))
    by (apply (SDeliver _ _ _ _ _ _ sc); [exact Le|apply le_n]).
  (* the run with its history *)
  pose proof (ARHSw G _ _ _ _ (ARH0w G) (ACw G 0 1 [] 0 ini r1 eq_refl eq_refl)) as C1.
  pose proof (ARHSw G _ _ _ _ C1 (ACw G 1 2 [] 0 ini r2 eq_refl eq_refl)) as C2.
  set (hs_pre := ([] ++ [(AS 0 [] 0 ini, [OF 0 1])]) ++ [(AS 1 [] 0 ini, [OF 1 2])]) in C2.
  pose proof (ARHSw G _ _ _ _ C2 (AEw G 2 [] 0 ini r1 eq_refl)) as E1'.
  pose proof (ARHSw G _ _ _ _ E1' (AEw G 2 [r1] 1 ini r2 eq_refl)) as E2. cbn [app] in E2.
  set (hs_mid := (hs_pre ++ [(AS 2 [] 0 ini, [])]) ++ [(AS 2 [r1] 1 ini, [])]) in E2.
  pose proof (ARHSw G _ _ _ _ E2 (ADw G _ _ _ _ _ _ Wa)) as A1.
  pose proof (ARHSw G _ _ _ _ A1 (AFw G 2 3 [r2] 2 sa eq_refl eq_refl)) as A2.
  pose proof (ARHSw G _ _ _ _ A2 (ABw G _ _ _ _ _ (EDeliver qwrite d1) I Db)) as A3.
  pose proof (ARHSw G _ _ _ _ A3 (ADw G _ _ _ _ _ _ Wc)) as A4.
  pose proof (ARHSw G _ _ _ _ A4 (ABw G _ _ _ _ _ (EDeliver qwrite d2) I Dd)) as A5.
  pose proof (ARHSw G _ _ _ _ A5 (ABw G _ _ _ _ _ (ERead qwrite) I (rd3_step _ _ E1))) as A6.
  pose proof (ARHSw G _ _ _ _ A6 (ABw G _ _ _ _ _ (ERead qwrite) I (rd3_step _ _ F))) as A7.
  match type of A7 with ARunH _ _ _ _ _ _ _ _ _ ?h => set (hs := h) in A7 end.
  (* the first eight events of every trace extending [hs_pre] *)
  assert (Gpre : gtw G hs_pre (AS 2 [] 0 ini) =
            [GCommit 0 0 0; GStart 1 0 0; GFin 1 0; GCommit 1 0 0; GCommit 0 1 1; GStart 1 1 1; GFin 1 1; GCommit 1 1 1]).
  { unfold hs_pre. rewrite !gtrace_snoc, !sblk_evG. reflexivity. }
  assert (Gmid : gtw G hs_mid (AS 2 [r1; r2] 2 ini) = gtw G hs_pre (AS 2 [] 0 ini)).
  { unfold hs_mid. rewrite !gtrace_snoc, !sblk_evG. cbn. rewrite ?app_nil_r. reflexivity. }
  assert (Gfin : exists R, gtw G hs (AS 3 [] 2 s3) = gtw G hs_pre (AS 2 [] 0 ini) ++ R).
  { unfold hs. rewrite !gtrace_snoc, <- Gmid. rewrite <- !app_assoc. eexists. reflexivity. }
  assert (N34 : nth_error (gtw G hs (AS 3 [] 2 s3)) 3 = Some (GCommit 1 0 0) /\ nth_error (gtw G hs (AS 3 [] 2 s3)) 4 = Some (GCommit 0 1 1)).
  { destruct Gfin as (R & ER). split; [refine (eq_trans (f_equal (fun l => nth_error l 3) ER) _)|refine (eq_trans (f_equal (fun l => nth_error l 4) ER) _)];
      cbv beta; rewrite Gpre; reflexivity. }
  assert (NI : ~ Imm (gtw G hs (AS 3 [] 2 s3))).
  { intros I. pose proof (I 3 0 0 (proj1 N34)) as I4. rewrite (proj2 N34) in I4. discriminate I4. }
  assert (NoW : forall hs0 a0, ARunHW G a0 hs0 -> lv nat (s1w G) ncmw 3 a0 = 0 -> forall t j i, nth_error (gtw G hs0 a0) t <> Some (GStart 2 j i)).
  { intros hs0 a0 H0 L0 t j i E. destruct (AIw G hs0 a0 H0 (bd_w G hs0 a0)) as (_ & _ & _ & _ & Pv & _).
    destruct (Pv t j i E) as (_ & Lj & _). lia. }
  assert (Dr : Drained nat (s1w G) (AS 3 [] 2 s3)) by (split; reflexivity).
  exists r1, r2, s3, hs_pre, hs_mid, hs. cbn zeta.
  split; [exact C2|]. split; [exact (AIw G _ _ C2 (bd_w G _ _))|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact (NoW _ _ C2 eq_refl)|].
  split; [exact E2|]. split; [eexists; unfold hs_mid; rewrite <- app_assoc; reflexivity|].
  split; [exact (AIw G _ _ E2 (bd_w G _ _))|]. split; [reflexivity|].
  split; [exists 8, 9; split; reflexivity|].
  split; [exact (NoW _ _ E2 eq_refl)|].
  split; [exact A7|]. split; [eexists; unfold hs; rewrite <- !app_assoc; reflexivity|]. split; [exact Dr|].
  split; [exact (AIw G _ _ A7 (bd_w G _ _))|]. split; [exact L3|].
  split; [exact (es_drained_perm nat 0 stpw (s1w G) fww ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) eq_refl ncmw ow _ _
                   (spec_full_tr_sp strict) (spec_full_stable strict) eq_refl nmono_w (AS 3 [] 2 s3) hs A7 Dr (fun hs' _ => bd_w G hs' _))|].
  split; [exact NI|]. intros h K E. apply NI. exact (eq_ind_r Imm (kt_immediate _ _ _ _ h K) E).
Qed.

(** The premises of [ESChainAsync.es_h2_async] on the H2 joint run of SD140, embedded. *)
Theorem es_h2_async_nonvacuous :
  let fw := ChainTrace.fwd_of hostv_h2 true part_h2 in
  let Stp := HStep H2State.p_lenient H2State.RServer 100 false hostv_h2 true part_h2 Hpack.p_std ch_ex
               ReqFwdSp.qw_bytes_sp (spec_full_mr strict) in
  exists a hs, ARunH hj (hinit Hpack.p_std) Stp h_s2 fw ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) a hs /\
    rt_ok (h_ws (ax hj a)) /\ Drained hj h_s2 a /\ length (s_got _ _ _ (ab hj a)) = 2 /\
    exists h, gtrace hj h_s2 ncm2 (fun c => nth c (h_cm (ax hj a)) 0) hs a =
              ktrace hj h_s2 ncm2 (fun c => nth c (h_cm (ax hj a)) 0) h (ax hj a, ab hj a).
Proof.
  intros fw Stp. destruct h2_joint_nonvacuous as (K & h & H & Rt & _ & _ & L2 & _).
  destruct (es_sync_trace hj (hinit Hpack.p_std) Stp h_s2 fw ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) (h2_x0 Hpack.p_std)
              ncm2 (fun c => nth c (h_cm (fst K)) 0) K h H) as (hs & Hh & E).
  exists (emb hj h_s2 K), hs. destruct K as (S & s). cbn in *.
  split; [exact Hh|]. split; [exact Rt|]. split; [split; reflexivity|]. split; [exact L2|]. exists h. exact E.
Qed.
