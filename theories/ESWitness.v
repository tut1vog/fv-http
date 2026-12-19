(** * ES09 (file ESWitness): an asynchronous run, computed on real readers

    The front system is a counter [n] whose hop 1 has committed the first
    [n] requests of [G] ([s1w]); [G] is the two requests the nginx H2
    chain of [H2Run] commits on its HTTP/1.1 connection ([JointRun]).
    The intermediary forwards with nginx's [ChainTrace.fwd_of]; hop 2 is
    read by the RFC back end ([spec_full_mr strict]) as in
    [SDTransJointH.h2_joint_nonvacuous].

    [es_witness], one run, step by step:
    - two front commits, nothing queued yet: the queue is empty but the
      state is not drained, and the synchronous invariant
      [W = map fwd C] of [kinv] fails ([fwds = []], two commits);
    - two consecutive enqueues: the queue holds both requests, hop 2 has
      nothing; every synchronous state related to it by [SimR] has a
      front strictly behind ([fst K <> ax a]);
    - interleaving: write the first, a front step, a delivery, write the
      second, a delivery, then two reads by the RFC back end;
    - at the end the queue is drained, hop 2's back end has committed
      both forwarded requests, and [ESSim.es_drained] applies.
    Model witness only; nothing is run against an implementation. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec ReqFwd CompSpec CompStream CompTrace InstH1 SpFull ChainTrace H2Chain
  H2Run SDObsJoint SDTransRun SDTransJoint SDTransJointH JointRun ESAsync ESSim.
From FvHttp Require ReqFwdSp.
Import ListNotations.

Definition s1w (G : list request) (n : nat) : CompTrace.st byte qwrite request :=
  CompTrace.St _ _ _ [] [] false 0 (firstn n G) 0 false.
Definition stpw (n m : nat) : Prop := m = S n.
Definition fww : request -> qwrite := ChainTrace.fwd_of hostv_h2 true part_h2.

Local Abbreviation St := (CompTrace.st byte qwrite request).
Local Abbreviation ARunW G := (ARun nat 0 stpw (s1w G) fww ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)).
Local Abbreviation SimRW G := (SimR nat stpw (s1w G)).
Local Abbreviation ARSw G := (ARS nat 0 stpw (s1w G) fww ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)).
Local Abbreviation AR0w G := (AR0 nat 0 stpw (s1w G) fww ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)).
Local Abbreviation ACw G := (AC nat stpw (s1w G) fww ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)).
Local Abbreviation AFw G := (AF nat stpw (s1w G) fww ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)).
Local Abbreviation AEw G := (AE nat stpw (s1w G) fww ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)).
Local Abbreviation ADw G := (AD nat stpw (s1w G) fww ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)).
Local Abbreviation ABw G := (AB nat stpw (s1w G) fww ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)).
Local Abbreviation ini := (CompTrace.init byte qwrite request).
Local Abbreviation fwds s := (s_fwd byte qwrite request s).

Theorem es_witness : exists r1 r2 s3 t_pre t_mid u d1 d2,
  let G := [r1; r2] in
  (* two commits, nothing enqueued: empty queue, not drained, [kinv] fails *)
  ARunW G (AS 2 [] 0 ini) t_pre /\ ~ Drained nat (s1w G) (AS 2 [] 0 ini) /\
  fwds ini <> map fww (s_got _ _ _ (s1w G 2)) /\
  (* two consecutive enqueues: both pending, hop 2 empty, the synchronous front strictly behind *)
  ARunW G (AS 2 [r1; r2] 2 ini) t_mid /\ t_mid = t_pre /\
  fwds ini <> map fww (s_got _ _ _ (s1w G 2)) /\
  (forall K, SimRW G (AS 2 [r1; r2] 2 ini) K -> fst K <> 2) /\
  (* interleaved writes, front step, deliveries, two reads; drained at the end *)
  u = [OH (EWrite qwrite (fww r1)); OF 2 3; OH (EDeliver qwrite d1); OH (EWrite qwrite (fww r2));
       OH (EDeliver qwrite d2); OH (ERead qwrite); OH (ERead qwrite)] /\
  ARunW G (AS 3 [] 2 s3) (t_mid ++ u) /\ Drained nat (s1w G) (AS 3 [] 2 s3) /\
  fwds s3 = [fww r1; fww r2] /\ length (s_got _ _ _ s3) = 2 /\
  exists tk, KRun nat 0 stpw (s1w G) fww ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) (3, s3) tk /\
    hevs nat tk = hevs nat (t_mid ++ u) /\ fsteps nat tk = fsteps nat (t_mid ++ u).
Proof.
  destruct h2_joint_run as (S & s3 & _ & _ & Ok & _ & L1 & F & L3).
  pose proof (part_ok part_h2 (fun _ => eq_refl)) as Hp.
  destruct (s_got _ _ _ (h_s2 S)) as [|r1 [|r2 [|r3 l]]] eqn:EG; cbn in L1; try discriminate L1. clear L1.
  cbn [forallb] in Ok. apply andb_true_iff in Ok as [O1 Ok]. apply andb_true_iff in Ok as [O2 _].
  pose proof (ChainTrace.fwd_of_ok _ true _ _ Hp O1) as Q1. pose proof (ChainTrace.fwd_of_ok _ true _ _ Hp O2) as Q2.
  fold fww in Q1, Q2. fold fww in F. set (G := [r1; r2]) in *.
  (* the states of hop 2 *)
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
  (* the asynchronous run *)
  assert (C1 : ARunW G (AS 1 [] 0 ini) ([] ++ [OF 0 1]))
    by exact (ARSw G _ _ _ _ (AR0w G) (ACw G 0 1 [] 0 ini r1 eq_refl eq_refl)).
  assert (C2 : ARunW G (AS 2 [] 0 ini) (([] ++ [OF 0 1]) ++ [OF 1 2]))
    by exact (ARSw G _ _ _ _ C1 (ACw G 1 2 [] 0 ini r2 eq_refl eq_refl)).
  set (t_pre := ([] ++ [OF 0 1]) ++ [OF 1 2]) in C2.
  assert (E1' : ARunW G (AS 2 [r1] 1 ini) (t_pre ++ [])) by exact (ARSw G _ _ _ _ C2 (AEw G 2 [] 0 ini r1 eq_refl)).
  assert (E2 : ARunW G (AS 2 [r1; r2] 2 ini) ((t_pre ++ []) ++ [])) by exact (ARSw G _ _ _ _ E1' (AEw G 2 [r1] 1 ini r2 eq_refl)).
  rewrite !app_nil_r in E2.
  set (u := [OH (EWrite qwrite (fww r1)); OF 2 3; OH (EDeliver qwrite d1); OH (EWrite qwrite (fww r2));
             OH (EDeliver qwrite d2); OH (ERead qwrite); OH (ERead qwrite)]).
  assert (Fin : ARunW G (AS 3 [] 2 s3) (t_pre ++ u)).
  { assert (A1 := ARSw G _ _ _ _ E2 (ADw G _ _ _ _ _ _ Wa)).
    assert (A2 := ARSw G _ _ _ _ A1 (AFw G 2 3 [r2] 2 sa eq_refl eq_refl)).
    assert (A3 := ARSw G _ _ _ _ A2 (ABw G _ _ _ _ _ (EDeliver qwrite d1) I Db)).
    assert (A4 := ARSw G _ _ _ _ A3 (ADw G _ _ _ _ _ _ Wc)).
    assert (A5 := ARSw G _ _ _ _ A4 (ABw G _ _ _ _ _ (EDeliver qwrite d2) I Dd)).
    assert (A6 := ARSw G _ _ _ _ A5 (ABw G _ _ _ _ _ (ERead qwrite) I (rd3_step _ _ E1))).
    assert (A7 := ARSw G _ _ _ _ A6 (ABw G _ _ _ _ _ (ERead qwrite) I (rd3_step _ _ F))).
    rewrite <- !app_assoc in A7. exact A7. }
  assert (Dr : Drained nat (s1w G) (AS 3 [] 2 s3)) by (split; reflexivity).
  assert (Fs3 : fwds s3 = [fww r1; fww r2]).
  { unfold rd3 in E1, F. cbn [hop2_s1 s_bclosed] in E1.
    match type of E1 with context [spec_full_mr strict ?x] => destruct (spec_full_mr strict x) as [q1 rr1 c1| |] end;
      try discriminate E1.
    injection E1 as <-. cbn [s_bclosed] in F. destruct c1; [discriminate F|].
    match type of F with context [spec_full_mr strict ?x] => destruct (spec_full_mr strict x) end; try discriminate F.
    injection F as <-. reflexivity. }
  exists r1, r2, s3, t_pre, t_pre, u, d1, d2. cbn zeta.
  assert (Nk : fwds ini <> map fww (s_got _ _ _ (s1w G 2))) by discriminate.
  split; [exact C2|]. split; [intros (_ & N); discriminate N|]. split; [exact Nk|].
  split; [exact E2|]. split; [reflexivity|]. split; [exact Nk|].
  split.
  { intros (y & s) (_ & _ & Gy) Ey. cbn in Ey, Gy. subst y. discriminate Gy. }
  split; [reflexivity|]. split; [exact Fin|]. split; [exact Dr|]. split; [exact Fs3|]. split; [exact L3|].
  exact (es_drained nat 0 stpw (s1w G) fww _ _ _ eq_refl _ _ Fin Dr).
Qed.
