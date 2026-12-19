(** * ES64, ES66, ES69-ES70 (file ESObsWitness): what each level of observation allows

    On the toy carrier of [ESRetryWitness2] (request [1; 2; 3], reader
    [mr_ok] under its contract):
    - ES64 ([h_unobservable]): two runs whose whole observation histories
      at [O2] are equal, both at a state where a retry may be decided;
      in one the first attempt was committed before its back end closed,
      in the other it was not.  [SafeRetry] allows the retry in the
      second only.  Their histories at [O3] differ.
    - ES66, impossibility ([no_exact_below_o3]): at every level up to
      [O2] no policy on observation histories decides exactly what
      [SafeRetry] decides.  Possibility at [O3]: [ESObs.es_o3_exact].
    - ES69 ([o1_o2_strict], [o2_o3_strict]): a history where the
      knowledge policy allows the retry at [O2] but not at [O1] nor
      [O0] (the back end closed before the request was delivered whole:
      the close is evidence only at [O2]); a history where it allows the
      retry at [O3] but not at [O2] (the back end closed after a whole
      delivery: only a commit confirmation tells).  With
      [ESObs.ks_mono], the allowed sets grow with the level, strictly
      from [O1] to [O2] and from [O2] to [O3].
    - ES65, ES70 ([i_kd_run]): a run with a retry authorized by the
      computable policy [KD O2] on its observation history; it commits
      once, by [ESObs.es_obs_logical].
    Model witnesses only; nothing is run against an implementation. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace ESClose ESRetry ESRetryConc ESRetryWitness2 ESObs.
Import ListNotations.

Local Abbreviation BV := (list nat).
Local Abbreviation ZRunT := (ZRun nat BV BV nat wid Preq mr_ok fwdt).
Local Abbreviation OH lv h z := (ohist nat BV BV nat wid lv h z).
Local Abbreviation KST lv := (KS nat BV BV nat wid Preq mr_ok fwdt lv).
Local Abbreviation SafeT z l := (rp_allow SafeRetry (ra _ _ (abs nat BV BV nat wid z)) l).
Local Abbreviation IdleT z := (Idle nat BV BV (za nat BV BV nat z)).
Local Abbreviation znT z := (zn nat BV BV nat z).

Ltac idle_tac := let x := fresh in let Ix := fresh in
  intros x Ix; cbn in Ix; repeat (destruct Ix as [<-|Ix]; [reflexivity|]); destruct Ix.
Ltac safe_no := let S := fresh in intros S; cbn in S; specialize (S _ (or_introl eq_refl) eq_refl); discriminate S.
Ltac safe_yes := let a := fresh in let Ia := fresh in let El := fresh in
  intros a Ia El; cbn in Ia; repeat (destruct Ia as [<-|Ia]; [reflexivity|]); destruct Ia.

(** ** ES64 *)
Theorem h_unobservable : exists z h z' h', ZRunT z h /\ ZRunT z' h' /\
  OH O2 h z = OH O2 h' z' /\ OH O3 h z <> OH O3 h' z' /\
  IdleT z /\ IdleT z' /\ 0 < znT z /\ 0 < znT z' /\ ~ SafeT z 0 /\ SafeT z' 0.
Proof.
  pose proof (ZR0 nat BV BV nat wid Preq mr_ok fwdt) as R.
  zfront R 0. zfirst R. zwrite R 0. zdeliver R 0 3. zcommit R 0 req. zbclose R 0. zend R 0.
  pose proof (ZR0 nat BV BV nat wid Preq mr_ok fwdt) as R'.
  zfront R' 0. zfirst R'. zwrite R' 0. zdeliver R' 0 3. zbclose R' 0. zend R' 0.
  do 4 eexists. split; [exact R|]. split; [exact R'|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; discriminate|]. split; [idle_tac|]. split; [idle_tac|].
  split; [cbn; lia|]. split; [cbn; lia|]. split; [safe_no|safe_yes].
Qed.

(** ** ES66: no exact policy below [O3] *)
Theorem no_exact_below_o3 lv : lle lv O2 ->
  ~ exists Pol : list oev -> nat -> Prop, forall z h l, ZRunT z h -> IdleT z -> l < znT z ->
      (Pol (OH lv h z) l <-> SafeT z l).
Proof.
  intros Le (Pol & Ex). destruct h_unobservable as (z & h & z' & h' & R & R' & E2 & _ & I & I' & L & L' & NS & S).
  pose proof (obseq_mono nat BV BV nat wid lv O2 z h z' h' Le E2) as E.
  apply NS. apply (Ex z h 0 R I L). unfold ObsEq in E. rewrite E. apply (Ex z' h' 0 R' I' L'). exact S.
Qed.

Corollary o3_exact z h l : ZRunT z h -> IdleT z -> l < znT z -> (KST O3 (OH O3 h z) l <-> SafeT z l).
Proof. exact (es_o3_exact nat BV BV nat wid Preq mr_ok fwdt z h l). Qed.

(** ** ES69: strict growth *)
Definition KDPol (lv : lvl) : list oev -> nat -> Prop :=
  fun o l => forall v, In v (snd (recon o)) -> v_lid v = l -> KD lv v = true.

Ltac kd_tac := let v := fresh in let Iv := fresh in let El := fresh in
  intros v Iv El; vm_compute in Iv; repeat (destruct Iv as [<-|Iv]; [reflexivity|]); destruct Iv.

Theorem o1_o2_strict : exists z h, ZRunT z h /\ IdleT z /\ 0 < znT z /\
  KST O2 (OH O2 h z) 0 /\ ~ KST O1 (OH O1 h z) 0 /\ ~ KST O0 (OH O0 h z) 0.
Proof.
  pose proof (ZR0 nat BV BV nat wid Preq mr_ok fwdt) as R.
  zfront R 0. zfirst R. zwrite R 0. zdeliver R 0 2. zbclose R 0. zend R 0.
  pose proof (ZR0 nat BV BV nat wid Preq mr_ok fwdt) as R'.
  zfront R' 0. zfirst R'. zwrite R' 0. zdeliver R' 0 2. zend R' 0.
  match type of R' with ZRun _ _ _ _ _ _ _ _ ?z' ?h' => match type of R with ZRun _ _ _ _ _ _ _ _ ?z ?h =>
    assert (E : OH O1 h' z' = OH O1 h z) by (vm_compute; reflexivity);
    assert (N' : forall lv, lle lv O1 -> ~ KST lv (OH lv h z) 0) by
      (intros lv Le K; pose proof (obseq_mono nat BV BV nat wid lv O1 z' h' z h Le E) as E';
       specialize (K z' h' R' E' ltac:(idle_tac) ltac:(cbn; lia)); revert K; safe_no) end end.
  eexists; eexists. split; [exact R|]. split; [idle_tac|]. split; [cbn; lia|].
  split; [|split; [apply N'; repeat split; auto|apply N'; repeat split; discriminate]].
  apply (kd_ks _ _ _ _ _ _ _ _ _ _ _ mr_ok_faithful (mrt_stable _) O2). kd_tac.
Qed.

Theorem o2_o3_strict : exists z h, ZRunT z h /\ IdleT z /\ 0 < znT z /\
  KST O3 (OH O3 h z) 0 /\ ~ KST O2 (OH O2 h z) 0.
Proof.
  destruct h_unobservable as (z & h & z' & h' & R & R' & E2 & _ & I & I' & L & L' & NS & S).
  exists z', h'. split; [exact R'|]. split; [exact I'|]. split; [exact L'|].
  split; [apply (proj2 (o3_exact z' h' 0 R' I' L')); exact S|].
  intros K. apply NS. exact (K z h R E2 I L).
Qed.

(** ** ES65, ES70: a run authorized by [KD O2] *)
Theorem i_kd_run : exists z h, ZRunT z h /\ ZOAuth nat BV BV nat wid O2 (KDPol O2) h /\
  (exists z0, In (z0, ZERetry BV nat 0) h) /\ ZLogicalAMO nat BV BV nat z /\ length (zk nat BV BV nat z) = 1.
Proof.
  pose proof (ZR0 nat BV BV nat wid Preq mr_ok fwdt) as R.
  zfront R 0. zfirst R. zwrite R 0. zdeliver R 0 2. zbclose R 0. zend R 0.
  zretry R 0. zwrite R 1. zdeliver R 1 3. zcommit R 1 req.
  match type of R with ZRun _ _ _ _ _ _ _ _ _ ?h => assert (Au : ZOAuth nat BV BV nat wid O2 (KDPol O2) h) end.
  { apply zoauth_nth. intros j z0 l E.
    destruct j as [|[|[|[|[|[|[|[|[|[|j]]]]]]]]]]; cbn in E; try discriminate E; try (destruct j; cbn in E; discriminate E);
      injection E as Ez El. subst. kd_tac. }
  eexists; eexists. split; [exact R|]. split; [exact Au|]. split; [eexists; findin|].
  split; [|reflexivity].
  exact (es_obs_logical _ _ _ _ _ _ _ _ _ _ _ mr_ok_faithful (mrt_stable _) O2 (KDPol O2) _ _
           (kd_sound _ _ _ _ _ _ _ _ _ _ _ mr_ok_faithful (mrt_stable _) O2) R Au).
Qed.
