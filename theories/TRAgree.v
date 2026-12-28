(** * SD-2.0-I: the cores on the two domains (SD2-09)

    On both domains the record is in order, so [Core] and [Sync2] hold of
    the same histories ([run_core], [make_core]) and the notion of being
    out of step is the one it was ([run_step2], [make_desync]).  The
    conflicts of HCC-X v0.2 are still exactly the executions out of step
    ([conflicts_desync2]).

    [joined_once] and [joined_twice]: on the first domain an execution does
    not settle whether an octet was sent twice.  The histories there do not
    say how much was sent. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFAssoc HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFSwitch XOneView XTwo
  RefH2Watch RefH2Run RTSys RTObs RTAbort RTAbortObs RTSettled RTGen RTHops RTProxy TREnd TRRep TRConv TRMach TRRun TREarly TRGround TRConsume TRBound TRPlace TRReal TRSettle TRJoint TRJointRun TRJointRun TRHcc TRJointHcc TRMake TRMakeObs TRMakeJudge TRSync TRSyncRun TRSyncMake TRWhen TRWhenRun TRWhenMake TROnce TRCore.
From FvHttp Require UFinalI.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The notions of an execution, by any core *)
Section By.
Context {X : Type} (R : X -> hist -> Prop) (P : hist -> Prop).
Definition InStepBy (e : X) : Prop := exists h, R e h /\ P h.
Definition DesyncBy (e : X) : Prop := ~ exists h, R e h /\ P h.
End By.
Theorem by_same {X} (R : X -> hist -> Prop) (P Q : hist -> Prop) e : (InStepBy R P e <-> InStepBy R Q e) -> (DesyncBy R P e <-> DesyncBy R Q e).
Proof. unfold InStepBy, DesyncBy. tauto. Qed.
Theorem by_sync {X} (R : X -> hist -> Prop) e : (InStepBy R Sync e <-> InStep R e) /\ (DesyncBy R Sync e <-> Desync R e).
Proof. split; reflexivity. Qed.

(** ** The first domain *)
Lemma started_emitted s i : started i s = true <-> Emitted s i.
Proof. unfold started, Emitted. rewrite existsb_exists. split; [intros ([j z] & I & E); apply Nat.eqb_eq in E; cbn in E; subst; now exists z|intros (z & I); exists (i, z); split; [exact I|apply Nat.eqb_refl]]. Qed.
Theorem joined_once jobs p s h r : Joined jobs p s h r -> exists h' r', Joined jobs p s h' r' /\ OnceGiven h'.
Proof.
  intros [A (T & M & Rl & Em) Xr El Cv]. destruct (once_enough _ _ A) as (h' & r' & d & A' & O & W & C & [L1 L2 L3 L4 L5 L6]). exists h', r'. split; [|exact O].
  assert (Sm : forall i, Emitted r i <-> Emitted r' i) by (intros i; rewrite <- !started_emitted, L4; reflexivity). constructor.
  - exact A'.
  - split; [|split; [|split]].
    + destruct T as (e & P & Lg). exists (deeds h'). split; [exact (actual_account _ _ A')|]. now rewrite <- L2.
    + destruct M as [M1 M2 M3 M4 M5 M6 M7 M8 M9 M10 M11]. constructor; rewrite <- ?L1, <- ?L2; assumption.
    + intros i c k E Emt. rewrite <- L2 in E. apply L6, L5. apply (Rl i c k E). now apply Sm.
    + intros i. rewrite <- Em. symmetry. apply Sm.
  - now rewrite W.
  - intros c N. rewrite W. now apply El.
  - intros v. rewrite C. apply Cv.
Qed.
(** The other way: whatever history an execution has, it has one more in
    which an octet that was already sent is sent twice. *)
Theorem joined_twice jobs p s h r i A : Walk jobs p s -> Joined jobs p s h r -> In (i, Some A) (st_out r) -> exists h' r', Joined jobs p s h' r' /\ ~ OnceGiven h'.
Proof.
  intros Wk [Ac (T & M & Rl & Em) Xr El Cv] I. pose proof (account_run _ _ Ac) as Rn. destruct (pt_from _ (put_run _ Rn) _ _ I) as (c & k & a & b & y & U & Hd & Ly & Bk).
  assert (K : EOK (unplaced (st_log r))) by (rewrite (follows_log jobs p s _ (conj T (conj M (conj Rl Em)))); exact (walk_unplaced _ _ _ Wk)).
  assert (F : by_nat i (f_ans (gather (st_log r))) = Some (Of c k)).
  { apply in_used in U. destruct (by_nat i (f_ans (gather (st_log r)))) as [v|] eqn:E.
    - pose proof (look_nat _ _ _ E) as V. pose proof (settle_one _ K i (Of c k) v) as Q. rewrite gather_unplaced in Q. now rewrite (Q U V).
    - unfold by_nat in E. destruct (find _ _) eqn:G; [discriminate E|]. pose proof (find_none _ _ G _ U) as N. cbn in N. rewrite Nat.eqb_refl in N. discriminate N. }
  assert (Lb : y + 1 <= len (p_back (st_pipe r c))) by (assert (y < len (p_back (st_pipe r c))) by (apply nth_error_Some; now rewrite Bk); lia).
  assert (St1 : started i r = true) by (apply started_emitted; now exists (Some A)).
  destruct r as [f o l rd]. cbn [st_pipe st_out st_log] in *. set (z := map (fun B => (i, Some B)) (slice y 1 (p_back (f c)))).
  set (x := Turn [Copy i c y 1; Copy i c y 1] [] []).
  assert (P : play true (St f o l rd) (tn_acts x) = Some (St f ((o ++ z) ++ z) l rd)).
  { assert (Sx : started i (St f (o ++ z) l rd) = true) by (apply started_emitted; exists (Some A); cbn [st_out]; apply in_or_app; now left).
    assert (Tp : forall o', true_put (St f o' l rd) (Copy i c y 1) = true) by (intros o'; cbn [true_put st_log st_pipe]; rewrite F, Hd, Nat.eqb_refl, !(proj2 (Nat.leb_le _ _)) by lia; reflexivity).
    cbn [x tn_acts play]. rewrite Tp, orb_true_r. cbn [does]. rewrite (proj2 (Nat.leb_le _ _) Lb). cbn [Nat.ltb Nat.leb andb]. unfold place_ at 1. rewrite St1, app_nil_r. fold z. rewrite Tp. cbn [does]. rewrite (proj2 (Nat.leb_le _ _) Lb). cbn [Nat.ltb Nat.leb andb orb negb]. unfold place_. rewrite St1, app_nil_r, Sx, app_nil_r. reflexivity. }
  assert (Wi : forall c0, wire c0 (h ++ [x]) = wire c0 h) by (intros c0; rewrite wire_app, wire_one; cbn; apply app_nil_r).
  assert (Cn : convs (h ++ [x]) = convs h) by (rewrite convs_app; cbn; apply app_nil_r).
  assert (Ac' : Actual (h ++ [x]) (St f ((o ++ z) ++ z) l rd)) by (eapply (Ac_more _ _ x _ Ac); [exact P|intros c0; cbn [st_log]; rewrite Wi; exact (actual_tied _ _ Ac c0)|intros v []]).
  assert (Sm : forall j, Emitted (St f o l rd) j <-> Emitted (St f ((o ++ z) ++ z) l rd) j).
  { intros j. unfold Emitted. cbn [st_out]. split; [intros (w & J); exists w; apply in_or_app; left; apply in_or_app; now left|]. assert (Z : forall w, In (j, w) z -> exists w', In (j, w') o) by (intros w J; apply in_map_iff in J as (B & [= <- _] & _); eauto).
    intros (w & J). apply in_app_or in J as [J|J]; [apply in_app_or in J as [J|J]; [eauto|exact (Z _ J)]|exact (Z _ J)]. }
  exists (h ++ [x]), (St f ((o ++ z) ++ z) l rd). split.
  - constructor.
    + exact Ac'.
    + split; [|split; [|split]].
      * destruct T as (e & Pe & Lg). exists (deeds (h ++ [x])). split; [exact (actual_account _ _ Ac')|exact Lg].
      * destruct M as [M1 M2 M3 M4 M5 M6 M7 M8 M9 M10 M11]. constructor; assumption.
      * intros j c0 k0 E Emt. pose proof (Rl j c0 k0 E (proj2 (Sm j) Emt)) as (B & J). exists B. cbn [st_out] in *. apply in_or_app. left. apply in_or_app. now left.
      * intros j. rewrite <- Em. symmetry. apply Sm.
    + now rewrite Wi.
    + intros c0 N. rewrite Wi. now apply El.
    + intros v. rewrite Cn. apply Cv.
  - intros O. apply O. rewrite deeds_app. exists (deeds h), [], [], i, c, y, 1, y, 1. split; [reflexivity|lia].
Qed.
Section First.
Variables (jobs : list job) (e : exe).
Hypothesis W : Walk jobs (fst e) (snd e).
Local Abbreviation R := (TRJointHcc.Realizes jobs).
Theorem run_step2 : InStepBy R Sync2 e <-> InStep R e.
Proof.
  split; intros (h & H & S).
  - exists h. split; [exact H|]. exact (proj1 (proj1 (run_two _ _ _ W H) S)).
  - destruct H as (r & Jn). destruct (joined_once _ _ _ _ _ Jn) as (h' & r' & Jn' & O). assert (H' : R e h') by (now exists r'). exists h'. split; [exact H'|]. apply (run_two _ _ _ W H'). split; [|exact O].
    apply (run_sync _ _ _ W H'). exact (proj1 (run_sync _ _ _ W (ex_intro _ r Jn)) S).
Qed.
(** The octets sent say what the record says there. *)
Theorem run_core h : R e h -> (Core h <-> Sync2 h).
Proof.
  intros H. assert (Rl : Real h) by (destruct H as (r & J); exists r; exact (jn_actual _ _ _ _ _ J)). split; [|now apply sync2_core]. destruct H as (r & Jn).
  apply (core_sync2 _ r (jn_actual _ _ _ _ _ Jn)); [exact (real_shown _ _ _ _ W (jn_follows _ _ _ _ _ Jn))|]. rewrite (follows_log _ _ _ _ (jn_follows _ _ _ _ _ Jn)). exact (walk_unplaced _ _ _ W).
Qed.
Theorem run_step_core : InStepBy R Core e <-> InStep R e.
Proof. rewrite <- run_step2. split; intros (h & H & S); exists h; (split; [exact H|]); now apply (run_core _ H). Qed.
End First.
Theorem conflicts_desync2 jobs f : forall e, FDom jobs e -> Shows_ e f ->
  (UFinalI.FConf f <-> DesyncBy (TRJointHcc.Realizes jobs) Sync2 e) /\ (UFinalI.FConf f <-> DesyncBy (TRJointHcc.Realizes jobs) Core e).
Proof.
  intros e D S. pose proof (proj1 (proj1 D)) as W. pose proof (conflicts_desync _ _ _ D S) as C. pose proof (run_step2 _ _ W) as A. pose proof (run_step_core _ _ W) as B. unfold InStepBy, DesyncBy, InStep, Desync in *. tauto.
Qed.
Theorem safe_desync2 jobs f : UFinalI.FSafe f -> forall e, FDom jobs e -> Shows_ e f -> TRSettle.Settled (snd e) /\ InStepBy (TRJointHcc.Realizes jobs) Sync2 e.
Proof. intros Sf e D S. destruct (safe_desync _ _ Sf e D S) as [St I]. split; [exact St|]. now apply (run_step2 _ _ (proj1 (proj1 D))). Qed.

(** ** The domain in which the gateway makes its answers *)
Section Second.
Variables (jobs : list request) (site : request -> response) (able : request -> response -> op -> response -> Prop).
Hypothesis P : Proper jobs site.
Local Abbreviation R := (TRMake.Realizes jobs site able).
Theorem make_core e h : R e h -> (Core h <-> Sync2 h).
Proof.
  intros H. destruct (realizes_acts _ _ _ P _ _ H) as (s & A & _). split; [|apply sync2_core; now exists s]. intros C. apply (make_two _ _ _ P _ _ H). apply (sync_is _ _ _ P _ _ H). intros g I. split; [exact (proj1 (link_is _ _ _ P _ _ H) (co_link _ C) _ I)|].
  apply (co_kind _ C). apply (make_told _ _ _ P _ _ _ H). rewrite (says_convs _ _ _ _ _ H). now apply in_map.
Qed.
Theorem make_step e : (InStepBy R Sync2 e <-> InStep R e) /\ (InStepBy R Core e <-> InStep R e).
Proof. split; split; intros (h & H & S); exists h; (split; [exact H|]); [now apply (make_two _ _ _ P _ _ H)|now apply (make_two _ _ _ P _ _ H)|now apply (make_two _ _ _ P _ _ H), (make_core _ _ H)|now apply (make_core _ _ H), (make_two _ _ _ P _ _ H)]. Qed.
(** So whatever was shown of [Desync] there is shown of both. *)
Theorem make_desync e : (DesyncBy R Sync2 e <-> Desync R e) /\ (DesyncBy R Core e <-> Desync R e).
Proof. destruct (make_step e) as [A B]. unfold InStepBy, DesyncBy, InStep, Desync in *. tauto. Qed.
End Second.
