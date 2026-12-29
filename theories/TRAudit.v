(** * SD-2.0-III: what the correspondences presume (SD2-22, SD2-30)

    - [first_presumes]: in the first domain every history that
      corresponds to an execution lives, whatever the execution.
      [first_unkept]: without what the correspondence puts in, every good
      execution leaves the core open.
    - [made_commits]: in the second domain the commitments are those of
      the steps; [made_presumes]: but no step gives a second answer.
    - [cut_serve]: the new executions on top of [TRCut]: one system in
      which request boundaries, attribution, sources and life can each go
      wrong, and the core holds exactly if none does. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFAssoc HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFSwitch XOneView XTwo
  RefH2Watch RefH2Run RTSys RTObs RTAbort RTAbortObs RTSettled RTGen RTHops RTProxy TREnd TRRep TRConv TRMach TRRun TREarly TRGround TRConsume TRBound TRPlace TRReal TRSettle TRJoint TRJointRun TRHcc TRJointHcc TRMake TRMakeObs TRMakeJudge TRSync TRSyncRun TRSyncMake TRFacts TRWhen TRWhenRun TRWhenMake TROnce TRCore TRAgree TRDown TRDecide TRFree TRServe TRReader.
From FvHttp Require TRCut.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The first domain: the messages are put in by the correspondence *)
(** Whatever the execution, a tale that corresponds to it lives. *)
Theorem first_presumes jobs e d : RealizesD jobs e d -> Living d.
Proof.
  intros (_ & T) i N. destruct (T i) as [T1 T2]. destruct (g_said (x_core (k_x (snd e))) i) as [|z zs]; [unfold phase_of in N; rewrite (idle_on _ _ _ (T1 eq_refl)) in N; discriminate N|]. destruct (T2 ltac:(discriminate)) as (src & Al & _). destruct (along_lives _ _ _ Al) as [Z|Z]; rewrite Z in N; discriminate N.
Qed.
(** The same without what [Tells] puts in: any commitments at all go with
    an execution, and the core is open on every good one. *)
Definition Loose (jobs : list job) (e : exe) (d : tale) : Prop := TRJointHcc.Realizes jobs e (base d).
Theorem first_unkept jobs e h : Walk jobs (fst e) (snd e) -> OK (fst e) -> TRJointHcc.Realizes jobs e h -> LeftOpen (Loose jobs) Core2 e.
Proof.
  intros W K H. destruct (first_has _ _ _ W H) as (d & B & Hd). split.
  - exists d. split; [exact (proj1 Hd)|]. now apply (first_core2 _ _ W _ Hd).
  - exists (d ++ [Sub (Open 0 true None); Sub (Open 0 true None); Sub (Open 0 true None)]). split.
    + unfold Loose. rewrite base_app. cbn. rewrite app_nil_r. exact (proj1 Hd).
    + intros C. pose proof (c2_living _ C 0) as N. apply N. rewrite phase_app. cbn. destruct (phase_of 0 d) as [[]|]; reflexivity.
Qed.

(** ** The second domain: the messages are steps, and a step is ruled out *)
Section Second.
Variables (jobs : list request) (site : request -> response) (able : request -> response -> op -> response -> Prop).
Local Abbreviation RealizesM := (RealizesM jobs site able).
(** What was committed is a function of what was given ... *)
Theorem made_commits e d : RealizesM e d -> subs d = flat_map (fun g => [Open (gv_to g) (last_ g) (Some (0, gv_from g)); Close (gv_to g)]) (x_given e).
Proof.
  induction 1 as [|e d m e' _ IH St]; [reflexivity|]. unfold subs in *. rewrite flat_map_app, IH. destruct St; cbn [items_of x_given flat_map app]; rewrite ?app_nil_r; try reflexivity. now rewrite flat_map_app.
Qed.
(** ... but the rule for giving presumes that nothing was given before. *)
Theorem made_presumes e d : RealizesM e d -> NoDup (map gv_to (x_given e)) /\ Living d.
Proof.
  intros M. split; [|intros i; exact (proj1 (made_phase _ _ _ _ _ M i))]. induction M as [|e d m e' _ IH St]; [constructor|]. destruct St as [e i L N|e L|e L|e g T N L Ab]; cbn [x_given] in *; try exact IH. rewrite map_app. cbn. apply NoDup_app; [exact IH|repeat constructor; intros []|]. intros x I [<-|[]]. exact (N I).
Qed.
End Second.

(** ** The new semantics on top of one whose request boundaries may be wrong *)
(** [TRCut] leaves the origin free to take any length; here the gateway is
    free as well.  One system, and errors of both kinds. *)
Section Cut.
Variables (job : nat -> request) (txt : nat -> bytes) (cut : nat -> nat) (rsp : nat -> response) (rtx : nat -> bytes).
Hypothesis Txt : forall i, txt i <> [].
Hypothesis Cut : forall j, 0 < cut j.
Hypothesis Rl : forall j, 0 < TRCut.rlen rtx j.
Hypothesis Rs : forall j rest, Resp rlenient false (req_method (job j)) (rtx j ++ rest) (rsp j) rest CKeep.
Hypothesis Fin : forall j, HFAssoc.is_final (job j) (rsp j) = true.
Hypothesis Op : forall j, HFClientRead.says_close (req_fields (job j)) = false.
Definition cut_step (e : TRCut.ex) (x : turn) (e' : TRCut.ex) : Prop := exists m, TRCut.Step txt cut e m e' /\ x = TRCut.turn_of job txt cut rsp rtx e m.
Lemma cut_run e h : URun (TRCut.Ex 0 0 0 0) cut_step e h <-> TRCut.Realizes job txt cut rsp rtx e h.
Proof. split; induction 1 as [|e h x e' _ IH St]; try constructor; [destruct St as (m & St & ->)|]; econstructor; eauto. now exists x. Qed.
Lemma cut_laid e h : URun (TRCut.Ex 0 0 0 0) cut_step e h -> Happened h.
Proof. intros R. apply cut_run in R. destruct (TRCut.follow _ _ _ _ _ Txt Cut Rl _ _ R) as (s & I). exists s. exact (actual_laid _ _ (TRCut.in_real _ _ _ _ _ _ I)). Qed.
Lemma cut_quiet e h : URun (TRCut.Ex 0 0 0 0) cut_step e h -> Forall quiet (deeds h) /\ convs h = [].
Proof.
  induction 1 as [|e h x e' _ [Q C] (m & St & ->)]; [split; [constructor|reflexivity]|]. rewrite deeds_app, deeds_one, convs_app, C. split; [apply Forall_app; split; [exact Q|]|]; destruct St; cbn; repeat constructor.
Qed.
Lemma cut_up e h s : TRCut.Realizes job txt cut rsp rtx e h -> laid h = Some s -> (UpRight s h <-> forall j, j < TRCut.x_took e -> cut j = TRCut.size txt j).
Proof.
  intros R Q. rewrite <- (cut_core2 _ _ _ _ _ Txt Cut Rl Rs Fin Op _ _ R). destruct (TRCut.follow _ _ _ _ _ Txt Cut Rl _ _ R) as (s1 & I). pose proof (actual_account _ _ (TRCut.in_real _ _ _ _ _ _ I)) as Q1. pose proof (account_laid _ _ Q1) as Q2. rewrite Q in Q2. injection Q2 as <-.
  rewrite (core2_at (told h) s) by (now rewrite base_told). assert (No : forall i src l, ~ In (Sub (Open i l src)) (told h)) by (intros i src l J; apply in_map_iff in J as (t & E & _); discriminate E). split.
  - intros [U1 U2 U3 U4]. constructor; rewrite ?base_told; try assumption.
    + intros i a J. rewrite (TRCut.in_out _ _ _ _ _ _ I) in J. destruct J.
    + intros v J. rewrite (TRCut.in_convs _ _ _ _ _ _ I) in J. destruct J.
    + intros i. unfold phase_of. rewrite idle_on; [discriminate|]. apply Forall_map, Forall_forall. intros t J. cbn. pose proof (proj1 (cut_quiet _ _ (proj2 (cut_run _ _) R))) as Qt. apply not_true_is_false. intros E. apply existsb_exists in E as (a & Ia & E). rewrite Forall_forall in Qt. specialize (Qt a ltac:(unfold deeds; apply in_flat_map; eauto)). destruct a; try discriminate E; exact Qt.
    + intros i l c k J. destruct (No _ _ _ J).
  - intros [C1 C2 C3 C4 C5 C6 C7 C8]. rewrite base_told in *. now constructor.
Qed.
(** The core holds exactly if every length taken is that of the request,
    every octet put is the exchange's own, what is said of the sources is
    so, and every exchange lives. *)
Theorem cut_serve {B} (parse : nat -> list B -> option (bool * nat)) t e s : Exec parse (TRCut.Ex 0 0 0 0) cut_step t e -> laid (ups t) = Some s ->
  (Core2F (tale_of t) <-> (forall j, j < TRCut.x_took e -> cut j = TRCut.size txt j) /\ PutsRight s t /\ MadeRight s t /\ NamedRight s t /\ Living (tale_of t)).
Proof.
  intros X Q. pose proof (exec_up _ _ _ _ _ X) as R. destruct (cut_laid _ _ R) as (s1 & L). pose proof (laid_state _ _ L) as Q1. rewrite Q in Q1. injection Q1 as <-. rewrite (serve_core parse _ _ cut_laid cut_quiet _ _ _ X L). now rewrite (cut_up _ _ _ (proj1 (cut_run _ _) R) Q).
Qed.
End Cut.
