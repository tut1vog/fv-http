(** * FS-V-A, FS77 to FS81: SD 2.2 without the pledges, on HTTP/1.1

    Among the deeds of SD 2.2 are the pledges ([TRPledge.Bound_in]): where
    the server stands within a request and every run that goes on from there
    agrees on its end, the octets up to that end count as taken.  That is
    said of runs which are not the one that is judged.  Here the verdict is
    compared with the one of what was done in this run alone.

    - [no_pledge], [free_deeds], [free_facts], [free_side], [Desync0]
      (FS77): SD 2.2 with no server bound to anything.  All else is as it
      is: the end in force of a response ([FSEnd.by_request]), source and
      use, and how each end went on.  No definition of SD is changed.
      [Desync0] is a predicate of the execution alone: no rule for reading,
      no configuration and no other run is an argument of it;
      [pledge_all]: SD 2.2 has those deeds and the pledges, and no more;
    - [pledge_asked] (FS78): with the standard rule, a server is bound only
      to a request that the client has begun in this very run, from its
      first octet to its last;
    - [more_message] (FS79): to take as a whole what was put as a whole
      adds none of the five ways of [TRDesync.D_message].  It is said of
      any lines and any deeds.  [pledge_message]: so for the pledges;
      [more_parts]: the other three kinds of desync have no such deed in
      them, with any rule;
    - [free_exact] (FS80): on every execution with the standard rule, SD 2.2
      has a desync if and only if [Desync0] has.  Both ways directly, with
      no double negation;  [free20_exact]: the same for SD 2.0, where
      [HSDPledge.desync1_iff] had one;  [free_core]: so for the cores;
    - [free_states] (FS81): [Viol], [Pending] and [Safe] each stay.

    With any other rule ([QARead.Solid]):
    - [free_split]: SD 2.2 has a desync if and only if [Desync0] has one or
      the server is bound to take octets that are not, in both start and
      length, a request that has begun ([Misbound]).  So
      [Misbound] is all that the pledges add;  [free_when]: they add nothing
      if and only if [Misbound] is not there without [Desync0];
    - [free_not_all]: and there are such rules: [TRPledge.waits] is one.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QABound TRBook TRSafe TRSettled TRHop TRCommon TRGate TRDesync TRPledge TRShape TRBreach TRUnits TRSpots TRRelay TRSides TRLink TRLinks TRMade1 HSDBound HSDOne FSEnd FSEnd21 FSCand FSCandSide FSCandState.
From FvHttp Require HFExpectConnEx HFMultiEx TRLinkHist FSCandEx.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** FS79: to take as a whole what was put as a whole *)
Section More.
Context {L : Type}.
Variable E : deed L -> Prop.
(** Messages taken for whole, besides those in [E]. *)
Variable G : L -> nat -> nat -> Prop.
Definition more (d : deed L) : Prop := E d \/ exists l a z, G l a z /\ d = Got l a z true.
(** Each is of some octets, and whatever was put there is the same message,
    whole, or has no octet in common with it. *)
Definition Fits : Prop := forall l a z, G l a z -> a < z /\ forall a' z' e, E (Put l a' z' e) -> (a' = a /\ z' = z /\ e = Over) \/ z' <= a \/ z <= a'.
Lemma more_rest d : (forall l a z, d <> Got l a z true) -> more d -> E d.
Proof. intros N [H|(l & a & z & _ & ->)]; [exact H|now destruct (N l a z)]. Qed.
Theorem more_message : Fits -> (D_message more <-> D_message E).
Proof.
  intros F. split; [|intros D; destruct D; [eapply DM_inside|eapply DM_across|eapply DM_short|eapply DM_long|eapply DM_cut]; try (left; eassumption); assumption].
  intros [l a z e a' z' v P T M|l a z e a' z' v P T M1 M2|l a z e z' P T M|l a z z' v P T M|l a z z' P T M]; (apply more_rest in P; [|discriminate]);
    (destruct T as [T|(l0 & a0 & z0 & T & Q)]; [|injection Q; intros; subst; destruct (F _ _ _ T) as [Lz Al]; specialize (Al _ _ _ P)]).
  - exact (DM_inside _ _ _ _ _ _ _ _ P T M).
  - exfalso. lia.
  - exact (DM_across _ _ _ _ _ _ _ _ P T M1 M2).
  - exfalso. lia.
  - exact (DM_short _ _ _ _ _ _ P T M).
  - exfalso. lia.
  - exact (DM_long _ _ _ _ _ _ P T M).
  - exfalso. lia.
  - exact (DM_cut _ _ _ _ _ P T M).
  - exfalso. destruct Al as [(_ & _ & X)|Al]; [discriminate X|lia].
Qed.
(** The other kinds do not speak of what was taken. *)
Theorem more_parts : (D_consumption more <-> D_consumption E) /\ (D_attribution more <-> D_attribution E) /\ (D_state more <-> D_state E).
Proof.
  split; [|split]; split.
  - intros (l & a & z & e & p & q & n & n' & A & Lp & M & Q & U & Ne). apply more_rest in A, M, Q, U; try discriminate. exists l, a, z, e, p, q, n, n'. auto 8.
  - intros (l & a & z & e & p & q & n & n' & A & Lp & M & Q & U & Ne). exists l, a, z, e, p, q, n, n'. unfold more. auto 9.
  - intros D. destruct D; repeat match goal with H : more _ |- _ => apply more_rest in H; [|discriminate] end; [eapply DA_other|eapply DA_none|eapply DA_passed|eapply DA_own|eapply DA_passed_none]; eauto.
  - intros D. destruct D; [eapply DA_other|eapply DA_none|eapply DA_passed|eapply DA_own|eapply DA_passed_none]; try (left; eassumption); eauto.
  - intros (m & x & y & A & B & Ne). apply more_rest in A, B; try discriminate. exists m, x, y. auto.
  - intros (m & x & y & A & B & Ne). exists m, x, y. unfold more. auto.
Qed.
Corollary more_desync : Fits -> (Desync more <-> Desync E).
Proof. intros F. unfold Desync. rewrite (more_message F). destruct more_parts as (-> & -> & ->). reflexivity. Qed.
End More.
Lemma desync_same {L} (E E' : deed L -> Prop) : (forall d, E d <-> E' d) -> (Desync E <-> Desync E').
Proof. intros H. split; apply desync_more; intros d; apply H. Qed.

(** ** FS77: nobody is bound *)
Definition no_pledge (_ _ : nat) : Prop := False.
Definition free_facts (c : list xev) := Facts2 no_for no_none c no_pledge.
Definition free_deeds (c : list xev) := Deeds2 no_for no_none c no_pledge.
Definition free_side (t : list rev1) : side bool unit := Side _ _ (free_facts (conn t)) (free_deeds (conn t)) (fun _ => Takes t) (Made_for t) (Made_none t) none3 none2.
Definition Desync0 (t : list rev1) : Prop := Desync_on (free_side t).
Definition Core0 (t : list rev1) : Prop := Core (Spot_facts (free_facts (conn t)) (fun _ => Takes t) (Made_for t) (Made_none t) none3 none2).
Definition Viol0 (t : list rev1) : Prop := Desync0 t.
Definition Pending0 (t : list rev1) : Prop := ~ Viol0 t /\ Unsettled (conn t).
Definition Safe0 (t : list rev1) : Prop := ~ Viol0 t /\ ~ Unsettled (conn t).

(** What is put on the line of the requests is the requests. *)
Lemma put_ask c Pr a z e : Deeds2 no_for no_none c Pr (Put true a z e) -> exists i y, nth_error (begun c) i = Some y /\ a = qi_at y /\ z = qi_at y + len (qi_text y) /\ e = Over.
Proof.
  intros H. unfold Deeds2 in H. apply back_rest in H; [|reflexivity]. destruct H as [H|(a' & n & _ & Q)]; [|discriminate Q].
  apply dput in H. inversion H as [i y N| | | | | | | | | | |]; subst. eauto 6.
Qed.
Lemma ask_put c Pr i y : nth_error (begun c) i = Some y -> Deeds2 no_for no_none c Pr (Put true (qi_at y) (qi_at y + len (qi_text y)) Over).
Proof. intros Y. apply F_rest; [reflexivity|]. left. constructor; [reflexivity|]. exact (H_ask _ _ _ Y). Qed.

Section Any.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Local Abbreviation Bound := (Bound_in r cc sc).
Definition pledge_line (c : list xev) (l : bool) (a z : nat) : Prop := l = true /\ exists n, Bound c a n /\ z = a + n.
(** The deeds of SD 2.2 are those and the pledges. *)
Theorem pledge_all c d : cand_deeds r cc sc c d <-> more (free_deeds c) (pledge_line c) d.
Proof.
  split.
  - intros H. inversion H as [d0 N G|g l s I|g l s I Fr Le|g l s I N Sh|g l s I Fr Sh Lt V|g l s I Fr Sh Lt V]; subst.
    + destruct G as [G|(a & n & B & ->)]; [left; apply F_rest; [exact N|now left]|right]. exists true, a, (a + n). split; [split; [reflexivity|eauto]|reflexivity].
    + left. exact (F_sent _ _ _ _ _ _ I).
    + left. exact (F_full _ _ _ _ _ _ I Fr Le).
    + left. exact (F_shut _ _ _ _ _ _ I N Sh).
    + left. exact (F_whole _ _ _ _ _ _ I Fr Sh Lt V).
    + left. exact (F_cut _ _ _ _ _ _ I Fr Sh Lt V).
  - intros [H|(l & a & z & [-> (n & B & ->)] & ->)]; [|apply F_rest; [reflexivity|right; eauto]].
    inversion H as [d0 N G|g l s I|g l s I Fr Le|g l s I N Sh|g l s I Fr Sh Lt V|g l s I Fr Sh Lt V]; subst.
    + destruct G as [G|(a & n & [] & _)]. apply F_rest; [exact N|now left].
    + exact (F_sent _ _ _ _ _ _ I).
    + exact (F_full _ _ _ _ _ _ I Fr Le).
    + exact (F_shut _ _ _ _ _ _ I N Sh).
    + exact (F_whole _ _ _ _ _ _ I Fr Sh Lt V).
    + exact (F_cut _ _ _ _ _ _ I Fr Sh Lt V).
Qed.
Corollary free_less c d : free_deeds c d -> cand_deeds r cc sc c d.
Proof. intros H. apply pledge_all. now left. Qed.
Lemma free_asked c q j : cand_deeds r cc sc c (Asked q j) <-> free_deeds c (Asked q j).
Proof. rewrite pledge_all. split; [|now left]. apply more_rest. discriminate. Qed.
Lemma free_less_f c f : free_facts c f -> cand_facts r cc sc c f.
Proof. intros [f0 N [H|(a & n & [] & _)]|t1 t2 g l s z e E I B]; [apply N_old; [exact N|now left]|exact (N_give _ _ _ _ _ _ _ _ _ _ _ E I B)]. Qed.

(** SD 2.2, with what is of the octets apart. *)
Theorem by_octets t : Desync22 r cc sc t <-> Desync (cand_deeds r cc sc (conn t)) \/ Stray_on (free_side t).
Proof.
  unfold Desync22, Desync_on, Stray_on, Strays. rewrite (spots_desync _ _ _ _ (cand_plain r cc sc (conn t))), desync_u_is. cbn [side22 free_side s_deeds s_takes s_for s_none s_took s_unsent]. unfold Strays. split.
  - intros [[D|(? & ? & ? & [] & _)]|(x & p & n & T & [Z|(q & j & X & A & Ne)])]; [now left|right; exists x, p, n; auto|right]. exists x, p, n. split; [exact T|]. right. exists q, j. split; [exact X|]. split; [now apply free_asked|exact Ne].
  - intros [D|(x & p & n & T & [Z|(q & j & X & A & Ne)])]; [left; now left|right; exists x, p, n; auto|right]. exists x, p, n. split; [exact T|]. right. exists q, j. split; [exact X|]. split; [now apply free_asked|exact Ne].
Qed.
Lemma free_plain c d : free_deeds c d -> plain d.
Proof.
  intros H. assert (P : put_rsp d = false -> plain d); [|destruct d as [[|] ? ? ?| | | | | | | | |]; try exact I; apply P; reflexivity].
  intros N. apply back_rest in H; [|exact N]. destruct H as [H|(a & n & [] & _)]. exact (wire_plain _ _ H).
Qed.
Theorem by_octets0 t : Desync0 t <-> Desync (free_deeds (conn t)) \/ Stray_on (free_side t).
Proof.
  unfold Desync0, Desync_on, Stray_on. cbn [free_side s_deeds s_takes s_for s_none s_took s_unsent]. rewrite (spots_desync _ _ _ _ (free_plain (conn t))), desync_u_is. split; [|tauto].
  intros [[D|(? & ? & ? & [] & _)]|S]; auto.
Qed.

(** *** What the pledges can add, with any rule *)
(** The server is bound to take [n] octets from [a], and no request that has
    begun has both that start and that length. *)
Definition Misbound (c : list xev) : Prop := exists a n, Bound c a n /\ ~ exists y, In y (begun c) /\ qi_at y = a /\ len (qi_text y) = n.
Hypothesis So : Solid r.
Lemma bound_or c b a n : QARead.Run r cc sc c b -> Bound c a n -> 0 < n /\ ((exists y, In y (begun c) /\ qi_at y = a /\ len (qi_text y) = n) \/ Misbound c /\ D_message (cand_deeds r cc sc c)).
Proof.
  intros R B. destruct (bound_over r cc sc So _ _ _ _ R B) as (Pn & i & y & Y & Ly). split; [exact Pn|].
  assert (G : cand_deeds r cc sc c (Got true a (a + n) true)) by (apply F_rest; [reflexivity|right; eauto]). pose proof (ask_put c (Bound c) i y Y) as P.
  assert (One : forall y', In y' (begun c) -> qi_at y' = a -> y' = y).
  { intros y' I A. apply In_nth_error in I as (j & Y'). destruct (proj2 (begun_place _ _ _ _ _ R) _ _ Y') as (_ & _ & Ps).
    assert (i = j) as <- by (apply (of_one _ _ _ _ _ a _ _ R); [exists y|exists y']; (split; [assumption|lia])). congruence. }
  destruct (Nat.eq_dec (qi_at y) a) as [Ea|Ea].
  - destruct (Nat.eq_dec (len (qi_text y)) n) as [En|En]; [left; exists y; split; [exact (nth_error_In _ _ Y)|auto]|right].
    split; [exists a, n; split; [exact B|]; intros (y' & I & A & L); rewrite (One _ I A) in L; contradiction|]. rewrite Ea in P.
    destruct (Nat.lt_ge_cases n (len (qi_text y))) as [X|X]; [refine (DM_short _ _ _ _ _ _ P G _)|refine (DM_long _ _ _ _ _ _ P G _)]; lia.
  - right. split; [|refine (DM_inside _ _ _ _ _ _ _ _ P G _); lia]. exists a, n. split; [exact B|]. intros (y' & I & A & _). apply Ea. now rewrite <- (One _ I A).
Qed.
Lemma bound_fits c b : QARead.Run r cc sc c b -> (forall a n, Bound c a n -> exists y, In y (begun c) /\ qi_at y = a /\ len (qi_text y) = n) -> Fits (free_deeds c) (pledge_line c).
Proof.
  intros R H l a z [-> (n & B & ->)]. destruct (bound_over r cc sc So _ _ _ _ R B) as (Pn & _). destruct (H _ _ B) as (y & I & <- & <-). split; [lia|]. intros a' z' e P. apply put_ask in P as (j & y' & Y' & -> & -> & ->).
  apply In_nth_error in I as (i & Y). destruct (Nat.eq_dec i j) as [<-|N]; [left; rewrite Y in Y'; injection Y' as <-; auto|right].
  destruct (proj2 (begun_place _ _ _ _ _ R) _ _ Y') as (_ & _ & Ps).
  destruct (Nat.le_gt_cases (qi_at y' + len (qi_text y')) (qi_at y)) as [X|X]; [now left|right]. destruct (Nat.le_gt_cases (qi_at y + len (qi_text y)) (qi_at y')) as [X'|X']; [exact X'|exfalso].
  apply N. apply (of_one _ _ _ _ _ (Nat.max (qi_at y) (qi_at y')) _ _ R); [exists y|exists y']; (split; [assumption|lia]).
Qed.
Lemma message_split c b : QARead.Run r cc sc c b -> (Desync (cand_deeds r cc sc c) <-> Desync (free_deeds c) \/ Misbound c).
Proof.
  intros R. split.
  2: { intros [D|(a & n & B & N)]; [exact (desync_more _ _ (free_less c) D)|]. left. destruct (bound_or _ _ _ _ R B) as (_ & [Y|[_ D]]); [now destruct N|exact D]. }
  intros D. apply (desync_same _ _ (pledge_all c)) in D. destruct D as [D|D]; [|left; right; destruct (more_parts (free_deeds c) (pledge_line c)) as (P1 & P2 & P3); rewrite P1, P2, P3 in D; exact D].
  destruct D as [l a z e a' z' v P T M|l a z e a' z' v P T M1 M2|l a z e z' P T M|l a z z' v P T M|l a z z' P T M]; (apply more_rest in P; [|discriminate]);
    (destruct T as [T|(l0 & a0 & z0 & [-> (n & B & ->)] & Q)];
      [left; left; first [exact (DM_inside _ _ _ _ _ _ _ _ P T M)|exact (DM_across _ _ _ _ _ _ _ _ P T M1 M2)|exact (DM_short _ _ _ _ _ _ P T M)|exact (DM_long _ _ _ _ _ _ P T M)|exact (DM_cut _ _ _ _ _ P T M)]|]);
    injection Q; intros; subst; (destruct (bound_or _ _ _ _ R B) as (Pn & [(y & I & A & L)|[X _]]); [exfalso|now right]);
    apply put_ask in P as (j & y' & Y' & Ea & Ez & Ee); try discriminate Ee; apply In_nth_error in I as (i & Y); destruct (proj2 (begun_place _ _ _ _ _ R) _ _ Y') as (_ & _ & Ps);
    (assert (i = j) as <- by (apply (of_one _ _ _ _ _ (Nat.max (qi_at y) (qi_at y')) _ _ R); [exists y|exists y']; (split; [assumption|lia])); rewrite Y in Y'; injection Y' as <-; lia).
Qed.
Theorem free_split t b : RRun r cc sc t b -> (Desync22 r cc sc t <-> Desync0 t \/ Misbound (conn t)).
Proof. intros R. rewrite by_octets, by_octets0, (message_split _ _ (rrun_x _ _ _ _ _ R)). tauto. Qed.
Corollary free_when t b : RRun r cc sc t b -> ((Desync22 r cc sc t <-> Desync0 t) <-> (Misbound (conn t) -> Desync0 t)).
Proof. intros R. rewrite (free_split _ _ R). tauto. Qed.
(** The core without the pledges is that verdict, with any rule. *)
Theorem free_fair t b : RRun r cc sc t b -> Fair (free_side t).
Proof.
  intros R. pose proof (fair22 _ _ _ So _ _ R) as F. pose proof (rrun_x _ _ _ _ _ R) as Rx.
  assert (Ad : forall q j, free_deeds (conn t) (Asked q j) <-> s_deeds (side22 r cc sc t) (Asked q j)) by (intros q j; symmetry; apply free_asked).
  assert (Less : forall f, free_facts (conn t) f -> s_facts (side22 r cc sc t) f) by (intros f; apply free_less_f).
  constructor; cbn [free_side s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - intros f H. exact (f_in _ F _ (Less _ H)).
  - apply free_plain.
  - apply core_exact2; [exact (run_shape _ _ _ _ _ So Rx)|intros a n []].
  - intros x p q H. destruct (f_req _ F _ _ _ H) as (j & A & U & (d & D & Q) & W). exists j. split; [now apply Ad|]. split; [intros n X; apply U; now apply Ad|]. split; [|intros d' n X; exact (W _ _ (Less _ X))].
    exists d. split; [|exact Q]. destruct Q as (_ & _ & Q). cbn [side22 s_facts] in D. inversion D as [f0 N [D0|(a & n & _ & [= ->])] E0|]; subst; [apply N_old; [exact N|now left]|discriminate Q|discriminate Q].
  - exact (f_one _ F).
  - intros _ x p n n' T T'. destruct (Nat.eq_dec n n') as [E|N]; [now left|right; right]. destruct (proj2 (astray_is _ _ _ So _ _ R) (double_out _ _ _ So _ _ R _ _ _ T T' N)) as (y & a & m & T0 & H).
    exists y, a, m. split; [exact T0|]. destruct H as [Z|(q & j & X & A & Ne)]; [now left|right]. exists q, j. split; [exact X|]. split; [|exact Ne]. cbn [free_side s_deeds]. apply Ad. apply asked22. exact (proj1 (asked_in _ _ _) A).
  - exact (f_cause _ F).
  - exact (f_for _ F).
  - exact (f_not _ F).
  - intros q q' j A A'. apply Ad in A, A'. exact (f_place _ F _ _ _ A A').
  - intros q i j A A'. apply Ad in A, A'. exact (f_owner _ F _ _ _ A A').
  - intros q j c A H. apply Ad in A. exact (f_last _ F _ _ _ A (Less _ H)).
Qed.
Theorem core0_exact t b : RRun r cc sc t b -> (Core0 t <-> ~ Desync0 t).
Proof.
  intros R. pose proof (free_fair _ _ R) as F. exact (spots_core _ _ _ _ _ (f_in _ F) (f_plain _ F) (f_exact _ F) (f_req _ F) _ _ (f_one _ F) (f_once _ F)).
Qed.
End Any.

(** ** With the standard rule *)
Section Std.
Variables (c : ccfg) (d : scfg).
Local Abbreviation Bound := (Bound_in (std d) c d).
(** FS78.  The continuation that shows the end is a run of HF, and there
    every message that is taken is a request ([HSDBound.run_boundary]); the
    server stands in it already, so it had begun here. *)
Theorem pledge_asked t b a n : QARead.Run (std d) c d t b -> Bound t a n -> exists i y, nth_error (begun t) i = Some y /\ qi_at y = a /\ len (qi_text y) = n /\ 0 < n.
Proof.
  intros R (t1 & t2 & -> & P). pose proof (solid_std d) as So. destruct (pl_can _ _ _ _ _ _ P) as (t' & b' & R' & I).
  destruct (run_boundary _ _ _ _ (proj1 (run_std c d _ _) R') _ _ _ I) as (y & Y & A & _ & E). specialize (E eq_refl). pose proof (got_some _ _ _ So _ _ _ _ R' I) as Pn.
  destruct (bound_over (std d) c d So _ _ a n R (ex_intro _ t1 (ex_intro _ t2 (conj eq_refl P)))) as (_ & i & y0 & Y0 & L0).
  destruct (whole_front _ _ _ _ _ _ R) as (b1 & R1). destruct (bound_over (std d) c d So t1 b1 a n R1 (ex_intro _ t1 (ex_intro _ [] (conj (eq_sym (app_nil_r t1)) P)))) as (_ & k & y1 & Y1 & L1).
  apply In_nth_error in Y as (j & Y). assert (Y1' : nth_error (begun (t1 ++ t')) k = Some y1) by (rewrite begun_app, nth_error_app1 by (apply nth_error_Some; congruence); exact Y1).
  destruct (proj2 (begun_place _ _ _ _ _ R') _ _ Y) as (_ & _ & Ps).
  assert (j = k) as -> by (apply (of_one _ _ _ _ _ a _ _ R'); [exists y|exists y1]; (split; [assumption|lia])). rewrite Y in Y1'. injection Y1' as <-.
  exists k, y. split; [rewrite begun_app, nth_error_app1 by (apply nth_error_Some; congruence); exact Y1|]. auto.
Qed.
Corollary no_misbound t b : QARead.Run (std d) c d t b -> ~ Misbound (std d) c d t.
Proof. intros R (a & n & B & N). apply N. destruct (pledge_asked _ _ _ _ R B) as (i & y & Y & A & L & _). exists y. split; [exact (nth_error_In _ _ Y)|auto]. Qed.
Lemma std_fits t b : QARead.Run (std d) c d t b -> Fits (free_deeds t) (pledge_line (std d) c d t).
Proof. intros R. refine (bound_fits _ _ _ (solid_std d) _ _ R _). intros a n B. destruct (pledge_asked _ _ _ _ R B) as (i & y & Y & A & L & _). exists y. split; [exact (nth_error_In _ _ Y)|auto]. Qed.
(** FS79, for the pledges: none of the five ways. *)
Theorem pledge_message t b : QARead.Run (std d) c d t b -> (D_message (cand_deeds (std d) c d t) <-> D_message (free_deeds t)).
Proof.
  intros R. rewrite <- (more_message _ _ (std_fits _ _ R)). split; intros D; (destruct D; [eapply DM_inside|eapply DM_across|eapply DM_short|eapply DM_long|eapply DM_cut]); try (apply pledge_all; eassumption); eassumption.
Qed.
Theorem pledge_desync t b : QARead.Run (std d) c d t b -> (Desync (cand_deeds (std d) c d t) <-> Desync (free_deeds t)).
Proof. intros R. rewrite <- (more_desync _ _ (std_fits _ _ R)). apply desync_same. apply pledge_all. Qed.

(** FS80 *)
Theorem free_exact t b : RRun (std d) c d t b -> (Desync22 (std d) c d t <-> Desync0 t).
Proof. intros R. rewrite by_octets, by_octets0, (pledge_desync _ _ (rrun_x _ _ _ _ _ R)). reflexivity. Qed.
Corollary free_core t b : RRun (std d) c d t b -> (Core22 (std d) c d t <-> Core0 t).
Proof. intros R. rewrite (exact22 _ _ _ (solid_std d) _ _ R), (core0_exact _ _ _ (solid_std d) _ _ R), (free_exact _ _ R). reflexivity. Qed.
(** SD 2.0 *)
Theorem free20_exact t b : XRun c d t b -> (Desync1 c d t <-> Desync (deeds1 t)).
Proof.
  intros X. pose proof (proj2 (run_std c d _ _) X) as R. rewrite desync1_is.
  assert (F : Fits (deeds1 t) (pledge_line (std d) c d t)).
  { intros l a z G. destruct (std_fits _ _ R l a z G) as [Lz Al]. split; [exact Lz|]. intros a' z' e P. destruct G as [-> _]. apply (Al a' z' e). apply F_rest; [reflexivity|]. left. now constructor. }
  rewrite <- (more_desync _ _ F). apply desync_same. intros x. split.
  - intros [H|(a & n & B & ->)]; [now left|right]. exists true, a, (a + n). split; [split; [reflexivity|eauto]|reflexivity].
  - intros [H|(l & a & z & [-> (n & B & ->)] & ->)]; [now left|right; eauto].
Qed.

(** FS81 *)
Theorem free_states t b : RRun (std d) c d t b -> (Viol (std d) c d t <-> Viol0 t) /\ (Pending (std d) c d t <-> Pending0 t) /\ (Safe (std d) c d t <-> Safe0 t).
Proof. intros R. unfold Pending, Safe, Pending0, Safe0, Viol, Viol0. rewrite (free_exact _ _ R). tauto. Qed.
End Std.

(** ** With another rule it is not so *)
(** The server that saw a length of 7 where there is none, and takes that
    many.  It has done nothing wrong yet, and it is bound to. *)
Theorem free_not_all : exists r c d t, Solid r /\ (exists b, RRun r c d t b) /\ Viol r c d t /\ Misbound r c d (conn t) /\ Safe0 t.
Proof.
  exists (sees (Some 7)), HFMultiEx.cl2, HFExpectConnEx.px, (TRLinkHist.enrich [] waits). destruct (waits_run (Some 7)) as (b & R & _).
  assert (E : conn (TRLinkHist.enrich [] waits) = waits) by apply TRLinkHist.enrich_conn.
  assert (R' : exists b, RRun (sees (Some 7)) HFMultiEx.cl2 HFExpectConnEx.px (TRLinkHist.enrich [] waits) b).
  { exists b. apply (TRLinkHist.told_run _ _ _ _ (TRLinkHist.told_enrich [] waits eq_refl)). rewrite E. exact R. }
  destruct (FSCandEx.waits_both) as [Ok Bad]. split; [apply sees_solid|]. split; [exact R'|]. split; [exact Bad|].
  assert (S : Safe0 (TRLinkHist.enrich [] waits)).
  { destruct (Ok None (or_intror eq_refl)) as [N U]. split; [|exact U]. intros D. apply N. apply by_octets. apply by_octets0 in D as [D|D]; [left|now right]. exact (desync_more _ _ (free_less _ _ _ _) D). }
  split; [|exact S]. destruct R' as (b' & R'). apply (free_split _ _ _ (sees_solid _) _ _ R') in Bad as [D|M]; [destruct S as [N _]; destruct (N D)|exact M].
Qed.
