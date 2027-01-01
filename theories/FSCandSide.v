(** * FS-S10-B: SD 2.2, candidate for HTTP/1.1, with source and use

    [FSCand] has the core and the desync of the octets.  Here they are put
    beside the source and the use of SD 2.1, which stay as they are
    ([TRMade1], [TRRelay]).  All is of one connection of HTTP/1.1, with any
    reading that is [QARead.Solid].

    - [side22]: the side of SD 2.1 ([TRLinks.pledge1]) with the facts and
      deeds of [FSCand]; [Desync22], [Core22];
    - [exact22] (FS26): the core holds exactly where there is no desync;
      [breach22]: a breach of the facts of the octets is such a desync;
    - [stays22] (FS27): what is a desync stays one, whatever comes after;
      [facts22_more]: and no fact is taken back;
    - [old_new], [safe22], [finished22], [withdrawn22] (FS28): SD 2.1 finds
      a desync exactly where SD 2.2 does or at an [FSEnd.Edge].  So what
      was safe is safe; where every response that ends itself is written to
      its end nothing changes; and the verdicts withdrawn are exactly the
      edges at which SD 2.2 finds nothing;
    - [core_kept]: where the core of SD 2.1 holds, so does this one;
    - [lawful22]: all that [TRLink.Lawful] asks of a connection.  It is a
      statement about one connection; no pair is composed here.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QABound TRBook TRSettled TRHop TRCommon TRGate TRDesync TRPledge TRShape TRBreach TRUnits TRSpots TRRelay TRSides TRLink TRLinks TRMade1 FSEnd FSEnd21 FSCand.
From FvHttp Require TRStand QAKeep.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** What is said is not taken back *)
Theorem facts2_more (t t' : list xev) (Pr Pr' : nat -> nat -> Prop) f : (forall a n, Pr a n -> Pr' a n) -> Facts2 no_for no_none t Pr f -> Facts2 no_for no_none (t ++ t') Pr' f.
Proof.
  intros B H. destruct H as [f N [H|(a & n & H & E)]|t1 t2 g l s z e E I C].
  - apply N_old; [exact N|left]. inversion H as [f0 B0 W|g q I F|g I F]; subst; [constructor; [exact B0|now apply wire_more]|destruct F|destruct F].
  - apply N_old; [exact N|right]. exists a, n. auto.
  - apply (N_give _ _ _ _ t1 (t2 ++ t') g l s); [rewrite E; symmetry; apply app_assoc|exact I|exact C].
Qed.

Section One.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
Definition cand_facts (c : list xev) := Facts2 no_for no_none c (Bound_in r cc sc c).
Definition cand_deeds (c : list xev) := Deeds2 no_for no_none c (Bound_in r cc sc c).
Lemma cand_is c : cand_deeds c = effective by_request (pledged_deeds r cc sc c) c. Proof. reflexivity. Qed.
Theorem cand_breach c : (exists b, QARead.Run r cc sc c b) -> (Breach (cand_facts c) <-> Desync (cand_deeds c)).
Proof. intros (b & R). apply breach_exact2; [exact (run_shape _ _ _ _ _ So R)|exact (pledge_over r cc sc So c (ex_intro _ b R))]. Qed.
Theorem cand_core c : (exists b, QARead.Run r cc sc c b) -> (Core (cand_facts c) <-> ~ Desync (cand_deeds c)).
Proof. intros (b & R). apply core_exact2; [exact (run_shape _ _ _ _ _ So R)|exact (pledge_over r cc sc So c (ex_intro _ b R))]. Qed.
Theorem cand_more c c' f : cand_facts c f -> cand_facts (c ++ c') f.
Proof. apply facts2_more. intros a n. apply bound_more. Qed.
Theorem cand_stays c c' : (exists b, QARead.Run r cc sc c b) -> (exists b, QARead.Run r cc sc (c ++ c') b) -> Desync (cand_deeds c) -> Desync (cand_deeds (c ++ c')).
Proof. intros R R' D. apply (cand_breach _ R'). apply (cand_breach _ R) in D. exact (breach_more _ _ (cand_more c c') D). Qed.

(** ** With source and use *)
Definition side22 (t : list rev1) : side bool unit := Side _ _ (cand_facts (conn t)) (cand_deeds (conn t)) (fun _ => Takes t) (Made_for t) (Made_none t) none3 none2.
Definition Desync22 (t : list rev1) : Prop := Desync_on (side22 t).
Definition Core22 (t : list rev1) : Prop := Core (Spot_facts (cand_facts (conn t)) (fun _ => Takes t) (Made_for t) (Made_none t) none3 none2).
Lemma asked22 c q j : cand_deeds c (Asked q j) <-> exists y, nth_error (begun c) j = Some y /\ q = (true, qi_at y).
Proof. rewrite <- (asked1 r cc sc). split; [intros H; exact (back_rest _ _ _ _ H eq_refl)|intros H; now apply F_rest]. Qed.
Lemma cand_plain c d : cand_deeds c d -> plain d.
Proof.
  intros H. assert (P : put_rsp d = false -> plain d); [|destruct d as [[|] ? ? ?| | | | | | | | |]; try exact I; apply P; reflexivity].
  intros N. apply back_rest in H; [|exact N]. destruct H as [H|(a & n & _ & ->)]; [exact (wire_plain _ _ H)|exact I].
Qed.
Lemma cand_in c f : cand_facts c f -> match f with Says _ | Exits _ _ => True | _ => False end.
Proof. intros [f0 _ [H|(a & n & _ & ->)]|]; [exact (TRMade1.wire_in _ _ H)|exact I|exact I]. Qed.
Lemma old_fact c f : wire_facts c f -> promise f = false -> cand_facts c f.
Proof. intros H N. apply N_old; [exact N|now left]. Qed.
Theorem fair22 t b : RRun r cc sc t b -> Fair (side22 t).
Proof.
  intros R. pose proof (fair1 _ _ _ _ _ So R) as F. pose proof (rrun_x _ _ _ _ _ R) as Rx.
  assert (Ad : forall q j, cand_deeds (conn t) (Asked q j) <-> s_deeds (side1 t) (Asked q j)) by (intros q j; rewrite asked22; symmetry; apply asked_in).
  constructor; cbn [side22 s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - apply cand_in.
  - apply cand_plain.
  - apply cand_core. eauto.
  - intros x p q H. destruct (f_req _ F _ _ _ H) as (j & A & U & (d & D & Q) & W). exists j. split; [now apply Ad|]. split; [intros n X; apply U; now apply Ad|]. split.
    + exists d. split; [|exact Q]. apply old_fact; [exact D|]. destruct Q as (_ & _ & Q). cbn. rewrite Q. apply andb_false_r.
    + intros d' n X E Z. inversion X as [f0 _ [H0|(a & k & _ & [= ->])] E0|]; subst; [exact (W _ _ H0 eq_refl Z)|discriminate Z|discriminate Z].
  - exact (f_one _ F).
  - intros _ x p n n' T T'. destruct (Nat.eq_dec n n') as [E|N]; [now left|right; right]. destruct (proj2 (astray_is _ _ _ So _ _ R) (double_out _ _ _ So _ _ R _ _ _ T T' N)) as (y & a & m & T0 & H).
    exists y, a, m. split; [exact T0|]. destruct H as [Z|(q & j & X & A & Ne)]; [now left|right]. exists q, j. split; [exact X|]. split; [now apply Ad|exact Ne].
  - exact (f_cause _ F).
  - exact (f_for _ F).
  - exact (f_not _ F).
  - intros q q' j A A'. apply Ad in A, A'. exact (f_place _ F _ _ _ A A').
  - intros q i j A A'. apply Ad in A, A'. exact (f_owner _ F _ _ _ A A').
  - intros q j c A H E S. apply Ad in A. inversion H as [f0 _ [H0|(a & n & _ & [= ->])] E0|]; subst; [exact (f_last _ F _ _ _ A H0 eq_refl S)|reflexivity|]. apply asked_in in A as (y & _ & Q). discriminate Q.
Qed.
Theorem exact22 t b : RRun r cc sc t b -> (Core22 t <-> ~ Desync22 t).
Proof.
  intros R. pose proof (fair22 _ _ R) as F. exact (spots_core _ _ _ _ _ (f_in _ F) (f_plain _ F) (f_exact _ F) (f_req _ F) _ _ (f_one _ F) (f_once _ F)).
Qed.
Theorem desync22_is t : Desync22 t <-> effective21 r cc sc by_request t.
Proof.
  unfold Desync22, Desync_on. rewrite (spots_desync _ _ _ _ (cand_plain (conn t))), desync_u_is. unfold effective21, Stray_on, Strays. cbn [side22 pledge1 s_deeds s_takes s_for s_none s_took s_unsent]. split.
  - intros [[D|(? & ? & ? & [] & _)]|(x & p & n & T & [Z|(q & j & X & A & Ne)])]; [now left|right; exists x, p, n; auto|right]. exists x, p, n. split; [exact T|]. right. exists q, j. split; [exact X|]. split; [exact (back_rest _ _ _ _ A eq_refl)|exact Ne].
  - intros [D|(x & p & n & T & [Z|(q & j & X & A & Ne)])]; [left; now left|right; exists x, p, n; auto|right]. exists x, p, n. split; [exact T|]. right. exists q, j. split; [exact X|]. split; [apply F_rest; [reflexivity|exact A]|exact Ne].
Qed.

(** ** What is a desync stays one *)
Lemma grows22 t t' : Grows (side22 t) (side22 (t ++ t')).
Proof.
  destruct (grows1 r cc sc t t') as [_ _ G3 G4 G5 G6 G7]. constructor; cbn [side22 s_facts s_deeds s_takes s_for s_none s_took s_unsent]; try assumption.
  - intros f. rewrite conn_app. apply cand_more.
  - intros q j H. apply asked22 in H as (y & N & ->). apply asked22. exists y. split; [|reflexivity]. rewrite conn_app, begun_app. now apply nth_more.
Qed.
Lemma rrun_first t t' b' : RRun r cc sc (t ++ t') b' -> exists b, RRun r cc sc t b.
Proof. revert b'. induction t' as [|e t' IH] using rev_ind; intros b' R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R. destruct (rrun_front1 r cc sc _ _ _ R) as (b1 & R1). exact (IH _ R1). Qed.
Theorem facts22_more t t' f : Spot_facts (cand_facts (conn t)) (fun _ => Takes t) (Made_for t) (Made_none t) none3 none2 f -> Spot_facts (cand_facts (conn (t ++ t'))) (fun _ => Takes (t ++ t')) (Made_for (t ++ t')) (Made_none (t ++ t')) none3 none2 f.
Proof.
  intros H. pose proof (grows22 t t') as G. inversion H as [f0 X|l p n X|l p X]; subst; [|destruct l as [?|?]; destruct X|destruct l as [?|?]; destruct X]. apply U_old. inversion X; subst; constructor; exact (parts_more _ _ _ G H0).
Qed.
Theorem stays22 t t' b' : RRun r cc sc (t ++ t') b' -> Desync22 t -> Desync22 (t ++ t').
Proof.
  intros R'. destruct (rrun_first _ _ _ R') as (b & R). refine (side_stays _ _ (grows22 t t') (fair22 _ _ R) (fair22 _ _ R') _). cbn [side22 s_deeds]. rewrite conn_app. apply cand_stays; [exists b; exact (rrun_x _ _ _ _ _ R)|rewrite <- conn_app; exists b'; exact (rrun_x _ _ _ _ _ R')].
Qed.

(** ** Against SD 2.1 *)
Local Abbreviation Old t := (Desync_on (pledge1 r cc sc t)).
Theorem old_new t b : RRun r cc sc t b -> (Old t <-> Desync22 t \/ Edge (conn t)).
Proof. intros R. rewrite desync22_is. exact (split21 _ _ _ So _ _ _ R). Qed.
Theorem safe22 t b : RRun r cc sc t b -> ~ Old t -> ~ Desync22 t /\ ~ Edge (conn t).
Proof. intros R N. split; intros D; apply N, (old_new _ _ R); auto. Qed.
Theorem finished22 t b : RRun r cc sc t b -> Finished (conn t) -> (Old t <-> Desync22 t).
Proof. intros R F. rewrite desync22_is. exact (finished21 _ _ _ So _ _ _ R F). Qed.
Theorem withdrawn22 t b : RRun r cc sc t b -> (Old t /\ ~ Desync22 t <-> Edge (conn t) /\ ~ Desync22 t).
Proof. intros R. rewrite (old_new _ _ R). tauto. Qed.
(** Nothing is added. *)
Theorem no_more22 t b : RRun r cc sc t b -> Desync22 t -> Old t.
Proof. intros R D. apply (old_new _ _ R). now left. Qed.
Theorem core_kept t b : RRun r cc sc t b -> Core (Spot_facts (pledged_facts r cc sc (conn t)) (fun _ => Takes t) (Made_for t) (Made_none t) none3 none2) -> Core22 t.
Proof.
  intros R C. apply (exact22 _ _ R). intros D. pose proof (fair1p _ _ _ So _ _ R) as F.
  apply (proj1 (spots_core _ _ _ _ _ (f_in _ F) (f_plain _ F) (f_exact _ F) (f_req _ F) _ _ (f_one _ F) (f_once _ F)) C). exact (no_more22 _ _ R D).
Qed.

(** ** All that is asked of one connection *)
Definition engine22 : engine := Engine rev1 bool unit (fun t => exists b, RRun r cc sc t b) (fun _ => True) side22 (fun t _ p => p < len (ins ToClient (conn t))) xev conn (fun c => exists b, QARead.Run r cc sc c b).
Lemma made22 t b x p : RRun r cc sc t b -> (Is_made (side22 t) x p <-> p < len (labels t)).
Proof. exact (made1 r cc sc t b x p). Qed.
Theorem lawful22 : Lawful engine22.
Proof.
  constructor; cbn [g_ev g_L g_X g_run g_good g_side g_came g_base g_conn g_base_run engine22].
  - exists jfresh. constructor.
  - intros j (q & H). apply asked22 in H as (y & N & _). destruct j; discriminate N.
  - intros x p [(q & k & j & y & O & _)|(k & O & _)]; unfold Octet in O; destruct p; discriminate O.
  - intros t t'. induction t' as [|e t' IH] using rev_ind; [now rewrite app_nil_r|]. rewrite app_assoc. intros (b & R). apply IH. exact (rrun_front1 r cc sc _ _ _ R).
  - auto.
  - intros t (b & R) _. exact (fair22 _ _ R).
  - intros t t' _. apply grows22.
  - intros t j _. unfold Is_asked. destruct (nth_error (begun (conn t)) j) as [y|] eqn:N; [left; eexists; apply asked22; eauto|right]. intros (q & H). apply asked22 in H as (y & N' & _). congruence.
  - intros t x p (b & R). rewrite (made22 _ _ _ _ R). destruct (Nat.lt_ge_cases p (len (labels t))); [now left|right; lia].
  - intros t x p (b & R) _ _ C. apply (made22 _ _ _ _ R). exact (came1 r cc sc _ _ _ R C).
  - intros t t' _ p _ L. rewrite conn_app. unfold ins in *. rewrite flat_map_app, length_app. lia.
  - intros t t' (b' & R') _ D. change (Desync (cand_deeds (conn (t ++ t')))). rewrite conn_app. apply cand_stays; [|rewrite <- conn_app; exists b'; exact (rrun_x _ _ _ _ _ R')|exact D].
    revert b' R'. clear D. induction t' as [|e t' IH] using rev_ind; intros b' R; [rewrite app_nil_r in R; exists b'; exact (rrun_x _ _ _ _ _ R)|]. rewrite app_assoc in R. destruct (rrun_front1 r cc sc _ _ _ R) as (b1 & R1). exact (IH _ R1).
  - intros t (b & R). exists b. exact (rrun_x _ _ _ _ _ R).
  - reflexivity.
  - intros t e (b & R) (b' & Rb). inversion Rb as [E|c0 b0 e0 b1 R0 S E]; [destruct (conn t); discriminate E|]. apply app_inj_tail in E as [-> ->]. subst b1. rewrite (TRStand.run_det _ _ _ _ _ _ R0 (rrun_x _ _ _ _ _ R)) in S.
    destruct (writes e) eqn:W; [|exists [ROf e]; split; [exists b'; exact (RR_of _ _ _ _ _ _ _ R S W)|rewrite conn_app; reflexivity]].
    assert (V : exists v, e = XsWrite v) by (destruct e; try discriminate W; eexists; reflexivity). destruct V as (v & ->).
    all: exists [RMake None; RWrite v (repeat (len (makes t)) (len v))]; split; [|now rewrite conn_app].
    all: exists b'; change [RMake None; RWrite v (repeat (len (makes t)) (len v))] with ([RMake None] ++ [RWrite v (repeat (len (makes t)) (len v))]); rewrite app_assoc; apply (RR_write _ _ _ _ b); [constructor; [exact R|discriminate]|exact S|apply repeat_length|].
    all: apply Forall_forall; intros k I; apply repeat_spec in I as ->; rewrite makes_app, length_app; cbn; lia.
Qed.
End One.
