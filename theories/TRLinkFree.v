(** * SD-2.1-C (file TRLinkFree): HTTP/1.1 under other rules, as a side

    [TRLinks.engine1] has HF's rules on both ends, but for the server's
    reading.  SD 2.0 shows that each clause is needed in a domain where a
    server may also give other responses ([TRFiveDomain.gone]), and the
    desyncs of the past need still others.  [engine_by] is HTTP/1.1 by any
    rules that are [TRMade.Plain_]: each request, response and message
    taken has some octets.  The sources and the uses are [TRLinkHist.Told],
    as in [TRMade1.RRun].

    - [lawful_by]: it is [TRLink.Lawful], so all of [TRLink] holds with it
      on either side of an intermediary, or both. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HXWrite HXReply QARead QABound TRHop TRCommon TROrigin TRGate TRDesync TRPledge TRBreach TRUnits TRShape TRSpots TRRelay TRLink TRLinkHist.
From FvHttp Require TRMade TRLinks.
Import ListNotations.
Import TRMade1.
Set Default Goal Selector "!".
Local Open Scope nat_scope.
Local Abbreviation len := List.length.

(** ** The sources *)
Lemma told_len t : Told t -> len (labels t) = wrote_ (conn t).
Proof.
  induction 1 as [|t src R IH|t v ks R IH L F|t e R IH W|t p n R IH]; [reflexivity| | | |]; rewrite labels_app, conn_app, length_app, wrote_app, IH; cbn [labels conn flat_map wire1 app len]; rewrite ?app_nil_r; try reflexivity.
  - unfold wrote_, outs. cbn. rewrite app_nil_r. lia.
  - now rewrite wrote_quiet.
Qed.
Lemma told_made t k : Told t -> In k (labels t) -> k < len (makes t).
Proof.
  induction 1 as [|t src R IH|t v ks R IH L F|t e R IH W|t p n R IH]; [intros []| | | |]; rewrite labels_app, makes_app, length_app; cbn [labels makes flat_map app len]; rewrite ?app_nil_r; intros I; try (specialize (IH I); lia).
  apply in_app_or in I as [I|I]; [specialize (IH I); lia|]. rewrite Forall_forall in F. specialize (F _ I). lia.
Qed.
Lemma told_begun t k j : Told t -> nth_error (makes t) k = Some (Some j) -> Begun1 j (conn t).
Proof.
  intros R N. apply nth_error_In in N. induction R as [|t src R IH B|t v ks R IH L F|t e R IH W|t p n R IH]; [destruct N| | | |]; rewrite conn_app; apply begun1_more; rewrite makes_app in N; apply in_app_or in N as [N|N]; auto; cbn in N; try contradiction; destruct N as [N|[]]; auto.
Qed.
Lemma told_uses t p n : Told t -> In (RTake p n) t -> (exists i, Filed_as (conn t) p i) /\ Begun1 n (conn t).
Proof.
  assert (Up : forall c c' p, (exists i, Filed_as c p i) -> exists i, Filed_as (c ++ c') p i) by (intros c c' q (i & a & z & f & s & I & L); exists i, a, z, f, s; split; [unfold files_; rewrite flat_map_app; apply in_or_app; now left|exact L]).
  induction 1 as [|t src R IH B|t v ks R IH L F|t e R IH W|t p' n' R IH H B]; intros I; [destruct I| | | |]; apply in_app_or in I as [I|[I|[]]]; try discriminate I; try (destruct (IH I) as [X Y]; rewrite conn_app; split; [now apply Up|now apply begun1_more]).
  injection I as -> ->. rewrite conn_app. split; [now apply Up|now apply begun1_more].
Qed.
Lemma told_front t e : Told (t ++ [e]) -> Told t.
Proof. intros R. inversion R as [E|t0 src R0 _ E|t0 v ks R0 _ _ E|t0 e0 R0 _ E|t0 p n R0 _ _ E]; [destruct t; discriminate E|..]; apply app_inj_tail in E as [-> _]; exact R0. Qed.

(** ** Any rules by which nothing is empty *)
Section Free.
Variables (g : rules) (cc : ccfg) (sc : scfg).
Hypothesis Pl : TRMade.Plain_ g.
Local Abbreviation Run := (GRun g cc sc).
Local Abbreviation Bound := (TRMade.Bound_g g cc sc).
Lemma grun_text c b : Run c b -> forall x, In x (gens c) -> ri_text x <> [].
Proof.
  assert (F : forall gs, Forall (fun p => snd p <> []) (pairs gs) -> forall x, In x gs -> ri_text x <> []) by (intros gs F x I; unfold pairs in F; rewrite Forall_map, Forall_forall in F; exact (F _ I)).
  induction 1 as [|c b e b' _ IH S]; [intros x []|]. intros x I. unfold gens in *. rewrite flat_map_app in I. apply in_app_or in I as [I|I]; [exact (IH _ I)|]. cbn [flat_map] in I. rewrite app_nil_r in I.
  destruct e; cbn in I; try contradiction; unfold GStep in S; cbn [ruled Gives] in S; destruct S as (S & _).
  - destruct S as (_ & _ & a & _ & S). exact (F _ (TRMade.pn_answer _ Pl _ _ _ _ S) _ I).
  - destruct S as (_ & _ & a & _ & S). exact (F _ (TRMade.pn_switch _ Pl _ _ _ S) _ I).
  - destruct I as [<-|[]]. destruct S as (_ & _ & q & _ & S). exact (TRMade.pn_early _ Pl _ _ _ _ S).
Qed.
Lemma free_shape c b : Run c b -> Shape c.
Proof. intros R. exact (TRMade.grun_shape g _ _ (TRMade.pn_read _ Pl) (TRMade.pn_write _ Pl) _ _ R (grun_text _ _ R)). Qed.
Definition free_facts (c : list xev) := From_ no_for no_none c (Bound c).
Definition free_deeds (c : list xev) := deeds_bound no_for no_none c (Bound c).
Definition side_by (t : list rev1) : side bool unit := Side _ _ (free_facts (conn t)) (free_deeds (conn t)) (fun _ => Takes t) (Made_for t) (Made_none t) none3 none2.
Definition engine_by : engine := Engine rev1 bool unit (fun t => Told t /\ exists b, Run (conn t) b) (fun _ => True) side_by (fun t _ p => p < len (ins ToClient (conn t))) xev conn (fun c => exists b, Run c b).

Lemma bound_on c c' a n : Bound c a n -> Bound (c ++ c') a n.
Proof. intros (t1 & t2 & -> & P). exists t1, (t2 ++ c'). split; [now rewrite app_assoc|exact P]. Qed.
Lemma free_more c c' f : free_facts c f -> free_facts (c ++ c') f.
Proof. intros [H|(a & n & B & E)]; [left|right; exists a, n; split; [now apply bound_on|exact E]]. inversion H as [f0 B W|x q I F|x I F]; subst; [constructor; [exact B|now apply wire_more]|destruct F|destruct F]. Qed.
Lemma asked_by c q j : free_deeds c (Asked q j) <-> exists y, nth_error (begun c) j = Some y /\ q = (true, qi_at y).
Proof. split; [intros H; apply deeds_only in H; [|discriminate]; inversion H as [d B W| |]; subst; inversion W; subst; eauto|intros (y & N & ->); left; constructor; [reflexivity|now constructor]]. Qed.
Lemma free_over c : (exists b, Run c b) -> forall a n, Bound c a n -> 0 < n /\ exists i y, nth_error (begun c) i = Some y /\ qi_at y <= a < qi_at y + len (qi_text y).
Proof. intros (b & R) a n B. exact (TRMade.pledged_over g cc sc c b a n (TRMade.pn_read _ Pl) (free_shape _ _ R) R B). Qed.
Lemma free_breach c : (exists b, Run c b) -> (Breach (free_facts c) <-> Desync (free_deeds c)).
Proof. intros (b & R). apply breach_exact; [exact (free_shape _ _ R)|apply free_over; eauto]. Qed.
Lemma free_front c c' : (exists b, Run (c ++ c') b) -> exists b, Run c b.
Proof. intros (b & R). exact (reply_split _ _ _ _ _ _ R). Qed.
Lemma one_at c b i j y y' : Run c b -> nth_error (begun c) i = Some y -> nth_error (begun c) j = Some y' -> qi_at y = qi_at y' -> i = j.
Proof. intros R N N' E. pose proof (free_shape _ _ R) as Sh. pose proof (h_ask _ Sh _ _ N). pose proof (h_ask _ Sh _ _ N'). apply (h_one _ Sh (qi_at y)); [exists y|exists y']; (split; [assumption|lia]). Qed.

Section Side_.
Variables (t : list rev1) (b : cconn * sconn).
Hypothesis T : Told t.
Hypothesis R : Run (conn t) b.
Lemma octet_by p n : Takes t p n -> exists k, Octet t p k.
Proof.
  intros U. destruct (told_uses _ _ _ T U) as ((i & a & z & f & s & I & L) & _). destruct (h_file _ (free_shape _ _ R) _ _ _ _ _ I) as [_ Lw]. unfold Octet. destruct (nth_error (labels t) p) as [k|] eqn:N; [eauto|]. apply nth_error_None in N. rewrite (told_len _ T) in N. lia.
Qed.
Lemma cause_by p k : Octet t p k -> (exists j q, Made_for t tt p q /\ free_deeds (conn t) (Asked q j) /\ Right t k j) \/ Made_none t tt p.
Proof.
  intros O. pose proof (told_made _ _ T (nth_error_In _ _ O)) as L. destruct (nth_error (makes t) k) as [[j|]|] eqn:M; [left|right; now exists k|apply nth_error_None in M; lia].
  pose proof (told_begun _ _ _ T M) as B. destruct (nth_error (begun (conn t)) j) as [y|] eqn:N; [|apply nth_error_None in N; unfold Begun1 in B; lia]. exists j, (true, qi_at y). split; [exists k, j, y; auto|]. split; [apply asked_by; eauto|exact M].
Qed.
Lemma stray_by p k n : Takes t p n -> Octet t p k -> ~ Right t k n -> Stray_on (side_by t).
Proof. intros U O N. exists tt, p, n. split; [exact U|]. destruct (cause_by _ _ O) as [(j & q & F & A & Rj)|F]; [right; exists q, j; repeat split; auto; now intros ->|now left]. Qed.
Theorem fair_by : Fair (side_by t).
Proof.
  constructor; cbn [side_by s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - intros f [H|(a & n & _ & ->)]; [|exact I]. inversion H as [f0 B W|x q I0 F|x I0 F]; subst; [|destruct F|destruct F]. exact (wire_in (conn t) _ H).
  - intros d [H|(a & n & _ & ->)]; [exact (wire_plain _ _ H)|exact I].
  - apply bound_exact; [exact (free_shape _ _ R)|apply free_over; eauto].
  - intros x p q (k & j & y & O & M & N & ->). exists j. split; [apply asked_by; eauto|]. split; [intros n A; apply asked_by in A as (y' & N' & E); injection E as E; symmetry; exact (one_at _ _ _ _ _ _ R N N' E)|]. split.
    + exists (Claim (Some j) true (qi_at y) (qi_at y + len (qi_text y)) TRCommon.Whole true). split; [left; constructor; [reflexivity|now constructor]|]. split; [reflexivity|]. split; [|reflexivity]. unfold Some_unit. cbn. pose proof (h_ask _ (free_shape _ _ R) _ _ N). lia.
    + intros d n [H|(a & m & _ & [= ->])] Q W; [|discriminate W]. inversion H as [f B Wi| |]; subst. inversion Wi; subst; unfold c_at in Q; cbn in Q, W; try discriminate Q; try discriminate W. injection Q as Q. injection W as <-. symmetry. eapply one_at; eauto.
  - intros ? ? ? ? [].
  - intros _ x p n n' U U'. destruct (Nat.eq_dec n n') as [E|N]; [now left|right; right]. destruct (octet_by _ _ U) as (k & O). destruct (right_dec t k n) as [Y|Y]; [apply (stray_by p k n' U' O)|exact (stray_by p k n U O Y)]. unfold Right in *. congruence.
  - intros _ x p n U. destruct (octet_by _ _ U) as (k & O). destruct x. destruct (cause_by _ _ O) as [(j & q & F & _)|F]; eauto.
  - intros x p q q' (k & j & y & O & M & N & ->) (k' & j' & y' & O' & M' & N' & ->). unfold Octet, Right in *. assert (k' = k) as -> by congruence. assert (j' = j) as -> by congruence. congruence.
  - intros x p q (k & j & y & O & M & _) (k' & O' & M'). unfold Octet, Right in *. congruence.
  - intros q q' j (y & N & ->)%asked_by (y' & N' & ->)%asked_by. congruence.
  - intros q i j (y & N & ->)%asked_by (y' & N' & E)%asked_by. injection E as E. exact (one_at _ _ _ _ _ _ R N N' E).
  - intros q j c (y & N & ->)%asked_by [H|(a & m & _ & [= ->])] E S; [|reflexivity]. inversion H as [f B W| |]; subst. inversion W; subst; cbn in *; try discriminate E; reflexivity.
Qed.
Lemma made_by x p : Is_made (side_by t) x p <-> p < len (labels t).
Proof.
  split.
  - intros [(q & k & j & y & O & _)|(k & O & _)]; apply nth_error_Some; unfold Octet in O; congruence.
  - intros L. destruct (nth_error (labels t) p) as [k|] eqn:N; [|apply nth_error_None in N; lia]. destruct x. destruct (cause_by _ _ N) as [(j & q & F & _)|F]; [left; eauto|now right].
Qed.
Lemma came_by p : p < len (ins ToClient (conn t)) -> p < len (labels t).
Proof. intros L. rewrite (told_len _ T). destruct (reply_octets _ _ _ ToClient _ _ R) as (_ & _ & z & B). unfold wrote_. rewrite B, length_app. lia. Qed.
End Side_.
Lemma grows_by t t' : Grows (side_by t) (side_by (t ++ t')).
Proof.
  constructor; cbn [side_by s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - intros f. rewrite conn_app. apply free_more.
  - intros q j H. apply asked_by in H as (y & N & ->). apply asked_by. exists y. split; [|reflexivity]. rewrite conn_app, TRLinks.begun_app. now apply TRLinks.nth_more.
  - intros _ p n U. apply in_or_app. now left.
  - intros x p q (k & j & y & O & M & N & ->). exists k, j, y. unfold Octet, Right in *. rewrite labels_app, makes_app, conn_app, TRLinks.begun_app. repeat split; auto using TRLinks.nth_more.
  - intros x p (k & O & M). exists k. unfold Octet in *. rewrite labels_app, makes_app. auto using TRLinks.nth_more.
  - intros _ p n [].
  - intros _ p [].
Qed.
Lemma run_by_front t t' : g_run engine_by (t ++ t') -> g_run engine_by t.
Proof.
  cbn [g_run engine_by]. intros [T R]. rewrite conn_app in R. split; [|exact (free_front _ _ R)]. clear R. induction t' as [|e t' IH] using rev_ind; [now rewrite app_nil_r in T|]. rewrite app_assoc in T. exact (IH (told_front _ _ T)).
Qed.
Theorem lawful_by : Lawful engine_by.
Proof.
  constructor; cbn [g_ev g_L g_X g_good g_side g_came g_base g_conn g_base_run engine_by].
  - split; [constructor|exists jfresh; constructor].
  - intros j (q & H). apply asked_by in H as (y & N & _). destruct j; discriminate N.
  - intros x p [(q & k & j & y & O & _)|(k & O & _)]; unfold Octet in O; destruct p; discriminate O.
  - exact run_by_front.
  - auto.
  - intros t (T & b & R) _. exact (fair_by _ _ T R).
  - intros t t' _. apply grows_by.
  - intros t j _. unfold Is_asked. destruct (nth_error (begun (conn t)) j) as [y|] eqn:N; [left; eexists; apply asked_by; eauto|right]. intros (q & H). apply asked_by in H as (y & N' & _). congruence.
  - intros t x p (T & b & R). rewrite (made_by _ T). destruct (Nat.lt_ge_cases p (len (labels t))); [now left|right; lia].
  - intros t x p (T & b & R) _ _ C. apply (made_by _ T). exact (came_by _ _ T R _ C).
  - intros t t' _ p _ L. rewrite conn_app. unfold ins in *. rewrite flat_map_app, length_app. lia.
  - intros t t' (T & R) _ D. change (Desync (free_deeds (conn (t ++ t')))). rewrite conn_app in *. apply (free_breach _ R). apply (free_breach _ (free_front _ _ R)) in D. exact (breach_more _ _ (free_more _ _) D).
  - intros t (T & R). exact R.
  - reflexivity.
  - intros t e (T & b & R) (b' & Rb). destruct (writes e) eqn:W; [|exists [ROf e]; split; [split; [now constructor|rewrite conn_app; eauto]|now rewrite conn_app]].
    assert (V : exists v, e = XsWrite v) by (destruct e; try discriminate W; eexists; reflexivity). destruct V as (v & ->).
    exists [RMake None; RWrite v (repeat (len (makes t)) (len v))]. split; [|now rewrite conn_app]. split; [|rewrite conn_app; eauto].
    change [RMake None; RWrite v (repeat (len (makes t)) (len v))] with ([RMake None] ++ [RWrite v (repeat (len (makes t)) (len v))]). rewrite app_assoc. constructor; [constructor; [exact T|discriminate]|apply repeat_length|].
    apply Forall_forall. intros k I. apply repeat_spec in I as ->. rewrite makes_app, length_app. cbn. lia.
Qed.
End Free.

(** ** The past desyncs at an intermediary *)
(** A desync of the messages on any one connection by such rules is one of
    the whole, whatever is on record of the sources. *)
Theorem past_linked (a : engine) (La : Lawful a) g cc sc (Pl : TRMade.Plain_ g) t c0 : JRun a (engine_by g cc sc) t -> Goods a (engine_by g cc sc) t ->
  Said_wrong (conn (ups a (engine_by g cc sc) c0 t)) -> Link_desync a (engine_by g cc sc) t.
Proof.
  intros J G S. apply (link_is _ _ La (lawful_by g cc sc Pl) _ J G). right. left. exists c0.
  apply (side_desync _ (g_fair _ (lawful_by g cc sc Pl) _ (jrun_up _ _ (lawful_by g cc sc Pl) _ c0 J) I)). left. apply (acts_desync _ _ _ _ (f_plain _ (g_fair _ (lawful_by g cc sc Pl) _ (jrun_up _ _ (lawful_by g cc sc Pl) _ c0 J) I))). left. left.
  refine (message_less _ _ _ S). intros d P H. left. constructor; [now destruct d|exact H].
Qed.
