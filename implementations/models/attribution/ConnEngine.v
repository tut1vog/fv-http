(** * DELTA-IV (B2): the connection behind the interface of SD 2.1

    [TRLink.Lawful] is what SD 2.1 asks of a kind of connection before it
    composes an intermediary of it.

    - [conn_engine], [conn_lawful]: a connection of [ConnRun], with an orderly
      proxy and any source, is such a kind.  Nothing is asked of the cuts:
      a run with a desync is a run too.  The base of the engine is the run
      with its labels, so that [TRLink.link_all] does not say here that the
      labels can be had for every run of a wire;
    - [upstream_is], [upstream_once]: an intermediary with these as its
      connections to the source, and any lawful kind towards the client:
      where there is a desync;
    - [upstream_source] (B2-02): what a client's octet was taken from was made
      for the request that was sent for it, with the numbers of the proxy;
    - [conn_stays]: a desync of the connection stays. *)
From Stdlib Require Import List Bool Arith Lia.
From DMSource Require Import EarlyConn EarlyFacts EarlyExact.
From FvHttp Require Import TRCommon TROrigin TRDesync TRBreach TRUnits TRSpots TRRelay TRLink.
From DMAttr Require Import LineCuts ConnRun ConnSide ConnSafe.
Import ListNotations.
Set Default Goal Selector "!".

Section Engine.
Variables (P : proxy) (S : source).
Hypothesis O : orderly P.
Definition side_of (t : list ev) : side bool unit := conn_side (px t) (sc t).
Definition conn_engine : engine := Engine ev bool unit (crun P S) (fun _ => True) side_of (fun t _ p => p < length (comes (px t))) ev (fun t => t) (crun P S).
Lemma asked_is ph sh q j : CDeeds ph sh (Asked q j) <-> exists a, q = (true, a) /\ asks ph a /\ number ph a = j.
Proof. split; [intros H; inversion H; subst; eauto|intros (a & -> & A & <-); now constructor]. Qed.
Lemma asks_more ph ph' a : asks ph a -> asks (ph ++ ph') a /\ number (ph ++ ph') a = number ph a.
Proof.
  intros [Op L]. unfold asks, number, put_marks in *. rewrite puts_app, lasts_app. split; [split; [now apply opens_more|rewrite length_app; lia]|]. rewrite firstn_app. replace (a - length (lasts (puts ph))) with 0 by lia. cbn. now rewrite app_nil_r.
Qed.
Lemma deeds_more t t' : crun P S (t ++ t') -> forall d, CDeeds (px t) (sc t) d -> CDeeds (px (t ++ t')) (sc (t ++ t')) d.
Proof.
  intros R. destruct (crun_quit _ _ _ _ R) as [Q1 Q2]. rewrite px_app, sc_app.
  assert (G : forall l d, LDeeds (wrote (px t) (sc t) l) (read (px t) (sc t) l) (gone (px t) (sc t) l) d -> LDeeds (wrote (px t ++ px t') (sc t ++ sc t') l) (read (px t ++ px t') (sc t ++ sc t') l) (gone (px t ++ px t') (sc t ++ sc t') l) d).
  { intros [] d H; cbn [wrote read gone] in *; unfold put_marks, read_marks, made_marks, used_marks in *.
    - rewrite puts_app, takes_app, !lasts_app. refine (ldeeds_more _ _ _ _ _ _ _ _ H). intros I. rewrite (Q1 I). split; [reflexivity|apply in_or_app; now left].
    - rewrite emits_app, gots_app, map_app, !finals_app. refine (ldeeds_more _ _ _ _ _ _ _ _ H). intros I. rewrite (Q2 I). split; [reflexivity|apply in_or_app; now left]. }
  intros d H. destruct H as [l a z e H|l a z v H|a A]; [apply CD_put, G, H|apply CD_got, G, H|]. destruct (asks_more _ (px t') _ A) as [A' E]. rewrite <- E. now apply CD_ask.
Qed.
Lemma facts_more t t' : crun P S (t ++ t') -> forall f, CFacts (px t) (sc t) f -> CFacts (px (t ++ t')) (sc (t ++ t')) f.
Proof.
  intros R. destruct (crun_quit _ _ _ _ R) as [Q1 Q2]. rewrite px_app, sc_app. intros f H. destruct H as [l a z e H|a A].
  - apply CF_say. destruct l; cbn [wrote read gone] in *; unfold put_marks, read_marks, made_marks, used_marks in *.
    + rewrite puts_app, takes_app, !lasts_app. refine (lsays_more _ _ _ _ _ _ _ _ _ _ H). intros I. rewrite (Q1 I). split; [reflexivity|apply in_or_app; now left].
    + rewrite emits_app, gots_app, map_app, !finals_app. refine (lsays_more _ _ _ _ _ _ _ _ _ _ H). intros I. rewrite (Q2 I). split; [reflexivity|apply in_or_app; now left].
  - destruct (asks_more _ (px t') _ A) as [A' E]. rewrite <- E. now apply CF_who.
Qed.
Lemma root_in t m a : crun P S t -> nth_error (roots [] (sc t)) m = Some (Some a) -> a < length (put_marks (px t)).
Proof. intros R N. pose proof (crun_sound _ _ O _ R) as So. destruct (root_place _ _ _ (so_takes _ _ So) N) as (i & j & _ & _ & L & _). pose proof (so_read _ _ So). unfold put_marks, lasts. rewrite length_map. lia. Qed.
Lemma side_grows t t' : crun P S (t ++ t') -> Grows (side_of t) (side_of (t ++ t')).
Proof.
  intros R. constructor; cbn [side_of conn_side s_facts s_deeds s_takes s_for s_none s_took s_unsent].
  - exact (facts_more _ _ R).
  - intros q j. exact (deeds_more _ _ R _).
  - intros x p n T. unfold used_for in *. rewrite px_app, claims_app. now apply nth_app.
  - intros x p q (E & N & A). split; [exact E|]. rewrite px_app, sc_app, roots_app. split; [now apply nth_app|]. now apply asks_more.
  - intros x p [N|(a & N & A)]; rewrite px_app, sc_app; unfold made_none; rewrite roots_app; [left; now apply nth_app|right]. exists a. split; [now apply nth_app|]. pose proof (root_in _ _ _ (crun_front _ _ _ _ R) N) as L. intros [Op _]. apply A. split; [|exact L].
    unfold put_marks in *. rewrite puts_app, lasts_app in Op. refine (opens_back _ _ _ _ Op). lia.
  - intros l p n [].
  - intros l p [].
Qed.
Lemma asked_dec t j : Is_asked (side_of t) j \/ ~ Is_asked (side_of t) j.
Proof.
  assert (G : forall k, (exists a, a < k /\ asks (px t) a /\ number (px t) a = j) \/ forall a, a < k -> ~ (asks (px t) a /\ number (px t) a = j)).
  { induction k as [|k [(a & L & H)|IH]]; [right; intros; lia|left; exists a; split; [lia|exact H]|]. destruct (asks_dec (px t) k) as [A|A]; [destruct (Nat.eq_dec (number (px t) k) j) as [E|E]; [left; exists k; auto|]|]; right; intros a L [A' E']; (destruct (Nat.eq_dec a k) as [->|Ne]; [tauto|apply (IH a); [lia|tauto]]). }
  destruct (G (length (put_marks (px t)))) as [(a & _ & A & E)|H]; [left; exists (true, a); apply asked_is; eauto|right]. intros (q & Q). apply asked_is in Q as (a & _ & A & E). exact (H a (proj2 A) (conj A E)).
Qed.
Lemma made_is t x p : crun P S t -> (Is_made (side_of t) x p <-> p < length (emits (sc t))).
Proof.
  intros R. rewrite <- (roots_len (sc t) []). split.
  - intros [(q & _ & N & _)|[N|(a & N & _)]]; exact (nth_low _ _ _ N).
  - intros L. destruct (nth_in _ _ L) as [[a|] N]; [|right; now left]. destruct (asks_dec (px t) a) as [A|A]; [left; now exists (true, a)|right; right; now exists a].
Qed.
Lemma conn_stays t t' : crun P S (t ++ t') -> Desync (s_deeds (side_of t)) -> Desync (s_deeds (side_of (t ++ t'))).
Proof. intros R. exact (desync_more _ _ (deeds_more _ _ R)). Qed.
Theorem conn_lawful : Lawful conn_engine.
Proof.
  constructor; cbn [g_ev g_L g_X g_run g_good g_side g_came g_base g_conn g_base_run conn_engine].
  - constructor.
  - intros j (q & Q). apply asked_is in Q as (a & _ & [_ L] & _). cbn in L. lia.
  - intros x p M. apply (made_is [] x p (C0 _ _)) in M. cbn in M. lia.
  - exact (crun_front P S).
  - auto.
  - intros t R _. exact (run_fair _ _ O _ R).
  - exact side_grows.
  - intros t j _. apply asked_dec.
  - intros t x p R. rewrite (made_is _ x p R). destruct (Nat.lt_ge_cases p (length (emits (sc t)))); [now left|right; lia].
  - intros t x p R _ _ C. apply (made_is _ _ _ R). pose proof (so_come _ _ (crun_sound _ _ O _ R)). lia.
  - intros t t' _ p _ L. rewrite px_app, comes_app, length_app. lia.
  - intros t t' R _. exact (conn_stays _ _ R).
  - auto.
  - reflexivity.
  - intros t e _ R. exists [e]. auto.
Qed.
End Engine.

(** ** An intermediary with such connections to the source *)
Section Upstream.
Variables (a : engine) (P : proxy) (S : source).
Hypothesis La : Lawful a.
Hypothesis O : orderly P.
Local Abbreviation b := (conn_engine P S).
Local Abbreviation Lb := (conn_lawful P S O).
Variable t : list (jev a b).
Hypothesis R : JRun a b t.
Hypothesis G : g_good a (dn a b t).
Lemma goods_here : Goods a b t. Proof. split; [exact G|]. intros c. exact I. Qed.
Lemma up_run c : crun P S (ups a b c t). Proof. exact (jrun_up a b Lb t c R). Qed.
Definition ph_ c := px (ups a b c t).
Definition sh_ c := sc (ups a b c t).
Definition misdrawn : Prop := Misdrawn (g_side a (dn a b t)) (fun c => side_of (ups a b c t)) (snt_ a b t) (drew_ a b t).
Theorem upstream_is : Link_desync a b t <-> Desync_on (g_side a (dn a b t)) \/ (exists c, Conn_desync (ph_ c) (sh_ c)) \/ misdrawn.
Proof. exact (link_is a b La Lb t R goods_here). Qed.
Theorem upstream_core : Core (Link_facts a b t) <-> ~ Desync_on (g_side a (dn a b t)) /\ (forall c, line_ok (ph_ c) (sh_ c) true /\ line_ok (ph_ c) (sh_ c) false /\ attributed (ph_ c) (sh_ c)) /\ ~ misdrawn.
Proof.
  rewrite (link_exact a b La Lb t R goods_here), upstream_is. assert (E : forall c, ~ Conn_desync (ph_ c) (sh_ c) <-> line_ok (ph_ c) (sh_ c) true /\ line_ok (ph_ c) (sh_ c) false /\ attributed (ph_ c) (sh_ c)) by (intros c; exact (safe_is _ _ (crun_sound _ _ O _ (up_run c)))). split.
  - intros N. split; [tauto|]. split; [|tauto]. intros c. apply E. intros D. apply N. eauto.
  - intros (A & B & C) [D|[(c & D)|D]]; [auto|exact (proj2 (E c) (B c) D)|auto].
Qed.
(** The strong source: what is left to show of the connections is that
    their lines are cut the same. *)
Theorem upstream_once : gives begun S -> gives once S -> (Link_desync a b t <-> Desync_on (g_side a (dn a b t)) \/ (exists c l, line_desync (ph_ c) (sh_ c) l) \/ misdrawn).
Proof.
  intros Sb So. rewrite upstream_is. assert (E : (exists c, Conn_desync (ph_ c) (sh_ c)) <-> exists c l, line_desync (ph_ c) (sh_ c) l); [|now rewrite E].
  split; intros (c & D); exists c; [apply (once_exact _ _ O Sb So _ (up_run c)) in D as [D|D]; eauto|apply (once_exact _ _ O Sb So _ (up_run c)); destruct D as ([] & D); auto].
Qed.
(** The weak one, with a rule for the use of a connection. *)
Theorem upstream_late : weak S -> (forall t, crun P S t -> Same_words (px t) (sc t) -> bare_on (px t)) -> (forall c, Same_words (ph_ c) (sh_ c)) -> (Link_desync a b t <-> Desync_on (g_side a (dn a b t)) \/ misdrawn).
Proof. intros W B K. rewrite upstream_is. split; [|tauto]. intros [D|[(c & D)|D]]; [auto|destruct (late_safe _ O _ W B _ (up_run c) (K c) D)|auto]. Qed.
(** An octet that the client uses for its request [n]: each item that it was
    taken from was made for a request of which the proxy has the number
    [j], and that one was sent for [n]. *)
Theorem upstream_source x p n : On_record a b t -> ~ Link_desync a b t -> s_takes (g_side a (dn a b t)) x p n -> exists l, Rec_of a b t x p (Some l) /\
  forall c y m, In (c, (y, m)) l -> exists i j, nth_error (emits (sh_ c)) m = Some i /\ i_cause i = Some j /\ snt_ a b t c j (ClientRequest n).
Proof.
  intros Re N T. destruct (link_source a b La Lb t R goods_here x p n Re N T) as (l & Rl & H). exists l. split; [exact Rl|]. intros c y m I. destruct (H _ _ _ I) as (q & j & (E & Na & As) & A & Sn).
  pose proof (crun_sound _ _ O _ (up_run c)) as So. assert (Nc : ~ Conn_desync (ph_ c) (sh_ c)) by (intros D; apply N, upstream_is; eauto). apply (safe_is _ _ So) in Nc as (Fq & _ & _).
  destruct (root_place _ _ _ (so_takes _ _ So) Na) as (i & j' & Ni & Ci & L & _ & Tr). exists i, j. split; [exact Ni|]. split; [|exact Sn]. rewrite Ci, <- Tr. apply asked_is in A as (z & -> & _ & <-). f_equal. unfold number. f_equal. symmetry.
  refine (fit_firstn _ _ _ _ (proj1 (sound_marks _ _ So)) Fq _). unfold read_marks, lasts. rewrite length_map. exact L.
Qed.
End Upstream.
