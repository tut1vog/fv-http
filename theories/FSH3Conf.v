(** * FS-III-A, FS45, FS50: the conformance of an HTTP/3 connection

    [Conf v r cfg c]: [c] is an execution of the transport in which each
    end conforms by its own events ([FSH3Local.EndConf]).

    - [conf_front]: then so is every beginning of it, before the SETTINGS
      as after;
    - [ends_conf], [conf_mix]: an end that conforms does so whatever the
      other one is held to;
    - [conf_consistent], [conf_sound]: with both ends conforming, every
      unit that is read is the one that was written, and every field
      section is decoded to the fields that the writer meant.  Nothing is
      assumed of the two SETTINGS, which may not have been read yet;
    - [conf_fit]: when both have been read, it is an execution of
      [HSH3Fit.H3Fit], so what is proved over that domain holds of it;
    - [conf_mono]: a higher demand or a narrower reading leaves fewer
      executions. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3ControlSettings HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXH3Free HFXH3Units HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap HFXH3Static HFXConform HFXBudget HFXH3End HFXBackH3 HSH3Dom HSH3Fit TRConn3 FSH3Local.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition Conf_ (o : bool) (v : side -> level) (r : timing) (cfg : config) (c : list cev) : Prop := (exists s, CRun c s) /\ forall w, EndConf_ o (v w) r cfg w (own w c).
Abbreviation Conf := (Conf_ true).

Theorem conf_front {ord : bool} v r cfg a b : Conf_ ord v r cfg (a ++ b) -> Conf_ ord v r cfg a.
Proof. intros ((s & R) & C). split; [exact (crun_split _ _ _ R)|]. intros w. specialize (C w). rewrite own_app in C. exact (end_front _ _ _ _ _ _ C). Qed.
Theorem ends_conf {ord : bool} v r cfg c s : CRun c s -> EndConf_ ord (v AtClient) r cfg AtClient (own AtClient c) -> EndConf_ ord (v AtServer) r cfg AtServer (own AtServer c) -> Conf_ ord v r cfg c.
Proof. intros R A B. split; [now exists s|]. intros []; [exact A|exact B]. Qed.
Theorem conf_mix {ord : bool} v r v' r' cfg c : Conf_ ord v r cfg c -> Conf_ ord v' r' cfg c -> Conf_ ord (fun w => match w with AtClient => v AtClient | AtServer => v' AtServer end) r' cfg c.
Proof. intros (R & A) (_ & B). split; [exact R|]. intros []; [exact (client_any _ _ _ _ _ (A AtClient))|exact (B AtServer)]. Qed.
Definition conf_le (v : side -> level) (r : timing) (v' : side -> level) (r' : timing) : Prop := (forall w, lle (v w) (v' w) = true) /\ rle r r' = true.
Theorem conf_mono {ord : bool} v r v' r' cfg c : conf_le v r v' r' -> Conf_ ord v r cfg c -> Conf_ ord v' r' cfg c.
Proof. intros [V R] (X & C). split; [exact X|]. intros w. exact (end_wider _ _ _ _ _ _ _ (V w) R (C w)). Qed.

(** ** What an end's own events say of the whole *)
Lemma end_parts {ord : bool} v r cfg w c : EndConf_ ord v r cfg w (own w c) -> exists m b, (exists p q o, Out p q m b w (xs c) o) /\ (exists p q i, In_ p q (fst (cfg w)) (snd (cfg w)) w (xs c) i) /\ Final w (xs c) /\ EarlyStatic w (xs c) /\
  each (step_ok_ ord v r m b (fst (cfg w)) (snd (cfg w)) w) [] (own w c) = true.
Proof.
  unfold EndConf_. destruct (cfg w) as [d e]. rewrite xs_own. intros (m & b & (p & q & o & O) & (p' & q' & i & I) & F & E & S). exists m, b. pose proof (proj1 (out_own _ _ _ _ _ _ _) O) as O1. pose proof (proj1 (in_own _ _ _ _ _ _ _) I) as I1. cbn [fst snd]. split; [exists p, q, o; exact O1|]. split; [exists p', q', i; exact I1|]. split; [exact (final_own _ _ F)|]. split; [exact (early_own _ _ E)|exact S].
Qed.
Lemma each_event f w x c : each f [] (own w c) = true -> by_x w x = true -> In x (xs c) -> exists a b, own w c = a ++ CX x :: b /\ f a (CX x) = true.
Proof.
  intros E B I. assert (J : In (CX x) (own w c)).
  { unfold xs in I. apply in_flat_map in I as ([y|u i|u i] & I & J); cbn in J; try tauto. destruct J as [->|[]]. apply filter_In. split; [exact I|exact B]. }
  apply in_split in J as (a & b & J). exists a, b. split; [exact J|]. rewrite J in E. exact (each_at _ _ _ _ E).
Qed.

Lemma control_kind sid (l : list (bytes * unit3)) : len l = 1 -> kind_after (kind0 sid) l = Typed Control -> exists x, l = [(x, UType 0)].
Proof.
  destruct l as [|[x u] [|y l]]; try discriminate. intros _. unfold kind_after, kind0. cbn [fold_left snd]. destruct (direction_of sid); cbn; [discriminate|].
  destruct u as [ty|f|y|f]; try discriminate. destruct ty as [|[|[|[|ty]]]]; try discriminate. eauto.
Qed.
Lemma frame_sets u k n g byes pairs : frame_ok u k n g byes (FSettings pairs) = true -> k = Typed Control /\ n = 1 /\ g pairs = true.
Proof. unfold frame_ok. destruct k as [|k]; [discriminate|]. destruct k; cbn; try discriminate. rewrite andb_true_iff, Nat.eqb_eq. tauto. Qed.
Lemma heard_in w sid t txt u : In (txt, u) (heard w sid t) <-> In (XRead w sid txt u) t.
Proof.
  unfold heard. rewrite in_flat_map. split.
  - intros (e & I & J). destruct e; cbn in J; try tauto. destruct (lane_cases who w sid0 sid) as [[Q [-> ->]]|[Q _]]; rewrite Q in J; [|destruct J]. destruct J as [J|[]]. now injection J as -> ->.
  - intros I. eexists. split; [exact I|]. cbn. rewrite same_side_refl, Nat.eqb_refl. now left.
Qed.
Lemma said_in w sid t txt u : In (txt, u) (said w sid t) <-> exists fs, In (XSay w sid txt u fs) t.
Proof.
  unfold said. rewrite in_flat_map. split.
  - intros (e & I & J). destruct e; cbn in J; try tauto. destruct (lane_cases who w sid0 sid) as [[Q [-> ->]]|[Q _]]; rewrite Q in J; [|destruct J]. destruct J as [J|[]]. injection J as -> ->. eauto.
  - intros (fs & I). eexists. split; [exact I|]. cbn. rewrite same_side_refl, Nat.eqb_refl. now left.
Qed.
Lemma own_heard_ w sid c : heard w sid (xs (own w c)) = heard w sid (xs c). Proof. rewrite xs_own. apply ownx_heard. Qed.
Lemma own_said_ w sid c : said w sid (xs (own w c)) = said w sid (xs c). Proof. rewrite xs_own. apply ownx_said. Qed.
Section Steps.
Context {ord : bool}.
Variables (v : level) (r : timing) (m b d e : nat) (w : side) (c : list cev).
Hypothesis S : each (step_ok_ ord v r m b d e w) [] (own w c) = true.
Lemma sets_read sid txt pairs : In (XRead w sid txt (UFrame (FSettings pairs))) (xs c) -> on_control (heard w sid (xs c)) pairs /\ adopts m b pairs = true.
Proof.
  intros I. destruct (each_event _ _ (XRead w sid txt (UFrame (FSettings pairs))) _ S (same_side_refl w) I) as (a & z & E & K). cbn [step_ok_] in K. unfold read_ok in K. cbv zeta in K. apply andb_true_iff in K as [_ K]. apply frame_sets in K as (K & L & A).
  destruct (control_kind _ _ L K) as (x0 & H). split; [|exact A]. exists x0, txt. rewrite <- own_heard_, E, xs_app, heard_app, H. change (xs (CX (XRead w sid txt (UFrame (FSettings pairs))) :: z)) with ([XRead w sid txt (UFrame (FSettings pairs))] ++ xs z). rewrite heard_app, heard_one, same_side_refl, Nat.eqb_refl. auto.
Qed.
Lemma sets_said sid txt pairs fs : In (XSay w sid txt (UFrame (FSettings pairs)) fs) (xs c) -> on_control (said w sid (xs c)) pairs /\ announces d e pairs = true.
Proof.
  intros I. destruct (each_event _ _ (XSay w sid txt (UFrame (FSettings pairs)) fs) _ S (same_side_refl w) I) as (a & z & E & K). cbn [step_ok_] in K. unfold say_ok in K. cbv zeta in K. rewrite !andb_true_iff in K. destruct K as [[[_ K] _] _]. apply frame_sets in K as (K & L & A).
  destruct (control_kind _ _ L K) as (x0 & H). split; [|exact A]. exists x0, txt. rewrite <- own_said_, E, xs_app, said_app, H. change (xs (CX (XSay w sid txt (UFrame (FSettings pairs)) fs) :: z)) with ([XSay w sid txt (UFrame (FSettings pairs)) fs] ++ xs z). rewrite said_app, said_one, same_side_refl, Nat.eqb_refl. auto.
Qed.
Lemma on_read sid pairs : on_control (heard w sid (xs c)) pairs -> adopts m b pairs = true.
Proof. intros (x0 & x1 & _ & N). apply nth_error_In, heard_in in N. exact (proj2 (sets_read _ _ _ N)). Qed.
Lemma on_said sid pairs : on_control (said w sid (xs c)) pairs -> announces d e pairs = true.
Proof. intros (x0 & x1 & _ & N). apply nth_error_In, said_in in N as (fs & N). exact (proj2 (sets_said _ _ _ _ N)). Qed.
Lemma cx_in x l : In x (xs l) -> In (CX x) l.
Proof. intros H. unfold xs in H. apply in_flat_map in H as ([y|? ?|? ?] & H & J); cbn in J; try tauto. destruct J as [->|[]]. exact H. Qed.
Lemma first_ctl l1 l2 i x fs j y fs' : own w c = l1 ++ CX (XSay w i x (UType 0) fs) :: l2 -> ~ In (XSay w j y (UType 0) fs') (xs l1).
Proof.
  intros E K. rewrite E in S. pose proof (each_at _ _ _ _ S) as H. cbn [step_ok_] in H. unfold say_ok in H. cbv zeta in H. rewrite !andb_true_iff in H. destruct H as [[[_ H] _] _]. cbn in H. apply negb_true_iff in H.
  apply Bool.diff_true_false. rewrite <- H. symmetry. apply existsb_exists. eexists. split; [exact K|]. cbn. now rewrite same_side_refl.
Qed.
Lemma one_ctl : OneControl w (xs c).
Proof.
  intros i j (x & l & E) (y & l' & E'). assert (I : In (x, UType 0) (said w i (xs c))) by (rewrite E; now left). assert (J : In (y, UType 0) (said w j (xs c))) by (rewrite E'; now left).
  rewrite <- own_said_ in I, J. apply said_in in I as (fs & I), J as (fs' & J). apply cx_in, in_split in I as (a & z & Ea). rewrite Ea, xs_app in J. apply in_app_or in J as [J|J]; [destruct (first_ctl _ _ _ _ _ _ _ _ Ea J)|].
  change (xs (CX (XSay w i x (UType 0) fs) :: z)) with (XSay w i x (UType 0) fs :: xs z) in J. destruct J as [J|J]; [now injection J|]. exfalso.
  apply cx_in, in_split in J as (a' & z' & ->). refine (first_ctl (a ++ CX (XSay w i x (UType 0) fs) :: a') z' _ _ _ i x fs _ _); [rewrite Ea, <- app_assoc; reflexivity|]. rewrite xs_app. apply in_or_app. right. now left.
Qed.
End Steps.

(** ** The values *)
Lemma banned_is i : banned i = true <-> prohibited_setting i.
Proof. unfold banned, prohibited_setting. rewrite existsb_exists. split; [intros (x & I & E); apply Nat.eqb_eq in E; now subst|intros I; exists i; split; [exact I|apply Nat.eqb_refl]]. Qed.
Lemma clean_is l : clean l = true -> forall i x, In (i, x) l -> ~ prohibited_setting i.
Proof. intros C i x I P. apply banned_is in P. pose proof (proj1 (forallb_forall _ _) C _ I) as Q. change (negb (banned i) = true) in Q. rewrite P in Q. discriminate Q. Qed.
Lemma nodupb_is l : nodupb l = true -> NoDup l.
Proof.
  induction l as [|x l IH]; intros N; [constructor|]. cbn in N. apply andb_true_iff in N as [A B]. constructor; [|auto]. intros I. apply negb_true_iff in A. apply Bool.diff_true_false. rewrite <- A. symmetry. apply existsb_exists. exists x. split; [exact I|apply Nat.eqb_refl].
Qed.
Lemma takes_is l i x : NoDup (map fst l) -> takes_ l i x = true -> values l i = [x] \/ values l i = [] /\ x = 0.
Proof.
  intros N. pose proof (values_nodup _ i N) as L. unfold takes_. destruct (values l i) as [|y [|z ys]]; cbn in *; [rewrite Nat.eqb_eq; auto| |lia]. rewrite orb_false_r, Nat.eqb_eq. intros ->. auto.
Qed.
Lemma takes_same l i x y : NoDup (map fst l) -> takes_ l i x = true -> takes_ l i y = true -> x = y.
Proof. intros N A B. destruct (takes_is _ _ _ N A) as [A'|[A' ->]], (takes_is _ _ _ N B) as [B'|[B' ->]]; congruence. Qed.
Lemma told_same d e m b l : announces d e l = true -> adopts m b l = true -> m = d /\ b = e.
Proof. unfold announces, adopts. rewrite !andb_true_iff. intros (((N & _) & D) & E) ((_ & M) & B). apply nodupb_is in N. split; eapply takes_same; eassumption. Qed.

(** ** Both ends *)
Definition reads_sets (w : side) (t : list xev) : bool := existsb (fun e => match e with XRead v _ _ u => same_side v w && is_set u | _ => false end) t.
Lemma unsettled_if w t : reads_sets w t = false -> Unsettled w t.
Proof.
  intros N sid pairs (x0 & x1 & _ & H). apply nth_error_In, heard_in in H. apply Bool.diff_true_false. rewrite <- N. symmetry. apply existsb_exists. eexists. split; [exact H|]. cbn. now rewrite same_side_refl.
Qed.
Lemma reads_one w t : reads_sets w t = true -> exists sid txt pairs, In (XRead w sid txt (UFrame (FSettings pairs))) t.
Proof.
  intros N. apply existsb_exists in N as (e & I & Q). destruct e; try discriminate Q. apply andb_true_iff in Q as [A B]. apply same_side_iff in A as ->. destruct u as [|[]| |]; try discriminate B. eauto.
Qed.
(** What an end writes under is what its peer announced, from the moment
    it has read it. *)
Lemma settled {ord : bool} v r cfg w c m b m' b' : (exists s, CRun c s) -> each (step_ok_ ord (v w) r m b (fst (cfg w)) (snd (cfg w)) w) [] (own w c) = true ->
  (exists p q i, In_ p q (fst (cfg w)) (snd (cfg w)) w (xs c) i) -> (exists p q o, Out p q m' b' (opposite w) (xs c) o) ->
  each (step_ok_ ord (v (opposite w)) r m' b' (fst (cfg (opposite w))) (snd (cfg (opposite w))) (opposite w)) [] (own (opposite w) c) = true ->
  reads_sets w (xs c) = true -> m = fst (cfg (opposite w)) /\ b = snd (cfg (opposite w)) /\ exists sid pairs, on_control (heard w sid (xs c)) pairs /\ on_control (said (opposite w) sid (xs c)) pairs.
Proof.
  intros (s & R) S (p & q & i & I) (p' & q' & o & O) S' N. apply reads_one in N as (sid & txt & pairs & N). destruct (sets_read _ _ _ _ _ _ _ _ S _ _ _ N) as [Ch A].
  rewrite <- (opposite_twice w) in I. pose proof (units_agree _ _ _ _ _ _ _ _ _ _ _ _ _ (crun_x _ _ R) O I sid) as U. rewrite opposite_twice in U.
  pose proof (on_control_prefix _ _ _ U Ch) as Ca. destruct (told_same _ _ _ _ _ (on_said _ _ _ _ _ _ _ _ S' _ _ Ca) A) as [-> ->]. eauto 6.
Qed.
Theorem conf_consistent {ord : bool} v r cfg c : Conf_ ord v r cfg c -> forall w, Consistent3 w (xs c).
Proof.
  intros (R & C) w. destruct (end_parts _ _ _ _ _ (C w)) as (m & b & O & I & F & E & S), (end_parts _ _ _ _ _ (C (opposite w))) as (m' & b' & O' & I' & F' & E' & S').
  destruct (reads_sets w (xs c)) eqn:N.
  - destruct (settled _ _ _ _ _ _ _ _ _ R S I O' S' N) as (-> & -> & _). destruct R as (s & R). destruct O as (p & q & o & O), I' as (p' & q' & i' & I'), O' as (p2 & q2 & o2 & O'), I as (p3 & q3 & i3 & I).
    refine (consistent_independent _ _ w _ _ _ _ _ _ _ _ _ (crun_x _ _ R) O I' _ _ F'); [exists p2, q2, m', b', o2; exact O'|exists p3, q3; do 3 eexists; exact I].
  - destruct (E (xs c) [] (eq_sym (app_nil_r _)) (unsettled_if _ _ N)) as (p & q & o0 & O0). destruct R as (s & R). destruct I' as (p' & q' & i' & I'). exact (static_consistent _ _ w _ _ _ _ _ _ _ _ _ (crun_x _ _ R) O0 I').
Qed.
Lemma units_full p k l x : Units p k l -> In x l -> fst x <> [].
Proof. intros U. induction U as [|k txt u l H U IH]; [intros []|]. intros [<-|I]; [|auto]. cbn. intros ->. exact (unit_nonempty _ _ _ _ H). Qed.
Lemma said_full {ord : bool} v r cfg w c : EndConf_ ord v r cfg w (own w c) -> forall i x, In x (said w i (xs c)) -> fst x <> [].
Proof. intros C i x I. destruct (end_parts _ _ _ _ _ C) as (m & b & (p & q & o & O) & _). exact (units_full _ _ _ _ (proj1 (out_units _ _ _ _ _ _ _ O i)) I). Qed.
Lemma heard_full {ord : bool} v r cfg w c : EndConf_ ord v r cfg w (own w c) -> forall i x, In x (heard w i (xs c)) -> fst x <> [].
Proof. intros C i x I. destruct (end_parts _ _ _ _ _ C) as (m & b & _ & (p & q & o & O) & _). exact (units_full _ _ _ _ (proj1 (in_units _ _ _ _ _ _ _ O i)) I). Qed.
Theorem conf_sound {ord : bool} v r cfg c : Conf_ ord v r cfg c -> forall w, Sound3 w (xs c).
Proof. intros C w. split; [exact (conf_consistent _ _ _ _ C w)|]. destruct C as (_ & C). exact (said_full _ _ _ _ _ (C w)). Qed.

(** ** When both SETTINGS have been read *)
Lemma adopts_both_ w sid t m b pairs : on_control (heard w sid t) pairs -> adopts m b pairs = true -> AdoptsBoth w sid t m b.
Proof.
  intros Ch A. unfold adopts in A. rewrite !andb_true_iff in A. destruct A as [[Cl M] B].
  exists pairs, (fun _ => False), (fun i => match i with 1 => Some m | 7 => Some b | 6 => hd_error (values pairs 6) | _ => None end). split; [exact Ch|]. split; [|auto].
  constructor; [exact (clean_is _ Cl)|].
  assert (T : forall i x y, takes_ pairs i x = true -> default_value i = Some 0 -> y = Some x -> match values pairs i with [] => y = default_value i | z :: zs => In y (map (@Some nat) (z :: zs)) end).
  { intros i x y T D ->. unfold takes_ in T. destruct (values pairs i) as [|z zs]; [apply Nat.eqb_eq in T as ->; now rewrite D|]. apply existsb_exists in T as (q & I & Q). apply Nat.eqb_eq in Q as <-. now apply in_map. }
  intros i. split.
  - intros [Ba|(_ & _ & _ & [])]. destruct Ba as [<-|[<-|[<-|[]]]].
    + exact (T 1 m _ M eq_refl eq_refl).
    + destruct (values pairs 6); [reflexivity|now left].
    + exact (T 7 b _ B eq_refl eq_refl).
  - intros N. destruct i as [|[|[|[|[|[|[|[|i]]]]]]]]; try reflexivity; destruct N; left; cbn; tauto.
Qed.
Lemma says_both_ w sid t d e pairs : on_control (said w sid t) pairs -> announces d e pairs = true -> AnnouncesBoth w sid t d e.
Proof.
  intros Ca A. unfold announces in A. rewrite !andb_true_iff in A. destruct A as [[[N Cl] D] E]. apply nodupb_is in N. exists pairs, True. split; [exact Ca|]. split; [split; [exact N|]; split; [exact (clean_is _ Cl)|now right]|]. split; [exact (takes_is _ _ _ N D)|exact (takes_is _ _ _ N E)].
Qed.
Lemma ids_ok {ord : bool} v r cfg c : Conf_ ord v r cfg c -> forall i, In i (sids (xs c)) -> in_range i.
Proof.
  intros (_ & C) i I. unfold sids in I. apply in_flat_map in I as (x & I & J). destruct (sid_of x) as [j|] eqn:E; [|destruct J]. destruct J as [->|[]].
  assert (H : exists w, by_x w x = true /\ (forall a w' r' m b d e, step_ok_ ord w' r' m b d e w a (CX x) = true -> lane_ok w i = true \/ lane_ok (opposite w) i = true)).
  { destruct x; try discriminate E; injection E as ->;
      [exists who|exists (opposite w)|exists who|exists who|exists who|exists who]; (split; [cbn; rewrite ?opposite_twice; apply same_side_refl|]); intros a w' r' m' b' d' e' K; cbn [step_ok_] in K; unfold say_ok, read_ok in K; cbv zeta in K; rewrite ?opposite_twice; rewrite ?andb_true_iff in K; tauto. }
  destruct H as (w & B & H). destruct (end_parts _ _ _ _ _ (C w)) as (m & b & _ & _ & _ & _ & S). destruct (each_event _ _ _ _ S B I) as (a & z & _ & K). apply H in K.
  assert (L : forall w', lane_ok w' i = true -> in_range i) by (intros w' L; unfold lane_ok in L; apply andb_true_iff in L as [L _]; apply Z.ltb_lt in L; unfold in_range; lia). destruct K as [K|K]; exact (L _ K).
Qed.
Theorem conf_fit {ord : bool} v r cfg c s : Conf_ ord v r cfg c -> CRun c s -> (forall w, reads_sets w (xs c) = true) -> H3Fit (xs c) s (fst (cfg AtServer)) (snd (cfg AtServer)) (fst (cfg AtClient)) (snd (cfg AtClient)).
Proof.
  intros C R N. assert (B : forall w, H3Budgeted w (xs c) (fst (cfg (opposite w))) (snd (cfg (opposite w))) (fst (cfg w)) (snd (cfg w))).
  { intros w. destruct C as (_ & C). destruct (end_parts _ _ _ _ _ (C w)) as (m & b & O & I & F & E & S), (end_parts _ _ _ _ _ (C (opposite w))) as (m' & b' & O' & I' & F' & E' & S').
    destruct (settled _ _ _ _ _ _ _ _ _ (ex_intro _ s R) S I O' S' (N w)) as (-> & -> & sid & pairs & Ch & _).
    assert (O2 : exists p q o, Out p q (fst (cfg (opposite w))) (snd (cfg (opposite w))) (opposite (opposite w)) (xs c) o) by (rewrite opposite_twice; exact O). assert (S2 : each (step_ok_ ord (v (opposite (opposite w))) r (fst (cfg (opposite w))) (snd (cfg (opposite w))) (fst (cfg (opposite (opposite w)))) (snd (cfg (opposite (opposite w)))) (opposite (opposite w))) [] (own (opposite (opposite w)) c) = true) by (rewrite opposite_twice; exact S).
    destruct (settled _ _ _ _ _ _ _ _ _ (ex_intro _ s R) S' I' O2 S2 (N (opposite w))) as (_ & _ & sid' & pairs' & _ & Ca). rewrite opposite_twice in Ca.
    split; [exact O|]. split; [exact I|]. split; [exact F|]. split; [exact (one_ctl _ _ _ _ _ _ _ _ S)|].
    split; [exists sid'; exact (says_both_ _ _ _ _ _ _ Ca (on_said _ _ _ _ _ _ _ _ S _ _ Ca))|]. split; [exists sid; exact (adopts_both_ _ _ _ _ _ _ Ch (on_read _ _ _ _ _ _ _ _ S _ _ Ch))|exact E]. }
  split; [split; [exact (crun_x _ _ R)|exact (ids_ok _ _ _ _ C)]|exact (B AtClient)|exact (B AtServer)].
Qed.
