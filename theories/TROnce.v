(** * SD-TR: what is sent twice can be left out

    The histories of the first domain say who was given what and not in
    which pieces.  So a history in which an octet is sent twice never
    settles that an execution is out of step: there is one with the same
    events, the same record and the same answers in which nothing is.

    - [prune]: of the copies to one exchange the first is kept.
      [prune_plays]: the record is the same, and so is who was sent
      something; [prune_once]: nothing is sent twice.
    - [once_enough]: the same for whole histories. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFXRun HFXInst TRConv TREarly TRGround TRConsume TRJoint TRSync TRWhen.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Definition has (i : nat) (l : list nat) : bool := existsb (Nat.eqb i) l.
Fixpoint prune (d : list nat) (e : list act) : list act * list nat := match e with
  | [] => ([], d)
  | Copy i c x n :: e => if has i d then prune d e else let (e', d') := prune (i :: d) e in (Copy i c x n :: e', d')
  | a :: e => let (e', d') := prune d e in (a :: e', d') end.
Record Like (d : list nat) (s s' : state) : Prop := {
  lk_pipe : st_pipe s = st_pipe s'; lk_log : st_log s = st_log s'; lk_read : st_read s = st_read s';
  lk_out : forall i, started i s = started i s';
  lk_some : forall i, has i d = true <-> exists A, In (i, Some A) (st_out s);
  lk_some' : forall i, has i d = true <-> exists A, In (i, Some A) (st_out s') }.
Lemma started_app i f o o' l r f1 l1 r1 : started i (St f (o ++ o') l r) = started i (St f1 o l1 r1) || existsb (fun q => fst q =? i) o'.
Proof. unfold started. cbn [st_out]. apply existsb_app. Qed.
Lemma has_cons i j d : has i (j :: d) = true <-> i = j \/ has i d = true.
Proof. unfold has. cbn [existsb]. rewrite orb_true_iff, Nat.eqb_eq. tauto. Qed.
Lemma some_app i (o o' : list (nat * option (list nat))) : (exists A, In (i, Some A) (o ++ o')) <-> (exists A, In (i, Some A) o) \/ exists A, In (i, Some A) o'.
Proof. split; [intros (A & I); apply in_app_or in I as [I|I]; eauto|intros [(A & I)|(A & I)]; exists A; apply in_or_app; auto]. Qed.
Lemma is_started i A s : In (i, Some A) (st_out s) -> started i s = true.
Proof. intros I. unfold started. apply existsb_exists. eexists. split; [exact I|apply Nat.eqb_refl]. Qed.
Lemma put_same s s' x : st_log s = st_log s' -> st_pipe s = st_pipe s' -> true_put s x = true_put s' x.
Proof. intros L P. unfold true_put. now rewrite L, P. Qed.
Lemma octets_some (i : nat) (l : list (list nat)) (j : nat) : (exists A : list nat, In (j, Some A) (map (fun A : list nat => (i, Some A)) l)) <-> j = i /\ l <> [].
Proof.
  split; [intros (A & I); apply in_map_iff in I as (B & E & I); injection E as <- _; split; [reflexivity|intros ->; destruct I]|]. intros [-> N]. destruct l as [|A l]; [now destruct N|]. exists A. now left.
Qed.
Theorem prune_plays e : forall d s s' t, Like d s s' -> play true s e = Some t -> exists t', play true s' (fst (prune d e)) = Some t' /\ Like (snd (prune d e)) t t'.
Proof.
  induction e as [|x e IH]; intros d s s' t L P; [injection P as <-; exists s'; split; [reflexivity|exact L]|].
  cbn [play negb orb] in P. destruct (true_put s x) eqn:T; [|discriminate P]. destruct (does s x) as [s1|] eqn:D; [|discriminate P].
  pose proof L as [L1 L2 L3 L4 L5 L6]. pose proof (put_same _ _ x L2 L1) as T'. rewrite T in T'. symmetry in T'.
  destruct (match x with Copy i _ _ _ => has i d | _ => false end) eqn:K.
  { destruct x as [| | | | | | | | | | |i c a n| |]; try discriminate K. cbn [prune]. rewrite K. apply (IH d s1 s' t); [|exact P].
    destruct s as [f o l r]. cbn [does] in D. destruct (_ && _); [|discriminate D]. injection D as <-. cbn [st_pipe st_log st_read st_out] in *. pose proof (proj1 (L5 i) K) as (A & I). pose proof (is_started _ _ (St f o l r) I) as St_.
    constructor; cbn [st_pipe st_log st_read st_out]; try assumption.
    - rewrite <- L2. unfold place_. rewrite St_. apply app_nil_r.
    - intros j. rewrite (started_app _ _ _ _ _ _ f l r), L4. destruct (started j s') eqn:Sj; [reflexivity|]. cbn [orb]. apply not_true_iff_false. intros E. apply existsb_exists in E as (q & Iq & E). apply in_map_iff in Iq as (B & <- & _). apply Nat.eqb_eq in E. cbn in E. subst j. rewrite <- L4 in Sj. congruence.
    - intros j. rewrite some_app, octets_some, <- L5. split; [now left|intros [H|[-> _]]; assumption]. }
  assert (G : exists s1', does s' x = Some s1' /\ Like (match x with Copy i _ _ _ => i :: d | _ => d end) s1 s1').
  { destruct s as [f o l r], s' as [f' o' l' r']. cbn [st_pipe st_log st_read st_out] in *. subst f' l' r'.
    destruct x as [i c n|c n|c n|c n|c|c j n|c n|c n|i c k|i c k|i|i c a n|i n|]; cbn [does] in *.
    all: try (repeat match type of D with (if ?b then _ else _) = _ => destruct b; [|discriminate D] | match ?b with _ => _ end = _ => destruct b; try discriminate D end; injection D as <-; eexists; split; [reflexivity|constructor; cbn [st_pipe st_log st_read st_out]; auto; fail]).
    - destruct ((0 <? n) && (a + n <=? len (p_back (f c)))) eqn:B; [|discriminate D]. injection D as <-. eexists. split; [reflexivity|]. apply andb_true_iff in B as [B1 B2]. apply Nat.ltb_lt in B1. apply Nat.leb_le in B2.
      assert (Ne : slice a n (p_back (f c)) <> []). { intros Z. apply (f_equal (@len _)) in Z. rewrite slice_len in Z by exact B2. cbn in Z. lia. }
      constructor; cbn [st_pipe st_log st_read st_out]; try reflexivity.
      + unfold place_. now rewrite L4.
      + intros j. rewrite (started_app _ _ o _ _ _ f l r), (started_app _ _ o' _ _ _ f l r). now rewrite L4.
      + intros j. rewrite has_cons, some_app, octets_some, <- L5. tauto.
      + intros j. rewrite has_cons, some_app, octets_some, <- L6. tauto.
    - destruct (0 <? n); [|discriminate D]. injection D as <-. eexists. split; [reflexivity|].
      assert (No : forall j, ~ exists A, In (j, Some A) (repeat (i, @None (list nat)) n)) by (intros j (A & I); apply repeat_spec in I; discriminate I).
      constructor; cbn [st_pipe st_log st_read st_out]; try reflexivity.
      + unfold place_. now rewrite L4.
      + intros j. rewrite (started_app _ _ o _ _ _ f l r), (started_app _ _ o' _ _ _ f l r). now rewrite L4.
      + intros j. rewrite some_app, <- L5. specialize (No j). tauto.
      + intros j. rewrite some_app, <- L6. specialize (No j). tauto. }
  destruct G as (s1' & D' & L'). destruct (IH _ _ _ _ L' P) as (t' & P' & Lt).
  destruct x as [| | | | | | | | | | |i c a n| |]; cbn [prune]; try rewrite K; match goal with |- context [prune ?q e] => destruct (prune q e) as [e' d'] end; cbn [fst snd] in *; exists t'; (split; [|exact Lt]); cbn [play negb orb]; rewrite T', D'; exact P'.
Qed.
Lemma prune_app e e' : forall d, prune d (e ++ e') = (fst (prune d e) ++ fst (prune (snd (prune d e)) e'), snd (prune (snd (prune d e)) e')).
Proof.
  induction e as [|x e IH]; intros d; [cbn; now destruct (prune d e')|]. destruct x; cbn [app prune]; try (rewrite IH; destruct (prune d e); reflexivity). destruct (has _ d); [apply IH|]. rewrite IH. destruct (prune _ e). reflexivity.
Qed.
(** What is left has one copy for each exchange. *)
Lemma prune_new e : forall d i c x n, In (Copy i c x n) (fst (prune d e)) -> has i d = false.
Proof.
  induction e as [|y e IH]; intros d i c x n I; [destruct I|]. destruct y as [| | | | | | | | | | |i0 c0 x0 n0| |]; cbn [prune] in I; try (specialize (IH d i c x n); destruct (prune d e); cbn [fst] in *; destruct I as [I|I]; [discriminate I|exact (IH I)]).
  destruct (has i0 d) eqn:K; [exact (IH _ _ _ _ _ I)|]. specialize (IH (i0 :: d) i c x n). destruct (prune (i0 :: d) e). cbn [fst] in *. destruct I as [I|I]; [injection I as <- _ _ _; exact K|]. specialize (IH I). apply not_true_iff_false. intros H. apply not_true_iff_false in IH. apply IH. apply has_cons. now right.
Qed.
Theorem prune_once e : forall d, ~ Repeats (fst (prune d e)).
Proof.
  induction e as [|y e IH]; intros d (e1 & e2 & e3 & i & c & x & n & x' & n' & E & L); [destruct e1; discriminate E|].
  assert (Go : forall q z, z :: fst (prune q e) = e1 ++ Copy i c x n :: e2 ++ Copy i c x' n' :: e3 -> (forall c x n, z <> Copy i c x n) \/ has i q = true -> False).
  { intros q z Ez H. destruct e1 as [|z1 e1]; cbn [app] in Ez; injection Ez as Ez1 Ez2.
    - destruct H as [H|H]; [exact (H _ _ _ Ez1)|]. pose proof (prune_new e q i c x' n') as Nw. rewrite Ez2 in Nw. specialize (Nw (in_elt _ _ _)). congruence.
    - apply (IH q). exists e1, e2, e3, i, c, x, n, x', n'. auto. }
  destruct y as [| | | | | | | | | | |i0 c0 x0 n0| |]; cbn [prune] in E; try (specialize (Go d); destruct (prune d e); cbn [fst] in *; refine (Go _ E _); left; discriminate).
  destruct (has i0 d) eqn:K; [apply (IH d); exists e1, e2, e3, i, c, x, n, x', n'; auto|]. specialize (Go (i0 :: d)). destruct (prune (i0 :: d) e). cbn [fst] in *. refine (Go _ E _). destruct (Nat.eq_dec i i0) as [->|N]; [right; apply has_cons; now left|left; congruence].
Qed.
(** ** Of a whole history *)
Lemma like_none : Like [] start start.
Proof. constructor; try reflexivity; intros i; split; try discriminate; intros (A & []). Qed.
Theorem once_enough h s : Actual h s -> exists h' s' d, Actual h' s' /\ OnceGiven h' /\ (forall c, wire c h' = wire c h) /\ convs h' = convs h /\ Like d s s'.
Proof.
  intros A. enough (Z : exists h' s', Actual h' s' /\ deeds h' = fst (prune [] (deeds h)) /\ (forall c, wire c h' = wire c h) /\ convs h' = convs h /\ Like (snd (prune [] (deeds h))) s s').
  { destruct Z as (h' & s' & A' & E & W & C & L). exists h', s', (snd (prune [] (deeds h))). split; [exact A'|]. split; [unfold OnceGiven; rewrite E; apply prune_once|]. auto. }
  induction A as [|h s x s1 A (h' & s' & A' & E & W & C & L) P T Sc]; [exists [], start; repeat (split; [constructor || reflexivity|]); exact like_none|].
  destruct (prune_plays _ _ _ _ _ L P) as (s1' & P' & L'). set (x' := Turn (fst (prune (snd (prune [] (deeds h))) (tn_acts x))) (tn_wire x) (tn_convs x)).
  assert (W' : forall c, wire c (h' ++ [x']) = wire c (h ++ [x])) by (intros c; rewrite !wire_app, W, !wire_one; reflexivity).
  exists (h' ++ [x']), s1'. split; [|split; [|split; [exact W'|split]]].
  - apply (Ac_more _ s'); [exact A'|exact P'| |].
    + intros c. rewrite <- (lk_log _ _ _ L'), W'. exact (T c).
    + intros v I. specialize (Sc v I). unfold Source in *. destruct (cv_key v) as [c k]. rewrite <- (lk_log _ _ _ L'), W'. exact Sc.
  - rewrite !deeds_app, !deeds_one, prune_app, E. reflexivity.
  - rewrite !convs_app, C. unfold convs. cbn. reflexivity.
  - rewrite deeds_app, deeds_one, prune_app. exact L'.
Qed.
