(** * JDC07, JDC08, JDC10 (file JCLocal): the least information a two-sided candidate must keep on D1

    An execution of D1 ([JDDomain.exec]) has two sides, the writer's
    messages and the reader's.  A candidate that describes components
    observes each side by itself: [a (wr e)], [b (rd e)] ([JCOrder.Local]).
    [TwoSided a b Q]: this pair is sufficient for [Q] on D1.

    The observation of T1.
    - [t1_obs]: the writer's boundaries, and the start and message end of
      every reader message ([marks]).  The consumption ends, the bytes and
      the requests are not in it.
    - [t1_exact]: it is sufficient for both targets, with closed
      boolean functions ([t1_cross], [t1_end]).

    Lower bounds: whatever the two observations are,
    - [writer_bound]: sufficient for [QCross], [a] separates any two writers
      that wrote the same number of bytes;
    - [reader_bound]: sufficient for [QEnd], [b] determines [marks].
      In particular every such candidate determines the reader's message ends:
      the obligation RO-01 of JD-II-A is not special to T0.
    - [t1_least]: so, with the number of bytes written, every sufficient pair
      determines [t1_obs]: T1 keeps the least information.
      [length_matters]: without the number of bytes it need not.
    - [cross_needs_less]: for [QCross] alone the reader side can be
      strictly coarser than [marks].
    - [no_finite_side]: an observation of the writer with finitely many values
      is sufficient for no pair: a fixed list of features is not
      enough on D1.

    Degenerate candidates (JDC08).
    - [cross_not_local], [end_not_local]: the answer to a target is not
      a local observation.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import PSRealize MTSufficiency JDDomain JCOrder.
Import ListNotations.

Definition TwoSided {A B} (a : list (nat * nat) -> A) (b : list (nat * nat * nat) -> B) (Q : exec -> Prop) : Prop :=
  ObsSufficient exec (A * B) Legal (fun e => (a (wr e), b (rd e))) Q.

(** ** T1 *)
Definition marks (r : list (nat * nat * nat)) : list (nat * nat) := map fst r.
Definition t1_obs (e : exec) : list (nat * nat) * list (nat * nat) := (wr e, marks (rd e)).

Definition t1_cross (o : list (nat * nat) * list (nat * nat)) : bool :=
  existsb (fun x => negb (existsb (fun w => (fst w =? fst x) && (snd x <=? snd w)) (fst o))) (snd o).
Definition t1_end (o : list (nat * nat) * list (nat * nat)) : bool :=
  existsb (fun x => existsb (fun w => (fst w =? fst x) && negb (snd x =? snd w)) (fst o)) (snd o).

Lemma existsb_marks (f : nat * nat -> bool) r : existsb f (marks r) = existsb (fun x => f (fst x)) r.
Proof. induction r as [|x r IH]; [reflexivity|]. cbn. f_equal. exact IH. Qed.

Lemma existsb_same {X} (f g : X -> bool) l : (forall x, f x = g x) -> existsb f l = existsb g l.
Proof. intros H. induction l as [|x l IH]; [reflexivity|]. cbn. rewrite H, IH. reflexivity. Qed.

Theorem t1_exact e : (t1_cross (t1_obs e) = true <-> QCross e) /\ (t1_end (t1_obs e) = true <-> QEnd e).
Proof.
  rewrite <- qcrossb_spec, <- qendb_spec. unfold t1_cross, t1_end, t1_obs, qcrossb, qendb. cbn [fst snd]. split.
  - rewrite existsb_marks. erewrite existsb_same; [reflexivity|]. intros ((s, m), c). reflexivity.
  - rewrite existsb_marks. erewrite existsb_same; [reflexivity|]. intros ((s, m), c). reflexivity.
Qed.

Corollary t1_sufficient : TwoSided (fun w => w) marks QCross /\ TwoSided (fun w => w) marks QEnd.
Proof. split; [exists (fun o => t1_cross o = true)|exists (fun o => t1_end o = true)]; intros e _; symmetry; apply (t1_exact e). Qed.

(** ** The writer's side *)
Definition Upto (n : nat) (r : list (nat * nat * nat)) : Prop := forall s m c, In (s, m, c) r -> c <= n.
Definition Inside (w : list (nat * nat)) (r : list (nat * nat * nat)) : Prop :=
  forall s m c, In (s, m, c) r -> exists b, In (s, b) w /\ m <= b.

Lemma inside_cross w r : Inside w r <-> ~ QCross (Ex w r).
Proof.
  split.
  - intros H (s & m & c & I & N). destruct (H s m c I) as (b & Iw & L). exact (N s b Iw (conj eq_refl L)).
  - intros N s m c I. destruct (existsb (fun x => (fst x =? s) && (m <=? snd x)) w) eqn:E.
    + apply existsb_exists in E as ((a, b) & Iw & X). apply andb_true_iff in X as (A & L). cbn in A, L.
      apply Nat.eqb_eq in A. apply Nat.leb_le in L. subst a. exists b. auto.
    + exfalso. apply N. exists s, m, c. split; [exact I|]. intros a b Iw (-> & L).
      enough (existsb (fun x => (fst x =? s) && (m <=? snd x)) w = true) by congruence.
      apply existsb_exists. exists (s, b). split; [exact Iw|]. cbn. rewrite Nat.eqb_refl. apply Nat.leb_le, L.
Qed.

Lemma last_any (l : list nat) x y : l <> [] -> last l x = last l y.
Proof. induction l as [|u l IH]; [congruence|]. intros _. destruct l; [reflexivity|]. exact (IH ltac:(discriminate)). Qed.

Lemma last_cons (p a b : nat) (l : list (nat * nat)) : last (map snd ((a, b) :: l)) p = last (map snd l) b.
Proof. destruct l as [|x l]; [reflexivity|]. exact (last_any (map snd (x :: l)) p b ltac:(discriminate)). Qed.

Lemma last_ge p l : WChain p l -> p <= last (map snd l) p.
Proof.
  revert p. induction l as [|(a, b) l IH]; intros p; [intros _; apply le_n|]. intros (-> & L & W).
  rewrite last_cons. specialize (IH b W). lia.
Qed.

Lemma inside_cons p b w r : p < b -> RChain b r -> (Inside ((p, b) :: w) ((p, b, b) :: r) <-> Inside w r).
Proof.
  intros L C. split.
  - intros H s m c I. destruct (H s m c (or_intror I)) as (b' & [E|Iw] & Lm); [|exists b'; auto].
    injection E as <- <-. destruct (rchain_low _ _ _ _ _ C I). lia.
  - intros H s m c [E|I]; [injection E as <- <- <-; exists b; split; [left; reflexivity|apply le_n]|].
    destruct (H s m c I) as (b' & Iw & Lm). exists b'. split; [right; exact Iw|exact Lm].
Qed.

Lemma one_inside p b w : Inside ((p, b) :: w) [(p, b, b)].
Proof. intros s m c [E|[]]. injection E as <- <- <-. exists b. split; [left; reflexivity|apply le_n]. Qed.

Lemma one_outside p b b' w : WChain p ((p, b) :: w) -> b < b' -> ~ Inside ((p, b) :: w) [(p, b', b')].
Proof.
  intros W L H. destruct (H p b' b' (or_introl eq_refl)) as (d & I & Ld).
  pose proof W as (_ & Lb & _). destruct (wchain_apart _ _ _ _ _ _ W (or_introl eq_refl) I ltac:(lia)). lia.
Qed.

Lemma writers_apart l1 : forall p l2, WChain p l1 -> WChain p l2 -> last (map snd l1) p = last (map snd l2) p -> l1 <> l2 ->
  exists r, RChain p r /\ Upto (last (map snd l1) p) r /\ ((Inside l1 r /\ ~ Inside l2 r) \/ (~ Inside l1 r /\ Inside l2 r)).
Proof.
  induction l1 as [|(a, b1) l1 IH]; intros p [|(a', b2) l2] W1 W2 E N; [congruence| | |].
  - destruct W2 as (-> & L & W2). rewrite last_cons in E. pose proof (last_ge _ _ W2). cbn in E. lia.
  - destruct W1 as (-> & L & W1). rewrite last_cons in E. pose proof (last_ge _ _ W1). cbn in E. lia.
  - pose proof W1 as (-> & L1 & V1). pose proof W2 as (-> & L2 & V2). rewrite (last_cons p p b1), (last_cons p p b2) in E. rewrite last_cons.
    destruct (lt_eq_lt_dec b1 b2) as [[L|<-]|L].
    + exists [(p, b2, b2)]. split; [repeat split; lia|]. split.
      * intros s m c [X|[]]. injection X as _ _ <-. rewrite E. exact (last_ge _ _ V2).
      * right. split; [exact (one_outside _ _ _ _ W1 L)|apply one_inside].
    + destruct (IH b1 l2 V1 V2 E ltac:(congruence)) as (r & C & U & D). exists ((p, b1, b1) :: r).
      split; [repeat split; [exact L1|apply le_n|exact C]|]. split.
      * intros s m c [X|I]; [injection X as _ _ <-; exact (last_ge _ _ V1)|exact (U s m c I)].
      * rewrite !(inside_cons _ _ _ _ L1 C). exact D.
    + exists [(p, b1, b1)]. split; [repeat split; lia|]. split.
      * intros s m c [X|[]]. injection X as _ _ <-. exact (last_ge _ _ V1).
      * left. split; [apply one_inside|exact (one_outside _ _ _ _ W2 L)].
Qed.

Definition two_dec : forall x y : nat * nat, {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Theorem writer_bound {A B} (a : _ -> A) (b : _ -> B) : TwoSided a b QCross ->
  forall w1 w2, WChain 0 w1 -> WChain 0 w2 -> wend w1 = wend w2 -> a w1 = a w2 -> w1 = w2.
Proof.
  intros S w1 w2 W1 W2 E Ea. destruct (list_eq_dec two_dec w1 w2) as [H|N]; [exact H|exfalso].
  destruct (writers_apart w1 0 w2 W1 W2 E N) as (r & C & U & D). apply obs_sufficient_iff in S.
  assert (K : QCross (Ex w1 r) <-> QCross (Ex w2 r)).
  { apply S; [split; [exact W1|split; [exact C|exact U]]|split; [exact W2|split; [exact C|]]|cbn; rewrite Ea; reflexivity].
    cbn [wr rd]. rewrite <- E. exact U. }
  rewrite !inside_cross in D. tauto.
Qed.

(** ** The reader's side *)
Definition Off (w : list (nat * nat)) (r : list (nat * nat * nat)) : Prop :=
  exists s m c b, In (s, m, c) r /\ In (s, b) w /\ m <> b.
Definition gap (q s : nat) : list (nat * nat) := if q <? s then [(q, s)] else [].
Definition Below (n : nat) (r : list (nat * nat * nat)) : Prop := forall s m c, In (s, m, c) r -> c < n.

Lemma cons_ne {X} (x : X) l : x :: l <> [].
Proof. discriminate. Qed.

Lemma gap_chain q s w : q <= s -> WChain s w -> WChain q (gap q s ++ w).
Proof. intros L W. unfold gap. destruct (Nat.ltb_spec q s); cbn; [auto|]. replace q with s by lia. exact W. Qed.

Lemma gap_last q s w p p' : w <> [] -> last (map snd (gap q s ++ w)) p = last (map snd w) p'.
Proof.
  intros N. assert (N' : map snd w <> []) by (destruct w; [congruence|discriminate]).
  unfold gap. destruct (q <? s); cbn [app]; [rewrite last_cons|]; apply last_any, N'.
Qed.

Lemma gap_in q s w x b : In (x, b) (gap q s ++ w) -> (x = q /\ q < s) \/ In (x, b) w.
Proof. unfold gap. destruct (Nat.ltb_spec q s); [|auto]. intros [E|I]; [injection E as <- <-; auto|auto]. Qed.

Lemma off_step q s m c w r : q <= s -> s < m -> m <= c -> WChain m w -> RChain c r ->
  (Off (gap q s ++ (s, m) :: w) ((s, m, c) :: r) <-> Off w r).
Proof.
  intros Lq Ls Lm W C. split.
  - intros (x & y & z & b & [E|I] & Iw & N); apply gap_in in Iw as [(-> & Lt)|[E'|Iw]].
    + injection E as Es _ _. lia.
    + congruence.
    + injection E as <- <- <-. destruct (wchain_low _ _ _ _ W Iw). lia.
    + destruct (rchain_low _ _ _ _ _ C I). lia.
    + injection E' as <- <-. destruct (rchain_low _ _ _ _ _ C I). lia.
    + exists x, y, z, b. auto.
  - intros (x & y & z & b & I & Iw & N). exists x, y, z, b. split; [right; exact I|]. split; [apply in_or_app; right; right; exact Iw|exact N].
Qed.

(** One message to the end [n]: it separates a reader that starts there. *)
Lemma off_last_yes q s m c r n : m < n -> Off (gap q s ++ [(s, n)]) ((s, m, c) :: r).
Proof. intros L. exists s, m, c, n. split; [left; reflexivity|]. split; [apply in_or_app; right; left; reflexivity|lia]. Qed.
Lemma off_last_no q s n p r : q <= s -> s < p -> RChain p r -> ~ Off (gap q s ++ [(s, n)]) r.
Proof.
  intros L Lp C (x & y & z & b & I & Iw & N). destruct (rchain_low _ _ _ _ _ C I).
  apply gap_in in Iw as [(-> & _)|[E|[]]]; [lia|injection E as <- <-; lia].
Qed.

(** A writer that agrees with a reader. *)
Lemma follow r : forall p q n, q <= p -> q < n -> RChain p r -> Below n r ->
  exists w, WChain q w /\ last (map snd w) q = n /\ w <> [] /\ ~ Off w r.
Proof.
  induction r as [|((s, m), c) r IH]; intros p q n Lq Ln C B.
  - exists [(q, n)]. repeat split; auto; [discriminate|]. intros (? & ? & ? & ? & [] & _).
  - destruct C as (-> & Ls & Lm & C). pose proof (B p m c (or_introl eq_refl)).
    destruct (IH c m n Lm ltac:(lia) C (fun x y z I => B x y z (or_intror I))) as (w & W & E & N & F).
    exists (gap q p ++ (p, m) :: w). split; [apply gap_chain; [exact Lq|repeat split; assumption]|].
    split; [rewrite (gap_last _ _ _ _ 0 (cons_ne _ _)), last_cons; exact E|]. split; [destruct (gap q p); discriminate|].
    rewrite (off_step q p m c w r Lq Ls Lm W C). exact F.
Qed.

Lemma readers_apart r1 : forall r2 p1 p2 q n, q <= p1 -> q <= p2 -> q < n -> RChain p1 r1 -> RChain p2 r2 -> Below n r1 -> Below n r2 ->
  marks r1 <> marks r2 ->
  exists w, WChain q w /\ last (map snd w) q = n /\ w <> [] /\ ((Off w r1 /\ ~ Off w r2) \/ (~ Off w r1 /\ Off w r2)).
Proof.
  assert (One : forall s m c r r' q n, q <= s -> RChain s ((s, m, c) :: r) -> Below n ((s, m, c) :: r) ->
    (r' = [] \/ exists p, s < p /\ RChain p r') ->
    exists w, WChain q w /\ last (map snd w) q = n /\ w <> [] /\ Off w ((s, m, c) :: r) /\ ~ Off w r').
  { intros s m c r r' q n Lq (_ & Ls & Lm & C) B H. pose proof (B s m c (or_introl eq_refl)). exists (gap q s ++ [(s, n)]).
    split; [apply gap_chain; [exact Lq|repeat split; lia]|]. split; [rewrite (gap_last _ _ _ _ 0 (cons_ne _ _)); reflexivity|].
    split; [destruct (gap q s); discriminate|]. split; [apply off_last_yes; lia|].
    destruct H as [->|(p & Lp & C')]; [intros (? & ? & ? & ? & [] & _)|exact (off_last_no q s n p r' Lq Lp C')]. }
  induction r1 as [|((s1, m1), c1) r1 IH]; intros [|((s2, m2), c2) r2] p1 p2 q n L1 L2 Ln C1 C2 B1 B2 N; [congruence| | |].
  - pose proof C2 as (-> & _). destruct (One p2 m2 c2 r2 [] q n L2 C2 B2 (or_introl eq_refl)) as (w & ? & ? & ? & ? & ?). exists w. auto 6.
  - pose proof C1 as (-> & _). destruct (One p1 m1 c1 r1 [] q n L1 C1 B1 (or_introl eq_refl)) as (w & ? & ? & ? & ? & ?). exists w. auto 6.
  - pose proof C1 as (-> & Ls1 & Lm1 & D1). pose proof C2 as (-> & Ls2 & Lm2 & D2).
    destruct (lt_eq_lt_dec p1 p2) as [[L|<-]|L].
    + destruct (One p1 m1 c1 r1 _ q n L1 C1 B1 (or_intror (ex_intro _ p2 (conj L C2)))) as (w & ? & ? & ? & ? & ?). exists w. auto 6.
    + destruct (Nat.eq_dec m1 m2) as [<-|Nm].
      * pose proof (B1 _ _ _ (or_introl eq_refl)).
        destruct (IH r2 c1 c2 m1 n Lm1 Lm2 ltac:(lia) D1 D2 (fun x y z I => B1 x y z (or_intror I)) (fun x y z I => B2 x y z (or_intror I))
          ltac:(intros E; apply N; unfold marks in *; cbn; rewrite E; reflexivity)) as (w & W & E & Nw & D).
        exists (gap q p1 ++ (p1, m1) :: w). split; [apply gap_chain; [exact L1|repeat split; assumption]|].
        split; [rewrite (gap_last _ _ _ _ 0 (cons_ne _ _)), last_cons; exact E|]. split; [destruct (gap q p1); discriminate|].
        rewrite (off_step q p1 m1 c1 w r1 L1 Ls1 Lm1 W D1), (off_step q p1 m1 c2 w r2 L1 Ls1 Lm2 W D2). exact D.
      * destruct (follow ((p1, m1, c1) :: r1) p1 p1 n (le_n _)) as (w & W & E & Nw & F); [pose proof (B1 _ _ _ (or_introl eq_refl)); lia|exact C1|exact B1|].
        exists (gap q p1 ++ w). split; [exact (gap_chain q p1 w L1 W)|]. split; [rewrite (gap_last _ _ _ _ p1 Nw); exact E|].
        split; [destruct (gap q p1); [exact Nw|discriminate]|]. right. split.
        -- intros (x & y & z & b & I & Iw & Ne). apply F. exists x, y, z, b. split; [exact I|]. split; [|exact Ne].
           apply gap_in in Iw as [(-> & Lt)|Iw]; [|exact Iw]. destruct (rchain_low _ _ _ _ _ C1 I). lia.
        -- destruct w as [|(a, b) w]; [congruence|]. pose proof W as (-> & Lb & _). exists p1, m2, c2, b.
           split; [left; reflexivity|]. split; [apply in_or_app; right; left; reflexivity|]. intros <-. apply F. exists p1, m1, c1, m2.
           split; [left; reflexivity|]. split; [left; reflexivity|exact Nm].
    + destruct (One p2 m2 c2 r2 _ q n L2 C2 B2 (or_intror (ex_intro _ p1 (conj L C1)))) as (w & ? & ? & ? & ? & ?). exists w. auto 6.
Qed.

Lemma below_some r : exists n, 0 < n /\ Below n r.
Proof.
  induction r as [|((s, m), c) r (n & P & B)]; [exists 1; split; [lia|intros ? ? ? []]|].
  exists (S (max n c)). split; [lia|]. intros x y z [E|I]; [injection E as _ _ <-; lia|]. specialize (B x y z I). lia.
Qed.

Theorem reader_bound {A B} (a : _ -> A) (b : _ -> B) : TwoSided a b QEnd ->
  forall r1 r2, RChain 0 r1 -> RChain 0 r2 -> b r1 = b r2 -> marks r1 = marks r2.
Proof.
  intros S r1 r2 C1 C2 Eb. destruct (list_eq_dec two_dec (marks r1) (marks r2)) as [H|N]; [exact H|exfalso].
  destruct (below_some r1) as (n1 & P1 & B1), (below_some r2) as (n2 & P2 & B2).
  destruct (readers_apart r1 r2 0 0 0 (n1 + n2) (le_n _) (le_n _) ltac:(lia) C1 C2) as (w & W & E & _ & D);
    [intros x y z I; specialize (B1 x y z I); lia|intros x y z I; specialize (B2 x y z I); lia|exact N|].
  apply obs_sufficient_iff in S.
  assert (K : QEnd (Ex w r1) <-> QEnd (Ex w r2)).
  { apply S; [| |cbn; rewrite Eb; reflexivity]; (split; [exact W|split; [assumption|]]); intros x y z I; unfold wend; cbn [wr]; rewrite E;
      [specialize (B1 x y z I)|specialize (B2 x y z I)]; lia. }
  unfold Off in D. unfold QEnd in K. cbn [wr rd] in K. tauto.
Qed.

(** ** T1 is least *)
Theorem t1_least {A B} (a : _ -> A) (b : _ -> B) : TwoSided a b QCross -> TwoSided a b QEnd ->
  Finer Legal (fun e => ((a (wr e), wend (wr e)), b (rd e))) t1_obs.
Proof.
  intros Sc Se x y (Wx & Rx & _) (Wy & Ry & _) E. injection E as Ea El Eb. unfold t1_obs. f_equal.
  - exact (writer_bound a b Sc _ _ Wx Wy El Ea).
  - exact (reader_bound a b Se _ _ Rx Ry Eb).
Qed.

(** A writer observation that forgets one boundary past what any reader of the shorter stream sees. *)
Definition forget (w : list (nat * nat)) : list (nat * nat) := if list_eq_dec two_dec w [(0, 1)] then [(0, 1); (1, 2)] else w.

Lemma forget_same w r : Legal (Ex w r) -> t1_cross (forget w, marks r) = t1_cross (w, marks r) /\ t1_end (forget w, marks r) = t1_end (w, marks r).
Proof.
  intros (_ & C & U). unfold forget. destruct (list_eq_dec two_dec w [(0, 1)]) as [->|_]; [|auto]. cbn in C, U.
  destruct r as [|((s, m), c) r]; [auto|]. destruct C as (-> & L & Lm & C). pose proof (U _ _ _ (or_introl eq_refl)) as Uc. cbn in Uc.
  assert (m = 1) as -> by lia. assert (c = 1) as -> by lia. destruct r as [|((s, m), c) r]; [auto|].
  destruct C as (-> & L' & Lm' & _). pose proof (U _ _ _ (or_intror (or_introl eq_refl))) as Uc'. cbn in Uc'. lia.
Qed.

Theorem length_matters : TwoSided forget marks QCross /\ TwoSided forget marks QEnd /\
  ~ Finer Legal (fun e => (forget (wr e), marks (rd e))) t1_obs.
Proof.
  split; [|split].
  - exists (fun o => t1_cross o = true). intros [w r] L. cbn [wr rd]. rewrite (proj1 (forget_same w r L)). symmetry. apply (t1_exact (Ex w r)).
  - exists (fun o => t1_end o = true). intros [w r] L. cbn [wr rd]. rewrite (proj2 (forget_same w r L)). symmetry. apply (t1_exact (Ex w r)).
  - intros F. discriminate (F (Ex [(0, 1)] []) (Ex [(0, 1); (1, 2)] []) ltac:(legal) ltac:(legal) eq_refl).
Qed.

(** ** One target alone needs less of the reader *)
Definition skip01 (r : list (nat * nat * nat)) : list (nat * nat) := if list_eq_dec two_dec (marks r) [(0, 1)] then [] else marks r.

Theorem cross_needs_less : TwoSided (fun w => w) skip01 QCross /\ ~ Finer (RChain 0) skip01 marks.
Proof.
  split; [|intros F; discriminate (F [(0, 1, 1)] [] ltac:(repeat split; lia) I eq_refl)].
  exists (fun o => t1_cross o = true). intros [w r] L. cbn [wr rd]. rewrite <- (proj1 (t1_exact (Ex w r))). unfold t1_obs, skip01. cbn [wr rd].
  destruct (list_eq_dec two_dec (marks r) [(0, 1)]) as [M|_]; [|reflexivity]. rewrite M.
  destruct (first_start (Ex w r) L) as (b & I); [intros E; cbn in E; subst r; discriminate M|].
  assert (X : t1_cross (w, [(0, 1)]) = false).
  { unfold t1_cross. cbn [fst snd existsb]. rewrite orb_false_r. apply negb_false_iff, existsb_exists. exists (0, b). split; [exact I|].
    destruct (wchain_low _ _ _ _ (proj1 L) I). destruct b; [lia|reflexivity]. }
  rewrite X. reflexivity.
Qed.

(** ** Finitely many values are not enough *)
Theorem no_finite_side {A B} (a : _ -> A) (b : _ -> B) (vs : list A) : (forall w, In (a w) vs) -> ~ TwoSided a b QCross.
Proof.
  intros V Su. set (N := length vs). set (W := fun i => [(0, S i); (S i, S (S N))]).
  assert (H : length (map a (map W (List.seq 0 (S N)))) <= length vs).
  { apply NoDup_incl_length; [|intros x I; apply in_map_iff in I as (w & <- & _); apply V].
    rewrite map_map. apply NoDup_map_NoDup_ForallPairs; [|apply seq_NoDup].
    intros i j Ii Ij E. apply in_seq in Ii, Ij. enough (X : W i = W j) by (injection X; congruence).
    apply (writer_bound a b Su); [repeat split; lia|repeat split; lia|reflexivity|exact E]. }
  rewrite !length_map, length_seq in H. unfold N in H. lia.
Qed.

Theorem no_finite_reader {A B} (a : _ -> A) (b : _ -> B) (vs : list B) : (forall r, In (b r) vs) -> ~ TwoSided a b QEnd.
Proof.
  intros V Su. set (N := length vs). set (R := fun i => [(0, S i, S i)]).
  assert (H : length (map b (map R (List.seq 0 (S N)))) <= length vs).
  { apply NoDup_incl_length; [|intros x I; apply in_map_iff in I as (w & <- & _); apply V].
    rewrite map_map. apply NoDup_map_NoDup_ForallPairs; [|apply seq_NoDup].
    intros i j _ _ E. pose proof (reader_bound a b Su (R i) (R j) ltac:(repeat split; lia) ltac:(repeat split; lia) E) as X. injection X. congruence. }
  rewrite !length_map, length_seq in H. unfold N in H. lia.
Qed.

(** ** JDC08: the answers are not local *)
Definition split_too : exec := Ex [(0, 4); (4, 10); (10, 20)] [(0, 4, 4); (4, 10, 10); (10, 20, 20)].

Theorem answers_not_local : ~ Local wr rd Legal qcrossb /\ ~ Local wr rd Legal qendb /\ ~ Local wr rd Legal (fun e => (qcrossb e, qendb e)).
Proof.
  assert (La : Legal agree) by apply ex_legal. assert (Ls : Legal split_too) by legal. assert (Lz : Legal split4) by apply ex_legal.
  repeat split; intros Lo; pose proof (local_rect _ _ _ _ Lo agree split_too split4 La Ls Lz eq_refl eq_refl eq_refl) as E; vm_compute in E; discriminate E.
Qed.
