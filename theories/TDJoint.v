(** * TD18, TD19 (file TDJoint): one observation of both sides

    T1 observes the writer and the reader apart.  Here the two are read
    together, from left to right, and only what is still open is kept
    (docs/td-ii-a-v1.md).  A research object, not a candidate.

    - [joint]: two flags and the written messages not yet consumed, as
      lengths, computed by [step] from one message read at a time.  Neither
      definition mentions [QCross] or [QEnd].
    - [joint_spec]: on legal executions the flags are the two answers and
      the rest is what the reader has left ([left]).  [joint_suff].
    - [joint_ext], [joint_write]: it can be continued: after one more
      message read or written, it is a function of what it was.
      [answers_not_ext]: the two answers alone cannot.  [t1_not_ext]: nor can
      the observation of T1, which lacks the end of consumption.
    - [joint_below]: T1 with the end of consumption determines it, not
      conversely; [joint_below_t1]: T1 itself does where consumption ends
      with the message.  [joint_above]: strictly more than the answers.
      [joint_not_local]: not a pair of one-sided observations.
      [joint_drained]: four values once everything written is consumed.
    - [ext_lower]: any observation that stays sufficient for [QCross] under
      continuation keeps the lengths not yet consumed, at a message
      boundary and before a violation.  No split into sides is assumed.

    No axiom. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import PSRealize MTSufficiency JDDomain JCOrder JCLocal.
Import ListNotations.

(** ** The observation *)
(** What is left: lengths; [true] if the start of the message is not consumed. *)
Definition rest : Type := list (bool * nat).
Definition jst : Type := (bool * bool) * rest.

Fixpoint drop (c : nat) (l : rest) : rest :=
  match l with
  | [] => []
  | (f, n) :: l' => if c =? 0 then l else if c <? n then (false, n - c) :: l' else drop (c - n) l'
  end.
Definition fits (m : nat) (l : rest) : bool := match l with (true, n) :: _ => m <=? n | _ => false end.
Definition off (m : nat) (l : rest) : bool := match l with (true, n) :: _ => negb (m =? n) | _ => false end.

(** The reader takes a message of [m] bytes and consumes [c]. *)
Definition step (s : jst) (x : nat * nat) : jst :=
  let '((vc, ve), l) := s in let '(m, c) := x in ((vc || negb (fits m l), ve || off m l), drop c l).
Definition rel (x : nat * nat * nat) : nat * nat := let '(s, m, c) := x in (m - s, c - s).
Definition lens (w : list (nat * nat)) : rest := map (fun x => (true, snd x - fst x)) w.
Definition joint (e : exec) : jst := fold_left step (map rel (rd e)) ((false, false), lens (wr e)).

(** ** What it is *)
Definition rend (r : list (nat * nat * nat)) : nat := last (map snd r) 0.
(** The part of the written messages after position [p]. *)
Fixpoint left (p : nat) (w : list (nat * nat)) : rest :=
  match w with [] => [] | (a, b) :: w => if p <? b then (p <=? a, b - max a p) :: left p w else left p w end.

Lemma left_low p q w : WChain q w -> p <= q -> left p w = lens w.
Proof.
  revert q. induction w as [|(a, b) w IH]; intros q W L; [reflexivity|]. destruct W as (-> & Lb & W). cbn [left].
  replace (p <? b) with true by (symmetry; apply Nat.ltb_lt; lia). replace (p <=? q) with true by (symmetry; apply Nat.leb_le; lia).
  cbn [lens map fst snd]. replace (max q p) with q by lia. f_equal. apply (IH b W). lia.
Qed.

Lemma drop0 l : drop 0 l = l.
Proof. destruct l as [|(f, n) l]; reflexivity. Qed.

(** From a position inside or at the start of the chain. *)
Lemma left_drop w : forall p q c, WChain q w -> q <= p -> drop c (left p w) = left (p + c) w.
Proof.
  induction w as [|(a, b) w IH]; intros p q c W L; [reflexivity|]. destruct W as (-> & Lb & W).
  destruct (Nat.eq_dec c 0) as [->|Nc]; [rewrite drop0, Nat.add_0_r; reflexivity|]. cbn [left].
  destruct (Nat.ltb_spec p b) as [Lp|Lp].
  - cbn [drop]. replace (c =? 0) with false by (symmetry; apply Nat.eqb_neq; exact Nc). replace (max q p) with p by lia.
    rewrite (left_low p b w W ltac:(lia)). destruct (Nat.ltb_spec c (b - p)) as [X|X].
    + replace (p + c <? b) with true by (symmetry; apply Nat.ltb_lt; lia). replace (p + c <=? q) with false by (symmetry; apply Nat.leb_gt; lia).
      rewrite (left_low (p + c) b w W ltac:(lia)). f_equal. f_equal. lia.
    + replace (p + c <? b) with false by (symmetry; apply Nat.ltb_ge; lia).
      rewrite <- (left_low b b w W (le_n _)), (IH b b _ W (le_n _)). f_equal. lia.
  - replace (p + c <? b) with false by (symmetry; apply Nat.ltb_ge; lia). exact (IH p b c W Lp).
Qed.

(** The head tells whether a written message starts at [p], and where it ends. *)
Lemma left_head w : forall p q, WChain q w -> q <= p ->
  (exists b, In (p, b) w /\ p < b /\ exists l, left p w = (true, b - p) :: l) \/
  ((forall b, ~ In (p, b) w) /\ forall n l, left p w <> (true, n) :: l).
Proof.
  induction w as [|(a, b) w IH]; intros p q W L; [right; split; [intros b []|discriminate]|]. destruct W as (-> & Lb & W). cbn [left].
  destruct (Nat.ltb_spec p b) as [Lp|Lp].
  - destruct (Nat.eq_dec p q) as [->|N].
    + left. exists b. split; [left; reflexivity|]. split; [exact Lb|]. rewrite Nat.leb_refl, Nat.max_id. eauto.
    + right. split.
      * intros b' [E|I]; [injection E as -> _; lia|]. pose proof (wchain_low _ _ _ _ W I). lia.
      * replace (p <=? q) with false by (symmetry; apply Nat.leb_gt; lia). discriminate.
  - destruct (IH p b W Lp) as [(b' & I & Lt & l & E)|(N & E)].
    + left. exists b'. split; [right; exact I|]. split; [exact Lt|]. exists l. exact E.
    + right. split; [|exact E]. intros b' [X|I]; [injection X as -> _; lia|exact (N b' I)].
Qed.

Definition cross1 (w : list (nat * nat)) (x : nat * nat * nat) : bool :=
  let '(s, m, _) := x in negb (existsb (fun w => (fst w =? s) && (m <=? snd w)) w).
Definition end1 (w : list (nat * nat)) (x : nat * nat * nat) : bool :=
  let '(s, m, _) := x in existsb (fun w => (fst w =? s) && negb (m =? snd w)) w.

Lemma one_step w p m : WChain 0 w -> p < m -> cross1 w (p, m, 0) = negb (fits (m - p) (left p w)) /\ end1 w (p, m, 0) = off (m - p) (left p w).
Proof.
  intros W L. unfold cross1, end1. destruct (left_head w p 0 W ltac:(lia)) as [(b & I & Lb & l & E)|(N & E)].
  - rewrite E. cbn [fits off]. split.
    + f_equal. apply eq_true_iff_eq. rewrite existsb_exists, Nat.leb_le. split.
      * intros ((a, b') & I' & H). cbn in H. apply andb_true_iff in H as (H1 & H2). apply Nat.eqb_eq in H1. apply Nat.leb_le in H2. subst a.
        destruct (wchain_apart _ _ _ _ _ _ W I I' ltac:(lia)) as (_ & ->). lia.
      * intros H. exists (p, b). split; [exact I|]. cbn. rewrite Nat.eqb_refl. apply Nat.leb_le. lia.
    + apply eq_true_iff_eq. rewrite existsb_exists, negb_true_iff, Nat.eqb_neq. split.
      * intros ((a, b') & I' & H). cbn in H. apply andb_true_iff in H as (H1 & H2). apply Nat.eqb_eq in H1. apply negb_true_iff, Nat.eqb_neq in H2. subst a.
        destruct (wchain_apart _ _ _ _ _ _ W I I' ltac:(lia)) as (_ & ->). lia.
      * intros H. exists (p, b). split; [exact I|]. cbn. rewrite Nat.eqb_refl. apply negb_true_iff, Nat.eqb_neq. lia.
  - assert (Z : forall f : nat * nat -> bool, existsb (fun x => (fst x =? p) && f x) w = false).
    { intros f. destruct (existsb _ w) eqn:X; [|reflexivity]. apply existsb_exists in X as ((a, b) & I & H). cbn in H.
      apply andb_true_iff in H as (H & _). apply Nat.eqb_eq in H. subst a. destruct (N b I). }
    rewrite (Z (fun x => m <=? snd x)), (Z (fun x => negb (m =? snd x))).
    destruct (left p w) as [|([|], n) l]; [auto|exfalso; exact (E n l eq_refl)|auto].
Qed.

Lemma rend_cons (s m c : nat) (r : list (nat * nat * nat)) p : last (map snd ((s, m, c) :: r)) p = last (map snd r) c.
Proof. destruct r as [|x r]; [reflexivity|]. exact (last_any (map snd (x :: r)) p c ltac:(discriminate)). Qed.

Lemma fold_spec w : WChain 0 w -> forall r p vc ve, RChain p r ->
  fold_left step (map rel r) ((vc, ve), left p w) = ((vc || existsb (cross1 w) r, ve || existsb (end1 w) r), left (last (map snd r) p) w).
Proof.
  intros W. induction r as [|((s, m), c) r IH]; intros p vc ve C; [cbn; rewrite !orb_false_r; reflexivity|].
  destruct C as (-> & Lm & Lc & C). rewrite rend_cons. cbn [map fold_left rel step]. rewrite (left_drop w p 0 _ W ltac:(lia)). replace (p + (c - p)) with c by lia.
  rewrite (IH c _ _ C). destruct (one_step w p m W Lm) as (A & B).
  change (cross1 w (p, m, 0)) with (cross1 w (p, m, c)) in A. change (end1 w (p, m, 0)) with (end1 w (p, m, c)) in B.
  cbn [existsb]. rewrite A, B, !orb_assoc. reflexivity.
Qed.

Theorem joint_spec e : Legal e -> joint e = ((qcrossb e, qendb e), left (rend (rd e)) (wr e)).
Proof.
  intros (W & C & _). unfold joint. rewrite <- (left_low 0 0 (wr e) W (le_n _)), (fold_spec (wr e) W (rd e) 0 false false C).
  cbn [orb]. unfold qcrossb, qendb, rend. repeat f_equal; apply existsb_same; intros ((s, m), c); reflexivity.
Qed.

Theorem joint_suff : ObsSufficient exec jst Legal joint QCross /\ ObsSufficient exec jst Legal joint QEnd.
Proof.
  split; [exists (fun o => fst (fst o) = true)|exists (fun o => snd (fst o) = true)]; intros e L; rewrite (joint_spec e L); cbn [fst snd];
    symmetry; [apply qcrossb_spec|apply qendb_spec].
Qed.

(** ** Continuation *)
Definition ext (e : exec) (x : nat * nat) : exec :=
  Ex (wr e) (rd e ++ [(rend (rd e), rend (rd e) + fst x, rend (rd e) + snd x)]).
Definition exts (e : exec) (xs : list (nat * nat)) : exec := fold_left ext xs e.
Definition extw (e : exec) (n : nat) : exec := Ex (wr e ++ [(wend (wr e), wend (wr e) + n)]) (rd e).

Theorem joint_ext e x : joint (ext e x) = step (joint e) x.
Proof.
  destruct x as (m, c). unfold joint, ext. cbn [wr rd fst snd]. rewrite map_app, fold_left_app. cbn [map rel fold_left].
  repeat f_equal; lia.
Qed.

Corollary joint_exts xs : forall e, joint (exts e xs) = fold_left step xs (joint e).
Proof. induction xs as [|x xs IH]; intros e; [reflexivity|]. cbn [exts fold_left]. change (fold_left ext xs (ext e x)) with (exts (ext e x) xs). rewrite IH, joint_ext. reflexivity. Qed.

Lemma rend_app (r : list (nat * nat * nat)) x p : last (map snd (r ++ [x])) p = snd x.
Proof. rewrite map_app. cbn [map]. apply last_last. Qed.

Lemma rchain_app r : forall p m c, RChain p r -> last (map snd r) p < m -> m <= c -> RChain p (r ++ [(last (map snd r) p, m, c)]).
Proof.
  induction r as [|((s, m0), c0) r IH]; intros p m c C L Lc; [cbn in *; auto|]. destruct C as (-> & L1 & L2 & C).
  rewrite rend_cons in *. cbn [app RChain]. split; [reflexivity|]. split; [exact L1|]. split; [exact L2|]. exact (IH c0 m c C L Lc).
Qed.

Lemma ext_legal e m c : Legal e -> 0 < m -> m <= c -> rend (rd e) + c <= wend (wr e) -> Legal (ext e (m, c)).
Proof.
  intros (W & C & U) Lm Lc L. split; [exact W|]. split; [apply (rchain_app (rd e) 0); [exact C|change (last (map snd (rd e)) 0) with (rend (rd e)); cbn [fst snd]; lia|cbn [fst snd]; lia]|].
  cbn [rd wr ext fst snd]. intros s m' c' I. apply in_app_or in I as [I|[E|[]]]; [exact (U _ _ _ I)|]. injection E as _ _ <-. exact L.
Qed.

Lemma wchain_app w : forall p b, WChain p w -> last (map snd w) p < b -> WChain p (w ++ [(last (map snd w) p, b)]).
Proof.
  induction w as [|(a, b0) w IH]; intros p b W L; [cbn in *; auto|]. destruct W as (-> & L1 & W). rewrite last_cons in *.
  cbn [app WChain]. split; [reflexivity|]. split; [exact L1|]. exact (IH b0 b W L).
Qed.

Lemma left_app p w a b : p <= a -> a < b -> left p (w ++ [(a, b)]) = left p w ++ [(true, b - a)].
Proof.
  intros L Lb. induction w as [|(x, y) w IH].
  - cbn [app left]. replace (p <? b) with true by (symmetry; apply Nat.ltb_lt; lia). replace (p <=? a) with true by (symmetry; apply Nat.leb_le; lia).
    replace (max a p) with a by lia. reflexivity.
  - cbn [app left]. rewrite IH. destruct (p <? y); reflexivity.
Qed.

Lemma rend_le e : Legal e -> rend (rd e) <= wend (wr e).
Proof.
  intros (_ & _ & U). unfold rend. destruct (rd e) as [|x r] eqn:E; [cbn; lia|]. destruct (@exists_last _ (x :: r) ltac:(discriminate)) as (l & ((s, m), c) & X).
  rewrite X, rend_app. cbn. apply (U s m c). rewrite X. apply in_or_app. right. left. reflexivity.
Qed.

Lemma wend_app w a b : wend (w ++ [(a, b)]) = b.
Proof. unfold wend. rewrite map_app. cbn [map]. apply last_last. Qed.

(** One more written message: the answers so far do not change. *)
Theorem joint_write e n : Legal e -> 0 < n -> Legal (extw e n) /\ joint (extw e n) = (fst (joint e), snd (joint e) ++ [(true, n)]).
Proof.
  intros L P. pose proof (rend_le e L) as Le. pose proof L as (W & C & U).
  assert (L' : Legal (extw e n)).
  { split; [apply (wchain_app (wr e) 0); [exact W|unfold wend; lia]|]. split; [exact C|]. cbn [rd wr extw]. intros s m c I. specialize (U s m c I).
    unfold wend at 1. rewrite map_app. cbn [map]. rewrite last_last. cbn. lia. }
  split; [exact L'|]. rewrite (joint_spec _ L'), (joint_spec _ L). cbn [rd wr extw fst snd]. rewrite (left_app (rend (rd e)) (wr e) (wend (wr e)) (wend (wr e) + n) Le ltac:(lia)).
  assert (Old : forall s m c, In (s, m, c) (rd e) -> (wend (wr e) =? s) = false).
  { intros s m c I. apply Nat.eqb_neq. specialize (U s m c I). pose proof (rchain_low _ _ _ _ _ C I). lia. }
  unfold qcrossb, qendb, extw. cbn [rd wr]. f_equal; [f_equal|f_equal; f_equal; f_equal; lia].
  - apply eq_true_iff_eq. rewrite !existsb_exists. split; intros (((s, m), c) & I & H); exists (s, m, c); (split; [exact I|]);
      rewrite existsb_app in *; cbn [existsb fst snd] in *; rewrite (Old s m c I) in *; rewrite !orb_false_r in *; exact H.
  - apply eq_true_iff_eq. rewrite !existsb_exists. split; intros (((s, m), c) & I & H); exists (s, m, c); (split; [exact I|]);
      rewrite existsb_app in *; cbn [existsb fst snd] in *; rewrite (Old s m c I) in *; rewrite !orb_false_r in *; exact H.
Qed.

(** ** Comparison *)
Ltac legal := repeat split; cbn; try lia; intros ? ? ? I; repeat (destruct I as [I|I]; [injection I as <- <- <-; cbn; lia|]); destruct I.

(** Same answers, and one continuation answers differently. *)
Definition ea : exec := Ex [(0, 2); (2, 4)] [(0, 2, 2)].
Definition eb : exec := Ex [(0, 2); (2, 3); (3, 4)] [(0, 2, 2)].
Theorem answers_not_ext : Legal ea /\ Legal eb /\ (qcrossb ea, qendb ea) = (qcrossb eb, qendb eb) /\
  Legal (ext ea (2, 2)) /\ Legal (ext eb (2, 2)) /\ ~ QCross (ext ea (2, 2)) /\ QCross (ext eb (2, 2)).
Proof.
  split; [legal|]. split; [legal|]. split; [reflexivity|]. split; [legal|]. split; [legal|].
  rewrite <- !qcrossb_spec. split; [discriminate|reflexivity].
Qed.

(** Same marks, another end of consumption. *)
Definition ec : exec := Ex [(0, 2); (2, 4)] [(0, 1, 1)].
Definition ed : exec := Ex [(0, 2); (2, 4)] [(0, 1, 2)].
Theorem t1_not_ext : Legal ec /\ Legal ed /\ t1_obs ec = t1_obs ed /\
  Legal (ext ec (2, 2)) /\ Legal (ext ed (2, 2)) /\ QCross (ext ec (2, 2)) /\ ~ QCross (ext ed (2, 2)).
Proof.
  split; [legal|]. split; [legal|]. split; [reflexivity|]. split; [legal|]. split; [legal|].
  rewrite <- !qcrossb_spec. split; [reflexivity|discriminate].
Qed.

Lemma joint_of e e' : Legal e -> Legal e' -> t1_obs e = t1_obs e' -> rend (rd e) = rend (rd e') -> joint e = joint e'.
Proof.
  intros L L' E R. rewrite (joint_spec e L), (joint_spec e' L'), R.
  assert (Ec : qcrossb e = qcrossb e') by (apply eq_true_iff_eq; rewrite !qcrossb_spec, <- (proj1 (t1_exact e)), <- (proj1 (t1_exact e')), E; reflexivity).
  assert (Ee : qendb e = qendb e') by (apply eq_true_iff_eq; rewrite !qendb_spec, <- (proj2 (t1_exact e)), <- (proj2 (t1_exact e')), E; reflexivity).
  injection E as Ew _. rewrite Ec, Ee, Ew. reflexivity.
Qed.

(** Two agreeing histories of four bytes. *)
Definition eg : exec := Ex [(0, 4)] [(0, 4, 4)].
Definition eh : exec := Ex [(0, 2); (2, 4)] [(0, 2, 2); (2, 4, 4)].
Definition Gapless (e : exec) : Prop := Legal e /\ forall s m c, In (s, m, c) (rd e) -> c = m.

Lemma gapless_ends : Gapless eg /\ Gapless eh.
Proof.
  split; (split; [legal|]); cbn; intros s m c H; repeat (destruct H as [H|H]; [injection H as <- <- <-; reflexivity|]); destruct H.
Qed.

Theorem joint_below : Finer Legal (fun e => (t1_obs e, rend (rd e))) joint /\ ~ Finer Legal joint (fun e => (t1_obs e, rend (rd e))).
Proof.
  destruct gapless_ends as ((Lg & _) & (Lh & _)). split.
  - intros e e' L L' E. injection E as Ew Em Er. apply joint_of; auto. unfold t1_obs. rewrite Ew, Em. reflexivity.
  - intros F. discriminate (F eg eh Lg Lh eq_refl).
Qed.

Theorem joint_below_t1 : Finer Gapless t1_obs joint /\ ~ Finer Gapless joint t1_obs.
Proof.
  split.
  - intros e e' (L & G) (L' & G') E. apply joint_of; auto. injection E as _ Em. clear - Em G G'. unfold rend.
    assert (X : forall r, (forall s m c, In (s, m, c) r -> c = m) -> map snd r = map snd (marks r)).
    { induction r as [|((s, m), c) r IH]; intros H; [reflexivity|]. cbn. rewrite (H s m c (or_introl eq_refl)). f_equal. apply IH. intros x y z I. apply (H x y z). right. exact I. }
    rewrite (X _ G), (X _ G'), Em. reflexivity.
  - intros F. destruct gapless_ends as (A & B). discriminate (F eg eh A B eq_refl).
Qed.

Theorem joint_above : Finer Legal joint (fun e => (qcrossb e, qendb e)) /\ ~ Finer Gapless (fun e => (qcrossb e, qendb e)) joint.
Proof.
  split.
  - intros e e' L L' E. rewrite (joint_spec e L), (joint_spec e' L') in E. exact (f_equal fst E).
  - intros F. assert (Ga : Gapless ea) by (split; [legal|cbn; intros s m c [H|[]]; injection H as <- <- <-; reflexivity]).
    assert (Gb : Gapless eb) by (split; [legal|cbn; intros s m c [H|[]]; injection H as <- <- <-; reflexivity]).
    discriminate (F ea eb Ga Gb eq_refl).
Qed.

Theorem joint_not_local : ~ Local wr rd Legal joint.
Proof.
  intros Lo. destruct gapless_ends as ((Lg & _) & (Lh & _)).
  assert (Lz : Legal (Ex [(0, 4)] [(0, 2, 2); (2, 4, 4)])) by legal.
  discriminate (local_rect _ _ _ _ Lo eg eh (Ex [(0, 4)] [(0, 2, 2); (2, 4, 4)]) Lg Lh Lz eq_refl eq_refl eq_refl).
Qed.

(** Nothing left, four values: [JCLocal.no_finite_side] has no analogue. *)
Lemma left_all w p q : WChain q w -> last (map snd w) q <= p -> left p w = [].
Proof.
  revert q. induction w as [|(a, b) w IH]; intros q W L; [reflexivity|]. destruct W as (-> & Lb & W). rewrite last_cons in L.
  pose proof (last_ge _ _ W). cbn [left]. replace (p <? b) with false by (symmetry; apply Nat.ltb_ge; lia). exact (IH b W L).
Qed.

Theorem joint_drained e : Legal e -> rend (rd e) = wend (wr e) -> joint e = ((qcrossb e, qendb e), []).
Proof. intros L E. rewrite (joint_spec e L), E. f_equal. apply (left_all _ _ 0 (proj1 L)). apply le_n. Qed.

(** ** What any continued observation keeps *)
(** Sufficient for [Q] now and after any legal continuation of the reader. *)
Definition ExtSuff {O} (o : exec -> O) (Q : exec -> Prop) : Prop :=
  forall e e' xs, Legal e -> Legal e' -> Legal (exts e xs) -> Legal (exts e' xs) -> o e = o e' -> (Q (exts e xs) <-> Q (exts e' xs)).

Theorem joint_extsuff : ExtSuff joint QCross /\ ExtSuff joint QEnd.
Proof.
  split; intros e e' xs L L' M M' E; [rewrite <- !qcrossb_spec|rewrite <- !qendb_spec];
    pose proof (joint_exts xs e) as A; pose proof (joint_exts xs e') as B; rewrite E, <- B, (joint_spec _ M), (joint_spec _ M') in A;
    injection A as Hc He _; first [rewrite Hc; reflexivity|rewrite He; reflexivity].
Qed.

Fixpoint total (l : rest) : nat := match l with [] => 0 | (_, n) :: l => n + total l end.
(** The reader is at the start of a written message, or at the end. *)
Definition AtStart (l : rest) : Prop := match l with (false, _) :: _ => False | _ => True end.

(** Written messages from their lengths. *)
Fixpoint mk (p : nat) (l : rest) : list (nat * nat) := match l with [] => [] | (_, n) :: l => (p, p + n) :: mk (p + n) l end.
Definition Fresh (l : rest) : Prop := Forall (fun x => fst x = true /\ 0 < snd x) l.

Lemma mk_lens l : forall p, Fresh l -> WChain p (mk p l) /\ lens (mk p l) = l /\ last (map snd (mk p l)) p = p + total l.
Proof.
  induction l as [|(f, n) l IH]; intros p F; [cbn; repeat split; lia|]. inversion F as [|? ? (Ef & Pn) F']; subst. cbn in Ef, Pn. subst f.
  destruct (IH (p + n) F') as (W & E & T). cbn [mk]. split; [cbn; repeat split; [lia|exact W]|]. split.
  - unfold lens in *. cbn [map fst snd]. rewrite E. f_equal. f_equal. lia.
  - rewrite last_cons, T. cbn. lia.
Qed.

Lemma lens_fresh q w : WChain q w -> Fresh (lens w).
Proof. revert q. induction w as [|(a, b) w IH]; intros q W; [constructor|]. destruct W as (-> & L & W). constructor; [cbn; split; [reflexivity|lia]|exact (IH b W)]. Qed.

Lemma left_fresh w : forall p q, WChain q w -> q <= p -> AtStart (left p w) -> Fresh (left p w).
Proof.
  induction w as [|(a, b) w IH]; intros p q W L; [constructor|]. destruct W as (-> & Lb & W). cbn [left]. destruct (Nat.ltb_spec p b) as [Lp|Lp].
  - destruct (p <=? q) eqn:E; [|intros []]. intros _. constructor; [cbn; split; [reflexivity|lia]|]. rewrite (left_low p b w W ltac:(lia)). exact (lens_fresh b w W).
  - exact (IH p b W Lp).
Qed.

Lemma left_total w : forall p q, WChain q w -> q <= p -> p <= last (map snd w) q -> p + total (left p w) = last (map snd w) q.
Proof.
  induction w as [|(a, b) w IH]; intros p q W L Lp; [cbn in *; lia|]. destruct W as (-> & Lb & W). rewrite last_cons in *. cbn [left].
  destruct (Nat.ltb_spec p b) as [X|X]; [|exact (IH p b W X Lp)].
  cbn [total]. rewrite (left_low p b w W ltac:(lia)). pose proof (IH b b W (le_n _) (last_ge _ _ W)) as T. rewrite (left_low b b w W (le_n _)) in T. lia.
Qed.

Lemma fold_flags xs : forall vc ve ve' l, fst (fst (fold_left step xs ((vc, ve), l))) = fst (fst (fold_left step xs ((vc, ve'), l))).
Proof. induction xs as [|(m, c) xs IH]; intros vc ve ve' l; [reflexivity|]. cbn [fold_left step]. apply IH. Qed.

Lemma exts_legal r : forall p e, Legal e -> RChain p r -> (forall s m c, In (s, m, c) r -> rend (rd e) + (c - p) <= wend (wr e)) -> Legal (exts e (map rel r)).
Proof.
  induction r as [|((s, m), c) r IH]; intros p e L C U; [exact L|]. destruct C as (-> & Lm & Lc & C). cbn [map rel exts fold_left].
  change (Legal (exts (ext e (m - p, c - p)) (map rel r))). apply (IH c).
  - apply ext_legal; [exact L|lia|lia|]. exact (U p m c (or_introl eq_refl)).
  - exact C.
  - intros s' m' c' I. cbn [rd wr ext fst snd]. replace (rend (rd e ++ [(rend (rd e), rend (rd e) + (m - p), rend (rd e) + (c - p))])) with (rend (rd e) + (c - p)) by (symmetry; exact (rend_app (rd e) _ 0)). specialize (U s' m' c' (or_intror I)).
    pose proof (rchain_low _ _ _ _ _ C I). lia.
Qed.

Theorem ext_lower {O} (o : exec -> O) : ExtSuff o QCross -> forall e e', Legal e -> Legal e' -> o e = o e' -> ~ QCross e -> ~ QCross e' ->
  AtStart (snd (joint e)) -> AtStart (snd (joint e')) -> total (snd (joint e)) = total (snd (joint e')) -> snd (joint e) = snd (joint e').
Proof.
  intros S e e' L L' E N N'. rewrite (joint_spec e L), (joint_spec e' L'). cbn [snd]. intros A A' T.
  pose proof L as (W & C & _). pose proof L' as (W' & C' & _).
  set (l := left (rend (rd e)) (wr e)) in *. set (l' := left (rend (rd e')) (wr e')) in *.
  pose proof (left_fresh _ _ 0 W ltac:(lia) A) as F. pose proof (left_fresh _ _ 0 W' ltac:(lia) A') as F'. fold l in F. fold l' in F'.
  destruct (mk_lens l 0 F) as (Wm & Em & Tm). destruct (mk_lens l' 0 F') as (Wm' & Em' & Tm').
  destruct (list_eq_dec two_dec (mk 0 l) (mk 0 l')) as [X|X]; [rewrite <- Em, <- Em', X; reflexivity|exfalso].
  destruct (writers_apart _ 0 _ Wm Wm' ltac:(rewrite Tm, Tm', T; reflexivity) X) as (r & Cr & U & D). rewrite Tm in U. cbn in U.
  pose proof (left_total _ _ 0 W ltac:(lia) (rend_le e L)) as R. pose proof (left_total _ _ 0 W' ltac:(lia) (rend_le e' L')) as R'.
  fold l in R. fold l' in R'. change (last (map snd (wr e)) 0) with (wend (wr e)) in R. change (last (map snd (wr e')) 0) with (wend (wr e')) in R'.
  assert (M : Legal (exts e (map rel r))) by (apply (exts_legal r 0); auto; intros s m c I; specialize (U s m c I); lia).
  assert (M' : Legal (exts e' (map rel r))) by (apply (exts_legal r 0); auto; intros s m c I; specialize (U s m c I); lia).
  assert (Run : forall x lx, Legal x -> ~ QCross x -> Fresh lx -> left (rend (rd x)) (wr x) = lx -> total lx = total l -> Legal (exts x (map rel r)) ->
    (QCross (exts x (map rel r)) <-> QCross (Ex (mk 0 lx) r))).
  { intros x lx Lx Nx Fx El Tx Mx. destruct (mk_lens lx 0 Fx) as (Wx & Ex' & Tmx).
    assert (Lm : Legal (Ex (mk 0 lx) r)).
    { split; [exact Wx|]. split; [exact Cr|]. intros s m c I. cbn [wr]. unfold wend. rewrite Tmx, Tx. exact (U s m c I). }
    pose proof (joint_exts (map rel r) x) as J. rewrite (joint_spec _ Mx), (joint_spec _ Lx), El in J.
    assert (Z : qcrossb x = false) by (destruct (qcrossb x) eqn:Q; [apply qcrossb_spec in Q; contradiction|reflexivity]). rewrite Z in J.
    pose proof (joint_spec _ Lm) as K. unfold joint in K. cbn [rd wr] in K. rewrite Ex' in K.
    rewrite <- !qcrossb_spec. apply (f_equal (fun y => fst (fst y))) in J, K. rewrite (fold_flags _ false (qendb x) false) in J. cbn [fst] in J, K.
    rewrite J, <- K. reflexivity. }
  pose proof (S e e' (map rel r) L L' M M' E) as Q.
  rewrite (Run e l L N F eq_refl eq_refl M), (Run e' l' L' N' F' eq_refl (eq_sym T) M') in Q. rewrite !inside_cross in D. tauto.
Qed.
