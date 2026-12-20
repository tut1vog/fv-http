(** * IP21-IP27 (file IPFLift): finite families -- lifting, independence, thinness, the n-ary NS condition

    Intent Preservation (IP), phase II-B.  Abstract: nothing here
    mentions HTTP; the file depends only on IP-I/IP-II files and Stdlib.
    No axiom is used.  A family is a list [Os] of observers on [I]; its
    joint observer is [IPFamily.obs_meets Os] (the empty family gives
    [obs_total]).  Positions in the list are the "dimensions": two
    positions holding the same observer are two dimensions.

    IP21.  [FLifts Os S x]: for every target space, interpretation and
    output [y], if every member's observation is preserved from [x] to
    [y] then the joint observation is.  It mirrors [IPLift.Lifts] and
    agrees with it for [[O1; O2]] ([flifts_two]).  It depends only on
    the set of members ([flifts_members]).

    IP22.  [FIndep Os] (joint independence): every choice of one intent
    per position is realised, up to each position's observer, by one
    intent.  [PIndep Os] (pairwise independence): any two distinct
    positions are [IPJoint.Indep].  [findep_pindep]: joint implies
    pairwise; [findep_cons]: joint independence is iterated binary
    independence of the head against the meet of the tail;
    [findep_split]: under joint independence each position is
    independent of the meet of all the other positions.  The converse
    of [findep_pindep] fails (the XOR family, [IPFDep.xor_pindep],
    [IPFDep.xor_not_findep]).

    IP23.  Three forms of "at most one dimension is ambiguous" on [S x]:
    - [FThin] (pairwise, positive): any two distinct positions are
      [IPRect.JThin];
    - [FNoTwo] (negative): no two distinct positions are both ambiguous,
      where [Amb O S x] (ambiguous) is the existential "two intents of
      [x] that [O] tells apart";
    - [FOne] (existential): some position [k] such that every other
      position is unambiguous ([IPLift.Unamb1]).  [k] is not required to
      be a position of the list, so a family with no ambiguous member at
      all (and the empty family) satisfies it.

    IP24.  How the forms relate, and what each step needs
    ([fone_fthin], [fthin_notwo], [notwo_fthin], [fthin_fone],
    [fthin_cons]):
    - [FOne -> FThin -> FNoTwo]: constructive, no hypothesis;
    - [FNoTwo -> FThin]: needs the members' equivalences decidable;
    - [FThin -> FOne]: needs ambiguity decided per member in the
      informative form [Amb O S x \/ Unamb1 O S x] ([AmbDec]); no
      decidability of the equivalences is used.  Decidability of [oeq]
      alone does not give [AmbDec] when [S x] is infinite ([Unamb1] is a
      universal statement over [S x]); it does when [S x] is listed by a
      finite list ([ambdec_finite]).
    So with the pairwise form as the definition, the existential form is
    equivalent under exactly [AmbDec].

    IP25.  [fthin_flifts]: a non-empty family whose input is [FThin]
    lifts.  No independence, no decidability.  The proof is an induction
    on the list, binary at each step: head [O] against the meet of the
    tail ([thin_meets]: pairwise thinness of the head with each tail
    member gives [JThin O (obs_meets tail)] constructively), then
    [IPRect.thin_l_lift] with the induction hypothesis for the tail.
    The empty tail is handled by carrying "x interpretable iff y
    interpretable" (which [IEq] under [obs_total] amounts to).
    [flifts_nil]: the empty family lifts iff the intent space is empty,
    so [Os <> []] cannot be dropped.

    IP26.  [flifts_thin]: under joint independence and decidable member
    equivalences, [FLifts -> FThin].  Proof: for positions [i <> j], cut
    the list at [i] ([Os = l1 ++ Oi :: l2]); [flifts_lifts] turns
    family lifting into binary lifting of [Oi] against
    [obs_meets (l1 ++ l2)]; [findep_split] gives their independence;
    [IPLift.lifts_thin] gives [JThin Oi (obs_meets (l1 ++ l2))]; and
    [Oj] is coarser than that meet.  What is used of [FIndep] is exactly
    [Indep Oi (meet of the other positions)] for each [i].

    IP27.  [flifts_iff]: for a non-empty, jointly independent family with
    decidable member equivalences, [FLifts S x <-> FThin S x];
    [flifts_iff_one]: with [AmbDec] per member also [<-> FOne S x];
    [flifts_iff_lifts]: equivalently, every pair of distinct positions
    lifts in the binary sense -- the n-ary lifting property is decided by
    binary ones ([plifts_flifts]: the direction from pairs to the family
    needs only pairwise independence).  [flifts_iff_notwo]: the negative
    form.  Binary degeneration: [IPFamily.meets_pair] ([obs_meets [O1;O2]]
    and [obs_meet O1 O2] are equivalent observers), [flifts_two],
    [fthin_two], [findep_two]; [lifts_iff_via_family] re-derives
    [IPLift.lifts_iff] from [flifts_iff]. *)
From Stdlib Require Import List Setoid Arith Lia.
From FvHttp Require Import IPIntent IPPreserve IPRefine IPJoint IPRect IPLift IPFamily.
Import ListNotations.

Section FLift.
  Context {I : Type}.

  (** ** IP21 *)
  Definition FLifts (Os : list (Observer I)) {M} (S : Sem M I) (x : M) : Prop :=
    forall (M2 : Type) (S2 : Sem M2 I) (y : M2),
      (forall O, In O Os -> IEq S S2 O x y) -> IEq S S2 (obs_meets Os) x y.

  (** ** IP22 *)
  Definition FIndep (Os : list (Observer I)) : Prop :=
    forall f : nat -> I, exists c, forall m O, nth_error Os m = Some O -> oeq O c (f m).

  Definition PIndep (Os : list (Observer I)) : Prop :=
    forall i j Oi Oj, i <> j -> nth_error Os i = Some Oi -> nth_error Os j = Some Oj -> Indep Oi Oj.

  (** ** IP23 *)
  Definition Amb (O : Observer I) {M} (S : Sem M I) (x : M) : Prop :=
    exists k k', S x k /\ S x k' /\ ~ oeq O k k'.

  Definition FThin (Os : list (Observer I)) {M} (S : Sem M I) (x : M) : Prop :=
    forall i j Oi Oj, i <> j -> nth_error Os i = Some Oi -> nth_error Os j = Some Oj -> JThin Oi Oj S x.

  Definition FNoTwo (Os : list (Observer I)) {M} (S : Sem M I) (x : M) : Prop :=
    forall i j Oi Oj, i <> j -> nth_error Os i = Some Oi -> nth_error Os j = Some Oj -> ~ (Amb Oi S x /\ Amb Oj S x).

  Definition FOne (Os : list (Observer I)) {M} (S : Sem M I) (x : M) : Prop :=
    exists k, forall j Oj, j <> k -> nth_error Os j = Some Oj -> Unamb1 Oj S x.

  Definition AmbDec (Os : list (Observer I)) {M} (S : Sem M I) (x : M) : Prop :=
    forall O, In O Os -> Amb O S x \/ Unamb1 O S x.

  Definition ODec (Os : list (Observer I)) : Prop :=
    forall O, In O Os -> forall i j, oeq O i j \/ ~ oeq O i j.

  (** Basic facts. *)
  Lemma amb_not_unamb (O : Observer I) {M} (S : Sem M I) x : Amb O S x -> ~ Unamb1 O S x.
  Proof. intros (k & k' & A & B & N) U. exact (N (U k k' A B)). Qed.

  Lemma jthin_sym (O1 O2 : Observer I) {M} (S : Sem M I) x : JThin O1 O2 S x -> JThin O2 O1 S x.
  Proof. intros T k1 k2 k3 k4 H1 H2 H3 H4. destruct (T k3 k4 k1 k2 H3 H4 H1 H2); [right|left]; assumption. Qed.

  Lemma jthin_finer_r (O1 O2 O3 : Observer I) {M} (S : Sem M I) x : Finer O2 O3 -> JThin O1 O2 S x -> JThin O1 O3 S x.
  Proof. intros F T k1 k2 k3 k4 H1 H2 H3 H4. destruct (T k1 k2 k3 k4 H1 H2 H3 H4); [left|right; apply F]; assumption. Qed.

  Lemma meets_dec (Os : list (Observer I)) : ODec Os -> forall i j, oeq (obs_meets Os) i j \/ ~ oeq (obs_meets Os) i j.
  Proof.
    induction Os as [|O Os IH]; intros D i j; [left; exact Logic.I|].
    destruct (D O (or_introl eq_refl) i j) as [A|A]; [|right; intros [B _]; exact (A B)].
    destruct (IH (fun O' K => D O' (or_intror K)) i j) as [B|B]; [left; split; assumption|right; intros [_ C]; exact (B C)].
  Qed.

  Lemma meets_incl (Os Os' : list (Observer I)) : (forall O, In O Os' -> In O Os) -> Finer (obs_meets Os) (obs_meets Os').
  Proof. intros H i j E. apply meets_oeq. intros O K. exact (proj1 (meets_oeq Os i j) E O (H O K)). Qed.

  (** Positions after cutting the list at position [length l1]. *)
  Lemma nth_cut_self (l1 l2 : list (Observer I)) Oi : nth_error (l1 ++ Oi :: l2) (length l1) = Some Oi.
  Proof. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. Qed.

  Lemma nth_cut_in (l1 l2 : list (Observer I)) Oi j Oj :
    j <> length l1 -> nth_error (l1 ++ Oi :: l2) j = Some Oj -> In Oj (l1 ++ l2).
  Proof.
    intros N H. apply in_or_app. destruct (Nat.lt_ge_cases j (length l1)) as [L|L].
    - left. rewrite nth_error_app1 in H by exact L. exact (nth_error_In _ _ H).
    - right. rewrite nth_error_app2 in H by exact L.
      replace (j - length l1) with (S (j - length l1 - 1)) in H by lia. cbn in H. exact (nth_error_In _ _ H).
  Qed.

  Lemma nth_cut_pos (l1 l2 : list (Observer I)) Oi O :
    In O (l1 ++ l2) -> exists m, m <> length l1 /\ nth_error (l1 ++ Oi :: l2) m = Some O.
  Proof.
    intros H. apply in_app_or in H as [H|H]; apply In_nth_error in H as (m & Hm).
    - assert (L : m < length l1) by (apply nth_error_Some; congruence).
      exists m. split; [lia|]. rewrite nth_error_app1 by exact L. exact Hm.
    - exists (length l1 + S m). split; [lia|]. rewrite nth_error_app2 by lia.
      replace (length l1 + S m - length l1) with (S m) by lia. exact Hm.
  Qed.

  (** ** IP22: joint and pairwise independence *)
  Theorem findep_pindep Os : FIndep Os -> PIndep Os.
  Proof.
    intros H i j Oi Oj N Hi Hj k k'. destruct (H (fun m => if Nat.eqb m i then k else k')) as (c & C). exists c. split.
    - pose proof (C i Oi Hi) as E. rewrite Nat.eqb_refl in E. exact E.
    - pose proof (C j Oj Hj) as E. rewrite (proj2 (Nat.eqb_neq j i) (not_eq_sym N)) in E. exact E.
  Qed.

  Theorem findep_cons O Os : FIndep (O :: Os) <-> Indep O (obs_meets Os) /\ FIndep Os.
  Proof.
    split.
    - intros H. split.
      + intros k k'. destruct (H (fun m => match m with 0 => k | S _ => k' end)) as (c & C). exists c. split; [exact (C 0 O eq_refl)|].
        apply meets_oeq. intros O' K. apply In_nth_error in K as (n & Hn). exact (C (S n) O' Hn).
      + intros f. destruct (H (fun m => match m with 0 => f 0 | S m' => f m' end)) as (c & C). exists c.
        intros m O' Hm. exact (C (S m) O' Hm).
    - intros [A B] f. destruct (B (fun m => f (S m))) as (c' & C'). destruct (A (f 0) c') as (c & C1 & C2). exists c.
      intros [|m] O' Hm; cbn in Hm.
      + injection Hm as <-. exact C1.
      + exact (o_trans O' _ _ _ (proj1 (meets_oeq Os c c') C2 O' (nth_error_In _ _ Hm)) (C' m O' Hm)).
  Qed.

  Theorem findep_split (l1 l2 : list (Observer I)) Oi : FIndep (l1 ++ Oi :: l2) -> Indep Oi (obs_meets (l1 ++ l2)).
  Proof.
    intros H k k'. destruct (H (fun m => if Nat.eqb m (length l1) then k else k')) as (c & C). exists c. split.
    - pose proof (C _ Oi (nth_cut_self l1 l2 Oi)) as E. rewrite Nat.eqb_refl in E. exact E.
    - apply meets_oeq. intros O K. destruct (nth_cut_pos l1 l2 Oi O K) as (m & N & Hm).
      pose proof (C m O Hm) as E. rewrite (proj2 (Nat.eqb_neq m (length l1)) N) in E. exact E.
  Qed.

  (** ** IP24: the forms of "at most one dimension is ambiguous" *)
  Theorem fthin_cons O Os {M} (S : Sem M I) x :
    FThin (O :: Os) S x <-> (forall O', In O' Os -> JThin O O' S x) /\ FThin Os S x.
  Proof.
    split.
    - intros T. split.
      + intros O' K. apply In_nth_error in K as (n & Hn). exact (T 0 (Datatypes.S n) O O' ltac:(discriminate) eq_refl Hn).
      + intros i j Oi Oj N Hi Hj. exact (T (Datatypes.S i) (Datatypes.S j) Oi Oj ltac:(congruence) Hi Hj).
    - intros [A B] [|i] [|j] Oi Oj N Hi Hj; cbn in Hi, Hj.
      + contradiction.
      + injection Hi as <-. exact (A Oj (nth_error_In _ _ Hj)).
      + injection Hj as <-. exact (jthin_sym _ _ _ _ (A Oi (nth_error_In _ _ Hi))).
      + exact (B i j Oi Oj ltac:(congruence) Hi Hj).
  Qed.

  Theorem fone_fthin Os {M} (S : Sem M I) x : FOne Os S x -> FThin Os S x.
  Proof.
    intros (k & U) i j Oi Oj N Hi Hj. destruct (Nat.eq_dec i k) as [->|Ni].
    - apply unamb2_thin. exact (U j Oj (not_eq_sym N) Hj).
    - apply unamb1_thin. exact (U i Oi Ni Hi).
  Qed.

  Theorem fthin_notwo Os {M} (S : Sem M I) x : FThin Os S x -> FNoTwo Os S x.
  Proof.
    intros T i j Oi Oj N Hi Hj [(a & b & A & B & Na) (c & d & C & D & Nc)].
    destruct (T i j Oi Oj N Hi Hj a b c d A B C D) as [E|E]; contradiction.
  Qed.

  Theorem notwo_fthin Os {M} (S : Sem M I) x : ODec Os -> FNoTwo Os S x -> FThin Os S x.
  Proof.
    intros D NT i j Oi Oj N Hi Hj k1 k2 k3 k4 H1 H2 H3 H4.
    destruct (D Oi (nth_error_In _ _ Hi) k1 k2) as [E|E1]; [left; exact E|].
    destruct (D Oj (nth_error_In _ _ Hj) k3 k4) as [E|E2]; [right; exact E|].
    exfalso. apply (NT i j Oi Oj N Hi Hj). split; [exists k1, k2|exists k3, k4]; auto.
  Qed.

  Lemma amb_scan Os {M} (S : Sem M I) x : AmbDec Os S x ->
    (forall j Oj, nth_error Os j = Some Oj -> Unamb1 Oj S x) \/ (exists k Ok, nth_error Os k = Some Ok /\ Amb Ok S x).
  Proof.
    induction Os as [|O Os IH]; intros D.
    - left. intros [|j] Oj H; discriminate H.
    - destruct (D O (or_introl eq_refl)) as [A|U]; [right; exists 0, O; split; [reflexivity|exact A]|].
      destruct (IH (fun O' K => D O' (or_intror K))) as [V|(k & Ok & Hk & A)].
      + left. intros [|j] Oj H; cbn in H; [injection H as <-; exact U|exact (V j Oj H)].
      + right. exists (Datatypes.S k), Ok. split; assumption.
  Qed.

  Theorem fthin_fone Os {M} (S : Sem M I) x : AmbDec Os S x -> FThin Os S x -> FOne Os S x.
  Proof.
    intros D T. destruct (amb_scan Os S x D) as [U|(k & Ok & Hk & (a & b & A & B & Na))].
    - exists 0. intros j Oj _ Hj. exact (U j Oj Hj).
    - exists k. intros j Oj N Hj k3 k4 H3 H4.
      destruct (T k j Ok Oj (not_eq_sym N) Hk Hj a b k3 k4 A B H3 H4) as [E|E]; [contradiction|exact E].
  Qed.

  Lemma oeq_scan_one (O : Observer I) (D : forall i j, oeq O i j \/ ~ oeq O i j) a (l : list I) :
    (forall b, In b l -> oeq O a b) \/ (exists b, In b l /\ ~ oeq O a b).
  Proof.
    induction l as [|b l IH]; [left; intros b []|].
    destruct (D a b) as [E|N]; [|right; exists b; split; [left; reflexivity|exact N]].
    destruct IH as [A|(b' & K & N)]; [left; intros b' [<-|K]; [exact E|exact (A b' K)]|right; exists b'; split; [right; exact K|exact N]].
  Qed.

  Lemma oeq_scan (O : Observer I) (D : forall i j, oeq O i j \/ ~ oeq O i j) (ks : list I) :
    (forall a b, In a ks -> In b ks -> oeq O a b) \/ (exists a b, In a ks /\ In b ks /\ ~ oeq O a b).
  Proof.
    induction ks as [|a l IH]; [left; intros a b []|].
    destruct (oeq_scan_one O D a l) as [A|(b & K & N)]; [|right; exists a, b; repeat split; [left; reflexivity|right; exact K|exact N]].
    destruct IH as [B|(a' & b & Ka & Kb & N)]; [|right; exists a', b; repeat split; [right; exact Ka|right; exact Kb|exact N]].
    left. intros a' b' [<-|Ka] [<-|Kb].
    - apply o_refl.
    - exact (A b' Kb).
    - exact (o_sym O _ _ (A a' Ka)).
    - exact (B a' b' Ka Kb).
  Qed.

  Theorem ambdec_finite (O : Observer I) {M} (S : Sem M I) x (ks : list I) :
    (forall i j, oeq O i j \/ ~ oeq O i j) -> (forall k, S x k <-> In k ks) -> Amb O S x \/ Unamb1 O S x.
  Proof.
    intros D L. destruct (oeq_scan O D ks) as [A|(a & b & Ka & Kb & N)].
    - right. intros k k' Sk Sk'. apply A; apply L; assumption.
    - left. exists a, b. repeat split; [apply L, Ka|apply L, Kb|exact N].
  Qed.

  (** ** IP25: sufficiency, without independence or decidability *)
  Lemma thin_meets O Os {M} (S : Sem M I) x : (forall O', In O' Os -> JThin O O' S x) -> JThin O (obs_meets Os) S x.
  Proof.
    induction Os as [|O' Os IH]; intros A k1 k2 k3 k4 H1 H2 H3 H4; [right; exact Logic.I|].
    destruct (A O' (or_introl eq_refl) k1 k2 k3 k4 H1 H2 H3 H4) as [E|E]; [left; exact E|].
    destruct (IH (fun O'' K => A O'' (or_intror K)) k1 k2 k3 k4 H1 H2 H3 H4) as [F|F]; [left; exact F|].
    right. split; assumption.
  Qed.

  Lemma fthin_ieq Os {M M2} (S : Sem M I) (S2 : Sem M2 I) x y :
    FThin Os S x -> (forall O, In O Os -> IEq S S2 O x y) -> (Interpretable S x <-> Interpretable S2 y) ->
    IEq S S2 (obs_meets Os) x y.
  Proof.
    induction Os as [|O Os IH]; intros T E Hi.
    - intros i. cbn [obs_meets]. rewrite !seen_total. exact Hi.
    - apply fthin_cons in T as [A B].
      exact (thin_l_lift O (obs_meets Os) S S2 x y (thin_meets O Os S x A)
               (conj (E O (or_introl eq_refl)) (IH B (fun O' K => E O' (or_intror K)) Hi))).
  Qed.

  Theorem fthin_flifts Os {M} (S : Sem M I) x : Os <> [] -> FThin Os S x -> FLifts Os S x.
  Proof.
    intros NE T M2 S2 y E. destruct Os as [|O Os']; [contradiction|].
    apply fthin_ieq; [exact T|exact E|exact (ieq_interp _ _ _ _ _ (E O (or_introl eq_refl)))].
  Qed.

  Theorem flifts_nil {M} (S : Sem M I) x : FLifts [] S x <-> (I -> False).
  Proof.
    split.
    - intros L i. pose proof (L unit (fun _ _ => False) tt (fun O K => match K with end) i) as A.
      pose proof (L unit (fun _ _ => True) tt (fun O K => match K with end) i) as B.
      destruct (proj1 A (proj2 B (ex_intro _ i (conj Logic.I Logic.I)))) as (j & [] & _).
    - intros N M2 S2 y _ i. destruct (N i).
  Qed.

  Theorem flifts_single O {M} (S : Sem M I) x : FLifts [O] S x.
  Proof.
    intros M2 S2 y E. exact (total_r_lift O (obs_total I) S S2 x y (fun _ _ => Logic.I) (E O (or_introl eq_refl))).
  Qed.

  Theorem fthin_single O {M} (S : Sem M I) x : FThin [O] S x.
  Proof. intros [|[|i]] [|[|j]] Oi Oj N Hi Hj; cbn in Hi, Hj; try discriminate; congruence. Qed.

  Theorem fthin_uninterp Os {M} (S : Sem M I) x : ~ Interpretable S x -> FThin Os S x.
  Proof. intros N i j Oi Oj _ _ _. apply uninterp_thin, N. Qed.

  (** FLifts depends only on the set of members. *)
  Theorem flifts_members Os Os' {M} (S : Sem M I) x :
    (forall O, In O Os <-> In O Os') -> FLifts Os S x -> FLifts Os' S x.
  Proof.
    intros H L M2 S2 y E. apply (ieq_finer _ _ (meets_incl Os Os' (fun O K => proj2 (H O) K))).
    apply L. intros O K. apply E, H, K.
  Qed.

  (** ** IP26: necessity *)
  Lemma flifts_lifts Os (A B : Observer I) {M} (S : Sem M I) x :
    (forall O, In O Os -> Finer A O \/ Finer B O) -> Finer (obs_meets Os) A -> Finer (obs_meets Os) B ->
    FLifts Os S x -> Lifts A B S x.
  Proof.
    intros C FA FB L M2 S2 y [EA EB].
    apply (ieq_finer _ _ (meet_glb _ _ _ FA FB)). apply L.
    intros O K. destruct (C O K) as [F|F]; [exact (ieq_finer _ _ F _ _ _ _ EA)|exact (ieq_finer _ _ F _ _ _ _ EB)].
  Qed.

  Theorem flifts_split_lifts (l1 l2 : list (Observer I)) Oi {M} (S : Sem M I) x :
    FLifts (l1 ++ Oi :: l2) S x -> Lifts Oi (obs_meets (l1 ++ l2)) S x.
  Proof.
    apply flifts_lifts.
    - intros O K. apply in_app_or in K as [K|[<-|K]].
      + right. apply meets_finer, in_or_app. left. exact K.
      + left. apply finer_refl.
      + right. apply meets_finer, in_or_app. right. exact K.
    - apply meets_finer, in_or_app. right. left. reflexivity.
    - apply meets_incl. intros O K. apply in_app_or in K as [K|K]; apply in_or_app; [left|right; right]; exact K.
  Qed.

  Theorem flifts_thin Os {M} (S : Sem M I) x : FIndep Os -> ODec Os -> FLifts Os S x -> FThin Os S x.
  Proof.
    intros FI D L i j Oi Oj N Hi Hj.
    destruct (nth_error_split Os i Hi) as (l1 & l2 & -> & Len). subst i.
    assert (DR : ODec (l1 ++ l2)).
    { intros O K. apply D. apply in_app_or in K as [K|K]; apply in_or_app; [left|right; right]; exact K. }
    pose proof (lifts_thin Oi (obs_meets (l1 ++ l2)) S x (findep_split l1 l2 Oi FI)
                  (D Oi (nth_error_In _ _ Hi)) (meets_dec _ DR) (flifts_split_lifts l1 l2 Oi S x L)) as T.
    apply (jthin_finer_r Oi (obs_meets (l1 ++ l2)) Oj S x); [|exact T].
    apply meets_finer. exact (nth_cut_in l1 l2 Oi j Oj (not_eq_sym N) Hj).
  Qed.

  (** ** IP27: the NS condition for finite families *)
  Theorem flifts_iff Os {M} (S : Sem M I) x :
    Os <> [] -> FIndep Os -> ODec Os -> (FLifts Os S x <-> FThin Os S x).
  Proof. intros NE FI D. split; [apply flifts_thin; assumption|apply fthin_flifts, NE]. Qed.

  Theorem flifts_iff_one Os {M} (S : Sem M I) x :
    Os <> [] -> FIndep Os -> ODec Os -> AmbDec Os S x -> (FLifts Os S x <-> FOne Os S x).
  Proof.
    intros NE FI D A. rewrite (flifts_iff Os S x NE FI D). split; [apply fthin_fone, A|apply fone_fthin].
  Qed.

  Theorem flifts_iff_notwo Os {M} (S : Sem M I) x :
    Os <> [] -> FIndep Os -> ODec Os -> (FLifts Os S x <-> FNoTwo Os S x).
  Proof.
    intros NE FI D. rewrite (flifts_iff Os S x NE FI D). split; [apply fthin_notwo|apply notwo_fthin, D].
  Qed.

  (** Lifting for the family from binary lifting of every pair of positions. *)
  Theorem plifts_flifts Os {M} (S : Sem M I) x : Os <> [] -> PIndep Os -> ODec Os ->
    (forall i j Oi Oj, i <> j -> nth_error Os i = Some Oi -> nth_error Os j = Some Oj -> Lifts Oi Oj S x) ->
    FLifts Os S x.
  Proof.
    intros NE P D L. apply fthin_flifts; [exact NE|]. intros i j Oi Oj N Hi Hj.
    apply lifts_thin; [exact (P i j Oi Oj N Hi Hj)|exact (D Oi (nth_error_In _ _ Hi))|exact (D Oj (nth_error_In _ _ Hj))|].
    exact (L i j Oi Oj N Hi Hj).
  Qed.

  Theorem flifts_iff_lifts Os {M} (S : Sem M I) x : Os <> [] -> FIndep Os -> ODec Os ->
    (FLifts Os S x <->
     forall i j Oi Oj, i <> j -> nth_error Os i = Some Oi -> nth_error Os j = Some Oj -> Lifts Oi Oj S x).
  Proof.
    intros NE FI D. split.
    - intros L i j Oi Oj N Hi Hj. apply thin_lifts. exact (flifts_thin Os S x FI D L i j Oi Oj N Hi Hj).
    - apply plifts_flifts; [exact NE|apply findep_pindep, FI|exact D].
  Qed.

  (** Binary degeneration. *)
  Theorem flifts_two (O1 O2 : Observer I) {M} (S : Sem M I) x : FLifts [O1; O2] S x <-> Lifts O1 O2 S x.
  Proof.
    split.
    - intros L M2 S2 y [A B]. apply (ieq_finer _ _ (fun i j E => proj1 (meets_pair O1 O2 i j) E)).
      apply L. intros O [<-|[<-|[]]]; assumption.
    - intros L M2 S2 y E. apply (ieq_finer _ _ (fun i j E => proj2 (meets_pair O1 O2 i j) E)).
      apply L. split; apply E; [left|right; left]; reflexivity.
  Qed.

  Theorem fthin_two (O1 O2 : Observer I) {M} (S : Sem M I) x : FThin [O1; O2] S x <-> JThin O1 O2 S x.
  Proof.
    split; [intros T; exact (T 0 1 O1 O2 ltac:(discriminate) eq_refl eq_refl)|].
    intros T [|[|[|i]]] [|[|[|j]]] Oi Oj N Hi Hj; cbn in Hi, Hj; try discriminate; try congruence.
    - injection Hi as <-. injection Hj as <-. exact T.
    - injection Hi as <-. injection Hj as <-. exact (jthin_sym _ _ _ _ T).
  Qed.

  Theorem findep_two (O1 O2 : Observer I) : FIndep [O1; O2] <-> Indep O1 O2.
  Proof.
    split.
    - intros H k k'. destruct (H (fun m => match m with 0 => k | _ => k' end)) as (c & C).
      exists c. split; [exact (C 0 O1 eq_refl)|exact (C 1 O2 eq_refl)].
    - intros H f. destruct (H (f 0) (f 1)) as (c & C1 & C2). exists c.
      intros [|[|[|m]]] O Hm; cbn in Hm; try discriminate; injection Hm as <-; assumption.
  Qed.

  Theorem lifts_iff_via_family (O1 O2 : Observer I) {M} (S : Sem M I) x : Indep O1 O2 ->
    (forall i j, oeq O1 i j \/ ~ oeq O1 i j) -> (forall i j, oeq O2 i j \/ ~ oeq O2 i j) ->
    (Lifts O1 O2 S x <-> JThin O1 O2 S x).
  Proof.
    intros H D1 D2. rewrite <- flifts_two, <- fthin_two. apply flifts_iff.
    - discriminate.
    - apply findep_two, H.
    - intros O [<-|[<-|[]]]; assumption.
  Qed.
End FLift.
