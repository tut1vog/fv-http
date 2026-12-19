(** * IP19 (file IPFamily): finite families of observers

    A finite family is a list [Os] of observers; [obs_meets Os] sees
    what any member sees ([meets_oeq]); the empty family is [obs_total]
    and a two-element family is [obs_meet] up to equivalence
    ([meets_pair]).

    - Joint preservation implies each member's ([meets_proj]; IP12 for
      families).
    - [FRect S Os x]: for every choice of one intent of [x] per member
      (a list [ks] aligned with [Os]) there is one intent of [x] that
      agrees with each choice for its member.  It is the binary
      [JRect] for two members ([frect_pair]), holds for unambiguous and
      uninterpretable messages ([unamb_frect], [uninterp_frect]).
    - IP15 for families: [isub_frect] and [frect_lift] -- if both sides
      are rectangular for the family and each member's observation is
      preserved, the joint observation is preserved.  The family must be
      non-empty: for [Os = nil] the premises say nothing while the
      conclusion is [obs_total]-equivalence ([frect_lift_nil_fails]).
    - n >= 3, [parity]: on three bits with the three coordinate
      observers, the even-parity and odd-parity messages have the same
      observation for every pair of coordinates ([parity_pairwise], so a
      fortiori for each coordinate) and different joint observations
      ([parity_not_joint]).  Each message is rectangular for every pair
      of coordinates ([parity_pair_rect]) and not for the family
      ([parity_not_frect]).  So preserving all pairwise correlations
      does not preserve the joint intent, and pairwise rectangularity
      is not family rectangularity: correlation of order 3 is invisible
      to every pair of fields.  Nor does splitting the family as one
      member against the meet of the others help
      ([parity_not_split_rect]). *)
From Stdlib Require Import List Setoid Bool.
From FvHttp Require Import IPIntent IPPreserve IPRefine IPJoint IPRect.
Import ListNotations.

Fixpoint obs_meets {I} (Os : list (Observer I)) : Observer I :=
  match Os with
  | [] => obs_total I
  | Ob :: Os' => obs_meet Ob (obs_meets Os')
  end.

Lemma meets_oeq {I} (Os : list (Observer I)) i j : oeq (obs_meets Os) i j <-> forall Ob, In Ob Os -> oeq Ob i j.
Proof.
  induction Os as [|Ob Os IH]; cbn.
  - split; [intros _ Ob []|intros _; exact Logic.I].
  - rewrite IH. split; [intros [A B] Ob' [<-|H]; [exact A|apply B, H]|intros H; split; [apply H; left; reflexivity|intros Ob' K; apply H; right; exact K]].
Qed.

Lemma meets_finer {I} (Os : list (Observer I)) Ob : In Ob Os -> Finer (obs_meets Os) Ob.
Proof. intros H i j E. apply (proj1 (meets_oeq Os i j) E Ob H). Qed.

Lemma meets_pair {I} (O1 O2 : Observer I) i j : oeq (obs_meets [O1; O2]) i j <-> oeq (obs_meet O1 O2) i j.
Proof. cbn. split; [intros (A & B & _); split; assumption|intros [A B]; repeat split; assumption]. Qed.

Theorem meets_proj {M1 M2 I} (S1 : Sem M1 I) (S2 : Sem M2 I) Os x y :
  IEq S1 S2 (obs_meets Os) x y -> forall Ob, In Ob Os -> IEq S1 S2 Ob x y.
Proof. intros H Ob K. exact (ieq_finer _ _ (meets_finer Os Ob K) S1 S2 x y H). Qed.

Definition FRect {M I} (S : Sem M I) (Os : list (Observer I)) (x : M) : Prop :=
  Interpretable S x -> forall ks, Forall2 (fun _ k => S x k) Os ks ->
  exists c, S x c /\ Forall2 (fun Ob k => oeq Ob c k) Os ks.

Lemma forall2_choice {A B} (P : A -> B -> Prop) (l : list A) :
  (forall a, In a l -> exists b, P a b) -> exists l', Forall2 P l l'.
Proof.
  induction l as [|a l IH]; intros H; [exists []; constructor|].
  destruct (H a (or_introl eq_refl)) as (b & Hb). destruct IH as (l' & Hl'); [intros a' K; apply H; right; exact K|].
  exists (b :: l'). constructor; assumption.
Qed.

Lemma forall2_in {A B} (P : A -> B -> Prop) l l' a : Forall2 P l l' -> In a l -> exists b, P a b /\ In b l'.
Proof.
  intros F. induction F as [|a' b l0 l0' Hp F IH]; [intros []|]. intros [<-|K].
  - exists b. split; [exact Hp|left; reflexivity].
  - destruct (IH K) as (b' & Hb & Hi). exists b'. split; [exact Hb|right; exact Hi].
Qed.

Theorem unamb_frect {M I} (S : Sem M I) Os x : Unambiguous S x -> FRect S Os x.
Proof.
  intros U (c & Sc) ks F. exists c. split; [exact Sc|].
  induction F as [|Ob k Os' ks' Hk F IH]; constructor; [rewrite (U c k Sc Hk); apply o_refl|exact IH].
Qed.

Theorem uninterp_frect {M I} (S : Sem M I) Os x : ~ Interpretable S x -> FRect S Os x.
Proof. intros N H. contradiction. Qed.

Theorem frect_pair {M I} (S : Sem M I) (O1 O2 : Observer I) x : FRect S [O1; O2] x <-> JRect O1 O2 S x.
Proof.
  split.
  - intros R k k' Sk Sk'. destruct (R (ex_intro _ k Sk) [k; k'] ltac:(repeat constructor; assumption)) as (c & Sc & F).
    inversion F as [|? ? ? ? A F']; subst. inversion F' as [|? ? ? ? B _]; subst. exists c. auto.
  - intros R _ ks F. inversion F as [|? k ? ks' Sk F']; subst. inversion F' as [|? k' ? ks'' Sk' F'']; subst.
    inversion F''; subst. destruct (R k k' Sk Sk') as (c & Sc & A & B). exists c. split; [exact Sc|repeat constructor; assumption].
Qed.

Theorem isub_frect {M1 M2 I} (S1 : Sem M1 I) (S2 : Sem M2 I) (Os : list (Observer I)) x y :
  Os <> [] -> (forall Ob, In Ob Os -> ISub S1 S2 Ob x y) -> FRect S2 Os y -> ISub S1 S2 (obs_meets Os) x y.
Proof.
  intros NE H R. apply isub_lift. intros i Si.
  assert (C : forall Ob, In Ob Os -> exists k, S2 y k /\ oeq Ob i k).
  { intros Ob K. exact (proj1 (isub_lift _ _ _ _ _) (H Ob K) i Si). }
  destruct (forall2_choice _ Os C) as (ks & F).
  assert (Iy : Interpretable S2 y).
  { destruct Os as [|Ob Os']; [contradiction|]. destruct (C Ob (or_introl eq_refl)) as (k & Sk & _). exists k. exact Sk. }
  destruct (R Iy ks (Forall2_impl _ (fun Ob k (P : S2 y k /\ oeq Ob i k) => proj1 P) F)) as (c & Sc & G).
  exists c. split; [exact Sc|]. apply meets_oeq. intros Ob K.
  clear - F G K. revert ks F G. induction Os as [|Ob' Os IH]; [destruct K|]. intros ks F G.
  inversion F as [|? k ? ks' [_ A] F']; subst. inversion G as [|? ? ? ? B G']; subst.
  destruct K as [E|K]; [subst Ob'; exact (o_trans Ob _ _ _ A (o_sym Ob _ _ B))|exact (IH K ks' F' G')].
Qed.

Theorem frect_lift {M1 M2 I} (S1 : Sem M1 I) (S2 : Sem M2 I) (Os : list (Observer I)) x y :
  Os <> [] -> FRect S1 Os x -> FRect S2 Os y -> (forall Ob, In Ob Os -> IEq S1 S2 Ob x y) -> IEq S1 S2 (obs_meets Os) x y.
Proof.
  intros NE R1 R2 H. apply isub_antisym.
  - apply isub_frect; [exact NE| |exact R2]. intros Ob K. exact (proj1 (proj1 (ieq_isub _ _ _ _ _) (H Ob K))).
  - apply isub_frect; [exact NE| |exact R1]. intros Ob K. exact (proj2 (proj1 (ieq_isub _ _ _ _ _) (H Ob K))).
Qed.

Theorem frect_lift_nil_fails :
  FRect (fun (b : bool) (_ : unit) => b = true) [] true /\ FRect (fun (b : bool) (_ : unit) => b = true) [] false /\
  ~ IEq (fun (b : bool) (_ : unit) => b = true) (fun (b : bool) (_ : unit) => b = true) (obs_meets []) true false.
Proof.
  split; [|split].
  - intros _ ks F. inversion F; subst. exists tt. split; [reflexivity|constructor].
  - intros (u & E). discriminate E.
  - intros H. destruct (proj1 (H tt) (seen_intro _ _ _ _ eq_refl)) as (u & E & _). discriminate E.
Qed.

(** ** n = 3: pairwise preservation is not joint preservation *)
Definition bits : Type := bool * bool * bool.
Definition P1 : Observer bits := obs_ker (fun t : bits => fst (fst t)).
Definition P2 : Observer bits := obs_ker (fun t : bits => snd (fst t)).
Definition P3 : Observer bits := obs_ker (fun t : bits => snd t).

Definition parity : Sem bool bits := fun m t => xorb (xorb (fst (fst t)) (snd (fst t))) (snd t) = m.

Ltac bits_ieq f :=
  apply ieq_lift; split; intros [[a b] c] H; exists (f a b c); cbn in *;
  destruct a, b, c; cbn in *; try discriminate H; repeat split; reflexivity.

Theorem parity_pairwise :
  IEq parity parity (obs_meet P1 P2) false true /\ IEq parity parity (obs_meet P1 P3) false true /\
  IEq parity parity (obs_meet P2 P3) false true.
Proof.
  split; [|split].
  - bits_ieq (fun a b c : bool => (a, b, negb c)).
  - bits_ieq (fun a b c : bool => (a, negb b, c)).
  - bits_ieq (fun a b c : bool => (negb a, b, c)).
Qed.

Theorem parity_components :
  IEq parity parity P1 false true /\ IEq parity parity P2 false true /\ IEq parity parity P3 false true.
Proof.
  destruct parity_pairwise as (A & B & _).
  split; [exact (jeq_proj_l P1 P2 _ _ _ _ (proj2 (jeq_meet P1 P2 _ _ _ _) A))|].
  split; [exact (jeq_proj_r P1 P2 _ _ _ _ (proj2 (jeq_meet P1 P2 _ _ _ _) A))|].
  exact (jeq_proj_r P1 P3 _ _ _ _ (proj2 (jeq_meet P1 P3 _ _ _ _) B)).
Qed.

Theorem parity_not_joint : ~ IEq parity parity (obs_meets [P1; P2; P3]) false true.
Proof.
  intros H. destruct (proj1 (H (false, false, false)) (seen_intro parity _ false (false, false, false) eq_refl)) as ([[a b] c] & E & A & B & C & _).
  cbn in *. subst. discriminate E.
Qed.

Theorem parity_pair_rect m :
  JRect P1 P2 parity m /\ JRect P1 P3 parity m /\ JRect P2 P3 parity m.
Proof.
  split; [|split]; intros [[a b] c] [[a' b'] c'] H H'; cbn in *.
  - exists (a, b', xorb (xorb a b') m). cbn. split; [destruct a, b', m; reflexivity|auto].
  - exists (a, xorb (xorb a c') m, c'). cbn. split; [destruct a, c', m; reflexivity|auto].
  - exists (xorb (xorb b c') m, b, c'). cbn. split; [destruct b, c', m; reflexivity|auto].
Qed.

Theorem parity_not_frect m : ~ FRect parity [P1; P2; P3] m.
Proof.
  intros R. destruct m.
  - destruct (R (ex_intro _ (true, false, false) eq_refl) [(true, false, false); (false, true, false); (true, false, false)]
      ltac:(repeat constructor)) as ([[a b] c] & E & F).
    inversion F as [|? ? ? ? A F1]; subst. inversion F1 as [|? ? ? ? B F2]; subst. inversion F2 as [|? ? ? ? C _]; subst.
    cbn in *. subst. discriminate E.
  - destruct (R (ex_intro _ (false, false, false) eq_refl) [(true, true, false); (true, true, false); (false, true, true)]
      ltac:(repeat constructor)) as ([[a b] c] & E & F).
    inversion F as [|? ? ? ? A F1]; subst. inversion F1 as [|? ? ? ? B F2]; subst. inversion F2 as [|? ? ? ? C _]; subst.
    cbn in *. subst. discriminate E.
Qed.

(** Splitting the family as one member against the meet of the others does not help either. *)
Theorem parity_not_split_rect m : ~ JRect P1 (obs_meet P2 P3) parity m.
Proof.
  intros R. destruct m.
  - destruct (R (true, false, false) (false, true, false) eq_refl eq_refl) as ([[a b] c] & E & A & B & C).
    cbn in *. subst. discriminate E.
  - destruct (R (false, false, false) (true, true, false) eq_refl eq_refl) as ([[a b] c] & E & A & B & C).
    cbn in *. subst. discriminate E.
Qed.
