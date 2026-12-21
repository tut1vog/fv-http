(** * MT10, result 5 (file MTToy): a synthetic instance with all three properties

    The domain is infinite: [buf] ranges over [nat], and chains and
    message lists have any length.  What the instance shows is an infinite
    domain in which each concrete input (a code) has exactly one
    execution, so its executions are effectively enumerable ([toy_en]),
    and one uniform decider covers every input ([toy_D]).  MTToyEffective
    gives the same instance with a raw [list nat] representation
    ([MTEffective.EffectiveCQ]).

    An abstract chain of framing components.  The input is a list of
    messages, each either unambiguous ([false]) or ambiguous ([true]);
    every component reads an unambiguous message the canonical way
    ([true]) and an ambiguous one according to its own choice [pick].
    Implementations also carry an internal buffer size [buf], which shows
    up in their traces but not in observations.

    - Universe [toyU]: implementations [timpl], contexts are chain
      lengths, environments are message lists, implementation traces
      record for each message and each hop the reading and the buffer.
      The observation keeps the readings only; the criterion [toy_crit]
      is agreement: for every message, any two hops give the same
      reading.
    - Profile space [toyP]: a profile is a bare [pick]; profile traces are
      reading tables (another type than implementation traces).
    - Security definition [toy_sd]: the SD observation pairs each hop with
      the next ([adj]), and [toy_sdsafe] asks every adjacent pair to be
      equal.  It is written without [toy_crit] (checked on the closures by
      [scripts/check-mt.sh]); [agree_adj] is the theorem that they agree.
    - Presentation: codes [(n, picks, messages)], validity [1 <= n] and
      [length picks = n], decided by a boolean.
    - Decider [toy_D]: compute the reading table and check adjacent pairs
      (from [MTDecision.enum_decidable]: each valid code has exactly one
      trace).

    [toy_central]: Admissible ∧ Expressive ∧ Adequate ∧ Decidable, so
    [CentralQuestion toyU]; [toy_nontrivial]: the criterion is
    non-trivial (a single hop is safe, two hops with different picks on
    an ambiguous message are not), so by [MTCentral.central_nontrivial]
    the decider answers both ways.  This is a synthetic model: it says
    nothing about any HTTP implementation. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import MTUniverse MTSemantics MTObservation MTContext MTCriterion
  MTExpressiveness MTAdequacy MTDecision MTCentral.
Import ListNotations.

Record timpl := TI { pick : bool; buf : nat }.

Definition interp (p : bool) (m : bool) : bool := if m then p else true.

(** ** The criterion and the SD notions, written separately *)
Definition toy_crit (o : list (list bool)) : Prop :=
  Forall (fun row => forall a b, In a row -> In b row -> a = b) o.

Fixpoint adj (row : list bool) : list (bool * bool) :=
  match row with
  | x :: ((y :: _) as r) => (x, y) :: adj r
  | _ => []
  end.

Definition toy_alpha (o : list (list bool)) : list (list (bool * bool)) := map adj o.
Definition toy_sdsafe (s : list (list (bool * bool))) : Prop := Forall (Forall (fun pr => fst pr = snd pr)) s.

(** ** Universe and Profile space *)
Definition itable (cs : list timpl) (e : list bool) : list (list (bool * nat)) :=
  map (fun m => map (fun i => (interp (pick i) m, buf i)) cs) e.
Definition ptable (ps : list bool) (e : list bool) : list (list bool) :=
  map (fun m => map (fun p => interp p m) ps) e.

Definition toyU : Universe := {|
  Impl := timpl; InDom := fun _ => True;
  Env := list bool; EnvOK := fun _ => True;
  Ctx := nat; arity := fun n => n; LegalCtx := fun _ => True;
  ITr := list (list (bool * nat)); IExec := fun _ cs e t => t = itable cs e;
  Ob := list (list bool); obsI := map (map fst);
  Crit := toy_crit
|}.

Definition toyP : ProfileSpace toyU :=
  Build_ProfileSpace toyU bool (fun _ => True) (list (list bool)) (fun _ ps e t => t = ptable ps e) (fun t => t).

Definition toy_sd : SecDef toyU := Build_SecDef toyU (list (list (bool * bool))) toy_alpha toy_sdsafe.

(** ** Adequacy: agreement is adjacent agreement *)
Lemma agree_cons (x : bool) (r : list bool) :
  (forall a b, In a (x :: r) -> In b (x :: r) -> a = b) <->
  (forall b, In b r -> x = b) /\ (forall a b, In a r -> In b r -> a = b).
Proof.
  split.
  - intros H. split; [intros b I; apply H; [left|right]; auto|intros a b Ia Ib; apply H; right; auto].
  - intros (Hx & Hr) a b [<-|Ia] [<-|Ib].
    + reflexivity.
    + apply Hx, Ib.
    + symmetry. apply Hx, Ia.
    + apply Hr; assumption.
Qed.

Lemma agree_adj row : (forall a b, In a row -> In b row -> a = b) <-> Forall (fun pr => fst pr = snd pr) (adj row).
Proof.
  induction row as [|x r IH].
  - split; [constructor|intros _ a b []].
  - rewrite agree_cons. destruct r as [|y r'].
    + cbn. split; [constructor|intros _; split; [intros b []|intros a b []]].
    + change (adj (x :: y :: r')) with ((x, y) :: adj (y :: r')). rewrite Forall_cons_iff, <- IH. cbn. split.
      * intros (Hx & Hr). split; [apply Hx; left; reflexivity|exact Hr].
      * intros (E & Hr). split; [|exact Hr]. subst y. intros b Ib. apply Hr; [left; reflexivity|exact Ib].
Qed.

Theorem toy_agree o : toy_crit o <-> toy_sdsafe (toy_alpha o).
Proof.
  unfold toy_crit, toy_sdsafe, toy_alpha. rewrite Forall_map. split; intros H; eapply Forall_impl; try exact H;
    intros row; apply agree_adj.
Qed.

Theorem toy_adequate : Adequate toyP toy_sd.
Proof. apply adequate_iff. intros o _. symmetry. apply toy_agree. Qed.

(** ** Expressiveness: forget the buffer *)
Lemma obs_table cs e : obsI toyU (itable cs e) = ptable (map pick cs) e.
Proof.
  cbn. unfold itable, ptable. rewrite map_map. apply map_ext. intros m. rewrite !map_map. reflexivity.
Qed.

Lemma forall2_pick cs ps : Forall2 (fun i p => p = pick i) cs ps -> ps = map pick cs.
Proof. induction 1 as [|i p cs' ps' -> F IH]; [reflexivity|cbn; f_equal; exact IH]. Qed.

Theorem toy_secrel : SecRel (U := toyU) (PS := toyP) (fun i p => p = pick i).
Proof.
  split; [intros i p _ _; exact Logic.I|]. intros C cs ps e _ F o.
  rewrite (forall2_pick cs ps F). split.
  - intros (t & T & <-). exists (ptable (map pick cs) e). split; [reflexivity|].
    cbn in T. rewrite T. symmetry. apply obs_table.
  - intros (t & T & <-). exists (itable cs e). split; [reflexivity|]. cbn in T. rewrite T. apply obs_table.
Qed.

Theorem toy_functional : FunctionalExpressive (PS := toyP).
Proof. exists pick. split; [intros; exact Logic.I|exact (proj2 toy_secrel)]. Qed.

Theorem toy_expressive : Expressive (PS := toyP).
Proof. apply functional_expressive, toy_functional. Qed.

(** ** Effective expressiveness (MT-F02) *)
Definition b2n (b : bool) : nat := if b then 1 else 0.
Definition n2b (n : nat) : bool := negb (n =? 0).
Lemma n2b_b2n b : n2b (b2n b) = b.
Proof. destruct b; reflexivity. Qed.

(** Implementations are encoded by their pick and buffer; a profile code
    is read from its first number. *)
Definition toy_ienc : ImplEnc toyU := fun i => [b2n (pick i); buf i].
Definition toy_pdec : ProfDec toyP := fun c => match c with x :: _ => n2b x | [] => false end.

Lemma toy_pdec_ienc i : toy_pdec (toy_ienc i) = pick i.
Proof. apply n2b_b2n. Qed.

Lemma forall2_graph_pick (t : list nat -> list nat) (Ht : forall c, t c = c) cs ps :
  Forall2 (fun i p => p = toy_pdec (t (toy_ienc i))) cs ps -> Forall2 (fun i p => p = pick i) cs ps.
Proof. apply Forall2_impl. intros i p ->. rewrite Ht. apply toy_pdec_ienc. Qed.

Definition toy_effective : EffectiveExpressive (PS := toyP) toy_ienc toy_pdec.
Proof.
  exists (fun c => c). split; [intros; exact Logic.I|].
  intros C cs ps e L F. apply (proj2 toy_secrel C cs ps e L), (forall2_graph_pick (fun c => c) (fun c => eq_refl)), F.
Defined.

(** A lossy encoding: the same space is functionally expressive, and no
    translation of the encoding is exact. *)
Theorem lossy_not_effective :
  FunctionalExpressive (PS := toyP) /\ (EffectiveExpressive (PS := toyP) (fun _ => []) toy_pdec -> False).
Proof.
  split; [exact toy_functional|]. intros (t & _ & X).
  set (p := toy_pdec (t [])).
  assert (L : @LegalI toyU 2 [TI true 0; TI false 0] [true]).
  { refine (conj Logic.I (conj _ (conj eq_refl (conj _ Logic.I)))); cbn; repeat constructor. }
  assert (I : IObs (U := toyU) 2 [TI true 0; TI false 0] [true] [[true; false]])
    by (exists (itable [TI true 0; TI false 0] [true]); split; reflexivity).
  destruct (proj1 (X 2 [TI true 0; TI false 0] [p; p] [true] L
     (Forall2_cons _ _ eq_refl (Forall2_cons _ _ eq_refl (Forall2_nil _))) _) I) as (u & U & E).
  cbn in U, E. subst u. unfold ptable in E. cbn in E. destruct p; discriminate E.
Qed.

(** ** Presentation and decider *)
Definition toy_pres : Pres toyU toyP :=
  Build_Pres toyU toyP (nat * list bool * list bool)
    (fun x => 1 <= fst (fst x) /\ length (snd (fst x)) = fst (fst x))
    (fun x => fst (fst x)) (fun x => snd (fst x)) (fun x => snd x).

Definition toy_vb (t : list (list bool)) : bool :=
  forallb (fun row => forallb (fun pr => Bool.eqb (fst pr) (snd pr)) (adj row)) t.

Definition toy_en (x : Code toy_pres) : list (list (list bool)) := [ptable (snd (fst x)) (snd x)].

Definition toy_D (x : Code toy_pres) : bool := forallb toy_vb (toy_en x).

Lemma toy_vb_spec t : toy_vb t = true <-> SDverdict toy_sd (obsP toyP t).
Proof.
  unfold toy_vb, SDverdict. cbn. unfold toy_sdsafe, toy_alpha. rewrite forallb_forall, Forall_map, Forall_forall.
  split; intros H row I; specialize (H row I).
  - rewrite forallb_forall in H. apply Forall_forall. intros pr Ip. apply Bool.eqb_prop, H, Ip.
  - rewrite forallb_forall. intros pr Ip. rewrite Forall_forall in H. rewrite (H pr Ip). apply Bool.eqb_reflx.
Qed.

Theorem toy_decidable : Decidable toy_sd toy_pres toy_D.
Proof.
  apply (enum_decidable toyU toyP toy_sd toy_pres toy_en toy_vb).
  - intros x _ t. cbn. split; [intros ->; left; reflexivity|intros [<-|[]]; reflexivity].
  - exact toy_vb_spec.
Qed.

Theorem toy_admissible : Admissible toyU toyP toy_pres.
Proof.
  split.
  - intros ((n, ps), e) (A & L). cbn in *. refine (conj Logic.I (conj A (conj L (conj _ Logic.I)))).
    apply Forall_forall. intros. exact Logic.I.
  - intros C ps e (_ & A & L & _ & _). exists (C, ps, e). cbn. auto.
  - exists (fun x => (1 <=? fst (fst x)) && (length (snd (fst x)) =? fst (fst x))).
    intros ((n, ps), e). cbn [fst snd Valid toy_pres]. rewrite andb_true_iff, Nat.leb_le, Nat.eqb_eq. reflexivity.
Qed.

Theorem toy_central : CentralQuestion toyU.
Proof.
  exists toyP, toy_sd, toy_pres, toy_D.
  split; [exact toy_admissible|split; [exact toy_expressive|split; [exact toy_adequate|exact toy_decidable]]].
Qed.

(** ** Non-triviality *)
Lemma toy_legal (cs : list timpl) : cs <> [] -> @LegalI toyU (length cs) cs [true].
Proof.
  intros N. destruct cs as [|c cs]; [contradiction|].
  refine (conj Logic.I (conj _ (conj eq_refl (conj _ Logic.I)))); [cbn; lia|].
  apply Forall_forall. intros. exact Logic.I.
Qed.

Theorem toy_nontrivial : CritNonTrivial (U := toyU).
Proof.
  split.
  - exists 1, [TI true 0], [true], (itable [TI true 0] [true]). split; [exact (toy_legal [TI true 0] ltac:(discriminate))|].
    split; [reflexivity|]. intros t T. cbn in T. subst t. cbn.
    repeat constructor. intros a b [<-|[]] [<-|[]]. reflexivity.
  - exists 2, [TI true 0; TI false 7], [true]. split; [exact (toy_legal [TI true 0; TI false 7] ltac:(discriminate))|].
    exists (itable [TI true 0; TI false 7] [true]). split; [reflexivity|].
    cbn. intros H. inversion H as [|row rest Hrow _]. cbn in Hrow.
    specialize (Hrow true false (or_introl eq_refl) (or_intror (or_introl eq_refl))). discriminate Hrow.
Qed.

Theorem toy_decider_both :
  exists x1 x2, Valid toy_pres x1 /\ Valid toy_pres x2 /\ toy_D x1 = true /\ toy_D x2 = false.
Proof.
  exact (central_nontrivial toyU toyP toy_sd toy_pres toy_D toy_nontrivial toy_admissible
           toy_expressive toy_adequate toy_decidable).
Qed.

(** The buffer is internal: two implementations that differ only in it
    are represented by the same profile. *)
Theorem toy_buffer_forgotten : forall b n m, SecEq (U := toyU) (PS := toyP) (TI b n) b /\ SecEq (U := toyU) (PS := toyP) (TI b m) b.
Proof. intros b n m. split; exists (fun i p => p = pick i); split; [exact toy_secrel|reflexivity|exact toy_secrel|reflexivity]. Qed.
