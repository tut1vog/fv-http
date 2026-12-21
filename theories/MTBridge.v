(** * MT bridges (file MTBridge): SD v1.0, DA and P3 in the MT framework

    The foundation files (MTUniverse ... MTCentral) mention no SD, DA or
    P3 name.  This file places the existing candidates in the framework;
    it proves no new fact about them and changes no frozen definition.

    SD v1.0 as a security definition ([sd_v10]).  For any universe whose
    observations carry a hop of SD's carrier ([toHop : Ob U -> hop A],
    the shared carrier being a modelling choice, as in DA), the SD
    observation is the hop and [SDsafe] is [HopSI h /\ Exclusive (hr h)],
    the negation of [SDAudit.BoundaryViolation].

    Independent criteria from DA:
    - [DADefs.DToken] (source authenticity and single use of each start
      token): [sd_v10_dtoken_adequate], with no premise, from
      [DACompare.dtoken_iff];
    - [DADefs.DAuth] (source authenticity and uniqueness of
      authorisation): [sd_v10_dauth_sound] (no premise, from
      [DACompare.nobv_dauth]); [sd_v10_dauth_complete] on reachable
      observations whose sends are pairwise covered ([PairCover], from
      [DACompare.dauth_nobv]); [dauth_cover_needed]: without that
      reachability condition a hop satisfies the criterion and violates
      SD, so the condition cannot be dropped.
    - the literature readings of [DAExternal] (no [Hidden], [Overread]
      or [DupRead]): [sd_v10_readings_sound] on reachable observations
      whose sends are [WellAnchored] (constructive), and
      [sd_v10_readings_complete], which needs excluded middle as a
      premise ([DAExternal.bv_readings]): the violation-direction
      criterion reaches SD's safety direction only classically.

    P3 as a Profile space ([p3U], [p3PS]): implementations and profiles
    are P3 objects [P3Core.SP], one per composition (arity one), the
    environment is the first input, and the observation is the input with
    the output sequence.  [p3_obsle_over]: [P3Refine.ObsLe] is the
    [CompOver] level of MT04; [p3_obseq_secrel]: [P3Core.ObsEq] is a
    security relation; [p3_obsle_not_under]: an [ObsLe] pair that is not
    [CompUnder].  So P3's refinement results, and PC conformance read
    through P3-IV-A as [ObsLe], give model-to-implementation safety
    transfer, not exact expressiveness. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import SDGeneric SDTrans SDAudit DADefs DACompare DAExternal P3Core P3Refine
  MTUniverse MTSemantics MTObservation MTContext MTCriterion MTAdequacy.
Import ListNotations.

(** ** SD v1.0 *)
Definition sd_v10 (U : Universe) {A : Type} (toHop : Ob U -> hop A) : SecDef U :=
  Build_SecDef U (hop A) toHop (fun h => HopSI h /\ Exclusive (hr h)).

Theorem sd_v10_not_bv (U : Universe) {A} (toHop : Ob U -> hop A) o :
  SDverdict (sd_v10 U toHop) o -> ~ BoundaryViolation (toHop o).
Proof. intros (S & X) [N|N]; contradiction. Qed.

Section DAuthCrit.
  Variables (U : Universe) (PS : ProfileSpace U) (A : Type) (toHop : Ob U -> hop A).
  Hypothesis crit_dauth : forall o, Crit U o <-> DAuth (toHop o).

  Theorem sd_v10_dauth_sound : SafetySound PS (sd_v10 U toHop).
  Proof. intros o _ (S & X). apply crit_dauth. exact (nobv_dauth A (toHop o) S X). Qed.

  Theorem sd_v10_dauth_complete :
    (forall o, PReach (PS := PS) o -> PairCover (hw (toHop o))) -> SafetyComplete PS (sd_v10 U toHop).
  Proof. intros PC o R Q. apply crit_dauth in Q. exact (dauth_nobv A (toHop o) (PC o R) Q). Qed.

  Theorem sd_v10_dauth_adequate :
    (forall o, PReach (PS := PS) o -> PairCover (hw (toHop o))) -> Adequate PS (sd_v10 U toHop).
  Proof. intros PC. split; [exact sd_v10_dauth_sound|exact (sd_v10_dauth_complete PC)]. Qed.
End DAuthCrit.

Section DTokenCrit.
  Variables (U : Universe) (PS : ProfileSpace U) (A : Type) (toHop : Ob U -> hop A).
  Hypothesis crit_dtoken : forall o, Crit U o <-> DToken (toHop o).

  (** With source authenticity and uniqueness of start tokens as the
      criterion, adequacy needs no reachability condition. *)
  Theorem sd_v10_dtoken_adequate : Adequate PS (sd_v10 U toHop).
  Proof.
    apply adequate_iff. intros o _. rewrite crit_dtoken. symmetry. apply (dtoken_iff A (toHop o)).
  Qed.
End DTokenCrit.

Definition s_a : wmsg nat := WM 0 0 (iv 0 1).
Definition s_b : wmsg nat := WM 1 0 (iv 1 2).
Definition h_cover : hop nat := Hop [s_a; s_b] [RM 0 (iv 0 1); RM 0 (iv 1 2)].

Theorem dauth_cover_needed :
  ~ PairCover (hw h_cover) /\ DAuth h_cover /\ ~ (HopSI h_cover /\ Exclusive (hr h_cover)).
Proof.
  assert (NC : forall t, In t [s_a; s_b] -> w_anchor _ t = w_anchor _ s_a ->
             (forall u, w_foot _ s_a u -> w_foot _ t u) -> (forall u, w_foot _ s_b u -> w_foot _ t u) -> False).
  { intros t [<-|[<-|[]]] _ H1 H2.
    - specialize (H2 1). cbn in H2. unfold iv in H2. lia.
    - specialize (H1 0). cbn in H1. unfold iv in H1. lia. }
  destruct (dauth_needs_cover nat [s_a; s_b] s_a s_b (or_introl eq_refl) (or_intror (or_introl eq_refl))
              eq_refl NC) as (Da & Nx).
  split; [|split].
  - intros PC. destruct (PC s_a s_b (or_introl eq_refl) (or_intror (or_introl eq_refl)) eq_refl)
      as (t & It & At & H1 & H2). exact (NC t It At H1 H2).
  - exact Da.
  - intros (_ & X). exact (Nx X).
Qed.

Section Readings.
  Variables (U : Universe) (PS : ProfileSpace U) (A : Type) (toHop : Ob U -> hop A).
  Definition NoReading (h : hop A) : Prop := ~ (Hidden (hw h) (hr h) \/ Overread (hw h) (hr h) \/ DupRead (hr h)).
  Hypothesis crit_readings : forall o, Crit U o <-> NoReading (toHop o).

  Theorem sd_v10_readings_sound :
    (forall o, PReach (PS := PS) o -> WellAnchored A (hw (toHop o))) -> SafetySound PS (sd_v10 U toHop).
  Proof.
    intros WA o R (S & X). apply crit_readings. intros [H|[O|D]].
    - destruct (toHop o) as [W M] eqn:E. exact (sd_v10_not_bv U toHop o (conj S X) (ltac:(rewrite E; exact (hidden_bv A W M H)))).
    - destruct (toHop o) as [W M] eqn:E. pose proof (WA o R) as Wa. rewrite E in Wa.
      exact (sd_v10_not_bv U toHop o (conj S X) (ltac:(rewrite E; exact (overread_bv A W M Wa O)))).
    - destruct (toHop o) as [W M] eqn:E. exact (sd_v10_not_bv U toHop o (conj S X) (ltac:(rewrite E; exact (dupread_bv A W M D)))).
  Qed.

  Theorem sd_v10_readings_complete (XM : forall P : Prop, P \/ ~ P) : SafetyComplete PS (sd_v10 U toHop).
  Proof.
    intros o _ Q. apply crit_readings in Q. change (HopSI (toHop o) /\ Exclusive (hr (toHop o))).
    destruct (toHop o) as [W M] eqn:E.
    destruct (XM (HopSI (Hop W M))) as [S|S]; destruct (XM (Exclusive (hr (Hop W M)))) as [X|X].
    - split; [exact S|exact X].
    - exfalso. apply Q. exact (bv_readings A XM W M (or_intror X)).
    - exfalso. apply Q. exact (bv_readings A XM W M (or_introl S)).
    - exfalso. apply Q. exact (bv_readings A XM W M (or_introl S)).
  Qed.
End Readings.

(** ** P3 *)
Section P3.
  Context {In Out : Type}.
  Variable cont : Out -> option In.
  Variable Q : In * list Out -> Prop.

  Definition p3exec (cs : list (@SP In Out)) (x : In) (t : In * list Out) : Prop :=
    match cs with [P] => fst t = x /\ Obs cont P x (snd t) | _ => False end.

  Definition p3U : Universe := {|
    Impl := @SP In Out; InDom := fun _ => True;
    Env := In; EnvOK := fun _ => True;
    Ctx := unit; arity := fun _ => 1; LegalCtx := fun _ => True;
    ITr := In * list Out; IExec := fun _ cs x t => p3exec cs x t;
    Ob := In * list Out; obsI := fun t => t;
    Crit := Q
  |}.

  Definition p3PS : ProfileSpace p3U :=
    Build_ProfileSpace p3U (@SP In Out) (fun _ => True) (In * list Out) (fun _ ps x t => p3exec ps x t) (fun t => t).

  Lemma forall2_single {X Y} (R : X -> Y -> Prop) cs ps :
    length cs = 1 -> Forall2 R cs ps -> exists c p, cs = [c] /\ ps = [p] /\ R c p.
  Proof.
    intros L F. destruct F as [|c p cs' ps' Rcp F]; [discriminate|].
    destruct F; [|discriminate]. exists c, p. auto.
  Qed.

  Theorem p3_obsle_over : CompOver (U := p3U) (PS := p3PS) (fun i p => ObsLe cont i p).
  Proof.
    intros C cs ps e (_ & _ & L & _) F o (t & T & <-).
    destruct (forall2_single _ cs ps L F) as (c & p & -> & -> & Le).
    exists t. split; [|reflexivity]. destruct T as (E & Ob). split; [exact E|exact (Le _ _ Ob)].
  Qed.

  Theorem p3_obseq_secrel : SecRel (U := p3U) (PS := p3PS) (fun i p => P3Core.ObsEq cont i p).
  Proof.
    split; [intros i p _ _; exact Logic.I|]. intros C cs ps e (_ & _ & L & _) F o.
    destruct (forall2_single _ cs ps L F) as (c & p & -> & -> & Eq).
    split; intros (t & (E & Ob) & <-); exists t; (split; [split; [exact E|apply Eq; exact Ob]|reflexivity]).
  Qed.
End P3.

Definition p3_true : @SP unit bool := of_rel (fun _ o => o = true).
Definition p3_any : @SP unit bool := of_rel (fun _ _ => True).
Definition stop (_ : bool) : option unit := None.

Theorem p3_obsle_not_under :
  ObsLe stop p3_true p3_any /\
  ~ CompUnder (U := p3U stop (fun _ => True)) (PS := p3PS stop (fun _ => True))
      (fun i p => i = p3_true /\ p = p3_any).
Proof.
  split.
  - intros x os (s & Is & R). exists s. split; [exact Is|].
    inversion R as [s0 x0 o s' St Cn| s0 x0 o y s' os' St Cn _]; subst.
    + apply RunEnd with (s' := s'); [exact Logic.I|reflexivity].
    + discriminate Cn.
  - intros H.
    assert (L : @LegalI (p3U stop (fun _ => True)) tt [p3_true] tt).
    { refine (conj Logic.I (conj (le_n 1) (conj eq_refl (conj _ Logic.I)))). repeat constructor. }
    assert (Po : PObs (PS := p3PS stop (fun _ => True)) tt [p3_any] tt (tt, [false])).
    { exists (tt, [false]). split; [|reflexivity]. split; [reflexivity|].
      exists tt. split; [exact Logic.I|]. apply RunEnd with (s' := tt); [exact Logic.I|reflexivity]. }
    destruct (H tt [p3_true] [p3_any] tt L (Forall2_cons _ _ (conj eq_refl eq_refl) (Forall2_nil _)) _ Po)
      as (t & (E & (s & _ & R)) & Et).
    cbn in Et. subst t. cbn in R.
    inversion R as [s0 x0 o s' St Cn| s0 x0 o y s' os' St Cn _]; subst.
    + discriminate St.
    + discriminate Cn.
Qed.
