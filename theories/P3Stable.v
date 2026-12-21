(** * P3-F02, P333-P336: determinism, stability and future observation

    Shared with PES-F02: the stability notions are defined here, once, and
    the PES branch uses these definitions for its stateful readers.

    - P3-F02 [OutputDet], [NextDet], [Total], [FutureDet]: four properties
      of a state that "deterministic" can mean; [graph_outputdet]: a state
      whose transitions follow a parser ([GraphOf], the same as
      [PESState.Graph]) has unique outputs, and that is all it gives:
      [graph_not_total], [graph_not_nextdet_futuredet].
      [nextdet_futuredet]: unique successors give equal futures;
      [futuredet_not_nextdet], [nextdet_not_outputdet]: no other
      implication between them.
    - P333 [FutLe], [PFutLe]: one state's future (complete, prefix)
      observations are among another's.
    - P334, P335: stability of one state under appended bytes, three
      strengths.  [OStable]: every transition on the longer input has the
      extended output (what [PESState.live_accept_stable] gives);
      [SStable]: the transition on the longer input exists with the
      extended output and the same successor (P3Inc's [IStable] at one
      state); [FStable]: it exists with the extended output and a successor
      whose future includes the first one's ([PFStable] for prefix
      futures).  [sstable_fstable]: the same successor is a special case.
    - P336 [fstable_inc_sound], [pfstable_inc_psound]: if every live state
      is [FStable] ([PFStable]), every incremental (prefix) observation is
      a complete-input (prefix) observation; [fstable_inc_iff]: so they are
      equal.  [istable_live_fstable]: P3Inc's [IStable] gives it.
    - P335 [fstable_not_sstable]: two successors, equal futures, different
      states: [FStable] holds, the same-successor condition fails, and the
      incremental and complete observations agree.  [ostable_not_sound]:
      output stability alone does not give incremental soundness: a
      reader that keeps its outputs under appended bytes but moves to a
      different successor has an incremental observation that no complete
      input gives.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec SpRun H1Infer Coverage ParserSpace INVCore P3Core P3Embed P3Refine P3Inc.
Import ListNotations.

Section States.
  Variable P : HP3.

  (** ** P3-F02 *)
  Definition OutputDet (s : sp_st P) : Prop :=
    forall x o1 o2 s1 s2, sp_step P s x o1 s1 -> sp_step P s x o2 s2 -> o1 = o2.

  Definition NextDet (s : sp_st P) : Prop :=
    forall x o s1 s2, sp_step P s x o s1 -> sp_step P s x o s2 -> s1 = s2.

  Definition Total (s : sp_st P) : Prop :=
    forall x, exists o s', sp_step P s x o s'.

  (** ** P333: future observations *)
  Definition FutLe (s1 s2 : sp_st P) : Prop :=
    forall x os, Run hcont P s1 x os -> Run hcont P s2 x os.

  Definition PFutLe (s1 s2 : sp_st P) : Prop :=
    forall x os, PRun hcont P s1 x os -> PRun hcont P s2 x os.

  Definition FutEq (s1 s2 : sp_st P) : Prop := FutLe s1 s2 /\ FutLe s2 s1.

  Definition FutureDet (s : sp_st P) : Prop :=
    forall x o s1 s2, sp_step P s x o s1 -> sp_step P s x o s2 -> FutEq s1 s2.

  (** The transitions of [s] follow the parser [M] ([PESState.Graph]). *)
  Definition GraphOf (s : sp_st P) (M : parser) : Prop :=
    forall x o s', sp_step P s x o s' -> M x = o.

  Theorem graph_outputdet s M : GraphOf s M -> OutputDet s.
  Proof. intros G x o1 o2 s1 s2 S1 S2. rewrite <- (G _ _ _ S1), <- (G _ _ _ S2). reflexivity. Qed.

  Lemma futle_refl s : FutLe s s.
  Proof. intros x os H. exact H. Qed.

  Lemma futle_trans s1 s2 s3 : FutLe s1 s2 -> FutLe s2 s3 -> FutLe s1 s3.
  Proof. intros A B x os H. exact (B _ _ (A _ _ H)). Qed.

  Theorem nextdet_futuredet s : NextDet s -> FutureDet s.
  Proof. intros N x o s1 s2 S1 S2. rewrite (N _ _ _ _ S1 S2). split; apply futle_refl. Qed.

  (** ** P334, P335: stability of one state *)
  Definition OStable (s : sp_st P) : Prop :=
    (forall x z r rest c s1 o s2, sp_step P s x (OAccept r rest c) s1 -> sp_step P s (x ++ z) o s2 ->
       o = OAccept r (rest ++ z) c) /\
    (forall x z k s1 o s2, sp_step P s x (OReject k) s1 -> sp_step P s (x ++ z) o s2 -> o = OReject k).

  Definition SStable (s : sp_st P) : Prop :=
    (forall x z r rest c s1, sp_step P s x (OAccept r rest c) s1 -> sp_step P s (x ++ z) (OAccept r (rest ++ z) c) s1) /\
    (forall x z k s1, sp_step P s x (OReject k) s1 -> sp_step P s (x ++ z) (OReject k) s1).

  (** The weakened condition: the successor may differ, its future must
      include the first successor's.  After a refusal or a closing accept
      the connection ends, so only the output is asked for. *)
  Definition FStable (s : sp_st P) : Prop :=
    (forall x z r rest s1, sp_step P s x (OAccept r rest false) s1 ->
       exists s2, sp_step P s (x ++ z) (OAccept r (rest ++ z) false) s2 /\ FutLe s1 s2) /\
    (forall x z r rest s1, sp_step P s x (OAccept r rest true) s1 ->
       exists s2, sp_step P s (x ++ z) (OAccept r (rest ++ z) true) s2) /\
    (forall x z k s1, sp_step P s x (OReject k) s1 -> exists s2, sp_step P s (x ++ z) (OReject k) s2).

  Definition PFStable (s : sp_st P) : Prop :=
    (forall x z r rest s1, sp_step P s x (OAccept r rest false) s1 ->
       exists s2, sp_step P s (x ++ z) (OAccept r (rest ++ z) false) s2 /\ PFutLe s1 s2) /\
    (forall x z r rest s1, sp_step P s x (OAccept r rest true) s1 ->
       exists s2, sp_step P s (x ++ z) (OAccept r (rest ++ z) true) s2) /\
    (forall x z k s1, sp_step P s x (OReject k) s1 -> exists s2, sp_step P s (x ++ z) (OReject k) s2).

  Theorem sstable_fstable s : SStable s -> FStable s.
  Proof.
    intros (Sa & Sr). split; [|split].
    - intros x z r rest s1 St. exists s1. split; [exact (Sa _ _ _ _ _ _ St)|apply futle_refl].
    - intros x z r rest s1 St. exists s1. exact (Sa _ _ _ _ _ _ St).
    - intros x z k s1 St. exists s1. exact (Sr _ _ _ _ St).
  Qed.

  Theorem sstable_pfstable s : SStable s -> PFStable s.
  Proof.
    intros (Sa & Sr). split; [|split].
    - intros x z r rest s1 St. exists s1. split; [exact (Sa _ _ _ _ _ _ St)|intros y os H; exact H].
    - intros x z r rest s1 St. exists s1. exact (Sa _ _ _ _ _ _ St).
    - intros x z k s1 St. exists s1. exact (Sr _ _ _ _ St).
  Qed.

  (** [IStable] (P3Inc) is [SStable] at every state. *)
  Theorem istable_sstable : IStable P <-> forall s, SStable s.
  Proof.
    split.
    - intros (Sa & Sr) s. split.
      + intros x z r rest c s1 St. exact (Sa s x z r rest c s1 St).
      + intros x z k s1 St. exact (Sr s x z k s1 St).
    - intros H. split.
      + intros s p y r rest c s' St. exact (proj1 (H s) p y r rest c s' St).
      + intros s p y k s' St. exact (proj2 (H s) p y k s' St).
  Qed.

  Definition SLiveP : sp_st P -> Prop := Live hcont P.
End States.

Arguments SLiveP P _ : clear implicits.

(** ** P336: the weakened condition gives incremental soundness *)
Lemma live_next P s x r rest s' : Live hcont P s -> sp_step P s x (OAccept r rest false) s' -> Live hcont P s'.
Proof.
  intros L St. assert (C : CStep hcont P s (x, OAccept r rest false) s') by (split; [exact St|discriminate]).
  exact (RNext _ _ _ _ s _ s' L C).
Qed.

Theorem fstable_irun P : (forall s, Live hcont P s -> FStable P s) ->
  forall c os, IRun P c os -> i_stat c = IOpen -> Live hcont P (i_st c) ->
  exists os', Run hcont P (i_st c) (i_buf c ++ concat (i_todo c)) os' /\ map vw os' = map vw os.
Proof.
  intros F. induction 1 as [c N|c y c' os St _ IH|c o c' os St R IH]; intros Op Lv; [contradiction|..].
  - inversion St; subst. cbn in *. destruct (IH eq_refl Lv) as (os' & R' & E). exists os'. split; [|exact E].
    rewrite <- app_assoc in R'. exact R'.
  - inversion St as [|s b t r rest cl s' Sp|s b t k s' Sp|s b s' Sp]; subst; cbn in *.
    + destruct (F s Lv) as (Fa & Fc & _). destruct cl.
      * inversion R as [c1 N1|c1 y1 c2 os1 St1 _|c1 o1 c2 os1 St1 _]; subst; [|inversion St1|inversion St1].
        destruct (Fc b (concat t) r rest s' Sp) as (s2 & S2).
        exists [OAccept r (rest ++ concat t) true]. split; [|reflexivity].
        exact (RunEnd hcont P s _ _ s2 S2 eq_refl).
      * destruct (IH eq_refl (live_next P s b r rest s' Lv Sp)) as (os' & R' & E).
        destruct (Fa b (concat t) r rest s' Sp) as (s2 & S2 & Le).
        exists (OAccept r (rest ++ concat t) false :: os'). split; [|cbn; rewrite E; reflexivity].
        exact (RunCont hcont P s _ _ _ s2 os' S2 eq_refl (Le _ _ R')).
    + destruct (F s Lv) as (_ & _ & Fr).
      inversion R as [c1 N1|c1 y1 c2 os1 St1 _|c1 o1 c2 os1 St1 _]; subst; [|inversion St1|inversion St1].
      destruct (Fr b (concat t) k s' Sp) as (s2 & S2).
      exists [OReject k]. split; [|reflexivity]. exact (RunEnd hcont P s _ _ s2 S2 eq_refl).
    + inversion R as [c1 N1|c1 y1 c2 os1 St1 _|c1 o1 c2 os1 St1 _]; subst; [|inversion St1|inversion St1].
      exists [ONeedMore]. split; [|reflexivity]. rewrite app_nil_r. exact (RunEnd hcont P s _ _ s' Sp eq_refl).
Qed.

Theorem fstable_inc_sound P xs vs : (forall s, Live hcont P s -> FStable P s) ->
  IObs P xs vs -> VObs P (concat xs) vs.
Proof.
  intros F (s0 & os & I & R & ->).
  destruct (fstable_irun P F _ os R eq_refl (RInit _ _ _ _ s0 I)) as (os' & R' & E).
  exists os'. split; [exists s0; split; [exact I|exact R']|symmetry; exact E].
Qed.

Theorem fstable_inc_iff P xs vs : (forall s, Live hcont P s -> FStable P s) ->
  IObs P xs vs <-> VObs P (concat xs) vs.
Proof. intros F. split; [exact (fstable_inc_sound P xs vs F)|exact (inc_complete P xs vs)]. Qed.

Theorem fstable_seg_indep P xs ys vs : (forall s, Live hcont P s -> FStable P s) -> concat xs = concat ys ->
  IObs P xs vs <-> IObs P ys vs.
Proof. intros F E. rewrite !fstable_inc_iff by exact F. rewrite E. reflexivity. Qed.

Theorem pfstable_iprun P : (forall s, Live hcont P s -> PFStable P s) ->
  forall c os, IPRun P c os -> i_stat c = IOpen -> Live hcont P (i_st c) ->
  exists os', PRun hcont P (i_st c) (i_buf c ++ concat (i_todo c)) os' /\ map vw os' = map vw os.
Proof.
  intros F. induction 1 as [c|c y c' os St _ IH|c o c' os St R IH]; intros Op Lv.
  - exists []. split; [apply PNil|reflexivity].
  - inversion St; subst. cbn in *. destruct (IH eq_refl Lv) as (os' & R' & E). exists os'. split; [|exact E].
    rewrite <- app_assoc in R'. exact R'.
  - inversion St as [|s b t r rest cl s' Sp|s b t k s' Sp|s b s' Sp]; subst; cbn in *.
    + destruct (F s Lv) as (Fa & Fc & _). destruct cl.
      * destruct (Fc b (concat t) r rest s' Sp) as (s2 & S2).
        inversion R as [c1|c1 y1 c2 os1 St1 _|c1 o1 c2 os1 St1 _]; subst; [|inversion St1|inversion St1].
        exists [OAccept r (rest ++ concat t) true]. split; [|reflexivity].
        exact (PEnd hcont P s _ _ s2 S2 eq_refl).
      * destruct (IH eq_refl (live_next P s b r rest s' Lv Sp)) as (os' & R' & E).
        destruct (Fa b (concat t) r rest s' Sp) as (s2 & S2 & Le).
        exists (OAccept r (rest ++ concat t) false :: os'). split; [|cbn; rewrite E; reflexivity].
        exact (PCont hcont P s _ _ _ s2 os' S2 eq_refl (Le _ _ R')).
    + destruct (F s Lv) as (_ & _ & Fr). destruct (Fr b (concat t) k s' Sp) as (s2 & S2).
      inversion R as [c1|c1 y1 c2 os1 St1 _|c1 o1 c2 os1 St1 _]; subst; [|inversion St1|inversion St1].
      exists [OReject k]. split; [|reflexivity]. exact (PEnd hcont P s _ _ s2 S2 eq_refl).
    + inversion R as [c1|c1 y1 c2 os1 St1 _|c1 o1 c2 os1 St1 _]; subst; [|inversion St1|inversion St1].
      exists [ONeedMore]. split; [|reflexivity]. rewrite app_nil_r. exact (PEnd hcont P s _ _ s' Sp eq_refl).
Qed.

Theorem pfstable_inc_psound P xs vs : (forall s, Live hcont P s -> PFStable P s) ->
  IPObs P xs vs -> VPObs P (concat xs) vs.
Proof.
  intros F (s0 & os & I & R & ->).
  destruct (pfstable_iprun P F _ os R eq_refl (RInit _ _ _ _ s0 I)) as (os' & R' & E).
  exists os'. split; [exists s0; split; [exact I|exact R']|symmetry; exact E].
Qed.

Theorem istable_live_fstable P : IStable P -> forall s, Live hcont P s -> FStable P s /\ PFStable P s.
Proof.
  intros H s _. pose proof (proj1 (istable_sstable P) H s) as S.
  exact (conj (sstable_fstable P s S) (sstable_pfstable P s S)).
Qed.

(** ** P3-F02: what [GraphOf] gives, and what it does not *)

(** No transition at all: any parser is its graph. *)
Definition stuck : HP3 := {| sp_st := unit; sp_init := fun _ => True; sp_step := fun _ _ _ _ => False |}.

Theorem graph_not_total : GraphOf stuck tt refuse_all /\ ~ Total stuck tt.
Proof.
  split; [intros x o s' []|]. intros T. destruct (T []) as (o & s' & []).
Qed.

(** One output, two successors with different futures. *)
Inductive fstep : nat -> bytes -> outcome -> nat -> Prop :=
| F0a x : fstep 0 x (OAccept r0 x false) 1
| F0b x : fstep 0 x (OAccept r0 x false) 2
| F1 x : fstep 1 x (OReject 400) 1
| F2 x : fstep 2 x (OAccept r0 x true) 2.

Definition fork : HP3 := {| sp_st := nat; sp_init := fun s => s = 0; sp_step := fstep |}.

Lemma fork_run2 x os : Run hcont fork 2 x os -> os = [OAccept r0 x true].
Proof.
  intros R. inversion R as [s1 x1 o s' St C|s1 x1 o y s' os1 St C _]; subst.
  - inversion St; subst. reflexivity.
  - inversion St; subst. discriminate C.
Qed.

Theorem graph_not_nextdet_futuredet :
  GraphOf fork 0 (fun x => OAccept r0 x false) /\ ~ NextDet fork 0 /\ ~ FutureDet fork 0.
Proof.
  split; [|split].
  - intros x o s' H. inversion H; reflexivity.
  - intros N. discriminate (N [] _ _ _ (F0a []) (F0b [])).
  - intros Fd. destruct (Fd [] _ _ _ (F0a []) (F0b [])) as (Le & _).
    assert (R : Run hcont fork 1 [] [OReject 400]) by exact (RunEnd hcont fork 1 [] _ 1 (F1 []) eq_refl).
    apply Le in R. discriminate (fork_run2 _ _ R).
Qed.

(** Two successors with the same future. *)
Inductive tstep : nat -> bytes -> outcome -> nat -> Prop :=
| T0a x : tstep 0 x (OAccept r0 x false) 1
| T0b x : tstep 0 x (OAccept r0 x false) 2
| T1 x : tstep 1 x (OReject 400) 1
| T2 x : tstep 2 x (OReject 400) 2.

Definition twins : HP3 := {| sp_st := nat; sp_init := fun s => s = 0; sp_step := tstep |}.

Lemma twins_rej s x os : s <> 0 -> Run hcont twins s x os -> os = [OReject 400].
Proof.
  intros N R. inversion R as [s1 x1 o s' St C|s1 x1 o y s' os1 St C _]; subst.
  - inversion St; subst; [contradiction|contradiction|reflexivity|reflexivity].
  - inversion St; subst; try contradiction; discriminate C.
Qed.

Lemma twins_futle s1 s2 : s1 <> 0 -> s2 <> 0 -> (s2 = 1 \/ s2 = 2) -> FutLe twins s1 s2.
Proof.
  intros N1 N2 E x os R. rewrite (twins_rej s1 x os N1 R).
  destruct E as [->| ->]; [exact (RunEnd hcont twins 1 x _ 1 (T1 x) eq_refl)|exact (RunEnd hcont twins 2 x _ 2 (T2 x) eq_refl)].
Qed.

Theorem futuredet_not_nextdet : FutureDet twins 0 /\ ~ NextDet twins 0.
Proof.
  split.
  - intros x o s1 s2 S1 S2.
    assert (K : forall s, tstep 0 x o s -> s <> 0 /\ (s = 1 \/ s = 2)) by (intros s H; inversion H; split; auto).
    destruct (K _ S1) as (N1 & E1), (K _ S2) as (N2 & E2).
    split; apply twins_futle; assumption.
  - intros N. discriminate (N [] _ _ _ (T0a []) (T0b [])).
Qed.

(** Successor fixed by the output, two outputs. *)
Inductive nstep : nat -> bytes -> outcome -> nat -> Prop :=
| N0a x : nstep 0 x (OReject 400) 1
| N0b x : nstep 0 x (OReject 401) 2.

Definition twoout : HP3 := {| sp_st := nat; sp_init := fun s => s = 0; sp_step := nstep |}.

Theorem nextdet_not_outputdet : NextDet twoout 0 /\ ~ OutputDet twoout 0.
Proof.
  split.
  - intros x o s1 s2 S1 S2. inversion S1; subst; inversion S2; subst; reflexivity.
  - intros O. discriminate (O [] _ _ _ _ (N0a []) (N0b [])).
Qed.

(** ** P335: weakening the successor condition *)

(** Reading on an empty buffer goes to state 1, on a nonempty one to
    state 2; both refuse everything.  The successor depends on the bytes
    read, the future does not. *)
Inductive dstep : nat -> bytes -> outcome -> nat -> Prop :=
| D0n : dstep 0 [] (OAccept r0 [] false) 1
| D0c b x : dstep 0 (b :: x) (OAccept r0 (b :: x) false) 2
| D1 x : dstep 1 x (OReject 400) 1
| D2 x : dstep 2 x (OReject 400) 2.

Definition drift : HP3 := {| sp_st := nat; sp_init := fun s => s = 0; sp_step := dstep |}.

Lemma drift_rej s x os : s <> 0 -> Run hcont drift s x os -> os = [OReject 400].
Proof.
  intros N R. inversion R as [s1 x1 o s' St C|s1 x1 o y s' os1 St C _]; subst.
  - inversion St; subst; [contradiction|contradiction|reflexivity|reflexivity].
  - inversion St; subst; try contradiction; discriminate C.
Qed.

Lemma drift_futle s1 s2 : s1 <> 0 -> (s2 = 1 \/ s2 = 2) -> FutLe drift s1 s2.
Proof.
  intros N1 E x os R. rewrite (drift_rej s1 x os N1 R).
  destruct E as [->| ->]; [exact (RunEnd hcont drift 1 x _ 1 (D1 x) eq_refl)|exact (RunEnd hcont drift 2 x _ 2 (D2 x) eq_refl)].
Qed.

Lemma drift_fstable s : FStable drift s.
Proof.
  split; [|split].
  - intros x z r rest s1 St. inversion St; subst.
    + destruct z as [|b z].
      * exists 1. split; [exact D0n|apply drift_futle; auto].
      * exists 2. split; [exact (D0c b z)|apply drift_futle; auto].
    + exists 2. split; [exact (D0c b (x0 ++ z))|apply drift_futle; auto].
  - intros x z r rest s1 St. inversion St.
  - intros x z k s1 St. inversion St; subst; [exists 1; exact (D1 _)|exists 2; exact (D2 _)].
Qed.

Theorem fstable_not_sstable :
  (forall s, FStable drift s) /\ ~ SStable drift 0 /\ ~ IStable drift /\
  (forall xs vs, IObs drift xs vs <-> VObs drift (concat xs) vs).
Proof.
  assert (NS : ~ SStable drift 0).
  { intros (Sa & _). pose proof (Sa [] [x00] r0 [] false 1 D0n) as H. inversion H. }
  split; [exact drift_fstable|split; [exact NS|split]].
  - intros H. apply NS. exact (proj1 (istable_sstable drift) H 0).
  - intros xs vs. apply fstable_inc_iff. intros s _. apply drift_fstable.
Qed.

(** Outputs kept under appended bytes, successors not: reading an empty
    buffer leads to a state that refuses, a nonempty one to a state that
    accepts and closes. *)
Inductive estep : nat -> bytes -> outcome -> nat -> Prop :=
| E0n : estep 0 [] (OAccept r0 [] false) 1
| E0c b x : estep 0 (b :: x) (OAccept r0 (b :: x) false) 2
| E1 x : estep 1 x (OReject 400) 1
| E2 x : estep 2 x (OAccept r0 x true) 2.

Definition early_read : HP3 := {| sp_st := nat; sp_init := fun s => s = 0; sp_step := estep |}.

Lemma early_ostable s : OStable early_read s.
Proof.
  split.
  - intros x z r rest c s1 o s2 S1 S2. inversion S1; subst; inversion S2; subst; try reflexivity;
      try (match goal with H : [] = _ ++ _ |- _ => destruct z; discriminate H end);
      try (match goal with H : _ :: _ = [] ++ _ |- _ => cbn in H; subst; reflexivity end);
      try (match goal with H : _ :: _ = (_ :: _) ++ _ |- _ => rewrite H; reflexivity end).
  - intros x z k s1 o s2 S1 S2. inversion S1; subst; inversion S2; subst; reflexivity.
Qed.

Theorem ostable_not_sound :
  (forall s, OStable early_read s) /\ (forall s, OutputDet early_read s) /\
  GraphOf early_read 0 (fun x => OAccept r0 x false) /\
  IObs early_read [[x00]] [VAcc r0 false; VRej 400] /\
  ~ VObs early_read [x00] [VAcc r0 false; VRej 400].
Proof.
  split; [exact early_ostable|split; [|split; [|split]]].
  - intros s x o1 o2 s1 s2 S1 S2. inversion S1; subst; inversion S2; subst; reflexivity.
  - intros x o s' H. inversion H; reflexivity.
  - exists 0, [OAccept r0 [] false; OReject 400]. split; [reflexivity|split; [|reflexivity]].
    eapply IROut; [exact (I_read early_read 0 [] [[x00]] r0 [] false 1 E0n)|]. cbn.
    eapply IRIn; [exact (I_in early_read 1 [] [x00] [])|]. cbn.
    eapply IROut; [exact (I_rej early_read 1 [x00] [] 400 1 (E1 _))|].
    apply IRDone. discriminate.
  - intros (os & (s & I & R) & E). cbn in I. subst s.
    inversion R as [s1 x1 o s' St C|s1 x1 o y s' os1 St C R1]; subst.
    + inversion St; subst. discriminate C.
    + inversion St; subst. cbn in C. injection C as <-.
      inversion R1 as [s2 x2 o2 s'' St2 C2|s2 x2 o2 y2 s'' os2 St2 C2 _]; subst.
      * inversion St2; subst. discriminate E.
      * inversion St2; subst. discriminate C2.
Qed.
