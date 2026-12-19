(* PF71–PF74 (PF-VIII, first half): evidence adequacy, refinement
   strength, non-vacuity status, and the integrated certificate report.

   PA-II (PFCert, AssureAudit) left three gaps the review called PF-F08,
   PF-F09 and PF-F10.  This file closes them in the abstract theory,
   keeping PFAssure.Final and every PFCert definition unchanged: the new
   dimensions are added beside the existing report, not in place of it.

   - PF71 / PF-F08.  [EStatus] (Established, Assumed, Supported, OpenS):
     whether the evidence registered for an External id proves the
     proposition the id stands for.  [EvAdequate]: an Established id's
     evidence implies the id.  [trusted]: the ids that still have to be
     assumed (everything not Established).  [cert_status_sound]: a
     certified ConditionalOn needs only the trusted ids beyond the
     Established evidence; [supported_trusted]: a Supported id is always
     among them; [supported_not_established]: test evidence that holds
     does not discharge the universal claim it supports.
     [finite_not_universal], [finite_support_general],
     [support_universal_iff]: ∀x∈T, P x does not give ∀x, P x unless T is
     everything.  [id_status], [status_partition], [status_open_residual].
   - PF72 / PF-F09.  [Strength] (SFull, SObs, SRefine, SScoped) and the
     relations [SemEquiv], [ObsEquiv], [Refines], [ScopedRefines] between
     a real relation and a model relation; [str_le_sound] (the implication
     lattice), the strictness examples, and transfer through PFTransfer:
     [obs_covers], [obs_safe_transfer] (PFTransfer.safe_transfer_pull),
     [observable_goal_transfer] (PFTransfer.Observable),
     [unobservable_goal_fails].
   - PF73 / PF-F10.  [NVStatus] (Witnessed, ProvenEmpty, NVUnknown),
     [nv_of]; [nv_witnessed_sound], [nv_empty_sound], [nv_unknown_both].
     PFCert.cert_nonvac is unchanged; [nv_of_false] says what its false
     means.
   - PF74.  [FReport], [freport]: the PFCert report plus evidence status,
     refinement strength, non-vacuity status and the supported flag;
     [freport_status_partition], [freport_trusted_exact],
     [freport_cond_sound], [freport_full_sound], [freport_nonvac].

   Only Stdlib and PF files are used; nothing classical. *)

From Stdlib Require Import List Arith Bool.
From FvHttp Require Import PFTrace PFTransfer PFAssure PFCert.
Import ListNotations.

(* ================================================================== *)
(* PF71. Evidence adequacy.                                             *)

Inductive EStatus :=
| Established   (* the registered evidence proves the id's proposition *)
| Assumed       (* explicitly accepted as an external assumption *)
| Supported     (* supporting evidence, not sufficient for the proposition *)
| OpenS.        (* not discharged *)

Definition estatus_eqb (a b : EStatus) : bool :=
  match a, b with
  | Established, Established | Assumed, Assumed | Supported, Supported | OpenS, OpenS => true
  | _, _ => false
  end.

Lemma estatus_eqb_spec a b : estatus_eqb a b = true <-> a = b.
Proof. destruct a, b; simpl; split; congruence. Qed.

(* A registry: a status for each id and the proposition its evidence
   actually shows ([evp]).  For a test campaign, [evp h] is the
   statement over the tested inputs; for an Established VST proof it is
   the proved statement; for an Assumed id it may be [True]. *)
Definition Statuses := nat -> EStatus.

(* PF71: the registry is adequate when Established is honest: the
   evidence of an Established id implies the id.  Nothing is required of
   Supported or Assumed ids. *)
Definition EvAdequate (den : Den) (est : Statuses) (evp : nat -> Prop) : Prop :=
  forall h, est h = Established -> evp h -> den h.

(* The evidence of the Established ids in a list holds. *)
Definition EvHolds (est : Statuses) (evp : nat -> Prop) (l : list nat) : Prop :=
  forall h, In h l -> est h = Established -> evp h.

Definition by_status (est : Statuses) (s : EStatus) (l : list nat) : list nat :=
  filter (fun h => estatus_eqb (est h) s) l.

(* The ids that still have to be assumed: all but the Established ones. *)
Definition trusted (est : Statuses) (l : list nat) : list nat :=
  filter (fun h => negb (estatus_eqb (est h) Established)) l.

(* The report flag: the list rests on supported-not-established evidence. *)
Definition rests_on_supported (est : Statuses) (l : list nat) : bool :=
  existsb (fun h => estatus_eqb (est h) Supported) l.

Lemma by_status_in est s l h : In h (by_status est s l) <-> In h l /\ est h = s.
Proof. unfold by_status. rewrite filter_In, estatus_eqb_spec. reflexivity. Qed.

Lemma trusted_in est l h : In h (trusted est l) <-> In h l /\ est h <> Established.
Proof.
  unfold trusted. rewrite filter_In. destruct (estatus_eqb (est h) Established) eqn:E; simpl.
  - apply estatus_eqb_spec in E. split; [intros [_ F]; discriminate|intros [_ F]; contradiction].
  - split; intros [H1 H2]; split; auto. intros X. rewrite X in E. discriminate.
Qed.

Theorem rests_on_supported_iff est l :
  rests_on_supported est l = true <-> exists h, In h l /\ est h = Supported.
Proof.
  unfold rests_on_supported. rewrite existsb_exists. split.
  - intros (h & Hh & E). exists h. split; [exact Hh|]. apply estatus_eqb_spec, E.
  - intros (h & Hh & E). exists h. split; [exact Hh|]. apply estatus_eqb_spec, E.
Qed.

(* PF71: Supported never counts as established: a Supported id is among
   the ids that have to be assumed. *)
Theorem supported_trusted est l h : In h l -> est h = Supported -> In h (trusted est l).
Proof. intros Hh E. apply trusted_in. split; [exact Hh|]. rewrite E. discriminate. Qed.

Theorem assumed_trusted est l h : In h l -> est h = Assumed -> In h (trusted est l).
Proof. intros Hh E. apply trusted_in. split; [exact Hh|]. rewrite E. discriminate. Qed.

(* Established evidence and the trusted ids give the whole list. *)
Theorem status_hold den est evp l :
  EvAdequate den est evp -> EvHolds est evp l -> HypsHold den (trusted est l) -> HypsHold den l.
Proof.
  intros Ha He Ht h Hh. destruct (est h) eqn:E.
  - apply Ha; [exact E|]. apply He; assumption.
  - apply Ht, trusted_in. rewrite E. split; [exact Hh|discriminate].
  - apply Ht, trusted_in. rewrite E. split; [exact Hh|discriminate].
  - apply Ht, trusted_in. rewrite E. split; [exact Hh|discriminate].
Qed.

(* PF71: a certified ConditionalOn l with a status registry: the
   Established ids of l are discharged by their evidence; exactly the
   others (Assumed, Supported) remain to be assumed. *)
Theorem cert_status_sound {den} (c : Cert den) l est evp :
  cert_final c = ConditionalOn l -> CheckedOK den (ce_base c) ->
  EvAdequate den est evp -> EvHolds est evp l -> HypsHold den (trusted est l) ->
  Holds (ce_claim c).
Proof.
  intros Hf Hb Ha He Ht. apply (cert_cond_sound c l Hf Hb). apply (status_hold den est evp); assumption.
Qed.

(* PF71: finite support does not give the universal statement: the
   tested inputs 0, 1, 2 all satisfy x < 3; not every x does. *)
Theorem finite_not_universal :
  (forall x, In x [0; 1; 2] -> x < 3) /\ ~ (forall x : nat, x < 3).
Proof.
  split.
  - intros x H. repeat (destruct H as [H|H]; [subst; repeat constructor|]). destruct H.
  - intros H. specialize (H 3). apply Nat.lt_irrefl in H. exact H.
Qed.

(* PF71: in general: for any finite test list missing some input there
   is a property true on every test and false somewhere. *)
Theorem finite_support_general (X : Type) (T : list X) (x0 : X) :
  ~ In x0 T -> exists P : X -> Prop, (forall x, In x T -> P x) /\ ~ (forall x, P x).
Proof.
  intros Hn. exists (fun x => x <> x0). split.
  - intros x Hx ->. exact (Hn Hx).
  - intros H. exact (H x0 eq_refl).
Qed.

(* PF71: a test domain T supports every universal statement exactly
   when it is everything. *)
Theorem support_universal_iff (X : Type) (T : X -> Prop) :
  (forall P : X -> Prop, (forall x, T x -> P x) -> forall x, P x) <-> (forall x, T x).
Proof.
  split.
  - intros H. apply (H T). intros x Hx. exact Hx.
  - intros H P Hp x. apply Hp, H.
Qed.

Definition sne_claim : Claim :=
  mkClaim unit (full_scope unit) (fun _ => forall x : nat, x < 3) [0] 1.
Definition sne_den : Den := fun h => if Nat.eqb h 0 then forall x : nat, x < 3 else True.
Definition sne_est : Statuses := fun h => if Nat.eqb h 0 then Supported else Established.
Definition sne_evp : nat -> Prop := fun h => if Nat.eqb h 0 then forall x, In x [0; 1; 2] -> x < 3 else True.

Lemma sne_valid : Valid sne_den sne_claim.
Proof. intros H x _. exact (H 0 (or_introl eq_refl)). Qed.

Lemma sne_in : InScope (cscope sne_claim) tt.
Proof. split; [exact Logic.I|split; exact Logic.I]. Qed.

Definition sne_cert : Cert sne_den :=
  mkCert sne_den sne_claim [(0, External)] [] sne_valid (basicb_spec [(0, External)] eq_refl) Logic.I
    [tt] (Forall_cons _ sne_in (Forall_nil _)).

(* PF71 / PF-F08: a certified ConditionalOn [0] whose only id is
   Supported by tests that pass: the registry is adequate, the evidence
   holds, the report is flagged, the id is still to be assumed, and the
   universal claim is false. *)
Theorem supported_not_established :
  cert_final sne_cert = ConditionalOn [0] /\ sne_est 0 = Supported /\ sne_evp 0 /\
  EvAdequate sne_den sne_est sne_evp /\ rests_on_supported sne_est [0] = true /\
  trusted sne_est [0] = [0] /\ ~ sne_den 0 /\ ~ Holds (ce_claim sne_cert).
Proof.
  destruct finite_not_universal as [Ht Hn].
  split; [reflexivity|split; [reflexivity|split; [exact Ht|split; [|split; [reflexivity|split; [reflexivity|split]]]]]].
  - intros h E _. unfold sne_den. unfold sne_est in E. destruct (Nat.eqb h 0); [discriminate|exact Logic.I].
  - exact Hn.
  - intros H. exact (Hn (H tt sne_in)).
Qed.

(* The status of an assumption in a discharge state: not discharged is
   OpenS; Checked and Derived are Established (a Derived entry carries
   its External ids, which get their own status); External gets the
   registry's status. *)
Definition id_status (d : DState) (est : Statuses) (h : nat) : EStatus :=
  match lookup d h with
  | None => OpenS
  | Some External => est h
  | Some _ => Established
  end.

(* The registry gives every External entry a status other than OpenS. *)
Definition RegCoherent (d : DState) (est : Statuses) : Prop :=
  forall h, lookup d h = Some External -> est h <> OpenS.

Definition reg_coherentb (d : DState) (est : Statuses) : bool :=
  forallb (fun p => match snd p with External => negb (estatus_eqb (est (fst p)) OpenS) | _ => true end) d.

Theorem reg_coherentb_spec d est : reg_coherentb d est = true -> RegCoherent d est.
Proof.
  induction d as [|[k m] d IH]; simpl; [intros _ h; discriminate|].
  rewrite andb_true_iff. intros [Hm Hd] h. unfold RegCoherent. simpl. destruct (Nat.eqb k h) eqn:Ek.
  - apply Nat.eqb_eq in Ek. subst h. intros X. injection X as ->. simpl in Hm.
    intros Y. rewrite Y in Hm. discriminate.
  - apply IH, Hd.
Qed.

(* PF71: OpenS is exactly the residual. *)
Theorem status_open_residual d est hs :
  RegCoherent d est -> by_status (id_status d est) OpenS hs = residual d hs.
Proof.
  intros Hc. unfold by_status, residual. apply filter_ext. intros h.
  unfold id_status, disb. destruct (lookup d h) as [[| |l]|] eqn:E; simpl; try reflexivity.
  destruct (est h) eqn:F; try reflexivity. exfalso. exact (Hc h E F).
Qed.

(* PF71: the four statuses partition the assumptions. *)
Theorem status_partition d est hs h :
  In h hs <->
  In h (by_status (id_status d est) Established hs) \/ In h (by_status (id_status d est) Assumed hs) \/
  In h (by_status (id_status d est) Supported hs) \/ In h (by_status (id_status d est) OpenS hs).
Proof.
  rewrite !by_status_in. destruct (id_status d est h); intuition congruence.
Qed.

Theorem status_disjoint d est hs h s1 s2 :
  In h (by_status (id_status d est) s1 hs) -> In h (by_status (id_status d est) s2 hs) -> s1 = s2.
Proof. rewrite !by_status_in. intros [_ A] [_ B]. congruence. Qed.

(* ================================================================== *)
(* PF72. Refinement strength.                                           *)

Section Strength.
  Variables (X Y : Type).

  (* A real component and its model, as input-output relations (a
     function is its graph). *)
  Definition SemEquiv (Rr Rm : X -> Y -> Prop) : Prop := forall x y, Rr x y <-> Rm x y.
  Definition ObsEquiv {Z} (o : Y -> Z) (Rr Rm : X -> Y -> Prop) : Prop :=
    forall x z, (exists y, Rr x y /\ o y = z) <-> (exists y, Rm x y /\ o y = z).
  Definition Refines (Rr Rm : X -> Y -> Prop) : Prop := forall x y, Rr x y -> Rm x y.
  Definition ScopedRefines (S : X -> Prop) (Rr Rm : X -> Y -> Prop) : Prop :=
    forall x y, S x -> Rr x y -> Rm x y.

  Definition fgraph (f : X -> Y) : X -> Y -> Prop := fun x y => f x = y.
  Definition FunEq (f g : X -> Y) : Prop := forall x, f x = g x.
  Definition FunObsEq {Z} (o : Y -> Z) (f g : X -> Y) : Prop := forall x, o (f x) = o (g x).

  Theorem funeq_sem (f g : X -> Y) : FunEq f g <-> SemEquiv (fgraph f) (fgraph g).
  Proof.
    unfold FunEq, SemEquiv, fgraph. split.
    - intros H x y. rewrite H. reflexivity.
    - intros H x. apply H. reflexivity.
  Qed.

  Theorem funobs_obs {Z} (o : Y -> Z) (f g : X -> Y) : FunObsEq o f g <-> ObsEquiv o (fgraph f) (fgraph g).
  Proof.
    unfold FunObsEq, ObsEquiv, fgraph. split.
    - intros H x z. split; intros (y & <- & <-); [exists (g x)|exists (f x)]; split; auto.
    - intros H x. destruct (proj1 (H x (o (f x))) (ex_intro _ (f x) (conj eq_refl eq_refl))) as (y & <- & E).
      exact (eq_sym E).
  Qed.

  (* Observation by the identity is full equivalence. *)
  Theorem obs_id_sem Rr Rm : ObsEquiv (fun y : Y => y) Rr Rm <-> SemEquiv Rr Rm.
  Proof.
    unfold ObsEquiv, SemEquiv. split.
    - intros H x y. split; intros Hy.
      + destruct (proj1 (H x y) (ex_intro _ y (conj Hy eq_refl))) as (y' & H' & ->). exact H'.
      + destruct (proj2 (H x y) (ex_intro _ y (conj Hy eq_refl))) as (y' & H' & ->). exact H'.
    - intros H x z. split; intros (y & Hy & E); exists y; split; auto; apply H, Hy.
  Qed.

  Inductive Strength := SFull | SObs | SRefine | SScoped.

  (* The meaning of a registered strength, for a fixed observation and a
     fixed scope. *)
  Definition rel_at {Z} (o : Y -> Z) (S : X -> Prop) (s : Strength) (Rr Rm : X -> Y -> Prop) : Prop :=
    match s with
    | SFull => SemEquiv Rr Rm
    | SObs => ObsEquiv o Rr Rm
    | SRefine => Refines Rr Rm
    | SScoped => ScopedRefines S Rr Rm
    end.

  (* The order: SScoped ≤ SRefine ≤ SFull, SObs ≤ SFull. *)
  Definition str_le (a b : Strength) : bool :=
    match a, b with
    | _, SFull => true
    | SObs, SObs => true
    | SRefine, SRefine => true
    | SScoped, (SRefine | SScoped) => true
    | _, _ => false
    end.

  (* PF72: the implication lattice. *)
  Theorem str_le_sound {Z} (o : Y -> Z) S a b Rr Rm :
    str_le a b = true -> rel_at o S b Rr Rm -> rel_at o S a Rr Rm.
  Proof.
    destruct a, b; simpl; try discriminate; intros _ H; try exact H.
    - intros x z. split; intros (y & Hy & E); exists y; split; auto; apply H, Hy.
    - intros x y Hy. apply H, Hy.
    - intros x y _ Hy. apply H, Hy.
    - intros x y _ Hy. apply H, Hy.
  Qed.

  (* Full equivalence gives refinement in both directions. *)
  Theorem full_both_ways Rr Rm : SemEquiv Rr Rm -> Refines Rr Rm /\ Refines Rm Rr.
  Proof. intros H. split; intros x y Hy; apply H, Hy. Qed.

  (* PF72: a goal that factors through the observation transfers under
     observation equivalence. *)
  Definition Factors {Z} (o : Y -> Z) (G : X -> Y -> Prop) : Prop :=
    exists G' : X -> Z -> Prop, forall x y, G x y <-> G' x (o y).

  Theorem obs_goal_transfer {Z} (o : Y -> Z) (f g : X -> Y) (G : X -> Y -> Prop) :
    FunObsEq o f g -> Factors o G -> (forall x, G x (g x)) -> forall x, G x (f x).
  Proof.
    intros He (G' & HG) Hg x. apply HG. rewrite He. apply HG, Hg.
  Qed.

  (* The same through PFTransfer: the real graph as a concrete system,
     the observed model as the abstract one, the observation as alpha. *)
  Definition gsys (f : X -> Y) : Sys := sys_of (X * Y) (fun p => snd p = f (fst p)).
  Definition osys {Z} (o : Y -> Z) (g : X -> Y) : Sys := sys_of (X * Z) (fun q => snd q = o (g (fst q))).
  Definition oalpha {Z} (o : Y -> Z) (p : X * Y) : X * Z := (fst p, o (snd p)).

  Theorem obs_covers {Z} (o : Y -> Z) (f g : X -> Y) :
    FunObsEq o f g -> @Covers (gsys f) (osys o g) (oalpha o).
  Proof. intros He [x y] E. simpl in *. subst y. apply He. Qed.

  (* PF72: model safety of an observed property gives real safety. *)
  Theorem obs_safe_transfer {Z} (o : Y -> Z) (f g : X -> Y) (PM : X * Z -> Prop) :
    FunObsEq o f g -> Safe (osys o g) PM -> Safe (gsys f) (@pullP (gsys f) (osys o g) (oalpha o) PM).
  Proof. intros He. apply safe_transfer_pull, obs_covers, He. Qed.

  (* PF72: an observable goal (PFTransfer.Observable for this alpha)
     proved of the model holds of the real component. *)
  Theorem observable_goal_transfer {Z} (o : Y -> Z) (f g : X -> Y) (PR : X * Y -> Prop) :
    FunObsEq o f g -> @Observable (gsys f) (osys o g) (oalpha o) PR ->
    (forall x, PR (x, g x)) -> forall x, PR (x, f x).
  Proof.
    intros He Ho Hg x. apply (Ho (x, g x) (x, f x)); [|apply Hg].
    unfold ObsEq, oalpha. simpl. rewrite He. reflexivity.
  Qed.
End Strength.

Arguments SemEquiv {X Y} _ _.
Arguments ObsEquiv {X Y Z} _ _ _.
Arguments Refines {X Y} _ _.
Arguments ScopedRefines {X Y} _ _ _.
Arguments fgraph {X Y} _ _ _.
Arguments FunEq {X Y} _ _.
Arguments FunObsEq {X Y Z} _ _ _.
Arguments rel_at {X Y Z} _ _ _ _ _.
Arguments str_le : clear implicits.
Arguments Factors {X Y Z} _ _.
Arguments gsys {X Y} _.
Arguments osys {X Y Z} _ _.
Arguments oalpha {X Y Z} _ _.

(* PF72: observation equivalence does not give full equivalence. *)
Theorem obs_not_full :
  exists (f g : unit -> bool) (o : bool -> unit), FunObsEq o f g /\ ~ FunEq f g /\
    ~ SemEquiv (fgraph f) (fgraph g).
Proof.
  exists (fun _ => true), (fun _ => false), (fun _ => tt).
  split; [intros x; reflexivity|split].
  - intros H. discriminate (H tt).
  - intros H. apply (proj2 (funeq_sem _ _ _ _)) in H. discriminate (H tt).
Qed.

(* PF72: scoped refinement does not give refinement. *)
Theorem scoped_not_refines :
  exists (S : nat -> Prop) (f g : nat -> nat),
    ScopedRefines S (fgraph f) (fgraph g) /\ ~ Refines (fgraph f) (fgraph g).
Proof.
  exists (fun x => x = 0), (fun x => x), (fun _ => 0). split.
  - intros x y -> E. exact E.
  - intros H. discriminate (H 1 1 eq_refl).
Qed.

(* PF72: one-way refinement does not give the converse. *)
Theorem refines_not_converse :
  exists Rr Rm : unit -> bool -> Prop, Refines Rr Rm /\ ~ Refines Rm Rr.
Proof.
  exists (fun _ b => b = true), (fun _ _ => True). split.
  - intros _ _ _. exact Logic.I.
  - intros H. discriminate (H tt false Logic.I).
Qed.

(* PF72: observation equivalence and one-way refinement are
   incomparable. *)
Theorem obs_refines_incomparable :
  (exists (Rr Rm : unit -> bool -> Prop) (o : bool -> unit), ObsEquiv o Rr Rm /\ ~ Refines Rr Rm) /\
  (exists (Rr Rm : unit -> bool -> Prop) (o : bool -> bool), Refines Rr Rm /\ ~ ObsEquiv o Rr Rm).
Proof.
  split.
  - exists (fgraph (fun _ => true)), (fgraph (fun _ => false)), (fun _ => tt). split.
    + apply funobs_obs. intros x. reflexivity.
    + intros H. discriminate (H tt true eq_refl).
  - exists (fun _ b => b = true), (fun _ _ => True), (fun b => b). split.
    + intros _ _ _. exact Logic.I.
    + intros H. destruct (proj2 (H tt false) (ex_intro _ false (conj Logic.I eq_refl))) as (y & Hy & E).
      subst. discriminate.
Qed.

(* PF72: a goal that does not factor through the observation can fail
   on the real component although it holds of the model and the two are
   observationally equivalent; it is not observable
   (PFTransfer.Observable). *)
Theorem unobservable_goal_fails :
  exists (f g : unit -> bool) (o : bool -> unit) (PR : unit * bool -> Prop),
    FunObsEq o f g /\ (forall x, PR (x, g x)) /\ ~ (forall x, PR (x, f x)) /\
    ~ @Observable (gsys f) (osys o g) (oalpha o) PR /\ ~ Factors o (fun x y => PR (x, y)).
Proof.
  exists (fun _ => true), (fun _ => false), (fun _ => tt), (fun p => snd p = false).
  split; [intros x; reflexivity|split; [intros x; reflexivity|split; [|split]]].
  - intros H. discriminate (H tt).
  - intros H. specialize (H (tt, false) (tt, true) eq_refl eq_refl). discriminate.
  - intros (G' & HG). assert (A : G' tt tt) by (apply (HG tt false), eq_refl).
    pose proof (proj2 (HG tt true) A). discriminate.
Qed.

(* ================================================================== *)
(* PF73. Non-vacuity status.                                            *)

Inductive NVStatus := Witnessed | ProvenEmpty | NVUnknown.

(* The status of a certificate, given an optional proof that its scope
   is empty.  A carried witness wins (the two cannot both be present). *)
Definition nv_of {den} (c : Cert den) (e : option (~ NonVac (ce_claim c))) : NVStatus :=
  if cert_nonvac c then Witnessed else match e with Some _ => ProvenEmpty | None => NVUnknown end.

Theorem nv_witnessed_sound {den} (c : Cert den) e : nv_of c e = Witnessed -> NonVac (ce_claim c).
Proof.
  unfold nv_of. destruct (cert_nonvac c) eqn:E; [intros _; apply cert_nonvac_sound, E|].
  destruct e; discriminate.
Qed.

Theorem nv_empty_sound {den} (c : Cert den) e : nv_of c e = ProvenEmpty -> ~ NonVac (ce_claim c).
Proof.
  unfold nv_of. destruct (cert_nonvac c); [discriminate|]. destruct e as [p|]; [intros _; exact p|discriminate].
Qed.

(* A witness and an emptiness proof never coexist. *)
Theorem nv_exclusive {den} (c : Cert den) : cert_nonvac c = true -> ~ ~ NonVac (ce_claim c).
Proof. intros H Hn. exact (Hn (cert_nonvac_sound c H)). Qed.

(* What PFCert.cert_nonvac = false means: no witness is carried; the
   status is ProvenEmpty or NVUnknown, depending on the emptiness proof. *)
Theorem nv_of_false {den} (c : Cert den) e :
  cert_nonvac c = false -> nv_of c e = match e with Some _ => ProvenEmpty | None => NVUnknown end.
Proof. unfold nv_of. intros ->. reflexivity. Qed.

Definition nvu_den : Den := fun _ => True.
Definition nvu_full : Claim := mkClaim unit (full_scope unit) (fun _ => True) [] 0.
Definition nvu_empty : Claim :=
  mkClaim unit (mkScope (fun _ => False) (fun _ => True) (fun _ => True)) (fun _ => True) [] 0.
Lemma nvu_valid c : goal c = (fun _ => True) -> Valid nvu_den c.
Proof. intros E _ x _. rewrite E. exact Logic.I. Qed.
Definition nvu_cert1 : Cert nvu_den :=
  mkCert nvu_den nvu_full [] [] (nvu_valid nvu_full eq_refl) (basicb_spec [] eq_refl) Logic.I [] (Forall_nil _).
Definition nvu_cert2 : Cert nvu_den :=
  mkCert nvu_den nvu_empty [] [] (nvu_valid nvu_empty eq_refl) (basicb_spec [] eq_refl) Logic.I [] (Forall_nil _).

(* PF73 / PF-F10: NVUnknown is compatible with both answers: two
   certificates with no witness and no emptiness proof, one with a
   non-empty scope, one with an empty scope. *)
Theorem nv_unknown_both :
  nv_of nvu_cert1 None = NVUnknown /\ nv_of nvu_cert2 None = NVUnknown /\
  cert_nonvac nvu_cert1 = false /\ cert_nonvac nvu_cert2 = false /\
  NonVac (ce_claim nvu_cert1) /\ ~ NonVac (ce_claim nvu_cert2).
Proof.
  repeat split.
  - exists tt. split; [exact Logic.I|split; exact Logic.I].
  - intros (x & Hx & _). exact Hx.
Qed.

(* Hence cert_nonvac = false does not give ¬NonVac. *)
Corollary nonvac_false_not_empty :
  ~ (forall den (c : Cert den), cert_nonvac c = false -> ~ NonVac (ce_claim c)).
Proof.
  intros H. destruct nv_unknown_both as (_ & _ & E & _ & N & _). exact (H _ nvu_cert1 E N).
Qed.

(* ================================================================== *)
(* PF74. The integrated certificate report.                             *)

Definition Strengths := nat -> Strength.

(* Every External id a certificate uses is an External base entry. *)
Theorem cert_ext_external {den} (c : Cert den) e :
  In e (cert_ext c) -> lookup (ce_base c) e = Some External.
Proof.
  intros He. pose proof (history_shape den (ce_base c) (ce_hist c) (ce_basic c) (ce_vh c)) as (_ & S2 & S3).
  unfold cert_ext in He. apply ext_used_spec in He.
  destruct He as (h & _ & [[E ->]|(l & E & Hl)]); [apply S2, E|exact (proj1 (S3 h l e E Hl))].
Qed.

(* PF76 needs this too: each External id of a certificate is traced to
   an assumption of the claim, whatever the final. *)
Theorem cert_ext_trace {den} (c : Cert den) e :
  In e (cert_ext c) ->
  lookup (ce_base c) e = Some External /\
  exists h, In h (hyps (ce_claim c)) /\ Reach (ce_base c) (ce_hist c) h e.
Proof.
  intros He. pose proof (history_shape den (ce_base c) (ce_hist c) (ce_basic c) (ce_vh c)) as (S1 & S2 & S3).
  unfold cert_ext in He. apply ext_used_spec in He.
  destruct He as (h & Hh & [[E ->]|(l' & E & Hl')]).
  - split; [apply S2, E|]. exists h. split; [exact Hh|]. apply reach_ext, S2, E.
  - destruct (S3 h l' e E Hl') as [Hb Hr]. split; [exact Hb|]. exists h. auto.
Qed.

Record FReport := mkFReport {
  fr_final : Final;
  fr_remaining : list nat;              (* OpenS *)
  fr_external : list nat;
  fr_established : list nat;            (* External ids by status *)
  fr_assumed : list nat;
  fr_supported : list nat;
  fr_rocq : list nat;                   (* External ids by source *)
  fr_tool : list nat;
  fr_human : list nat;
  fr_refine : list (nat * Strength);    (* KRefine ids used or open, with their strength *)
  fr_nonvac : NVStatus;
  fr_flag : bool                        (* rests on supported-not-established *)
}.

Definition freport {den} (kind : Kinds) (src : Sources) (est : Statuses) (str : Strengths)
    (c : Cert den) (e : option (~ NonVac (ce_claim c))) : FReport :=
  {| fr_final := cert_final c;
     fr_remaining := residual (cert_state c) (hyps (ce_claim c));
     fr_external := cert_ext c;
     fr_established := by_status est Established (cert_ext c);
     fr_assumed := by_status est Assumed (cert_ext c);
     fr_supported := by_status est Supported (cert_ext c);
     fr_rocq := by_source src SRocq (cert_ext c);
     fr_tool := by_source src STool (cert_ext c);
     fr_human := by_source src SHuman (cert_ext c);
     fr_refine := map (fun h => (h, str h))
                    (filter (is_kind kind KRefine) (residual (cert_state c) (hyps (ce_claim c)) ++ cert_ext c));
     fr_nonvac := nv_of c e;
     fr_flag := rests_on_supported est (cert_ext c) |}.

(* The PFCert report is the projection of the new one. *)
Theorem freport_creport {den} kind src est str (c : Cert den) e :
  let r := freport kind src est str c e in
  creport src c = mkCReport (fr_final r) (fr_remaining r) (fr_external r) (fr_rocq r) (fr_tool r)
                    (fr_human r) (cert_nonvac c).
Proof. reflexivity. Qed.

(* PF74: on a coherent registry, the External ids split exactly into
   Established, Assumed and Supported. *)
Theorem freport_status_partition {den} kind src est str (c : Cert den) e h :
  RegCoherent (ce_base c) est ->
  let r := freport kind src est str c e in
  (In h (fr_external r) <-> In h (fr_established r) \/ In h (fr_assumed r) \/ In h (fr_supported r)) /\
  ~ (In h (fr_established r) /\ In h (fr_assumed r)) /\
  ~ (In h (fr_established r) /\ In h (fr_supported r)) /\
  ~ (In h (fr_assumed r) /\ In h (fr_supported r)).
Proof.
  intros Hc. simpl. rewrite !by_status_in.
  split; [|split; [|split]]; [|intros ([_ A] & [_ B]); congruence ..].
  split; [|intros [[H _]|[[H _]|[H _]]]; exact H].
  intros H. pose proof (Hc h (cert_ext_external c h H)) as N.
  destruct (est h); intuition congruence.
Qed.

Theorem freport_source_partition {den} kind src est str (c : Cert den) e h :
  let r := freport kind src est str c e in
  In h (fr_external r) <-> In h (fr_rocq r) \/ In h (fr_tool r) \/ In h (fr_human r).
Proof. apply src_split_partition. Qed.

(* PF74: the ids to trust are exactly the Assumed and Supported ones. *)
Theorem freport_trusted_exact {den} kind src est str (c : Cert den) e h :
  RegCoherent (ce_base c) est ->
  let r := freport kind src est str c e in
  In h (trusted est (fr_external r)) <-> In h (fr_assumed r) \/ In h (fr_supported r).
Proof.
  intros Hc. simpl. rewrite trusted_in, !by_status_in. split.
  - intros [H N]. pose proof (Hc h (cert_ext_external c h H)) as O. destruct (est h); intuition congruence.
  - intros [[H E]|[H E]]; split; auto; rewrite E; discriminate.
Qed.

Theorem freport_flag_iff {den} kind src est str (c : Cert den) e :
  let r := freport kind src est str c e in fr_flag r = true <-> fr_supported r <> [].
Proof.
  simpl. rewrite rests_on_supported_iff. split.
  - intros (h & Hh & E) N. assert (In h (by_status est Supported (cert_ext c))) as X by (apply by_status_in; auto).
    rewrite N in X. destruct X.
  - destruct (by_status est Supported (cert_ext c)) as [|h r] eqn:E; [intros N; congruence|intros _].
    assert (In h (by_status est Supported (cert_ext c))) as X by (rewrite E; left; reflexivity).
    apply by_status_in in X. exists h. exact X.
Qed.

(* PF74: soundness of the report: a ConditionalOn needs the Checked base,
   the evidence of the Established ids and the Assumed and Supported ids
   themselves. *)
Theorem freport_cond_sound {den} kind src est str evp (c : Cert den) e l :
  RegCoherent (ce_base c) est ->
  fr_final (freport kind src est str c e) = ConditionalOn l -> CheckedOK den (ce_base c) ->
  EvAdequate den est evp -> EvHolds est evp l ->
  HypsHold den (fr_assumed (freport kind src est str c e)) ->
  HypsHold den (fr_supported (freport kind src est str c e)) -> Holds (ce_claim c).
Proof.
  simpl. intros Hc Hf Hb Ha He H1 H2. destruct (cert_cond_exact c l Hf) as [El _].
  apply (cert_status_sound c l est evp Hf Hb Ha He). intros h Hh. apply trusted_in in Hh.
  destruct Hh as [Hh N]. rewrite El in Hh. destruct (est h) eqn:E; [contradiction| | |].
  - apply H1, by_status_in. auto.
  - apply H2, by_status_in. auto.
  - exfalso. exact (Hc h (cert_ext_external c h Hh) E).
Qed.

(* PF74: a certified Full needs only the Checked base (PFCert.cert_full_sound);
   it lists nothing to trust and is not flagged. *)
Theorem freport_full_sound {den} kind src est str (c : Cert den) e :
  fr_final (freport kind src est str c e) = Full -> CheckedOK den (ce_base c) ->
  Holds (ce_claim c) /\ fr_external (freport kind src est str c e) = [] /\
  fr_flag (freport kind src est str c e) = false.
Proof.
  simpl. intros Hf Hb. split; [exact (cert_full_sound c Hf Hb)|].
  unfold cert_final in Hf. unfold cert_ext.
  destruct (residual (cert_state c) (hyps (ce_claim c))); [|discriminate].
  destruct (ext_used (cert_state c) (hyps (ce_claim c))); [split; reflexivity|discriminate].
Qed.

(* PF74: the non-vacuity field. *)
Theorem freport_nonvac {den} kind src est str (c : Cert den) e :
  (fr_nonvac (freport kind src est str c e) = Witnessed -> NonVac (ce_claim c)) /\
  (fr_nonvac (freport kind src est str c e) = ProvenEmpty -> ~ NonVac (ce_claim c)).
Proof. split; [apply nv_witnessed_sound|apply nv_empty_sound]. Qed.

(* PF74: the strength field lists exactly the KRefine ids that are open
   or used as External evidence. *)
Theorem freport_refine_in {den} kind src est str (c : Cert den) e h s :
  In (h, s) (fr_refine (freport kind src est str c e)) <->
  s = str h /\ kind h = KRefine /\
  (In h (residual (cert_state c) (hyps (ce_claim c))) \/ In h (cert_ext c)).
Proof.
  simpl. rewrite in_map_iff. split.
  - intros (h' & E & Hh). injection E as -> ->. apply filter_In in Hh as [Hh K].
    unfold is_kind in K. apply kind_eqb_spec in K. apply in_app_iff in Hh. auto.
  - intros (-> & K & Hh). exists h. split; [reflexivity|]. apply filter_In. split.
    + apply in_app_iff, Hh.
    + unfold is_kind. apply kind_eqb_spec, K.
Qed.
