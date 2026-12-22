(** * MT142–MT149 (file MTJoint): the four research goals together

    A research [Context] is fixed first: executions, the legal ones, the
    property family with its smuggling standard, the implementation
    compositions, those the decision domain must cover, and the history
    cases.  A [Candidate] then supplies the abstraction, the Profile
    compositions and their abstract semantics, SD, the reading of facts
    and the decider.

    - MT143: [Linked] ties the Profile semantics to the abstraction: every
      abstract value of an implementation execution is one the
      representing Profile composition allows.
    - MT144: [Expressive], [Adequate], [Decides_dom], [Explanatory],
      [Joint] (one candidate) and [JointIn] (some candidate of a class).
    - MT145: [separate_not_joint].
    - MT146: [adequate_expressive_std], [expressive_std_iff_some_sd],
      [expressive_not_adequate], [adequate_not_family],
      [decides_independent].
    - MT147: [strong_weak], [faithful_strong], [coarse_explains].
    - MT148: [linked_iff_transfer], [impl_guarantee], [impl_exact], [impl_no_converse].
    - MT149: [trivial_joint] (over unrestricted candidates the joint goal
      is met by an answer-built one), [empty_history_vacuous].

    The decider here is a Rocq function; computability in a model is the
    separate obligation of [MTComput].  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require MTSystem.
Import ListNotations.

(** ** MT142 *)
Record Context := {
  Ex : Type;                         (** executions *)
  Wd : Ex -> Prop;                   (** legal executions *)
  Idx : Type;
  Qf : Idx -> Ex -> Prop;            (** the property family *)
  std : Idx;                         (** the smuggling standard in it *)
  IC : Type;                         (** implementation compositions *)
  impl : IC -> Ex -> Prop;
  impl_legal : forall c x, impl c x -> Wd x;
  Req : IC -> Prop;                  (** those the decision domain must cover *)
  Case : Type;
  Facts : Type;
  history : list Case;
  facts : Case -> Facts;
  Known : Case -> Prop;              (** an independent conclusion exists *)
  answer : Case -> bool;
  tau_num : nat;
  tau_den : nat
}.

(** Non-emptiness and shape of the context. *)
Definition WellPosed (X : Context) : Prop :=
  (exists c x, Req X c /\ impl X c x) /\ history X <> [] /\ NoDup (history X) /\
  0 < tau_num X /\ tau_num X <= tau_den X.

(** ** MT143 *)
Record Candidate (X : Context) := {
  Abs : Type;
  alpha : Ex X -> Abs;
  Sys : Type;                        (** Profile compositions *)
  sem : Sys -> Abs -> Prop;
  rep : IC X -> Sys;
  sd : Abs -> Prop;
  read : Facts X -> Abs -> Prop;     (** interpretations consistent with the facts *)
  dom : Sys -> Prop;
  dec : Sys -> bool
}.
Arguments Abs {X}. Arguments alpha {X}. Arguments Sys {X}. Arguments sem {X}. Arguments rep {X}.
Arguments sd {X}. Arguments read {X}. Arguments dom {X}. Arguments dec {X}.

Section Goals.
  Variables (X : Context) (c : Candidate X).

  Definition Linked : Prop := forall i x, impl X i x -> sem c (rep c i) (alpha c x).

  (** ** MT144 *)
  Definition ExpressiveAt (j : Idx X) : Prop :=
    exists F : Abs c -> Prop, forall x, Wd X x -> (Qf X j x <-> F (alpha c x)).
  Definition Expressive : Prop := forall j, ExpressiveAt j.
  Definition Adequate : Prop := forall x, Wd X x -> (Qf X (std X) x <-> sd c (alpha c x)).
  Definition Decides_dom : Prop :=
    (forall s, dom c s -> (dec c s = true <-> forall a, sem c s a -> sd c a)) /\
    (forall i, Req X i -> dom c (rep c i)).

  Definition Verdict (a : Abs c) (y : bool) : Prop := if y then sd c a else ~ sd c a.
  Definition Weak (h : Case X) : Prop := Known X h /\ exists a, read c (facts X h) a /\ Verdict a (answer X h).
  Definition Strong (h : Case X) : Prop :=
    Known X h /\ (exists a, read c (facts X h) a) /\
    forall a, read c (facts X h) a -> Verdict a (answer X h).
  (** At least the fraction [tau_num / tau_den] of the cases is explained
      strongly. *)
  Definition Explanatory : Prop :=
    exists l, NoDup l /\ incl l (history X) /\ (forall h, In h l -> Strong h) /\
      tau_num X * length (history X) <= tau_den X * length l.

  Definition Joint : Prop := Linked /\ Expressive /\ Adequate /\ Decides_dom /\ Explanatory.

  (** ** MT146 *)
  Theorem adequate_expressive_std : Adequate -> ExpressiveAt (std X).
  Proof. intros H. exists (sd c). exact H. Qed.

  (** ** MT147 *)
  Theorem strong_weak h : Strong h -> Weak h.
  Proof. intros (K & (a & R) & F). split; [exact K|]. exists a. split; [exact R|apply F, R]. Qed.

  (** Adequacy, facts that only allow images of legal executions with the
      recorded truth, and at least one interpretation give a strong
      explanation.  The second premise is about the evidence, not about
      the model. *)
  Theorem faithful_strong h : Adequate -> Known X h -> (exists a, read c (facts X h) a) ->
    (forall a, read c (facts X h) a -> exists x, Wd X x /\ alpha c x = a /\
       if answer X h then Qf X (std X) x else ~ Qf X (std X) x) ->
    Strong h.
  Proof.
    intros A K Ne F. split; [exact K|]. split; [exact Ne|]. intros a R.
    destruct (F a R) as (x & Wx & <- & T). unfold Verdict. destruct (answer X h).
    - apply (A x Wx), T.
    - intros S. apply T, (A x Wx), S.
  Qed.

  (** ** MT148 *)
  Theorem impl_guarantee : Linked -> Adequate -> Decides_dom ->
    forall i, Req X i -> dec c (rep c i) = true -> forall x, impl X i x -> Qf X (std X) x.
  Proof.
    intros L A (D & Co) i Ri E x I. apply (A x (impl_legal X i x I)).
    exact (proj1 (D _ (Co i Ri)) E _ (L i x I)).
  Qed.

  (** [Linked] is exactly the transfer of every abstract predicate
      ([MTSystem.transfer_all_iff]); with a weaker link only chosen
      predicates transfer. *)
  Theorem linked_iff_transfer i :
    (forall x, impl X i x -> sem c (rep c i) (alpha c x)) <->
    (forall P : Abs c -> Prop, MTSystem.SafeS (sem c (rep c i)) P ->
       MTSystem.SafeS (impl X i) (fun x => P (alpha c x))).
  Proof. symmetry. apply MTSystem.transfer_all_iff. Qed.

  (** With exact coverage the verdict is also complete. *)
  Theorem impl_exact : Linked -> Adequate -> Decides_dom ->
    forall i, Req X i -> (forall a, sem c (rep c i) a -> exists x, impl X i x /\ alpha c x = a) ->
      (dec c (rep c i) = true <-> forall x, impl X i x -> Qf X (std X) x).
  Proof.
    intros L A Dd i Ri Ex0. split; [exact (impl_guarantee L A Dd i Ri)|].
    destruct Dd as (D & Co). intros S. apply (D _ (Co i Ri)). intros a Sa.
    destruct (Ex0 a Sa) as (x & I & <-). apply (A x (impl_legal X i x I)), S, I.
  Qed.
End Goals.

Arguments Linked {X}. Arguments ExpressiveAt {X}. Arguments Expressive {X}. Arguments Adequate {X}.
Arguments Decides_dom {X}. Arguments Verdict {X}. Arguments Weak {X}. Arguments Strong {X}.
Arguments Explanatory {X}. Arguments Joint {X}.

Definition JointIn (X : Context) (Adm : Candidate X -> Prop) : Prop := exists c, Adm c /\ Joint c.

(** For one property, expressiveness is the existence of some adequate
    predicate: it says nothing about a predicate fixed beforehand. *)
Theorem expressive_std_iff_some_sd (X : Context) (c : Candidate X) :
  ExpressiveAt c (std X) <->
  exists S : Abs c -> Prop, forall x, Wd X x -> (Qf X (std X) x <-> S (alpha c x)).
Proof. reflexivity. Qed.

(** ** MT149 *)
Theorem empty_history_vacuous (X : Context) (c : Candidate X) : history X = [] -> Explanatory c.
Proof.
  intros E. exists []. split; [constructor|]. split; [intros h []|]. split; [intros h []|]. rewrite E. simpl. lia.
Qed.

(** Over unrestricted candidates the joint goal follows from data about
    the context alone: abstraction and SD copy the executions and the
    standard, and the reading of facts looks the answer up. *)
Theorem trivial_joint (X : Context) (D : IC X -> bool) (w : bool -> Ex X) :
  (forall i, D i = true <-> forall x, impl X i x -> Qf X (std X) x) ->
  Qf X (std X) (w true) -> ~ Qf X (std X) (w false) ->
  NoDup (history X) -> tau_num X <= tau_den X ->
  (forall h, In h (history X) -> Known X h) ->
  (forall g h, In g (history X) -> In h (history X) -> facts X g = facts X h -> answer X g = answer X h) ->
  JointIn X (fun _ => True).
Proof.
  intros HD T F N Tau K U.
  exists (Build_Candidate X (Ex X) (fun x => x) (IC X) (impl X) (fun i => i) (Qf X (std X))
            (fun f a => exists h, In h (history X) /\ facts X h = f /\ a = w (answer X h))
            (fun _ => True) D).
  split; [exact Logic.I|]. split; [intros i x I; exact I|].
  split; [intros j; exists (Qf X j); intros x _; reflexivity|].
  split; [intros x _; reflexivity|].
  split; [split; [intros i _; exact (HD i)|intros i _; exact Logic.I]|].
  exists (history X). split; [exact N|]. split; [apply incl_refl|]. split.
  - intros h Hh. split; [exact (K h Hh)|]. split; [exists (w (answer X h)), h; auto|].
    intros a (g & Hg & E & ->). unfold Verdict. cbn. rewrite (U g h Hg Hh E).
    destruct (answer X h); assumption.
  - apply Nat.mul_le_mono_r. exact Tau.
Qed.

(** ** MT145–MT147: a small non-HTTP context *)
Definition X2 : Context.
Proof.
  refine {| Ex := bool; Wd := fun _ => True; Idx := unit; Qf := fun _ x => x = true; std := tt;
            IC := unit; impl := fun _ x => x = true; Req := fun _ => True; Case := unit; Facts := unit;
            history := [tt]; facts := fun _ => tt; Known := fun _ => True; answer := fun _ => true;
            tau_num := 1; tau_den := 1 |}.
  auto.
Defined.

Theorem x2_well_posed : WellPosed X2.
Proof.
  split; [exists tt, true; split; [exact Logic.I|reflexivity]|]. split; [discriminate|].
  split; [constructor; [intros []|constructor]|]. cbn. lia.
Qed.

(** Keeps the execution, reads nothing from the facts. *)
Definition fine : Candidate X2 :=
  Build_Candidate X2 bool (fun x => x) unit (fun _ a => a = true) (fun _ => tt) (fun a => a = true)
    (fun _ _ => False) (fun _ => True) (fun _ => true).
(** Forgets the execution, calls everything safe, reads every case. *)
Definition coarse : Candidate X2 :=
  Build_Candidate X2 unit (fun _ => tt) unit (fun _ _ => True) (fun _ => tt) (fun _ => True)
    (fun _ _ => True) (fun _ => True) (fun _ => true).
Definition two (c : Candidate X2) : Prop := c = fine \/ c = coarse.

Lemma fine_facts : Linked fine /\ Expressive fine /\ Adequate fine /\ Decides_dom fine /\ ~ Explanatory fine.
Proof.
  split; [intros i x E; exact E|]. split; [intros j; exists (fun a => a = true); intros x _; reflexivity|].
  split; [intros x _; reflexivity|]. split.
  - split; [|intros; exact Logic.I]. intros s _. cbn. split; [intros _ a E; exact E|reflexivity].
  - intros (l & _ & _ & S & Len). cbn in Len. destruct l as [|h l]; [cbn in Len; lia|].
    destruct (S h (or_introl eq_refl)) as (_ & (a & []) & _).
Qed.

Lemma coarse_facts : Linked coarse /\ ~ Adequate coarse /\ ~ Expressive coarse /\ Decides_dom coarse /\ Explanatory coarse.
Proof.
  split; [intros i x _; exact Logic.I|]. split.
  { intros A. pose proof (proj2 (A false Logic.I) Logic.I) as E. discriminate E. }
  split.
  { intros E. destruct (E tt) as (F & H). pose proof (proj1 (H true Logic.I) eq_refl) as A.
    pose proof (proj2 (H false Logic.I) A) as B. discriminate B. }
  split.
  - split; [|intros; exact Logic.I]. intros s _. cbn. split; [intros _ a _; exact Logic.I|reflexivity].
  - exists [tt]. split; [constructor; [intros []|constructor]|]. split; [apply incl_refl|]. split.
    + intros h _. split; [exact Logic.I|]. split; [exists tt; exact Logic.I|]. intros a _. exact Logic.I.
    + cbn. lia.
Qed.

(** Each goal is met by some candidate of the class; no candidate of the
    class meets them together. *)
Theorem separate_not_joint :
  (exists c, two c /\ Linked c /\ Expressive c) /\
  (exists c, two c /\ Linked c /\ Adequate c) /\
  (exists c, two c /\ Linked c /\ Decides_dom c) /\
  (exists c, two c /\ Linked c /\ Explanatory c) /\
  ~ JointIn X2 two.
Proof.
  destruct fine_facts as (L1 & E1 & A1 & D1 & N1), coarse_facts as (L2 & N2 & N2' & D2 & X).
  split; [exists fine; unfold two; auto|]. split; [exists fine; unfold two; auto|].
  split; [exists fine; unfold two; auto|]. split; [exists coarse; unfold two; auto|].
  intros (c & [->| ->] & (_ & _ & A & _ & Ex0)); contradiction.
Qed.

(** A high explanation rate does not give adequacy. *)
Theorem coarse_explains : Explanatory coarse /\ ~ Adequate coarse.
Proof. split; apply coarse_facts. Qed.

(** Keeping the execution but judging nothing safe: expressive, not adequate. *)
Theorem expressive_not_adequate :
  exists c : Candidate X2, Expressive c /\ ~ Adequate c.
Proof.
  exists (Build_Candidate X2 bool (fun x => x) unit (fun _ a => a = true) (fun _ => tt) (fun _ => False)
            (fun _ _ => False) (fun _ => True) (fun _ => false)).
  split; [intros j; exists (fun a => a = true); intros x _; reflexivity|].
  intros A. exact (proj1 (A true Logic.I) eq_refl).
Qed.

(** The decision goal is independent of the other two groups. *)
Theorem decides_independent :
  (exists c : Candidate X2, Linked c /\ Expressive c /\ Adequate c /\ ~ Decides_dom c) /\
  (exists c : Candidate X2, Linked c /\ Explanatory c /\ ~ Decides_dom c).
Proof.
  split.
  - exists (Build_Candidate X2 bool (fun x => x) unit (fun _ a => a = true) (fun _ => tt) (fun a => a = true)
              (fun _ _ => False) (fun _ => True) (fun _ => false)).
    split; [intros i x E; exact E|]. split; [intros j; exists (fun a => a = true); intros x _; reflexivity|].
    split; [intros x _; reflexivity|]. intros (D & _). pose proof (proj2 (D tt Logic.I) (fun a E => E)) as F.
    discriminate F.
  - exists (Build_Candidate X2 unit (fun _ => tt) unit (fun _ _ => True) (fun _ => tt) (fun _ => True)
              (fun _ _ => True) (fun _ => True) (fun _ => false)).
    split; [intros i x _; exact Logic.I|]. split; [exact (proj2 (proj2 (proj2 (proj2 coarse_facts))))|].
    intros (D & _). pose proof (proj2 (D tt Logic.I) (fun a _ => Logic.I)) as F. discriminate F.
Qed.

(** Two properties; the abstraction keeps the standard only. *)
Definition X3 : Context.
Proof.
  refine {| Ex := bool * bool; Wd := fun _ => True; Idx := bool;
            Qf := fun j x => (if j then fst x else snd x) = true; std := true;
            IC := unit; impl := fun _ x => x = (true, true); Req := fun _ => True; Case := unit;
            Facts := unit; history := [tt]; facts := fun _ => tt; Known := fun _ => True;
            answer := fun _ => true; tau_num := 1; tau_den := 1 |}.
  auto.
Defined.

Theorem adequate_not_family : exists c : Candidate X3, Adequate c /\ ~ Expressive c.
Proof.
  exists (Build_Candidate X3 bool fst unit (fun _ a => a = true) (fun _ => tt) (fun a => a = true)
            (fun _ _ => False) (fun _ => True) (fun _ => true)).
  split; [intros x _; reflexivity|]. intros E. destruct (E false) as (F & H).
  pose proof (proj1 (H (true, true) Logic.I) eq_refl) as A. cbn in A.
  pose proof (proj2 (H (true, false) Logic.I) A) as B. discriminate B.
Qed.

(** A Profile semantics with more than the implementation does: the
    verdict is "unsafe" although the implementation is safe. *)
Theorem impl_no_converse :
  exists c : Candidate X2, Linked c /\ Adequate c /\ Decides_dom c /\
    dec c (rep c tt) = false /\ (forall x, impl X2 tt x -> Qf X2 (std X2) x).
Proof.
  exists (Build_Candidate X2 bool (fun x => x) unit (fun _ _ => True) (fun _ => tt) (fun a => a = true)
            (fun _ _ => False) (fun _ => True) (fun _ => false)).
  split; [intros i x _; exact Logic.I|]. split; [intros x _; reflexivity|]. split.
  - split; [|intros; exact Logic.I]. intros s _. cbn. split; [discriminate|].
    intros H. discriminate (H false Logic.I).
  - split; [reflexivity|]. intros x E. exact E.
Qed.
