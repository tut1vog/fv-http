(** * PS-II-A (PS11–PS14, PS16–PS19): specification obligations, roles,
      coverage, and where a security guarantee belongs

    Protocol Security branch, phase PS-II-A ([docs/ps-v2.md]).  Generic:
    nothing here is about HTTP.  [PSH1Conform] instantiates it with
    fv-http's RFC relation [Spec.Allowed], the profile readers, the nginx
    function model and the Expect/100-continue timing model.

    - PS11 [strength]: the BCP 14 strength of an obligation, with
      [Unspec] for behaviour the specification does not address.
      [binds]: which strengths a conformance level enforces.  MAY and
      unspecified behaviour bind at no level ([may_irrelevant]).
    - PS12 [role], [oblig], [Conforms], [SysConf]: obligations carry the
      role they bind (sender, recipient, connection manager); a system
      conforms when every role does.  [full_conf_must]: conforming at
      MUST+SHOULD implies conforming at MUST only.
    - PS13, PS14: three behaviour sets -- specification-allowed [S],
      model-expressed [M], implementation [I] -- and the directions of
      transfer.  [model_transfer] (S ⊆ M, M ⊨ φ ⇒ S ⊨ φ) and
      [impl_transfer] (I ⊆ M ⇒ ...) are instances of PF's
      [PFTransfer.safe_transfer]; [under_no_transfer]: M ⊆ S and M ⊨ φ do
      not give S ⊨ φ.  [down_transfer]: the same with S only inside the
      downward closure of M under a preorder, for a property that is
      antitone (this is the shape [PSH1.Covered] has).
    - PS16–PS18: [Intrinsic] (φ on every specification-allowed
      behaviour), [Conditional] (φ on every allowed behaviour that also
      meets an explicit extra contract [C]), [ImplSafe] (φ on the
      behaviours of one implementation).
    - PS19: [intrinsic_conditional], [conditional_true],
      [conditional_not_intrinsic]; [impl_from_conditional] (an
      implementation inside S ∩ C inherits a conditional guarantee) and
      [impl_not_intrinsic] (an implementation can be safe while the
      specification is not); [intrinsic_level] and
      [level_not_intrinsic]: a guarantee intrinsic at MUST-only
      conformance is intrinsic at MUST+SHOULD, not conversely.
    - Pair properties: [coagree_not_transitive]: two readers that each
      agree with a third whenever both accept need not agree with each
      other.  Agreement with a reference is weaker than coverage by it. *)

From Stdlib Require Import List Bool Arith.
From FvHttp Require Import PFTrace PFTransfer CompStream PSDefs.
Import ListNotations.

(** ** PS11: strength of an obligation *)

Inductive strength := Must | Should | May | Unspec.

(** Conformance levels: MUST only, or MUST and SHOULD.  (MUST NOT and
    SHOULD NOT are a [Must]/[Should] obligation on the negated
    behaviour.) *)
Inductive level := LMust | LFull.

Definition binds (l : level) (s : strength) : bool :=
  match l, s with
  | _, Must => true
  | LFull, Should => true
  | _, _ => false
  end.

Lemma binds_must_full s : binds LMust s = true -> binds LFull s = true.
Proof. destruct s; simpl; congruence. Qed.

(** ** PS12: roles and role-based conformance *)

Inductive role := RSender | RRecipient | RConnMgr.

Lemma role_eq_dec (a b : role) : {a = b} + {a <> b}.
Proof. decide equality. Qed.

Record oblig (B : Type) := mkOblig {
  ob_ref : nat;           (** the entry in the requirement table *)
  ob_role : role;
  ob_strength : strength;
  ob_holds : B -> Prop }.
Arguments mkOblig {B}. Arguments ob_ref {B}. Arguments ob_role {B}.
Arguments ob_strength {B}. Arguments ob_holds {B}.

Section Conform.
Context {B : Type}.

(** A behaviour conforms for role [r] at level [l] when every obligation
    of that role that the level enforces holds of it. *)
Definition Conforms (l : level) (os : list (oblig B)) (r : role) (b : B) : Prop :=
  Forall (fun o => ob_role o = r -> binds l (ob_strength o) = true -> ob_holds o b) os.

Definition SysConf (l : level) (os : list (oblig B)) (b : B) : Prop :=
  forall r, Conforms l os r b.

Lemma sysconf_iff l os b :
  SysConf l os b <-> Forall (fun o => binds l (ob_strength o) = true -> ob_holds o b) os.
Proof.
  unfold SysConf, Conforms. split.
  - intros H. apply Forall_forall. intros o Ho Hb.
    specialize (H (ob_role o)). rewrite Forall_forall in H. exact (H o Ho eq_refl Hb).
  - intros H r. rewrite Forall_forall in *. intros o Ho _ Hb. exact (H o Ho Hb).
Qed.

Theorem full_conf_must os b : SysConf LFull os b -> SysConf LMust os b.
Proof.
  intros H r. specialize (H r). unfold Conforms in *. rewrite Forall_forall in *.
  intros o Ho Hr Hb. exact (H o Ho Hr (binds_must_full _ Hb)).
Qed.

(** MAY and unspecified behaviour constrain nothing at any level: adding
    such an entry does not change the conforming behaviours.  They differ
    in what they document (an explicit permission, or silence), not in
    the behaviour set. *)
Theorem may_irrelevant l (o : oblig B) os b :
  (ob_strength o = May \/ ob_strength o = Unspec) ->
  (SysConf l (o :: os) b <-> SysConf l os b).
Proof.
  intros Hs. rewrite !sysconf_iff. split.
  - intros H. inversion H. assumption.
  - intros H. constructor; [|exact H]. intros Hb.
    destruct Hs as [E|E]; rewrite E in Hb; destruct l; discriminate.
Qed.

End Conform.

(** ** PS13, PS14: specification, model, implementation *)

Section Sets.
Context {B : Type}.

Definition Sat (X : B -> Prop) (phi : B -> Prop) : Prop := forall b, X b -> phi b.
Definition Incl (X Y : B -> Prop) : Prop := forall b, X b -> Y b.

(** The over-approximation direction, read off PF's [safe_transfer]
    with the identity as abstraction. *)
Theorem model_transfer (S M : B -> Prop) phi : Incl S M -> Sat M phi -> Sat S phi.
Proof.
  intros Hi Hm.
  exact (safe_transfer (sys_of B S) (sys_of B M) (fun b => b) phi phi
           Hi (fun t _ H => H) Hm).
Qed.

Theorem impl_transfer (I M : B -> Prop) phi : Incl I M -> Sat M phi -> Sat I phi.
Proof. apply model_transfer. Qed.

(** Downward closure: [S] need not be inside [M], only below it. *)
Definition Down (le : B -> B -> Prop) (M : B -> Prop) : B -> Prop :=
  fun b => exists m, M m /\ le b m.

Definition Antitone (le : B -> B -> Prop) (phi : B -> Prop) : Prop :=
  forall b m, le b m -> phi m -> phi b.

Theorem down_transfer le (S M : B -> Prop) phi :
  Antitone le phi -> Incl S (Down le M) -> Sat M phi -> Sat S phi.
Proof.
  intros A Hi Hm b Hb. destruct (Hi b Hb) as (m & Hm' & Hle). exact (A b m Hle (Hm m Hm')).
Qed.

(** Pair properties (two receivers, as in PS-I). *)
Definition Sat2 (X : B -> Prop) (phi : B -> B -> Prop) : Prop :=
  forall a b, X a -> X b -> phi a b.

Definition Antitone2 (le : B -> B -> Prop) (phi : B -> B -> Prop) : Prop :=
  forall a b a' b', le a a' -> le b b' -> phi a' b' -> phi a b.

Theorem down_transfer2 le (S M : B -> Prop) phi :
  Antitone2 le phi -> Incl S (Down le M) -> Sat2 M phi -> Sat2 S phi.
Proof.
  intros A Hi Hm a b Ha Hb.
  destruct (Hi a Ha) as (a' & Ha' & La). destruct (Hi b Hb) as (b' & Hb' & Lb).
  exact (A a b a' b' La Lb (Hm a' b' Ha' Hb')).
Qed.

(** ** PS16–PS18: three kinds of guarantee *)

(** Protocol-intrinsic: every behaviour the specification allows. *)
Definition Intrinsic (S : B -> Prop) (phi : B -> Prop) : Prop := Sat S phi.

(** Conditional: every allowed behaviour that also meets the explicit
    extra contract [C] (a defence the specification does not require). *)
Definition Conditional (S C : B -> Prop) (phi : B -> Prop) : Prop :=
  forall b, S b -> C b -> phi b.

(** Implementation-level: the behaviours of one implementation. *)
Definition ImplSafe (I : B -> Prop) (phi : B -> Prop) : Prop := Sat I phi.

(** ** PS19: relations *)

Theorem intrinsic_conditional S C phi : Intrinsic S phi -> Conditional S C phi.
Proof. intros H b Hs _. exact (H b Hs). Qed.

Theorem conditional_true S phi : Conditional S (fun _ => True) phi <-> Intrinsic S phi.
Proof. split; [intros H b Hs; exact (H b Hs I)|intros H b Hs _; exact (H b Hs)]. Qed.

(** An implementation inside the allowed behaviours that meet the
    contract inherits the conditional guarantee; the inclusion is the
    refinement evidence (PS18). *)
Theorem impl_from_conditional S C I phi :
  Conditional S C phi -> Incl I (fun b => S b /\ C b) -> ImplSafe I phi.
Proof. intros H Hi b Hb. destruct (Hi b Hb) as [Hs Hc]. exact (H b Hs Hc). Qed.

Theorem intrinsic_level (os : list (oblig B)) phi :
  Intrinsic (SysConf LMust os) phi -> Intrinsic (SysConf LFull os) phi.
Proof. intros H b Hb. exact (H b (full_conf_must os b Hb)). Qed.

End Sets.

(** ** PS14, PS19: counterexamples on [bool] *)

(** Under-approximation does not transfer safety: the model is the
    single behaviour [true], the specification allows both. *)
Theorem under_no_transfer :
  exists (S M phi : bool -> Prop), Incl M S /\ Sat M phi /\ ~ Sat S phi.
Proof.
  exists (fun _ => True), (fun b => b = true), (fun b => b = true).
  split; [intros b _; exact I|split; [intros b H; exact H|]].
  intros H. discriminate (H false I).
Qed.

Theorem conditional_not_intrinsic :
  exists (S C phi : bool -> Prop), Conditional S C phi /\ ~ Intrinsic S phi.
Proof.
  exists (fun _ => True), (fun b => b = true), (fun b => b = true).
  split; [intros b _ H; exact H|intros H; discriminate (H false I)].
Qed.

Theorem impl_not_intrinsic :
  exists (S I phi : bool -> Prop), Incl I S /\ ImplSafe I phi /\ ~ Intrinsic S phi.
Proof.
  exists (fun _ => True), (fun b => b = true), (fun b => b = true).
  split; [intros b _; exact I|split; [intros b H; exact H|intros H; discriminate (H false I)]].
Qed.

(** A SHOULD that the property needs: intrinsic at MUST+SHOULD, not at
    MUST only. *)
Definition ob_should_true : oblig bool := mkOblig 0 RSender Should (fun b => b = true).

Theorem level_not_intrinsic :
  Intrinsic (SysConf LFull [ob_should_true]) (fun b => b = true) /\
  ~ Intrinsic (SysConf LMust [ob_should_true]) (fun b => b = true).
Proof.
  split.
  - intros b H. specialize (H RSender). inversion H as [|? ? Ho _]. exact (Ho eq_refl eq_refl).
  - intros H. assert (C : SysConf LMust [ob_should_true] false).
    { intros r. constructor; [intros _ Hb; discriminate Hb|constructor]. }
    discriminate (H false C).
Qed.

(** ** Pair agreement with a reference is not transitive

    [rd_rej] (from [PSDefs]) accepts nothing, so every reader agrees with
    it whenever both accept; two readers that accept [[true]] with
    different remainders still disagree with each other. *)
Definition rd_a : mreader unit bool := fun x => match x with true :: y => MAcc tt y false | _ => MMore end.
Definition rd_b : mreader unit bool := fun x => match x with true :: _ => MAcc tt [] false | _ => MMore end.

Theorem coagree_not_transitive :
  CoAcceptUnique (@eq unit) rd_a rd_rej /\ CoAcceptUnique (@eq unit) rd_b rd_rej /\
  ~ CoAcceptUnique (@eq unit) rd_a rd_b.
Proof.
  split; [|split].
  - intros x q1 r1 c1 q2 r2 c2 _ E. discriminate E.
  - intros x q1 r1 c1 q2 r2 c2 _ E. discriminate E.
  - intros H. destruct (H [true; true] tt [true] false tt [] false eq_refl eq_refl) as [_ E].
    discriminate E.
Qed.
