(** * PS-II-C (PS31–PS38): realizable behaviours, restricted observation,
      and when a model has enough information for a specification claim

    Protocol Security branch, phase PS-II-C ([docs/ps-v4.md]).  Generic:
    nothing here is about HTTP.  PS-II-B ([PSAdequacy]) quantified over
    every full behaviour [u : U]; a full behaviour that can be written
    down need not be one a protocol execution can produce.  Here a set
    [W] of realizable full behaviours restricts every notion.

    PF already has the unrestricted notions and they are reused, not
    redefined: [PFTransfer.ObsEq], [Observable], [observable_factors],
    [not_observable_no_factor] (a property is a pull-back iff it is
    constant on observation classes, over all traces) and
    [PFExpress.Expresses], [Expressible] (exact expression on the allowed
    traces of a [PFTrace.Sys]).  A realizable set is the [Sys]
    [sys_of U W]; the observation is [pi] into the free system on [B].

    - PS31 [rsys]: the realizable full behaviours as a PF system.
    - PS32 [Img], [ObsEqW]: the observation restricted to [W]: its image,
      and observation equivalence between realizable behaviours only.
    - PS33 [BoxW], [DiaW]: necessity and possibility images quantifying
      only over realizable behaviours; [box_free_w], [dia_w_free]: they
      sit between the free images of [PSAdequacy].
    - PS34 [ConstW], [expressible_iff]: a specification property is
      exactly expressible on the carrier for the realizable behaviours
      ([PFExpress.Expressible] on [rsys]) iff it is constant on every
      realizable observation class.  [free_const_observable]: with every
      behaviour realizable this is PF's [Observable].
      [unrepw_iff_split], [unrepw_not_expressible]: the negative side,
      constructively.
    - PS35 [box_vacuous], [dia_empty], [box_dia_img]: an observation with
      no realizable full behaviour makes [BoxW] vacuously true and
      [DiaW] false; on the image [BoxW] implies [DiaW].  [BoxNE] is
      [BoxW] with the vacuous case removed.  PS-F10: the three cases
      [BoxW], [~ DiaW], [Split] are pairwise exclusive on the image;
      that they are exhaustive needs decidability hypotheses
      ([trichotomy_dec]).
    - PS36 [Finer]: one observation tells apart at least the realizable
      behaviours another does; a preorder ([finer_refl], [finer_trans]);
      implied by factoring ([factor_finer]).
    - PS37: representability moves to finer observations and to smaller
      realizable sets ([const_finer], [const_restrict]);
      unrepresentability moves the other way ([unrepw_coarser],
      [unrepw_enlarge]); neither converse holds ([coarser_loses],
      [restrict_gains]).
    - PS38: guarantees.  A carrier property [phi] holds of every
      realizable conforming behaviour iff it holds on [DiaW]
      ([dia_guarantee]); a witness on [BoxW] inside the image is a
      realizable violation ([box_witness]); shrinking [W] keeps
      guarantees and can lose witnesses ([guarantee_restrict],
      [witness_restrict_lost]).
    - PS-F07 [AdmRobust]: robustness to SHOULD exceptions relative to an
      explicit admissibility predicate on reason predicates; it lies
      between MUST and MUST+SHOULD ([must_adm_robust],
      [adm_robust_full]) and reaches MUST exactly when the always-true
      reason is admissible ([adm_robust_must]). *)

From Stdlib Require Import List Bool.
From FvHttp Require Import PFTrace PFTransfer PFExpress PSConform PSAdequacy.
Import ListNotations.

(** ** PS31, PS32 *)

Section Realize.
Context {U B : Type}.

Definition rsys (W : U -> Prop) : Sys := sys_of U W.
Definition osys : Sys := sys_of B (fun _ => True).

Variables (W : U -> Prop) (pi : U -> B).

Definition Img (b : B) : Prop := exists u, W u /\ pi u = b.
Definition ObsEqW (u v : U) : Prop := W u /\ W v /\ pi u = pi v.

Lemma obseqw_sym u v : ObsEqW u v -> ObsEqW v u.
Proof. intros (Hu & Hv & E). repeat split; auto. Qed.

Lemma obseqw_trans u v w : ObsEqW u v -> ObsEqW v w -> ObsEqW u w.
Proof. intros (Hu & _ & E1) (_ & Hw & E2). repeat split; auto. congruence. Qed.

Lemma obseqw_obseq u v : ObsEqW u v -> ObsEq (R := rsys W) (M := osys) pi u v.
Proof. intros (_ & _ & E). exact E. Qed.

(** ** PS33 *)

Definition BoxW (S : U -> Prop) (b : B) : Prop := forall u, W u -> pi u = b -> S u.
Definition DiaW (S : U -> Prop) (b : B) : Prop := exists u, W u /\ pi u = b /\ S u.

Lemma boxw_below S u : W u -> BoxW S (pi u) -> S u.
Proof. intros Hu H. exact (H u Hu eq_refl). Qed.

Lemma diaw_above S u : W u -> S u -> DiaW S (pi u).
Proof. intros Hu Hs. exists u. auto. Qed.

Theorem box_free_w S b : Box pi S b -> BoxW S b.
Proof. intros H u _ E. exact (H u E). Qed.

Theorem dia_w_free S b : DiaW S b -> Dia pi S b.
Proof. intros (u & _ & E & H). exists u. auto. Qed.

(** ** PS34 *)

Definition ConstW (S : U -> Prop) : Prop :=
  forall u v, W u -> W v -> pi u = pi v -> (S u <-> S v).

Definition UnrepW (S : U -> Prop) : Prop :=
  exists u v, W u /\ W v /\ pi u = pi v /\ S u /\ ~ S v.

Definition Split (S : U -> Prop) (b : B) : Prop := DiaW S b /\ DiaW (fun u => ~ S u) b.

Theorem expressible_iff (S : U -> Prop) :
  Expressible (R := rsys W) (M := osys) pi S <-> ConstW S.
Proof.
  split.
  - intros (F & He) u v Hu Hv E. rewrite (He u Hu), (He v Hv). cbn. rewrite E. reflexivity.
  - intros Hc. exists (DiaW S). intros u Hu. split.
    + intros Hs. exists u. auto.
    + intros (v & Hv & E & Hs). exact (proj1 (Hc v u Hv Hu E) Hs).
Qed.

(** Under [ConstW], the two images agree on realizable observations and
    either one expresses [S]. *)
Theorem const_box_dia S b : ConstW S -> Img b -> (BoxW S b <-> DiaW S b).
Proof.
  intros Hc (u & Hu & <-). split.
  - intros H. exists u. split; [exact Hu|split; [reflexivity|exact (H u Hu eq_refl)]].
  - intros (v & Hv & E & Hs) w Hw E'. apply (proj1 (Hc v w Hv Hw (eq_trans E (eq_sym E')))). exact Hs.
Qed.

Theorem const_box_expresses S : ConstW S -> Expresses (R := rsys W) (M := osys) pi S (BoxW S).
Proof.
  intros Hc u Hu. split.
  - intros Hs v Hv E. exact (proj1 (Hc u v Hu Hv (eq_sym E)) Hs).
  - intros H. exact (H u Hu eq_refl).
Qed.

Theorem unrepw_iff_split S : UnrepW S <-> exists b, Split S b.
Proof.
  split.
  - intros (u & v & Hu & Hv & E & Hs & Hn). exists (pi u). split.
    + exists u. auto.
    + exists v. auto.
  - intros (b & (u & Hu & Eu & Hs) & (v & Hv & Ev & Hn)). exists u, v. repeat split; auto. congruence.
Qed.

Theorem unrepw_not_const S : UnrepW S -> ~ ConstW S.
Proof. intros (u & v & Hu & Hv & E & Hs & Hn) Hc. exact (Hn (proj1 (Hc u v Hu Hv E) Hs)). Qed.

Theorem unrepw_not_expressible S : UnrepW S -> ~ Expressible (R := rsys W) (M := osys) pi S.
Proof. intros H He. apply (unrepw_not_const S H). apply expressible_iff, He. Qed.

(** ** PS35: empty observation classes *)

Theorem box_vacuous S b : ~ Img b -> BoxW S b.
Proof. intros H u Hu E. exfalso. apply H. exists u. auto. Qed.

Theorem dia_empty S b : ~ Img b -> ~ DiaW S b.
Proof. intros H (u & Hu & E & _). apply H. exists u. auto. Qed.

Theorem box_dia_img S b : Img b -> BoxW S b -> DiaW S b.
Proof. intros (u & Hu & E) H. exists u. split; [exact Hu|split; [exact E|exact (H u Hu E)]]. Qed.

(** [BoxW] with the vacuous case excluded. *)
Definition BoxNE (S : U -> Prop) (b : B) : Prop := Img b /\ BoxW S b.

Theorem boxne_dia S b : BoxNE S b -> DiaW S b.
Proof. intros [Hi Hb]. exact (box_dia_img S b Hi Hb). Qed.

Theorem box_not_dia_empty S b : BoxW S b -> ~ DiaW S b -> ~ Img b.
Proof. intros Hb Hd Hi. exact (Hd (box_dia_img S b Hi Hb)). Qed.

(** PS-F10: the three cases on a realizable observation -- [BoxW]
    (decided true), [~ DiaW] (decided false), [Split] (undecided) -- are
    pairwise exclusive there ([box_split_excl], [notdia_split_excl],
    [box_notdia_excl]).  That they cover every case is not provable
    constructively in general: [~ BoxW S b] does not give a realizable
    counterexample.  [trichotomy_dec] proves it from explicit
    decidability hypotheses; no global axiom is used. *)
Theorem box_split_excl S b : BoxW S b -> ~ Split S b.
Proof. intros Hb [_ (u & Hu & E & Hn)]. exact (Hn (Hb u Hu E)). Qed.

Theorem notdia_split_excl S b : ~ DiaW S b -> ~ Split S b.
Proof. intros Hn [Hd _]. exact (Hn Hd). Qed.

Theorem box_notdia_excl S b : Img b -> BoxW S b -> ~ ~ DiaW S b.
Proof. intros Hi Hb Hn. exact (Hn (box_dia_img S b Hi Hb)). Qed.

Theorem trichotomy_dec S b :
  (forall u, W u -> pi u = b -> S u \/ ~ S u) ->
  (DiaW S b \/ ~ DiaW S b) ->
  (DiaW (fun u => ~ S u) b \/ ~ DiaW (fun u => ~ S u) b) ->
  BoxW S b \/ ~ DiaW S b \/ Split S b.
Proof.
  intros Hs [Hd|Hd] [Hn|Hn].
  - right. right. split; assumption.
  - left. intros u Hu E. destruct (Hs u Hu E) as [h|h]; [exact h|].
    exfalso. apply Hn. exists u. auto.
  - right. left. exact Hd.
  - right. left. exact Hd.
Qed.

(** ** PS38: guarantees and witnesses *)

Theorem dia_guarantee (S : U -> Prop) (phi : B -> Prop) :
  (forall b, DiaW S b -> phi b) <-> (forall u, W u -> S u -> phi (pi u)).
Proof.
  split.
  - intros H u Hu Hs. apply H. exists u. auto.
  - intros H b (u & Hu & <- & Hs). exact (H u Hu Hs).
Qed.

Theorem box_witness (S : U -> Prop) (phi : B -> Prop) b :
  Img b -> BoxW S b -> ~ phi b -> exists u, W u /\ S u /\ ~ phi (pi u).
Proof.
  intros (u & Hu & <-) Hb Hp. exists u. split; [exact Hu|split; [exact (Hb u Hu eq_refl)|exact Hp]].
Qed.

End Realize.

Arguments rsys {U} W. Arguments osys {B}.

(** ** PS36: observation refinement *)

Section Refine.
Context {U B1 B2 : Type} (W : U -> Prop).

(** [p2] is finer than [p1] on [W]: it separates at least the realizable
    behaviours [p1] separates. *)
Definition Finer (p2 : U -> B2) (p1 : U -> B1) : Prop :=
  forall u v, W u -> W v -> p2 u = p2 v -> p1 u = p1 v.

Theorem factor_finer (p2 : U -> B2) (p1 : U -> B1) (f : B2 -> B1) :
  (forall u, W u -> p1 u = f (p2 u)) -> Finer p2 p1.
Proof. intros H u v Hu Hv E. rewrite (H u Hu), (H v Hv), E. reflexivity. Qed.

(** ** PS37: what moves when the observation changes *)

Theorem const_finer (p2 : U -> B2) (p1 : U -> B1) S :
  Finer p2 p1 -> ConstW W p1 S -> ConstW W p2 S.
Proof. intros Hf Hc u v Hu Hv E. exact (Hc u v Hu Hv (Hf u v Hu Hv E)). Qed.

Theorem unrepw_coarser (p2 : U -> B2) (p1 : U -> B1) S :
  Finer p2 p1 -> UnrepW W p2 S -> UnrepW W p1 S.
Proof.
  intros Hf (u & v & Hu & Hv & E & Hs & Hn). exists u, v. repeat split; auto.
Qed.

End Refine.

Theorem finer_refl {U B} (W : U -> Prop) (p : U -> B) : Finer W p p.
Proof. intros u v _ _ E. exact E. Qed.

Theorem finer_trans {U B1 B2 B3} (W : U -> Prop) (p3 : U -> B3) (p2 : U -> B2) (p1 : U -> B1) :
  Finer W p3 p2 -> Finer W p2 p1 -> Finer W p3 p1.
Proof. intros H32 H21 u v Hu Hv E. exact (H21 u v Hu Hv (H32 u v Hu Hv E)). Qed.

(** ... and when the realizable set changes. *)
Section Restrict.
Context {U B : Type} (pi : U -> B).

Theorem const_restrict (W W' : U -> Prop) S :
  Incl W' W -> ConstW W pi S -> ConstW W' pi S.
Proof. intros Hi Hc u v Hu Hv E. exact (Hc u v (Hi u Hu) (Hi v Hv) E). Qed.

Theorem unrepw_enlarge (W W' : U -> Prop) S :
  Incl W' W -> UnrepW W' pi S -> UnrepW W pi S.
Proof. intros Hi (u & v & Hu & Hv & E & Hs & Hn). exists u, v. repeat split; auto. Qed.

(** The free images are the case [W = True]. *)
Theorem free_box_iff S b : BoxW (fun _ => True) pi S b <-> Box pi S b.
Proof. split; [intros H u E; exact (H u I E)|intros H u _ E; exact (H u E)]. Qed.

Theorem free_const_observable S :
  ConstW (fun _ => True) pi S <-> Observable (R := rsys (fun _ => True)) (M := osys) pi S.
Proof.
  split.
  - intros Hc u v E Hs. exact (proj1 (Hc u v I I E) Hs).
  - intros Ho u v _ _ E. split; [exact (Ho u v E)|exact (Ho v u (eq_sym E))].
Qed.

Theorem free_unrep_iff S : UnrepW (fun _ => True) pi S <-> Unrep pi S.
Proof.
  split.
  - intros (u & v & _ & _ & E & Hs & Hn). exists u, v. auto.
  - intros (u & v & E & Hs & Hn). exists u, v. repeat split; auto.
Qed.

(** Shrinking the realizable set: [BoxW] grows, [DiaW] shrinks;
    guarantees are kept, witnesses can be lost. *)
Theorem box_restrict (W W' : U -> Prop) S b : Incl W' W -> BoxW W pi S b -> BoxW W' pi S b.
Proof. intros Hi H u Hu E. exact (H u (Hi u Hu) E). Qed.

Theorem dia_restrict (W W' : U -> Prop) S b : Incl W' W -> DiaW W' pi S b -> DiaW W pi S b.
Proof. intros Hi (u & Hu & E & Hs). exists u. auto. Qed.

Theorem guarantee_restrict (W W' : U -> Prop) S (phi : B -> Prop) :
  Incl W' W -> (forall u, W u -> S u -> phi (pi u)) -> (forall u, W' u -> S u -> phi (pi u)).
Proof. intros Hi H u Hu Hs. exact (H u (Hi u Hu) Hs). Qed.

End Restrict.

(** ** PS37, PS38: the converses fail (on [bool * bool], first coordinate
    observed, property "second coordinate is true") *)

Definition snd_true (u : bool * bool) : Prop := snd u = true.

Theorem coarser_loses :
  exists (W : bool * bool -> Prop) (p2 : bool * bool -> bool * bool) (p1 : bool * bool -> bool) S,
    Finer W p2 p1 /\ ConstW W p2 S /\ UnrepW W p1 S.
Proof.
  exists (fun _ => True), (fun u => u), fst, snd_true. split; [|split].
  - intros u v _ _ E. rewrite E. reflexivity.
  - intros u v _ _ E. rewrite E. reflexivity.
  - exists (true, true), (true, false). unfold snd_true. cbn. repeat split; discriminate.
Qed.

Theorem restrict_gains :
  exists (W W' : bool * bool -> Prop) S,
    Incl W' W /\ UnrepW W fst S /\ ConstW W' fst S.
Proof.
  exists (fun _ => True), (fun u => snd u = true), snd_true. split; [|split].
  - intros u _. exact I.
  - exists (true, true), (true, false). unfold snd_true. cbn. repeat split; discriminate.
  - intros u v Hu Hv _. unfold snd_true. split; intros _; assumption.
Qed.

Theorem witness_restrict_lost :
  exists (W W' : bool * bool -> Prop) S (phi : bool -> Prop),
    Incl W' W /\ (exists u, W u /\ S u /\ ~ phi (fst u)) /\
    (forall u, W' u -> S u -> phi (fst u)).
Proof.
  exists (fun _ => True), (fun u => fst u = true), (fun _ => True), (fun b => b = true).
  split; [intros u _; exact I|split].
  - exists (false, false). cbn. repeat split. discriminate.
  - intros u Hu _. exact Hu.
Qed.

(** ** PS-F07: admissible reasons for departing from a SHOULD *)

Section Adm.
Context {B : Type}.

(** [Adm J]: [J] is accepted as a reading of "valid reasons".  Which
    reasons are valid is not in the RFC; [Adm] makes the choice an
    explicit assumption. *)
Definition AdmRobust (Adm : (oblig B -> B -> Prop) -> Prop) (os : list (oblig B)) (phi : B -> Prop) : Prop :=
  forall J, Adm J -> Intrinsic (SysConfJ J os) phi.

Theorem must_adm_robust Adm os phi :
  Intrinsic (SysConf LMust os) phi -> AdmRobust Adm os phi.
Proof. intros H J _. apply (proj2 (should_robust_iff_must os phi)) with (J := J). exact H. Qed.

Theorem adm_robust_full Adm os phi :
  (exists J, Adm J) -> AdmRobust Adm os phi -> Intrinsic (SysConf LFull os) phi.
Proof.
  intros (J & HJ) H b Hb. apply (H J HJ). exact (proj1 (sysconfj_between J os) b Hb).
Qed.

Theorem adm_robust_must Adm os phi :
  Adm (fun _ _ => True) -> (AdmRobust Adm os phi <-> Intrinsic (SysConf LMust os) phi).
Proof.
  intros HT. split; [|apply must_adm_robust].
  intros H b Hb. apply (H _ HT). apply sysconfj_all, Hb.
Qed.

(** With no admissible reason other than none at all, robustness is the
    MUST+SHOULD guarantee. *)
Theorem adm_none_full os phi :
  AdmRobust (fun J => forall o b, ~ J o b) os phi <-> Intrinsic (SysConf LFull os) phi.
Proof.
  split.
  - apply adm_robust_full. exists (fun _ _ => False). intros o b H. exact H.
  - intros H J HJ b Hb. apply H. apply sysconfj_none. unfold SysConfJ in *.
    rewrite Forall_forall in *. intros o Ho. destruct (Hb o Ho) as [Hm Hs]. split; [exact Hm|].
    intros E. destruct (Hs E) as [h|h]; [left; exact h|exfalso; exact (HJ o b h)].
Qed.

End Adm.
