(** * PS-II-B (PS21–PS25): how faithfully a formal obligation states an
      RFC requirement, and which results survive the translation

    Protocol Security branch, phase PS-II-B ([docs/ps-v3.md]).  Generic:
    nothing here is about HTTP.  [PSH1Adequacy] applies it to the
    obligations PS-II-A wrote for Expect/100-continue (#82, #100) and to
    the RFC relation [Spec.Allowed].

    - PS21, PS22 [nreq], [NHolds]: an RFC requirement as the text states
      it -- a trigger (when it applies), exceptions and exemptions (when
      it is suspended), and a fulfilment condition.  Dropping the
      trigger or the exceptions gives a stronger obligation
      ([drop_trig_stronger], [drop_exc_stronger]); strictly stronger as
      soon as one behaviour is outside the trigger, or excepted, and
      does not fulfil ([drop_trig_strict], [drop_exc_strict]).
    - PS23 [SysConfJ]: BCP 14 lets a SHOULD be ignored for "valid
      reasons in particular circumstances" that the RFC does not list.
      With those reasons as an unknown predicate [J], conformance lies
      between two readings: no valid reason ever, which is PS-II-A's
      [SysConf LFull] ([sysconfj_none]), and a valid reason always, which
      is [SysConf LMust] ([sysconfj_all]).  A guarantee that holds
      for every unconstrained reason predicate [J] is exactly a
      MUST-level guarantee ([should_robust_iff_must]).  [J] ranges over
      all predicates, the always-true one included, so this is not a
      statement about the reasons RFC 2119 would accept as valid; that
      needs an explicit admissibility assumption
      ([PSRealize.AdmRobust]).  So the gap between [LFull] and [LMust]
      bounds the RFC's SHOULD semantics; it is not that semantics.
    - PS24 [tstatus], [TRel], [Unrep]: a formal predicate [F] on a
      carrier [B] against a requirement [S] on richer behaviours [U],
      seen through [pi : U -> B].  Four inclusion statuses (exact,
      strengthened, weakened, incomparable), pairwise exclusive
      ([trel_unique]) and exhaustive once the two inclusions are decided
      ([trel_cases]).  UNREPRESENTABLE is a property of [S] and [pi]:
      two behaviours with the same image differ on [S].  Then no [F] is
      exact ([unrep_no_exact]); defaulting to true weakens and defaulting
      to false strengthens ([unrep_true_weak], [unrep_false_strong]);
      the necessity image [Box] is the greatest strengthened
      translation and the possibility image [Dia] the least weakened
      one ([box_greatest], [dia_least]), and both are strict.
    - PS25: which results move.  Safety: exact both ways
      ([exact_transfer]), weakened from F to S ([weak_transfer]),
      strengthened and incomparable not in general
      ([strong_no_transfer], [incomp_no_transfer]); a strengthened
      translation transfers exactly when the property holds on the gap
      ([strong_gap_transfer]).  Witnesses go the other way: a witness in
      a strengthened or exact [F] is a witness in [S]
      ([strong_witness_transfer]), one in a weakened [F] need not be
      ([weak_witness_no_transfer]).  [sysconf_mono]: per-obligation
      strengthening strengthens the conformance set. *)

From Stdlib Require Import List Bool.
From FvHttp Require Import PSConform.
Import ListNotations.

(** ** PS21, PS22: trigger, exceptions, fulfilment *)

Section Nreq.
Context {B : Type}.

Record nreq := mkNreq {
  nr_trig : B -> Prop;   (** when the requirement applies *)
  nr_exc : B -> Prop;    (** exceptions and exemptions the text grants *)
  nr_ful : B -> Prop }.  (** what fulfils it *)

Definition NHolds (n : nreq) (b : B) : Prop := nr_trig n b -> ~ nr_exc n b -> nr_ful n b.

Definition drop_trig (n : nreq) : nreq := mkNreq (fun _ => True) (nr_exc n) (nr_ful n).
Definition drop_exc (n : nreq) : nreq := mkNreq (nr_trig n) (fun _ => False) (nr_ful n).

Lemma untriggered_vacuous n b : ~ nr_trig n b -> NHolds n b.
Proof. intros H T. contradiction. Qed.

Lemma excepted_vacuous n b : nr_exc n b -> NHolds n b.
Proof. intros H _ N. contradiction. Qed.

Lemma bare_iff n b : NHolds (drop_exc (drop_trig n)) b <-> nr_ful n b.
Proof. split; [intros H; exact (H I (fun f => f))|intros H _ _; exact H]. Qed.

Theorem drop_trig_stronger n : Incl (NHolds (drop_trig n)) (NHolds n).
Proof. intros b H _ N. exact (H I N). Qed.

Theorem drop_exc_stronger n : Incl (NHolds (drop_exc n)) (NHolds n).
Proof. intros b H T _. exact (H T (fun f => f)). Qed.

Theorem drop_trig_strict n b :
  ~ nr_trig n b -> ~ nr_exc n b -> ~ nr_ful n b -> NHolds n b /\ ~ NHolds (drop_trig n) b.
Proof. intros T E F. split; [apply untriggered_vacuous, T|intros H; exact (F (H I E))]. Qed.

Theorem drop_exc_strict n b :
  nr_trig n b -> nr_exc n b -> ~ nr_ful n b -> NHolds n b /\ ~ NHolds (drop_exc n) b.
Proof. intros T E F. split; [apply excepted_vacuous, E|intros H; exact (F (H T (fun f => f)))]. Qed.

End Nreq.
Arguments nreq : clear implicits.

(** ** PS23: what a SHOULD means *)

Section Should.
Context {B : Type}.

(** [J o b]: behaviour [b] has a valid reason, in the sense of BCP 14,
    to depart from the SHOULD [o].  The RFC does not list these reasons,
    so [J] is a parameter. *)
Definition SysConfJ (J : oblig B -> B -> Prop) (os : list (oblig B)) (b : B) : Prop :=
  Forall (fun o => (ob_strength o = Must -> ob_holds o b) /\
                   (ob_strength o = Should -> ob_holds o b \/ J o b)) os.

Lemma sysconfj_none os b : SysConfJ (fun _ _ => False) os b <-> SysConf LFull os b.
Proof.
  rewrite sysconf_iff. unfold SysConfJ. split; intros H; rewrite Forall_forall in *; intros o Ho.
  - destruct (H o Ho) as [Hm Hs]. destruct (ob_strength o); try discriminate.
    + intros _. apply Hm. reflexivity.
    + intros _. destruct (Hs eq_refl) as [h|[]]. exact h.
  - specialize (H o Ho). split.
    + intros E. apply H. rewrite E. reflexivity.
    + intros E. left. apply H. rewrite E. reflexivity.
Qed.

Lemma sysconfj_all os b : SysConfJ (fun _ _ => True) os b <-> SysConf LMust os b.
Proof.
  rewrite sysconf_iff. unfold SysConfJ. split; intros H; rewrite Forall_forall in *; intros o Ho.
  - destruct (H o Ho) as [Hm _]. destruct (ob_strength o); try discriminate.
    intros _. apply Hm. reflexivity.
  - specialize (H o Ho). split.
    + intros E. apply H. rewrite E. reflexivity.
    + intros _. right. exact I.
Qed.

(** Every reading of the valid reasons lies between the two. *)
Theorem sysconfj_between J os :
  Incl (SysConf LFull os) (SysConfJ J os) /\ Incl (SysConfJ J os) (SysConf LMust os).
Proof.
  split; intros b H.
  - apply sysconfj_none in H. unfold SysConfJ in *. rewrite Forall_forall in *.
    intros o Ho. destruct (H o Ho) as [Hm Hs]. split; [exact Hm|].
    intros E. destruct (Hs E) as [h|[]]. left. exact h.
  - apply sysconfj_all. unfold SysConfJ in *. rewrite Forall_forall in *.
    intros o Ho. destruct (H o Ho) as [Hm _]. split; [exact Hm|intros _; right; exact I].
Qed.

(** A guarantee robust to every unconstrained reason predicate is
    exactly a MUST-level guarantee.  Not every such [J] is a valid
    reason in the sense of RFC 2119 (PS-F07). *)
Theorem should_robust_iff_must os phi :
  (forall J, Intrinsic (SysConfJ J os) phi) <-> Intrinsic (SysConf LMust os) phi.
Proof.
  split.
  - intros H b Hb. apply (H (fun _ _ => True)). apply sysconfj_all, Hb.
  - intros H J b Hb. apply H. exact (proj2 (sysconfj_between J os) b Hb).
Qed.

(** And one that holds with no valid reasons is the [LFull] guarantee:
    reading a SHOULD as binding is the contract reading. *)
Theorem should_contract_iff_full os phi :
  Intrinsic (SysConfJ (fun _ _ => False) os) phi <-> Intrinsic (SysConf LFull os) phi.
Proof.
  split; intros H b Hb; apply H; apply sysconfj_none; exact Hb.
Qed.

End Should.

(** ** PS24: the translation relation *)

Inductive tstatus := TExact | TStrong | TWeak | TIncomp.

Section Trans.
Context {U B : Type} (pi : U -> B).

Definition lift (F : B -> Prop) : U -> Prop := fun u => F (pi u).

(** [S] is the requirement on the richer behaviours, [F] its formal
    statement on the carrier. *)
Definition TRel (S : U -> Prop) (F : B -> Prop) (t : tstatus) : Prop :=
  match t with
  | TExact => Incl (lift F) S /\ Incl S (lift F)
  | TStrong => Incl (lift F) S /\ ~ Incl S (lift F)
  | TWeak => Incl S (lift F) /\ ~ Incl (lift F) S
  | TIncomp => ~ Incl (lift F) S /\ ~ Incl S (lift F)
  end.

Theorem trel_unique S F t1 t2 : TRel S F t1 -> TRel S F t2 -> t1 = t2.
Proof. destruct t1, t2; cbn; intuition. Qed.

Theorem trel_cases S F :
  (Incl (lift F) S \/ ~ Incl (lift F) S) -> (Incl S (lift F) \/ ~ Incl S (lift F)) ->
  exists t, TRel S F t.
Proof.
  intros [H1|H1] [H2|H2]; [exists TExact|exists TStrong|exists TWeak|exists TIncomp]; cbn; auto.
Qed.

(** UNREPRESENTABLE: the carrier forgets something [S] depends on. *)
Definition Unrep (S : U -> Prop) : Prop :=
  exists u1 u2, pi u1 = pi u2 /\ S u1 /\ ~ S u2.

Theorem unrep_no_exact S : Unrep S -> forall F, ~ TRel S F TExact.
Proof.
  intros (u1 & u2 & E & H1 & H2) F [Hfs Hsf]. apply H2, Hfs. unfold lift. rewrite <- E. exact (Hsf u1 H1).
Qed.

Theorem unrep_true_weak S : Unrep S -> TRel S (fun _ => True) TWeak.
Proof.
  intros (u1 & u2 & _ & _ & H2). split; [intros u _; exact I|intros H; exact (H2 (H u2 I))].
Qed.

Theorem unrep_false_strong S : Unrep S -> TRel S (fun _ => False) TStrong.
Proof.
  intros (u1 & u2 & _ & H1 & _). split; [intros u []|intros H; exact (H u1 H1)].
Qed.

(** The necessity and possibility images. *)
Definition Box (S : U -> Prop) : B -> Prop := fun b => forall u, pi u = b -> S u.
Definition Dia (S : U -> Prop) : B -> Prop := fun b => exists u, pi u = b /\ S u.

Lemma box_below S : Incl (lift (Box S)) S.
Proof. intros u H. exact (H u eq_refl). Qed.

Lemma dia_above S : Incl S (lift (Dia S)).
Proof. intros u H. exists u. split; [reflexivity|exact H]. Qed.

Theorem box_greatest S F : Incl (lift F) S -> Incl F (Box S).
Proof. intros H b Hb u <-. exact (H u Hb). Qed.

Theorem dia_least S F : Incl S (lift F) -> Incl (Dia S) F.
Proof. intros H b (u & <- & Hu). exact (H u Hu). Qed.

Theorem unrep_box_strong S : Unrep S -> TRel S (Box S) TStrong.
Proof.
  intros Hu. split; [apply box_below|]. intros H. apply (unrep_no_exact S Hu (Box S)).
  split; [apply box_below|exact H].
Qed.

Theorem unrep_dia_weak S : Unrep S -> TRel S (Dia S) TWeak.
Proof.
  intros Hu. split; [apply dia_above|]. intros H. apply (unrep_no_exact S Hu (Dia S)).
  split; [exact H|apply dia_above].
Qed.

(** Where [S] does not depend on what the carrier forgets, its
    necessity image is exact. *)
Theorem rep_box_exact S :
  (forall u1 u2, pi u1 = pi u2 -> S u1 -> S u2) -> TRel S (Box S) TExact.
Proof.
  intros H. split; [apply box_below|]. intros u Hu u' E. exact (H u u' (eq_sym E) Hu).
Qed.

(** ** PS25: which results survive *)

Theorem exact_transfer S F phi :
  TRel S F TExact -> (Sat (lift F) phi <-> Sat S phi).
Proof.
  intros [H1 H2]. split; intros H; [exact (model_transfer _ _ _ H2 H)|exact (model_transfer _ _ _ H1 H)].
Qed.

Theorem weak_transfer S F phi : TRel S F TWeak -> Sat (lift F) phi -> Sat S phi.
Proof. intros [H _]. apply model_transfer, H. Qed.

(** A strengthened translation transfers exactly when the property
    also holds on the behaviours it drops. *)
Theorem strong_gap_transfer S F phi :
  Incl (lift F) S -> Sat (lift F) phi -> (forall u, S u -> lift F u \/ phi u) -> Sat S phi.
Proof. intros _ H G u Hu. destruct (G u Hu) as [h|h]; [exact (H u h)|exact h]. Qed.

Theorem strong_witness_transfer S F phi u :
  Incl (lift F) S -> lift F u -> ~ phi u -> ~ Sat S phi.
Proof. intros H Hf Hp Hs. exact (Hp (Hs u (H u Hf))). Qed.

End Trans.

(** Counterexamples, on [bool] with the identity as projection. *)
Theorem strong_no_transfer :
  exists (S F phi : bool -> Prop),
    TRel (fun b => b) S F TStrong /\ Sat (lift (fun b => b) F) phi /\ ~ Sat S phi.
Proof.
  exists (fun _ => True), (fun b => b = true), (fun b => b = true). split; [split|split].
  - intros b _. exact I.
  - intros H. discriminate (H false I).
  - intros b H. exact H.
  - intros H. discriminate (H false I).
Qed.

Theorem incomp_no_transfer :
  exists (S F phi : bool -> Prop),
    TRel (fun b => b) S F TIncomp /\ Sat (lift (fun b => b) F) phi /\ ~ Sat S phi.
Proof.
  exists (fun b => b = false), (fun b => b = true), (fun b => b = true). split; [split|split].
  - intros H. discriminate (H true eq_refl).
  - intros H. discriminate (H false eq_refl).
  - intros b H. exact H.
  - intros H. discriminate (H false eq_refl).
Qed.

Theorem weak_witness_no_transfer :
  exists (S F phi : bool -> Prop) (b : bool),
    TRel (fun b => b) S F TWeak /\ lift (fun b => b) F b /\ ~ phi b /\ Sat S phi.
Proof.
  exists (fun b => b = true), (fun _ => True), (fun b => b = true), false. split; [split|split; [exact I|split]].
  - intros b _. exact I.
  - intros H. discriminate (H false I).
  - discriminate.
  - intros b H. exact H.
Qed.

(** Strengthening each obligation, role and strength kept, strengthens
    the conformance set at every level. *)
Theorem sysconf_mono {B : Type} l (fs ss : list (oblig B)) :
  Forall2 (fun f s => ob_role f = ob_role s /\ ob_strength f = ob_strength s /\
                      Incl (ob_holds f) (ob_holds s)) fs ss ->
  Incl (SysConf l fs) (SysConf l ss).
Proof.
  intros H b Hb. apply sysconf_iff. apply sysconf_iff in Hb. induction H as [|f s fs ss Hfs _ IH].
  - constructor.
  - inversion Hb as [|? ? Hf Hr]; subst. destruct Hfs as (_ & Es & Hi).
    constructor; [intros Hbd; apply Hi, Hf; rewrite Es; exact Hbd|exact (IH Hr)].
Qed.
