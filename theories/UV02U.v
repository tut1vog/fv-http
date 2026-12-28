(** * SD-II-VI, F301 (file UV02U): V-C7's declaration derived from the
      observation in the two-hop verdicts

    [UV02T.h1q] judges hop B with [UV02.QComplete []]: an empty list of
    declared unconsumed requests, so V-C7 never reaches the two-hop
    verdicts (docs/sd-ii-vi.md section 二十, limit 3).  The list need not
    be declared: [UClose.Unconsumed o u] is a fact of the observation (the
    reader closed the connection and did not read [k]), and [uncons o] is
    the largest list it allows among the written requests.

    - [uncons_ok]: [Unconsumed o (uncons o)];
    - [uncons_max]: every declared unconsumed written request is in
      [uncons o];
    - [qcomp_mono]: completeness is monotone in the list;
    - [complete_nil_u]: hop B complete with [[]] is complete with
      [uncons]; [tcomplete_u]: every [UV02T.J21q] two-hop completeness is
      one of [J21u] (validity and conflict are the same: only hop B's
      completeness changes), so [tsafe_u]: every Safe stays Safe, and
      [tviol_u], [tgap_u_of]: no violation moves;
    - [r_unread_u]: V-C7's regression [UV02.r_unread_safe] now without a
      declaration: hop B's [sent_unread] is safe under [h1qu]. *)
From Stdlib Require Import List Arith Bool.
From FvHttp Require Import XOne XOneH1B UClose UV02 XTwo.
From FvHttp Require UV02T UCand UCand2 XOneH1Ex.
Import ListNotations.

Set Default Goal Selector "!".

Definition nmem (k : nat) (l : list nat) : bool := negb (existsb (Nat.eqb k) l).

Definition uncons (o : hobs) : list nat :=
  if brc (hq o) then filter (fun k => nmem k (rkeys (rqs (xone o)))) (wkeys (rqs (xone o))) else [].

Lemma nmem_true k l : nmem k l = true <-> ~ In k l.
Proof.
  unfold nmem. rewrite negb_true_iff. split.
  - intros E I. assert (existsb (Nat.eqb k) l = true) by (apply existsb_exists; exists k; split; [exact I|apply Nat.eqb_refl]). congruence.
  - intros N. destruct (existsb (Nat.eqb k) l) eqn:E; [|reflexivity]. exfalso. apply existsb_exists in E as (j & J & Q). apply Nat.eqb_eq in Q. subst. exact (N J).
Qed.

Theorem uncons_ok o : Unconsumed o (uncons o).
Proof.
  intros k K. unfold uncons in K. destruct (brc (hq o)) eqn:B; [|destruct K].
  apply filter_In in K as (_ & N). split; [reflexivity|]. apply nmem_true. exact N.
Qed.

Theorem uncons_max o u : Unconsumed o u -> forall k, In k u -> In k (wkeys (rqs (xone o))) -> In k (uncons o).
Proof.
  intros U k K W. destruct (U k K) as (B & N). unfold uncons. rewrite B. apply filter_In. split; [exact W|]. apply nmem_true. exact N.
Qed.

Theorem qcomp_mono u u' o : (forall k, In k u -> In k u') -> Unconsumed o u' -> QComp u o -> QComp u' o.
Proof.
  intros I U' (_ & E & M & F). split; [exact U'|split; [exact E|split; [exact M|]]].
  destruct F as (C1 & C2 & K & T & R & D & B1 & B2).
  cbn zeta in *. refine (conj C1 (conj C2 (conj _ (conj _ (conj R (conj D (conj B1 B2))))))).
  - intros k Hk. destruct (K k Hk) as [A|(N & X)]; [left; exact A|right; split; [exact N|]]. destruct X as [X|[X|X]].
    + left; exact X.
    + right; left; exact X.
    + right; right; exact (I k X).
  - intros y Y. destruct (T y Y) as [A|(k & Wk & X)]; [left; exact A|right; exists k; split; [exact Wk|]]. destruct X as [X|[X|[X|X]]].
    + left; exact X.
    + right; left; exact X.
    + right; right; left; exact X.
    + right; right; right; exact (I k X).
Qed.

Definition QCompleteU (o : hobs) : Prop := QComp (uncons o) o \/ exists k, UClose.Abandoned o k /\ QComp (uncons (settle o)) (settle o).

Theorem complete_nil_u o : QComplete [] o -> QCompleteU o.
Proof.
  intros [C|(k & A & C)].
  - left. exact (qcomp_mono [] _ o (fun _ X => match X with end) (uncons_ok o) C).
  - right. exists k. split; [exact A|exact (qcomp_mono [] _ _ (fun _ X => match X with end) (uncons_ok _) C)].
Qed.

Definition h1qu : proto hobs hv := Proto xone HWF QConflict QCompleteU.
Definition J21u := UV02T.jdq x1p h1qu p1 v1of.

Theorem tcomplete_u t : UCand.TCompleteR UV02T.J21q t -> UCand.TCompleteR J21u t.
Proof.
  intros (A & B & R). split; [exact A|split; [exact (complete_nil_u _ B)|exact R]].
Qed.

(** Validity and conflict do not read completeness: they are the same. *)
Theorem twfv_u t : UCand2.TWFV J21u t <-> UCand2.TWFV UV02T.J21q t.
Proof. reflexivity. Qed.
Theorem tconf_u t : UCand2.TConflictV J21u t <-> UCand2.TConflictV UV02T.J21q t.
Proof. reflexivity. Qed.

Definition TSafeU t := UCand2.TWFV J21u t /\ ~ UCand2.TConflictV J21u t /\ UCand.TCompleteR J21u t.
Definition TViolU t := UCand2.TWFV J21u t /\ UCand2.TConflictV J21u t.
Definition TGapU t := UCand2.TWFV J21u t /\ ~ UCand2.TConflictV J21u t /\ ~ UCand.TCompleteR J21u t.

Theorem tsafe_u t : UV02T.TSafeQ t -> TSafeU t.
Proof. intros (W & N & C). split; [exact W|split; [exact N|exact (tcomplete_u _ C)]]. Qed.
Theorem tviol_u t : TViolU t <-> UV02T.TViolQ t.
Proof. reflexivity. Qed.
Theorem tgap_u_of t : TGapU t -> UV02T.TGapQ t.
Proof. intros (W & N & C). split; [exact W|split; [exact N|intros C'; exact (C (tcomplete_u _ C'))]]. Qed.

(** V-C7's regression without a declaration. *)
Theorem r_unread_u : JSafe h1qu UClose.sent_unread.
Proof.
  destruct UClose.sent_unread_safeU as (_ & _ & S). destruct (safeU_Q _ _ S) as (W & N & _).
  destruct S as (_ & _ & U & E & M & F).
  split; [exact W|split; [exact N|left]].
  refine (qcomp_mono [0] _ _ _ (uncons_ok _) (conj U (conj E (conj M (finishedU_Q _ _ F))))).
  intros k [<-|[]]. vm_compute. left. reflexivity.
Qed.

(** Under [UV02T.h1q] the same hop is not safe: the gain is V-C7's. *)
Theorem r_unread_q : ~ JSafe UV02T.h1q UClose.sent_unread.
Proof. destruct r_unread_safe as (_ & _ & N). exact N. Qed.
