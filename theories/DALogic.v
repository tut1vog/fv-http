(** * DA11-DA12 (file DALogic): the premise hierarchy closed, and the constructive boundary

    DA11.  [cover_maxat_dec]: with decidable equality of start points,
    [PairCover] gives [MaxAt] on any finite send list, so the two are
    equivalent ([cover_iff_maxat]) and [DAuth], [DUnit] need the same
    premise.  [cover_maxat_nn]: without decidability [PairCover] still
    gives [MaxAt] under a double negation; the step that needs
    decidability is the case split "this send starts here or not" over
    the finite list.  Start points of HTTP/1.1 hops are numbers, so there
    the two coincide ([h1_cover_iff_maxat]).

    DA12.  SD v1.0 has a positive safety property [NoBV H := HopSI H /\
    Exclusive (hr H)] and a violation property [BoundaryViolation H :=
    ~ HopSI H \/ ~ Exclusive (hr H)].  Constructively:
    - [bv_not_nobv]: a violation refutes safety;
    - [nobv_nn]: the converse holds under a double negation;
    - [not_nobv_bv]: the converse holds as soon as [HopSI H] is decidable;
    - [h1_si_dec], [h1_bv_iff]: on well-formed HTTP/1.1 hops [HopSI] is
      decidable, so there [BoundaryViolation] is exactly [~ NoBV] and every
      hop is either safe or in violation ([h1_bv_or_safe]);
    - [chain_dec]: the same on a finite chain once each hop is decidable. *)
From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require Import SDGeneric SDTrans SDCorrespondence SDSyntax SDGenericH1 SDControls SDAudit SDCore SDConsolidate DADefs DACompare.
Import ListNotations.

Definition NoBV {U} (H : hop U) : Prop := HopSI H /\ Exclusive (hr H).

Lemma nnlem (P : Prop) : ~ ~ (P \/ ~ P).
Proof. intros N. apply N. right. intros p. apply N. left. exact p. Qed.

Section Cover.
  Variable U : Type.

  Lemma cover_list (S : list (wmsg U)) s (dec : forall a b : U, {a = b} + {a <> b}) :
    PairCover S -> In s S -> forall L, incl L S ->
    exists t, In t S /\ w_anchor _ t = w_anchor _ s /\ (forall u, w_foot _ s u -> w_foot _ t u) /\
      forall s' u, In s' L -> w_anchor _ s' = w_anchor _ s -> w_foot _ s' u -> w_foot _ t u.
  Proof.
    intros PC Is L. induction L as [|x L IH]; intros Inc.
    - exists s. split; [exact Is|]. split; [reflexivity|]. split; [auto|]. intros s' u [].
    - destruct IH as (t & It & At & Ct & Ht); [intros y Iy; apply Inc; right; exact Iy|].
      destruct (dec (w_anchor _ x) (w_anchor _ s)) as [E|N].
      + destruct (PC t x It (Inc x (or_introl eq_refl)) ltac:(congruence)) as (t' & It' & At' & C1 & C2).
        exists t'. split; [exact It'|]. split; [congruence|]. split; [auto|].
        intros s' u [<-|I'] E' F; [exact (C2 u F)|exact (C1 u (Ht s' u I' E' F))].
      + exists t. split; [exact It|]. split; [exact At|]. split; [exact Ct|].
        intros s' u [<-|I'] E' F; [contradiction|exact (Ht s' u I' E' F)].
  Qed.

  Theorem cover_maxat_dec (S : list (wmsg U)) (dec : forall a b : U, {a = b} + {a <> b}) : PairCover S -> MaxAt S.
  Proof.
    intros PC s Is. destruct (cover_list S s dec PC Is S (fun x I => I)) as (t & It & At & _ & Ht).
    exists t. split; [exact It|]. split; [exact At|]. exact Ht.
  Qed.

  Corollary cover_iff_maxat (S : list (wmsg U)) (dec : forall a b : U, {a = b} + {a <> b}) : PairCover S <-> MaxAt S.
  Proof. split; [exact (cover_maxat_dec S dec)|exact (maxat_cover U S)]. Qed.

  Theorem cover_maxat_nn (S : list (wmsg U)) : PairCover S -> forall s, In s S ->
    ~ ~ exists t, In t S /\ w_anchor _ t = w_anchor _ s /\
      forall s' u, In s' S -> w_anchor _ s' = w_anchor _ s -> w_foot _ s' u -> w_foot _ t u.
  Proof.
    intros PC s Is.
    assert (G : forall L, incl L S -> ~ ~ exists t, In t S /\ w_anchor _ t = w_anchor _ s /\
              forall s' u, In s' L -> w_anchor _ s' = w_anchor _ s -> w_foot _ s' u -> w_foot _ t u).
    { induction L as [|x L IH]; intros Inc N.
      - apply N. exists s. split; [exact Is|]. split; [reflexivity|]. intros s' u [].
      - apply (IH (fun y Iy => Inc y (or_intror Iy))). intros (t & It & At & Ht).
        apply (nnlem (w_anchor _ x = w_anchor _ s)). intros [E|NE].
        + destruct (PC t x It (Inc x (or_introl eq_refl)) ltac:(congruence)) as (t' & It' & At' & C1 & C2).
          apply N. exists t'. split; [exact It'|]. split; [congruence|].
          intros s' u [<-|I'] E' F; [exact (C2 u F)|exact (C1 u (Ht s' u I' E' F))].
        + apply N. exists t. split; [exact It|]. split; [exact At|].
          intros s' u [<-|I'] E' F; [contradiction|exact (Ht s' u I' E' F)]. }
    exact (G S (fun x I => I)).
  Qed.

  (** ** DA12 *)
  Theorem bv_not_nobv (H : hop U) : BoundaryViolation H -> ~ NoBV H.
  Proof. intros [N|N] (S & X); contradiction. Qed.

  Theorem nobv_nn (H : hop U) : ~ NoBV H -> ~ ~ BoundaryViolation H.
  Proof.
    intros N B. apply (nnlem (HopSI H)). intros [S|S]; [|exact (B (or_introl S))].
    apply B. right. intros X. exact (N (conj S X)).
  Qed.

  Theorem not_nobv_bv (H : hop U) : HopSI H \/ ~ HopSI H -> (~ NoBV H <-> BoundaryViolation H).
  Proof.
    intros D. split; [|exact (bv_not_nobv H)]. intros N. destruct D as [S|S]; [right; intros X; exact (N (conj S X))|left; exact S].
  Qed.
End Cover.

Theorem chain_dec {U : nat -> Type} (H : forall k, hop (U k)) n :
  (forall k, k <= n -> NoBV (H k) \/ BoundaryViolation (H k)) -> ChainBoundary H n \/ ChainSmuggling H n.
Proof.
  induction n as [|n IH]; intros D.
  - destruct (D 0 (le_n _)) as [Sf|V]; [left; intros k Lk; assert (k = 0) as -> by lia; exact Sf|right; exists 0; auto].
  - destruct IH as [B|(k & Lk & V)]; [intros k Lk; apply D; lia| |right; exists k; split; [lia|exact V]].
    destruct (D (S n) (le_n _)) as [Sf|V]; [left|right; exists (S n); auto].
    intros k Lk. destruct (Nat.eq_dec k (S n)) as [->|N]; [exact Sf|apply B; lia].
Qed.

Theorem h1_cover_iff_maxat (S : list (wmsg nat)) : PairCover S <-> MaxAt S.
Proof. exact (cover_iff_maxat nat S Nat.eq_dec). Qed.

(** HTTP/1.1: [HopSI] is decidable. *)
Definition k3b (cs ce me : list nat) : bool :=
  allb (length me) (fun j => anyb (length cs) (fun i => (ms ce j =? prev cs i) && (nth j me 0 <=? nth i cs 0))).

Lemma k3b_spec cs ce me : k3b cs ce me = true <-> K3Formula cs ce me.
Proof.
  unfold k3b, K3Formula. rewrite allb_spec. split.
  - intros A j Lj. specialize (A j Lj). apply anyb_spec in A as (i & Li & E). apply andb_true_iff in E as (E1 & E2).
    apply Nat.eqb_eq in E1. apply Nat.leb_le in E2. eauto.
  - intros A j Lj. apply anyb_spec. destruct (A j Lj) as (i & Li & E1 & E2). exists i. split; [exact Li|].
    apply andb_true_iff. split; [apply Nat.eqb_eq, E1|apply Nat.leb_le, E2].
Qed.

Theorem h1_si_dec cs ce me gs : DWF ce me gs ->
  HopSI (Hop (h1_w cs) (h1_r ce me)) \/ ~ HopSI (Hop (h1_w cs) (h1_r ce me)).
Proof.
  intros (_ & _ & D). assert (Ne : forall j, j < length me -> ms ce j < nth j me 0) by (intros j Lj; destruct (D j Lj); lia).
  unfold HopSI. cbn [hw hr]. rewrite (h1_si_formula cs ce me Ne), <- k3b_spec.
  destruct (k3b cs ce me); [left; reflexivity|right; discriminate].
Qed.

Theorem h1_bv_iff cs ce me gs : DWF ce me gs ->
  (BoundaryViolation (Hop (h1_w cs) (h1_r ce me)) <-> ~ NoBV (Hop (h1_w cs) (h1_r ce me))).
Proof. intros D. symmetry. apply not_nobv_bv. exact (h1_si_dec cs ce me gs D). Qed.

Theorem h1_bv_or_safe cs ce me gs : DWF ce me gs ->
  NoBV (Hop (h1_w cs) (h1_r ce me)) \/ BoundaryViolation (Hop (h1_w cs) (h1_r ce me)).
Proof.
  intros D. destruct (h1_si_dec cs ce me gs D) as [S|S]; [left; split; [exact S|exact (h1_exclusive _ _ _ D)]|right; left; exact S].
Qed.
