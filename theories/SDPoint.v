(** * SD28, SD32–SD34: quantifier levels, the reference's scope, truncation,
    observation precision

    SD28 (review SD-R9).  [SDSyntax.headagree_iff] is about *each
    message*: "every interval-clean message is reference-clean" iff
    [HeadAgree].  [SDSyntax.struct_ref_agree] is about *the trace*: two
    existential statements.  The trace-level equivalence does not give
    back [HeadAgree]:
    - [pointwise_iff]: [HeadAgree] iff the two verdicts agree message by
      message;
    - [refok_all_headagree]: a trace without reference violation satisfies
      [HeadAgree];
    - [trace_agree_not_headagree]: a trace where [StructViolation] and
      [RefViolation] both hold, witnessed by different messages, and
      [HeadAgree] fails.

    SD32, what [RefOK] does not see:
    - [refok2_refok], [refok_not_refok2]: a finer syntax (one more
      boundary inside the head, e.g. the end of the request line) gives a
      strictly stronger reference: [RefOK] depends on the two-role
      abstraction [SHead]/[SBody];
    - [refok_allows_swallow]: every message is [RefOK] while a whole
      upstream request lies in a discarded interval -- [RefOK] judges
      the messages that were committed, not the requests that vanished.

    SD33, truncation (O15): [refok_split] separates exact messages from
    truncated ones; [truncation_structural]: a truncated message keeps its
    head and loses body bytes only: structure intact, [ProvFree] holds,
    content changed (an [Integrity] matter).  On executions of a
    faithful reader no message is truncated ([SDSynObs.exec_refexact]).

    SD34, observation precision: [Determined f Pr] -- [Pr] is a function
    of the observation [f] on well-formed configurations.
    - [determined_msg_mclean]: message cleanliness is determined by the
      offsets [cs ce me]; [no_cons_definition]: not by [cs ce];
    - [no_msg_definition]: the reference is not determined by [cs ce me];
      [no_syn_definition_fine]: the finer reference is not determined by
      [cs hs ce me gs];
    - [abstraction_sound]: the finer verdict implies the coarser one;
      [abstraction_complete]: the converse under [HeadAgree]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec SDExecution SDCorrespondence SDLayers SDCarrier SDObs SDSyntax.
Import ListNotations.

Local Ltac upto := intros ?j ?L; cbn in L; do 4 (destruct j as [|j]; [cbn; lia|]); lia.

Section Point.
  Variables (cs hs ce me gs : list nat).

  Lemma refok_dec j : RefOK cs hs ce me gs j \/ ~ RefOK cs hs ce me gs j.
  Proof.
    destruct (bounded_dec (fun i => ms ce j = prev cs i /\ nth j gs 0 = nth i hs 0 /\ nth j me 0 <= nth i cs 0)
                (length cs)) as [(i & L & H)|N].
    - intros i. destruct (Nat.eq_dec (ms ce j) (prev cs i)); [|right; tauto].
      destruct (Nat.eq_dec (nth j gs 0) (nth i hs 0)); [|right; tauto].
      destruct (le_dec (nth j me 0) (nth i cs 0)); [left; auto|right; tauto].
    - left. exists i. split; [exact L|exact H].
    - right. intros (i & L & H). apply N. exists i. auto.
  Qed.

  (** ** SD28 *)
  Theorem pointwise_iff : UWF cs hs -> DWF ce me gs -> InRange cs me ->
    (HeadAgree cs hs ce me gs <->
     forall j, j < length me -> (MClean cs ce me j <-> RefOK cs hs ce me gs j)).
  Proof.
    intros U D Hr. rewrite <- (headagree_iff cs hs ce me gs U D Hr). split.
    - intros H j Lj. split; [exact (H j Lj)|exact (ref_sound cs hs ce me gs j U)].
    - intros H j Lj. exact (proj1 (H j Lj)).
  Qed.

  Theorem refok_all_headagree : Incr cs ->
    (forall j, j < length me -> RefOK cs hs ce me gs j) -> HeadAgree cs hs ce me gs.
  Proof.
    intros Hc H j i Lj Li Ei Mi. destruct (H j Lj) as (i0 & L0 & E0 & G0 & _).
    rewrite (prev_inj cs i i0 Hc Li L0 (eq_trans (eq_sym Ei) E0)). exact G0.
  Qed.

  Corollary no_refviolation_headagree : Incr cs -> ~ RefViolation cs hs ce me gs -> HeadAgree cs hs ce me gs.
  Proof.
    intros Hc N. apply refok_all_headagree; [exact Hc|]. intros j Lj.
    destruct (refok_dec j) as [R|R]; [exact R|]. exfalso. apply N. exists j. auto.
  Qed.

  (** ** SD33: exact and truncated messages *)
  Definition RefExact (j : nat) : Prop :=
    exists i, i < length cs /\ ms ce j = prev cs i /\ nth j gs 0 = nth i hs 0 /\ nth j me 0 = nth i cs 0.
  Definition RefTrunc (j : nat) : Prop :=
    exists i, i < length cs /\ ms ce j = prev cs i /\ nth j gs 0 = nth i hs 0 /\ nth j me 0 < nth i cs 0.

  Theorem refok_split j : RefOK cs hs ce me gs j <-> RefExact j \/ RefTrunc j.
  Proof.
    split.
    - intros (i & L & E & G & M). destruct (Nat.eq_dec (nth j me 0) (nth i cs 0)) as [Eq|N].
      + left. exists i. auto.
      + right. exists i. split; [exact L|]. split; [exact E|]. split; [exact G|lia].
    - intros [(i & L & E & G & M)|(i & L & E & G & M)]; exists i; repeat split; auto; lia.
  Qed.
End Point.

Theorem trace_agree_not_headagree :
  UWF [10; 20] [4; 14] /\ DWF [10; 15; 20] [10; 15; 20] [7; 14; 17] /\ InRange [10; 20] [10; 15; 20] /\
  StructViolation (ctrace [10; 20] [10; 15; 20]) /\ RefViolation [10; 20] [4; 14] [10; 15; 20] [10; 15; 20] [7; 14; 17] /\
  (StructViolation (ctrace [10; 20] [10; 15; 20]) <-> RefViolation [10; 20] [4; 14] [10; 15; 20] [10; 15; 20] [7; 14; 17]) /\
  ~ HeadAgree [10; 20] [4; 14] [10; 15; 20] [10; 15; 20] [7; 14; 17].
Proof.
  assert (SV : StructViolation (ctrace [10; 20] [10; 15; 20])).
  { exists 2, (cd [10; 20] [10; 15; 20] 2), 1. split; [reflexivity|].
    cbn [d_src cd]. apply csrc_list_spec. split; [cbn; lia|]. split; [unfold overlap; cbn; lia|reflexivity]. }
  assert (RV : RefViolation [10; 20] [4; 14] [10; 15; 20] [10; 15; 20] [7; 14; 17]).
  { exists 0. split; [cbn; lia|]. intros (i & Li & E & G & M). cbn in Li.
    destruct i as [|[|i]]; cbn in E, G; lia. }
  split; [split; [upto|split; [reflexivity|upto]]|].
  split; [split; [reflexivity|split; [reflexivity|upto]]|].
  split; [upto|]. split; [exact SV|]. split; [exact RV|]. split; [tauto|].
  intros H. assert (L0 : 0 < length [10; 15; 20]) by (cbn; lia). assert (L1 : 0 < length [10; 20]) by (cbn; lia).
  assert (M0 : nth 0 [10; 15; 20] 0 <= nth 0 [10; 20] 0) by (cbn; lia).
  specialize (H 0 0 L0 L1 eq_refl M0). cbn in H. lia.
Qed.

(** ** SD32: a finer syntax *)
Definition RefOK2 (cs hs fu ce me gs fd : list nat) (j : nat) : Prop :=
  exists i, i < length cs /\ ms ce j = prev cs i /\ nth j gs 0 = nth i hs 0 /\ nth j fd 0 = nth i fu 0 /\
    nth j me 0 <= nth i cs 0.

Lemma refok2_refok cs hs fu ce me gs fd j : RefOK2 cs hs fu ce me gs fd j -> RefOK cs hs ce me gs j.
Proof. intros (i & L & E & G & _ & M). exists i. auto. Qed.

Theorem refok_not_refok2 :
  UWF [10] [6] /\ DWF [10] [10] [6] /\ RefOK [10] [6] [10] [10] [6] 0 /\
  ~ RefOK2 [10] [6] [3] [10] [10] [6] [4] 0 /\ RefOK2 [10] [6] [4] [10] [10] [6] [4] 0.
Proof.
  split; [split; [upto|split; [reflexivity|upto]]|].
  split; [split; [reflexivity|split; [reflexivity|upto]]|].
  split; [exists 0; split; [cbn; lia|split; [reflexivity|split; [reflexivity|cbn; lia]]]|].
  split.
  - intros (i & L & _ & _ & F & _). cbn in L. destruct i; [cbn in F; lia|lia].
  - exists 0. split; [cbn; lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|cbn; lia].
Qed.

Theorem refok_allows_swallow :
  UWF [3; 6; 9] [1; 4; 7] /\ DWF [6; 9] [3; 9] [1; 7] /\ InRange [3; 6; 9] [3; 9] /\
  (forall j, j < 2 -> RefOK [3; 6; 9] [1; 4; 7] [6; 9] [3; 9] [1; 7] j) /\
  (forall j k, j < 2 -> ~ msrc [3; 6; 9] [6; 9] [3; 9] j 1 k) /\
  overlap (nth 0 [3; 9] 0) (nth 0 [6; 9] 0) (prev [3; 6; 9] 1) (nth 1 [3; 6; 9] 0).
Proof.
  split; [split; [upto|split; [reflexivity|upto]]|].
  split; [split; [reflexivity|split; [reflexivity|upto]]|].
  split; [upto|]. split.
  - intros j L. destruct j as [|[|j]]; [| |lia].
    + exists 0. split; [cbn; lia|]. split; [reflexivity|]. split; [reflexivity|cbn; lia].
    + exists 2. split; [cbn; lia|]. split; [reflexivity|]. split; [reflexivity|cbn; lia].
  - split.
    + intros j k L (_ & (O1 & O2) & _). destruct j as [|[|j]]; cbn in O1, O2; lia.
    + unfold overlap. cbn. lia.
Qed.

(** ** SD33: truncation keeps structure *)
Theorem truncation_structural :
  UWF [10] [4] /\ DWF [10] [8] [4] /\ InRange [10] [8] /\
  RefOK [10] [4] [10] [8] [4] 0 /\ RefTrunc [10] [4] [10] [8] [4] 0 /\ ~ RefExact [10] [4] [10] [8] [4] 0 /\
  MClean [10] [10] [8] 0 /\ ProvFree P_h1 (ctrace [10] [8]).
Proof.
  split; [split; [upto|split; [reflexivity|upto]]|].
  split; [split; [reflexivity|split; [reflexivity|upto]]|].
  split; [upto|].
  split; [exists 0; split; [cbn; lia|split; [reflexivity|split; [reflexivity|cbn; lia]]]|].
  split; [exists 0; split; [cbn; lia|split; [reflexivity|split; [reflexivity|cbn; lia]]]|].
  split; [intros (i & L & _ & _ & M); cbn in L; destruct i; [cbn in M; lia|lia]|].
  split; [intros i k (L & _ & ->); cbn in L; destruct i; [reflexivity|lia]|].
  apply (proj2 (h1_provfree_iff [10] [8] ltac:(upto) ltac:(upto) ltac:(upto))).
  split; [intros j L; cbn in L; lia|]. split; [cbn; lia|]. intros j L. destruct j; [cbn; lia|cbn in L; lia].
Qed.

(** ** SD34: observation precision *)
Record Cfg := { c_cs : list nat; c_hs : list nat; c_ce : list nat; c_me : list nat; c_gs : list nat }.

Definition CWF (c : Cfg) : Prop := UWF (c_cs c) (c_hs c) /\ DWF (c_ce c) (c_me c) (c_gs c) /\ InRange (c_cs c) (c_me c).
Definition obs_cons (c : Cfg) := (c_cs c, c_ce c).
Definition obs_msg (c : Cfg) := (c_cs c, c_ce c, c_me c).
Definition MCleanAll (c : Cfg) : Prop := forall j, j < length (c_me c) -> MClean (c_cs c) (c_ce c) (c_me c) j.
Definition RefAll (c : Cfg) : Prop := forall j, j < length (c_me c) -> RefOK (c_cs c) (c_hs c) (c_ce c) (c_me c) (c_gs c) j.

Definition Determined {Ob} (f : Cfg -> Ob) (Pr : Cfg -> Prop) : Prop :=
  forall c1 c2, CWF c1 -> CWF c2 -> f c1 = f c2 -> (Pr c1 <-> Pr c2).

Lemma determined_refine {Ob1 Ob2} (f : Cfg -> Ob1) (g : Ob2 -> Ob1) (h : Cfg -> Ob2) Pr :
  (forall c, f c = g (h c)) -> Determined f Pr -> Determined h Pr.
Proof. intros E D c1 c2 W1 W2 Eh. apply D; [exact W1|exact W2|]. rewrite !E, Eh. reflexivity. Qed.

Theorem determined_msg_mclean : Determined obs_msg MCleanAll.
Proof.
  intros [cs1 hs1 ce1 me1 gs1] [cs2 hs2 ce2 me2 gs2] _ _ E. unfold obs_msg in E. cbn in E.
  injection E as -> -> ->. unfold MCleanAll. cbn. reflexivity.
Qed.

Definition k1 := {| c_cs := [3; 6]; c_hs := [1; 4]; c_ce := [5]; c_me := [3]; c_gs := [2] |}.
Definition k2 := {| c_cs := [3; 6]; c_hs := [1; 4]; c_ce := [5]; c_me := [5]; c_gs := [2] |}.
Definition r1 := {| c_cs := [10]; c_hs := [4]; c_ce := [10]; c_me := [10]; c_gs := [7] |}.
Definition r2 := {| c_cs := [10]; c_hs := [4]; c_ce := [10]; c_me := [10]; c_gs := [4] |}.

Theorem not_determined_cons_mclean : CWF k1 /\ CWF k2 /\ obs_cons k1 = obs_cons k2 /\ MCleanAll k1 /\ ~ MCleanAll k2.
Proof.
  destruct consumption_obs_incomplete as (U & D1 & D2 & R1 & R2 & C1 & M2).
  split; [exact (conj U (conj D1 R1))|]. split; [exact (conj U (conj D2 R2))|]. split; [reflexivity|].
  split; [intros j L; cbn in L; destruct j; [exact C1|lia]|].
  intros H. discriminate (H 0 ltac:(cbn; lia) 1 KData M2).
Qed.

Theorem not_determined_msg_ref : CWF r1 /\ CWF r2 /\ obs_msg r1 = obs_msg r2 /\ ~ RefAll r1 /\ RefAll r2.
Proof.
  destruct interval_obs_incomplete as (U & D1 & D2 & N1 & R2).
  assert (Rg : InRange [10] [10]) by upto.
  split; [exact (conj U (conj D1 Rg))|]. split; [exact (conj U (conj D2 Rg))|]. split; [reflexivity|].
  split; [intros H; exact (N1 (H 0 ltac:(cbn; lia)))|].
  intros j L. cbn in L. destruct j; [exact R2|lia].
Qed.

(** No property of the consumption offsets is message cleanliness. *)
Theorem no_cons_definition : ~ exists Pr, Determined obs_cons Pr /\ forall c, CWF c -> (Pr c <-> MCleanAll c).
Proof.
  intros (Pr & D & E). destruct not_determined_cons_mclean as (W1 & W2 & O & M1 & M2).
  apply M2, (E k2 W2), (D k1 k2 W1 W2 O), (E k1 W1), M1.
Qed.

(** No property of the message offsets is the reference. *)
Theorem no_msg_definition : ~ exists Pr, Determined obs_msg Pr /\ forall c, CWF c -> (Pr c <-> RefAll c).
Proof.
  intros (Pr & D & E). destruct not_determined_msg_ref as (W1 & W2 & O & N1 & R2).
  apply N1, (E r1 W1), (D r1 r2 W1 W2 O), (E r2 W2), R2.
Qed.

(** The finer reference is not a function of the two-role configuration. *)
Theorem no_syn_definition_fine :
  ~ exists Pr : Cfg -> nat -> Prop, forall fu fd,
      Pr {| c_cs := [10]; c_hs := [6]; c_ce := [10]; c_me := [10]; c_gs := [6] |} 0 <-> RefOK2 [10] [6] fu [10] [10] [6] fd 0.
Proof.
  intros (Pr & H). destruct refok_not_refok2 as (_ & _ & _ & N & Y).
  apply N. apply (H [3] [4]). apply (H [4] [4]). exact Y.
Qed.

Theorem abstraction_sound c : CWF c -> RefAll c -> MCleanAll c.
Proof. intros (U & _ & _) H j L. exact (ref_sound _ _ _ _ _ j U (H j L)). Qed.

Theorem abstraction_complete c : CWF c -> HeadAgree (c_cs c) (c_hs c) (c_ce c) (c_me c) (c_gs c) -> (MCleanAll c <-> RefAll c).
Proof.
  intros (U & D & Rg) H. split; [|exact (abstraction_sound c (conj U (conj D Rg)))].
  intros M j L. exact (proj2 (headagree_iff _ _ _ _ _ U D Rg) H j L (M j L)).
Qed.
