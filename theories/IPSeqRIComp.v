(** * IP76, IP78, IP79-IP80 (content part) (file IPSeqRIComp): exact composition of sequence integrity

    Intent Preservation (IP), phase IV-C.  Abstract; depends only on IP
    files and Stdlib.  No axiom is used.

    IP76, three readings of "the pair (a, c) is allowed by two hops".
    - Level 2, the relational composite of the two message policies:
      [mcomp Q1 Q2 a c := exists b, Q1 a b /\ Q2 b c] -- some intermediate
      message, not necessarily the one the execution produced (the
      sequence analogue of IPAuthComp.rcomp and of
      [exists b, Conforms P a b /\ Conforms Q b c]).
    - Level 3, along the actual execution: [PairsInVia Q1 Q2 cx cy cz R1
      R2]: for every attributed path [i -> j -> k] whose end contents
      exist, the ACTUAL intermediate content [cy j] exists and is the
      witness.
    - [via_mcomp]: level 3 gives level 2 on the composite attribution
      ([PairsInF (mcomp Q1 Q2) cx cz (IPAttrComp.acomp R1 R2)]);
      [pinf_via]: the two per-segment content conditions on one shared
      middle content map give level 3 (when middle contents exist);
      [mcomp_not_via]: level 2 does not give level 3 even when the middle
      position is uniquely determined (identity attributions, one message
      each): the source and final contents agree, the actual middle
      content is different, so neither segment satisfies its policy.
      Proving the end-to-end pair through the specification witness is
      not the same as proving it through the actual middle message.
    - [via_first], [via_last]: level 3 gives back each segment's content
      condition on the edges that continue (resp. are fed) through the
      other segment.

    IP78, composition of integrity.
    - [seqcsi_plus_acomp], [seqri_acomp]: [SeqCSIPlus] / [SeqRI] (IPSeqCSI)
      of two segments that share the middle content map [cy] and the
      middle count [ny] give [SeqCSIPlus] / [SeqRI] of the ternary
      composite (IPPathN.acomp3) for [mcomp Q1 Q2]; no other hypothesis.
      [seqri_acomp_via]: and the level-3 form along the projections.
    - The consistency condition, exactly: the first segment's final
      content map and the second segment's source content map are the
      same map, and the first segment's final count is the second
      segment's source bound.  [seqri_acomp_agree]: two different
      readings [cy] and [cy'] of the middle are allowed when they are
      related by [Bm] wherever both are defined; the composite is then
      authorised by [mcomp Q1 (mcomp Bm Q2)] ([Bm = eq]: agreement).
      [seqri_acomp_needs_agree]: without agreement both segments have
      [SeqRI] for [eq] and the composite does not (the sequence analogue
      of IPCompose.ip_exact_comp_needs_agree);
      [seqri_acomp_needs_count]: a second segment that reads a middle
      position beyond the first segment's count breaks existence.
    - Lists ([ListRI], the right-hand side of IPSDBridge.ri_lists):
      [listri_acomp]; the identity-carrying form of IP69 composes with no
      hypothesis at all ([idasound_acomp], an instance of
      IPAuthComp.asound_comp through [attrauth_rcomp], and
      [idform_acomp] with [OExcl]).

    IP79 (content part).  [listri_not_local]: end-to-end [ListRI] of the
    composite does not give per-hop [ListRI]: (a) a corrupted middle
    message repaired by the second hop (content), (b) a duplication
    followed by a merge (structure, IPAttrComp.acomp_not_reflect).

    IP80 (content part), n hops with per-stage content types [C k]:
    [polN] (the n-fold [mcomp]); [seqri_N]: [SeqRI] of every segment
    gives [SeqRI] of the end-to-end ternary attribution
    (IPPathN.E3) for [polN]; [listri_N]: the list form along
    [IPPathN.acompN]. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import IPIntent IPPreserve IPCompose IPAuth IPAuthComp.
From FvHttp Require Import IPSeq IPSeqCount IPSeqAuth IPSeqBridge IPOrigin3 IPSeqCSI IPSeqIntent IPAttrComp IPPathN.
Import ListNotations.

(** ** IP76 *)
Definition mcomp {M1 M2 M3} (Q1 : M1 -> M2 -> Prop) (Q2 : M2 -> M3 -> Prop) : M1 -> M3 -> Prop :=
  fun a c => exists b, Q1 a b /\ Q2 b c.

Definition PairsInVia {M1 M2 M3} (Q1 : M1 -> M2 -> Prop) (Q2 : M2 -> M3 -> Prop)
  (cx : nat -> option M1) (cy : nat -> option M2) (cz : nat -> option M3) (R1 R2 : Attr) : Prop :=
  forall i j k a c, R1 i j -> R2 j k -> cx i = Some a -> cz k = Some c -> exists b, cy j = Some b /\ Q1 a b /\ Q2 b c.

Theorem via_mcomp {M1 M2 M3} (Q1 : M1 -> M2 -> Prop) (Q2 : M2 -> M3 -> Prop) cx cy cz R1 R2 :
  PairsInVia Q1 Q2 cx cy cz R1 R2 -> PairsInF (mcomp Q1 Q2) cx cz (acomp R1 R2).
Proof. intros V i k a c (j & A & B) Ea Ec. destruct (V i j k a c A B Ea Ec) as (b & _ & Q & Q'). exists b. auto. Qed.

Theorem pinf_via {M1 M2 M3} (Q1 : M1 -> M2 -> Prop) (Q2 : M2 -> M3 -> Prop) cx cy cz R1 R2 :
  PairsInF Q1 cx cy R1 -> PairsInF Q2 cy cz R2 -> (forall i j, R1 i j -> exists b, cy j = Some b) ->
  PairsInVia Q1 Q2 cx cy cz R1 R2.
Proof.
  intros P1 P2 C i j k a c A B Ea Ec. destruct (C i j A) as (b & Eb). exists b.
  split; [exact Eb|]. exact (conj (P1 i j a b A Ea Eb) (P2 j k b c B Eb Ec)).
Qed.

Theorem via_first {M1 M2 M3} (Q1 : M1 -> M2 -> Prop) (Q2 : M2 -> M3 -> Prop) cx cy cz R1 R2 :
  PairsInVia Q1 Q2 cx cy cz R1 R2 -> (forall i j, R1 i j -> exists k c, R2 j k /\ cz k = Some c) -> PairsInF Q1 cx cy R1.
Proof.
  intros V C i j a b A Ea Eb. destruct (C i j A) as (k & c & B & Ec). destruct (V i j k a c A B Ea Ec) as (b' & Eb' & Q & _).
  rewrite Eb in Eb'. injection Eb' as <-. exact Q.
Qed.

Theorem via_last {M1 M2 M3} (Q1 : M1 -> M2 -> Prop) (Q2 : M2 -> M3 -> Prop) cx cy cz R1 R2 :
  PairsInVia Q1 Q2 cx cy cz R1 R2 -> (forall j k, R2 j k -> exists i a, R1 i j /\ cx i = Some a) -> PairsInF Q2 cy cz R2.
Proof.
  intros V C j k b c B Eb Ec. destruct (C j k B) as (i & a & A & Ea). destruct (V i j k a c A B Ea Ec) as (b' & Eb' & _ & Q).
  rewrite Eb in Eb'. injection Eb' as <-. exact Q.
Qed.

(** The end-to-end pair is allowed through the specification witness [true]; the actual middle message is [false]. *)
Theorem mcomp_not_via :
  PairsInF (mcomp eq eq) (nth_error [true]) (nth_error [true]) (acomp (rdiag 1) (rdiag 1)) /\
  Bij 1 1 (rdiag 1) /\ OrderPres (rdiag 1) /\
  ~ PairsInVia eq eq (nth_error [true]) (nth_error [false]) (nth_error [true]) (rdiag 1) (rdiag 1) /\
  ~ PairsInF eq (nth_error [true]) (nth_error [false]) (rdiag 1) /\
  ~ PairsInF eq (nth_error [false]) (nth_error [true]) (rdiag 1).
Proof.
  split; [intros i k a c _ Ea Ec; destruct i as [|[|i]]; try discriminate; destruct k as [|[|k]]; try discriminate;
          cbn in Ea, Ec; exists true; split; congruence|].
  split; [exact (bij_rdiag 1)|]. split; [exact (proj2 (proj2 (proj2 (proj2 (proj2 (rdiag_all 1))))))|].
  split; [|split].
  - intros V. destruct (V 0 0 0 true true ltac:(unfold rdiag; lia) ltac:(unfold rdiag; lia) eq_refl eq_refl) as (b & Eb & E & _).
    cbn in Eb. injection Eb as <-. discriminate E.
  - intros P. specialize (P 0 0 true false ltac:(unfold rdiag; lia) eq_refl eq_refl). discriminate P.
  - intros P. specialize (P 0 0 false true ltac:(unfold rdiag; lia) eq_refl eq_refl). discriminate P.
Qed.

(** ** IP78 *)
Section Comp.
  Context {M1 M2 M3 : Type} (Q1 : M1 -> M2 -> Prop) (Q2 : M2 -> M3 -> Prop).
  Context (cx : nat -> option M1) (cy : nat -> option M2) (cz : nat -> option M3).

  Theorem seqcsi_plus_acomp nx ny nz A B :
    SeqCSIPlus nx ny Q1 cx cy A -> SeqCSIPlus ny nz Q2 cy cz B -> SeqCSIPlus nx nz (mcomp Q1 Q2) cx cz (acomp3 A B).
  Proof.
    intros (EA & UA & SA & CA & PA) (EB & UB & SB & CB & PB).
    split; [exact (acomp3_o3exists ny nz A B EA EB SB)|]. split; [exact (acomp3_o3unique A B UA UB)|].
    split; [intros i k H; apply proj3_acomp3 in H; exact (acomp_srcin _ _ _ SA i k H)|]. split.
    - intros i k H. apply proj3_acomp3 in H as (p & HA & HB). exact (conj (proj1 (CA i p HA)) (proj2 (CB p k HB))).
    - intros i k a c H Ea Ec. apply proj3_acomp3 in H as (p & HA & HB). destruct (proj2 (CA i p HA)) as (b & Eb).
      exists b. exact (conj (PA i p a b HA Ea Eb) (PB p k b c HB Eb Ec)).
  Qed.

  Theorem seqri_acomp nx ny nz A B :
    SeqRI nx ny Q1 cx cy A -> SeqRI ny nz Q2 cy cz B -> SeqRI nx nz (mcomp Q1 Q2) cx cz (acomp3 A B).
  Proof.
    intros (HA & XA) (HB & XB). exact (conj (seqcsi_plus_acomp nx ny nz A B HA HB) (acomp3_o3excl A B XA XB)).
  Qed.

  Theorem seqri_acomp_via nx ny nz A B :
    SeqRI nx ny Q1 cx cy A -> SeqRI ny nz Q2 cy cz B ->
    SeqRI nx nz (mcomp Q1 Q2) cx cz (acomp3 A B) /\ PairsInVia Q1 Q2 cx cy cz (proj3 A) (proj3 B).
  Proof.
    intros HA HB. split; [exact (seqri_acomp nx ny nz A B HA HB)|].
    destruct HA as ((_ & _ & _ & CA & PA) & _). destruct HB as ((_ & _ & _ & _ & PB) & _).
    apply pinf_via; [exact PA|exact PB|]. intros i j H. exact (proj2 (CA i j H)).
  Qed.
End Comp.

(** Two readings of the middle, related by [Bm] wherever both are defined. *)
Theorem seqri_acomp_agree {M1 M2 M2' M3} (Q1 : M1 -> M2 -> Prop) (Bm : M2 -> M2' -> Prop) (Q2 : M2' -> M3 -> Prop)
  cx cy cy' cz nx ny nz A B :
  (forall q b b', cy q = Some b -> cy' q = Some b' -> Bm b b') ->
  SeqRI nx ny Q1 cx cy A -> SeqRI ny nz Q2 cy' cz B -> SeqRI nx nz (mcomp Q1 (mcomp Bm Q2)) cx cz (acomp3 A B).
Proof.
  intros Ag ((EA & UA & SA & CA & PA) & XA) ((EB & UB & SB & CB & PB) & XB).
  split; [|exact (acomp3_o3excl A B XA XB)].
  split; [exact (acomp3_o3exists ny nz A B EA EB SB)|]. split; [exact (acomp3_o3unique A B UA UB)|].
  split; [intros i k H; apply proj3_acomp3 in H; exact (acomp_srcin _ _ _ SA i k H)|]. split.
  - intros i k H. apply proj3_acomp3 in H as (p & HA & HB). exact (conj (proj1 (CA i p HA)) (proj2 (CB p k HB))).
  - intros i k a c H Ea Ec. apply proj3_acomp3 in H as (p & HA & HB). destruct (proj2 (CA i p HA)) as (b & Eb).
    destruct (proj1 (CB p k HB)) as (b' & Eb'). exists b. split; [exact (PA i p a b HA Ea Eb)|].
    exists b'. exact (conj (Ag p b b' Eb Eb') (PB p k b' c HB Eb' Ec)).
Qed.

Lemma seqri_diag1 (b b' : bool) :
  b = b' -> SeqRI 1 1 eq (nth_error [b]) (nth_error [b']) (r3_diag 1).
Proof.
  intros <-. destruct (r3_diag_props 1) as (W & E & U & X). split; [|exact X].
  split; [exact E|]. split; [exact U|]. split; [intros i p (j & H); exact (proj1 (W i j p H))|].
  split; [intros i p (j & H); unfold r3_diag in H; destruct H as (-> & _ & L); destruct p as [|p]; [|lia];
          split; eexists; reflexivity|].
  intros i p a c (j & H) Ea Ec. unfold r3_diag in H. destruct H as (-> & _ & L). destruct p as [|p]; [|lia].
  cbn in Ea, Ec. congruence.
Qed.

Theorem seqri_acomp_needs_agree :
  SeqRI 1 1 eq (nth_error [true]) (nth_error [true]) (r3_diag 1) /\
  SeqRI 1 1 eq (nth_error [false]) (nth_error [false]) (r3_diag 1) /\
  ~ SeqRI 1 1 eq (nth_error [true]) (nth_error [false]) (acomp3 (r3_diag 1) (r3_diag 1)) /\
  ~ SeqRI 1 1 (mcomp eq eq) (nth_error [true]) (nth_error [false]) (acomp3 (r3_diag 1) (r3_diag 1)).
Proof.
  split; [exact (seqri_diag1 true true eq_refl)|]. split; [exact (seqri_diag1 false false eq_refl)|].
  assert (H : proj3 (acomp3 (r3_diag 1) (r3_diag 1)) 0 0) by (exists 0, 0, 0; unfold r3_diag; lia).
  split.
  - intros ((_ & _ & _ & _ & P) & _). specialize (P 0 0 true false H eq_refl eq_refl). discriminate P.
  - intros ((_ & _ & _ & _ & P) & _). destruct (P 0 0 true false H eq_refl eq_refl) as (b & <- & E). discriminate E.
Qed.

(** The second segment reads middle position 1; the first produced only position 0. *)
Definition r3_from1 : Attr3 := fun i j p => i = 1 /\ j = 0 /\ p = 0.

Theorem seqri_acomp_needs_count :
  SeqRI 1 1 eq (nth_error [true]) (nth_error [true; true]) (r3_diag 1) /\
  SeqRI 2 1 eq (nth_error [true; true]) (nth_error [true]) r3_from1 /\
  ~ O3Exists 1 (acomp3 (r3_diag 1) r3_from1).
Proof.
  split; [|split].
  - destruct (r3_diag_props 1) as (W & E & U & X). split; [|exact X].
    split; [exact E|]. split; [exact U|]. split; [intros i p (j & H); exact (proj1 (W i j p H))|].
    split; [intros i p (j & H); unfold r3_diag in H; destruct H as (-> & _ & L); destruct p as [|p]; [|lia];
            split; eexists; reflexivity|].
    intros i p a c (j & H) Ea Ec. unfold r3_diag in H. destruct H as (-> & _ & L). destruct p as [|p]; [|lia].
    cbn in Ea, Ec. congruence.
  - unfold r3_from1. split; [|intros i j j' p p'; lia].
    split; [intros p L; exists 1, 0; lia|]. split; [intros i j p i' j'; lia|].
    split; [intros i p (j & H); lia|]. split; [intros i p (j & (-> & _ & ->)); split; eexists; reflexivity|].
    intros i p a c (j & (-> & _ & ->)) Ea Ec. cbn in Ea, Ec. congruence.
  - intros E. destruct (E 0 ltac:(lia)) as (i & j & p & ja & HA & HB). unfold r3_diag, r3_from1 in *. lia.
Qed.

(** ** Lists *)
Definition ListRI {M1 M2} (Q : M1 -> M2 -> Prop) (X : list M1) (Y : list M2) (R : Attr) : Prop :=
  AttrWF (length X) (length Y) R /\ OExists (length Y) R /\ OUnique R /\ OExcl R /\ PairsIn Q X Y R.

Theorem listri_ext {M1 M2} (Q : M1 -> M2 -> Prop) X Y (R R' : Attr) :
  (forall i j, R i j <-> R' i j) -> ListRI Q X Y R -> ListRI Q X Y R'.
Proof.
  intros E (W & Ex & U & Xc & P). split; [intros i j H; apply E in H; exact (W i j H)|].
  split; [intros j L; destruct (Ex j L) as (i & H); exists i; apply E, H|].
  split; [intros i i' j A B; apply E in A, B; exact (U i i' j A B)|].
  split; [intros i j j' A B; apply E in A, B; exact (Xc i j j' A B)|].
  intros i j x y H; apply E in H; exact (P i j x y H).
Qed.

Theorem listri_acomp {M1 M2 M3} (Q1 : M1 -> M2 -> Prop) (Q2 : M2 -> M3 -> Prop) X Y Z R1 R2 :
  ListRI Q1 X Y R1 -> ListRI Q2 Y Z R2 -> ListRI (mcomp Q1 Q2) X Z (acomp R1 R2) /\
  PairsInVia Q1 Q2 (nth_error X) (nth_error Y) (nth_error Z) R1 R2.
Proof.
  intros (W1 & E1 & U1 & X1 & P1) (W2 & E2 & U2 & X2 & P2).
  pose proof (proj1 (attrwf_split _ _ _) W2) as (S2 & _).
  assert (V : PairsInVia Q1 Q2 (nth_error X) (nth_error Y) (nth_error Z) R1 R2).
  { apply pinf_via; [exact P1|exact P2|]. intros i j H. apply nth_some. exact (proj2 (W1 i j H)). }
  split; [|exact V].
  split; [exact (acomp_wf _ _ _ _ R1 R2 W1 W2)|]. split; [exact (acomp_exists _ _ R1 R2 E1 E2 S2)|].
  split; [exact (acomp_unique R1 R2 U1 U2)|]. split; [exact (acomp_excl R1 R2 X1 X2)|exact (via_mcomp _ _ _ _ _ R1 R2 V)].
Qed.

(** *** The identity-carrying form (IP69) composes with no hypothesis *)
Theorem attrauth_rcomp {I} (R1 R2 : Attr) (Q1 Q2 : Auth I) ia kc :
  rcomp (AttrAuth R1 Q1) (AttrAuth R2 Q2) ia kc <-> AttrAuth (acomp R1 R2) (rcomp Q1 Q2) ia kc.
Proof.
  unfold rcomp, AttrAuth, acomp. destruct ia as [i a], kc as [k c]. cbn. split.
  - intros ([j b] & (A & Q) & (B & Q')). cbn in *. split; [exists j|exists b]; auto.
  - intros ((j & A & B) & (b & Q & Q')). exists (j, b). cbn. auto.
Qed.

Theorem idasound_acomp {C} (Q1 Q2 : Auth C) (X Y Z : list C) R1 R2 :
  IdASound Q1 X Y R1 -> IdASound Q2 Y Z R2 -> IdASound (rcomp Q1 Q2) X Z (acomp R1 R2).
Proof.
  intros H K. unfold IdASound. apply (asound_mono (rcomp (AttrAuth R1 Q1) (AttrAuth R2 Q2))).
  - intros ia kc. apply attrauth_rcomp.
  - exact (asound_comp _ _ _ _ _ X Y Z H K).
Qed.

Theorem idform_acomp {C} (Q1 Q2 : Auth C) (X Y Z : list C) R1 R2 :
  OExcl R1 /\ IdASound Q1 X Y R1 -> OExcl R2 /\ IdASound Q2 Y Z R2 ->
  OExcl (acomp R1 R2) /\ IdASound (rcomp Q1 Q2) X Z (acomp R1 R2).
Proof. intros (X1 & H) (X2 & K). exact (conj (acomp_excl R1 R2 X1 X2) (idasound_acomp Q1 Q2 X Y Z R1 R2 H K)). Qed.

(** ** IP79 (content part) *)
Theorem listri_not_local :
  (ListRI eq [true] [true] (acomp (rdiag 1) (rdiag 1)) /\
   ~ ListRI eq [true] [false] (rdiag 1) /\ ~ ListRI eq [false] [true] (rdiag 1)) /\
  (ListRI eq [true] [true] (acomp r_fork r_join) /\
   ~ ListRI eq [true] [true; true] r_fork /\ ~ ListRI eq [true; true] [true] r_join).
Proof.
  assert (D : forall i k, acomp (rdiag 1) (rdiag 1) i k <-> rdiag 1 i k).
  { intros i k. rewrite acomp_diag_l. unfold rdiag. lia. }
  assert (L1 : ListRI eq [true] [true] (rdiag 1)).
  { destruct (rdiag_all 1) as (W & E & U & X & _). split; [exact W|]. split; [exact E|]. split; [exact U|]. split; [exact X|].
    intros i j x y (<- & L) Ex Ey. destruct i as [|i]; [|lia]. cbn in Ex, Ey. congruence. }
  split; [split; [|split]|split; [|split]].
  - apply (listri_ext _ _ _ (rdiag 1)); [intros i k; symmetry; apply D|exact L1].
  - intros (_ & _ & _ & _ & P). specialize (P 0 0 true false ltac:(unfold rdiag; lia) eq_refl eq_refl). discriminate P.
  - intros (_ & _ & _ & _ & P). specialize (P 0 0 false true ltac:(unfold rdiag; lia) eq_refl eq_refl). discriminate P.
  - apply (listri_ext _ _ _ (rdiag 1)); [intros i k; symmetry; apply acomp_fork_join|exact L1].
  - intros (_ & _ & _ & X & _). exact (proj1 (proj2 (proj2 (proj2 indep_excl))) X).
  - intros (_ & _ & U & _). exact (proj1 (proj2 (proj2 indep_unique)) U).
Qed.

(** ** IP80 (content part): n hops *)
Section NHops.
  Variable C : nat -> Type.
  Variable Pol : forall k, C k -> C (S k) -> Prop.

  Fixpoint polN (n : nat) : C 0 -> C (S n) -> Prop :=
    match n return C 0 -> C (S n) -> Prop with
    | 0 => Pol 0
    | S n' => mcomp (polN n') (Pol (S n'))
    end.

  Theorem seqri_ext {M1 M2} n m (Q : M1 -> M2 -> Prop) cx cy (A B : Attr3) :
    (forall i j p, A i j p <-> B i j p) -> SeqRI n m Q cx cy A -> SeqRI n m Q cx cy B.
  Proof.
    intros E ((Ex & U & S & Ce & P) & X).
    assert (EP : forall i p, proj3 A i p <-> proj3 B i p) by (intros i p; unfold proj3; split; intros (j & H); exists j; apply E, H).
    split; [|intros i j j' p p' H H'; apply E in H, H'; exact (X i j j' p p' H H')].
    split; [intros p L; destruct (Ex p L) as (i & j & H); exists i, j; apply E, H|].
    split; [intros i j p i' j' H H'; apply E in H, H'; exact (U i j p i' j' H H')|].
    split; [intros i p H; apply EP in H; exact (S i p H)|].
    split; [intros i p H; apply EP in H; exact (Ce i p H)|].
    intros i p a c H; apply EP in H; exact (P i p a c H).
  Qed.

  Variable c : forall k, nat -> option (C k).
  Variable sz : nat -> nat.

  Theorem seqri_N (Rs3 : nat -> Attr3) n :
    (forall k, k <= n -> SeqRI (sz k) (sz (S k)) (Pol k) (c k) (c (S k)) (Rs3 k)) ->
    SeqRI (sz 0) (sz (S n)) (polN n) (c 0) (c (S n)) (E3 Rs3 n).
  Proof.
    induction n as [|n IH]; intros H.
    - apply (seqri_ext _ _ _ _ _ (Rs3 0)); [intros i j p; symmetry; apply e3_zero|apply H; lia].
    - apply (seqri_ext _ _ _ _ _ (acomp3 (E3 Rs3 n) (Rs3 (S n)))); [intros i j p; symmetry; apply e3_acomp3|].
      apply (seqri_acomp (polN n) (Pol (S n)) (c 0) (c (S n)) (c (S (S n))) _ (sz (S n))); [apply IH; intros k L; apply H; lia|apply H; lia].
  Qed.

  Variable Xs : forall k, list (C k).

  Theorem listri_N (Rs : nat -> Attr) n :
    (forall k, k <= n -> ListRI (Pol k) (Xs k) (Xs (S k)) (Rs k)) -> ListRI (polN n) (Xs 0) (Xs (S n)) (acompN Rs n).
  Proof.
    induction n as [|n IH]; intros H; [apply H; lia|].
    exact (proj1 (listri_acomp _ _ _ _ _ _ _ (IH (fun k L => H k ltac:(lia))) (H (S n) (le_n _)))).
  Qed.
End NHops.
