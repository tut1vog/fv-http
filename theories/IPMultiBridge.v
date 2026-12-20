(** * IP75, IP77-IP80 (SD part) (file IPMultiBridge): SDTransMulti's chains as n-hop IP attribution

    Intent Preservation (IP), phase IV-C.  A bridge: it imports the
    frozen SD definitions (SDTransMulti's [Path], [srcN],
    [OwnerFaithful], [E2EOriginR], [E2EExclusiveR], [RelN]; SDAudit's
    [HopSpec], [Conforms], [seq], [RequestIntegrity]) and changes
    nothing in them.  No separate multi-hop semantics is introduced: the
    end-to-end attribution is defined from SD's own [Path].

    IP75, the correspondence.  A chain [H k] (carriers [U k]) with
    sources [src k] (writer id of hop [S k] -> commit position of hop
    [k]).
    - [Seg3 k i j p := Own (H (S k)) p j /\ src k j = Some i]: segment
      [k] as a ternary attribution (IPSDBridge.Origin3 of the segment,
      for any carrier); [SegP k]: its binary projection.
    - [E2E3 n i j p := Own (H (S n)) p j /\ Path H src n j i]: the
      end-to-end attribution SD's [Path] gives (source commit on hop
      0, last writer id, final commit on hop [S n]); [E2EP n]: its
      projection.
    - [e2e3_e3]: [E2E3 n] is exactly IPPathN.E3 of the segments, i.e.
      [Path] is the IP path through every intermediate (writer id,
      position) pair; [e2ep_acompN]: [E2EP n] is the n-fold composite
      IPPathN.acompN of the per-segment attributions.  No hypothesis.
    - [e2e3_srcN]: under [OwnerFaithful] (SDTransMulti.srcN_path),
      [E2E3 n] is the single-segment [Origin3] shape for the composite
      source map [srcN n]; IPInstance8.srcN_needs_faithful: without it
      they differ.
    - [e2e_origin_r_iff]: [E2EOriginR n] is [OExistsIn] (shared
      witness, source anchored on hop 0) of [E2EP n];
      [e2e_exclusive_r_iff]: [E2EExclusiveR n] is [OExcl (E2EP n)];
      both exact, no hypothesis (the n-hop forms of
      IPSDBridge.e2e_origin_iff and e2e_exclusive_iff, which are the
      case of one segment: [seg_origin_iff], [seg_exclusive_iff]).
    - [e2e_origin_r_srcN], [e2e_exclusive_r_srcN]: under
      [OwnerFaithful], the relational end-to-end statements are SD's
      single-segment [E2EOrigin] / [E2EExclusive] of [srcN n].

    IP78 (SD), composition along the chain, with the abstract
    composition theorems doing the work:
    - [chain_origin_ip]: per-hop [E2EOrigin] gives [E2EOriginR] (through
      IPPathN.acompN_existsin: the source anchor of a hop is the bound
      the next composition needs);
    - [chain_exclusive_ip]: per-hop [E2EExclusive] gives [E2EExclusiveR]
      (IPPathN.acompN_excl);
    - [chain_unique_ip]: [WellAnchored] writers on hops [1 .. S n] give
      unique full paths (IPPathN.PathUnique3) and double uniqueness of
      the end-to-end attribution (the IP form of SDTransMulti.path_fun);
    - [chain_ri_e3]: per-hop [RequestIntegrity], each hop's commit
      contents [cr (S k)] being at once the final contents of segment
      [k] and the source contents of segment [S k], gives [Exclusive]
      and [SeqRI] of [E2E3 n] for the n-fold composite policy
      [IPSeqRIComp.polN]; [chain_ri]: under [OwnerFaithful] this is SD's
      own [RequestIntegrity] of the composite source map [srcN n];
      [chain2_ri_via]: for two hops, the actual middle commit content is
      the witness (level 3); [chain_ri_origin]: with [HopSI] of hop 0
      also [E2EOriginR] and [E2EExclusiveR];
    - [poln_reln]: [polN] is SD's [RelN] with [Mid = eq] (the reader of a
      hop takes what the writer wrote).

    IP77, three levels for [HopSpec]s.  Level 1: [Conforms (seq P Q) a
    c]; level 2: [mcomp (Conforms P) (Conforms Q) a c] (some intermediate
    request); level 3: along an execution, the actual middle request is
    the witness ([PairsInVia]).
    - [level3_level2], [level2_seq], [level3_seq]: (3) gives (2) gives (1);
    - [seq_not_level2]: (1) does not give (2) (SDAudit's [seq] forgets
      the intermediate [Preserve]; IPAuthBridge.seq_not_chain);
    - [level2_not_level3]: (2) does not give (3), with a uniquely
      determined middle position: the spec witness is [r_get], the actual
      middle request is [r_post];
    - [seq_level2_fixed]: (1) = (2) when each hop's authorisation fixes
      its kept fields ([IPAuth.AFixes]); [seq_level2_free]: this
      sufficient condition is not necessary ([hp_free]: (1) = (2) while
      [AFixes] fails).

    IP79 (SD).  [e2e_not_local_ip]: SD's SDChainInt.e2e_not_local, in
    the terms of this phase: an end-to-end [RequestIntegrity] holds on a
    chain whose middle hop [Hbad] has a boundary violation, and no
    request integrity of any segment into [Hbad] can hold
    (SDAudit.boundary_not_integrity): end-to-end integrity does not give
    per-hop integrity. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec SDGeneric SDTrans SDTransMulti SDSemPolicy SDAudit SDConsolidate SDChainInt.
From FvHttp Require Import IPIntent IPAuth IPBridge IPAuthBridge.
From FvHttp Require Import IPSeq IPSeqCount IPSeqIntent IPOrigin3 IPSeqCSI IPSDBridge IPAttrComp IPPathN IPSeqRIComp.
Import ListNotations.

(** ** IP75 *)
Section Chain.
  Variable U : nat -> Type.
  Variable H : forall k, hop (U k).
  Variable src : nat -> nat -> option nat.

  Definition Seg3 (k : nat) : Attr3 := fun i j p => Own (H (S k)) p j /\ src k j = Some i.
  Definition SegP (k : nat) : Attr := proj3 (Seg3 k).
  Definition E2E3 (n : nat) : Attr3 := fun i j p => Own (H (S n)) p j /\ Path H src n j i.
  Definition E2EP (n : nat) : Attr := proj3 (E2E3 n).

  Theorem e2e3_e3 n i j p : E2E3 n i j p <-> E3 Seg3 n i j p.
  Proof.
    revert i j p. induction n as [|n IH]; intros i j p; [rewrite e3_zero; reflexivity|].
    rewrite e3_acomp3. unfold E2E3, acomp3, Seg3. cbn [Path]. split.
    - intros (O & q & j' & E & O' & P). exists q, j'. split; [apply IH; exact (conj O' P)|exact (conj O E)].
    - intros (q & ja & HA & (O & E)). apply IH in HA as (O' & P). split; [exact O|]. exists q, ja. auto.
  Qed.

  Theorem e2ep_acompN n i p : E2EP n i p <-> acompN SegP n i p.
  Proof.
    rewrite <- (proj3_e3 Seg3 n i p). unfold E2EP, proj3. split; intros (j & Hj); exists j; apply e2e3_e3, Hj.
  Qed.

  Variable owner : nat -> nat -> option nat.

  Theorem e2e3_srcN n : OwnerFaithful H owner n ->
    forall i j p, E2E3 n i j p <-> Own (H (S n)) p j /\ srcN src owner n j = Some i.
  Proof. intros OF i j p. unfold E2E3. rewrite (srcN_path U H src owner n OF). reflexivity. Qed.

  Lemma own_at k p m : nth_error (hr (H k)) p = Some m -> forall j, Own (H k) p j <-> exists w, In w (hw (H k)) /\ w_id _ w = j /\ Owns m w.
  Proof.
    intros E j. split.
    - intros (m' & w & E' & Iw & Ew & Ow). rewrite E in E'. injection E' as <-. exists w. auto.
    - intros (w & Iw & Ew & Ow). exists m, w. auto.
  Qed.

  Theorem e2e_origin_r_iff n : E2EOriginR H src n <-> OExistsIn (length (hr (H (S n)))) (Anch0 (H 0)) (E2EP n).
  Proof.
    split.
    - intros Hr p L. destruct (nth_error (hr (H (S n))) p) as [m|] eqn:E; [|apply nth_error_None in E; lia].
      destruct (Hr m (nth_error_In _ _ E)) as (w & i & ma & wa & Iw & Ow & P & Ema & Iwa & Owa).
      exists i. split; [exists (w_id _ w); split; [apply (own_at _ p m E); exists w; auto|exact P]|]. exists ma, wa. auto.
    - intros Hx m Im. destruct (In_nth_error _ _ Im) as (p & E).
      assert (L : p < length (hr (H (S n)))) by (apply nth_error_Some; congruence).
      destruct (Hx p L) as (i & (j & O & P) & ma & wa & Ema & Iwa & Owa).
      apply (own_at _ p m E) in O as (w & Iw & <- & Ow). exists w, i, ma, wa. repeat (split; [assumption|]); assumption.
  Qed.

  Theorem e2e_exclusive_r_iff n : E2EExclusiveR H src n <-> OExcl (E2EP n).
  Proof.
    split.
    - intros X i k k' (j & (m & w & Ek & Iw & <- & Ow) & P) (j' & (m' & w' & Ek' & Iw' & <- & Ow') & P').
      exact (X k k' m m' w w' i Ek Ek' Iw Iw' Ow Ow' P P').
    - intros X k k' m m' w w' i Ek Ek' Iw Iw' Ow Ow' P P'.
      apply (X i); [exists (w_id _ w)|exists (w_id _ w')]; split; try assumption; [exists m, w|exists m', w']; auto.
  Qed.

  Theorem e2e_origin_r_acompN n : E2EOriginR H src n <-> OExistsIn (length (hr (H (S n)))) (Anch0 (H 0)) (acompN SegP n).
  Proof.
    rewrite e2e_origin_r_iff. unfold OExistsIn. split; intros Hx p L; destruct (Hx p L) as (i & R & A); exists i;
      (split; [apply e2ep_acompN, R|exact A]).
  Qed.

  Theorem e2e_exclusive_r_acompN n : E2EExclusiveR H src n <-> OExcl (acompN SegP n).
  Proof.
    rewrite e2e_exclusive_r_iff. split; apply oexcl_antimono; intros i p; apply e2ep_acompN.
  Qed.

  Theorem e2e_origin_r_srcN n : OwnerFaithful H owner n -> (E2EOriginR H src n <-> E2EOrigin (H 0) (H (S n)) (srcN src owner n)).
  Proof.
    intros OF. split.
    - intros Hr m Im. destruct (Hr m Im) as (w & i & ma & wa & Iw & Ow & P & Ema & Iwa & Owa).
      exists i, ma, wa. split; [exists w; split; [exact Iw|split; [exact Ow|apply (srcN_path U H src owner n OF); assumption]]|]. auto.
    - intros Ho m Im. destruct (Ho m Im) as (i & ma & wa & (w & Iw & Ow & Es) & Ema & Iwa & Owa).
      exists w, i, ma, wa. apply (srcN_path U H src owner n OF) in Es. repeat (split; [assumption|]); assumption.
  Qed.

  Theorem e2e_exclusive_r_srcN n : OwnerFaithful H owner n -> (E2EExclusiveR H src n <-> E2EExclusive (H (S n)) (srcN src owner n)).
  Proof.
    intros OF. split.
    - intros X k k' m m' i Ek Ek' (w & Iw & Ow & Es) (w' & Iw' & Ow' & Es').
      apply (srcN_path U H src owner n OF) in Es, Es'. exact (X k k' m m' w w' i Ek Ek' Iw Iw' Ow Ow' Es Es').
    - intros X k k' m m' w w' i Ek Ek' Iw Iw' Ow Ow' P P'. apply (X k k' m m' i Ek Ek').
      + exists w. split; [exact Iw|split; [exact Ow|apply (srcN_path U H src owner n OF); assumption]].
      + exists w'. split; [exact Iw'|split; [exact Ow'|apply (srcN_path U H src owner n OF); assumption]].
  Qed.

  (** One segment, any carrier. *)
  Theorem seg_origin_iff k : E2EOrigin (H k) (H (S k)) (src k) <-> OExistsIn (length (hr (H (S k)))) (Anch0 (H k)) (SegP k).
  Proof.
    split.
    - intros Ho p L. destruct (nth_error (hr (H (S k))) p) as [m|] eqn:E; [|apply nth_error_None in E; lia].
      destruct (Ho m (nth_error_In _ _ E)) as (i & ma & wa & (w & Iw & Ow & Es) & Ema & Iwa & Owa).
      exists i. split; [exists (w_id _ w); split; [apply (own_at _ p m E); exists w; auto|exact Es]|]. exists ma, wa. auto.
    - intros Hx m Im. destruct (In_nth_error _ _ Im) as (p & E).
      assert (L : p < length (hr (H (S k)))) by (apply nth_error_Some; congruence).
      destruct (Hx p L) as (i & (j & O & Es) & ma & wa & Ema & Iwa & Owa).
      apply (own_at _ p m E) in O as (w & Iw & <- & Ow). exists i, ma, wa. split; [exists w; auto|]. auto.
  Qed.

  Theorem seg_exclusive_iff k : E2EExclusive (H (S k)) (src k) <-> OExcl (SegP k).
  Proof.
    split.
    - intros X i p p' (j & (m & w & Ep & Iw & <- & Ow) & Es) (j' & (m' & w' & Ep' & Iw' & <- & Ow') & Es').
      apply (X p p' m m' i Ep Ep'); [exists w|exists w']; auto.
    - intros X p p' m m' i Ep Ep' (w & Iw & Ow & Es) (w' & Iw' & Ow' & Es').
      apply (X i); [exists (w_id _ w)|exists (w_id _ w')]; split; try assumption; [exists m, w|exists m', w']; auto.
  Qed.

  (** ** IP78 (SD): composition along the chain *)
  Theorem chain_origin_ip n : (forall k, k <= n -> E2EOrigin (H k) (H (S k)) (src k)) -> E2EOriginR H src n.
  Proof.
    intros Ho. apply e2e_origin_r_acompN.
    apply (acompN_existsin SegP (fun k => length (hr (H k))) (fun k => Anch0 (H k)) n).
    - intros k L. apply seg_origin_iff, Ho, L.
    - intros k _ j A. exact (anch0_valid (H k) j A).
  Qed.

  Theorem chain_exclusive_ip n : (forall k, k <= n -> E2EExclusive (H (S k)) (src k)) -> E2EExclusiveR H src n.
  Proof.
    intros X. apply e2e_exclusive_r_acompN, acompN_excl. intros k L. apply seg_exclusive_iff, X, L.
  Qed.

  Theorem seg3_o3unique k : WellAnchored _ (hw (H (S k))) -> O3Unique (Seg3 k).
  Proof.
    intros WA. apply wunique_srcfun.
    - intros i j p i' j' (O & _) (O' & _). exact (own_unique _ (H (S k)) WA p j' j O' O).
    - intros i i' j p p' (_ & E) (_ & E'). congruence.
  Qed.

  Theorem chain_unique_ip n :
    (forall k, 1 <= k <= S n -> WellAnchored _ (hw (H k))) -> PathUnique3 Seg3 n /\ O3Unique (E2E3 n).
  Proof.
    intros WA. assert (P : PathUnique3 Seg3 n) by (apply pathunique_segs; intros q L; apply seg3_o3unique, WA; lia).
    split; [exact P|]. intros i j p i' j' A B. apply e2e3_e3 in A, B. exact (pathunique_e3 Seg3 n P i j p i' j' A B).
  Qed.
End Chain.

Arguments Seg3 {U}. Arguments SegP {U}. Arguments E2E3 {U}. Arguments E2EP {U}.

(** ** IP78 (SD): request integrity along a chain of [nat] hops *)
Section NatChain.
  Variable H : nat -> hop nat.
  Variable src : nat -> nat -> option nat.
  Variable C : nat -> Type.
  Variable cr : forall k, nat -> option (C k).
  Variable Pol : forall k, C k -> C (S k) -> Prop.

  Theorem seg3_origin3 k i j p : Seg3 (U := fun _ => nat) H src k i j p <-> Origin3 (H (S k)) (src k) i j p.
  Proof. reflexivity. Qed.

  Theorem poln_reln n a c : polN C Pol n a c <-> RelN (CR := C) (CW := C) Pol (fun k => @eq (C k)) n a c.
  Proof.
    revert c. induction n as [|n IH]; intros c; [reflexivity|]. cbn [polN RelN]. unfold mcomp. split.
    - intros (b & A & B). exists b, b. split; [apply IH, A|auto].
    - intros (b & b' & A & <- & B). exists b. split; [apply IH, A|exact B].
  Qed.

  Theorem chain_ri_e3 n :
    (forall k, k <= n -> RequestIntegrity (H k) (H (S k)) (src k) (cr k) (cr (S k)) (Pol k)) ->
    Exclusive (hr (H (S n))) /\
    SeqRI (length (hr (H 0))) (length (hr (H (S n)))) (polN C Pol n) (cr 0) (cr (S n)) (E2E3 (U := fun _ => nat) H src n).
  Proof.
    intros R. split; [exact (proj1 (proj1 (ri_ternary _ _ _ _ _ _) (R n (le_n n))))|].
    apply (seqri_ext _ _ _ _ _ (E3 (Seg3 (U := fun _ => nat) H src) n)); [intros i j p; symmetry; apply e2e3_e3|].
    apply (seqri_N C Pol cr (fun k => length (hr (H k)))). intros k L.
    exact (proj2 (proj1 (ri_ternary _ _ _ _ _ _) (R k L))).
  Qed.

  Variable owner : nat -> nat -> option nat.

  Theorem chain_ri n :
    OwnerFaithful (U := fun _ => nat) H owner n ->
    (forall k, k <= n -> RequestIntegrity (H k) (H (S k)) (src k) (cr k) (cr (S k)) (Pol k)) ->
    RequestIntegrity (H 0) (H (S n)) (srcN src owner n) (cr 0) (cr (S n)) (polN C Pol n).
  Proof.
    intros OF R. destruct (chain_ri_e3 n R) as (X & Sq). apply ri_ternary. split; [exact X|].
    apply (seqri_ext _ _ _ _ _ (E2E3 (U := fun _ => nat) H src n)); [|exact Sq].
    intros i j p. rewrite (e2e3_srcN (fun _ => nat) H src owner n OF). reflexivity.
  Qed.

  Theorem chain2_ri_via :
    (forall k, k <= 1 -> RequestIntegrity (H k) (H (S k)) (src k) (cr k) (cr (S k)) (Pol k)) ->
    PairsInVia (Pol 0) (Pol 1) (cr 0) (cr 1) (cr 2) (SegP (U := fun _ => nat) H src 0) (SegP (U := fun _ => nat) H src 1).
  Proof.
    intros R. apply (seqri_acomp_via (Pol 0) (Pol 1) (cr 0) (cr 1) (cr 2) (length (hr (H 0))) (length (hr (H 1))) (length (hr (H 2)))).
    - exact (proj2 (proj1 (ri_ternary _ _ _ _ _ _) (R 0 ltac:(lia)))).
    - exact (proj2 (proj1 (ri_ternary _ _ _ _ _ _) (R 1 ltac:(lia)))).
  Qed.

  Theorem chain_ri_origin n :
    HopSI (H 0) ->
    (forall k, k <= n -> RequestIntegrity (H k) (H (S k)) (src k) (cr k) (cr (S k)) (Pol k)) ->
    E2EOriginR (U := fun _ => nat) H src n /\ E2EExclusiveR (U := fun _ => nat) H src n.
  Proof.
    intros S0 R. split.
    - apply chain_origin_ip. intros k L. destruct (R k L) as (_ & _ & _ & I).
      eapply csi_e2e; [|exact I].
      destruct k as [|k]; [exact S0|]. exact (proj1 (R k ltac:(lia))).
    - apply chain_exclusive_ip. intros k L. exact (proj1 (proj2 (proj2 (R k L)))).
  Qed.
End NatChain.

(** ** IP77: three levels for [HopSpec]s *)
Theorem level2_seq (P Q : HopSpec) a c : mcomp (Conforms P) (Conforms Q) a c -> Conforms (seq P Q) a c.
Proof. intros (b & A & B). exact (conforms_seq P Q a b c A B). Qed.

Theorem level3_level2 (P Q : HopSpec) cx cy cz R1 R2 :
  PairsInVia (Conforms P) (Conforms Q) cx cy cz R1 R2 -> PairsInF (mcomp (Conforms P) (Conforms Q)) cx cz (acomp R1 R2).
Proof. apply via_mcomp. Qed.

Theorem level3_seq (P Q : HopSpec) cx cy cz R1 R2 :
  PairsInVia (Conforms P) (Conforms Q) cx cy cz R1 R2 -> PairsInF (Conforms (seq P Q)) cx cz (acomp R1 R2).
Proof. intros V. apply (pinf_mono _ _ cx cz _ (level2_seq P Q)), (level3_level2 P Q cx cy cz R1 R2 V). Qed.

Theorem seq_not_level2 :
  Conforms (seq hp_post hp_get) r_get r_get /\ ~ mcomp (Conforms hp_post) (Conforms hp_get) r_get r_get.
Proof. exact seq_not_chain. Qed.

(** No kept field, every rewrite authorised: [Conforms] keeps only method, target and body. *)
Definition hp_free : HopSpec := {| keep := fun _ => false; auth := fun _ _ => True |}.

Theorem level2_not_level3 :
  PairsInF (mcomp (Conforms hp_free) (Conforms hp_free)) (nth_error [r_get]) (nth_error [r_get]) (acomp (rdiag 1) (rdiag 1)) /\
  Bij 1 1 (rdiag 1) /\
  ~ PairsInVia (Conforms hp_free) (Conforms hp_free) (nth_error [r_get]) (nth_error [r_post]) (nth_error [r_get]) (rdiag 1) (rdiag 1) /\
  ~ PairsInF (Conforms hp_free) (nth_error [r_get]) (nth_error [r_post]) (rdiag 1).
Proof.
  split; [|split; [exact (bij_rdiag 1)|split]].
  - intros i k a c (j & (<- & L) & (<- & _)) Ea Ec. destruct i as [|i]; [|lia]. cbn in Ea, Ec. injection Ea as <-. injection Ec as <-.
    exists r_get. split; split; solve [apply preserve_refl|exact I].
  - intros V. destruct (V 0 0 0 r_get r_get ltac:(unfold rdiag; lia) ltac:(unfold rdiag; lia) eq_refl eq_refl) as (b & Eb & (Pr & _) & _).
    cbn in Eb. injection Eb as <-. exact (post_not_get _ (preserve_sym _ _ _ Pr)).
  - intros Pi. destruct (Pi 0 0 r_get r_post ltac:(unfold rdiag; lia) eq_refl eq_refl) as (Pr & _).
    exact (post_not_get _ (preserve_sym _ _ _ Pr)).
Qed.

Theorem seq_level2_fixed (P Q : HopSpec) :
  AFixes (obs_preserve (keep P)) (auth P) -> AFixes (obs_preserve (keep Q)) (auth Q) ->
  forall a c, Conforms (seq P Q) a c -> mcomp (Conforms P) (Conforms Q) a c.
Proof.
  intros FP FQ a c (_ & b & A & B). exists b. split; [apply (conforms_fixed P FP), A|apply (conforms_fixed Q FQ), B].
Qed.

Theorem seq_level2_free :
  (forall a c, Conforms (seq hp_free hp_free) a c <-> mcomp (Conforms hp_free) (Conforms hp_free) a c) /\
  ~ AFixes (obs_preserve (keep hp_free)) (auth hp_free).
Proof.
  split.
  - intros a c. split; [|apply level2_seq]. intros (Pr & _). exists a. split; split; try exact I; [apply preserve_refl|exact Pr].
  - intros F. exact (post_not_get _ (preserve_sym _ _ _ (F r_get r_post I))).
Qed.

(** ** IP79 (SD) *)
Theorem e2e_not_local_ip :
  RequestIntegrity Hna Hna s2 c0r cf_good (Preserve Kreq) /\ BoundaryViolation Hbad /\
  (forall (UA CA CF : Type) (H0 : hop UA) s (c0 : nat -> option CA) (cf : nat -> option CF) (Pol : CA -> CF -> Prop),
     ~ RequestIntegrity H0 Hbad s c0 cf Pol).
Proof.
  destruct e2e_not_local as (R & V & _). split; [exact R|]. split; [exact V|].
  intros UA CA CF H0 s c0 cf Pol. exact (boundary_not_integrity H0 Hbad s c0 cf Pol V).
Qed.
