(** * IP70 (file IPInstance7): separations, minimality and non-vacuity of the SD-IP correspondence

    Intent Preservation (IP), phase IV-B.  A bridge (it builds small SD
    hops, reusing SDAudit's [H0a], [Hna] and SDConsolidate's [Hx], [s2],
    [c0r], [cf_good]); no SD definition is changed.

    Hops added here: [Hdup] (one reader message owned by two writers with
    ids 0 and 1 on the same anchor: not [WellAnchored]) and [H0u] (one
    reader message, no writer: not [HopSI]).

    Projection loss and writer uniqueness (IP66, owner's warning 1).
    - [proj_loss_sd]: on [Hdup] with every writer sent to source 0, the
      projection [OriginP] is the identity on one position (existence,
      uniqueness, exclusivity, well-formedness, contents all hold, also
      [Exclusive] and [E2EExclusive]), but SD's double uniqueness fails,
      so [CommitSemIntegrity] and [RequestIntegrity] fail.  This is the
      witness that [WellAnchored] cannot be dropped from
      IPSDBridge.ri_lists / [ri_binary].
    - [hx_lossless_not_ri]: on [Hx] (not [WellAnchored]) the projection is
      lossless ([WUnique] holds) and every attribution property holds,
      but [Exclusive (hr Hx)] fails: [WellAnchored] cannot be weakened
      to [WUnique] without keeping [Exclusive] (IPSDBridge.ri_wunique).
    - [ri_not_attributional]: [Hna] and [Hx] induce the same ternary
      attribution, have the same lengths and contents, and differ on
      [RequestIntegrity]: no property of the ternary attribution
      (invariant under extensional equality) is equivalent to it on all
      hops; [Exclusive] is a boundary fact below the attribution.

    IP64, [E2EOrigin] against [OExists].
    - [srcvalid_needed]: sources beyond the source hop ([s_shift]):
      [OExists], [OUnique], [OExcl], content existence hold, source
      validity fails, [E2EOrigin] and [CommitSemIntegrity] fail
      (although [HopSI H0a] holds);
    - [oexists_not_e2e_anch]: valid sources on a source hop without
      writers ([H0u]): [OExists], [OUnique], validity hold, [E2EOrigin]
      fails, while [RequestIntegrity] holds: [RequestIntegrity] does not
      contain source anchoring;
    - [e2e_not_srcin]: on [Hdup] one writer sends to a valid anchored
      source, the other to 5: [E2EOrigin] holds, source validity of the
      attribution and [OUnique] fail (shared witness without
      uniqueness).

    IP67/IP68, each conjunct and hypothesis.
    - [cexists_needed]: no source content: every other conjunct holds and
      [PairsInF] holds even for the empty policy; [CommitSemIntegrity]
      fails;
    - [oexists_needed], [oexcl_needed], [policy_needed]: on lists, all
      conjuncts of IPSDBridge.ri_lists_min but one hold and
      [RequestIntegrity] fails;
    - [ri_lists_needs_wf], [ri_lists_needs_lx], [ri_lists_needs_ly],
      [ri_lists_needs_wa], [ri_lists_needs_wa_excl]: the right side of
      [ri_lists] holds and [RequestIntegrity] fails when, respectively,
      [AttrWF], the length of [X], the length of [Y], [WellAnchored]
      (two ways) is missing; [ri_identity_needs_wa]: the same for
      IPSDBridge.ri_identity.

    Not part of it: [ri_not_cover] (a dropped input), [ri_not_order]
    (an exchange, contents follow identity; the attribution is a
    bijection).

    [ip7_nonvacuous]: [RequestIntegrity], [SeqRI], [SeqCSIPlus] and
    [IdASound] hold on a two-message bool execution and fail when one
    content changes. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import SDGeneric SDTrans SDTransMulti SDSemPolicy SDAudit SDConsolidate.
From FvHttp Require Import IPSeq IPSeqAuth IPSeqCount IPSeqBridge IPOrigin3 IPSeqCSI IPSeqIntent IPSDBridge.
Import ListNotations.

(** ** Hops *)
Definition Hdup : hop nat := Hop [WM 0 0 (fu 0); WM 1 0 (fu 0)] [RM 0 (fu 0)].
Definition H0u : hop nat := Hop [] [RM 0 (fu 0)].

Lemma owns_fu (j a : nat) : Owns (RM a (fu 0)) (WM j a (fu 0)).
Proof. split; [reflexivity|intros u H; exact H]. Qed.

Lemma own_h0a p j : Own H0a p j <-> p = j /\ p < 1.
Proof.
  split.
  - intros (m & w & E & Iw & <- & _). destruct p as [|p]; cbn in E; [|destruct p; discriminate].
    destruct Iw as [<-|[]]. cbn. lia.
  - intros (<- & L). destruct p as [|p]; [|lia]. exists (RM 0 (fu 0)), (WM 0 0 (fu 0)). repeat split; cbn; auto.
Qed.

Lemma own_hdup p j : Own Hdup p j <-> p = 0 /\ j <= 1.
Proof.
  split.
  - intros (m & w & E & Iw & <- & _). destruct p as [|p]; cbn in E; [|destruct p; discriminate].
    destruct Iw as [<-|[<-|[]]]; cbn; lia.
  - intros (-> & L). exists (RM 0 (fu 0)). destruct j as [|[|j]]; [exists (WM 0 0 (fu 0))|exists (WM 1 0 (fu 0))|lia];
      (split; [reflexivity|]); (split; [cbn; auto|]); (split; [reflexivity|apply owns_fu]).
Qed.

(** A hop whose ownership is the identity on its first [k] positions. *)
Lemma originp_diag (Hn : hop nat) k s :
  (forall p j, Own Hn p j <-> p = j /\ p < k) -> forall i p, OriginP Hn s i p <-> p < k /\ s p = Some i.
Proof.
  intros O i p. unfold OriginP, proj3, Origin3. split.
  - intros (j & Oj & S). apply O in Oj as (<- & L). auto.
  - intros (L & S). exists p. split; [apply O; auto|exact S].
Qed.

Lemma originp_hdup s i p : OriginP Hdup s i p <-> p = 0 /\ (s 0 = Some i \/ s 1 = Some i).
Proof.
  unfold OriginP, proj3, Origin3. split.
  - intros (j & Oj & S). apply own_hdup in Oj as (-> & L). destruct j as [|[|j]]; [auto|auto|lia].
  - intros (-> & [S|S]); [exists 0|exists 1]; (split; [apply own_hdup; lia|exact S]).
Qed.

Lemma h0a_wa : WellAnchored _ (hw H0a).
Proof. intros w w' [<-|[]] [<-|[]] _. reflexivity. Qed.

Lemma excl_one {U} (m : rmsg U) : Exclusive [m].
Proof.
  intros j k a b Ej Ek _. destruct j as [|j]; [|destruct j; discriminate]. destruct k as [|k]; [reflexivity|destruct k; discriminate].
Qed.

Definition s0 : nat -> option nat := fun _ => Some 0.
Definition s_shift (j : nat) : option nat := Some (S j).
Definition s_two (j : nat) : option nat := match j with 0 => Some 0 | _ => Some 5 end.
Definition s_swap (j : nat) : option nat := match j with 0 => Some 1 | 1 => Some 0 | _ => None end.
Definition Ttrue {A B} : A -> B -> Prop := fun _ _ => True.

Ltac origp := repeat match goal with
  | H : OriginP Hna _ _ _ |- _ => apply (originp_diag Hna 2 _ own_hna) in H as [? ?]
  | H : OriginP Hx _ _ _ |- _ => apply (originp_diag Hx 2 _ own_hx) in H as [? ?]
  | H : OriginP H0a _ _ _ |- _ => apply (originp_diag H0a 1 _ own_h0a) in H as [? ?]
  | H : OriginP Hdup _ _ _ |- _ => apply originp_hdup in H as [? ?]
  | |- OriginP Hna _ _ _ => apply (originp_diag Hna 2 _ own_hna)
  | |- OriginP Hx _ _ _ => apply (originp_diag Hx 2 _ own_hx)
  | |- OriginP H0a _ _ _ => apply (originp_diag H0a 1 _ own_h0a)
  | |- OriginP Hdup _ _ _ => apply originp_hdup
  end.

Lemma s2_lt p i : p < 2 -> s2 p = Some i -> i = p.
Proof. intros L. unfold s2. destruct (Nat.ltb_spec p 2); [congruence|lia]. Qed.

Lemma s2_some p : p < 2 -> s2 p = Some p.
Proof. intros L. unfold s2. destruct (Nat.ltb_spec p 2); [reflexivity|lia]. Qed.

(** ** IP66: projection loss *)
Theorem proj_loss_sd :
  HopSI Hdup /\ Exclusive (hr Hdup) /\ E2EExclusive Hdup s0 /\ ~ WellAnchored _ (hw Hdup) /\
  AttrWF 1 1 (OriginP Hdup s0) /\ OExists 1 (OriginP Hdup s0) /\ OUnique (OriginP Hdup s0) /\ OExcl (OriginP Hdup s0) /\
  PairsIn Ttrue [tt] [tt] (OriginP Hdup s0) /\
  ~ O3Unique (Origin3 Hdup s0) /\ ~ WUnique (Origin3 Hdup s0) /\
  ~ CommitSemIntegrity _ _ _ H0a Hdup s0 (nth_error [tt]) (nth_error [tt]) Ttrue /\
  ~ RequestIntegrity H0a Hdup s0 (nth_error [tt]) (nth_error [tt]) Ttrue.
Proof.
  assert (O0 : Origin3 Hdup s0 0 0 0) by (split; [apply own_hdup; lia|reflexivity]).
  assert (O1 : Origin3 Hdup s0 0 1 0) by (split; [apply own_hdup; lia|reflexivity]).
  assert (NU : ~ O3Unique (Origin3 Hdup s0)) by (intros U; destruct (U 0 0 0 0 1 O0 O1) as [E _]; discriminate E).
  assert (NC : ~ CommitSemIntegrity _ _ _ H0a Hdup s0 (nth_error [tt]) (nth_error [tt]) Ttrue)
    by (intros C; exact (NU (csi_o3unique H0a Hdup s0 _ _ _ C))).
  split; [intros m [<-|[]]; exists (WM 0 0 (fu 0)); split; [cbn; auto|apply owns_fu]|].
  split; [apply excl_one|].
  split; [apply e2e_exclusive_iff; intros i p p' A B; origp; congruence|].
  split; [intros WA; pose proof (WA (WM 0 0 (fu 0)) (WM 1 0 (fu 0)) ltac:(cbn; auto) ltac:(cbn; auto) eq_refl) as E; discriminate E|].
  split; [intros i p H; origp; unfold s0 in *; destruct H0 as [E|E]; injection E as <-; lia|].
  split; [intros p L; exists 0; origp; unfold s0; split; [lia|auto]|].
  split; [intros i i' p A B; origp; unfold s0 in *; destruct H0 as [E|E], H2 as [E'|E']; congruence|].
  split; [intros i p p' A B; origp; congruence|].
  split; [intros i p x y _ _ _; exact I|].
  split; [exact NU|]. split; [intros W; specialize (W 0 0 0 0 1 O0 O1); discriminate W|].
  split; [exact NC|]. intros R. apply ri_general in R as (_ & _ & C). exact (NC C).
Qed.

Lemma originp_s2 (Hn : hop nat) :
  (forall p j, Own Hn p j <-> p = j /\ p < 2) -> forall i p, OriginP Hn s2 i p <-> i = p /\ p < 2.
Proof.
  intros O i p. rewrite (originp_diag Hn 2 s2 O). split; [intros (L & E); split; [exact (s2_lt p i L E)|exact L]|].
  intros (-> & L). split; [exact L|apply s2_some, L].
Qed.

Lemma s2_diag_props (Hn : hop nat) :
  (forall p j, Own Hn p j <-> p = j /\ p < 2) ->
  AttrWF 2 2 (OriginP Hn s2) /\ OExists 2 (OriginP Hn s2) /\ OUnique (OriginP Hn s2) /\ OExcl (OriginP Hn s2).
Proof.
  intros O. pose proof (originp_s2 Hn O) as E.
  split; [intros i p H; apply E in H; lia|]. split; [intros p L; exists p; apply E; auto|].
  split; [intros i i' p A B; apply E in A; apply E in B; lia|]. intros i p p' A B; apply E in A; apply E in B; lia.
Qed.

(** ** IP66, IP68: writer uniqueness without [WellAnchored], and [Exclusive] *)
Theorem hx_lossless_not_ri :
  ~ WellAnchored _ (hw Hx) /\ WUnique (Origin3 Hx s2) /\ ~ Exclusive (hr Hx) /\
  OExists 2 (OriginP Hx s2) /\ OUnique (OriginP Hx s2) /\ OExcl (OriginP Hx s2) /\
  SrcIn (fun i => i < length (hr Hna)) (OriginP Hx s2) /\ CExists c0r cf_good (OriginP Hx s2) /\
  PairsInF eq c0r cf_good (OriginP Hx s2) /\
  CommitSemIntegrity _ _ _ Hna Hx s2 c0r cf_good eq /\ E2EExclusive Hx s2 /\
  ~ RequestIntegrity Hna Hx s2 c0r cf_good eq.
Proof.
  destruct exclusive_needs_anchored as (_ & C & E & NW & NX). destruct (s2_diag_props Hx own_hx) as (_ & Ex & U & Xc).
  pose proof (originp_s2 Hx own_hx) as O.
  split; [exact NW|].
  split; [intros i j p i' j' (A & _) (B & _); apply own_hx in A as (<- & _); apply own_hx in B as (<- & _); reflexivity|].
  split; [exact NX|]. split; [exact Ex|]. split; [exact U|]. split; [exact Xc|].
  split; [intros i p H; apply O in H; cbn; lia|].
  split; [intros i p H; apply O in H as (-> & L); destruct p as [|[|p]]; [| |lia]; split; eexists; reflexivity|].
  split; [intros i p a c H A Cc; apply O in H as (-> & _); unfold cf_good in Cc; congruence|].
  split; [exact C|]. split; [exact E|]. intros R. apply ri_general in R as (X & _). exact (NX X).
Qed.

Theorem ri_not_attributional (P : Attr3 -> Prop) :
  (forall R R', (forall i j p, R i j p <-> R' i j p) -> P R -> P R') ->
  ~ (forall Hn : hop nat, length (hr Hn) = 2 -> (RequestIntegrity Hna Hn s2 c0r cf_good eq <-> P (Origin3 Hn s2))).
Proof.
  intros Ext H. destruct exclusive_needs_anchored as (_ & _ & _ & _ & NX).
  destruct corruption_strict as (_ & X & _ & _ & _ & _ & _ & E & C & _).
  assert (R : RequestIntegrity Hna Hna s2 c0r cf_good eq) by (apply ri_general; auto).
  apply (H Hna eq_refl) in R. apply (Ext _ (Origin3 Hx s2)) in R.
  - apply (H Hx eq_refl) in R. apply ri_general in R as (X' & _). exact (NX X').
  - intros i j p. unfold Origin3. rewrite own_hna, own_hx. reflexivity.
Qed.

(** ** IP64 *)
Lemma originp_shift i p : OriginP Hna s_shift i p <-> p < 2 /\ i = S p.
Proof. rewrite (originp_diag Hna 2 _ own_hna). unfold s_shift. split; intros (L & E); split; try exact L; congruence. Qed.

Lemma shift_not_valid : ~ SrcIn (fun i => i < length (hr H0a)) (OriginP Hna s_shift).
Proof. intros S. specialize (S 1 0 (proj2 (originp_shift 1 0) (conj (Nat.lt_0_succ 1) eq_refl))). cbn in S. lia. Qed.

Lemma shift_props :
  OExists 2 (OriginP Hna s_shift) /\ OUnique (OriginP Hna s_shift) /\ OExcl (OriginP Hna s_shift).
Proof.
  split; [intros p L; exists (S p); apply originp_shift; auto|].
  split; [intros i i' p A B; apply originp_shift in A as (_ & ->); apply originp_shift in B as (_ & ->); reflexivity|].
  intros i p p' A B. apply originp_shift in A as (_ & ->). apply originp_shift in B as (_ & E). lia.
Qed.

Lemma h0a_si : HopSI H0a.
Proof. intros m [<-|[]]. exists (WM 0 0 (fu 0)). split; [cbn; auto|apply owns_fu]. Qed.

Theorem srcvalid_needed :
  HopSI H0a /\ WellAnchored _ (hw Hna) /\ Exclusive (hr Hna) /\
  OExists 2 (OriginP Hna s_shift) /\ OUnique (OriginP Hna s_shift) /\ OExcl (OriginP Hna s_shift) /\
  CExists (fun _ => Some tt) (fun _ => Some tt) (OriginP Hna s_shift) /\
  ~ SrcIn (fun i => i < length (hr H0a)) (OriginP Hna s_shift) /\
  ~ E2EOrigin H0a Hna s_shift /\
  ~ CommitSemIntegrity _ _ _ H0a Hna s_shift (fun _ => Some tt) (fun _ => Some tt) Ttrue.
Proof.
  destruct shift_props as (E & U & Xc).
  split; [exact h0a_si|]. split; [exact hna_wa|]. split; [exact hna_excl|]. split; [exact E|]. split; [exact U|].
  split; [exact Xc|]. split; [intros i p _; split; eexists; reflexivity|]. split; [exact shift_not_valid|]. split.
  - intros EO. apply (e2e_unique_iff H0a Hna s_shift U) in EO as (_ & S).
    exact (shift_not_valid (srcin_mono _ _ _ (anch0_valid H0a) S)).
  - intros C. apply shift_not_valid, (origin3_wf H0a Hna s_shift), (csi_wf H0a Hna s_shift _ _ _ C).
Qed.

Theorem ri_lists_needs_wf :
  OExists 2 (OriginP Hna s_shift) /\ OUnique (OriginP Hna s_shift) /\ OExcl (OriginP Hna s_shift) /\
  PairsIn Ttrue [tt] [tt; tt] (OriginP Hna s_shift) /\ ~ AttrWF 1 2 (OriginP Hna s_shift) /\
  ~ RequestIntegrity H0a Hna s_shift (nth_error [tt]) (nth_error [tt; tt]) Ttrue.
Proof.
  destruct shift_props as (E & U & Xc). split; [exact E|]. split; [exact U|]. split; [exact Xc|].
  split; [intros i j x y _ _ _; exact I|]. split.
  - intros W. apply shift_not_valid. intros i p H. exact (proj1 (W i p H)).
  - intros R. apply ri_general in R as (_ & _ & C). apply shift_not_valid, (origin3_wf H0a Hna s_shift), (csi_wf H0a Hna s_shift _ _ _ C).
Qed.

Lemma originp_h0a_s0 i p : OriginP H0a s0 i p <-> i = 0 /\ p = 0.
Proof. rewrite (originp_diag H0a 1 _ own_h0a). unfold s0. split; [intros (L & E); split; [congruence|lia]|intros (-> & ->); auto]. Qed.

Theorem oexists_not_e2e_anch :
  ~ HopSI H0u /\ OExists 1 (OriginP H0a s0) /\ OUnique (OriginP H0a s0) /\
  SrcIn (fun i => i < length (hr H0u)) (OriginP H0a s0) /\ ~ E2EOrigin H0u H0a s0 /\
  RequestIntegrity H0u H0a s0 (nth_error [tt]) (nth_error [tt]) Ttrue.
Proof.
  split; [intros SI; destruct (SI (RM 0 (fu 0)) (or_introl eq_refl)) as (w & [] & _)|].
  split; [intros p L; exists 0; apply originp_h0a_s0; lia|].
  split; [intros i i' p A B; apply originp_h0a_s0 in A as (-> & _); apply originp_h0a_s0 in B as (-> & _); reflexivity|].
  split; [intros i p H; apply originp_h0a_s0 in H as (-> & _); cbn; lia|].
  split; [intros EO; destruct (EO (RM 0 (fu 0)) (or_introl eq_refl)) as (i & ma & wa & _ & _ & [] & _)|].
  apply (ri_lists H0u H0a s0 [tt] [tt] eq_refl eq_refl Ttrue h0a_wa).
  split; [intros i p H; apply originp_h0a_s0 in H; cbn; lia|].
  split; [intros p L; exists 0; apply originp_h0a_s0; cbn in L; lia|].
  split; [intros i i' p A B; apply originp_h0a_s0 in A as (-> & _); apply originp_h0a_s0 in B as (-> & _); reflexivity|].
  split; [intros i p p' A B; apply originp_h0a_s0 in A as (_ & ->); apply originp_h0a_s0 in B as (_ & ->); reflexivity|].
  intros i j x y _ _ _. exact I.
Qed.

Theorem e2e_not_srcin :
  E2EOrigin H0a Hdup s_two /\ ~ SrcIn (fun i => i < length (hr H0a)) (OriginP Hdup s_two) /\
  ~ SrcIn (Anch0 H0a) (OriginP Hdup s_two) /\ ~ OUnique (OriginP Hdup s_two).
Proof.
  assert (O5 : OriginP Hdup s_two 5 0) by (apply originp_hdup; split; [reflexivity|right; reflexivity]).
  assert (O0 : OriginP Hdup s_two 0 0) by (apply originp_hdup; split; [reflexivity|left; reflexivity]).
  split; [|split; [intros S; specialize (S 5 0 O5); cbn in S; lia|split]].
  - apply e2e_origin_iff. intros p L. cbn in L. assert (p = 0) as -> by lia. exists 0. split; [exact O0|].
    exists (RM 0 (fu 0)), (WM 0 0 (fu 0)). split; [reflexivity|]. split; [cbn; auto|apply owns_fu].
  - intros S. pose proof (anch0_valid H0a 5 (S 5 0 O5)) as L. cbn in L. lia.
  - intros U. specialize (U 0 5 0 O0 O5). discriminate U.
Qed.

(** ** IP67, IP68: each conjunct *)
Theorem cexists_needed :
  OExists 2 (OriginP Hna s2) /\ O3Unique (Origin3 Hna s2) /\ SrcIn (fun i => i < length (hr Hna)) (OriginP Hna s2) /\
  OExcl (OriginP Hna s2) /\ PairsInF (fun _ _ => False) (fun _ => @None unit) (fun _ => Some tt) (OriginP Hna s2) /\
  ~ CExists (fun _ => @None unit) (fun _ => Some tt) (OriginP Hna s2) /\
  ~ CommitSemIntegrity _ _ _ Hna Hna s2 (fun _ => @None unit) (fun _ => Some tt) Ttrue.
Proof.
  destruct (s2_diag_props Hna own_hna) as (W & E & _ & Xc). pose proof (originp_s2 Hna own_hna) as O.
  assert (NC : ~ CExists (fun _ => @None unit) (fun _ => Some tt) (OriginP Hna s2)).
  { intros C. destruct (C 0 0 (proj2 (O 0 0) (conj eq_refl (Nat.lt_0_succ 1)))) as [(a & A) _]. discriminate A. }
  split; [exact E|]. split; [exact (wa_o3unique Hna s2 hna_wa)|]. split; [intros i p H; exact (proj1 (W i p H))|].
  split; [exact Xc|]. split; [intros i p a c _ A _; discriminate A|]. split; [exact NC|].
  intros C. exact (NC (proj2 (csi_wf Hna Hna s2 _ _ _ C))).
Qed.

Theorem oexists_needed :
  AttrWF 2 2 (OriginP Hna (fun _ => None)) /\ OUnique (OriginP Hna (fun _ => None)) /\ OExcl (OriginP Hna (fun _ => None)) /\
  PairsIn eq [true; false] [true; false] (OriginP Hna (fun _ => None)) /\ ~ OExists 2 (OriginP Hna (fun _ => None)) /\
  ~ RequestIntegrity Hna Hna (fun _ => None) (nth_error [true; false]) (nth_error [true; false]) eq.
Proof.
  assert (N : forall i p, ~ OriginP Hna (fun _ => None) i p) by (intros i p (j & _ & S); discriminate S).
  assert (NE : ~ OExists 2 (OriginP Hna (fun _ => None))) by (intros E; destruct (E 0 ltac:(lia)) as (i & H); exact (N i 0 H)).
  split; [intros i p H; destruct (N i p H)|]. split; [intros i i' p H; destruct (N i p H)|].
  split; [intros i p p' H; destruct (N i p H)|]. split; [intros i p x y H; destruct (N i p H)|]. split; [exact NE|].
  intros R. apply (ri_lists_min Hna Hna _ [true; false] [true; false] eq_refl eq_refl eq hna_wa) in R as (_ & E & _). exact (NE E).
Qed.

Lemma originp_hna_s0 i p : OriginP Hna s0 i p <-> i = 0 /\ p < 2.
Proof. rewrite (originp_diag Hna 2 _ own_hna). unfold s0. split; [intros (L & E); split; [congruence|exact L]|intros (-> & L); auto]. Qed.

Theorem oexcl_needed :
  AttrWF 2 2 (OriginP Hna s0) /\ OExists 2 (OriginP Hna s0) /\ OUnique (OriginP Hna s0) /\
  PairsIn eq [true; false] [true; true] (OriginP Hna s0) /\ ~ OExcl (OriginP Hna s0) /\
  ~ RequestIntegrity Hna Hna s0 (nth_error [true; false]) (nth_error [true; true]) eq.
Proof.
  assert (NX : ~ OExcl (OriginP Hna s0)).
  { intros X. specialize (X 0 0 1 ltac:(apply originp_hna_s0; lia) ltac:(apply originp_hna_s0; lia)). discriminate X. }
  split; [intros i p H; apply originp_hna_s0 in H; lia|]. split; [intros p L; exists 0; apply originp_hna_s0; lia|].
  split; [intros i i' p A B; apply originp_hna_s0 in A as (-> & _); apply originp_hna_s0 in B as (-> & _); reflexivity|].
  split; [intros i p x y H Ex Ey; apply originp_hna_s0 in H as (-> & L); destruct p as [|[|p]]; [| |lia]; cbn in Ex, Ey; congruence|].
  split; [exact NX|].
  intros R. apply (ri_lists_min Hna Hna _ [true; false] [true; true] eq_refl eq_refl eq hna_wa) in R as (_ & _ & X & _). exact (NX X).
Qed.

Theorem policy_needed :
  AttrWF 2 2 (OriginP Hna s2) /\ OExists 2 (OriginP Hna s2) /\ OUnique (OriginP Hna s2) /\ OExcl (OriginP Hna s2) /\
  ~ PairsIn eq [true; false] [true; true] (OriginP Hna s2) /\
  ~ RequestIntegrity Hna Hna s2 (nth_error [true; false]) (nth_error [true; true]) eq.
Proof.
  destruct (s2_diag_props Hna own_hna) as (W & E & U & Xc). pose proof (originp_s2 Hna own_hna) as O.
  assert (NP : ~ PairsIn eq [true; false] [true; true] (OriginP Hna s2)).
  { intros P. specialize (P 1 1 false true (proj2 (O 1 1) (conj eq_refl (Nat.lt_succ_diag_r 1))) eq_refl eq_refl). discriminate P. }
  repeat (split; [assumption|]).
  intros R. apply (ri_lists_min Hna Hna _ [true; false] [true; true] eq_refl eq_refl eq hna_wa) in R as (_ & _ & _ & P). exact (NP P).
Qed.

(** ** IP68: each hypothesis of [ri_lists] *)
Definition s1 : nat -> option nat := fun _ => Some 1.

Theorem ri_lists_needs_lx :
  length [tt; tt] <> length (hr H0a) /\ length [tt] = length (hr H0a) /\ WellAnchored _ (hw H0a) /\
  AttrWF 2 1 (OriginP H0a s1) /\ OExists 1 (OriginP H0a s1) /\ OUnique (OriginP H0a s1) /\ OExcl (OriginP H0a s1) /\
  PairsIn Ttrue [tt; tt] [tt] (OriginP H0a s1) /\
  ~ RequestIntegrity H0a H0a s1 (nth_error [tt; tt]) (nth_error [tt]) Ttrue.
Proof.
  assert (O : forall i p, OriginP H0a s1 i p <-> i = 1 /\ p = 0).
  { intros i p. rewrite (originp_diag H0a 1 _ own_h0a). unfold s1. split; [intros (L & E); split; [congruence|lia]|intros (-> & ->); auto]. }
  split; [cbn; discriminate|]. split; [reflexivity|]. split; [exact h0a_wa|].
  split; [intros i p H; apply O in H; lia|]. split; [intros p L; exists 1; apply O; lia|].
  split; [intros i i' p A B; apply O in A as (-> & _); apply O in B as (-> & _); reflexivity|].
  split; [intros i p p' A B; apply O in A as (_ & ->); apply O in B as (_ & ->); reflexivity|].
  split; [intros i j x y _ _ _; exact I|].
  intros R. apply ri_general in R as (_ & _ & C). apply (csi_wf H0a H0a s1 _ _ _) in C as (W & _).
  destruct (W 1 0 0 (conj (proj2 (own_h0a 0 0) (conj eq_refl (Nat.lt_0_succ 0))) eq_refl)) as [L _]. cbn in L. lia.
Qed.

Theorem ri_lists_needs_ly :
  length [tt] = length (hr H0a) /\ length (@nil unit) <> length (hr H0a) /\ WellAnchored _ (hw H0a) /\
  AttrWF 1 0 (OriginP H0a (fun _ => None)) /\ OExists 0 (OriginP H0a (fun _ => None)) /\
  OUnique (OriginP H0a (fun _ => None)) /\ OExcl (OriginP H0a (fun _ => None)) /\
  PairsIn Ttrue [tt] (@nil unit) (OriginP H0a (fun _ => None)) /\
  ~ RequestIntegrity H0a H0a (fun _ => None) (nth_error [tt]) (nth_error (@nil unit)) Ttrue.
Proof.
  assert (N : forall i p, ~ OriginP H0a (fun _ => None) i p) by (intros i p (j & _ & S); discriminate S).
  split; [reflexivity|]. split; [cbn; discriminate|]. split; [exact h0a_wa|].
  split; [intros i p H; destruct (N i p H)|]. split; [intros p L; lia|].
  split; [intros i i' p H; destruct (N i p H)|]. split; [intros i p p' H; destruct (N i p H)|].
  split; [intros i p x y H; destruct (N i p H)|].
  intros R. apply ri_general in R as (_ & _ & C). apply csi_seqcsi_plus in C as (E & _).
  destruct (E 0 ltac:(cbn; lia)) as (i & j & H). exact (N i 0 (ex_intro _ j H)).
Qed.

Corollary ri_lists_needs_wa :
  length [tt] = length (hr H0a) /\ length [tt] = length (hr Hdup) /\ ~ WellAnchored _ (hw Hdup) /\
  AttrWF 1 1 (OriginP Hdup s0) /\ OExists 1 (OriginP Hdup s0) /\ OUnique (OriginP Hdup s0) /\ OExcl (OriginP Hdup s0) /\
  PairsIn Ttrue [tt] [tt] (OriginP Hdup s0) /\
  ~ RequestIntegrity H0a Hdup s0 (nth_error [tt]) (nth_error [tt]) Ttrue.
Proof.
  destruct proj_loss_sd as (_ & _ & _ & NW & W & E & U & Xc & P & _ & _ & _ & NR).
  split; [reflexivity|]. split; [reflexivity|]. repeat (split; [assumption|]). exact NR.
Qed.

Theorem ri_lists_needs_wa_excl :
  ~ WellAnchored _ (hw Hx) /\ WUnique (Origin3 Hx s2) /\
  AttrWF 2 2 (OriginP Hx s2) /\ OExists 2 (OriginP Hx s2) /\ OUnique (OriginP Hx s2) /\ OExcl (OriginP Hx s2) /\
  PairsIn eq [true; false] [true; false] (OriginP Hx s2) /\
  ~ RequestIntegrity Hna Hx s2 (nth_error [true; false]) (nth_error [true; false]) eq.
Proof.
  destruct hx_lossless_not_ri as (NW & Wu & NX & _). destruct (s2_diag_props Hx own_hx) as (W & E & U & Xc).
  pose proof (originp_s2 Hx own_hx) as O.
  repeat (split; [assumption|]). split.
  - intros i p x y H Ex Ey. apply O in H as (-> & _). congruence.
  - intros R. apply ri_general in R as (X & _). exact (NX X).
Qed.

(** The same witness for the identity-carrying form (IPSDBridge.ri_identity). *)
Corollary ri_identity_needs_wa :
  ~ WellAnchored _ (hw Hdup) /\ OUnique (OriginP Hdup s0) /\ OExcl (OriginP Hdup s0) /\
  IdASound Ttrue [tt] [tt] (OriginP Hdup s0) /\
  ~ RequestIntegrity H0a Hdup s0 (nth_error [tt]) (nth_error [tt]) Ttrue.
Proof.
  destruct ri_lists_needs_wa as (_ & LY & NW & W & E & U & Xc & P & NR).
  assert (D : DstIn (length [tt]) (OriginP Hdup s0)) by (rewrite LY; apply origin3_dst).
  destruct (proj1 (binary_identity_iff Ttrue [tt] [tt] _ D) (conj W (conj E (conj U (conj Xc P))))) as (_ & _ & H).
  auto.
Qed.

(** ** Not part of [RequestIntegrity]: coverage, order *)
Theorem ri_not_cover :
  RequestIntegrity Hna H0a s0 (nth_error [true; false]) (nth_error [true]) eq /\ ~ OCover 2 (OriginP H0a s0).
Proof.
  split.
  - apply (ri_lists Hna H0a s0 [true; false] [true] eq_refl eq_refl eq h0a_wa).
    split; [intros i p H; apply originp_h0a_s0 in H; cbn; lia|].
    split; [intros p L; exists 0; apply originp_h0a_s0; cbn in L; lia|].
    split; [intros i i' p A B; apply originp_h0a_s0 in A as (-> & _); apply originp_h0a_s0 in B as (-> & _); reflexivity|].
    split; [intros i p p' A B; apply originp_h0a_s0 in A as (_ & ->); apply originp_h0a_s0 in B as (_ & ->); reflexivity|].
    intros i p x y H Ex Ey. apply originp_h0a_s0 in H as (-> & ->). cbn in Ex, Ey. congruence.
  - intros C. destruct (C 1 ltac:(lia)) as (p & H). apply originp_h0a_s0 in H as (E & _). discriminate E.
Qed.

Lemma originp_swap i p : OriginP Hna s_swap i p <-> r_swap i p.
Proof.
  rewrite (originp_diag Hna 2 _ own_hna). unfold s_swap, r_swap.
  split; [intros (L & E); destruct p as [|[|p]]; [| |lia]; injection E; lia|].
  intros [(-> & ->)|(-> & ->)]; split; auto.
Qed.

Theorem ri_not_order :
  RequestIntegrity Hna Hna s_swap (nth_error [true; false]) (nth_error [false; true]) eq /\
  Bij 2 2 (OriginP Hna s_swap) /\ ~ OrderPres (OriginP Hna s_swap).
Proof.
  assert (B : Bij 2 2 (OriginP Hna s_swap)).
  { destruct bij_swap as (W & E & U & Xc & C).
    split; [intros i p H; apply W, originp_swap, H|].
    split; [intros p L; destruct (E p L) as (i & H); exists i; apply originp_swap, H|].
    split; [intros i i' p A B; apply (U i i' p); apply originp_swap; assumption|].
    split; [intros i p p' A B; apply (Xc i p p'); apply originp_swap; assumption|].
    intros i L. destruct (C i L) as (p & H). exists p. apply originp_swap, H. }
  split; [|split; [exact B|]].
  - destruct B as (W & E & U & Xc & _). apply (ri_lists Hna Hna s_swap [true; false] [false; true] eq_refl eq_refl eq hna_wa).
    repeat (split; [assumption|]). intros i p x y H Ex Ey. apply originp_swap in H as [(-> & ->)|(-> & ->)]; cbn in Ex, Ey; congruence.
  - intros O. specialize (O 0 1 1 0 ltac:(apply originp_swap; unfold r_swap; lia) ltac:(apply originp_swap; unfold r_swap; lia) ltac:(lia)). lia.
Qed.

(** ** Non-vacuity *)
Theorem ip7_nonvacuous :
  RequestIntegrity Hna Hna s2 (nth_error [true; false]) (nth_error [true; false]) eq /\
  SeqRI 2 2 eq (nth_error [true; false]) (nth_error [true; false]) (Origin3 Hna s2) /\
  SeqCSIPlus 2 2 eq (nth_error [true; false]) (nth_error [true; false]) (Origin3 Hna s2) /\
  IdASound eq [true; false] [true; false] (OriginP Hna s2) /\
  ~ RequestIntegrity Hna Hna s2 (nth_error [true; false]) (nth_error [true; true]) eq /\
  ~ IdASound eq [true; false] [true; true] (OriginP Hna s2).
Proof.
  destruct (s2_diag_props Hna own_hna) as (W & E & U & Xc). pose proof (originp_s2 Hna own_hna) as O.
  assert (R : RequestIntegrity Hna Hna s2 (nth_error [true; false]) (nth_error [true; false]) eq).
  { apply (ri_lists Hna Hna s2 [true; false] [true; false] eq_refl eq_refl eq hna_wa).
    repeat (split; [assumption|]). intros i p x y H Ex Ey. apply O in H as (-> & _). congruence. }
  assert (S : SeqRI 2 2 eq (nth_error [true; false]) (nth_error [true; false]) (Origin3 Hna s2))
    by exact (proj1 (ri_seqri Hna Hna s2 _ _ eq hna_wa) R).
  split; [exact R|]. split; [exact S|]. split; [exact (proj1 S)|].
  split; [exact (proj2 (proj2 (proj1 (ri_identity Hna Hna s2 eq [true; false] [true; false] hna_wa eq_refl eq_refl) R)))|].
  split; [destruct policy_needed as (_ & _ & _ & _ & _ & NR); exact NR|].
  intros H. destruct (proj1 (idsound_srcauth eq _ _ _) H 1 true eq_refl) as (i & x & Ri & Ex & Q).
  apply O in Ri as (-> & _). cbn in Ex. injection Ex as <-. discriminate Q.
Qed.
