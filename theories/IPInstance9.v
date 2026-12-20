(** * IP90 (file IPInstance9): separations, minimality and non-vacuity of resource-sensitive preservation on SD

    Intent Preservation (IP), phase IV-D.  A bridge (it builds small SD
    hops and reuses IPInstance7's [Hdup], [H0u], [s0], [s1], SDAudit's
    [H0a], [Hna], SDConsolidate's [Hx], [s2], [c0r], [cf_good]); no SD
    definition is changed.

    Hops added here: [Hdup2] (two reads on one anchor, each owned by two
    writers on that anchor: the owner's trap on SD) and [Hdw] (the same
    writer listed twice; [WellAnchored], not [NoDup]).

    - [ri_trap_sd]: on [Hdup2] with [s2] the attribution [OriginP] is the
      full 2x2 relation: [LinearSound] holds, [OExcl] and [OUnique] fail,
      [RequestIntegrity] fails ([WellAnchored] fails, so
      IPLinearBridge.ri_linear does not apply).
    - Minimality of IPLinearBridge.ri_linear: [ri_linear_needs_wa]
      (IPInstance7.ri_identity_needs_wa), [ri_linear_needs_lx],
      [ri_linear_needs_ly]: [LinearSound] holds and [RequestIntegrity]
      fails when, respectively, [WellAnchored], the length of [X], the
      length of [Y] is missing.  The one content type is needed only for
      IPLinearBridge.ri_linear_ident (the intent space is shared);
      [ri_linear] itself has two content types.
    - The three parts of IPLinearBridge.ri_resource are needed:
      [ri_resource_needs_unique] ([Hdup], [s0]: anchor matching and
      [LinearSound] hold, [O3Unique] fails), [ri_resource_needs_anchor]
      ([Hx], [s2]: [O3Unique] and [LinearSound] hold, no anchor
      matching); [LinearSound] is needed by IPInstance7.policy_needed
      and [oexcl_needed] (each a failure of linear soundness).
    - [ri_not_linear3]: no conjunction of [O3Unique] and [LinearSound]
      on the ternary attribution characterises [RequestIntegrity] on all
      hops (IPInstance7.ri_not_attributional): the anchor resource is not
      a resource of the attribution.
    - Writer occurrences (IPLinearBridge.exclusive_wocc_iff):
      [wocc_needs_wa] ([Hx]: a matching of writer occurrences, not
      [Exclusive], not [WellAnchored]); [wocc_needs_nodup] ([Hdw]:
      [WellAnchored], a matching, not [Exclusive], not [NoDup]);
      [wocc_needs_si] ([H0u]: [Exclusive], no writer, no matching).
    - [ip9_nonvacuous]: on [Hna], [s2], [[true; false]]:
      [RequestIntegrity], [LinearSound], [LinearExact], [IdLSound], the
      anchor matching and the writer-occurrence matching hold; with
      [[true; true]] as the final contents, [RequestIntegrity] and
      [LinearSound] fail. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import SDGeneric SDTrans SDTransMulti SDSemPolicy SDAudit SDConsolidate.
From FvHttp Require Import IPSeq IPSeqAuth IPSeqCount IPOrigin3 IPSeqCSI IPSeqIntent IPSDBridge IPInstance7.
From FvHttp Require Import IPLinear IPLinearBridge.
Import ListNotations.

(** ** Hops *)
Definition Hdup2 : hop nat := Hop [WM 0 0 (fu 0); WM 1 0 (fu 0)] [RM 0 (fu 0); RM 0 (fu 0)].
Definition Hdw : hop nat := Hop [WM 0 0 (fu 0); WM 0 0 (fu 0)] [RM 0 (fu 0); RM 0 (fu 0)].

Lemma own_hdup2 p j : Own Hdup2 p j <-> p < 2 /\ j <= 1.
Proof.
  split.
  - intros (m & w & E & Iw & <- & _). assert (p < 2) by exact (nth_lt (hr Hdup2) p m E).
    destruct Iw as [<-|[<-|[]]]; cbn; lia.
  - intros (L & J). exists (RM 0 (fu 0)). destruct j as [|[|j]]; [exists (WM 0 0 (fu 0))|exists (WM 1 0 (fu 0))|lia];
      (split; [destruct p as [|[|p]]; [reflexivity|reflexivity|lia]|]); (split; [cbn; auto|]); (split; [reflexivity|apply owns_fu]).
Qed.

Lemma originp_hdup2 i p : OriginP Hdup2 s2 i p <-> r_full2 i p.
Proof.
  unfold OriginP, proj3, Origin3, r_full2. split.
  - intros (j & Oj & S). apply own_hdup2 in Oj as (L & J). unfold s2 in S. destruct (Nat.ltb_spec j 2); [|discriminate].
    injection S as <-. lia.
  - intros (Li & Lp). exists i. split; [apply own_hdup2; lia|]. unfold s2. destruct (Nat.ltb_spec i 2); [reflexivity|lia].
Qed.

Lemma not_excl_two : ~ Exclusive (hr Hdup2).
Proof. intros X. specialize (X 0 1 (RM 0 (fu 0)) (RM 0 (fu 0)) eq_refl eq_refl eq_refl). discriminate X. Qed.

(** ** The trap on SD *)
Theorem ri_trap_sd :
  LinearSound eq [true; true] [true; true] (OriginP Hdup2 s2) /\
  ~ OExcl (OriginP Hdup2 s2) /\ ~ OUnique (OriginP Hdup2 s2) /\ ~ WellAnchored _ (hw Hdup2) /\
  ~ RequestIntegrity Hna Hdup2 s2 (nth_error [true; true]) (nth_error [true; true]) eq.
Proof.
  destruct linear_trap as (L & _ & _ & _ & _ & NX & NU).
  split; [apply (linear_mono _ _ _ r_full2); [intros i p; apply originp_hdup2|exact L]|].
  split; [intros X; apply NX; intros i p p' A B; apply originp_hdup2 in A, B; exact (X i p p' A B)|].
  split; [intros U; apply NU; intros i i' p A B; apply originp_hdup2 in A, B; exact (U i i' p A B)|].
  split; [intros WA; pose proof (WA (WM 0 0 (fu 0)) (WM 1 0 (fu 0)) ltac:(cbn; auto) ltac:(cbn; auto) eq_refl) as E; discriminate E|].
  intros R. apply ri_general in R as (X & _). exact (not_excl_two X).
Qed.

(** ** Minimality of [ri_linear] *)
Theorem ri_linear_needs_wa :
  ~ WellAnchored _ (hw Hdup) /\ LinearSound (fun _ _ : unit => True) [tt] [tt] (OriginP Hdup s0) /\
  ~ RequestIntegrity H0a Hdup s0 (nth_error [tt]) (nth_error [tt]) (fun _ _ => True).
Proof.
  destruct ri_identity_needs_wa as (NW & _ & Xc & H & NR). split; [exact NW|]. split; [|exact NR].
  exact (excl_linear _ _ _ _ Xc H).
Qed.

Theorem ri_linear_needs_lx :
  length [tt; tt] <> length (hr H0a) /\ WellAnchored _ (hw H0a) /\
  LinearSound (fun _ _ : unit => True) [tt; tt] [tt] (OriginP H0a s1) /\
  ~ RequestIntegrity H0a H0a s1 (nth_error [tt; tt]) (nth_error [tt]) (fun _ _ => True).
Proof.
  destruct ri_lists_needs_lx as (NL & _ & WA & W & E & U & Xc & P & NR).
  split; [exact NL|]. split; [exact WA|]. split; [|exact NR].
  apply (linear_lists_iff _ _ _ _ U); [intros i p H; exact (proj2 (W i p H))|auto].
Qed.

Theorem ri_linear_needs_ly :
  length (@nil unit) <> length (hr H0a) /\ WellAnchored _ (hw H0a) /\
  LinearSound (fun _ _ : unit => True) [tt] (@nil unit) (OriginP H0a (fun _ => None)) /\
  ~ RequestIntegrity H0a H0a (fun _ => None) (nth_error [tt]) (nth_error (@nil unit)) (fun _ _ => True).
Proof.
  destruct ri_lists_needs_ly as (_ & NL & WA & _ & _ & _ & _ & _ & NR).
  split; [exact NL|]. split; [exact WA|]. split; [|exact NR].
  exists (fun _ => 0). split; [intros j j' L; cbn in L; lia|]. intros j y E. destruct j; discriminate E.
Qed.

(** ** The parts of [ri_resource] *)
Theorem ri_resource_needs_unique :
  (exists f, AMatch (length (hr Hdup)) (AnchorAttr Hdup) f) /\
  LinearSound (fun _ _ : unit => True) [tt] [tt] (OriginP Hdup s0) /\ ~ O3Unique (Origin3 Hdup s0) /\
  ~ RequestIntegrity H0a Hdup s0 (nth_error [tt]) (nth_error [tt]) (fun _ _ => True).
Proof.
  destruct proj_loss_sd as (_ & X & _ & _ & W & E & U & Xc & P & NU & _ & _ & NR).
  split; [apply exclusive_amatch, X|]. split; [|exact (conj NU NR)].
  apply (linear_lists_iff _ _ _ _ U); [intros i p H; exact (proj2 (W i p H))|auto].
Qed.

Theorem ri_resource_needs_anchor :
  ~ (exists f, AMatch (length (hr Hx)) (AnchorAttr Hx) f) /\ O3Unique (Origin3 Hx s2) /\
  LinearSound eq [true; false] [true; false] (OriginP Hx s2) /\
  ~ RequestIntegrity Hna Hx s2 (nth_error [true; false]) (nth_error [true; false]) eq.
Proof.
  destruct ri_lists_needs_wa_excl as (_ & Wu & W & E & U & Xc & P & NR).
  destruct exclusive_needs_anchored as (_ & _ & _ & _ & NX).
  split; [intros M; apply NX, exclusive_amatch, M|]. split; [apply o3unique_iff; auto|]. split; [|exact NR].
  apply (linear_lists_iff _ _ _ _ U); [intros i p H; exact (proj2 (W i p H))|auto].
Qed.

(** No resource property of the ternary attribution gives [RequestIntegrity]. *)
Theorem ri_not_linear3 :
  ~ (forall Hn : hop nat, length (hr Hn) = 2 ->
       (RequestIntegrity Hna Hn s2 c0r cf_good eq <->
        O3Unique (Origin3 Hn s2) /\ LinearSound eq [r_get; r_post] [r_get; r_post] (OriginP Hn s2))).
Proof.
  apply (ri_not_attributional (fun R => O3Unique R /\ LinearSound eq [r_get; r_post] [r_get; r_post] (proj3 R))).
  intros R R' E (U & L). split.
  - intros i j p i' j' A B. apply E in A, B. exact (U i j p i' j' A B).
  - apply (linear_mono _ _ _ (proj3 R)); [intros i p (j & H); exists j; apply E, H|exact L].
Qed.

(** ** Writer occurrences *)
Lemma owns_fu1 (j : nat) : Owns (RM 0 (fu 1)) (WM j 0 (fu 1)).
Proof. split; [reflexivity|intros u H; exact H]. Qed.

Theorem wocc_needs_wa :
  (exists f, AMatch (length (hr Hx)) (WOcc Hx) f) /\ HopSI Hx /\ ~ Exclusive (hr Hx) /\ ~ WellAnchored _ (hw Hx).
Proof.
  destruct exclusive_needs_anchored as (SI & _ & _ & NW & NX).
  split; [|exact (conj SI (conj NX NW))]. exists (fun p => p). split; [intros p p' _ _ E; exact E|].
  intros p L. cbn in L. destruct p as [|[|p]]; [| |lia].
  - exists (RM 0 (fu 0)), (WM 0 0 (fu 0)). split; [reflexivity|]. split; [reflexivity|apply owns_fu].
  - exists (RM 0 (fu 1)), (WM 1 0 (fu 1)). split; [reflexivity|]. split; [reflexivity|apply owns_fu1].
Qed.

Theorem wocc_needs_nodup :
  (exists f, AMatch (length (hr Hdw)) (WOcc Hdw) f) /\ WellAnchored _ (hw Hdw) /\ ~ NoDup (hw Hdw) /\
  ~ Exclusive (hr Hdw).
Proof.
  split; [|split; [|split]].
  - exists (fun p => p). split; [intros p p' _ _ E; exact E|]. intros p L. cbn in L.
    exists (RM 0 (fu 0)), (WM 0 0 (fu 0)). destruct p as [|[|p]]; [| |lia]; (split; [reflexivity|]); (split; [reflexivity|apply owns_fu]).
  - intros w w' [<-|[<-|[]]] [<-|[<-|[]]] _; reflexivity.
  - intros N. inversion N as [|a l Na _]. apply Na. cbn. auto.
  - intros X. specialize (X 0 1 (RM 0 (fu 0)) (RM 0 (fu 0)) eq_refl eq_refl eq_refl). discriminate X.
Qed.

Theorem wocc_needs_si :
  Exclusive (hr H0u) /\ ~ HopSI H0u /\ ~ (exists f, AMatch (length (hr H0u)) (WOcc H0u) f).
Proof.
  split; [apply excl_one|]. split; [exact (proj1 oexists_not_e2e_anch)|].
  intros (f & _ & H). destruct (H 0 ltac:(cbn; lia)) as (m & w & _ & Ew & _). destruct (f 0); discriminate Ew.
Qed.

(** ** Non-vacuity *)
Theorem ip9_nonvacuous :
  RequestIntegrity Hna Hna s2 (nth_error [true; false]) (nth_error [true; false]) eq /\
  LinearSound eq [true; false] [true; false] (OriginP Hna s2) /\
  LinearExact eq [true; false] [true; false] (OriginP Hna s2) /\
  IdLSound eq [true; false] [true; false] (OriginP Hna s2) /\
  (exists f, AMatch (length (hr Hna)) (AnchorAttr Hna) f) /\
  (exists f, AMatch (length (hr Hna)) (WOcc Hna) f) /\
  ~ RequestIntegrity Hna Hna s2 (nth_error [true; false]) (nth_error [true; true]) eq /\
  ~ LinearSound eq [true; false] [true; true] (OriginP Hna s2).
Proof.
  destruct ip7_nonvacuous as (R & _ & _ & _ & NR & _).
  assert (L : LinearSound eq [true; false] [true; false] (OriginP Hna s2))
    by exact (proj1 (ri_linear Hna Hna s2 eq [true; false] [true; false] hna_wa eq_refl eq_refl) R).
  split; [exact R|]. split; [exact L|].
  split; [exact (proj1 (ri_exact Hna Hna s2 eq [true; false] [true; false] hna_wa eq_refl eq_refl eq_refl) R)|].
  split; [exact (proj1 (ri_linear_ident Hna Hna s2 eq [true; false] [true; false] hna_wa eq_refl eq_refl) R)|].
  split; [apply exclusive_amatch, hna_excl|]. split; [exact (exclusive_wocc Hna hna_si hna_excl)|].
  split; [exact NR|]. intros L'. apply NR. exact (proj2 (ri_linear Hna Hna s2 eq [true; false] [true; true] hna_wa eq_refl eq_refl) L').
Qed.
