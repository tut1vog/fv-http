(* PF-F06, PF61, PF62: assurance certificates and derivation histories.

   PA-II, general part.  PFAssure.report_full_sound_checked needs
   [DerivedOK den d]: every Derived entry of the discharge state is true.
   A [Derived l] entry carries no record of how it was obtained, so that
   premise was not explained by anything Rocq checks.  This file replaces
   it by a checkable derivation history, keeping PFAssure unchanged.

   - PF62 [Step], [run], [VH], [vhb], [Basic], [BaseSound].  A history is
     a list of steps; a step is a claim with proofs of [Valid den] and
     [Coherent den]; it adds the entry [derive_entry d c] to the state
     [d] built so far.  [VH]: every assumption of a step is discharged by
     the base (Checked or External only) or by an earlier step.
     [valid_history_sound], [valid_history_derived_ok]: a valid history
     over a sound base gives a sound state, so DerivedOK is a theorem.
     [history_cond_ok]: with only the Checked part of the base trusted, a
     Derived entry is true once the External ids it lists are true.
     [circular_not_history], [unordered_admits_circular]: the circular
     state of PFAssure.circular_unsound comes from no valid history;
     checking each step against the final state instead of the state
     before it would accept it.
   - PF61 [Cert], [cert_state], [cert_final], [CReport], [creport].
     [cert_full_sound]: a certified Full needs the Checked base entries
     and nothing else (no DerivedOK, no ExternalOK premise);
     [cert_derived_ok], [cert_full_via_report].
     [computed_full_unsound]: a computed Full with true Checked entries
     and a false goal (a bare Derived entry).  [cert_cond_sound]: a
     certified [ConditionalOn l] needs exactly the ids in [l];
     [cert_cond_trace]: each of them is an External base entry reached
     from an assumption of the claim through the steps ([Reach]).
   - Three fact sources [Source] (SRocq, STool, SHuman), [src_split];
     [src_split_partition], [src_split_length]; [SourceCoherent],
     [coherent_no_rocq_external], [src_coherentb_spec].
   - [checked_ok_in]; [valid_transport], [coherent_transport]: validity and coherence read
     the interpretation only at the ids of the claim.
   - Specification adequacy [Adequate], [adeq_claim]; [adeq_claim_holds],
     [intended_holds], [holds_not_intended], [report_blind_to_intent],
     [cert_intended]. *)

From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require Import PFAssure.
Import ListNotations.

(* ================================================================== *)
(* PF62. Derivation histories.                                          *)

(* A base state: only Checked and External entries. *)
Definition Basic (d : DState) : Prop := forall h l, lookup d h <> Some (Derived l).

Definition basicb (d : DState) : bool :=
  forallb (fun p => match snd p with Derived _ => false | _ => true end) d.

Lemma basicb_spec d : basicb d = true -> Basic d.
Proof.
  induction d as [|[k m] d IH]; simpl; [intros _ h l; discriminate|].
  rewrite andb_true_iff. intros [Hm Hd] h l. simpl. destruct (Nat.eqb k h).
  - destruct m; simpl in Hm; congruence.
  - apply IH, Hd.
Qed.

(* The base is trusted for its Checked and its External entries. *)
Definition BaseSound (den : Den) (d : DState) : Prop := CheckedOK den d /\ ExternalOK den d.

Section History.
  Variable den : Den.

  (* PF62: a step is a claim with the proofs that make it usable. *)
  Record Step := mkStep {
    st_claim : Claim;
    st_valid : Valid den st_claim;
    st_coh : Coherent den st_claim
  }.

  (* The state after the steps, oldest first: each step adds its entry
     in front of the state built before it. *)
  Fixpoint run (d : DState) (H : list Step) : DState :=
    match H with
    | [] => d
    | s :: H' => run (derive_entry d (st_claim s) :: d) H'
    end.

  (* Valid history: each step is discharged by the state before it. *)
  Fixpoint VH (d : DState) (H : list Step) : Prop :=
    match H with
    | [] => True
    | s :: H' => residual d (hyps (st_claim s)) = [] /\ VH (derive_entry d (st_claim s) :: d) H'
    end.

  Fixpoint vhb (d : DState) (H : list Step) : bool :=
    match H with
    | [] => true
    | s :: H' =>
        match residual d (hyps (st_claim s)) with [] => true | _ => false end &&
        vhb (derive_entry d (st_claim s) :: d) H'
    end.

  Lemma vhb_spec d H : vhb d H = true -> VH d H.
  Proof.
    revert d. induction H as [|s H IH]; intros d; simpl; [auto|].
    rewrite andb_true_iff. intros [A B]. split; [|apply IH, B].
    destruct (residual d (hyps (st_claim s))); [reflexivity|discriminate].
  Qed.

  Variable base : DState.
  Variable All : list Step.

  (* Dependency trace: [Reach h e] when External id [e] is reached from
     id [h] through steps of [All]. *)
  Inductive Reach : nat -> nat -> Prop :=
  | reach_ext e : lookup base e = Some External -> Reach e e
  | reach_step s h' h e :
      In s All -> cid (st_claim s) = h -> In h' (hyps (st_claim s)) -> Reach h' e -> Reach h e.

  (* Structural invariant of the states a history goes through. *)
  Definition Shape (d : DState) : Prop :=
    (forall h, lookup d h = Some Checked -> lookup base h = Some Checked) /\
    (forall h, lookup d h = Some External -> lookup base h = Some External) /\
    (forall h l e, lookup d h = Some (Derived l) -> In e l -> lookup base e = Some External /\ Reach h e).

  (* Semantic invariant, trusting only the Checked base entries. *)
  Definition CondOK (d : DState) : Prop :=
    forall h l, lookup d h = Some (Derived l) -> HypsHold den l -> den h.

  Lemma lookup_derive d c h :
    lookup (derive_entry d c :: d) h =
    if Nat.eqb (cid c) h then Some (Derived (ext_used d (hyps c))) else lookup d h.
  Proof. reflexivity. Qed.

  (* Assumptions discharged in a state of the right shape hold once the
     External ids they use hold. *)
  Lemma disch_hold d hs :
    Shape d -> CondOK d -> CheckedOK den base -> HypsHold den (ext_used d hs) ->
    (forall h, In h hs -> Disch d h) -> HypsHold den hs.
  Proof.
    intros (S1 & S2 & _) Hc Hb He Hd h Hh. specialize (Hd h Hh). unfold Disch in Hd.
    destruct (lookup d h) as [[| |l]|] eqn:E.
    - apply Hb, S1, E.
    - apply He, ext_used_spec. exists h. auto.
    - apply (Hc h l E). intros e Ee. apply He.
      exact (ext_used_in d hs h (Derived l) Hh E e Ee).
    - congruence.
  Qed.

  Lemma shape_base : Basic base -> Shape base.
  Proof.
    intros B. split; [auto|split; [auto|]].
    intros h l e E. exfalso. exact (B h l E).
  Qed.

  Lemma cond_base : Basic base -> CondOK base.
  Proof. intros B h l E. exfalso. exact (B h l E). Qed.

  Lemma shape_step d s :
    In s All -> Shape d -> Shape (derive_entry d (st_claim s) :: d).
  Proof.
    intros Hin (S1 & S2 & S3). unfold Shape. split; [|split].
    - intros h. rewrite lookup_derive.
      destruct (Nat.eqb_spec (cid (st_claim s)) h); [discriminate|apply S1].
    - intros h. rewrite lookup_derive.
      destruct (Nat.eqb_spec (cid (st_claim s)) h); [discriminate|apply S2].
    - intros h l e. rewrite lookup_derive.
      destruct (Nat.eqb_spec (cid (st_claim s)) h) as [Eh|_]; [|apply S3].
      intros E Ee. injection E as <-. apply ext_used_spec in Ee.
      destruct Ee as (h' & Hh' & [[E' ->]|(l' & E' & Hl')]).
      + split; [apply S2, E'|]. apply (reach_step s h' h h' Hin Eh Hh'). apply reach_ext, S2, E'.
      + destruct (S3 h' l' e E' Hl') as [Hb Hr]. split; [exact Hb|].
        exact (reach_step s h' h e Hin Eh Hh' Hr).
  Qed.

  Lemma cond_step d s :
    Shape d -> CondOK d -> CheckedOK den base -> residual d (hyps (st_claim s)) = [] ->
    CondOK (derive_entry d (st_claim s) :: d).
  Proof.
    intros Sh Hc Hb Hr h l. rewrite lookup_derive.
    destruct (Nat.eqb_spec (cid (st_claim s)) h) as [<-|_].
    - intros E Hl. injection E as <-. apply (st_coh s), (st_valid s).
      apply (disch_hold d); auto. apply residual_nil_iff, Hr.
    - apply Hc.
  Qed.

  Lemma run_inv d H :
    incl H All -> VH d H -> Shape d -> (CheckedOK den base -> CondOK d) ->
    Shape (run d H) /\ (CheckedOK den base -> CondOK (run d H)).
  Proof.
    revert d. induction H as [|s H IH]; intros d Hi Hv Sh Hc; simpl; [auto|].
    destruct Hv as [Hr Hv]. apply IH.
    - intros x Hx. apply Hi. right. exact Hx.
    - exact Hv.
    - apply shape_step; [apply Hi; left; reflexivity|exact Sh].
    - intros Hb. apply cond_step; auto.
  Qed.

  Theorem history_shape : Basic base -> VH base All -> Shape (run base All).
  Proof.
    intros B Hv. apply (run_inv base All (incl_refl _) Hv (shape_base B)). intros _. apply cond_base, B.
  Qed.

  (* PF62: trusting only the Checked base, a Derived entry of a valid
     history is true when the External ids it lists are true. *)
  Theorem history_cond_ok :
    Basic base -> CheckedOK den base -> VH base All -> CondOK (run base All).
  Proof.
    intros B Hb Hv. apply (run_inv base All (incl_refl _) Hv (shape_base B)); [|exact Hb].
    intros _. apply cond_base, B.
  Qed.

  (* PF62, PF-F06: ValidHistory and BaseSound give DerivedOK. *)
  Theorem valid_history_derived_ok :
    Basic base -> BaseSound den base -> VH base All -> DerivedOK den (run base All).
  Proof.
    intros B [Hb He] Hv h l E. apply (history_cond_ok B Hb Hv h l E).
    intros e Ee. destruct (history_shape B Hv) as (_ & _ & S3).
    apply He, (S3 h l e E Ee).
  Qed.

  Theorem valid_history_sound :
    Basic base -> BaseSound den base -> VH base All -> Sound den (run base All).
  Proof.
    intros B Hs Hv. destruct (history_shape B Hv) as (S1 & S2 & _). destruct Hs as [Hb He].
    apply sound_split. repeat split.
    - intros h E. apply Hb, S1, E.
    - intros h E. apply He, S2, E.
    - apply valid_history_derived_ok; [exact B|split; assumption|exact Hv].
  Qed.

  (* Every External id listed by a Derived entry is an External base
     entry, reached through the steps. *)
  Theorem history_trace :
    Basic base -> VH base All ->
    forall h l e, lookup (run base All) h = Some (Derived l) -> In e l ->
      lookup base e = Some External /\ Reach h e.
  Proof. intros B Hv. exact (proj2 (proj2 (history_shape B Hv))). Qed.
End History.

Arguments st_claim {den} _.
Arguments st_valid {den} _ _.
Arguments st_coh {den} _.
Arguments run {den} _ _.
Arguments VH {den} _ _.
Arguments vhb {den} _ _.
Arguments Reach {den} _ _ _ _.

(* The circular state of PFAssure.circular_unsound. *)
Definition circ_state : DState := [(1, Derived []); (0, Derived [])].
Definition circ_den : Den := fun _ => False.

(* PF62: no valid history over a sound base produces the circular state
   in the world where both its ids are false. *)
Theorem circular_not_history :
  ~ exists base (H : list (Step circ_den)),
      Basic base /\ BaseSound circ_den base /\ VH base H /\ run base H = circ_state.
Proof.
  intros (base & H & B & Hs & Hv & E).
  pose proof (valid_history_sound circ_den base H B Hs Hv) as S. rewrite E in S.
  apply (S 0). unfold Disch. simpl. discriminate.
Qed.

Definition circ_c1 : Claim := mkClaim unit (full_scope unit) (fun _ => False) [0] 1.
Definition circ_c2 : Claim := mkClaim unit (full_scope unit) (fun _ => False) [1] 0.

Lemma circ_valid1 : Valid circ_den circ_c1.
Proof. intros H. exfalso. exact (H 0 (or_introl eq_refl)). Qed.
Lemma circ_valid2 : Valid circ_den circ_c2.
Proof. intros H. exfalso. exact (H 1 (or_introl eq_refl)). Qed.
Lemma circ_coh1 : Coherent circ_den circ_c1.
Proof. split; [intros []|intros H; exact (H tt (conj Logic.I (conj Logic.I Logic.I)))]. Qed.
Lemma circ_coh2 : Coherent circ_den circ_c2.
Proof. split; [intros []|intros H; exact (H tt (conj Logic.I (conj Logic.I Logic.I)))]. Qed.

Definition circ_hist : list (Step circ_den) :=
  [mkStep circ_den circ_c2 circ_valid2 circ_coh2; mkStep circ_den circ_c1 circ_valid1 circ_coh1].

(* PF62: the two steps of the cycle, run from the empty base, give the
   circular state; each is discharged by the final state (so a check
   against the final state accepts them), but the first is not
   discharged by the state before it: the history is not valid. *)
Theorem unordered_admits_circular :
  run [] circ_hist = circ_state /\
  Forall (fun s => residual circ_state (hyps (st_claim s)) = []) circ_hist /\
  ~ VH [] circ_hist /\ ~ Sound circ_den circ_state.
Proof.
  repeat split.
  - repeat constructor.
  - intros [H _]. discriminate.
  - intros S. apply (S 0). unfold Disch. simpl. discriminate.
Qed.

(* ================================================================== *)
(* PF61. Assurance certificates.                                        *)

Record Cert (den : Den) := mkCert {
  ce_claim : Claim;
  ce_base : DState;
  ce_hist : list (Step den);
  ce_valid : Valid den ce_claim;
  ce_basic : Basic ce_base;
  ce_vh : VH ce_base ce_hist;
  ce_wit : list (cobj ce_claim);                     (* non-vacuity witnesses *)
  ce_wit_ok : Forall (InScope (cscope ce_claim)) ce_wit
}.

Arguments ce_claim {den} _.
Arguments ce_base {den} _.
Arguments ce_hist {den} _.
Arguments ce_valid {den} _ _.
Arguments ce_basic {den} _ _ _.
Arguments ce_vh {den} _.
Arguments ce_wit {den} _.
Arguments ce_wit_ok {den} _.

Definition cert_state {den} (c : Cert den) : DState := run (ce_base c) (ce_hist c).

Definition cert_final {den} (c : Cert den) : Final :=
  final_of (residual (cert_state c) (hyps (ce_claim c))) (ext_used (cert_state c) (hyps (ce_claim c))).

Definition cert_ext {den} (c : Cert den) : list nat := ext_used (cert_state c) (hyps (ce_claim c)).

Definition cert_nonvac {den} (c : Cert den) : bool := match ce_wit c with [] => false | _ => true end.

(* The computed report of PFAssure, on the state of the history. *)
Theorem cert_final_report {den} kind (c : Cert den) :
  r_final (report kind (ce_claim c) (cert_state c)) = cert_final c.
Proof. reflexivity. Qed.

Theorem cert_nonvac_sound {den} (c : Cert den) : cert_nonvac c = true -> NonVac (ce_claim c).
Proof.
  unfold cert_nonvac. pose proof (ce_wit_ok c) as W. destruct (ce_wit c) as [|x r]; [discriminate|].
  intros _. exists x. inversion W. assumption.
Qed.

(* Certified Full: the computed Full of a certificate.  As opposed to
   [r_final (report kind c d) = Full] for an arbitrary state [d]. *)
Definition CertifiedFull {den} (c : Cert den) : Prop := cert_final c = Full.

Lemma cert_hold {den} (c : Cert den) :
  CheckedOK den (ce_base c) -> residual (cert_state c) (hyps (ce_claim c)) = [] ->
  HypsHold den (cert_ext c) -> Holds (ce_claim c).
Proof.
  intros Hb Hr He. apply (ce_valid c).
  pose proof (ce_basic c) as B. pose proof (ce_vh c) as Hv.
  apply (disch_hold den (ce_base c) (ce_hist c) (cert_state c)).
  - exact (history_shape den (ce_base c) (ce_hist c) B Hv).
  - exact (history_cond_ok den (ce_base c) (ce_hist c) B Hb Hv).
  - exact Hb.
  - exact He.
  - apply residual_nil_iff, Hr.
Qed.

(* PF61, PF-F06: a certified Full needs only the Checked base entries,
   which are Rocq proofs; no DerivedOK and no ExternalOK premise. *)
Theorem cert_full_sound {den} (c : Cert den) :
  CertifiedFull c -> CheckedOK den (ce_base c) -> Holds (ce_claim c).
Proof.
  unfold CertifiedFull, cert_final. intros H Hb.
  destruct (residual (cert_state c) (hyps (ce_claim c))) eqn:R; [|discriminate].
  destruct (ext_used (cert_state c) (hyps (ce_claim c))) eqn:X; [|discriminate].
  apply (cert_hold c Hb R). unfold cert_ext. rewrite X. intros h [].
Qed.

(* With a witness: the claim says something. *)
Theorem cert_full_witness {den} (c : Cert den) :
  CertifiedFull c -> CheckedOK den (ce_base c) -> cert_nonvac c = true ->
  exists x, InScope (cscope (ce_claim c)) x /\ goal (ce_claim c) x.
Proof.
  intros H Hb Hn. apply nonvac_witness; [apply cert_nonvac_sound, Hn|apply cert_full_sound; assumption].
Qed.

(* PF61: a computed Full without a valid history: the Checked entries are
   true, the claim is valid, the report is Full, and the goal is false.
   The Derived entry is not true (DerivedOK fails). *)
Theorem computed_full_unsound :
  exists kind den c d,
    r_final (report kind c d) = Full /\ Valid den c /\ CheckedOK den d /\
    ~ DerivedOK den d /\ ~ Holds c.
Proof.
  set (c := mkClaim unit (full_scope unit) (fun _ => False) [0] 1).
  exists (fun _ => KPremise), circ_den, c, [(0, Derived [])].
  split; [reflexivity|split; [|split; [|split]]].
  - intros H. exfalso. exact (H 0 (or_introl eq_refl)).
  - intros h E. simpl in E. destruct h; discriminate.
  - intros H. exact (H 0 [] eq_refl).
  - intros H. exact (H tt (conj Logic.I (conj Logic.I Logic.I))).
Qed.

(* PF61: a certified ConditionalOn l needs the Checked base entries and
   exactly the External ids in l, not the whole External base. *)
Theorem cert_cond_sound {den} (c : Cert den) l :
  cert_final c = ConditionalOn l -> CheckedOK den (ce_base c) -> HypsHold den l -> Holds (ce_claim c).
Proof.
  unfold cert_final. intros H Hb Hl.
  destruct (residual (cert_state c) (hyps (ce_claim c))) eqn:R; [|discriminate].
  apply (cert_hold c Hb R). unfold cert_ext.
  destruct (ext_used (cert_state c) (hyps (ce_claim c))); [discriminate|].
  injection H as <-. exact Hl.
Qed.

(* PF61: each id of a certified ConditionalOn is an External base entry,
   reached from an assumption of the claim: directly, or through the
   steps of the history. *)
Theorem cert_cond_trace {den} (c : Cert den) l e :
  cert_final c = ConditionalOn l -> In e l ->
  lookup (ce_base c) e = Some External /\
  exists h, In h (hyps (ce_claim c)) /\ Reach (ce_base c) (ce_hist c) h e.
Proof.
  unfold cert_final. intros H He.
  destruct (residual (cert_state c) (hyps (ce_claim c))); [|discriminate].
  destruct (ext_used (cert_state c) (hyps (ce_claim c))) as [|x r] eqn:X; [discriminate|].
  injection H as <-. rewrite <- X in He. apply ext_used_spec in He.
  pose proof (history_shape den (ce_base c) (ce_hist c) (ce_basic c) (ce_vh c)) as (S1 & S2 & S3).
  destruct He as (h & Hh & [[E ->]|(l' & E & Hl')]).
  - split; [apply S2, E|]. exists h. split; [exact Hh|]. apply reach_ext, S2, E.
  - destruct (S3 h l' e E Hl') as [Hb Hr]. split; [exact Hb|]. exists h. auto.
Qed.

(* PF61: the ids of ConditionalOn are exactly the External ids used. *)
Theorem cert_cond_exact {den} (c : Cert den) l :
  cert_final c = ConditionalOn l -> l = cert_ext c /\ l <> [].
Proof.
  unfold cert_final, cert_ext. destruct (residual (cert_state c) (hyps (ce_claim c))); [|discriminate].
  destruct (ext_used (cert_state c) (hyps (ce_claim c))); [discriminate|].
  intros E. injection E as <-. split; [reflexivity|discriminate].
Qed.

(* PF61: Open lists what is left. *)
Theorem cert_open_exact {den} (c : Cert den) l :
  cert_final c = Open l -> l = residual (cert_state c) (hyps (ce_claim c)) /\ l <> [].
Proof.
  unfold cert_final. destruct (residual (cert_state c) (hyps (ce_claim c))); [destruct (ext_used _ _); discriminate|].
  intros E. injection E as <-. split; [reflexivity|discriminate].
Qed.

(* ================================================================== *)
(* Three fact sources.                                                  *)

(* SRocq: a Rocq theorem of this repository's main build (machine
   checked, closed under the global context).  STool: an independent
   verification tool or an implementation proof with its own trusted base
   (VST/CompCert proofs outside the main build, differential test
   harnesses run against real binaries).  SHuman: manual confirmation,
   configuration, environment. *)
Inductive Source := SRocq | STool | SHuman.

Definition source_eqb (a b : Source) : bool :=
  match a, b with SRocq, SRocq | STool, STool | SHuman, SHuman => true | _, _ => false end.

Lemma source_eqb_spec a b : source_eqb a b = true <-> a = b.
Proof. destruct a, b; simpl; split; congruence. Qed.

Definition Sources := nat -> Source.

Definition by_source (src : Sources) (s : Source) (l : list nat) : list nat :=
  filter (fun e => source_eqb (src e) s) l.

Definition src_split (src : Sources) (l : list nat) : list nat * list nat * list nat :=
  (by_source src SRocq l, by_source src STool l, by_source src SHuman l).

Lemma by_source_in src s l e : In e (by_source src s l) <-> In e l /\ src e = s.
Proof. unfold by_source. rewrite filter_In, source_eqb_spec. reflexivity. Qed.

(* The split is a partition of the list. *)
Theorem src_split_partition src l e :
  (In e l <-> In e (by_source src SRocq l) \/ In e (by_source src STool l) \/ In e (by_source src SHuman l)) /\
  ~ (In e (by_source src SRocq l) /\ In e (by_source src STool l)) /\
  ~ (In e (by_source src SRocq l) /\ In e (by_source src SHuman l)) /\
  ~ (In e (by_source src STool l) /\ In e (by_source src SHuman l)).
Proof.
  rewrite !by_source_in. destruct (src e) eqn:E.
  - split; [|split; [|split]]; [tauto|intros ([_ A] & [_ B]); discriminate ..].
  - split; [|split; [|split]]; [tauto|intros ([_ A] & [_ B]); discriminate ..].
  - split; [|split; [|split]]; [tauto|intros ([_ A] & [_ B]); discriminate ..].
Qed.

Theorem src_split_length src l :
  length l = length (by_source src SRocq l) + length (by_source src STool l) + length (by_source src SHuman l).
Proof.
  induction l as [|e l IH]; [reflexivity|]. unfold by_source in *. simpl.
  destruct (src e); simpl; lia.
Qed.

(* Checked entries are Rocq proofs of this build; External entries are
   not. *)
Definition SourceCoherent (src : Sources) (d : DState) : Prop :=
  forall h, (lookup d h = Some Checked -> src h = SRocq) /\
            (lookup d h = Some External -> src h <> SRocq).

Theorem coherent_no_rocq_external {den} (src : Sources) (c : Cert den) :
  SourceCoherent src (ce_base c) -> by_source src SRocq (cert_ext c) = [].
Proof.
  intros Hs. destruct (by_source src SRocq (cert_ext c)) as [|e r] eqn:E; [reflexivity|].
  exfalso. assert (In e (by_source src SRocq (cert_ext c))) as He by (rewrite E; left; reflexivity).
  apply by_source_in in He. destruct He as [He Hr].
  pose proof (history_shape den (ce_base c) (ce_hist c) (ce_basic c) (ce_vh c)) as (S1 & S2 & S3).
  unfold cert_ext in He. apply ext_used_spec in He.
  destruct He as (h & _ & [[X ->]|(l & X & Hl)]).
  - exact (proj2 (Hs h) (S2 h X) Hr).
  - exact (proj2 (Hs e) (proj1 (S3 h l e X Hl)) Hr).
Qed.

(* ================================================================== *)
(* Specification adequacy.                                              *)

(* Implementation ⊨ Specification is [Holds c].  Specification adequately
   represents IntendedProperty is a relation between the goal and an
   intended property on the scope.  It is a claim of its own, with its
   own assumption ids and evidence, not an assumption of [c]. *)
Definition Adequate (c : Claim) (I : cobj c -> Prop) : Prop :=
  forall x, InScope (cscope c) x -> goal c x -> I x.

Definition adeq_claim (c : Claim) (I : cobj c -> Prop) (ids : list nat) (k : nat) : Claim :=
  mkClaim (cobj c) (cscope c) (fun x => goal c x -> I x) ids k.

Theorem adeq_claim_holds c I ids k : Holds (adeq_claim c I ids k) <-> Adequate c I.
Proof. split; intros H x Hx; exact (H x Hx). Qed.

(* Holds and Adequate give the intended property on the scope. *)
Theorem intended_holds c I : Holds c -> Adequate c I -> forall x, InScope (cscope c) x -> I x.
Proof. intros H A x Hx. exact (A x Hx (H x Hx)). Qed.

(* Holds alone does not: a closed, non-vacuous claim whose goal is not
   the intended property. *)
Theorem holds_not_intended :
  exists c (I : cobj c -> Prop),
    hyps c = [] /\ NonVac c /\ Holds c /\ ~ Adequate c I /\ ~ (forall x, InScope (cscope c) x -> I x).
Proof.
  exists (mkClaim unit (full_scope unit) (fun _ => True) [] 0), (fun _ => False).
  assert (Hs : InScope (cscope (mkClaim unit (full_scope unit) (fun _ => True) [] 0)) tt)
    by exact (conj Logic.I (conj Logic.I Logic.I)).
  split; [reflexivity|split; [|split; [|split]]].
  - exists tt. exact Hs.
  - intros x _. exact Logic.I.
  - intros A. exact (A tt Hs Logic.I).
  - intros A. exact (A tt Hs).
Qed.

(* The report is a function of the claim and the state: it is the same
   whatever property was intended, so no report field (no assumption
   kind) decides adequacy.  One certified report, one adequate and one
   inadequate reading. *)
Theorem report_blind_to_intent :
  exists kind c d (I1 I2 : cobj c -> Prop),
    Certified (report kind c d) /\ Adequate c I1 /\ ~ Adequate c I2.
Proof.
  set (c := mkClaim unit (full_scope unit) (fun _ => True) [] 0).
  exists (fun _ => KPremise), c, [], (fun _ => True), (fun _ => False).
  split; [split; [reflexivity|]|split].
  - exists tt. exact (conj Logic.I (conj Logic.I Logic.I)).
  - intros x _ _. exact Logic.I.
  - intros A. exact (A tt (conj Logic.I (conj Logic.I Logic.I)) Logic.I).
Qed.

(* PF61 with adequacy: a certified claim and a certified adequacy claim
   (each with its own evidence) give the intended property.  The ids
   trusted are the External ids of both certificates. *)
Theorem cert_intended {den} (c : Cert den) (a : Cert den) (I : cobj (ce_claim c) -> Prop) ids k :
  ce_claim a = adeq_claim (ce_claim c) I ids k ->
  CheckedOK den (ce_base c) -> HypsHold den (cert_ext c) ->
  CheckedOK den (ce_base a) -> HypsHold den (cert_ext a) ->
  residual (cert_state c) (hyps (ce_claim c)) = [] ->
  residual (cert_state a) (hyps (ce_claim a)) = [] ->
  forall x, InScope (cscope (ce_claim c)) x -> I x.
Proof.
  intros Ea Hb He Hba Hea Hr Hra.
  apply intended_holds; [apply (cert_hold c Hb Hr He)|].
  apply (proj1 (adeq_claim_holds (ce_claim c) I ids k)). rewrite <- Ea. apply (cert_hold a Hba Hra Hea).
Qed.

(* ================================================================== *)
(* The certificate report.                                              *)

Record CReport := mkCReport {
  cr_final : Final;
  cr_remaining : list nat;
  cr_external : list nat;
  cr_rocq : list nat;        (* External ids by source *)
  cr_tool : list nat;
  cr_human : list nat;
  cr_nonvac : bool
}.

Definition creport {den} (src : Sources) (c : Cert den) : CReport :=
  {| cr_final := cert_final c;
     cr_remaining := residual (cert_state c) (hyps (ce_claim c));
     cr_external := cert_ext c;
     cr_rocq := by_source src SRocq (cert_ext c);
     cr_tool := by_source src STool (cert_ext c);
     cr_human := by_source src SHuman (cert_ext c);
     cr_nonvac := cert_nonvac c |}.

Theorem creport_partition {den} src (c : Cert den) e :
  In e (cr_external (creport src c)) <->
  In e (cr_rocq (creport src c)) \/ In e (cr_tool (creport src c)) \/ In e (cr_human (creport src c)).
Proof. apply src_split_partition. Qed.

(* ================================================================== *)
(* Moving a claim between interpretations.                              *)

(* Validity reads the interpretation only at the claim's assumptions,
   coherence only at its conclusion id. *)
Theorem valid_transport den den' c :
  (forall h, In h (hyps c) -> (den h <-> den' h)) -> Valid den' c -> Valid den c.
Proof. intros E H Hh. apply H. intros h Hin. apply (E h Hin), Hh, Hin. Qed.

Theorem coherent_transport den den' c :
  (den (cid c) <-> den' (cid c)) -> Coherent den' c -> Coherent den c.
Proof. intros E H. unfold Coherent. rewrite E. exact H. Qed.

(* The Checked part of a base is true when each Checked entry is. *)
Theorem checked_ok_in den d : (forall k, In (k, Checked) d -> den k) -> CheckedOK den d.
Proof.
  induction d as [|[k m] d IH]; intros H h E; [discriminate|].
  simpl in E. destruct (Nat.eqb k h) eqn:Ek.
  - apply Nat.eqb_eq in Ek. subst h. injection E as ->. apply H. left. reflexivity.
  - apply IH; [intros k' Hk; apply H; right; exact Hk|exact E].
Qed.

Definition src_coherentb (src : Sources) (d : DState) : bool :=
  forallb (fun p => match snd p with
                    | Checked => source_eqb (src (fst p)) SRocq
                    | External => negb (source_eqb (src (fst p)) SRocq)
                    | Derived _ => true
                    end) d.

Theorem src_coherentb_spec src d : src_coherentb src d = true -> SourceCoherent src d.
Proof.
  induction d as [|[k m] d IH]; simpl; [intros _ h; split; discriminate|].
  rewrite andb_true_iff. intros [Hm Hd] h. simpl. destruct (Nat.eqb k h) eqn:Ek.
  - apply Nat.eqb_eq in Ek. subst h. split; intros X; injection X as ->; simpl in Hm.
    + apply source_eqb_spec, Hm.
    + intros Y. rewrite Y in Hm. discriminate.
  - apply IH, Hd.
Qed.

(* PF-F06: on the state of a certificate, the premises of
   PFAssure.report_full_sound_checked are theorems once the base is
   sound; DerivedOK is no longer an unexplained premise. *)
Theorem cert_derived_ok {den} (c : Cert den) :
  BaseSound den (ce_base c) -> CheckedOK den (cert_state c) /\ DerivedOK den (cert_state c).
Proof.
  intros Hs. pose proof (valid_history_sound den (ce_base c) (ce_hist c) (ce_basic c) Hs (ce_vh c)) as S.
  apply sound_split in S. destruct S as (Hc & _ & Hd). split; assumption.
Qed.

(* For a certificate, PFAssure's computed Full and certified Full agree,
   and PFAssure.report_full_sound_checked then applies with no premise
   beyond the Checked base. *)
Theorem cert_full_via_report {den} kind (c : Cert den) :
  r_final (report kind (ce_claim c) (cert_state c)) = Full -> CheckedOK den (ce_base c) -> Holds (ce_claim c).
Proof. intros H. apply cert_full_sound. exact H. Qed.
