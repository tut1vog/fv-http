(** * ES85-ES88 witnesses (file ESReachWitness)

    - [any_empty], [any_out_of_range]: without contracts the fixed
      reader [ESReach.umr] reaches histories outside [H1Rep]: an empty
      message, a message beyond the sent bytes (ES85, ES86);
    - [trunc_strict], [span_strict], [gap_strict] ([exact_strict]):
      three [H1Rep] histories that no contract instance reaches: a
      truncated message, a message across two writes, a skipped write;
    - [refexact_not_exact] (ES86): every message of the third is
      [RefExact], yet it is not [ExactRep]: [RefExact] is a per-message
      condition and does not say that message [j] is write [j];
    - [h1rep_unsafe] (ES89): an [H1Rep] history that is not [EvSafe]; it
      is reached without contracts ([ESReach.h1rep_reach_any]), never
      with them;
    - [obs_not_injective] (ES88): two different executions of the
      contract instance with the same observation and different
      delivery counts;
    - RFC reference model: [rfc_contracts], [rfc_exactrep] (every
      observation of the RFC back end on [qw_bytes_sp] writes is
      [ExactRep]) and [rfc_strict] (a one-byte write is [ExactRep] but
      no RFC request is one byte long), so the RFC layer is strictly
      inside the contract layer.

    - [empty_write_not_h1rep] (ES86): the no-empty-write premise of the
      forward theorem cannot be dropped unconditionally.

    Model witnesses only; nothing is run against an implementation. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDCorrespondence SDSyntax SDH1 SDMsg SDPoint
  SDGenericH1 DAEvent DAH1 ESReach.
From FvHttp Require SpFull InstH1 SDTransJointH SDTransRun ReqFwdSp ReqFwd SpRun Spec.
Import ListNotations.

Local Abbreviation UB := (nat * nat)%type.
Local Abbreviation UW := (list UB).
Local Abbreviation SS := (St UB UW unit).
Local Abbreviation ReachAny := (ReachE UB UW unit uid PAny umr ume).
Local Abbreviation ReachLp := (ReachE UB UW unit uid PLp umr ume).

(** ** Outside [H1Rep] without contracts *)
Definition x1 (x : UB) := SS [[x]] [] false 0 [] 0 false.
Definition x2 (x : UB) := SS [[x]] [] false 1 [] 0 false.

Lemma exec_x2 P x : P [x] -> Exec UB UW unit uid P umr [x2 x; x1 x; init UB UW unit].
Proof.
  intros Px.
  exact (XStep _ _ _ _ _ _ _ _ _ _
           (XStep _ _ _ _ _ _ _ _ _ _ (XInit _ _ _ _ _ _) (SWrite _ _ _ uid P umr (init UB UW unit) [x] Px eq_refl))
           (SDeliver _ _ _ uid P umr (x1 x) 1 (Nat.le_0_l _) (le_n _))).
Qed.

Definition x3 (x : UB) (p : nat) := SS [[x]] [] false 1 [tt] p false.

Theorem any_empty : ReachAny (Hist [0] 1 [[]]) /\ ~ H1Rep (Hist [0] 1 [[]]).
Proof.
  split.
  - exists [x3 (0, 0) 0; x2 (0, 0); x1 (0, 0); init UB UW unit]. split; [|reflexivity].
    exact (XStep _ _ _ _ _ _ _ _ _ _ (exec_x2 PAny (0, 0) Logic.I) (SReadAcc _ _ _ uid PAny umr (x2 (0, 0)) tt _ false eq_refl eq_refl)).
  - intros (_ & H2 & _). destruct (H2 0 [] eq_refl) as (a & l & Ll & E & _). destruct l; [lia|discriminate E].
Qed.

Theorem any_out_of_range : ReachAny (Hist [0] 1 [seq 0 5]) /\ ~ H1Rep (Hist [0] 1 [seq 0 5]).
Proof.
  split.
  - exists [x3 (1, 5) 1; x2 (1, 5); x1 (1, 5); init UB UW unit]. split; [|reflexivity].
    exact (XStep _ _ _ _ _ _ _ _ _ _ (exec_x2 PAny (1, 5) Logic.I) (SReadAcc _ _ _ uid PAny umr (x2 (1, 5)) tt _ false eq_refl eq_refl)).
  - intros (_ & H2 & _). destruct (H2 0 _ eq_refl) as (a & l & Ll & E & B). cbn in B.
    apply (f_equal (@length _)) in E. rewrite !length_seq in E. lia.
Qed.

(** ** [H1Rep] histories no contract instance reaches *)
Ltac cfg_ok := unfold UWF, DWF, InRange, Incr, ms; repeat split; try reflexivity; repeat intro;
  try (match goal with H : ?j < length _ |- _ => cbn in H; do 4 (destruct j as [|j]; [cbn; lia|]); lia end).

Lemma not_exact E cs0 : SendsOf E cs0 ->
  (forall k, k <= length cs0 -> recvs E <> xrecvs cs0 k) -> ~ ExactRep E.
Proof.
  intros S0 N (cs & k & Sd & L & Er). pose proof (cs_of_eq _ _ Sd) as C1. pose proof (cs_of_eq _ _ S0) as C2.
  rewrite C1 in C2. subst cs0. exact (N k L Er).
Qed.

Theorem trunc_strict : H1Rep (ev [2] [2] [1]) /\ ~ ExactRep (ev [2] [2] [1]) /\ ev [2] [2] [1] = Hist [0; 0] 1 [[0]].
Proof.
  split; [|split; [|reflexivity]].
  - apply (ev_h1rep [2] [2] [2] [1] [1]); cfg_ok.
  - apply (not_exact _ [2]); [split; [cfg_ok|split; reflexivity]|].
    intros k L. cbn in L. destruct k as [|[|k]]; [discriminate|discriminate|lia].
Qed.

Theorem span_strict : H1Rep (ev [1; 2] [2] [2]) /\ ~ ExactRep (ev [1; 2] [2] [2]) /\ ev [1; 2] [2] [2] = Hist [0; 1] 2 [[0; 1]].
Proof.
  split; [|split; [|reflexivity]].
  - apply (ev_h1rep [1; 2] [1; 2] [2] [2] [2]); cfg_ok.
  - apply (not_exact _ [1; 2]); [split; [cfg_ok|split; reflexivity]|].
    intros k L. cbn in L. destruct k as [|[|[|k]]]; try discriminate; lia.
Qed.

Theorem gap_strict : H1Rep (ev [1; 2; 3] [2; 3] [1; 3]) /\ ~ ExactRep (ev [1; 2; 3] [2; 3] [1; 3]) /\
  ev [1; 2; 3] [2; 3] [1; 3] = Hist [0; 1; 2] 3 [[0]; [2]].
Proof.
  split; [|split; [|reflexivity]].
  - apply (ev_h1rep [1; 2; 3] [1; 2; 3] [2; 3] [1; 3] [1; 3]); cfg_ok.
  - apply (not_exact _ [1; 2; 3]); [split; [cfg_ok|split; reflexivity]|].
    intros k L. cbn in L. destruct k as [|[|[|[|k]]]]; try discriminate; lia.
Qed.

(** ES85: [ExactRep] is strictly inside [H1Rep]; the three kinds of
    difference are reachable without contracts and with none. *)
Theorem exact_strict : exists E1 E2 E3,
  (H1Rep E1 /\ ~ HContract E1) /\ (H1Rep E2 /\ ~ HContract E2) /\ (H1Rep E3 /\ ~ HContract E3).
Proof.
  destruct trunc_strict as (A1 & B1 & _), span_strict as (A2 & B2 & _), gap_strict as (A3 & B3 & _).
  exists (ev [2] [2] [1]), (ev [1; 2] [2] [2]), (ev [1; 2; 3] [2; 3] [1; 3]).
  rewrite !contract_layer. auto.
Qed.

(** ES86: per-message [RefExact] is weaker than contract reachability. *)
Theorem refexact_not_exact :
  UWF [1; 2; 3] [1; 2; 3] /\ DWF [2; 3] [1; 3] [1; 3] /\ InRange [1; 2; 3] [1; 3] /\
  (forall j, j < 2 -> RefExact [1; 2; 3] [1; 2; 3] [2; 3] [1; 3] [1; 3] j) /\
  ~ HContract (ev [1; 2; 3] [2; 3] [1; 3]).
Proof.
  split; [cfg_ok|]. split; [cfg_ok|]. split; [cfg_ok|]. split.
  - intros j L. destruct j as [|[|j]]; [| |lia].
    + exists 0. cbn. repeat split; lia.
    + exists 2. cbn. repeat split; lia.
  - rewrite contract_layer. exact (proj1 (proj2 gap_strict)).
Qed.

(** ES89: DA's unsafe [H1Rep] histories are reached only without
    contracts. *)
Theorem h1rep_unsafe : exists E, H1Rep E /\ ~ EvSafe E /\ ReachAny E /\ ~ HContract E.
Proof.
  destruct span_strict as (H & N & _). exists (ev [1; 2] [2] [2]). split; [exact H|]. split.
  - rewrite (evsafe_k3formula [1; 2] [1; 2] [2] [2] [2]) by cfg_ok.
    intros K. destruct (K 0 ltac:(cbn; lia)) as (i & Li & E1 & E2). cbn in Li.
    destruct i as [|[|i]]; cbn in E1, E2; lia.
  - split; [destruct (h1rep_reach_any _ H) as (h & X & E & _); exists h; split; assumption|].
    rewrite contract_layer. exact N.
Qed.

(** ** ES88: the observation map is not injective *)
Theorem obs_not_injective : exists h1 h2,
  Exec UB UW unit uid PLp umr h1 /\ Exec UB UW unit uid PLp umr h2 /\ h1 <> h2 /\
  ObserveExec UB UW unit uid ume h1 = ObserveExec UB UW unit uid ume h2 /\
  s_dlv UB UW unit (hd (init UB UW unit) h1) <> s_dlv UB UW unit (hd (init UB UW unit) h2).
Proof.
  exists [x1 (1, 1); init UB UW unit], [x2 (1, 1); x1 (1, 1); init UB UW unit].
  assert (P1 : PLp [(1, 1)]) by (cbn; split; reflexivity).
  split; [exact (XStep _ _ _ _ _ _ _ _ _ _ (XInit _ _ _ _ _ _) (SWrite _ _ _ uid PLp umr (init UB UW unit) [(1, 1)] P1 eq_refl))|].
  split; [exact (exec_x2 PLp (1, 1) P1)|]. split; [discriminate|]. split; [reflexivity|]. cbn. lia.
Qed.

(** ** The RFC reference model *)
Local Abbreviation rwb := ReqFwdSp.qw_bytes_sp.
Local Abbreviation rmr := (InstH1.spec_full_mr Spec.strict).
Local Abbreviation ReachRFC := (ReachE Byte.byte ReqFwd.qwrite Spec.request rwb ReqFwd.qw_ok rmr SDTransRun.me_sp).

Theorem rfc_contracts :
  faithful_tr rwb InstH1.qw_full SpRun.req_sim ReqFwd.qw_ok rmr /\ accept_stable rmr /\
  MsgFaithful Byte.byte ReqFwd.qwrite Spec.request rwb ReqFwd.qw_ok rmr SDTransRun.me_sp /\
  (forall w, ReqFwd.qw_ok w -> rwb w <> []).
Proof.
  split; [exact (SpFull.spec_full_tr_sp Spec.strict)|]. split; [exact (InstH1.spec_full_stable Spec.strict)|].
  split; [exact SDTransJointH.me_sp_faithful_ok|exact SDTransJointH.qw_bytes_sp_ne_ok].
Qed.

Theorem rfc_exactrep E : ReachRFC E -> ExactRep E.
Proof.
  intros (h & X & <-). destruct rfc_contracts as (C1 & C2 & C3 & C4).
  exact (exec_exactrep _ _ _ _ rwb _ _ _ rmr C1 C2 _ C3 C4 h X).
Qed.

Lemma rwb_len w : 2 <= length (rwb w).
Proof. unfold ReqFwdSp.qw_bytes_sp, ReqFwdSp.qser_sp. rewrite !length_app. cbn [length]. rewrite !length_app. cbn [length]. lia. Qed.

Theorem rfc_strict : ExactRep (Hist [0] 1 []) /\ ~ ReachRFC (Hist [0] 1 []).
Proof.
  split.
  - exists [1], 0. split; [split; [cfg_ok|split; reflexivity]|]. split; [cbn; lia|reflexivity].
  - intros (h & X & Eo). destruct h as [|s t]; [inversion X|]. cbn [ObserveExec ev] in Eo. injection Eo as Et El _.
    rewrite SDSynObs.length_ends in El. destruct (s_fwd _ _ _ s) as [|w [|w' l]]; cbn in El; try discriminate El.
    apply (f_equal (@length _)) in Et. unfold SDH1.ends, tags_of, blocks, cum, carrier in Et. cbn in Et.
    rewrite app_nil_r, app_nil_r, repeat_length, Nat.sub_0_r in Et. pose proof (rwb_len w). lia.
Qed.

(** ** ES86: the no-empty-write premise of the forward theorem

    A reader that never accepts meets [faithful_tr], [accept_stable] and
    [MsgFaithful] vacuously; with an empty write allowed, one write step
    already leaves [H1Rep]: the send list [[0]] is not increasing. *)
Definition mnone : mreader unit nat := fun _ => MMore.

Theorem empty_write_not_h1rep :
  faithful_tr (fun w : list nat => w) (fun _ => tt) (fun _ _ => True) (fun w => w = []) mnone /\ accept_stable mnone /\
  MsgFaithful nat (list nat) unit (fun w => w) (fun w => w = []) mnone (fun _ => 0) /\
  ReachE nat (list nat) unit (fun w => w) (fun w => w = []) mnone (fun _ => 0) (Hist [] 1 []) /\ ~ H1Rep (Hist [] 1 []).
Proof.
  split; [split; [intros q r c E; discriminate E|intros w y q r c _ E; discriminate E]|].
  split; [intros x z q r c E; discriminate E|]. split; [intros w y q r c _ E; discriminate E|]. split.
  - exists [St nat (list nat) unit [[]] [] false 0 [] 0 false; init nat (list nat) unit]. split; [|reflexivity].
    exact (XStep _ _ _ _ _ _ _ _ _ _ (XInit _ _ _ _ _ _)
             (SWrite _ _ _ (fun w => w) (fun w => w = []) mnone (init nat (list nat) unit) [] eq_refl eq_refl)).
  - intros ((cs & Sd) & _). pose proof (cs_of_eq _ _ Sd) as C. cbn in C. subst cs.
    destruct Sd as (I & _). specialize (I 0 ltac:(cbn; lia)). cbn in I. lia.
Qed.
