(** * Coverage decomposition (BC06–BC09).

    [SemanticCloseCoverage I f] (CloseCoverage.v) is the message-level
    premise that gives connection-trace coverage.  It splits into a part
    that does not depend on [f] and the acceptance part:

      SemanticCloseCoverage I f  <->  SemanticCloseCoverage I lenient /\ AcceptCoverage I f

    where [lenient] is the top of the profile order ([Mono.profile_le_lenient]).

    - BC06: [pointwise_close_lenient]: [ParserSpace.PointwiseRep] gives
      the generic part.
    - BC07: [decomp_le] for any [f <= g], [cover_decomp] for [g = lenient].
      The generic part is necessary for every [f] and, with acceptance
      coverage, sufficient: it is exactly what acceptance coverage lacks.
    - BC08: [trace_decomp], [close_aware_of_decomp]: the same at the
      connection-trace layer.
    - BC09: [pointwise_strictly_stronger]: a parser that closes more often
      than [lenient] has the generic part but is not pointwise
      representable; [force_close_wellformed]: it also satisfies all the
      structural constraints, so [WellFormedPlus] does not give
      [PointwiseRep]; [refuse_pointwise_not_stable]: refusing one input
      whose prefix [lenient] accepts keeps [PointwiseRep] and breaks
      [Stable].  [PointwiseRep] and the structural constraints are
      independent. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main Mono SpRun Prefix CloseExec H1Infer Coverage
  CloseCoverage ParserSpace SpecStructure PrefixSufficient.
From FvHttp Require Stream.
Import ListNotations.

(** ** BC06 *)

Theorem pointwise_close_lenient I : PointwiseRep I -> SemanticCloseCoverage I lenient.
Proof.
  intros Hp x r rest c E. destruct (Hp _ _ _ _ E) as [q Eq].
  destruct (stricter_close_eq q lenient x r rest c (profile_le_lenient q) Eq) as (r' & El & Hs).
  exists r', c. auto.
Qed.

(** ** BC07 *)

Lemma close_accept I f : SemanticCloseCoverage I f -> AcceptCoverage I f.
Proof.
  intros H x. unfold acc, facc. destruct (I x) as [r rest c| |] eqn:E; try discriminate.
  intros _. destruct (H _ _ _ _ E) as (r' & c' & -> & _). reflexivity.
Qed.

Theorem decomp_le I f g :
  profile_le f g ->
  SemanticCloseCoverage I f <-> SemanticCloseCoverage I g /\ AcceptCoverage I f.
Proof.
  intros Hle. split.
  - intros H. split; [|apply close_accept, H].
    intros x r rest c E. destruct (H _ _ _ _ E) as (r' & c' & Ef & Hs & Hc).
    destruct (stricter_close_eq f g x _ _ _ Hle Ef) as (r'' & Eg & Hs').
    exists r'', c'. split; [exact Eg|split; [exact (req_sim_trans _ _ _ Hs Hs')|exact Hc]].
  - intros [Hg Ha] x r rest c E. destruct (Hg _ _ _ _ E) as (rg & cg & Eg & Hs & Hc).
    assert (Hf : facc f x = true) by (apply Ha; unfold acc; rewrite E; reflexivity).
    unfold facc, acc in Hf. destruct (spec f x) as [rf restf cf| |] eqn:Ef; try discriminate.
    destruct (spec_close_agree f g x _ _ _ _ _ _ Ef Eg) as (-> & -> & Hfg).
    exists rf, cg. split; [reflexivity|split; [exact (req_sim_trans _ _ _ Hs (req_sim_sym _ _ Hfg))|exact Hc]].
Qed.

Corollary cover_decomp I f :
  SemanticCloseCoverage I f <-> SemanticCloseCoverage I lenient /\ AcceptCoverage I f.
Proof. apply decomp_le, profile_le_lenient. Qed.

(** ** BC08 *)

Corollary trace_decomp I f :
  TraceCoverage I f <-> TraceCoverage I lenient /\ AcceptCoverage I f.
Proof. rewrite <- !semantic_close_iff_trace. apply cover_decomp. Qed.

Corollary close_aware_of_decomp I f :
  SemanticCloseCoverage I lenient -> AcceptCoverage I f -> CloseAwareCoverage I f /\ TraceCoverage I f.
Proof.
  intros Hg Ha. pose proof (proj2 (cover_decomp I f) (conj Hg Ha)) as H.
  split; [apply semantic_close_aware, H|apply semantic_close_iff_trace, H].
Qed.

(** ** BC09 *)

(** [lenient]'s parser, closing after every message. *)
Definition force_close (q : Profile) : parser := fun x =>
  match spec q x with OAccept r rest _ => OAccept r rest true | o => o end.

Lemma force_close_generic : SemanticCloseCoverage (force_close lenient) lenient.
Proof.
  intros x r rest c. unfold force_close. destruct (spec lenient x) as [r0 rest0 c0| |] eqn:E; try discriminate.
  intros H. injection H as <- <- <-. exists r0, c0. split; [reflexivity|split; [apply req_sim_refl|auto]].
Qed.

Definition get11 : bytes := base ++ CRLF.

Lemma lenient_get11_open : exists r rest, spec lenient get11 = OAccept r rest false.
Proof.
  destruct (spec lenient get11) as [r rest c| |] eqn:E; [|vm_compute in E; discriminate..].
  assert (c = false) as -> by (vm_compute in E; injection E; intros; congruence). eauto.
Qed.

Theorem pointwise_strictly_stronger :
  SemanticCloseCoverage (force_close lenient) lenient /\ ~ PointwiseRep (force_close lenient).
Proof.
  split; [exact force_close_generic|]. intros Hp.
  destruct lenient_get11_open as (r & rest & E).
  assert (Ef : force_close lenient get11 = OAccept r rest true) by (unfold force_close; rewrite E; reflexivity).
  destruct (Hp _ _ _ _ Ef) as [q Eq].
  destruct (spec_close_agree q lenient get11 _ _ _ _ _ _ Eq E) as [Hc _]. discriminate Hc.
Qed.

Theorem force_close_wellformed : WellFormedPlus (force_close lenient).
Proof.
  destruct (spec_wellformed_plus lenient) as [(Hs & Hp & SA & SR) Hc]. unfold force_close.
  split; [split; [|split; [|split]]|].
  - intros x r rest c. destruct (spec lenient x) eqn:E; try discriminate.
    intros H. injection H as _ <- _. exact (Hs _ _ _ _ E).
  - intros x r rest c. destruct (spec lenient x) eqn:E; try discriminate.
    intros H. injection H as _ <- _. exact (Hp _ _ _ _ E).
  - intros x y r rest c. destruct (spec lenient x) eqn:E; try discriminate.
    intros H. injection H as <- <- <-. rewrite (SA _ y _ _ _ E). reflexivity.
  - intros x y s. destruct (spec lenient x) eqn:E; try discriminate.
    intros H. injection H as <-. rewrite (SR _ y _ E). reflexivity.
  - intros x r rest c u. destruct (spec lenient x) eqn:E; try discriminate.
    intros H Hx. injection H as <- <- <-. rewrite (Hc _ _ _ _ u E Hx). reflexivity.
Qed.

Corollary wellformed_plus_not_pointwise :
  exists I, WellFormedPlus I /\ ~ PointwiseRep I.
Proof. exists (force_close lenient). split; [exact force_close_wellformed|exact (proj2 pointwise_strictly_stronger)]. Qed.

Theorem refuse_pointwise_not_stable :
  PointwiseRep (refuse_at lenient (get11 ++ get11)) /\ ~ Stable (refuse_at lenient (get11 ++ get11)).
Proof.
  split.
  - apply (represents_pointwise _ lenient). intros x r rest c. unfold refuse_at.
    destruct (list_eq_dec Byte.byte_eq_dec x (get11 ++ get11)); [discriminate|exact (fun E => E)].
  - intros [SA _]. destruct lenient_get11_open as (r & rest & E).
    assert (E1 : refuse_at lenient (get11 ++ get11) get11 = OAccept r rest false).
    { unfold refuse_at. destruct (list_eq_dec Byte.byte_eq_dec get11 (get11 ++ get11)) as [H|_]; [|exact E].
      apply (f_equal (@length byte)) in H. rewrite length_app in H. vm_compute in H. discriminate. }
    pose proof (SA _ get11 _ _ _ E1) as E2. unfold refuse_at in E2.
    destruct (list_eq_dec Byte.byte_eq_dec (get11 ++ get11) (get11 ++ get11)) as [_|N]; [discriminate|exact (N eq_refl)].
Qed.
