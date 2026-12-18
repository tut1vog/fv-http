(** * Between arbitrary functions and profiles: what acceptance determines (BB08, BB09).

    AB06 ([Coverage.acceptance_cannot_decide_semantic]) works in the space
    of all functions [bytes -> outcome]: equal acceptance decides nothing
    above acceptance.  AC ([ProfileEquiv]) works in the profile space:
    equal acceptance decides framing, the close flag and the reading.
    This file looks at two spaces in between.

    - BB08, structural constraints ([WellFormed]): the remainder is a
      suffix of the input ([Suffix]), every accept consumes input
      ([Progress]), accepts and rejects survive more input ([Stable],
      CompAgree.v's [mr_stable]).  Profiles satisfy [Progress] and
      [Stable] ([spec_progress], [spec_stable]); [Suffix] for profiles is
      [SpecStructure.spec_suffix] (BC01).
      [wellformed_cannot_decide_boundary]: two parsers satisfying all
      three constraints, with the same acceptance on every input, reading
      the same request with the same close flag, but stopping at
      different boundaries.  Structural constraints alone do not let
      acceptance decide the boundary.
    - BB09, pointwise representation ([PointwiseRep]): on every input it
      accepts, the parser does what some profile does (the profile may
      depend on the input).  This is weaker than
      [Coverage.RepresentsFull] (one profile for all inputs).  Here
      acceptance decides everything the profile space decides:
      [pointwise_agree] (two such parsers that both accept agree on the
      boundary, the close flag and the reading), [accept_lifts]
      (acceptance coverage by a profile inspector gives close-aware
      semantic coverage, hence [CloseCoverage.TraceCoverage]).
      [wellformed_not_pointwise]: the structural witnesses are not both
      pointwise representable.  The two conditions are independent
      axes; the one that carries acceptance upward is [PointwiseRep]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main Mono SpRun Prefix CompStream CompAgree CloseExec
  H1Infer Coverage CloseCoverage.
From FvHttp Require Stream.
Import ListNotations.

(** ** BB08: structural constraints *)

Definition Suffix (I : parser) : Prop :=
  forall x r rest c, I x = OAccept r rest c -> exists pre, x = pre ++ rest.

Definition Progress (I : parser) : Prop :=
  forall x r rest c, I x = OAccept r rest c -> length rest < length x.

Definition Stable (I : parser) : Prop :=
  (forall x y r rest c, I x = OAccept r rest c -> I (x ++ y) = OAccept r (rest ++ y) c) /\
  (forall x y s, I x = OReject s -> I (x ++ y) = OReject s).

Definition WellFormed (I : parser) : Prop := Suffix I /\ Progress I /\ Stable I.

Lemma spec_progress q : Progress (spec q).
Proof. intros x r rest c. apply Stream.spec_consumes. Qed.

Lemma spec_stable q : Stable (spec q).
Proof. split; [intros; apply spec_prefix_accept; assumption|intros; apply spec_prefix_reject; assumption]. Qed.

(** [Stable] is CompAgree.v's stability of the reader. *)
Lemma stable_mr I : Stable I -> mr_stable (mr_of I).
Proof.
  intros [SA SR]. unfold mr_of. split.
  - intros x z q r c E. destruct (I x) as [r0 rest0 c0| |] eqn:Ex; try discriminate.
    injection E as <- <- <-. rewrite (SA _ z _ _ _ Ex). reflexivity.
  - intros x z E. destruct (I x) as [| s|] eqn:Ex; try discriminate. rewrite (SR _ z _ Ex). reflexivity.
Qed.

(** Two parsers that read the same request [r0] from any input of at least
    two bytes; one consumes one byte, the other two. *)
Definition take1 (r0 : request) : parser := fun x =>
  match x with a :: b :: rest => OAccept r0 (b :: rest) false | _ => ONeedMore end.
Definition take2 (r0 : request) : parser := fun x =>
  match x with a :: b :: rest => OAccept r0 rest false | _ => ONeedMore end.

Lemma take1_wf r0 : WellFormed (take1 r0).
Proof.
  split; [|split; [|split]].
  - intros [|a [|b rest]] r rest' c E; try discriminate. injection E as _ <- _. exists [a]. reflexivity.
  - intros [|a [|b rest]] r rest' c E; try discriminate. injection E as _ <- _. cbn. lia.
  - intros [|a [|b rest]] y r rest' c E; try discriminate. injection E as <- <- <-. reflexivity.
  - intros [|a [|b rest]] y s E; discriminate.
Qed.

Lemma take2_wf r0 : WellFormed (take2 r0).
Proof.
  split; [|split; [|split]].
  - intros [|a [|b rest]] r rest' c E; try discriminate. injection E as _ <- _. exists [a; b]. reflexivity.
  - intros [|a [|b rest]] r rest' c E; try discriminate. injection E as _ <- _. cbn. lia.
  - intros [|a [|b rest]] y r rest' c E; try discriminate. injection E as <- <- <-. reflexivity.
  - intros [|a [|b rest]] y s E; discriminate.
Qed.

Lemma cons_neq {A} (b : A) l : b :: l <> l.
Proof. intros H. apply (f_equal (@length A)) in H. cbn in H. lia. Qed.

Theorem wellformed_cannot_decide_boundary (r0 : request) :
  exists I1 I2 : parser,
    WellFormed I1 /\ WellFormed I2 /\
    (forall x, acc (I1 x) = acc (I2 x)) /\
    (forall x r1 rest1 c1 r2 rest2 c2,
       I1 x = OAccept r1 rest1 c1 -> I2 x = OAccept r2 rest2 c2 -> r1 = r2 /\ c1 = c2) /\
    (forall x, 2 <= length x -> exists r rest1 rest2 c,
       I1 x = OAccept r rest1 c /\ I2 x = OAccept r rest2 c /\ rest1 <> rest2).
Proof.
  exists (take1 r0), (take2 r0). split; [apply take1_wf|]. split; [apply take2_wf|]. split; [|split].
  - intros [|a [|b rest]]; reflexivity.
  - intros [|a [|b rest]] r1 rest1 c1 r2 rest2 c2 E1 E2; try discriminate.
    injection E1 as <- _ <-. injection E2 as <- _ <-. auto.
  - intros [|a [|b rest]] H; cbn in H; try lia. exists r0, (b :: rest), rest, false.
    split; [reflexivity|]. split; [reflexivity|]. apply cons_neq.
Qed.

(** ** BB09: pointwise representation *)

Definition PointwiseRep (I : parser) : Prop :=
  forall x r rest c, I x = OAccept r rest c -> exists q, spec q x = OAccept r rest c.

Lemma represents_pointwise I q : RepresentsFull I q -> PointwiseRep I.
Proof. intros H x r rest c E. exists q. exact (H x r rest c E). Qed.

Lemma spec_pointwise q : PointwiseRep (spec q).
Proof. intros x r rest c E. exists q. exact E. Qed.

(** Two pointwise representable parsers that both accept an input agree
    on the boundary, the close flag and the reading. *)
Theorem pointwise_agree I1 I2 x r1 rest1 c1 r2 rest2 c2 :
  PointwiseRep I1 -> PointwiseRep I2 ->
  I1 x = OAccept r1 rest1 c1 -> I2 x = OAccept r2 rest2 c2 ->
  rest1 = rest2 /\ c1 = c2 /\ req_sim r1 r2.
Proof.
  intros H1 H2 E1 E2. destruct (H1 _ _ _ _ E1) as [q1 S1]. destruct (H2 _ _ _ _ E2) as [q2 S2].
  destruct (spec_close_agree q1 q2 x _ _ _ _ _ _ S1 S2) as (-> & -> & Hs). auto.
Qed.

(** So equal acceptance gives equal close-aware framing. *)
Corollary pointwise_acc_frame I1 I2 :
  PointwiseRep I1 -> PointwiseRep I2 -> (forall x, acc (I1 x) = acc (I2 x)) ->
  forall x, match I1 x, I2 x with
            | OAccept r1 rest1 c1, OAccept r2 rest2 c2 => rest1 = rest2 /\ c1 = c2 /\ req_sim r1 r2
            | OAccept _ _ _, _ => False
            | _, OAccept _ _ _ => False
            | _, _ => True
            end.
Proof.
  intros H1 H2 Ha x. specialize (Ha x). unfold acc in Ha.
  destruct (I1 x) as [r1 rest1 c1| |] eqn:E1, (I2 x) as [r2 rest2 c2| |] eqn:E2;
    try discriminate; try exact Logic.I.
  exact (pointwise_agree I1 I2 x _ _ _ _ _ _ H1 H2 E1 E2).
Qed.

(** Acceptance coverage by a profile inspector lifts to close-aware
    semantic coverage, hence to connection-trace coverage. *)
Theorem accept_lifts I f :
  PointwiseRep I -> AcceptCoverage I f -> SemanticCloseCoverage I f.
Proof.
  intros Hp Ha x r rest c E. assert (Hf : facc f x = true) by (apply Ha; unfold acc; rewrite E; reflexivity).
  unfold facc, acc in Hf. destruct (spec f x) as [r' rest' c'| |] eqn:Ef; try discriminate.
  destruct (pointwise_agree I (spec f) x _ _ _ _ _ _ Hp (spec_pointwise f) E Ef) as (<- & <- & Hs).
  exists r', c. auto.
Qed.

Corollary accept_lifts_trace I f :
  PointwiseRep I -> AcceptCoverage I f -> TraceCoverage I f /\ CloseAwareCoverage I f.
Proof.
  intros Hp Ha. pose proof (accept_lifts I f Hp Ha) as H.
  split; [apply semantic_close_iff_trace, H|apply semantic_close_aware, H].
Qed.

(** The structural witnesses are not both pointwise representable: for a
    pointwise representable pair, equal acceptance would give equal
    boundaries. *)
Theorem wellformed_not_pointwise r0 : ~ (PointwiseRep (take1 r0) /\ PointwiseRep (take2 r0)).
Proof.
  intros [H1 H2].
  destruct (pointwise_agree (take1 r0) (take2 r0) [x41; x41] r0 [x41] false r0 [] false H1 H2 eq_refl eq_refl)
    as [E _].
  discriminate.
Qed.
