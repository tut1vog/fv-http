(** * SD-II-VI, F316 (file UFinalRS): REF's executions on the final interface

    RS's [RSJudge] puts REF's reachable executions on SD-TR's states:
    [shows_judge]: a state that shows an execution ([Shows]) satisfies
    [Judge], [Right] and [BoundaryOK] ([ground_all] gives one for every
    reachable execution).

    - [ref_bound_clean]: on such a state, with hop B's observation of each
      connection taken as SD-TR's [ended_of] and the reader's flag as
      [TRLate.lateb_on], no final observation has a boundary conflict.
      [Judge] gives [EOK], which gives [LastOpen] ([TRLate.eok_last_open]),
      so [TRBoundHcc.ended_seen] applies with no further premise.
    - [ref_not_late]: the flag is false on every connection.

    What does not connect: the other three kinds of the final verdict
    (attribution, transformation, one hop) and the completeness part are
    judged on an HCC-X two-hop record of the execution ([UObsD.obsD_of]),
    which is defined for RT's desks only.  REF has no such projection (no
    two-hop record with forwarding and relay rows, no begun table, no
    length log); SD-TR's [Right] on REF is not related to [UObsD.DMis] as
    [TRBegun.mis_exactly] does for RT.  Building that projection is the
    missing piece.  All of REF's executions are right ([RSJudge]: no
    evidence that a judge finds what is wrong), so this checks against
    wrong rejection only. *)
From FvHttp Require Import TRMach TREarly TRGround TRBound TRLate UBoundOK TRBoundHcc TRLateHcc.
From FvHttp Require RSApart RSJudge UFinalI UFinalB.

Set Default Goal Selector "!".

Section Ref.
Variables (e : RSApart.run) (p : list fact) (s : state).
Hypothesis R : RSApart.Real e.
Hypothesis S : RSJudge.Shows e p s.

Lemma ref_facts : Run true s /\ Judge s /\ BoundaryOK s /\ TRBoundHcc.LastOpen s.
Proof.
  destruct (RSJudge.shows_judge e p s R S) as (J & _ & B). destruct S as (_ & Rn & _ & _).
  split; [exact Rn|split; [exact J|split; [exact B|]]].
  apply (proj1 (last_same s)). apply (eok_last_open true s Rn). exact (proj1 (proj1 (joint_bit s Rn) (conj J B))).
Qed.

Theorem ref_not_late c : lateb_on s c = false.
Proof.
  destruct ref_facts as (Rn & _ & B & _). destruct (lateb_on s c) eqn:E; [|reflexivity]. exfalso.
  apply (bound_not_late true s Rn B). apply late_on. exists c. now apply lateb_on_ok.
Qed.

Theorem ref_bound_clean (fs : nat -> UFinalI.obsF) : (forall c, UFinalI.hopB (fs c) = ended_of s c) -> (forall c, UFinalI.of_late (fs c) = lateb_on s c) ->
  forall c, ~ UFinalI.FConfB (fs c).
Proof.
  intros Hb Hl. destruct ref_facts as (Rn & _ & B & Lo).
  apply (proj1 (UFinalB.bound_final true s (ended_of s) (lateb_on s) Rn (fun c => ended_seen s c Lo) (fun c => lateb_on_ok s c) fs Hb Hl)). exact B.
Qed.
End Ref.

(** Every reachable REF execution has such a state ([RSJudge.judged_real]). *)
Theorem ref_all e : RSApart.Real e -> exists p s, RSJudge.Shows e p s /\ (forall c, lateb_on s c = false) /\
  forall fs : nat -> UFinalI.obsF, (forall c, UFinalI.hopB (fs c) = ended_of s c) -> (forall c, UFinalI.of_late (fs c) = lateb_on s c) -> forall c, ~ UFinalI.FConfB (fs c).
Proof.
  intros R. destruct (RSJudge.judged_real e R) as ((p & s & _ & S) & _). exists p, s. split; [exact S|split].
  - exact (ref_not_late e p s R S).
  - exact (ref_bound_clean e p s R S).
Qed.
