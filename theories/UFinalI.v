(** * SD-II-VI, F311 (file UFinalI): one final verdict interface for v0.2

    The parts registered so far, in one record and one set of verdicts.
    [UObsD] (V-16's misdelivery [DMis], V-17's settling [DDone]), [UObsC]
    (the Content-Length judgement, F296 to F299, F307, F308), [UConsume]
    (request consumption, F304 to F306: [HIntact], and a rest without the
    seal is a Gap), F301 (hop B's unconsumed requests: through the seal,
    not [brc]) and F302 (hop A's target identities: [UTargetRT.vfull2]).

    - validity: [UObsC.CValid] (V-C9's two-hop record checks and the
      length log bound to writes);
    - conflict ([FConf], F314): attribution, transformation (with V-C13,
      approved by the user), one hop, boundary (SD-TR's [BoundaryOK] on
      the observation, approved as the reference: [UBoundOK.HBoundOK]
      plus the reader's late flag [of_late]); see below and [UFinalK];
    - completeness ([FDone]): [DDone]; every hop-A view [vfull2] (target
      identity as V-C10 makes it, the other parts as v0.1: [Full], not
      one-hop [Complete], whose record and finish clauses [DDone]
      replaces for exchanges the client abandoned; F316); every relayed
      response's length checked in context and known; no rest without
      the seal on hop B.

    Results: [fverdicts]; [fviol_kind]; [fconf_old], [fconf_vc13] (the
    conflicts are v0.2's earlier ones less V-C13's drops);
    [fsafe_csafe] and [fsafe_dsafe] (a final Safe with no V-C4 [ConvR] is a
    Safe of each part); [cviol_fviol]; [bound_viol], [intact_viol];
    [rest_gap] (a rest without the seal is a Gap, F304); [unknown_fgap]. *)
From Stdlib Require Import List.
From FvHttp Require Import XOne XOneView XTwo.
From FvHttp Require UObsD UObsC UConsume UBoundOK UTargetRT UV02T XOneH1B UCand2 UConvR5.
Import ListNotations.

Set Default Goal Selector "!".

(** [of_late]: the reader's own flag for hop B's connection (SD-TR-V,
    TR36–TR37): set once content is counted in for a request it had
    already declared over ([TRLate.LateOn], [TRLate.late_step]); it never
    goes back ([TRLate.late_for_good]) and does not look at the writer. *)
Record obsF := ObsF { of_c : UObsC.obsC; of_seal : bool; of_late : bool }.
Local Notation cut f := (UObsD.od_cut (UObsC.oc_obs (of_c f))).

Definition hopB (f : obsF) : XOneH1B.hobs := tb (cut f).
Definition sealedB (f : obsF) : UConsume.sealed_obs := UConsume.Sealed (hopB f) (of_seal f).

Definition FValid f := UObsC.CValid (of_c f).
(** F314: four kinds of conflict, named by what they break.  They need
    not exclude each other; [UFinalK] says what each one gives.
    - [FConfA], attribution: a response given to the wrong exchange
      ([Assoc], [Orphan], [DupRelay] of the two-hop record, and SD-TR's
      misdelivery [DMis]);
    - [FConfT], transformation: a message changed in a way not allowed
      ([ConvQ]; [ConvR] under V-C13, [UConvR5.J21r]; a length conflict);
    - [FConfH], one hop: a conflict of v0.2's one-hop semantics on either
      hop ([HopConf]);
    - [FConfB], boundary: hop B's request boundaries ([HBoundOK]).
    [FConfC] is the earlier combined [UObsC.CConf] (before V-C13);
    [fconf_old], [fconf_vc13] relate the two. *)
Definition FConfA f := Assoc UV02T.J21q (cut f) \/ Orphan UV02T.J21q (cut f) \/ DupRelay UV02T.J21q (cut f) \/ UObsD.DMis (UObsC.oc_obs (of_c f)).
Definition FConfT f := ConvQ UV02T.J21q (cut f) \/ ConvR UConvR5.J21r (cut f) \/ UObsC.CLConf (of_c f).
Definition FConfH f := HopConf UV02T.J21q (cut f).
Definition FConfB f := ~ UBoundOK.HBoundOK (hopB f) \/ of_late f = true.
Definition FConf f := FConfA f \/ FConfT f \/ FConfH f \/ FConfB f.
Definition FConfC f := UObsC.CConf (of_c f).

Lemma convr_q t : ConvR UConvR5.J21r t -> ConvR UV02T.J21q t.
Proof. exact (UConvR5.convr_r t). Qed.

Record FDone (f : obsF) : Prop := {
  fd_settled : UObsD.DDone (UObsC.oc_obs (of_c f));
  fd_targets : Full UTargetRT.vfull2 (rqs (ta (cut f))) /\ Full UTargetRT.vfull2 (rsp (ta (cut f)));
  fd_lengths : ~ UObsC.CLUnk (of_c f) /\ UObsC.CLCover (of_c f);
  fd_rest : ~ UConsume.HRestGap (sealedB f) }.

Definition FSafe f := FValid f /\ ~ FConf f /\ FDone f.
Definition FViol f := FValid f /\ FConf f.
Definition FGap f := FValid f /\ ~ FConf f /\ ~ FDone f.
Definition FIll f := ~ FValid f.

Theorem fverdicts f : ~ (FSafe f /\ FViol f) /\ ~ (FSafe f /\ FGap f) /\ ~ (FViol f /\ FGap f) /\
  (FIll f -> ~ FSafe f /\ ~ FViol f /\ ~ FGap f).
Proof. unfold FSafe, FViol, FGap, FIll. tauto. Qed.

Theorem fviol_kind f : FViol f -> FValid f /\ (FConfA f \/ FConfT f \/ FConfH f \/ FConfB f).
Proof. intros (V & C). split; [exact V|exact C]. Qed.

(** Every new conflict is an old one ([fconf_old]); an old one that is no
    longer a conflict is a response relayed with only V-C13's change
    ([fconf_vc13]). *)
Theorem fconf_old f : FConf f -> FConfC f \/ FConfB f.
Proof.
  pose proof (convr_q (cut f)) as Q.
  unfold FConf, FConfA, FConfT, FConfH, FConfC, UObsC.CConf, UObsD.DConf, UCand2.TConflictV. tauto.
Qed.
Theorem fconf_vc13 f : FConfC f -> ~ FConf f -> ConvR UV02T.J21q (cut f) /\ ~ ConvR UConvR5.J21r (cut f).
Proof. unfold FConf, FConfA, FConfT, FConfH, FConfC, UObsC.CConf, UObsD.DConf, UCand2.TConflictV. tauto. Qed.

Theorem fsafe_csafe f : FSafe f -> ~ ConvR UV02T.J21q (cut f) -> UObsC.CSafe (of_c f).
Proof.
  intros (V & N & D) R. split; [exact V|split; [|split; [exact (fd_settled _ D)|exact (fd_lengths _ D)]]].
  revert N R. unfold FConf, FConfA, FConfT, FConfH, UObsC.CConf, UObsD.DConf, UCand2.TConflictV. tauto.
Qed.
Theorem fsafe_dsafe f : FSafe f -> ~ ConvR UV02T.J21q (cut f) -> UObsD.DSafe (UObsC.oc_obs (of_c f)).
Proof. intros S R. exact (UObsC.csafe_dsafe _ (fsafe_csafe _ S R)). Qed.

Theorem cviol_fviol f : UObsC.CViol (of_c f) -> (ConvR UV02T.J21q (cut f) -> ConvR UConvR5.J21r (cut f)) -> FViol f.
Proof.
  intros (V & C) R. split; [exact V|]. revert C R. unfold FConf, FConfA, FConfT, FConfH, UObsC.CConf, UObsD.DConf, UCand2.TConflictV. tauto.
Qed.

Theorem bound_viol f : FValid f -> ~ UBoundOK.HBoundOK (hopB f) -> FViol f.
Proof. intros V N. split; [exact V|right; right; right; left; exact N]. Qed.
Theorem intact_viol f : FValid f -> ~ UConsume.HIntact (hopB f) -> FViol f.
Proof. intros V N. apply bound_viol; [exact V|intros [I _]; exact (N I)]. Qed.

Theorem rest_gap f : FValid f -> ~ FConf f -> UConsume.HRestGap (sealedB f) -> FGap f /\ ~ FViol f /\ ~ FSafe f.
Proof.
  intros V N R. split; [split; [exact V|split; [exact N|intros D; exact (fd_rest _ D R)]]|].
  split; [intros (_ & C); exact (N C)|intros (_ & _ & D); exact (fd_rest _ D R)].
Qed.

Theorem unknown_fgap f : FValid f -> ~ FConf f -> UObsC.CLUnk (of_c f) -> FGap f.
Proof. intros V N U. split; [exact V|split; [exact N|intros D; exact (proj1 (fd_lengths _ D) U)]]. Qed.
