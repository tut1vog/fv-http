(** * SD-II-VI, F311 (file UFinalI): one final verdict interface for v0.2

    The parts registered so far, in one record and one set of verdicts.
    [UObsD] (V-16's misdelivery [DMis], V-17's settling [DDone]), [UObsC]
    (the Content-Length judgement, F296 to F299, F307, F308), [UConsume]
    (request consumption, F304 to F306: [HIntact], and a rest without the
    seal is a Gap), F301 (hop B's unconsumed requests: through the seal,
    not [brc]) and F302 (hop A's target identities: [UTargetRT.vfull2]).

    - validity: [UObsC.CValid] (V-C9's two-hop record checks and the
      length log bound to writes);
    - conflict ([FConf]): [UObsC.CConf] (two-hop conflicts, [DMis], a
      length conflict) or hop B's consumption not intact;
    - completeness ([FDone]): [DDone]; every hop-A view [vfull2] (target
      identity as V-C10 makes it, the other parts as v0.1: [Full], not
      one-hop [Complete], whose record and finish clauses [DDone]
      replaces for exchanges the client abandoned; F316); every relayed
      response's length checked in context and known; no rest without
      the seal on hop B.

    Results: [fverdicts]; [fsafe_csafe] and [fsafe_dsafe] (a final Safe is
    a Safe of each part: nothing is relaxed); [cviol_fviol] (every
    violation of the parts stays one); [intact_viol] (consumption not
    intact is a violation); [rest_gap] (a rest without the seal is a Gap,
    not a violation, F304); [unknown_fgap] (an unknown length is a Gap).

    The boundary obligation is SD-TR-IV's candidate [BoundaryOK] on the
    observation ([UBoundOK.HBoundOK]: [HIntact] and an announced end is
    right); [bound_viol].  How v0.2 takes it in depends on the user's
    review of SD-TR-IV (#896).

    Which candidates are in this interface is the user's to decide: the
    consumption condition is SD-TR-III's candidate [TRConsume.Intact]
    (#895, not yet reviewed), V-C13 is not in it. *)
From Stdlib Require Import List.
From FvHttp Require Import XOne XOneView XTwo.
From FvHttp Require UObsD UObsC UConsume UBoundOK UTargetRT UV02T XOneH1B.
Import ListNotations.

Set Default Goal Selector "!".

Record obsF := ObsF { of_c : UObsC.obsC; of_seal : bool }.
Local Notation cut f := (UObsD.od_cut (UObsC.oc_obs (of_c f))).

Definition hopB (f : obsF) : XOneH1B.hobs := tb (cut f).
Definition sealedB (f : obsF) : UConsume.sealed_obs := UConsume.Sealed (hopB f) (of_seal f).

Definition FValid f := UObsC.CValid (of_c f).
(** Two obligations, kept apart (the user's ruling on #895): response
    attribution ([FConfR]) and request boundaries ([FConfB]).  Neither
    covers the other ([TRConsume.later_apart]); [fviol_kind] says which
    one a violation breaks. *)
Definition FConfR f := UObsC.CConf (of_c f).
Definition FConfB f := ~ UBoundOK.HBoundOK (hopB f).
Definition FConf f := FConfR f \/ FConfB f.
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

Theorem fviol_kind f : FViol f -> FValid f /\ (FConfR f \/ FConfB f).
Proof. intros (V & C). split; [exact V|exact C]. Qed.

Theorem fsafe_csafe f : FSafe f -> UObsC.CSafe (of_c f).
Proof.
  intros (V & N & D). split; [exact V|split; [intros C; apply N; left; exact C|split; [exact (fd_settled _ D)|exact (fd_lengths _ D)]]].
Qed.
Theorem fsafe_dsafe f : FSafe f -> UObsD.DSafe (UObsC.oc_obs (of_c f)).
Proof. intros S. exact (UObsC.csafe_dsafe _ (fsafe_csafe _ S)). Qed.

Theorem cviol_fviol f : UObsC.CViol (of_c f) -> FViol f.
Proof. intros (V & C). split; [exact V|left; exact C]. Qed.

Theorem bound_viol f : FValid f -> ~ UBoundOK.HBoundOK (hopB f) -> FViol f.
Proof. intros V N. split; [exact V|right; exact N]. Qed.
Theorem intact_viol f : FValid f -> ~ UConsume.HIntact (hopB f) -> FViol f.
Proof. intros V N. apply bound_viol; [exact V|intros [I _]; exact (N I)]. Qed.

Theorem rest_gap f : FValid f -> ~ FConf f -> UConsume.HRestGap (sealedB f) -> FGap f /\ ~ FViol f /\ ~ FSafe f.
Proof.
  intros V N R. split; [split; [exact V|split; [exact N|intros D; exact (fd_rest _ D R)]]|].
  split; [intros (_ & C); exact (N C)|intros (_ & _ & D); exact (fd_rest _ D R)].
Qed.

Theorem unknown_fgap f : FValid f -> ~ FConf f -> UObsC.CLUnk (of_c f) -> FGap f.
Proof. intros V N U. split; [exact V|split; [exact N|intros D; exact (proj1 (fd_lengths _ D) U)]]. Qed.
