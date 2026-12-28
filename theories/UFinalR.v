(** * SD-II-VI, F312 (file UFinalR): the regressions on the final
      interface (first part: the two-hop historical units)

    A two-hop record [t] alone, with no stream rows, no length log and no
    seal, is the final observation [embed t].  [final_viol]: a two-hop
    violation of [UV02T] is a final violation (of response attribution,
    [FConfR]); [final_ill]: an ill-recorded one stays ill-recorded.  So
    every two-hop unit of the frozen 21 keeps its verdict on [UFinalI]:
    PH-21, PH-28, PH-29, PH-30 ([r_f21two] … [r_m29_ill]).  The one-hop
    units, SD-TR's controls, HS, RT and RS executions are the next parts
    of F312. *)
From Stdlib Require Import List.
From FvHttp Require UV02 UFinalI UObsC UObsD UV02T UFaith UFaith2 UMech XOne XTwo XOneView UTargetRT UBoundOK UConsume.
Import ListNotations.

Set Default Goal Selector "!".

Definition embed t : UFinalI.obsF := UFinalI.ObsF (UObsC.ObsC (UObsD.ObsD t [] [] [] []) []) false.

Lemma bound_nil t : UObsC.EvBound (UObsC.ObsC (UObsD.ObsD t [] [] [] []) []).
Proof. split; [constructor|intros i n []]. Qed.

Theorem final_viol t : UV02T.TViolQ t -> UFinalI.FViol (embed t) /\ UFinalI.FConfR (embed t).
Proof.
  intros V. assert (C : UObsC.CViol (UObsC.ObsC (UObsD.ObsD t [] [] [] []) [])).
  { split; [split; [exact (proj1 V)|exact (bound_nil t)]|left; left; exact (proj2 V)]. }
  split; [exact (UFinalI.cviol_fviol (embed t) C)|exact (proj2 C)].
Qed.
Lemma final_viol_fix t : UV02T.TViolQ t -> UFinalI.FViol (embed t).
Proof. intros V. exact (proj1 (final_viol t V)). Qed.

Theorem final_ill t : UV02T.TIllQ t -> UFinalI.FIll (embed t).
Proof. intros N (V & _). exact (N V). Qed.

Theorem r_f30 : UFinalI.FViol (embed (UFaith.ftwo UMech.va30 75 UMech.req30 (nth 0 UMech.rd30 UMech.dreq))).
Proof. exact (final_viol_fix _ UV02T.f30_T). Qed.
Theorem r_f29 : UFinalI.FViol (embed (UFaith.ftwo UMech.va29 68 UFaith.req29 (nth 0 UMech.rd29 UMech.dreq))).
Proof. exact (final_viol_fix _ UV02T.f29_T). Qed.
Theorem r_f21two : UFinalI.FViol (embed UFaith2.f21two).
Proof. exact (final_viol_fix _ UV02T.f21two_T). Qed.
Theorem r_f28 : UFinalI.FViol (embed (UFaith.ftwo UMech.va28 65 (nth 0 UMech.wr28 UMech.dreq) (nth 0 UMech.wr28 UMech.dreq))).
Proof. exact (final_viol_fix _ UV02T.f28_T). Qed.
Theorem r_m21 : UFinalI.FViol (embed UMech.t21).
Proof. exact (final_viol_fix _ UV02T.m21_T). Qed.
Theorem r_m28 : UFinalI.FViol (embed UMech.t28).
Proof. exact (final_viol_fix _ UV02T.m28_T). Qed.
Theorem r_m30_ill : UFinalI.FIll (embed UMech.t30).
Proof. exact (final_ill _ UV02T.m30_ill_T). Qed.
Theorem r_m29_ill : UFinalI.FIll (embed UMech.t29).
Proof. exact (final_ill _ UV02T.m29_ill_T). Qed.

(** ** SD-TR's controls: what carries over
    A [UObsD] violation (misdelivery, [DMis], or a two-hop conflict) is a
    final violation with no length log ([dviol_fviol]): SD-TR's Viol
    controls ([half_wrong], [begun_wrong], through [TRVerdict.final_runs])
    stay Viol.  A [UObsD] Safe is a final Safe exactly when the other
    obligations hold too ([dsafe_fsafe]): every relayed response's length
    checked and known, hop A's targets identified, hop B's boundaries
    right, no unsealed rest.  For SD-TR's Safe controls these are the
    remaining part of F312. *)
Theorem dviol_fviol o s : UObsD.DViol o -> UFinalI.FViol (UFinalI.ObsF (UObsC.ObsC o []) s).
Proof.
  intros (V & C). split; [split; [exact V|split; [constructor|intros i n []]]|left; left; exact C].
Qed.

Theorem dsafe_fsafe c s : UObsD.DSafe (UObsC.oc_obs c) -> UObsC.EvBound c -> ~ UObsC.CLConf c -> ~ UObsC.CLUnk c -> UObsC.CLCover c ->
  XOne.Full UTargetRT.vfull2 (XOne.rqs (XTwo.ta (UObsD.od_cut (UObsC.oc_obs c)))) -> XOne.Full UTargetRT.vfull2 (XOne.rsp (XTwo.ta (UObsD.od_cut (UObsC.oc_obs c)))) ->
  UBoundOK.HBoundOK (XTwo.tb (UObsD.od_cut (UObsC.oc_obs c))) -> ~ UConsume.HRestGap (UConsume.Sealed (XTwo.tb (UObsD.od_cut (UObsC.oc_obs c))) s) ->
  UFinalI.FSafe (UFinalI.ObsF c s).
Proof.
  intros (V & N & D) E Nc Nu Cv Tq Tr B R. split; [split; [exact V|exact E]|split].
  - intros [[C|C]|C]; [exact (N C)|exact (Nc C)|exact (C B)].
  - constructor; [exact D|exact (conj Tq Tr)|split; [exact Nu|exact Cv]|exact R].
Qed.

(** ** One-hop units
    A one-hop violation of v0.2 ([UV02.QViol]: hop B's conflict under
    V-C8 and V-C2) stays a final violation in every valid two-hop record
    whose hop B it is ([hop_b_final]): HCC-X's [HopConf] is part of the
    two-hop conflict.  The units of the frozen 21 stated on one hop are so
    carried over wherever they occur behind a proxy; a two-hop record of
    each is not constructed here. *)
Theorem hop_b_final f : UFinalI.FValid f -> UV02.QConflict (UFinalI.hopB f) -> UFinalI.FViol f /\ UFinalI.FConfR f.
Proof.
  intros V C. assert (R : UFinalI.FConfR f) by (left; left; left; right; exact C). split; [split; [exact V|left; exact R]|exact R].
Qed.
