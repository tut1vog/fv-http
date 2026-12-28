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
From FvHttp Require UV02 UV02R UCand2 UConvR5 UFinalI UObsC UObsD UV02T UFaith UFaith2 UMech XOne XTwo XOneView UTargetRT UBoundOK UConsume.
Import ListNotations.

Set Default Goal Selector "!".

Definition embed t : UFinalI.obsF := UFinalI.ObsF (UObsC.ObsC (UObsD.ObsD t [] [] [] []) []) false false.

Lemma bound_nil t : UObsC.EvBound (UObsC.ObsC (UObsD.ObsD t [] [] [] []) []).
Proof. split; [constructor|intros i n []]. Qed.

Theorem final_viol t : UV02T.TViolQ t -> (XTwo.ConvR UV02T.J21q t -> XTwo.ConvR UConvR5.J21r t) -> UFinalI.FViol (embed t).
Proof.
  intros V R. apply UFinalI.cviol_fviol; [|exact R]. split; [split; [exact (proj1 V)|exact (bound_nil t)]|left; left; exact (proj2 V)].
Qed.
Lemma final_hop t : UCand2.TWFV UV02T.J21q t -> XTwo.HopConf UV02T.J21q t -> UFinalI.FViol (embed t) /\ UFinalI.FConfH (embed t).
Proof. intros W H. split; [split; [split; [exact W|exact (bound_nil t)]|right; right; left; exact H]|exact H]. Qed.
Lemma final_convq t : UCand2.TWFV UV02T.J21q t -> XTwo.ConvQ UV02T.J21q t -> UFinalI.FViol (embed t) /\ UFinalI.FConfT (embed t).
Proof. intros W Q. split; [split; [split; [exact W|exact (bound_nil t)]|right; left; left; exact Q]|left; exact Q]. Qed.

Theorem final_ill t : UV02T.TIllQ t -> UFinalI.FIll (embed t).
Proof. intros N (V & _). exact (N V). Qed.

(** F315: each two-hop unit, with the kind of its conflict (none is a
    [ConvR], so V-C13 moves none). *)
Theorem r_f30 : UFinalI.FViol (embed (UFaith.ftwo UMech.va30 75 UMech.req30 (nth 0 UMech.rd30 UMech.dreq))) /\ UFinalI.FConfH (embed (UFaith.ftwo UMech.va30 75 UMech.req30 (nth 0 UMech.rd30 UMech.dreq))).
Proof.
  destruct UCand2.f30_kept as (W & _). apply final_hop; [exact W|right].
  destruct UFaith.f30 as (Wh & _ & (_ & C) & _). refine (UV02T.hop_b_noresp _ _ Wh C); reflexivity.
Qed.
Theorem r_f29 : UFinalI.FViol (embed (UFaith.ftwo UMech.va29 68 UFaith.req29 (nth 0 UMech.rd29 UMech.dreq))) /\ UFinalI.FConfH (embed (UFaith.ftwo UMech.va29 68 UFaith.req29 (nth 0 UMech.rd29 UMech.dreq))).
Proof.
  destruct UCand2.f29_kept as (W & _). apply final_hop; [exact W|right].
  destruct UFaith.f29 as (Wh & _ & (_ & C) & _). refine (UV02T.hop_b_noresp _ _ Wh C); reflexivity.
Qed.
Theorem r_f21two : UFinalI.FViol (embed UFaith2.f21two) /\ UFinalI.FConfH (embed UFaith2.f21two).
Proof.
  destruct UCand2.f21_kept as (W & _). apply final_hop; [exact W|right].
  destruct UFaith2.f21_viol as (Wh & (_ & C) & _). refine (UV02T.hop_b_noresp _ _ Wh C); reflexivity.
Qed.
Theorem r_f28 : UFinalI.FViol (embed (UFaith.ftwo UMech.va28 65 (nth 0 UMech.wr28 UMech.dreq) (nth 0 UMech.wr28 UMech.dreq))) /\ UFinalI.FConfT (embed (UFaith.ftwo UMech.va28 65 (nth 0 UMech.wr28 UMech.dreq) (nth 0 UMech.wr28 UMech.dreq))).
Proof.
  destruct UV02R.f28_Q as (W & _). apply final_convq; [exact W|]. destruct UFaith2.f28_reparse as (_ & _ & Q). exact Q.
Qed.
Theorem r_m21 : UFinalI.FViol (embed UMech.t21) /\ UFinalI.FConfH (embed UMech.t21).
Proof. destruct UV02R.m21_Q as ((W & _) & (_ & Q)). apply final_hop; [exact W|right; exact Q]. Qed.
Theorem r_m28 : UFinalI.FViol (embed UMech.t28) /\ UFinalI.FConfT (embed UMech.t28).
Proof. destruct UV02R.m28_Q as (W & _). apply final_convq; [exact W|]. destruct UMech.m28 as (_ & _ & _ & Q). exact Q. Qed.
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
Theorem dviol_fviol o s l : UObsD.DViol o -> (XTwo.ConvR UV02T.J21q (UObsD.od_cut o) -> XTwo.ConvR UConvR5.J21r (UObsD.od_cut o)) -> UFinalI.FViol (UFinalI.ObsF (UObsC.ObsC o []) s l).
Proof.
  intros (V & C) R. apply UFinalI.cviol_fviol; [|exact R]. split; [split; [exact V|split; [constructor|intros i n []]]|left; exact C].
Qed.
Theorem dmis_fviol o s l : UObsD.DValid o -> UObsD.DMis o -> UFinalI.FViol (UFinalI.ObsF (UObsC.ObsC o []) s l) /\ UFinalI.FConfA (UFinalI.ObsF (UObsC.ObsC o []) s l).
Proof. intros V M. split; [split; [split; [exact V|split; [constructor|intros i n []]]|left; right; right; right; exact M]|right; right; right; exact M]. Qed.

Theorem dsafe_fsafe c s : UObsD.DSafe (UObsC.oc_obs c) -> UObsC.EvBound c -> ~ UObsC.CLConf c -> ~ UObsC.CLUnk c -> UObsC.CLCover c ->
  XOne.Full UTargetRT.vfull2 (XOne.rqs (XTwo.ta (UObsD.od_cut (UObsC.oc_obs c)))) -> XOne.Full UTargetRT.vfull2 (XOne.rsp (XTwo.ta (UObsD.od_cut (UObsC.oc_obs c)))) ->
  UBoundOK.HBoundOK (XTwo.tb (UObsD.od_cut (UObsC.oc_obs c))) -> ~ UConsume.HRestGap (UConsume.Sealed (XTwo.tb (UObsD.od_cut (UObsC.oc_obs c))) s) ->
  UFinalI.FSafe (UFinalI.ObsF c s false).
Proof.
  intros (V & N & D) E Nc Nu Cv Tq Tr B R. split; [split; [exact V|exact E]|split].
  - pose proof (UFinalI.convr_q (UObsD.od_cut (UObsC.oc_obs c))) as Q. assert (Lf : false = true -> False) by discriminate. revert N Nc B Q Lf. unfold UFinalI.FConf, UFinalI.FConfA, UFinalI.FConfT, UFinalI.FConfH, UFinalI.FConfB, UObsD.DConf, UCand2.TConflictV. cbn. tauto.
  - constructor; [exact D|exact (conj Tq Tr)|split; [exact Nu|exact Cv]|exact R].
Qed.

(** ** One-hop units
    A one-hop violation of v0.2 ([UV02.QViol]: hop B's conflict under
    V-C8 and V-C2) stays a final violation in every valid two-hop record
    whose hop B it is ([hop_b_final]): HCC-X's [HopConf] is part of the
    two-hop conflict.  The units of the frozen 21 stated on one hop are so
    carried over wherever they occur behind a proxy; a two-hop record of
    each is not constructed here. *)
Theorem hop_b_final f : UFinalI.FValid f -> UV02.QConflict (UFinalI.hopB f) -> UFinalI.FViol f /\ UFinalI.FConfH f.
Proof.
  intros V C. assert (R : UFinalI.FConfH f) by (right; exact C). split; [split; [exact V|right; right; left; exact R]|exact R].
Qed.

(** ** F315: the one-hop units as hop B of a two-hop record
    [solo o]: hop A taken from the record of PH-21's rebuild (well formed),
    hop B the one-hop observation [o], no forwarding, relay or disposition
    rows.  [solo_viol]: a one-hop violation of v0.2 ([UV02.QViol]) is a
    final violation there, of the one-hop kind.  So every one-hop unit of
    the frozen 21, stated as [QViol] ([UV02R.boundary_Q] … [x_component_Q],
    [f02_Q], [f21_Q], [m02_Q]), keeps its verdict on the final interface:
    [r_f02], [r_f21], [r_m02] for the concrete ones. *)
Definition solo (o : XOneH1B.hobs) : XTwo.two (@XOne.obs XOneView.view1) XOneH1B.hobs :=
  XTwo.Two (XTwo.ta UFaith2.f21two) o [] false [] [] false [] [].

Theorem solo_viol o : UV02.QViol o -> UFinalI.FViol (embed (solo o)) /\ UFinalI.FConfH (embed (solo o)).
Proof.
  intros (W & C). destruct UCand2.f21_kept as (((WA & _) & _) & _).
  apply final_hop.
  - split; [split; [exact WA|split; [exact W|split; constructor]]|split].
    + intros (_ & y & i & _ & [] & _).
    + intros (kA & kB & [] & _).
  - right. exact C.
Qed.

Theorem r_f02 : UFinalI.FViol (embed (solo UFaith2.f02)) /\ UFinalI.FConfH (embed (solo UFaith2.f02)).
Proof. exact (solo_viol _ UV02R.f02_Q). Qed.
Theorem r_f21 : UFinalI.FViol (embed (solo UFaith2.f21)) /\ UFinalI.FConfH (embed (solo UFaith2.f21)).
Proof. exact (solo_viol _ UV02R.f21_Q). Qed.
Theorem r_m02 : UFinalI.FViol (embed (solo UMech.o02)) /\ UFinalI.FConfH (embed (solo UMech.o02)).
Proof. exact (solo_viol _ UV02R.m02_Q). Qed.
