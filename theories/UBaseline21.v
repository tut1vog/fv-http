(** * F300 (file UBaseline21): the frozen 21 as fixed theorem types

    One [Example] for every v0.2 and two-hop regression of the 21 frozen
    historical violations ([evidence/sd-ii-vi/baseline21.json]): each
    states the expected type in full (unit, observation, premises,
    verdict) and is proved by the regression theorem itself.  A theorem
    whose statement is weakened, or whose premises change, no longer has
    this type and the build fails.  The file is frozen: its hash is in the
    register, and [scripts/check-baseline21.py] checks it. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import XOne XOneH1B UViewC UV02.
From FvHttp Require UHist1 UHist1F UHist2 XOneH1Hist UFaith UFaith2 UCand2 UMech XTwoHF XTwo HCCv1 RHist5 SHist1 SHist2 SHist3 SLHist H1Joint RHccI UV02R UV02T.
Import ListNotations.
Import UV02T.

Section Frozen.
Import XOneH1Hist.

(* PH-01 *)
Example b_PH01_x_ph01_Q : forall e x, HCCv1.WF e -> RHist5.Rep x (SHist1.up_of e) -> SLHist.StartInside (H1Joint.x_cw x) (H1Joint.x_sr x) -> QViol (alpha_e e).
Proof. exact UV02R.x_ph01_Q. Qed.

(* PH-05 *)
Example b_PH05_x_body_next_Q : forall e, HCCv1.WF e -> SHist2.BodyAsNext e -> QViol (alpha_e e).
Proof. exact UV02R.x_body_next_Q. Qed.

(* PH-06 *)
Example b_PH06_crossesX_Q : forall o, HWF o -> UHist1F.CrossesX o -> QViol o.
Proof. exact UV02R.crossesX_Q. Qed.

(* PH-08 *)
Example b_PH08_x_starts_inside_Q : forall e, HCCv1.WF e -> SHist3.StartsInside e -> QViol (alpha_e e).
Proof. exact UV02R.x_starts_inside_Q. Qed.

(* PH-08 *)
Example b_PH08_startsX_Q : forall o, HWF o -> UHist1F.StartsInsideX o -> QViol o.
Proof. exact UV02R.startsX_Q. Qed.

(* PH-10 *)
Example b_PH10_x_field_split_Q : forall e, HCCv1.WF e -> SHist2.FieldSplit e -> QViol (alpha_e e).
Proof. exact UV02R.x_field_split_Q. Qed.

(* PH-19 *)
Example b_PH19_x_early_cut_Q : forall e, HCCv1.WF e -> SHist2.EarlyCut e -> QViol (alpha_e e).
Proof. exact UV02R.x_early_cut_Q. Qed.

(* PH-20 *)
Example b_PH20_early_end_Q : forall o, HWF o -> UHist1.EarlyEnd o -> QViol o.
Proof. exact UV02R.early_end_Q. Qed.

(* PH-23 *)
Example b_PH23_x_ph23_Q : forall e x, HCCv1.WF e -> RHist5.Rep x (SHist1.up_of e) -> SLHist.TwoInOne (H1Joint.x_cw x) (H1Joint.x_sr x) -> QViol (alpha_e e).
Proof. exact UV02R.x_ph23_Q. Qed.

(* PH-24 *)
Example b_PH24_x_role_split_Q : forall e, HCCv1.WF e -> SHist1.RoleSplit e -> QViol (alpha_e e).
Proof. exact UV02R.x_role_split_Q. Qed.

(* PH-32 *)
Example b_PH32_facts32_Q : forall o, HWF o -> UHist2.Facts32 o -> QViol o.
Proof. exact UV02R.facts32_Q. Qed.

(* PH-39 *)
Example b_PH39_x_ph39_next_Q : forall e, HCCv1.WF e -> SHist3.OverReadNext e -> QViol (alpha_e e).
Proof. exact UV02R.x_ph39_next_Q. Qed.

(* PH-40 *)
Example b_PH40_x_cross_record_Q : forall e, HCCv1.WF e -> SHist3.CrossRecord e -> QViol (alpha_e e).
Proof. exact UV02R.x_cross_record_Q. Qed.

(* PH-03 *)
Example b_PH03_other_end_Q : forall o, HWF o -> UHist1.OtherEnd o -> QViol o.
Proof. exact UV02R.other_end_Q. Qed.

(* PH-02 *)
Example b_PH02_m02_Q : QViol UMech.o02.
Proof. exact UV02R.m02_Q. Qed.

(* PH-02 *)
Example b_PH02_f02_Q : QViol UFaith2.f02.
Proof. exact UV02R.f02_Q. Qed.

(* PH-21 *)
Example b_PH21_m21_Q : QTViol XTwoHF.J21 UMech.t21 /\ QViol (XTwo.tb UMech.t21).
Proof. exact UV02R.m21_Q. Qed.

(* PH-21 *)
Example b_PH21_f21_Q : QViol UFaith2.f21.
Proof. exact UV02R.f21_Q. Qed.

(* PH-21 *)
Example b_PH21_f21two_Q : QTViol XTwoHF.J21 UFaith2.f21two.
Proof. exact UV02R.f21two_Q. Qed.

(* PH-21 *)
Example b_PH21_m21_T : TViolQ UMech.t21.
Proof. exact UV02T.m21_T. Qed.

(* PH-21 *)
Example b_PH21_f21two_T : TViolQ UFaith2.f21two.
Proof. exact UV02T.f21two_T. Qed.

(* PH-28 *)
Example b_PH28_m28_Q : QTViol XTwoHF.J21 UMech.t28.
Proof. exact UV02R.m28_Q. Qed.

(* PH-28 *)
Example b_PH28_f28_Q : QTViol XTwoHF.J21 (UFaith.ftwo UMech.va28 65 (nth 0 UMech.wr28 UMech.dreq) (nth 0 UMech.wr28 UMech.dreq)).
Proof. exact UV02R.f28_Q. Qed.

(* PH-28 *)
Example b_PH28_m28_T : TViolQ UMech.t28.
Proof. exact UV02T.m28_T. Qed.

(* PH-28 *)
Example b_PH28_f28_T : TViolQ (UFaith.ftwo UMech.va28 65 (nth 0 UMech.wr28 UMech.dreq) (nth 0 UMech.wr28 UMech.dreq)).
Proof. exact UV02T.f28_T. Qed.

(* PH-29 *)
Example b_PH29_f29_Q : QTViol XTwoHF.J21 (UFaith.ftwo UMech.va29 68 UFaith.req29 (nth 0 UMech.rd29 UMech.dreq)).
Proof. exact UV02R.f29_Q. Qed.

(* PH-29 *)
Example b_PH29_m29_ill : UV02.QTIll XTwoHF.J21 UMech.t29.
Proof. exact UV02R.m29_ill. Qed.

(* PH-29 *)
Example b_PH29_f29_T : TViolQ (UFaith.ftwo UMech.va29 68 UFaith.req29 (nth 0 UMech.rd29 UMech.dreq)).
Proof. exact UV02T.f29_T. Qed.

(* PH-29 *)
Example b_PH29_m29_ill_T : TIllQ UMech.t29.
Proof. exact UV02T.m29_ill_T. Qed.

(* PH-29 *)
Example b_PH29_m29_conf_T : UCand2.TConflictV J21q UMech.t29.
Proof. exact UV02T.m29_conf_T. Qed.

(* PH-30 *)
Example b_PH30_f30_Q : QTViol XTwoHF.J21 (UFaith.ftwo UMech.va30 75 UMech.req30 (nth 0 UMech.rd30 UMech.dreq)).
Proof. exact UV02R.f30_Q. Qed.

(* PH-30 *)
Example b_PH30_m30_ill : UV02.QTIll XTwoHF.J21 UMech.t30 /\ UCand2.TConflictV XTwoHF.J21 UMech.t30.
Proof. exact UV02R.m30_ill. Qed.

(* PH-30 *)
Example b_PH30_f30_T : TViolQ (UFaith.ftwo UMech.va30 75 UMech.req30 (nth 0 UMech.rd30 UMech.dreq)).
Proof. exact UV02T.f30_T. Qed.

(* PH-30 *)
Example b_PH30_m30_ill_T : TIllQ UMech.t30.
Proof. exact UV02T.m30_ill_T. Qed.

(* PH-30 *)
Example b_PH30_m30_conf_T : UCand2.TConflictV J21q UMech.t30.
Proof. exact UV02T.m30_conf_T. Qed.

End Frozen.
