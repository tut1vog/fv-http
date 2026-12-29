(** * SD-2.0-X: nine pairs, and HTTP/2 read by each end for itself (SD2-F46)

    [TRFreeSide] and what there was of HTTP/1.1 and HTTP/3, put together in
    each way.

    - [nine_breach]: a breach of the core is a desync, and a desync a
      breach; [nine_core]: the core holds if and only if there is none.  Of
      HTTP/1.1 and of HTTP/2 nothing is asked, and of HTTP/3 [Good3].
      [Given_labelled] is not asked ([TRBreachCore]);
    - [nine_units], [nine_units_core]: with the units of no message
      ([TRUnitsPair]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFH2Push HFH2Control HFH2State HFServerConn HFClientConn HFConn HFXRun HFXInst HFXProxy HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Free HFXH2Front HFXBack HFXBackH1 HFXBackH2 HFXBackH3 QARead QAPair QABound TRBook TRCommon TRHop TRStreams TRPledge TRStand TROnePlace TROrigin TRGate TRVia2 TRConn3 TRVia3 TRCross TRTalk TRBack HFXBackH3Done HFXH3Free TRBackKinds TRDesync TRDesyncVia TRDesyncThree TRExact3 TRDesyncPair TRBreach TRBreach3 TRBreachVia TRBreachPair TRBreachCore TRBackPlay TRFreeTwo TRFreeRun TRFreeSide TRUnits TRUnits2 TRUnits3 TRUnitsPair.
Import ListNotations.
Set Default Goal Selector "!".

Section Nine.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Hypothesis Sd : Solid rd.
Hypothesis Md : Moves rd.
Hypothesis Td : Stops rd.
Hypothesis Su : Solid ru.
Variable Fit : nat -> list answer2 -> list meaning -> Prop.
Definition down_any (v : version) : side_down := match v with Http1 => down_one rd cd sd Sd Md Td | Http2 => down_free Fit | Http3 => down_three end.
Definition up_any (v : version) : side_up := match v with Http1 => up_one ru cu su Su | Http2 => up_free | Http3 => up_three end.
Lemma any_down v : Down_breach (down_any v). Proof. destruct v; [apply one_down|apply free_down|exact three_down]. Qed.
Lemma any_for v : Down_for (down_any v). Proof. destruct v; [apply one_for|apply free_for|exact three_for]. Qed.
Lemma any_up v : Up_breach (up_any v). Proof. destruct v; [apply one_up|exact free_up|exact three_up]. Qed.
Section Pair.
Variables (vd vu : version) (G : plan (dw_F (down_any vd)) (uw_B (up_any vu))).
Theorem nine_breach t s : BRun G (dw_0 (down_any vd)) t s -> dw_Good (down_any vd) (downs_b t) -> (forall c, uw_Good (up_any vu) (ups_b c t)) ->
  (Breach (facts_all (down_any vd) (up_any vu) t) <-> Desync (told_all (down_any vd) (up_any vu) t)).
Proof. exact (sides_breach _ _ G (any_down vd) (any_for vd) (any_up vu) t s). Qed.
Theorem nine_core t s : BRun G (dw_0 (down_any vd)) t s -> dw_Good (down_any vd) (downs_b t) -> (forall c, uw_Good (up_any vu) (ups_b c t)) ->
  (Core (facts_all (down_any vd) (up_any vu) t) <-> ~ Desync (told_all (down_any vd) (up_any vu) t)).
Proof. exact (sides_told_core _ _ G t s). Qed.
End Pair.
Definition took_dn v : list (f_ev (dw_F (down_any v))) -> dw_L (down_any v) -> nat -> nat -> Prop := match v with Http1 => fun _ _ _ _ => False | Http2 => fun l => Took2 (ievs_of l) | Http3 => fun l => Took3 (cevs_of l) end.
Definition unsent_dn v : list (f_ev (dw_F (down_any v))) -> dw_L (down_any v) -> nat -> Prop := match v with Http1 => fun _ _ _ => False | Http2 => fun l => Unsent2 (ievs_of l) | Http3 => fun l => Unsent3 (cevs_of l) end.
Definition took_up v : list (b_ev (uw_B (up_any v))) -> uw_L (up_any v) -> nat -> nat -> Prop := match v with Http1 => fun _ _ _ _ => False | Http2 => fun l => Took2 l | Http3 => fun l => Took3 l end.
Definition unsent_up v : list (b_ev (uw_B (up_any v))) -> uw_L (up_any v) -> nat -> Prop := match v with Http1 => fun _ _ _ => False | Http2 => fun l => Unsent2 l | Http3 => fun l => Unsent3 l end.
Lemma took_dn_one v l x p n n' : took_dn v l x p n -> took_dn v l x p n' -> n = n'.
Proof. destruct v; cbn; [tauto|apply took2_one|apply took3_one]. Qed.
Lemma took_up_one v l x p n n' : took_up v l x p n -> took_up v l x p n' -> n = n'.
Proof. destruct v; cbn; [tauto|apply took2_one|apply took3_one]. Qed.
Definition nine_facts vd vu := units_all (down_any vd) (up_any vu) (took_dn vd) (unsent_dn vd) (took_up vu) (unsent_up vu).
Definition nine_desync vd vu := Desync_all (down_any vd) (up_any vu) (took_dn vd) (unsent_dn vd) (took_up vu) (unsent_up vu).
Section Units.
Variables (vd vu : version) (G : plan (dw_F (down_any vd)) (uw_B (up_any vu))).
Theorem nine_units t s : BRun G (dw_0 (down_any vd)) t s -> dw_Good (down_any vd) (downs_b t) -> (forall c, uw_Good (up_any vu) (ups_b c t)) -> (Breach (nine_facts vd vu t) <-> nine_desync vd vu t).
Proof. exact (sides_units _ _ G _ _ _ _ (took_dn_one vd) (took_up_one vu) (any_down vd) (any_for vd) (any_up vu) t s). Qed.
Theorem nine_units_core t s : BRun G (dw_0 (down_any vd)) t s -> dw_Good (down_any vd) (downs_b t) -> (forall c, uw_Good (up_any vu) (ups_b c t)) -> (Core (nine_facts vd vu t) <-> ~ nine_desync vd vu t).
Proof. intros R Gd Gu. exact (units_core _ _ _ _ (took_all_one _ _ _ _ (took_dn_one vd) (took_up_one vu) t) (nine_core vd vu G t s R Gd Gu)). Qed.
End Units.
End Nine.
