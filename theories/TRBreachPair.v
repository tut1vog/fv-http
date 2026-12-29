(** * SD-2.0-X (SD2-F52, F53): [TRBreachVia] of the executions

    - [sides_breach]: of an execution through an intermediary, whichever
      two sides are put together: a breach of the core is a desync, and a
      desync a breach.  [TRDesyncPair.sides_exact] has this by a double
      negation, and asks [Given_labelled] of the execution; with [Told]
      that is asked no more.
    - [four_breach]: HTTP/1.1 or HTTP/3 on either side.  What is asked of
      an HTTP/3 connection is [Good3], for which see [TRWay3]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFH2Push HFH2Control HFH2State HFServerConn HFClientConn HFConn HFXRun HFXInst HFXProxy HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Front HFXBack HFXBackH1 HFXBackH2 HFXBackH3 QARead QAPair QABound TRBook TRCommon TRHop TRStreams TRPledge TRStand TROnePlace TROrigin TRGate TRVia2 TRConn3 TRVia3 TRCross TRTalk TRBack HFXBackH3Done HFXH3Free TRBackKinds TRDesync TRDesyncVia TRDesyncThree TRExact3 TRDesyncPair TRBreach TRBreach3 TRBreachVia.
Import ListNotations.
Set Default Goal Selector "!".

(** Of a side: what is wrong on it is a desync, and a response begun for a
    request that is labelled is for that one. *)
Definition Down_breach (a : side_down) : Prop := forall l d, FRun (dw_F a) (dw_0 a) l d -> dw_Good a l -> (Breach (dw_K a l) <-> Desync (dw_E a l)).
Definition Down_for (a : side_down) : Prop := forall l d x m q, FRun (dw_F a) (dw_0 a) l d -> In x (flat_map (f_puts (dw_F a)) l) -> dw_Stood a l x m -> dw_K a l (Answers m q) -> dw_Asked a l (fst (f_at (dw_F a) x)) q.
Definition Up_breach (b : side_up) : Prop := forall l s, BConn (uw_B b) l s -> uw_Good b l -> (Breach (uw_K b l) <-> Desync (uw_E b l)).

Section Sides.
Variables (a : side_down) (b : side_up) (G : plan (dw_F a) (uw_B b)).
Hypothesis Bd : Down_breach a.
Hypothesis Fd : Down_for a.
Hypothesis Bu : Up_breach b.
Local Abbreviation event := (bev (dw_F a) (uw_B b)).
Definition told_all (t : list event) := Deeds (dw_Asked a (downs_b t)) (SentB (dw_F a) (uw_B b) (uw_q b) t) (Told (dw_K a (downs_b t)) (GivenB (dw_F a) (uw_B b) (dw_Stood a) (uw_p b) t)) (dw_E a (downs_b t)) (fun c => uw_E b (ups_b c t)).
Theorem sides_breach t s : BRun G (dw_0 a) t s -> dw_Good a (downs_b t) -> (forall c, uw_Good b (ups_b c t)) -> (Breach (facts_all a b t) <-> Desync (told_all t)).
Proof.
  intros R Gd Gu. pose proof (down_part _ _ _ _ _ _ R) as D.
  assert (Fo : forall m i src q, GivenB (dw_F a) (uw_B b) (dw_Stood a) (uw_p b) t m i src -> dw_K a (downs_b t) (Answers m q) -> dw_Asked a (downs_b t) i q).
  { intros m i src q (x & s0 & I & S & -> & _) A. refine (Fd _ _ _ _ _ D _ S A). rewrite <- (gives_put _ _ _ _ _ _ R). exact (in_map fst _ _ I). }
  assert (Ec : forall c, Breach (uw_K b (ups_b c t)) <-> Desync (uw_E b (ups_b c t))) by (intros c; destruct (up_part_all _ _ _ _ _ _ c R) as (u & U); exact (Bu _ _ U (Gu c))).
  assert (Ds : Down_side (dw_K a (downs_b t)) (dw_Asked a (downs_b t)) (SentB (dw_F a) (uw_B b) (uw_q b) t) (GivenB (dw_F a) (uw_B b) (dw_Stood a) (uw_p b) t)) by exact (run_down _ _ G _ _ _ _ _ _ _ (dw_ok a) _ _ R).
  assert (Us : Up_side (fun c => uw_K b (ups_b c t)) (SentB (dw_F a) (uw_B b) (uw_q b) t)) by exact (run_up _ _ G _ _ _ _ (uw_ok b) _ _ R). split.
  - exact (breach_whole (dw_K a (downs_b t)) (fun c => uw_K b (ups_b c t)) (dw_Asked a (downs_b t)) (SentB (dw_F a) (uw_B b) (uw_q b) t) (GivenB (dw_F a) (uw_B b) (dw_Stood a) (uw_p b) t) Us (dw_E a (downs_b t)) (fun c => uw_E b (ups_b c t)) (dw_in a (downs_b t)) (fun c => uw_in b (ups_b c t)) (fun c => uw_made b (ups_b c t)) (fun c => uw_none b (ups_b c t)) Fo (proj1 (Bd _ _ D Gd)) (fun c => proj1 (Ec c))).
  - exact (whole_breach (dw_K a (downs_b t)) (fun c => uw_K b (ups_b c t)) (dw_Asked a (downs_b t)) (SentB (dw_F a) (uw_B b) (uw_q b) t) (GivenB (dw_F a) (uw_B b) (dw_Stood a) (uw_p b) t) Ds Us (dw_E a (downs_b t)) (fun c => uw_E b (ups_b c t)) (dw_in a (downs_b t)) (fun c => uw_in b (ups_b c t)) (fun c => uw_made b (ups_b c t)) (fun c => uw_none b (ups_b c t)) Fo (proj2 (Bd _ _ D Gd)) (fun c => proj2 (Ec c))).
Qed.
(** The deeds of before give the same where [Given_labelled] holds. *)
Theorem sides_told t : Given_labelled a b t -> (Desync (told_all t) <-> Desync (deeds_all a b t)).
Proof. intros La. exact (told_same _ _ _ _ _ _ La). Qed.
End Sides.

Section One.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
Hypothesis Mo : Moves r.
Hypothesis St : Stops r.
Lemma one_down : Down_breach (down_one r cc sc So Mo St).
Proof. intros l d R _. exact (wire_breach _ _ _ _ _ So (frun_rule _ _ _ _ _ R)). Qed.
Lemma one_for : Down_for (down_one r cc sc So Mo St).
Proof.
  intros l d x m q R I (-> & _) A. apply frun_rule in R. apply answers_same, wire_answers in A as (g & l0 & w & a & n & _ & L & E & ->). injection E as E. rewrite <- E in L. exists d, a. split; [exact R|]. split; [|reflexivity]. exact (stand_label r cc sc So St _ _ _ _ _ R I L).
Qed.
Lemma one_up : Up_breach (up_one r cc sc So).
Proof. intros l b C _. exact (wire_breach _ _ _ _ _ So (conn_rule _ _ _ _ _ C)). Qed.
End One.
Lemma three_down : Down_breach down_three.
Proof. intros l d R (A & B & C). destruct (front3_wire _ _ R) as (E & _ & W). rewrite E in W. exact (breach3_exact _ _ W C A B). Qed.
Lemma three_for : Down_for down_three.
Proof. intros l d x m q _ _ (Rq & f & z & la & h & _ & ->) A. split; [exact Rq|]. apply conn3_answers in A as (i & f' & z' & l' & h' & _ & _ & E & -> & _). injection E as <- _. reflexivity. Qed.
Lemma three_up : Up_breach up_three.
Proof. intros l b W (A & B & C). exact (breach3_exact _ _ (conn_done _ _ W) C A B). Qed.

Section Four.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Hypothesis Sd : Solid rd.
Hypothesis Md : Moves rd.
Hypothesis Td : Stops rd.
Hypothesis Su : Solid ru.
Theorem four_breach vd vu (G : plan (dw_F (down_ends rd cd sd Sd Md Td vd)) (uw_B (up_ends ru cu su Su vu))) t s :
  BRun G (dw_0 (down_ends rd cd sd Sd Md Td vd)) t s -> dw_Good (down_ends rd cd sd Sd Md Td vd) (downs_b t) -> (forall c, uw_Good (up_ends ru cu su Su vu) (ups_b c t)) ->
  (Breach (facts_all (down_ends rd cd sd Sd Md Td vd) (up_ends ru cu su Su vu) t) <-> Desync (told_all (down_ends rd cd sd Sd Md Td vd) (up_ends ru cu su Su vu) t)).
Proof.
  apply sides_breach; [destruct vd; [exact three_down|apply one_down]|destruct vd; [exact three_for|apply one_for]|destruct vu; [exact three_up|apply one_up]].
Qed.
End Four.
