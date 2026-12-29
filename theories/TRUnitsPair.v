(** * SD-2.0-X: units of no message, through an intermediary (SD2-F54)

    [TRUnits] of an execution with an intermediary: what a reader has on
    one of its connections is set against what its peer wrote on that one,
    and not against what was written on another.  So a message that the
    intermediary writes in its own way, of one that it took, is no matter
    here: its units are those of the connection on which it went out.

    - [Took_all], [Unsent_all]: of all the connections together;
    - [unsourced_split]: there is a unit without a source if and only if
      there is one on some connection;
    - [sides_units], [sides_units_core]: [TRBreachPair.sides_breach] with
      these;
    - [four_units], [four_units_core]: HTTP/1.1 or HTTP/3 on either side.
      On HTTP/1.1 there is no such unit ([TRUnits1.sourced1]), and nothing
      is asked of it;
    - [behind_out]: an intermediary that asks for something of its own
      over HTTP/3 and takes for the response octets that its server wrote
      in no message ([TRWay3.ghost_]).  Of its two sides, only the units
      of that connection show it. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFH2Push HFH2Control HFH2State HFServerConn HFClientConn HFConn HFXRun HFXInst HFXProxy HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Front HFXBack HFXBackH1 HFXBackH2 HFXBackH3 QARead QAPair QABound TRBook TRCommon TRHop TRStreams TRPledge TRStand TROnePlace TROrigin TRGate TRVia2 TRConn3 TRVia3 TRCross TRTalk TRBack HFXBackH3Done HFXH3Free TRBackKinds TRDesync TRDesyncVia TRDesyncThree TRExact3 TRDesyncPair TRBreach TRBreach3 TRBreachVia TRBreachPair TRWay3 TRBackPlay TRUnits TRUnits3.
Import ListNotations.
Set Default Goal Selector "!".

Section Sides.
Variables (a : side_down) (b : side_up) (G : plan (dw_F a) (uw_B b)).
Local Abbreviation event := (bev (dw_F a) (uw_B b)).
Local Abbreviation place := (option nat * (dw_L a + uw_L b))%type.
Variable Td : list (f_ev (dw_F a)) -> dw_L a -> nat -> nat -> Prop.
Variable Ud : list (f_ev (dw_F a)) -> dw_L a -> nat -> Prop.
Variable Tu : list (b_ev (uw_B b)) -> uw_L b -> nat -> nat -> Prop.
Variable Uu : list (b_ev (uw_B b)) -> uw_L b -> nat -> Prop.
Hypothesis Od : forall l x p n n', Td l x p n -> Td l x p n' -> n = n'.
Hypothesis Ou : forall l x p n n', Tu l x p n -> Tu l x p n' -> n = n'.
Definition Took_all (t : list event) (l : place) (p : nat) (n : option nat * nat) : Prop :=
  match l with
  | (None, inl x) => fst n = None /\ Td (downs_b t) x p (snd n)
  | (Some c, inr x) => fst n = Some c /\ Tu (ups_b c t) x p (snd n)
  | _ => False
  end.
Definition Unsent_all (t : list event) (l : place) (p : nat) : Prop :=
  match l with (None, inl x) => Ud (downs_b t) x p | (Some c, inr x) => Uu (ups_b c t) x p | _ => False end.
Lemma took_all_one t l p n n' : Took_all t l p n -> Took_all t l p n' -> n = n'.
Proof.
  destruct l as [[c|] [x|x]]; cbn; try tauto; destruct n as [h n], n' as [h' n']; cbn; intros [-> A] [-> B]; f_equal; [exact (Ou _ _ _ _ _ A B)|exact (Od _ _ _ _ _ A B)].
Qed.
Theorem unsourced_split t : D_unsourced (Took_all t) (Unsent_all t) <-> D_unsourced (Td (downs_b t)) (Ud (downs_b t)) \/ exists c, D_unsourced (Tu (ups_b c t)) (Uu (ups_b c t)).
Proof.
  split.
  - intros ([[c|] [x|x]] & p & [h n] & T & U); cbn in T, U; try destruct T as [_ T]; try tauto; [right; exists c|left]; exists x, p, n; auto.
  - intros [(x & p & n & T & U)|(c & x & p & n & T & U)]; [exists (None, inl x), p, (None, n)|exists (Some c, inr x), p, (Some c, n)]; cbn; auto.
Qed.
Definition units_all (t : list event) := With_units (facts_all a b t) (Took_all t) (Unsent_all t).
Definition Desync_all (t : list event) : Prop := Desync_u (told_all a b t) (Took_all t) (Unsent_all t).
Hypothesis Bd : Down_breach a.
Hypothesis Fd : Down_for a.
Hypothesis Bu : Up_breach b.
Theorem sides_units t s : BRun G (dw_0 a) t s -> dw_Good a (downs_b t) -> (forall c, uw_Good b (ups_b c t)) -> (Breach (units_all t) <-> Desync_all t).
Proof. intros R Gd Gu. exact (units_exact _ _ _ _ (took_all_one t) (sides_breach a b G Bd Fd Bu _ _ R Gd Gu)). Qed.
Theorem sides_units_core t s : BRun G (dw_0 a) t s -> dw_Good a (downs_b t) -> (forall c, uw_Good b (ups_b c t)) -> Given_labelled a b t -> (Core (units_all t) <-> ~ Desync_all t).
Proof.
  intros R Gd Gu La. refine (units_core _ _ _ _ (took_all_one t) _). rewrite (sides_told a b t La). exact (sides_exact a b G _ _ R Gd Gu La).
Qed.
End Sides.

(** ** HTTP/1.1 or HTTP/3 on either side *)
Section Four.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Hypothesis Sd : Solid rd.
Hypothesis Md : Moves rd.
Hypothesis Td : Stops rd.
Hypothesis Su : Solid ru.
Local Abbreviation dn vd := (down_ends rd cd sd Sd Md Td vd).
Local Abbreviation up vu := (up_ends ru cu su Su vu).
Definition took_d vd : list (f_ev (dw_F (dn vd))) -> dw_L (dn vd) -> nat -> nat -> Prop := match vd with true => fun l => Took3 (cevs_of l) | false => fun _ _ _ _ => False end.
Definition unsent_d vd : list (f_ev (dw_F (dn vd))) -> dw_L (dn vd) -> nat -> Prop := match vd with true => fun l => Unsent3 (cevs_of l) | false => fun _ _ _ => False end.
Definition took_u vu : list (b_ev (uw_B (up vu))) -> uw_L (up vu) -> nat -> nat -> Prop := match vu with true => fun l => Took3 l | false => fun _ _ _ _ => False end.
Definition unsent_u vu : list (b_ev (uw_B (up vu))) -> uw_L (up vu) -> nat -> Prop := match vu with true => fun l => Unsent3 l | false => fun _ _ _ => False end.
Lemma took_d_one vd l x p n n' : took_d vd l x p n -> took_d vd l x p n' -> n = n'.
Proof. destruct vd; cbn; [apply took3_one|tauto]. Qed.
Lemma took_u_one vu l x p n n' : took_u vu l x p n -> took_u vu l x p n' -> n = n'.
Proof. destruct vu; cbn; [apply took3_one|tauto]. Qed.
Definition four_facts vd vu := units_all (dn vd) (up vu) (took_d vd) (unsent_d vd) (took_u vu) (unsent_u vu).
Definition four_desync vd vu := Desync_all (dn vd) (up vu) (took_d vd) (unsent_d vd) (took_u vu) (unsent_u vu).
Theorem four_units vd vu (G : plan (dw_F (dn vd)) (uw_B (up vu))) t s :
  BRun G (dw_0 (dn vd)) t s -> dw_Good (dn vd) (downs_b t) -> (forall c, uw_Good (up vu) (ups_b c t)) -> (Breach (four_facts vd vu t) <-> four_desync vd vu t).
Proof.
  apply sides_units; [apply took_d_one|apply took_u_one|destruct vd; [exact three_down|apply one_down]|destruct vd; [exact three_for|apply one_for]|destruct vu; [exact three_up|apply one_up]].
Qed.
Theorem four_units_core vd vu (G : plan (dw_F (dn vd)) (uw_B (up vu))) t s :
  BRun G (dw_0 (dn vd)) t s -> dw_Good (dn vd) (downs_b t) -> (forall c, uw_Good (up vu) (ups_b c t)) -> (vd = true -> Given_labelled (dn vd) (up vu) t) -> (Core (four_facts vd vu t) <-> ~ four_desync vd vu t).
Proof.
  intros R Gd Gu La. refine (sides_units_core _ _ G _ _ _ _ (took_d_one vd) (took_u_one vu) t s R Gd Gu _). destruct vd; [exact (La eq_refl)|exact (one_labelled rd cd sd Sd Md Td (up vu) G t s R)].
Qed.

(** ** An execution *)
Definition behind_ vd : list (bev (dw_F (dn vd)) (uw_B (up true))) := [BOpen] ++ ask (dw_F (dn vd)) (uw_B (up true)) (fun _ => None) [] ghost_.
Lemma behind_ups vd : ups_b 0 (behind_ vd) = ghost_ /\ (forall c, 0 < c -> ups_b c (behind_ vd) = []) /\ downs_b (behind_ vd) = [].
Proof.
  destruct (ask_wires (dw_F (dn vd)) (uw_B (up true)) (fun _ => None) ghost_ []) as (D & _ & _ & _ & U & O). unfold behind_, ups_b, downs_b in *. rewrite !flat_map_app. split; [exact U|]. split; [|exact D].
  intros c L. rewrite flat_map_app. exact (O c L).
Qed.
Lemma good_none : Good3 [].
Proof. split; [one_way|]. split; [done_all|full_]. Qed.
Lemma none_fine : ~ Desync (deeds3 []).
Proof. apart_. Qed.
Theorem behind_out vd : (exists s, BRun (any_plan (dw_F (dn vd)) (uw_B (up true))) (dw_0 (dn vd)) (behind_ vd) s) /\ dw_Good (dn vd) (downs_b (behind_ vd)) /\ (forall c, uw_Good (up true) (ups_b c (behind_ vd))) /\
  four_desync vd true (behind_ vd) /\ ~ Core (four_facts vd true (behind_ vd)) /\ (forall c, ~ Desync (uw_E (up true) (ups_b c (behind_ vd)))).
Proof.
  destruct (behind_ups vd) as (U0 & Uc & D0). destruct ghost_unseen as (Rn & _ & O & Dt & Ff & _ & Nd & _).
  assert (R : exists s, BRun (any_plan (dw_F (dn vd)) (uw_B (up true))) (dw_0 (dn vd)) (behind_ vd) s).
  { eexists. refine (play_up (dw_F (dn vd)) h3_done_back _ (dw_0 (dn vd)) (fun _ => None) ghost_ _ (HFXBackH3Done.crun_conn _ _ Rn) [BOpen] (dw_0 (dn vd)) _ eq_refl _).
    - exact (BR_step _ _ _ _ [] _ _ _ (BR_here _ _ _ _) (BS_open _ _ _ _ _ _)).
    - intros q _. exact I. }
  assert (Gd : dw_Good (dn vd) (downs_b (behind_ vd))) by (rewrite D0; destruct vd; [exact good_none|exact I]).
  assert (Gu : forall c, uw_Good (up true) (ups_b c (behind_ vd))) by (intros [|c]; [rewrite U0; exact (conj O (conj Dt Ff))|rewrite Uc by lia; exact good_none]).
  assert (D : four_desync vd true (behind_ vd)).
  { left. right. apply unsourced_split. right. exists 0. cbn [took_u unsent_u]. rewrite U0. destruct ghost_out as (_ & T & N & _). exists (0, false), 0, 0. auto. }
  destruct R as (s & R). split; [now exists s|]. split; [exact Gd|]. split; [exact Gu|]. split; [exact D|]. split.
  - apply breach_out. exact (proj2 (four_units vd true _ _ _ R Gd Gu) D).
  - intros [|c]; [rewrite U0; exact Nd|rewrite Uc by lia; exact none_fine].
Qed.
End Four.
