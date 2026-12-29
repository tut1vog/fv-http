(** * SD-2.0-X-A: the core and what it was, through an intermediary

    [TRFive] is of one connection.  Here a client, an intermediary and the
    servers behind it are taken together ([TRDesyncPair]).  The core had
    [Life] as a sixth clause ([TRCommon.Core_six]).

    - [six_whole]: if on each connection [k_line] gives [Life], then of the
      whole the core says the same with it and without;
    - [one_down], [one_up], [free_down], [free_up], [three_down],
      [three_up], [made_up]: HTTP/1.1 under any rules, HTTP/2 where each
      end reads the frames for itself, HTTP/3 where the frames read are not
      empty, and an HTTP/1.1 server that answers in any order are such
      sides;
    - [six_nine]: so it is of the nine pairs of [TRFreePair], also with the
      units that were in no message (SD2-F54); [six_made]: and with that
      server behind.

    That the core holds exactly where there is no desync is
    [TRFreePair.nine_core] and [nine_units_core], and
    [TRMadeVia.made_exact]; none of them asks for [Life]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFH2Control HFXH2Free HFServerConn HFClientConn HFConn HFXRun HFXInst HFXHops HFXProxy HFXH2Front HFXBack HFXBackH1 HFXBackH3 HFXBackH3Done HFXH3Free HFXH3Units HFXH3Life QARead QARecv QABound TRCommon TROrigin TRHop TRStand TROnePlace TRConn3 TRVia3 TRCross TRTalk TRBack TRBackKinds TRDesync TRPledge TRDesyncVia TRDesyncThree TRExact3 TRKindEx TRDesyncPair TRGate TRBreachVia TRUnits HXWrite HXReply HXPledge HXOrder TRHistPart TRHistOrder TRMade TRMadeVia TRNeed TRLife TRFreeTwo TRFreeRun TRFreeSide TRFreePair TRUnitsPair TRFive.
Import ListNotations.
Set Default Goal Selector "!".

Definition Line_life {E L : Type} (P : @fact E L -> Prop) : Prop := P_line P -> P_life P.
Section Whole.
Context {E Ld Lu Rq : Type}.
Variables (Dn : @fact E Ld -> Prop) (Up : nat -> @fact E Lu -> Prop) (Asked : Rq -> @spot Ld -> Prop) (Sent : nat -> @spot Lu -> Origin Rq -> Prop) (Given : @spot Ld -> Rq -> option (nat * @spot Lu) -> Prop).
Local Abbreviation W := (Whole_run Dn Up Asked Sent Given).
Lemma line_down : P_line W -> P_line Dn.
Proof.
  intros K c d A B [Li M]. refine (proj1 (agree_on None (re_claim inl c) (re_claim inl d)) (K _ _ (J_says _ _ None _ (R_says inl _ _ A)) (J_says _ _ None _ (R_says inl _ _ B)) _)). split; [cbn; now rewrite Li|exact M].
Qed.
Lemma line_up k : P_line W -> P_line (Up k).
Proof.
  intros K c d A B [Li M]. refine (proj1 (agree_on (Some k) (re_claim inr c) (re_claim inr d)) (K _ _ (J_says _ _ (Some k) _ (R_says inr _ _ A)) (J_says _ _ (Some k) _ (R_says inr _ _ B)) _)). split; [cbn; now rewrite Li|exact M].
Qed.
Theorem whole_life : Line_life Dn -> (forall k, Line_life (Up k)) -> Line_life W.
Proof. intros A B K. apply life_whole; [exact (A (line_down K))|intros k; exact (B k (line_up k K))]. Qed.
Corollary six_whole : Line_life Dn -> (forall k, Line_life (Up k)) -> (Core_six W <-> Core W).
Proof. intros A B. apply less_core. exact (whole_life A B). Qed.
End Whole.

(** ** The sides there are *)
Section H1.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Lemma bound_life1 t : P_life (Wire t) -> P_life (Wire_ r cc sc t).
Proof. intros H c d x [A|(? & ? & _ & [= ->])] [B|(? & ? & _ & [= ->])] X Y; try discriminate X; try discriminate Y. exact (H _ _ _ A B X Y). Qed.
End H1.
Lemma life_run r cc sc t b : QARead.Run r cc sc t b -> P_life (Wire t).
Proof. intros R. apply recv_std, write_std in R. exact (life_always _ _ _ _ _ (proj2 (reply_std _ _ _ _ _ _ _) R)). Qed.
Lemma one_down r cc sc So Mo St l d : FRun (dw_F (down_one r cc sc So Mo St)) jfresh l d -> Line_life (dw_K (down_one r cc sc So Mo St) l).
Proof. intros R _. apply bound_life1. exact (life_run _ _ _ _ _ (frun_rule _ _ _ _ _ R)). Qed.
Lemma one_up r cc sc So l b : BConn (uw_B (up_one r cc sc So)) l b -> Line_life (uw_K (up_one r cc sc So) l).
Proof. intros C _. apply bound_life1. exact (life_run _ _ _ _ _ (conn_rule _ _ _ _ _ C)). Qed.
Lemma free_down Fit l : Line_life (dw_K (down_free Fit) l).
Proof. intros _. exact (free_life (ievs_of l)). Qed.
Lemma free_up l : Line_life (uw_K up_free l).
Proof. intros _. exact (free_life l). Qed.
Lemma three_down l : Read_some (cevs_of l) -> Line_life (dw_K down_three l).
Proof. exact (life3 (cevs_of l)). Qed.
Lemma three_up l : Read_some l -> Line_life (uw_K up_three l).
Proof. exact (life3 l). Qed.
Lemma made_up hd g o c d Te Pl l b : BConn (uw_B (up_made hd g o c d Te Pl)) l b -> Line_life (uw_K (up_made hd g o c d Te Pl) l).
Proof. intros C _. apply bound_life. exact (proj2 (life_order _ _ _ _ _ _ _ (conn_any _ _ _ _ _ _ _ C))). Qed.

(** The nine pairs; what [Read_some] asks is of HTTP/3 alone. *)
Section Nine.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Hypothesis Sd : Solid rd.
Hypothesis Md : Moves rd.
Hypothesis Td : Stops rd.
Hypothesis Su : Solid ru.
Variable Fit : nat -> list answer2 -> list meaning -> Prop.
Local Abbreviation Dn := (down_any rd cd sd Sd Md Td Fit).
Local Abbreviation Up := (up_any ru cu su Su).
Definition reads_down (v : version) : list (f_ev (dw_F (Dn v))) -> Prop := match v with Http3 => fun l => Read_some (cevs_of l) | _ => fun _ => True end.
Definition reads_up (v : version) : list (b_ev (uw_B (Up v))) -> Prop := match v with Http3 => fun l => Read_some l | _ => fun _ => True end.
Lemma nine_down v l d : FRun (dw_F (Dn v)) (dw_0 (Dn v)) l d -> reads_down v l -> Line_life (dw_K (Dn v) l).
Proof. destruct v; intros R H; [exact (one_down _ _ _ _ _ _ _ _ R)|exact (free_down _ l)|exact (three_down l H)]. Qed.
Lemma nine_up v l b : BConn (uw_B (Up v)) l b -> reads_up v l -> Line_life (uw_K (Up v) l).
Proof. destruct v; intros R H; [exact (one_up _ _ _ _ _ _ R)|exact (free_up l)|exact (three_up l H)]. Qed.
Theorem six_nine vd vu (G : plan (dw_F (Dn vd)) (uw_B (Up vu))) t s : BRun G (dw_0 (Dn vd)) t s -> reads_down vd (downs_b t) -> (forall c, reads_up vu (ups_b c t)) ->
  (Core_six (facts_all (Dn vd) (Up vu) t) <-> Core (facts_all (Dn vd) (Up vu) t)) /\
  (Core_six (nine_facts rd ru cd sd cu su Sd Md Td Su Fit vd vu t) <-> Core (nine_facts rd ru cd sd cu su Sd Md Td Su Fit vd vu t)).
Proof.
  intros R Hd Hu. assert (F : Line_life (facts_all (Dn vd) (Up vu) t)).
  { apply whole_life; [exact (nine_down vd _ _ (down_part _ _ _ _ _ _ R) Hd)|]. intros c. destruct (up_part_all _ _ _ _ _ _ c R) as (u & U). exact (nine_up vu _ _ U (Hu c)). }
  split; [exact (less_core _ F)|exact (six_units _ _ _ F)].
Qed.
End Nine.
(** Behind it an HTTP/1.1 server that answers in any order. *)
Theorem six_made hd g o c d Te Pl (a : side_down) (G : plan (dw_F a) (uw_B (up_made hd g o c d Te Pl))) t s : BRun G (dw_0 a) t s -> Line_life (dw_K a (downs_b t)) ->
  (Core_six (facts_all a (up_made hd g o c d Te Pl) t) <-> Core (facts_all a (up_made hd g o c d Te Pl) t)).
Proof. intros R Ld. apply six_whole; [exact Ld|]. intros k. destruct (up_part_all _ _ _ _ _ _ k R) as (u & U). exact (made_up _ _ _ _ _ _ _ _ _ U). Qed.
