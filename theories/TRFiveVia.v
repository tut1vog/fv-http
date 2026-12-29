(** * SD-2.0-X-A: the core without [k_life], through an intermediary

    [TRFive] is of one connection.  Here a client, an intermediary and the
    servers behind it are taken together ([TRDesyncPair]).

    - [less_whole]: if on each connection [k_line] gives [k_life], then of
      the whole the core and the five other clauses say the same;
    - [five_sides]: so the five hold of the whole exactly where there is no
      desync, whichever two sides are put together; [five_sides_u]: also
      with the units that were in no message (SD2-F54);
    - [one_down], [one_up], [three_down], [three_up], [made_up]: HTTP/1.1
      under any rules, HTTP/3 where the frames read are not empty, and an
      HTTP/1.1 server that answers in any order are such sides;
    - [five_four], [five_made]: the pairs of [TRDesyncPair.four_exact] and
      of [TRMadeVia.made_exact], with their premises. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFServerConn HFClientConn HFConn HFXRun HFXInst HFXHops HFXProxy HFXH2Front HFXBack HFXBackH1 HFXBackH3 HFXBackH3Done HFXH3Free HFXH3Units HFXH3Life QARead QARecv QABound TRCommon TROrigin TRHop TRStand TROnePlace TRConn3 TRVia3 TRCross TRTalk TRBack TRBackKinds TRDesync TRPledge TRDesyncVia TRDesyncThree TRExact3 TRKindEx TRDesyncPair TRGate TRBreachVia TRUnits HXWrite HXReply HXPledge HXOrder TRHistPart TRHistOrder TRMade TRMadeVia TRNeed TRLife TRFive.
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
Corollary less_whole : Line_life Dn -> (forall k, Line_life (Up k)) -> (Core W <-> Core_less W).
Proof. intros A B. apply less_core. exact (whole_life A B). Qed.
End Whole.

Section Sides.
Variables (a : side_down) (b : side_up) (G : plan (dw_F a) (uw_B b)) (t : list (bev (dw_F a) (uw_B b))) (s : bst (dw_F a) (uw_B b)).
Hypothesis R : BRun G (dw_0 a) t s.
Hypothesis Gd : dw_Good a (downs_b t).
Hypothesis Gu : forall c, uw_Good b (ups_b c t).
Hypothesis La : Given_labelled a b t.
Hypothesis Ld : Line_life (dw_K a (downs_b t)).
Hypothesis Lu : forall c, Line_life (uw_K b (ups_b c t)).
Theorem five_sides : Core_less (facts_all a b t) <-> ~ Desync (deeds_all a b t).
Proof. rewrite <- (sides_exact a b G t s R Gd Gu La). symmetry. exact (less_whole _ _ _ _ _ Ld Lu). Qed.
Theorem five_sides_u Took Unsent : (forall l p n n', Took l p n -> Took l p n' -> n = n') -> (Core_less (With_units (facts_all a b t) Took Unsent) <-> ~ Desync_u (deeds_all a b t) Took Unsent).
Proof. intros One. exact (less_units _ _ _ _ One (whole_life _ _ _ _ _ Ld Lu) (sides_exact a b G t s R Gd Gu La)). Qed.
End Sides.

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
Lemma three_down l : Read_some (cevs_of l) -> Line_life (dw_K down_three l).
Proof. exact (life3 (cevs_of l)). Qed.
Lemma three_up l : Read_some l -> Line_life (uw_K up_three l).
Proof. exact (life3 l). Qed.
Lemma made_up hd g o c d Te Pl l b : BConn (uw_B (up_made hd g o c d Te Pl)) l b -> Line_life (uw_K (up_made hd g o c d Te Pl) l).
Proof. intros C _. apply bound_life. exact (proj2 (life_order _ _ _ _ _ _ _ (conn_any _ _ _ _ _ _ _ C))). Qed.

(** The pairs of [four_exact]; what [Read_some] asks is of HTTP/3 alone. *)
Section Four.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Hypothesis Sd : Solid rd.
Hypothesis Md : Moves rd.
Hypothesis Td : Stops rd.
Hypothesis Su : Solid ru.
Local Abbreviation Dn := (down_ends rd cd sd Sd Md Td).
Local Abbreviation Up := (up_ends ru cu su Su).
Definition reads_down (v : bool) : list (f_ev (dw_F (Dn v))) -> Prop := match v with true => fun l => Read_some (cevs_of l) | false => fun _ => True end.
Definition reads_up (v : bool) : list (b_ev (uw_B (Up v))) -> Prop := match v with true => fun l => Read_some l | false => fun _ => True end.
Lemma four_down v l d : FRun (dw_F (Dn v)) (dw_0 (Dn v)) l d -> reads_down v l -> Line_life (dw_K (Dn v) l).
Proof. destruct v; intros R H; [exact (three_down l H)|exact (one_down _ _ _ _ _ _ _ _ R)]. Qed.
Lemma four_up v l b : BConn (uw_B (Up v)) l b -> reads_up v l -> Line_life (uw_K (Up v) l).
Proof. destruct v; intros R H; [exact (three_up l H)|exact (one_up _ _ _ _ _ _ R)]. Qed.
Theorem five_four vd vu (G : plan (dw_F (Dn vd)) (uw_B (Up vu))) t s : BRun G (dw_0 (Dn vd)) t s -> dw_Good (Dn vd) (downs_b t) -> (forall c, uw_Good (Up vu) (ups_b c t)) -> (vd = true -> Given_labelled (Dn vd) (Up vu) t) ->
  reads_down vd (downs_b t) -> (forall c, reads_up vu (ups_b c t)) -> (Core_less (facts_all (Dn vd) (Up vu) t) <-> ~ Desync (deeds_all (Dn vd) (Up vu) t)).
Proof.
  intros R Gd Gu La Hd Hu. refine (five_sides _ _ G t s R Gd Gu _ _ _).
  - destruct vd; [exact (La eq_refl)|exact (one_labelled rd cd sd Sd Md Td (Up vu) G t s R)].
  - exact (four_down vd _ _ (down_part _ _ _ _ _ _ R) Hd).
  - intros c. destruct (up_part_all _ _ _ _ _ _ c R) as (u & U). exact (four_up vu _ _ U (Hu c)).
Qed.
End Four.
(** Behind it an HTTP/1.1 server that answers in any order. *)
Theorem five_made hd g o c d Te Pl (a : side_down) (G : plan (dw_F a) (uw_B (up_made hd g o c d Te Pl))) t s : BRun G (dw_0 a) t s -> dw_Good a (downs_b t) -> Given_labelled a (up_made hd g o c d Te Pl) t -> Line_life (dw_K a (downs_b t)) ->
  (Core_less (facts_all a (up_made hd g o c d Te Pl) t) <-> ~ Desync (deeds_all a (up_made hd g o c d Te Pl) t)).
Proof.
  intros R Gd La Ld. refine (five_sides _ _ G t s R Gd (fun _ => I) La Ld _). intros k. destruct (up_part_all _ _ _ _ _ _ k R) as (u & U). exact (made_up _ _ _ _ _ _ _ _ _ U).
Qed.
