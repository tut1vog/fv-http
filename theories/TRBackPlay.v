(** * SD-2.0-IX: from two connections to an execution of the intermediary

    [Two_down]: a connection of the client's with two requests, both
    before the intermediary at one time, and a response to each after
    that.  [Two_up]: a connection to a server with two requests, and a
    response to each in sight at its end.  [played]: for any two of these
    and any choice of which response is given for which request there is
    an execution of HF-X ([HFXBack.BRun]) with these connections, event
    for event.

    - [played_run]: it is one;
    - [played_wires], [played_same]: the choice is not to be seen on any
      connection;
    - [played_right], [played_wrong]: with each its own, all is in step;
      with any other choice the facts are at odds.
    Each connection is given by itself; no pair of versions is looked at. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFXProxy HFXBack TRCommon TROrigin TRCross TRNine TRBack.
Import ListNotations.
Set Default Goal Selector "!".

(** ** The client's side goes on, giving as it is told *)
Section Steps.
Variables (F : front) (B : back) (G : plan F B) (d0 : f_st F).
Inductive Follows_on : f_st F -> list (f_ev F) -> f_st F -> Prop :=
| Fo_here d : Follows_on d [] d
| Fo_step d e d1 l d2 : f_step F d e d1 -> Follows_on d1 l d2 -> Follows_on d (e :: l) d2.
Lemma goes_snoc d l d1 e d2 : Follows_on d l d1 -> f_step F d1 e d2 -> Follows_on d (l ++ [e]) d2.
Proof. intros H S. induction H as [d|d e0 d1 l d3 S0 _ IH]; [exact (Fo_step _ _ _ _ _ S (Fo_here _))|exact (Fo_step _ _ _ _ _ S0 (IH S))]. Qed.
Lemma frun_split l2 : forall l1 d, FRun F d0 (l1 ++ l2) d -> exists d1, FRun F d0 l1 d1 /\ Follows_on d1 l2 d.
Proof.
  induction l2 as [|e l2 IH] using rev_ind; intros l1 d R; [rewrite app_nil_r in R; exists d; split; [exact R|constructor]|]. rewrite app_assoc in R. inversion R as [E|l d2 e0 d3 R0 S E]; [destruct (l1 ++ l2); discriminate E|]. apply app_inj_tail in E as [-> ->]. subst d3.
  destruct (IH _ _ R0) as (d1 & R1 & Go). exists d1. split; [exact R1|exact (goes_snoc _ _ _ _ _ Go S)].
Qed.
Variable src : f_rs F -> source.
Definition give (e : f_ev F) : bev F B := match f_puts F e with [] => BDown e | ps => BGive e (map src ps) end.
Lemma play_down d l d' : Follows_on d l d' -> forall t ups, BRun G d0 t (mkBst d ups) -> (forall x, In x (flat_map (f_puts F) l) -> GivenFrom G t x (src x)) -> BRun G d0 (t ++ map give l) (mkBst d' ups).
Proof.
  induction 1 as [d|d e d1 l d2 S _ IH]; intros t ups R Gi; cbn [map]; [rewrite app_nil_r; exact R|]. change (give e :: map give l) with ([give e] ++ map give l). rewrite app_assoc. cbn [flat_map] in Gi. apply IH.
  - refine (BR_step _ _ _ _ _ _ _ _ R _). unfold give. destruct (f_puts F e) as [|p ps] eqn:P; [exact (BS_down _ _ _ _ _ _ _ _ S P)|]. rewrite <- P. apply (BS_give F B G); [exact S|congruence|]. rewrite P.
    assert (Al : forall x, In x (p :: ps) -> GivenFrom G t x (src x)) by (intros x I; apply Gi, in_or_app; auto). revert Al. generalize (p :: ps). clear. intros q. induction q as [|x q IH]; intros Al; constructor; [apply Al; now left|apply IH; intros y I; apply Al; now right].
  - intros x I. apply givenfrom_more. apply Gi, in_or_app. auto.
Qed.
Lemma give_downs l : downs_b (map give l) = l.
Proof. unfold downs_b. induction l as [|e l IH]; [reflexivity|]. cbn [map flat_map]. rewrite IH. unfold give. destruct (f_puts F e); reflexivity. Qed.
Lemma give_gives l : gives_b (map give l) = map (fun x => (x, src x)) (flat_map (f_puts F) l).
Proof.
  unfold gives_b. induction l as [|e l IH]; [reflexivity|]. cbn [map flat_map]. rewrite map_app, IH. f_equal. unfold give. destruct (f_puts F e) as [|p ps] eqn:P; [reflexivity|]. rewrite P. generalize (p :: ps). clear. induction l as [|x q IH]; [reflexivity|]. cbn. now f_equal.
Qed.
Lemma give_else l c : ups_b c (map give l) = [] /\ holds_b (map give l) = [] /\ picks_b (map give l) = [] /\ sends_b (map give l) = [].
Proof. induction l as [|e l (A & C & D & E)]; [auto|]. unfold ups_b, holds_b, picks_b, sends_b in *. cbn [map flat_map]. rewrite A, C, D, E. unfold give. destruct (f_puts F e); auto. Qed.

(** ** The server's side *)
Variable tag : b_ask B -> option nat.
Fixpoint ask (p l : list (b_ev B)) : list (bev F B) := match l with [] => []
  | e :: r => match b_asks B p e with None => BUp 0 e | Some a => BSend 0 e a (tag a) end :: ask (p ++ [e]) r end.
Lemma ask_snoc e l : forall p, ask p (l ++ [e]) = ask p l ++ [match b_asks B (p ++ l) e with None => BUp 0 e | Some a => BSend 0 e a (tag a) end].
Proof. induction l as [|x l IH]; intros p; cbn [app ask]; [now rewrite app_nil_r|]. rewrite IH, <- app_assoc. reflexivity. Qed.
Lemma ask_wires l : forall p, downs_b (ask p l) = [] /\ holds_b (ask p l) = [] /\ picks_b (ask p l) = [] /\ gives_b (ask p l) = [] /\ ups_b 0 (ask p l) = l /\ forall c, 0 < c -> ups_b c (ask p l) = [].
Proof.
  induction l as [|e l IH]; intros p; [auto 7|]. destruct (IH (p ++ [e])) as (A & C & D & E & U & V). unfold downs_b, holds_b, picks_b, gives_b, ups_b in *. cbn [ask flat_map]. rewrite A, C, D, E, U. destruct (b_asks B p e); cbn; (repeat split; auto); intros [|c] L; try lia; exact (V _ L).
Qed.
Lemma ask_sends l : forall p, sends_b (ask p l) = map (fun a => mkSent 0 a (tag a)) (asks_from B p l).
Proof. unfold sends_b. induction l as [|e l IH]; intros p; [reflexivity|]. cbn [ask flat_map asks_from]. rewrite map_app, IH. f_equal. destruct (b_asks B p e); reflexivity. Qed.
Lemma play_up l b : BConn B l b -> forall t d, BRun G d0 t (mkBst d [b_new B]) -> ups_b 0 t = [] -> (forall a, In a (asks_of B l) -> SentFor G t (tag a) a) -> BRun G d0 (t ++ ask [] l) (mkBst d [b]).
Proof.
  induction 1 as [|l b e b' _ IH S]; intros t d R U Fo; [cbn [ask]; rewrite app_nil_r; exact R|]. rewrite ask_snoc, app_assoc. rewrite asks_snoc in Fo. cbn [app].
  assert (R1 : BRun G d0 (t ++ ask [] l) (mkBst d [b])) by (apply IH; [exact R|exact U|]; intros a I; apply Fo, in_or_app; auto).
  assert (Ul : ups_b 0 (t ++ ask [] l) = l) by (unfold ups_b in *; rewrite flat_map_app; rewrite U; exact (proj1 (proj2 (proj2 (proj2 (proj2 (ask_wires l []))))))).
  refine (BR_step _ _ _ _ _ _ _ _ R1 _). destruct (b_asks B l e) as [a|] eqn:Q.
  - refine (BS_send F B G _ d [] b e b' [] a (tag a) S _ _); cbn [length]; rewrite ?Ul; [exact Q|]. apply sentfor_more. apply Fo, in_or_app. right. now left.
  - refine (BS_up F B G _ d [] b e b' [] S _). cbn [length]. rewrite Ul. exact Q.
Qed.
End Steps.

(** ** Two exchanges on each side *)
Section Two.
Variables (F : front) (d0 : f_st F).
Context {Ld : Type}.
Variable Dn : list (f_ev F) -> @fact nat Ld -> Prop.
Variable Stood : list (f_ev F) -> f_rs F -> @spot Ld -> Prop.
Record Two_down := {
  td_l1 : list (f_ev F); td_l2 : list (f_ev F);
  td_i : bool -> nat; td_v : bool -> f_rq F; td_x : bool -> f_rs F;
  td_q : bool -> @spot Ld; td_m : bool -> @spot Ld;
  td_run : exists d, FRun F d0 (td_l1 ++ td_l2) d;
  td_shows : forall d, FRun F d0 td_l1 d -> forall b, f_shows F d (td_i b) (td_v b);
  td_quiet : flat_map (f_puts F) td_l1 = [];
  td_puts : forall y, In y (flat_map (f_puts F) td_l2) <-> exists b, y = td_x b;
  td_at : forall b, fst (f_at F (td_x b)) = td_i b;
  td_two : td_i true <> td_i false;
  td_stood : forall b m, Stood (td_l1 ++ td_l2) (td_x b) m <-> m = td_m b;
  td_sample : Sample (Dn (td_l1 ++ td_l2)) td_q td_m }.
Variable B : back.
Context {Lu : Type}.
Variable Up : list (b_ev B) -> @fact nat Lu -> Prop.
Variables (atq atp : b_loc B -> @spot Lu).
Record Two_up := {
  tu_l : list (b_ev B); tu_a : bool -> b_ask B; tu_r : bool -> b_rs B; tu_tag : b_ask B -> bool;
  tu_q : bool -> @spot Lu; tu_m : bool -> @spot Lu;
  tu_run : exists s, BConn B tu_l s /\ forall b, b_shows B tu_l s (tu_r b);
  tu_asks : forall a, In a (asks_of B tu_l) <-> exists b, a = tu_a b;
  tu_tags : forall b, tu_tag (tu_a b) = b;
  tu_at : forall b, atq (b_at B (tu_a b)) = tu_q b;
  tu_from : forall b, atp (b_from B (tu_r b)) = tu_m b;
  tu_sample : Sample (Up tu_l) tu_q tu_m;
  tu_idle : Core (Up []) }.

(** ** The execution *)
Section Play.
Variables (D : Two_down) (U : Two_up).
Definition any_plan : plan F B := mkPlan F B (fun _ _ => True) (fun _ => True) (fun _ _ => True) (fun _ _ => True) (fun _ => True).
Variable pick : bool -> bool.          (* for each request, whose answer is given *)
Definition nth_ (b : bool) : nat := if b then 0 else 1.
Definition whose (y : f_rs F) : source := OfHand (nth_ (pick (fst (f_at F y) =? td_i D true))).
Definition has (b : bool) : taken B := @Taken B 0 (tu_r U b).
Definition start_ : list (bev F B) := map BDown (td_l1 D) ++ [BHold (td_i D true) (td_v D true); BHold (td_i D false) (td_v D false); BOpen].
Definition middle_ : list (bev F B) := ask F B (fun a => Some (nth_ (tu_tag U a))) [] (tu_l U).
Definition played : list (bev F B) := ((start_ ++ middle_) ++ [BPick (has true); BPick (has false)]) ++ map (give F B whose) (td_l2 D).
Lemma whose_is b : whose (td_x D b) = OfHand (nth_ (pick b)).
Proof. unfold whose. rewrite td_at. destruct b; [now rewrite Nat.eqb_refl|]. rewrite (proj2 (Nat.eqb_neq _ _) (not_eq_sym (td_two D))). reflexivity. Qed.
Lemma more_of l d d' : FMore F d l d' <-> Follows_on F d l d' /\ flat_map (f_puts F) l = [].
Proof.
  split.
  - induction 1 as [d|d e d1 l d2 S P _ [IH E]]; [split; [constructor|reflexivity]|]. split; [exact (Fo_step _ _ _ _ _ _ S IH)|]. cbn. now rewrite P.
  - intros [G E]. induction G as [d|d e d1 l d2 S _ IH]; [constructor|]. cbn in E. apply app_eq_nil in E as [E1 E2]. exact (FM_step _ _ _ _ _ _ S E1 (IH E2)).
Qed.
Lemma start_wires : downs_b start_ = td_l1 D /\ (forall c, ups_b c start_ = []) /\ holds_b start_ = [(td_i D true, td_v D true); (td_i D false, td_v D false)] /\ picks_b start_ = [] /\ sends_b start_ = [] /\ gives_b start_ = [].
Proof.
  assert (A : forall l, downs_b (F := F) (B := B) (map BDown l) = l /\ (forall c, ups_b (F := F) (B := B) c (map BDown l) = []) /\ holds_b (F := F) (B := B) (map BDown l) = [] /\ picks_b (F := F) (B := B) (map BDown l) = [] /\ sends_b (F := F) (B := B) (map BDown l) = [] /\ gives_b (F := F) (B := B) (map BDown l) = []).
  { unfold downs_b, ups_b, holds_b, picks_b, sends_b, gives_b. induction l as [|e l (A1 & A2 & A3 & A4 & A5 & A6)]; [auto 7|]. cbn [map flat_map]. rewrite A1, A3, A4, A5, A6. repeat split; auto. }
  destruct (A (td_l1 D)) as (A1 & A2 & A3 & A4 & A5 & A6). unfold start_, downs_b, ups_b, holds_b, picks_b, sends_b, gives_b in *. rewrite !flat_map_app, A1, A3, A4, A5, A6. cbn. rewrite app_nil_r. repeat split; auto. intros c. rewrite flat_map_app, A2. reflexivity.
Qed.
Lemma played_records : downs_b played = td_l1 D ++ td_l2 D /\ ups_b 0 played = tu_l U /\ (forall c, 0 < c -> ups_b c played = []) /\ holds_b played = [(td_i D true, td_v D true); (td_i D false, td_v D false)] /\
  picks_b played = [has true; has false] /\ sends_b played = map (fun a => mkSent 0 a (Some (nth_ (tu_tag U a)))) (asks_of B (tu_l U)) /\ gives_b played = map (fun x => (x, whose x)) (flat_map (f_puts F) (td_l2 D)).
Proof.
  destruct start_wires as (A1 & A2 & A3 & A4 & A5 & A6). destruct (ask_wires F B (fun a => Some (nth_ (tu_tag U a))) (tu_l U) []) as (B1 & B2 & B3 & B4 & B5 & B6). pose proof (ask_sends F B (fun a => Some (nth_ (tu_tag U a))) (tu_l U) []) as B7.
  pose proof (give_downs F B whose (td_l2 D)) as C1. pose proof (give_gives F B whose (td_l2 D)) as C2. pose proof (fun c => give_else F B whose (td_l2 D) c) as C3.
  destruct (C3 0) as (C4 & C5 & C6 & C7). fold middle_ in B1, B2, B3, B4, B5, B6, B7. unfold played, downs_b, ups_b, holds_b, picks_b, sends_b, gives_b in *.
  rewrite !flat_map_app, A1, A2, A3, A4, A5, A6, B1, B2, B3, B4, B5, B7, C1, C2, C4, C5, C6, C7. cbn [flat_map app bev_down bev_up]. rewrite ?app_nil_r. do 2 (split; [reflexivity|]). split; [|auto]. intros c L. rewrite !flat_map_app, A2, (B6 _ L), (proj1 (C3 c)). reflexivity.
Qed.
Theorem played_run : exists s, BRun any_plan d0 played s.
Proof.
  destruct (td_run D) as (d2 & R). destruct (frun_split _ _ _ _ _ R) as (d1 & R1 & Go). pose proof (td_shows D _ R1) as Sh. destruct (tu_run U) as (b & C & Sb).
  assert (Go1 : FMore F d0 (td_l1 D) d1). { apply more_of. split; [|exact (td_quiet D)]. clear -R1. induction R1 as [|l d e d' _ IH S]; [constructor|exact (goes_snoc _ _ _ _ _ _ IH S)]. }
  pose proof (down_alone F B any_plan d0 _ _ _ Go1 [] [] (BR_here _ _ _ _)) as R2. cbn [app] in R2.
  pose proof (BR_step _ _ _ _ _ _ _ _ R2 (BS_hold F B any_plan _ _ [] _ _ (Sh true))) as R3. pose proof (BR_step _ _ _ _ _ _ _ _ R3 (BS_hold F B any_plan _ _ [] _ _ (Sh false))) as R4. pose proof (BR_step _ _ _ _ _ _ _ _ R4 (BS_open F B any_plan _ _ _)) as R5.
  rewrite <- !app_assoc in R5. cbn [app] in R5. fold start_ in R5. destruct start_wires as (_ & A2 & A3 & A4 & _). destruct played_records as (_ & P0 & _).
  assert (R6 : BRun any_plan d0 (start_ ++ middle_) (mkBst d1 [b])).
  { apply (play_up F B any_plan d0 _ _ _ C _ _ R5 (A2 0)). intros a I. cbn [SentFor]. rewrite A3. destruct (tu_tag U a); cbn; eauto. }
  assert (Ue : ups_b 0 (start_ ++ middle_) = tu_l U) by (unfold ups_b in *; rewrite flat_map_app, A2; exact (proj1 (proj2 (proj2 (proj2 (proj2 (ask_wires F B _ (tu_l U) []))))))).
  assert (R7 : BRun any_plan d0 ((start_ ++ middle_) ++ [BPick (has true); BPick (has false)]) (mkBst d1 [b])).
  { change [BPick (has true); BPick (has false)] with ([@BPick F B (has true)] ++ [BPick (has false)]). rewrite app_assoc. refine (BR_step _ _ _ _ _ _ _ _ (BR_step _ _ _ _ _ _ _ _ R6 (BS_pick F B any_plan _ _ _ _ _)) (BS_pick F B any_plan _ _ _ _ _)); exists b; (split; [reflexivity|]); cbn [tk_conn tk_rs has]; [rewrite Ue; apply Sb|].
    unfold ups_b in *. rewrite flat_map_app, Ue. cbn. rewrite app_nil_r. apply Sb. }
  eexists. apply (play_down F B any_plan d0 whose _ _ _ Go _ _ R7). intros x I. unfold whose. cbn [GivenFrom].
  assert (Pk : picks_b ((start_ ++ middle_) ++ [BPick (has true); BPick (has false)]) = [has true; has false]).
  { unfold picks_b in *. rewrite !flat_map_app, A4. pose proof (proj1 (proj2 (proj2 (ask_wires F B (fun a => Some (nth_ (tu_tag U a))) (tu_l U) [])))) as Q. fold middle_ in Q. unfold picks_b in Q. rewrite Q. reflexivity. }
  rewrite Pk. destruct (pick _); cbn; eauto.
Qed.

(** ** Right or wrong *)
Local Abbreviation Dw := (Dn (downs_b played)).
Local Abbreviation Uw := (fun c => Up (ups_b c played)).
Local Abbreviation Se := (SentB F B atq played).
Local Abbreviation Gi := (GivenB F B Stood atp played).
Lemma sent_is c q o : Se c q o <-> c = 0 /\ exists b, q = tu_q U b /\ o = ClientRequest (td_i D b).
Proof.
  destruct played_records as (_ & _ & _ & H & _ & S & _). unfold SentB, origin_b. rewrite S, H. split.
  - intros (x & I & <- & -> & O). apply in_map_iff in I as (a & <- & I). apply (tu_asks U) in I as (b & ->). split; [reflexivity|]. exists b. cbn [sn_ask sn_src] in *. rewrite tu_tags in O. split; [apply tu_at|]. destruct b; cbn in O; congruence.
  - intros (-> & b & -> & ->). exists (mkSent 0 (tu_a U b) (Some (nth_ (tu_tag U (tu_a U b))))). split; [apply in_map_iff; exists (tu_a U b); split; [reflexivity|]; apply (tu_asks U); eauto|]. split; [reflexivity|]. split; [symmetry; apply tu_at|]. cbn [sn_src]. rewrite tu_tags. now destruct b.
Qed.
Lemma given_is m i src : Gi m i src <-> exists b, m = td_m D b /\ i = td_i D b /\ src = Some (0, tu_m U (pick b)).
Proof.
  destruct played_records as (W & _ & _ & _ & P & _ & G). unfold GivenB, hand_b. rewrite W, P, G. assert (Hn : forall b, nth_error [has true; has false] (nth_ b) = Some (has b)) by (intros []; reflexivity). split.
  - intros (x & s & I & S & -> & ->). apply in_map_iff in I as (y & E & I). injection E as -> <-. apply (td_puts D) in I as (b & ->). apply (td_stood D) in S as ->. exists b. split; [reflexivity|]. split; [apply td_at|]. rewrite whose_is, Hn. cbn. now rewrite tu_from.
  - intros (b & -> & -> & ->). exists (td_x D b), (whose (td_x D b)). split; [apply in_map_iff; exists (td_x D b); split; [reflexivity|]; apply (td_puts D); eauto|]. split; [now apply (td_stood D)|]. split; [symmetry; apply td_at|]. rewrite whose_is, Hn. cbn. now rewrite tu_from.
Qed.
Lemma each_core : Core Dw /\ forall c, Core (Uw c).
Proof.
  destruct played_records as (W & U0 & Un & _). rewrite W. split; [exact (sa_core _ _ _ (td_sample D))|]. intros [|c]; [rewrite U0; exact (sa_core _ _ _ (tu_sample U))|]. rewrite (Un (S c)) by lia. exact (tu_idle U).
Qed.
Theorem played_right : (forall b, pick b = b) -> In_step Dw Uw Se Gi.
Proof.
  intros Pk. destruct played_records as (W & U0 & Un & _). split; [exact (proj1 each_core)|]. split; [exact (proj2 each_core)|].
  intros m i c p q G _. apply given_is in G as (b & _ & -> & E). injection E as -> ->. exists (tu_q U b). rewrite Pk, U0. split; [exact (sa_for _ _ _ (tu_sample U) b)|]. apply sent_is. eauto.
Qed.
(** Final ones are made of final ones, whichever is picked. *)
Theorem played_final : Finals Dw Uw Gi.
Proof.
  intros m i c p x y G _ Y _ Ey _ Uy _. apply given_is in G as (b & _ & _ & E). injection E as -> ->. destruct played_records as (_ & U0 & _). rewrite U0 in Y. exact (sample_final _ _ _ _ _ (tu_sample U) Y Ey Uy).
Qed.
Variables (Asked : list (f_ev F) -> nat -> @spot Ld -> Prop) (Qd : @spot Ld -> Prop) (Qu : @spot Lu -> Prop).
Hypothesis Dk : Down_ok F d0 Dn Stood Asked Qd.
Hypothesis Uk : Up_ok_ B Up atq Qu.
Theorem played_wrong b : pick b <> b -> ~ Core (AllB F B Dn Stood Asked Up atq atp played).
Proof.
  intros N C. destruct played_run as (s & R). destruct played_records as (W & U0 & _).
  pose proof (core_due _ _ _ _ _ (run_down F B any_plan d0 Dn Stood Asked Qd atq atp Dk _ _ R) (run_up F B any_plan d0 Up atq Qu Uk _ _ R) (run_held F B any_plan d0 Dn Stood Asked Qd atq Dk _ _ R) C (td_m D b) (td_i D b) 0 (tu_m U (pick b)) (td_q D b) (ClientRequest (td_i D (pick b)))) as Q.
  assert (E : ClientRequest (td_i D (pick b)) = ClientRequest (td_i D b)).
  { apply Q; [apply given_is; eauto|rewrite W; exact (sa_for _ _ _ (td_sample D) b)|]. exists (tu_q U (pick b)). rewrite U0. split; [exact (sa_for _ _ _ (tu_sample U) _)|]. apply sent_is. eauto. }
  injection E as E. pose proof (td_two D). destruct b, (pick _); congruence.
Qed.
End Play.
(** Whichever is picked, the connections are the same. *)
Theorem played_same D U p p' : downs_b (played D U p) = downs_b (played D U p') /\ forall c, ups_b c (played D U p) = ups_b c (played D U p').
Proof.
  destruct (played_records D U p) as (A & B0 & C & _). destruct (played_records D U p') as (A' & B' & C' & _). split; [congruence|]. intros [|c]; [congruence|]. rewrite C, C' by lia. reflexivity.
Qed.
End Two.
