(** * SD-2.0-X: a response taken from another stream, and given on (SD2-F46)

    An intermediary with HTTP/2 on both sides has two requests of its
    client's, and asks its server the same.  The server answers one; the
    intermediary has that response on the stream of the other, and gives it
    to the client there.  The client's connection is in order by itself.

    - [crossed_over]: the core does not hold, and it is a desync of whose
      the response is.  With [HFXBackH2] there is no such execution: there
      a frame is for its reader what it is for its writer
      ([TRVia2.conn2_core]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH2Control HFXH2Unit HFXH2Wire HFXH2Same HFXH2Front HFXProxy HFXBack TRCommon TRCross TRBack TRBackPlay TRDesync TRDesyncVia TRDesyncPair TRBreach TRBreachVia TRBreachPair TRBreachCore TRFreeTwo TRFreeRun TRFreeSide HFXH2Free.
From FvHttp Require HFUri HFH2Frames.
From Stdlib Require String.
Import ListNotations HFUri.
Set Default Goal Selector "!".
Local Open Scope nat_scope.

(** ** A response on another stream *)
Definition no_fit : nat -> list answer2 -> list meaning -> Prop := fun _ _ _ => True.
Local Abbreviation F2 := (free_front no_fit).
Local Abbreviation G2 := (any_plan F2 free_back).
Fixpoint ilast (s : ist) (l : list iev) : ist := match l with [] => s | e :: r => ilast (inext s e) r end.
Lemma conn_goes l : forall t s q, igo s l = true -> Follows_on F2 (Fst2 t s q) (map GConn l) (Fst2 (t ++ l) (ilast s l) q).
Proof.
  induction l as [|e l IH]; intros t s q H; cbn [map ilast]; [rewrite app_nil_r; constructor|]. cbn [igo] in H. apply andb_true_iff in H as [H1 H2]. refine (Fo_step F2 _ _ _ _ _ (GS_conn no_fit t s q e _ (iok_step _ _ H1) (fun _ => I)) _).
  replace (t ++ e :: l) with ((t ++ [e]) ++ l) by (now rewrite <- app_assoc). exact (IH _ _ _ H2).
Qed.
Lemma back_goes l : forall t s, BConn free_back t s -> igo s l = true -> BConn free_back (t ++ l) (ilast s l).
Proof.
  induction l as [|e l IH]; intros t s R H; cbn [ilast]; [now rewrite app_nil_r|]. cbn [igo] in H. apply andb_true_iff in H as [H1 H2]. replace (t ++ e :: l) with ((t ++ [e]) ++ l) by (now rewrite <- app_assoc). exact (IH _ _ (BC_step free_back _ _ _ _ R (iok_step _ _ H1)) H2).
Qed.

(** The client asks on 1 and on 3, and the intermediary has both.  It asks
    the server the same, on 1 and on 3; the server answers on 1, and the
    intermediary has that on 3 ([TRFreeRun.refiled]).  It takes it for the
    answer to the request on 3, and gives it there; the client reads it. *)
Definition ans3 : answer2 := (ok_, [], []).
Definition told3 : list fev2 := GGive 3 0 ans3 :: map GConn (go_ Server [x63] (head_ 3 true ok_)).
Definition hand3 : taken free_back := @Taken free_back 0 (Rs2f 3 (1, 0) [head_ 3 true ok_]).
Definition held_two : list (bev F2 free_back) := [@BHold F2 free_back 1 [head_ 1 true []]; @BHold F2 free_back 3 [head_ 3 true []]; BOpen].
Definition over_ : list (bev F2 free_back) :=
  (((map (give F2 free_back (fun _ => OfHand 0)) (map GConn asks2) ++ held_two)
    ++ ask F2 free_back (fun q => Some (if fst q =? 1 then 0 else 1)) [] refiled) ++ [BPick hand3]) ++ map (give F2 free_back (fun _ => OfHand 0)) told3.

Lemma down_goes : exists w d, Follows_on F2 fst20 (map GConn asks2) (Fst2 asks2 w []) /\ Follows_on F2 (Fst2 asks2 w []) told3 d.
Proof.
  eexists (ilast ist0 asks2), _. split; [apply (conn_goes asks2 [] ist0 []); vm_compute; reflexivity|].
  refine (Fo_step F2 _ _ _ _ _ (GS_give no_fit asks2 (ilast ist0 asks2) [] 3 ans3) _). apply conn_goes. vm_compute. reflexivity.
Qed.
Lemma up_goes : exists b, BConn free_back refiled b.
Proof. eexists. apply (back_goes refiled [] ist0); [exact (BC_here free_back)|vm_compute; reflexivity]. Qed.
Local Abbreviation gv := (give F2 free_back (fun _ => OfHand 0)).
Local Abbreviation ak := (ask F2 free_back (fun q => Some (if fst q =? 1 then 0 else 1)) [] refiled).
Definition first_ : list (bev F2 free_back) := map gv (map GConn asks2) ++ held_two.
Lemma first_wires : ups_b 0 first_ = [] /\ holds_b first_ = [(1, [head_ 1 true []]); (3, [head_ 3 true []])] /\ picks_b first_ = [].
Proof.
  destruct (give_else F2 free_back (fun _ => OfHand 0) (map GConn asks2) 0) as (A & B & C & _). unfold first_, ups_b, holds_b, picks_b in *. rewrite !flat_map_app, A, B, C. auto.
Qed.
Lemma first_run w : Follows_on F2 fst20 (map GConn asks2) (Fst2 asks2 w []) -> BRun G2 fst20 first_ (@mkBst F2 free_back (Fst2 asks2 w []) [ist0]).
Proof.
  intros Go. pose proof (play_down F2 free_back G2 fst20 (fun _ => OfHand 0) _ _ _ Go [] [] (BR_here _ _ _ _) ltac:(intros x I; vm_compute in I; destruct I)) as R1. cbn [app] in R1.
  assert (S1 : Shows2f (Fst2 asks2 w []) 1 [head_ 1 true []]) by (split; [vm_compute; discriminate|vm_compute; reflexivity]).
  assert (S3 : Shows2f (Fst2 asks2 w []) 3 [head_ 3 true []]) by (split; [vm_compute; discriminate|vm_compute; reflexivity]).
  pose proof (BR_step _ _ _ _ _ _ _ _ R1 (BS_hold F2 free_back G2 _ _ [] 1 _ S1)) as R2.
  pose proof (BR_step _ _ _ _ _ _ _ _ R2 (BS_hold F2 free_back G2 _ _ [] 3 _ S3)) as R3.
  pose proof (BR_step _ _ _ _ _ _ _ _ R3 (BS_open F2 free_back G2 _ _ [])) as R4. rewrite <- !app_assoc in R4. exact R4.
Qed.
Lemma asks_two : asks_of free_back refiled = [(1, 0); (3, 1)]. Proof. vm_compute. reflexivity. Qed.
Lemma hand3_there : shows2f refiled (Rs2f 3 (1, 0) [head_ 3 true ok_]).
Proof. exists (Mess 0 1 true Over [(0, 1)]). split; [vm_compute; now left|]. split; vm_compute; reflexivity. Qed.
Lemma over_ups : ups_b 0 over_ = refiled.
Proof.
  destruct first_wires as (A & _). destruct (ask_wires F2 free_back (fun q => Some (if fst q =? 1 then 0 else 1)) refiled []) as (_ & _ & _ & _ & B & _). destruct (give_else F2 free_back (fun _ => OfHand 0) told3 0) as (C & _).
  unfold over_. fold first_. unfold ups_b in *. rewrite !flat_map_app, A, B, C. cbn [flat_map bev_up app]. now rewrite !app_nil_r.
Qed.
Lemma over_run : exists s, BRun G2 fst20 over_ s.
Proof.
  destruct down_goes as (w & d & D1 & D2), up_goes as (b & B), first_wires as (U1 & H1 & P1). pose proof (first_run w D1) as R.
  destruct (ask_wires F2 free_back (fun q => Some (if fst q =? 1 then 0 else 1)) refiled []) as (_ & _ & P2 & _ & U2 & _).
  assert (R5 : BRun G2 fst20 (first_ ++ ak) (@mkBst F2 free_back (Fst2 asks2 w []) [b])).
  { apply (play_up F2 free_back G2 fst20 _ refiled b B _ _ R U1). intros q I. rewrite asks_two in I. unfold SentFor. rewrite H1. destruct I as [<-|[<-|[]]]; eexists _, _; (split; [reflexivity|exact I]). }
  assert (T : TakeOk (first_ ++ ak) [b] hand3).
  { exists b. split; [reflexivity|]. cbn [tk_conn hand3 tk_rs b_shows free_back]. unfold ups_b in *. rewrite flat_map_app, U1, U2. exact hand3_there. }
  pose proof (BR_step _ _ _ _ _ _ _ _ R5 (BS_pick F2 free_back G2 _ _ _ hand3 T)) as R6.
  eexists. refine (play_down F2 free_back G2 fst20 _ _ _ _ D2 _ _ R6 _). intros x _. exists hand3. split; [|exact I].
  unfold picks_b in *. rewrite !flat_map_app, P1, P2. reflexivity.
Qed.
Theorem crossed_over : (exists s, BRun G2 fst20 over_ s) /\ ~ Core (facts_all (down_free no_fit) up_free over_) /\ D_attribution (told_all (down_free no_fit) up_free over_) /\ Core (dw_K (down_free no_fit) (downs_b over_)).
Proof.
  pose proof over_ups as U.
  assert (D : D_attribution (told_all (down_free no_fit) up_free over_)).
  { destruct refiled_out as (_ & _ & [m q n n' A B C N|l a z e p n A B C F|m r q q' q0 A _ _ _|m r q q' A _ _|m r q A _]); try (inversion A; fail).
    - assert (V : forall d, free_deeds refiled d -> told_all (down_free no_fit) up_free over_ (map_deed (fun l => (Some 0, inr l)) d)) by (intros d H; apply (V_up _ _ _ _ _ 0); change (free_deeds (ups_b 0 over_) d); rewrite U; exact H).
      exact (DA_other _ _ _ _ _ (V _ A) (V _ B) (V _ C) N).
    - assert (V : forall d, free_deeds refiled d -> told_all (down_free no_fit) up_free over_ (map_deed (fun l => (Some 0, inr l)) d)) by (intros d H; apply (V_up _ _ _ _ _ 0); change (free_deeds (ups_b 0 over_) d); rewrite U; exact H).
      exact (DA_none _ _ _ _ _ _ _ (V _ A) B (V _ C) (V _ F)). }
  destruct over_run as (s & R). split; [now exists s|]. split; [|split; [exact D|]].
  - intros C. apply (proj1 (sides_told_core (down_free no_fit) up_free G2 _ _ R I (fun _ => I)) C). right. right. now left.
  - assert (E : ievs_of (downs_b over_) = asks2 ++ go_ Server [x63] (head_ 3 true ok_)) by (vm_compute; reflexivity).
    change (Core (Free (ievs_of (downs_b over_)))). rewrite E. apply free_same; [intros [|]; vm_compute; reflexivity|]. intros m (t1 & (txt & x & k0 & t2 & Et & Nt & K & L) & H).
    assert (X : fst m = 3). { assert (X : In (ISay Server txt x) (asks2 ++ go_ Server [x63] (head_ 3 true ok_))) by (rewrite Et; apply in_or_app; right; now left). cbn in X. repeat (destruct X as [X|X]; [first [discriminate X|injection X as <- <-; cbn in K; congruence]|]). destruct X. }
    rewrite X in H. unfold asks2, go_, say_ in Et. cbn [app] in Et. do 10 (destruct t1 as [|? t1]; [discriminate Et|injection Et as <- Et]). unfold had2, took2 in H. cbn in H. discriminate H.
Qed.
