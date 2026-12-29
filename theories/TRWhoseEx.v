(** * SD-2.0: a response in hand before its request was asked (SD2-F38)

    [Early_up]: a connection to a server on which both responses are in
    sight before a request was begun, and both requests are begun later.
    - [late_run]: with any client's connection of [TRBackPlay] there is an
      execution in which the intermediary takes both responses, gives them,
      and sends the two requests after that;
    - [late_groundless]: it had no grounds when it gave them, nor has it by
      anything that follows.
    [answers_first]: HTTP/3 has such a connection.  A server may write on a
    stream that nothing has been asked on, and the client may read it.
    - [ahead_astray]: these responses were made for no request
      ([ahead3_stray]), and are given for two.  So, whatever the client
      speaks, the core is broken.
    - [step_grounds]: with HTTP/2 or HTTP/3 behind the intermediary, where
      all is in step it had grounds for whose each response is, when it
      gave it. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFXProxy HFXPairEx HFXH2Ex HFXH2PairEx HFXBack HFXBackH2 HFXBackH3 TRCommon TROrigin TRConn3 TRVia3Ex TRJustEx TRCross TRTalk TRNine TRNineEx TRBack TRBackKinds TRBackPlay TRBackEx TRWhose TRWhoseKinds.
From FvHttp Require HFXH3Free HFH3Control.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Section Late.
Variables (F : front) (d0 : f_st F).
Context {Ld : Type}.
Variable Dn : list (f_ev F) -> @fact nat Ld -> Prop.
Variable Stood : list (f_ev F) -> f_rs F -> @spot Ld -> Prop.
Variable B : back.
Context {Lu : Type}.
Variable Up : list (b_ev B) -> @fact nat Lu -> Prop.
Variables (atq atp : b_loc B -> @spot Lu).
Variables (D : Two_down F d0 Dn Stood) (U : Two_up B Up atq atp).
Record Early_up := {
  eu_a : list (b_ev B); eu_b : list (b_ev B);
  eu_all : tu_l _ _ _ _ U = eu_a ++ eu_b;
  eu_none : asks_of B eu_a = [];
  eu_run : exists s s', BConn B eu_a s /\ (forall b, b_shows B eu_a s (tu_r _ _ _ _ U b)) /\ Goes B s eu_b s' }.
Variable E : Early_up.
Local Abbreviation G := (any_plan F B).
Local Abbreviation tag := (fun a => Some (nth_ (tu_tag _ _ _ _ U a))).
Definition own_ (b : bool) : bool := b.
Local Abbreviation start := (start_ F d0 Dn Stood B D).
Local Abbreviation whose := (whose F d0 Dn Stood D own_).
Local Abbreviation has := (has B Up atq atp U).
Definition before_give : list (bev F B) := (start ++ ask F B tag [] (eu_a E)) ++ [BPick (has true); BPick (has false)].
Definition late_ : list (bev F B) := (before_give ++ map (give F B whose) (td_l2 _ _ _ _ D)) ++ ask F B tag (eu_a E) (eu_b E).
Lemma ask_app p l l' : ask F B tag p (l ++ l') = ask F B tag p l ++ ask F B tag (p ++ l) l'.
Proof. revert p. induction l as [|e l IH]; intros p; cbn [app ask]; [now rewrite app_nil_r|]. rewrite IH, <- app_assoc. reflexivity. Qed.
Lemma play_on b l b' : Goes B b l b' -> forall p t d, BRun G d0 t (mkBst d [b]) -> ups_b 0 t = p -> (forall a, SentFor G t (tag a) a) -> BRun G d0 (t ++ ask F B tag p l) (mkBst d [b']).
Proof.
  induction 1 as [b|b e b1 l b2 S _ IH]; intros p t d R Eu Fo; [cbn [ask]; rewrite app_nil_r; exact R|]. cbn [ask]. match goal with |- BRun _ _ (_ ++ ?x :: ?r) _ => change (x :: r) with ([x] ++ r); rewrite app_assoc end.
  apply IH; [|unfold ups_b in *; rewrite flat_map_app, Eu; destruct (b_asks B p e); reflexivity|intros a; apply sentfor_more, Fo].
  refine (BR_step _ _ _ _ _ _ _ _ R _). destruct (b_asks B p e) as [a|] eqn:Q.
  - refine (BS_send F B G _ d [] b e b1 [] a (tag a) S _ (Fo a)). cbn [length]. rewrite Eu. exact Q.
  - refine (BS_up F B G _ d [] b e b1 [] S _). cbn [length]. rewrite Eu. exact Q.
Qed.
Lemma none_ask l l' : asks_of B (l ++ l') = [] -> asks_of B l = [].
Proof. unfold asks_of. rewrite asks_from_app. intros Q. now apply app_eq_nil in Q. Qed.
Lemma same_all : downs_b late_ = downs_b (played F d0 Dn Stood B Up atq atp D U own_) /\ (forall c, ups_b c late_ = ups_b c (played F d0 Dn Stood B Up atq atp D U own_)) /\ holds_b late_ = holds_b (played F d0 Dn Stood B Up atq atp D U own_) /\
  picks_b late_ = picks_b (played F d0 Dn Stood B Up atq atp D U own_) /\ sends_b late_ = sends_b (played F d0 Dn Stood B Up atq atp D U own_) /\ gives_b late_ = gives_b (played F d0 Dn Stood B Up atq atp D U own_).
Proof.
  unfold late_, before_give, played, middle_. rewrite (eu_all E), ask_app. cbn [app]. set (x := ask F B tag [] (eu_a E)). set (y := ask F B tag (eu_a E) (eu_b E)). set (g := map (give F B whose) (td_l2 _ _ _ _ D)).
  destruct (ask_wires F B tag (eu_b E) (eu_a E)) as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6). pose proof (fun c => give_else F B whose (td_l2 _ _ _ _ D) c) as Z. destruct (Z 0) as (_ & Z2 & Z3 & Z4). pose proof (fun c => proj1 (Z c)) as Z1. fold g in Z1, Z2, Z3, Z4. fold y in Y1, Y2, Y3, Y4, Y5, Y6. clear Z.
  unfold downs_b, ups_b, holds_b, picks_b, sends_b, gives_b in *. repeat split; intros; rewrite !flat_map_app; cbn [flat_map app bev_down bev_up]; rewrite ?Y1, ?Y2, ?Y3, ?Y4, ?Z1, ?Z2, ?Z3, ?Z4, ?app_nil_r, <- ?app_assoc; reflexivity.
Qed.
Theorem late_run : exists s, BRun G d0 late_ s.
Proof.
  destruct (td_run _ _ _ _ D) as (d2 & R). destruct (frun_split _ _ _ _ _ R) as (d1 & R1 & Go). pose proof (td_shows _ _ _ _ D _ R1) as Sh. destruct (eu_run E) as (b & b' & C & Sb & On).
  assert (Go1 : FMore F d0 (td_l1 _ _ _ _ D) d1). { apply more_of. split; [|exact (td_quiet _ _ _ _ D)]. clear -R1. induction R1 as [|l d e d' _ IH S]; [constructor|exact (goes_snoc _ _ _ _ _ _ IH S)]. }
  pose proof (down_alone F B G d0 _ _ _ Go1 [] [] (BR_here _ _ _ _)) as R2. cbn [app] in R2.
  pose proof (BR_step _ _ _ _ _ _ _ _ R2 (BS_hold F B G _ _ [] _ _ (Sh true))) as R3. pose proof (BR_step _ _ _ _ _ _ _ _ R3 (BS_hold F B G _ _ [] _ _ (Sh false))) as R4. pose proof (BR_step _ _ _ _ _ _ _ _ R4 (BS_open F B G _ _ _)) as R5.
  rewrite <- !app_assoc in R5. cbn [app] in R5. fold start in R5. change (BRun G d0 start (mkBst d1 [b_new B])) in R5. destruct (start_wires F d0 Dn Stood B D) as (_ & A2 & A3 & A4 & _).
  assert (Fo : forall a, SentFor G start (tag a) a) by (intros a; cbn [SentFor]; rewrite A3; destruct (tu_tag _ _ _ _ U a); cbn; eauto).
  pose proof (play_up F B G d0 tag _ _ C _ _ R5 (A2 0) (fun a _ => Fo a)) as R6.
  assert (Ue : ups_b 0 (start ++ ask F B tag [] (eu_a E)) = eu_a E) by (unfold ups_b in *; rewrite flat_map_app, A2; exact (proj1 (proj2 (proj2 (proj2 (proj2 (ask_wires F B tag (eu_a E) []))))))).
  assert (R7 : BRun G d0 before_give (mkBst d1 [b])).
  { unfold before_give. change [BPick (has true); BPick (has false)] with ([@BPick F B (has true)] ++ [BPick (has false)]). rewrite app_assoc. refine (BR_step _ _ _ _ _ _ _ _ (BR_step _ _ _ _ _ _ _ _ R6 (BS_pick F B G _ _ _ _ _)) (BS_pick F B G _ _ _ _ _)); exists b; (split; [reflexivity|]); cbn [tk_conn tk_rs TRBackPlay.has]; [rewrite Ue; apply Sb|].
    unfold ups_b in *. rewrite flat_map_app, Ue. cbn. rewrite app_nil_r. apply Sb. }
  assert (Pk : picks_b before_give = [has true; has false]).
  { unfold before_give, picks_b in *. rewrite !flat_map_app, A4. pose proof (proj1 (proj2 (proj2 (ask_wires F B tag (eu_a E) [])))) as Q. unfold picks_b in Q. rewrite Q. reflexivity. }
  assert (R8 : BRun G d0 (before_give ++ map (give F B whose) (td_l2 _ _ _ _ D)) (mkBst d2 [b])).
  { apply (play_down F B G d0 whose _ _ _ Go _ _ R7). intros x I. unfold TRBackPlay.whose. cbn [GivenFrom]. rewrite Pk. destruct (own_ _); cbn; eauto. }
  exists (mkBst d2 [b']). refine (play_on _ _ _ On _ _ _ R8 _ _).
  - unfold before_give, ups_b in *. rewrite !flat_map_app in *. rewrite Ue. cbn. rewrite app_nil_r. rewrite (proj1 (give_else F B whose (td_l2 _ _ _ _ D) 0)) at 1. now rewrite app_nil_r.
  - intros a. unfold before_give. rewrite <- !app_assoc. apply sentfor_more, Fo.
Qed.
(** Each of the two responses that the client gets was made of one in hand. *)
Theorem late_given b : exists x src h, In (x, src) (gives_b late_) /\ Stood (downs_b late_) x (td_m _ _ _ _ D b) /\ hand_b F B late_ src = Some h /\ tk_conn h = 0 /\ tk_rs h = tu_r _ _ _ _ U b /\
  Dn (downs_b late_) (Answers (td_m _ _ _ _ D b) (td_q _ _ _ _ D b)) /\ ups_b 0 late_ = tu_l _ _ _ _ U.
Proof.
  destruct same_all as (E1 & E2 & _ & E4 & _ & E6). destruct (played_records F d0 Dn Stood B Up atq atp D U own_) as (W & U0 & _ & _ & P & _ & Gv). exists (td_x _ _ _ _ D b), (whose (td_x _ _ _ _ D b)), (has b). rewrite E6, E1, (E2 0), W, U0, Gv. unfold hand_b.
  split; [apply in_map_iff; exists (td_x _ _ _ _ D b); split; [reflexivity|]; apply (td_puts _ _ _ _ D); eauto|]. split; [now apply (td_stood _ _ _ _ D)|]. split; [rewrite whose_is, E4, P; now destruct b|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact (sa_for _ _ _ (td_sample _ _ _ _ D) b)|reflexivity].
Qed.
Theorem late_groundless Takes l : ~ Justified_o F B Takes (late_ ++ l).
Proof.
  intros J. apply just_o_prefix in J. unfold late_ in J. apply just_o_prefix in J.
  assert (P : exists a e b, td_l2 _ _ _ _ D = a ++ e :: b /\ f_puts F e <> []).
  { assert (I : In (td_x _ _ _ _ D true) (flat_map (f_puts F) (td_l2 _ _ _ _ D))) by (apply (td_puts _ _ _ _ D); eauto). apply in_flat_map in I as (e & I & I'). apply in_split in I as (a & b & ->). exists a, e, b. split; [reflexivity|]. intros Q. rewrite Q in I'. destruct I'. }
  destruct P as (a & e & b & El & Pe). rewrite El, map_app in J. cbn [map] in J. destruct (f_puts F e) as [|x xs] eqn:Px; [now destruct Pe|]. rewrite app_assoc in J.
  assert (Eg : give F B whose e = BGive e (whose x :: map whose xs)) by (unfold give; now rewrite Px). rewrite Eg in J.
  assert (Pk : picks_b (before_give ++ map (give F B whose) a) = [has true; has false]).
  { unfold before_give, picks_b in *. rewrite !flat_map_app. destruct (start_wires F d0 Dn Stood B D) as (_ & _ & _ & A4 & _). unfold picks_b in A4. rewrite A4. pose proof (proj1 (proj2 (proj2 (ask_wires F B tag (eu_a E) [])))) as Q. unfold picks_b in Q. rewrite Q.
    pose proof (proj1 (proj2 (proj2 (give_else F B whose a 0)))) as Q'. unfold picks_b in Q'. rewrite Q'. reflexivity. }
  assert (Sn : sends_b (before_give ++ map (give F B whose) a) = []).
  { unfold before_give, sends_b in *. rewrite !flat_map_app. destruct (start_wires F d0 Dn Stood B D) as (_ & _ & _ & _ & A5 & _). unfold sends_b in A5. rewrite A5. pose proof (ask_sends F B tag (eu_a E) []) as Q. fold (asks_of B (eu_a E)) in Q. rewrite (eu_none E) in Q. unfold sends_b in Q. rewrite Q.
    pose proof (proj2 (proj2 (proj2 (give_else F B whose a 0)))) as Q'. unfold sends_b in Q'. rewrite Q'. reflexivity. }
  assert (H : exists h, hand_b F B (before_give ++ map (give F B whose) a) (whose x) = Some h) by (assert (Wx : exists c, whose x = OfHand (nth_ c)) by (eexists; reflexivity); destruct Wx as (c & ->); cbn [hand_b]; rewrite Pk; destruct c; cbn; eauto).
  destruct H as (h & H). destruct (J _ _ _ _ x (whose x) eq_refl ltac:(rewrite Px; now left) h H) as (y & I & _). rewrite Sn in I. destruct I.
Qed.
End Late.

(** ** HTTP/3 has one *)
Definition ahead_ : list cev := [say_h 4; say_h 0; come 4 5; get_h 4; come 0 5; get_h 0; dec_h 0; dec_h 4].
Definition after_ : list cev := asks3 ++ [say_d 0; fin_ 0; say_d 4; fin_ 4].
Definition ahead3 : list cev := ahead_ ++ after_.
Lemma ahead3_run : CRun ahead3 (state_ ahead3). Proof. apply goes_. vm_compute. reflexivity. Qed.
Lemma ahead3_alike w : Sound3 w (xs ahead3). Proof. destruct w; TRJustEx.sound3. Qed.
(** Its responses are begun before anything of their requests is there: they
    are made for none. *)
Lemma ahead3_stray b : Up3_ (xs ahead3) (Stray (m3 b)).
Proof.
  assert (St : exists t2, map CX (xs ahead3) = (if b then [say_h 4] else []) ++ say_h (str3 b) :: t2) by (destruct b; eexists; vm_compute; reflexivity). destruct St as (t2 & St).
  assert (N : exists f z l h, f = 0 /\ In (f, z, l, h) (msgs false false 0 (full3 (map CX (xs ahead3)) false (str3 b)))) by (destruct b; do 4 eexists; (split; [|vm_compute; left; reflexivity]); reflexivity). destruct N as (f & z & l & h & -> & N).
  refine (N_none _ (str3 b) 0 z l h (str3_req b) N _). eexists. split; [eexists _, _, _, _; split; [exact St|]; split; [reflexivity|destruct b; reflexivity]|]. intros (x & I & _). destruct b; destruct I.
Qed.
Definition begun_ : seen := Seen (fst (fst ans)) [] [] false.
Lemma shown_ahead l s b : l = xs ahead_ \/ l = xs ahead3 -> b_shows h3_back l s (Response2 (str3 b) 0 begun_).
Proof.
  intros El. cbn [b_shows h3_back]. unfold shows3, Shown3. cbn [p2_stream p2_start p2_seen]. split; [now destruct b|]. exists (fun j => match j with 0 => Some (fst (fst ans)) | _ => None end), false.
  destruct El as [-> | ->]; (split; [intros [|j] fs E0; [injection E0 as <-; exists (sec_ (str3 b) blk_ok), None; destruct b; (split; [vm_compute; repeat (try (left; reflexivity); right)|vm_compute; reflexivity])|discriminate E0]|]; split; [discriminate|]).
  - destruct b; vm_compute; left; reflexivity.
  - destruct b; vm_compute; left; reflexivity.
Qed.
(** To play it in [TRBackPlay], which asks for a connection whose two
    responses answer the two requests, it is given the facts of one. *)
Definition as_if (l : list HFXH3Free.xev) : @fact nat line3 -> Prop := match l with [] => fun _ => False | _ => Conn3 conn3_ end.
Definition up_ahead : Two_up h3_back as_if req_at3 rsp_at3.
Proof.
  refine (Build_Two_up h3_back as_if req_at3 rsp_at3 (xs ahead3) (fun b => Request2 (str3 b) (Some (fields2 (req_ b)))) (fun b => Response2 (str3 b) 0 begun_) (fun a => q2_stream a =? 0) q3 m3 _ _ _ _ _ _ _).
  - exists (state_ ahead3). split; [exact (bconn3_of _ _ (crun_x _ _ ahead3_run))|]. intros b. apply shown_ahead. auto.
  - apply two_in. left. vm_compute. reflexivity.
  - intros []; reflexivity.
  - intros []; reflexivity.
  - intros []; reflexivity.
  - exact sample3.
  - constructor; intros; contradiction.
Defined.
Lemma goes_on3 l : forall s s', cgo s l = Some s' -> Goes h3_back s (xs l) s'.
Proof.
  induction l as [|e l IH]; intros s s' C; [injection C as <-; constructor|]. cbn [cgo] in C. destruct (cok s e) eqn:K; [|discriminate C]. specialize (IH _ _ C).
  pose proof (cok_step _ _ K) as S. destruct e as [x| |]; [|exact IH|exact IH]. inversion S; subst. refine (Go_step h3_back _ _ _ _ _ _ IH). assumption.
Qed.
Theorem answers_first : Early_up _ _ _ _ up_ahead.
Proof.
  refine (Build_Early_up _ _ _ _ up_ahead (xs ahead_) (xs after_) _ _ _).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - exists (state_ ahead_), (state_ ahead3). split; [exact (bconn3_of _ _ (crun_x _ _ (goes_ ahead_ ltac:(vm_compute; reflexivity))))|]. split; [intros b; apply shown_ahead; auto|].
    apply goes_on3. vm_compute. reflexivity.
Qed.
Theorem ahead_astray v : let a := before_of kf v in let b := behind_of kf Http3 in exists t s, BRun (any_plan (bf_F a) (bh_B b)) (bf_0 a) t s /\ ~ Core (whole_ a b t) /\
  forall l, ~ Justified_o (bf_F a) (bh_B b) Takes_ (t ++ l).
Proof.
  intros a b. pose (t := late_ _ _ _ _ _ _ _ _ (down_two v) up_ahead answers_first). destruct (late_run _ _ _ _ _ _ _ _ (down_two v) up_ahead answers_first) as (s & R).
  exists t, s. split; [exact R|]. split; [|exact (late_groundless _ _ _ _ _ _ _ _ (down_two v) up_ahead answers_first Takes_)].
  destruct (late_given _ _ _ _ _ _ _ _ (down_two v) up_ahead answers_first true) as (x & src & h & I & S & H & Ec & Er & A & Eu).
  refine (pairs_astray a b t x src h _ _ I S H A _). change (Up3_ (ups_b (tk_conn h) t) (Stray (rsp_at3 (p2_stream (tk_rs h), p2_start (tk_rs h))))). rewrite Ec, Er. change (ups_b 0 t) with (ups_b 0 (late_ _ _ _ _ _ _ _ _ (down_two v) up_ahead answers_first)). rewrite Eu. exact (ahead3_stray true).
Qed.

(** ** In step, it had grounds *)
(** What the intermediary goes by, for each version behind it. *)
Definition takes_of (k : config) (v : version) : let B := bh_B (behind_of k v) in list (b_ask B) -> b_rs B -> b_ask B -> Prop := match v with Http1 => Takes1 | Http2 => Takes_ | Http3 => Takes_ end.
Definition Alike_of (k : config) (v : version) : list (b_ev (bh_B (behind_of k v))) -> Prop := match v with Http1 | Http2 => fun _ => True | Http3 => fun l => forall w, Sound3 w l end.
Lemma due_asked_of k v : Due_asked (bh_B (behind_of k v)) (takes_of k v) (bh_Up (behind_of k v)) (bh_p (behind_of k v)) (Alike_of k v).
Proof. destruct v; [exact (first_due _ _ _ _ (first1 _ _))|exact (first_due _ _ _ _ (first2 _ _))|exact due_asked3]. Qed.
(** With HTTP/2 or HTTP/3 behind it: if in the end all is in step, then when
    it gave a response of which something was sent, its own records said for
    whom that was. *)
Theorem step_grounds k vd vu G t s t1 e srcs t2 x src m q : let a := before_of k vd in let b := behind_of k vu in vu <> Http1 -> BRun (F := bf_F a) (B := bh_B b) G (bf_0 a) t s -> (forall c, Alike_of k vu (ups_b c t)) -> in_step_b a b t ->
  t = t1 ++ BGive e srcs :: t2 -> In (x, src) (combine (f_puts (bf_F a) e) srcs) -> bf_Stood a (downs_b t) x m -> down_facts a b t (Answers m q) -> Grounds_o (bf_F a) (bh_B b) (takes_of k vu) t1 x src.
Proof.
  intros a b N R Al St E I S A. destruct vu; [now destruct N| |].
  - refine (step_just_o (bf_F a) (bh_B b) G (bf_0 a) (takes_of k Http2) (takes2_ok _ _) (uo_once _ _ _ _ (bh_ok b)) (bf_Dn a) (bf_Stood a) (bh_Up b) (bh_q b) (bh_p b) (Alike_of k Http2) t s t1 e srcs t2 x src m q (due_asked_of k Http2) Al R _ St E I S A). exact (told2 _ _ _ _ _ _ _ R).
  - refine (step_just_o (bf_F a) (bh_B b) G (bf_0 a) (takes_of k Http3) takes3_ok (uo_once _ _ _ _ (bh_ok b)) (bf_Dn a) (bf_Stood a) (bh_Up b) (bh_q b) (bh_p b) (Alike_of k Http3) t s t1 e srcs t2 x src m q (due_asked_of k Http3) Al R _ St E I S A). exact (told3 _ _ _ _ _ R).
Qed.
