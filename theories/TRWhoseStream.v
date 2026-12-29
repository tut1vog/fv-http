(** * SD-2.0: giving on what has arrived so far (SD2-F39)

    To give a response while the rest of it is still on its way needs
    grounds for whose it is, and nothing about its end.
    - [played_grounds], [played_none]: in the executions of [TRBackPlay]
      each giving is on grounds exactly if each response is given for its
      own request.  A wrong one is found out when it is given.
    - [heads2], [heads3]: a connection over HTTP/2, and one over HTTP/3, on
      which the intermediary has the two header sections and nothing of the
      content.
    - [stream_right], [stream_wrong]: whatever the client speaks, giving on
      these is in step and on grounds, or else neither.
    - [check1], [check1_right]: the grounds over HTTP/1.1, checked;
      [stream1]: of the earlier executions, the ones that were right have
      their grounds, among them the one that hands on a response before it
      has read it whole, and the wrong ones have not. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFServerConn HFClientConn HFConn HFXRun HFXInst HFXProxy HFXPairEx HFH2Control HFXH2Wire HFXH2Msg HFXH2Front HFXH2Ex HFXH2PairEx HFXBack HFXBackH1 HFXBackH2 HFXBackH3 TRCommon TROrigin TRStreams TRVia2 TRConn3 TRVia3Ex TRJustEx TRCross TRTalk TRNine TRNineEx TRBack TRBackKinds TRBackPlay TRBackEx TRWhose TRWhoseKinds TRWhoseEx.
From FvHttp Require TRWhole HFXH3Free HFH3Control HFMultiEx HFExpectConnEx TRActual TRActualEx TRWholeEx TRLinkedEx TRPublicEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".

Section Played.
Variables (F : front) (d0 : f_st F).
Context {Ld : Type}.
Variable Dn : list (f_ev F) -> @fact nat Ld -> Prop.
Variable Stood : list (f_ev F) -> f_rs F -> @spot Ld -> Prop.
Variable B : back.
Context {Lu : Type}.
Variable Up : list (b_ev B) -> @fact nat Lu -> Prop.
Variables (atq atp : b_loc B -> @spot Lu).
Variables (D : Two_down F d0 Dn Stood) (U : Two_up B Up atq atp).
Variable Takes : list (b_ask B) -> b_rs B -> b_ask B -> Prop.
Hypothesis Tk : Takes_ok B Takes.
Hypothesis On : Once B.
Hypothesis Ta : forall b, Takes (asks_of B (tu_l _ _ _ _ U)) (tu_r _ _ _ _ U b) (tu_a _ _ _ _ U b).
Variable pick : bool -> bool.
Local Abbreviation G := (any_plan F B).
Local Abbreviation play := (played F d0 Dn Stood B Up atq atp D U pick).
Local Abbreviation whose := (whose F d0 Dn Stood D pick).
Definition front_ : list (bev F B) := (start_ F d0 Dn Stood B D ++ middle_ F B Up atq atp U) ++ [BPick (has B Up atq atp U true); BPick (has B Up atq atp U false)].
Lemma front_records l : let t := front_ ++ map (give F B whose) l in
  holds_b t = [(td_i _ _ _ _ D true, td_v _ _ _ _ D true); (td_i _ _ _ _ D false, td_v _ _ _ _ D false)] /\ picks_b t = [has B Up atq atp U true; has B Up atq atp U false] /\ ups_b 0 t = tu_l _ _ _ _ U /\
  sends_b t = map (fun a => mkSent 0 a (Some (nth_ (tu_tag _ _ _ _ U a)))) (asks_of B (tu_l _ _ _ _ U)).
Proof.
  destruct (start_wires F d0 Dn Stood B D) as (_ & A2 & A3 & A4 & A5 & _). destruct (ask_wires F B (fun a => Some (nth_ (tu_tag _ _ _ _ U a))) (tu_l _ _ _ _ U) []) as (_ & B2 & B3 & _ & B5 & _). pose proof (ask_sends F B (fun a => Some (nth_ (tu_tag _ _ _ _ U a))) (tu_l _ _ _ _ U) []) as B7.
  destruct (give_else F B whose l 0) as (C4 & C5 & C6 & C7). unfold front_, middle_, holds_b, picks_b, ups_b, sends_b in *. cbn zeta. rewrite !flat_map_app, A2, A3, A4, A5, B2, B3, B5, B7, C4, C5, C6, C7. cbn. rewrite ?app_nil_r. auto.
Qed.
Lemma whose_own l b : Whose F B Takes (front_ ++ map (give F B whose) l) (has B Up atq atp U b) (ClientRequest (td_i _ _ _ _ D b)).
Proof.
  destruct (front_records l) as (H & _ & Eu & S). exists (mkSent 0 (tu_a _ _ _ _ U b) (Some (nth_ (tu_tag _ _ _ _ U (tu_a _ _ _ _ U b))))). cbn [tk_conn has sn_conn sn_ask sn_src]. rewrite S, Eu. split; [apply in_map_iff; exists (tu_a _ _ _ _ U b); split; [reflexivity|]; apply (tu_asks _ _ _ _ U); eauto|]. split; [reflexivity|]. split; [exact (Ta b)|].
  unfold origin_b. rewrite H, tu_tags. now destruct b.
Qed.
Lemma whose_at l b : hand_b F B (front_ ++ map (give F B whose) l) (whose (td_x _ _ _ _ D b)) = Some (has B Up atq atp U (pick b)).
Proof. rewrite whose_is. unfold hand_b. destruct (front_records l) as (_ & -> & _). now destruct (pick b). Qed.
Lemma given_two a e b' x : td_l2 _ _ _ _ D = a ++ e :: b' -> In x (f_puts F e) -> exists b, x = td_x _ _ _ _ D b.
Proof. intros E I. apply (td_puts _ _ _ _ D). rewrite E, flat_map_app. apply in_or_app. right. cbn. apply in_or_app. auto. Qed.
Lemma front_gives : gives_b front_ = [].
Proof.
  destruct (start_wires F d0 Dn Stood B D) as (_ & _ & _ & _ & _ & A6). destruct (ask_wires F B (fun a => Some (nth_ (tu_tag _ _ _ _ U a))) (tu_l _ _ _ _ U) []) as (_ & _ & _ & B4 & _). unfold front_, middle_, gives_b in *. rewrite !flat_map_app, A6, B4. reflexivity.
Qed.
Lemma give_is e e' srcs : give F B whose e = BGive e' srcs -> e' = e /\ srcs = map whose (f_puts F e).
Proof. unfold give. destruct (f_puts F e); [discriminate|]. intros [= <- <-]. auto. Qed.
Lemma in_pairs {A C : Type} (g : A -> C) x src l : In (x, src) (combine l (map g l)) -> In x l /\ src = g x.
Proof. induction l as [|y l IH]; [intros []|]. intros [Q|Q]; [injection Q as -> <-; split; [now left|reflexivity]|destruct (IH Q); split; [now right|assumption]]. Qed.
Lemma split_give t1 e srcs t2 x src : play = t1 ++ BGive e srcs :: t2 -> In (x, src) (combine (f_puts F e) srcs) ->
  exists a b, t1 = front_ ++ map (give F B whose) a /\ x = td_x _ _ _ _ D b /\ src = whose x.
Proof.
  intros E I. unfold played in E. fold front_ in E.
  assert (Go : forall a b, td_l2 _ _ _ _ D = a ++ b -> forall r, map (give F B whose) b = BGive e srcs :: r -> exists b0, x = td_x _ _ _ _ D b0 /\ src = whose x).
  { intros a b El r M. destruct b as [|e' b]; [discriminate M|]. injection M as M _. apply give_is in M as [-> ->]. apply in_pairs in I as [I ->]. destruct (given_two _ _ _ _ El I) as (b0 & ->). eauto. }
  apply app_eq_app in E as (l & [[E1 E2]|[E1 E2]]).
  - destruct l as [|e0 l]; [cbn in E2; destruct (Go [] _ eq_refl _ (eq_sym E2)) as (b & X & S); exists [], b; cbn; rewrite app_nil_r in *; auto|]. injection E2 as <- _. exfalso.
    pose proof front_gives as N. rewrite E1 in N. unfold gives_b in N. rewrite flat_map_app in N. apply app_eq_nil in N as [_ N]. cbn [flat_map] in N. apply app_eq_nil in N as [N _]. rewrite N in I. destruct I.
  - apply map_eq_app in E2 as (a & b & El & <- & M). destruct (Go _ _ El _ M) as (b0 & X & S). exists a, b0. auto.
Qed.
Theorem played_grounds : (forall b, pick b = b) -> Justified_o F B Takes play.
Proof.
  intros Pk t1 e srcs t2 x src E I h H. destruct (split_give _ _ _ _ _ _ E I) as (a & b & -> & -> & ->). rewrite whose_at, Pk in H. injection H as <-. rewrite td_at. apply whose_own.
Qed.
Theorem played_none l b : pick b <> b -> ~ Justified_o F B Takes (play ++ l).
Proof.
  intros N J. apply just_o_prefix in J. destruct (played_run _ _ _ _ _ _ _ _ D U pick) as (s & R).
  assert (I : In (td_x _ _ _ _ D b, whose (td_x _ _ _ _ D b)) (gives_b play)).
  { destruct (played_records _ _ _ _ _ _ _ _ D U pick) as (_ & _ & _ & _ & _ & _ & ->). apply in_map_iff. exists (td_x _ _ _ _ D b). split; [reflexivity|]. apply (td_puts _ _ _ _ D). eauto. }
  pose proof (just_o_lasts _ _ _ _ _ Tk _ _ _ _ _ R J I (whose_at _ b)) as W. rewrite td_at in W. pose proof (whose_one _ _ _ _ _ Tk On _ _ _ _ _ R W (whose_own _ (pick b))) as Q. injection Q as Q. pose proof (td_two _ _ _ _ D). destruct b, (pick _); congruence.
Qed.
End Played.

(** ** Only the head has come *)
Definition acts_h : list act := two_asks ++ pass_ Server 0 (head_ 3 4 ok_) ++ pass_ Server 0 (head_ 1 4 ok_).
Definition heads2 : list wev := told acts_h.
Lemma heads2_run : WRun lim top heads2 (ends_in acts_h). Proof. apply told_runs. vm_compute. reflexivity. Qed.
Definition up2_h : up_ Http2.
Proof.
  refine (Build_Two_up (h2_back lim top) _ _ _ heads2 (fun b => Request2 (str2 b) (Some (fields2 (req_ b)))) (fun b => Response2 (str2 b) 0 begun_) (fun a => q2_stream a =? 1) q2 m2 _ _ _ _ _ _ _).
  - exists (ends_in acts_h). split; [exact (bconn2_of _ _ heads2_run)|]. intros b. cbn [behind_of bh_B b_shows h2_back]. unfold shows2, Sees. cbn [p2_stream p2_start p2_seen].
    destruct b; (eexists; split; [vm_compute; reflexivity|]); eexists _, _; (split; [vm_compute; reflexivity|]); (split; [vm_compute; reflexivity|]); (split; [vm_compute; reflexivity|]); (split; [intros X; discriminate X|intros (m0 & u & Q & W); destruct m0 as [|? [|? ?]]; [injection Q as <-|discriminate Q|discriminate Q]; destruct W as [W|[_ W]]; vm_compute in W; discriminate W]).
  - apply two_in. left. vm_compute. reflexivity.
  - intros []; reflexivity.
  - intros []; reflexivity.
  - intros []; reflexivity.
  - apply (sample2_of _ _ heads2_run). two2.
  - exact idle2.
Defined.
Definition heads3 : list cev := asks3 ++ ahead_.
Lemma heads3_run : CRun heads3 (state_ heads3). Proof. apply goes_. vm_compute. reflexivity. Qed.
Lemma heads3_alike w : Sound3 w (xs heads3). Proof. destruct w; TRJustEx.sound3. Qed.
Definition up3_h : up_ Http3.
Proof.
  refine (Build_Two_up h3_back _ _ _ (xs heads3) (fun b => Request2 (str3 b) (Some (fields2 (req_ b)))) (fun b => Response2 (str3 b) 0 begun_) (fun a => q2_stream a =? 0) q3 m3 _ _ _ _ _ _ _).
  - exists (state_ heads3). split; [exact (bconn3_of _ _ (crun_x _ _ heads3_run))|]. intros b. cbn [behind_of bh_B b_shows h3_back]. unfold shows3, Shown3. cbn [p2_stream p2_start p2_seen]. split; [now destruct b|]. exists (fun j => match j with 0 => Some (fst (fst ans)) | _ => None end), false.
    split; [intros [|j] fs E0; [injection E0 as <-; exists (sec_ (str3 b) blk_ok), None; destruct b; (split; [vm_compute; repeat (try (left; reflexivity); right)|vm_compute; reflexivity])|discriminate E0]|]. split; [discriminate|]. destruct b; vm_compute; left; reflexivity.
  - apply two_in. left. vm_compute. reflexivity.
  - intros []; reflexivity.
  - intros []; reflexivity.
  - intros []; reflexivity.
  - unfold Up3_. destruct (xrun_c _ _ (crun_x _ _ heads3_run)) as [C X]. apply sample3_of; [refine (conn3_core _ _ C _ _ _); [rewrite X; exact heads3_alike|apply promptb_right; vm_compute; reflexivity|apply in_turn; vm_compute; reflexivity]|apply in_turn; vm_compute; reflexivity|]. two3.
  - exact idle3.
Defined.
Definition stream2 v pick := played _ _ _ _ _ _ _ _ (down_two v) up2_h pick.
Definition stream3 v pick := played _ _ _ _ _ _ _ _ (down_two v) up3_h pick.
Definition any2 v := any_plan (bf_F (before_of kf v)) (bh_B (behind_of kf Http2)).
Definition any3 v := any_plan (bf_F (before_of kf v)) (bh_B (behind_of kf Http3)).
Lemma ta2 b : Takes_ (asks_of (h2_back lim top) heads2) (Response2 (str2 b) 0 begun_) (Request2 (str2 b) (Some (fields2 (req_ b)))).
Proof. split; [|reflexivity]. destruct b; vm_compute; auto. Qed.
Lemma ta3 b : Takes_ (asks_of h3_back (xs heads3)) (Response2 (str3 b) 0 begun_) (Request2 (str3 b) (Some (fields2 (req_ b)))).
Proof. split; [|reflexivity]. destruct b; vm_compute; auto. Qed.
Definition On_grounds2 v (t : list (bev (bf_F (before_of kf v)) (h2_back lim top))) : Prop := Justified_o _ (h2_back lim top) Takes_ t.
Definition On_grounds3 v (t : list (bev (bf_F (before_of kf v)) h3_back)) : Prop := Justified_o _ h3_back Takes_ t.
Theorem stream_right v : (exists s, BRun (any2 v) (bf_0 (before_of kf v)) (stream2 v own_) s) /\ in_step_b (before_of kf v) (behind_of kf Http2) (stream2 v own_) /\ On_grounds2 v (stream2 v own_) /\
  (exists s, BRun (any3 v) (bf_0 (before_of kf v)) (stream3 v own_) s) /\ in_step_b (before_of kf v) (behind_of kf Http3) (stream3 v own_) /\ On_grounds3 v (stream3 v own_) /\ se_whole begun_ = false.
Proof.
  split; [exact (played_run _ _ _ _ _ _ _ _ (down_two v) up2_h own_)|]. split; [exact (played_right _ _ _ _ _ _ _ _ (down_two v) up2_h own_ (fun _ => eq_refl))|]. split; [exact (played_grounds _ _ _ _ _ _ _ _ (down_two v) up2_h Takes_ ta2 own_ (fun _ => eq_refl))|].
  split; [exact (played_run _ _ _ _ _ _ _ _ (down_two v) up3_h own_)|]. split; [exact (played_right _ _ _ _ _ _ _ _ (down_two v) up3_h own_ (fun _ => eq_refl))|]. split; [exact (played_grounds _ _ _ _ _ _ _ _ (down_two v) up3_h Takes_ ta3 own_ (fun _ => eq_refl))|reflexivity].
Qed.
Theorem stream_wrong v l l' : (exists s, BRun (any2 v) (bf_0 (before_of kf v)) (stream2 v negb) s) /\ ~ Core (whole_ (before_of kf v) (behind_of kf Http2) (stream2 v negb)) /\ ~ On_grounds2 v (stream2 v negb ++ l) /\
  (exists s, BRun (any3 v) (bf_0 (before_of kf v)) (stream3 v negb) s) /\ ~ Core (whole_ (before_of kf v) (behind_of kf Http3) (stream3 v negb)) /\ ~ On_grounds3 v (stream3 v negb ++ l').
Proof.
  assert (N : negb true <> true) by discriminate.
  split; [exact (played_run _ _ _ _ _ _ _ _ (down_two v) up2_h negb)|]. split; [exact (played_wrong _ _ _ _ _ _ _ _ (down_two v) up2_h negb _ _ _ (bf_ok (before_of kf v)) (bh_ok (behind_of kf Http2)) true N)|]. split; [exact (played_none _ _ _ _ _ _ _ _ (down_two v) up2_h Takes_ (takes2_ok _ _) (uo_once _ _ _ _ (bh_ok (behind_of kf Http2))) ta2 negb l true N)|].
  split; [exact (played_run _ _ _ _ _ _ _ _ (down_two v) up3_h negb)|]. split; [exact (played_wrong _ _ _ _ _ _ _ _ (down_two v) up3_h negb _ _ _ (bf_ok (before_of kf v)) (bh_ok (behind_of kf Http3)) true N)|]. exact (played_none _ _ _ _ _ _ _ _ (down_two v) up3_h Takes_ takes3_ok (uo_once _ _ _ _ (bh_ok (behind_of kf Http3))) ta3 negb l' true N).
Qed.

(** ** HTTP/1.1, checked *)
Section Check.
Variables (cu : ccfg) (su : scfg) (F : front) (d0 : f_st F).
Local Abbreviation B := (h1_back cu su).
Variable G : plan F B.
Definition whose1 (t : list (bev F B)) (h : taken B) : option (Origin nat) := match nth_error (HFXBack.on_conn (tk_conn h) t) (r1_for (tk_rs h)) with Some x => origin_b F B t (sn_src x) | None => None end.
Lemma whose1_is t s h o : BRun G d0 t s -> (Whose F B Takes1 t h o <-> whose1 t h = Some o).
Proof.
  intros R. pose proof (sends_asked _ _ _ _ _ _ (tk_conn h) R) as E. unfold Whose, whose1, Takes1. rewrite <- E. split.
  - intros (x & I & C & N & O). rewrite nth_error_map in N. destruct (nth_error (HFXBack.on_conn (tk_conn h) t) (r1_for (tk_rs h))) as [y|] eqn:Ny; [|discriminate N]. injection N as N.
    pose proof (nth_error_In _ _ Ny) as Iy. apply filter_In in Iy as [Iy Cy]. apply Nat.eqb_eq in Cy. rewrite (one_source _ _ _ _ _ _ _ _ (h1_once cu su) R Iy I ltac:(congruence) ltac:(congruence)). exact O.
  - destruct (nth_error (HFXBack.on_conn (tk_conn h) t) (r1_for (tk_rs h))) as [y|] eqn:Ny; [|discriminate]. intros O. pose proof (nth_error_In _ _ Ny) as Iy. apply filter_In in Iy as [Iy Cy]. apply Nat.eqb_eq in Cy. exists y. split; [exact Iy|]. split; [exact Cy|]. split; [|exact O]. rewrite nth_error_map, Ny. reflexivity.
Qed.
Definition good1 (t : list (bev F B)) (y : f_rs F * source) : bool := match hand_b F B t (snd y) with None => true | Some h => match whose1 t h with Some (ClientRequest i) => i =? fst (f_at F (fst y)) | _ => false end end.
Fixpoint check1 (p l : list (bev F B)) : bool := match l with [] => true
  | e :: r => match e with BGive e' srcs => forallb (good1 p) (combine (f_puts F e') srcs) | _ => true end && check1 (p ++ [e]) r end.
Lemma check1_all l : forall p, check1 p l = true <-> forall t1 e srcs t2, l = t1 ++ BGive e srcs :: t2 -> forallb (good1 (p ++ t1)) (combine (f_puts F e) srcs) = true.
Proof.
  induction l as [|e l IH]; intros p; cbn [check1]; [split; [intros _ [|? ?] ? ? ? Q; discriminate Q|reflexivity]|]. rewrite andb_true_iff, IH. split.
  - intros [H K] [|x t1] e' srcs t2 Q; injection Q as -> Q; [rewrite app_nil_r; exact H|]. rewrite <- (K _ _ _ _ Q), <- app_assoc. reflexivity.
  - intros H. split; [destruct e; try reflexivity; specialize (H [] _ _ _ eq_refl); rewrite app_nil_r in H; exact H|]. intros t1 e' srcs t2 ->. specialize (H (e :: t1) _ _ _ eq_refl). rewrite <- app_assoc. exact H.
Qed.
Theorem check1_right t s : BRun G d0 t s -> (check1 [] t = true <-> Justified_o F B Takes1 t).
Proof.
  intros R. rewrite check1_all. cbn [app]. split.
  - intros H t1 e srcs t2 x src E I h Hh. specialize (H _ _ _ _ E). rewrite forallb_forall in H. specialize (H _ I). unfold good1 in H. cbn [fst snd] in H. rewrite Hh in H. assert (R1 : exists s1, BRun G d0 t1 s1) by (rewrite E in R; exact (brun_prefix _ _ _ _ _ _ _ R)). destruct R1 as (s1 & R1).
    apply (whose1_is _ _ _ _ R1). destruct (whose1 t1 h) as [[|i]|]; try discriminate H. now apply Nat.eqb_eq in H as ->.
  - intros J t1 e srcs t2 E. apply forallb_forall. intros [x src] I. unfold good1. cbn [fst snd]. destruct (hand_b F B t1 src) as [h|] eqn:Hh; [|reflexivity]. assert (R1 : exists s1, BRun G d0 t1 s1) by (rewrite E in R; exact (brun_prefix _ _ _ _ _ _ _ R)). destruct R1 as (s1 & R1).
    pose proof (proj1 (whose1_is _ _ _ _ R1) (J _ _ _ _ _ _ E I _ Hh)) as ->. apply Nat.eqb_refl.
Qed.
End Check.

Section Earlier.
Import HFMultiEx HFExpectConnEx TRActualEx TRWholeEx TRPublicEx.
Local Abbreviation F1 := (h1_front cl2 px).
Definition as_b (t : list (pev F1)) : list (bev F1 (h1_back cx origin2)) := map (ev1 cx origin2 F1) t.
Definition ran1 (t : list (pev F1)) : Prop := exists (G : plan F1 (h1_back cx origin2)) s, BRun G (jfresh : f_st F1) (as_b t) s.
Lemma ran1_of G t s : QAPair.Pair (QARead.std px) (QARead.std origin2) cl2 px cx origin2 G t s -> ran1 t.
Proof. intros R. apply QAPair.qa_pair_std in R. exists (plan1 cx origin2 F1 G), (st1 cx origin2 F1 s). exact (into_b _ _ _ _ _ _ _ R). Qed.
Definition On_grounds1 (t : list (pev F1)) : Prop := Justified_o F1 (h1_back cx origin2) Takes1 (as_b t).
Lemma yes1 t : ran1 t -> check1 cx origin2 F1 [] (as_b t) = true -> On_grounds1 t.
Proof. intros (G & s & R) C. exact (proj1 (check1_right _ _ _ _ _ _ _ R) C). Qed.
Lemma no1 t : ran1 t -> check1 cx origin2 F1 [] (as_b t) = false -> ~ On_grounds1 t.
Proof. intros (G & s & R) C J. apply (check1_right _ _ _ _ _ _ _ R) in J. congruence. Qed.
Theorem stream1 : (On_grounds1 (HFXPairEx.tale 0) /\ On_grounds1 prompt /\ ~ TRWhole.Read_whole cl2 px prompt) /\
  ~ On_grounds1 early /\ ~ On_grounds1 (HFXPairEx.tale 1) /\ ~ On_grounds1 borrowed.
Proof.
  destruct right_stays as ((s1 & R1) & _). destruct prompt_stays as ((s2 & R2) & _). destruct early_stays as ((s3 & R3) & _). destruct crossed_stays as ((s4 & R4) & _). destruct borrowed_stays as ((s5 & R5) & _).
  split; [split; [|split; [|exact prompt_unread]]|split; [|split]].
  - apply yes1; [exact (ran1_of _ _ _ R1)|vm_compute; reflexivity].
  - apply yes1; [exact (ran1_of _ _ _ R2)|vm_compute; reflexivity].
  - apply no1; [exact (ran1_of _ _ _ R3)|vm_compute; reflexivity].
  - apply no1; [exact (ran1_of _ _ _ R4)|vm_compute; reflexivity].
  - apply no1; [exact (ran1_of _ _ _ R5)|vm_compute; reflexivity].
Qed.
(** It goes by its own numbers, and the server had answered nothing. *)
Theorem idle1_grounded : exists m, let as_i := map (ev1 cx HFMultiEx.origin_idle F1) (TRLinkedEx.idler m) in (exists (G : plan F1 (h1_back cx HFMultiEx.origin_idle)) s, BRun G (jfresh : f_st F1) as_i s) /\ Justified_o F1 (h1_back cx HFMultiEx.origin_idle) Takes1 as_i /\ ~ TRActual.InStep cl2 px (TRLinkedEx.idler m).
Proof.
  destruct idle_stays as (m & (s & R) & _ & N). exists m. apply QAPair.qa_pair_std in R. pose proof (into_b _ _ _ _ _ _ _ R) as Rb. split; [exists (plan1 cx HFMultiEx.origin_idle F1 eager), (st1 cx HFMultiEx.origin_idle F1 s); exact Rb|]. split; [|exact (proj1 N)].
  apply (check1_right _ _ _ _ _ _ _ Rb). vm_compute. reflexivity.
Qed.
End Earlier.
