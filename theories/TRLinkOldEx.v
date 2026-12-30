(** * SD-2.1-C (file TRLinkOldEx): executions that meet the conditions of
      [TRLinkOld.nine_old] (SD21-F06)

    [nine_old] has the verdicts of SD 2.0 and SD 2.1 the same where the rule
    is right on each connection, and where the two agree on what the
    response to each request was taken from.  Here, for each of the nine
    pairs, are executions for which all of that holds.

    A client asks for two things; the intermediary asks a server for the
    two, has a response to each, and answers both.  [pick] is which of the
    two responses is given for which request.  Every octet that is read is
    used as well.

    - [Side_ex]: what is asked of one connection, on its own;
      [side_1], [side_2], [side_3]: one for each version.  Of
      HTTP/2 there was none before ([two_rule]);
    - [nine_met]: whatever [pick] is, the conditions hold.  With each its
      own there is no desync by either version; else there is one by
      both.  So the conditions leave room for both verdicts. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFServerConn HFClientConn HFConn HFXRun HFXInst HFXProxy HFXH2Free HFXH3End QARead QABound TRHop TROnePlace HFXH2Front TRVia3 TRCommon TROrigin TRGate TRPledge TRBack TRCross TRDesync TRDesyncVia TRFreeTwo TRFreeRun TRFreeSide TRUnits TRUnits2 TRUnits3 TRDesyncThree TRConn3 TRDesyncPair TRBreachVia TRBreachPair TRUnitsPair TRTalk TRStand TRFreePair TRSpots TRRelay TRSides TRPrefix TRLink TRLinks TRLinkOld HFXBack TRNine TRBackPlay.
From FvHttp Require TRLinkNine HFXBackH2 HFXH2PairEx TRExact3 HFXH3Life HFXBackH3 HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFH3Control HFXH3Free HFXH3Units HXMade3 HFH2Message TRVia3Ex TRWhoseEx HFXBackH3Done HFH2Control TRMade2Ex TRMade3Ex TRMade1 TRMade2 TRMade3 TRFreeOver TRLinkEx TRLinkHist TRNineEx TRBackEx TRBackKinds HFXBackH1 HFDuplexEx HFXPairEx HFMultiEx HFExpectConnEx.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** One connection *)
Record Side_ex (g : engine) (Ru : list (g_ev g) -> Prop) := {
  y_ask : list (g_ev g); y_say : list (g_ev g);
  y_i : bool -> nat; y_x : bool -> g_X g; y_p : bool -> nat; y_own : g_X g -> nat -> bool;
  y_run : g_run g (y_ask ++ y_say); y_good : g_good g (y_ask ++ y_say);
  y_unmade : forall x p, ~ Is_made (g_side g y_ask) x p;
  y_asked : forall b, Is_asked (g_side g y_ask) (y_i b);
  y_for : forall x p q i, s_for (g_side g (y_ask ++ y_say)) x p q -> s_deeds (g_side g (y_ask ++ y_say)) (Asked q i) -> i = y_i (y_own x p);
  y_none : forall x p, ~ s_none (g_side g (y_ask ++ y_say)) x p;
  y_there : forall b, Is_made (g_side g (y_ask ++ y_say)) (y_x b) (y_p b) /\ y_own (y_x b) (y_p b) = b /\ g_came g (y_ask ++ y_say) (y_x b) (y_p b);
  y_two : y_i true <> y_i false;
  y_quiet : ~ Desync_on (g_side g (y_ask ++ y_say));
  y_rule : Ru (y_ask ++ y_say);
  y_used : forall b, s_takes (g_side g (y_ask ++ y_say)) (y_x b) (y_p b) (y_i b) }.
Arguments y_ask {g Ru}. Arguments y_say {g Ru}. Arguments y_i {g Ru}. Arguments y_x {g Ru}. Arguments y_p {g Ru}. Arguments y_own {g Ru}.
(** The same, with the whole under a name of its own. *)
Definition side_from (g : engine) (Ru : list (g_ev g) -> Prop) (ask_ say all : list (g_ev g)) (Eq : all = ask_ ++ say) (i : bool -> nat) (x : bool -> g_X g) (p : bool -> nat) (own_ : g_X g -> nat -> bool)
  (H : (g_run g all /\ g_good g all) /\ (forall x p, ~ Is_made (g_side g ask_) x p) /\ (forall b, Is_asked (g_side g ask_) (i b)) /\
    (forall x p q j, s_for (g_side g all) x p q -> s_deeds (g_side g all) (Asked q j) -> j = i (own_ x p)) /\ (forall x p, ~ s_none (g_side g all) x p) /\
    (forall b, Is_made (g_side g all) (x b) (p b) /\ own_ (x b) (p b) = b /\ g_came g all (x b) (p b)) /\ i true <> i false /\ ~ Desync_on (g_side g all) /\ Ru all /\ forall b, s_takes (g_side g all) (x b) (p b) (i b)) : Side_ex g Ru.
Proof. refine (Build_Side_ex g Ru ask_ say i x p own_ _ _ _ _ _ _ _ _ _ _ _); subst all; destruct H as ((H1 & H2) & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11); assumption. Defined.
Definition y_all {g Ru} (S : Side_ex g Ru) := y_ask S ++ y_say S.
Lemma side_from_all g Ru ask_ say all Eq i x p own_ H : y_all (side_from g Ru ask_ say all Eq i x p own_ H) = all.
Proof. symmetry. exact Eq. Qed.

Import HFMultiEx HFExpectConnEx.
Local Abbreviation r_ := (std px).
Local Abbreviation E_ v := (engine_of r_ cl2 px v).
Local Abbreviation So := (solid_std px).
Local Abbreviation Dn := (down_any r_ cl2 px So (moves_std px) (stops_std px) TRFreeOver.no_fit).
Local Abbreviation Up := (up_any r_ cl2 px So).
Local Abbreviation law v := (lawful_of r_ cl2 px So v).
Local Abbreviation Ex v := (Side_ex (E_ v) (Rule_on r_ cl2 px v)).
(** The same connection, as a side of an execution of SD 2.0. *)
Record Down_ex (v : version) := {
  de_side : Ex v; de_two : Two_down (dw_F (Dn v)) (dw_0 (Dn v)) (dw_K (Dn v)) (dw_Stood (Dn v));
  de_i : forall b, td_i _ _ _ _ de_two b = y_i de_side b;
  de_conn : g_conn (E_ v) (y_all de_side) = down_seen r_ cl2 px So (moves_std px) (stops_std px) TRFreeOver.no_fit v (td_l1 _ _ _ _ de_two ++ td_l2 _ _ _ _ de_two) }.
Record Up_ex (v : version) := {
  ue_side : Ex v; ue_two : Two_up (uw_B (Up v)) (uw_K (Up v)) (uw_q (Up v)) (uw_p (Up v));
  ue_conn : g_conn (E_ v) (y_all ue_side) = up_seen r_ cl2 px So v (tu_l _ _ _ _ ue_two) }.

(** ** The two together *)
Section Pair.
Variables (vd vu : version) (DX : Down_ex vd) (UX : Up_ex vu).
Local Abbreviation A := (E_ vd).
Local Abbreviation B := (E_ vu).
Local Abbreviation S := (de_side vd DX).
Local Abbreviation T := (ue_side vu UX).
Local Abbreviation D := (de_two vd DX).
Local Abbreviation U := (ue_two vu UX).
Variable pick : bool -> bool.
Local Abbreviation story := (played _ _ _ _ _ _ _ _ D U pick).
Local Abbreviation ds := (fun x p => Some [(0, (y_x T (pick (y_own S x p)), y_p T (pick (y_own S x p))))]).
Local Abbreviation orig := (fun j => Some (ClientRequest (y_i S (j =? y_i T true)))).
Definition linked : list (jev A B) := (TRLinkEx.dns _ _ ds (y_ask S) ++ TRLinkEx.upsw _ _ 0 orig (y_all T)) ++ TRLinkEx.dns _ _ ds (y_say S).
Lemma linked_dn : dn A B linked = y_all S.
Proof. unfold linked. now rewrite !dn_app, !(proj1 (TRLinkEx.dns_is _ _ _ _)), !(proj1 (TRLinkEx.upsw_is _ _ _ _ _)), !app_nil_r. Qed.
Lemma linked_up c : ups A B c linked = if 0 =? c then y_all T else [].
Proof. unfold linked. rewrite !ups_app, !(proj2 (TRLinkEx.dns_is _ _ _ _)), !(proj2 (TRLinkEx.upsw_is _ _ _ _ _)). now rewrite app_nil_r. Qed.
Lemma linked_run : JRun A B linked.
Proof.
  unfold linked. assert (E1 : dn A B (TRLinkEx.dns A B ds (y_ask S)) = y_ask S) by apply TRLinkEx.dns_is.
  assert (S1 : JRun A B (TRLinkEx.dns A B ds (y_ask S))) by (apply (TRLinkEx.dns_run _ _ (law vd) ds [] (y_ask S) (JR_here _ _)); [exact (g_front _ (law vd) _ _ (y_run _ _ S))|left; exact (y_unmade _ _ S)]).
  apply (TRLinkEx.dns_run _ _ (law vd)).
  - apply (TRLinkEx.upsw_run _ _ (law vu)); [exact S1|rewrite (proj2 (TRLinkEx.dns_is _ _ _ _)); exact (y_run _ _ T)|]. intros j i [= <-]. rewrite E1. apply y_asked.
  - rewrite dn_app, E1, (proj1 (TRLinkEx.upsw_is _ _ _ _ _)), app_nil_r. exact (y_run _ _ S).
  - right. intros x p l c y p' [= <-] [[= <- <- <-]|[]]. rewrite ups_app, (proj2 (TRLinkEx.dns_is _ _ _ _)), (proj2 (TRLinkEx.upsw_is _ _ _ _ _)). apply (y_there _ _ T).
Qed.
Lemma good_nil v (R : Ex v) : g_good (E_ v) [] /\ ~ Desync_on (g_side (E_ v) []).
Proof.
  pose proof (g_good_front _ (law v) [] _ (y_good _ _ R)) as G0. split; [exact G0|]. intros X. apply (y_quiet _ _ R).
  exact (side_stays _ _ (g_grows _ (law v) [] _ (y_run _ _ R)) (g_fair _ (law v) _ (g_here _ (law v)) G0) (g_fair _ (law v) _ (y_run _ _ R) (y_good _ _ R)) (g_desync_stays _ (law v) [] _ (y_run _ _ R) (y_good _ _ R)) X).
Qed.
Lemma linked_good : Goods A B linked.
Proof. split; [rewrite linked_dn; exact (y_good _ _ S)|]. intros c. rewrite linked_up. destruct (0 =? c); [exact (y_good _ _ T)|exact (proj1 (good_nil vu T))]. Qed.
Lemma linked_by : TRLinkEx.All_by A B ds (fun _ => orig) linked.
Proof. intros e I. unfold linked, TRLinkEx.dns, TRLinkEx.upsw in I. rewrite !in_app_iff, !in_map_iff in I. decompose [or and ex] I; subst; reflexivity. Qed.
Lemma linked_record : On_record A B linked.
Proof. split; [intros x p H; pose proof (TRLinkEx.by_rec _ _ _ _ _ _ _ _ linked_by H) as Q|intros c j H; pose proof (TRLinkEx.by_sent _ _ _ _ _ _ _ _ linked_by H) as Q]; discriminate Q. Qed.
Lemma linked_drew x p c y p' : drew_ A B linked x p c y p' -> c = 0 /\ y = y_x T (pick (y_own S x p)) /\ p' = y_p T (pick (y_own S x p)).
Proof. intros (l & R & I). pose proof (TRLinkEx.by_rec _ _ _ _ _ _ _ _ linked_by R) as E. injection E as ->. destruct I as [[= <- <- <-]|[]]. auto. Qed.
Lemma linked_draws x p : Is_made (g_side A (y_all S)) x p -> drew_ A B linked x p 0 (y_x T (pick (y_own S x p))) (y_p T (pick (y_own S x p))).
Proof. intros M. rewrite <- linked_dn in M. destruct (rec_there _ _ (law vd) _ _ _ linked_run M) as (r & R). pose proof (TRLinkEx.by_rec _ _ _ _ _ _ _ _ linked_by R) as E. subst r. eexists. split; [exact R|now left]. Qed.
(** An octet that is there was made for the request that it is given for. *)
Lemma made_right {v} (R : Ex v) x p : Is_made (g_side (E_ v) (y_all R)) x p -> exists q, s_for (g_side (E_ v) (y_all R)) x p q /\ s_deeds (g_side (E_ v) (y_all R)) (Asked q (y_i R (y_own R x p))).
Proof.
  intros [(q & F)|Z]; [|destruct (y_none _ _ R _ _ Z)]. exists q. split; [exact F|]. destruct (f_req _ (g_fair _ (law v) _ (y_run _ _ R) (y_good _ _ R)) _ _ _ F) as (j & Aj & _). now rewrite <- (y_for _ _ R _ _ _ _ F Aj).
Qed.
Lemma y_eq {v} (R : Ex v) b b' : y_i R b = y_i R b' -> b = b'.
Proof. apply two_apart. exact (y_two _ _ R). Qed.
Lemma linked_from i c w : New_from r_ r_ cl2 px cl2 px vd vu linked i c w <-> c = 0 /\ exists b, i = y_i S b /\ w = Some (ClientRequest (y_i S (pick b))).
Proof.
  assert (Un : g_side B (ups A B 0 linked) = g_side B (y_all T)) by now rewrite linked_up. unfold New_from. rewrite linked_dn. split.
  - intros (x & p & q & y & p' & F & Q & Dr & H). apply linked_drew in Dr as (-> & -> & ->). split; [reflexivity|]. exists (y_own S x p). split; [exact (y_for _ _ S _ _ _ _ F Q)|]. rewrite Un in H. destruct w as [o|]; [|destruct (y_none _ _ T _ _ H)].
    destruct H as (q' & k & F' & Q' & Sn). pose proof (y_for _ _ T _ _ _ _ F' Q') as Ek. rewrite (proj1 (proj2 (y_there _ _ T _))) in Ek. subst k. pose proof (TRLinkEx.by_sent _ _ _ _ _ _ _ _ linked_by Sn) as E. injection E as ->. do 3 f_equal.
    destruct (pick (y_own S x p)); [now rewrite Nat.eqb_refl|]. apply Nat.eqb_neq. intros X. exact (y_two _ _ T (eq_sym X)).
  - intros (-> & b & -> & ->). destruct (y_there _ _ S b) as (M & Ow & _). destruct (made_right S _ _ M) as (q & F & Q). rewrite Ow in Q. pose proof (linked_draws _ _ M) as Dr. rewrite Ow in Dr.
    destruct (y_there _ _ T (pick b)) as (M' & Ow' & _). destruct (made_right T _ _ M') as (q' & F' & Q'). rewrite Ow' in Q'. do 5 eexists. split; [exact F|]. split; [exact Q|]. split; [exact Dr|]. rewrite Un. exists q', (y_i T (pick b)). split; [exact F'|]. split; [exact Q'|].
    assert (Ia : Is_asked (g_side B (ups A B 0 linked)) (y_i T (pick b))) by (rewrite Un; now exists q'). destruct (sent_there _ _ (law vu) _ _ _ linked_run Ia) as (r & R). pose proof (TRLinkEx.by_sent _ _ _ _ _ _ _ _ linked_by R) as E. unfold snt_. replace (Some (ClientRequest (y_i S (pick b)))) with r; [exact R|]. rewrite E. do 3 f_equal.
    destruct (pick b); [now rewrite Nat.eqb_refl|]. apply Nat.eqb_neq. intros X. exact (y_two _ _ T (eq_sym X)).
Qed.
Lemma story_from i c w : Old_from (Dn vd) (Up vu) story i c w <-> c = 0 /\ exists b, i = y_i S b /\ w = Some (ClientRequest (y_i S (pick b))).
Proof.
  destruct (played_records _ _ _ _ _ _ _ _ D U pick) as (W & U0 & _). pose proof (td_run _ _ _ _ D) as (d & R). destruct (tu_run _ _ _ _ U) as (u & Cu & _). pose proof (uo_talk _ _ _ _ (uw_ok (Up vu)) _ _ Cu) as Tk.
  assert (An : forall b, uw_K (Up vu) (tu_l _ _ _ _ U) (Answers (tu_m _ _ _ _ U b) (tu_q _ _ _ _ U b))) by exact (sa_for _ _ _ (tu_sample _ _ _ _ U)).
  unfold Old_from. split.
  - intros (m & p & x & (Gv & _) & Ax & H). apply given_is in Gv as (b & -> & -> & E). injection E as -> ->. split; [reflexivity|]. exists b. split; [apply de_i|]. rewrite U0 in H. destruct w as [o|]; [|apply (uw_none (Up vu)) in H; destruct (t_none _ _ Tk _ _ H (An _))].
    destruct H as (q & M & Sn). apply (uw_made (Up vu)) in M. pose proof (t_one _ _ Tk _ _ _ M (An _)) as ->. apply sent_is in Sn as (_ & b' & Eq & ->). apply (two_apart _ _ _ (sa_q _ _ _ (tu_sample _ _ _ _ U))) in Eq as <-. now rewrite de_i.
  - intros (-> & b & -> & ->). destruct (frun_split _ _ _ _ _ R) as (d1 & R1 & _). destruct (do_held _ _ _ _ _ _ (dw_ok (Dn vd)) _ _ _ _ _ _ R1 (td_shows _ _ _ _ D _ R1 b) R) as (x & Ax & _).
    exists (td_m _ _ _ _ D b), (tu_m _ _ _ _ U (pick b)), x. split; [split; [apply given_is; exists b; rewrite de_i; auto|exists (td_q _ _ _ _ D b); rewrite W; exact (sa_for _ _ _ (td_sample _ _ _ _ D) b)]|]. split; [rewrite W, <- de_i; exact Ax|]. rewrite U0. cbn beta iota. exists (tu_q _ _ _ _ U (pick b)). split; [apply (uw_made (Up vu)), An|].
    apply sent_is. split; [reflexivity|]. exists (pick b). split; [reflexivity|]. now rewrite de_i.
Qed.
Lemma rule_nil v : Rule_on r_ cl2 px v [].
Proof.
  destruct v; split.
  - intros p n. split; [intros []|]. intros H. inversion H as [| | | | | | | | | |i a z f s p0 F L|]; subst. destruct F.
  - intros p n k g [].
  - intros p n. split; [intros []|]. intros (i & H). inversion H as [| | | | | | |j i' n0 m m' p' I J S]; subst. destruct n0; destruct I.
  - intros p n k i m [].
  - intros i p n. split; [intros []|]. intros H. inversion H as [| | | | | | | | | |i0 t1 t2 d f z l h p0 Rq E De I Lp]; subst. symmetry in E. apply app_eq_nil in E as [-> ->]. destruct I.
  - intros i p n [].
Qed.
(** The conditions of [TRLinkOld.nine_old], and what both versions say. *)
Theorem met_by : exists s, BRun (any_plan (dw_F (Dn vd)) (uw_B (Up vu))) (dw_0 (Dn vd)) story s /\ JRun A B linked /\ Goods A B linked /\ On_record A B linked /\
  g_conn A (dn A B linked) = down_seen r_ cl2 px So (moves_std px) (stops_std px) TRFreeOver.no_fit vd (downs_b story) /\ (forall c, g_conn B (ups A B c linked) = up_seen r_ cl2 px So vu (ups_b c story)) /\
  Rule_on r_ cl2 px vd (dn A B linked) /\ (forall c, Rule_on r_ cl2 px vu (ups A B c linked)) /\ (forall i c w, Old_from (Dn vd) (Up vu) story i c w <-> New_from r_ r_ cl2 px cl2 px vd vu linked i c w) /\
  ((forall b, pick b = b) -> ~ Link_desync A B linked) /\ (forall b, pick b <> b -> Link_desync A B linked) /\ exists x p, s_takes (g_side A (dn A B linked)) x p (y_i S true) /\ exists y p', drew_ A B linked x p 0 y p'.
Proof.
  destruct (played_run _ _ _ _ _ _ _ _ D U pick) as (s & R). exists s. destruct (played_records _ _ _ _ _ _ _ _ D U pick) as (W & U0 & Un & _). split; [exact R|]. split; [exact linked_run|]. split; [exact linked_good|]. split; [exact linked_record|].
  split; [rewrite linked_dn, W; apply de_conn|]. split; [intros [|c]; rewrite linked_up; cbn [Nat.eqb]; [rewrite U0; apply ue_conn|rewrite Un by lia; destruct vu; reflexivity]|].
  split; [rewrite linked_dn; exact (y_rule _ _ S)|]. split; [intros c; rewrite linked_up; destruct (0 =? c); [exact (y_rule _ _ T)|apply rule_nil]|]. split; [intros i c w; now rewrite story_from, linked_from|].
  pose proof (link_is _ _ (law vd) (law vu) _ linked_run linked_good) as Q. split; [|split].
  - intros Pk X. apply Q in X as [X|[(c & X)|X]].
    + rewrite linked_dn in X. exact (y_quiet _ _ S X).
    + rewrite linked_up in X. destruct (0 =? c); [exact (y_quiet _ _ T X)|exact (proj2 (good_nil vu T) X)].
    + apply mis_new in X as (i & c & w & X & Ne). apply linked_from in X as (_ & b & -> & ->). apply Ne. now rewrite Pk.
  - intros b Ne. apply Q. right. right. apply mis_new. exists (y_i S b), 0, (Some (ClientRequest (y_i S (pick b)))). split; [apply linked_from; eauto|]. intros [= X]. exact (Ne (y_eq S _ _ X)).
  - exists (y_x S true), (y_p S true). rewrite linked_dn. split; [exact (y_used _ _ S true)|]. do 2 eexists. apply linked_draws. apply (y_there _ _ S).
Qed.
End Pair.

(** ** HTTP/1.1 *)
Section H1.
Import HFXBackH1 HFDuplexEx HFXPairEx TRNineEx TRBackEx TRLinkHist TRBackKinds TRMade1.
Local Abbreviation full1 := (enrich (in_turn line1) line1).
Definition own_1 (_ : unit) (p : nat) : bool := p <? len ok3.
Lemma line1_there : exists b, QARead.Run r_ cl2 px line1 b.
Proof. destruct line1_run as (b & R). exists b. apply run_std. exact R. Qed.
Lemma full1_run : exists b, RRun r_ cl2 px full1 b.
Proof. destruct line1_there as (b & R). exists b. apply told_run; [apply told_enrich; vm_compute; reflexivity|rewrite enrich_conn; exact R]. Qed.
Lemma full1_quiet : ~ Desync_on (pledge1 r_ cl2 px full1).
Proof. refine (owned_fine _ _ _ _ _ _ _); [vm_compute; reflexivity|]. destruct line1_there as (b & R). apply (proj1 (pledged_core r_ cl2 px So _ _ R)). exact (sa_core _ _ _ line1_bound). Qed.
Lemma full1_src p : p < wrote_ line1 -> src_of (in_turn line1) p = Some (if own_1 tt p then 0 else 1).
Proof.
  intros L. assert (Q : forallb (fun p => match src_of (in_turn line1) p with Some j => j =? (if own_1 tt p then 0 else 1) | None => false end) (seq 0 (wrote_ line1)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Q. specialize (Q p ltac:(apply in_seq; lia)). cbn beta in Q. destruct (src_of _ p) as [j|]; [|discriminate Q]. apply Nat.eqb_eq in Q. now subst j.
Qed.
Lemma full1_made p : p < wrote_ line1 -> exists y, nth_error (begun line1) (if own_1 tt p then 0 else 1) = Some y /\ Made_for full1 tt p (true, qi_at y).
Proof.
  intros L. destruct (nth_error (begun line1) (if own_1 tt p then 0 else 1)) as [y|] eqn:Y.
  - exists y. split; [reflexivity|]. exists p, (if own_1 tt p then 0 else 1), y. split; [now apply enrich_there|]. split; [unfold Right; rewrite enrich_makes, full1_src by exact L; reflexivity|]. now rewrite enrich_conn.
  - exfalso. apply nth_error_None in Y. assert (X : len (begun line1) = 2) by (vm_compute; reflexivity). rewrite X in Y. destruct (own_1 tt p); lia.
Qed.
Definition side_1 : Ex Http1.
Proof.
  refine (Build_Side_ex (E_ Http1) (Rule_on r_ cl2 px Http1) (firstn 7 full1) (skipn 7 full1) (fun b => if b then 0 else 1) (fun _ => tt) (fun b => if b then 0 else len ok3) own_1 _ _ _ _ _ _ _ _ _ _ _); rewrite ?firstn_skipn; cbn [engine_of engine1 g_ev g_L g_X g_run g_good g_side g_came].
  - exact full1_run.
  - exact I.
  - assert (X : labels (firstn 7 full1) = []) by (vm_compute; reflexivity). intros x p [(q & k & j & y & O & _)|(k & O & _)]; unfold Octet in O; rewrite X in O; destruct p; discriminate O.
  - assert (X : len (begun (conn (firstn 7 full1))) = 2) by (vm_compute; reflexivity). intros b. destruct (nth_error (begun (conn (firstn 7 full1))) (if b then 0 else 1)) as [y|] eqn:Y; [|apply nth_error_None in Y; destruct b; lia]. eexists. apply asked1. eauto.
  - intros [] p q i (k & j & y & O & M & B & ->) A. destruct (enrich_octet _ _ _ _ O) as [-> L]. unfold Right in M. rewrite enrich_makes, full1_src in M by exact L. injection M as <-. apply asked1 in A as (y' & B' & E). rewrite enrich_conn in *. injection E as E.
    assert (Ap : apart_ (map qi_at (begun line1)) = true) by (vm_compute; reflexivity). apply (apart_one _ Ap _ _ (qi_at y)); rewrite nth_error_map; [rewrite B'|rewrite B]; cbn; congruence.
  - intros [] p (k & O & M). destruct (enrich_octet _ _ _ _ O) as [-> L]. rewrite enrich_makes, full1_src in M by exact L. discriminate M.
  - intros b. assert (L : (if b then 0 else len ok3) < wrote_ line1) by (destruct b; vm_compute; lia). split; [left; destruct (full1_made _ L) as (y & _ & M); eexists; exact M|]. split; [destruct b; vm_compute; reflexivity|]. rewrite enrich_conn. destruct b; vm_compute; lia.
  - discriminate.
  - exact full1_quiet.
  - apply follows_rule. vm_compute. reflexivity.
  - intros b. apply enrich_takes. destruct b; do 4 eexists; (split; [vm_compute; eauto|vm_compute; lia]).
Defined.
Lemma frun_1 l b : QARead.Run r_ cl2 px l b -> FRun (h1_front_ r_ cl2 px) jfresh l b.
Proof. induction 1 as [|l b e b' _ IH S]; [constructor|exact (FR_step _ _ _ _ _ _ IH S)]. Qed.
Lemma bconn_1 l b : QARead.Run r_ cl2 px l b -> BConn (h1_back_ r_ cl2 px) l b.
Proof. induction 1 as [|l b e b' _ IH S]; [constructor|exact (BC_step (h1_back_ r_ cl2 px) _ _ _ _ IH S)]. Qed.
Definition two_down1 : Two_down (dw_F (Dn Http1)) (dw_0 (Dn Http1)) (dw_K (Dn Http1)) (dw_Stood (Dn Http1)).
Proof.
  refine (Build_Two_down (h1_front_ r_ cl2 px) _ _ _ (firstn 7 line1) (skipn 7 line1) (fun b => if b then 0 else 1) (fun b => HFXProxy.Whole (req_ b)) (fun b => if b then x0 else x1) q1 m1 _ _ _ _ _ _ _ _).
  - rewrite firstn_skipn. destruct line1_there as (b & R). exists b. exact (frun_1 _ _ R).
  - intros d R b. apply frun_rule in R. destruct line1_first as (d' & R' & L). apply run_std in R'. rewrite (run_det _ _ _ _ _ _ R R'). exact (L b).
  - vm_compute. reflexivity.
  - apply two_in. left. vm_compute. reflexivity.
  - intros []; reflexivity.
  - discriminate.
  - intros b m. rewrite firstn_skipn. split; [intros (-> & _); now destruct b|]. intros ->. split; [now destruct b|]. destruct b; vm_compute; lia.
  - rewrite firstn_skipn. exact line1_bound.
Defined.
Definition two_up1 : Two_up (uw_B (Up Http1)) (uw_K (Up Http1)) (uw_q (Up Http1)) (uw_p (Up Http1)).
Proof.
  refine (Build_Two_up (h1_back_ r_ cl2 px) _ _ _ line1 (fun b => if b then mkQinst 0 qa ga 0 else mkQinst 1 qb gb (len ga)) (fun b => Rsp1 (if b then 0 else 1) (if b then 0 else len ok3) (req_ b) (HFXProxy.Read (if b then 0 else 1) ok3_r)) (fun a => qi_at a =? 0) q1 m1 _ _ _ _ _ _ _).
  - destruct line1_last as (b & R & L). exists b. split; [apply bconn_1, run_std; exact R|]. intros i. split; [exact (L i)|]. destruct i; eexists _, _; vm_compute; reflexivity.
  - apply two_in. left. vm_compute. reflexivity.
  - intros []; vm_compute; reflexivity.
  - intros []; reflexivity.
  - intros []; reflexivity.
  - exact line1_bound.
  - exact idle1_bound.
Defined.
Definition down_1 : Down_ex Http1.
Proof.
  refine (Build_Down_ex Http1 side_1 two_down1 _ _); [intros []; reflexivity|]. unfold y_all. cbn [y_ask y_say side_1 two_down1 td_l1 td_l2 down_seen]. rewrite !firstn_skipn. exact (enrich_conn _ _).
Defined.
Definition up_1 : Up_ex Http1.
Proof.
  refine (Build_Up_ex Http1 side_1 two_up1 _). unfold y_all. cbn [y_ask y_say side_1 two_up1 tu_l up_seen]. rewrite firstn_skipn. exact (enrich_conn _ _).
Defined.
End H1.

(** ** HTTP/2 *)
Section H2.
Import HFH2Control HFXH2Free TRNineEx TRBackEx TRFreeOver TRLinkNine TRFreeTwo TRFreeRun TRMade2 TRMade2Ex.
(** The response to the request on stream 3 is written first. *)
Definition lane2 (b : bool) : nat := if b then 3 else 1.
Definition e2 : list rev2 := ask2 ++ rest2 [Some 3; Some 1] ++ both_used.
Lemma e2_is : e2 = ask2 ++ rest2 [Some 3; Some 1] ++ both_used. Proof. reflexivity. Qed.
Lemma e2_conn : conn e2 = two_c.
Proof. vm_compute. reflexivity. Qed.
Lemma put_two up i m : In m (sent (wrote2 two_c) up i) -> up = true /\ (i = 1 /\ m = Mess 0 15 true Over [(0, 15)] \/ i = 3 /\ m = Mess 15 30 true Over [(15, 30)]) \/
  up = false /\ (i = 1 /\ m = Mess 21 42 true Over [(21, 31); (31, 42)] \/ i = 3 /\ m = Mess 0 21 true Over [(0, 10); (10, 21)]).
Proof. intros I. destruct up; destruct i as [|[|[|[|i]]]]; vm_compute in I; repeat (destruct I as [<-|I]; [tauto|]); destruct I. Qed.
Lemma got_two n j m : In m (by_ (took2 two_c false) false n j) -> j = 1 /\ 21 <= m_a m /\ (forall a b, In (a, b) (m_fr m) -> 21 <= a) \/ j = 3 /\ (forall a b, In (a, b) (m_fr m) -> b <= 21).
Proof.
  intros I. destruct j as [|[|[|[|j]]]]; destruct n as [|[|[|[|[|n]]]]]; vm_compute in I; repeat (destruct I as [<-|I]); try (destruct I; fail); try discriminate I;
    first [left; split; [reflexivity|]; split; [cbn; lia|]|right; split; [reflexivity|]]; intros a b K; cbn in K; repeat (destruct K as [[= <- <-]|K]; [lia|]); destruct K.
Qed.
Lemma used_two i p n : free_deeds two_c (Used ((i, false), p) n) <-> n = i /\ (i = 3 /\ p < 21 \/ i = 1 /\ 21 <= p < 42).
Proof.
  split.
  - intros H. inversion H as [| | | | | | |j i' k m m' p' I J S]; subst. pose proof (shares_in _ _ _ (read_fits (took2 two_c) (fun up => frames_rows _ 0 0 (le_n 0)) _ _ _ _ I) (sent_fits (wrote2 two_c) (fun up => frames_rows _ 0 0 (le_n 0)) _ _ _ J) S) as [_ L].
    destruct S as (a & b & a' & b' & K & _ & L1 & _). apply put_two in J as [[E _]|[_ [[-> ->]|[-> ->]]]]; [discriminate E| |]; cbn in L; apply got_two in I as [(-> & _ & Q)|(-> & Q)]; specialize (Q _ _ K); try lia.
  - intros (-> & [(-> & L)|(-> & L)]).
    + refine (G_used _ _ _ _ 3 3 4 (Mess 0 21 true Over [(0, 10); (10, 21)]) (Mess 0 21 true Over [(0, 10); (10, 21)]) p _ _ _); [vm_compute; now left|vm_compute; now left|]. destruct (Nat.lt_ge_cases p 10); [exists 0, 10, 0, 10|exists 10, 21, 10, 21]; cbn; repeat split; auto; lia.
    + refine (G_used _ _ _ _ 1 1 4 (Mess 21 42 true Over [(21, 31); (31, 42)]) (Mess 21 42 true Over [(21, 31); (31, 42)]) p _ _ _); [vm_compute; now left|vm_compute; now left|]. destruct (Nat.lt_ge_cases p 31); [exists 21, 31, 21, 31|exists 31, 42, 31, 42]; cbn; repeat split; auto; lia.
Qed.
Definition no_take2 (l : list rev2) : bool := forallb (fun e => match e with RTake _ _ => false | _ => true end) l.
Lemma no_take2_ok l p n : no_take2 l = true -> ~ In (RTake p n) l.
Proof. intros H I. pose proof (proj1 (forallb_forall _ _) H _ I) as X. discriminate X. Qed.
Lemma e2_quiet : no_take2 ask2 = true /\ no_take2 (rest2 [Some 3; Some 1]) = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma e2_takes p n : Takes e2 p n <-> n = 3 /\ p < 21 \/ n = 1 /\ 21 <= p < 42.
Proof.
  destruct e2_quiet as [N1 N2]. unfold Takes, e2, both_used, use. rewrite !in_app_iff, !in_map_iff. split.
  - intros [H|[H|[(x & [= <- <-] & I)|(x & [= <- <-] & I)]]]; [destruct (no_take2_ok _ _ _ N1 H)|destruct (no_take2_ok _ _ _ N2 H)|apply in_seq in I; lia|apply in_seq in I; lia].
  - intros [(-> & L)|(-> & L)]; right; right; [left|right]; exists p; (split; [reflexivity|]); apply in_seq; lia.
Qed.
Strategy opaque [e2].
Lemma e2_table p : p < 42 -> exists k, Spoken e2 p k (if own2 tt p then 3 else 1) /\ Right e2 k (if own2 tt p then 3 else 1).
Proof.
  intros L. assert (Q : forallb (fun p => match rightly e2 p (if own2 tt p then 3 else 1) with Some (true, i) => i =? (if own2 tt p then 3 else 1) | _ => false end) (seq 0 42) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Q. specialize (Q p ltac:(apply in_seq; lia)). cbn beta in Q. destruct (rightly _ p _) as [[[|] i]|] eqn:E; try discriminate Q. apply Nat.eqb_eq in Q as ->. apply rightly_ok in E as (k & O & K). exists k. split; [exact O|now apply K].
Qed.
Lemma e2_right p k : Octet e2 p k -> p < 42 /\ Right e2 k (if own2 tt p then 3 else 1).
Proof.
  intros O. pose proof (octet_below _ _ _ O) as L. rewrite e2_conn in L. assert (X : at2 two_c = 42) by (vm_compute; reflexivity). rewrite X in L. split; [exact L|]. destruct (e2_table p L) as (k' & O' & K). rewrite (octet_one _ _ _ _ O (ex_intro _ _ O')). exact K.
Qed.
(** Where the rule of SD 2.0 has it wrong, SD 2.0 has a desync. *)
Lemma wrong_out c i m p n : In m (sent (wrote2 c) false i) -> m_a m <= p < m_z m -> free_deeds c (Used ((i, false), p) n) -> free_deeds c (Used ((i, false), m_a m) n) -> Old_wrong c i (m_a m) n -> Desync2 c.
Proof.
  intros I L Us Ua H. apply old_is. right. right. destruct H as [H|([j a] & k & M & A & Ne)].
  - exact (DA_none _ _ _ _ _ _ _ (G_put _ _ _ _ false i m I) L (G_unmade _ _ _ _ i m I H) Us).
  - refine (DA_other _ _ _ _ _ (G_made _ _ _ _ i m j a I M) A Ua _). congruence.
Qed.
(** The conditions of [TRLinkOld.side_old] for a connection of HTTP/2. *)
Theorem two_rule : (exists s, RRun e2 s) /\ Uses_read e2 /\ Read_rule e2.
Proof.
  split; [apply goes_run; vm_compute; reflexivity|]. split.
  - intros p n. rewrite e2_conn, e2_takes. split; [intros [(-> & L)|(-> & L)]; [exists 3|exists 1]; apply used_two; auto|]. intros (i & H). apply used_two in H as (-> & [(-> & L)|(-> & L)]); auto.
  - intros p n k i m T O I L. rewrite e2_conn in *. pose proof (proj1 (e2_takes _ _) T) as T0. clear T. rename T0 into T. assert (Oc : Octet e2 p k) by (exists i; exact O). destruct (e2_right _ _ Oc) as [Lp Ri]. split.
    + intros W. exfalso. apply (proj2 (proj2 (proj2 two_co))). apply (wrong_out _ i m p n I L); [apply used_two|apply used_two|exact W]; apply put_two in I as [[E _]|[_ [[-> ->]|[-> ->]]]]; try discriminate E; cbn in *; lia.
    + intros N. exfalso. apply N. unfold own2 in Ri. destruct (Nat.ltb_spec p 21); destruct T as [(-> & L')|(-> & L')]; try lia; exact Ri.
Qed.
Definition side_2 : Ex Http2.
Proof.
  refine (side_from engine2 (Rule_on r_ cl2 px Http2) ask2 (rest2 [Some 3; Some 1] ++ both_used) e2 e2_is lane2 (fun _ => tt) (fun b => if b then 0 else 21) own2 _); cbn [engine2 g_ev g_L g_X g_run g_good g_side g_came].
  split; [exact (conj (proj1 two_rule) I)|]. split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]].
  - exact (TRLinkEx.z_unmade _ sample2).
  - intros []; apply (TRLinkEx.z_asked _ sample2).
  - intros [] p q i (j & k & t0 & m & O & M & B & Im & ->) A. apply asked2_is in A as (m' & _ & E). injection E as -> _. destruct (proj2 (e2_right _ _ O)) as (t1 & M' & _). destruct (made_one _ _ _ _ _ _ M M') as [X _]. injection X as ->. unfold lane2. now destruct (own2 tt p).
  - intros [] p (k & src & t0 & O & M & Z). destruct (proj2 (e2_right _ _ O)) as (t1 & M' & B). destruct (made_one _ _ _ _ _ _ M M') as [-> ->]. exact (Z _ eq_refl B).
  - intros b. assert (L : (if b then 0 else 21) < 42) by (destruct b; lia). split; [destruct (proj1 two_rule) as (s & R); destruct (e2_table _ L) as (k & O & _); apply (made2 _ _ _ _ R); exists k; eexists; exact O|]. split; [destruct b; reflexivity|]. exists (lane2 b). apply heldb_ok. destruct b; vm_compute; reflexivity.
  - discriminate.
  - destruct (proj1 two_rule) as (s & R). apply (sound2 _ s R e2_conn). apply fine_ok. vm_compute. reflexivity.
  - exact (proj2 two_rule).
  - intros b. refine (proj2 (e2_takes _ _) _). destruct b; cbn; lia.
Defined.
Definition mess_2 (b : bool) : mess := if b then Mess 0 21 true Over [(0, 10); (10, 21)] else Mess 21 42 true Over [(21, 31); (31, 42)].
Lemma mess_2_in b : In (mess_2 b) (sent (wrote2 two_c) false (lane2 b)) /\ In (mess_2 b) (by_ (wrote2 two_c false) false 4 (lane2 b)).
Proof. destruct b; split; vm_compute; now left. Qed.
Definition ask_at (b : bool) : nat := if b then 15 else 0.
Definition say_at (b : bool) : nat := if b then 0 else 21.
Definition q_2 (b : bool) : @spot line2f := ((lane2 b, true), ask_at b).
Definition m_2 (b : bool) : @spot line2f := ((lane2 b, false), say_at b).
Lemma sample_2 : TRNine.Sample (Free two_c) q_2 m_2.
Proof.
  assert (Co : Core (Free two_c)) by (apply free_same; [exact (proj1 two_co)|exact (proj1 (proj2 two_co))]).
  assert (An : forall b, Free two_c (Answers (m_2 b) (q_2 b))).
  { intros b. assert (M : exists t1 txt x t2, two_c = t1 ++ ISay Server txt x :: t2 /\ txt <> [] /\ (exists k, kind_of x = Some (lane2 b, k)) /\ len (octets (isaid Server t1)) = say_at b /\ exists r z k, In r (had2 t1 (lane2 b)) /\ m_a r = ask_at b /\ In (ask_at b, z, lane2 b, k) (wrote2 two_c true)).
    { destruct b; [exists (firstn 8 two_c)|exists (firstn 16 two_c)]; (do 3 eexists; split; [vm_compute; reflexivity|]; split; [discriminate|]; split; [eexists; vm_compute; reflexivity|]; split; [vm_compute; reflexivity|]; do 3 eexists; split; [vm_compute; now left|]; split; [reflexivity|vm_compute; auto]). }
    destruct M as (t1 & txt & x & t2 & E & N & (k & K) & L & r & z & k' & I & Ea & W).
    assert (Em : say_at b = m_a (mess_2 b)) by (destruct b; reflexivity). unfold m_2, q_2. rewrite Em. refine (F_for _ _ _ _ _ (mess_2 b) _ _ (proj1 (mess_2_in b)) _). exists t1, r, z, k'. cbn [fst snd]. split; [exists txt, x, k, t2; exact (conj E (conj N (conj K (eq_trans L Em))))|exact (conj I (conj Ea W))]. }
  constructor; [exact Co|exact An| |discriminate|discriminate|].
  - intros m q H. pose proof H as H'. apply answers2 in H as (i & x & j & a & I & _ & -> & _). apply put_two in I as [[X _]|[_ [[-> ->]|[-> ->]]]]; [discriminate X|exists false; split; [reflexivity|exact (t_one _ _ (talk2f two_c) _ _ _ H' (An false))]|exists true; split; [reflexivity|exact (t_one _ _ (talk2f two_c) _ _ _ H' (An true))]].
  - intros b. eexists. split; [exact (F_said _ _ _ _ false (lane2 b) 4 (mess_2 b) (proj2 (mess_2_in b)))|]. destruct b; (split; [reflexivity|]); (split; [cbn; unfold Some_unit; cbn; lia|reflexivity]).
Qed.
Definition l_1 : list fev2 := map GConn (firstn 8 two_c).
Definition l_2 : list fev2 := [GGive 3 0 ans3; GGive 1 0 ans3] ++ map GConn (skipn 8 two_c).
Lemma ievs_app a b : ievs_of (a ++ b) = ievs_of a ++ ievs_of b. Proof. apply flat_map_app. Qed.
Lemma ievs_all l : ievs_of (map GConn l) = l. Proof. unfold ievs_of. induction l as [|e l IH]; [reflexivity|]. cbn. now f_equal. Qed.
Lemma l_conn : ievs_of (l_1 ++ l_2) = two_c.
Proof. unfold l_1, l_2. rewrite !ievs_app, !ievs_all. cbn [ievs_of flat_map app]. apply firstn_skipn. Qed.
Lemma frun_more (F : front) d0 l d l' d' : FRun F d0 l d -> Follows_on F d l' d' -> FRun F d0 (l ++ l') d'.
Proof. intros R G. revert l R. induction G as [d|d e d1 l' d2 S _ IH]; intros l R; [now rewrite app_nil_r|]. change (e :: l') with ([e] ++ l'). rewrite app_assoc. apply IH. exact (FR_step _ _ _ _ _ _ R S). Qed.
Lemma igo_front a : forall b s, igo s (a ++ b) = igo s a && igo (ilast s a) b.
Proof. induction a as [|e a IH]; intros b s; [reflexivity|]. cbn [app igo ilast]. rewrite IH. apply andb_assoc. Qed.
Lemma run_of c1 c2 : igo ist0 (c1 ++ c2) = true -> exists d, FRun (free_front no_fit) fst20 (map GConn c1 ++ [GGive 3 0 ans3; GGive 1 0 ans3] ++ map GConn c2) d.
Proof.
  intros G. rewrite igo_front in G. apply andb_true_iff in G as [G1 G2]. pose proof (frun_more _ _ _ _ _ _ (FR_here _ _) (conn_goes _ [] ist0 [] G1)) as R1. cbn [app] in R1.
  pose proof (FR_step _ _ _ _ _ _ R1 (GS_give no_fit c1 (ilast ist0 c1) [] 3 ans3)) as R2. pose proof (FR_step _ _ _ _ _ _ R2 (GS_give no_fit c1 (ilast ist0 c1) [((3, 0), ans3)] 1 ans3)) as R3.
  eexists. pose proof (frun_more _ _ _ _ _ _ R3 (conn_goes _ _ _ _ G2)) as R4. rewrite <- !app_assoc in R4. exact R4.
Qed.
Lemma l_run : exists d, FRun (free_front no_fit) fst20 (l_1 ++ l_2) d.
Proof. unfold l_1, l_2. apply run_of. vm_compute. reflexivity. Qed.
Definition two_down2 : Two_down (dw_F (Dn Http2)) (dw_0 (Dn Http2)) (dw_K (Dn Http2)) (dw_Stood (Dn Http2)).
Proof.
  refine (Build_Two_down (free_front no_fit) _ _ _ l_1 l_2 lane2 (fun b => on_ (lane2 b) (iread Server (firstn 8 two_c))) (fun b => ((lane2 b, 0), ans3)) q_2 m_2 _ _ _ _ _ _ _ _).
  - exact l_run.
  - intros d R b. destruct (front_free _ _ _ R) as [E _]. cbn [f_shows free_front]. unfold Shows2f. rewrite E. unfold l_1. rewrite ievs_all. split; [destruct b; vm_compute; discriminate|reflexivity].
  - vm_compute. reflexivity.
  - apply two_in. left. vm_compute. reflexivity.
  - intros []; reflexivity.
  - discriminate.
  - intros b m. change (Stood2f (l_1 ++ l_2) ((lane2 b, 0), ans3) m <-> m = m_2 b). unfold Stood2f. rewrite l_conn. cbn [fst snd]. split; [intros (y & E & ->); destruct b; vm_compute in E; injection E as <-; reflexivity|]. intros ->. destruct b; eexists; (split; [vm_compute; reflexivity|reflexivity]).
  - change (TRNine.Sample (Free (ievs_of (l_1 ++ l_2))) q_2 m_2). rewrite l_conn. exact sample_2.
Defined.
Lemma back_run l : igo ist0 l = true -> exists s, BConn free_back l s.
Proof. intros G. eexists. exact (back_goes l [] ist0 (BC_here _) G). Qed.
Lemma back_shows b : shows2f two_c (Rs2f (lane2 b) (lane2 b, say_at b) (on_ (lane2 b) (iread Client two_c))).
Proof. unfold shows2f. cbn [r2_on r2_at r2_has]. exists (mess_2 b). split; [destruct b; vm_compute; now left|]. split; [destruct b; vm_compute; reflexivity|reflexivity]. Qed.
Definition two_up2 : Two_up (uw_B (Up Http2)) (uw_K (Up Http2)) (uw_q (Up Http2)) (uw_p (Up Http2)).
Proof.
  refine (Build_Two_up free_back _ _ _ two_c (fun b => (lane2 b, ask_at b)) (fun b => Rs2f (lane2 b) (lane2 b, say_at b) (on_ (lane2 b) (iread Client two_c))) (fun a => fst a =? 3) q_2 m_2 _ _ _ _ _ _ _).
  - assert (G : igo ist0 two_c = true) by (vm_compute; reflexivity). destruct (back_run _ G) as (s & R). exists s. split; [exact R|exact back_shows].
  - apply two_in. right. vm_compute. reflexivity.
  - intros []; reflexivity.
  - intros []; reflexivity.
  - intros []; reflexivity.
  - exact sample_2.
  - apply free_same; [intros []; reflexivity|]. intros m (t1 & (txt & x & k & t2 & E & _) & _). destruct t1; discriminate E.
Defined.
Lemma side_2_conn : g_conn (E_ Http2) (y_all side_2) = two_c.
Proof. unfold side_2. rewrite side_from_all. exact e2_conn. Qed.
Lemma down_2_conn : g_conn (E_ Http2) (y_all side_2) = ievs_of (l_1 ++ l_2).
Proof. rewrite side_2_conn. symmetry. exact l_conn. Qed.
Definition down_2 : Down_ex Http2.
Proof. exact (Build_Down_ex Http2 side_2 two_down2 (fun b => match b with true => eq_refl | false => eq_refl end) down_2_conn). Defined.
Definition up_2 : Up_ex Http2.
Proof. exact (Build_Up_ex Http2 side_2 two_up2 side_2_conn). Defined.
End H2.

(** ** HTTP/3 *)
Section H3.
Import HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFH3Transport HFH3Control HFXH3Life HFXBackH3 TRExact3 HFXH3Free HFXH3Units HXMade3 HFH2Message TRBackKinds TRNineEx TRVia3Ex TRBackEx TRConn3 TRLinkNine TRMade3 TRMade3Ex.
Definition asked_3 : list wev := map WOf (label by_lane [] asks3).
Definition said_3 : list wev := map WOf (map MMake [Some 0; Some 4] ++ label by_lane asks3 replies3).
Definition used_3 : list wev := use 0 10 0 ++ use 4 10 4.
Definition e3 : list wev := asked_3 ++ said_3 ++ used_3.
Lemma e3_is : e3 = asked_3 ++ said_3 ++ used_3. Proof. reflexivity. Qed.
Lemma e3_conn : conn e3 = conn3_.
Proof. vm_compute. reflexivity. Qed.
Lemma e3_run : exists s, WRun e3 s.
Proof. apply goes_run. vm_compute. reflexivity. Qed.
Lemma conn3_ends : (forall w, Sound3 w (xs conn3_)) /\ Prompted conn3_ /\ One_way conn3_ /\ Done_then conn3_ /\ Full_frames conn3_ /\ In_turn conn3_ /\ Two3 conn3_.
Proof.
  split; [exact both3_sound|]. split; [apply promptb_right; vm_compute; reflexivity|]. split; [one_way|]. split; [apply doneb_right; vm_compute; reflexivity|]. split; [apply full_right; vm_compute; reflexivity|]. split; [apply in_turn; vm_compute; reflexivity|]. two3.
Qed.
Definition no_take3 (l : list wev) : bool := forallb (fun e => match e with WTake _ _ _ => false | _ => true end) l.
Lemma no_take3_ok l i p n : no_take3 l = true -> ~ In (WTake i p n) l.
Proof. intros H I. pose proof (proj1 (forallb_forall _ _) H _ I) as X. discriminate X. Qed.
Lemma e3_quiet : no_take3 asked_3 = true /\ no_take3 said_3 = true.
Proof. split; vm_compute; reflexivity. Qed.
Lemma e3_takes i p n : Takes e3 i p n <-> n = i /\ (i = 0 \/ i = 4) /\ p < 10.
Proof.
  destruct e3_quiet as [N1 N2]. unfold Takes, e3, used_3, use. rewrite !in_app_iff, !in_map_iff. split.
  - intros [H|[H|[(x & [= <- <- <-] & I)|(x & [= <- <- <-] & I)]]]; [destruct (no_take3_ok _ _ _ _ N1 H)|destruct (no_take3_ok _ _ _ _ N2 H)|apply in_seq in I; lia|apply in_seq in I; lia].
  - intros (-> & [->| ->] & L); right; right; [left|right]; exists p; (split; [reflexivity|]); apply in_seq; lia.
Qed.
Strategy opaque [e3].
Lemma lanes_3 i : (i = 0 \/ i = 4) \/ wrote3 false i conn3_ conn3_ = [].
Proof. destruct (Nat.eq_dec i 0) as [->|N0]; [tauto|]. destruct (Nat.eq_dec i 4) as [->|N4]; [tauto|]. right. apply conn3_ends. intros []; assumption. Qed.
Lemma put_3 i a z l h : In (a, z, l, h) (msgs false false 0 (full3 conn3_ false i)) -> (i = 0 \/ i = 4) /\ a = 0 /\ z = 10.
Proof.
  intros I. destruct (lanes_3 i) as [E|E]; [|unfold full3 in I; rewrite E in I; destruct I]. split; [exact E|]. destruct E as [->| ->]; vm_compute in I; destruct I as [I|[]]; injection I as <- <- _ _; auto.
Qed.
Lemma put_3_is i : i = 0 \/ i = 4 -> In (0, 10, true, false) (msgs false false 0 (full3 conn3_ false i)).
Proof. intros [->| ->]; vm_compute; now left. Qed.
Lemma used_3_is i p n : deeds3 conn3_ (Used ((i, false), p) n) <-> n = i /\ (i = 0 \/ i = 4) /\ p < 10.
Proof.
  destruct conn3_ends as (Sd & _). split.
  - intros U. destruct (used_in _ _ _ _ _ conn3_run Sd U) as (-> & a & z & l & h & I & L). apply put_3 in I as (E & -> & ->). split; [reflexivity|]. split; [exact E|lia].
  - intros (-> & E & L). pose (d := all_ conn3_ AtClient i).
    assert (Dd : Decodes AtClient i (xs conn3_) d) by (intros j fs E0; apply first_in in E0 as (x & I & Q); apply finds_is in Q as (sc & f & -> & S); eauto).
    assert (Rq : is_req i) by (destruct E as [->| ->]; reflexivity).
    refine (T_used _ i conn3_ [] d 0 10 true false p Rq (eq_sym (app_nil_r _)) Dd _ _); [destruct E as [->| ->]; vm_compute; now left|lia].
Qed.
Lemma e3_table i p : i = 0 \/ i = 4 -> p < 10 -> exists k, Octet (inner e3) i p k /\ Right (inner e3) k i.
Proof.
  intros E L. assert (Q : forallb (fun p => match rightly e3 i p i with Some true => true | _ => false end) (seq 0 10) = true) by (destruct E as [->| ->]; vm_compute; reflexivity).
  rewrite forallb_forall in Q. specialize (Q p ltac:(apply in_seq; lia)). cbn beta in Q. destruct (rightly _ i p _) as [[|]|] eqn:T; try discriminate Q. apply rightly_ok in T as (k & O & K). exists k. split; [exact O|now apply K].
Qed.
Lemma e3_lanes : forallb (fun e => match e with MPut _ (HFXH3End.CX (XSay AtServer i _ _ _)) => (i =? 0) || (i =? 4) | _ => true end) (inner e3) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma e3_right i p k : Octet (inner e3) i p k -> (i = 0 \/ i = 4) /\ Right (inner e3) k i.
Proof.
  intros O. assert (V : i = 0 \/ i = 4).
  { destruct O as (a & txt & u & fs & b & E & _). pose proof (proj1 (forallb_forall _ _) e3_lanes (MPut k (HFXH3End.CX (XSay AtServer i txt u fs)))) as Q. rewrite E in Q. specialize (Q ltac:(apply in_or_app; right; now left)). cbn in Q. apply orb_true_iff in Q as [Q|Q]; apply Nat.eqb_eq in Q; auto. }
  split; [exact V|]. pose proof (octet_below3 _ _ _ _ O) as L. change (under (inner e3)) with (conn e3) in L. rewrite e3_conn in L. assert (X : HXMade3.at_octet i conn3_ = 10) by (destruct V as [->| ->]; vm_compute; reflexivity). rewrite X in L.
  destruct (e3_table i p V L) as (k' & O' & K). rewrite (octet_one _ _ _ _ _ O O'). exact K.
Qed.
Theorem three_rule : Uses_read e3 /\ Read_rule e3.
Proof.
  destruct conn3_ends as (_ & _ & _ & _ & _ & Tn & _). split.
  - intros i p n. rewrite e3_conn, e3_takes, used_3_is. reflexivity.
  - intros i p n T. pose proof (proj1 (e3_takes _ _ _) T) as (_ & E & L). destruct (e3_table i p E L) as (k & O & K). exists 0, 10, true, false, k. rewrite e3_conn. split; [exact (put_3_is i E)|]. split; [lia|]. split; [exact O|]. right. split; [|exact K].
    apply Tn. destruct E as [->| ->]; reflexivity.
Qed.
Lemma e3_sound : ~ Desync_on (side3 e3).
Proof.
  destruct e3_run as (s & W). destruct conn3_ends as (Sd & Pr & Ow & Dt & Ff & _). rewrite <- e3_conn in Sd, Pr, Ow, Dt, Ff. intros X. apply (desync3 _ _ W Ff Ow Dt) in X. apply (sound_desync _ _ W Sd Pr) in X. revert X. apply fine_ok. vm_compute. reflexivity.
Qed.
Definition own_3 (i _ : nat) : bool := i =? 0.
Lemma lane_3 i : i = 0 \/ i = 4 -> i = str3 (i =? 0). Proof. intros [->| ->]; reflexivity. Qed.
Definition side_3 : Ex Http3.
Proof.
  refine (side_from engine3 (Rule_on r_ cl2 px Http3) asked_3 (said_3 ++ used_3) e3 e3_is str3 str3 (fun _ => 0) own_3 _); cbn [engine3 g_ev g_L g_X g_run g_good g_side g_came].
  split; [split; [exact e3_run|rewrite e3_conn; destruct conn3_ends as (_ & _ & Ow & Dt & Ff & _); exact (conj Ow (conj Dt Ff))]|]. split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]].
  - assert (X : forallb (fun e => match e with MPut _ _ => false | _ => true end) (inner asked_3) = true) by (vm_compute; reflexivity). rewrite forallb_forall in X.
    assert (Y : forall i p k, ~ Octet (inner asked_3) i p k) by (intros i p k (a & txt & x & fs & b & E & _); specialize (X (MPut k (HFXH3End.CX (XSay AtServer i txt x fs))) ltac:(rewrite E; apply in_or_app; right; now left)); discriminate X).
    intros x p [(q & j & (k & m0 & O & _) & _)|(k & src & m0 & O & _)]; exact (Y _ _ _ O).
  - assert (Q : forall n, n mod 4 = 0 -> (match TRConn3.full3 (conn asked_3) true n with [] => false | _ => true end) = true -> Is_asked (side3 asked_3) n) by (intros n X Y; exists ((n, true), 0); apply asked3; split; [reflexivity|]; split; [exact X|]; intros Z; rewrite Z in Y; discriminate Y).
    intros []; apply Q; vm_compute; reflexivity.
  - intros i p q j (j' & (k & m0 & O & M & B) & ->) A. apply asked3 in A as (E & _). injection E as <-. destruct (e3_right _ _ _ O) as (V & m1 & M' & _). destruct (made_one _ _ _ _ _ _ M M') as [X _]. injection X as ->. exact (lane_3 _ V).
  - intros i p (k & src & m0 & O & M & Z). destruct (e3_right _ _ _ O) as (_ & m1 & M' & B). destruct (made_one _ _ _ _ _ _ M M') as [-> ->]. exact (Z _ eq_refl B).
  - intros b. assert (V : str3 b = 0 \/ str3 b = 4) by (destruct b; auto). split; [destruct e3_run as (s & R); destruct (e3_table _ 0 V ltac:(lia)) as (k & O & _); apply (made3 _ _ _ _ R); exists k; exact O|]. split; [now destruct b|]. rewrite e3_conn. split; [exact (str3_req b)|]. apply in_message_dec. destruct b; vm_compute; reflexivity.
  - discriminate.
  - exact e3_sound.
  - exact three_rule.
  - intros b. refine (proj2 (e3_takes _ _ _) _). split; [reflexivity|]. split; [destruct b; auto|lia].
Defined.
Definition two_down3 : Two_down (dw_F (Dn Http3)) (dw_0 (Dn Http3)) (dw_K (Dn Http3)) (dw_Stood (Dn Http3)) := down3.
Import HFXBackH2 HFXBackH3 HFXH2PairEx HFXBackH3Done TRWhoseEx TRVia3Ex TRNineEx TRBackEx.
(** The start of the response and its content, and not that it is over. *)
Definition part3_ : seen := Seen (fst (fst ans)) (se_body kept_) [] false.
Definition two_up3 : Two_up (uw_B (Up Http3)) (uw_K (Up Http3)) (uw_q (Up Http3)) (uw_p (Up Http3)).
Proof.
  refine (Build_Two_up HFXBackH3Done.h3_done_back _ _ _ conn3_ (fun b => Request2 (str3 b) (Some (fields2 (req_ b)))) (fun b => Response2 (str3 b) 0 part3_) (fun a => q2_stream a =? 0) q3 m3 _ _ _ _ _ _ _).
  - exists (state_ conn3_). split; [exact (HFXBackH3Done.crun_conn _ _ conn3_run)|]. intros b. cbn [b_shows HFXBackH3Done.h3_done_back]. left. cbn [p2_stream p2_start p2_seen]. split; [now destruct b|]. exists (written HFH3Control.AtServer (str3 b) (xs conn3_)), false.
    split; [intros j fs E0; exists (sec_ (str3 b) blk_ok), None; destruct j as [|[|j]]; destruct b; vm_compute in E0; try discriminate E0; try (destruct j; discriminate E0); injection E0 as <-; (split; [vm_compute; repeat (try (left; reflexivity); right)|vm_compute; reflexivity])|].
    split; [discriminate|]. destruct b; vm_compute; left; reflexivity.
  - cbn [uw_B]. rewrite HFXBackH3Done.asks_done. apply two_in. left. vm_compute. reflexivity.
  - intros []; reflexivity.
  - intros []; reflexivity.
  - intros []; reflexivity.
  - exact sample3.
  - exact idle3.
Defined.
Lemma side_3_conn : g_conn (E_ Http3) (y_all side_3) = conn3_.
Proof. unfold side_3. rewrite side_from_all. exact e3_conn. Qed.
Lemma down_3_conn : g_conn (E_ Http3) (y_all side_3) = cevs_of (l31 ++ l32).
Proof. rewrite side_3_conn. symmetry. exact conn_three. Qed.
Definition down_3 : Down_ex Http3.
Proof. exact (Build_Down_ex Http3 side_3 two_down3 (fun b => eq_refl) down_3_conn). Defined.
Definition up_3 : Up_ex Http3.
Proof. exact (Build_Up_ex Http3 side_3 two_up3 side_3_conn). Defined.
End H3.

(** ** The nine pairs *)
Definition down_ex (v : version) : Down_ex v := match v with Http1 => down_1 | Http2 => down_2 | Http3 => down_3 end.
Definition up_ex (v : version) : Up_ex v := match v with Http1 => up_1 | Http2 => up_2 | Http3 => up_3 end.
(** For each pair of versions, and each choice of the response that is given
    for each request: an execution of SD 2.0 and one of SD 2.1 that meet
    all that [TRLinkOld.nine_old] asks, in which octets are taken from a
    server and used; and what both say of it. *)
Theorem nine_met vd vu (pick : bool -> bool) : let A := E_ vd in let B := E_ vu in exists t s j,
  (BRun (any_plan (dw_F (Dn vd)) (uw_B (Up vu))) (dw_0 (Dn vd)) t s /\ JRun A B j /\ Goods A B j /\ On_record A B j) /\
  (g_conn A (dn A B j) = down_seen r_ cl2 px So (moves_std px) (stops_std px) TRFreeOver.no_fit vd (downs_b t) /\ forall c, g_conn B (ups A B c j) = up_seen r_ cl2 px So vu (ups_b c t)) /\
  (Rule_on r_ cl2 px vd (dn A B j) /\ (forall c, Rule_on r_ cl2 px vu (ups A B c j)) /\ forall i c w, Old_from (Dn vd) (Up vu) t i c w <-> New_from r_ r_ cl2 px cl2 px vd vu j i c w) /\
  (exists x p n y p', s_takes (g_side A (dn A B j)) x p n /\ drew_ A B j x p 0 y p') /\
  ((forall b, pick b = b) -> ~ Link_desync A B j /\ ~ nine_desync r_ r_ cl2 px cl2 px So (moves_std px) (stops_std px) So TRFreeOver.no_fit vd vu t) /\
  (forall b, pick b <> b -> Link_desync A B j /\ nine_desync r_ r_ cl2 px cl2 px So (moves_std px) (stops_std px) So TRFreeOver.no_fit vd vu t).
Proof.
  intros A B. destruct (met_by vd vu (down_ex vd) (up_ex vu) pick) as (s & R & J & G & O & Ed & Eu & Rd & Ru & Sa & Yes & No & x & p & T & y & p' & Dr). do 3 eexists. split; [split; [exact R|split; [exact J|split; [exact G|exact O]]]|]. split; [split; [exact Ed|exact Eu]|]. split; [split; [exact Rd|split; [exact Ru|exact Sa]]|].
  split; [do 5 eexists; split; [exact T|exact Dr]|]. pose proof (proj1 (nine_old r_ r_ cl2 px cl2 px So (moves_std px) (stops_std px) So TRFreeOver.no_fit vd vu _ _ _ _ R J G Ed Eu Rd Ru Sa)) as Q.
  split; [intros Pk; pose proof (Yes Pk) as N; split; [exact N|now rewrite <- Q]|]. intros b Ne. pose proof (No b Ne) as X. split; [exact X|now apply Q].
Qed.
