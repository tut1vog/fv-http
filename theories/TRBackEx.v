(** * SD-2.0-IX: the nine pairs, right and wrong, as executions

    Two requests for each version ([TRNineEx]), before the intermediary
    ([down_two]) and behind it ([up_two]): six connections.  With
    [TRBackPlay] they give an execution of HF-X for each of the nine pairs
    and each choice of the response that is given for each request.

    - [nine_played]: with each its own, in step; with any other choice the
      facts are at odds; and every connection is the same, event for event;
    - [nine_blind]: so in none of the nine can it be settled from the
      connections. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFExpect HFExpectConn HFExpectConnEx
  HFXRun HFXInst HFXProxy HFXHops HFXWhole HFXPairEx HFH2Control HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Front HFXH2Ex HFXH2PairEx QARead QAKeep QAPair QABound TRPledge TRBook TRCommon TRHop TRStand TROrigin TRObserve TRStreams TRGate TRVia2 TRVia2Ex TRConn3 TRVia3 TRVia3Ex TRCross TRTalk TRNine TRNineEx HFXBack HFXBackH1 HFXBackH2 HFXBackH3 TRBack TRBackKinds TRBackPlay.
From FvHttp Require HFXH3Free HFH3Control HFH2Message HFH2Frames.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope nat_scope.
Local Abbreviation len := List.length.
Set Default Goal Selector "!".

Definition kf : config := Config cl2 px lim top.
Definition down_ (v : version) : Type := let a := before_of kf v in Two_down (bf_F a) (bf_0 a) (bf_Dn a) (bf_Stood a).
Definition up_ (v : version) : Type := let b := behind_of kf v in Two_up (bh_B b) (bh_Up b) (bh_q b) (bh_p b).
Lemma two_in {A : Type} (l : list A) (x : bool -> A) : l = [x true; x false] \/ l = [x false; x true] -> forall y, In y l <-> exists b, y = x b.
Proof. intros [-> | ->] y; cbn; (split; [intros [<-|[<-|[]]]; eauto|intros ([] & ->); auto]). Qed.
Definition req_ (b : bool) : request := if b then qa else qb.

(** ** HTTP/1.1 *)
Lemma line1_first : exists b, XRun cl2 px (firstn 7 line1) b /\ forall i : bool, nth_error (s_log (snd b)) (if i then 0 else 1) = Some (Took (req_ i)).
Proof.
  assert (R : XRun cl2 px [] jfresh) by constructor. let j := eval cbv in jfresh in change jfresh with j in R.
  next1 (XcStart 0 qa ga 0). next1 (XcWrite ga). next1 (XcStart 1 qb gb (len ga)). next1 (XcWrite gb). next1 (XsArrive (ga ++ gb)). next1 (XsTake 0 (Took qa) 0 (len ga) Reading false). next1 (XsTake 1 (Took qb) (len ga) (len ga + len gb) Reading false).
  match goal with R : XRun _ _ _ ?b |- _ => exists b; split; [exact R|intros []; vm_compute; reflexivity] end.
Qed.
Lemma line1_last : exists b, XRun cl2 px line1 b /\ forall i : bool, nth_error (c_sent (fst b)) (if i then 0 else 1) = Some (req_ i).
Proof.
  assert (R : XRun cl2 px [] jfresh) by constructor. let j := eval cbv in jfresh in change jfresh with j in R.
  next1 (XcStart 0 qa ga 0). next1 (XcWrite ga). next1 (XcStart 1 qb gb (len ga)). next1 (XcWrite gb). next1 (XsArrive (ga ++ gb)). next1 (XsTake 0 (Took qa) 0 (len ga) Reading false). next1 (XsTake 1 (Took qb) (len ga) (len ga + len gb) Reading false).
  next1 (XsAnswer 0 [x0] false). next1 (XsWrite ok3). next1 (XsAnswer 1 [x1] false). next1 (XsWrite ok3). next1 (XcArrive ok3). next1 (XcRead 0 ok3_r 0 (len ok3) true MSend). next1 (XcArrive ok3). next1 (XcRead 1 ok3_r (len ok3) (len ok3 + len ok3) true MSend).
  match goal with R : XRun _ _ _ ?b |- _ => exists b; split; [exact R|intros []; vm_compute; reflexivity] end.
Qed.
Lemma frun_of l b : XRun cl2 px l b -> FRun (h1_front cl2 px) jfresh l b.
Proof. induction 1 as [|l b e b' _ IH S]; [constructor|exact (FR_step _ _ _ _ _ _ IH S)]. Qed.
Lemma bconn_of l b : XRun cl2 px l b -> BConn (h1_back cl2 px) l b.
Proof. induction 1 as [|l b e b' _ IH S]; [constructor|exact (BC_step (h1_back cl2 px) _ _ _ _ IH S)]. Qed.
Lemma line1_bound : Sample (Facts1 cl2 px line1) q1 m1.
Proof.
  apply (sample1_bound _ _ _ _ _ _ (solid_std px)); [|vm_compute; reflexivity|exact sample1]. destruct line1_run as (b & R). exists b. apply run_std. exact R.
Qed.
Lemma idle1_bound : Core (Facts1 cl2 px []).
Proof. refine (settled_core _ _ _ (solid_std px) _ _ (QARead.Run_here _ _ _) _ idle1). vm_compute. reflexivity. Qed.
Definition down1 : down_ Http1.
Proof.
  refine (Build_Two_down (h1_front cl2 px) _ _ _ (firstn 7 line1) (skipn 7 line1) (fun b => if b then 0 else 1) (fun b => HFXProxy.Whole (req_ b)) (fun b => if b then x0 else x1) q1 m1 _ _ _ _ _ _ _ _).
  - rewrite firstn_skipn. destruct line1_run as (b & R). exists b. exact (frun_of _ _ R).
  - intros d R b. apply frun_h1 in R. destruct line1_first as (d' & R' & L). apply run_std in R'. rewrite (run_det _ _ _ _ _ _ R R'). exact (L b).
  - vm_compute. reflexivity.
  - apply two_in. left. vm_compute. reflexivity.
  - intros []; reflexivity.
  - discriminate.
  - intros b m. rewrite firstn_skipn. split; [intros (-> & _); now destruct b|]. intros ->. split; [now destruct b|]. destruct b; vm_compute; lia.
  - rewrite firstn_skipn. exact line1_bound.
Defined.
Definition up1 : up_ Http1.
Proof.
  refine (Build_Two_up (h1_back cl2 px) _ _ _ line1 (fun b => if b then mkQinst 0 qa ga 0 else mkQinst 1 qb gb (len ga)) (fun b => Rsp1 (if b then 0 else 1) (if b then 0 else len ok3) (req_ b) (HFXProxy.Read (if b then 0 else 1) ok3_r)) (fun a => qi_at a =? 0) q1 m1 _ _ _ _ _ _ _).
  - destruct line1_last as (b & R & L). exists b. split; [exact (bconn_of _ _ R)|]. intros i. split; [exact (L i)|]. destruct i; eexists _, _; vm_compute; reflexivity.
  - cbn [behind_of bh_B kf cf_client cf_server]. rewrite asks_h1. apply two_in. left. vm_compute. reflexivity.
  - intros []; vm_compute; reflexivity.
  - intros []; reflexivity.
  - intros []; reflexivity.
  - exact line1_bound.
  - exact idle1_bound.
Defined.

(** ** HTTP/2 *)
Definition reps2 : list act := pass_ Server 0 (head_ 3 4 ok_) ++ pass_ Server 0 (head_ 1 4 ok_) ++ pass_ Server 0 (data_ 1 1 (B "abc")) ++ pass_ Server 0 (data_ 3 1 (B "abc")).
Definition es2 : list wev := match drive (ends_in two_asks) reps2 with Some (es, _) => es | None => [] end.
Definition wl2 : wst := match drive (ends_in two_asks) reps2 with Some (_, s) => s | None => wst0 end.
Lemma halves2 : told two_asks ++ es2 = conn2_. Proof. vm_compute. reflexivity. Qed.
Definition l21 : list hev := map HConn (told two_asks).
Definition l22 : list hev := [HGive 3 0 ans; HGive 1 0 ans] ++ map HConn es2.
Lemma conn_all l : conn_of (map HConn l) = l.
Proof. unfold conn_of. induction l as [|e l IH]; [reflexivity|]. cbn. now f_equal. Qed.
Lemma conn_app a b : conn_of (a ++ b) = conn_of a ++ conn_of b. Proof. apply flat_map_app. Qed.
Lemma conn_two : conn_of (l21 ++ l22) = conn2_.
Proof. unfold l21, l22. rewrite !conn_app, !conn_all. exact halves2. Qed.
Definition free2 : program (h2_front lim top) := mkProgram (h2_front lim top) (fun _ _ => True) (fun _ => True) (fun _ _ => True) (fun _ _ => True) (fun _ => True).
Lemma down_only (F : front) l : down_ev (map (@PDown F) l) = l.
Proof. unfold down_ev. induction l as [|e l IH]; [reflexivity|]. cbn. now f_equal. Qed.
Lemma run2 : exists d, FRun (h2_front lim top) hst0 (l21 ++ l22) d.
Proof.
  pose proof (PR_here (h2_front lim top) free2 cx origin2 hst0) as R.
  assert (D : drive wst0 two_asks = Some (told two_asks, ends_in two_asks)).
  { assert (G : goes two_asks = true) by (vm_compute; reflexivity). unfold told, ends_in, goes in *. destruct (drive wst0 two_asks) as [[? ?]|]; [reflexivity|discriminate G]. }
  apply (acts_down _ _ _ _ _ _ _ _ _ _ _ R) in D; [|intros i; apply nothing_said; vm_compute; reflexivity]. clear R. cbn [app] in D.
  pose proof (PR_step _ _ _ _ _ _ _ _ _ D (PS_give (h2_front lim top) free2 cx origin2 _ _ _ _ _ [HFXProxy.Own] (HS_give lim top _ _ [] 3 ans) ltac:(discriminate) ltac:(repeat constructor))) as R1.
  pose proof (PR_step _ _ _ _ _ _ _ _ _ R1 (PS_give (h2_front lim top) free2 cx origin2 _ _ _ _ _ [HFXProxy.Own] (HS_give lim top _ _ [((3, 0), ans)] 1 ans) ltac:(discriminate) ltac:(repeat constructor))) as R2. clear D R1.
  assert (E : drive (ends_in two_asks) reps2 = Some (es2, wl2)).
  { assert (G : match drive (ends_in two_asks) reps2 with Some _ => true | None => false end = true) by (vm_compute; reflexivity). unfold es2, wl2. destruct (drive _ reps2) as [[? ?]|]; [reflexivity|discriminate G]. }
  apply (acts_down _ _ _ _ _ _ _ _ _ _ _ R2) in E.
  - eexists. apply down_proj in E. match type of E with FRun _ _ ?l _ => replace (l21 ++ l22) with l; [exact E|] end. unfold down_ev, l21, l22. rewrite !flat_map_app. cbn [flat_map ev_down app]. rewrite <- !app_assoc. cbn [app].
    assert (Z : forall l : list wev, flat_map (@ev_down (h2_front lim top)) (map (fun e => @PDown (h2_front lim top) (HConn e)) l) = map HConn l) by (clear; induction l as [|e l IH]; [reflexivity|]; cbn; now f_equal). rewrite !Z. reflexivity.
  - rewrite halves2. intros [|[|[|[|i]]]].
    + exists [], []. split; [vm_compute; reflexivity|constructor].
    + exists [], [[HFH2Frames.Head false [(B ":status", B "200")]; HFH2Frames.Chunk true (B "abc")]]. split; [vm_compute; reflexivity|]. constructor; [exact ans_renders|constructor].
    + exists [], []. split; [vm_compute; reflexivity|constructor].
    + exists [], [[HFH2Frames.Head false [(B ":status", B "200")]; HFH2Frames.Chunk true (B "abc")]]. split; [vm_compute; reflexivity|]. constructor; [exact ans_renders|constructor].
    + exists [], []. split; [vm_compute; reflexivity|constructor].
Qed.
Lemma stood2_on b m : Stood2_ (l21 ++ l22) ((str2 b, 0), ans) m <-> m = m2 b.
Proof.
  unfold Stood2_. rewrite conn_two. split; [intros (f & z & la & h & E & ->); destruct b; vm_compute in E; injection E as <- _ _ _; reflexivity|]. intros ->. destruct b; (do 4 eexists; split; [vm_compute; reflexivity|reflexivity]).
Qed.
Lemma dn2_on : Sample (Dn2_ (l21 ++ l22)) q2 m2. Proof. unfold Dn2_. rewrite conn_two. exact sample2. Qed.
Definition down2 : down_ Http2.
Proof.
  refine (Build_Two_down (h2_front lim top) _ _ _ l21 l22 str2 (fun b => HWhole (fields2 (req_ b)) [] []) (fun b => ((str2 b, 0), ans)) q2 m2 _ _ _ _ _ _ _ _).
  - exact run2.
  - intros d R b. destruct (front_wire _ _ _ _ R) as (A & _). cbn [before_of bf_F f_shows h2_front Shows]. rewrite A. unfold l21. rewrite conn_all. destruct b; eexists _, _; (split; [vm_compute; reflexivity|]); (split; [vm_compute; reflexivity|]); (split; [vm_compute; reflexivity|]); apply whole_last; vm_compute; reflexivity.
  - vm_compute. reflexivity.
  - apply two_in. right. vm_compute. reflexivity.
  - intros []; reflexivity.
  - discriminate.
  - exact stood2_on.
  - exact dn2_on.
Defined.
Lemma bconn2_of l s : WRun lim top l s -> BConn (h2_back lim top) l s.
Proof. induction 1 as [|l s e s' _ IH S]; [constructor|exact (BC_step (h2_back lim top) _ _ _ _ IH S)]. Qed.
Definition kept_ : seen := Seen (fst (fst ans)) (B "abc") [] true.
Definition up2 : up_ Http2.
Proof.
  refine (Build_Two_up (h2_back lim top) _ _ _ conn2_ (fun b => Request2 (str2 b) (Some (fields2 (req_ b)))) (fun b => Response2 (str2 b) 0 kept_) (fun a => q2_stream a =? 1) q2 m2 _ _ _ _ _ _ _).
  - exists (ends_in acts2). split; [exact (bconn2_of _ _ conn2_run)|]. intros b. cbn [behind_of bh_B b_shows h2_back]. unfold shows2, Sees. cbn [p2_stream p2_start p2_seen].
    destruct b; (eexists; split; [vm_compute; reflexivity|]); eexists _, _; (split; [vm_compute; reflexivity|]); (split; [vm_compute; reflexivity|]); (split; [vm_compute; reflexivity|]); (split; [intros _; apply whole_last; vm_compute; reflexivity|reflexivity]).
  - apply two_in. left. vm_compute. reflexivity.
  - intros []; reflexivity.
  - intros []; reflexivity.
  - intros []; reflexivity.
  - exact sample2.
  - exact idle2.
Defined.

(** ** HTTP/3 *)
Definition l31 : list hev3 := map QConn TRVia3Ex.asks3.
Definition l32 : list hev3 := [QGive 4 0 ans; QGive 0 0 ans] ++ map QConn replies3.
Lemma cevs_all l : cevs_of (map QConn l) = l.
Proof. unfold cevs_of. induction l as [|e l IH]; [reflexivity|]. cbn. now f_equal. Qed.
Lemma conn_three : cevs_of (l31 ++ l32) = conn3_.
Proof. unfold l31, l32. rewrite !cevs_app, !cevs_all. reflexivity. Qed.
Lemma run3 : exists d, FRun h3_front hst30 (l31 ++ l32) d.
Proof.
  destruct (both3_run 0 Nat.lt_0_2) as (s & R). apply down_proj in R. eexists. match type of R with FRun _ _ ?l _ => replace (l31 ++ l32) with l; [exact R|] end. unfold both3, down_ev, l31, l32. rewrite !flat_map_app.
  assert (Z : forall l : list cev, flat_map (@ev_down h3_front) (downs3 l) = map QConn l) by (clear; induction l as [|e l IH]; [reflexivity|]; cbn; now f_equal). rewrite !Z. rewrite <- !app_assoc. reflexivity.
Qed.
Lemma stood3_on b m : Stood3_ (l31 ++ l32) ((str3 b, 0), ans) m <-> m = m3 b.
Proof.
  unfold Stood3_. rewrite conn_three. split; [intros (_ & f & z & la & h & E & ->); destruct b; vm_compute in E; injection E as <- _ _ _; reflexivity|]. intros ->. split; [exact (str3_req b)|]. destruct b; (do 4 eexists; split; [vm_compute; reflexivity|reflexivity]).
Qed.
Lemma dn3_on : Sample (Dn3_ (l31 ++ l32)) q3 m3. Proof. unfold Dn3_. rewrite conn_three. exact sample3. Qed.
Definition down3 : down_ Http3.
Proof.
  refine (Build_Two_down h3_front _ _ _ l31 l32 str3 (fun b => QWhole (fields2 (req_ b)) [] []) (fun b => ((str3 b, 0), ans)) q3 m3 _ _ _ _ _ _ _ _).
  - exact run3.
  - intros d R b. destruct (front3_wire _ _ R) as (A & _). cbn [before_of bf_F f_shows h3_front Shows3]. unfold Shows3. rewrite A. unfold l31. rewrite cevs_all. split; [exact (str3_req b)|]. exists (written HFH3Control.AtClient (str3 b) (xs TRVia3Ex.asks3)). destruct b; (split;
      [intros [|j] fs E0; [vm_compute in E0; injection E0 as <-|destruct j; discriminate E0]; eexists _, _; split; [vm_compute; repeat (try (left; reflexivity); right)|vm_compute; reflexivity]|];
      split; [vm_compute; repeat (try (left; reflexivity); right)|]; exists [], []; split; [vm_compute; reflexivity|]; split; [reflexivity|left; split; reflexivity]).
  - vm_compute. reflexivity.
  - apply two_in. right. vm_compute. reflexivity.
  - intros []; reflexivity.
  - discriminate.
  - exact stood3_on.
  - exact dn3_on.
Defined.
Lemma bconn3_of l s : HFXH3Free.XRun l s -> BConn h3_back l s.
Proof. induction 1 as [|l s e s' _ IH S]; [constructor|exact (BC_step h3_back _ _ _ _ IH S)]. Qed.
(** Upstream, the end of a stream is not an event of its own. *)
Theorem sample3_up : Sample (Up3_ (xs conn3_)) q3 m3.
Proof.
  unfold Up3_. destruct (xrun_c _ _ (crun_x _ _ conn3_run)) as [C X]. apply sample3_of; [refine (conn3_core _ _ C _ _ _); [rewrite X; exact both3_sound|apply promptb_right; vm_compute; reflexivity|apply in_turn; vm_compute; reflexivity]|apply in_turn; vm_compute; reflexivity|]. two3.
Qed.
Definition up3 : up_ Http3.
Proof.
  refine (Build_Two_up h3_back _ _ _ (xs conn3_) (fun b => Request2 (str3 b) (Some (fields2 (req_ b)))) (fun b => Response2 (str3 b) 0 kept_) (fun a => q2_stream a =? 0) q3 m3 _ _ _ _ _ _ _).
  - exists (state_ conn3_). split; [exact (bconn3_of _ _ (crun_x _ _ conn3_run))|]. intros b. cbn [behind_of bh_B b_shows h3_back]. unfold shows3, Shown3. cbn [p2_stream p2_start p2_seen]. split; [now destruct b|]. exists (written HFH3Control.AtServer (str3 b) (xs conn3_)), true.
    split; [intros j fs E0; exists (sec_ (str3 b) blk_ok), None; destruct j as [|[|j]]; destruct b; vm_compute in E0; try discriminate E0; try (destruct j; discriminate E0); injection E0 as <-; (split; [vm_compute; repeat (try (left; reflexivity); right)|vm_compute; reflexivity])|].
    split; [intros _; destruct b; split; vm_compute; reflexivity|]. destruct b; vm_compute; left; reflexivity.
  - apply two_in. left. vm_compute. reflexivity.
  - intros []; reflexivity.
  - intros []; reflexivity.
  - intros []; reflexivity.
  - exact sample3_up.
  - exact idle3.
Defined.

(** ** The nine *)
Definition down_two (v : version) : down_ v := match v with Http1 => down1 | Http2 => down2 | Http3 => down3 end.
Definition up_two (v : version) : up_ v := match v with Http1 => up1 | Http2 => up2 | Http3 => up3 end.
Section Nine.
Variables vd vu : version.
Local Abbreviation a := (before_of kf vd).
Local Abbreviation b := (behind_of kf vu).
Definition any_ : plan (bf_F a) (bh_B b) := any_plan (bf_F a) (bh_B b).
Definition story_ (pick : bool -> bool) : list (bev (bf_F a) (bh_B b)) := played _ _ _ _ _ _ _ _ (down_two vd) (up_two vu) pick.
Theorem nine_played pick : (exists s, BRun any_ (bf_0 a) (story_ pick) s) /\ ((forall i, pick i = i) -> in_step_b a b (story_ pick) /\ Core (whole_ a b (story_ pick))) /\ (forall i, pick i <> i -> ~ Core (whole_ a b (story_ pick))).
Proof.
  destruct (played_run _ _ _ _ _ _ _ _ (down_two vd) (up_two vu) pick) as (s & R). split; [exists s; exact R|]. split.
  - intros Pk. assert (I : in_step_b a b (story_ pick)) by exact (played_right _ _ _ _ _ _ _ _ (down_two vd) (up_two vu) pick Pk). split; [exact I|]. exact (proj1 (proj1 (pairs_is a b any_ _ s R) I)).
  - intros i N. exact (played_wrong _ _ _ _ _ _ _ _ (down_two vd) (up_two vu) pick _ _ _ (bf_ok a) (bh_ok b) i N).
Qed.
Theorem nine_blind : exists t t', (exists s, BRun any_ (bf_0 a) t s) /\ (exists s, BRun any_ (bf_0 a) t' s) /\ downs_b t = downs_b t' /\ (forall c, ups_b c t = ups_b c t') /\ in_step_b a b t /\ ~ Core (whole_ a b t').
Proof.
  exists (story_ (fun i => i)), (story_ negb). destruct (nine_played (fun i => i)) as (R & Ok & _). destruct (nine_played negb) as (R' & _ & No). split; [exact R|]. split; [exact R'|].
  destruct (played_same _ _ _ _ _ _ _ _ (down_two vd) (up_two vu) (fun i => i) negb) as [A C]. split; [exact A|]. split; [exact C|]. split; [exact (proj1 (Ok (fun _ => eq_refl)))|exact (No true ltac:(discriminate))].
Qed.
End Nine.
