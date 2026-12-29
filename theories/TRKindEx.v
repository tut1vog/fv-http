(** * SD-2.0-X: what the core says beyond a desync, and what it misses

    HTTP/1.1 on both sides of the intermediary.

    - [one_real], [one_back]: [TRDesyncVia] for these: whatever the
      intermediary does, without a desync all but [k_kind] holds; and where
      the core holds there is no desync but one by [Astray].
    - [revised_exact]: with [k_kind] left out, and with the condition that
      what is given as an answer is not made of a response to nothing,
      what is asked holds exactly where there is no desync.
    - [turned]: the origin's interim response is taken in hand, and a final
      one is given for it.  [turned_kind]: the core is broken, by [k_kind];
      and there is no desync: each end reads what was sent, each request
      gets a response made for it, and both exchanges are over at both ends.
    - [idle_astray]: the origin's response to nothing (a 408 when idle) is
      in hand as the answer to a request that is on its way, and is given
      for it ([TRLinkedEx.idler]).  The core holds; there is a desync. *)
From Stdlib Require Import String List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFFlowEx HFExpectConnEx HFInterleave HFInterleaveEx HFXRun HFXInst HFXProxy HFXHops HFXLink HFXPairEx HFXBack HFXBackH1 QARead QAKeep QAPair QABound TREnds TRBook TRSafe TRCommon TRHop TRStand TROrigin TRActual TRSurplusEx TRNumber TRCheck TRCross TRTalk TRNineEx TRBack TRBackKinds TRWholeEx TRActualEx TRLinkedEx TRDesync TRDesyncVia.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** HTTP/1.1 on both sides *)
Section One.
Variables (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Local Abbreviation F := (h1_front cd sd).
Local Abbreviation B := (h1_back cu su).
Variable G : plan F B.
Definition deeds11 (t : list (bev F B)) := Deeds (Asked1_ cd sd (downs_b t)) (SentB F B req_at1 t) (GivenB F B Stood1_ rsp_at1 t) (deeds1 (downs_b t)) (fun c => deeds1 (ups_b c t)).
Definition core11 (t : list (bev F B)) := Core (AllB F B Wire Stood1_ (Asked1_ cd sd) Wire req_at1 rsp_at1 t).
Definition kinds11 (t : list (bev F B)) := Finals (Wire (downs_b t)) (fun c => Wire (ups_b c t)) (GivenB F B Stood1_ rsp_at1 t).
Definition astray11 (t : list (bev F B)) := Astray (Asked1_ cd sd (downs_b t)) (GivenB F B Stood1_ rsp_at1 t) (fun c => deeds1 (ups_b c t)).
(** Each response that was given to a request is one to a request on that connection. *)
Definition labelled11 (t : list (bev F B)) := forall m i s a, GivenB F B Stood1_ rsp_at1 t m i s -> Asked1_ cd sd (downs_b t) i a -> exists q, Wire (downs_b t) (Answers m q).
Lemma inner1 t d : deeds1 t d -> inner d.
Proof. intros []; exact I. Qed.
Lemma answers_made t p q : Wire t (Answers p q) <-> deeds1 t (Made_at p q).
Proof.
  split.
  - intros A. apply wire_answers in A as (g & l & w & a & n & I & L & -> & ->). exact (H_made _ g l w a n I L).
  - intros M. inversion M; subst. eapply W_for; eassumption.
Qed.
Lemma run_ups t s c : BRun G jfresh t s -> exists b, QARead.Run (std su) cu su (ups_b c t) b.
Proof. intros R. destruct (up_part_all _ _ _ _ _ _ c R) as (b & U). exists b. apply run_std. exact (conn_h1 _ _ _ _ U). Qed.
Lemma run_downs t s : BRun G jfresh t s -> exists b, QARead.Run (std sd) cd sd (downs_b t) b.
Proof. intros R. pose proof (down_part _ _ _ _ _ _ R) as D. eexists. exact (frun_h1 _ _ _ _ D). Qed.
Theorem one_real t s : BRun G jfresh t s -> ~ Desync (deeds11 t) -> kinds11 t -> core11 t.
Proof.
  intros R No K. destruct (run_downs _ _ R) as (bd & Rd). refine (whole_kind _ _ _ _ _ (run_down F B G jfresh Wire Stood1_ (Asked1_ cd sd) req1 req_at1 rsp_at1 (down1_ok cd sd) _ _ R) (run_up F B G jfresh Wire req_at1 req1 (up1_ok cu su) _ _ R) (run_held F B G jfresh Wire Stood1_ (Asked1_ cd sd) req1 req_at1 (down1_ok cd sd) _ _ R) _ _ (inner1 _) (fun c => inner1 _) _ _ _ No K).
  - exact (no_desync_core _ _ _ (solid_std sd) _ _ Rd).
  - intros c. destruct (run_ups _ _ c R) as (bu & Ru). exact (no_desync_core _ _ _ (solid_std su) _ _ Ru).
  - intros c p q A. left. now apply answers_made.
Qed.
Theorem one_back t s : BRun G jfresh t s -> Core (Wire (downs_b t)) -> (forall c, Core (Wire (ups_b c t))) -> Due_not_else (Wire (downs_b t)) (fun c => Wire (ups_b c t)) (SentB F B req_at1 t) (GivenB F B Stood1_ rsp_at1 t) ->
  labelled11 t -> ~ astray11 t -> ~ Desync (deeds11 t).
Proof.
  intros R Cd Cu Du La Na. destruct (run_downs _ _ R) as (bd & Rd). refine (whole_back _ _ _ _ _ (run_down F B G jfresh Wire Stood1_ (Asked1_ cd sd) req1 req_at1 rsp_at1 (down1_ok cd sd) _ _ R) _ _ (inner1 _) (fun c => inner1 _) _ _ _ _ Cd Cu Du Na).
  - exact (desync_out _ _ _ (solid_std sd) _ _ Rd).
  - intros c. destruct (run_ups _ _ c R) as (bu & Ru). exact (desync_out _ _ _ (solid_std su) _ _ Ru).
  - intros c p q M. now apply answers_made.
  - exact La.
Qed.
(** The core without [k_kind], and with one condition more: what is given
    as an answer is not made of a response to nothing. *)
Definition rooted11 (t : list (bev F B)) := forall m i c p a, GivenB F B Stood1_ rsp_at1 t m i (Some (c, p)) -> Asked1_ cd sd (downs_b t) i a -> ~ Wire (ups_b c t) (Stray p).
Definition revised11 (t : list (bev F B)) := Core (Wire (downs_b t)) /\ (forall c, Core (Wire (ups_b c t))) /\ Due_not_else (Wire (downs_b t)) (fun c => Wire (ups_b c t)) (SentB F B req_at1 t) (GivenB F B Stood1_ rsp_at1 t) /\ rooted11 t.
Lemma stray_unasked t p : Wire t (Stray p) <-> deeds1 t (Made_unasked p).
Proof.
  split.
  - intros A. apply wire_stray in A as (g & l & w & I & L & ->). exact (H_unasked _ g l w I L).
  - intros M. inversion M; subst. eapply W_none; eassumption.
Qed.
Lemma rooted_astray t : rooted11 t <-> ~ astray11 t.
Proof.
  split.
  - intros Ro (m & i & c & p & a & Gi & A & M). apply (Ro _ _ _ _ _ Gi A). now apply stray_unasked.
  - intros N m i c p a Gi A S. apply N. exists m, i, c, p, a. split; [exact Gi|]. split; [exact A|]. now apply stray_unasked.
Qed.
Theorem revised_exact t s : BRun G jfresh t s -> labelled11 t -> (revised11 t <-> ~ Desync (deeds11 t)).
Proof.
  intros R La. split.
  - intros (Cd & Cu & Du & Ro). exact (one_back _ _ R Cd Cu Du La (proj1 (rooted_astray t) Ro)).
  - intros No. destruct (run_downs _ _ R) as (bd & Rd). enough (X : Core (Wire (downs_b t)) /\ (forall c, Core (Wire (ups_b c t))) /\ Due_not_else (Wire (downs_b t)) (fun c => Wire (ups_b c t)) (SentB F B req_at1 t) (GivenB F B Stood1_ rsp_at1 t)).
    { destruct X as (X1 & X2 & X3). split; [exact X1|]. split; [exact X2|]. split; [exact X3|]. apply rooted_astray. intros A. exact (No (astray_real _ _ _ _ _ A)). }
    refine (whole_real _ _ _ _ _ (run_down F B G jfresh Wire Stood1_ (Asked1_ cd sd) req1 req_at1 rsp_at1 (down1_ok cd sd) _ _ R) (run_held F B G jfresh Wire Stood1_ (Asked1_ cd sd) req1 req_at1 (down1_ok cd sd) _ _ R) _ _ (inner1 _) (fun c => inner1 _) _ _ _ No).
    + exact (no_desync_core _ _ _ (solid_std sd) _ _ Rd).
    + intros c. destruct (run_ups _ _ c R) as (bu & Ru). exact (no_desync_core _ _ _ (solid_std su) _ _ Ru).
    + intros c p q A. left. now apply answers_made.
Qed.
Lemma core_kinds t : core11 t -> kinds11 t.
Proof. exact (core_finals _ _ _ _ _). Qed.
End One.

(** ** Two more steps of a connection *)
Lemma x_answer_two c d k s q r u r' u' : s_write s = WOpen -> s_left s = [] -> s_pre s = [] -> s_due s = false -> k_persist d = true -> nth_error (s_log s) (s_done s) = Some (Took q) ->
  RspOctets rstrict (req_method q) u r CKeep -> interim (rsp_status r) = true -> says_close (rsp_fields r) = false ->
  RspOctets rstrict (req_method q) u' r' CKeep -> interim (rsp_status r') = false -> rsp_status r' <> 101 -> Begins (s_all s) (c_out k) ->
  let e := XsAnswer (s_done s) [mkRinst (s_done s) 0 r u (length (s_out s)); mkRinst (s_done s) 1 r' u' (length (s_out s) + length u)] false in XStep c d (k, s) e (xapply e (k, s)).
Proof.
  intros W L P Du Pe N U I0 S0 U' F N1 Bg e. split; [|split; [reflexivity|]].
  - split; [|split; [exact Bg|exact (fin_same _ _ _ _)]]. cbn. rewrite P. cbn. rewrite app_nil_r. split; [exact W|]. split; [exact L|]. exists (Took q), CKeep. split; [exact N|].
    split; [exists false; exact (W_interim _ _ _ _ _ _ _ _ _ U I0 S0 (W_final _ _ _ _ _ U' F (fun X => False_ind _ (N1 X))))|]. split; [discriminate|]. split; [discriminate|]. split; [rewrite Du; discriminate|].
    split; [intros _ X; discriminate X|]. split; [unfold SaysAlways; rewrite Pe; discriminate|discriminate].
  - cbn. unfold HFXRun.Answers. rewrite P. split; [exact L|]. split; [reflexivity|]. split; [reflexivity|]. exists (Took q). split; [exact N|]. exact (Cut_cons _ _ _ _ _ _ U (Cut_cons _ _ _ _ _ _ U' (Cut_nil _))).
Qed.
Lemma x_read_hint c d k s q os r u z : reads k -> c_wait k = q :: os -> c_in k = u ++ z -> u <> [] -> length (c_in k) <= length (c_all k) -> is_final q r = false -> says_close (rsp_fields r) = false ->
  (forall z, ClientSays (c_role c) (c_end k) (req_method q) (u ++ z) (CRead r z CKeep)) -> Begins (c_all k) (s_out s) ->
  let e := XcRead (c_owner k) r (kpos k) (kpos k + length u) false (c_mode k) in XStep c d (k, s) e (xapply e (k, s)).
Proof.
  intros Rd W I Nu L F Sc Cs Bg e. assert (E : skipn (kpos k + length u - kpos k) (c_in k) = z) by (rewrite I; replace (kpos k + length u - kpos k) with (length u) by lia; rewrite skipn_app, skipn_all, Nat.sub_diag; reflexivity).
  split; [|split; [reflexivity|]].
  - split; [|split; [exact Bg|exact (fin_same _ _ _ _)]]. cbn. split; [exact Rd|]. exists q, os, CKeep. rewrite E, I, F, Sc. auto.
  - cbn. split; [reflexivity|]. split; [reflexivity|]. split; [|eauto]. unfold kpos. rewrite I, length_app in *. destruct u; [congruence|cbn [length] in *; lia].
Qed.

(** ** A final response made of an interim one *)
Local Abbreviation F := (h1_front cl2 px).
Definition hint : bytes := lines [B "HTTP/1.1 103 Early Hints"; []].
Definition hint_r : response := mkResponse (1, 1) 103 (B "Early Hints") [] [] [].
Lemma hint_text : RspOctets rstrict (B "GET") hint hint_r CKeep. Proof. apply text_whole; vm_compute; reflexivity. Qed.
Lemma hint_reads ro z : ClientSays ro EOpen (B "GET") (hint ++ z) (CRead hint_r z CKeep).
Proof. apply CS_read. exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (hint_text false) z)). Qed.
Definition h0 := mkRinst 0 0 hint_r hint 0. Definition y1 := mkRinst 0 1 ok3_r ok3 (len hint).
Definition hd_h := mkHand 0 0 0 qa (HFXProxy.Read 0 hint_r).
(** It may give any response for any. *)
Definition loose : program F := mkProgram F (fun v q => v = HFXProxy.Whole q) (fun _ => False) (fun _ _ => True) (fun _ _ => False) (fun _ => False).
Definition turned : list (pev F) :=
  [@PDown F (XcStart 0 qa ga 0); @PDown F (XcWrite ga); @PDown F (XsArrive ga); @PDown F (XsTake 0 (Took qa) 0 (len ga) Reading false); @PHold F 0 (HFXProxy.Whole qa); @POpen F;
   @PSend F 0 (XcStart 0 qa ga 0) (Some 0); @PUp F 0 (XcWrite ga); @PUp F 0 (XsArrive ga); @PUp F 0 (XsTake 0 (Took qa) 0 (len ga) Reading false); @PUp F 0 (XsAnswer 0 [h0; y1] false); @PUp F 0 (XsWrite (hint ++ ok3)); @PUp F 0 (XcArrive (hint ++ ok3));
   @PUp F 0 (XcRead 0 hint_r 0 (len hint) false MSend); @PUp F 0 (XcRead 0 ok3_r (len hint) (len hint + len ok3) true MSend);
   @PPick F hd_h; @PGive F (XsAnswer 0 [x0] false) [OfHand 0]; @PDown F (XsWrite ok3); @PDown F (XcArrive ok3); @PDown F (XcRead 0 ok3_r 0 (len ok3) true MSend)].
Ltac text_read r ::= match r with ok3_r => constr:(ok3) end.
Ltac yes ::= first [reflexivity | discriminate | left; reflexivity | exact fine_a | exact HFXPairEx.ok3_text | intros z; exact (HFXPairEx.ok3_reads _ z)
  | apply persists_iff; split; [reflexivity|left; vm_compute; lia] | apply begins_firstn'; vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; lia | intros _; reflexivity | intros X; discriminate X].
Ltac upt e tac := match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => match u with ?b0 :: ?m => let X := fresh "X" in let b' := eval vm_compute in (xapply e b0) in assert (X : XStep cx origin2 b0 e b'); [tac|
    let R' := fresh "R" in pose proof (PR_step F G c d jfresh _ _ _ _ R (PS_up F G c d t b [] b0 e b' m X eq_refl)) as R'; clear R X; cbn [app List.length] in R'] end end.
Theorem turned_run : exists s, PRun loose cx origin2 jfresh turned s.
Proof.
  let j := eval cbv in jfresh in assert (R : PRun loose cx origin2 jfresh [] (mkPst (F := F) j [])) by exact (PR_here F loose cx origin2 jfresh).
  down (XcStart 0 qa ga 0). down (XcWrite ga). down (XsArrive ga). down (XsTake 0 (Took qa) 0 (len ga) Reading false). hold 0 (HFXProxy.Whole qa). openst.
  sendst constr:(0) (XcStart 0 qa ga 0) (mkQinst 0 qa ga 0) (Some 0).
  upst constr:(0) (XcWrite ga). upst constr:(0) (XsArrive ga). upst constr:(0) (XsTake 0 (Took qa) 0 (len ga) Reading false).
  upt (XsAnswer 0 [h0; y1] false) ltac:(idtac; match goal with |- XStep ?c ?d (?k, ?s) _ _ => refine (x_answer_two c d k s qa hint_r hint ok3_r ok3 _ _ _ _ _ _ _ _ _ _ _ _ _); first [exact hint_text|yes] end).
  upst constr:(0) (XsWrite (hint ++ ok3)). upst constr:(0) (XcArrive (hint ++ ok3)).
  upt (XcRead 0 hint_r 0 (len hint) false MSend) ltac:(idtac; match goal with |- XStep ?c ?d (?k, ?s) _ _ => refine (x_read_hint c d k s qa _ hint_r hint ok3 _ _ _ _ _ _ _ _ _); first [intros z; exact (hint_reads _ z)|yes] end).
  upst constr:(0) (XcRead 0 ok3_r (len hint) (len hint + len ok3) true MSend).
  match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => assert (R' : PRun G c d jfresh (t ++ [@PPick F hd_h]) (mkPst (F := F) b u)) by (refine (PR_step F G c d jfresh _ _ _ _ R (PS_pick F G c d t b u hd_h _));
    eexists _, _; split; [reflexivity|]; split; [reflexivity|]; exists (len hint), false; vm_compute; reflexivity); clear R end.
  give (XsAnswer 0 [x0] false) [OfHand 0].
  { constructor; [|constructor]. exists hd_h. split; [vm_compute; reflexivity|exact I]. }
  down (XsWrite ok3). down (XcArrive ok3). down (XcRead 0 ok3_r 0 (len ok3) true MSend). match goal with R : PRun _ _ _ _ _ ?s |- _ => exists s; exact R end.
Qed.

Local Abbreviation tb := (map (ev1 cx origin2 F) turned).
Lemma turned_down : down_ev turned = [XcStart 0 qa ga 0; XcWrite ga; XsArrive ga; XsTake 0 (Took qa) 0 (len ga) Reading false; XsAnswer 0 [x0] false; XsWrite ok3; XcArrive ok3; XcRead 0 ok3_r 0 (len ok3) true MSend].
Proof. reflexivity. Qed.
(** Whatever holds of the two connections by computing. *)
Lemma fair_by c d (l : list xev) b : HFXRun.XRun c d l b -> hop_fairb l = true -> Core (Wire l).
Proof.
  intros R H. apply run_std in R. apply (hop_is _ _ _ (solid_std d) _ _ R). unfold hop_fairb in H. rewrite !andb_true_iff in H. destruct H as [[A B] C]. split; [now apply boundaryb_iff|]. split; [now apply hopb_right|]. apply (endsb_right _ C). intros g I. exact (gen_some _ _ _ _ _ _ R I).
Qed.

Lemma down_core : Core (Wire (down_ev turned)).
Proof.
  destruct turned_run as (s & R). pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ (proj2 (qa_pair_std _ _ _ _ _ _ _) R)) as Rd. apply run_std in Rd. apply (fair_by _ _ _ _ Rd). vm_compute. reflexivity.
Qed.
Lemma up_core c : Core (Wire (up_ev c turned)).
Proof.
  destruct turned_run as (s & R). destruct (qa_pair_each _ _ _ _ _ _ _ _ _ c (proj2 (qa_pair_std _ _ _ _ _ _ _) R)) as (b & Ru). apply run_std in Ru. apply (fair_by _ _ _ _ Ru). destruct c as [|c]; vm_compute; reflexivity.
Qed.
Local Opaque turned.
Lemma turned_gives m i src : GivenB F (h1_back cx origin2) Stood1_ rsp_at1 tb m i src -> m = (false, 0) /\ i = 0 /\ src = Some (0, (false, 0)).
Proof. intros (x & s & I & (-> & _) & -> & ->). vm_compute in I. destruct I as [I|[]]. injection I as <- <-. split; [reflexivity|]. split; vm_compute; reflexivity. Qed.
Lemma turned_made p q : Wire (up_ev 0 turned) (Answers p q) -> q = (true, 0).
Proof.
  intros A. apply wire_answers in A as (g & l & w & a & n & I & L & -> & ->). vm_compute in I. destruct I as [I|[I|[]]]; injection I as <- <- <-; vm_compute in L; injection L as <- <-; reflexivity.
Qed.
Theorem turned_kind : (exists s, BRun (plan1 cx origin2 F loose) jfresh tb s) /\ ~ core11 cl2 px cx origin2 tb /\ ~ Desync (deeds11 cl2 px cx origin2 tb) /\
  GivenB F (h1_back cx origin2) Stood1_ rsp_at1 tb (false, 0) 0 (Some (0, (false, 0))) /\
  In (h0, false, false) (gives_ (ups_b 0 tb)) /\ In (x0, true, false) (gives_ (downs_b tb)).
Proof.
  destruct turned_run as (s & R). pose proof (into_b _ _ _ _ _ _ _ R) as Rb. destruct (same_wires _ _ _ _ _ _ _ R) as (W & U).
  assert (Gi : GivenB F (h1_back cx origin2) Stood1_ rsp_at1 tb (false, 0) 0 (Some (0, (false, 0)))) by (exists x0, (OfHand 0); split; [vm_compute; auto|]; split; [split; [reflexivity|vm_compute; lia]|]; split; vm_compute; reflexivity).
  split; [eexists; exact Rb|]. split; [|split; [|split; [exact Gi|split; vm_compute; auto]]].
  - intros C. pose proof (core_kinds _ _ _ _ _ C) as K. unfold kinds11 in K. rewrite W in K.
    assert (X : Wire (down_ev turned) (Says (Claim (Some 0) false 0 (len ok3) Whole true))) by (refine (W_file _ 0 0 (len ok3) true false _); vm_compute; auto).
    assert (Y : Wire (up_ev 0 turned) (Says (Claim (Some 0) false 0 (len hint) Whole false))) by (refine (W_file _ 0 0 (len hint) false false _); vm_compute; auto).
    rewrite <- U in Y. specialize (K _ _ _ _ _ _ Gi X Y eq_refl eq_refl ltac:(vm_compute; lia) ltac:(vm_compute; lia) eq_refl). discriminate K.
  - refine (one_back _ _ _ _ _ _ _ Rb _ _ _ _ _).
    + rewrite W. exact down_core.
    + intros c. rewrite U. exact (up_core c).
    + intros m i c p q o G A (q' & A' & S). apply turned_gives in G as (-> & -> & E). injection E as -> ->. rewrite U in A'. apply turned_made in A' as ->. destruct S as (x & I & _ & _ & O). assert (E : map (fun y => sn_src y) (sends_b tb) = [Some 0]) by (vm_compute; reflexivity). apply (in_map (fun y => sn_src y)) in I. rewrite E in I. destruct I as [I|[]]. rewrite <- I in O. vm_compute in O. now injection O.
    + intros m i src a G _. apply turned_gives in G as (-> & _ & _). exists (true, 0). rewrite W. refine (W_for _ x0 true false 0 (len ga) _ _); vm_compute; auto.
    + intros (m & i & c & p & a & G & _ & M). apply turned_gives in G as (_ & _ & E). injection E as -> ->. rewrite U in M. remember (up_ev 0 turned) as l0 eqn:El. inversion M as [| | | | | | | |g l w I L| | |]. rewrite El in I, L. vm_compute in I. destruct I as [I|[I|[]]]; injection I as <- <- <-; vm_compute in L; discriminate L.
Qed.

(** ** A response to nothing, given as an answer *)
Local Abbreviation ti m := (map (ev1 cx origin_idle F) (idler m)).
Local Opaque idler.
Lemma idler_gives (m : bytes) p i src : GivenB F (h1_back cx origin_idle) Stood1_ rsp_at1 (ti m) p i src -> p = (false, 0) /\ i = 0 /\ src = Some (1, (false, 0)).
Proof. intros (x & s & I & (-> & _) & -> & ->). vm_compute in I. destruct I as [I|[]]. injection I as <- <-. split; [reflexivity|]. split; vm_compute; reflexivity. Qed.
Lemma idler_made (m : bytes) p q : ~ Wire (up_ev 1 (idler m)) (Answers p q).
Proof. intros A. apply wire_answers in A as (g & l & w & a & n & I & L & _). vm_compute in I. destruct I as [I|[]]. injection I as <- <- <-. vm_compute in L. discriminate L. Qed.
Theorem idle_astray : exists m s, BRun (plan1 cx origin_idle F eager) jfresh (ti m) s /\ core11 cl2 px cx origin_idle (ti m) /\ Desync (deeds11 cl2 px cx origin_idle (ti m)) /\ astray11 cl2 px cx origin_idle (ti m).
Proof.
  destruct (HFDuplex.answers_for ([] : bytes)) as (m & Am). exists m. destruct (idler_run m Am) as (s & R). pose proof (into_b _ _ _ _ _ _ _ R) as Rb. eexists. split; [exact Rb|]. destruct (same_wires _ _ _ _ _ _ _ R) as (W & U).
  pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ (proj2 (qa_pair_std _ _ _ _ _ _ _) R)) as Rd. pose proof Rd as Rd'. apply run_std in Rd'.
  assert (As : astray11 cl2 px cx origin_idle (ti m)).
  { exists (false, 0), 0, 1, (false, 0), (true, 0). split; [|split].
    - exists pass_g, (OfHand 0). split; [vm_compute; auto|]. split; [split; [reflexivity|vm_compute; lia]|]. split; vm_compute; reflexivity.
    - rewrite W. eexists _, 0. split; [exact Rd|]. split; [|reflexivity]. refine (stand_label (std px) cl2 px (solid_std px) (stops_std px) _ _ pass_g 0 (len ga) Rd _ _); [vm_compute; auto|vm_compute; reflexivity].
    - rewrite U. refine (H_unasked (up_ev 1 (idler m)) late_g true false _ _); [vm_compute; auto|vm_compute; reflexivity]. }
  split; [|split; [exact (astray_real _ _ _ _ _ As)|exact As]].
  assert (Cu : forall c, Core (Wire (up_ev c (idler m)))).
  { intros c. destruct (qa_pair_each _ _ _ _ _ _ _ _ _ c (proj2 (qa_pair_std _ _ _ _ _ _ _) R)) as (b & Ru). apply run_std in Ru. apply (fair_by _ _ _ _ Ru). destruct c as [|[|c]]; vm_compute; reflexivity. }
  refine (clash_free _ _ _ _ _ (run_down F (h1_back cx origin_idle) (plan1 cx origin_idle F eager) jfresh Wire Stood1_ (Asked1_ cl2 px) req1 req_at1 rsp_at1 (down1_ok cl2 px) _ _ Rb) (run_up F (h1_back cx origin_idle) (plan1 cx origin_idle F eager) jfresh Wire req_at1 req1 (up1_ok cx origin_idle) _ _ Rb) _).
  split; [rewrite W; apply (fair_by _ _ _ _ Rd'); vm_compute; reflexivity|]. split; [|split].
  - intros c. rewrite U. exact (Cu c).
  - intros p i c r q o G _ (q' & A' & _). apply idler_gives in G as (_ & _ & E). injection E as -> ->. rewrite U in A'. destruct (idler_made _ _ _ A').
  - intros p i c r x y G _ Y _ Ey _ Uy _. apply idler_gives in G as (_ & _ & E). injection E as -> ->. rewrite U in Y.
    destruct (qa_pair_each _ _ _ _ _ _ _ _ _ 1 (proj2 (qa_pair_std _ _ _ _ _ _ _) R)) as (b & Ru). assert (Ig : exists w, In (late_g, true, w) (gives_ (up_ev 1 (idler m)))) by (eexists; vm_compute; left; reflexivity). destruct Ig as (w & Ig). unfold c_at in Ey. injection Ey as E1 E2.
    exact (claim_last _ _ _ (solid_std origin_idle) _ _ late_g true w y Ru (Cu 1) Ig Y E1 E2 Uy).
Qed.
