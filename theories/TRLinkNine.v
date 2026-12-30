(** * SD-2.1-C (file TRLinkNine): the witnesses, for each of the nine pairs

    The three samples of [TRLinkEx] are connections that are there already:
    [sample1]: [HFXPairEx.tale], where the client asks for two things and
    has a response to the first; [sample2]: [HSH2Two.two], two requests on
    streams 3 and 1, both answered; [sample3]: [HSH3Core.mix_c], streams 0
    and 4.  With them [nine_seen]: whatever the versions of the two sides,
    each of the seven tales of [TRLinkEx] is an execution, with the verdict
    that it has there. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TROrigin TRGate TRDesync TRUnits TRSpots TRRelay TRSides TRPrefix TRTalk TRLink TRLinks TRLinkEx.
From FvHttp Require TRHop TRDesyncPair HFXH3End TRFreeTwo TRHistOrder TRCheck TRLine TRPledge TRShape TRSurplusEx HFXInst HFH2Control HFXOctets QABound HFXPairEx HFXRun HFMultiEx HFExpectConnEx HFXProxy TRPass TRPassEx TRMade1 TRMade2 TRMade3 TRMade2Ex TRMade3Ex QAPair QARead TRHop TRUnits2 TRUnits3 TRConn3 TRExact3 HSH3Core HSH3Safe HSH3Mix HFXH3Units HFXH3Free HFH3Control HXMade3 HFXH2Wire.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Ltac open_ f X := let Q := fresh in pose proof X as Q; unfold f in Q; exact Q.
Lemma last_in {A} (a b : list A) u : In u (a ++ b ++ [u]). Proof. rewrite !in_app_iff. right. right. now left. Qed.

(** ** HTTP/1.1 *)
Section H1.
Import TRHop HFXPairEx HFMultiEx HFExpectConnEx HFXRun TRPassEx TRMade1.
Local Abbreviation r1 := (QARead.std px).
Local Abbreviation E1 := (engine1 r1 cl2 px).
Definition all1 : list rev1 := lift for0 Cd.
Definition cut1 : nat := (fix go (l : list rev1) := match l with ROf _ :: r => S (go r) | _ => 0 end) all1.
Definition not1 : list rev1 := lift (fun _ => None) Cd.
Lemma cd_run : exists b, QARead.Run r1 cl2 px Cd b.
Proof. destruct tale_pair as (s & R). eexists. exact (QAPair.qa_pair_down _ _ _ _ _ _ _ _ _ R). Qed.
Lemma use1_run n : n < 2 -> exists b, RRun r1 cl2 px (all1 ++ [RTake 0 n]) b.
Proof.
  intros L. assert (Q : exists t, Tale only0 from0 [(0, n)] t) by (apply tale_by; [vm_compute; reflexivity|destruct n as [|[|n]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia]]).
  destruct Q as (t & [R D _ _ _]). destruct (TRPass.jrun_dn _ _ _ _ _ _ _ R) as (b & Rb). exists b. rewrite D in Rb. exact Rb.
Qed.
Lemma not1_run : exists b, RRun r1 cl2 px not1 b.
Proof. destruct cd_run as (b & R). exists b. apply (lift_run _ _ _ (fun _ => None) _ _ R). intros c1 v c2 p j _ _ X. discriminate X. Qed.
Lemma all1_octet src p k w : labels w = [] -> Octet (lift src Cd ++ w) p k -> p < wrote_ Cd /\ k = p.
Proof. intros N. unfold Octet. rewrite labels_app, N, app_nil_r. unfold lift. rewrite (proj1 (lifts_labels _ _ _)), nth_error_seq. destruct (Nat.ltb_spec p (wrote_ Cd)); cbn; [now intros [= <-]|discriminate]. Qed.
Lemma all1_made src p w : makes w = [] -> p < wrote_ Cd -> nth_error (makes (lift src Cd ++ w)) p = Some (src p).
Proof. intros N L. rewrite makes_app, N, app_nil_r. unfold lift. rewrite (proj2 (lifts_labels _ _ _)), nth_error_map, nth_error_seq, (proj2 (Nat.ltb_lt _ _) L). reflexivity. Qed.
Lemma conn1 src w : conn w = [] -> conn (lift src Cd ++ w) = Cd.
Proof. intros N. rewrite conn_app, N, app_nil_r. apply lifts_conn. Qed.
Lemma whole1 u : firstn cut1 all1 ++ skipn cut1 all1 ++ [u] = all1 ++ [u].
Proof. now rewrite app_assoc, firstn_skipn. Qed.
Lemma lost1 : firstn cut1 all1 ++ skipn cut1 not1 = not1.
Proof. assert (E : firstn cut1 all1 = firstn cut1 not1) by (vm_compute; reflexivity). rewrite E. apply firstn_skipn. Qed.
(** Nor is it bound to take anything else for a request. *)
Lemma quiet1 : ~ Desync (pledged_deeds r1 cl2 px Cd).
Proof.
  destruct cd_run as (b & R). assert (So := QABound.solid_std px). assert (Q : TRHistOrder.fine Cd = true) by (vm_compute; reflexivity). unfold TRHistOrder.fine in Q. rewrite !andb_true_iff, forallb_forall in Q. destruct Q as (((B & H) & E) & G).
  assert (C : Core (TRHop.Wire Cd)). { apply (TRHop.hop_is _ _ _ So _ _ R). split; [now apply TRSurplusEx.boundaryb_iff|]. split; [now apply TRSurplusEx.hopb_right|]. apply TRCheck.endsb_right; [exact E|]. intros g I. apply Nat.ltb_lt. exact (G _ I). }
  intros D. apply (proj1 (TRPledge.pledged_core _ _ _ So _ _ R) (TRPledge.settled_core _ _ _ So _ _ R ltac:(vm_compute; reflexivity) C)).
  refine (desync_more _ _ _ D). intros d [X|X]; [left|right; exact X]. destruct X as [d Mk W|g q I F|g I F]; [exact W|destruct F|destruct F].
Qed.
Lemma sound1 t : (exists b, RRun r1 cl2 px t b) -> conn t = Cd -> ~ Astray t -> ~ Desync_on (pledge1 r1 cl2 px t).
Proof.
  intros (b & R) E N D. pose proof (fair1p _ _ _ (QABound.solid_std px) _ _ R) as F. apply (side_desync _ F) in D as [D|(? & ? & ? & [] & _)]. unfold Acts_of in D. apply (acts_desync _ _ _ _ (f_plain _ F)) in D as [D|(x & p & n & T & H)]; [apply quiet1; rewrite <- E; exact D|].
  apply N. apply (astray_is _ _ _ (QABound.solid_std px) _ _ R). exists x, p, n. split; [exact T|]. destruct H as [Z|(q & j & X & A & Ne)]; [now left|right]. exists q, j. split; [exact X|]. split; [|exact Ne]. apply TRShape.deeds_only in A; [exact A|discriminate].
Qed.
Lemma here1 : 0 < wrote_ Cd /\ 12 < wrote_ Cd. Proof. vm_compute. lia. Qed.
Lemma begun1 : forall n, n < 2 -> exists y, nth_error (HFXInst.begun Cd) n = Some y.
Proof. intros n L. destruct (nth_error (HFXInst.begun Cd) n) as [y|] eqn:E; [eauto|]. apply nth_error_None in E. assert (X : len (HFXInst.begun Cd) = 2) by (vm_compute; reflexivity). lia. Qed.
Lemma made1_at p n : p < wrote_ Cd -> Is_made (pledge1 r1 cl2 px (all1 ++ [RTake 0 n])) tt p.
Proof.
  intros L. unfold all1. destruct (begun1 0 ltac:(lia)) as (y & Y). left. exists (true, HFXInst.qi_at y), p, 0, y. split; [|split; [exact (all1_made for0 p [RTake 0 n] eq_refl L)|split; [rewrite (conn1 for0 [RTake 0 n] eq_refl); exact Y|reflexivity]]].
  unfold Octet. rewrite labels_app. change (labels [RTake 0 n]) with (@nil nat). rewrite app_nil_r. unfold lift. rewrite (proj1 (lifts_labels _ _ _)), nth_error_seq, (proj2 (Nat.ltb_lt _ _) L). reflexivity.
Qed.
Lemma came1_at : forall src w, conn w = [] -> 0 < len (HFXOctets.ins HFXOctets.ToClient (conn (lift src Cd ++ w))).
Proof. intros src w N. rewrite (conn1 _ _ N). vm_compute. lia. Qed.
Definition sample1 : Sample E1.
Proof.
  refine (Build_Sample E1 (firstn cut1 all1) (skipn cut1 all1) (skipn cut1 not1) (RTake 0 0) (RTake 0 1) (0) (1) (tt) (0) (12) (fun _ _ => true) _ _ _ _ _ _ _); cbn [g_ev g_L g_X g_run g_good g_side g_came engine1].
  - assert (Q : forall n, n < 2 -> let u := RTake 0 n in (exists b, RRun r1 cl2 px (all1 ++ [u]) b) /\ True /\ (forall x p q i, s_for (pledge1 r1 cl2 px (all1 ++ [u])) x p q -> s_deeds (pledge1 r1 cl2 px (all1 ++ [u])) (Asked q i) -> i = 0) /\ (forall x p, ~ s_none (pledge1 r1 cl2 px (all1 ++ [u])) x p) /\ ~ Desync (s_deeds (pledge1 r1 cl2 px (all1 ++ [u]))) /\ ~ Loose_on (pledge1 r1 cl2 px (all1 ++ [u]))).
    { intros n L. cbn zeta. destruct (use1_run n L) as (b & R). split; [eauto|]. split; [exact I|]. split; [|split; [|split]].
      - intros x p q i (k & j & y & O & M & N & ->) A. destruct (all1_octet for0 _ _ [RTake 0 n] eq_refl O) as [Lp ->]. unfold Right in M. unfold all1 in M. rewrite (all1_made for0 _ [RTake 0 n] eq_refl Lp) in M. injection M as <-. apply asked1 in A as (y' & N' & E). injection E as E. exact (eq_sym (one_place _ _ _ (QABound.solid_std px) _ _ R _ _ _ _ N N' E)).
      - intros x p (k & O & M). destruct (all1_octet for0 _ _ [RTake 0 n] eq_refl O) as [Lp ->]. unfold all1 in M. rewrite (all1_made for0 _ [RTake 0 n] eq_refl Lp) in M. discriminate M.
      - cbn [pledge1 r1 cl2 px s_deeds]. unfold all1. rewrite (conn1 for0 [RTake 0 n] eq_refl). exact quiet1.
      - intros (? & ? & ? & [] & _). }
    intros u U. rewrite whole1. destruct U as [->| ->]; [exact (Q 0 ltac:(lia))|exact (Q 1 ltac:(lia))].
  - assert (Q : forall n, n < 2 -> Is_asked (pledge1 r1 cl2 px (firstn cut1 all1)) n).
    { intros n L. assert (X : len (HFXInst.begun (conn (firstn cut1 all1))) = 2) by (vm_compute; reflexivity). destruct (nth_error (HFXInst.begun (conn (firstn cut1 all1))) n) as [y|] eqn:E; [|apply nth_error_None in E; lia]. eexists. apply asked1. eauto. }
    split; [apply Q; lia|]. split; [apply Q; lia|discriminate].
  - assert (X : labels (firstn cut1 all1) = []) by (vm_compute; reflexivity). intros x p [(q & k & j & y & O & _)|(k & O & _)]; unfold Octet in O; rewrite X in O; destruct p; discriminate O.
  - rewrite !whole1. split; [apply in_or_app; right; now left|]. split; [apply in_or_app; right; now left|]. exact (came1_at for0 [RTake 0 0] eq_refl).
  - rewrite whole1. apply sound1; [apply use1_run; lia|exact (conn1 for0 [RTake 0 0] eq_refl)|]. intros (p & n & k & T & O & N). destruct (all1_octet for0 _ _ [RTake 0 0] eq_refl O) as [Lp ->]. apply N. unfold Right, all1. rewrite (all1_made for0 _ [RTake 0 0] eq_refl Lp). unfold Takes in T. apply in_app_or in T as [T|[[= _ <-]|[]]]; [destruct (lift_takes _ _ _ _ T)|reflexivity].
  - split; [discriminate|]. split; [reflexivity|]. split; [reflexivity|]. intros u U. rewrite whole1. destruct U as [->| ->]; split; apply made1_at; apply here1.
  - rewrite lost1. split; [exact not1_run|]. split; [exact I|]. assert (E : not1 = not1 ++ []) by now rewrite app_nil_r. split; [|split].
    + pose proof (proj1 here1) as L. exists 0. rewrite E. split; [|exact (all1_made (fun _ => None) 0 [] eq_refl L)]. rewrite app_nil_r. unfold Octet, not1, lift. rewrite (proj1 (lifts_labels _ _ _)), nth_error_seq, (proj2 (Nat.ltb_lt _ _) L). reflexivity.
    + rewrite E. exact (came1_at (fun _ => None) [] eq_refl).
    + apply sound1; [exact not1_run|rewrite E; exact (conn1 _ [] eq_refl)|]. intros (p & n & k & T & _). exact (lift_takes _ _ _ _ T).
Defined.
End H1.

(** ** HTTP/2 *)
Section H2.
Import TRMade2 TRMade2Ex.
Definition ask2 : list rev2 := label by_lane [] (firstn (first_say two_c) two_c).
Definition rest2 (srcs : list (option nat)) : list rev2 := map RMake srcs ++ label by_lane (firstn (first_say two_c) two_c) (skipn (first_say two_c) two_c).
Definition full2 (n : nat) : list rev2 := ask2 ++ rest2 [Some 3; Some 1] ++ [RTake 0 n].
Strategy expand [full2].
Strategy opaque [ask2 rest2].
Definition own2 (_ : unit) (p : nat) : bool := p <? 21.
Lemma octet_below t p k : Octet t p k -> p < at2 (conn t).
Proof. intros (i & t1 & txt & x & t2 & kd & -> & _ & L). rewrite conn_app, at2_app. change (conn (RSay k (HFXH2Free.ISay HFH2Control.Server txt x) :: t2)) with ([HFXH2Free.ISay HFH2Control.Server txt x] ++ conn t2). rewrite at2_app. unfold at2 at 2. cbn. rewrite ?app_nil_r. lia. Qed.
Lemma full2_conn n : conn (full2 n) = two_c.
Proof. unfold full2. rewrite !conn_app. change (conn [RTake 0 n]) with (@nil HFXH2Free.iev). rewrite app_nil_r. vm_compute. reflexivity. Qed.
Lemma full2_table n p : n = 3 \/ n = 1 -> p < 42 -> exists i, rightly (full2 n) p (if own2 tt p then 3 else 1) = Some (true, i).
Proof.
  intros U L. assert (Q : forallb (fun p => match rightly (full2 n) p (if own2 tt p then 3 else 1) with Some (true, _) => true | _ => false end) (seq 0 42) = true) by (destruct U as [->| ->]; vm_compute; reflexivity).
  rewrite forallb_forall in Q. specialize (Q p ltac:(apply in_seq; lia)). cbn beta in Q. destruct (rightly _ p _) as [[[|] i]|]; [eauto|discriminate Q|discriminate Q].
Qed.
Lemma full2_right n p k : n = 3 \/ n = 1 -> Octet (full2 n) p k -> Right (full2 n) k (if own2 tt p then 3 else 1).
Proof.
  intros U O. pose proof (octet_below _ _ _ O) as L. rewrite full2_conn in L. assert (X : at2 two_c = 42) by (vm_compute; reflexivity). rewrite X in L. destruct (full2_table n p U L) as (i & T). apply rightly_ok in T as (k' & O' & K). rewrite (octet_one _ _ _ _ O (ex_intro _ i O')). now apply K.
Qed.
Lemma full2_run n : n = 3 \/ n = 1 -> exists s, RRun (full2 n) s.
Proof. intros U. apply goes_run. destruct U as [->| ->]; vm_compute; reflexivity. Qed.
Lemma sound2 t s : RRun t s -> conn t = two_c -> ~ Astray t -> ~ Desync_on (side2 t).
Proof. intros R E N D. apply desync2 in D. apply (sound_desync _ _ R) in D; [exact (N D)|rewrite E; exact (proj1 two_co)]. Qed.
Lemma made2_at n p : n = 3 \/ n = 1 -> p < 42 -> Is_made (side2 (full2 n)) tt p.
Proof. intros U L. destruct (full2_run n U) as (s & R). apply (made2 _ _ _ _ R). destruct (full2_table n p U L) as (i & T). apply rightly_ok in T as (k & O & _). exists k, i. exact O. Qed.
Definition none2b (t : list rev2) : bool := match owner 0 0 t, cause [] 0 t with Some (0, _), Some (None, _) => true | _, _ => false end.
Lemma none2_first t : none2b t = true -> s_none (side2 t) tt 0.
Proof.
  unfold none2b. destruct (owner 0 0 t) as [[[|k] i]|] eqn:O; try discriminate. destruct (cause [] 0 t) as [[[j|] c]|] eqn:C; try discriminate. intros _. apply (cause_ok None c t [] 0) in C as (t1 & K & _). exists 0, None, t1. split; [exists i; exact (owner_ok 0 0 i t [] O)|]. split; [exact K|discriminate].
Qed.
Lemma lost2_conn : conn (ask2 ++ rest2 [None; Some 1]) = two_c.
Proof. rewrite conn_app. vm_compute. reflexivity. Qed.
Lemma lost2_fine : fine_ (ask2 ++ rest2 [None; Some 1]) = true.
Proof. vm_compute. reflexivity. Qed.
Definition sample2 : Sample engine2.
Proof.
  refine (Build_Sample engine2 (ask2) (rest2 [Some 3; Some 1]) (rest2 [None; Some 1]) (RTake 0 3) (RTake 0 1) (3) (1) (tt) (0) (5) (own2) _ _ _ _ _ _ _); cbn [g_ev g_L g_X g_run g_good g_side g_came engine2].
  - assert (Q : forall n, n = 3 \/ n = 1 -> (exists s, RRun (full2 n) s) /\ True /\ (forall x p q i, s_for (side2 (full2 n)) x p q -> s_deeds (side2 (full2 n)) (Asked q i) -> i = if own2 x p then 3 else 1) /\ (forall x p, ~ s_none (side2 (full2 n)) x p) /\ ~ Desync (s_deeds (side2 (full2 n))) /\ ~ Loose_on (side2 (full2 n))).
    { intros n U. destruct (full2_run n U) as (s & R). split; [eauto|]. split; [exact I|]. split; [|split].
      - intros [] p q i (j & k & t0 & m & O & M & B & Im & ->) A. apply asked2_is in A as (m' & _ & E). injection E as -> _. destruct (full2_right _ _ _ U O) as (t1 & M' & _). destruct (made_one _ _ _ _ _ _ M M') as [X _]. injection X as X. exact X.
      - intros x p (k & src & t0 & O & M & Z). destruct (full2_right _ _ _ U O) as (t1 & M' & B). destruct (made_one _ _ _ _ _ _ M M') as [-> ->]. exact (Z _ eq_refl B).
      - pose proof (same_quiet (full2 n)) as Sq. rewrite full2_conn in Sq. specialize (Sq (proj1 two_co)). rewrite desync_u_is in Sq. unfold Loose_on. cbn [side2 s_deeds s_took s_unsent]. rewrite full2_conn. tauto. }
    intros u U. destruct U as [->| ->]; [pose proof (Q 3 (or_introl eq_refl)) as Q0|pose proof (Q 1 (or_intror eq_refl)) as Q0]; unfold full2 in Q0; exact Q0.
  - assert (Q : forall n, begunb n (conn ask2) = true -> Is_asked (side2 ask2) n) by (intros n X; apply begunb_is in X as (m & Im); exists ((n, true), TRFreeTwo.m_a m); apply asked2_is; exists m; split; [exact Im|reflexivity]).
    split; [apply Q; vm_compute; reflexivity|]. split; [apply Q; vm_compute; reflexivity|discriminate].
  - assert (X : forallb (fun e => match e with RSay _ _ => false | _ => true end) ask2 = true) by (vm_compute; reflexivity). rewrite forallb_forall in X.
    assert (Y : forall p k, ~ Octet ask2 p k) by (intros p k (i & a & txt & x & b & kd & E & _); specialize (X (RSay k (HFXH2Free.ISay HFH2Control.Server txt x)) ltac:(rewrite E; apply in_or_app; right; now left)); discriminate X).
    intros x p [(q & j & k & t0 & m & O & _)|(k & src & t0 & O & _)]; exact (Y _ _ O).
  - split; [exact (last_in _ _ _)|]. split; [exact (last_in _ _ _)|]. exists 3. apply heldb_ok. vm_compute. reflexivity.
  - destruct (full2_run 3 (or_introl eq_refl)) as (s & R). assert (X : fine_ (full2 3) = true) by (vm_compute; reflexivity). open_ full2 (sound2 (full2 3) s R (full2_conn 3) (fine_ok (full2 3) X)).
  - split; [discriminate|]. split; [reflexivity|]. split; [reflexivity|]. intros u U. assert (La : 0 < 42 /\ 5 < 42) by lia. destruct La as [L0 L5]. destruct U as [->| ->]; split; [open_ full2 (made2_at 3 0 (or_introl eq_refl) L0)|open_ full2 (made2_at 3 5 (or_introl eq_refl) L5)|open_ full2 (made2_at 1 0 (or_intror eq_refl) L0)|open_ full2 (made2_at 1 5 (or_intror eq_refl) L5)].
  - assert (R : exists s, RRun (ask2 ++ rest2 [None; Some 1]) s) by (apply goes_run; vm_compute; reflexivity). split; [exact R|]. split; [exact I|]. split; [|split].
    + apply none2_first. vm_compute. reflexivity.
    + exists 3. apply heldb_ok. vm_compute. reflexivity.
    + destruct R as (s & R). exact (sound2 _ s R lost2_conn (fine_ok _ lost2_fine)).
Defined.
End H2.

(** ** HTTP/3 *)
Section H3.
Import TRDesyncPair HFXH3Free HFXH3Units HXMade3 TRConn3 TRUnits3 TRMade3 TRMade3Ex.
Definition ask3 : list wev := map WOf (label by_lane [] (firstn 26 HSH3Core.mix_c)).
Definition rest3 (srcs : list (option nat)) : list wev := map WOf (map MMake srcs ++ label by_lane (firstn 26 HSH3Core.mix_c) (skipn 26 HSH3Core.mix_c)).
Definition full_3 (n : nat) : list wev := ask3 ++ rest3 [Some 0; Some 4] ++ [WTake 0 0 n].
Strategy expand [full_3].
Strategy opaque [ask3 rest3].
Definition own3 (i _ : nat) : bool := i =? 0.
Lemma full3_conn n : conn (full_3 n) = HSH3Core.mix_c.
Proof. unfold full_3. rewrite !conn_app3. change (conn [WTake 0 0 n]) with (@nil HFXH3End.cev). rewrite app_nil_r. vm_compute. reflexivity. Qed.
Lemma put_lanes n k i txt u fs : n = 0 \/ n = 4 -> In (MPut k (HFXH3End.CX (XSay HFH3Control.AtServer i txt u fs))) (inner (full_3 n)) -> i = 0 \/ i = 4.
Proof.
  intros U H. assert (Q : forallb (fun e => match e with MPut _ (HFXH3End.CX (XSay HFH3Control.AtServer i _ _ _)) => (i =? 0) || (i =? 4) | _ => true end) (inner (full_3 n)) = true) by (destruct U as [->| ->]; vm_compute; reflexivity).
  rewrite forallb_forall in Q. specialize (Q _ H). cbn in Q. apply orb_true_iff in Q as [Q|Q]; apply Nat.eqb_eq in Q; auto.
Qed.
Lemma octet_below3 m i p k : Octet m i p k -> p < HXMade3.at_octet i (under m).
Proof. intros (a & txt & u & fs & b & -> & L). rewrite under_app, HXMade3.at_octet_app. change (under (MPut k (HFXH3End.CX (XSay HFH3Control.AtServer i txt u fs)) :: b)) with ([HFXH3End.CX (XSay HFH3Control.AtServer i txt u fs)] ++ under b). rewrite HXMade3.at_octet_app. unfold HXMade3.at_octet at 2. rewrite say_len, Nat.eqb_refl. lia. Qed.
Lemma full3_right n i p k : n = 0 \/ n = 4 -> Octet (inner (full_3 n)) i p k -> Right (inner (full_3 n)) k (if own3 i p then 0 else 4).
Proof.
  intros U O. pose proof (octet_below3 _ _ _ _ O) as L. change (under (inner (full_3 n))) with (conn (full_3 n)) in L. rewrite full3_conn in L.
  assert (V : i = 0 \/ i = 4) by (destruct O as (a & txt & u & fs & b & E & _); apply (put_lanes n k i txt u fs U); rewrite E; apply in_or_app; right; now left).
  assert (Q : forall i, i = 0 \/ i = 4 -> forallb (fun p => match rightly (full_3 n) i p (if own3 i p then 0 else 4) with Some true => true | _ => false end) (seq 0 (HXMade3.at_octet i HSH3Core.mix_c)) = true) by (intros i0 [->| ->]; destruct U as [->| ->]; vm_compute; reflexivity).
  specialize (Q i V). rewrite forallb_forall in Q. specialize (Q p ltac:(apply in_seq; lia)). cbn beta in Q. destruct (rightly _ i p _) as [[|]|] eqn:T; try discriminate Q. apply rightly_ok in T as (k' & O' & K). rewrite (octet_one _ _ _ _ _ O O'). now apply K.
Qed.
Lemma full3_run n : n = 0 \/ n = 4 -> exists s, WRun (full_3 n) s.
Proof. intros U. apply goes_run. destruct U as [->| ->]; vm_compute; reflexivity. Qed.
Lemma mix_good : Good3 HSH3Core.mix_c.
Proof. destruct mix_ends as (_ & _ & _ & Dt). split; [exact HSH3Core.mix_one_way|]. split; [exact Dt|]. apply HSH3Core.domain_gives_full_frames. Qed.
Lemma sound3_ t s : WRun t s -> conn t = HSH3Core.mix_c -> ~ Astray t -> ~ Desync_on (side3 t).
Proof.
  intros R E N D. pose proof mix_good as G. rewrite <- E in G. destruct G as (Ow & Dt & Ff). apply (desync3 _ _ R Ff Ow Dt) in D. exact (N (proj1 (proj1 (proj2 (mix_says _ _ R E))) D)).
Qed.
Lemma made3_at n p : n = 0 \/ n = 4 -> p < 12 -> Is_made (side3 (full_3 n)) 0 p.
Proof.
  intros U L. destruct (full3_run n U) as (s & R). apply (made3 _ _ _ _ R). assert (Q : forallb (fun p => match rightly (full_3 n) 0 p 0 with Some true => true | _ => false end) (seq 0 12) = true) by (destruct U as [->| ->]; vm_compute; reflexivity).
  rewrite forallb_forall in Q. specialize (Q p ltac:(apply in_seq; lia)). cbn beta in Q. destruct (rightly _ 0 p 0) as [[|]|] eqn:T; try discriminate Q. apply rightly_ok in T as (k & O & _). eauto.
Qed.
Definition none3b (t : list wev) : bool := match owner 0 0 0 (inner t), cause [] 0 (inner t) with Some 0, Some (None, _) => true | _, _ => false end.
Lemma none3_first t : none3b t = true -> s_none (side3 t) 0 0.
Proof.
  unfold none3b. destruct (owner 0 0 0 (inner t)) as [[|k]|] eqn:O; try discriminate. destruct (cause [] 0 (inner t)) as [[[j|] c]|] eqn:C; try discriminate. intros _. apply (cause_ok None c (inner t) [] 0) in C as (t1 & K & _). exists 0, None, t1. split; [exact (owner_ok 0 0 0 (inner t) [] O)|]. split; [exact K|discriminate].
Qed.
Definition sample3 : Sample engine3.
Proof.
  refine (Build_Sample engine3 (ask3) (rest3 [Some 0; Some 4]) (rest3 [None; Some 4]) (WTake 0 0 0) (WTake 0 0 4) (0) (4) (0) (0) (5) (own3) _ _ _ _ _ _ _); cbn [g_ev g_L g_X g_run g_good g_side g_came engine3].
  - assert (Q : forall n, n = 0 \/ n = 4 -> (exists s, WRun (full_3 n) s) /\ Good3 (conn (full_3 n)) /\ (forall x p q i, s_for (side3 (full_3 n)) x p q -> s_deeds (side3 (full_3 n)) (Asked q i) -> i = if own3 x p then 0 else 4) /\ (forall x p, ~ s_none (side3 (full_3 n)) x p) /\ ~ Desync (s_deeds (side3 (full_3 n))) /\ ~ Loose_on (side3 (full_3 n))).
    { intros n U. split; [exact (full3_run n U)|]. rewrite full3_conn. split; [exact mix_good|]. split; [|split].
      - intros i p q j (j' & (k & m0 & O & M & B) & ->) A. apply asked3 in A as (E & _). injection E as <-. destruct (full3_right _ _ _ _ U O) as (m1 & M' & _). destruct (made_one _ _ _ _ _ _ M M') as [X _]. injection X as X. exact X.
      - intros i p (k & src & m0 & O & M & Z). destruct (full3_right _ _ _ _ U O) as (m1 & M' & B). destruct (made_one _ _ _ _ _ _ M M') as [-> ->]. exact (Z _ eq_refl B).
      - pose proof (proj2 HSH3Safe.mix_verdict) as V. unfold Desync3 in V. rewrite desync_u_is in V. unfold Loose_on. cbn [side3 s_deeds s_took s_unsent]. rewrite full3_conn. rewrite wire3_all. unfold Desync in V. tauto. }
    intros u U. destruct U as [->| ->]; [pose proof (Q 0 (or_introl eq_refl)) as Q0|pose proof (Q 4 (or_intror eq_refl)) as Q0]; unfold full_3 in Q0; exact Q0.
  - assert (Q : forall n, n mod 4 = 0 -> (match TRConn3.full3 (conn ask3) true n with [] => false | _ => true end) = true -> Is_asked (side3 ask3) n) by (intros n X Y; exists ((n, true), 0); apply asked3; split; [reflexivity|]; split; [exact X|]; intros Z; rewrite Z in Y; discriminate Y).
    split; [apply Q; vm_compute; reflexivity|]. split; [apply Q; vm_compute; reflexivity|discriminate].
  - assert (X : forallb (fun e => match e with MPut _ _ => false | _ => true end) (inner ask3) = true) by (vm_compute; reflexivity). rewrite forallb_forall in X.
    assert (Y : forall i p k, ~ Octet (inner ask3) i p k) by (intros i p k (a & txt & x & fs & b & E & _); specialize (X (MPut k (HFXH3End.CX (XSay HFH3Control.AtServer i txt x fs))) ltac:(rewrite E; apply in_or_app; right; now left)); discriminate X).
    intros x p [(q & j & (k & m0 & O & _) & _)|(k & src & m0 & O & _)]; exact (Y _ _ _ O).
  - split; [exact (last_in _ _ _)|]. split; [exact (last_in _ _ _)|]. split; [reflexivity|]. apply in_message_dec. vm_compute. reflexivity.
  - destruct (full3_run 0 (or_introl eq_refl)) as (s & R). assert (X : fine_ (full_3 0) = true) by (vm_compute; reflexivity). open_ full_3 (sound3_ (full_3 0) s R (full3_conn 0) (fine_ok (full_3 0) X)).
  - split; [discriminate|]. split; [reflexivity|]. split; [reflexivity|]. intros u U. assert (La : 0 < 12 /\ 5 < 12) by lia. destruct La as [L0 L5]. destruct U as [->| ->]; split; [open_ full_3 (made3_at 0 0 (or_introl eq_refl) L0)|open_ full_3 (made3_at 0 5 (or_introl eq_refl) L5)|open_ full_3 (made3_at 4 0 (or_intror eq_refl) L0)|open_ full_3 (made3_at 4 5 (or_intror eq_refl) L5)].
  - assert (R : exists s, WRun (ask3 ++ rest3 [None; Some 4]) s) by (apply goes_run; vm_compute; reflexivity). assert (E : conn (ask3 ++ rest3 [None; Some 4]) = HSH3Core.mix_c) by (vm_compute; reflexivity). split; [exact R|]. rewrite E. split; [exact mix_good|]. split; [|split].
    + apply none3_first. vm_compute. reflexivity.
    + split; [reflexivity|]. apply in_message_dec. vm_compute. reflexivity.
    + destruct R as (s & R). refine (sound3_ _ s R E (fine_ok _ _)). vm_compute. reflexivity.
Defined.
End H3.

(** ** The nine pairs *)
Import HFMultiEx HFExpectConnEx.
Local Abbreviation E_ := (engine_of (QARead.std px) cl2 px).
Local Abbreviation law := (lawful_of (QARead.std px) cl2 px (QABound.solid_std px)).
Definition sample_of (v : version) : Sample (E_ v) := match v with Http1 => sample1 | Http2 => sample2 | Http3 => sample3 end.
Definition lane_dec (v : version) : forall x : g_X (E_ v), {x = z_x (sample_of v)} + {x <> z_x (sample_of v)}.
Proof. destruct v; [intros []; now left|intros []; now left|intros x; apply Nat.eq_dec]. Defined.
(** An execution of an intermediary with version [vd] to the client and
    [vu] to the servers, where no connection has a desync by itself. *)
Definition Nine (vd vu : version) (t : list (jev (E_ vd) (E_ vu))) : Prop := JRun _ _ t /\ Goods _ _ t /\ (~ Desync (s_deeds (g_side (E_ vd) (dn _ _ t)))) /\ forall c, ~ Desync_on (g_side (E_ vu) (ups _ _ c t)).
Definition Same_seen (vd vu : version) (t t' : list (jev (E_ vd) (E_ vu))) : Prop := dn _ _ t = dn _ _ t' /\ forall c, ups _ _ c t = ups _ _ c t'.
Theorem nine_seen vd vu : exists right_ wrong_ tail_ own_ unknown_ detour_ lost_ : list (jev (E_ vd) (E_ vu)),
  (Nine _ _ right_ /\ On_record _ _ right_ /\ ~ Link_desync _ _ right_ /\ exists x p c y p', drew_ _ _ right_ x p c y p') /\
  (Nine _ _ wrong_ /\ On_record _ _ wrong_ /\ Link_desync _ _ wrong_) /\
  (Nine _ _ tail_ /\ On_record _ _ tail_ /\ Link_desync _ _ tail_ /\ exists x p p' y q, drew_ _ _ tail_ x p 0 y q /\ drew_ _ _ tail_ x p' 1 y q) /\
  (Nine _ _ own_ /\ On_record _ _ own_ /\ ~ Link_desync _ _ own_) /\
  (Nine _ _ unknown_ /\ ~ On_record _ _ unknown_ /\ ~ Link_desync _ _ unknown_) /\
  (Same_seen _ _ wrong_ right_ /\ Same_seen _ _ tail_ right_ /\ Same_seen _ _ own_ right_ /\ Same_seen _ _ unknown_ right_) /\
  (Nine _ _ detour_ /\ On_record _ _ detour_ /\ Link_desync _ _ detour_ /\ exists x p n c y p' q j, s_takes (g_side (E_ vd) (dn _ _ detour_)) x p n /\ drew_ _ _ detour_ x p c y p' /\
     s_for (g_side (E_ vu) (ups _ _ c detour_)) y p' q /\ s_deeds (g_side (E_ vu) (ups _ _ c detour_)) (Asked q j) /\ snt_ _ _ detour_ c j (ClientRequest n)) /\
  (Nine _ _ lost_ /\ On_record _ _ lost_ /\ Link_desync _ _ lost_).
Proof.
  set (A := sample_of vd). set (B := sample_of vu). pose proof (law vd) as La. pose proof (law vu) as Lb.
  assert (Nn : forall t up0 u, Told _ _ A B t up0 u -> Nine vd vu t) by (intros t up0 u (R & G & _ & _ & D & U); split; [exact R|]; split; [exact G|]; split; [exact D|exact U]).
  assert (Sm : forall t t' up0 u, Told _ _ A B t up0 u -> Told _ _ A B t' up0 u -> Same_seen vd vu t t') by (intros t t' up0 u (_ & _ & E & F & _) (_ & _ & E' & F' & _); split; [now rewrite E, E'|intros c; now rewrite F, F']).
  destruct (right_fine _ _ La Lb A B (lane_dec vd)) as (T1 & O1 & N1 & _ & c1 & y1 & p1 & X1). destruct (wrong_seen _ _ La Lb A B (lane_dec vd)) as (T2 & O2 & D2 & _). destruct (tail_seen _ _ La Lb A B (lane_dec vd)) as (T3 & O3 & D3 & _ & X3 & Y3).
  destruct (own_fine _ _ La Lb A B (lane_dec vd)) as (T4 & O4 & N4 & _). destruct (unknown_quiet _ _ La Lb A B (lane_dec vd)) as (T5 & N5 & _ & R5 & _). destruct (detour_seen _ _ La Lb A B (lane_dec vd)) as (T6 & O6 & D6 & _ & Tk & X6 & q & j & F6 & A6 & S6). destruct (lost_seen _ _ La Lb A B (lane_dec vd)) as (T7 & O7 & D7 & _).
  do 7 eexists. split; [split; [exact (Nn _ _ _ T1)|]; split; [exact O1|]; split; [exact N1|]; do 5 eexists; exact X1|].
  split; [split; [exact (Nn _ _ _ T2)|]; split; [exact O2|exact D2]|]. split; [split; [exact (Nn _ _ _ T3)|]; split; [exact O3|]; split; [exact D3|]; do 5 eexists; split; [exact X3|exact Y3]|].
  split; [split; [exact (Nn _ _ _ T4)|]; split; [exact O4|exact N4]|]. split; [split; [exact (Nn _ _ _ T5)|]; split; [intros [Q _]; exact (Q _ _ R5)|exact N5]|].
  split; [split; [exact (Sm _ _ _ _ T2 T1)|]; split; [exact (Sm _ _ _ _ T3 T1)|]; split; [exact (Sm _ _ _ _ T4 T1)|exact (Sm _ _ _ _ T5 T1)]|].
  split; [split; [exact (Nn _ _ _ T6)|]; split; [exact O6|]; split; [exact D6|]; do 8 eexists; split; [exact Tk|]; split; [exact X6|]; split; [exact F6|]; split; [exact A6|exact S6]|split; [exact (Nn _ _ _ T7)|]; split; [exact O7|exact D7]].
Qed.
(** SD21-F02: with nothing said of the sources the absence of a desync is
    not that they are right: no property of what is seen tells the two. *)
Corollary nine_unseen vd vu : forall P : list (g_ev (E_ vd)) -> (nat -> list (g_ev (E_ vu))) -> Prop, (forall u f g, (forall c, f c = g c) -> P u f -> P u g) -> ~ forall t, Nine vd vu t -> On_record _ _ t -> (P (dn _ _ t) (fun c => ups _ _ c t) <-> Link_desync _ _ t).
Proof.
  intros P Ext H. destruct (nine_seen vd vu) as (r & w & _ & _ & _ & _ & _ & (N1 & O1 & F1 & _) & (N2 & O2 & D2) & _ & _ & _ & ((E & U) & _) & _). apply F1. apply (H _ N1 O1). rewrite <- E. apply (Ext _ (fun c => ups _ _ c w)); [exact U|]. now apply (H _ N2 O2).
Qed.
