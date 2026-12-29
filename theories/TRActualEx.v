(** * SD-2.0-VI: the two P0 witnesses (SD2-F11, SD2-F14, SD2-F15, SD2-F18)

    Handed on while it is still arriving.  Of the intermediary of
    [TRWholeEx.early] the HTTP/1.1 interface says [Unsettled], whichever
    request the response is handed to.  What happened is not in doubt:

    - [early_wrong], [early_actual], [early_unfair]: handed to the wrong
      request, it is wrongly answered and out of step;
    - [prompt_run], [prompt_fair]: handed to the right one, it is neither,
      without having been read to its end; [prompt_unread]: the interface
      asks for that.

    A request of the intermediary's own.  [TRFace] takes the number [own]
    from outside, with no condition on it:

    - [borrowed]: the intermediary asks for something itself, and hands the
      answer to the client's request 0;
    - [borrowed_secure]: with [own] := 0 the interface calls that [Secure];
      [borrowed_seen]: with a number no exchange has, [Desync];
      [borrowed_wrong], [borrowed_actual]: and wrongly answered it is, and
      out of step.

    What cannot be told: [wire_unsettled], from the connections alone. *)
From Stdlib Require Import String List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFFlowEx HFExpectConnEx HFInterleave HFInterleaveEx HFXRun HFXInst HFXProxy HFXHops HFXLink HFXPairEx HFXOctets QACross XOneView TRJoint TRSync TRDown TRServe TRStory TRStoryEx TRMend QARead QAKeep QAPair QABound TREnds TRBook TRSafe TRPairs TRSurplusEx TRDownEx TRPairsEx TRWhole QAPairEx TRWholeEx TRCommon TRHop TRNumber TRStand TRAcross TROrigin TRActual TRFound TRCause TRCheck TRObserve.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation F := (h1_front cl2 px).
Local Abbreviation stdd := (std px).
Local Abbreviation stdu := (std origin2).
Theorem early_actual : ActualDesync cl2 px early.
Proof.
  intros C. pose (m := down_at false 0). pose (r := up_at 1 false 0).
  assert (A : Actual cl2 px early (Answers m (down_at true 0))) by (refine (J_answers _ _ None (false, 0) (true, 0) (W_for _ y0 true false 0 (len ga) _ _)); [vm_compute; now left|vm_compute; reflexivity]).
  assert (A' : Actual cl2 px early (Answers r (up_at 1 true 0))) by (refine (J_answers _ _ (Some 1) (false, 0) (true, 0) (W_for _ y0 true false 0 (len gb) _ _)); [vm_compute; now left|vm_compute; reflexivity]).
  assert (B : Actual cl2 px early (Relays m r)).
  { apply J_relays. refine (A_rsp cl2 px early y0 (OfHand 0) hd_b _ eq_refl). exists (firstn 20 early), hello, (skipn 21 early). split; [reflexivity|]. split; [vm_compute; now left|vm_compute; lia]. }
  assert (D : Actual cl2 px early (Relays (up_at 1 true 0) (down_at true (len ga)))).
  { apply J_relays, A_made. refine (M_req cl2 px early (mkSending 1 (mkQinst 0 qb gb 0) (Some 1)) 1 1 (HFXProxy.Whole qb) (firstn 8 early) (skipn 9 early) (len ga) _ eq_refl eq_refl eq_refl _); [vm_compute; now left|]. left. exists 1, (len gb), true. split; vm_compute; reflexivity. }
  destruct (core_cross _ C _ _ _ _ A B A') as [_ Ro]. pose proof (Ro _ D) as X. vm_compute in X. discriminate X.
Qed.

(** The same, for the request it was asked for. *)
Definition hd_a := mkHand 1 0 0 qa (Arriving HFFlowEx.five_head).
Definition prompt : list (pev F) := firstn 11 early ++ begin_ 1 qa 0 ++ [@PPick F hd_a] ++ skipn 19 early.
Lemma prompt_run : exists s, PRun eager cx origin2 jfresh prompt s.
Proof.
  start eager. down (XcStart 0 qa ga 0). down (XcWrite ga). down (XcStart 1 qb gb (len ga)). down (XcWrite gb). down (XsArrive (ga ++ gb)).
  down (XsTake 0 (Took qa) 0 (len ga) Reading false). down (XsTake 1 (Took qb) (len ga) (len ga + len gb) Reading false). hold 0 (HFXProxy.Whole qa). hold 1 (HFXProxy.Whole qb). openst. openst.
  sendst constr:(1) (XcStart 0 qa ga 0) (mkQinst 0 qa ga 0) (Some 0). upst constr:(1) (XcWrite ga). upst constr:(1) (XsArrive ga). upst constr:(1) (XsTake 0 (Took qa) 0 (len ga) Reading false).
  upst constr:(1) (XsAnswer 0 [y0] false). upst constr:(1) (XsWrite HFXPairEx.got). upst constr:(1) (XcArrive HFXPairEx.got).
  match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => assert (R' : PRun G c d jfresh (t ++ [@PPick F hd_a]) (mkPst (F := F) b u)) end.
  { refine (PR_step F _ _ _ jfresh _ _ _ _ ltac:(eassumption) (PS_pick F _ _ _ _ _ _ hd_a _)). eexists _, _. split; [reflexivity|]. split; [reflexivity|]. split; [left; reflexivity|]. split; [discriminate|]. do 2 (split; [vm_compute; reflexivity|]).
    exact (rsp_part_less _ _ _ [] _ (proj1 (HFFlowEx.broken_off RoleUA EOpen))). }
  match goal with R' : PRun _ _ _ _ (_ ++ [PPick _]) _, R : _ |- _ => clear R end.
  give (XsAnswer 0 [y0] false) [OfHand 0].
  { constructor; [|constructor]. exists hd_a. split; [vm_compute; reflexivity|]. exists HFFlowEx.five_head. reflexivity. }
  down (XsWrite hello). down (XcArrive hello). down (XcRead 0 hello_r 0 (len hello) true MSend). match goal with R : PRun _ _ _ _ _ ?s |- _ => exists s; exact R end.
Qed.
Ltac out_of c := destruct c as [|[|[|c]]]; try lia; reflexivity.
Theorem prompt_fair : exists s, Pair stdd stdu cl2 px cx origin2 eager prompt s /\ Fair cl2 px prompt /\ ~ ActualDesync cl2 px prompt /\ ~ Wrongly_filed cl2 px prompt.
Proof.
  destruct prompt_run as (s & R). apply qa_pair_std in R. exists s. split; [exact R|].
  assert (Fr : Fair cl2 px prompt) by (apply (fairb_right _ _ _ _ _ _ _ 2 _ _ R); [intros c L; out_of c|vm_compute; reflexivity]). split; [exact Fr|]. split.
  - intros N. exact (N (fair_core _ _ _ _ _ _ _ (solid_std _) (solid_std _) (stops_std _) _ _ R Fr)).
  - apply (fair_not_wrong _ _ _ _ _ _ _ (solid_std _) (stops_std _) _ _ R Fr). vm_compute. reflexivity.
Qed.
Theorem prompt_unread : ~ Read_whole cl2 px prompt.
Proof. unfold Read_whole. vm_compute. discriminate. Qed.
Theorem early_wrong : Wrongly_filed cl2 px early.
Proof.
  exists 0, 0, (len hello), 0, y0, (OfHand 0), hd_b, (ClientRequest 1). split; [vm_compute; now left|]. split; [split; [lia|apply Nat.ltb_lt; vm_compute; reflexivity]|].
  split; [split; [vm_compute; now left|split; [apply Nat.leb_le; vm_compute; reflexivity|apply Nat.ltb_lt; vm_compute; reflexivity]]|]. split; [vm_compute; reflexivity|]. split; [apply causedb_right; vm_compute; reflexivity|discriminate].
Qed.
Theorem early_unfair : exists s, Pair stdd stdu cl2 px cx origin2 eager early s /\ ~ Fair cl2 px early.
Proof.
  destruct early_run as (s & R). apply qa_pair_std in R. exists s. split; [exact R|]. intros Fr. apply (fair_not_wrong _ _ _ _ _ _ _ (solid_std _) (stops_std _) _ _ R Fr); [vm_compute; reflexivity|exact early_wrong].
Qed.

(** ** A request of its own *)
Definition asker : program F := mkProgram F (fun v q => v = HFXProxy.Whole q) (fun _ => True) (fun h x => exists n, h_view h = HFXProxy.Read n (ri_rsp x)) (fun _ _ => False) (fun _ => False).
Definition hd_o := mkHand 1 0 0 qa (HFXProxy.Read 0 ok3_r).
Definition borrowed : list (pev F) := [@PDown F (XcStart 0 qa ga 0); @PDown F (XcWrite ga); @PDown F (XsArrive ga); @PDown F (XsTake 0 (Took qa) 0 (len ga) Reading false); @POpen F; @POpen F;
  @PSend F 1 (XcStart 0 qa ga 0) None; @PUp F 1 (XcWrite ga); @PUp F 1 (XsArrive ga); @PUp F 1 (XsTake 0 (Took qa) 0 (len ga) Reading false); @PUp F 1 (XsAnswer 0 [HFXPairEx.x0] false); @PUp F 1 (XsWrite ok3); @PUp F 1 (XcArrive ok3); @PUp F 1 (XcRead 0 ok3_r 0 (len ok3) true MSend);
  @PPick F hd_o; @PGive F (XsAnswer 0 [HFXPairEx.x0] false) [OfHand 0]; @PDown F (XsWrite ok3); @PDown F (XcArrive ok3); @PDown F (XcRead 0 ok3_r 0 (len ok3) true MSend)].
Ltac yes ::= first [reflexivity | discriminate | left; reflexivity | exact fine_a | exact ok3_text | intros z; exact (ok3_reads _ z) | apply persists_iff; split; [reflexivity|left; vm_compute; lia] | apply begins_firstn'; vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; lia | intros _; reflexivity | intros X; discriminate X].
Lemma borrowed_run : exists s, PRun asker cx origin2 jfresh borrowed s.
Proof.
  start asker. down (XcStart 0 qa ga 0). down (XcWrite ga). down (XsArrive ga). down (XsTake 0 (Took qa) 0 (len ga) Reading false). openst. openst.
  match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b [?b0; ?b1]) |- _ => let X := fresh "X" in ev X cx origin2 b1 (XcStart 0 qa ga 0); match type of X with XStep _ _ _ _ ?b' =>
    pose proof (PR_step F G c d jfresh _ _ _ _ R (PS_send F G c d t b [b0] b1 (XcStart 0 qa ga 0) b' [] (mkQinst 0 qa ga 0) None X eq_refl I)) as R'; clear R X; cbn [app List.length] in R' end end.
  upst constr:(1) (XcWrite ga). upst constr:(1) (XsArrive ga). upst constr:(1) (XsTake 0 (Took qa) 0 (len ga) Reading false). upst constr:(1) (XsAnswer 0 [HFXPairEx.x0] false). upst constr:(1) (XsWrite ok3). upst constr:(1) (XcArrive ok3). upst constr:(1) (XcRead 0 ok3_r 0 (len ok3) true MSend).
  pick hd_o. give (XsAnswer 0 [HFXPairEx.x0] false) [OfHand 0].
  { constructor; [|constructor]. exists hd_o. split; [vm_compute; reflexivity|exists 0; reflexivity]. }
  down (XsWrite ok3). down (XcArrive ok3). down (XcRead 0 ok3_r 0 (len ok3) true MSend). match goal with R : PRun _ _ _ _ _ ?s |- _ => exists s; exact R end.
Qed.
Theorem borrowed_wrong : Wrongly_filed cl2 px borrowed /\ origin_of cl2 px borrowed None = Some ProxyOwn.
Proof.
  split; [|reflexivity]. exists 0, 0, (len ok3), 0, HFXPairEx.x0, (OfHand 0), hd_o, ProxyOwn. split; [vm_compute; now left|]. split; [split; [lia|apply Nat.ltb_lt; vm_compute; reflexivity]|].
  split; [split; [vm_compute; now left|split; [apply Nat.leb_le; vm_compute; reflexivity|apply Nat.ltb_lt; vm_compute; reflexivity]]|]. split; [vm_compute; reflexivity|]. split; [|discriminate].
  exists 0, (mkSending 1 (mkQinst 0 qa ga 0) None). split; [apply restsb_right; vm_compute; reflexivity|]. split; vm_compute; reflexivity.
Qed.
Theorem borrowed_secure : exists s, Pair stdd stdu cl2 px cx origin2 asker borrowed s /\ Secure cl2 px 0 by_ok3 borrowed /\ Agreed cl2 px borrowed /\ ~ Fair cl2 px borrowed.
Proof.
  destruct borrowed_run as (s & R). apply qa_pair_std in R. exists s. split; [exact R|]. split; [|split].
  - assert (H : SafeW cl2 px 0 by_ok3 borrowed).
    { split; [|each_down R]. apply (whole_safe _ _ _ _ _ _ _ 0 by_ok3 _ _ R). split; [each_up R|]. split; [|split; [|split; [apply (living_by 2); vm_compute; reflexivity|unfold Consistent; apply dcb_iff; vm_compute; reflexivity]]].
      - intros x src h n r Po Rd. pose proof (put_out_gives _ _ _ Po) as I_. vm_compute in I_. destruct I_ as [I_|[]]. injection I_ as <- <-. vm_compute in Rd. injection Rd as <- <- <-. eexists. split; vm_compute; reflexivity.
      - intros x src h n r Be Rd _. pose proof (put_out_gives _ _ _ (proj1 (began_put _ _ _ _ _ Be))) as I_. vm_compute in I_. destruct I_ as [I_|[]]. injection I_ as <- <-. vm_compute in Rd. injection Rd as <- <- <-. eexists. split; vm_compute; reflexivity. }
    split; [exact H|]. apply (enough_is _ _ _ _ _ _ _ 0 by_ok3 _ _ R H). split; vm_compute; reflexivity.
  - intros h. destruct h as [[|[|c]]|]; (split; [|vm_compute; reflexivity]); (apply endsb_right; [vm_compute; reflexivity|intros g I_; vm_compute in I_; first [contradiction|destruct I_ as [<-|[]]; apply Nat.ltb_lt; vm_compute; reflexivity]]).
  - intros Fr. apply (fair_not_wrong _ _ _ _ _ _ _ (solid_std _) (stops_std _) _ _ R Fr); [vm_compute; reflexivity|exact (proj1 borrowed_wrong)].
Qed.
Theorem borrowed_seen own_ ref_ : own_ <> 0 -> Desync cl2 px own_ ref_ borrowed.
Proof.
  intros N (H & _). destruct borrowed_run as (s & R). apply qa_pair_std in R. destruct (proj1 (whole_safe _ _ _ _ _ _ _ own_ ref_ _ _ R) H) as (_ & Gb & _). destruct (Gb HFXPairEx.x0 (OfHand 0) hd_o 0 ok3_r) as (y & Ny & E).
  - exists (firstn 16 borrowed), ok3, (skipn 17 borrowed). split; [reflexivity|]. split; [vm_compute; now left|vm_compute; lia].
  - vm_compute. reflexivity.
  - vm_compute in Ny. injection Ny as <-. cbn in E. exact (N E).
Qed.

(** ** Not to be told from the connections *)
Local Abbreviation Reach_ := (fun t => exists s, Pair stdd stdu cl2 px cx origin2 copier t s).
Theorem tale_fair : Fair cl2 px (HFXPairEx.tale 0).
Proof. destruct (HFXPairEx.tale_run 0 Nat.lt_0_2) as (s & R). apply qa_pair_std in R. apply (fairb_right _ _ _ _ _ _ _ 2 _ _ R); [intros c L; out_of c|vm_compute; reflexivity]. Qed.
Theorem crossed_actual : ActualDesync cl2 px (HFXPairEx.tale 1).
Proof.
  intros C. pose (t := HFXPairEx.tale 1).
  assert (A : Actual cl2 px t (Answers (down_at false 0) (down_at true 0))) by (refine (J_answers _ _ None (false, 0) (true, 0) (W_for _ HFXPairEx.x0 true false 0 (len ga) _ _)); [vm_compute; now left|vm_compute; reflexivity]).
  assert (A' : Actual cl2 px t (Answers (up_at 1 false 0) (up_at 1 true 0))) by (refine (J_answers _ _ (Some 1) (false, 0) (true, 0) (W_for _ HFXPairEx.x0 true false 0 (len gb) _ _)); [vm_compute; now left|vm_compute; reflexivity]).
  assert (B : Actual cl2 px t (Relays (down_at false 0) (up_at 1 false 0))).
  { apply J_relays. refine (A_rsp cl2 px t HFXPairEx.x0 (OfHand 1) HFXPairEx.hb _ eq_refl). exists (HFXPairEx.before ++ [@PGive F (XsAnswer 0 [HFXPairEx.x0] false) [OfHand 1]]), ok3, [@PDown F (XcArrive ok3); @PDown F (XcRead 0 ok3_r 0 (len ok3) true MSend)]. split; [reflexivity|]. split; [vm_compute; now left|vm_compute; lia]. }
  assert (D : Actual cl2 px t (Relays (up_at 1 true 0) (down_at true (len ga)))).
  { apply J_relays, A_made. refine (M_req cl2 px t (mkSending 1 (mkQinst 0 qb gb 0) (Some 1)) 1 1 (HFXProxy.Whole qb) (firstn 8 t) (skipn 9 t) (len ga) _ eq_refl eq_refl eq_refl _); [vm_compute; now (right; left)|]. left. exists 1, (len gb), true. split; vm_compute; reflexivity. }
  destruct (core_cross _ C _ _ _ _ A B A') as [_ Ro]. pose proof (Ro _ D) as X. vm_compute in X. discriminate X.
Qed.
Theorem wire_unsettled : TRObserve.Unsettled Reach_ (fun t o => conns t = o) (ActualDesync cl2 px) (conns (HFXPairEx.tale 0)).
Proof.
  apply blind_unsettled. destruct (HFXPairEx.tale_run 0 Nat.lt_0_2) as (s & R). destruct (HFXPairEx.tale_run 1 Nat.lt_1_2) as (s' & R'). apply qa_pair_std in R, R'. exists (HFXPairEx.tale 1), (HFXPairEx.tale 0). split; [split; [eauto|reflexivity]|]. split; [split; [eauto|reflexivity]|].
  split; [exact crossed_actual|]. intros N. exact (N (fair_core _ _ _ _ _ _ _ (solid_std _) (solid_std _) (stops_std _) _ _ R tale_fair)).
Qed.

(** Not only by number: the facts of it cannot be had together. *)
Theorem borrowed_actual : ActualDesync cl2 px borrowed.
Proof.
  destruct borrowed_run as (s & R). apply qa_pair_std in R. apply (wrong_actual _ _ _ _ _ _ _ (solid_std _) (solid_std _) (stops_std _) _ _ R); [| |exact (proj1 borrowed_wrong)].
  - intros h. destruct h as [[|[|c]]|]; vm_compute; reflexivity.
  - intros x src h Be H. pose proof (proj2 (began_put _ _ _ _ _ Be)) as I_. vm_compute in I_. destruct I_ as [I_|[]]. injection I_ as <- <-. vm_compute in H. injection H as <-. split.
    + exists 0, (len ga). split; [vm_compute; reflexivity|]. intros i v I_. vm_compute in I_. destruct I_.
    + exists 0, (len ga). vm_compute. reflexivity.
Qed.
