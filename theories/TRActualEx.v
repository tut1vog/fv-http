(** * SD-2.0-VI: handed on while it is still arriving

    The intermediary of [TRWholeEx.early] hands on a response of which only
    the beginning is in.  The HTTP/1.1 instance cannot tell its source and
    answers [Unsettled], whichever request it is handed to.  What happened
    is not in doubt:

    - [early_actual]: handed to the wrong request, it is out of step;
    - [prompt_run], [prompt_fine]: handed to the right one, nothing is,
      and that is had from [TRActual.fed_core], without the response being
      read to its end;
    - [prompt_unread]: the interface asks for that and so stays silent. *)
From Stdlib Require Import String List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFFlowEx HFExpectConnEx HFInterleave HFInterleaveEx HFXRun HFXInst HFXProxy HFXHops HFXLink HFXPairEx HFXOctets QACross XOneView TRJoint TRSync TRDown TRServe TRStory TRStoryEx TRMend QARead QAKeep QAPair QABound TREnds TRBook TRSafe TRPairs TRSurplusEx TRPairsEx TRWhole QAPairEx TRWholeEx TRCommon TRHop TRNumber TRStand TRAcross TRActual.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation F := (h1_front cl2 px).
Local Abbreviation own := 9.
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
  destruct (k_cross _ C _ _ _ _ A B A') as [_ Ro]. pose proof (Ro _ D) as X. vm_compute in X. discriminate X.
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
Lemma prompt_agreed : Agreed cl2 px prompt.
Proof.
  intros h. assert (N : gives_ (hop_ev cl2 px prompt h) = [] \/ files_ (hop_ev cl2 px prompt h) = [] \/ h = None) by (destruct h as [c|]; [right; left|auto]; destruct c as [|[|c]]; reflexivity).
  split; [|destruct h as [[|[|c]]|]; vm_compute; reflexivity]. intros g l s i a z f s' I J L. destruct N as [N|[N|N]]; [rewrite N in I; destruct I|rewrite N in J; destruct J|subst h].
  vm_compute in I, J. destruct I as [I|[]], J as [J|[]]. injection I as <- <- <-. injection J as <- <- <- <- <-. repeat split.
Qed.
Theorem prompt_fine : exists s, Pair stdd stdu cl2 px cx origin2 eager prompt s /\ ~ ActualDesync cl2 px prompt.
Proof.
  destruct prompt_run as (s & R). apply qa_pair_std in R. exists s. split; [exact R|]. intros N. apply N. apply (fed_core stdd stdu cl2 px cx origin2 eager own (solid_std _) (solid_std _) (stops_std _) _ _ R).
  - each_down R.
  - each_up R.
  - intros x src h (t1 & y & t2 & E & I & _) H. assert (I' : In (x, src) (gives (F := F) prompt)) by (rewrite E; unfold gives; rewrite flat_map_app; apply in_or_app; now left). vm_compute in I'. destruct I' as [I'|[]]. injection I' as <- <-. vm_compute in H. injection H as <-.
    split; [eexists; split; vm_compute; reflexivity|]. split.
    + exists 0, (len ga). split; [vm_compute; reflexivity|]. intros q L. apply of_reqb_iff. revert q L. assert (Q : forallb (fun q => of_reqb (up_ev (h_conn hd_a) prompt) q 0) (seq 0 (Nat.max 1 (len ga))) = true) by (vm_compute; reflexivity). rewrite forallb_forall in Q. intros q L. apply Q, in_seq. exact L.
    + intros _ g l s0 Ig _. vm_compute in Ig. destruct Ig as [Ig|[]]. now injection Ig.
  - exact prompt_agreed.
  - intros x src I. vm_compute in I. destruct I as [I|[]]. injection I as <- _. split; [discriminate|apply Nat.leb_le; vm_compute; reflexivity].
Qed.
Theorem prompt_unread : ~ Read_whole cl2 px prompt.
Proof. unfold Read_whole. vm_compute. discriminate. Qed.
