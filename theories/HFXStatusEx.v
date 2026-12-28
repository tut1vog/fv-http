(** * HF-X-III, HFX30 (file HFXStatusEx): the predicates of [HFXStatus] on
      executions

    - [never_consumed]: a request written whole that the server leaves
      unread and closes: [Unconsumed];
    - [read_then_left]: the client writes a request with two octets of
      content; the server reads its header section, answers, gives up the
      content and closes: [GivenUp], with the request written whole.  It
      is [Unread] as well and not [Unconsumed], so [Unread] alone does not
      say that the server never began to read;
    - [held_idle]: an intermediary has read a request whole, and has
      neither sent it on nor answered.  It may still send it
      ([sent_after_all]); once it has recorded that it will not, and
      keeps to it, it never does ([left_idle]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti
  HFMultiEx HFExpectEx HFExpectConnEx HFXRun HFXEvents HFXInst HFXProxy HFXHops HFXPairEx HFXOctets HFXOctetsEx HFXEnds HFXEndsEx HFXFate HFXStatus.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope.

Set Default Goal Selector "!".

Theorem never_consumed : exists b, XRun cl2 origin2 (sent_a ++ closes) b /\ Unconsumed cl2 origin2 (sent_a ++ closes) xa.
Proof.
  destruct unread_closed as (b & R & [A N O] & _). exists b. split; [exact R|]. constructor; [exact A| |exact N| |exact O].
  - intros (q & I). cbn in I. repeat (destruct I as [I|I]; [discriminate I|]). exact I.
  - intros (a & z & I & _). exact I.
Qed.

(** ** The content given up *)
Definition xq := mkQinst 0 q_e (hd_e ++ bd) 0.
Definition ge := mkRinst 0 0 ok3_r ok3 0.
Definition left_run : list xev := [XcStart 0 q_e (hd_e ++ bd) 0; XcWrite (hd_e ++ bd); XsArrive hd_e; XsHead 0 q_e; XsEarly ge false; XsWrite ok3; XsDrop 0 q_e; XsShut; XsGone].
Lemma fine_e : Fine q_e.
Proof. apply fine; vm_compute; reflexivity. Qed.
Lemma left_run_ok : exists b, XRun cl2 oe left_run b /\ snd b = d7.
Proof.
  assert (R : XRun cl2 oe [] jfresh) by apply XR_here. unfold jfresh, cfresh, sfresh in R.
  step (XcStart 0 q_e (hd_e ++ bd) 0).
  { match goal with |- XStep ?c ?d (?k, ?s) _ _ => refine (x_start c d k s q_e _ _ _ fine_e _ _ _) end; yes. }
  step (XcWrite (hd_e ++ bd)); [side|]. step (XsArrive hd_e); [side|].
  step (XsHead 0 q_e). { plain; [split; [reflexivity|split; [reflexivity|exact head_e1]]|exact (fin_same _ _ _ _)|split; reflexivity]. }
  step (XsEarly ge false).
  { plain; [|exact (fin_same _ _ _ _)|].
    - do 4 (split; [reflexivity|]). exists q_e, CKeep. split; [reflexivity|]. split; [exact u200|]. split; [discriminate|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|intros E; discriminate E].
    - do 5 (split; [reflexivity|]). exists q_e. split; [reflexivity|]. exact (Cut_cons _ _ _ _ _ _ u200 (Cut_nil _)). }
  step (XsWrite ok3); [side|]. step (XsDrop 0 q_e). { plain; [split; reflexivity|exact (fin_same _ _ _ _)|split; reflexivity]. }
  step XsShut. { plain; [discriminate|exact (fin_same _ _ _ _)|exact I]. } step XsGone. { plain; [reflexivity|exact (fin_same _ _ _ _)|exact I]. }
  match goal with R : XRun _ _ _ ?b |- _ => exists b; split; [exact R|] end. vm_compute. reflexivity.
Qed.
Theorem read_then_left : exists b, XRun cl2 oe left_run b /\ GivenUp cl2 oe left_run 0 /\ Unread cl2 oe left_run xq /\ ~ Unconsumed cl2 oe left_run xq.
Proof.
  destruct left_run_ok as (b & R & E). exists b. split; [exact R|]. assert (O : Over (Reads ToServer) b) by (left; rewrite E; reflexivity). assert (N : ~ Taken left_run 0) by (intros []).
  assert (G : GivenUp cl2 oe left_run 0).
  { constructor; [exists q_e; cbn; tauto|exact N|eauto|]. exists ge. split; [left; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; auto 10|vm_compute; lia]. }
  split; [exact G|]. split; [constructor; [split; [vm_compute; auto 10|vm_compute; lia]|exact N|eauto]|exact (given_up_consumed _ _ _ xq G)].
Qed.

(** ** Held by an intermediary *)
Local Abbreviation F := (h1_front cl2 px).
Theorem held_idle : exists s s', LRun F copier cx origin2 jfresh (map (LDo F) gone_client) s /\ Idle F (map (LDo F) gone_client) 0 /\
  LRun F copier cx origin2 jfresh (map (LDo F) gone_client ++ [LDo F send_on]) s' /\ Sent F (map (LDo F) gone_client ++ [LDo F send_on]) 0.
Proof.
  destruct gone_run as (s & R & _ & s' & R'). exists s, s'. pose proof (proj1 (l_lift _ _ _ _ _ _ _ R)) as L. pose proof (proj1 (l_lift _ _ _ _ _ _ _ R')) as L'. rewrite map_app in L'.
  split; [exact L|]. split; [split; [exists (Whole qa); left; reflexivity|split; [intros (x & k & v & I & _); exact I|intros (x & src & I & _); exact I]]|]. split; [exact L'|].
  exists (mkSending 0 (mkQinst 0 qa ga 0) (Some 0)), 0, (Whole qa). split; [left; reflexivity|]. split; reflexivity.
Qed.
Theorem left_idle : exists h s, LRun F copier cx origin2 jfresh h s /\ Left F h 0 /\ Idle F h 0 /\ forall h' s', LRun F copier cx origin2 jfresh (h ++ h') s' -> Kept F (h ++ h') -> ~ Sent F (h ++ h') 0.
Proof.
  destruct held_idle as (s & _ & L & (H & N & P) & _). set (h0 := map (LDo F) gone_client) in *. exists (h0 ++ [LLeave F 0]), s.
  assert (Lf : Left F (h0 ++ [LLeave F 0]) 0) by (exists 0, (Whole qa); split; [cbn; tauto|reflexivity]). assert (Ns : ~ Sent F (h0 ++ [LLeave F 0]) 0) by exact N.
  split; [apply LR_leave; [exact L|cbn; lia]|]. split; [exact Lf|]. split; [split; [exact H|split; [exact N|exact P]]|]. intros h' s' R K. exact (left_unsent _ _ _ _ _ _ _ _ _ R Lf Ns K).
Qed.
