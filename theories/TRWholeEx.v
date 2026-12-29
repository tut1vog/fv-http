(** * SD-2.0-V: the three answers: witnesses (SD2-F06 to SD2-F10)

    - [right_secure], [wrong_desync], [cross_desync]: the executions of
      [TRPairsEx], by the interface of [TRWhole].
    - [early_run]: an intermediary that hands on a response of which only
      the beginning is in, and hands it on for the wrong request.
      [early_unsettled]: no condition of [SafeW] is touched by this, since
      there is no reading yet to name; the answer is that it is not
      settled, and not that it is secure. *)
From Stdlib Require Import String List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFFlowEx HFExpectConnEx HFInterleave HFInterleaveEx HFXRun HFXInst HFXProxy HFXHops HFXLink HFXPairEx HFXOctets QACross XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRSync TRSyncMake TRApart TRWhen TRCore TRDown TRDownEx TRFree TRServe TRServeStay TRReader TRStory TRStoryEx TRMend QARead QAKeep QAPair QABound TRLine TREnds TRBook TRSafe TRPairs TRSurplusEx TREach TRPairsEx TRWhole QAPairEx.
From FvHttp Require QADiffer.
From FvHttp Require HFFlowEx.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation F := (h1_front cl2 px).
Local Abbreviation own := 9.
Local Abbreviation stdd := (std px).
Local Abbreviation stdu := (std origin2).
Theorem right_secure : exists s, Pair stdd stdu cl2 px cx origin2 copier (HFXPairEx.tale 0) s /\ Secure cl2 px own by_ok3 (HFXPairEx.tale 0).
Proof.
  destruct good_safe as (s & R & H & _). exists s. split; [exact R|]. split; [exact H|]. apply (enough_is _ _ _ _ _ _ _ own by_ok3 _ _ R H). split; vm_compute; reflexivity.
Qed.
Theorem wrong_desync : Desync cl2 px own by_ok3 (HFXPairEx.tale 1) /\ Desync cl2 px own by_ok3 whole1.
Proof. split; intros [H _]; [exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 wrong_seen))))) H)|exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 cross_seen))))) H)]. Qed.

(** ** Handed on too soon *)
Definition by_hello (_ : nat) (l : list Init.Byte.byte) : option (bool * nat) := if bytes_eqb (firstn (len hello) l) hello then Some (true, len hello) else None.
Definition hd_b := mkHand 1 0 0 qb (Arriving HFFlowEx.five_head).
Definition eager : program F := mkProgram F (fun v q => v = Whole q) (fun _ => False) (fun h x => exists hd, h_view h = Arriving hd) (fun _ _ => False) (fun _ => False).
Definition begin_ (c : nat) (q : request) (src : nat) : list (pev F) :=
  [@PSend F c (XcStart 0 q (ser q) 0) (Some src); @PUp F c (XcWrite (ser q)); @PUp F c (XsArrive (ser q)); @PUp F c (XsTake 0 (Took q) 0 (len (ser q)) Reading false);
   @PUp F c (XsAnswer 0 [y0] false); @PUp F c (XsWrite HFXPairEx.got); @PUp F c (XcArrive HFXPairEx.got)].
Definition early : list (pev F) :=
  [@PDown F (XcStart 0 qa ga 0); @PDown F (XcWrite ga); @PDown F (XcStart 1 qb gb (len ga)); @PDown F (XcWrite gb); @PDown F (XsArrive (ga ++ gb));
   @PDown F (XsTake 0 (Took qa) 0 (len ga) Reading false); @PDown F (XsTake 1 (Took qb) (len ga) (len ga + len gb) Reading false);
   @PHold F 0 (Whole qa); @PHold F 1 (Whole qb); @POpen F; @POpen F] ++ begin_ 1 qb 1 ++
  [@PPick F hd_b; @PGive F (XsAnswer 0 [y0] false) [OfHand 0]; @PDown F (XsWrite hello); @PDown F (XcArrive hello); @PDown F (XcRead 0 hello_r 0 (len hello) true MSend)].
Lemma hello_reads ro z : ClientSays ro EOpen (B "GET") (hello ++ z) (CRead hello_r z CKeep).
Proof. apply CS_read. exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (hello_text false) z)). Qed.
Ltac text_read r ::= match r with hello_r => constr:(hello) | ok3_r => constr:(ok3) end.
Ltac yes ::= first [reflexivity | discriminate | left; reflexivity | exact fine_a | exact fine_b | exact hello_text | intros z; exact (hello_reads _ z)
  | apply persists_iff; split; [reflexivity|left; vm_compute; lia] | apply begins_firstn'; vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; lia | intros _; reflexivity | intros X; discriminate X].
Lemma early_run : exists s, PRun eager cx origin2 jfresh early s.
Proof.
  start eager. down (XcStart 0 qa ga 0). down (XcWrite ga). down (XcStart 1 qb gb (len ga)). down (XcWrite gb). down (XsArrive (ga ++ gb)).
  down (XsTake 0 (Took qa) 0 (len ga) Reading false). down (XsTake 1 (Took qb) (len ga) (len ga + len gb) Reading false). hold 0 (Whole qa). hold 1 (Whole qb). openst. openst.
  sendst constr:(1) (XcStart 0 qb gb 0) (mkQinst 0 qb gb 0) (Some 1). upst constr:(1) (XcWrite gb). upst constr:(1) (XsArrive gb). upst constr:(1) (XsTake 0 (Took qb) 0 (len gb) Reading false).
  upst constr:(1) (XsAnswer 0 [y0] false). upst constr:(1) (XsWrite HFXPairEx.got). upst constr:(1) (XcArrive HFXPairEx.got).
  match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => assert (R' : PRun G c d jfresh (t ++ [@PPick F hd_b]) (mkPst (F := F) b u)) end.
  { refine (PR_step F _ _ _ jfresh _ _ _ _ ltac:(eassumption) (PS_pick F _ _ _ _ _ _ hd_b _)). eexists _, _. split; [reflexivity|]. split; [reflexivity|]. split; [left; reflexivity|]. split; [discriminate|]. do 2 (split; [vm_compute; reflexivity|]).
    exact (rsp_part_less _ _ _ [] _ (proj1 (HFFlowEx.broken_off RoleUA EOpen))). }
  match goal with R' : PRun _ _ _ _ (_ ++ [PPick _]) _, R : _ |- _ => clear R end.
  give (XsAnswer 0 [y0] false) [OfHand 0].
  { constructor; [|constructor]. exists hd_b. split; [vm_compute; reflexivity|]. exists HFFlowEx.five_head. reflexivity. }
  down (XsWrite hello). down (XcArrive hello). down (XcRead 0 hello_r 0 (len hello) true MSend). match goal with R : PRun _ _ _ _ _ ?s |- _ => exists s; exact R end.
Qed.
(** The response was asked for with the request of exchange 1, and the
    client has it under 0. *)
Theorem early_unsettled : exists s, Pair stdd stdu cl2 px cx origin2 eager early s /\ Unsettled cl2 px own by_hello early /\ ~ Secure cl2 px own by_hello early /\
  Sent_for cl2 px own early hd_b 1 /\ gives (F := F) early = [(y0, OfHand 0)] /\ took_in (down_ev (F := F) early) = [(0, 0, len hello)].
Proof.
  destruct early_run as (s & R). apply qa_pair_std in R. exists s. split; [exact R|].
  assert (H : SafeW cl2 px own by_hello early).
  { split; [|each_down R]. apply (whole_safe _ _ _ _ _ _ _ own by_hello _ _ R). split; [each_up R|]. destruct (given_by early) as [Gb Fi]; [|split; [exact Gb|]; split; [exact Fi|]; split; [apply (living_by 2); vm_compute; reflexivity|unfold Consistent; apply dcb_iff; vm_compute; reflexivity]].
    intros x src I h n r Rd. vm_compute in I. destruct I as [I|[]]. injection I as <- <-. vm_compute in Rd. discriminate Rd. }
  assert (N : ~ Enough cl2 px own by_hello early) by (intros (W & _); vm_compute in W; discriminate W).
  split; [split; assumption|]. split; [intros [_ E]; exact (N E)|]. split; [eexists; split; vm_compute; reflexivity|]. split; vm_compute; reflexivity.
Qed.

(** ** The intermediary reads its own client wrongly (SD2-48) *)
(** It takes one octet more than the request has, and all else it does is
    as it should be; and the other way round. *)
Lemma safe_cuts rd ru G t s ref_ : Solid rd -> Solid ru -> Pair rd ru cl2 px cx origin2 G t s -> SafeW cl2 px own ref_ t -> Cutting (down_ev (F := F) t) /\ forall c, Cutting (up_ev (F := F) c t).
Proof.
  intros Sd Su R [H (D & _)]. split; [exact (book_cutting _ ref_ Sd _ _ _ _ (qa_pair_down _ _ _ _ _ _ _ _ _ R) D)|exact (whole_cutting _ _ _ _ _ _ _ own ref_ Su _ _ R H)].
Qed.
Theorem down_misread ref_ : exists t s, Pair (QADiffer.off px S) (QADiffer.off origin2 (fun n => n)) cl2 px cx origin2 copier t s /\ (forall c, Cutting (up_ev (F := F) c t)) /\ Desync cl2 px own ref_ t.
Proof.
  destruct (both_sides S (fun n => n) (fun n _ => Nat.lt_0_succ n) (fun n H => H)) as (t & s & h & R & _ & D & U & E & _). exists t, s. split; [exact R|]. split.
  - intros [|c]; [now apply U|rewrite E; split; [intros x q []|intros t1 i q t2 Z; destruct t1; discriminate Z]].
  - intros H. pose proof (proj1 (safe_cuts _ _ _ _ _ ref_ (solid_off _ _ (fun n _ => Nat.lt_0_succ n)) (solid_off _ _ (fun n H => H)) R H)) as C. apply D in C. exact (Nat.neq_succ_diag_l _ C).
Qed.
