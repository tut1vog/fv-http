(** * SD-2.0-V: a whole intermediary: witnesses (SD2-48)

    The two executions of [HFXPairEx.tale] and the one of [QACross.whole1]:
    a client asks for two things, the intermediary asks for both, has both
    responses in hand, and answers the first request with one of them.
    HF's rule everywhere, so no request is cut wrongly, and the client
    reads in order what it was sent.

    - [good_safe]: with the right one everything is so.
    - [wrong_seen], [cross_seen]: with the other, on two connections or on
      one, [GivenBack] fails and nothing else does: on every connection
      and on the way down all is as it should be. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFFlowEx HFExpectConnEx HFInterleave HFInterleaveEx HFXRun HFXInst HFXProxy HFXHops HFXLink HFXPairEx HFXOctets QACross XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRSync TRSyncMake TRApart TRWhen TRCore TRDown TRDownEx TRFree TRServe TRServeStay TRReader TRStory TRStoryEx TRMend QARead QAKeep QAPair QABound TRLine TREnds TRBook TRSafe TRPairs TRSurplusEx.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation F := (h1_front cl2 px).
Local Abbreviation lr := (len ok3).
(** How the responses here end. *)
Definition by_ok3 (_ : nat) (l : list Init.Byte.byte) : option (bool * nat) := if bytes_eqb (firstn lr l) ok3 then Some (true, lr) else None.
Local Abbreviation own := 9.
Local Abbreviation tell_ t := (tell cl2 px own t).
Local Abbreviation Pair_ := (Pair (std px) (std origin2) cl2 px cx origin2 copier).
Lemma one_pair (t : list (pev F)) s : PRun copier cx origin2 jfresh t s -> Pair_ t s.
Proof. intros R. apply qa_pair_std. exact R. Qed.
Lemma level_at r0 c d t b : QARead.Run r0 c d t b -> Forall stays t -> Level t.
Proof. intros R S. apply (level_exact _ _ _ _ _ R). now apply stay_no. Qed.
Ltac stays_ := repeat constructor; try discriminate; intros ? [(? & ? & ? & I_)|(? & ? & ? & I_)]; discriminate I_.
(** One connection with what it needs. *)
Lemma sound_by r0 c d t b : QARead.Run r0 c d t b -> boundaryb t = true -> hopb t = true -> Forall stays t -> BoundaryB t /\ HopB t /\ Level t.
Proof. intros R B H S. split; [now apply boundaryb_iff|]. split; [now apply hopb_right|exact (level_at _ _ _ _ _ R S)]. Qed.
Ltac each_up R := intros c; destruct (qa_pair_each _ _ _ _ _ _ _ _ _ c R) as (? & Rb); destruct c as [|[|c]]; apply (sound_by _ _ _ _ _ Rb); first [vm_compute; reflexivity|vm_compute; stays_].
Ltac each_down R := apply (sound_by _ _ _ _ _ (qa_pair_down _ _ _ _ _ _ _ _ _ R)); first [vm_compute; reflexivity|vm_compute; stays_].
(** What was written and began, read off the list. *)
Lemma put_out_gives (t : list (pev F)) x src : Put_out cl2 px t x src -> In (x, src) (gives (F := F) t).
Proof. intros (t1 & y & t2 & -> & I & _). unfold gives in *. rewrite flat_map_app. apply in_or_app. now left. Qed.
Lemma given_by (t : list (pev F)) : (forall x src, In (x, src) (gives (F := F) t) -> forall h n r, read_of cl2 px t src = Some (h, n, r) -> Sent_for cl2 px own t h (ri_group x) /\ exists y, nth_error (reads_in (up_ev (h_conn h) t)) n = Some y /\ rd_final y = true) -> GivenBack cl2 px own t /\ FinalToo cl2 px t.
Proof. intros H. split; intros x src h n r P Rd; [exact (proj1 (H _ _ (put_out_gives _ _ _ P) _ _ _ Rd))|intros _; exact (proj2 (H _ _ (put_out_gives _ _ _ (began_put _ _ _ _ _ P)) _ _ _ Rd))]. Qed.
Theorem good_safe : exists s, Pair_ (HFXPairEx.tale 0) s /\ SafeW cl2 px own by_ok3 (HFXPairEx.tale 0) /\ files (tell_ (HFXPairEx.tale 0)) = [(0, true, lr)].
Proof.
  destruct (HFXPairEx.tale_run 0 Nat.lt_0_2) as (s & R). apply one_pair in R. exists s. split; [exact R|]. split; [|vm_compute; reflexivity]. split; [|each_down R]. apply (whole_safe _ _ _ _ _ _ _ own by_ok3 _ _ R). split; [each_up R|].
  destruct (given_by (HFXPairEx.tale 0)) as [Gb Fi]; [|split; [exact Gb|]; split; [exact Fi|]; split; [apply (living_by 2); vm_compute; reflexivity|unfold Consistent; apply dcb_iff; vm_compute; reflexivity]].
  intros x src I h n r Rd. vm_compute in I. destruct I as [I|[]]. injection I as <- <-. vm_compute in Rd. injection Rd as <- <- <-. split; [eexists; split; vm_compute; reflexivity|eexists; split; vm_compute; reflexivity].
Qed.
(** Each time everything else is as it should be. *)
Definition Only_given (t : list (pev F)) : Prop := (exists s, Pair_ t s) /\ (forall c, BoundaryB (up_ev c t) /\ HopB (up_ev c t) /\ Level (up_ev c t)) /\ DownE cl2 px t /\ Living (tale_of (tell_ t)) /\ Consistent by_ok3 (story_of (tell_ t)) /\ ~ GivenBack cl2 px own t /\ ~ SafeE by_ok3 (tell_ t).
Lemma only_given t s : Pair_ t s -> (forall c, BoundaryB (up_ev c t) /\ HopB (up_ev c t) /\ Level (up_ev c t)) -> DownE cl2 px t -> Living (tale_of (tell_ t)) -> Consistent by_ok3 (story_of (tell_ t)) -> ~ GivenBack cl2 px own t -> Only_given t.
Proof. intros R U Dn L C N. split; [eauto|]. do 5 (split; [assumption|]). intros Sa. apply (whole_safe _ _ _ _ _ _ _ own by_ok3 _ _ R) in Sa as (_ & Gb & _). exact (N Gb). Qed.
Theorem wrong_seen : Only_given (HFXPairEx.tale 1).
Proof.
  destruct (HFXPairEx.tale_run 1 Nat.lt_1_2) as (s & R). apply one_pair in R. apply (only_given _ _ R); [each_up R|each_down R|apply (living_by 2); vm_compute; reflexivity|unfold Consistent; apply dcb_iff; vm_compute; reflexivity|].
  intros Gb. destruct (Gb HFXPairEx.x0 (OfHand 1) HFXPairEx.hb 0 ok3_r) as (y & N & E).
  - exists (HFXPairEx.before ++ [@PGive F (XsAnswer 0 [HFXPairEx.x0] false) [OfHand 1]]), ok3, [@PDown F (XcArrive ok3); @PDown F (XcRead 0 ok3_r 0 lr true MSend)]. split; [reflexivity|]. split; [vm_compute; now left|vm_compute; lia].
  - vm_compute. reflexivity.
  - vm_compute in N. injection N as <-. vm_compute in E. discriminate E.
Qed.
Theorem cross_seen : Only_given whole1.
Proof.
  destruct (proj1 again_run) as (s & R). apply one_pair in R. apply (only_given _ _ R); [each_up R|each_down R|apply (living_by 2); vm_compute; reflexivity|unfold Consistent; apply dcb_iff; vm_compute; reflexivity|].
  intros Gb. destruct (Gb HFXPairEx.x0 (OfHand 1) QACross.h1 1 ok3_r) as (y & N & E).
  - exists QACross.both, ok3, []. split; [reflexivity|]. split; [vm_compute; now left|vm_compute; lia].
  - vm_compute. reflexivity.
  - vm_compute in N. injection N as <-. vm_compute in E. discriminate E.
Qed.
