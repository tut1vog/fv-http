(** * SD-2.0-VI: what must stay on its side of [TRPublic.InStep]
      (SD2-F23, SD2-F24)

    Of the older interface and the present one, on the same executions:

    - [right_stays], [prompt_stays]: the right response handed on, read to
      its end or not, is in step.  Of the second the older one says
      nothing: it asks that it was read to its end.
    - [early_stays], [crossed_stays]: the wrong one is not, read or not.
    - [borrowed_stays]: nor is the answer to a request of the
      intermediary's own; the older one calls that [Secure] when the
      number for such requests is a client's.
    - [idle_stays]: nor is a response that answers nothing; and that is out
      of step in fact, though each connection by itself is in order.
    - [ends_stay]: the ends of responses, by what was written
      ([TRCommitEx], [TRBlindEx]).
    - [boast_stays]: the wrong response declared the intermediary's own is
      in step, on the same connections: the declaration is taken at its
      word ([TRTrust]). *)
From Stdlib Require Import String List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFFlowEx HFExpectConnEx HFInterleave HFInterleaveEx HFXRun HFXInst HFXProxy HFXHops HFXLink HFXPairEx HFXOctets QACross XOneView TRJoint TRSync TRDown TRServe TRStory TRStoryEx TRMend QARead QAKeep QAPair QABound TREnds TRBook TRSafe TRPairs TRSurplusEx TRDownEx TRPairsEx TRWhole QAPairEx TRWholeEx TRCommon TRHop TRNumber TRStand TRAcross TROrigin TRActual TRFound TRCause TRCheck TRObserve HSIdle HFXOctetsEx TROnePlace TRLinked TRActualEx TRLinkedEx TREndsEx TRCommitEx TRBlindEx TRTrust TRPublic.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation F := (h1_front cl2 px).
Local Abbreviation stdd := (std px).
Local Abbreviation stdu := (std origin2).
Local Abbreviation ran G t := (exists s, Pair stdd stdu cl2 px cx origin2 G t s).
Theorem right_stays : ran copier (HFXPairEx.tale 0) /\ InStep cl2 px (HFXPairEx.tale 0).
Proof. destruct (HFXPairEx.tale_run 0 Nat.lt_0_2) as (s & R). apply qa_pair_std in R. split; [eauto|]. exact (fair_instep _ _ _ tale_fair). Qed.
Theorem prompt_stays : ran eager prompt /\ InStep cl2 px prompt /\ (forall own ref, ~ Secure cl2 px own ref prompt).
Proof.
  destruct prompt_fair as (s & R & Fr & _). split; [eauto|]. split; [exact (fair_instep _ _ _ Fr)|]. intros own ref [H E]. exact (prompt_unread (proj1 (proj1 (enough_is _ _ _ _ _ _ _ own ref _ _ R H) E))).
Qed.
Lemma not_in_step G t s : Pair stdd stdu cl2 px cx origin2 G t s -> ActualDesync cl2 px t -> ~ InStep cl2 px t.
Proof. intros R D I. exact (public_core _ _ _ _ _ _ _ (solid_std _) (solid_std _) (stops_std _) _ _ R I D). Qed.
Theorem early_stays : ran eager early /\ ActualDesync cl2 px early /\ ~ InStep cl2 px early.
Proof. destruct early_unfair as (s & R & _). split; [eauto|]. split; [exact early_actual|exact (not_in_step _ _ _ R early_actual)]. Qed.
Theorem crossed_stays : ran copier (HFXPairEx.tale 1) /\ ActualDesync cl2 px (HFXPairEx.tale 1) /\ ~ InStep cl2 px (HFXPairEx.tale 1).
Proof. destruct (HFXPairEx.tale_run 1 Nat.lt_1_2) as (s & R). apply qa_pair_std in R. split; [eauto|]. split; [exact crossed_actual|exact (not_in_step _ _ _ R crossed_actual)]. Qed.
Theorem borrowed_stays : ran asker borrowed /\ ActualDesync cl2 px borrowed /\ ~ InStep cl2 px borrowed /\ Secure cl2 px 0 by_ok3 borrowed /\ Agreed cl2 px borrowed.
Proof. destruct borrowed_secure as (s & R & Se & Ag & _). split; [eauto|]. split; [exact borrowed_actual|]. split; [exact (not_in_step _ _ _ R borrowed_actual)|split; assumption]. Qed.
Theorem idle_stays : exists m, (exists s, Pair stdd (std origin_idle) cl2 px cx origin_idle eager (idler m) s) /\ ActualDesync cl2 px (idler m) /\ ~ InStep cl2 px (idler m) /\ TRActual.Fair_hops cl2 px (idler m).
Proof. destruct idle_passed as (m & s & R & Fh & C & _ & N & _). exists m. split; [eauto|]. split; [exact C|]. split; [exact N|exact Fh]. Qed.
Theorem ends_stay : Core (Wire short) /\ Core (Wire left5) /\ ~ Core (Wire head_get) /\ ~ Core (Wire TRBlindEx.blind) /\ forall t r z m, 0 < z <= List.length some_t -> ~ Core (Wire (given5 ++ XcRead 0 r 0 z true m :: t)).
Proof.
  destruct cut_fine as (_ & _ & _ & _ & _ & _ & A). destruct short_left as (_ & _ & _ & _ & B). destruct blind_ends as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & D).
  split; [exact A|]. split; [exact B|]. split; [exact head_still|]. split; [exact D|exact short_claimed].
Qed.
Definition boast : list (pev F) := map (unlabel cl2 px) (HFXPairEx.tale 1).
Theorem boast_stays : ran (boastful cl2 px copier) boast /\ conns (F := F) boast = conns (F := F) (HFXPairEx.tale 1) /\ InStep cl2 px boast.
Proof.
  destruct (HFXPairEx.tale_run 1 Nat.lt_1_2) as (s & R). apply qa_pair_std in R. split; [exists s; exact (unlabel_run _ _ _ _ _ _ _ _ _ R)|]. split; [apply unlabel_conns|]. apply unlabel_step.
  intros h. destruct h as [[|[|c]]|]; (split; [apply boundaryb_iff; vm_compute; reflexivity|]); (split; [apply hopb_right; vm_compute; reflexivity|]); (apply endsb_right; [vm_compute; reflexivity|intros g I_; vm_compute in I_; first [contradiction|destruct I_ as [<-|[]]; apply Nat.ltb_lt; vm_compute; reflexivity]]).
Qed.
