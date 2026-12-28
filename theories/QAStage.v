(** * QA-I, QA-F01 (file QAStage): how far an end has got with a message,
      and where that is lost

    Four facts of a message that is not finished: its octets came in
    ([arrived]); its header section was read ([HFXHeadAt.HeadSpan]); so
    many of its octets were gone over ([HFXRun.spos]); it was answered.

    In HF-X's execution:
    - [arrived_state]: what came in is in the state, and so are the
      reading of the header section and the answer;
    - [body_atomic]: but between the header section and the end of the
      message there is no progress: the place that the server has reached
      changes only by the one event that takes the message whole.  An
      implementation that has consumed a part of a body has nothing in
      HF-X's state that says how much.  The first loss of that fact is in
      the events of HF-X, before any projection.
    In the observation [UHfx.hx]:
    - [arrival_lost], [head_lost], [answer_lost]: the other three are lost
      by the projection: executions that differ in them are seen alike.
    What an extension can not be:
    - [arrival_no_take]: taking what has come in and was not gone over yet
      for the partial take [XOneH1B.bp] is wrong: two requests that come in
      together, in an execution that the protocol allows, are then a
      boundary conflict.  What has come in is not what was read.
    [UHfxHead.hxp] is a right one for the header section. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import XOneView XOneH1Ex XOne XOneDec XOneH1B UHfx UHfxHead.
From FvHttp Require Import Bytes Spec Response HFSeq HFServerRead HFServerConn HFClientConn HFConn HFMulti HFDuplexEx  HFMultiEx HFExpectConnEx HFXRun HFXInst HFXOctets HFXPairEx HFXOctetsEx HFXEndsEx HFXStatusEx HFXHeadAt.
From FvHttp Require XOneH13.
Import ListNotations.
Set Default Goal Selector "!".

(** ** In the execution *)
Definition arrived (t : list xev) : nat := length (ins ToServer t).
Theorem arrived_state c d t b : XRun c d t b -> arrived t = length (s_all (snd b)).
Proof. intros R. unfold arrived. rewrite <- (ins_state ToServer _ _ _ _ R). reflexivity. Qed.

(** While the content of a request is awaited, the place that the server
    has reached changes by the taking of the whole request alone. *)
Theorem body_atomic c d t b e b' q : XRun c d t b -> XStep c d b e b' -> s_mode (snd b) = Bodying q -> spos (snd b') <> spos (snd b) ->
  exists en m due, e = XsTake (length (s_log (snd b))) en (spos (snd b)) (spos (snd b')) m due /\ s_log (snd b') = s_log (snd b) ++ [en].
Proof.
  intros R S M N. pose proof (spos_step _ _ _ _ _ _ R S) as E. destruct (xstep_parts _ _ _ _ _ S) as (_ & Eb & Fa). destruct e; cbn [over] in E; try contradiction.
  - destruct Fa as (-> & -> & _). exists en, m, due. rewrite E. split; [reflexivity|]. rewrite Eb. reflexivity.
  - destruct Fa as (_ & _ & Q). destruct (Q _ M).
Qed.
(** So at no moment is a part of the content gone over. *)
Corollary body_untouched c d t1 i q t2 b1 b : XRun c d t1 b1 -> XRun c d (t1 ++ XsHead i q :: t2) b -> ~ HFXEnds.Taken (t1 ++ XsHead i q :: t2) i -> spos (snd b) = spos (snd b1).
Proof. intros R1 R N. exact (proj1 (untaken_stays _ _ _ _ _ _ _ _ R1 R N)). Qed.

(** ** In the observation *)
Definition Lost {A : Type} (f : list xev -> A -> Prop) : Prop := exists c d t t' b b' a, XRun c d t b /\ XRun c d t' b' /\ hx t = hx t' /\ f t a /\ ~ f t' a.
Theorem arrival_lost : Lost (fun t n => arrived t = n).
Proof.
  destruct sent_run as (b & R). pose proof R as R'. change sent_a with ([XcStart 0 qa ga 0; XcWrite ga] ++ [XsArrive ga]) in R'. destruct (xrun_split _ _ _ _ _ R') as (b0 & R0 & _).
  exists cl2, origin2, sent_a, [XcStart 0 qa ga 0; XcWrite ga], b, b0, (length ga). split; [exact R|]. split; [exact R0|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. vm_compute. discriminate.
Qed.
Lemma left_upto n : exists b, XRun cl2 oe (firstn n left_run) b.
Proof. destruct left_run_ok as (b & R & _). rewrite <- (firstn_skipn n left_run) in R. destruct (xrun_split _ _ _ _ _ R) as (b0 & R0 & _). eauto. Qed.
Theorem head_lost : Lost (fun t i => exists q, In (XsHead i q) t).
Proof.
  destruct (left_upto 4) as (b & R), (left_upto 3) as (b' & R'). exists cl2, oe, (firstn 4 left_run), (firstn 3 left_run), b, b', 0. split; [exact R|]. split; [exact R'|]. split; [vm_compute; reflexivity|].
  split; [eexists; cbn; auto|]. intros (q & I). cbn in I. repeat (destruct I as [I|I]; [discriminate I|]). exact I.
Qed.
(** The octets of an answer given before the request was taken. *)
Theorem answer_lost : Lost (fun t n => length (outs ToClient t) = n).
Proof.
  destruct (left_upto 6) as (b & R), (left_upto 5) as (b' & R'). exists cl2, oe, (firstn 6 left_run), (firstn 5 left_run), b, b', (length ok3). split; [exact R|]. split; [exact R'|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. vm_compute. discriminate.
Qed.

(** ** What has come in is not what was read *)
Definition hxa (t : list xev) : hobs :=
  let s := snd (replay t) in hxp t (if spos s <? length (s_all s) then Some ((spos s, length (s_all s)), Some (length (s_log s)), blankq) else None).
Definition together : list xev := [XcStart 0 qa ga 0; XcWrite ga; XcStart 1 qb gb (length ga); XcWrite gb; XsArrive (ga ++ gb)].
Theorem arrival_no_take : exists b, XRun cl2 origin2 together b /\ HViol (hxa together) /\ ~ HConflict (hx together) /\
  exists b', XRun cl2 origin2 (together ++ [XsTake 0 (Took qa) 0 (length ga) Reading false; XsTake 1 (Took qb) (length ga) (length ga + length gb) Reading false]) b'.
Proof.
  begin. step (XcStart 1 qb gb (length ga)); [side|]. step (XcWrite gb); [side|]. step (XsArrive (ga ++ gb)); [side|]. match goal with R : XRun _ _ _ ?b |- _ => exists b; split; [exact R|] end.
  split; [|split].
  - apply boundary_viol; [hwf|]. left. split; [reflexivity|]. right. eexists. split; [vm_compute; reflexivity|]. intros (y & I & A & L). vm_compute in I. destruct I as [<-|[<-|[]]]; vm_compute in A, L; [lia|discriminate A].
  - intros (C & _). revert C. noconf0.
  - step (XsTake 0 (Took qa) 0 (length ga) Reading false); [side|]. step (XsTake 1 (Took qb) (length ga) (length ga + length gb) Reading false); [side|]. match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.
