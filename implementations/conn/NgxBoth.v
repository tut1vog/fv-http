(** * DELTA-IV (B3): beside the safety proof of IV-XV

    [PairSafe.pair_safe] is about nginx + nginx too: a history of states, the
    four lines of it, and the exchanges by their numbers.  Here the domains
    meet:
    - [nginx_both] (B3-08): for each state of that theorem both hold: there is
      no desync in its deeds, and none on the side of [NgxReal.nginx_side],
      which is of the connection between the two alone;
    - [nginx_told]: and each message of that connection that the state says was
      got whole, or put and written whole, is in both.
    The older theorem says more of the client's line and of the relaying, and
    this one of bodies in chunks and of refusals.  Neither is used to prove
    the other.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvHttp Require NgxReqLine.
From NginxFV Require SpecBodyEnd SpecRequestInit SpecTarget SpecChunked.
From FvNgxBridge Require ReqLineStep IVNgxTarget.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyWide NgxProxyChunk.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxPartial NgxLateRun NgxLateNext NgxEarly NgxFate NgxEarlyNext NgxPlace HccWhose NgxSpans.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk NgxContent NgxBodies NgxEnds.
From IVLife Require BodyCount.
From DMJoint Require RoleRun ChunkReads RespHead.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead LineRead Refused RefusedReads NoChunk PassOn BothRefuse ChunkPass BodyPair PartAll ReadEnd BodyAgree.
From IVPair Require PairPlace.
From IVConn Require HandLen.
From FvHttp Require Import TRCommon TRDesync.
From DMSource Require Import EarlyConn EarlyFacts.
From DMAttr Require Import LineCuts ConnBook ConnUnits.
From IVConn Require Import NgxHeads.
From DMJoint Require BodyFacts BodySide.
From IVConn Require Import NgxView.
From DMCommon Require Import Compose.
From IVConn Require Import NgxFront.
From DMCommon Require Import Compose.
From IVConn Require Import NgxOwn.
From DMCommon Require Import Compose.
From FvHttp Require TRDesync TRRelay TRLinkReal.
From DMAttr Require Import ConnRun ConnSide ConnSafe ConnReal ConnDuty.
From IVConn Require Import NgxBook.
From DMCommon Require Import Compose.
From DMCommon Require CommFacts.
From DMCommon Require Hist.
From DMJoint Require PairFacts PairSD BodySD.
From IVPair Require PairSafe.
From IVConn Require Import NgxReal.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation asking := (CF.Line (FC.Up 0) CF.ToServer).
Local Abbreviation answering := (CF.Line (FC.Up 0) CF.ToClient).

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Jt := (joint (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2)).
Local Abbreviation History := (Hist.jo_hist (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Variables (h : nat -> Jt) (M : nat).
Hypotheses (H : History h M) (Do : Domain cd1 cd2 hostv Cl B (h M)).
Theorem nginx_both : ~ TRDesync.Desync (PairSD.Deeds_D cd1 cd2 hostv h M) /\
  exists t g, crun turned made_once t /\ shows t g /\ shown cd1 cd2 hostv (old_as cd1 cd2 hostv (h M)) g /\ TRLinkReal.Same_side (nginx_side cd1 cd2 hostv (old_as cd1 cd2 hostv (h M)) g) (conn_side (px t) (sc t)) /\
    ~ TRRelay.Desync_on (nginx_side cd1 cd2 hostv (old_as cd1 cd2 hostv (h M)) g).
Proof. split; [exact (PairSafe.pair_no_desync _ _ _ _ _ Ct1 Ct2 Nh Ex h M H Do)|]. exact (nginx_real _ _ _ _ _ Ct1 Ct2 Nh Ex _ (old_domain_body _ _ _ _ _ Ct1 _ Do)). Qed.
Local Abbreviation J := (old_as cd1 cd2 hostv (h M)).
Local Abbreviation said := (PairFacts.jsays cd1 cd2 hostv (h M)).
Theorem nginx_told g : shown cd1 cd2 hostv J g ->
  (forall l i a z fin, l = asking \/ l = answering -> a < z -> said (CF.Got l i a z CF.Complete fin) ->
    PairSD.Deeds_D cd1 cd2 hostv h M (TRDesync.Got l a z true) /\ TRRelay.s_deeds (nginx_side cd1 cd2 hostv J g) (TRDesync.Got (way_of l) a z true)) /\
  (forall l i a z fin, l = asking \/ l = answering -> a < z -> said (CF.Put l i a z CF.Complete fin) -> said (CF.Written l z) ->
    PairSD.Deeds_D cd1 cd2 hostv h M (TRDesync.Put l a z TRDesync.Over) /\ TRRelay.s_deeds (nginx_side cd1 cd2 hostv J g) (TRDesync.Put (way_of l) a z TRDesync.Over)) /\
  (forall m n, TRRelay.s_takes (nginx_side cd1 cd2 hostv J g) tt m n -> PairSD.Deeds_D cd1 cd2 hostv h M (TRDesync.Used (answering, m) (BodySD.xid (FC.Up 0) n))).
Proof.
  intros V. pose proof (old_domain_body _ _ _ _ _ Ct1 _ Do) as Db. split; [|split].
  - intros l i a z fin L A G. split; [exact (BodySD.D_got _ M l i a z CF.Complete fin (conj (le_n M) G) A)|exact (old_got _ _ _ _ _ Ct1 Ct2 Nh Ex J g l i a z fin Db V L G)].
  - intros l i a z fin L A P W. split; [exact (BodySD.D_whole _ M l i a z fin (conj (le_n M) P) (conj (le_n M) W) A)|exact (old_put _ _ _ _ _ Ct1 Ct2 Nh Ex J g l i a z fin Db V L P W)].
  - intros m n (i & a & z & gr & fin & G & P & A). exact (BodySD.D_used _ M (FC.Up 0) i n a z gr fin m (conj (le_n M) G) (conj (le_n M) P) A).
Qed.
End PAIR.
