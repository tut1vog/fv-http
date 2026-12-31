(** * DELTA-V-C (file PoolApart): one response of an origin is not used by two
      clients, in every execution of the model

    [SKPool.isolation] says it of real sources, if two things hold of each
    connection by itself: [SKPool.DownAgree], the client takes an octet for
    the request that the proxy wrote it for, and [SKPool.UpAgree], the
    response that the proxy read as number [m] lies where the origin has its
    response [m].  Here both are proved for each finite execution of
    [PoolWorld.phist_w].

    - [up_agree], [down_agree] (V-C09): the two;
    - [pool_apart] (V-C10): the isolation.  What is asked is of the
      configuration ([ReqMade.HostOk], a name that is not empty) and of the
      function models ([Contracts], [Expecting]).  Nothing is asked of the
      texts: not the strict grammar of the requests to an origin, and not that
      they keep a connection open, on either side;
    - [real_owner] (V-C10): each of these octets was made by the origin for a
      request that was sent for that request of that client.

    This is about attribution only.  It does not say that the two ends of a
    connection agree on where messages end, nor that all is on record; that
    is [PoolWide], under [Fit_any].  Found and first proved in the work on
    SK-II-B.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require TRRelay TRLinks TRMade1 TRPart1 QARead.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFPersist HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqAgree RespAgree ReuseAgree PartRead PairFacts PairSD.
From IVDelta Require Import DeltaSerial.
From IVPair Require Import PairLined ClientTexts ClientRun GoodText ClientOwn PageAfter PartRun PartSeen PartFull PartText PartHeld PoolView PoolAlone PoolPick PoolMade PoolSides PoolWorld PoolLinked OneLine OneEnd OneRead.
From IVPair Require ClientOwn.
Import ListNotations.
From DMNgxProxy Require Import NgxProxyFacts NgxProxyOctets. From DMNginx Require Import NgxSide NgxFacts. From DMNgxProxy Require Import NgxProxy. From IVPair Require Import PoolUp PoolDown OneEnd PoolLoans. From IVPair Require PoolNgx ClientOwn ClientRun.
From IVWhole Require Import SKPool. From FvHttp Require Import HFClientConn.
From IVWhole Require PoolWide PoolBook.
Set Default Goal Selector "!".
Import ListNotations.
Local Open Scope nat_scope.
Section W.
Variables (cc : nat -> ccfg) (cd1 cd2 : code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Exp : Expecting cd2).
Variables (h : nat -> world) (M : nat).
Hypotheses (H : phist_w cc cd1 cd2 hostv h M) (Do : Domain_p hostv (h M)).
Theorem up_agree c : UpAgree h M c.
Proof.
  intros n v r q K V I F Hq. apply In_nth_error in I as (i & Er).
  destruct (row_at cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do c n v i r K V Er) as ((_ & _ & _ & Fo & _) & e & Ee & (No & _)).
  destruct (got_there h c n v i r V Er) as (g & G & _).
  destruct (got_of cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do c n i _ _ _ _ K G) as (e' & Ee' & _ & Ea & Ez & _).
  pose proof Hq as (B1 & B2). assert (Li : i < length (s_resp (w_or (h n) c))) by (apply nth_error_Some; congruence).
  destruct (PoolBook.resp_later cc cd1 cd2 hostv h M H c n M K (le_n M)) as (x & Ex).
  rewrite Fo. split; [split|exists e; split; [|exact No]]; rewrite Ex; [rewrite length_app; lia|rewrite !upto_more by lia; lia|rewrite nth_error_app1 by lia; exact Ee].
Qed.
Theorem down_agree k : DownAgree (cc k) (h M) k.
Proof.
  intros i p j e (d & a & z & g & fin & Tk & Lp & Pr) Ij Ee.
  destruct (down_reading cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do k) as (pa & Rg).
  destruct (rd_of _ _ _ _ _ Rg M d a z g fin (le_n M) Tk) as (e1 & E1 & _ & Ea & Ez & _).
  assert (d = j) as ->. { apply (PoolNgx.same_resp (q_n (m_cl (w_px (h M)) k)) d j p); [split; [apply nth_error_Some; congruence|lia]|exact Ij]. }
  assert (e1 = e) as -> by congruence.
  pose proof (ln_reads _ _ (linked_all cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do M (le_n M)) k) as Rd.
  destruct Pr as [(x & y & f & Q)|(-> & -> & a' & z' & g' & f' & Hf)].
  - destruct (ClientOwn.rr_rows _ _ _ Rd _ _ Q) as (e2 & E2 & _ & R). unfold ClientOwn.row in R. injection R as R _ _ _. congruence.
  - assert (Ne : c_in (w_cl (h M) k) <> []) by (destruct Hf as (? & ? & ? & ? & ? & ? & ? & ? & _ & X & _); exact X).
    destruct (ClientOwn.look _ _ _ Rd (nd_rows cc cd1 cd2 hostv h M H k M (le_n M)) (at_wire _ _ (nd_at cc cd1 cd2 hostv h M H k M (le_n M))) (ow_waits _ _ (ba_own _ _ _ _ (basic_all _ _ _ _ _ _ M H (le_n M)) k)) Ne) as (e2 & q & os & E2 & _ & N & _).
    congruence.
Qed.
(** Whom the origin made it for. *)
Theorem real_owner L k i p c q : lrun cd1 (ReqLineStep.zs hostv) (w_px (h M)) L -> Used (cc k) (h M) k i p -> Took cd1 hostv h M k p c q ->
  exists m, Answers (h M) c q m /\ nth_error (loans c L) m = Some (k, i).
Proof. intros R U T0. destruct (delivered_for _ _ _ _ _ _ H _ R k i p c q (down_agree k) (up_agree c) U T0) as (m & A & Lo & _). eauto. Qed.
Theorem apart L k i k' i' c m : lrun cd1 (ReqLineStep.zs hostv) (w_px (h M)) L ->
  Contributes cc cd1 hostv h M k i c m -> Contributes cc cd1 hostv h M k' i' c m -> k = k' /\ i = i'.
Proof. intros R. exact (isolation _ _ _ _ _ _ H _ R _ _ _ _ _ _ (down_agree k) (down_agree k') (up_agree c)). Qed.
End W.
Theorem pool_apart (cc : nat -> ccfg) (cd1 cd2 : code) (hostv : bytes) h M k i k' i' c m :
  Contracts cd1 -> Contracts cd2 -> hostv <> [] -> Expecting cd2 -> ReqMade.HostOk hostv -> PoolWorld.phist_w cc cd1 cd2 hostv h M ->
  Contributes cc cd1 hostv h M k i c m -> Contributes cc cd1 hostv h M k' i' c m -> k = k' /\ i = i'.
Proof. intros Ct1 Ct2 Nh Ex Ho H. destruct (world_loans _ _ _ _ h M H) as (L & R & _). exact (apart cc cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H (PoolWide.pool_domain _ _ _ _ _ _ Ct1 Ho H) L k i k' i' c m R). Qed.
