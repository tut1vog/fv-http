(** * DELTA-O73-A (file UpOuter): clients that send anything

    The results of [UpApart] for [OuterWorld.phist_o], at each moment of each
    execution.  All is about the executions of the model (DELTA-O96).

    - [responses_same] (O73-01): the response [i] that nginx reads on a
      connection is the response [i] that the origin made on it, with the
      same beginning, and the same end once it was read whole;
    - [transaction] (O73-02): from an answer that was passed on to the
      response of the origin, the attempt and the request of the client;
    - [responses_apart], [octet_from] (O73-03): one response of an origin is
      in one answer to one client at most, by the octets that were written;
    - [outer_agree]: [SKPool.UpAgree] for these executions;
    - [idle_even] (O73-04): a free connection has nothing left on it;
    - [failed_never] (O73-05): what an origin makes for an attempt that was
      given up is never used, however late it comes;
    - [old_filled]: what contributed in the sense of [PoolApart.pool_apart]
      is in an answer in the sense used here;
    - [late_unread] (O73-06): an execution with an early response, a second
      attempt and a late response that nobody reads.

    No conclusion on desynchronisation.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxChunk NgxServe.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyOctets.
From DMJoint Require Import NgxCorr NgxReadsAs ReqMade ReqAgree RespAgree.
From DMJoint Require PairRun PairTwo ServeRun.
From IVPair Require Import ClientRun PoolView PoolLoans PoolWorld PoolLinked RefuseWorld RefuseFacts PoolChunk ChunkWorld ChunkFacts TryConn TryBook TryFacts OuterClient OuterWorld.
From IVPair Require TakenFrom ConnDrawn ServeTwo ChunkTwo WholeWit.
From IVWhole Require Import UpTurn UpApart.
From IVWhole Require SKPool PoolApart.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.

(** ** The executions with any clients *)
Section OUTER.
Variables (rd : nat -> reading) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ho : ReqMade.HostOk hostv) (Ex : Expecting cd2).
Variables (h : nat -> oworld) (M : nat).
Hypotheses (H : phist_o rd cd1 cd2 hostv h M) (Sm : Of_sent (o_px (h M)) Small_chunks).
Local Abbreviation g := (fun n => shown (h n)).
Local Abbreviation E_ n c := (D.s_resp (o_or (h n) c)).
Local Abbreviation con n c := (nth_error (m_cs (o_px (h n))) c).
Local Abbreviation Made := (UpApart.Made hostv).
Local Abbreviation Same := (UpApart.Same hostv).
Local Abbreviation Trun := (trun cd1 (zs hostv)).
Lemma H' : phist_any cd1 cd2 hostv g M. Proof. exact (phist_shown _ _ _ _ _ _ H). Qed.
Lemma base n : n <= M -> Basic_o cd1 cd2 hostv (g n). Proof. exact (outer_base _ _ _ _ _ _ n H). Qed.
Lemma sends n : n <= M -> Sendable hostv (w_px (g n)).
Proof. intros L. refine (put_sendable cd1 cd2 hostv g M n H' L _). exact (proj2 (sendable_sized cd1 cd2 hostv Ct1 (g M) Ho (base _ (le_n M))) Sm). Qed.
Lemma turns n c : n <= M -> Turn cd2 hostv (g n) c. Proof. intros L. exact (turn_all cd1 cd2 hostv Ct1 Ct2 Nh Ex g M n H' L (sends n L) c). Qed.
(** O73-01: each response that nginx read, at any moment, is the one of the
    origin with the same number, at the same octets. *)
Theorem responses_same n c u i r : n <= M -> con n c = Some u -> nth_error (X.u_rd u) i = Some r -> exists e, Same (g n) c i u r e.
Proof. intros L U R. exact (read_is_made cd1 cd2 hostv _ _ _ _ _ (base n L) (turns n c L) U R). Qed.
(** O73-02 *)
Theorem transaction n L T k i c m r : n <= M -> Trun (o_px (h n)) L T -> made_by (g n) k i (Passed c m r) -> m = r /\ exists x e a,
  nth_error (D.s_resp (q_n (m_cl (o_px (h n)) k))) i = Some x /\ Attempt (g n) c r a k /\ X.a_no a = D.e_no x /\ Made (g n) c r e /\
  (forall lo, nth_error (D.s_lives (o_or (h n) c)) r = Some lo -> D.whole (D.l_end lo) /\ first_of cd2 lo = X.a_beg a /\ end_of cd2 lo = X.a_beg a + len (X.a_text a)) /\
  ~ In (End c r k (D.e_no x) FAgain) T /\ forall c' j', Tried (o_px (h n)) c' j' k (D.e_no x) -> (c', j') <> (c, r) -> In (End c' j' k (D.e_no x) FAgain) T.
Proof. intros Ln R I. exact (answer_from cd1 cd2 hostv Ct1 Ct2 Nh _ _ _ _ _ _ _ _ (base n Ln) (sends n Ln) (turns n c Ln) R I). Qed.
(** O73-03 *)
Theorem responses_apart k i k' i' c m : Filled cd1 hostv g M k i c m -> Filled cd1 hostv g M k' i' c m -> k = k' /\ i = i'.
Proof. exact (octets_apart cd1 cd2 hostv Ct1 Ct2 Nh Ex g M k i k' i' c m H' (sends M (le_n M))). Qed.
Theorem octet_from n k p c b y f d : n < M -> Put_at cd1 hostv g n k p c b y f -> In d (TakenFrom.srcs f) -> exists i x r a e,
  nth_error (D.s_resp (q_n (m_cl (o_px (h (S n))) k))) i = Some x /\ ConnDrawn.In_resp (q_n (m_cl (o_px (h (S n))) k)) i p /\ made_by (g (S n)) k i (Passed c r r) /\
  Made (g (S n)) c r e /\ ConnDrawn.In_resp (o_or (h (S n)) c) r (b + d) /\ Attempt (g (S n)) c r a k /\ X.a_no a = D.e_no x.
Proof. intros L. exact (put_from cd1 cd2 hostv Ct1 Ct2 Nh Ex g M n k p c b y f d H' L (sends _ L)). Qed.
Theorem outer_agree c : SKPool.UpAgree g M c.
Proof. exact (up_agree_any cd1 cd2 hostv Ct1 Ct2 Nh Ex g M c H' (sends M (le_n M))). Qed.
(** O73-04 *)
Theorem idle_even n c u : n <= M -> con n c = Some u -> X.u_open u = true -> (forall k, X.tx_on (q_tx (m_cl (o_px (h n)) k)) <> Some c) ->
  len (X.u_rd u) = len (X.u_att u) /\ len (E_ n c) = len (X.u_att u) /\ X.there u = [] /\ D.octz (D.s_wire (o_or (h n) c)) = X.u_got u /\ NgxFacts.waits (o_or (h n) c) = [].
Proof. intros L. exact (idle_clean cd1 cd2 hostv _ _ _ (base n L) (turns n c L)). Qed.
(** O73-05 *)
Theorem failed_never n m L T c j k i f u : n <= m -> m <= M -> Trun (o_px (h n)) L T -> In (End c j k i f) T -> con m c = Some u -> f = FAgain \/ f = FOwn ->
  len (X.u_rd u) = j /\ X.u_used u <= upto (E_ m c) j /\ forall r q, In r (X.u_rd u) -> XO.Holds u r q -> ~ ConnDrawn.In_resp (o_or (h m) c) j q.
Proof.
  intros Le Lm R I U F. destruct (end_stays cd1 cd2 hostv g M n m L T c j k i f H' Le Lm R I) as (L' & T' & R' & _ & _). pose proof (failed_unread cd1 cd2 hostv _ _ _ _ _ _ _ _ _ (base m Lm) (turns m c Lm) R' (in_or_app _ _ _ (or_introl I)) U) as Q.
  assert (Q' : len (X.u_rd u) = j /\ X.u_used u <= upto (E_ m c) j) by (destruct F as [-> | ->]; exact Q). destruct Q' as (Q1 & Q2). split; [exact Q1|]. split; [exact Q2|].
  intros r q Ir Hq Io. apply In_nth_error in Ir as (v & Ir). pose proof (held_in cd1 cd2 hostv _ _ _ _ _ _ (base m Lm) (turns m c Lm) U Ir Hq) as Iv. pose proof (one_place _ _ _ _ Io Iv) as <-. apply nth_error_Some_lt in Ir. lia.
Qed.
End OUTER.

(** ** The executions of [PoolApart] *)
Theorem old_filled cc cd1 cd2 hostv h M k i c m : Contracts cd1 -> ReqMade.HostOk hostv -> phist_w cc cd1 cd2 hostv h M -> SKPool.Contributes cc cd1 hostv h M k i c m -> exists j, Filled cd1 hostv h M k j c m.
Proof.
  intros Ct Ho H (p & q & _ & (n & b & t & i0 & y & f & d & Ln & S & _ & _ & W & Ep & Et & Id & ->) & Io).
  assert (Z : exists j, ConnDrawn.In_resp (q_n (m_cl (w_px (h (Datatypes.S n))) k)) j p).
  { assert (Lp : p < len (NgxFacts.texts (D.s_resp (q_n (m_cl (w_px (h (Datatypes.S n))) k))))).
    { pose proof (TakenFrom.wrote_text _ _ _ _ _ _ W) as Tx. cbn [as_one X.p_n] in Tx. rewrite Tx, length_app. unfold TakenFrom.plain. rewrite length_map. apply nth_error_Some_lt in Et. rewrite Ep. lia. }
    destruct (find_place _ _ Lp) as (j & J). eauto. }
  destruct Z as (j & J). exists j, n, p, b, y, f, d. split; [exact Ln|]. split; [exists t, i0; split; [exact (PtStep _ _ _ _ _ _ _ S W)|auto]|]. auto.
Qed.

(** ** An execution with all of it at once *)
(** nginx answers client 1 from a response that came before the origin had the
    whole request; the HEAD of client 2 is tried on that connection, given up
    and tried on another.  Later the first origin answers it all the same:
    that response is there, and nginx has read none of it. *)
Section WIT.
Import DMJoint.PairRun DMJoint.PairTwo IVPair.WholeWit FvHttp.RRole FvHttp.HFContext.
Variables (ro : rrole) (lv : level).
Local Abbreviation cc := (fun _ : nat => cw ro lv).
Local Abbreviation rfc := (fun k : nat => by_rfc (cc k)).
Theorem late_unread : exists h M L T u, phist_o rfc PairTwo.cdp ServeRun.cds hostb h M /\ Of_sent (o_px (h M)) Small_chunks /\ trun PairTwo.cdp (zs hostb) (o_px (h M)) L T /\
  made_by (shown (h M)) 1 0 (Passed 0 0 0) /\ made_by (shown (h M)) 2 0 (Passed 1 0 0) /\ In (End 0 1 2 0 FAgain) T /\
  nth_error (m_cs (o_px (h M))) 0 = Some u /\ len (X.u_rd u) = 1 /\ X.u_used u <= upto (D.s_resp (o_or (h M) 0)) 1 /\
  exists e a, UpApart.Made hostb (shown (h M)) 0 1 e /\ Attempt (shown (h M)) 0 1 a 2.
Proof.
  destruct (ServeTwo.serve_beside ro lv) as (h & m1 & m2 & M & L & T & H & L1 & L2 & R & _ & (_ & I1 & _) & (_ & _ & _ & _ & _ & Ag & _) & (U & _ & _ & (e & Ie & _ & Ne) & _) & (_ & I2 & _) & _ & Sd).
  pose proof (phist_shown _ _ _ _ _ _ H) as Hs. pose proof (fun c => turn_all PairTwo.cdp ServeRun.cds hostb PairTwo.cdp_contracts ServeRun.cds_contracts ltac:(discriminate) ltac:(intros x []) _ M M Hs (le_n M) Sd c) as Tn. pose proof (outer_base _ _ _ _ _ _ M H (le_n M)) as B.
  exists h, M, L, T, ServeTwo.conn0. split; [exact H|]. split; [exact (proj1 (sendable_sized PairTwo.cdp ServeRun.cds hostb PairTwo.cdp_contracts (shown (h M)) ChunkTwo.host_ok B) Sd)|]. split; [exact R|].
  split; [exact (fact_stays_any _ _ _ _ _ m1 M _ _ _ Hs (Nat.le_trans _ _ _ L1 L2) (le_n M) I1)|]. split; [exact I2|]. split; [exact Ag|]. split; [exact U|]. split; [reflexivity|]. split; [exact (proj2 (failed_unread _ _ _ _ _ _ _ _ _ _ FAgain _ B (Tn 0) R Ag U))|].
  apply In_nth_error in Ie as (i & Ie). pose proof (origin_made _ _ _ _ _ _ _ B (Tn 0) Ie) as Md. pose proof (md_no _ _ _ _ _ Md) as Q. assert (i = 1) as -> by congruence. exists e. destruct (md_for _ _ _ _ _ Md) as (a & k & _ & _ & At & _). exists a. split; [exact Md|].
  destruct (proj1 (end_says _ _ _ _ _ R _ _ _ _ _ Ag)) as (v & b & V & _ & W & _). destruct At as (v' & V' & A & W'). assert (k = 2) as -> by (cbn [shown w_px] in *; congruence). exists v'. auto.
Qed.
End WIT.
