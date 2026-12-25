(** * HF-III-H1: Expect on a persistent connection (HF-R4; RFC 9110 §10.1.1, RFC 9112 §9.3, §9.6)

    HF-III-E ([HFExpect]) gave one exchange, both ends, the duties of
    §10.1.1.  On a connection ([HFServerConn]) a request may now be read
    in two parts: its header section ([HFSeq.R1_head], to [Bodying q]),
    then its content ([HFSeq.R1_rest]), which makes the record; before
    the content the server may answer early ([HFServerConn.W_early]), and
    it may stop reading ([HFSeq.R1_drop]).  This file states what an
    origin server owes on such a run, as a predicate on the run and not
    as a new step relation: the runs are those of [SStep] ([SPath]),
    and a compliant run ([EPath]) is one of them whose steps also keep
    [ExpectStep].

    - [ExpectStep]: an origin server that once had the header section of
      an expecting HTTP/1.1 request bare ([HeadBare], nothing after it:
      the client may be waiting) reads content of that request only
      after a 100 (Continue) or a final response: "MUST NOT wait for the
      content before sending the 100 (Continue) response".  What counts
      as an answer is [HFExpect.Answered]: a 103 does not.  A server
      that had some content with the header section may read on
      ("MAY omit"); one that reads nothing past the header section
      (no content follows) owes nothing; a proxy may forward without a
      100 ([proxy_free]); and stopping ([R1_drop], [W_shut]) is never
      barred.
    - [epath_spath], [epath_srun]: a compliant run is a run of the
      connection; [quiet_step], [not_bodying_step]: the duty bears on
      the one step that reads the content and makes the record.
    - [can_answer]: the duty never blocks a server: in [Bodying q] with
      nothing pending, a 100 is a step, and the run stays compliant.
    - [bodying_next], [halted_fixed]: what the end of the exchange
      decides for the next start.  From [Bodying q] the record, if any,
      is [Took q] with the whole request consumed; the next request is
      read only from [Reading], which is reached only so and only when
      the request lets the connection persist ([MayGoOn]); an early
      final response that closes, or stopping, leaves [Halted], where
      no record is ever made.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFContext HFOctets HFServerRead HFClientRead HFDuplex HFPersist HFRequestFields HFProxy HFSeq HFServerConn HFExpect.
Import ListNotations.

(** ** The runs, with their states, newest first *)
Inductive SPath (c : scfg) : list sconn -> Prop :=
| SP_one : SPath c [sfresh]
| SP_step s ss s' : SPath c (s :: ss) -> SStep c s s' -> SPath c (s' :: s :: ss).

Lemma spath_srun c s ss : SPath c (s :: ss) -> SRun c sfresh s.
Proof.
  remember (s :: ss) as l eqn:El. intros P. revert s ss El.
  induction P as [|s0 ss0 s' P IH H]; intros s1 ss1 El; injection El as E1 E2; subst; [apply SR_here|].
  exact (SR_step _ _ _ _ (IH _ _ eq_refl) H).
Qed.

Lemma srun_spath c s : SRun c sfresh s -> exists ss, SPath c (s :: ss).
Proof.
  induction 1 as [|s1 s2 _ [ss IH] H]; [exists []; apply SP_one|]. exists (s1 :: ss). exact (SP_step _ _ _ _ IH H).
Qed.

(** ** What an origin server owes *)
(** The header section of [q] is in, and nothing after it. *)
Definition HeadBare (q : request) (s : sconn) : Prop :=
  s_mode s = Bodying q /\ Head lenient_req (s_in s) (req_method q, req_target q, req_version q) (req_fields q) [].

(** The step from the newest state of [ss] to [s']: if it makes the
    record of [q] reading octets past the header section, and the header
    section was bare at a state [s0] of the same stretch in [Bodying q],
    then a 100 or a final response was decided before. *)
Definition ExpectStep (c : scfg) (ss : list sconn) (s' : sconn) : Prop :=
  forall s rest q l1 s0 l2, ss = s :: rest -> ss = l1 ++ s0 :: l2 ->
    k_proxy c = false -> Owed q true -> s_mode s = Bodying q ->
    Forall (fun t => s_mode t = Bodying q) l1 -> HeadBare q s0 ->
    s_log s' = s_log s ++ [Took q] -> length (s_in s0) + length (s_in s') < length (s_in s) ->
    Answered (s_pre s).

Inductive EPath (c : scfg) : list sconn -> Prop :=
| EP_one : EPath c [sfresh]
| EP_step s ss s' : EPath c (s :: ss) -> SStep c s s' -> ExpectStep c (s :: ss) s' -> EPath c (s' :: s :: ss).

Theorem epath_spath c ss : EPath c ss -> SPath c ss.
Proof. induction 1 as [|s ss s' _ IH H _]; [apply SP_one|exact (SP_step _ _ _ _ IH H)]. Qed.

Corollary epath_srun c s ss : EPath c (s :: ss) -> SRun c sfresh s.
Proof. intros P. exact (spath_srun _ _ _ (epath_spath _ _ P)). Qed.

(** A step that makes no record owes nothing; nor one from a state not in
    [Bodying]. *)
Lemma quiet_step c ss s' : (forall s rest, ss = s :: rest -> s_log s' = s_log s) -> ExpectStep c ss s'.
Proof.
  intros Q s rest q l1 s0 l2 E _ _ _ _ _ _ L _. rewrite (Q _ _ E) in L.
  apply (f_equal (@length entry)) in L. rewrite length_app in L. cbn in L. lia.
Qed.

Lemma not_bodying_step c s rest s' : (forall q, s_mode s <> Bodying q) -> ExpectStep c (s :: rest) s'.
Proof. intros N s1 rest1 q l1 s0 l2 E _ _ _ M. injection E as <- _. destruct (N q M). Qed.

(** ** Role: a proxy owes nothing here

    §10.1.1 lets a proxy forward the request without a 100 ("MUST either
    send an immediate response ... or forward the request toward the
    inbound server"); the duty above is the origin server's. *)
Theorem proxy_free c ss : k_proxy c = true -> SPath c ss -> EPath c ss.
Proof.
  intros Px. induction 1 as [|s ss s' P IH H]; [apply EP_one|]. apply (EP_step _ _ _ _ IH H).
  intros s1 rest q l1 s0 l2 _ _ Pf. rewrite Px in Pf. discriminate Pf.
Qed.

(** ** The duty never blocks

    In [Bodying q], with nothing pending on the write side and no early
    final response yet, the server can send a 100 to an HTTP/1.1 request:
    the run goes on compliant, still in [Bodying q], now answered. *)
Theorem can_answer c s ss q t r : EPath c (s :: ss) -> s_mode s = Bodying q -> s_write s = WOpen -> s_left s = [] ->
  s_done s = length (s_log s) -> pre_final (s_pre s) = false -> 1 <= snd (req_version q) ->
  RspOctets rstrict (req_method q) t r CKeep -> rsp_status r = 100 -> says_close (rsp_fields r) = false ->
  exists s', SStep c s s' /\ EPath c (s' :: s :: ss) /\ s_mode s' = Bodying q /\ s_log s' = s_log s /\ Answered (s_pre s').
Proof.
  intros P M Wo Lf Dn Pf V U St Nc.
  assert (H : SStep c s (mkSconn (s_all s) (s_in s) (s_end s) (s_log s) (if false then Halted else s_mode s) (s_due s) (s_done s) (s_said s) (s_out s) t (if false then WLast else WOpen) (s_pre s ++ [(r, t)]))).
  { apply (W_early c s q r t CKeep false Wo Lf M Dn Pf U ltac:(discriminate)); [|intros E; discriminate E|intros E; discriminate E].
    intros _. auto. }
  eexists. split; [exact H|]. split; [apply (EP_step _ _ _ _ P H); apply quiet_step; intros s1 rest E; injection E as <- _; reflexivity|].
  cbn. split; [exact M|]. split; [reflexivity|]. exists (r, t). split; [apply in_or_app; right; left; reflexivity|]. left. unfold is_100. cbn [fst]. rewrite St. reflexivity.
Qed.

(** ** What the end of an exchange decides for the next start *)
(** From [Bodying q] a step either stays with [q], or makes the record of
    [q] having consumed the whole request (then [Reading] only if the
    request lets the connection persist), or leaves [Halted]. *)
Theorem bodying_next c s s' q : SStep c s s' -> s_mode s = Bodying q ->
  (s_mode s' = Bodying q /\ s_log s' = s_log s) \/
  (s_log s' = s_log s ++ [Took q] /\ exists cl, Req lenient_req (s_in s) q (s_in s') cl /\
     (s_mode s' = Halted \/ (s_mode s' = Reading /\ MayGoOn (k_proxy c) q cl))) \/
  (s_mode s' = Halted /\ s_log s' = s_log s).
Proof.
  intros H M. destruct H as [y E G|e E Ne|a m z b O Rd En|m z O Rd|a ws w k0 cl O L N Rp T Cc Cd To Sa Pf|a ws w O L N Ls Rp Sw Sq Pf|q_ r_ t_ k_ cl O|v u L O|G|G]; cbn [s_mode s_log s_in].
  - left. auto.
  - left. auto.
  - right; left. rewrite M in Rd. inversion Rd as [| | | | | |q0 r0 cl m0 z0 Rq D|]; subst. split; [reflexivity|]. exists cl. split; [exact Rq|].
    destruct D as [->|[-> G]]; [left; reflexivity|right; auto].
  - rewrite M in Rd. inversion Rd; subst; right; right; auto.
  - destruct cl; cbn; [right; right|left]; auto.
  - right; right. auto.
  - destruct cl; cbn; [right; right|left]; auto.
  - left. auto.
  - right; right. auto.
  - left. auto.
Qed.

(** Once [Halted], no record is ever made: an early final response that
    closes, or a stop before the content, ends the exchanges. *)
Theorem halted_fixed c s s' : SRun c s s' -> s_mode s = Halted -> s_mode s' = Halted /\ s_log s' = s_log s.
Proof.
  induction 1 as [|s1 s2 _ IH H]; intros M; [auto|]. destruct (IH M) as [M1 L1].
  destruct H as [y E G|e E Ne|a m z b O Rd En|m z O Rd|a ws w k0 cl O L N Rp T Cc Cd To Sa Pf|a ws w O L N Ls Rp Sw Sq Pf|q_ r_ t_ k_ cl O Lq Mq|v u L O|G|G]; cbn [s_mode s_log];
    try (split; [first [exact M1|reflexivity]|exact L1]).
  - rewrite M1 in Rd. destruct (halted_stays _ _ _ _ _ _ _ Rd) as (D & _). discriminate D.
  - rewrite M1 in Rd. destruct (halted_stays _ _ _ _ _ _ _ Rd) as (_ & -> & _). auto.
  - destruct cl; cbn; auto.
  - rewrite M1 in Mq. discriminate Mq.
Qed.

(** An early final response that closes the connection halts it, with no
    record of its request: what the client reads for that request is in
    [vgroups], not in [s_said] ([HFMulti]). *)
Theorem early_close_halts c s s' q r t : SStep c s s' -> s_mode s = Bodying q -> s_pre s' = s_pre s ++ [(r, t)] -> s_write s' = WLast ->
  s_mode s' = Halted /\ s_log s' = s_log s.
Proof.
  intros H M Pp Wl. destruct H as [y E G|e E Ne|a m z b O Rd En|m z O Rd|a ws w k0 cl O L N Rp T Cc Cd To Sa Pf|a ws w O L N Ls Rp Sw Sq Pf|q_ r_ t_ k_ cl O|v u L O|G|G];
    cbn [s_mode s_log s_pre s_write] in *.
  1-4, 8-10: apply (f_equal (@length _)) in Pp; rewrite length_app in Pp; cbn in Pp; lia.
  - apply (f_equal (@length _)) in Pp; rewrite length_app in Pp; cbn in Pp; lia.
  - apply (f_equal (@length _)) in Pp; rewrite length_app in Pp; cbn in Pp; lia.
  - destruct cl; [auto|discriminate Wl].
Qed.
