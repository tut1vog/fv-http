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

    - What sets the duty off (HF-F99) is octets, not the way they are
      read: the header section of an expecting HTTP/1.1 request alone in
      [s_in] ([HeadAlone]), whether the server is in [Reading] or has
      taken the header section ([Bodying q]).  So a server that reads
      the whole request at once ([HFSeq.R1_take]) after it had the
      header section alone owes the same answer as one that reads it in
      two parts; one that never had the header section alone (the
      content came with it, RFC 9110 "MAY omit") owes nothing.  The
      refinement: an [R1_take] run with the header section alone in an
      earlier state is compliant only if an answer came first, as the
      staged run is ([direct_take_breaks], [together_ok] in the
      examples).
    - The answer is the current request's (HF-F97): [AnsweredNow] asks
      [s_done = length s_log], that is, every earlier request has its
      group, so what [s_pre] holds was decided for this one
      ([pre_current], [answered_current]); a 100 of the previous
      request, not yet made a group, does not count.
    - When (HF-F98): the events are the header section's arrival
      ([W_arrive]), the decision ([W_early], the response committed to
      [s_left]), the writing ([W_write]), the content's arrival, and
      its consumption ([R1_rest]/[R1_take], which make the record).
      [Owes] has three levels: [ByRead] (decided before the content is
      consumed), [ByArrival] (decided while the header section was
      still alone, that is, before any content came) and [BySent] (and
      written by then: [s_left] empty).  RFC 9110's "MUST NOT wait for
      the content before sending the 100" is about the server's act,
      and we read "send" as the decision and its commitment ([W_early]),
      the octets going out being [W_write] (as HS-F121 keeps decided,
      written and received apart); [BySent] is the stronger reading.
      Whether a server waited is not decidable from its steps alone: the
      content may come while the server is not scheduled.  [ByArrival]
      and [BySent] assume the server takes a step between the header
      section's arrival and the content's; without that assumption only
      [ByRead] is provable, and for it the coverage of "did not wait"
      is partial: deciding before consumption is not "did not wait".
    - [EarlyDec] (HF-F100): an early response is decided on the header
      section alone: a relation [dec] on the request head ([req_head])
      that an external application supplies, as [HFExpect.x_by] does;
      the content is not an input ([req_head_blind]).
    - [ExpectStep]: the step that consumes the content of an expecting
      request (not to a proxy, [proxy_free]) that had its header section
      alone, [Owes] at the chosen level.  [EPath c dec lv] is a run of
      [SStep] whose every step keeps [ExpectStep] and [EarlyDec]
      ([epath_spath], [epath_srun]).  This is the content-consumption
      part of §10.1.1 and §9.3; it is not the whole of Expect.
    - [can_answer]: the duty never blocks a server: in [Bodying q] with
      nothing pending, a 100 is a step, and the run stays compliant.
    - [EJPath] (HF-F101): a run of the whole connection ([HFConn.JStep])
      that carries the server's states; it is a [JRun] and its server
      steps, the same ones, form an [EPath] ([ejpath_jrun],
      [ejpath_epath], [lift_epath]).  The client may wait or not
      (§10.1.1 "MAY proceed").
    - [ConnSettled] (HF-F102): a completion contract on the state a run
      is taken to end in, as HF-III-E's [Settled]: closed, or idle with
      every request answered ([settle_any], [settled_dropped],
      [settled_answered]).  No liveness is claimed.
    - [bodying_next], [halted_fixed]: what the end of the exchange
      decides for the next start.  From [Bodying q] the record, if any,
      is [Took q] with the whole request consumed; the next request is
      read only from [Reading], which is reached only so and only when
      the request lets the connection persist ([MayGoOn]); an early
      final response that closes, or stopping, leaves [Halted], where
      no record is ever made.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFContext HFOctets HFServerRead HFClientRead HFDuplex HFPersist HFRequestFields HFProxy HFSeq HFServerConn HFClientConn HFConn HFExpect.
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

(** ** Where an early answer comes from (HF-F97)

    [s_pre] holds what was decided early, and is emptied only when the
    request's group is made ([W_answer], [W_switch]).  So in a state
    with [s_done s = length (s_log s)], every recorded request is
    answered, and what is in [s_pre] is for the request now being read:
    the server is in [Bodying q] (or has halted).  [pre_current] says so
    of every run, and [answered_current] says that, in [Bodying q], all
    of [s_pre] was decided within this request's stretch. *)
Lemma entry_mode px lim lv m0 z a m z' : Reads1 px lim lv m0 z (Some a) m z' -> m = Halted \/ m = Reading \/ m = Passing.
Proof. intros H. inversion H; subst; intuition. Qed.

Lemma pre_current c s : SRun c sfresh s -> s_done s <= length (s_log s) /\
  (s_pre s <> [] -> s_done s = length (s_log s) -> s_mode s = Halted \/ exists q, s_mode s = Bodying q).
Proof.
  induction 1 as [|s1 s2 _ [Le IH] H]; [split; [cbn; lia|intros N; destruct (N eq_refl)]|].
  destruct H as [y E G|e E Ne|a m z b O Rd En|m z O Rd|a ws w k0 cl O L N Rp T Cc Cd To Sa Pf|a ws w O L N Ls Rp Sw Sq Pf|q_ r_ t_ k_ cl O Lq Mq|v u L O|G|G];
    cbn [s_done s_log s_pre s_mode]; try (split; [exact Le|exact IH]).
  - rewrite length_app. cbn. split; [lia|intros _ X; lia].
  - split; [exact Le|]. intros Np Dn. destruct (IH Np Dn) as [M|[q M]]; rewrite M in Rd; inversion Rd; subst; auto.
    all: right; eexists; reflexivity.
  - assert (Lt : s_done s1 < length (s_log s1)) by (apply nth_error_Some; congruence). split; [lia|]. intros X; destruct (X eq_refl).
  - assert (Lt : s_done s1 < length (s_log s1)) by (apply nth_error_Some; congruence). split; [lia|]. intros X; destruct (X eq_refl).
  - split; [exact Le|]. intros _ _. destruct cl; [left; reflexivity|right; exists q_; exact Mq].
  - split; [exact Le|]. intros _ _. left. reflexivity.
Qed.

(** The stretch of one request: states, newest first, each reading this
    request (in [Reading] before its header section is taken, then in
    [Bodying q]) with the same record. *)
Definition OnReq (q : request) (L : list sconn) (s : sconn) : Prop :=
  Forall (fun t => (s_mode t = Reading \/ s_mode t = Bodying q) /\ s_log t = s_log s) L.

Lemma stretch_start c q l : SPath c l -> forall s ss, l = s :: ss -> s_mode s = Bodying q -> s_done s < length (s_log s) \/
  exists l1 t l2, s :: ss = l1 ++ t :: l2 /\ Forall (fun u => s_mode u = Bodying q /\ s_log u = s_log s) (l1 ++ [t]) /\ s_pre t = [].
Proof.
  induction 1 as [|s1 ss1 s2 P IH H]; intros s ss El M; [injection El as <- <-; discriminate M|]. injection El as E1 E2. subst s2 ss. specialize (IH s1 ss1 eq_refl).
    pose proof (pre_current _ _ (spath_srun _ _ _ P)) as [Le Pc].
    assert (Ext : (s_mode s1 = Bodying q -> s_log s = s_log s1 -> s_done s = s_done s1 -> (s_pre s = s_pre s1 \/ exists x, s_pre s = s_pre s1 ++ [x]) ->
      s_done s < length (s_log s) \/ exists l1 t l2, s :: s1 :: ss1 = l1 ++ t :: l2 /\ Forall (fun u => s_mode u = Bodying q /\ s_log u = s_log s) (l1 ++ [t]) /\ s_pre t = [])).
    { intros M1 L1 D1 _. destruct (IH M1) as [X|(l1 & t & l2 & E & F & Z)]; [left; congruence|right].
      exists (s :: l1), t, l2. split; [rewrite E; reflexivity|]. cbn [app]. split; [|exact Z]. apply Forall_cons; [cbn beta; split; [exact M|reflexivity]|].
      rewrite L1. exact F. }
    revert M Ext. destruct H as [y E G|e E Ne|a m z b O Rd En|m z O Rd|a ws w k0 cl O L N Rp T Cc Cd To Sa Pf|a ws w O L N Ls Rp Sw Sq Pf|q_ r_ t_ k_ cl O Lq Mq|v u L O|G|G];
      intros M Ext; cbn [s_mode s_log s_done s_pre] in *.
    - apply Ext; auto.
    - apply Ext; auto.
    - exfalso. destruct (entry_mode _ _ _ _ _ _ _ _ Rd) as [X|[X|X]]; rewrite X in M; discriminate M.
    - inversion Rd; subst; try congruence.
      all: destruct (s_pre s1) as [|e0 d0] eqn:Z;
        [right; eexists [], _, _; split; [reflexivity|]; split; [repeat constructor; auto|reflexivity]
        |destruct (Nat.eq_dec (s_done s1) (length (s_log s1))) as [D|D]; [|left; lia];
         assert (Z' : s_pre s1 <> []) by (rewrite Z; discriminate); destruct (pre_current _ _ (spath_srun _ _ _ P)) as [_ Pc']; destruct (Pc' Z' D) as [X|[q1 X]]; congruence].
    - destruct cl; [discriminate M|]. right.
      eexists [], _, _.
      split; [reflexivity|]. split; [repeat constructor; exact M|reflexivity].
    - discriminate M.
    - destruct cl; [discriminate M|]. apply Ext; auto. right. eexists. reflexivity.
    - apply Ext; auto.
    - discriminate M.
    - apply Ext; auto.
Qed.

Theorem answered_current c s ss q : SPath c (s :: ss) -> s_mode s = Bodying q -> s_done s = length (s_log s) -> s_pre s <> [] ->
  exists l1 t l2, s :: ss = l1 ++ t :: l2 /\ Forall (fun u => s_mode u = Bodying q /\ s_log u = s_log s) (l1 ++ [t]) /\ s_pre t = [].
Proof.
  intros P M Dn Np. destruct (stretch_start _ _ _ P _ _ eq_refl M) as [X|X]; [lia|exact X].
Qed.

(** ** What an origin server owes (HF-F97 to HF-F100)

    The duty is set off by octets received (HF-F99): at a state [s0] of
    the request's stretch the input is the header section of [q] and
    nothing after it ([HeadAlone]), whether the server has taken the
    header section ([Bodying q], [R1_head]) or not ([Reading]).  It bears
    on the step that makes the record of [q] having read octets past the
    header section, by either path ([R1_rest] or [R1_take]).  What it asks
    is graded ([elevel], HF-F98 and the joint review's second point):

    - [ByRead]: a 100 or a final response for this request was decided
      before the content was consumed;
    - [ByArrival]: it was decided while the header section was still
      alone, before any octet of the content had come;
    - [BySent]: it was decided and written out ([s_left] empty) while the
      header section was still alone.

    "For this request" (HF-F97): [s_done s = length (s_log s)], so that
    [s_pre] holds nothing of an earlier request ([answered_current]).
    The model has no time: it cannot tell a server that waits from a
    network that delivers the content while the server prepares its
    answer.  [ByArrival] and [BySent] are what §10.1.1 asks under the
    scheduling assumption that the server is given a step between the
    arrival of the header section and that of the content; [ByRead] is
    what holds without it. *)
Definition HeadAlone (q : request) (s : sconn) : Prop :=
  Head lenient_req (s_in s) (req_method q, req_target q, req_version q) (req_fields q) [].
Definition HeadBare (q : request) (s : sconn) : Prop := s_mode s = Bodying q /\ HeadAlone q s.
Definition AnsweredNow (s : sconn) : Prop := s_done s = length (s_log s) /\ Answered (s_pre s).

Inductive elevel := ByRead | ByArrival | BySent.

Definition Owes (lv : elevel) (q : request) (ss : list sconn) (s : sconn) : Prop :=
  match lv with
  | ByRead => AnsweredNow s
  | ByArrival => exists l1 t l2, ss = l1 ++ t :: l2 /\ OnReq q (l1 ++ [t]) s /\ HeadAlone q t /\ AnsweredNow t
  | BySent => exists l1 t l2, ss = l1 ++ t :: l2 /\ OnReq q (l1 ++ [t]) s /\ HeadAlone q t /\ AnsweredNow t /\ s_left t = []
  end.

Definition ExpectStep (c : scfg) (lv : elevel) (ss : list sconn) (s' : sconn) : Prop :=
  forall s rest q l1 s0 l2, ss = s :: rest -> ss = l1 ++ s0 :: l2 ->
    k_proxy c = false -> Owed q true -> OnReq q (l1 ++ [s0]) s -> HeadAlone q s0 ->
    s_log s' = s_log s ++ [Took q] -> length (s_in s0) + length (s_in s') < length (s_in s) ->
    Owes lv q ss s.

(** What the request-line and the header fields of a request are: all of
    it but its content and trailers. *)
Definition req_head (q : request) : bytes * bytes * (nat * nat) * list field := (req_method q, req_target q, req_version q, req_fields q).
Lemma req_head_blind m t v fs b tr b' tr' : req_head (mkRequest m t v fs b tr) = req_head (mkRequest m t v fs b' tr').
Proof. reflexivity. Qed.

(** HF-F100: a final response decided early rests on the header section
    alone.  [dec] is the application's choice, an external relation
    registered as such (as [HFExpect.x_by] in HF-III-E); it sees
    [req_head q] and not the content, which has not been read. *)
Definition EarlyDec (dec : bytes * bytes * (nat * nat) * list field -> response -> Prop) (s s' : sconn) : Prop :=
  forall q r t, s_mode s = Bodying q -> s_pre s' = s_pre s ++ [(r, t)] -> interim (rsp_status r) = false -> dec (req_head q) r.

Definition dec_t := bytes * bytes * (nat * nat) * list field -> response -> Prop.

Inductive EPath (c : scfg) (dec : dec_t) (lv : elevel) : list sconn -> Prop :=
| EP_one : EPath c dec lv [sfresh]
| EP_step s ss s' : EPath c dec lv (s :: ss) -> SStep c s s' -> ExpectStep c lv (s :: ss) s' -> EarlyDec dec s s' -> EPath c dec lv (s' :: s :: ss).

Theorem epath_spath c dec lv ss : EPath c dec lv ss -> SPath c ss.
Proof. induction 1 as [|s ss s' _ IH H _ _]; [apply SP_one|exact (SP_step _ _ _ _ IH H)]. Qed.

Corollary epath_srun c dec lv s ss : EPath c dec lv (s :: ss) -> SRun c sfresh s.
Proof. intros P. exact (spath_srun _ _ _ (epath_spath _ _ _ _ P)). Qed.

(** The three levels, each stronger than the one before. *)
Lemma owes_sent_arrival q ss s : Owes BySent q ss s -> Owes ByArrival q ss s.
Proof. intros (l1 & t & l2 & E & O & H & A & _). exists l1, t, l2. auto. Qed.

(** An answer decided while the header section was alone is still there
    when the content is read: [s_pre] is emptied only by a group of the
    log, and the log does not change in the stretch. *)
Lemma onreq_split q l1 t s : OnReq q (l1 ++ [t]) s -> s_log t = s_log s /\ (s_mode t = Reading \/ s_mode t = Bodying q).
Proof. intros F. apply Forall_app in F as [_ F]. inversion F as [|? ? [M L] _]. auto. Qed.

Lemma pre_kept c s s' : SStep c s s' -> s_log s' = s_log s -> s_done s = length (s_log s) ->
  s_done s' = s_done s /\ exists d, s_pre s' = s_pre s ++ d.
Proof.
  intros H L D. destruct H as [y E G|e E Ne|a m z b O Rd En|m z O Rd|a ws w k0 cl O Lf N Rp T Cc Cd To Sa Pf|a ws w O Lf N Ls Rp Sw Sq Pf|q_ r_ t_ k_ cl O Lq Mq|v u Lf O|G|G];
    cbn [s_done s_pre s_log] in *; try (split; [reflexivity|exists []; rewrite app_nil_r; reflexivity]).
  - rewrite D in N. rewrite (proj2 (nth_error_None (s_log s) (length (s_log s))) (Nat.le_refl _)) in N. discriminate N.
  - rewrite D in N. rewrite (proj2 (nth_error_None (s_log s) (length (s_log s))) (Nat.le_refl _)) in N. discriminate N.
  - split; [reflexivity|]. eexists. reflexivity.
Qed.

Lemma path_segment c l1 : forall t l2 s, SPath c (l1 ++ t :: l2) -> hd_error (l1 ++ [t]) = Some s -> Forall (fun u => s_log u = s_log t) l1 ->
  s_done t = length (s_log t) -> s_done s = s_done t /\ exists d, s_pre s = s_pre t ++ d.
Proof.
  induction l1 as [|x l1 IH]; intros t l2 s P Hd F D.
  - cbn in Hd. injection Hd as <-. split; [reflexivity|exists []; rewrite app_nil_r; reflexivity].
  - cbn in Hd. injection Hd as <-. inversion F as [|? ? Lx F1]; subst.
    destruct l1 as [|y l1].
    + cbn in P. inversion P as [|s0 ss0 s' P0 H]; subst. exact (pre_kept _ _ _ H Lx D).
    + cbn [app] in P. inversion P as [|s0 ss0 s' P0 H]; subst. inversion F1 as [|? ? Ly _]; subst.
      destruct (IH t l2 y P0 eq_refl F1 D) as [D1 [d1 E1]].
      destruct (pre_kept _ _ _ H ltac:(congruence) ltac:(rewrite D1, D, Ly; reflexivity)) as [D2 [d2 E2]].
      split; [congruence|]. exists (d1 ++ d2). rewrite E2, E1, app_assoc. reflexivity.
Qed.

Theorem owes_arrival_read c q ss s : SPath c ss -> hd_error ss = Some s -> Owes ByArrival q ss s -> Owes ByRead q ss s.
Proof.
  intros P Hd (l1 & t & l2 & E & O & H & [Dt [e [I A]]]). subst ss.
  destruct (onreq_split _ _ _ _ O) as [Lt _].
  assert (F : Forall (fun u => s_log u = s_log t) l1).
  { apply Forall_app in O as [O _]. revert O. apply Forall_impl. intros u [_ L]. congruence. }
  assert (Hs : hd_error (l1 ++ [t]) = Some s) by (destruct l1; exact Hd).
  destruct (path_segment _ _ _ _ _ P Hs F Dt) as [Ds [d Ep]].
  split; [rewrite Ds, Dt, Lt; reflexivity|]. exists e. split; [rewrite Ep; apply in_or_app; left; exact I|exact A].
Qed.

(** Helpers for the steps that owe nothing *)
Lemma quiet_step c lv ss s' : (forall s rest, ss = s :: rest -> s_log s' = s_log s) -> ExpectStep c lv ss s'.
Proof.
  intros Q s rest q l1 s0 l2 E _ _ _ _ _ L _. rewrite (Q _ _ E) in L.
  apply (f_equal (@length entry)) in L. rewrite length_app in L. cbn in L. lia.
Qed.
Lemma unowed_step c lv ss s' : (forall s rest q, ss = s :: rest -> s_log s' = s_log s ++ [Took q] -> ~ Owed q true) -> ExpectStep c lv ss s'.
Proof. intros U s rest q l1 s0 l2 E _ _ Ow _ _ L _. destruct (U _ _ _ E L Ow). Qed.
Lemma alone_none_step c lv ss s' : (forall q t, In t ss -> ~ HeadAlone q t) -> ExpectStep c lv ss s'.
Proof. intros N s rest q l1 s0 l2 _ E _ _ _ H. destruct (N q s0 ltac:(rewrite E; apply in_or_app; right; left; reflexivity) H). Qed.
Lemma owes_step c lv ss s' : (forall s rest q, ss = s :: rest -> s_log s' = s_log s ++ [Took q] -> Owes lv q ss s) -> ExpectStep c lv ss s'.
Proof. intros O s rest q l1 s0 l2 E _ _ _ _ _ L _. exact (O _ _ _ E L). Qed.
Lemma dec_same dec s s' : s_pre s' = s_pre s -> EarlyDec dec s s'.
Proof. intros E q r t Mq X. rewrite E in X. apply (f_equal (@length _)) in X. rewrite length_app in X. cbn in X. lia. Qed.
Lemma dec_nil dec s s' : s_pre s' = [] -> EarlyDec dec s s'.
Proof. intros E q r t Mq X. rewrite E in X. destruct (s_pre s); discriminate X. Qed.
Lemma dec_interim dec s s' r0 t0 : s_pre s' = s_pre s ++ [(r0, t0)] -> interim (rsp_status r0) = true -> EarlyDec dec s s'.
Proof. intros E Ir q r t Mq X I. rewrite E in X. apply app_inv_head in X. injection X as Er _. subst r. congruence. Qed.

(** ** Role: a proxy owes no 100

    §10.1.1 lets a proxy forward the request without a 100 ("MUST either
    send an immediate response ... or forward the request toward the
    inbound server"); the 100 duty is the origin server's.  A final
    response a proxy decides early still rests on the header section
    ([EarlyDec]). *)
Theorem proxy_free c lv ss s' : k_proxy c = true -> ExpectStep c lv ss s'.
Proof. intros Px s1 rest q l1 s0 l2 _ _ Pf. rewrite Px in Pf. discriminate Pf. Qed.

(** ** The duty never blocks

    In [Bodying q], with nothing pending on the write side and no early
    final response yet, the server can send a 100 to an HTTP/1.1 request:
    the run goes on compliant at any level, still in [Bodying q], now
    answered for this request. *)
Theorem can_answer c dec lv s ss q t r : EPath c dec lv (s :: ss) -> s_mode s = Bodying q -> s_write s = WOpen -> s_left s = [] ->
  s_done s = length (s_log s) -> pre_final (s_pre s) = false -> 1 <= snd (req_version q) ->
  RspOctets rstrict (req_method q) t r CKeep -> rsp_status r = 100 -> says_close (rsp_fields r) = false ->
  exists s', SStep c s s' /\ EPath c dec lv (s' :: s :: ss) /\ s_mode s' = Bodying q /\ s_log s' = s_log s /\ AnsweredNow s'.
Proof.
  intros P M Wo Lf Dn Pf V U St Nc.
  assert (H : SStep c s (mkSconn (s_all s) (s_in s) (s_end s) (s_log s) (if false then Halted else s_mode s) (s_due s) (s_done s) (s_said s) (s_out s) t (if false then WLast else WOpen) (s_pre s ++ [(r, t)]))).
  { apply (W_early c s q r t CKeep false Wo Lf M Dn Pf U ltac:(discriminate)); [|intros E; discriminate E|intros E; discriminate E].
    intros _. auto. }
  eexists. split; [exact H|]. split.
  { apply (EP_step _ _ _ _ _ _ P H); [apply quiet_step; intros s1 rest E; injection E as <- _; reflexivity|].
    apply (dec_interim _ _ _ r t); [reflexivity|]. rewrite St. reflexivity. }
  cbn. split; [exact M|]. split; [reflexivity|]. split; [exact Dn|]. exists (r, t). split; [apply in_or_app; right; left; reflexivity|]. left. unfold is_100. cbn [fst]. rewrite St. reflexivity.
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

(** ** HF-F101: compliant runs of the whole connection

    [EJPath] is a run of [HFConn.JStep] that carries the server's states,
    newest first; each server step of this very run keeps [ExpectStep]
    and [EarlyDec].  It is a [JRun] ([ejpath_jrun]), and the server's
    states it carries are a compliant server run [EPath], the same steps
    and no other ([ejpath_epath]).  The client is as free as RFC 9110
    §10.1.1 leaves it: it may wait for a 100 or send the content at once
    ("MAY proceed to send the content even if it has not yet received a
    response"); [JStep]'s client steps, unchanged, are that freedom, and
    HF-III-E's [HFExpect.WaitOk] stays the contract of a client that
    chooses to wait. *)
Inductive EJPath (c : ccfg) (d : scfg) (dec : dec_t) (lv : elevel) : cconn * sconn -> list sconn -> Prop :=
| EJ_one : EJPath c d dec lv jfresh [sfresh]
| EJ_client k k' s ss : EJPath c d dec lv (k, s) (s :: ss) -> JStep c d (k, s) (k', s) -> EJPath c d dec lv (k', s) (s :: ss)
| EJ_server k s s' ss : EJPath c d dec lv (k, s) (s :: ss) -> JStep c d (k, s) (k, s') -> SStep d s s' ->
    ExpectStep d lv (s :: ss) s' -> EarlyDec dec s s' -> EJPath c d dec lv (k, s') (s' :: s :: ss).

Lemma ejpath_head c d dec lv b ss : EJPath c d dec lv b ss -> exists rest, ss = snd b :: rest.
Proof. induction 1; eexists; reflexivity. Qed.

Theorem ejpath_jrun c d dec lv b ss : EJPath c d dec lv b ss -> JRun c d jfresh b.
Proof. induction 1 as [|k k' s ss _ IH J|k s s' ss _ IH J _ _ _]; [apply JR_here|exact (JR_step _ _ _ _ _ IH J)|exact (JR_step _ _ _ _ _ IH J)]. Qed.

Theorem ejpath_epath c d dec lv b ss : EJPath c d dec lv b ss -> EPath d dec lv ss.
Proof. induction 1 as [|k k' s ss _ IH J|k s s' ss _ IH J H X D]; [apply EP_one|exact IH|exact (EP_step _ _ _ _ _ _ IH H X D)]. Qed.

(** A compliant server run, with a client that has written what the
    server receives, is a compliant run of the connection. *)
Theorem lift_epath c d dec lv k ss : EPath d dec lv ss -> EJPath c d dec lv (k, sfresh) [sfresh] ->
  (forall t, In t ss -> Begins (s_all t) (c_out k) /\ s_end t = EOpen) -> forall s rest, ss = s :: rest -> EJPath c d dec lv (k, s) ss.
Proof.
  intros P K B. induction P as [|s ss s' P IH H X D]; intros s0 rest E; injection E as <- <-; [exact K|].
  assert (B1 : forall t, In t (s :: ss) -> Begins (s_all t) (c_out k) /\ s_end t = EOpen) by (intros t I; apply B; right; exact I).
  apply (EJ_server c d dec lv k s s' ss (IH B1 s ss eq_refl)); [|exact H|exact X|exact D].
  destruct (B s' (or_introl eq_refl)) as [Bs Es]. destruct (B1 s (or_introl eq_refl)) as [_ E0].
  apply J_server; [exact H|exact Bs|]. rewrite E0, Es. apply fin_same.
Qed.

(** ** HF-F102: what a finished connection owes

    As in HF-III-E ([HFExpect.Settled]) and HF-III-G, the duties that ask
    for a later step are a completion contract on the state where a run
    is taken to have ended, not a restriction on any step: a run may stop
    anywhere.  A connection is settled when it is closed, or when it is
    idle between requests with every recorded request answered and
    nothing pending.  So a request whose content the server did not read
    ([R1_drop]), or one it answered early and did not record, ends with
    the connection closed (RFC 9112 §9.3: read the content, or close);
    and a request that got a 100 and whose content was read and recorded
    has its final response, unless the connection closed. *)
Definition Closed (s : sconn) : Prop := s_write s = WShut \/ s_write s = WGone.
Definition ConnSettled (s : sconn) : Prop :=
  Closed s \/ (s_mode s = Reading /\ s_left s = [] /\ s_done s = length (s_log s) /\ s_pre s = [] /\ s_write s = WOpen).

Theorem settle_any c s : exists s', SRun c s s' /\ ConnSettled s'.
Proof.
  destruct (s_write s) eqn:W.
  1-3, 5: eexists; split; [apply (SR_step _ _ _ _ (SR_here _ _)); apply W_shut; rewrite W; discriminate|left; left; reflexivity].
  exists s. split; [apply SR_here|left; right; exact W].
Qed.

Theorem settled_dropped s : ConnSettled s -> s_pre s <> [] \/ s_mode s = Halted \/ s_done s < length (s_log s) \/ s_left s <> [] -> Closed s.
Proof. intros [C|(M & L & D & P & _)] X; [exact C|]. exfalso. destruct X as [X|[X|[X|X]]]; congruence || lia. Qed.

Theorem settled_answered c s : SRun c sfresh s -> ConnSettled s -> ~ Closed s ->
  exists k, Replies (s_log s) (s_said s) (s_out s) k /\ s_pre s = [] /\ s_left s = [].
Proof.
  intros R [C|(M & L & D & P & _)] N; [destruct (N C)|].
  destruct (server_replies _ _ R) as (k & u & U & Rp & _). rewrite L, P, app_nil_r in U. cbn in U. rewrite app_nil_r in U.
  rewrite D, firstn_all in Rp. exists k. rewrite U. auto.
Qed.
