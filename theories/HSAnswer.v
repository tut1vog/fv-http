(** * HS182-HS190 (file HSAnswer): the response direction on the protocol
      line's connection

    HS-IV-F answered the request direction on [HFConn.JRun] with no further
    condition.  This file asks the same question for the responses: does a
    response the client takes for its [i]-th request belong to that
    request?

    The two directions are kept apart on purpose.  The carrier of HS-IV-F
    ([HSJoint.conn_obs]) holds no response data at all
    ([HSJoint.conn_obs_response_blind]), and the representation here holds
    no request octets ([resp_attrib_octet_blind]): neither is read off the
    other.

    - [RespDecided], [RespRead], [RespAttrib], [RespExact] (HS183): what the
      server recorded for an entry, what the client recorded for a request,
      and the two ways of asking that they agree.
    - [conn_said], [conn_reply], [conn_got] (HS182): the records come from
      the run itself ([HFServerConn.server_replies], [server_reply],
      [HFClientConn.client_owner]).
    - [resp_attrib_steady] (HS185): under [HFMulti.Steady] and
      [HFMulti.Framings] both hold, by [HFMulti.conn_responses].
    - [framings_no_refusal], [jrun_steady], [jrun_attrib] (HS186-HS188):
      what those two premises are about, and that on a run whose server
      refused nothing they are not premises at all: [JRun] gives them.
    - [resp_attrib_two] (HS188): the two-request run of [HFMultiEx]
      satisfies the conclusion through [JRun] alone.
    - What is open: a run with a refusal. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti
  HSDomain HSMain HSOct HSTrip HSJoint HFDuplexEx HFMultiEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** HS183: what each end recorded, and what it means for them to agree

    [RespDecided] names the first of the four stages HF-III-D keeps apart
    (decided, begun, written out, received): [s_said] is the group of
    responses the server has decided for its [i]-th entry.  The later
    stages are [HFMulti.Begun], [HFMulti.Written] and the client's own
    record; [resp_stages] below relates them. *)
Definition RespDecided (s : sconn) (i : nat) (r : response) : Prop :=
  exists ws, nth_error (vgroups s) i = Some ws /\ In r ws.
Definition RespRead (k : cconn) (i : nat) (r' : response) : Prop := In (i, r') (c_got k).

(** Every response the client took for its [i]-th request is one the
    server wrote for its [i]-th entry. *)
Definition RespAttrib (k : cconn) (s : sconn) : Prop :=
  forall i r', RespRead k i r' -> exists r, RespDecided s i r /\ SentAs r r'.

(** For a request whose final response the client has read, the responses
    it took are exactly the ones the server wrote, in order. *)
Definition RespExact (k : cconn) (s : sconn) : Prop :=
  forall i, i < c_owner k -> exists ws, nth_error (vgroups s) i = Some ws /\ Forall2 SentAs ws (got_of i (c_got k)).

(** The representation reads no request octets: the request streams and
    the server's input may be anything. *)
Theorem resp_attrib_octet_blind ca ci ce st wt g o1 l1 md1 o2 l2 md2 a1 i1 a2 i2 e lg mo du dn sd so sl sw :
  RespAttrib (mkCconn ca ci ce st wt g o1 l1 md1) (mkSconn a1 i1 e lg mo du dn sd so sl sw [])
  <-> RespAttrib (mkCconn ca ci ce st wt g o2 l2 md2) (mkSconn a2 i2 e lg mo du dn sd so sl sw []).
Proof. unfold RespAttrib, RespRead, RespDecided, vgroups. cbn [c_got s_said s_pre]. reflexivity. Qed.

(** ** HS182: the records come from the run *)
Theorem conn_said c d k s : JRun c d jfresh (k, s) -> exists h u,
  s_out s ++ s_left s = u ++ pre_text (s_pre s) /\ Replies (firstn (s_done s) (s_log s)) (s_said s) u h.
Proof.
  intros R. destruct (conn_ends _ _ _ _ R) as (_ & R2 & _).
  destruct (server_replies _ _ R2) as (h & u & U & P & _). exists h, u. auto.
Qed.

Theorem conn_reply c d k s i ws : JRun c d jfresh (k, s) -> nth_error (s_said s) i = Some ws ->
  exists a w h, nth_error (s_log s) i = Some a /\ Replied a ws w h.
Proof.
  intros R N. destruct (conn_ends _ _ _ _ R) as (_ & R2 & _).
  destruct (server_reply _ _ _ _ R2 N) as (a & w & h & Na & Rp & _). exists a, w, h. auto.
Qed.

Theorem conn_got c d k s i r : JRun c d jfresh (k, s) -> RespRead k i r ->
  HFClientConn.Owns (c_role c) (c_sent k) i r.
Proof.
  intros R I. destruct (conn_ends _ _ _ _ R) as (R1 & _). exact (client_owner _ _ _ _ R1 I).
Qed.

(** ** HS185: the attribution under the premises the protocol line uses *)
Theorem resp_attrib_steady c d k s : Steady c d (k, s) -> Framings k s ->
  RespAttrib k s /\ RespExact k s.
Proof.
  intros Sy F. destruct (conn_responses _ _ _ _ Sy F) as [A E]. split.
  - intros i r' I. destruct (A i r' I) as (ws & r & W & In1 & V). exists r. split; [exists ws; auto|exact V].
  - intros i L. exact (E i L).
Qed.

(** ** HS184: answered, waiting, interim, and over *)
Definition Answered (k : cconn) (i : nat) : Prop := i < c_owner k.
Definition Waiting (k : cconn) (i : nat) : Prop := c_owner k <= i < length (c_sent k).

(** A request whose final response has not been read has only interim
    responses against it ([HFClientConn.KInv]'s [ki_final]). *)
Theorem resp_waiting_interim c d k s i r q : JRun c d jfresh (k, s) -> RespRead k i r ->
  nth_error (c_sent k) i = Some q -> ~ Answered k i -> is_final q r = false.
Proof.
  intros R I Nq Na. destruct (conn_ends _ _ _ _ R) as (R1 & _).
  pose proof (krun_inv _ _ _ (cfresh_inv c) R1) as Inv.
  destruct (is_final q r) eqn:F; [|reflexivity].
  destruct (Na (ki_final _ _ Inv i r q I Nq F)).
Qed.

(** Once the write side is no longer open the server attributes no further
    response: [W_answer] and [W_switch] both need [s_write s = WOpen]. *)
Theorem resp_closed_no_answer d s s' : s_write s <> WOpen -> SStep d s s' ->
  s_said s' = s_said s /\ s_done s' = s_done s.
Proof. intros W H. destruct H; cbn [s_said s_done]; auto; contradiction. Qed.

(** ** HS186, HS187: what [Steady] and [Framings] are about *)
(** HS-O44c: no entry was refused, and none is the connection's own 408
    ([HFSeq.Idled]): every entry is a request that was taken. *)
Definition NoRefusal (s : sconn) : Prop := forall i a, nth_error (s_log s) i = Some a -> exists q, a = Took q.

Lemma no_refusal_grows s s' : Grows (s_log s) (s_log s') -> NoRefusal s' -> NoRefusal s.
Proof. intros G N i a E. exact (N i a (grows_nth _ _ _ _ G E)). Qed.

Lemma sstep_log d s s' : SStep d s s' -> Grows (s_log s) (s_log s').
Proof. intros H. destruct H; cbn [s_log]; try apply grows_refl. apply grows_snoc. Qed.

Lemma jstep_log c d b b' : JStep c d b b' -> Grows (s_log (snd b)) (s_log (snd b')).
Proof. intros [k k' s S B _|k s s' S B _]; cbn [snd]; [apply grows_refl|exact (sstep_log _ _ _ S)]. Qed.

(** HS187: [Framings] constrains refused entries (and the connection's own
    408) only, so a run that refused nothing satisfies it. *)
Theorem framings_no_refusal k s : NoRefusal s -> Framings k s.
Proof. intros N i a m q E Fa _. destruct (N i a E) as (q0 & ->). discriminate Fa. Qed.

(** HS186: what [Steady] adds to the server's own bookkeeping is that it
    has not answered more entries than the client sent requests.  Without
    a refusal every entry has a request of the client's at its place
    ([HFConn.conn_requests]), so the run itself gives the bound. *)
Theorem conn_log_sent c d k s : JRun c d jfresh (k, s) -> NoRefusal s ->
  length (s_log s) <= length (c_sent k).
Proof.
  intros R N. destruct (Nat.le_gt_cases (length (s_log s)) (length (c_sent k))) as [L|L]; [exact L|exfalso].
  assert (Ni : exists a, nth_error (s_log s) (length (c_sent k)) = Some a).
  { destruct (nth_error (s_log s) (length (c_sent k))) as [a|] eqn:E; [exists a; reflexivity|].
    apply nth_error_None in E. lia. }
  destruct Ni as (a & Na). destruct (N _ _ Na) as (q & ->).
  destruct (conn_requests _ _ _ _ _ _ R Na) as (q0 & Nq & _).
  assert (Lq : length (c_sent k) < length (c_sent k)) by (apply nth_error_Some; rewrite Nq; discriminate).
  lia.
Qed.

Theorem conn_done_sent c d k s : JRun c d jfresh (k, s) -> NoRefusal s ->
  s_done s <= length (c_sent k).
Proof.
  intros R N. destruct (conn_ends _ _ _ _ R) as (_ & R2 & _).
  destruct (conn_said _ _ _ _ R) as (h & u & _ & P).
  pose proof (said_done _ _ R2) as Ls. pose proof (replies_length _ _ _ _ P) as Lr.
  rewrite length_firstn in Lr.
  pose proof (Nat.le_min_r (s_done s) (length (s_log s))) as Lm.
  pose proof (conn_log_sent _ _ _ _ R N) as Lc. lia.
Qed.

(** ** HS188: the response attribution with [JRun] as the only premise,
       on a run whose server refused nothing *)
Theorem jrun_steady_run c d b : JRun c d jfresh b -> NoRefusal (snd b) -> Steady c d b.
Proof.
  induction 1 as [|b b' R IH S1]; intros N.
  - apply SY_here.
  - refine (SY_step _ _ _ _ (IH _) S1 _).
    + exact (no_refusal_grows _ _ (jstep_log _ _ _ _ S1) N).
    + destruct b' as (k', s'). cbn [fst snd] in *.
      exact (conn_done_sent c d k' s' (JR_step _ _ _ _ _ R S1) N).
Qed.

Corollary jrun_steady c d k s : JRun c d jfresh (k, s) -> NoRefusal s -> Steady c d (k, s).
Proof. intros R N. exact (jrun_steady_run c d (k, s) R N). Qed.

Theorem jrun_attrib c d k s : JRun c d jfresh (k, s) -> NoRefusal s ->
  RespAttrib k s /\ RespExact k s.
Proof.
  intros R N.
  exact (resp_attrib_steady _ _ _ _ (jrun_steady _ _ _ _ R N) (framings_no_refusal _ _ N)).
Qed.

(** The two-request run reaches the conclusion through [JRun] alone. *)
Theorem resp_attrib_two :
  JRun cl2 origin2 jfresh (two_k, two_s) /\ NoRefusal two_s /\
  RespAttrib two_k two_s /\ RespExact two_k two_s /\ c_owner two_k = 2.
Proof.
  destruct two_done as (Sy & _ & O). pose proof (steady_run _ _ _ Sy) as R.
  assert (N : NoRefusal two_s).
  { unfold NoRefusal, two_s. cbn [s_log]. intros i a E.
    destruct i as [|[|[|i]]]; cbn in E; try discriminate E; injection E as <-; eauto. }
  destruct (jrun_attrib _ _ _ _ R N) as [A E].
  split; [exact R|]. split; [exact N|]. split; [exact A|]. split; [exact E|exact O].
Qed.

(** ** HS189: what is proved, and what is not

    Two sufficient conditions are now on record: [Steady] with [Framings]
    (the protocol line's own, HS185), and a run whose server refused
    nothing (HS188).  Neither is shown necessary, and the second is
    strictly stronger than what [Framings] needs: a refusal whose recorded
    method agrees with the client's on HEAD-ness satisfies [Framings]
    too. *)
Definition k_get : cconn := mkCconn [] [] EOpen [q_of (B "GET")] [] [] [] [] MSend.
Definition k_head : cconn := mkCconn [] [] EOpen [q_of (B "HEAD")] [] [] [] [] MSend.
Definition s_ref_get : sconn := mkSconn [] [] EOpen [Refused 400 (B "GET")] Halted false 0 [] [] [] WOpen [].
Definition s_two_ref : sconn :=
  mkSconn [] [] EOpen [Refused 400 (B "GET"); Refused 400 (B "GET")] Halted false 0 [] [] [] WOpen [].

Theorem framings_without_no_refusal : ~ NoRefusal s_ref_get /\ Framings k_get s_ref_get.
Proof.
  split.
  - intros N. destruct (N 0 _ eq_refl) as (q & X). discriminate X.
  - intros i a m q E Fa Q. unfold s_ref_get, k_get in *. cbn [s_log c_sent] in E, Q.
    destruct i as [|i]; cbn in E, Q; [|destruct i; discriminate E].
    injection E as <-. injection Fa as <-. injection Q as <-. vm_compute. reflexivity.
Qed.

(** A refusal is where the two conditions can fail: the recorded method
    need not be the client's ([Framings] fails), and an entry need not
    have a request of the client's at its place (the log can be longer
    than the client's request list; see [log_length_unbounded] below,
    which is **not** [Steady] failing).  Both are shown here as states,
    not as runs: whether a [JRun] reaches them is open (HS-O38, HS-O39a,
    HS-O39b), so neither is a smuggling witness, and neither says that
    [NoRefusal] is necessary on a reachable run. *)
Theorem framings_can_fail : ~ Framings k_head s_ref_get.
Proof.
  intros F. pose proof (F 0 (Refused 400 (B "GET")) (B "GET") (q_of (B "HEAD")) eq_refl eq_refl eq_refl) as E.
  vm_compute in E. discriminate E.
Qed.

(** ** HS190: the two directions of one run, side by side

    The request direction needs nothing beyond the run ([HSJoint.hs_conn_no]);
    the response direction, as proved here, needs the run to have no
    refusal.  The two statements are about different carriers and neither
    is derived from the other. *)
Theorem hs_conn_both c d k s : JRun c d jfresh (k, s) -> NoRefusal s ->
  ~ ChainSmuggling (conn_obs k s) 0 /\ ~ ChainSmuggling (conn_obs_out k s) 0 /\
  RespAttrib k s /\ RespExact k s.
Proof.
  intros R N. split; [exact (hs_conn_no _ _ _ _ R)|].
  split; [exact (hs_conn_out_no _ _ _ _ R)|].
  exact (jrun_attrib _ _ _ _ R N).
Qed.

(** The request direction holds on every run, refusal or not. *)
Theorem hs_conn_request_any c d k s : JRun c d jfresh (k, s) -> ~ ChainSmuggling (conn_obs k s) 0.
Proof. exact (hs_conn_no c d k s). Qed.

(** ** HS-F89: the stages of a response, kept apart

    [RespDecided] is the server's decision, [HFMulti.Begun] and
    [HFMulti.Written] are how much of it has gone out, [RespRead] is the
    client's record.  For a request whose final response the client has
    read, all of them hold; nothing here says they coincide in general. *)
Theorem resp_stages c d k s i : Steady c d (k, s) -> Framings k s -> reads k -> i < c_owner k ->
  HFMulti.Decided s i /\ HFMulti.Begun s i /\ HFMulti.Written s i /\ (exists r, RespRead k i r).
Proof.
  intros Sy F Rk L.
  pose proof (received_written c d k s i Sy F Rk L) as W.
  split; [exact (received_decided c d k s i Sy F L)|].
  split; [exact (written_begun _ _ W)|].
  split; [exact W|exact (received_recorded c d k s i Sy F L)].
Qed.

(** HS-F91: the write side being over stops further decisions, not further
    octets: what was decided last may still be going out. *)
Theorem resp_closed_may_write : exists (d : scfg) s s',
  s_write s <> WOpen /\ SStep d s s' /\ s_out s' <> s_out s /\ s_said s' = s_said s.
Proof.
  exists origin2, (mkSconn [] [] EOpen [] Halted false 0 [] [] [x61] WLast []).
  eexists. split; [cbn; discriminate|].
  split.
  - apply (W_write _ _ [x61] []); cbn; [reflexivity|auto].
  - cbn. split; [discriminate|reflexivity].
Qed.

(** ** HS-F90 and HS-F96: the response-group octets, as the protocol line
       gives them

    [HFMulti.group_interval] (HF #662) already puts the same octets [w] in
    both ends' accounts for a completed group.  [RespSpan] carries that
    interval **with the number of the group it belongs to**: the offsets
    alone would lose the correspondence the interval is about (HS-F96).
    Everything [group_interval] gives is kept here: the group's number [i],
    the texts and replies of the groups before it, the client's [i]-th
    request, the server's [i]-th record and its responses, and the same
    octets [w] in the server's written stream and in what the client has
    taken in.  HS has built nothing on it yet, and a single response
    inside the group still has no interval of its own. *)
Definition RespSpan (k : cconn) (s : sconn) (i a b : nat) : Prop :=
  exists v0 w t t' q ent ws h h',
    c_all k = v0 ++ w ++ t ++ c_in k /\ s_out s = v0 ++ w ++ t' /\
    GTexts (firstn i (c_sent k)) (firstn i (s_said s)) v0 /\
    Replies (firstn i (s_log s)) (firstn i (s_said s)) v0 CKeep /\
    nth_error (c_sent k) i = Some q /\ nth_error (s_log s) i = Some ent /\
    nth_error (s_said s) i = Some ws /\
    Wrote (req_method q) (offers_upgrade q) ws w false h /\ Replied ent ws w h' /\
    a = length v0 /\ b = length v0 + length w.

Theorem resp_group_span c d k s i : Steady c d (k, s) -> Framings k s -> reads k -> i < c_owner k -> i < s_done s ->
  exists a b, RespSpan k s i a b /\ a <= b.
Proof.
  intros Sy F Rk L Ld.
  destruct (group_interval _ _ _ _ _ Sy F Rk L Ld)
    as (v0 & w & t & t' & q & ent & ws & h & h' & Ec & Eo & Gt & Rp & Nq & Ne & Nw & Wr & Rd).
  exists (length v0), (length v0 + length w). split; [|lia].
  exists v0, w, t, t', q, ent, ws, h, h'.
  split; [exact Ec|]. split; [exact Eo|]. split; [exact Gt|]. split; [exact Rp|].
  split; [exact Nq|]. split; [exact Ne|]. split; [exact Nw|]. split; [exact Wr|].
  split; [exact Rd|]. split; reflexivity.
Qed.

(** ** HS-F88: the two counts [Steady] and the log length speak about

    [log_length_unbounded] shows a state whose log is longer than the
    client's request list.  That is **not** [Steady] failing: in the same
    state the server has decided nothing, so [Steady]'s own bound,
    [s_done <= length (c_sent)], holds.  The two counts are different, and
    only the first is at stake here. *)
Theorem log_length_unbounded : length (s_log s_two_ref) > length (c_sent k_get) /\ ~ NoRefusal s_two_ref.
Proof.
  split; [vm_compute; lia|]. intros N. destruct (N 0 _ eq_refl) as (q & X). discriminate X.
Qed.

Theorem two_ref_meets_steady_bound : s_done s_two_ref <= length (c_sent k_get).
Proof. vm_compute. lia. Qed.
