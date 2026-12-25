(** * HS273a: an invariant that allows the connection's own record to cross

    [HFMulti.MInv] is preserved on the client's side with no count bound
    at all ([HSFree.client_step_free]), and on the server's side the bound
    is used for one thing only: that the entry the server is about to
    answer has a request of the client's at the same index
    ([HFMulti.group_client] then reads the group as that request's method
    reads it).  The one entry that can have no request is the
    connection's own 408 ([HFSeq.Idled]), which sits at index [length
    (c_sent k)] ([HSFree.answer_has_request]).

    So the invariant to carry is [HFMulti.Ahead] with one more case: the
    text ahead of the client is the group the server decided for the
    connection's own record, at an index where the client has not
    registered a request.  [Crossing] below is that case, written with
    exactly what [HFMulti.ahead_some] and [HFMulti.group_client] need, so
    that while the client has taken nothing of that group, the moment it
    does register a request there ([HFClientConn.K_start]) the case turns
    back into [Ahead]'s second branch — that is [crossing_ahead].

    What the client may have taken of that group is the point where
    HS273c really bites, and this file states it exactly rather than
    hiding it.  With [c_wait k = []] the only step that consumes input is
    [K_extra], and it moves the whole of [c_in k] ([crossing_extra]).  So
    the case has to carry a consumed part [u], and once [u <> []] a
    request registered at that index can no longer restore [Ahead]: the
    text ahead is then a proper tail of a group whose head is gone.  That
    state is left open here; the tool for it is [HSPartial], which already
    proves a client records nothing from a partial text.

    Nothing here forbids a client behaviour to recover a theorem: the
    crossing run stays in the execution domain, and what changes is only
    which invariant is carried along it. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HFDuplexEx HFMultiEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** The crossing case *)

(** The server has answered the connection's own record at the index the
    client's owner points at, the client has registered no request there,
    and the text ahead is what is left of that group's octets: [u] is
    what the client has already taken as unowned.  The write side is no
    longer open, because that record is the last entry ([HFSeq
    .sequence_idled_last]) and [HFServerConn.E_idle] always marks the
    connection due, so [HFServerConn.W_answer] can only answer it with the
    flag that closes the write side. *)
Definition Crossing (k : cconn) (s : sconn) (T : bytes) : Prop :=
  nth_error (c_sent k) (c_owner k) = None /\ S (c_owner k) = s_done s /\ got_of (c_owner k) (c_got k) = [] /\
  s_write s <> WOpen /\
  exists m ws r w dd kk u, nth_error (s_log s) (c_owner k) = Some (Idled m) /\ nth_error (s_said s) (c_owner k) = Some ws /\
    ws = [r] /\ rsp_status r = 408 /\ Wrote m false ws w dd kk /\ w = u ++ T.

(** The same, after the client has registered a request there and taken
    nothing of the group: then [Ahead] itself holds again
    ([crossing_ahead]).  [Spent] is the other end — the group's octets are
    all gone and the server can write no more, so nothing is ahead. *)
Definition Spent (k : cconn) (s : sconn) (T : bytes) : Prop :=
  S (c_owner k) = s_done s /\ got_of (c_owner k) (c_got k) = [] /\ s_write s <> WOpen /\ T = [] /\
  exists m, nth_error (s_log s) (c_owner k) = Some (Idled m).

Definition AheadX (k : cconn) (s : sconn) (T : bytes) : Prop := Ahead k s T \/ Crossing k s T \/ Spent k s T.

Definition MInvX (k : cconn) (s : sconn) : Prop :=
  GotInv k s /\ (reads k -> exists consumed T, c_all k = consumed ++ c_in k /\ s_out s ++ s_left s = consumed ++ T /\ AheadX k s T).

(** Every state [HFMulti.MInv] holds of, [MInvX] holds of too: it is a
    generalisation, not a different invariant. *)
Lemma minv_minvx k s : MInv k s -> MInvX k s.
Proof.
  intros [G P]. split; [exact G|]. intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A).
  exists cons, T. split; [exact E1|]. split; [exact E2|]. left. exact A.
Qed.

Lemma minvx_fresh : MInvX cfresh sfresh.
Proof. exact (minv_minvx _ _ minv_fresh). Qed.

(** ** What the crossing case does under each kind of client step *)

(** A step that leaves the requests, the records and the owner alone
    leaves the case alone: that is [K_arrive], [K_end], [K_write],
    [K_quiet] and [K_close]. *)
Lemma crossing_client k k' s T : c_owner k' = c_owner k -> c_got k' = c_got k -> c_sent k' = c_sent k ->
  Crossing k s T -> Crossing k' s T.
Proof. unfold Crossing. intros Eo Eg Es (N & Ed & Z & Op & C). rewrite Eo, Eg, Es. split; [exact N|]. split; [exact Ed|]. split; [exact Z|]. split; [exact Op|]. exact C. Qed.

Lemma spent_client k k' s T : c_owner k' = c_owner k -> c_got k' = c_got k -> Spent k s T -> Spent k' s T.
Proof. unfold Spent. intros Eo Eg (Ed & Z & Op & ET & C). rewrite Eo, Eg. split; [exact Ed|]. split; [exact Z|]. split; [exact Op|]. split; [exact ET|]. exact C. Qed.

(** A read step is impossible here: it needs a request at the owner's
    index, and the case says there is none. *)
Lemma crossing_no_read k s T q : Crossing k s T -> nth_error (c_sent k) (c_owner k) = Some q -> False.
Proof. intros (N & _) Q. rewrite Q in N. discriminate N. Qed.

(** [K_extra] takes the whole of [c_in k], so the consumed part grows and
    the text ahead is what is left. *)
Lemma crossing_extra k k' s T T' : c_owner k' = c_owner k -> c_got k' = c_got k -> c_sent k' = c_sent k ->
  Crossing k s T -> (exists v, T = v ++ T') -> Crossing k' s T'.
Proof.
  unfold Crossing. intros Eo Eg Es (N & Ed & Z & Op & m & ws & r & w & dd & kk & u & Na & Nw & Ews & St & Wr & Ew) (v & ET).
  rewrite Eo, Eg, Es. split; [exact N|]. split; [exact Ed|]. split; [exact Z|]. split; [exact Op|].
  exists m, ws, r, w, dd, kk, (u ++ v). split; [exact Na|]. split; [exact Nw|]. split; [exact Ews|]. split; [exact St|].
  split; [exact Wr|]. rewrite Ew, ET, app_assoc. reflexivity.
Qed.

(** ** The crossing closes as soon as a request is registered

    This is the step [HSFree.client_step_free] cannot make once the
    crossing is allowed, and the reason HS273 has to treat [K_start] and
    [K_extra] together: with a request at that index, [HFMulti
    .group_client] reads the 408 as that request's method reads it, and
    [HFMulti.ahead_some] applies — **provided the client has taken none of
    the group yet**. *)
Lemma crossing_ahead c d k k' s T q : JRun c d jfresh (k', s) -> Framings k' s -> Crossing k s T ->
  c_owner k' = c_owner k -> c_got k' = c_got k -> nth_error (c_sent k') (c_owner k) = Some q ->
  (forall m ws w dd kk u, nth_error (s_said s) (c_owner k) = Some ws -> Wrote m false ws w dd kk -> w = u ++ T -> u = []) ->
  Ahead k' s T.
Proof.
  intros R F (_ & Ed & Z & Op & m & ws & r & w & dd & kk & u & Na & Nw & Ews & St & Wr & Ew) Eo Eg Q Hu.
  pose proof (Hu _ _ _ _ _ _ Nw Wr Ew) as ->. cbn in Ew. subst w.
  assert (Rp : Replied (Idled m) ws T kk) by (exists r, dd; split; [exact Ews|split; [exact St|rewrite <- Ews; exact Wr]]).
  destruct (group_client _ _ _ _ _ _ _ _ _ _ R F Na Q Rp) as (dd' & Wr').
  rewrite <- (app_nil_r T).
  apply (ahead_some _ _ (c_owner k) q ws ws T dd' kk []); [exact Eo|lia|exact Q|exact Nw| | |exact Wr'| |].
  - rewrite Eg, Z. reflexivity.
  - rewrite Ews. discriminate.
  - intros _. split; [reflexivity|exact Op].
  - constructor. exact Ed.
Qed.

(** ** The obligation that is left (HS273c)

    With [u <> []] the text ahead is a proper tail of the 408's octets,
    and no branch of [AheadX] covers a request registered at that index.
    The state is reachable only through [K_extra], which by [HFAssoc
    .Unowned] takes input that is blank or belongs to a client that does
    not obey [Should] ([HFAssoc.unowned_should]), so a blank tail or a
    lenient client is where to look.  Stated, not assumed: *)
Definition StaleAhead : Prop :=
  forall c d k s T, JRun c d jfresh (k, s) -> Framings k s -> Crossing k s T ->
    (exists q, nth_error (c_sent k) (c_owner k) = Some q) -> forall i r, RespRead k i r -> i < c_owner k.
