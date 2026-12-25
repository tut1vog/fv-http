(** * HS-IV-M: what [HFMulti.Steady] is actually for (HS269 to HS272)

    The attribution results so far need [HFMulti.Steady], which asks, of
    every state along the run, that the server has answered no more
    entries than the client has registered requests.  [HSRefuse
    .done_can_pass_sent] shows [HFConn.JRun] does not give it.  This file
    pins down how much of it the proofs really use.

    Reading HF's own script settles the first half: [HFMulti.client_step]
    takes the bound and never mentions it again, and [HSGot
    .sim_client_step] does not take it at all.  [HFMulti.server_step] uses
    it exactly twice, in the [W_answer] and [W_switch] branches, each time
    to produce the same fact — that the entry the server is about to
    answer has a request registered at the same index.

    So the whole dependence reduces to that one fact, and this file shows
    [HFMulti.conn_asked] already supplies it, under [JRun] alone, for
    every entry the server read as a request.  What is left over is the
    connection-level record, which has no request by construction: it
    sits at one index, which this file computes. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HFDuplexEx HFMultiEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

Lemma forall_nth {A : Type} (P : A -> Prop) l i a : Forall P l -> nth_error l i = Some a -> P a.
Proof. intros F E. rewrite Forall_forall in F. exact (F a (nth_error_In _ _ E)). Qed.
Lemma nth_some_lt {A : Type} (l : list A) i a : nth_error l i = Some a -> i < length l.
Proof. intros E. apply nth_error_Some. congruence. Qed.

(** ** HS271: for an entry read as a request, [JRun] already gives it

    This is the fact [HFMulti.server_step] took the bound for, and
    [HFMulti.conn_asked] proves it without [HFMulti.Steady]. *)
Lemma asked_has_request c d k s i a : JRun c d jfresh (k, s) -> nth_error (s_log s) i = Some a -> asked a = true ->
  exists q, nth_error (c_sent k) i = Some q.
Proof.
  intros R E A. pose proof (conn_asked _ _ _ _ _ _ R E A) as L.
  destruct (nth_error (c_sent k) i) as [q|] eqn:X; [exists q; reflexivity|].
  apply nth_error_None in X. lia.
Qed.

(** ** HS272: the connection-level record, and where it sits

    An entry with no request is the connection's own record, it is the
    last one, the server has stopped, and its index is exactly the
    client's request count — so it is the one index at which the server
    has answered an entry the client has not asked for. *)
Theorem answer_has_request c d k s i a : JRun c d jfresh (k, s) -> nth_error (s_log s) i = Some a ->
  (exists q, nth_error (c_sent k) i = Some q) \/
  (exists m, a = Idled m /\ i = length (c_sent k) /\ S i = length (s_log s) /\ s_mode s = Halted).
Proof.
  intros R E. destruct (nth_error (c_sent k) i) as [q|] eqn:X; [left; exists q; reflexivity|right].
  apply nth_error_None in X.
  assert (Af : asked a = false).
  { destruct (asked a) eqn:A; [exfalso|reflexivity]. destruct (asked_has_request _ _ _ _ _ _ R E A) as (q & Q).
    pose proof (nth_some_lt _ _ _ Q) as LQ. lia. }
  destruct (log_bounds _ _ _ _ R) as (_ & Bi & _). destruct (Bi i a E Af) as ((m & Em) & Ls & Hm).
  destruct (conn_log_split _ _ _ _ R) as (l & o & El & Fl & Ll & Eo).
  assert (Le : i <= length (c_sent k)).
  { assert (Nl : length l <= i).
    { destruct (Nat.lt_ge_cases i (length l)) as [L|L]; [exfalso|exact L].
      rewrite El, nth_error_app1 in E by exact L. rewrite (forall_nth _ _ _ _ Fl E) in Af. discriminate Af. }
    assert (Eo2 : o <> []).
    { intros Z. rewrite Z, app_nil_r in El. rewrite El in E. pose proof (nth_some_lt _ _ _ E). lia. }
    destruct Eo as [Z|(m2 & Em2 & _)]; [destruct (Eo2 Z)|]. subst o.
    rewrite El, length_app in Ls. cbn in Ls. lia. }
  exists m. split; [exact Em|]. split; [lia|]. split; [exact Ls|exact Hm].
Qed.

(** ** HS269 restated, and the exact reduction

    [HSAttrib.jrun_steady_no_idled] recovers [HFMulti.Steady] from
    [HFMulti.NoIdled].  Together with [answer_has_request] that is not a
    coincidence: the connection-level record is the only entry the server
    can answer without a request of the client's at the same index, so
    ruling it out is exactly what the bound was being used for. *)
Corollary no_idled_has_requests c d k s : JRun c d jfresh (k, s) -> NoIdled (s_log s) ->
  Steady c d (k, s) /\ forall i a, nth_error (s_log s) i = Some a -> exists q, nth_error (c_sent k) i = Some q.
Proof.
  intros R Nd. split; [exact (jrun_steady_no_idled _ _ _ _ R Nd)|].
  intros i a E. destruct (answer_has_request _ _ _ _ _ _ R E) as [H|(m & -> & _)]; [exact H|].
  destruct (Nd i m E).
Qed.

(** ** HS274 narrowed: the index that breaks the bound is never tested

    [HSParse.StrictAttrib] is quantified over the indices the client has
    filed a response at, and [HSParse.conn_got_request] puts every one of
    those below the client's request count.  The entry that has no
    request, by [answer_has_request], sits at exactly that count.  So the
    index whose answer breaks [HFMulti.Steady]'s bound is never an index
    the proposition is tested at.  What is left of HS274 is the indices
    below the count, after the server has stopped. *)
Corollary read_below_sent c d k s i r' : JRun c d jfresh (k, s) -> RespRead k i r' -> i < length (c_sent k).
Proof. intros R Rr. destruct (conn_got_request _ _ _ _ _ _ R Rr) as (q & Q). exact (nth_some_lt _ _ _ Q). Qed.

Theorem crossing_index_not_read c d k s i a : JRun c d jfresh (k, s) -> nth_error (s_log s) i = Some a ->
  (exists q, nth_error (c_sent k) i = Some q) \/ (i = length (c_sent k) /\ forall r', ~ RespRead k i r').
Proof.
  intros R E. destruct (answer_has_request _ _ _ _ _ _ R E) as [H|(m & _ & Ei & _)]; [left; exact H|right].
  split; [exact Ei|]. intros r' Rr. pose proof (read_below_sent _ _ _ _ _ _ R Rr) as L. lia.
Qed.
