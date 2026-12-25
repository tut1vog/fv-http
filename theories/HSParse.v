(** * HS-IV-J: the strict proposition, and the octets the client parsed
      (HS209 to HS216)

    Two things are kept apart here on purpose.

    [StrictAttrib] is the **original** strict question, frozen under a name
    of its own (HS210): every response the client has filed under its
    [i]-th request came from the server's decision on record [i].  A later
    round may well prove a weaker proposition that allows a connection-level
    timeout as an exception; that must be a second, separately named
    result, and it must not overwrite a NO on this one.

    Two readings of that definition are too generous, and are not claimed
    anywhere below.  [nth_error (c_sent k) i = Some q] says the client has
    **entered** that request in its own list; [HFClientConn.K_start] and
    [K_write] are steps of their own, so it does not say the octets went
    out.  And [RespDecided] with [SentAs] exhibits a **matching** response
    in the record of the same index; it does not show that record is the
    response's only possible source.  Once HF admits connection-level
    responses, a same index will no longer be enough on its own: the source
    of the response has to be checked separately.

    [resp_span_parsed] (HS211) joins two of the three levels that HS has
    kept apart: the octets of a completed response group by offset, the
    server's decision for that record, and — still missing — the client's
    own parse of those octets (HS-O48).

    Nothing from HF's pending HS-O44 work is used or anticipated here: the
    parts of HS-IV-J that depend on it (HS213, HS214, and the exception
    half of HS215) are not in this file. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HFDuplexEx HFMultiEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** HS210: the strict proposition, fixed under its own name *)
Definition StrictAttrib (k : cconn) (s : sconn) : Prop :=
  forall i r', RespRead k i r' ->
    exists q r, nth_error (c_sent k) i = Some q /\ RespDecided s i r /\ SentAs r r'.

(** The client only ever files a response at an index its own request list
    already has an entry for: this half needs the run and nothing else
    ([HFClientConn.Owns] carries the [nth_error]).  It says nothing about
    whether that request has been written out. *)
Theorem conn_got_request c d k s i r : JRun c d jfresh (k, s) -> RespRead k i r ->
  exists q, nth_error (c_sent k) i = Some q.
Proof.
  intros R I0. destruct (conn_ends _ _ _ _ R) as (R1 & _).
  destruct (client_owner _ _ _ _ R1 I0) as (q & e & x & x' & kk & Nq & _). exists q. exact Nq.
Qed.

(** So on a run the strict proposition and [HSAnswer.RespAttrib] say the
    same thing.  What makes it strict is what it denies: a response filed
    under request [i] that record [i] did not decide. *)
Theorem strict_attrib_iff c d k s : JRun c d jfresh (k, s) -> (StrictAttrib k s <-> RespAttrib k s).
Proof.
  intros R. split.
  - intros S0 i r' I0. destruct (S0 i r' I0) as (q & r & _ & Rd & Sa). exists r. split; [exact Rd|exact Sa].
  - intros A i r' I0. destruct (A i r' I0) as (r & Rd & Sa).
    destruct (conn_got_request _ _ _ _ _ _ R I0) as (q & Nq). exists q, r.
    split; [exact Nq|]. split; [exact Rd|exact Sa].
Qed.

Corollary strict_attrib_head c d k s : Steady c d (k, s) -> HeadKnown k s -> StrictAttrib k s.
Proof.
  intros Sy Hk. apply (strict_attrib_iff _ _ _ _ (steady_run _ _ _ Sy)).
  exact (proj1 (resp_attrib_head _ _ _ _ Sy Hk)).
Qed.

Corollary strict_attrib_no_refusal c d k s : JRun c d jfresh (k, s) -> NoRefusal s -> StrictAttrib k s.
Proof.
  intros R N. apply (strict_attrib_iff _ _ _ _ R). exact (proj1 (jrun_attrib _ _ _ _ R N)).
Qed.

(** ** HS211: the octets of a group against what the client parsed

    The block at [a, b) is the text of the responses [ws] the server
    decided for record [i] ([HFMulti.group_interval] through
    [HSAnswer.RespSpan]), and those responses are, one by one, the ones the
    client recorded under its [i]-th request ([HSAnswer.RespExact]).  So
    the byte level and the record level meet at the same group. *)
Theorem resp_span_parsed c d k s i : Steady c d (k, s) -> HeadKnown k s -> reads k -> i < c_owner k -> i < s_done s ->
  exists a b w q ws, RespSpan k s i a b /\ b - a = length w /\
    firstn (b - a) (skipn a (c_all k)) = w /\ firstn (b - a) (skipn a (s_out s)) = w /\
    nth_error (c_sent k) i = Some q /\ nth_error (s_said s) i = Some ws /\
    Forall2 SentAs ws (got_of i (c_got k)).
Proof.
  intros Sy Hk Rk L Ld. pose proof (steady_run _ _ _ Sy) as R.
  pose proof (conn_framings _ _ _ _ R Hk) as F.
  destruct (resp_span_fixed _ _ _ _ _ _ _ Sy F Rk L Ld (JR_here _ _ _))
    as (a & b & w & q & ws & S0 & _ & _ & Eba & E1 & E2 & _ & _ & Nq & _ & Nw & _).
  destruct (proj2 (resp_attrib_head _ _ _ _ Sy Hk) i L) as (ws' & Nw' & Fa).
  rewrite (vgroups_below _ _ (said_done _ _ (proj1 (proj2 (conn_ends _ _ _ _ R)))) Ld) in Nw'.
  rewrite Nw in Nw'. injection Nw' as <-.
  exists a, b, w, q, ws. split; [exact S0|]. split; [exact Eba|]. split; [exact E1|].
  split; [exact E2|]. split; [exact Nq|]. split; [exact Nw|exact Fa].
Qed.

(** ** HS212: the five places a response passes through

    Decided, begun, written out, arrived as octets in both accounts, and
    parsed into the records the client keeps for that request.  For a group
    whose final response the client has read, all five hold.  They are five
    different statements: nothing here says they coincide in general. *)
Theorem resp_five_stages c d k s i : Steady c d (k, s) -> HeadKnown k s -> reads k -> i < c_owner k -> i < s_done s ->
  HFMulti.Decided s i /\ HFMulti.Begun s i /\ HFMulti.Written s i /\
  (exists a b, RespSpan k s i a b) /\
  (exists ws, nth_error (s_said s) i = Some ws /\ Forall2 SentAs ws (got_of i (c_got k))) /\
  (exists r, RespRead k i r).
Proof.
  intros Sy Hk Rk L Ld.
  destruct (resp_stages_head _ _ _ _ _ Sy Hk Rk L) as (Dc & Bg & Wn & Rr).
  destruct (resp_span_parsed _ _ _ _ _ Sy Hk Rk L Ld) as (a & b & w & q & ws & S0 & _ & _ & _ & _ & Nw & Fa).
  split; [exact Dc|]. split; [exact Bg|]. split; [exact Wn|].
  split; [exists a, b; exact S0|]. split; [exists ws; split; [exact Nw|exact Fa]|exact Rr].
Qed.

(** ** HS215 and HS216: what stands on the strict proposition today

    The strict proposition is proved on two classes of run and open on the
    rest; [HeadKnown] is a premise of the [Steady] clause alone, so the
    request-direction safety result keeps depending on [JRun] and nothing
    else.  The exception form — a connection-level timeout allowed as a
    case of its own — is **not** stated here: it needs HF's HS-O44 records,
    and when it comes it is a second result beside this one. *)
Theorem hs_conn_strict c d k s : JRun c d jfresh (k, s) ->
  ~ ChainSmuggling (conn_obs k s) 0 /\
  (NoRefusal s -> StrictAttrib k s) /\
  (Steady c d (k, s) -> HeadKnown k s -> StrictAttrib k s) /\
  (forall i r, RespRead k i r -> exists q, nth_error (c_sent k) i = Some q).
Proof.
  intros R. split; [exact (hs_conn_no _ _ _ _ R)|].
  split; [intros N; exact (strict_attrib_no_refusal _ _ _ _ R N)|].
  split; [intros Sy Hk; exact (strict_attrib_head _ _ _ _ Sy Hk)|].
  intros i r I0. exact (conn_got_request _ _ _ _ _ _ R I0).
Qed.
