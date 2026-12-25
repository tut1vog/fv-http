(** * HS-IV-I: the response group's octets, by offset (HS201 to HS208)

    HS-IV-H left the response direction with a byte interval that carries
    its group's number ([HSAnswer.RespSpan], HS-F96) but with nothing said
    about the octets at those offsets.  This file says it: on the interval
    the server's written stream and what the client has taken in are the
    same octets, and the interval does not move when the run goes on,
    closing included.  It also collects what [HFMulti.Steady] is actually
    used for and which sufficient conditions HS can give for it.

    No new execution model and no new carrier: the intervals are
    [HFMulti.group_interval] and [HFMulti.interval_kept], unchanged. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HFDuplexEx HFMultiEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** HS205: the same octets in both streams

    [SpanAt x y a b]: the octets of [x] from [a] to [b] are also the
    octets of [y] from [a] to [b], because both streams are one and the
    same block [w] put after one and the same block [v0]. *)
Definition SpanAt (x y : bytes) (a b : nat) : Prop :=
  exists v0 w t t', x = v0 ++ w ++ t /\ y = v0 ++ w ++ t' /\ a = length v0 /\ b = length v0 + length w.

(** The block itself, taken out of one stream by its offsets. *)
Lemma span_block_at (x v0 w t : bytes) : x = v0 ++ w ++ t -> firstn (length w) (skipn (length v0) x) = w.
Proof.
  intros ->. rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app].
  rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O. apply app_nil_r.
Qed.

Lemma span_at_bytes x y a b : SpanAt x y a b ->
  a <= b /\ firstn (b - a) (skipn a x) = firstn (b - a) (skipn a y).
Proof.
  intros (v0 & w & t & t' & Ex & Ey & -> & ->). split; [lia|].
  replace (length v0 + length w - length v0) with (length w) by lia.
  rewrite (span_block_at _ _ _ _ Ex), (span_block_at _ _ _ _ Ey). reflexivity.
Qed.

(** A response group's interval is such a block. *)
Theorem resp_span_at k s i a b : RespSpan k s i a b -> SpanAt (c_all k) (s_out s) a b.
Proof.
  intros (v0 & w & t & t' & q & ent & ws & h & h' & Ec & Eo & _ & _ & _ & _ & _ & _ & _ & Ea & Eb).
  exists v0, w, (t ++ c_in k), t'. split; [rewrite Ec, app_assoc; reflexivity|].
  split; [exact Eo|]. split; [exact Ea|exact Eb].
Qed.

Theorem resp_span_agree c d k s i : Steady c d (k, s) -> Framings k s -> reads k -> i < c_owner k -> i < s_done s ->
  exists a b, RespSpan k s i a b /\ a <= b /\
    firstn (b - a) (skipn a (c_all k)) = firstn (b - a) (skipn a (s_out s)).
Proof.
  intros Sy F Rk L Ld. destruct (resp_group_span _ _ _ _ _ Sy F Rk L Ld) as (a & b & S0 & Lab).
  exists a, b. split; [exact S0|]. exact (span_at_bytes _ _ _ _ (resp_span_at _ _ _ _ _ S0)).
Qed.

(** ** HS206: the interval does not move when the run goes on

    [HFMulti.interval_kept] gives an interval in the later state with no
    condition on the steps in between: writing, reading, shutting the
    write side and closing are all allowed.  Here the two intervals are
    shown to be **the same pair of offsets**: the block before the group
    is the same ([HFMulti.gtexts_unique]) and so is the group's own text
    ([HFMulti.wrote_unique]).  So a completed group keeps its place in
    both streams for the rest of the connection, closing included. *)
Lemma grows_firstn {A : Type} (l l' : list A) i : Grows l l' -> i <= length l -> firstn i l' = firstn i l.
Proof.
  intros (t & ->) L. rewrite firstn_app, (proj2 (Nat.sub_0_le i (length l)) L), firstn_O, app_nil_r.
  reflexivity.
Qed.

Theorem resp_span_fixed c d k s k' s' i : Steady c d (k, s) -> Framings k s -> reads k -> i < c_owner k -> i < s_done s ->
  JRun c d (k, s) (k', s') ->
  exists a b w q ws,
    RespSpan k s i a b /\ SpanAt (c_all k') (s_out s') a b /\ HFMulti.Written s' i /\
    b - a = length w /\
    firstn (b - a) (skipn a (c_all k)) = w /\ firstn (b - a) (skipn a (s_out s)) = w /\
    firstn (b - a) (skipn a (c_all k')) = w /\ firstn (b - a) (skipn a (s_out s')) = w /\
    nth_error (c_sent k) i = Some q /\ nth_error (c_sent k') i = Some q /\
    nth_error (s_said s) i = Some ws /\ nth_error (s_said s') i = Some ws.
Proof.
  intros Sy F Rk L Ld R.
  destruct (group_interval _ _ _ _ _ Sy F Rk L Ld)
    as (v0 & w & t & t' & q & ent & ws & h & h' & Ec & Eo & Gt & Rp & Nq & Ne & Nw & Wr & Rd).
  destruct (interval_kept _ _ _ _ _ _ _ Sy F Rk L Ld R)
    as (v1 & w1 & t1 & t1' & q1 & ent1 & ws1 & h1 & h1' & Ec1 & Eo1 & Gt1 & Rp1 & Nq1 & Ne1 & Nw1 & Wr1 & Rd1 & Wn).
  destruct (completed_kept _ _ _ _ R) as (Gl & Gs & Gq & Lo & _). cbn [fst snd] in Gl, Gs, Gq, Lo.
  assert (Lws : i < length (s_said s)) by (apply nth_error_Some; congruence).
  assert (Lqs : i < length (c_sent k)) by (apply nth_error_Some; congruence).
  rewrite (grows_firstn (c_sent k) (c_sent k') i Gq ltac:(lia)) in Gt1.
  rewrite (grows_firstn (s_said s) (s_said s') i Gs ltac:(lia)) in Gt1.
  assert (Eq : q1 = q).
  { pose proof (grows_nth _ _ _ _ Gq Nq) as X. rewrite Nq1 in X. injection X as X. exact X. }
  assert (Ews : ws1 = ws).
  { pose proof (grows_nth _ _ _ _ Gs Nw) as X. rewrite Nw1 in X. injection X as X. exact X. }
  rewrite Eq, Ews in Wr1. rewrite Eq in Nq1. rewrite Ews in Nw1.
  destruct (jrun_streams _ _ _ _ R) as ((z1 & Ez1) & _ & _). cbn [fst snd] in Ez1.
  assert (Ex : v0 ++ (w ++ t ++ c_in k ++ z1) = v1 ++ (w1 ++ t1)).
  { rewrite <- Ec1, Ez1, Ec, <- !app_assoc. reflexivity. }
  pose proof (gtexts_unique _ _ _ _ _ _ Gt Gt1 Ex) as Ev. subst v1.
  apply app_inv_head in Ex.
  pose proof (wrote_unique _ _ _ _ _ _ _ _ _ _ Wr Wr1 Ex) as Ew. subst w1.
  exists (length v0), (length v0 + length w), w, q, ws.
  assert (Eba : length v0 + length w - length v0 = length w) by lia.
  split.
  { exists v0, w, t, t', q, ent, ws, h, h'.
    split; [exact Ec|]. split; [exact Eo|]. split; [exact Gt|]. split; [exact Rp|].
    split; [exact Nq|]. split; [exact Ne|]. split; [exact Nw|]. split; [exact Wr|].
    split; [exact Rd|]. split; reflexivity. }
  split.
  { exists v0, w, t1, t1'. split; [exact Ec1|]. split; [exact Eo1|]. split; reflexivity. }
  split; [exact Wn|]. split; [exact Eba|]. rewrite Eba.
  split; [exact (span_block_at _ _ _ _ Ec)|].
  split; [exact (span_block_at _ _ _ _ Eo)|].
  split; [exact (span_block_at _ _ _ _ Ec1)|].
  split; [exact (span_block_at _ _ _ _ Eo1)|].
  split; [exact Nq|]. split; [exact Nq1|]. split; [exact Nw|exact Nw1].
Qed.

(** HS-F97: the same octets, in all four places, with the group's own
    number: what the client has taken in and what the server has written
    out, before the later steps and after them, are one and the same block
    [w], and the request and the responses at that number did not change. *)
Corollary resp_span_kept_agree c d k s k' s' i : Steady c d (k, s) -> Framings k s -> reads k -> i < c_owner k -> i < s_done s ->
  JRun c d (k, s) (k', s') ->
  exists a b w q ws, RespSpan k s i a b /\ HFMulti.Written s' i /\ a <= b /\ b - a = length w /\
    firstn (b - a) (skipn a (c_all k)) = w /\ firstn (b - a) (skipn a (s_out s)) = w /\
    firstn (b - a) (skipn a (c_all k')) = w /\ firstn (b - a) (skipn a (s_out s')) = w /\
    nth_error (c_sent k') i = Some q /\ nth_error (s_said s') i = Some ws /\
    nth_error (c_sent k) i = Some q /\ nth_error (s_said s) i = Some ws.
Proof.
  intros Sy F Rk L Ld R.
  destruct (resp_span_fixed _ _ _ _ _ _ _ Sy F Rk L Ld R)
    as (a & b & w & q & ws & S0 & S1 & Wn & Eba & E1 & E2 & E3 & E4 & Nq & Nq' & Nw & Nw').
  destruct (span_at_bytes _ _ _ _ S1) as [Lab _].
  exists a, b, w, q, ws. split; [exact S0|]. split; [exact Wn|]. split; [exact Lab|].
  split; [exact Eba|]. split; [exact E1|]. split; [exact E2|]. split; [exact E3|].
  split; [exact E4|]. split; [exact Nq'|]. split; [exact Nw'|]. split; [exact Nq|exact Nw].
Qed.

(** ** HS207: what [HFMulti.Steady] is used for, and what gives it

    Every response-direction theorem of HF goes through [steady_minv] or
    [steady_xinv], and both are inductions over [Steady] itself: the count
    bound is the induction hypothesis of [HFMulti.server_step] and
    [HFMulti.client_step].  So those theorems cannot be used without the
    premise as they stand.  That is **not** a claim that no proof can do
    without it, nor that [Steady] is necessary for the response direction:
    neither has been shown, and a different induction invariant may well
    give a more general result (HS-F98).

    What HS can do now is give conditions that yield it.  Three are known.
    [HSAnswer.jrun_steady]: the server refused nothing.  Below: the bound
    holds at every state, and — by HS194 — the server is still reading at
    every state.  Read the quantifier of those two carefully (HS-F99): it
    ranges over **every** state that is reachable from the fresh pair and
    from which [b] is still reachable, which is wider than the states of
    one given path to [b]. *)
Theorem jrun_steady_if c d b : JRun c d jfresh b ->
  (forall k s, JRun c d jfresh (k, s) -> JRun c d (k, s) b -> s_done s <= length (c_sent k)) ->
  Steady c d b.
Proof.
  intros R. induction R as [|b1 b2 R IH H]; intros Hb.
  - apply SY_here.
  - apply (SY_step c d b1 b2).
    + apply IH. intros k s R1 R2. apply (Hb k s R1).
      apply (jrun_trans _ _ _ b1); [exact R2|]. eapply JR_step; [apply JR_here|exact H].
    + exact H.
    + destruct b2 as (k2, s2). cbn [fst snd]. apply (Hb k2 s2).
      * eapply JR_step; [exact R|exact H].
      * apply JR_here.
Qed.

Corollary jrun_steady_reading c d b : JRun c d jfresh b ->
  (forall k s, JRun c d jfresh (k, s) -> JRun c d (k, s) b -> s_mode s = Reading) ->
  Steady c d b.
Proof.
  intros R Hm. apply (jrun_steady_if _ _ _ R). intros k s R1 R2.
  exact (conn_done_reading _ _ _ _ R1 (Hm k s R1 R2)).
Qed.

(** ** HS208: the record level and the byte level of one run, together *)
Theorem hs_conn_span c d k s i : JRun c d jfresh (k, s) -> HeadKnown k s -> Steady c d (k, s) ->
  reads k -> i < c_owner k -> i < s_done s ->
  ~ ChainSmuggling (conn_obs k s) 0 /\
  RespAttrib k s /\ RespExact k s /\
  (exists a b, RespSpan k s i a b /\ a <= b /\
     firstn (b - a) (skipn a (c_all k)) = firstn (b - a) (skipn a (s_out s))) /\
  (forall k' s', JRun c d (k, s) (k', s') ->
     exists a b w q ws, RespSpan k s i a b /\ SpanAt (c_all k') (s_out s') a b /\ HFMulti.Written s' i /\
       b - a = length w /\
       firstn (b - a) (skipn a (c_all k)) = w /\ firstn (b - a) (skipn a (s_out s)) = w /\
       firstn (b - a) (skipn a (c_all k')) = w /\ firstn (b - a) (skipn a (s_out s')) = w /\
       nth_error (c_sent k) i = Some q /\ nth_error (c_sent k') i = Some q /\
       nth_error (s_said s) i = Some ws /\ nth_error (s_said s') i = Some ws).
Proof.
  intros R Hk Sy Rk L Ld. pose proof (conn_framings _ _ _ _ R Hk) as F.
  split; [exact (hs_conn_no _ _ _ _ R)|].
  destruct (resp_attrib_head _ _ _ _ Sy Hk) as [A E].
  split; [exact A|]. split; [exact E|].
  split; [exact (resp_span_agree _ _ _ _ _ Sy F Rk L Ld)|].
  intros k' s' R'. exact (resp_span_fixed _ _ _ _ _ _ _ Sy F Rk L Ld R').
Qed.
