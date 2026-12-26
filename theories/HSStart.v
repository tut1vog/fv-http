(** * HS-IV-S (second batch): HS392 to HS394, the read point and the group's start

    HS-F177 named the premise [HSHeadTail.gotat_head_index] needs and does
    not have: that the client reads from the response's **own start**.  So
    far that was "there is a stretch of octets both sides parse", with no
    tie to the interval the client actually consumed.  This batch ties it.

    The tie is already in the invariant.  [HSIdle.AheadC]'s in-group branch
    says the bytes still ahead of the client are [w ++ ...], where [w] is
    what the server wrote for the **unread tail** of the group at the index
    the client owns.  And [HSAhead.minvc_aheadc] says those same bytes are
    the client's own input and more.  Put together: where the client has
    filed nothing at that index yet, its input and the octets of its own
    group begin at the same place.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp
  HSFixed HSAlign HSMinv HSRHead HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail HSJudge HSKeepBut.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** HS392: the read point is the group's start

    Two octet strings that agree on a common extension begin at the same
    place: one is a prefix of the other.  Which of the two it is says
    whether the client has the whole of what the server wrote in yet, and
    that is the only thing left undecided here. *)
Theorem read_starts_at_group c d k s q : JRun c d jfresh (k, s) -> MInvC k s -> reads k ->
  nth_error (c_sent k) (c_owner k) = Some q -> got_of (c_owner k) (c_got k) = [] ->
  c_owner k < vdone s ->
  exists ws w dd kk, nth_error (vgroups s) (c_owner k) = Some ws /\ ws <> [] /\
    Wrote (req_method q) (offers_upgrade q) ws w dd kk /\
    ((exists z, c_in k = w ++ z) \/ (exists z, w = c_in k ++ z)).
Proof.
  intros R M Rd Q Eg Lt.
  destruct (minvc_aheadc c d k s q R M Rd Q) as (consumed & T & bb & _ & _ & ET & A).
  destruct A as [(Ej & _ & _)|(_ & q0 & ws & rest & w & dd & kk & gs & Q0 & Nw & Ews & Ne & Wr & _ & _ & ETw)];
    [lia|].
  rewrite Q0 in Q. injection Q as <-.
  rewrite Eg in Ews. cbn [length firstn] in Ews.
  exists ws, w, dd, kk. split; [exact Nw|].
  split; [rewrite Ews; cbn [app]; exact Ne|].
  split; [rewrite Ews; cbn [app]; exact Wr|].
  rewrite ETw in ET.
  destruct (app_eq_app _ _ _ _ (eq_sym ET)) as (t & [(E1 & _)|(E2 & _)]);
    [left; exists t; exact E1|right; exists t; exact E2].
Qed.

(** ** HS393: with the whole head in, the clause at that index follows

    [HSRHead.wrote_single_head] says the octets the server wrote for a
    group of one response spell that response's header, so where the
    client's input starts with them, [HSHeadTail.sentas_of_start] applies
    to what it parses there.  Nothing in this is about a run: it is the
    byte-level step, stated once. *)
Theorem start_sentas k r r2 w dd kk m up z rq eof m2 x2 c2 :
  Wrote m up [r] w dd kk -> c_in k = w ++ z -> Resp rq eof m2 (c_in k) r2 x2 c2 ->
  tunnel m2 (rsp_status r2) = false -> no_body m2 (rsp_status r2) = true -> SentAs r r2.
Proof.
  intros Wr Ec H2 Nt Nb. rewrite Ec in H2.
  exact (sentas_of_start w r z rq eof m2 r2 x2 c2 (wrote_single_head m up r w dd kk Wr) H2 Nt Nb).
Qed.

(** HS-F183: the premise is **one** write of this group, not every
    encoding of it.

    The first form of this theorem quantified over all [w] with
    [Wrote ... [r] w dd kk] and asked that the client's input cover each of
    them.  That is stronger than anything the argument uses, and stronger
    than anything a run could supply: what a run has is the one text its
    own server wrote.  So the premise is now a **bound witness** -- some
    write of this group, together with the client's input covering that
    write -- which is strictly weaker, and is exactly what
    [start_sentas] consumes.

    Dropping the universal quantifier also shows what the run was doing
    here: nothing.  [JRun] and [HSIdle.MInvC] were used only to produce a
    witness that the premise then had to cover anyway; the run's real
    contribution is [read_starts_at_group] and it is stated there, and in
    [start_obligations] below.  So those premises are gone from this
    statement rather than left standing unused. *)
Theorem run_start_sentas k q r r2 rq eof m2 x2 c2 :
  (exists w dd kk z, Wrote (req_method q) (offers_upgrade q) [r] w dd kk /\ c_in k = w ++ z) ->
  Resp rq eof m2 (c_in k) r2 x2 c2 ->
  tunnel m2 (rsp_status r2) = false -> no_body m2 (rsp_status r2) = true ->
  SentAs r r2.
Proof.
  intros (w & dd & kk & z & Wr & Ec) H2 Nt Nb.
  exact (start_sentas k r r2 w dd kk (req_method q) (offers_upgrade q) z rq eof m2 x2 c2 Wr Ec H2 Nt Nb).
Qed.

(** ** HS394: the clause at the index, and what is still missing

    With the record filed, [HSHeadTail.gotat_single_head] turns that into
    [HSTail.GotAt] at the index -- which is what [HSKeepBut.gotinvbut_file]
    asks of the step.  So for a group of one response, read from its own
    start, by a method that carries no body, the separated induction has
    its obligation at that index discharged. *)
Theorem run_start_gotat k s k' q r r2 rq eof m2 x2 c2 :
  nth_error (vgroups s) (c_owner k) = Some [r] ->
  (exists w dd kk z, Wrote (req_method q) (offers_upgrade q) [r] w dd kk /\ c_in k = w ++ z) ->
  Resp rq eof m2 (c_in k) r2 x2 c2 ->
  tunnel m2 (rsp_status r2) = false -> no_body m2 (rsp_status r2) = true ->
  got_of (c_owner k) (c_got k') = [r2] -> c_owner k' = c_owner k ->
  GotAt (c_owner k) k' s.
Proof.
  intros Nw Hin H2 Nt Nb Eg' Eo.
  exists [r]. split; [exact Nw|]. rewrite Eg'. cbn [length firstn].
  split; [constructor; [exact (run_start_sentas k q r r2 rq eof m2 x2 c2 Hin H2 Nt Nb)|constructor]|].
  rewrite Eo. intros Lt'. cbn [length]. reflexivity.
Qed.

(** HS-F178: the same step when it **moves on**.

    [HFClientConn.K_final] files the record and takes the answered request
    off the waiting queue, so on a reachable state the owner index grows
    by one; the step that leaves it where it was is the interim one.  With
    the owner grown, [HSTail.GotAt]'s third clause is no longer vacuous at
    this index -- it asks that the group be filed to the end -- and for a
    group of one response the single record does that.  So the advancing
    step needs no more than the step that stays. *)
Theorem run_start_gotat_advance k s k' q r r2 rq eof m2 x2 c2 :
  nth_error (vgroups s) (c_owner k) = Some [r] ->
  (exists w dd kk z, Wrote (req_method q) (offers_upgrade q) [r] w dd kk /\ c_in k = w ++ z) ->
  Resp rq eof m2 (c_in k) r2 x2 c2 ->
  tunnel m2 (rsp_status r2) = false -> no_body m2 (rsp_status r2) = true ->
  got_of (c_owner k) (c_got k') = [r2] -> c_owner k' = S (c_owner k) ->
  GotAt (c_owner k) k' s.
Proof.
  intros Nw Hin H2 Nt Nb Eg' Eo.
  exists [r]. split; [exact Nw|]. rewrite Eg'. cbn [length firstn].
  split; [constructor; [exact (run_start_sentas k q r r2 rq eof m2 x2 c2 Hin H2 Nt Nb)|constructor]|].
  intros _. cbn [length]. reflexivity.
Qed.

(** What this batch does **not** give:

    - the second branch of HS392, where the client has only part of what
      the server wrote in.  There the read point is still the group's
      start, but the client cannot yet have parsed a whole header from it,
      so there is nothing to compare; that case is not closed.
    - the case where the client has already filed a record at that index
      ([got_of] not empty).  HS392 needs it empty: it is what makes the
      unread tail the whole group.  For a later response of the same
      group the same argument needs the piece, not the group
      ([HSRHead.GotAtPiece]).
    - a group of more than one response.  [HSRHead.wrote_single_head] is
      about one; the interim responses of a longer group each have their
      own octets, and this batch does not take them apart.
    - anything about [HFMulti.Framings].  Nothing here asks for it, and
      nothing here supplies it. *)
Theorem start_obligations c d k s q r : JRun c d jfresh (k, s) -> MInvC k s -> reads k ->
  nth_error (c_sent k) (c_owner k) = Some q -> got_of (c_owner k) (c_got k) = [] ->
  c_owner k < vdone s -> nth_error (vgroups s) (c_owner k) = Some [r] ->
  exists w dd kk, Wrote (req_method q) (offers_upgrade q) [r] w dd kk /\
    ((exists z, c_in k = w ++ z) \/ (exists z, w = c_in k ++ z)).
Proof.
  intros R M Rd Q Eg Lt Nw.
  destruct (read_starts_at_group c d k s q R M Rd Q Eg Lt) as (ws & w & dd & kk & Nw0 & _ & Wr & D).
  rewrite Nw in Nw0. injection Nw0 as <-. exists w, dd, kk. split; [exact Wr|exact D].
Qed.
