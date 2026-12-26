(** * HS-IV-Q, fifth batch: the read point against the group boundary

    [theories/HSPlace.v] left attribution at one arithmetic question: are
    the client's read point and the server's response start the same
    offset?  The invariant behind the attribution theorems already
    carries the answer, in the form of a disjunction.

    [HSIdle.MInvC] says the octets the client has consumed are the octets
    the server has written up to the same point ([consumed] on both
    sides), and then either [HFMulti.Ahead] -- the text still to come
    begins with the part of the current group the client has not filed --
    or [HSIdle.Crossing0], the crossing.  On the first disjunct the two
    offsets are equal by construction, so by [HSPlace.place_head]
    whatever the client reads there is the header of the group's next
    unfiled response.

    So the attribution of the response at the read point does not need a
    framing condition at all: it needs the run not to be crossing.  The
    crossing disjunct is the smuggling case itself ([HSIdle.lax_adrift]
    is a run in it), and it stays open.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HSFixed HSRHead HSAlign HSMinv HSPlace HFDuplexEx HFMultiEx SORead SOResp.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** The first response of a group

    However a group was written, its text begins with the header of its
    first response. *)
Lemma wrote_first_head m up ws w d k : Wrote m up ws w d k ->
  exists r0 ws' u w', ws = r0 :: ws' /\ w = u ++ w' /\ HeadOctets u r0.
Proof.
  destruct 1 as [r0 u k0 Ro Ni Nu|r0 u Bc|r0 u k0 ws0 w0 d0 k1 Ro Ni Nc W0].
  - exists r0, [], u, []. rewrite app_nil_r.
    split; [reflexivity|]. split; [reflexivity|exact (rspoctets_head _ _ _ _ Ro)].
  - exists r0, [], u, []. rewrite app_nil_r.
    split; [reflexivity|]. split; [reflexivity|exact (byclose_head _ _ _ Bc)].
  - exists r0, ws0, u, w0.
    split; [reflexivity|]. split; [reflexivity|exact (rspoctets_head _ _ _ _ Ro)].
Qed.

(** ** HS355c: ahead of the group, the read point is the response's start

    The client is reading at the offset the server's next unfiled
    response begins at, so whatever it reads there has that response's
    header: same version, same status, fields similar, same close
    declaration. *)
Theorem aheadi_read_head c d k s consumed T r rq eof m2 x2 c2 :
  JRun c d jfresh (k, s) ->
  c_all k = consumed ++ c_in k -> s_out s ++ s_left s = consumed ++ T ->
  AheadI k s T -> Resp rq eof m2 (c_in k) r x2 c2 ->
  exists q ws rest w dd kk r0 rest' u w',
    nth_error (c_sent k) (c_owner k) = Some q /\ nth_error (vgroups s) (c_owner k) = Some ws /\
    ws = firstn (length (got_of (c_owner k) (c_got k))) ws ++ rest /\
    Wrote (req_method q) (offers_upgrade q) rest w dd kk /\
    rest = r0 :: rest' /\ w = u ++ w' /\ HeadOctets u r0 /\
    rsp_version r = rsp_version r0 /\ rsp_status r = rsp_status r0 /\
    fs_sim (rsp_fields r) (rsp_fields r0) /\
    says_close (rsp_fields r) = says_close (rsp_fields r0).
Proof.
  intros R Ec Es Ai H.
  destruct Ai as (_ & q & ws & rest & w & dd & kk & gs & Q & Nw & Ews & Nr & Wr & Dd & Lx & ET).
  destruct (wrote_first_head _ _ _ _ _ _ Wr) as (r0 & rest' & u & w' & Er & Ew & Ho).
  destruct (conn_ends c d k s R) as (_ & _ & _ & Bg).
  assert (Bs : Begins (c_all k) (s_out s ++ s_left s)) by exact (begins_more _ _ _ Bg).
  assert (Es' : s_out s ++ s_left s = consumed ++ u ++ (w' ++ concat gs ++ pre_text (vopen s)))
    by (rewrite Es, ET, Ew, <- !app_assoc; reflexivity).
  destruct (place_head consumed consumed (c_in k) (w' ++ concat gs ++ pre_text (vopen s)) u r0 r
              rq eof m2 x2 c2 (c_all k) (s_out s ++ s_left s) Ec Es' Bs eq_refl Ho H)
    as (Ev & Est & Ef & Ecl).
  exists q, ws, rest, w, dd, kk, r0, rest', u, w'.
  split; [exact Q|]. split; [exact Nw|]. split; [exact Ews|]. split; [exact Wr|].
  split; [exact Er|]. split; [exact Ew|]. split; [exact Ho|].
  split; [exact Ev|]. split; [exact Est|]. split; [exact Ef|exact Ecl].
Qed.

(** The same from [HFMulti.Ahead] itself, inside a group the server has
    decided. *)
Corollary ahead_read_head c d k s consumed T r rq eof m2 x2 c2 :
  JRun c d jfresh (k, s) -> c_owner k < vdone s ->
  c_all k = consumed ++ c_in k -> s_out s ++ s_left s = consumed ++ T ->
  Ahead k s T -> Resp rq eof m2 (c_in k) r x2 c2 ->
  exists q ws rest w dd kk r0 rest' u w',
    nth_error (c_sent k) (c_owner k) = Some q /\ nth_error (vgroups s) (c_owner k) = Some ws /\
    ws = firstn (length (got_of (c_owner k) (c_got k))) ws ++ rest /\
    Wrote (req_method q) (offers_upgrade q) rest w dd kk /\
    rest = r0 :: rest' /\ w = u ++ w' /\ HeadOctets u r0 /\
    rsp_version r = rsp_version r0 /\ rsp_status r = rsp_status r0 /\
    fs_sim (rsp_fields r) (rsp_fields r0) /\
    says_close (rsp_fields r) = says_close (rsp_fields r0).
Proof.
  intros R Lt Ec Es Ah H.
  exact (aheadi_read_head c d k s consumed T r rq eof m2 x2 c2 R Ec Es (ahead_aheadi k s T Ah Lt) H).
Qed.

(** ** HS355c as a two-valued statement

    On a run the attribution theorems' invariant holds of, the response
    the client is reading at its read point is the group's next unfiled
    response -- unless the run is crossing.  That is the whole of it: no
    framing condition enters, and the crossing disjunct is the smuggling
    case ([HSIdle.lax_adrift] is a run in it). *)
Theorem read_head_or_crossing c d k s r rq eof m2 x2 c2 :
  JRun c d jfresh (k, s) -> MInvC k s -> reads k -> c_owner k < vdone s ->
  Resp rq eof m2 (c_in k) r x2 c2 ->
  (exists r0, rsp_version r = rsp_version r0 /\ rsp_status r = rsp_status r0 /\
     fs_sim (rsp_fields r) (rsp_fields r0) /\
     says_close (rsp_fields r) = says_close (rsp_fields r0) /\
     exists q ws rest w dd kk rest' u w',
       nth_error (c_sent k) (c_owner k) = Some q /\ nth_error (vgroups s) (c_owner k) = Some ws /\
       ws = firstn (length (got_of (c_owner k) (c_got k))) ws ++ rest /\
       Wrote (req_method q) (offers_upgrade q) rest w dd kk /\
       rest = r0 :: rest' /\ w = u ++ w' /\ HeadOctets u r0)
  \/ (exists T, Crossing0 k s T).
Proof.
  intros R (_ & _ & _ & P) Rd Lt H.
  destruct (P Rd) as (consumed & T & E1 & E2 & [A|C]); [|right; exists T; exact C].
  destruct (aheadc_aheadi k s T A) as [Ah|Ai].
  - destruct (ahead_read_head c d k s consumed T r rq eof m2 x2 c2 R Lt E1 E2 Ah H)
      as (q & ws & rest & w & dd & kk & r0 & rest' & u & w' & Q & Nw & Ews & Wr & Er & Ew & Ho & Ev & Est & Ef & Ecl).
    left. exists r0. split; [exact Ev|]. split; [exact Est|]. split; [exact Ef|]. split; [exact Ecl|].
    exists q, ws, rest, w, dd, kk, rest', u, w'.
    split; [exact Q|]. split; [exact Nw|]. split; [exact Ews|]. split; [exact Wr|].
    split; [exact Er|]. split; [exact Ew|exact Ho].
  - destruct (aheadi_read_head c d k s consumed T r rq eof m2 x2 c2 R E1 E2 Ai H)
      as (q & ws & rest & w & dd & kk & r0 & rest' & u & w' & Q & Nw & Ews & Wr & Er & Ew & Ho & Ev & Est & Ef & Ecl).
    left. exists r0. split; [exact Ev|]. split; [exact Est|]. split; [exact Ef|]. split; [exact Ecl|].
    exists q, ws, rest, w, dd, kk, rest', u, w'.
    split; [exact Q|]. split; [exact Nw|]. split; [exact Ews|]. split; [exact Wr|].
    split; [exact Er|]. split; [exact Ew|exact Ho].
Qed.

(** ** While a request is outstanding there is no crossing (HS363)

    [HSIdle.crossing_no_read] says the crossing state has no request at
    the owner index.  A client that is about to file a response has one,
    because the step that files takes it from [c_wait].  So on a run the
    attribution invariant holds of, the crossing disjunct of
    [read_head_or_crossing] simply closes, and nothing is left to
    assume. *)
Lemma minvc_aheadc c d k s q : JRun c d jfresh (k, s) -> MInvC k s -> reads k ->
  nth_error (c_sent k) (c_owner k) = Some q ->
  exists consumed T bb, c_all k = consumed ++ c_in k /\ s_out s ++ s_left s = consumed ++ T /\
    T = c_in k ++ bb /\ AheadC chain_laterX k s T.
Proof.
  intros R (_ & _ & _ & P) Rd Q.
  destruct (P Rd) as (consumed & T & E1 & E2 & [A|C]);
    [|exfalso; exact (crossing_no_read _ _ _ _ (crossing0_crossing _ _ _ C) Q)].
  destruct (conn_ends _ _ _ _ R) as (_ & _ & _ & (b & B)).
  exists consumed, T, (b ++ s_left s).
  split; [exact E1|]. split; [exact E2|]. split; [|exact A].
  apply (app_inv_head consumed). rewrite <- E2, B, E1, <- !app_assoc. reflexivity.
Qed.

(** The record the client builds is sent as the group's next unfiled
    response -- with no framing condition and no side condition on the
    run beyond the invariant the attribution theorems already carry. *)
Theorem minvc_read_case c d k s q r' x' ck :
  JRun c d jfresh (k, s) -> MInvC k s -> reads k ->
  nth_error (c_sent k) (c_owner k) = Some q -> c_owner k < vdone s ->
  ClientSays (c_role c) (c_end k) (req_method q) (c_in k) (CRead r' x' ck) ->
  exists ws r t, nth_error (vgroups s) (c_owner k) = Some ws /\
    ws = firstn (length (got_of (c_owner k) (c_got k))) ws ++ r :: t /\ SentAs r r'.
Proof.
  intros R M Rd Q Lo Hr.
  destruct (minvc_aheadc c d k s q R M Rd Q) as (consumed & T & bb & E1 & E2 & ET & A).
  destruct (read_case_c chain_laterX c k s T bb q r' x' ck Q Lo Hr ET A)
    as (ws & r & t & W & E & V & _).
  exists ws, r, t. split; [exact W|]. split; [exact E|exact V].
Qed.

(** The same at the level of bytes: what lies at the read point is the
    header of that response. *)
Theorem minvc_read_head c d k s q r rq eof m2 x2 c2 :
  JRun c d jfresh (k, s) -> MInvC k s -> reads k ->
  nth_error (c_sent k) (c_owner k) = Some q -> c_owner k < vdone s ->
  Resp rq eof m2 (c_in k) r x2 c2 ->
  exists r0, rsp_version r = rsp_version r0 /\ rsp_status r = rsp_status r0 /\
    fs_sim (rsp_fields r) (rsp_fields r0) /\
    says_close (rsp_fields r) = says_close (rsp_fields r0) /\
    exists ws rest w dd kk rest' u w',
      nth_error (vgroups s) (c_owner k) = Some ws /\
      ws = firstn (length (got_of (c_owner k) (c_got k))) ws ++ rest /\
      Wrote (req_method q) (offers_upgrade q) rest w dd kk /\
      rest = r0 :: rest' /\ w = u ++ w' /\ HeadOctets u r0.
Proof.
  intros R M Rd Q Lo H.
  destruct (read_head_or_crossing c d k s r rq eof m2 x2 c2 R M Rd Lo H)
    as [(r0 & Ev & Est & Ef & Ecl & q0 & ws & rest & w & dd & kk & rest' & u & w' & Q0 & Nw & Ews & Wr & Er & Ew & Ho)
       |(T & C)];
    [|exfalso; exact (crossing_no_read _ _ _ _ (crossing0_crossing _ _ _ C) Q)].
  rewrite Q in Q0. injection Q0 as <-.
  exists r0. split; [exact Ev|]. split; [exact Est|]. split; [exact Ef|]. split; [exact Ecl|].
  exists ws, rest, w, dd, kk, rest', u, w'.
  split; [exact Nw|]. split; [exact Ews|]. split; [exact Wr|].
  split; [exact Er|]. split; [exact Ew|exact Ho].
Qed.
