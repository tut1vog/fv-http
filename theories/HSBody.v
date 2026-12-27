(** * HS-IV-S (sixth batch): HS403 to HS405, the body half

    HS402 named two obligations.  This batch discharges the first of them,
    and it turns out not to need what HS393 to HS400 spent on it.

    Those batches reached the attribution clause through the **header**:
    [HSRHead.wrote_single_head] gives the response's header octets, a
    header read at the same place agrees with it, and then the clause
    needs the body to be settled by the header alone -- which is what
    [HSCases.HeadDecides] asks and what a refusal answering a
    body-carrying method does not give.  That is the gap HS402 named.

    The gap is an artefact of the route.  [HFDuplex.front_read] already
    says that a client reading at the front of a **whole** response the
    server wrote reads that response -- head and body, not just the head
    -- and the server's [HFDuplex.Wrote] carries the whole of it.  What
    [HFDuplex.SentAs] then asserts about the body is a **prefix**
    relation, not equality (HS-F180): the client's body is an initial
    segment of the body the server settled on.  What
    that lemma needs is one thing: that the octets the server wrote for
    the group and the octets the client has in **begin at the same
    place**.  HS392 proved exactly that from [HSIdle.MInvC].

    So this batch names that fact on its own -- [StartsAt] -- proves it is
    all the attribution clause needs, and proves the clause **with no
    condition on the method** and so none on the status.  The first
    obligation of HS402 is discharged; the method analysis of HS398 to
    HS400 is not needed for it.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HFDuplexEx HFMultiEx SORead SOResp
  HSFixed HSAlign HSMinv HSRHead HSAhead HSTimeout HSNeed HSTail HSStrong HSDrift HSHeadTail HSJudge HSKeepBut HSStart HSFiled HSCases HSInduct.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** HS403: the two halves of the premise, kept apart

    HS-F179: the first form of this file put one name, [StartsAt], on two
    different things, and the report then called it "no framing, no
    method".  That was wrong.  There are three properties here and they
    must not be run together:

    - **the byte position**: the client's read point and the octets the
      server wrote for the group begin at the same place ([AlignedAt]);
    - **a write under the server's own framing**: the server produced the
      group by its own rules -- this file never says this on its own;
    - **a write under the client's request method**: the same group is a
      legal [HFDuplex.Wrote] for [req_method q] ([WroteFor]).

    [WroteFor] is the third, and it is a **method-relative framing
    condition** -- the part of [HSIdle.MInvC] that HS-F168 pointed at as
    possibly too strong.  [HFDuplex.front_read] uses one method parameter
    for both the write and the read, so nothing here is free of it.

    So what this batch proves is: where the group has a legal write under
    the **client's** request method, and the input prefix lines up, the
    clause follows for every method and every status.  It does **not**
    prove that byte alignment alone gives body attribution when the two
    sides frame by different methods; that is untouched. *)
Definition AlignedAt (k : cconn) (w : bytes) : Prop :=
  (exists z, c_in k = w ++ z) \/ (exists z, w = c_in k ++ z).

Definition WroteFor (k : cconn) (s : sconn) (q : request)
    (ws : list response) (w : bytes) (dd : bool) (kk : conn) : Prop :=
  nth_error (vgroups s) (c_owner k) = Some ws /\ ws <> [] /\
  Wrote (req_method q) (offers_upgrade q) ws w dd kk.

Definition StartsAt (k : cconn) (s : sconn) (q : request)
    (ws : list response) (w : bytes) (dd : bool) (kk : conn) : Prop :=
  WroteFor k s q ws w dd kk /\ AlignedAt k w.

(** The split, said as an equation, so that no later statement can quietly
    count the method-relative half as part of the byte-position half. *)
Theorem starts_at_split k s q ws w dd kk :
  StartsAt k s q ws w dd kk <-> (WroteFor k s q ws w dd kk /\ AlignedAt k w).
Proof. split; intros H; exact H. Qed.

(** And the half that is method-relative, named on its own: it is the one
    that mentions [req_method q], and it is the one no execution domain is
    shown to supply. *)
Theorem wrote_for_is_method_relative k s q ws w dd kk :
  WroteFor k s q ws w dd kk -> Wrote (req_method q) (offers_upgrade q) ws w dd kk.
Proof. intros (_ & _ & W). exact W. Qed.

(** HS392 is where it comes from. *)
Theorem minvc_starts_at c d k s q : JRun c d jfresh (k, s) -> MInvC k s -> reads k ->
  nth_error (c_sent k) (c_owner k) = Some q -> got_of (c_owner k) (c_got k) = [] ->
  c_owner k < vdone s ->
  exists ws w dd kk, StartsAt k s q ws w dd kk.
Proof.
  intros R M Rd Q Eg Lt.
  destruct (read_starts_at_group c d k s q R M Rd Q Eg Lt) as (ws & w & dd & kk & Nw & Ne & Wr & D).
  exists ws, w, dd, kk. split; [|exact D].
  split; [exact Nw|]. split; [exact Ne|exact Wr].
Qed.

(** The first response of a group, and the octets the server wrote for it.
    Either they are a complete response at the front of [w], or the group
    is the one response that ends with the connection. *)
Lemma wrote_front m up ws w dd kk : Wrote m up ws w dd kk ->
  exists r t, ws = r :: t /\
    ((exists u w' k0, w = u ++ w' /\ RspOctets rstrict m u r k0) \/
     (ByClose rstrict m w r /\ t = [] /\ dd = true)).
Proof.
  intros W. inversion W as [? ? ? U I0 J0|? ? C|? ? ? ? ? ? ? U I0 NC W']; subst.
  - eexists _, []. split; [reflexivity|]. left. eexists _, [], _.
    split; [symmetry; apply app_nil_r|exact U].
  - eexists _, []. split; [reflexivity|]. right. split; [exact C|auto].
  - eexists _, _. split; [reflexivity|]. left. eexists _, _, _.
    split; [reflexivity|exact U].
Qed.

(** HS403: what the client reads at an aligned read point is the group's
    first response, by [HFDuplex.SentAs]: the head agrees semantically and
    the client's body is a **prefix** of the body the server settled on
    (HS-F180 -- not equality).  No condition on the method, so none on the
    status either.

    The one case left out is a group written off the connection's end with
    the client holding octets past that end; [HSIdle.AheadC] rules it out
    by a side condition on the write side, and [StartsAt] does not carry
    one. *)
Theorem starts_at_sentas ro e k s q ws w dd kk r' x' ck :
  StartsAt k s q ws w dd kk ->
  ClientSays ro e (req_method q) (c_in k) (CRead r' x' ck) ->
  (exists r t, ws = r :: t /\ SentAs r r') \/
  (dd = true /\ exists z, c_in k = w ++ z /\ z <> []).
Proof.
  intros ((Nw & Ne & Wr) & D) Hr.
  destruct (wrote_front _ _ _ _ _ _ Wr) as (r & t & Ews & [(u & w' & k0 & Ew & U)|(C & Et & Ed)]).
  - left. exists r, t. split; [exact Ews|].
    assert (E : exists v b, u ++ v = c_in k ++ b).
    { destruct D as [(z & Ec)|(z & Ec)].
      - exists (w' ++ z), []. rewrite app_nil_r, Ec, Ew, <- app_assoc. reflexivity.
      - exists w', z. rewrite <- Ew, Ec. reflexivity. }
    destruct E as (v & b & E).
    destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U E Hr) as (V & _).
    exact (sim_sent _ _ V).
  - destruct D as [(z & Ec)|(z & Ec)].
    + destruct z as [|z0 zs].
      * left. exists r, t. split; [exact Ews|].
        rewrite app_nil_r in Ec. rewrite <- Ec in C.
        apply (proj1 (cut_read ro e (req_method q) (c_in k) [] r r' x' ck
                        (eq_ind _ (fun y => ByClose rstrict _ y r) C _ (eq_sym (app_nil_r _))) Hr)).
      * right. split; [exact Ed|]. exists (z0 :: zs). split; [exact Ec|discriminate].
    + left. exists r, t. split; [exact Ews|].
      rewrite Ec in C.
      apply (proj1 (cut_read ro e (req_method q) (c_in k) z r r' x' ck C Hr)).
Qed.

(** Where the group is not written off the connection's end, nothing is
    left out. *)
Corollary starts_at_sentas_open ro e k s q ws w kk r' x' ck :
  StartsAt k s q ws w false kk ->
  ClientSays ro e (req_method q) (c_in k) (CRead r' x' ck) ->
  exists r t, ws = r :: t /\ SentAs r r'.
Proof.
  intros S Hr. destruct (starts_at_sentas ro e k s q ws w false kk r' x' ck S Hr)
    as [G|(Ed & _)]; [exact G|discriminate Ed].
Qed.

(** And where the client has only part of what the server wrote in, the
    connection's end makes no difference either. *)
Corollary starts_at_sentas_prefix ro e k s q ws w dd kk r' x' ck z :
  StartsAt k s q ws w dd kk -> w = c_in k ++ z ->
  ClientSays ro e (req_method q) (c_in k) (CRead r' x' ck) ->
  exists r t, ws = r :: t /\ SentAs r r'.
Proof.
  intros S Ec Hr.
  destruct (starts_at_sentas ro e k s q ws w dd kk r' x' ck S Hr) as [G|(_ & y & Ey & Ny)];
    [exact G|].
  exfalso. rewrite Ec in Ey. rewrite <- (app_nil_r (c_in k)) in Ey at 1.
  rewrite <- !app_assoc in Ey. apply app_inv_head in Ey. symmetry in Ey.
  destruct (app_eq_nil _ _ Ey) as (_ & Ey2). exact (Ny Ey2).
Qed.

(** The body half on its own, said in the words HS402 used. *)
Theorem starts_at_body ro e k s q ws w kk r' x' ck :
  StartsAt k s q ws w false kk ->
  ClientSays ro e (req_method q) (c_in k) (CRead r' x' ck) ->
  exists r t b, ws = r :: t /\ rsp_body r = rsp_body r' ++ b.
Proof.
  intros S Hr. destruct (starts_at_sentas_open ro e k s q ws w kk r' x' ck S Hr)
    as (r & t & Ews & V). destruct V as (_ & _ & _ & _ & b & Eb).
  exists r, t, b. split; [exact Ews|exact Eb].
Qed.

(** HS404: the obligation HS402 named is discharged, and the predicate it
    was named with is not needed.

    At a refusal answering a body-carrying method the header does **not**
    settle the body ([HSInduct.refusal_body_is_the_gap]), and the clause
    holds all the same. *)
Theorem refusal_body_closed ro e k s q ws w kk r' x' ck :
  StartsAt k s q ws w false kk ->
  ClientSays ro e (req_method q) (c_in k) (CRead r' x' ck) ->
  300 <= rsp_status r' -> rsp_status r' <> 304 -> req_method q <> s_HEAD ->
  ~ HeadDecides (req_method q) (rsp_status r') /\
  exists r t b, ws = r :: t /\ rsp_body r = rsp_body r' ++ b.
Proof.
  intros S Hr L3 N3 Nh. split.
  - exact (proj1 (refusal_body_is_the_gap (req_method q) (rsp_status r') L3 N3 Nh)).
  - exact (starts_at_body ro e k s q ws w kk r' x' ck S Hr).
Qed.

(** The step obligation of the separated induction, from the alignment
    alone.  [HSStart.run_start_gotat] asked for a group of one response
    and a method carrying no body; neither is needed. *)
Theorem starts_at_gotat ro e k k' s q ws w kk r' x' ck :
  StartsAt k s q ws w false kk ->
  ClientSays ro e (req_method q) (c_in k) (CRead r' x' ck) ->
  got_of (c_owner k) (c_got k) = [] ->
  c_got k' = c_got k ++ [(c_owner k, r')] -> c_owner k' = c_owner k ->
  GotAt (c_owner k) k' s.
Proof.
  intros S Hr Eg Eg' Eo.
  destruct (starts_at_sentas_open ro e k s q ws w kk r' x' ck S Hr) as (r & t & Ews & V).
  exists ws. split; [exact (proj1 (proj1 S))|].
  rewrite (filed_once (c_owner k) k k' r' Eg Eg'). cbn [length firstn].
  rewrite Ews. cbn [firstn].
  split; [constructor; [exact V|constructor]|].
  rewrite Eo. intros Lt. exfalso. lia.
Qed.

(** The same at the run level: [HSStart.run_start_gotat] with the method
    condition gone.  What takes its place is not a condition on the
    response but one on the group's write -- that it does not end with the
    connection -- and that is the only case [starts_at_sentas] leaves
    out. *)
Theorem minvc_gotat c d k s k' q ro e r' x' ck :
  JRun c d jfresh (k, s) -> MInvC k s -> reads k ->
  nth_error (c_sent k) (c_owner k) = Some q -> got_of (c_owner k) (c_got k) = [] ->
  c_owner k < vdone s ->
  (forall ws w dd kk, StartsAt k s q ws w dd kk -> dd = false) ->
  ClientSays ro e (req_method q) (c_in k) (CRead r' x' ck) ->
  c_got k' = c_got k ++ [(c_owner k, r')] -> c_owner k' = c_owner k ->
  GotAt (c_owner k) k' s.
Proof.
  intros R M Rd Q Eg Lt Nd Hr Eg' Eo.
  destruct (minvc_starts_at c d k s q R M Rd Q Eg Lt) as (ws & w & dd & kk & S).
  rewrite (Nd ws w dd kk S) in S.
  exact (starts_at_gotat ro e k k' s q ws w kk r' x' ck S Hr Eg Eg' Eo).
Qed.

(** ** HS405: where the two obligations stand

    The first is discharged **in this form**: where the group has a legal
    write under the client's request method and the read point lines up,
    the clause holds for every method and every status, with the body as a
    prefix.  What is left of it is the premise itself, and HS-F179 says
    that premise is two things, not one: the byte position ([AlignedAt])
    and the method-relative write ([WroteFor]).

    The second is untouched, and HS-F181 corrects how the first form of
    this file put it.  [starts_at_gotat] supplies **one constructor's
    obligation at one index**; it does not give [GotAt -> ButRun], which
    does not hold on its own -- that still needs the path, the server
    steps' [HSKeepBut.GroupsKeep], every filing step, and the exempt
    index.  So "every link is machine-checked" is withdrawn: what is
    machine-checked is each link's **statement of what to supply**.  And
    **no domain is shown to give any of them**.  [StartsAt] is proved here only
    from [HSIdle.MInvC] ([minvc_starts_at]), and [MInvC] itself is not
    proved on the domains: HS-IV-R showed it too strong on a general
    [HFConn.JRun], on a witness whose server configuration lies outside the
    frozen domain, so whether it holds on [HSFixed.DomKeep] and
    [HSFixed.DomShould] is open in both directions. *)
Theorem body_obligation_discharged ro e k s q ws w kk r' x' ck :
  StartsAt k s q ws w false kk ->
  ClientSays ro e (req_method q) (c_in k) (CRead r' x' ck) ->
  exists r t, ws = r :: t /\ SentAs r r' /\
    (forall st, 300 <= st -> st <> 304 -> req_method q <> s_HEAD ->
       ~ HeadDecides (req_method q) st).
Proof.
  intros S Hr. destruct (starts_at_sentas_open ro e k s q ws w kk r' x' ck S Hr)
    as (r & t & Ews & V).
  exists r, t. split; [exact Ews|]. split; [exact V|].
  intros st L3 N3 Nh. exact (proj1 (refusal_body_is_the_gap (req_method q) st L3 N3 Nh)).
Qed.

(** The second obligation, stated as what is missing rather than as what
    holds: the alignment is proved from the invariant, and the invariant
    is not proved on the domains.  So the chain
    [StartsAt] -> [GotAt] -> [ButRun] -> [StrictAttrib] is complete, and
    its first link is not supplied by [HSFixed.DomKeep] or
    [HSFixed.DomShould]. *)
Theorem alignment_is_what_is_left c d k s q :
  JRun c d jfresh (k, s) -> MInvC k s -> reads k ->
  nth_error (c_sent k) (c_owner k) = Some q -> got_of (c_owner k) (c_got k) = [] ->
  c_owner k < vdone s ->
  (exists ws w dd kk, StartsAt k s q ws w dd kk) /\
  (forall ro e ws w kk k' r' x' ck, StartsAt k s q ws w false kk ->
     ClientSays ro e (req_method q) (c_in k) (CRead r' x' ck) ->
     c_got k' = c_got k ++ [(c_owner k, r')] -> c_owner k' = c_owner k ->
     GotAt (c_owner k) k' s).
Proof.
  intros R M Rd Q Eg Lt. split.
  - exact (minvc_starts_at c d k s q R M Rd Q Eg Lt).
  - intros ro e ws w kk k' r' x' ck S Hr Eg' Eo.
    exact (starts_at_gotat ro e k k' s q ws w kk r' x' ck S Hr Eg Eg' Eo).
Qed.
