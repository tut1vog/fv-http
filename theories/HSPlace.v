(** * HS-IV-Q, fourth batch: reading at the same octet

    HS-F158 asked for the positions to be kept, HS353a to HS355c for the
    correspondence between them.  This file proves the step that makes
    the positions worth keeping: **two readings that start at the same
    octet read the same header**, whichever of the two reaches further,
    and whatever each side believes the response answers.

    It needs no framing agreement, and in particular it does not assume
    that the client's octets reach the end of the server's response: the
    header is settled before the body, so a client that stops short, or
    reads on past, still reads that header.  What is left after it is one
    arithmetic question -- whether the two starts are the same offset --
    and that is exactly where a client's drift shows up.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HSFixed HSRHead HSAlign HSMinv HFDuplexEx HFMultiEx SORead SOResp.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** Two beginnings of one string

    Of two beginnings of the same octets, one is a beginning of the
    other. *)
Lemma begins_common a b c : Begins a c -> Begins b c -> Begins a b \/ Begins b a.
Proof.
  intros (u & Ea) (v & Eb). rewrite Eb in Ea.
  destruct (app_eq_app _ _ _ _ Ea) as (l & [(E1 & _)|(E1 & _)]);
    [left; exists l; exact E1|right; exists l; exact E1].
Qed.

Lemma prefix_at_length (p q x y : bytes) : p ++ x = q ++ y -> length p = length q -> p = q.
Proof.
  intros E L.
  assert (Ep : firstn (length p) (p ++ x) = p)
    by (rewrite firstn_app, firstn_all, Nat.sub_diag; cbn [firstn]; apply app_nil_r).
  assert (Eq : firstn (length q) (q ++ y) = q)
    by (rewrite firstn_app, firstn_all, Nat.sub_diag; cbn [firstn]; apply app_nil_r).
  rewrite <- Ep, E, L. exact Eq.
Qed.

(** ** HS355a: the same start settles the header

    [HSRHead.HeadOctets] of the server's response and a client's
    [Response.Resp] that begins at the same octet of the same string: the
    header the client read is that response's header. *)
Theorem head_same_start u r0 a r rq eof m2 x2 c2 cmn :
  HeadOctets u r0 -> Resp rq eof m2 a r x2 c2 -> Begins u cmn -> Begins a cmn ->
  rsp_version r = rsp_version r0 /\ rsp_status r = rsp_status r0 /\
  fs_sim (rsp_fields r) (rsp_fields r0) /\
  says_close (rsp_fields r) = says_close (rsp_fields r0).
Proof.
  intros Ho H Bu Ba. destruct (begins_common u a cmn Bu Ba) as [(y & Ey)|(y & Ey)].
  - subst a. exact (head_octets_close u r0 y rq eof m2 r x2 c2 Ho H).
  - destruct Ho as (x' & Hh). rewrite Ey in Hh.
    inversion H as [x0 maj minor st rs fs x1 body tr x0' c0 c1 Hh2 Em Hb Hc]; subst.
    cbn [rsp_version rsp_status rsp_reason rsp_fields].
    destruct (rhead_prefix_one rq rstrict a y (1, minor) st rs fs x1
                (rsp_version r0) (rsp_status r0) (rsp_reason r0) (rsp_fields r0) x' Hh2 Hh)
      as (Ev & Es & _ & _ & Ef).
    split; [exact Ev|]. split; [exact Es|]. split; [exact Ef|exact (says_close_sim _ _ Ef)].
Qed.

(** ** HS355b: the same start, as offsets in the two sides' octets

    The client read at offset [length p1] of what it has received, the
    server's response begins at offset [length p2] of what it has
    written, and what the client has received is a beginning of what the
    server has written.  Equal offsets, and the header is settled. *)
Theorem place_head p1 p2 a z u r0 r rq eof m2 x2 c2 cs ss :
  cs = p1 ++ a -> ss = p2 ++ u ++ z -> Begins cs ss -> length p1 = length p2 ->
  HeadOctets u r0 -> Resp rq eof m2 a r x2 c2 ->
  rsp_version r = rsp_version r0 /\ rsp_status r = rsp_status r0 /\
  fs_sim (rsp_fields r) (rsp_fields r0) /\
  says_close (rsp_fields r) = says_close (rsp_fields r0).
Proof.
  intros Ec Es (w & Bw) L Ho H.
  assert (E1 : p1 ++ (a ++ w) = p2 ++ (u ++ z))
    by (rewrite app_assoc, <- Ec, <- Es; symmetry; exact Bw).
  pose proof (prefix_at_length p1 p2 (a ++ w) (u ++ z) E1 L) as Ep.
  rewrite Ep in E1. apply app_inv_head in E1.
  refine (head_same_start u r0 a r rq eof m2 x2 c2 (a ++ w) Ho H _ _).
  - exists z. exact E1.
  - exists w. reflexivity.
Qed.

(** ** HS353a and HS354a: the condition, with the intervals in it

    The record filed under a number was read at the offset where the
    response it is a record of begins -- the server's group start and
    in-group start together ([SOResp.Piece] gives the second), against
    the client's own read point.  Nothing here is about [HFMulti.Framings]. *)
Definition GotAtOffset (k : cconn) (s : sconn) : Prop :=
  forall i ws r, nth_error (s_said s) i = Some ws -> In (i, r) (c_got k) ->
    exists p1 a p2 zz m up w j r0 pp u,
      c_all k = p1 ++ a /\ s_out s = p2 ++ u ++ zz /\ length p1 = length p2 /\
      Piece m up ws w j r0 pp u /\
      exists rq eof m2 x2 c2, Resp rq eof m2 a r x2 c2.

Theorem got_at_offset_head c d k s i ws r : JRun c d jfresh (k, s) -> GotAtOffset k s ->
  nth_error (s_said s) i = Some ws -> In (i, r) (c_got k) ->
  exists m up w j r0 pp u, Piece m up ws w j r0 pp u /\
    rsp_version r = rsp_version r0 /\ rsp_status r = rsp_status r0 /\
    fs_sim (rsp_fields r) (rsp_fields r0) /\
    says_close (rsp_fields r) = says_close (rsp_fields r0).
Proof.
  intros R A N I0.
  destruct (A i ws r N I0)
    as (p1 & a & p2 & zz & m & up & w & j & r0 & pp & u & Ec & Es & L & P & (rq & eof & m2 & x2 & c2 & H)).
  destruct (conn_ends c d k s R) as (_ & _ & _ & Bg).
  exists m, up, w, j, r0, pp, u. split; [exact P|].
  exact (place_head p1 p2 a zz u r0 r rq eof m2 x2 c2 (c_all k) (s_out s)
           Ec Es Bg L (piece_head m up ws w j r0 pp u P) H).
Qed.

(** And the close declaration with it: where the record is of the group's
    last response, the declaration the server made is the one the client
    read, so [HSClose.close_stops_client] applies.  This is HS350's
    conclusion with the actual positions in place of the existential
    octets. *)
Corollary got_at_offset_close c d k s i ws r : JRun c d jfresh (k, s) -> GotAtOffset k s ->
  nth_error (s_said s) i = Some ws -> In (i, r) (c_got k) ->
  exists m up w j r0 pp u, Piece m up ws w j r0 pp u /\
    (says_close (rsp_fields r0) = true -> says_close (rsp_fields r) = true).
Proof.
  intros R A N I0.
  destruct (got_at_offset_head c d k s i ws r R A N I0)
    as (m & up & w & j & r0 & pp & u & P & _ & _ & _ & Ec).
  exists m, up, w, j, r0, pp, u. split; [exact P|intros Cl; exact (eq_trans Ec Cl)].
Qed.

Corollary got_at_offset_stops c d k s i ws r : JRun c d jfresh (k, s) -> GotAtOffset k s ->
  nth_error (s_said s) i = Some ws -> In (i, r) (c_got k) ->
  (forall m up w j r0 pp u, Piece m up ws w j r0 pp u -> says_close (rsp_fields r0) = true) ->
  ~ reads k.
Proof.
  intros R A N I0 Cl.
  destruct (got_at_offset_close c d k s i ws r R A N I0) as (m & up & w & j & r0 & pp & u & P & Ck).
  destruct (conn_ends c d k s R) as (R1 & _).
  exact (close_stops_client c k i r R1 I0 (Ck (Cl m up w j r0 pp u P))).
Qed.
