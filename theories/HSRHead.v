(** * HS-IV-Q, first batch: HS346 to HS355, the response header

    The question this round turns on is how to attribute responses
    without assuming that the two sides agree on framing.  The header is
    where that is possible: [Response.RHead] does not mention the request
    method at all, so two readings of the same octets -- whatever method
    each side believes the response answers, and whatever profile each
    reads at -- are readings of the same header.

    That is this file: the header is unique up to field similarity
    (HS346, HS347), it does not change when more octets arrive (HS348,
    HS349), and therefore the "close" a server declared in a response it
    wrote is the "close" any client reads from those octets (HS350 to
    HS352).  None of it needs [HFMulti.Framings], and none of it needs a
    decision from HF: the pattern is the one [theories/Response.v]
    already uses ([Response.RHead_mono], [Response.rhead_exec_complete],
    [SpRun.field_values_sim]).

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HSFixed HFDuplexEx HFMultiEx SORead SOResp.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** HS346: one header per octet string

    Two readings of the same octets agree on the status line and on where
    the header ends, and their field lists are similar
    ([SpRun.fs_sim]): both reduce to the same run of the header reader,
    which takes no method. *)
Theorem rhead_one rp rq x ver st rs fs x' ver2 st2 rs2 fs2 x2 :
  RHead rp x ver st rs fs x' -> RHead rq x ver2 st2 rs2 fs2 x2 ->
  ver = ver2 /\ st = st2 /\ rs = rs2 /\ x' = x2 /\ fs_sim fs fs2.
Proof.
  intros H1 H2.
  apply (RHead_mono rp rlenient (rprofile_le_lenient rp)) in H1.
  apply (RHead_mono rq rlenient (rprofile_le_lenient rq)) in H2.
  destruct (rhead_exec_complete rlenient _ _ _ _ _ _ H1 (S (length x)) ltac:(lia)) as (fA & EA & SA).
  destruct (rhead_exec_complete rlenient _ _ _ _ _ _ H2 (S (length x)) ltac:(lia)) as (fB & EB & SB).
  rewrite EA in EB. injection EB as Ev Es Er Ef Ex. subst.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  exact (fs_sim_trans _ _ _ SA (fs_sim_sym _ _ SB)).
Qed.

(** ** HS347: what that gives of the fields

    Field similarity keeps the semantics of every field
    ([SpRun.field_values_sim]), and in particular the connection options,
    so the "close" declaration is the same
    ([HFDuplex.says_close_sim]). *)
Corollary rhead_field_values rp rq x ver st rs fs x' ver2 st2 rs2 fs2 x2 nm :
  RHead rp x ver st rs fs x' -> RHead rq x ver2 st2 rs2 fs2 x2 ->
  map sq (field_values nm fs) = map sq (field_values nm fs2).
Proof.
  intros H1 H2. destruct (rhead_one rp rq x ver st rs fs x' ver2 st2 rs2 fs2 x2 H1 H2) as (_ & _ & _ & _ & Ef).
  exact (field_values_sim nm fs fs2 Ef).
Qed.

Corollary rhead_says_close rp rq x ver st rs fs x' ver2 st2 rs2 fs2 x2 :
  RHead rp x ver st rs fs x' -> RHead rq x ver2 st2 rs2 fs2 x2 ->
  says_close fs = says_close fs2.
Proof.
  intros H1 H2. destruct (rhead_one rp rq x ver st rs fs x' ver2 st2 rs2 fs2 x2 H1 H2) as (_ & _ & _ & _ & Ef).
  exact (says_close_sim fs fs2 Ef).
Qed.

(** The same at the level of a whole response: whatever method either
    side believes the response answers, the two agree on its version,
    status, reason, header fields and close declaration.  Only the body
    is left out -- that is where the method does come in. *)
Theorem resp_head_one rp rq eof eof2 m m2 x r r2 x' x2 c c2 :
  Resp rp eof m x r x' c -> Resp rq eof2 m2 x r2 x2 c2 ->
  rsp_version r = rsp_version r2 /\ rsp_status r = rsp_status r2 /\ rsp_reason r = rsp_reason r2 /\
  fs_sim (rsp_fields r) (rsp_fields r2) /\ says_close (rsp_fields r) = says_close (rsp_fields r2).
Proof.
  intros H1 H2.
  inversion H1 as [x0 maj minor st rs fs x1 body tr x0' c0 c1 Hh Em Hb Hc Ex0 Er Ex Ec]; subst.
  inversion H2 as [y0 maj2 minor2 st2 rs2 fs2 y1 body2 tr2 y0' d0 d1 Hh2 Em2 Hb2 Hc2 Ey0 Er2 Ey Ed]; subst.
  cbn [rsp_version rsp_status rsp_reason rsp_fields].
  destruct (rhead_one rp rq x (1, minor) st rs fs x1 (1, minor2) st2 rs2 fs2 y1 Hh Hh2)
    as (Ev & Es & Er3 & _ & Ef).
  split; [exact Ev|]. split; [exact Es|]. split; [exact Er3|].
  split; [exact Ef|exact (says_close_sim fs fs2 Ef)].
Qed.

(** ** HS348 and HS349: more octets do not change the header

    The header reader stops at the blank line, so octets after it are
    untouched, and a header read from a prefix is the header read from
    any extension of it.  (The body is not covered: how far it reaches
    does depend on the method.) *)
Lemma pline_more p pos x y c x1 : pline p pos x = LOk c x1 -> pline p pos (x ++ y) = LOk c (x1 ++ y).
Proof. unfold pline. apply line_app_ok. Qed.

Lemma fields_more p pos cur first x fs x' y :
  Fields p pos cur first x fs x' -> Fields p pos cur first (x ++ y) fs (x' ++ y).
Proof.
  induction 1.
  - eapply F_end; [apply pline_more|]; eassumption.
  - eapply F_field; [apply pline_more|..]; eassumption.
  - eapply F_field_ws; [|apply pline_more| | | | |]; eassumption.
  - eapply F_ws_line; [|apply pline_more| |]; eassumption.
  - eapply F_obs_fold; [|apply pline_more| |]; eassumption.
Qed.

Lemma rhead_more rp x ver st rs fs x' y : RHead rp x ver st rs fs x' -> RHead rp (x ++ y) ver st rs fs (x' ++ y).
Proof.
  destruct 1 as [x0 c x1 ver0 st0 rs0 fs0 x0' E Hs F].
  exact (RH_intro rp (x0 ++ y) c (x1 ++ y) ver0 st0 rs0 fs0 (x0' ++ y)
           (pline_more _ _ _ y _ _ E) Hs (fields_more _ _ _ _ _ _ _ y F)).
Qed.

Theorem rhead_prefix_one rp rq x y ver st rs fs x' ver2 st2 rs2 fs2 x2 :
  RHead rp x ver st rs fs x' -> RHead rq (x ++ y) ver2 st2 rs2 fs2 x2 ->
  ver = ver2 /\ st = st2 /\ rs = rs2 /\ x2 = x' ++ y /\ fs_sim fs fs2.
Proof.
  intros H1 H2.
  destruct (rhead_one rp rq (x ++ y) ver st rs fs (x' ++ y) ver2 st2 rs2 fs2 x2
              (rhead_more rp x ver st rs fs x' y H1) H2) as (Ev & Es & Er & Ex & Ef).
  split; [exact Ev|]. split; [exact Es|]. split; [exact Er|].
  split; [exact (eq_sym Ex)|exact Ef].
Qed.

(** ** HS350: the close a server wrote is the close a client reads

    This is the cross-end step HS-F147 found missing, and it needs
    neither [HFMulti.Framings] nor any attribution theorem, so it is not
    circular: the server wrote the response out ([RSer.rser], the
    serialiser its own writing step uses), the client read a response
    from octets that begin with it, and by HS346 the two readings of
    those octets are readings of one header.  The method the client
    believed it was answering does not enter. *)
Theorem written_close_kept m r y rq eof m2 r2 x2 c2 : rser_ok m r = true ->
  Resp rq eof m2 (rser r ++ y) r2 x2 c2 ->
  rsp_version r2 = rsp_version r /\ rsp_status r2 = rsp_status r /\
  fs_sim (rsp_fields r2) (rsp_fields r) /\
  says_close (rsp_fields r2) = says_close (rsp_fields r).
Proof.
  intros Ok H.
  destruct (resp_head_one rq rstrict eof eof m2 m (rser r ++ y) r2 r x2 y c2 _ H
              (rser_roundtrip m r eof y Ok)) as (Ev & Es & _ & Ef & Ec).
  split; [exact Ev|]. split; [exact Es|]. split; [exact Ef|exact Ec].
Qed.

(** And the use it was wanted for: a client that filed such a response
    has stopped reading, whatever method it filed it under. *)
Corollary written_close_stops c k i m r y rq eof m2 r2 x2 c2 : KRun c cfresh k ->
  rser_ok m r = true -> Resp rq eof m2 (rser r ++ y) r2 x2 c2 -> In (i, r2) (c_got k) ->
  says_close (rsp_fields r) = true -> ~ reads k.
Proof.
  intros R Ok H I0 Cl.
  destruct (written_close_kept m r y rq eof m2 r2 x2 c2 Ok H) as (_ & _ & _ & Ec).
  exact (close_stops_client c k i r2 R I0 (eq_trans Ec Cl)).
Qed.

(** ** HS351: only the final response has to be kept (HS-F152)

    [HSClose.CloseKept] asks for the group's last declaration at every
    record filed under that number, interim records included.  That is
    stronger than the chain uses: one filed record with the declaration
    already stops the client.  So the obligation is cut down to the
    records that are not interim ([Response.interim]), and the step to
    [HSClose.close_kept_stops] survives the cut. *)
Definition CloseKeptFinal (k : cconn) (s : sconn) : Prop :=
  forall i ws r, nth_error (s_said s) i = Some ws -> In (i, r) (c_got k) ->
    interim (rsp_status r) = false ->
    says_close (rsp_fields (last ws none_yet)) = true -> says_close (rsp_fields r) = true.

Theorem close_kept_final k s : CloseKept k s -> CloseKeptFinal k s.
Proof. intros Ck i ws r N I0 _ Cl. exact (Ck i ws r N I0 Cl). Qed.

Theorem close_final_stops c k s i ws r : KRun c cfresh k -> CloseKeptFinal k s ->
  nth_error (s_said s) i = Some ws -> interim (rsp_status r) = false ->
  says_close (rsp_fields (last ws none_yet)) = true ->
  In (i, r) (c_got k) -> ~ reads k.
Proof. intros R Ck N Fi Cl I0. exact (close_stops_client c k i r R I0 (Ck i ws r N I0 Fi Cl)). Qed.

Corollary close_final_stops_filing c k k' s i ws r : KRun c cfresh k -> CloseKeptFinal k s ->
  nth_error (s_said s) i = Some ws -> interim (rsp_status r) = false ->
  says_close (rsp_fields (last ws none_yet)) = true ->
  In (i, r) (c_got k) -> KStep c k k' -> c_got k' = c_got k.
Proof.
  intros R Ck N Fi Cl I0 H.
  exact (stopped_files_nothing c k k' (close_final_stops c k s i ws r R Ck N Fi Cl I0) H).
Qed.

(** ** HS352: the obligation discharged where the octets line up

    HS350 discharges [CloseKeptFinal] at a number whose record the client
    read from the group's last response as the server wrote it -- the
    interim premise is not even needed there.  What remains of the
    bridge is therefore not a fact about close at all: it is the octet
    alignment, that the client's record at [i] was read from those
    octets.  HS353 to HS355 are about that, and nothing else. *)
Definition ReadAligned (k : cconn) (s : sconn) (i : nat) : Prop :=
  forall ws r, nth_error (s_said s) i = Some ws -> In (i, r) (c_got k) ->
    exists m m2 rq eof y x2 c2, rser_ok m (last ws none_yet) = true /\
      Resp rq eof m2 (rser (last ws none_yet) ++ y) r x2 c2.

Theorem aligned_close_kept k s i : ReadAligned k s i ->
  forall ws r, nth_error (s_said s) i = Some ws -> In (i, r) (c_got k) ->
    says_close (rsp_fields (last ws none_yet)) = true -> says_close (rsp_fields r) = true.
Proof.
  intros A ws r N I0 Cl.
  destruct (A ws r N I0) as (m & m2 & rq & eof & y & x2 & c2 & Ok & H).
  destruct (written_close_kept m (last ws none_yet) y rq eof m2 r x2 c2 Ok H) as (_ & _ & _ & Ec).
  exact (eq_trans Ec Cl).
Qed.

Theorem aligned_close_final k s : (forall i, ReadAligned k s i) -> CloseKeptFinal k s.
Proof. intros A i ws r N I0 _ Cl. exact (aligned_close_kept k s i (A i) ws r N I0 Cl). Qed.

(** ** HS353: the octets a server writes spell the header it wrote

    Both ways a server may put a response on the wire give the same
    thing: octets that begin with that response's header.
    [HFOctets.RspOctets] (a framed response, [HFDuplex.W_final] and
    [HFDuplex.W_interim]) spells the whole response; [HFOctets.ByClose]
    (a body the close delimits, [HFDuplex.W_close]) spells the header and
    then runs on.  The header is all the bridge needs. *)
Definition HeadOctets (u : bytes) (r : response) : Prop :=
  exists x', RHead rstrict u (rsp_version r) (rsp_status r) (rsp_reason r) (rsp_fields r) x'.

Lemma rspoctets_head m u r k : RspOctets rstrict m u r k -> HeadOctets u r.
Proof.
  intros Ro. destruct (Ro false) as (_ & Sp). specialize (Sp []). rewrite app_nil_r in Sp.
  inversion Sp as [x0 maj minor st rs fs x1 body tr x0' c0 c1 Hh]; subst.
  cbn [rsp_version rsp_status rsp_reason rsp_fields]. exists x1. exact Hh.
Qed.

Lemma byclose_head m u r : ByClose rstrict m u r -> HeadOctets u r.
Proof.
  intros (minor & st & rs & fs & h & Hh & _ & _ & Er & _).
  rewrite Er. cbn [rsp_version rsp_status rsp_reason rsp_fields]. exists (rsp_body r). exact Hh.
Qed.

(** What a client reads at those octets is that header, whatever method
    it reads under and however much more has arrived. *)
Theorem head_octets_close u r y rq eof m2 r2 x2 c2 :
  HeadOctets u r -> Resp rq eof m2 (u ++ y) r2 x2 c2 ->
  rsp_version r2 = rsp_version r /\ rsp_status r2 = rsp_status r /\
  fs_sim (rsp_fields r2) (rsp_fields r) /\
  says_close (rsp_fields r2) = says_close (rsp_fields r).
Proof.
  intros (x' & Hh) H.
  inversion H as [x0 maj minor st rs fs x1 body tr x0' c0 c1 Hh2]; subst.
  cbn [rsp_version rsp_status rsp_reason rsp_fields].
  destruct (rhead_prefix_one rstrict rq u y _ _ _ _ x' (1, minor) st rs fs x1 Hh Hh2)
    as (Ev & Es & _ & _ & Ef).
  split; [exact (eq_sym Ev)|]. split; [exact (eq_sym Es)|].
  split; [exact (fs_sim_sym _ _ Ef)|exact (eq_sym (says_close_sim _ _ Ef))].
Qed.

(** ** HS354: where a group's last response sits in the group's octets

    A group is written out in order ([HFDuplex.Wrote]), so its text ends
    with the octets of its last response -- the one whose close
    declaration the chain is about. *)
Lemma last_cons_ne {A : Type} (a : A) (l : list A) d : l <> [] -> last (a :: l) d = last l d.
Proof. destruct l as [|b l]; [congruence|reflexivity]. Qed.

Lemma wrote_nonnil m up ws w d k : Wrote m up ws w d k -> ws <> [].
Proof. destruct 1; discriminate. Qed.

Lemma wrote_last m up ws w d k : Wrote m up ws w d k ->
  exists v u, w = v ++ u /\ HeadOctets u (last ws none_yet).
Proof.
  induction 1 as [r u k0 Ro ? ?|r u Bc|r u k0 ws w d k Ro ? ? W IH].
  - exists [], u. split; [reflexivity|]. exact (rspoctets_head _ _ _ _ Ro).
  - exists [], u. split; [reflexivity|]. exact (byclose_head _ _ _ Bc).
  - destruct IH as (v & u2 & Ew & Ho). exists (u ++ v), u2.
    rewrite Ew, app_assoc. split; [reflexivity|].
    rewrite (last_cons_ne r ws none_yet (wrote_nonnil _ _ _ _ _ _ W)). exact Ho.
Qed.

Lemma replied_wrote a ws w k : Replied a ws w k -> exists m up d, Wrote m up ws w d k.
Proof.
  destruct a as [q|st m|m]; cbn [Replied].
  - intros (d & W). exists (req_method q), (offers_upgrade q), d. exact W.
  - intros (r & d & -> & _ & W). exists m, false, d. exact W.
  - intros (r & d & -> & _ & W). exists m, false, d. exact W.
Qed.

(** Where a group's octets sit in what the server has written. *)
Lemma replies_split l rs v k i ws : Replies l rs v k -> nth_error rs i = Some ws ->
  exists w v1 v2 k', Replied (nth_default (Idled []) l i) ws w k' /\ v = v1 ++ w ++ v2.
Proof.
  induction 1 as [|l rs v a ws0 w k Rp IH Rd]; intros N; [destruct i; discriminate N|].
  destruct (Nat.lt_ge_cases i (length rs)) as [Lt|Ge].
  - rewrite nth_error_app1 in N by exact Lt.
    destruct (IH N) as (w' & v1 & v2 & k' & Rd' & Ev).
    exists w', v1, (v2 ++ w), k'. unfold nth_default in *.
    rewrite nth_error_app1 by (rewrite <- (replies_length _ _ _ _ Rp); exact Lt).
    split; [exact Rd'|]. rewrite Ev, !app_assoc. reflexivity.
  - assert (i = length rs) as Ei.
    { destruct (Nat.eq_dec i (length rs)) as [E|E]; [exact E|].
      exfalso. rewrite nth_error_app2 in N by exact Ge.
      destruct (i - length rs) as [|n] eqn:En; [lia|destruct n; discriminate N]. }
    subst i. rewrite nth_error_app2, Nat.sub_diag in N by lia. injection N as <-.
    exists w, v, [], k. unfold nth_default.
    rewrite nth_error_app2 by (rewrite <- (replies_length _ _ _ _ Rp); lia).
    rewrite <- (replies_length _ _ _ _ Rp), Nat.sub_diag.
    split; [exact Rd|]. rewrite app_nil_r. reflexivity.
Qed.

(** ** HS355: the server's half of the alignment, discharged

    For every group a server run has written, its output does hold the
    octets of that group's last response, with its header
    ([HeadOctets]).  Nothing here is assumed about framing: it comes out
    of the writing step itself. *)
Theorem server_last_head c s i ws : SRun c sfresh s -> nth_error (s_said s) i = Some ws ->
  exists v u z, s_out s ++ s_left s = v ++ u ++ z /\ HeadOctets u (last ws none_yet).
Proof.
  intros R N. pose proof (run_inv _ _ _ (fresh_inv c) R) as [_ _ (k & u0 & Eo & P & _) _ _].
  destruct (replies_split _ _ _ _ i ws P N) as (w & v1 & v2 & k' & Rd & Ev).
  destruct (replied_wrote _ _ _ _ Rd) as (m & up & d & W).
  destruct (wrote_last _ _ _ _ _ _ W) as (v & u & Ew & Ho).
  exists (v1 ++ v), u, (v2 ++ pre_text (s_pre s)).
  split; [|exact Ho]. rewrite Eo, Ev, Ew, !app_assoc. reflexivity.
Qed.

(** So the bridge HS-F147 asked for is now one premise about offsets
    alone: that the record the client filed under a number was read at
    the octets of that group's last response.  Under it, the close
    declaration is kept -- all of [HSClose.CloseKept], not only its final
    part, and with no appeal to [HFMulti.Framings] or to any attribution
    theorem. *)
Definition GotAtGroup (k : cconn) (s : sconn) : Prop :=
  forall i ws r, nth_error (s_said s) i = Some ws -> In (i, r) (c_got k) ->
    exists u y rq eof m2 x2 c2, HeadOctets u (last ws none_yet) /\ Resp rq eof m2 (u ++ y) r x2 c2.

Theorem got_at_group_kept k s : GotAtGroup k s -> CloseKept k s.
Proof.
  intros A i ws r N I0 Cl.
  destruct (A i ws r N I0) as (u & y & rq & eof & m2 & x2 & c2 & Ho & H).
  destruct (head_octets_close u (last ws none_yet) y rq eof m2 r x2 c2 Ho H) as (_ & _ & _ & Ec).
  exact (eq_trans Ec Cl).
Qed.

Theorem got_at_group_stops c k s i ws r : KRun c cfresh k -> GotAtGroup k s ->
  nth_error (s_said s) i = Some ws -> says_close (rsp_fields (last ws none_yet)) = true ->
  In (i, r) (c_got k) -> ~ reads k.
Proof. intros R A N Cl I0. exact (close_kept_stops c k s i ws r R (got_at_group_kept k s A) N Cl I0). Qed.

(** And the same premise gives the group's status and fields at the
    client, which is the attribution the 408 argument needs of the
    response it filed: the client's record and the server's last response
    of that group are the same message as far as the header goes. *)
Theorem got_at_group_head k s i ws r : GotAtGroup k s ->
  nth_error (s_said s) i = Some ws -> In (i, r) (c_got k) ->
  rsp_version r = rsp_version (last ws none_yet) /\ rsp_status r = rsp_status (last ws none_yet) /\
  fs_sim (rsp_fields r) (rsp_fields (last ws none_yet)).
Proof.
  intros A N I0. destruct (A i ws r N I0) as (u & y & rq & eof & m2 & x2 & c2 & Ho & H).
  destruct (head_octets_close u (last ws none_yet) y rq eof m2 r x2 c2 Ho H) as (Ev & Es & Ef & _).
  split; [exact Ev|]. split; [exact Es|exact Ef].
Qed.

(** ** HS-F157: by place in the group, not by its last response

    [GotAtGroup] asks of every record filed under a number that it was
    read at the group's last response.  A client files interim responses
    too ([HFClientConn.K_interim]), so where a group has interim
    responses before its final one that asks too much: it would make
    those records agree with the final one.  The condition and what it
    gives are kept as they are -- they are used below the point where
    interim records matter -- and the correspondence is restated here by
    place inside the group, which is what full attribution needs.

    [SOResp.Piece] is that place, and it is already there: the [j]-th
    response of a group written as [w], with the interim texts [p] before
    it and its own octets [t].  Its octets spell its header, whichever of
    the three ways the server wrote it. *)
Lemma wrote_single_head m up r w d k : Wrote m up [r] w d k -> HeadOctets w r.
Proof.
  intros W. remember [r] as ws eqn:E.
  destruct W as [r0 u k0 Ro Ni Nu|r0 u Bc|r0 u k0 ws0 w0 d0 k1 Ro Ni Nc W0].
  - injection E as <-. exact (rspoctets_head _ _ _ _ Ro).
  - injection E as <-. exact (byclose_head _ _ _ Bc).
  - injection E as <- E0. exfalso. exact (wrote_nonnil _ _ _ _ _ _ W0 E0).
Qed.

Lemma piece_head m up ws w j r p t : Piece m up ws w j r p t -> HeadOctets t r.
Proof.
  induction 1 as [r0 w0 d k W|r0 u k0 ws0 w0 Ro ? ?|r0 u k0 ws0 w0 j0 r' p0 t0 Ro ? ? IH];
    [exact (wrote_single_head _ _ _ _ _ _ W)|exact (rspoctets_head _ _ _ _ Ro)|exact IH].
Qed.

(** The record filed under a number was read at the octets of the
    response of that group that it is a record of -- not of its last. *)
Definition GotAtPiece (k : cconn) (s : sconn) : Prop :=
  forall i ws r, nth_error (s_said s) i = Some ws -> In (i, r) (c_got k) ->
    exists m up w j r0 p t y rq eof m2 x2 c2,
      Piece m up ws w j r0 p t /\ Resp rq eof m2 (t ++ y) r x2 c2.

Theorem got_at_piece_head k s i ws r : GotAtPiece k s ->
  nth_error (s_said s) i = Some ws -> In (i, r) (c_got k) ->
  exists m up w j r0 p t, Piece m up ws w j r0 p t /\
    rsp_version r = rsp_version r0 /\ rsp_status r = rsp_status r0 /\
    fs_sim (rsp_fields r) (rsp_fields r0) /\
    says_close (rsp_fields r) = says_close (rsp_fields r0).
Proof.
  intros A N I0. destruct (A i ws r N I0) as (m & up & w & j & r0 & p & t & y & rq & eof & m2 & x2 & c2 & P & H).
  exists m, up, w, j, r0, p, t. split; [exact P|].
  exact (head_octets_close t r0 y rq eof m2 r x2 c2 (piece_head m up ws w j r0 p t P) H).
Qed.

(** ** HS-F158: keeping the places

    [GotAtGroup] and [GotAtPiece] say that octets of the right shape
    exist; they do not say where in the run those octets are.  The
    positions are the four [SOResp.InstAttribR] keeps: where the group
    starts in what the server wrote ([HFMulti.GTexts] of the groups
    before it), where the response starts inside the group ([Piece]'s
    [p]), that the group's text is a beginning of both sides' octets, and
    where the client read.  Stated with them, nothing about the position
    is lost. *)
Definition GotPlaced (k : cconn) (s : sconn) : Prop :=
  forall i ws r, nth_error (s_said s) i = Some ws -> In (i, r) (c_got k) ->
    exists v0 w m up j r0 p t,
      GTexts (firstn i (c_sent k)) (firstn i (vgroups s)) v0 /\
      Begins (v0 ++ w) (s_out s) /\ Begins (v0 ++ w) (c_all k) /\
      Piece m up ws w j r0 p t /\
      exists y rq eof m2 x2 c2, Resp rq eof m2 (t ++ y) r x2 c2.

Theorem got_placed_piece k s : GotPlaced k s -> GotAtPiece k s.
Proof.
  intros A i ws r N I0.
  destruct (A i ws r N I0) as (v0 & w & m & up & j & r0 & p & t & _ & _ & _ & P & (y & rq & eof & m2 & x2 & c2 & H)).
  exists m, up, w, j, r0, p, t, y, rq, eof, m2, x2, c2. split; [exact P|exact H].
Qed.

Corollary got_placed_head k s i ws r : GotPlaced k s ->
  nth_error (s_said s) i = Some ws -> In (i, r) (c_got k) ->
  exists m up w j r0 p t, Piece m up ws w j r0 p t /\
    rsp_status r = rsp_status r0 /\ fs_sim (rsp_fields r) (rsp_fields r0) /\
    says_close (rsp_fields r) = says_close (rsp_fields r0).
Proof.
  intros A N I0.
  destruct (got_at_piece_head k s i ws r (got_placed_piece k s A) N I0)
    as (m & up & w & j & r0 & p & t & P & _ & Es & Ef & Ec).
  exists m, up, w, j, r0, p, t. split; [exact P|]. split; [exact Es|]. split; [exact Ef|exact Ec].
Qed.

(** The same care about [HSRHead.server_last_head]: what it decomposes is
    [s_out s ++ s_left s], the text of the responses the server has
    decided, of which [s_left s] has not gone out yet.  Where the group's
    text has been written, the decomposition is of the written octets. *)
Theorem server_last_head_sent c s i ws : SRun c sfresh s -> s_left s = [] ->
  nth_error (s_said s) i = Some ws ->
  exists v u z, s_out s = v ++ u ++ z /\ HeadOctets u (last ws none_yet).
Proof.
  intros R Lf N. destruct (server_last_head c s i ws R N) as (v & u & z & E & Ho).
  exists v, u, z. split; [rewrite <- (app_nil_r (s_out s)), <- Lf; exact E|exact Ho].
Qed.

(** ** HS-F159: which responses are final

    [CloseKeptFinal] reads "final" as [Response.interim] being false,
    while HF reads it as [HFAssoc.is_final], through
    [Response.interim_up], which also passes over a 101 to a request that
    did not offer Upgrade.  The two differ only there, and the responses
    this round is about -- refusals and the connection's own 408 -- are
    not 101, so on them the two agree. *)
Lemma interim_up_not_101 up st : st <> 101 -> interim_up up st = interim st.
Proof.
  intros N. unfold interim_up.
  destruct (Nat.eqb_spec st 101) as [->|_]; [destruct (N eq_refl)|].
  rewrite andb_false_r, orb_false_r. reflexivity.
Qed.

Theorem is_final_not_101 q r : rsp_status r <> 101 -> is_final q r = negb (interim (rsp_status r)).
Proof. intros N. unfold is_final. rewrite (interim_up_not_101 (offers_upgrade q) (rsp_status r) N). reflexivity. Qed.

Lemma interim_high st : 200 <= st -> interim st = false.
Proof.
  intros L. unfold interim. destruct (Nat.ltb_spec st 200) as [X|_]; [lia|].
  rewrite andb_false_r. reflexivity.
Qed.

(** So for a refusal or the connection's own 408 both readings call it
    final, and [CloseKeptFinal] may equally be read with HF's. *)
Theorem refusal_final q r : 400 <= rsp_status r -> is_final q r = true /\ interim (rsp_status r) = false.
Proof.
  intros L. pose proof (interim_high (rsp_status r) ltac:(lia)) as Ei.
  split; [|exact Ei]. rewrite (is_final_not_101 q r ltac:(lia)), Ei. reflexivity.
Qed.

Theorem close_kept_final_hf k s : CloseKept k s ->
  forall i ws r q, nth_error (s_said s) i = Some ws -> In (i, r) (c_got k) -> is_final q r = true ->
    says_close (rsp_fields (last ws none_yet)) = true -> says_close (rsp_fields r) = true.
Proof. intros Ck i ws r q N I0 _ Cl. exact (Ck i ws r N I0 Cl). Qed.
