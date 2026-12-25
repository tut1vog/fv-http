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

(** ** HS273c, first half: a written group has no blank prefix

    The state left open above is reached only through [K_extra], and
    [HFAssoc.Unowned] lets that step take input that is blank or belongs
    to a client that does not obey [Should].  So the first thing to
    settle is the blank one: can the octets the client discards be the
    front of the 408's text?  They cannot, because a response begins with
    a status line and a blank prefix would make the first line empty. *)

Lemma pline_crlf p pos y : pline p pos (CR :: LF :: y) = LOk [] y.
Proof. unfold pline, line, next_line, strip_cr. cbn. destruct (bare_cr p pos); reflexivity. Qed.

Lemma statusline_nonempty rp ver st rs : ~ StatusLine rp [] ver st rs.
Proof.
  intros H. inversion H as [v s r M1 M2 M3 E|w0 v w1 s rest Ln M0 M1 Mv Ms Sl Mr E].
  - destruct v; discriminate E.
  - destruct (plus_charclass lenient_ws w1 ltac:(vm_compute; reflexivity) M1) as [Ne _]. apply Ne.
    destruct w0 as [|? ?]; [|discriminate E]. destruct v as [|? ?]; [|discriminate E].
    destruct w1 as [|? ?]; [reflexivity|discriminate E].
Qed.

Lemma blank_rhead_nil rp u T ver st rs fs x' : blank u = true -> RHead rp (u ++ T) ver st rs fs x' -> u = [].
Proof.
  intros Bl H. destruct u as [|a [|b u]]; [reflexivity|cbn in Bl; discriminate Bl|].
  cbn in Bl. apply andb_true_iff in Bl as [Bl1 _]. apply andb_true_iff in Bl1 as [Ea Eb].
  apply byte_eqb_eq in Ea. apply byte_eqb_eq in Eb. subst a b. exfalso.
  inversion H as [x c x1 ver0 st0 rs0 fs0 x2 Pl Sl Fl E]; subst.
  rewrite <- app_comm_cons, <- app_comm_cons, pline_crlf in Pl. injection Pl as <- _.
  exact (statusline_nonempty _ _ _ _ Sl).
Qed.

(** The same, up at the level of a written group: whichever way the group
    was framed, its octets begin with a status line. *)
Lemma wrote_rhead m up ws x dd kk : Wrote m up ws x dd kk -> exists ver st rs fs x1, RHead rstrict x ver st rs fs x1.
Proof.
  destruct 1 as [r u k U I0 Up|r u C|r u k0 ws' w' dd' kk' U I0 NC W'].
  - destruct (U false) as (_ & Hz). pose proof (Hz []) as Rz. rewrite app_nil_r in Rz.
    inversion Rz; subst; eauto 10.
  - destruct C as (minor & st & rs & fs & h & Hh & _). eauto 10.
  - destruct (U false) as (_ & Hz). pose proof (Hz w') as Rz. inversion Rz; subst; eauto 10.
Qed.

Lemma blank_wrote_nil m up ws u T dd kk : blank u = true -> Wrote m up ws (u ++ T) dd kk -> u = [].
Proof.
  intros Bl W. destruct (wrote_rhead _ _ _ _ _ _ W) as (ver & st & rs & fs & x1 & Hh).
  exact (blank_rhead_nil _ _ _ _ _ _ _ _ Bl Hh).
Qed.

(** So a client that obeys [Should] cannot take any of that group as
    unowned: [HFClientConn.K_extra] needs [HFAssoc.Unowned] with a
    verdict other than [CStop], which for such a client means its input is
    blank ([HFAssoc.U_blank]), and a blank prefix of a written group is
    empty.  The step therefore takes nothing, [u] stays empty, and the
    side condition of [crossing_ahead] holds by itself.

    This settles the first half of the open state: the client that could
    walk into it is one that does **not** obey [Should] ([HFAssoc
    .U_adrift]).  Nothing here is assumed about the client; the lenient
    half stays open, to be proved or judged NO on its own. *)
Lemma unowned_blank_nil c k n m up ws w dd kk v : obeys (c_lv c) Should -> Unowned (c_lv c) (c_in k) n -> n <> CStop ->
  Wrote m up ws w dd kk -> w = c_in k ++ v -> c_in k = [].
Proof.
  intros Ob Un Nn W Ew. apply (blank_wrote_nil m up ws (c_in k) v dd kk); [|rewrite <- Ew; exact W].
  inversion Un as [|Bl|Na]; subst; [destruct (Nn eq_refl)|exact Bl|destruct (Na Ob)].
Qed.

(** ** HS273c for a client that obeys [Should]

    With that settled, the case can be carried with nothing taken at all,
    and [Spent] is not needed: such a client never consumes the group. *)
Definition Crossing0 (k : cconn) (s : sconn) (T : bytes) : Prop :=
  nth_error (c_sent k) (c_owner k) = None /\ S (c_owner k) = s_done s /\ got_of (c_owner k) (c_got k) = [] /\
  s_write s <> WOpen /\
  exists m ws r dd kk, nth_error (s_log s) (c_owner k) = Some (Idled m) /\ nth_error (s_said s) (c_owner k) = Some ws /\
    ws = [r] /\ rsp_status r = 408 /\ Wrote m false ws T dd kk.

Lemma crossing0_crossing k s T : Crossing0 k s T -> Crossing k s T.
Proof.
  intros (N & Ed & Z & Op & m & ws & r & dd & kk & Na & Nw & Ews & St & Wr).
  split; [exact N|]. split; [exact Ed|]. split; [exact Z|]. split; [exact Op|].
  exists m, ws, r, T, dd, kk, []. repeat (split; [assumption|]). reflexivity.
Qed.

Definition AheadX0 (k : cconn) (s : sconn) (T : bytes) : Prop := Ahead k s T \/ Crossing0 k s T.

Definition MInvX0 (k : cconn) (s : sconn) : Prop :=
  GotInv k s /\ (reads k -> exists consumed T, c_all k = consumed ++ c_in k /\ s_out s ++ s_left s = consumed ++ T /\ AheadX0 k s T).

Lemma minvx0_minvx k s : MInvX0 k s -> MInvX k s.
Proof.
  intros [G P]. split; [exact G|]. intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & [A|C]).
  - exists cons, T. split; [exact E1|]. split; [exact E2|]. left. exact A.
  - exists cons, T. split; [exact E1|]. split; [exact E2|]. right. left. exact (crossing0_crossing _ _ _ C).
Qed.

Lemma minvx0_fresh : MInvX0 cfresh sfresh.
Proof.
  destruct minv_fresh as [G P]. split; [exact G|]. intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A).
  exists cons, T. split; [exact E1|]. split; [exact E2|]. left. exact A.
Qed.

(** The 408 read as the request's method reads it, without [HFConn.JRun]:
    [HFMulti.group_client]'s own argument for this entry uses only
    [HFMulti.Framings], and it keeps the flag of the group it was given. *)
Lemma idle_group_client k s i m q ws w dd kk r : Framings k s -> nth_error (s_log s) i = Some (Idled m) ->
  nth_error (c_sent k) i = Some q -> ws = [r] -> rsp_status r = 408 -> Wrote m false ws w dd kk ->
  Wrote (req_method q) (offers_upgrade q) ws w dd kk.
Proof.
  intros F Na Q -> St W.
  destruct (refused_framing m 408 ltac:(cbn; tauto)) as [T1 N1]. destruct (refused_framing (req_method q) 408 ltac:(cbn; tauto)) as [T2 N2].
  rewrite <- St in *.
  apply (wrote_method m _ false _ r w dd kk); [congruence|rewrite N1, N2; exact (F _ _ _ _ Na eq_refl Q)| |exact W].
  intros E. rewrite St in E. discriminate E.
Qed.

Lemma crossing0_ahead k k' s T q : Framings k' s -> Crossing0 k s T ->
  c_owner k' = c_owner k -> c_got k' = c_got k -> nth_error (c_sent k') (c_owner k) = Some q -> Ahead k' s T.
Proof.
  intros F (_ & Ed & Z & Op & m & ws & r & dd & kk & Na & Nw & Ews & St & Wr) Eo Eg Q.
  pose proof (idle_group_client k' s (c_owner k) m q ws T dd kk r F Na Q Ews St Wr) as Wr'.
  rewrite <- (app_nil_r T).
  apply (ahead_some _ _ (c_owner k) q ws ws T dd kk []); [exact Eo|lia|exact Q|exact Nw| | |exact Wr'| |].
  - rewrite Eg, Z. reflexivity.
  - rewrite Ews. discriminate.
  - intros _. split; [reflexivity|exact Op].
  - constructor. exact Ed.
Qed.

Lemma client_step_x0 c d k k' s : obeys (c_lv c) Should -> JRun c d jfresh (k, s) -> KStep c k k' -> Framings k' s ->
  MInvX0 k s -> MInvX0 k' s.
Proof.
  intros Ob R H Fr [G P]. destruct (conn_ends _ _ _ _ R) as (R1 & _ & _ & (b0 & Eb)). pose proof (krun_inv _ _ _ (cfresh_inv c) R1) as KI.
  destruct (ki_waits _ _ KI) as (done & Wd). pose proof (owner_at _ _ Wd) as Eo. pose proof (ki_owns _ _ KI) as Ow.
  assert (Sh : reads k -> exists cons T, c_all k = cons ++ c_in k /\ s_out s ++ s_left s = cons ++ T /\ AheadX0 k s T /\ T = c_in k ++ (b0 ++ s_left s)).
  { intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A). exists cons, T. do 3 (split; [assumption|]). rewrite Eb, E1, <- !app_assoc in E2. symmetry. exact (app_inv_head _ _ _ E2). }
  assert (Hq : forall q os, c_wait k = q :: os -> nth_error (c_sent k) (c_owner k) = Some q) by (intros q os Wq; rewrite Eo, Wd, Wq, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  destruct H as [y E0 M0|e E0 Ne|q u cl M0 L0 Rq Sa Wc|v u Rd L0|q os r x' ck Rd Wq Hr Fi|q os r x' ck Rd Wq Hr Fi|q os st x' Rd Wq Hr Sk|n Rd Wq Un Nn|M0|].
  - split; [exact G|]. intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A). exists cons, T. cbn [c_all c_in]. rewrite E1, <- app_assoc. auto.
  - split; [exact G|]. intros Rd. exact (P Rd).
  - assert (Eo' : c_owner (mkCconn (c_all k) (c_in k) (c_end k) (c_sent k ++ [q]) (c_wait k ++ [q]) (c_got k) (c_out k) u (if says_close (req_fields q) then MQuiet else MSend)) = c_owner k)
      by (unfold c_owner; cbn [c_sent c_wait]; rewrite !length_app; cbn; lia).
    split; [unfold GotInv; rewrite Eo'; exact G|]. intros _. destruct (P (or_introl M0)) as (cons & T & E1 & E2 & A). exists cons, T. split; [exact E1|]. split; [exact E2|].
    destruct A as [A|C]; [left; exact (ahead_client _ _ _ _ Eo' eq_refl (grows_snoc _ _) A)|].
    (* the crossing closes: the request just registered sits at that index *)
    left. pose proof (proj1 C) as N0.
    assert (Eq0 : c_owner k = length (c_sent k)).
    { pose proof (proj1 (nth_error_None _ _) N0) as L1. rewrite Wd, length_app in L1. rewrite Eo in L1.
      rewrite Eo, Wd, length_app. lia. }
    refine (crossing0_ahead k _ s T q Fr C Eo' eq_refl _).
    cbn [c_sent]. rewrite Eq0, nth_error_app2, Nat.sub_diag by lia. reflexivity.
  - split; [exact G|]. intros _. exact (P Rd).
  - destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq.
    destruct A as [A|C]; [|exfalso; exact (crossing_no_read _ _ _ _ (crossing0_crossing _ _ _ C) Nq)].
    destruct (read_case c k s T _ q r x' ck Nq Hr ET A) as (ws & r0 & t & W & Eq & V & _ & Nc & Ti & _).
    pose proof (Forall2_length (gi_prefix _ _ _ _ G W)) as L0. rewrite length_firstn in L0.
    split.
    + exact (got_add _ _ _ ws r0 t r false G (fun i x I0 => proj2 (Ow i x I0)) W Eq V (fun X => ltac:(discriminate X))).
    + intros _. destruct (Ti Fi) as (u & w' & gs & dd & kk & Ec & ET' & Nt & Wr & D & L & _). exists (cons ++ u), (w' ++ concat gs). cbn [c_all c_in].
      split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET', app_assoc; reflexivity|].
      left. apply (ahead_some _ _ (c_owner k) q ws t w' dd kk); [reflexivity|exact (owner_ahead _ _ _ _ A ET (read_nonempty _ _ _ _ _ _ _ Hr))|exact Nq|exact W| |exact Nt|exact Wr|exact D|exact L].
      * cbn [c_got]. rewrite got_of_snoc, Nat.eqb_refl, length_app. cbn [length]. replace (length (got_of (c_owner k) (c_got k)) + 1) with (S (length (got_of (c_owner k) (c_got k)))) by lia.
        assert (L1 : length (firstn (length (got_of (c_owner k) (c_got k))) ws) = length (got_of (c_owner k) (c_got k))).
        { rewrite length_firstn. apply Nat.min_l. pose proof (f_equal (@length _) Eq) as X. rewrite length_app in X. cbn in X. lia. }
        rewrite (firstn_next _ _ _ _ L1 Eq), <- app_assoc. exact Eq.
  - destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq.
    destruct A as [A|C]; [|exfalso; exact (crossing_no_read _ _ _ _ (crossing0_crossing _ _ _ C) Nq)].
    destruct (read_case c k s T _ q r x' ck Nq Hr ET A) as (ws & r0 & t & W & Eq & V & Tf & _ & _ & Tk).
    assert (Eo' : c_owner (mkCconn (c_all k) x' (c_end k) (c_sent k) os (c_got k ++ [(c_owner k, r)]) (c_out k) (c_left k)
      (match ck with CKeep => after_final q (c_mode k) | CClose => MClosed | CTunnel => MSwitched end)) = S (c_owner k))
      by (unfold c_owner; cbn [c_sent c_wait]; rewrite Wd, Wq, length_app; cbn; lia).
    split; [unfold GotInv; rewrite Eo'; exact (got_add _ _ _ ws r0 t r true G (fun i x I0 => proj2 (Ow i x I0)) W Eq V (fun _ => Tf Fi))|].
    intros Rd'. destruct ck; [|destruct Rd' as [X|X]; discriminate X|destruct Rd' as [X|X]; discriminate X].
    destruct (Tk Fi eq_refl) as (u & gs & Ec & ET' & L & _). cbn [c_all c_in].
    assert (Z : got_of (S (c_owner k)) (c_got k ++ [(c_owner k, r)]) = []).
    { apply got_of_none. intros i x I0. apply in_app_or in I0 as [I0|[I0|[]]]; [pose proof (proj2 (Ow _ _ I0)); lia|injection I0 as <- _; lia]. }
    inversion L as [i n Ei|i n q1 ws1 w1 dd1 kk1 gs1 Q1 W1 Wr1 D1 L1]; subst.
    + exists (cons ++ u), []. split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET'; cbn; rewrite !app_nil_r; reflexivity|].
      left. exact (ahead_none _ _ (S (c_owner k)) Eo' Ei Z).
    + exists (cons ++ u), (w1 ++ concat gs1). split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET', app_assoc; reflexivity|].
      pose proof (later_len _ _ _ _ _ _ L1) as Ln.
      left. apply (ahead_some _ _ (S (c_owner k)) q1 ws1 ws1 w1 dd1 kk1); [exact Eo'|lia|exact Q1|exact W1| |exact (wrote_some _ _ _ _ _ _ Wr1)|exact Wr1|exact D1|exact L1].
      cbn [c_got]. rewrite Z. reflexivity.
  - exfalso. destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq.
    destruct A as [A|C]; [|exfalso; exact (crossing_no_read _ _ _ _ (crossing0_crossing _ _ _ C) Nq)]. pose proof (refuse_allowed _ _ _ _ Hr) as Ha.
    destruct A as [(J & ET0 & Z)|(J & q1 & ws & rest & w & dd & kk & gs & Q1 & W & Eq & Nr & Wr & D & L & ET0)].
    + rewrite ET0 in ET. symmetry in ET. apply app_eq_nil in ET as [Ec _]. rewrite Ec in Ha. exact (empty_not_refused _ _ Ha).
    + rewrite Nq in Q1. injection Q1 as <-. rewrite ET0 in ET.
      inversion Wr as [r u k0 U I0 J0|r u C|r u k0 ws' w' dd' kk' U I0 NC W']; subst.
      * exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
      * destruct (D eq_refl) as [-> _]. cbn in ET. rewrite app_nil_r in ET. rewrite ET in C. exact (no_refuse_close _ _ _ _ _ _ C Hr).
      * rewrite <- app_assoc in ET. exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
  - (* bytes no request owns: this is the branch that used the bound *)
    assert (Eo' : c_owner (mkCconn (c_all k) [] (c_end k) (c_sent k) [] (c_got k) (c_out k) (c_left k) (c_mode k)) = c_owner k) by (unfold c_owner; cbn [c_sent c_wait]; rewrite Wq; reflexivity).
    split; [unfold GotInv; rewrite Eo'; exact G|]. intros _. destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET).
    destruct A as [A|C].
    + destruct A as [(J & ET0 & Z)|(J & q1 & ws & rest & w & dd & kk & gs & Q1 & _)];
        [|exfalso; pose proof (nth_some_lt _ _ _ Q1) as LQ; unfold c_owner in LQ; rewrite Wq in LQ; cbn in LQ; lia].
      rewrite ET0 in ET. symmetry in ET. apply app_eq_nil in ET as [Ec _]. exists cons, []. cbn [c_all c_in]. rewrite ET0 in E2. rewrite Ec, app_nil_r in E1.
      split; [rewrite app_nil_r; exact E1|]. split; [exact E2|]. left. exact (ahead_none _ _ (c_owner k) Eo' J Z).
    + (* the client obeying [Should] takes nothing of that group *)
      destruct C as (N0 & Ed & Z & Op & m & ws & r & dd & kk & Na & Nw & Ews & St & Wr).
      assert (Ec : c_in k = []) by exact (unowned_blank_nil c k n m false ws T dd kk (b0 ++ s_left s) Ob Un Nn Wr ET).
      exists cons, T. cbn [c_all c_in].
      split; [rewrite app_nil_r, E1, Ec, app_nil_r; reflexivity|]. split; [exact E2|].
      right. unfold Crossing0. cbn [c_sent c_got]. rewrite Eo'.
      split; [exact N0|]. split; [exact Ed|]. split; [exact Z|]. split; [exact Op|].
      exists m, ws, r, dd, kk. repeat (split; [assumption|]). exact Wr.
  - split; [exact G|]. intros _. exact (P (or_introl M0)).
  - split; [exact G|]. intros [X|X]; discriminate X.
Qed.
