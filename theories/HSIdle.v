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
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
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

(** ** HS273c, second half: the lenient client

    A client that does not obey [Should] may discard octets that are not
    blank ([HFAssoc.U_adrift]), so nothing stops it from throwing away the
    head of the connection's own 408 and reading what follows as the
    response to a request it registers afterwards.  If the 408 carries a
    body, what follows is whatever the server put there.

    Below, the server's 408 carries a complete 200 response as its
    content.  Nothing about it is irregular: the status is one
    [HFServerConn.bare_refusal] allows, the framing is a plain
    Content-Length, and the connection closes with it. *)
Definition cl_lax : ccfg := mkCcfg RoleUA true Must.
Definition smug_r : response := mkResponse (1, 1) 200 [] [(s_Content_Length, dec 0)] [] [].
Definition smug_t : bytes := rser smug_r.
Definition r408b : response := mkResponse (1, 1) 408 [] [(s_Content_Length, dec (length smug_t)); (s_connection, s_close)] smug_t [].
Definition t408b : bytes := rser r408b.
Definition head408 : bytes := firstn (length t408b - length smug_t) t408b.

Lemma split408 : t408b = head408 ++ smug_t.
Proof. vm_compute. reflexivity. Qed.

Lemma lax_adrift : ~ obeys (c_lv cl_lax) Should.
Proof. cbn. tauto. Qed.

Lemma smug_octets : RspOctets rstrict (B "GET") smug_t smug_r CKeep.
Proof. exact (octets_of (B "GET") smug_r ltac:(vm_compute; reflexivity)). Qed.

Lemma r408b_ok m : m <> s_HEAD -> m <> s_CONNECT -> rser_ok m r408b = true /\ tunnel m 408 = false.
Proof.
  intros H1 H2.
  assert (E1 : bytes_eqb m s_HEAD = false) by (apply not_true_is_false; intros E; exact (H1 (proj1 (bytes_eqb_eq _ _) E))).
  assert (E2 : bytes_eqb m s_CONNECT = false) by (apply not_true_is_false; intros E; exact (H2 (proj1 (bytes_eqb_eq _ _) E))).
  unfold rser_ok, rframe_ok, bodiless, no_cl, tunnel, no_body, r408b.
  cbn [rsp_status rsp_body rsp_version rsp_reason rsp_fields rsp_trailers].
  rewrite E1, E2. vm_compute. auto.
Qed.

Lemma r408b_wrote m : m <> s_HEAD -> m <> s_CONNECT -> Wrote m false [r408b] t408b false CClose.
Proof.
  intros H1 H2. destruct (r408b_ok m H1 H2) as [Ok Tn]. pose proof (octets_of m r408b Ok) as U.
  cbn [rsp_status r408b] in U. rewrite Tn in U.
  assert (Pz : persistent 1 (rsp_fields r408b) = false) by (vm_compute; reflexivity).
  rewrite Pz in U.
  apply (W_final m false r408b t408b CClose U ltac:(vm_compute; reflexivity) ltac:(discriminate)).
Qed.

Definition sm2 (m : bytes) : sconn := mkSconn [] [] EOpen [Idled m] Halted true 1 [[r408b]] [] t408b WLast.
Definition sm3 (m : bytes) : sconn := mkSconn [] [] EOpen [Idled m] Halted true 1 [[r408b]] head408 smug_t WLast.
Definition sm4 (m : bytes) : sconn := mkSconn [] [] EOpen [Idled m] Halted true 1 [[r408b]] (head408 ++ smug_t) [] WLast.
Definition km1 : cconn := mkCconn head408 head408 EOpen [] [] [] [] [] MSend.
Definition km2 : cconn := mkCconn head408 [] EOpen [] [] [] [] [] MSend.
Definition km3 : cconn := mkCconn head408 [] EOpen [gq] [gq] [] [] gu MSend.
Definition km4 : cconn := mkCconn (head408 ++ smug_t) smug_t EOpen [gq] [gq] [] [] gu MSend.
Definition km5 : cconn := mkCconn (head408 ++ smug_t) [] EOpen [gq] [] [(0, smug_r)] [] gu MSend.

Lemma no_reqstart_nil m' t' v' x1 : ~ ReqStart lenient_req [] (m', t', v') x1.
Proof.
  intros R. destruct (head_pre_complete _ _ _ _ R (S (length ([] : bytes))) ltac:(cbn; lia)) as (f & E' & _).
  vm_compute in E'. discriminate.
Qed.

Lemma lax_crossing_run : exists m, JRun cl_lax origin_late jfresh (km5, sm4 m).
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am).
  destruct (proj2 Am no_reqstart_nil) as (NH & NC).
  pose proof (r408b_wrote m NH NC) as Wr.
  assert (Rp : Replied (Idled m) [r408b] t408b CClose) by (exists r408b, false; split; [reflexivity|split; [reflexivity|exact Wr]]).
  (* the server: the connection's own 408, decided and then written in two pieces *)
  assert (R1 : SRun origin_late sfresh (ref_s2 m)).
  { eapply SR_step; [apply SR_here|].
    refine (W_take origin_late sfresh (Idled m) Halted [] true eq_refl _ _).
    - apply R1_idle. reflexivity.
    - apply E_idle; [reflexivity|exact I|exact Am]. }
  assert (R2 : SRun origin_late sfresh (sm2 m)).
  { eapply SR_step; [exact R1|].
    refine (W_answer origin_late (ref_s2 m) (Idled m) [r408b] t408b CClose true eq_refl eq_refl eq_refl _ _ _ _ _ _).
    - exact Rp.
    - discriminate.
    - intros _. reflexivity.
    - intros _ _. reflexivity.
    - intros _ _. vm_compute. reflexivity.
    - intros D. discriminate D. }
  assert (R3 : SRun origin_late sfresh (sm3 m)).
  { eapply SR_step; [exact R2|].
    refine (W_write origin_late (sm2 m) head408 smug_t _ _); [exact split408|right; left; reflexivity]. }
  assert (J3 : JRun cl_lax origin_late jfresh (cfresh, sm3 m)).
  { apply (lift_server cl_lax origin_late cfresh sfresh (sm3 m) R3); [exists []; reflexivity|apply fin_same]. }
  (* the client: it throws away the head of that 408 *)
  assert (J4 : JRun cl_lax origin_late jfresh (km1, sm3 m)).
  { eapply JR_step; [exact J3|].
    apply (J_client cl_lax origin_late cfresh km1 (sm3 m)).
    - exact (K_arrive cl_lax cfresh head408 eq_refl ltac:(discriminate)).
    - exists []. rewrite app_nil_r. reflexivity.
    - apply fin_same. }
  assert (J5 : JRun cl_lax origin_late jfresh (km2, sm3 m)).
  { eapply JR_step; [exact J4|].
    apply (J_client cl_lax origin_late km1 km2 (sm3 m)).
    - apply (K_extra cl_lax km1 CAdrift); [left; reflexivity|reflexivity| |discriminate].
      apply U_adrift. exact lax_adrift.
    - exists []. rewrite app_nil_r. reflexivity.
    - apply fin_same. }
  (* and registers a request of its own at that index *)
  assert (V : ReqOctets strict gu gq false) by
    (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (J6 : JRun cl_lax origin_late jfresh (km3, sm3 m)).
  { eapply JR_step; [exact J5|].
    apply (J_client cl_lax origin_late km2 km3 (sm3 m)).
    - exact (K_start cl_lax km2 gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity)).
    - exists []. rewrite app_nil_r. reflexivity.
    - apply fin_same. }
  (* the rest of the 408 -- its content -- reaches the client *)
  assert (J7 : JRun cl_lax origin_late jfresh (km3, sm4 m)).
  { eapply JR_step; [exact J6|].
    apply (J_server cl_lax origin_late km3 (sm3 m) (sm4 m)).
    - refine (W_write origin_late (sm3 m) smug_t [] _ _); [symmetry; apply app_nil_r|right; left; reflexivity].
    - exists []. reflexivity.
    - apply fin_same. }
  assert (J8 : JRun cl_lax origin_late jfresh (km4, sm4 m)).
  { eapply JR_step; [exact J7|].
    apply (J_client cl_lax origin_late km3 km4 (sm4 m)).
    - exact (K_arrive cl_lax km3 smug_t eq_refl ltac:(discriminate)).
    - exists []. rewrite app_nil_r. reflexivity.
    - apply fin_same. }
  (* and the client reads that content as the response to its own request *)
  assert (Cs : ClientSays (c_role cl_lax) (c_end km4) (req_method gq) (c_in km4) (CRead smug_r [] CKeep)).
  { cbn [c_role c_end c_in cl_lax km4]. apply CS_read. rewrite <- (app_nil_r smug_t).
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (smug_octets false) [])). }
  exists m.
  eapply JR_step; [exact J8|].
  apply (J_client cl_lax origin_late km4 km5 (sm4 m)).
  - exact (K_final cl_lax km4 gq [] smug_r [] CKeep ltac:(left; reflexivity) eq_refl Cs ltac:(vm_compute; reflexivity)).
  - exists []. rewrite app_nil_r. reflexivity.
  - apply fin_same.
Qed.

(** ** HS274: the answer is NO

    On that run the client has filed a 200 as the response to its own
    first request, while the only group the server ever decided at that
    index is the connection's own 408.  The request list and the log agree
    about HEAD ([HeadKnown] holds, vacuously: the request is a GET and the
    408 answers no method), the client is still reading, and the run is a
    [HFConn.JRun] of the two connection layers.  So neither
    [HSParse.StrictAttrib] nor the weaker [HSGot.SimAttrib] follows from
    [JRun] and [HeadKnown]: the counting condition cannot be dropped. *)
Theorem head_known_not_attrib : exists c d k s,
  JRun c d jfresh (k, s) /\ HeadKnown k s /\ live k /\ c_end k <> EFin /\
  RespRead k 0 smug_r /\ rsp_status smug_r = 200 /\
  nth_error (s_said s) 0 = Some [r408b] /\ rsp_status r408b = 408 /\
  nth_error (s_log s) 0 <> None /\ length (c_sent k) = 1 /\
  ~ StrictAttrib k s /\ ~ SimAttrib k s /\ ~ RespAttrib k s /\ ~ Steady c d (k, s) /\ ~ obeys (c_lv c) Should.
Proof.
  destruct lax_crossing_run as (m & J). exists cl_lax, origin_late, km5, (sm4 m).
  assert (Hk : HeadKnown km5 (sm4 m)).
  { intros i a m' q N Fa Q Hq. pose proof (nth_some_lt _ _ _ Q) as LQ. cbn [c_sent km5 length] in LQ.
    assert (i = 0) as -> by lia. cbn [nth_error c_sent km5] in Q. injection Q as Eq. subst q.
    vm_compute in Hq. discriminate. }
  assert (Lv : live km5) by (left; discriminate).
  assert (Rr : RespRead km5 0 smug_r) by (cbn [RespRead c_got km5 In]; tauto).
  assert (Ns : forall r, RespDecided (sm4 m) 0 r -> rsp_status r = 408).
  { intros r (ws & N & I0). cbn [nth_error s_said sm4] in N. injection N as <-.
    cbn [In] in I0. destruct I0 as [<-|[]]. reflexivity. }
  assert (NSA : ~ SimAttrib km5 (sm4 m)).
  { intros H. destruct (H 0 smug_r Rr) as (r & D & Sm). pose proof (Ns r D) as St.
    destruct Sm as (_ & E2 & _). rewrite St in E2. vm_compute in E2. discriminate. }
  assert (NRA : ~ RespAttrib km5 (sm4 m)).
  { intros H. destruct (H 0 smug_r Rr) as (r & D & Sa). pose proof (Ns r D) as St.
    destruct Sa as (_ & E2 & _). rewrite St in E2. vm_compute in E2. discriminate. }
  split; [exact J|]. split; [exact Hk|]. split; [exact Lv|]. split; [discriminate|].
  split; [exact Rr|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [cbn; discriminate|]. split; [reflexivity|].
  split.
  { intros H. apply NRA. intros i r' R. destruct (H i r' R) as (q & r & _ & D & Sa). exists r. split; assumption. }
  split; [exact NSA|]. split; [exact NRA|].
  split; [|exact lax_adrift].
  intros St. destruct (steady_sim_attrib_live _ _ _ _ St (conn_framings _ _ _ _ J Hk) Lv) as (SA & _).
  exact (NSA SA).
Qed.

(** ** HS275, and HS274 without [HeadKnown]

    [HSAttrib.exception_strict_iff] and [HSAttrib.request_strict_iff] carry
    the verdict over to the other two forms on any [JRun], so the same run
    settles them: the named exception for the connection's own record does
    not help, because the index the client filed its response at does have
    a request of its own -- what it does not have is the response the
    server decided there.  [HeadKnown] can also simply be dropped: it holds
    on that run, so the implication from [JRun] alone fails too. *)
Corollary head_known_not_exception : exists c d k s,
  JRun c d jfresh (k, s) /\ HeadKnown k s /\ ~ ExceptionAttrib k s /\ ~ RequestAttrib k s /\ ~ StrictAttrib k s.
Proof.
  destruct head_known_not_attrib as (c & d & k & s & J & Hk & _ & _ & _ & _ & _ & _ & _ & _ & NSt & _).
  exists c, d, k, s. split; [exact J|]. split; [exact Hk|].
  split; [intros H; exact (NSt (proj1 (exception_strict_iff _ _ _ _ J) H))|].
  split; [intros H; exact (NSt (proj1 (proj1 (request_strict_iff _ _ _ _ J) H)))|exact NSt].
Qed.

(** ** HS273b: the chain of groups ahead, with the connection's own record last

    [HFMulti.Later] asks for a request at **every** index of the chain, so it
    cannot reach past the connection's own record.  [LaterX] adds one
    terminal case for that record: no request at its index, a 408 group at
    it in the log, and the write side already ended -- which is not an extra
    assumption but what [HFServerConn.W_answer] forces for it, since
    [E_idle] marks the connection due and that record is the log's last. *)
Inductive LaterX (sent : list request) (said : list (list response)) (log : list entry) (wm : wmode) : nat -> nat -> list bytes -> Prop :=
| LX_nil i n : i = n -> LaterX sent said log wm i n []
| LX_cons i n q ws w dd kk gs : nth_error sent i = Some q -> nth_error said i = Some ws ->
    Wrote (req_method q) (offers_upgrade q) ws w dd kk -> (dd = true -> gs = [] /\ wm <> WOpen) ->
    LaterX sent said log wm (S i) n gs -> LaterX sent said log wm i n (w :: gs)
| LX_idle i n m ws r w dd kk : nth_error sent i = None -> nth_error said i = Some ws -> nth_error log i = Some (Idled m) ->
    ws = [r] -> rsp_status r = 408 -> Wrote m false ws w dd kk -> wm <> WOpen -> S i = n ->
    LaterX sent said log wm i n [w].

Lemma later_laterX sent said log wm i n gs : Later sent said wm i n gs -> LaterX sent said log wm i n gs.
Proof.
  induction 1 as [i n E|i n q ws w dd kk gs Q W Wr D _ IH]; [apply LX_nil; exact E|].
  apply (LX_cons _ _ _ _ _ _ q ws w dd kk); assumption.
Qed.

Lemma laterX_len sent said log wm i n gs : LaterX sent said log wm i n gs -> i + length gs = n.
Proof. induction 1; cbn; lia. Qed.

Lemma laterX_mono sent said log wm i n gs said' log' wm' : LaterX sent said log wm i n gs ->
  Grows said said' -> Grows log log' -> (wm <> WOpen -> wm' <> WOpen) -> LaterX sent said' log' wm' i n gs.
Proof.
  intros H G1 G2 M. induction H as [i n E|i n q ws w dd kk gs Q W Wr D _ IH|i n m ws r w dd kk Q W Lg Es St Wr O E].
  - apply LX_nil; exact E.
  - apply (LX_cons _ _ _ _ _ _ q ws w dd kk); [exact Q|exact (grows_nth _ _ _ _ G1 W)|exact Wr| |exact IH].
    intros X. destruct (D X). auto.
  - apply (LX_idle _ _ _ _ _ _ m ws r w dd kk); try assumption.
    + exact (grows_nth _ _ _ _ G1 W).
    + exact (grows_nth _ _ _ _ G2 Lg).
    + exact (M O).
Qed.

Lemma laterX_snoc_idle sent said said' log wm' i n gs m ws r w dd kk :
  Later sent said WOpen i n gs -> Grows said said' -> nth_error sent n = None -> nth_error said' n = Some ws ->
  nth_error log n = Some (Idled m) -> ws = [r] -> rsp_status r = 408 -> Wrote m false ws w dd kk -> wm' <> WOpen ->
  LaterX sent said' log wm' i (S n) (gs ++ [w]).
Proof.
  intros H. induction H as [i n0 E|i n0 q0 ws0 w0 dd0 kk0 gs Q0 W0 Wr0 D0 _ IH];
    intros G Q W Lg Es St Wr O; cbn [app].
  - rewrite E. apply (LX_idle _ _ _ _ _ _ m ws r w dd kk); auto.
  - apply (LX_cons _ _ _ _ _ _ q0 ws0 w0 dd0 kk0); [exact Q0|exact (grows_nth _ _ _ _ G W0)|exact Wr0| |exact (IH G Q W Lg Es St Wr O)].
    intros X. destruct (D0 X) as [_ N]. destruct (N eq_refl).
Qed.

(** [HFMulti.Ahead]'s second branch with the chain read by [LaterX]: the
    client is mid-pipeline and the connection's own record sits at the end
    of what the server has decided. *)
Definition AheadI (k : cconn) (s : sconn) (T : bytes) : Prop :=
  let j := c_owner k in
  j < s_done s /\ exists q ws rest w dd kk gs, nth_error (c_sent k) j = Some q /\ nth_error (s_said s) j = Some ws /\
     ws = firstn (length (got_of j (c_got k))) ws ++ rest /\ rest <> [] /\ Wrote (req_method q) (offers_upgrade q) rest w dd kk /\
     (dd = true -> gs = [] /\ s_write s <> WOpen) /\ LaterX (c_sent k) (s_said s) (s_log s) (s_write s) (S j) (s_done s) gs /\
     T = w ++ concat gs.
Definition AheadX1 (k : cconn) (s : sconn) (T : bytes) : Prop := Ahead k s T \/ Crossing0 k s T \/ AheadI k s T.

Lemma ahead_aheadx1 k s T : Ahead k s T -> AheadX1 k s T.
Proof. intros H. left. exact H. Qed.
Lemma crossing0_aheadx1 k s T : Crossing0 k s T -> AheadX1 k s T.
Proof. intros H. right. left. exact H. Qed.
Lemma ahead_aheadi k s T : Ahead k s T -> c_owner k < s_done s -> AheadI k s T.
Proof.
  intros [(J & _)|(J & q & ws & rest & w & dd & kk & gs & Q & W & E & N & Wr & D & L & ->)] Lt; [lia|].
  split; [exact J|]. exists q, ws, rest, w, dd, kk, gs. do 6 (split; [assumption|]).
  split; [exact (later_laterX _ _ (s_log s) _ _ _ _ L)|reflexivity].
Qed.

(** **HS273b, the step into the crossing state.**  The server answers the
    connection's own record while the client is anywhere in its pipeline.
    [HFMulti.ahead_snoc] needs a request at the index being answered, which
    this record has not got; with [LaterX] the chain reaches past it. *)
Lemma ahead_snoc_idle k s s' T m r w dd kk :
  Ahead k s T -> s_write s = WOpen -> s_write s' <> WOpen -> s_done s' = S (s_done s) ->
  s_said s' = s_said s ++ [[r]] -> length (s_said s) = s_done s -> Grows (s_log s) (s_log s') ->
  nth_error (s_log s') (s_done s) = Some (Idled m) -> nth_error (c_sent k) (s_done s) = None ->
  rsp_status r = 408 -> Wrote m false [r] w dd kk ->
  AheadX1 k s' (T ++ w).
Proof.
  intros A O O' Dn Es Ls G Lg Qn St Wr.
  assert (Nw : nth_error (s_said s') (s_done s) = Some [r])
    by (rewrite Es, nth_error_app2, Ls, Nat.sub_diag by lia; reflexivity).
  destruct A as [(J & -> & Z)|(J & q0 & ws0 & rest & w0 & dd0 & kk0 & gs & Q0 & W0 & E & N & Wr0 & D0 & L & ->)].
  - right. left. unfold Crossing0. cbn [app].
    split; [rewrite J; exact Qn|]. split; [rewrite J, Dn; reflexivity|].
    split; [exact Z|]. split; [exact O'|].
    exists m, [r], r, dd, kk. split; [rewrite J; exact Lg|]. split; [rewrite J; exact Nw|].
    split; [reflexivity|]. split; [exact St|exact Wr].
  - right. right. unfold AheadI. cbn zeta.
    split; [lia|]. exists q0, ws0, rest, w0, dd0, kk0, (gs ++ [w]).
    split; [exact Q0|]. split; [rewrite Es; exact (grows_nth _ _ _ _ (grows_snoc _ _) W0)|].
    do 3 (split; [assumption|]).
    split; [intros X; destruct (D0 X) as [_ Y]; destruct (Y O)|].
    split.
    + rewrite Dn. rewrite O in L.
      eapply laterX_snoc_idle;
        [exact L|rewrite Es; apply grows_snoc|exact Qn|exact Nw|exact Lg|reflexivity|exact St|exact Wr|exact O'].
    + rewrite concat_app. cbn [concat]. rewrite app_nil_r, app_assoc. reflexivity.
Qed.

(** The invariant with that chain, and the server step that reaches it from
    [HFMulti.MInv]: the premises are exactly the shape of
    [HFServerConn.W_answer]'s result on the connection's own record. *)
Definition MInvX1 (k : cconn) (s : sconn) : Prop :=
  GotInv k s /\ (reads k -> exists consumed T, c_all k = consumed ++ c_in k /\ s_out s ++ s_left s = consumed ++ T /\ AheadX1 k s T).

Lemma minv_minvx1 k s : MInv k s -> MInvX1 k s.
Proof.
  intros (G & P). split; [exact G|]. intros Rd. destruct (P Rd) as (cs & T & E1 & E2 & A).
  exists cs, T. split; [exact E1|]. split; [exact E2|exact (ahead_aheadx1 _ _ _ A)].
Qed.

Lemma minvx0_minvx1 k s : MInvX0 k s -> MInvX1 k s.
Proof.
  intros (G & P). split; [exact G|]. intros Rd. destruct (P Rd) as (cs & T & E1 & E2 & A).
  exists cs, T. split; [exact E1|]. split; [exact E2|].
  destruct A as [A|A]; [exact (ahead_aheadx1 _ _ _ A)|exact (crossing0_aheadx1 _ _ _ A)].
Qed.

Lemma minv_answer_idle k s s' m r w dd kk :
  MInv k s -> s_write s = WOpen -> s_left s = [] -> length (s_said s) = s_done s ->
  c_all k = c_all k -> s_log s' = s_log s -> s_said s' = s_said s ++ [[r]] ->
  s_done s' = S (s_done s) -> s_out s' = s_out s -> s_left s' = w -> s_write s' <> WOpen ->
  nth_error (s_log s) (s_done s) = Some (Idled m) -> nth_error (c_sent k) (s_done s) = None ->
  rsp_status r = 408 -> Wrote m false [r] w dd kk -> MInvX1 k s'.
Proof.
  intros (G & P) O Lf Ls _ Elg Es Dn Eo El O' Lg Qn St Wr.
  assert (Gs : Grows (s_said s) (s_said s')) by (rewrite Es; apply grows_snoc).
  split.
  { intros i Hi. destruct (G i Hi) as (ws & N & F2 & L). exists ws. split; [exact (grows_nth _ _ _ _ Gs N)|auto]. }
  intros Rd. destruct (P Rd) as (cs & T & E1 & E2 & A). exists cs, (T ++ w).
  split; [exact E1|]. split.
  - rewrite Eo, El, Lf, app_nil_r in *. rewrite E2, app_assoc. reflexivity.
  - refine (ahead_snoc_idle _ _ _ _ _ _ _ _ _ A O O' Dn Es Ls _ _ Qn St Wr); rewrite Elg; [apply grows_refl|exact Lg].
Qed.
