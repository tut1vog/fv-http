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
  s_write s <> WOpen /\ s_pre s = [] /\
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
  GotInv k s /\ PreOk k s /\ c_owner k <= vdone s /\ (reads k -> exists consumed T, c_all k = consumed ++ c_in k /\ s_out s ++ s_left s = consumed ++ T /\ AheadX k s T).

(** Every state [HFMulti.MInv] holds of, [MInvX] holds of too: it is a
    generalisation, not a different invariant. *)
Lemma minv_minvx k s : MInv k s -> MInvX k s.
Proof.
  intros (G & Po & Ob & P). split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A).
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
  unfold Crossing. intros Eo Eg Es (N & Ed & Z & Op & Pn & m & ws & r & w & dd & kk & u & Na & Nw & Ews & St & Wr & Ew) (v & ET).
  rewrite Eo, Eg, Es. split; [exact N|]. split; [exact Ed|]. split; [exact Z|]. split; [exact Op|]. split; [exact Pn|].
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
  intros R F (_ & Ed & Z & Op & Pn & m & ws & r & w & dd & kk & u & Na & Nw & Ews & St & Wr & Ew) Eo Eg Q Hu.
  pose proof (Hu _ _ _ _ _ _ Nw Wr Ew) as ->. cbn in Ew. subst w.
  assert (Rp : Replied (Idled m) ws T kk) by (exists r, dd; split; [exact Ews|split; [exact St|rewrite <- Ews; exact Wr]]).
  destruct (group_client _ _ _ _ _ _ _ _ _ _ R F Na Q Rp) as (dd' & Wr').
  apply (ahead_last _ _ q ws T dd' kk Pn); [rewrite Eo; exact Ed|rewrite Eo; exact Q|rewrite Eo; exact Nw|rewrite Eo, Eg; exact Z|rewrite Ews; discriminate|exact Wr'|intros _; exact Op].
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
  s_write s <> WOpen /\ s_pre s = [] /\
  exists m ws r dd kk, nth_error (s_log s) (c_owner k) = Some (Idled m) /\ nth_error (s_said s) (c_owner k) = Some ws /\
    ws = [r] /\ rsp_status r = 408 /\ Wrote m false ws T dd kk.

Lemma crossing0_crossing k s T : Crossing0 k s T -> Crossing k s T.
Proof.
  intros (N & Ed & Z & Op & Pn & m & ws & r & dd & kk & Na & Nw & Ews & St & Wr).
  split; [exact N|]. split; [exact Ed|]. split; [exact Z|]. split; [exact Op|]. split; [exact Pn|].
  exists m, ws, r, T, dd, kk, []. repeat (split; [assumption|]). reflexivity.
Qed.

Definition AheadX0 (k : cconn) (s : sconn) (T : bytes) : Prop := Ahead k s T \/ Crossing0 k s T.

Definition MInvX0 (k : cconn) (s : sconn) : Prop :=
  GotInv k s /\ PreOk k s /\ c_owner k <= vdone s /\ (reads k -> exists consumed T, c_all k = consumed ++ c_in k /\ s_out s ++ s_left s = consumed ++ T /\ AheadX0 k s T).

Lemma minvx0_minvx k s : MInvX0 k s -> MInvX k s.
Proof.
  intros (G & Po & Ob & P). split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & [A|C]).
  - exists cons, T. split; [exact E1|]. split; [exact E2|]. left. exact A.
  - exists cons, T. split; [exact E1|]. split; [exact E2|]. right. left. exact (crossing0_crossing _ _ _ C).
Qed.

Lemma minvx0_fresh : MInvX0 cfresh sfresh.
Proof.
  destruct minv_fresh as (G & Po & Ob & P). split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A).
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
  intros F (_ & Ed & Z & Op & Pn & m & ws & r & dd & kk & Na & Nw & Ews & St & Wr) Eo Eg Q.
  pose proof (idle_group_client k' s (c_owner k) m q ws T dd kk r F Na Q Ews St Wr) as Wr'.
  apply (ahead_last _ _ q ws T dd kk Pn); [rewrite Eo; exact Ed|rewrite Eo; exact Q|rewrite Eo; exact Nw|rewrite Eo, Eg; exact Z|rewrite Ews; discriminate|exact Wr'|intros _; exact Op].
Qed.

Lemma client_step_x0 c d k k' s : obeys (c_lv c) Should -> JRun c d jfresh (k, s) -> KStep c k k' -> Framings k' s ->
  MInvX0 k s -> MInvX0 k' s.
Proof.
  intros Sw R H Fr [G [Po [Ob P]]]. destruct (conn_ends _ _ _ _ R) as (R1 & _ & _ & (b0 & Eb)). pose proof (krun_inv _ _ _ (cfresh_inv c) R1) as KI.
  destruct (ki_waits _ _ KI) as (done & Wd). pose proof (owner_at _ _ Wd) as Eo. pose proof (ki_owns _ _ KI) as Ow.
  assert (Sh : reads k -> exists cons T, c_all k = cons ++ c_in k /\ s_out s ++ s_left s = cons ++ T /\ AheadX0 k s T /\ T = c_in k ++ (b0 ++ s_left s)).
  { intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A). exists cons, T. do 3 (split; [assumption|]). rewrite Eb, E1, <- !app_assoc in E2. symmetry. exact (app_inv_head _ _ _ E2). }
  assert (Hq : forall q os, c_wait k = q :: os -> nth_error (c_sent k) (c_owner k) = Some q) by (intros q os Wq; rewrite Eo, Wd, Wq, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  destruct H as [y E0 M0|e E0 Ne|q u cl M0 L0 Rq Sa Wc|v u Rd L0|q os r x' ck Rd Wq Hr Fi|q os r x' ck Rd Wq Hr Fi|q os st x' Rd Wq Hr Sk|n Rd Wq Un Nn|M0|].
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A). exists cons, T. cbn [c_all c_in]. rewrite E1, <- app_assoc. auto.
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros Rd. exact (P Rd).
  - assert (Eo' : c_owner (mkCconn (c_all k) (c_in k) (c_end k) (c_sent k ++ [q]) (c_wait k ++ [q]) (c_got k) (c_out k) u (if says_close (req_fields q) then MQuiet else MSend)) = c_owner k)
      by (unfold c_owner; cbn [c_sent c_wait]; rewrite !length_app; cbn; lia).
    split; [unfold GotInv; rewrite Eo'; exact G|]. split; [intros Np; destruct (Po Np) as (q0 & Q0 & W0); exists q0; cbn [c_sent]; split; [exact (grows_nth _ _ _ _ (grows_snoc _ _) Q0)|exact W0]|].
    split; [rewrite Eo'; exact Ob|]. intros _. destruct (P (or_introl M0)) as (cons & T & E1 & E2 & A). exists cons, T. split; [exact E1|]. split; [exact E2|].
    destruct A as [A|C]; [left; exact (ahead_client _ _ _ _ Eo' eq_refl (grows_snoc _ _) A)|].
    (* the crossing closes: the request just registered sits at that index *)
    left. pose proof (proj1 C) as N0.
    assert (Eq0 : c_owner k = length (c_sent k)).
    { pose proof (proj1 (nth_error_None _ _) N0) as L1. rewrite Wd, length_app in L1. rewrite Eo in L1.
      rewrite Eo, Wd, length_app. lia. }
    refine (crossing0_ahead k _ s T q Fr C Eo' eq_refl _).
    cbn [c_sent]. rewrite Eq0, nth_error_app2, Nat.sub_diag by lia. reflexivity.
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros _. exact (P Rd).
  - (* a 1xx *)
    destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq.
    destruct A as [A|C]; [|exfalso; exact (crossing_no_read _ _ _ _ (crossing0_crossing _ _ _ C) Nq)].
    assert (Eg : c_owner (mkCconn (c_all k) x' (c_end k) (c_sent k) (c_wait k) (c_got k ++ [(c_owner k, r)]) (c_out k) (c_left k) (if says_close (rsp_fields r) then MClosed else c_mode k)) = c_owner k) by reflexivity.
    destruct (Nat.eq_dec (c_owner k) (vdone s)) as [J|J].
    + (* of the group begun early *)
      assert (A1 : length (got_of (c_owner k) (c_got k)) <= length (vopen s) /\ T = pre_text (skipn (length (got_of (c_owner k) (c_got k))) (vopen s))).
      { destruct A as [(_ & L & Et)|(J' & _)]; [auto|lia]. }
      destruct A1 as [Lg ET0]. destruct (read_open _ _ _ _ _ _ _ _ _ Nq Po J Hr ET ET0) as (r0 & t & rest & Sk & Eop & Ed & V & _ & Nc & Ec & ET1).
      assert (Nv : nth_error (vgroups s) (c_owner k) = Some (map fst (vopen s))).
      { pose proof (run_inv _ _ _ (fresh_inv d) (proj1 (proj2 (conn_ends _ _ _ _ R)))) as [_ Dl (kx & ux & _ & Rs & _) _ _]. pose proof (replies_length _ _ _ _ Rs) as Ls.
        rewrite length_firstn, Nat.min_l in Ls by exact Dl. unfold vgroups. rewrite Eop. destruct (s_pre s) as [|e l] eqn:Ep; [rewrite Eop, skipn_nil in Sk; discriminate Sk|].
        rewrite J, Ed, nth_error_app2, Ls, Nat.sub_diag by lia. reflexivity. }
      assert (Ew : map fst (vopen s) = firstn (length (got_of (c_owner k) (c_got k))) (map fst (vopen s)) ++ r0 :: map fst rest).
      { rewrite <- (firstn_skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) at 1. rewrite map_app, Sk, map_firstn. reflexivity. }
      split; [unfold GotInv; rewrite Eg; exact (got_add _ _ _ _ r0 (map fst rest) r false G (fun i x I0 => proj2 (Ow i x I0)) Nv Ew V (fun X => ltac:(discriminate X)))|].
      split; [exact Po|]. split; [rewrite Eg; exact Ob|].
      intros _. exists (cons ++ t), (pre_text rest). cbn [c_all c_in]. split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET1, app_assoc; reflexivity|].
      left. left. rewrite Eg. split; [exact J|]. cbn [c_got]. rewrite got_of_snoc, Nat.eqb_refl, length_app. cbn [length].
      assert (Ls' : skipn (length (got_of (c_owner k) (c_got k)) + 1) (vopen s) = rest).
      { rewrite Nat.add_1_r. rewrite <- (firstn_skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) at 1. rewrite Sk, skipn_app, length_firstn, Nat.min_l by exact Lg.
        replace (S (length (got_of (c_owner k) (c_got k))) - length (got_of (c_owner k) (c_got k))) with 1 by lia. rewrite skipn_all2 by (rewrite length_firstn; lia). reflexivity. }
      rewrite Ls'. split; [|reflexivity]. assert (X : length (skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) = length ((r0, t) :: rest)) by (rewrite Sk; reflexivity).
      rewrite length_skipn in X. cbn in X. lia.
    + assert (Lo : c_owner k < vdone s) by lia.
      destruct (read_case c k s T _ q r x' ck Nq Lo Hr ET A) as (ws & r0 & t & W & Eq & V & _ & Nc & Ti & _).
      pose proof (Forall2_length (gi_prefix _ _ _ _ G W)) as L0. rewrite length_firstn in L0.
      split.
      * unfold GotInv. rewrite Eg. exact (got_add _ _ _ ws r0 t r false G (fun i x I0 => proj2 (Ow i x I0)) W Eq V (fun X => ltac:(discriminate X))).
      * split; [exact Po|]. split; [rewrite Eg; exact Ob|]. intros _. destruct (Ti Fi) as (u & w' & gs & dd & kk & Ec & ET' & Nt & Wr & D & L & _). exists (cons ++ u), (w' ++ concat gs ++ pre_text (vopen s)). cbn [c_all c_in].
        split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET', app_assoc; reflexivity|].
        left. right. rewrite Eg. split; [exact Lo|]. exists q, ws, t, w', dd, kk, gs. split; [exact Nq|]. split; [exact W|].
        split; [|split; [exact Nt|split; [exact Wr|split; [exact D|split; [exact L|reflexivity]]]]].
        cbn [c_got]. rewrite got_of_snoc, Nat.eqb_refl, length_app. cbn [length]. replace (length (got_of (c_owner k) (c_got k)) + 1) with (S (length (got_of (c_owner k) (c_got k)))) by lia.
        assert (L1 : length (firstn (length (got_of (c_owner k) (c_got k))) ws) = length (got_of (c_owner k) (c_got k))).
        { rewrite length_firstn. apply Nat.min_l. pose proof (f_equal (@length _) Eq) as X. rewrite length_app in X. cbn in X. lia. }
        rewrite (firstn_next _ _ _ _ L1 Eq), <- app_assoc. exact Eq.
  - (* the final response *)
    destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq.
    destruct A as [A|C]; [|exfalso; exact (crossing_no_read _ _ _ _ (crossing0_crossing _ _ _ C) Nq)].
    destruct (Nat.eq_dec (c_owner k) (vdone s)) as [J|J].
    { exfalso. assert (A1 : T = pre_text (skipn (length (got_of (c_owner k) (c_got k))) (vopen s))) by (destruct A as [(_ & _ & Et)|(J' & _)]; [exact Et|lia]).
      destruct (read_open _ _ _ _ _ _ _ _ _ Nq Po J Hr ET A1) as (_ & _ & _ & _ & _ & _ & _ & X & _). congruence. }
    assert (Lo : c_owner k < vdone s) by (pose proof (ahead_le _ _ _ A); lia).
    destruct (read_case c k s T _ q r x' ck Nq Lo Hr ET A) as (ws & r0 & t & W & Eq & V & Tf & _ & _ & Tk).
    assert (Eo' : c_owner (mkCconn (c_all k) x' (c_end k) (c_sent k) os (c_got k ++ [(c_owner k, r)]) (c_out k) (c_left k)
      (match ck with CKeep => after_final q (c_mode k) | CClose => MClosed | CTunnel => MSwitched end)) = S (c_owner k))
      by (unfold c_owner; cbn [c_sent c_wait]; rewrite Wd, Wq, length_app; cbn; lia).
    split; [unfold GotInv; rewrite Eo'; exact (got_add _ _ _ ws r0 t r true G (fun i x I0 => proj2 (Ow i x I0)) W Eq V (fun _ => Tf Fi))|].
    split; [exact Po|]. split; [rewrite Eo'; lia|].
    intros Rd'. destruct ck; [|destruct Rd' as [X|X]; discriminate X|destruct Rd' as [X|X]; discriminate X].
    destruct (Tk Fi eq_refl) as (u & gs & Ec & ET' & L & _). cbn [c_all c_in].
    assert (Z : got_of (S (c_owner k)) (c_got k ++ [(c_owner k, r)]) = []).
    { apply got_of_none. intros i x I0. apply in_app_or in I0 as [I0|[I0|[]]]; [pose proof (proj2 (Ow _ _ I0)); lia|injection I0 as <- _; lia]. }
    inversion L as [i n Ei|i n q1 ws1 w1 dd1 kk1 gs1 Q1 W1 Wr1 D1 L1]; subst.
    + exists (cons ++ u), (pre_text (vopen s)). split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET'; cbn; rewrite app_assoc; reflexivity|].
      left. left. rewrite Eo'. cbn [c_got]. rewrite Z. cbn. split; [exact Ei|]. split; [lia|reflexivity].
    + exists (cons ++ u), (w1 ++ concat gs1 ++ pre_text (vopen s)). split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET'; cbn; rewrite !app_assoc; reflexivity|].
      pose proof (later_len _ _ _ _ _ _ L1) as Ln. left. right. rewrite Eo'. split; [lia|].
      exists q1, ws1, ws1, w1, dd1, kk1, gs1. cbn [c_got]. rewrite Z. cbn [length firstn app]. split; [exact Q1|]. split; [exact W1|]. split; [reflexivity|].
      split; [exact (wrote_some _ _ _ _ _ _ Wr1)|]. split; [exact Wr1|]. split; [exact D1|]. split; [exact L1|reflexivity].
  - (* a refusal: what the server wrote is never refused *)
    exfalso. destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq. pose proof (refuse_allowed _ _ _ _ Hr) as Ha.
    destruct A as [A|C]; [|exfalso; exact (crossing_no_read _ _ _ _ (crossing0_crossing _ _ _ C) Nq)].
    destruct A as [(J & Lg & ET0)|(J & q1 & ws & rest & w & dd & kk & gs & Q1 & W & Eq & Nr & Wr & D & L & ET0)].
    + rewrite ET0 in ET. destruct (skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) as [|[r0 t] rest] eqn:Sk0.
      * cbn in ET. symmetry in ET. apply app_eq_nil in ET as [Ec _]. rewrite Ec in Ha. exact (empty_not_refused _ _ Ha).
      * assert (Ne : vopen s <> []) by (intros X; rewrite X, skipn_nil in Sk0; discriminate Sk0).
        destruct (pre_final (s_pre s)) eqn:Pr; [unfold vopen in Ne; rewrite Pr in Ne; contradiction|]. rewrite (vopen_open _ Pr) in Sk0, Ne.
        destruct (Po Ne) as (q0 & Q0 & W0). rewrite J, (vdone_open _ Pr), Q0 in Nq. injection Nq as <-.
        pose proof (forall_skipn _ (length (got_of (c_owner k) (c_got k))) _ (prewell_open _ _ W0 Pr)) as Fo. rewrite Sk0 in Fo.
        apply Forall_cons_iff in Fo as [((k0 & U) & _ & _) _]. cbn [fst snd] in U. cbn [pre_text map concat] in ET.
        exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
    + rewrite Nq in Q1. injection Q1 as <-. rewrite ET0 in ET.
      inversion Wr as [r u k0 U I0 J0|r u C|r u k0 ws' w' dd' kk' U I0 NC W']; subst.
      * exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
      * destruct (D eq_refl) as [-> Wl]. destruct (wleft_closed _ Wl) as [Eo0 _]. rewrite Eo0 in ET. cbn in ET. rewrite app_nil_r in ET. rewrite ET in C. exact (no_refuse_close _ _ _ _ _ _ C Hr).
      * rewrite <- !app_assoc in ET. exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
  - (* bytes no request owns *)
    assert (Eo' : c_owner (mkCconn (c_all k) [] (c_end k) (c_sent k) [] (c_got k) (c_out k) (c_left k) (c_mode k)) = c_owner k) by (unfold c_owner; cbn [c_sent c_wait]; rewrite Wq; reflexivity).
    split; [unfold GotInv; rewrite Eo'; exact G|]. split; [exact Po|]. split; [rewrite Eo'; exact Ob|]. intros _. destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET).
    destruct A as [A|C].
    2: { (* the client obeying [Should] takes nothing of that group *)
      destruct C as (N0 & Ed & Z & Op & Pn & m & ws & r & dd & kk & Na & Nw & Ews & St & Wr).
      assert (Ec : c_in k = []) by exact (unowned_blank_nil c k n m false ws T dd kk (b0 ++ s_left s) Sw Un Nn Wr ET).
      exists cons, T. cbn [c_all c_in].
      split; [rewrite app_nil_r, E1, Ec, app_nil_r; reflexivity|]. split; [exact E2|].
      right. unfold Crossing0. cbn [c_sent c_got]. rewrite Eo'.
      split; [exact N0|]. split; [exact Ed|]. split; [exact Z|]. split; [exact Op|]. split; [exact Pn|].
      exists m, ws, r, dd, kk. repeat (split; [assumption|]). exact Wr. }
    assert (Lw : c_owner k = length (c_sent k)) by (unfold c_owner; rewrite Wq; cbn; lia).
    (* this is the branch that used the bound: the owner holds no request *)
    destruct A as [(J & Lg & ET0)|(J & q1 & ws & rest & w & dd & kk & gs & Q1 & _)];
      [|exfalso; pose proof (nth_some_lt _ _ _ Q1) as LQ; lia].
    assert (Eo0 : vopen s = []).
    { destruct (vopen s) as [|e l] eqn:Ev; [reflexivity|exfalso]. unfold vopen in Ev. destruct (pre_final (s_pre s)) eqn:Pr; [discriminate Ev|].
      destruct (Po ltac:(rewrite Ev; discriminate)) as (q0 & Q0 & _). assert (X : nth_error (c_sent k) (s_done s) <> None) by congruence. apply nth_error_Some in X.
      rewrite (vdone_open _ Pr) in J. lia. }
    rewrite Eo0, skipn_nil in ET0. cbn in ET0. rewrite ET0 in ET. symmetry in ET. apply app_eq_nil in ET as [Ec _]. exists cons, []. cbn [c_all c_in]. rewrite ET0 in E2. rewrite Ec, app_nil_r in E1.
    split; [rewrite app_nil_r; exact E1|]. split; [exact E2|]. left. left. rewrite Eo'. split; [exact J|]. split; [exact Lg|]. rewrite Eo0, skipn_nil. reflexivity.
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros _. exact (P (or_introl M0)).
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros [X|X]; discriminate X.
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

Definition sm2 (m : bytes) : sconn := mkSconn [] [] EOpen [Idled m] Halted true 1 [[r408b]] [] t408b WLast [].
Definition sm3 (m : bytes) : sconn := mkSconn [] [] EOpen [Idled m] Halted true 1 [[r408b]] head408 smug_t WLast [].
Definition sm4 (m : bytes) : sconn := mkSconn [] [] EOpen [Idled m] Halted true 1 [[r408b]] (head408 ++ smug_t) [] WLast [].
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
  destruct (idle_framed [] m eq_refl Am) as (NH & NC).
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
    refine (W_answer origin_late (ref_s2 m) (Idled m) [r408b] t408b CClose true eq_refl eq_refl eq_refl _ _ _ _ _ _ _).
    - exact Rp.
    - discriminate.
    - intros _. reflexivity.
    - intros _ _. reflexivity.
    - intros _ _. vm_compute. reflexivity.
    - intros D. discriminate D.
    - intros X. discriminate X. }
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
  split; [intros H; apply NSt; intros i r' I0; destruct (H i r' I0) as (q & r & a & Eq & _ & Dc & Sa & _); exists q, r; auto|].
  split; [intros H; apply NSt; intros i r' I0; destruct (H i r' I0) as (q & r & a & Eq & _ & _ & Dc & Sa); exists q, r; auto|exact NSt].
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
  j < vdone s /\ exists q ws rest w dd kk gs, nth_error (c_sent k) j = Some q /\ nth_error (vgroups s) j = Some ws /\
     ws = firstn (length (got_of j (c_got k))) ws ++ rest /\ rest <> [] /\ Wrote (req_method q) (offers_upgrade q) rest w dd kk /\
     (dd = true -> gs = [] /\ wleft s <> WOpen) /\ LaterX (c_sent k) (vgroups s) (s_log s) (wleft s) (S j) (vdone s) gs /\
     T = w ++ concat gs ++ pre_text (vopen s).
Definition AheadX1 (k : cconn) (s : sconn) (T : bytes) : Prop := Ahead k s T \/ Crossing0 k s T \/ AheadI k s T.

Lemma ahead_aheadx1 k s T : Ahead k s T -> AheadX1 k s T.
Proof. intros H. left. exact H. Qed.
Lemma crossing0_aheadx1 k s T : Crossing0 k s T -> AheadX1 k s T.
Proof. intros H. right. left. exact H. Qed.
Lemma ahead_aheadi k s T : Ahead k s T -> c_owner k < vdone s -> AheadI k s T.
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
  Ahead k s T -> s_pre s = [] -> s_pre s' = [] -> s_write s = WOpen -> s_write s' <> WOpen -> s_done s' = S (s_done s) ->
  s_said s' = s_said s ++ [[r]] -> length (s_said s) = s_done s -> Grows (s_log s) (s_log s') ->
  nth_error (s_log s') (s_done s) = Some (Idled m) -> nth_error (c_sent k) (s_done s) = None ->
  rsp_status r = 408 -> Wrote m false [r] w dd kk ->
  AheadX1 k s' (T ++ w).
Proof.
  intros A P P' O O' Dn Es Ls G Lg Qn St Wr.
  unfold Ahead in A. rewrite (vgroups_nopre _ P), (vdone_nopre _ P), (vopen_nopre _ P), (wleft_nopre _ P) in A.
  assert (Nw : nth_error (s_said s') (s_done s) = Some [r])
    by (rewrite Es, nth_error_app2, Ls, Nat.sub_diag by lia; reflexivity).
  destruct A as [(J & Lz & ->)|(J & q0 & ws0 & rest & w0 & dd0 & kk0 & gs & Q0 & W0 & E & N & Wr0 & D0 & L & ->)].
  - cbn [length] in Lz. assert (Z : got_of (c_owner k) (c_got k) = []) by (apply length_zero_iff_nil; lia).
    replace (pre_text (skipn (length (got_of (c_owner k) (c_got k))) []) ++ w) with w by (rewrite skipn_nil; reflexivity).
    right. left. unfold Crossing0.
    split; [rewrite J; exact Qn|]. split; [rewrite J, Dn; reflexivity|].
    split; [exact Z|]. split; [exact O'|]. split; [exact P'|].
    exists m, [r], r, dd, kk. split; [rewrite J; exact Lg|]. split; [rewrite J; exact Nw|].
    split; [reflexivity|]. split; [exact St|exact Wr].
  - right. right. unfold AheadI. rewrite (vgroups_nopre _ P'), (vdone_nopre _ P'), (vopen_nopre _ P'), (wleft_nopre _ P'). cbn zeta.
    split; [lia|]. exists q0, ws0, rest, w0, dd0, kk0, (gs ++ [w]).
    split; [exact Q0|]. split; [rewrite Es; exact (grows_nth _ _ _ _ (grows_snoc _ _) W0)|].
    do 3 (split; [assumption|]).
    split; [intros X; destruct (D0 X) as [_ Y]; destruct (Y O)|].
    split.
    + rewrite Dn. rewrite O in L.
      eapply laterX_snoc_idle;
        [exact L|rewrite Es; apply grows_snoc|exact Qn|exact Nw|exact Lg|reflexivity|exact St|exact Wr|exact O'].
    + rewrite concat_app. cbn [concat pre_text]. rewrite !app_nil_r, <- !app_assoc. reflexivity.
Qed.

(** The invariant with that chain, and the server step that reaches it from
    [HFMulti.MInv]: the premises are exactly the shape of
    [HFServerConn.W_answer]'s result on the connection's own record. *)
Definition MInvX1 (k : cconn) (s : sconn) : Prop :=
  GotInv k s /\ PreOk k s /\ c_owner k <= vdone s /\ (reads k -> exists consumed T, c_all k = consumed ++ c_in k /\ s_out s ++ s_left s = consumed ++ T /\ AheadX1 k s T).

Lemma minv_minvx1 k s : MInv k s -> MInvX1 k s.
Proof.
  intros (G & Po & Ob & P). split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros Rd. destruct (P Rd) as (cs & T & E1 & E2 & A).
  exists cs, T. split; [exact E1|]. split; [exact E2|exact (ahead_aheadx1 _ _ _ A)].
Qed.

Lemma minvx0_minvx1 k s : MInvX0 k s -> MInvX1 k s.
Proof.
  intros (G & Po & Ob & P). split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros Rd. destruct (P Rd) as (cs & T & E1 & E2 & A).
  exists cs, T. split; [exact E1|]. split; [exact E2|].
  destruct A as [A|A]; [exact (ahead_aheadx1 _ _ _ A)|exact (crossing0_aheadx1 _ _ _ A)].
Qed.

Lemma minv_answer_idle k s s' m r w dd kk :
  MInv k s -> s_write s = WOpen -> s_left s = [] -> length (s_said s) = s_done s ->
  c_all k = c_all k -> s_log s' = s_log s -> s_said s' = s_said s ++ [[r]] ->
  s_done s' = S (s_done s) -> s_out s' = s_out s -> s_left s' = w -> s_write s' <> WOpen -> s_pre s' = [] ->
  nth_error (s_log s) (s_done s) = Some (Idled m) -> nth_error (c_sent k) (s_done s) = None ->
  rsp_status r = 408 -> Wrote m false [r] w dd kk -> MInvX1 k s'.
Proof.
  intros (G & Po & Ob & P) O Lf Ls _ Elg Es Dn Eo El O' P' Lg Qn St Wr.
  (* nothing was decided early for that place: it has no request *)
  assert (Pn : s_pre s = []).
  { destruct (s_pre s) as [|e l] eqn:X; [reflexivity|exfalso]. destruct (Po ltac:(rewrite X; discriminate)) as (q0 & Q0 & _). congruence. }
  assert (Gs : Grows (s_said s) (s_said s')) by (rewrite Es; apply grows_snoc).
  unfold GotInv in G. rewrite (vgroups_nopre _ Pn) in G. rewrite (vdone_nopre _ Pn) in Ob.
  split.
  { unfold GotInv. rewrite (vgroups_nopre _ P'). intros i Hi. destruct (G i Hi) as (ws & N & F2 & L). exists ws. split; [exact (grows_nth _ _ _ _ Gs N)|auto]. }
  split; [intros X; destruct (X P')|]. split; [rewrite (vdone_nopre _ P'), Dn; lia|].
  intros Rd. destruct (P Rd) as (cs & T & E1 & E2 & A). exists cs, (T ++ w).
  split; [exact E1|]. split.
  - rewrite Eo, El, Lf, app_nil_r in *. rewrite E2, app_assoc. reflexivity.
  - refine (ahead_snoc_idle _ _ _ _ _ _ _ _ _ A Pn P' O O' Dn Es Ls _ _ Qn St Wr); rewrite Elg; [apply grows_refl|exact Lg].
Qed.

(** ** The chain as a parameter

    [HFMulti.read_case] reads what the client takes at the front out of
    [HFMulti.Ahead]; its proof passes the chain behind that front group
    through untouched.  Making the chain a parameter is therefore enough to
    get the same reading for [LaterX], without changing HF's own statement:
    [AheadC chain_later] is [HFMulti.Ahead] and [AheadC chain_laterX] is
    [AheadI], both definitionally. *)
Definition ChainP := list request -> list (list response) -> list entry -> wmode -> nat -> nat -> list bytes -> Prop.
Definition chain_later : ChainP := fun sent said _ wm i n gs => Later sent said wm i n gs.
Definition chain_laterX : ChainP := fun sent said log wm i n gs => LaterX sent said log wm i n gs.

Definition AheadC (Ch : ChainP) (k : cconn) (s : sconn) (T : bytes) : Prop :=
  let j := c_owner k in
  (j = vdone s /\ length (got_of j (c_got k)) <= length (vopen s) /\ T = pre_text (skipn (length (got_of j (c_got k))) (vopen s))) \/
  (j < vdone s /\ exists q ws rest w dd kk gs, nth_error (c_sent k) j = Some q /\ nth_error (vgroups s) j = Some ws /\
     ws = firstn (length (got_of j (c_got k))) ws ++ rest /\ rest <> [] /\ Wrote (req_method q) (offers_upgrade q) rest w dd kk /\
     (dd = true -> gs = [] /\ wleft s <> WOpen) /\ Ch (c_sent k) (vgroups s) (s_log s) (wleft s) (S j) (vdone s) gs /\ T = w ++ concat gs ++ pre_text (vopen s)).

Lemma ahead_aheadc k s T : Ahead k s T -> AheadC chain_later k s T.
Proof. intros H. exact H. Qed.
Lemma aheadc_ahead k s T : AheadC chain_later k s T -> Ahead k s T.
Proof. intros H. exact H. Qed.
Lemma aheadi_aheadc k s T : AheadI k s T -> AheadC chain_laterX k s T.
Proof. intros H. right. exact H. Qed.
Lemma aheadc_aheadi k s T : AheadC chain_laterX k s T -> Ahead k s T \/ AheadI k s T.
Proof.
  intros [H|H]; [left; left; exact H|right; exact H].
Qed.

Lemma read_case_c Ch c k s T bb q r' x' ck : nth_error (c_sent k) (c_owner k) = Some q -> c_owner k < vdone s ->
  ClientSays (c_role c) (c_end k) (req_method q) (c_in k) (CRead r' x' ck) -> T = c_in k ++ bb -> AheadC Ch k s T ->
  exists ws r t, nth_error (vgroups s) (c_owner k) = Some ws /\ ws = firstn (length (got_of (c_owner k) (c_got k))) ws ++ r :: t /\ SentAs r r' /\
    (is_final q r' = true -> t = []) /\ (is_final q r' = false -> says_close (rsp_fields r') = false) /\
    (is_final q r' = false -> exists u w' gs dd kk, c_in k = u ++ x' /\ T = u ++ w' ++ concat gs ++ pre_text (vopen s) /\ t <> [] /\ Wrote (req_method q) (offers_upgrade q) t w' dd kk /\
       (dd = true -> gs = [] /\ wleft s <> WOpen) /\ Ch (c_sent k) (vgroups s) (s_log s) (wleft s) (S (c_owner k)) (vdone s) gs /\
       exists k0, RspOctets rstrict (req_method q) u r k0 /\ interim (rsp_status r) = true /\ says_close (rsp_fields r) = false) /\
    (is_final q r' = true -> ck = CKeep -> exists u gs, c_in k = u ++ x' /\ T = u ++ concat gs ++ pre_text (vopen s) /\ Ch (c_sent k) (vgroups s) (s_log s) (wleft s) (S (c_owner k)) (vdone s) gs /\
       exists k0, RspOctets rstrict (req_method q) u r k0 /\ interim (rsp_status r) = false /\ (rsp_status r = 101 -> offers_upgrade q = true)).
Proof.
  intros Q Lo Hr ET A. destruct A as [(J & _)|(J & q1 & ws & rest & w & dd & kk & gs & Q1 & W & Eq & Nr & Wr & D & L & ET0)]; [lia|].
  rewrite Q in Q1. injection Q1 as <-. rewrite ET0 in ET.
  inversion Wr as [r u k0 U I0 J0|r u C|r u k0 ws' w' dd' kk' U I0 NC W']; subst.
  - destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U ET Hr) as (V & Z & u' & Ec).
    assert (Eu : u' = w) by (rewrite Ec, Z, <- (app_assoc u') in ET; symmetry; exact (app_inv_tail _ _ _ ET)). subst u'.
    assert (F : is_final q r' = true) by (rewrite <- (is_final_sim q _ _ V); exact (final_interim q r I0 J0)).
    exists ws, r, []. split; [exact W|]. split; [exact Eq|]. split; [exact (sim_sent _ _ V)|]. split; [auto|]. split; [congruence|]. split; [congruence|].
    intros _ _. exists w, gs. split; [exact Ec|]. split; [reflexivity|]. split; [exact L|]. exists kk. auto.
  - destruct (D eq_refl) as [-> Wl]. destruct (wleft_closed _ Wl) as [Eo _]. rewrite Eo in ET. cbn in ET. rewrite app_nil_r in ET. rewrite ET in C.
    destruct (cut_read _ _ _ _ _ _ _ _ _ C Hr) as (V & _ & ->).
    exists ws, r, []. split; [exact W|]. split; [exact Eq|]. split; [exact V|]. destruct (byclose_final _ _ _ C) as [I1 N1].
    assert (F : is_final q r' = true) by (rewrite <- (is_final_sent q _ _ V); exact (final_interim q r I1 (fun X => False_ind _ (N1 X)))).
    split; [auto|]. split; [congruence|]. split; [congruence|]. discriminate.
  - rewrite <- app_assoc in ET. destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U ET Hr) as (V & Z & u' & Ec).
    assert (Eu : u' = u) by (rewrite Ec, Z, <- (app_assoc u') in ET; symmetry; exact (app_inv_tail _ _ _ ET)). subst u'.
    assert (F : is_final q r' = false) by (rewrite <- (is_final_sim q _ _ V); exact (interim_not_final q r I0)).
    exists ws, r, ws'. split; [exact W|]. split; [exact Eq|]. split; [exact (sim_sent _ _ V)|]. split; [congruence|].
    split; [intros _; rewrite <- (says_close_sim _ _ (proj1 (proj2 (proj2 (proj2 V))))); exact NC|]. split; [|congruence].
    intros _. exists u, w', gs, dd, kk. rewrite <- !app_assoc. split; [exact Ec|]. split; [reflexivity|]. split; [exact (wrote_some _ _ _ _ _ _ W')|].
    split; [exact W'|]. split; [exact D|]. split; [exact L|]. exists k0. auto.
Qed.

Lemma refuse_allowed ro e m x : ClientSays ro e m x CRefuse -> RAllowed ro false m x RReject.
Proof. inversion 1; assumption. Qed.



(** ** The client's side of the pipelined crossing

    With the chain as a parameter the client's step needs three more
    pieces: the two constructors of [AheadC], and the one step that fills
    the idle index -- [HFClientConn.K_start] registering a request exactly
    there, which turns [LX_idle] into [LX_cons] by [idle_group_client] and
    needs nothing but [HFMulti.Framings] of the state after. *)
Lemma aheadc_none Ch k s j : c_owner k = j -> j = vdone s -> got_of j (c_got k) = [] -> AheadC Ch k s (pre_text (vopen s)).
Proof. intros <- J Z. left. rewrite Z. cbn [length skipn]. split; [exact J|]. split; [lia|reflexivity]. Qed.
Lemma aheadc_some Ch k s j q ws rest w dd kk gs : c_owner k = j -> j < vdone s -> nth_error (c_sent k) j = Some q ->
  nth_error (vgroups s) j = Some ws -> ws = firstn (length (got_of j (c_got k))) ws ++ rest -> rest <> [] ->
  Wrote (req_method q) (offers_upgrade q) rest w dd kk -> (dd = true -> gs = [] /\ wleft s <> WOpen) ->
  Ch (c_sent k) (vgroups s) (s_log s) (wleft s) (S j) (vdone s) gs -> AheadC Ch k s (w ++ concat gs ++ pre_text (vopen s)).
Proof. intros <- J Q W E N Wr D L. right. split; [exact J|]. exists q, ws, rest, w, dd, kk, gs. repeat (split; [assumption|]). reflexivity. Qed.

Lemma ahead_aheadcX k s T : Ahead k s T -> AheadC chain_laterX k s T.
Proof.
  intros [H|(J & q & ws & rest & w & dd & kk & gs & Q & W & E & N & Wr & D & L & Et)]; [left; exact H|].
  right. split; [exact J|]. exists q, ws, rest, w, dd, kk, gs. do 6 (split; [assumption|]).
  split; [exact (later_laterX _ _ (s_log s) _ _ _ _ L)|exact Et].
Qed.

Lemma laterX_fill sent sent' said log wm i n gs : LaterX sent said log wm i n gs -> Grows sent sent' ->
  (forall j m ws r w dd kk, nth_error log j = Some (Idled m) -> nth_error said j = Some ws -> ws = [r] -> rsp_status r = 408 ->
     Wrote m false ws w dd kk -> nth_error sent' j = None \/ exists q, nth_error sent' j = Some q /\ Wrote (req_method q) (offers_upgrade q) ws w dd kk) ->
  LaterX sent' said log wm i n gs.
Proof.
  intros H G Fi. induction H as [i n E|i n q ws w dd kk gs Q W Wr D _ IH|i n m ws r w dd kk Q W Lg Es St Wr O E].
  - apply LX_nil; exact E.
  - apply (LX_cons _ _ _ _ _ _ q ws w dd kk); [exact (grows_nth _ _ _ _ G Q)|exact W|exact Wr|exact D|exact IH].
  - destruct (Fi i m ws r w dd kk Lg W Es St Wr) as [N|(q & Q' & Wr')].
    + apply (LX_idle _ _ _ _ _ _ m ws r w dd kk); assumption.
    + apply (LX_cons _ _ _ _ _ _ q ws w dd kk); [exact Q'|exact W|exact Wr'|intros X; split; [reflexivity|exact O]|].
      apply LX_nil. exact E.
Qed.

Lemma fill_framings k' s : Framings k' s ->
  forall j m ws r w dd kk, nth_error (s_log s) j = Some (Idled m) -> nth_error (vgroups s) j = Some ws -> ws = [r] -> rsp_status r = 408 ->
    Wrote m false ws w dd kk -> nth_error (c_sent k') j = None \/ exists q, nth_error (c_sent k') j = Some q /\ Wrote (req_method q) (offers_upgrade q) ws w dd kk.
Proof.
  intros F j m ws r w dd kk Lg W Es St Wr. destruct (nth_error (c_sent k') j) as [q0|] eqn:X; [|left; reflexivity].
  right. exists q0. split; [reflexivity|]. exact (idle_group_client k' s j m q0 ws w dd kk r F Lg X Es St Wr).
Qed.

Lemma aheadc_client_fill k k' s T : c_owner k' = c_owner k -> c_got k' = c_got k -> Grows (c_sent k) (c_sent k') ->
  Framings k' s -> AheadC chain_laterX k s T -> AheadC chain_laterX k' s T.
Proof.
  intros Eo Eg G F [(J & Lg & ->)|(J & q & ws & rest & w & dd & kk & gs & Q & W & E & N & Wr & D & L & ->)].
  - left. rewrite Eo, Eg. auto.
  - apply (aheadc_some _ _ _ (c_owner k) q ws rest w dd kk); auto;
      [exact (grows_nth _ _ _ _ G Q)|rewrite Eg; exact E|exact (laterX_fill _ _ _ _ _ _ _ _ L G (fill_framings k' s F))].
Qed.

Lemma owner_aheadc Ch k s T : AheadC Ch k s T -> c_owner k <= vdone s.
Proof. intros [(J & _)|(J & _)]; lia. Qed.

Definition MInvC (k : cconn) (s : sconn) : Prop :=
  GotInv k s /\ PreOk k s /\ c_owner k <= vdone s /\ (reads k -> exists consumed T, c_all k = consumed ++ c_in k /\ s_out s ++ s_left s = consumed ++ T /\
    (AheadC chain_laterX k s T \/ Crossing0 k s T)).

Lemma minvx0_minvc k s : MInvX0 k s -> MInvC k s.
Proof.
  intros (G & Po & Ob & P). split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros Rd. destruct (P Rd) as (cs & T & E1 & E2 & A).
  exists cs, T. split; [exact E1|]. split; [exact E2|].
  destruct A as [A|A]; [left; exact (ahead_aheadcX _ _ _ A)|right; exact A].
Qed.

Lemma minvc_minvx1 k s : MInvC k s -> MInvX1 k s.
Proof.
  intros (G & Po & Ob & P). split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros Rd. destruct (P Rd) as (cs & T & E1 & E2 & A).
  exists cs, T. split; [exact E1|]. split; [exact E2|].
  destruct A as [A|A]; [|exact (crossing0_aheadx1 _ _ _ A)].
  destruct (aheadc_aheadi _ _ _ A) as [H|H]; [exact (ahead_aheadx1 _ _ _ H)|right; right; exact H].
Qed.

Lemma client_step_x1 c d k k' s : obeys (c_lv c) Should -> JRun c d jfresh (k, s) -> KStep c k k' -> Framings k' s ->
  MInvC k s -> MInvC k' s.
Proof.
  intros Sw R H Fr [G [Po [Ob P]]]. destruct (conn_ends _ _ _ _ R) as (R1 & _ & _ & (b0 & Eb)). pose proof (krun_inv _ _ _ (cfresh_inv c) R1) as KI.
  destruct (ki_waits _ _ KI) as (done & Wd). pose proof (owner_at _ _ Wd) as Eo. pose proof (ki_owns _ _ KI) as Ow.
  assert (Sh : reads k -> exists cons T, c_all k = cons ++ c_in k /\ s_out s ++ s_left s = cons ++ T /\ (AheadC chain_laterX k s T \/ Crossing0 k s T) /\ T = c_in k ++ (b0 ++ s_left s)).
  { intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A). exists cons, T. do 3 (split; [assumption|]). rewrite Eb, E1, <- !app_assoc in E2. symmetry. exact (app_inv_head _ _ _ E2). }
  assert (Hq : forall q os, c_wait k = q :: os -> nth_error (c_sent k) (c_owner k) = Some q) by (intros q os Wq; rewrite Eo, Wd, Wq, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  destruct H as [y E0 M0|e E0 Ne|q u cl M0 L0 Rq Sa Wc|v u Rd L0|q os r x' ck Rd Wq Hr Fi|q os r x' ck Rd Wq Hr Fi|q os st x' Rd Wq Hr Sk|n Rd Wq Un Nn|M0|].
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A). exists cons, T. cbn [c_all c_in]. rewrite E1, <- app_assoc. auto.
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros Rd. exact (P Rd).
  - assert (Eo' : c_owner (mkCconn (c_all k) (c_in k) (c_end k) (c_sent k ++ [q]) (c_wait k ++ [q]) (c_got k) (c_out k) u (if says_close (req_fields q) then MQuiet else MSend)) = c_owner k)
      by (unfold c_owner; cbn [c_sent c_wait]; rewrite !length_app; cbn; lia).
    split; [unfold GotInv; rewrite Eo'; exact G|]. split; [intros Np; destruct (Po Np) as (q0 & Q0 & W0); exists q0; cbn [c_sent]; split; [exact (grows_nth _ _ _ _ (grows_snoc _ _) Q0)|exact W0]|].
    split; [rewrite Eo'; exact Ob|]. intros _. destruct (P (or_introl M0)) as (cons & T & E1 & E2 & A). exists cons, T. split; [exact E1|]. split; [exact E2|].
    destruct A as [A|C]; [left; exact (aheadc_client_fill _ _ _ _ Eo' eq_refl (grows_snoc _ _) Fr A)|].
    (* the crossing closes: the request just registered sits at that index *)
    left. pose proof (proj1 C) as N0.
    assert (Eq0 : c_owner k = length (c_sent k)).
    { pose proof (proj1 (nth_error_None _ _) N0) as L1. rewrite Wd, length_app in L1. rewrite Eo in L1.
      rewrite Eo, Wd, length_app. lia. }
    apply ahead_aheadcX. refine (crossing0_ahead k _ s T q Fr C Eo' eq_refl _).
    cbn [c_sent]. rewrite Eq0, nth_error_app2, Nat.sub_diag by lia. reflexivity.
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros _. exact (P Rd).
  - (* a 1xx *)
    destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq.
    destruct A as [A|C]; [|exfalso; exact (crossing_no_read _ _ _ _ (crossing0_crossing _ _ _ C) Nq)].
    assert (Eg : c_owner (mkCconn (c_all k) x' (c_end k) (c_sent k) (c_wait k) (c_got k ++ [(c_owner k, r)]) (c_out k) (c_left k) (if says_close (rsp_fields r) then MClosed else c_mode k)) = c_owner k) by reflexivity.
    destruct (Nat.eq_dec (c_owner k) (vdone s)) as [J|J].
    + (* of the group begun early *)
      assert (A1 : length (got_of (c_owner k) (c_got k)) <= length (vopen s) /\ T = pre_text (skipn (length (got_of (c_owner k) (c_got k))) (vopen s))).
      { destruct A as [(_ & L & Et)|(J' & _)]; [auto|lia]. }
      destruct A1 as [Lg ET0]. destruct (read_open _ _ _ _ _ _ _ _ _ Nq Po J Hr ET ET0) as (r0 & t & rest & Sk & Eop & Ed & V & _ & Nc & Ec & ET1).
      assert (Nv : nth_error (vgroups s) (c_owner k) = Some (map fst (vopen s))).
      { pose proof (run_inv _ _ _ (fresh_inv d) (proj1 (proj2 (conn_ends _ _ _ _ R)))) as [_ Dl (kx & ux & _ & Rs & _) _ _]. pose proof (replies_length _ _ _ _ Rs) as Ls.
        rewrite length_firstn, Nat.min_l in Ls by exact Dl. unfold vgroups. rewrite Eop. destruct (s_pre s) as [|e l] eqn:Ep; [rewrite Eop, skipn_nil in Sk; discriminate Sk|].
        rewrite J, Ed, nth_error_app2, Ls, Nat.sub_diag by lia. reflexivity. }
      assert (Ew : map fst (vopen s) = firstn (length (got_of (c_owner k) (c_got k))) (map fst (vopen s)) ++ r0 :: map fst rest).
      { rewrite <- (firstn_skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) at 1. rewrite map_app, Sk, map_firstn. reflexivity. }
      split; [unfold GotInv; rewrite Eg; exact (got_add _ _ _ _ r0 (map fst rest) r false G (fun i x I0 => proj2 (Ow i x I0)) Nv Ew V (fun X => ltac:(discriminate X)))|].
      split; [exact Po|]. split; [rewrite Eg; exact Ob|].
      intros _. exists (cons ++ t), (pre_text rest). cbn [c_all c_in]. split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET1, app_assoc; reflexivity|].
      left. left. rewrite Eg. split; [exact J|]. cbn [c_got]. rewrite got_of_snoc, Nat.eqb_refl, length_app. cbn [length].
      assert (Ls' : skipn (length (got_of (c_owner k) (c_got k)) + 1) (vopen s) = rest).
      { rewrite Nat.add_1_r. rewrite <- (firstn_skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) at 1. rewrite Sk, skipn_app, length_firstn, Nat.min_l by exact Lg.
        replace (S (length (got_of (c_owner k) (c_got k))) - length (got_of (c_owner k) (c_got k))) with 1 by lia. rewrite skipn_all2 by (rewrite length_firstn; lia). reflexivity. }
      rewrite Ls'. split; [|reflexivity]. assert (X : length (skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) = length ((r0, t) :: rest)) by (rewrite Sk; reflexivity).
      rewrite length_skipn in X. cbn in X. lia.
    + assert (Lo : c_owner k < vdone s) by lia.
      destruct (read_case_c chain_laterX c k s T _ q r x' ck Nq Lo Hr ET A) as (ws & r0 & t & W & Eq & V & _ & Nc & Ti & _).
      pose proof (Forall2_length (gi_prefix _ _ _ _ G W)) as L0. rewrite length_firstn in L0.
      split.
      * unfold GotInv. rewrite Eg. exact (got_add _ _ _ ws r0 t r false G (fun i x I0 => proj2 (Ow i x I0)) W Eq V (fun X => ltac:(discriminate X))).
      * split; [exact Po|]. split; [rewrite Eg; exact Ob|]. intros _. destruct (Ti Fi) as (u & w' & gs & dd & kk & Ec & ET' & Nt & Wr & D & L & _). exists (cons ++ u), (w' ++ concat gs ++ pre_text (vopen s)). cbn [c_all c_in].
        split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET', app_assoc; reflexivity|].
        left. right. rewrite Eg. split; [exact Lo|]. exists q, ws, t, w', dd, kk, gs. split; [exact Nq|]. split; [exact W|].
        split; [|split; [exact Nt|split; [exact Wr|split; [exact D|split; [exact L|reflexivity]]]]].
        cbn [c_got]. rewrite got_of_snoc, Nat.eqb_refl, length_app. cbn [length]. replace (length (got_of (c_owner k) (c_got k)) + 1) with (S (length (got_of (c_owner k) (c_got k)))) by lia.
        assert (L1 : length (firstn (length (got_of (c_owner k) (c_got k))) ws) = length (got_of (c_owner k) (c_got k))).
        { rewrite length_firstn. apply Nat.min_l. pose proof (f_equal (@length _) Eq) as X. rewrite length_app in X. cbn in X. lia. }
        rewrite (firstn_next _ _ _ _ L1 Eq), <- app_assoc. exact Eq.
  - (* the final response *)
    destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq.
    destruct A as [A|C]; [|exfalso; exact (crossing_no_read _ _ _ _ (crossing0_crossing _ _ _ C) Nq)].
    destruct (Nat.eq_dec (c_owner k) (vdone s)) as [J|J].
    { exfalso. assert (A1 : T = pre_text (skipn (length (got_of (c_owner k) (c_got k))) (vopen s))) by (destruct A as [(_ & _ & Et)|(J' & _)]; [exact Et|lia]).
      destruct (read_open _ _ _ _ _ _ _ _ _ Nq Po J Hr ET A1) as (_ & _ & _ & _ & _ & _ & _ & X & _). congruence. }
    assert (Lo : c_owner k < vdone s) by (pose proof (owner_aheadc _ _ _ _ A); lia).
    destruct (read_case_c chain_laterX c k s T _ q r x' ck Nq Lo Hr ET A) as (ws & r0 & t & W & Eq & V & Tf & _ & _ & Tk).
    assert (Eo' : c_owner (mkCconn (c_all k) x' (c_end k) (c_sent k) os (c_got k ++ [(c_owner k, r)]) (c_out k) (c_left k)
      (match ck with CKeep => after_final q (c_mode k) | CClose => MClosed | CTunnel => MSwitched end)) = S (c_owner k))
      by (unfold c_owner; cbn [c_sent c_wait]; rewrite Wd, Wq, length_app; cbn; lia).
    split; [unfold GotInv; rewrite Eo'; exact (got_add _ _ _ ws r0 t r true G (fun i x I0 => proj2 (Ow i x I0)) W Eq V (fun _ => Tf Fi))|].
    split; [exact Po|]. split; [rewrite Eo'; lia|].
    intros Rd'. destruct ck; [|destruct Rd' as [X|X]; discriminate X|destruct Rd' as [X|X]; discriminate X].
    destruct (Tk Fi eq_refl) as (u & gs & Ec & ET' & L & _). cbn [c_all c_in].
    assert (Z : got_of (S (c_owner k)) (c_got k ++ [(c_owner k, r)]) = []).
    { apply got_of_none. intros i x I0. apply in_app_or in I0 as [I0|[I0|[]]]; [pose proof (proj2 (Ow _ _ I0)); lia|injection I0 as <- _; lia]. }
    inversion L as [i n Ei|i n q1 ws1 w1 dd1 kk1 gs1 Q1 W1 Wr1 D1 L1|i n m1 ws1 r1 w1 dd1 kk1 Q1 W1 Lg1 Es1 St1 Wr1 Op1 En1]; subst.
    + exists (cons ++ u), (pre_text (vopen s)). split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET'; cbn; rewrite app_assoc; reflexivity|].
      left. left. rewrite Eo'. cbn [c_got]. rewrite Z. cbn. split; [exact Ei|]. split; [lia|reflexivity].
    + exists (cons ++ u), (w1 ++ concat gs1 ++ pre_text (vopen s)). split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET'; cbn; rewrite !app_assoc; reflexivity|].
      pose proof (laterX_len _ _ _ _ _ _ _ L1) as Ln. left. right. rewrite Eo'. split; [lia|].
      exists q1, ws1, ws1, w1, dd1, kk1, gs1. cbn [c_got]. rewrite Z. cbn [length firstn app]. split; [exact Q1|]. split; [exact W1|]. split; [reflexivity|].
      split; [exact (wrote_some _ _ _ _ _ _ Wr1)|]. split; [exact Wr1|]. split; [exact D1|]. split; [exact L1|reflexivity].
    + (* the next group in the chain is the connection's own 408: the crossing state *)
      destruct (wleft_closed _ Op1) as [Ev Ow0].
      assert (Pn : s_pre s = []).
      { destruct (s_pre s) as [|e l] eqn:X; [reflexivity|exfalso]. destruct (Po ltac:(rewrite X; discriminate)) as (q0 & Q0 & _).
        unfold vopen in Ev. rewrite X in Ev. destruct (pre_final (e :: l)) eqn:Pf; [|discriminate Ev].
        unfold vdone in En1. rewrite X, Pf in En1. assert (Ei : S (c_owner k) = s_done s) by lia. rewrite Ei, Q0 in Q1. discriminate Q1. }
      rewrite (vgroups_nopre _ Pn) in W1. rewrite (vdone_nopre _ Pn) in En1. rewrite Ev in ET'.
      exists (cons ++ u), w1. split; [rewrite E1, Ec, app_assoc; reflexivity|].
      split; [rewrite E2, ET'; cbn; rewrite !app_nil_r, <- !app_assoc; reflexivity|].
      right. unfold Crossing0. cbn [c_sent c_got]. rewrite Eo'.
      split; [exact Q1|]. split; [exact En1|]. split; [exact Z|]. split; [exact Ow0|]. split; [exact Pn|].
      exists m1, [r1], r1, dd1, kk1. split; [exact Lg1|]. split; [exact W1|].
      split; [reflexivity|]. split; [exact St1|exact Wr1].
  - (* a refusal: what the server wrote is never refused *)
    exfalso. destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq. pose proof (refuse_allowed _ _ _ _ Hr) as Ha.
    destruct A as [A|C]; [|exfalso; exact (crossing_no_read _ _ _ _ (crossing0_crossing _ _ _ C) Nq)].
    destruct A as [(J & Lg & ET0)|(J & q1 & ws & rest & w & dd & kk & gs & Q1 & W & Eq & Nr & Wr & D & L & ET0)].
    + rewrite ET0 in ET. destruct (skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) as [|[r0 t] rest] eqn:Sk0.
      * cbn in ET. symmetry in ET. apply app_eq_nil in ET as [Ec _]. rewrite Ec in Ha. exact (empty_not_refused _ _ Ha).
      * assert (Ne : vopen s <> []) by (intros X; rewrite X, skipn_nil in Sk0; discriminate Sk0).
        destruct (pre_final (s_pre s)) eqn:Pr; [unfold vopen in Ne; rewrite Pr in Ne; contradiction|]. rewrite (vopen_open _ Pr) in Sk0, Ne.
        destruct (Po Ne) as (q0 & Q0 & W0). rewrite J, (vdone_open _ Pr), Q0 in Nq. injection Nq as <-.
        pose proof (forall_skipn _ (length (got_of (c_owner k) (c_got k))) _ (prewell_open _ _ W0 Pr)) as Fo. rewrite Sk0 in Fo.
        apply Forall_cons_iff in Fo as [((k0 & U) & _ & _) _]. cbn [fst snd] in U. cbn [pre_text map concat] in ET.
        exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
    + rewrite Nq in Q1. injection Q1 as <-. rewrite ET0 in ET.
      inversion Wr as [r u k0 U I0 J0|r u C|r u k0 ws' w' dd' kk' U I0 NC W']; subst.
      * exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
      * destruct (D eq_refl) as [-> Wl]. destruct (wleft_closed _ Wl) as [Eo0 _]. rewrite Eo0 in ET. cbn in ET. rewrite app_nil_r in ET. rewrite ET in C. exact (no_refuse_close _ _ _ _ _ _ C Hr).
      * rewrite <- !app_assoc in ET. exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
  - (* bytes no request owns *)
    assert (Eo' : c_owner (mkCconn (c_all k) [] (c_end k) (c_sent k) [] (c_got k) (c_out k) (c_left k) (c_mode k)) = c_owner k) by (unfold c_owner; cbn [c_sent c_wait]; rewrite Wq; reflexivity).
    split; [unfold GotInv; rewrite Eo'; exact G|]. split; [exact Po|]. split; [rewrite Eo'; exact Ob|]. intros _. destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET).
    destruct A as [A|C].
    2: { (* the client obeying [Should] takes nothing of that group *)
      destruct C as (N0 & Ed & Z & Op & Pn & m & ws & r & dd & kk & Na & Nw & Ews & St & Wr).
      assert (Ec : c_in k = []) by exact (unowned_blank_nil c k n m false ws T dd kk (b0 ++ s_left s) Sw Un Nn Wr ET).
      exists cons, T. cbn [c_all c_in].
      split; [rewrite app_nil_r, E1, Ec, app_nil_r; reflexivity|]. split; [exact E2|].
      right. unfold Crossing0. cbn [c_sent c_got]. rewrite Eo'.
      split; [exact N0|]. split; [exact Ed|]. split; [exact Z|]. split; [exact Op|]. split; [exact Pn|].
      exists m, ws, r, dd, kk. repeat (split; [assumption|]). exact Wr. }
    assert (Lw : c_owner k = length (c_sent k)) by (unfold c_owner; rewrite Wq; cbn; lia).
    (* this is the branch that used the bound: the owner holds no request *)
    destruct A as [(J & Lg & ET0)|(J & q1 & ws & rest & w & dd & kk & gs & Q1 & _)];
      [|exfalso; pose proof (nth_some_lt _ _ _ Q1) as LQ; lia].
    assert (Eo0 : vopen s = []).
    { destruct (vopen s) as [|e l] eqn:Ev; [reflexivity|exfalso]. unfold vopen in Ev. destruct (pre_final (s_pre s)) eqn:Pr; [discriminate Ev|].
      destruct (Po ltac:(rewrite Ev; discriminate)) as (q0 & Q0 & _). assert (X : nth_error (c_sent k) (s_done s) <> None) by congruence. apply nth_error_Some in X.
      rewrite (vdone_open _ Pr) in J. lia. }
    rewrite Eo0, skipn_nil in ET0. cbn in ET0. rewrite ET0 in ET. symmetry in ET. apply app_eq_nil in ET as [Ec _]. exists cons, []. cbn [c_all c_in]. rewrite ET0 in E2. rewrite Ec, app_nil_r in E1.
    split; [rewrite app_nil_r; exact E1|]. split; [exact E2|]. left. left. rewrite Eo'. split; [exact J|]. split; [exact Lg|]. rewrite Eo0, skipn_nil. reflexivity.
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros _. exact (P (or_introl M0)).
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros [X|X]; discriminate X.
Qed.

(** While the write side is still open the chain is HF's own
    [HFMulti.Later]: [LX_idle] asks for a write side that has ended.  So
    nothing is lost by carrying [LaterX] -- as long as the server can still
    answer, the state is one [HFMulti.MInv] already describes. *)
Lemma laterX_open sent said log i n gs : LaterX sent said log WOpen i n gs -> Later sent said WOpen i n gs.
Proof.
  intros H. induction H as [i n E|i n q ws w dd kk gs Q W Wr D _ IH|i n m ws r w dd kk Q W Lg Es St Wr O E];
    [apply L_nil; exact E| |destruct (O eq_refl)].
  apply (L_cons _ _ _ _ _ q ws w dd kk); assumption.
Qed.

Lemma aheadc_open_ahead k s T : AheadC chain_laterX k s T -> s_write s = WOpen -> Ahead k s T.
Proof.
  intros [H|(J & q & ws & rest & w & dd & kk & gs & Q & W & Eq & N & Wr & D & L & Et)] O; [left; exact H|].
  right. split; [exact J|]. exists q, ws, rest, w, dd, kk, gs. do 6 (split; [assumption|]).
  split; [|exact Et]. rewrite (wleft_open _ O) in *. exact (laterX_open _ _ _ _ _ _ L).
Qed.

Lemma crossing0_open k s T : Crossing0 k s T -> s_write s <> WOpen.
Proof. intros (_ & _ & _ & O & _). exact O. Qed.

Lemma minvc_open_minv k s : MInvC k s -> s_write s = WOpen -> MInv k s.
Proof.
  intros (G & Po & Ob & P) O. split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros Rd. destruct (P Rd) as (cs & T & E1 & E2 & A).
  exists cs, T. split; [exact E1|]. split; [exact E2|].
  destruct A as [A|A]; [exact (aheadc_open_ahead _ _ _ A O)|destruct (crossing0_open _ _ _ A O)].
Qed.

Lemma aheadcX_mono k s s' T : AheadC chain_laterX k s T -> s_done s' = s_done s -> s_said s' = s_said s -> s_pre s' = s_pre s ->
  Grows (s_log s) (s_log s') -> (s_write s <> WOpen -> s_write s' <> WOpen) -> AheadC chain_laterX k s' T.
Proof.
  intros A Dn Es Ep G2 M.
  assert (Eg : vgroups s' = vgroups s) by (unfold vgroups; rewrite Es, Ep; reflexivity).
  assert (Ed : vdone s' = vdone s) by (unfold vdone; rewrite Dn, Ep; reflexivity).
  assert (Eo : vopen s' = vopen s) by (unfold vopen; rewrite Ep; reflexivity).
  assert (Mw : wleft s <> WOpen -> wleft s' <> WOpen) by (unfold wleft; rewrite Eo; destruct (vopen s); [exact M|auto]).
  destruct A as [(J & Lg & ET)|(J & q & ws & rest & w & dd & kk & gs & Q & W & E & N & Wr & D & L & ET)].
  - left. rewrite Ed, Eo. auto.
  - right. rewrite Ed. split; [exact J|]. exists q, ws, rest, w, dd, kk, gs. split; [exact Q|]. split; [rewrite Eg; exact W|].
    do 3 (split; [assumption|]). split; [intros X; destruct (D X); auto|].
    split; [rewrite Eg; eapply laterX_mono; [exact L|apply grows_refl|exact G2|exact Mw]|rewrite ET, Eo; reflexivity].
Qed.

Lemma crossing0_mono k s s' T : Crossing0 k s T -> s_done s' = s_done s -> s_said s' = s_said s -> s_pre s' = s_pre s ->
  Grows (s_log s) (s_log s') -> (s_write s <> WOpen -> s_write s' <> WOpen) -> Crossing0 k s' T.
Proof.
  intros (N0 & Ed & Z & Op & Pn & m & ws & r & dd & kk & Na & Nw & Ews & St & Wr) Dn Es Ep G2 M.
  split; [exact N0|]. split; [rewrite Dn; exact Ed|]. split; [exact Z|]. split; [exact (M Op)|]. split; [rewrite Ep; exact Pn|].
  exists m, ws, r, dd, kk. split; [exact (grows_nth _ _ _ _ G2 Na)|].
  split; [rewrite Es; exact Nw|]. split; [exact Ews|]. split; [exact St|exact Wr].
Qed.

(** The server steps that neither take a request nor decide a group keep
    the invariant: they move octets between [s_out] and [s_left], or end a
    side.  Together with [minv_answer_idle] and [minvc_open_minv] this is
    the server's half of the pipelined crossing. *)
Lemma minvc_mono k s s' : MInvC k s -> s_done s' = s_done s -> s_said s' = s_said s -> s_pre s' = s_pre s ->
  Grows (s_log s) (s_log s') -> (s_write s <> WOpen -> s_write s' <> WOpen) ->
  s_out s' ++ s_left s' = s_out s ++ s_left s -> MInvC k s'.
Proof.
  intros (G & Po & Ob & P) Dn Es Ep G2 M Eb.
  assert (Eg : vgroups s' = vgroups s) by (unfold vgroups; rewrite Es, Ep; reflexivity).
  assert (Ed : vdone s' = vdone s) by (unfold vdone; rewrite Dn, Ep; reflexivity).
  split; [unfold GotInv; rewrite Eg; exact G|]. split; [unfold PreOk; rewrite Ep, Dn; exact Po|]. split; [rewrite Ed; exact Ob|].
  intros Rd. destruct (P Rd) as (cs & T & E1 & E2 & A). exists cs, T. split; [exact E1|]. split; [rewrite Eb; exact E2|].
  destruct A as [A|A]; [left; exact (aheadcX_mono _ _ _ _ A Dn Es Ep G2 M)|right; exact (crossing0_mono _ _ _ _ A Dn Es Ep G2 M)].
Qed.

Lemma minv_minvc k s : MInv k s -> MInvC k s.
Proof.
  intros (G & Po & Ob & P). split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros Rd. destruct (P Rd) as (cs & T & E1 & E2 & A).
  exists cs, T. split; [exact E1|]. split; [exact E2|left; exact (ahead_aheadcX _ _ _ A)].
Qed.

(** Once the write side has ended the server can only move octets out or
    end a side: every step that takes a request or decides a group asks for
    [WOpen].  So in the crossing state the invariant needs no bound. *)
Lemma server_step_shut d k s s' : SStep d s s' -> s_write s <> WOpen -> MInvC k s -> MInvC k s'.
Proof.
  intros H O Mi.
  destruct H as [y E G0|e E Ne|a m z b O0 R0 En|m z O0 R0|a ws w kk cl O0 L N Rp T0 Cc Cd To Sa Pf|a ws w O0 L N Ls' Rp Sa Sw Pf|q r t k0 cl O0 L Mq Dq Pf Ro T0 Ir Cc Cl|v u L O0|G0|G0];
    try (destruct (O O0)).
  - apply (minvc_mono _ _ _ Mi); cbn [s_done s_said s_log s_write s_out s_left s_pre]; auto using grows_refl.
  - apply (minvc_mono _ _ _ Mi); cbn [s_done s_said s_log s_write s_out s_left s_pre]; auto using grows_refl.
  - apply (minvc_mono _ _ _ Mi); cbn [s_done s_said s_log s_write s_out s_left s_pre]; auto using grows_refl.
    rewrite L, app_assoc. reflexivity.
  - apply (minvc_mono _ _ _ Mi); cbn [s_done s_said s_log s_write s_out s_left s_pre]; auto using grows_refl.
    intros _. discriminate.
  - apply (minvc_mono _ _ _ Mi); cbn [s_done s_said s_log s_write s_out s_left s_pre]; auto using grows_refl.
    intros _. discriminate.
Qed.

(** **The server's step, with the bound only while the write side is open.**
    When it is open the state is one [HFMulti.MInv] already describes
    ([minvc_open_minv]), so HF's own step applies; when it has ended no
    bound is needed at all. *)
Lemma server_step_x1 c d k s s' : JRun c d jfresh (k, s) -> SStep d s s' -> Begins (s_all s') (c_out k) ->
  FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k) -> Framings k s' ->
  (s_write s = WOpen -> s_done s' <= length (c_sent k)) -> MInvC k s -> MInvC k s'.
Proof.
  intros R H B Fn F Dn Mi. destruct (s_write s) eqn:O.
  - exact (minv_minvc _ _ (server_step c d k s s' R H B Fn (Dn eq_refl) F (minvc_open_minv _ _ Mi O))).
  - exact (server_step_shut d k s s' H ltac:(rewrite O; discriminate) Mi).
  - exact (server_step_shut d k s s' H ltac:(rewrite O; discriminate) Mi).
  - exact (server_step_shut d k s s' H ltac:(rewrite O; discriminate) Mi).
  - exact (server_step_shut d k s s' H ltac:(rewrite O; discriminate) Mi).
Qed.

(** ** The record's answer ends the write side

    [HSIdle.minv_answer_idle] takes "the write side has ended" as a
    premise.  It follows from the run: only [HFSeq.R1_idle] puts the
    connection's own record in the log, and it reads [Reading] and leaves
    [Halted] while [E_idle] marks the connection due; a step that logs an
    entry asks for [Reading], so nothing can clear that mark afterwards.
    With [HFMulti.conn_log_split] the record is also the log's last, so
    [HFServerConn.W_answer] can only answer it with [cl = true]. *)
Lemma reads1_entry px lim lv m z a m' z' : Reads1 px lim lv m z (Some a) m' z' -> m <> Halted.
Proof. inversion 1; discriminate. Qed.

Lemma ends_idle c e x a m b : Ends c e x (Idled a) m b -> b = true /\ m = Halted.
Proof. inversion 1. split; reflexivity. Qed.

Lemma srun_idle_due d s m : SRun d sfresh s -> In (Idled m) (s_log s) -> s_due s = true.
Proof.
  induction 1 as [|s1 s2 R IH H]; [cbn; intros []|].
  pose proof (run_inv _ _ _ (fresh_inv d) R) as [_ _ _ _ Du].
  destruct H as [y E G0|e E Ne|a m0 z b O0 R0 En|m0 z O0 R0|a ws w kk cl O0 L N Rp T0 Cc Cd To Sa Pf|a ws w O0 L N Ls' Rp Sa Sw Pf|q r t k0 cl O0 L Mq Dq Pf Ro T0 Ir Cc Cl|v u L O0|G0|G0];
    cbn [s_log s_due]; try exact IH.
  intros I0. apply in_app_or in I0 as [I0|[E0|[]]].
  - exfalso. pose proof (reads1_entry _ _ _ _ _ _ _ _ R0) as Mr. exact (Mr (Du (IH I0))).
  - subst a. destruct (ends_idle _ _ _ _ _ _ En) as [-> _]. reflexivity.
Qed.

Lemma jrun_idle_due c d k s m : JRun c d jfresh (k, s) -> In (Idled m) (s_log s) -> s_due s = true.
Proof. intros R. destruct (conn_ends _ _ _ _ R) as (_ & R2 & _). exact (srun_idle_due d s m R2). Qed.

Lemma jrun_idle_last c d k s m i : JRun c d jfresh (k, s) -> nth_error (s_log s) i = Some (Idled m) -> S i = length (s_log s).
Proof.
  intros R N. destruct (conn_log_split _ _ _ _ R) as (l & o & El & Fl & _ & Eo).
  assert (Li : length l <= i).
  { destruct (Nat.le_gt_cases (length l) i) as [X|X]; [exact X|exfalso].
    rewrite El, nth_error_app1 in N by exact X.
    pose proof (proj1 (Forall_forall _ _) Fl (Idled m) (nth_error_In _ _ N)) as A. discriminate A. }
  destruct Eo as [->|(m0 & -> & _)].
  - exfalso. rewrite El, app_nil_r in N. apply nth_some_lt in N. lia.
  - rewrite El, nth_error_app2 in N by exact Li. apply nth_some_lt in N. cbn [length] in N.
    rewrite El, length_app. cbn [length]. lia.
Qed.

Lemma aheadx1_aheadc k s T : AheadX1 k s T -> AheadC chain_laterX k s T \/ Crossing0 k s T.
Proof. intros [A|[A|A]]; [left; exact (ahead_aheadcX _ _ _ A)|right; exact A|left; exact (aheadi_aheadc _ _ _ A)]. Qed.

(** **The server's step, with no bound at all.**  Where [HFMulti.server_step]
    uses [s_done s' <= length (c_sent k)] it does one thing with it: take
    the request at the index being answered.  When there is none the entry
    is the connection's own record ([HSFree.asked_has_request]), and then
    the answer ends the write side ([jrun_idle_due], [jrun_idle_last]), so
    the state after is the crossing one. *)
Lemma server_step_free c d k s s' : JRun c d jfresh (k, s) -> SStep d s s' -> Begins (s_all s') (c_out k) ->
  FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k) -> Framings k s' -> MInvC k s -> MInvC k s'.
Proof.
  intros R H B Fn F Mi.
  destruct (s_write s) eqn:O;
    [|exact (server_step_shut d k s s' H ltac:(rewrite O; discriminate) Mi)
     |exact (server_step_shut d k s s' H ltac:(rewrite O; discriminate) Mi)
     |exact (server_step_shut d k s s' H ltac:(rewrite O; discriminate) Mi)
     |exact (server_step_shut d k s s' H ltac:(rewrite O; discriminate) Mi)].
  pose proof (minvc_open_minv _ _ Mi O) as Mo.
  (* with a request in the place being answered, HF's own step *)
  destruct (nth_error (c_sent k) (s_done s)) as [q|] eqn:Q.
  { exact (minv_minvc _ _ (server_step_q c d k s s' R H B Fn (fun _ => ex_intro _ q Q) F Mo)). }
  (* otherwise nothing was decided early there, and only the connection's own record can be answered *)
  assert (Pn : s_pre s = []).
  { destruct (s_pre s) as [|e l] eqn:X; [reflexivity|exfalso]. destruct (proj1 (proj2 Mo) ltac:(rewrite X; discriminate)) as (q0 & Q0 & _). congruence. }
  pose proof (JR_step _ _ _ _ _ R (J_server _ _ _ _ _ H B Fn)) as R'.
  destruct (conn_ends _ _ _ _ R) as (_ & R2 & _).
  pose proof (run_inv _ _ _ (fresh_inv d) R2) as [_ Dl (kx & ux & _ & Rs & _) _ _].
  pose proof (replies_length _ _ _ _ Rs) as Ls. rewrite length_firstn, Nat.min_l in Ls by exact Dl.
  pose proof Mo as (G & Po & Ob & P). unfold GotInv in G. rewrite (vgroups_nopre _ Pn) in G. rewrite (vdone_nopre _ Pn) in Ob.
  assert (Gok : forall l', Grows (s_said s) l' -> forall i, got_of i (c_got k) <> [] \/ i < c_owner k ->
    exists ws, nth_error l' i = Some ws /\ Forall2 SentAs (firstn (length (got_of i (c_got k))) ws) (got_of i (c_got k)) /\
      (i < c_owner k -> length (got_of i (c_got k)) = length ws)).
  { intros l' Gl i Hi. destruct (G i Hi) as (ws & N & F2 & L0). exists ws. split; [exact (grows_nth _ _ _ _ Gl N)|auto]. }
  pose proof H as H0. revert H0 F R'.
  destruct H as [y E G0|e E Ne|a m0 z b O0 R0 En|m0 z O0 R0|a ws w kk cl O0 L N Rp T0 Cc Cd To Sa Pf|a ws w O0 L N Ls' Rp Sa Sw Pf|q0 r t k0 cl O0 L Mq Dq Pf Ro T0 Ir Cc Cl|v u L O0|G0|G0];
    intros H0 F R';
    try (exact (minv_minvc _ _ (server_step_q c d k s _ R H0 B Fn (fun X => ltac:(cbn in X; lia)) F Mo))).
  - (* W_answer: the connection's own record *)
    assert (Ai : exists m1, a = Idled m1).
    { destruct a as [q1|st m1|m1]; [| |exists m1; reflexivity];
        destruct (asked_has_request c d k s (s_done s) _ R N eq_refl) as (q2 & Q2); rewrite Q2 in Q; discriminate. }
    destruct Ai as (m1 & ->). rewrite Pn in Rp |- *. change (map fst [] ++ ws) with ws in Rp. change (pre_text [] ++ w) with w in Rp.
    destruct Rp as (r & dd & -> & St & Wr).
    assert (Ecl : cl = true) by exact (Cd (jrun_idle_due _ _ _ _ _ R (nth_error_In _ _ N)) (jrun_idle_last _ _ _ _ _ _ R N)).
    subst cl. cbn [map app].
    split; [unfold GotInv, vgroups; cbn [s_said s_pre]; rewrite app_nil_r; exact (Gok _ (grows_snoc _ _))|].
    split; [intros X; destruct (X eq_refl)|]. split; [unfold vdone; cbn; lia|].
    intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A).
    exists cons, (T ++ w). split; [exact E1|]. cbn [s_out s_left]. split.
    * rewrite L, app_nil_r in E2. rewrite E2, app_assoc. reflexivity.
    * apply aheadx1_aheadc. eapply ahead_snoc_idle;
        [exact A|exact Pn|reflexivity|exact O|cbn [s_write]; discriminate|reflexivity|reflexivity|exact Ls
        |cbn [s_log]; apply grows_refl|cbn [s_log]; exact N|exact Q|exact St|exact Wr].
  - (* W_switch: the same record, answered by a switch *)
    assert (Ai : exists m1, a = Idled m1).
    { destruct a as [q1|st m1|m1]; [| |exists m1; reflexivity];
        destruct (asked_has_request c d k s (s_done s) _ R N eq_refl) as (q2 & Q2); rewrite Q2 in Q; discriminate. }
    destruct Ai as (m1 & ->). rewrite Pn in Rp |- *. change (map fst [] ++ ws) with ws in Rp. change (pre_text [] ++ w) with w in Rp.
    destruct Rp as (r & dd & -> & St & Wr). cbn [map app].
    split; [unfold GotInv, vgroups; cbn [s_said s_pre]; rewrite app_nil_r; exact (Gok _ (grows_snoc _ _))|].
    split; [intros X; destruct (X eq_refl)|]. split; [unfold vdone; cbn; lia|].
    intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A).
    exists cons, (T ++ w). split; [exact E1|]. cbn [s_out s_left]. split.
    * rewrite L, app_nil_r in E2. rewrite E2, app_assoc. reflexivity.
    * apply aheadx1_aheadc. eapply ahead_snoc_idle;
        [exact A|exact Pn|reflexivity|exact O|cbn [s_write]; discriminate|reflexivity|reflexivity|exact Ls
        |cbn [s_log]; apply grows_refl|cbn [s_log]; exact N|exact Q|exact St|exact Wr].
Qed.

(** ** HS273d: the attribution a client that obeys [Should] gets

    [MInvC] holds at the start, the client keeps it with no bound
    ([client_step_x1]) and so does the server ([server_step_free]), so it
    holds on every run; [HFMulti.framings_back] carries [HFMulti.Framings]
    back from the state in hand to each earlier one.  Its [HFMulti.GotInv]
    part is already the attribution: the response the client filed at an
    index is one of the group the server decided there
    ([HFDuplex.SentAs]), and [HFClientConn.KInv] gives the request at that
    index. *)
Lemma forall2_in_r {A B : Type} (Pr : A -> B -> Prop) l1 l2 y : Forall2 Pr l1 l2 -> In y l2 -> exists x, In x l1 /\ Pr x y.
Proof.
  induction 1 as [|x y0 l1' l2' Pxy F IH]; [intros []|].
  intros [<-|I0]; [exists x; split; [left; reflexivity|exact Pxy]|].
  destruct (IH I0) as (x0 & I1 & Px). exists x0. split; [right; exact I1|exact Px].
Qed.

Lemma gotinv_strict c d k s : JRun c d jfresh (k, s) -> GotInv k s -> StrictAttrib k s.
Proof.
  intros R G i r' I0.
  destruct (conn_ends _ _ _ _ R) as (R1 & _ & _ & _). pose proof (krun_inv _ _ _ (cfresh_inv c) R1) as KI.
  destruct (ki_owns _ _ KI i r' I0) as ((q & e & x & x' & kk & Q & _) & _).
  pose proof (proj1 (in_got_of _ _ _) I0) as Ig.
  assert (Ne : got_of i (c_got k) <> []) by (destruct (got_of i (c_got k)); [destruct Ig|discriminate]).
  destruct (G i (or_introl Ne)) as (ws & W & F2 & _).
  destruct (forall2_in_r _ _ _ _ F2 Ig) as (r & Ir & V).
  exists q, r. split; [exact Q|]. split; [|exact V]. exists ws. split; [exact W|].
  rewrite <- (firstn_skipn (length (got_of i (c_got k))) ws). apply in_or_app. left. exact Ir.
Qed.

Lemma jrun_minvc c d b : obeys (c_lv c) Should -> JRun c d jfresh b -> Framings (fst b) (snd b) -> MInvC (fst b) (snd b).
Proof.
  intros Ob R. induction R as [|b1 b2 R IH S1]; intros Fr.
  - exact (minvx0_minvc _ _ minvx0_fresh).
  - pose proof (IH (framings_back _ _ _ _ S1 Fr)) as Mi.
    destruct S1 as [k k' s0 Hk Bg Fn|k s0 s0' Hs Bg Fn]; cbn [fst snd] in *.
    + exact (client_step_x1 c d k k' s0 Ob R Hk Fr Mi).
    + exact (server_step_free c d k s0 s0' R Hs Bg Fn Fr Mi).
Qed.

(** **HS273d.**  With no counting condition, and no condition on how the
    connection ends: a client that obeys [Should] never files a response
    against a request the server answered elsewhere. *)
Theorem strict_attrib_should c d k s : obeys (c_lv c) Should -> JRun c d jfresh (k, s) -> Framings k s -> StrictAttrib k s.
Proof. intros Ob R Fr. exact (gotinv_strict c d k s R (proj1 (jrun_minvc c d (k, s) Ob R Fr))). Qed.

Corollary strict_attrib_head_should c d k s : obeys (c_lv c) Should -> JRun c d jfresh (k, s) -> HeadKnown k s -> StrictAttrib k s.
Proof. intros Ob R Hk. exact (strict_attrib_should c d k s Ob R (conn_framings _ _ _ _ R Hk)). Qed.

(** HF-R4: [ExceptionAttrib] names a log record for every response the
    client read, and a response decided early ([HFServerConn.W_early]) can
    be read before its request is recorded, or for one that never will be
    ([HSAttrib.NoPre]).  So the record has to exist: [ReadLogged] is that
    condition and nothing more -- it holds wherever [NoPre] does, and the
    responses it leaves out are the early ones, whose source is a request
    the server began and has not recorded, not the connection's own
    record. *)
Definition ReadLogged (k : cconn) (s : sconn) : Prop :=
  forall i r', RespRead k i r' -> exists a, nth_error (s_log s) i = Some a.

Corollary exception_attrib_should c d k s : obeys (c_lv c) Should -> JRun c d jfresh (k, s) -> HeadKnown k s ->
  (ExceptionAttrib k s <-> ReadLogged k s).
Proof.
  intros Ob R Hk. pose proof (strict_attrib_head_should c d k s Ob R Hk) as St. split.
  - intros H i r' I0. destruct (H i r' I0) as (q & r & a & _ & Ea & _). exists a. exact Ea.
  - intros Lg i r' I0. destruct (St i r' I0) as (q & r & Eq & Dc & Sa). destruct (Lg i r' I0) as (a & Ea).
    destruct (log_bounds _ _ _ _ R) as (_ & Bi & _).
    exists q, r, a. split; [exact Eq|]. split; [exact Ea|]. split; [exact Dc|]. split; [exact Sa|].
    destruct (asked a) eqn:Aa; [left; reflexivity|].
    right. destruct (Bi i a Ea Aa) as ((m & ->) & Hl & Hm). exists m. split; [reflexivity|]. split; [exact Hl|exact Hm].
Qed.

Lemma final_case_c Ch c k s T bb q r' x' ck : nth_error (c_sent k) (c_owner k) = Some q -> PreOk k s ->
  ClientSays (c_role c) (c_end k) (req_method q) (c_in k) (CRead r' x' ck) -> T = c_in k ++ bb -> AheadC Ch k s T -> is_final q r' = true ->
  c_owner k < vdone s /\ exists ws r, nth_error (vgroups s) (c_owner k) = Some ws /\ ws = firstn (length (got_of (c_owner k) (c_got k))) ws ++ [r] /\ SentAs r r' /\
    ((exists u k0, c_in k = u ++ x' /\ RspOctets rstrict (req_method q) u r k0 /\ interim (rsp_status r) = false /\ (rsp_status r = 101 -> offers_upgrade q = true)) \/
     (x' = [] /\ ck = CClose /\ ByClose rstrict (req_method q) (c_in k ++ bb) r)).
Proof.
  intros Q Po Hr ET A Fi. destruct A as [(J & _ & ET0)|(J & q1 & ws & rest & w & dd & kk & gs & Q1 & W & Eq & Nr & Wr & D & L & ET0)].
  { exfalso. destruct (read_open _ _ _ _ _ _ _ _ _ Q Po J Hr ET ET0) as (_ & _ & _ & _ & _ & _ & _ & X & _). congruence. }
  split; [exact J|]. rewrite Q in Q1. injection Q1 as <-. rewrite ET0 in ET.
  inversion Wr as [r u k0 U I0 J0|r u C|r u k0 ws' w' dd' kk' U I0 NC W']; subst.
  - destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U ET Hr) as (V & Z & u' & Ec).
    assert (Eu : u' = w) by (rewrite Ec, Z, <- (app_assoc u') in ET; symmetry; exact (app_inv_tail _ _ _ ET)). subst u'.
    exists ws, r. split; [exact W|]. split; [exact Eq|]. split; [exact (sim_sent _ _ V)|]. left. exists w, kk. auto.
  - destruct (D eq_refl) as [-> Wl]. destruct (wleft_closed _ Wl) as [Eo0 _]. rewrite Eo0 in ET. cbn in ET. rewrite app_nil_r in ET. rewrite ET in C. destruct (cut_read _ _ _ _ _ _ _ _ _ C Hr) as (V & -> & ->).
    exists ws, r. split; [exact W|]. split; [exact Eq|]. split; [exact V|]. right. auto.
  - exfalso. rewrite <- app_assoc in ET. destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U ET Hr) as (V & _ & _).
    rewrite <- (is_final_sim q _ _ V), (interim_not_final q r I0) in Fi. discriminate Fi.
Qed.

Lemma sim_client_step_x c d k k' s : JRun c d jfresh (k, s) -> KStep c k k' -> live k' -> MInvC k s -> SimInv k s -> SimInv k' s.
Proof.
  intros R H Lv (G & Po & Ob & P) Gs. destruct (conn_ends _ _ _ _ R) as (R1 & R2 & _ & (b0 & Eb)). pose proof (krun_inv _ _ _ (cfresh_inv c) R1) as KI.
  destruct (ki_waits _ _ KI) as (done & Wd). pose proof (owner_at _ _ Wd) as Eo. pose proof (ki_owns _ _ KI) as Ow. pose proof (said_done _ _ R2) as Ls.
  assert (Sh : reads k -> exists cons T, c_all k = cons ++ c_in k /\ s_out s ++ s_left s = cons ++ T /\ (AheadC chain_laterX k s T \/ Crossing0 k s T) /\ T = c_in k ++ (b0 ++ s_left s)).
  { intros Rk. destruct (P Rk) as (cons & T & E1 & E2 & A). exists cons, T. do 3 (split; [assumption|]). rewrite Eb, E1, <- !app_assoc in E2. symmetry. exact (app_inv_head _ _ _ E2). }
  assert (Hq : forall q os, c_wait k = q :: os -> nth_error (c_sent k) (c_owner k) = Some q) by (intros q os Wq; rewrite Eo, Wd, Wq, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  unfold SimInv in *.
  destruct H as [y E0 M0|e E0 Ne|q u cl M0 L0 Rq Sa Wc|v u Rd L0|q os r x' ck Rd Wq Hr Fi|q os r x' ck Rd Wq Hr Fi|q os st x' Rd Wq Hr Sk|n Rd Wq Un Nn|M0|].
  - exact Gs.
  - exact Gs.
  - assert (Eo' : c_owner (mkCconn (c_all k) (c_in k) (c_end k) (c_sent k ++ [q]) (c_wait k ++ [q]) (c_got k) (c_out k) u (if says_close (req_fields q) then MQuiet else MSend)) = c_owner k)
      by (unfold c_owner; cbn [c_sent c_wait]; rewrite !length_app; cbn; lia).
    rewrite Eo'. exact Gs.
  - exact Gs.
  - (* a 1xx: the octets it was read off are the server's own *)
    destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq.
    destruct A as [A|Cx]; [|exfalso; exact (crossing_no_read _ _ _ _ (crossing0_crossing _ _ _ Cx) Nq)].
    destruct (Nat.eq_dec (c_owner k) (vdone s)) as [J|J].
    + (* of the group begun early *)
      assert (A1 : length (got_of (c_owner k) (c_got k)) <= length (vopen s) /\ T = pre_text (skipn (length (got_of (c_owner k) (c_got k))) (vopen s))).
      { destruct A as [(_ & L & Et)|(J' & _)]; [auto|lia]. }
      destruct A1 as [Lg ET0]. destruct (read_open _ _ _ _ _ _ _ _ _ Nq Po J Hr ET ET0) as (r0 & t & rest & Sk & Eop & Ed & V & _ & Nc & Ec & ET1).
      assert (Np : s_pre s <> []) by (intros Y; rewrite Eop, Y, skipn_nil in Sk; discriminate Sk).
      assert (Nv : nth_error (vgroups s) (c_owner k) = Some (map fst (vopen s))).
      { unfold vgroups. rewrite Eop. destruct (s_pre s) as [|e l] eqn:Ep; [contradiction|]. rewrite J, Ed, nth_error_app2, Ls, Nat.sub_diag by lia. reflexivity. }
      assert (Ew : map fst (vopen s) = firstn (length (got_of (c_owner k) (c_got k))) (map fst (vopen s)) ++ r0 :: map fst rest).
      { rewrite <- (firstn_skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) at 1. rewrite map_app, Sk, map_firstn. reflexivity. }
      destruct (Po Np) as (q0 & Q0 & W0). rewrite J, Ed, Q0 in Nq. injection Nq as <-.
      assert (Pf : pre_final (s_pre s) = false) by (unfold vopen in Eop; destruct (pre_final (s_pre s)); [symmetry in Eop; contradiction|reflexivity]).
      pose proof (forall_skipn _ (length (got_of (c_owner k) (c_got k))) _ (prewell_open _ _ W0 Pf)) as Fo. rewrite <- Eop, Sk in Fo.
      apply Forall_cons_iff in Fo as [((k0 & U) & _ & _) _]. cbn [fst snd] in U.
      assert (Ea : t ++ x' = c_in k ++ []) by (rewrite app_nil_r; symmetry; exact Ec).
      destruct (front_read (c_role c) (c_end k) (req_method q0) t r0 k0 x' (c_in k) [] r x' ck U Ea Hr) as (V2 & _ & _).
      exact (gir_add rsp_sim _ _ _ _ r0 (map fst rest) r false Gs (fun i x I1 => proj2 (Ow i x I1)) Nv Ew V2 (fun X => ltac:(discriminate X))).
    + assert (Lo : c_owner k < vdone s) by (pose proof (owner_aheadc _ _ _ _ A); lia).
      destruct (read_case_c chain_laterX c k s T _ q r x' ck Nq Lo Hr ET A) as (ws & r0 & t & W & Eq & V & _ & Nc & Ti & _).
      destruct (Ti Fi) as (u & w' & gs & dd & kk & Ec & ET' & Nt & Wr & D & L & k0 & U & I0 & Nc0).
      assert (Ea : u ++ x' = c_in k ++ []) by (rewrite app_nil_r; symmetry; exact Ec).
      destruct (front_read (c_role c) (c_end k) (req_method q) u r0 k0 x' (c_in k) [] r x' ck U Ea Hr) as (V2 & _ & _).
      exact (gir_add rsp_sim _ _ _ ws r0 t r false Gs (fun i x I1 => proj2 (Ow i x I1)) W Eq V2 (fun X => ltac:(discriminate X))).
  - (* the final response: by [HFMulti.final_case], not by how it ended *)
    destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq.
    destruct A as [A|Cx]; [|exfalso; exact (crossing_no_read _ _ _ _ (crossing0_crossing _ _ _ Cx) Nq)].
    destruct (final_case_c chain_laterX c k s T _ q r x' ck Nq Po Hr ET A Fi) as (_ & ws & r0 & W & Eq & V & [(u & k0 & Ec & U & I0 & Up)|(Ex & Eck & C)]).
    + assert (Ea : u ++ x' = c_in k ++ []) by (rewrite app_nil_r; symmetry; exact Ec).
      destruct (front_read (c_role c) (c_end k) (req_method q) u r0 k0 x' (c_in k) [] r x' ck U Ea Hr) as (V2 & _ & _).
      assert (Eo' : c_owner (mkCconn (c_all k) x' (c_end k) (c_sent k) os (c_got k ++ [(c_owner k, r)]) (c_out k) (c_left k)
        (match ck with CKeep => after_final q (c_mode k) | CClose => MClosed | CTunnel => MSwitched end)) = S (c_owner k))
        by (unfold c_owner; cbn [c_sent c_wait]; rewrite Wd, Wq, length_app; cbn; lia).
      rewrite Eo'. exact (gir_add rsp_sim _ _ _ ws r0 [] r true Gs (fun i x I1 => proj2 (Ow i x I1)) W Eq V2 (fun _ => eq_refl)).
    + exfalso. subst ck.
      assert (Ne : c_end k <> EFin) by (destruct Lv as [Op|Ne]; [destruct (Op eq_refl)|cbn [c_end] in Ne; exact Ne]).
      exact (Ne (byclose_read_fin _ _ _ _ _ _ _ _ _ C Hr)).
  - (* a refusal: what the server wrote is never refused *)
    exfalso. destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq. pose proof (refuse_allowed _ _ _ _ Hr) as Ha.
    destruct A as [A|Cx]; [|exfalso; exact (crossing_no_read _ _ _ _ (crossing0_crossing _ _ _ Cx) Nq)].
    destruct A as [(J & Lg & ET0)|(J & q1 & ws & rest & w & dd & kk & gs & Q1 & W & Eq & Nr & Wr & D & L & ET0)].
    + rewrite ET0 in ET. destruct (skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) as [|[r0 t] rest] eqn:Sk0.
      * cbn in ET. symmetry in ET. apply app_eq_nil in ET as [Ec _]. rewrite Ec in Ha. exact (empty_not_refused _ _ Ha).
      * assert (Ne : vopen s <> []) by (intros Y; rewrite Y, skipn_nil in Sk0; discriminate Sk0).
        destruct (pre_final (s_pre s)) eqn:Pr; [unfold vopen in Ne; rewrite Pr in Ne; contradiction|]. rewrite (vopen_open _ Pr) in Sk0, Ne.
        destruct (Po Ne) as (q0 & Q0 & W0). rewrite J, (vdone_open _ Pr), Q0 in Nq. injection Nq as <-.
        pose proof (forall_skipn _ (length (got_of (c_owner k) (c_got k))) _ (prewell_open _ _ W0 Pr)) as Fo. rewrite Sk0 in Fo.
        apply Forall_cons_iff in Fo as [((k0 & U) & _ & _) _]. cbn [fst snd] in U. cbn [pre_text map concat] in ET.
        exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
    + rewrite Nq in Q1. injection Q1 as <-. rewrite ET0 in ET.
      inversion Wr as [r u k0 U I0 J0|r u C|r u k0 ws' w' dd' kk' U I0 NC W']; subst.
      * exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
      * destruct (D eq_refl) as [-> Wl]. destruct (wleft_closed _ Wl) as [Eo0 _]. rewrite Eo0 in ET. cbn in ET. rewrite app_nil_r in ET. rewrite ET in C. exact (no_refuse_close _ _ _ _ _ _ C Hr).
      * rewrite <- !app_assoc in ET. exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
  - assert (Eo' : c_owner (mkCconn (c_all k) [] (c_end k) (c_sent k) [] (c_got k) (c_out k) (c_left k) (c_mode k)) = c_owner k) by (unfold c_owner; cbn [c_sent c_wait]; rewrite Wq; reflexivity).
    rewrite Eo'. exact Gs.
  - exact Gs.
  - (* the client closes its own side: the record it keeps does not move *)
    exact Gs.
Qed.

Corollary sim_client_step c d k k' s : JRun c d jfresh (k, s) -> KStep c k k' -> reads k' -> MInv k s -> SimInv k s -> SimInv k' s.
Proof. intros R H Rd'. exact (sim_client_step_live _ _ _ _ _ R H (reads_live _ Rd')). Qed.


(** ** The semantic layer, with the counting condition gone too

    [HSGot.sim_client_step_live] only ever asked for [HFMulti.MInv]; the
    counting condition entered [HSGot.steady_siminv_live] solely through
    [HFMulti.steady_minv].  With [MInvC] in its place the same induction runs
    on any [HFConn.JRun] of a client that obeys [Should]. *)
Theorem siminv_should c d b : obeys (c_lv c) Should -> JRun c d jfresh b -> Framings (fst b) (snd b) -> live (fst b) ->
  SimInv (fst b) (snd b).
Proof.
  intros Ob R. induction R as [|b1 b2 R IH S1]; intros F Lv.
  - exact (gir_fresh rsp_sim).
  - pose proof (framings_back _ _ _ _ S1 F) as F0. pose proof (jlive_back _ _ _ _ S1 Lv) as Lv0.
    pose proof (IH F0 Lv0) as Gs. pose proof (jrun_minvc c d b1 Ob R F0) as Mi.
    destruct S1 as [k k' s0 Hk Bg Fn|k s0 s0' Hs Bg Fn]; cbn [fst snd] in *.
    + exact (sim_client_step_x c d k k' s0 R Hk Lv Mi Gs).
    + (* with the write side ended no step changes the groups *)
      destruct (s_write s0) eqn:O;
        first [exact (sim_server_step c d k s0 s0' R Hs (minvc_open_minv _ _ Mi O) Gs)
              |unfold SimInv; rewrite (sstep_closed_vgroups _ _ _ Hs ltac:(rewrite O; discriminate)); exact Gs].
Qed.

Theorem sim_attrib_should c d k s : obeys (c_lv c) Should -> JRun c d jfresh (k, s) -> Framings k s -> live k ->
  SimAttrib k s /\ SimExact k s.
Proof.
  intros Ob R F Lv. pose proof (siminv_should c d (k, s) Ob R F Lv) as G. cbn [fst snd] in G. split.
  - intros i r' I0. apply in_got_of in I0. assert (N : got_of i (c_got k) <> []) by (intros E; rewrite E in I0; destruct I0).
    destruct (G i (or_introl N)) as (ws & W & F2 & _). destruct (forall2_right _ _ _ _ F2 I0) as (r & I1 & V).
    exists r. split; [exists ws; split; [exact W|exact (in_firstn _ _ _ I1)]|exact V].
  - intros i L. destruct (G i (or_intror L)) as (ws & W & P & L0).
    exists ws. split; [exact W|]. rewrite (L0 L), firstn_all in P. exact P.
Qed.

Corollary sim_attrib_head_should c d k s : obeys (c_lv c) Should -> JRun c d jfresh (k, s) -> HeadKnown k s -> live k ->
  SimAttrib k s /\ SimExact k s.
Proof. intros Ob R Hk Lv. exact (sim_attrib_should c d k s Ob R (conn_framings _ _ _ _ R Hk) Lv). Qed.

(** ** HS281 (HS-F129): the three attribution propositions, judged together

    One statement over the base conditions this round settled on —
    [JRun], [HeadKnown], and a client that obeys [Should].  [Framings]
    comes from [HSRefuse.conn_framings], so it is not an extra condition.
    [HeadKnown] is kept for a uniform base even where it is not used:
    [strict_attrib_should] above does without it.

    What the four parts say:
    - [StrictAttrib]: every response the client recorded at place [i] is
      (a prefix of) one the server decided at place [i];
    - [ExceptionAttrib]: naming the connection's own records as
      exceptions changes nothing, by [HSAttrib.exception_strict_iff];
    - [RequestAttrib] holds exactly when no record of the client's sits at
      an index whose log entry is the connection's own ([NoIdleRead]) —
      the [StrictAttrib] half of [HSAttrib.request_strict_iff] is now
      discharged, so what is left is only that;
    - on a live client the comparison is by response value, not by octet
      prefix ([SimAttrib], [SimExact]).  *)
Theorem attrib_should_joint c d k s : obeys (c_lv c) Should -> JRun c d jfresh (k, s) -> HeadKnown k s ->
  StrictAttrib k s /\ (ExceptionAttrib k s <-> ReadLogged k s) /\ (RequestAttrib k s <-> NoIdleRead k s /\ ReadLogged k s) /\
  (live k -> SimAttrib k s /\ SimExact k s).
Proof.
  intros Ob R Hk. pose proof (conn_framings _ _ _ _ R Hk) as F.
  pose proof (strict_attrib_should c d k s Ob R F) as St.
  split; [exact St|]. split; [exact (exception_attrib_should c d k s Ob R Hk)|].
  split.
  - split.
    + intros H. split.
      * intros i r' m I0 Em. destruct (H i r' I0) as (_ & _ & a & _ & Ea & Aa & _). rewrite Em in Ea. injection Ea as <-. discriminate Aa.
      * intros i r' I0. destruct (H i r' I0) as (_ & _ & a & _ & Ea & _). exists a. exact Ea.
    + intros (Ni & Lg) i r' I0. destruct (St i r' I0) as (q & r & Eq & Dc & Sa). destruct (Lg i r' I0) as (a & Ea).
      destruct (log_bounds _ _ _ _ R) as (_ & Bi & _).
      exists q, r, a. split; [exact Eq|]. split; [exact Ea|].
      destruct (asked a) eqn:Aa; [split; [reflexivity|]; split; [exact Dc|exact Sa]|].
      exfalso. destruct (Bi i a Ea Aa) as ((m & ->) & _ & _). exact (Ni i r' m I0 Ea).
  - intros Lv. exact (sim_attrib_should c d k s Ob R F Lv).
Qed.

(** ** HS282 (HS-F129): obeying [Should] does not give request-level
       attribution

    The other side of the joint verdict, on its own run.  [HFMultiEx.cl2]
    is a [Should]-level client, and [HFMultiEx.idle_crosses] is a run on
    which it records, at the index of its own first request, the 408 the
    connection decided for itself with no request read at all.  So
    [NoIdleRead] fails there, and with it [RequestAttrib] — while
    [StrictAttrib] and [ExceptionAttrib] both hold on the very same run.

    This is what keeps the third part of [attrib_should_joint] an
    equivalence rather than a theorem: the missing side is not provable,
    and the gap is exactly the connection's own record (HS-O44c). *)
Theorem should_not_request_attrib : exists c d k s m,
  obeys (c_lv c) Should /\ JRun c d jfresh (k, s) /\ Framings k s /\ HeadKnown k s /\
  StrictAttrib k s /\ ExceptionAttrib k s /\
  RespRead k 0 r408 /\ rsp_status r408 = 408 /\ nth_error (s_log s) 0 = Some (Idled m) /\
  nth_error (c_sent k) 0 = Some gq /\ s_all s = [] /\
  ~ NoIdleRead k s /\ ~ RequestAttrib k s.
Proof.
  destruct idle_crosses as (k & s & m & Y & F & Lg & Al & _ & _ & _ & Sn & _ & _ & Cg & _ & S4 & _).
  pose proof (steady_run _ _ _ Y) as R. cbn [fst snd] in R.
  assert (Ob : obeys (c_lv cl2) Should) by exact I.
  assert (Hk : HeadKnown k s).
  { intros [|i] a m0 q N Fa Q Hm; [|rewrite Lg in N; destruct i; discriminate N].
    rewrite Sn in Q. cbn [nth_error] in Q. injection Q as Q. subst q. vm_compute in Hm. discriminate Hm. }
  assert (Rr : RespRead k 0 r408) by (cbv [RespRead]; rewrite Cg; cbn [In]; auto).
  assert (Ni : ~ NoIdleRead k s) by (intros H; exact (H 0 r408 m Rr ltac:(rewrite Lg; reflexivity))).
  pose proof (strict_attrib_should cl2 origin_idle k s Ob R F) as St.
  exists cl2, origin_idle, k, s, m. split; [exact Ob|]. split; [exact R|]. split; [exact F|]. split; [exact Hk|].
  assert (Rl : ReadLogged k s).
  { intros i r' I0. unfold RespRead in I0. rewrite Cg in I0. destruct I0 as [E|[]]. injection E as <- _. exists (Idled m). rewrite Lg. reflexivity. }
  split; [exact St|]. split; [exact (proj2 (exception_attrib_should cl2 origin_idle k s Ob R Hk) Rl)|].
  split; [exact Rr|]. split; [exact S4|]. split; [rewrite Lg; reflexivity|].
  split; [rewrite Sn; reflexivity|]. split; [exact Al|]. split; [exact Ni|].
  intros H. apply Ni. intros i r' m0 I0 Em. destruct (H i r' I0) as (_ & _ & a & _ & Ea & Aa & _). rewrite Em in Ea. injection Ea as <-. discriminate Aa.
Qed.

(** ** HS291 (HS-F130, HS-O38, HS-O39a, HS-O39b): [HeadKnown] cannot go

    [strict_attrib_should] above needs [HFMulti.Framings], and the only
    way to it is [HSRefuse.conn_framings], from [HeadKnown].  So the
    question HS276 left is whether a client that obeys [Should] gets
    attribution without [HeadKnown].  It does not, and this is the run
    that says so.

    [HSAnswer.framings_can_fail] had the shape of the failure as a
    **state**: a log entry framed by a method that is not the client's,
    at an index where the client's own request is a HEAD.  Whether a run
    reaches it was HS-O38, HS-O39a and HS-O39b.  It does, and nothing in
    the client gives way:

    - the client registers a HEAD and then pipelines a GET, writes the
      HEAD out in full, and reads every octet that comes.  It discards
      nothing ([K_extra] is never used), skips nothing, and its level is
      [Should];
    - the server's level is [Should] too.  What it uses is its own limit
      on the request-target (RFC 9112 §3: a server that will not parse a
      longer target MUST answer 414), met when two octets of the request
      line are in.  At that point no request-line has come, so its
      refusal is framed as [HFDuplex.AnswersFor] allows: for a method
      that is not HEAD ([answers_pre2]).  It keeps reading ([E_waits]:
      the message may yet be passed over), so it is not due to close and
      its 414 need not say "close";
    - that 414 carries content, and the content is a complete response
      text ([smug_t], the 200 of [head_known_not_attrib]).  A 414 with
      content is a legal write for a GET-framed group ([r414body_wrote]).

    The client then reads the 414 as the answer to its HEAD, and a
    response to HEAD has no content whatever the Content-Length says
    (RFC 9112 §6.3 item 1, [Response.no_body]), so it stops after the
    head and the content stays in its input.  That content is the next
    response it reads, and it files it under its GET.  The server decided
    one group; the client filed two.

    So HS291 is **NO**: [HeadKnown] is not removable, and [Framings] is
    not free in the [Should] domain.  This is the HEAD desync, in the
    model, with no step of the client's to blame. *)
Definition cl_should : ccfg := mkCcfg RoleUA true Should.
Definition head_q : request := q_of (B "HEAD").
Definition head_u : bytes := ser head_q.
Definition pre2 : bytes := firstn 2 head_u.
Definition pre_rest : bytes := skipn 2 head_u.
Definition as_get : bytes := B "GET".
Definition lim_pre2 : limits := fun st u => st = 414 /\ u = pre2.
Definition srv_lim : scfg := mkScfg false true lim_pre2 Should (fun _ => True).
Definition r414body : response := mkResponse (1, 1) 414 [] [(s_Content_Length, dec (length smug_t))] smug_t [].
Definition t414body : bytes := rser r414body.
Definition head414 : bytes := firstn (length t414body - length smug_t) t414body.
Definition r414head : response := mkResponse (1, 1) 414 [] [(s_Content_Length, dec (length smug_t))] [] [].

(** The content of that 414 is exactly the text of a 200. *)
Lemma split414 : t414body = head414 ++ smug_t.
Proof. vm_compute. reflexivity. Qed.

Lemma r414body_ok : rser_ok as_get r414body = true /\ tunnel as_get 414 = false.
Proof. vm_compute. split; reflexivity. Qed.

(** A 414 with content, framed for a GET, and it does not say "close": the
    connection goes on, which is what lets the client read again. *)
Lemma r414body_wrote : Wrote as_get false [r414body] t414body false CKeep.
Proof.
  destruct r414body_ok as [Ok Tn]. pose proof (octets_of as_get r414body Ok) as U.
  cbn [rsp_status r414body] in U. rewrite Tn in U.
  assert (Pz : persistent 1 (rsp_fields r414body) = true) by (vm_compute; reflexivity).
  rewrite Pz in U.
  apply (W_final as_get false r414body t414body CKeep U ltac:(vm_compute; reflexivity) ltac:(discriminate)).
Qed.

(** Two octets of a request line are no request line, in any profile. *)
Lemma no_start_pre2 p rl x1 : ~ ReqStart p pre2 rl x1.
Proof.
  intros R. destruct (head_pre_complete p _ _ _ R (S (length pre2)) ltac:(cbn; lia)) as (f & E & _).
  destruct p; vm_compute in E; discriminate E.
Qed.

Lemma answers_pre2 : AnswersFor pre2 as_get.
Proof.
  split.
  - intros m' t' v' x1 R. destruct (no_start_pre2 lenient_req _ _ R).
  - intros _. left. split; vm_compute; discriminate.
Qed.

Lemma not_only400_pre2 : ~ Only400 pre2.
Proof.
  intros [(m & t & minor & fs & x1 & H & _)|((m & t & minor & fs & x1 & H) & _)];
    destruct (Head_start _ _ _ _ _ H) as (x2 & S0); exact (no_start_pre2 _ _ _ S0).
Qed.

(** The server's own limit, met at those two octets (RFC 9112 §3: which
    targets it will parse is its choice, so [Spec.Allowed] cannot rule the
    input out for a 414). *)
Lemma refusal_pre2 : Refusal lim_pre2 Should pre2 414.
Proof.
  split; [|split; [|split; [|split]]].
  - cbv [Allowed]. right. right. right. right. right. right. right. right. left. reflexivity.
  - intros _. exists pre2, []. split; [symmetry; apply app_nil_r|].
    split; [split; reflexivity|exact not_only400_pre2].
  - intros O. destruct (not_only400_pre2 O).
  - intros E. discriminate E.
  - intros _ x' E. vm_compute in E. discriminate E.
Qed.

Lemma may_refuse_pre2 : MayRefuse srv_lim EOpen pre2 414 as_get.
Proof.
  split; [|split; [|split]].
  - apply SS_refuse. exact refusal_pre2.
  - exact answers_pre2.
  - intros E. discriminate E.
  - split; [vm_compute; discriminate|intros _; vm_compute; discriminate].
Qed.

Lemma head_u_split : head_u = pre2 ++ pre_rest.
Proof. unfold pre2, pre_rest. rewrite firstn_skipn. reflexivity. Qed.

Lemma head_u_octets : ReqOctets strict head_u head_q false.
Proof. split; [vm_compute; discriminate|]. intros z. exact (ser_roundtrip head_q z ltac:(vm_compute; reflexivity)). Qed.

Lemma passed_head_u : Passed head_u [].
Proof.
  pose proof (proj2 (octets_strict lenient_req _ _ _ head_u_octets) []) as R.
  rewrite app_nil_r in R. exact (req_passed _ _ _ R).
Qed.

Lemma not_passed_pre2 r' : ~ Passed pre2 r'.
Proof.
  intros (m & t & minor & fs & x1 & b & tr & H & _).
  destruct (Head_start _ _ _ _ _ H) as (x2 & S0). exact (no_start_pre2 _ _ _ S0).
Qed.

(** It has not passed the refused request and cannot yet, but more octets
    would: so it drains rather than closes ([HFSeq.Drain]), and the entry
    is [E_waits] -- not due, so no "close" is forced on the 414. *)
Lemma then_drain_pre2 : ServerThen Should pre2 (SRefuse (Some 414)) Drain.
Proof. apply (ST_drain Should pre2 414 pre_rest []); [exact not_passed_pre2|rewrite <- head_u_split; exact passed_head_u]. Qed.

Lemma ends_pre2 : Ends srv_lim EOpen pre2 (Refused 414 as_get) Passing false.
Proof. apply E_waits; [exact may_refuse_pre2|exact then_drain_pre2]. Qed.

Definition dk1 : cconn := mkCconn [] [] EOpen [head_q] [head_q] [] [] head_u MSend.
Definition dk2 : cconn := mkCconn [] [] EOpen [head_q] [head_q] [] head_u [] MSend.
Definition dk3 : cconn := mkCconn [] [] EOpen [head_q; gq] [head_q; gq] [] head_u gu MSend.
Definition dk4 : cconn := mkCconn t414body t414body EOpen [head_q; gq] [head_q; gq] [] head_u gu MSend.
Definition dk5 : cconn := mkCconn t414body smug_t EOpen [head_q; gq] [gq] [(0, r414head)] head_u gu MSend.
Definition dk6 : cconn := mkCconn t414body [] EOpen [head_q; gq] [] [(0, r414head); (1, smug_r)] head_u gu MSend.
Definition ds1 : sconn := mkSconn pre2 pre2 EOpen [] Reading false 0 [] [] [] WOpen [].
Definition ds2 : sconn := mkSconn pre2 pre2 EOpen [Refused 414 as_get] Passing false 0 [] [] [] WOpen [].
Definition ds3 : sconn := mkSconn pre2 pre2 EOpen [Refused 414 as_get] Passing false 1 [[r414body]] [] t414body WOpen [].
Definition ds4 : sconn := mkSconn pre2 pre2 EOpen [Refused 414 as_get] Passing false 1 [[r414body]] t414body [] WOpen [].

(** Ten steps, each a [HFConn.JStep]: the client's three (register the
    HEAD, write it, pipeline the GET), the server's four (two octets in,
    the refusal, the group, the write), the client's three (the octets in,
    the 414 read as the HEAD's answer, and its content read as the GET's).
    The state after the ninth is [(dk5, ds4)] (HS-F323). *)
Lemma head_desync_run : JRun cl_should srv_lim jfresh (dk6, ds4).
Proof.
  assert (V : ReqOctets strict gu gq false) by
    (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (Bp : Begins pre2 head_u) by (exists pre_rest; exact head_u_split).
  assert (J1 : JRun cl_should srv_lim jfresh (dk1, sfresh)).
  { eapply JR_step; [apply JR_here|]. apply (J_client cl_should srv_lim cfresh dk1 sfresh).
    - exact (K_start cl_should cfresh head_q head_u false eq_refl eq_refl eq_refl head_u_octets ltac:(discriminate) ltac:(reflexivity)).
    - exists []. reflexivity.
    - apply fin_same. }
  assert (J2 : JRun cl_should srv_lim jfresh (dk2, sfresh)).
  { eapply JR_step; [exact J1|]. apply (J_client cl_should srv_lim dk1 dk2 sfresh).
    - exact (K_write cl_should dk1 head_u [] (or_introl eq_refl) (eq_sym (app_nil_r _))).
    - exists []. reflexivity.
    - apply fin_same. }
  assert (J3 : JRun cl_should srv_lim jfresh (dk3, sfresh)).
  { eapply JR_step; [exact J2|]. apply (J_client cl_should srv_lim dk2 dk3 sfresh).
    - exact (K_start cl_should dk2 gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(discriminate)).
    - exists []. reflexivity.
    - apply fin_same. }
  assert (J4 : JRun cl_should srv_lim jfresh (dk3, ds1)).
  { eapply JR_step; [exact J3|]. apply (J_server cl_should srv_lim dk3 sfresh ds1).
    - exact (W_arrive srv_lim sfresh pre2 eq_refl ltac:(discriminate)).
    - exact Bp.
    - apply fin_same. }
  assert (J5 : JRun cl_should srv_lim jfresh (dk3, ds2)).
  { eapply JR_step; [exact J4|]. apply (J_server cl_should srv_lim dk3 ds1 ds2).
    - refine (W_take srv_lim ds1 (Refused 414 as_get) Passing pre2 false eq_refl _ ends_pre2).
      apply (R1_refuse false lim_pre2 Should 414 as_get Passing pre2 pre2); [|left; split; [reflexivity|left; reflexivity]].
      exists pre2, [], EOpen. split; [symmetry; apply app_nil_r|].
      split; [split; [vm_compute; discriminate|intros _; vm_compute; discriminate]|].
      apply SS_refuse. exact refusal_pre2.
    - exact Bp.
    - apply fin_same. }
  assert (J6 : JRun cl_should srv_lim jfresh (dk3, ds3)).
  { eapply JR_step; [exact J5|]. apply (J_server cl_should srv_lim dk3 ds2 ds3).
    - refine (W_answer srv_lim ds2 (Refused 414 as_get) [r414body] t414body CKeep false eq_refl eq_refl eq_refl _ _ _ _ _ _ _).
      + exists r414body, false. split; [reflexivity|]. split; [reflexivity|exact r414body_wrote].
      + discriminate.
      + intros E. discriminate E.
      + intros E. discriminate E.
      + intros _ E. discriminate E.
      + intros E. discriminate E.
      + intros E. discriminate E.
    - exact Bp.
    - apply fin_same. }
  assert (J7 : JRun cl_should srv_lim jfresh (dk3, ds4)).
  { eapply JR_step; [exact J6|]. apply (J_server cl_should srv_lim dk3 ds3 ds4).
    - exact (W_write srv_lim ds3 t414body [] (eq_sym (app_nil_r _)) (or_introl eq_refl)).
    - exact Bp.
    - apply fin_same. }
  assert (J8 : JRun cl_should srv_lim jfresh (dk4, ds4)).
  { eapply JR_step; [exact J7|]. apply (J_client cl_should srv_lim dk3 dk4 ds4).
    - exact (K_arrive cl_should dk3 t414body eq_refl ltac:(discriminate)).
    - exists []. rewrite app_nil_r. reflexivity.
    - apply fin_same. }
  assert (Cs1 : ClientSays (c_role cl_should) (c_end dk4) (req_method head_q) (c_in dk4) (CRead r414head smug_t CKeep)).
  { cbn [c_role c_end c_in cl_should dk4]. apply CS_read. apply (resp_exec_sound rlenient false 200). vm_compute. reflexivity. }
  assert (J9 : JRun cl_should srv_lim jfresh (dk5, ds4)).
  { eapply JR_step; [exact J8|]. apply (J_client cl_should srv_lim dk4 dk5 ds4).
    - exact (K_final cl_should dk4 head_q [gq] r414head smug_t CKeep ltac:(left; reflexivity) eq_refl Cs1 ltac:(vm_compute; reflexivity)).
    - exists []. rewrite app_nil_r. reflexivity.
    - apply fin_same. }
  assert (Cs2 : ClientSays (c_role cl_should) (c_end dk5) (req_method gq) (c_in dk5) (CRead smug_r [] CKeep)).
  { cbn [c_role c_end c_in cl_should dk5]. apply CS_read. apply (resp_exec_sound rlenient false 200). vm_compute. reflexivity. }
  eapply JR_step; [exact J9|]. apply (J_client cl_should srv_lim dk5 dk6 ds4).
  - exact (K_final cl_should dk5 gq [] smug_r [] CKeep ltac:(left; reflexivity) eq_refl Cs2 ltac:(vm_compute; reflexivity)).
  - exists []. rewrite app_nil_r. reflexivity.
  - apply fin_same.
Qed.

(** The run, with what fails on it.  The server decided one group and the
    client filed two, so every attribution proposition fails at index 1 --
    including [HSAnswer.RespAttrib], the weakest. *)
Theorem should_head_desync : exists c d k s,
  obeys (c_lv c) Should /\ obeys (k_lv d) Should /\ JRun c d jfresh (k, s) /\ live k /\ c_end k <> EFin /\
  nth_error (c_sent k) 0 = Some head_q /\ req_method head_q = s_HEAD /\ length (c_sent k) = 2 /\
  c_out k = head_u /\ c_left k = gu /\ s_all s = pre2 /\
  nth_error (s_log s) 0 = Some (Refused 414 as_get) /\ framed (Refused 414 as_get) = Some as_get /\ as_get <> s_HEAD /\
  length (s_log s) = 1 /\ length (s_said s) = 1 /\ NoPre s /\
  RespRead k 1 smug_r /\ rsp_status smug_r = 200 /\ nth_error (vgroups s) 1 = None /\
  ~ ChainSmuggling (conn_obs k s) 0 /\
  ~ Framings k s /\ ~ HeadKnown k s /\ ~ StrictAttrib k s /\ ~ SimAttrib k s /\ ~ RespAttrib k s /\
  ~ ExceptionAttrib k s /\ ~ RequestAttrib k s.
Proof.
  pose proof head_desync_run as J.
  assert (Rr : RespRead dk6 1 smug_r) by (cbn [RespRead c_got dk6 In]; tauto).
  assert (Nd : forall r, ~ RespDecided ds4 1 r).
  { intros r (ws & N & _). vm_compute in N. discriminate N. }
  assert (NRA : ~ RespAttrib dk6 ds4) by (intros H; destruct (H 1 smug_r Rr) as (r & D & _); exact (Nd r D)).
  assert (NSA : ~ SimAttrib dk6 ds4) by (intros H; destruct (H 1 smug_r Rr) as (r & D & _); exact (Nd r D)).
  assert (NSt : ~ StrictAttrib dk6 ds4) by (intros H; destruct (H 1 smug_r Rr) as (q & r & _ & D & _); exact (Nd r D)).
  exists cl_should, srv_lim, dk6, ds4.
  split; [exact I|]. split; [exact I|]. split; [exact J|]. split; [right; discriminate|].
  split; [discriminate|].
  split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; discriminate|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact Rr|]. split; [reflexivity|]. split; [vm_compute; reflexivity|].
  split; [exact (hs_conn_no _ _ _ _ J)|].
  split.
  { intros F. pose proof (F 0 (Refused 414 as_get) as_get head_q eq_refl eq_refl eq_refl) as E. vm_compute in E. discriminate E. }
  split.
  { intros H. pose proof (H 0 (Refused 414 as_get) as_get head_q eq_refl eq_refl eq_refl ltac:(vm_compute; reflexivity)) as E.
    vm_compute in E. discriminate E. }
  split; [exact NSt|]. split; [exact NSA|]. split; [exact NRA|].
  split; [intros H; exact (NSt (proj1 (exception_strict_iff _ _ _ _ J eq_refl) H))|].
  intros H. exact (NSt (proj1 (proj1 (request_strict_iff _ _ _ _ J eq_refl) H))).
Qed.

(** HS291, as a two-valued answer: [HeadKnown] is not removable from
    [strict_attrib_head_should], and [Framings] is not free in the
    [Should] domain.  This closes HS-O38 (a reachable run on which
    [Framings] fails) and HS-O43 (a blind HEAD refusal is reachable at
    the connection layer).  [HSAnswer.framings_can_fail] states the same
    failure with a 400 refusal, and that state is not shown reachable
    here: this run refuses with 414. *)
Corollary strict_attrib_needs_head : ~ (forall c d k s, obeys (c_lv c) Should -> JRun c d jfresh (k, s) -> StrictAttrib k s).
Proof.
  intros H. destruct should_head_desync as (c & d & k & s & Ob & _ & J & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & NSt & _ & _ & _ & _).
  exact (NSt (H c d k s Ob J)).
Qed.

Corollary framings_not_free : ~ (forall c d k s, obeys (c_lv c) Should -> JRun c d jfresh (k, s) -> Framings k s).
Proof.
  intros H. destruct should_head_desync as (c & d & k & s & Ob & _ & J & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & NF & _ & _ & _ & _ & _ & _).
  exact (NF (H c d k s Ob J)).
Qed.

(** ** HS292 (HS-F128): the condition is one step, not the whole level

    [strict_attrib_should] asks the client to obey [Should], but the proof
    uses that at exactly one place: the [K_extra] branch, where it rules
    out [HFAssoc.U_adrift] and so says the input thrown away was blank
    ([unowned_blank_nil]).  Nothing else in the induction looks at
    [c_lv c].

    So the sufficient condition can be put on the step instead of on the
    configuration.  [Drifts] is the footprint of that step: the client's
    wait queue is empty, its input is not blank, and the next state is
    this one with the input dropped.  No other [KStep] constructor has
    that footprint ([should_no_drift] checks all ten), so forbidding it
    forbids exactly the drift.

    [JRunD] is a run that never drifts.  It is weaker than obeying
    [Should]: [should_jrund] turns every run of a [Should] client into
    one, and [nodrift_not_should] is a run of a client at the [Must]
    level -- one that [strict_attrib_should] says nothing about -- on
    which attribution holds by [strict_attrib_nodrift]. *)
Lemma should_level lv : obeys lv Should -> lv = Should.
Proof. destruct lv; cbn; [contradiction|contradiction|reflexivity]. Qed.

Definition Drifts (k k' : cconn) : Prop :=
  c_wait k = [] /\ blank (c_in k) = false /\
  k' = mkCconn (c_all k) [] (c_end k) (c_sent k) [] (c_got k) (c_out k) (c_left k) (c_mode k).

Inductive JRunD (c : ccfg) (d : scfg) (a : cconn * sconn) : cconn * sconn -> Prop :=
| JD_here : JRunD c d a a
| JD_step b b' : JRunD c d a b -> JStep c d b b' -> ~ Drifts (fst b) (fst b') -> JRunD c d a b'.

Lemma jrund_jrun c d a b : JRunD c d a b -> JRun c d a b.
Proof. induction 1 as [|b b' _ IH S _]; [apply JR_here|exact (JR_step _ _ _ _ _ IH S)]. Qed.

(** The ten constructors: only [K_extra] can drift, and a client that
    obeys [Should] cannot take that step on input that is not blank. *)
Lemma should_no_drift c d b b' : obeys (c_lv c) Should -> JStep c d b b' -> ~ Drifts (fst b) (fst b').
Proof.
  intros Ob S (Wq & Bl & Ek). destruct S as [k k' s H _ _|k s s' _ _ _]; cbn [fst] in *.
  - destruct H as [y E0 M0|e E0 Ne|q u cl M0 L0 E0 Rq Sa Wc|v u Rd L0|q os r x' ck Rd Wq' Hr Fi|q os r x' ck Rd Wq' Hr Fi|q os st x' Rd Wq' Hr Sk|n Rd Wq' Un Nn|M0|].
    + pose proof (f_equal c_in Ek) as E. cbn in E. apply app_eq_nil in E as [E _]. rewrite E in Bl. discriminate Bl.
    + pose proof (f_equal c_in Ek) as E. cbn in E. rewrite E in Bl. discriminate Bl.
    + pose proof (f_equal c_in Ek) as E. cbn in E. rewrite E in Bl. discriminate Bl.
    + pose proof (f_equal c_in Ek) as E. cbn in E. rewrite E in Bl. discriminate Bl.
    + rewrite Wq in Wq'. discriminate Wq'.
    + rewrite Wq in Wq'. discriminate Wq'.
    + rewrite Wq in Wq'. discriminate Wq'.
    + rewrite (should_level _ Ob) in Un. exact (Nn (unowned_should _ _ Bl Un)).
    + pose proof (f_equal c_in Ek) as E. cbn in E. rewrite E in Bl. discriminate Bl.
    + pose proof (f_equal c_in Ek) as E. cbn in E. rewrite E in Bl. discriminate Bl.
  - pose proof (f_equal c_in Ek) as E. cbn in E. rewrite E in Bl. discriminate Bl.
Qed.

Lemma should_jrund c d a b : obeys (c_lv c) Should -> JRun c d a b -> JRunD c d a b.
Proof.
  intros Ob. induction 1 as [|b b' _ IH S]; [apply JD_here|].
  exact (JD_step _ _ _ _ _ IH S (should_no_drift c d b b' Ob S)).
Qed.


(** The same induction, with the step condition in place of the level. *)
Lemma client_step_nodrift c d k k' s : ~ Drifts k k' -> JRun c d jfresh (k, s) -> KStep c k k' -> Framings k' s ->
  MInvC k s -> MInvC k' s.
Proof.
  intros Nd R H Fr [G [Po [Ob P]]]. destruct (conn_ends _ _ _ _ R) as (R1 & _ & _ & (b0 & Eb)). pose proof (krun_inv _ _ _ (cfresh_inv c) R1) as KI.
  destruct (ki_waits _ _ KI) as (done & Wd). pose proof (owner_at _ _ Wd) as Eo. pose proof (ki_owns _ _ KI) as Ow.
  assert (Sh : reads k -> exists cons T, c_all k = cons ++ c_in k /\ s_out s ++ s_left s = cons ++ T /\ (AheadC chain_laterX k s T \/ Crossing0 k s T) /\ T = c_in k ++ (b0 ++ s_left s)).
  { intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A). exists cons, T. do 3 (split; [assumption|]). rewrite Eb, E1, <- !app_assoc in E2. symmetry. exact (app_inv_head _ _ _ E2). }
  assert (Hq : forall q os, c_wait k = q :: os -> nth_error (c_sent k) (c_owner k) = Some q) by (intros q os Wq; rewrite Eo, Wd, Wq, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  destruct H as [y E0 M0|e E0 Ne|q u cl M0 L0 Rq Sa Wc|v u Rd L0|q os r x' ck Rd Wq Hr Fi|q os r x' ck Rd Wq Hr Fi|q os st x' Rd Wq Hr Sk|n Rd Wq Un Nn|M0|].
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A). exists cons, T. cbn [c_all c_in]. rewrite E1, <- app_assoc. auto.
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros Rd. exact (P Rd).
  - assert (Eo' : c_owner (mkCconn (c_all k) (c_in k) (c_end k) (c_sent k ++ [q]) (c_wait k ++ [q]) (c_got k) (c_out k) u (if says_close (req_fields q) then MQuiet else MSend)) = c_owner k)
      by (unfold c_owner; cbn [c_sent c_wait]; rewrite !length_app; cbn; lia).
    split; [unfold GotInv; rewrite Eo'; exact G|]. split; [intros Np; destruct (Po Np) as (q0 & Q0 & W0); exists q0; cbn [c_sent]; split; [exact (grows_nth _ _ _ _ (grows_snoc _ _) Q0)|exact W0]|].
    split; [rewrite Eo'; exact Ob|]. intros _. destruct (P (or_introl M0)) as (cons & T & E1 & E2 & A). exists cons, T. split; [exact E1|]. split; [exact E2|].
    destruct A as [A|C]; [left; exact (aheadc_client_fill _ _ _ _ Eo' eq_refl (grows_snoc _ _) Fr A)|].
    (* the crossing closes: the request just registered sits at that index *)
    left. pose proof (proj1 C) as N0.
    assert (Eq0 : c_owner k = length (c_sent k)).
    { pose proof (proj1 (nth_error_None _ _) N0) as L1. rewrite Wd, length_app in L1. rewrite Eo in L1.
      rewrite Eo, Wd, length_app. lia. }
    apply ahead_aheadcX. refine (crossing0_ahead k _ s T q Fr C Eo' eq_refl _).
    cbn [c_sent]. rewrite Eq0, nth_error_app2, Nat.sub_diag by lia. reflexivity.
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros _. exact (P Rd).
  - (* a 1xx *)
    destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq.
    destruct A as [A|C]; [|exfalso; exact (crossing_no_read _ _ _ _ (crossing0_crossing _ _ _ C) Nq)].
    assert (Eg : c_owner (mkCconn (c_all k) x' (c_end k) (c_sent k) (c_wait k) (c_got k ++ [(c_owner k, r)]) (c_out k) (c_left k) (if says_close (rsp_fields r) then MClosed else c_mode k)) = c_owner k) by reflexivity.
    destruct (Nat.eq_dec (c_owner k) (vdone s)) as [J|J].
    + (* of the group begun early *)
      assert (A1 : length (got_of (c_owner k) (c_got k)) <= length (vopen s) /\ T = pre_text (skipn (length (got_of (c_owner k) (c_got k))) (vopen s))).
      { destruct A as [(_ & L & Et)|(J' & _)]; [auto|lia]. }
      destruct A1 as [Lg ET0]. destruct (read_open _ _ _ _ _ _ _ _ _ Nq Po J Hr ET ET0) as (r0 & t & rest & Sk & Eop & Ed & V & _ & Nc & Ec & ET1).
      assert (Nv : nth_error (vgroups s) (c_owner k) = Some (map fst (vopen s))).
      { pose proof (run_inv _ _ _ (fresh_inv d) (proj1 (proj2 (conn_ends _ _ _ _ R)))) as [_ Dl (kx & ux & _ & Rs & _) _ _]. pose proof (replies_length _ _ _ _ Rs) as Ls.
        rewrite length_firstn, Nat.min_l in Ls by exact Dl. unfold vgroups. rewrite Eop. destruct (s_pre s) as [|e l] eqn:Ep; [rewrite Eop, skipn_nil in Sk; discriminate Sk|].
        rewrite J, Ed, nth_error_app2, Ls, Nat.sub_diag by lia. reflexivity. }
      assert (Ew : map fst (vopen s) = firstn (length (got_of (c_owner k) (c_got k))) (map fst (vopen s)) ++ r0 :: map fst rest).
      { rewrite <- (firstn_skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) at 1. rewrite map_app, Sk, map_firstn. reflexivity. }
      split; [unfold GotInv; rewrite Eg; exact (got_add _ _ _ _ r0 (map fst rest) r false G (fun i x I0 => proj2 (Ow i x I0)) Nv Ew V (fun X => ltac:(discriminate X)))|].
      split; [exact Po|]. split; [rewrite Eg; exact Ob|].
      intros _. exists (cons ++ t), (pre_text rest). cbn [c_all c_in]. split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET1, app_assoc; reflexivity|].
      left. left. rewrite Eg. split; [exact J|]. cbn [c_got]. rewrite got_of_snoc, Nat.eqb_refl, length_app. cbn [length].
      assert (Ls' : skipn (length (got_of (c_owner k) (c_got k)) + 1) (vopen s) = rest).
      { rewrite Nat.add_1_r. rewrite <- (firstn_skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) at 1. rewrite Sk, skipn_app, length_firstn, Nat.min_l by exact Lg.
        replace (S (length (got_of (c_owner k) (c_got k))) - length (got_of (c_owner k) (c_got k))) with 1 by lia. rewrite skipn_all2 by (rewrite length_firstn; lia). reflexivity. }
      rewrite Ls'. split; [|reflexivity]. assert (X : length (skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) = length ((r0, t) :: rest)) by (rewrite Sk; reflexivity).
      rewrite length_skipn in X. cbn in X. lia.
    + assert (Lo : c_owner k < vdone s) by lia.
      destruct (read_case_c chain_laterX c k s T _ q r x' ck Nq Lo Hr ET A) as (ws & r0 & t & W & Eq & V & _ & Nc & Ti & _).
      pose proof (Forall2_length (gi_prefix _ _ _ _ G W)) as L0. rewrite length_firstn in L0.
      split.
      * unfold GotInv. rewrite Eg. exact (got_add _ _ _ ws r0 t r false G (fun i x I0 => proj2 (Ow i x I0)) W Eq V (fun X => ltac:(discriminate X))).
      * split; [exact Po|]. split; [rewrite Eg; exact Ob|]. intros _. destruct (Ti Fi) as (u & w' & gs & dd & kk & Ec & ET' & Nt & Wr & D & L & _). exists (cons ++ u), (w' ++ concat gs ++ pre_text (vopen s)). cbn [c_all c_in].
        split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET', app_assoc; reflexivity|].
        left. right. rewrite Eg. split; [exact Lo|]. exists q, ws, t, w', dd, kk, gs. split; [exact Nq|]. split; [exact W|].
        split; [|split; [exact Nt|split; [exact Wr|split; [exact D|split; [exact L|reflexivity]]]]].
        cbn [c_got]. rewrite got_of_snoc, Nat.eqb_refl, length_app. cbn [length]. replace (length (got_of (c_owner k) (c_got k)) + 1) with (S (length (got_of (c_owner k) (c_got k)))) by lia.
        assert (L1 : length (firstn (length (got_of (c_owner k) (c_got k))) ws) = length (got_of (c_owner k) (c_got k))).
        { rewrite length_firstn. apply Nat.min_l. pose proof (f_equal (@length _) Eq) as X. rewrite length_app in X. cbn in X. lia. }
        rewrite (firstn_next _ _ _ _ L1 Eq), <- app_assoc. exact Eq.
  - (* the final response *)
    destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq.
    destruct A as [A|C]; [|exfalso; exact (crossing_no_read _ _ _ _ (crossing0_crossing _ _ _ C) Nq)].
    destruct (Nat.eq_dec (c_owner k) (vdone s)) as [J|J].
    { exfalso. assert (A1 : T = pre_text (skipn (length (got_of (c_owner k) (c_got k))) (vopen s))) by (destruct A as [(_ & _ & Et)|(J' & _)]; [exact Et|lia]).
      destruct (read_open _ _ _ _ _ _ _ _ _ Nq Po J Hr ET A1) as (_ & _ & _ & _ & _ & _ & _ & X & _). congruence. }
    assert (Lo : c_owner k < vdone s) by (pose proof (owner_aheadc _ _ _ _ A); lia).
    destruct (read_case_c chain_laterX c k s T _ q r x' ck Nq Lo Hr ET A) as (ws & r0 & t & W & Eq & V & Tf & _ & _ & Tk).
    assert (Eo' : c_owner (mkCconn (c_all k) x' (c_end k) (c_sent k) os (c_got k ++ [(c_owner k, r)]) (c_out k) (c_left k)
      (match ck with CKeep => after_final q (c_mode k) | CClose => MClosed | CTunnel => MSwitched end)) = S (c_owner k))
      by (unfold c_owner; cbn [c_sent c_wait]; rewrite Wd, Wq, length_app; cbn; lia).
    split; [unfold GotInv; rewrite Eo'; exact (got_add _ _ _ ws r0 t r true G (fun i x I0 => proj2 (Ow i x I0)) W Eq V (fun _ => Tf Fi))|].
    split; [exact Po|]. split; [rewrite Eo'; lia|].
    intros Rd'. destruct ck; [|destruct Rd' as [X|X]; discriminate X|destruct Rd' as [X|X]; discriminate X].
    destruct (Tk Fi eq_refl) as (u & gs & Ec & ET' & L & _). cbn [c_all c_in].
    assert (Z : got_of (S (c_owner k)) (c_got k ++ [(c_owner k, r)]) = []).
    { apply got_of_none. intros i x I0. apply in_app_or in I0 as [I0|[I0|[]]]; [pose proof (proj2 (Ow _ _ I0)); lia|injection I0 as <- _; lia]. }
    inversion L as [i n Ei|i n q1 ws1 w1 dd1 kk1 gs1 Q1 W1 Wr1 D1 L1|i n m1 ws1 r1 w1 dd1 kk1 Q1 W1 Lg1 Es1 St1 Wr1 Op1 En1]; subst.
    + exists (cons ++ u), (pre_text (vopen s)). split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET'; cbn; rewrite app_assoc; reflexivity|].
      left. left. rewrite Eo'. cbn [c_got]. rewrite Z. cbn. split; [exact Ei|]. split; [lia|reflexivity].
    + exists (cons ++ u), (w1 ++ concat gs1 ++ pre_text (vopen s)). split; [rewrite E1, Ec, app_assoc; reflexivity|]. split; [rewrite E2, ET'; cbn; rewrite !app_assoc; reflexivity|].
      pose proof (laterX_len _ _ _ _ _ _ _ L1) as Ln. left. right. rewrite Eo'. split; [lia|].
      exists q1, ws1, ws1, w1, dd1, kk1, gs1. cbn [c_got]. rewrite Z. cbn [length firstn app]. split; [exact Q1|]. split; [exact W1|]. split; [reflexivity|].
      split; [exact (wrote_some _ _ _ _ _ _ Wr1)|]. split; [exact Wr1|]. split; [exact D1|]. split; [exact L1|reflexivity].
    + (* the next group in the chain is the connection's own 408: the crossing state *)
      destruct (wleft_closed _ Op1) as [Ev Ow0].
      assert (Pn : s_pre s = []).
      { destruct (s_pre s) as [|e l] eqn:X; [reflexivity|exfalso]. destruct (Po ltac:(rewrite X; discriminate)) as (q0 & Q0 & _).
        unfold vopen in Ev. rewrite X in Ev. destruct (pre_final (e :: l)) eqn:Pf; [|discriminate Ev].
        unfold vdone in En1. rewrite X, Pf in En1. assert (Ei : S (c_owner k) = s_done s) by lia. rewrite Ei, Q0 in Q1. discriminate Q1. }
      rewrite (vgroups_nopre _ Pn) in W1. rewrite (vdone_nopre _ Pn) in En1. rewrite Ev in ET'.
      exists (cons ++ u), w1. split; [rewrite E1, Ec, app_assoc; reflexivity|].
      split; [rewrite E2, ET'; cbn; rewrite !app_nil_r, <- !app_assoc; reflexivity|].
      right. unfold Crossing0. cbn [c_sent c_got]. rewrite Eo'.
      split; [exact Q1|]. split; [exact En1|]. split; [exact Z|]. split; [exact Ow0|]. split; [exact Pn|].
      exists m1, [r1], r1, dd1, kk1. split; [exact Lg1|]. split; [exact W1|].
      split; [reflexivity|]. split; [exact St1|exact Wr1].
  - (* a refusal: what the server wrote is never refused *)
    exfalso. destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq. pose proof (refuse_allowed _ _ _ _ Hr) as Ha.
    destruct A as [A|C]; [|exfalso; exact (crossing_no_read _ _ _ _ (crossing0_crossing _ _ _ C) Nq)].
    destruct A as [(J & Lg & ET0)|(J & q1 & ws & rest & w & dd & kk & gs & Q1 & W & Eq & Nr & Wr & D & L & ET0)].
    + rewrite ET0 in ET. destruct (skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) as [|[r0 t] rest] eqn:Sk0.
      * cbn in ET. symmetry in ET. apply app_eq_nil in ET as [Ec _]. rewrite Ec in Ha. exact (empty_not_refused _ _ Ha).
      * assert (Ne : vopen s <> []) by (intros X; rewrite X, skipn_nil in Sk0; discriminate Sk0).
        destruct (pre_final (s_pre s)) eqn:Pr; [unfold vopen in Ne; rewrite Pr in Ne; contradiction|]. rewrite (vopen_open _ Pr) in Sk0, Ne.
        destruct (Po Ne) as (q0 & Q0 & W0). rewrite J, (vdone_open _ Pr), Q0 in Nq. injection Nq as <-.
        pose proof (forall_skipn _ (length (got_of (c_owner k) (c_got k))) _ (prewell_open _ _ W0 Pr)) as Fo. rewrite Sk0 in Fo.
        apply Forall_cons_iff in Fo as [((k0 & U) & _ & _) _]. cbn [fst snd] in U. cbn [pre_text map concat] in ET.
        exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
    + rewrite Nq in Q1. injection Q1 as <-. rewrite ET0 in ET.
      inversion Wr as [r u k0 U I0 J0|r u C|r u k0 ws' w' dd' kk' U I0 NC W']; subst.
      * exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
      * destruct (D eq_refl) as [-> Wl]. destruct (wleft_closed _ Wl) as [Eo0 _]. rewrite Eo0 in ET. cbn in ET. rewrite app_nil_r in ET. rewrite ET in C. exact (no_refuse_close _ _ _ _ _ _ C Hr).
      * rewrite <- !app_assoc in ET. exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
  - (* bytes no request owns *)
    assert (Eo' : c_owner (mkCconn (c_all k) [] (c_end k) (c_sent k) [] (c_got k) (c_out k) (c_left k) (c_mode k)) = c_owner k) by (unfold c_owner; cbn [c_sent c_wait]; rewrite Wq; reflexivity).
    split; [unfold GotInv; rewrite Eo'; exact G|]. split; [exact Po|]. split; [rewrite Eo'; exact Ob|]. intros _. destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET).
    destruct A as [A|C].
    2: { (* the client obeying [Should] takes nothing of that group *)
      destruct C as (N0 & Ed & Z & Op & Pn & m & ws & r & dd & kk & Na & Nw & Ews & St & Wr).
      assert (Bl : blank (c_in k) = true) by (destruct (blank (c_in k)) eqn:Bb; [reflexivity|destruct (Nd (conj Wq (conj Bb eq_refl)))]).
      assert (Ec : c_in k = []) by exact (blank_wrote_nil m false ws (c_in k) (b0 ++ s_left s) dd kk Bl ltac:(rewrite <- ET; exact Wr)).
      exists cons, T. cbn [c_all c_in].
      split; [rewrite app_nil_r, E1, Ec, app_nil_r; reflexivity|]. split; [exact E2|].
      right. unfold Crossing0. cbn [c_sent c_got]. rewrite Eo'.
      split; [exact N0|]. split; [exact Ed|]. split; [exact Z|]. split; [exact Op|]. split; [exact Pn|].
      exists m, ws, r, dd, kk. repeat (split; [assumption|]). exact Wr. }
    assert (Lw : c_owner k = length (c_sent k)) by (unfold c_owner; rewrite Wq; cbn; lia).
    (* this is the branch that used the bound: the owner holds no request *)
    destruct A as [(J & Lg & ET0)|(J & q1 & ws & rest & w & dd & kk & gs & Q1 & _)];
      [|exfalso; pose proof (nth_some_lt _ _ _ Q1) as LQ; lia].
    assert (Eo0 : vopen s = []).
    { destruct (vopen s) as [|e l] eqn:Ev; [reflexivity|exfalso]. unfold vopen in Ev. destruct (pre_final (s_pre s)) eqn:Pr; [discriminate Ev|].
      destruct (Po ltac:(rewrite Ev; discriminate)) as (q0 & Q0 & _). assert (X : nth_error (c_sent k) (s_done s) <> None) by congruence. apply nth_error_Some in X.
      rewrite (vdone_open _ Pr) in J. lia. }
    rewrite Eo0, skipn_nil in ET0. cbn in ET0. rewrite ET0 in ET. symmetry in ET. apply app_eq_nil in ET as [Ec _]. exists cons, []. cbn [c_all c_in]. rewrite ET0 in E2. rewrite Ec, app_nil_r in E1.
    split; [rewrite app_nil_r; exact E1|]. split; [exact E2|]. left. left. rewrite Eo'. split; [exact J|]. split; [exact Lg|]. rewrite Eo0, skipn_nil. reflexivity.
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros _. exact (P (or_introl M0)).
  - split; [exact G|]. split; [exact Po|]. split; [exact Ob|]. intros [X|X]; discriminate X.
Qed.

Lemma jrund_minvc c d b : JRunD c d jfresh b -> Framings (fst b) (snd b) -> MInvC (fst b) (snd b).
Proof.
  intros R. induction R as [|b1 b2 R IH S1 Nd]; intros Fr.
  - exact (minvx0_minvc _ _ minvx0_fresh).
  - pose proof (IH (framings_back _ _ _ _ S1 Fr)) as Mi. pose proof (jrund_jrun _ _ _ _ R) as R0.
    destruct S1 as [k k' s0 Hk Bg Fn|k s0 s0' Hs Bg Fn]; cbn [fst snd] in *.
    + exact (client_step_nodrift c d k k' s0 Nd R0 Hk Fr Mi).
    + exact (server_step_free c d k s0 s0' R0 Hs Bg Fn Fr Mi).
Qed.

Theorem strict_attrib_nodrift c d k s : JRunD c d jfresh (k, s) -> Framings k s -> StrictAttrib k s.
Proof. intros R Fr. exact (gotinv_strict c d k s (jrund_jrun _ _ _ _ R) (proj1 (jrund_minvc c d (k, s) R Fr))). Qed.

Corollary strict_attrib_head_nodrift c d k s : JRunD c d jfresh (k, s) -> HeadKnown k s -> StrictAttrib k s.
Proof. intros R Hk. exact (strict_attrib_nodrift c d k s R (conn_framings _ _ _ _ (jrund_jrun _ _ _ _ R) Hk)). Qed.

Corollary exception_attrib_nodrift c d k s : JRunD c d jfresh (k, s) -> HeadKnown k s ->
  (ExceptionAttrib k s <-> ReadLogged k s).
Proof.
  intros R Hk. pose proof (strict_attrib_head_nodrift c d k s R Hk) as St. split.
  - intros H i r' I0. destruct (H i r' I0) as (q & r & a & _ & Ea & _). exists a. exact Ea.
  - intros Lg i r' I0. destruct (St i r' I0) as (q & r & Eq & Dc & Sa). destruct (Lg i r' I0) as (a & Ea).
    destruct (log_bounds _ _ _ _ (jrund_jrun _ _ _ _ R)) as (_ & Bi & _).
    exists q, r, a. split; [exact Eq|]. split; [exact Ea|]. split; [exact Dc|]. split; [exact Sa|].
    destruct (asked a) eqn:Aa; [left; reflexivity|].
    right. destruct (Bi i a Ea Aa) as ((m & ->) & Hl & Hm). exists m. split; [reflexivity|]. split; [exact Hl|exact Hm].
Qed.

Theorem siminv_nodrift c d b : JRunD c d jfresh b -> Framings (fst b) (snd b) -> live (fst b) -> SimInv (fst b) (snd b).
Proof.
  intros R. induction R as [|b1 b2 R IH S1 Nd]; intros F Lv.
  - exact (gir_fresh rsp_sim).
  - pose proof (framings_back _ _ _ _ S1 F) as F0. pose proof (jlive_back _ _ _ _ S1 Lv) as Lv0.
    pose proof (IH F0 Lv0) as Gs. pose proof (jrund_minvc c d b1 R F0) as Mi. pose proof (jrund_jrun _ _ _ _ R) as R0.
    destruct S1 as [k k' s0 Hk Bg Fn|k s0 s0' Hs Bg Fn]; cbn [fst snd] in *.
    + exact (sim_client_step_x c d k k' s0 R0 Hk Lv Mi Gs).
    + destruct (s_write s0) eqn:O;
        first [exact (sim_server_step c d k s0 s0' R0 Hs (minvc_open_minv _ _ Mi O) Gs)
              |unfold SimInv; rewrite (sstep_closed_vgroups _ _ _ Hs ltac:(rewrite O; discriminate)); exact Gs].
Qed.

Theorem sim_attrib_nodrift c d k s : JRunD c d jfresh (k, s) -> Framings k s -> live k -> SimAttrib k s /\ SimExact k s.
Proof.
  intros R F Lv. pose proof (siminv_nodrift c d (k, s) R F Lv) as G. cbn [fst snd] in G. split.
  - intros i r' I0. apply in_got_of in I0. assert (N : got_of i (c_got k) <> []) by (intros E; rewrite E in I0; destruct I0).
    destruct (G i (or_introl N)) as (ws & W & F2 & _). destruct (forall2_right _ _ _ _ F2 I0) as (r & I1 & V).
    exists r. split; [exists ws; split; [exact W|exact (in_firstn _ _ _ I1)]|exact V].
  - intros i L. destruct (G i (or_intror L)) as (ws & W & P & L0).
    exists ws. split; [exact W|]. rewrite (L0 L), firstn_all in P. exact P.
Qed.

(** The new condition subsumes the old one: every run of a client that
    obeys [Should] is a run that does not drift. *)
Corollary strict_attrib_should_again c d k s : obeys (c_lv c) Should -> JRun c d jfresh (k, s) -> Framings k s -> StrictAttrib k s.
Proof. intros Ob R Fr. exact (strict_attrib_nodrift c d k s (should_jrund _ _ _ _ Ob R) Fr). Qed.

Corollary sim_attrib_should_again c d k s : obeys (c_lv c) Should -> JRun c d jfresh (k, s) -> Framings k s -> live k ->
  SimAttrib k s /\ SimExact k s.
Proof. intros Ob R Fr Lv. exact (sim_attrib_nodrift c d k s (should_jrund _ _ _ _ Ob R) Fr Lv). Qed.

Lemma no_drift_blank k k' : blank (c_in k) = true -> ~ Drifts k k'.
Proof. intros B (_ & B' & _). rewrite B in B'. discriminate B'. Qed.

Lemma no_drift_wait k k' : c_wait k <> [] -> ~ Drifts k k'.
Proof. intros N (W & _ & _). exact (N W). Qed.

(** A client at the [Must] level, on a plain exchange: it never drifts,
    so attribution holds by [strict_attrib_nodrift] -- while
    [strict_attrib_should] says nothing about it.  So the step condition
    is **strictly** weaker than the level. *)
Definition nk1 : cconn := mkCconn [] [] EOpen [gq] [gq] [] [] gu MSend.
Definition nk2 : cconn := mkCconn [] [] EOpen [gq] [gq] [] gu [] MSend.
Definition nk3 : cconn := mkCconn smug_t smug_t EOpen [gq] [gq] [] gu [] MSend.
Definition nk4 : cconn := mkCconn smug_t [] EOpen [gq] [] [(0, smug_r)] gu [] MSend.
Definition ns1 : sconn := mkSconn gu gu EOpen [] Reading false 0 [] [] [] WOpen [].
Definition ns2 : sconn := mkSconn gu [] EOpen [Took gq] Reading false 0 [] [] [] WOpen [].
Definition ns3 : sconn := mkSconn gu [] EOpen [Took gq] Reading false 1 [[smug_r]] [] smug_t WOpen [].
Definition ns4 : sconn := mkSconn gu [] EOpen [Took gq] Reading false 1 [[smug_r]] smug_t [] WOpen [].

Lemma smug_wrote : Wrote (B "GET") false [smug_r] smug_t false CKeep.
Proof.
  apply (W_final (B "GET") false smug_r smug_t CKeep smug_octets ltac:(vm_compute; reflexivity) ltac:(discriminate)).
Qed.

Lemma plain_lax_run : JRunD cl_lax origin_late jfresh (nk4, ns4).
Proof.
  assert (V : ReqOctets strict gu gq false) by
    (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (Rq : Req lenient_req gu gq [] false).
  { pose proof (proj2 (octets_strict lenient_req _ _ _ V) []) as R. rewrite app_nil_r in R. exact R. }
  assert (Pe : ReqPersists false gq) by (apply P_11; [vm_compute; reflexivity|vm_compute; lia]).
  assert (J1 : JRunD cl_lax origin_late jfresh (nk1, sfresh)).
  { eapply JD_step; [apply JD_here| |apply no_drift_blank; reflexivity].
    apply (J_client cl_lax origin_late cfresh nk1 sfresh).
    - exact (K_start cl_lax cfresh gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity)).
    - exists []. reflexivity.
    - apply fin_same. }
  assert (J2 : JRunD cl_lax origin_late jfresh (nk2, sfresh)).
  { eapply JD_step; [exact J1| |apply no_drift_wait; cbn [c_wait nk1]; discriminate].
    apply (J_client cl_lax origin_late nk1 nk2 sfresh).
    - exact (K_write cl_lax nk1 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _))).
    - exists []. reflexivity.
    - apply fin_same. }
  assert (J3 : JRunD cl_lax origin_late jfresh (nk2, ns1)).
  { eapply JD_step; [exact J2| |apply no_drift_wait; cbn [c_wait nk2]; discriminate].
    apply (J_server cl_lax origin_late nk2 sfresh ns1).
    - exact (W_arrive origin_late sfresh gu eq_refl ltac:(discriminate)).
    - exists []. symmetry. apply app_nil_r.
    - apply fin_same. }
  assert (J4 : JRunD cl_lax origin_late jfresh (nk2, ns2)).
  { eapply JD_step; [exact J3| |apply no_drift_wait; cbn [c_wait nk2]; discriminate].
    apply (J_server cl_lax origin_late nk2 ns1 ns2).
    - refine (W_take origin_late ns1 (Took gq) Reading [] false eq_refl _ _).
      + apply (R1_take false no_limits Should gq [] false Reading gu); [exact Rq|right; split; [reflexivity|split; [reflexivity|exact Pe]]].
      + apply E_took; [intros N; destruct (N Pe)|discriminate].
    - exists []. symmetry. apply app_nil_r.
    - apply fin_same. }
  assert (J5 : JRunD cl_lax origin_late jfresh (nk2, ns3)).
  { eapply JD_step; [exact J4| |apply no_drift_wait; cbn [c_wait nk2]; discriminate].
    apply (J_server cl_lax origin_late nk2 ns2 ns3).
    - refine (W_answer origin_late ns2 (Took gq) [smug_r] smug_t CKeep false eq_refl eq_refl eq_refl _ _ _ _ _ _ _).
      + exists false. exact smug_wrote.
      + discriminate.
      + intros E. discriminate E.
      + intros E. discriminate E.
      + intros _ E. discriminate E.
      + intros E. discriminate E.
      + intros E. discriminate E.
    - exists []. symmetry. apply app_nil_r.
    - apply fin_same. }
  assert (J6 : JRunD cl_lax origin_late jfresh (nk2, ns4)).
  { eapply JD_step; [exact J5| |apply no_drift_wait; cbn [c_wait nk2]; discriminate].
    apply (J_server cl_lax origin_late nk2 ns3 ns4).
    - exact (W_write origin_late ns3 smug_t [] (eq_sym (app_nil_r _)) (or_introl eq_refl)).
    - exists []. symmetry. apply app_nil_r.
    - apply fin_same. }
  assert (J7 : JRunD cl_lax origin_late jfresh (nk3, ns4)).
  { eapply JD_step; [exact J6| |apply no_drift_wait; cbn [c_wait nk2]; discriminate].
    apply (J_client cl_lax origin_late nk2 nk3 ns4).
    - exact (K_arrive cl_lax nk2 smug_t eq_refl ltac:(discriminate)).
    - exists []. rewrite app_nil_r. reflexivity.
    - apply fin_same. }
  assert (Cs : ClientSays (c_role cl_lax) (c_end nk3) (req_method gq) (c_in nk3) (CRead smug_r [] CKeep)).
  { cbn [c_role c_end c_in cl_lax nk3]. apply CS_read. apply (resp_exec_sound rlenient false 200). vm_compute. reflexivity. }
  eapply JD_step; [exact J7| |apply no_drift_wait; cbn [c_wait nk3]; discriminate].
  apply (J_client cl_lax origin_late nk3 nk4 ns4).
  - exact (K_final cl_lax nk3 gq [] smug_r [] CKeep ltac:(left; reflexivity) eq_refl Cs ltac:(vm_compute; reflexivity)).
  - exists []. rewrite app_nil_r. reflexivity.
  - apply fin_same.
Qed.

Theorem nodrift_not_should : exists c d k s,
  ~ obeys (c_lv c) Should /\ JRunD c d jfresh (k, s) /\ JRun c d jfresh (k, s) /\ Framings k s /\ live k /\
  RespRead k 0 smug_r /\ nth_error (c_sent k) 0 = Some gq /\ nth_error (s_said s) 0 = Some [smug_r] /\
  StrictAttrib k s /\ SimAttrib k s /\ SimExact k s.
Proof.
  pose proof plain_lax_run as J.
  assert (Fr : Framings nk4 ns4).
  { intros [|i] a m q N Fa Q; [|cbn [s_log ns4 nth_error] in N; destruct i; discriminate N].
    cbn [s_log ns4 nth_error] in N. injection N as <-. discriminate Fa. }
  assert (Lv : live nk4) by (right; discriminate).
  destruct (sim_attrib_nodrift cl_lax origin_late nk4 ns4 J Fr Lv) as (SA & SE).
  exists cl_lax, origin_late, nk4, ns4.
  split; [exact lax_adrift|]. split; [exact J|]. split; [exact (jrund_jrun _ _ _ _ J)|].
  split; [exact Fr|]. split; [exact Lv|].
  split; [cbn [RespRead c_got nk4 In]; tauto|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact (strict_attrib_nodrift cl_lax origin_late nk4 ns4 J Fr)|].
  split; [exact SA|exact SE].
Qed.

(** ** HS303–HS308: the two obligations, each stated on its own

    HS292 localised the client's side of [strict_attrib_should] to one
    step, and HS291 showed the server's side cannot be dropped.  What
    neither did is state the two obligations so that they can be audited
    against the specification without reading this development: [Drifts]
    is a footprint on [HFClientConn.KStep], and [HFMulti.Framings] names
    the token [HEAD].  This section restates both.

    The client's obligation (HS303) is about what its own record shows:
    input that no request of its own is waiting for, that is not blank,
    does not disappear without being recorded as a response.  Nothing
    here mentions a configuration or an invariant of this file. *)
Definition Keeps (k k' : cconn) : Prop :=
  ~ (c_wait k = [] /\ blank (c_in k) = false /\ c_in k' = [] /\ c_got k' = c_got k).

Lemma keeps_nodrift k k' : Keeps k k' -> ~ Drifts k k'.
Proof. intros K (Wq & Bl & Ek). apply K. subst k'. cbn [c_in c_got]. auto. Qed.

(** Every step that leaves the client alone keeps, so the obligation is
    about the client's own steps only. *)
Lemma keeps_refl k : Keeps k k.
Proof. intros (_ & Bl & Ek & _). rewrite Ek in Bl. vm_compute in Bl. discriminate. Qed.

(** HS-F139: on a step the client can actually take, the two readings
    are the same condition, so the restatement takes nothing away.  Only
    [HFClientConn.K_extra] can have the footprint: every other
    constructor either keeps a request waiting or leaves the input where
    it was, and a step that empties a non-blank input leaves nothing of
    it in [c_got]. *)
Lemma keeps_step c k k' : KStep c k k' -> (Keeps k k' <-> ~ Drifts k k').
Proof.
  intros H. split; [exact (keeps_nodrift k k')|].
  intros Nd (Wq & Bl & Ei & Eg).
  destruct H as [y E0 M0|e E0 Ne|q u cl M0 L0 Rq Sa Wc|v u Rd L0|q os r x' ck Rd Wq0 Hr Fi|q os r x' ck Rd Wq0 Hr Fi|q os st x' Rd Wq0 Hr Sk|n Rd Wq0 Un Nn|M0|];
    cbn [c_in c_wait c_got] in Ei, Eg |- *; try (rewrite Wq in Wq0; discriminate Wq0);
    try (rewrite Ei in Bl; vm_compute in Bl; discriminate Bl).
  - destruct (app_eq_nil _ _ Ei) as (E1 & _). rewrite E1 in Bl. vm_compute in Bl. discriminate Bl.
  - exact (Nd (conj Wq (conj Bl eq_refl))).
Qed.

Lemma keeps_blank k k' : blank (c_in k) = true -> Keeps k k'.
Proof. intros Bl (_ & Bf & _). rewrite Bl in Bf. discriminate. Qed.

Lemma keeps_wait k k' : c_wait k <> [] -> Keeps k k'.
Proof. intros Nw (Wq & _). exact (Nw Wq). Qed.

Inductive JRunK (c : ccfg) (d : scfg) (a : cconn * sconn) : cconn * sconn -> Prop :=
| JK_here : JRunK c d a a
| JK_step b b' : JRunK c d a b -> JStep c d b b' -> Keeps (fst b) (fst b') -> JRunK c d a b'.

Lemma jrunk_jrund c d a b : JRunK c d a b -> JRunD c d a b.
Proof.
  intros R. induction R as [|b b' R IH S1 Kp]; [apply JD_here|].
  exact (JD_step c d a b b' IH S1 (keeps_nodrift _ _ Kp)).
Qed.

Lemma jrunk_jrun c d a b : JRunK c d a b -> JRun c d a b.
Proof. intros R. exact (jrund_jrun c d a b (jrunk_jrund c d a b R)). Qed.
(** So the runs the two conditions allow are the same runs (HS-F139). *)
Theorem jrunk_jrund_iff c d a b : JRunK c d a b <-> JRunD c d a b.
Proof.
  split; [exact (jrunk_jrund c d a b)|].
  intros R. induction R as [|b1 b2 R IH S1 Nd]; [apply JK_here|].
  eapply JK_step; [exact IH|exact S1|].
  destruct S1 as [k k' s0 H _ _|k s0 s0' _ _ _]; cbn [fst snd] in Nd |- *; [|apply keeps_refl].
  exact (proj2 (keeps_step c k k' H) Nd).
Qed.


(** The server's obligation (HS304) is the rule [HFMulti.Framings] was
    built for: whether a response may carry content.  [Response.no_body]
    is that rule (RFC 9112 §6.3 item 1, RFC 9110 §9.3.2), and the
    obligation is that the server's framing basis and the method the
    client sent at that position agree on it, at every status. *)
Definition BodyAgrees (k : cconn) (s : sconn) : Prop :=
  forall i a m q, nth_error (s_log s) i = Some a -> framed a = Some m -> nth_error (c_sent k) i = Some q ->
    forall st, no_body m st = no_body (req_method q) st.

Theorem framings_body_rule k s : Framings k s <-> BodyAgrees k s.
Proof.
  split.
  - intros F i a m q N Fa Q st. unfold no_body. rewrite (F i a m q N Fa Q). reflexivity.
  - intros B i a m q N Fa Q. pose proof (B i a m q N Fa Q 200) as E.
    unfold no_body in E. cbn in E. rewrite !orb_false_r in E. exact E.
Qed.

Corollary head_known_body_agrees c d k s : JRun c d jfresh (k, s) -> HeadKnown k s -> BodyAgrees k s.
Proof. intros R Hk. exact (proj1 (framings_body_rule k s) (conn_framings _ _ _ _ R Hk)). Qed.

(** HS306: the two obligations together give strict attribution, with no
    compliance level on either side. *)
Theorem local_obligations_strict c d k s : JRunK c d jfresh (k, s) -> BodyAgrees k s -> StrictAttrib k s.
Proof.
  intros R B. exact (strict_attrib_nodrift c d k s (jrunk_jrund _ _ _ _ R) (proj2 (framings_body_rule k s) B)).
Qed.

Corollary local_obligations_sim c d k s : JRunK c d jfresh (k, s) -> BodyAgrees k s -> live k ->
  SimAttrib k s /\ SimExact k s.
Proof.
  intros R B Lv. exact (sim_attrib_nodrift c d k s (jrunk_jrund _ _ _ _ R) (proj2 (framings_body_rule k s) B) Lv).
Qed.

Corollary local_obligations_exception c d k s : JRunK c d jfresh (k, s) -> BodyAgrees k s ->
  (ExceptionAttrib k s <-> ReadLogged k s).
Proof.
  intros R B. pose proof (local_obligations_strict c d k s R B) as St. split.
  - intros H i r' I0. destruct (H i r' I0) as (q & r & a & _ & Ea & _). exists a. exact Ea.
  - intros Lg i r' I0. destruct (St i r' I0) as (q & r & Eq & Dc & Sa). destruct (Lg i r' I0) as (a & Ea).
    destruct (log_bounds _ _ _ _ (jrunk_jrun _ _ _ _ R)) as (_ & Bi & _).
    exists q, r, a. split; [exact Eq|]. split; [exact Ea|]. split; [exact Dc|]. split; [exact Sa|].
    destruct (asked a) eqn:Aa; [left; reflexivity|].
    right. destruct (Bi i a Ea Aa) as ((m & ->) & Hl & Hm). exists m. split; [reflexivity|]. split; [exact Hl|exact Hm].
Qed.

(** HS307: neither side's level is used.  [plain_lax_run] already has a
    client at [Must]; here the server is at [Must] as well, and the two
    obligations still give attribution. *)
Definition srv_lax : scfg := mkScfg false true no_limits Must (fun _ => True).

Lemma plain_both_lax_run : JRunK cl_lax srv_lax jfresh (nk4, ns4).
Proof.
  assert (V : ReqOctets strict gu gq false) by
    (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (Rq : Req lenient_req gu gq [] false).
  { pose proof (proj2 (octets_strict lenient_req _ _ _ V) []) as R. rewrite app_nil_r in R. exact R. }
  assert (Pe : ReqPersists false gq) by (apply P_11; [vm_compute; reflexivity|vm_compute; lia]).
  assert (J1 : JRunK cl_lax srv_lax jfresh (nk1, sfresh)).
  { eapply JK_step; [apply JK_here| |apply keeps_blank; reflexivity].
    apply (J_client cl_lax srv_lax cfresh nk1 sfresh).
    - exact (K_start cl_lax cfresh gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity)).
    - exists []. reflexivity.
    - apply fin_same. }
  assert (J2 : JRunK cl_lax srv_lax jfresh (nk2, sfresh)).
  { eapply JK_step; [exact J1| |apply keeps_wait; cbn [c_wait nk1]; discriminate].
    apply (J_client cl_lax srv_lax nk1 nk2 sfresh).
    - exact (K_write cl_lax nk1 gu [] (or_introl eq_refl) (eq_sym (app_nil_r _))).
    - exists []. reflexivity.
    - apply fin_same. }
  assert (J3 : JRunK cl_lax srv_lax jfresh (nk2, ns1)).
  { eapply JK_step; [exact J2| |apply keeps_refl].
    apply (J_server cl_lax srv_lax nk2 sfresh ns1).
    - exact (W_arrive srv_lax sfresh gu eq_refl ltac:(discriminate)).
    - exists []. symmetry. apply app_nil_r.
    - apply fin_same. }
  assert (J4 : JRunK cl_lax srv_lax jfresh (nk2, ns2)).
  { eapply JK_step; [exact J3| |apply keeps_refl].
    apply (J_server cl_lax srv_lax nk2 ns1 ns2).
    - refine (W_take srv_lax ns1 (Took gq) Reading [] false eq_refl _ _).
      + apply (R1_take false no_limits Must gq [] false Reading gu); [exact Rq|right; split; [reflexivity|split; [reflexivity|exact Pe]]].
      + apply E_took; [intros N; destruct (N Pe)|discriminate].
    - exists []. symmetry. apply app_nil_r.
    - apply fin_same. }
  assert (J5 : JRunK cl_lax srv_lax jfresh (nk2, ns3)).
  { eapply JK_step; [exact J4| |apply keeps_refl].
    apply (J_server cl_lax srv_lax nk2 ns2 ns3).
    - refine (W_answer srv_lax ns2 (Took gq) [smug_r] smug_t CKeep false eq_refl eq_refl eq_refl _ _ _ _ _ _ _).
      + exists false. exact smug_wrote.
      + discriminate.
      + intros E. discriminate E.
      + intros E. discriminate E.
      + intros _ E. discriminate E.
      + intros E. discriminate E.
      + intros E. discriminate E.
    - exists []. symmetry. apply app_nil_r.
    - apply fin_same. }
  assert (J6 : JRunK cl_lax srv_lax jfresh (nk2, ns4)).
  { eapply JK_step; [exact J5| |apply keeps_refl].
    apply (J_server cl_lax srv_lax nk2 ns3 ns4).
    - exact (W_write srv_lax ns3 smug_t [] (eq_sym (app_nil_r _)) (or_introl eq_refl)).
    - exists []. symmetry. apply app_nil_r.
    - apply fin_same. }
  assert (J7 : JRunK cl_lax srv_lax jfresh (nk3, ns4)).
  { eapply JK_step; [exact J6| |apply keeps_wait; cbn [c_wait nk2]; discriminate].
    apply (J_client cl_lax srv_lax nk2 nk3 ns4).
    - exact (K_arrive cl_lax nk2 smug_t eq_refl ltac:(discriminate)).
    - exists []. rewrite app_nil_r. reflexivity.
    - apply fin_same. }
  assert (Cs : ClientSays (c_role cl_lax) (c_end nk3) (req_method gq) (c_in nk3) (CRead smug_r [] CKeep)).
  { cbn [c_role c_end c_in cl_lax nk3]. apply CS_read. apply (resp_exec_sound rlenient false 200). vm_compute. reflexivity. }
  eapply JK_step; [exact J7| |apply keeps_wait; cbn [c_wait nk3]; discriminate].
  apply (J_client cl_lax srv_lax nk3 nk4 ns4).
  - exact (K_final cl_lax nk3 gq [] smug_r [] CKeep ltac:(left; reflexivity) eq_refl Cs ltac:(vm_compute; reflexivity)).
  - exists []. rewrite app_nil_r. reflexivity.
  - apply fin_same.
Qed.

Theorem local_obligations_not_should : exists c d k s,
  ~ obeys (c_lv c) Should /\ ~ obeys (k_lv d) Should /\ JRunK c d jfresh (k, s) /\ JRun c d jfresh (k, s) /\
  BodyAgrees k s /\ live k /\ RespRead k 0 smug_r /\ nth_error (c_sent k) 0 = Some gq /\
  nth_error (s_said s) 0 = Some [smug_r] /\
  StrictAttrib k s /\ SimAttrib k s /\ SimExact k s.
Proof.
  pose proof plain_both_lax_run as J. pose proof (jrunk_jrun _ _ _ _ J) as R.
  assert (Fr : Framings nk4 ns4).
  { intros i a m q N Fa Q. pose proof (nth_some_lt _ _ _ Q) as LQ. cbn [c_sent nk4 length] in LQ.
    assert (i = 0) as -> by lia. cbn [nth_error s_log ns4] in N. injection N as <-. discriminate Fa. }
  pose proof (proj1 (framings_body_rule nk4 ns4) Fr) as B.
  assert (Lv : live nk4) by (left; discriminate).
  destruct (local_obligations_sim cl_lax srv_lax nk4 ns4 J B Lv) as (SA & SE).
  exists cl_lax, srv_lax, nk4, ns4.
  split; [exact (fun X => X)|]. split; [exact (fun X => X)|]. split; [exact J|]. split; [exact R|].
  split; [exact B|]. split; [exact Lv|].
  split; [cbn [RespRead c_got nk4 In]; tauto|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact (local_obligations_strict cl_lax srv_lax nk4 ns4 J B)|].
  split; [exact SA|exact SE].
Qed.

(** HS308: neither obligation carries the result on its own.  The HS291
    run keeps every byte it reads and still fails ([Keeps] holds at every
    step there), and the HS274 run has the body rule ([HeadKnown], hence
    [BodyAgrees]) and still fails.  Neither is shown to be the weakest of
    its side, and whether one invariant implies both is not decided. *)
Lemma head_desync_keeps : JRunK cl_should srv_lim jfresh (dk6, ds4).
Proof.
  assert (V : ReqOctets strict gu gq false) by
    (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity))).
  assert (Bp : Begins pre2 head_u) by (exists pre_rest; exact head_u_split).
  assert (J1 : JRunK cl_should srv_lim jfresh (dk1, sfresh)).
  { eapply JK_step; [apply JK_here| |apply keeps_blank; reflexivity]. apply (J_client cl_should srv_lim cfresh dk1 sfresh).
    - exact (K_start cl_should cfresh head_q head_u false eq_refl eq_refl eq_refl head_u_octets ltac:(discriminate) ltac:(reflexivity)).
    - exists []. reflexivity.
    - apply fin_same. }
  assert (J2 : JRunK cl_should srv_lim jfresh (dk2, sfresh)).
  { eapply JK_step; [exact J1| |apply keeps_blank; reflexivity]. apply (J_client cl_should srv_lim dk1 dk2 sfresh).
    - exact (K_write cl_should dk1 head_u [] (or_introl eq_refl) (eq_sym (app_nil_r _))).
    - exists []. reflexivity.
    - apply fin_same. }
  assert (J3 : JRunK cl_should srv_lim jfresh (dk3, sfresh)).
  { eapply JK_step; [exact J2| |apply keeps_blank; reflexivity]. apply (J_client cl_should srv_lim dk2 dk3 sfresh).
    - exact (K_start cl_should dk2 gq gu false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(discriminate)).
    - exists []. reflexivity.
    - apply fin_same. }
  assert (J4 : JRunK cl_should srv_lim jfresh (dk3, ds1)).
  { eapply JK_step; [exact J3| |apply keeps_refl]. apply (J_server cl_should srv_lim dk3 sfresh ds1).
    - exact (W_arrive srv_lim sfresh pre2 eq_refl ltac:(discriminate)).
    - exact Bp.
    - apply fin_same. }
  assert (J5 : JRunK cl_should srv_lim jfresh (dk3, ds2)).
  { eapply JK_step; [exact J4| |apply keeps_refl]. apply (J_server cl_should srv_lim dk3 ds1 ds2).
    - refine (W_take srv_lim ds1 (Refused 414 as_get) Passing pre2 false eq_refl _ ends_pre2).
      apply (R1_refuse false lim_pre2 Should 414 as_get Passing pre2 pre2); [|left; split; [reflexivity|left; reflexivity]].
      exists pre2, [], EOpen. split; [symmetry; apply app_nil_r|].
      split; [split; [vm_compute; discriminate|intros _; vm_compute; discriminate]|].
      apply SS_refuse. exact refusal_pre2.
    - exact Bp.
    - apply fin_same. }
  assert (J6 : JRunK cl_should srv_lim jfresh (dk3, ds3)).
  { eapply JK_step; [exact J5| |apply keeps_refl]. apply (J_server cl_should srv_lim dk3 ds2 ds3).
    - refine (W_answer srv_lim ds2 (Refused 414 as_get) [r414body] t414body CKeep false eq_refl eq_refl eq_refl _ _ _ _ _ _ _).
      + exists r414body, false. split; [reflexivity|]. split; [reflexivity|exact r414body_wrote].
      + discriminate.
      + intros E. discriminate E.
      + intros E. discriminate E.
      + intros _ E. discriminate E.
      + intros E. discriminate E.
      + intros E. discriminate E.
    - exact Bp.
    - apply fin_same. }
  assert (J7 : JRunK cl_should srv_lim jfresh (dk3, ds4)).
  { eapply JK_step; [exact J6| |apply keeps_refl]. apply (J_server cl_should srv_lim dk3 ds3 ds4).
    - exact (W_write srv_lim ds3 t414body [] (eq_sym (app_nil_r _)) (or_introl eq_refl)).
    - exact Bp.
    - apply fin_same. }
  assert (J8 : JRunK cl_should srv_lim jfresh (dk4, ds4)).
  { eapply JK_step; [exact J7| |apply keeps_blank; reflexivity]. apply (J_client cl_should srv_lim dk3 dk4 ds4).
    - exact (K_arrive cl_should dk3 t414body eq_refl ltac:(discriminate)).
    - exists []. rewrite app_nil_r. reflexivity.
    - apply fin_same. }
  assert (Cs1 : ClientSays (c_role cl_should) (c_end dk4) (req_method head_q) (c_in dk4) (CRead r414head smug_t CKeep)).
  { cbn [c_role c_end c_in cl_should dk4]. apply CS_read. apply (resp_exec_sound rlenient false 200). vm_compute. reflexivity. }
  assert (J9 : JRunK cl_should srv_lim jfresh (dk5, ds4)).
  { eapply JK_step; [exact J8| |apply keeps_wait; cbn [c_wait dk4]; discriminate]. apply (J_client cl_should srv_lim dk4 dk5 ds4).
    - exact (K_final cl_should dk4 head_q [gq] r414head smug_t CKeep ltac:(left; reflexivity) eq_refl Cs1 ltac:(vm_compute; reflexivity)).
    - exists []. rewrite app_nil_r. reflexivity.
    - apply fin_same. }
  assert (Cs2 : ClientSays (c_role cl_should) (c_end dk5) (req_method gq) (c_in dk5) (CRead smug_r [] CKeep)).
  { cbn [c_role c_end c_in cl_should dk5]. apply CS_read. apply (resp_exec_sound rlenient false 200). vm_compute. reflexivity. }
  eapply JK_step; [exact J9| |apply keeps_wait; cbn [c_wait dk5]; discriminate]. apply (J_client cl_should srv_lim dk5 dk6 ds4).
  - exact (K_final cl_should dk5 gq [] smug_r [] CKeep ltac:(left; reflexivity) eq_refl Cs2 ltac:(vm_compute; reflexivity)).
  - exists []. rewrite app_nil_r. reflexivity.
  - apply fin_same.
Qed.

Theorem keeps_not_enough : exists c d k s,
  obeys (c_lv c) Should /\ JRunK c d jfresh (k, s) /\ ~ BodyAgrees k s /\ ~ StrictAttrib k s.
Proof.
  assert (NF : ~ Framings dk6 ds4).
  { intros F. pose proof (F 0 (Refused 414 as_get) as_get head_q eq_refl eq_refl eq_refl) as E. vm_compute in E. discriminate E. }
  assert (Rr : RespRead dk6 1 smug_r) by (cbn [RespRead c_got dk6 In]; tauto).
  assert (Nd : forall r, ~ RespDecided ds4 1 r).
  { intros r (ws & N & _). vm_compute in N. discriminate N. }
  assert (NSt : ~ StrictAttrib dk6 ds4) by (intros H; destruct (H 1 smug_r Rr) as (q & r & _ & D & _); exact (Nd r D)).
  exists cl_should, srv_lim, dk6, ds4.
  split; [exact I|]. split; [exact head_desync_keeps|].
  split; [intros B; exact (NF (proj2 (framings_body_rule dk6 ds4) B))|exact NSt].
Qed.

(** And the body rule on its own does not either: the HS274 run has
    [HeadKnown], so it has [BodyAgrees], and attribution still fails --
    there the client is the one that drops bytes. *)
Theorem body_rule_not_enough : exists c d k s,
  ~ obeys (c_lv c) Should /\ JRun c d jfresh (k, s) /\ BodyAgrees k s /\ live k /\ ~ StrictAttrib k s.
Proof.
  destruct head_known_not_attrib as (c & d & k & s & R & Hk & Lv & _ & _ & _ & _ & _ & _ & _ & NSt & _ & _ & _ & Nb).
  exists c, d, k, s. split; [exact Nb|]. split; [exact R|].
  split; [exact (head_known_body_agrees c d k s R Hk)|]. split; [exact Lv|exact NSt].
Qed.

(** HS-F140: neither obligation implies the other, as two corollaries to
    quote.  The first is read off the HS291 run, the second follows from
    [local_obligations_strict]: were the HS274 run one that keeps, that
    run would have strict attribution, and it does not. *)
Corollary jrunk_not_body : ~ (forall c d k s, JRunK c d jfresh (k, s) -> BodyAgrees k s).
Proof.
  intros H. destruct keeps_not_enough as (c & d & k & s & _ & J & Nb & _). exact (Nb (H c d k s J)).
Qed.

Corollary body_not_jrunk : ~ (forall c d k s, JRun c d jfresh (k, s) -> BodyAgrees k s -> JRunK c d jfresh (k, s)).
Proof.
  intros H. destruct body_rule_not_enough as (c & d & k & s & _ & R & B & _ & NSt).
  exact (NSt (local_obligations_strict c d k s (H c d k s R B) B)).
Qed.
