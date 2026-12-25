(** * HS-IV-H: the refusal path on a connection run (HS191 to HS200)

    HS-IV-G closed the response direction on runs whose server refused
    nothing ([HSAnswer.jrun_attrib]).  This file is about the path that
    was left out: what a refusal record is, where its octets come from,
    how many of them it consumes, and what that does to the two premises
    [HFMulti.Steady] and [HFMulti.Framings].

    Nothing here adds an execution model or an evaluation of its own: the
    refusal semantics are HF's ([HFServerRead.Refusal],
    [HFServerConn.MayRefuse], [HFDuplex.AnswersFor]) and the carrier is
    SD 1.0's, unchanged. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HFDuplexEx HFMultiEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** HS194: how many entries a log can hold

    In a sequence that is still [Reading], every entry consumed a whole
    message: a request that was taken ([Q_take]) or a refused message the
    server read past ([Q_pass]).  Both are nonempty, and on the octets of
    a client both end where one of its requests ends.  So a reading
    sequence has no more entries than the client has sent requests. *)
Lemma reading_count px lim lv qs v x l y b :
  Texts qs v -> v = x ++ b -> Sequence px lim lv x l Reading y -> length l <= length qs.
Proof.
  intros T. revert x l y b. induction T as [|q u c qs v U T IH]; intros x l y b E H.
  - symmetry in E. apply app_eq_nil in E as [-> _]. destruct l as [|a l]; [cbn [length]; lia|exfalso].
    apply reading_uncons in H. destruct H as (r & Hc & _). destruct a as [q|st a|a]; [| |destruct Hc].
    + destruct Hc as (c & R). apply req_octets in R as (u & Eu & Nu & _). symmetry in Eu. apply app_eq_nil in Eu as [-> _]. contradiction.
    + destruct (passed_by_cut _ _ _ Hc) as (u & Eu & Nu & _). symmetry in Eu. apply app_eq_nil in Eu as [-> _]. contradiction.
  - destruct l as [|a l]; [cbn [length]; lia|]. cbn [length].
    pose proof (proj2 U v) as R0. cbv beta in R0. rewrite E in R0.
    apply reading_uncons in H. destruct H as (r & Hc & K).
    assert (Ev : v = r ++ b).
    { destruct a as [q0|st a|a]; [| |destruct Hc].
      - destruct Hc as (c' & R). exact (proj1 (req_one_cut _ _ _ _ _ _ _ _ _ R0 (req_more _ _ _ _ _ b R))).
      - symmetry. exact (passed_end strict _ _ _ _ _ eq_refl R0 (passed_more _ _ b (passed_by_passed _ _ _ Hc))). }
    pose proof (IH _ _ _ _ Ev K) as IH0. lia.
Qed.

(** On a connection run: while the server is still reading, its log is no
    longer than the client's request list.  This needs [JRun] alone. *)
Theorem conn_log_reading c d k s : JRun c d jfresh (k, s) -> s_mode s = Reading ->
  length (s_log s) <= length (c_sent k).
Proof.
  intros R M. destruct (conn_ends _ _ _ _ R) as (R1 & R2 & (b & B) & _).
  pose proof (server_log _ _ R2) as Q. rewrite M in Q.
  refine (reading_count _ _ _ _ _ _ _ _ (b ++ c_left k) (client_texts _ _ R1) _ Q).
  rewrite B, <- app_assoc. reflexivity.
Qed.

(** And in general it holds one more at most: the last entry may be a
    refusal that consumed nothing ([Q_passing], [Q_stop]).  Every earlier
    entry is read in a sequence that is still [Reading]
    ([HFSeq.sequence_split]), so the count above bounds all but the last. *)
Theorem conn_log_bound c d k s : JRun c d jfresh (k, s) -> length (s_log s) <= S (length (c_sent k)).
Proof.
  intros R. destruct (length (s_log s)) as [|n] eqn:Ln; [lia|].
  assert (Na : exists a, nth_error (s_log s) n = Some a).
  { destruct (nth_error (s_log s) n) as [a|] eqn:E; [exists a; reflexivity|]. apply nth_error_None in E. lia. }
  destruct Na as (a & Na).
  destruct (conn_ends _ _ _ _ R) as (R1 & _ & (b & B) & _).
  destruct (conn_split _ _ _ _ _ _ R Na) as (u & y & _ & _ & K & _).
  assert (Le : length (firstn n (s_log s)) <= length (c_sent k)).
  { refine (reading_count _ _ _ _ _ _ _ _ (b ++ c_left k) (client_texts _ _ R1) _ K).
    rewrite B, <- app_assoc. reflexivity. }
  rewrite length_firstn, Nat.min_l in Le by lia. lia.
Qed.

(** ** HS195: how many responses can be decided *)

Theorem conn_done_log c d k s : JRun c d jfresh (k, s) -> s_done s <= length (s_log s).
Proof.
  intros R. destruct (conn_ends _ _ _ _ R) as (_ & R2 & _).
  destruct (conn_said _ _ _ _ R) as (h & u_ & _ & P).
  pose proof (said_done _ _ R2) as Ls. pose proof (replies_length _ _ _ _ P) as Lr.
  rewrite length_firstn in Lr. pose proof (Nat.le_min_r (s_done s) (length (s_log s))) as Lm. lia.
Qed.

Theorem conn_done_bound c d k s : JRun c d jfresh (k, s) -> s_done s <= S (length (c_sent k)).
Proof.
  intros R. pose proof (conn_done_log _ _ _ _ R). pose proof (conn_log_bound _ _ _ _ R). lia.
Qed.

Theorem conn_done_reading c d k s : JRun c d jfresh (k, s) -> s_mode s = Reading ->
  s_done s <= length (c_sent k).
Proof.
  intros R M. pose proof (conn_done_log _ _ _ _ R). pose proof (conn_log_reading _ _ _ _ R M). lia.
Qed.

(** ** HS192: what a refusal record is made of

    Three questions, each answered from HF's own definitions: where the
    status comes from, which octets it was decided on, and which octets it
    consumes. *)

(** The source.  A status in the log is either one the grammar permits
    here ([HFServerRead.Refusal]) or the answer to an input that ended
    with no request in it ([SS_incomplete]), and then it is 400 or 408. *)
Theorem refused_source lim lv x st : RefusedAt lim lv x st ->
  exists u y, x = u ++ y /\ (Refusal lim lv u st \/ (NoRequest u /\ (st = 400 \/ st = 408) /\ (Only400 u -> st = 400))).
Proof.
  intros (u & y & e & E & _ & S). exists u, y. split; [exact E|].
  remember (SRefuse (Some st)) as v eqn:Ev.
  destruct S as [q r c Rq|st0 F|Ee Mw|a0 Ne Nq Bg Da Do|Ee Bl]; try discriminate Ev.
  - assert (Es : st0 = st) by congruence. subst st0. left. exact F.
  - assert (Es : a0 = Some st) by congruence. subst a0. right. split; [exact Nq|]. split.
    + destruct Da as [D|[D|D]]; [discriminate D|injection D as ->; auto|injection D as ->; auto].
    + intros O. pose proof (Do O) as D. injection D as ->. reflexivity.
Qed.

(** The input range: the status was settled on a prefix of what had
    arrived, not on the whole of it. *)
Theorem refused_prefix lim lv x st : RefusedAt lim lv x st ->
  exists u y, x = u ++ y /\ RefusedAt lim lv u st.
Proof.
  intros (u & y & e & E & Bg & S). exists u, y. split; [exact E|]. exists u, [], e.
  split; [symmetry; apply app_nil_r|split; [exact Bg|exact S]].
Qed.

(** The consumption range: a refusal either reads past one whole message
    ([Q_pass], the connection goes on) or consumes nothing, and then it is
    the last entry and the server has stopped reading. *)
Theorem refused_span px lim lv x st a l m z :
  Sequence px lim lv x (Refused st a :: l) m z ->
  (exists r, PassedBy px x r /\ Sequence px lim lv r l m z) \/ (l = [] /\ z = x /\ m <> Reading).
Proof.
  intros H. remember (Refused st a :: l) as l0 eqn:E.
  destruct H as [x0|x0|x0 q r c l1 m0 z0 R G K|x0 q r c R|x0 st0 a0 r l1 m0 z0 F P K|x0 st0 a0 F|x0 st0 a0 F|x0 a0|x0 q0 Hq0];
    try discriminate E.
  - injection E as E1 E2. subst. left. exists r. split; [exact P|exact K].
  - injection E as E1 E2. subst. right. split; [reflexivity|]. split; [reflexivity|discriminate].
  - injection E as E1 E2. subst. right. split; [reflexivity|]. split; [reflexivity|discriminate].
Qed.

(** Nothing in [Sequence] ties the recorded octets of a refusal to the
    input: the record's method field is free there.  What constrains it is
    [HFServerConn.MayRefuse], through [HFDuplex.AnswersFor]. *)
Theorem refused_record_free px lim lv x st a a' l m z :
  Sequence px lim lv x (Refused st a :: l) m z -> Sequence px lim lv x (Refused st a' :: l) m z.
Proof.
  intros H. remember (Refused st a :: l) as l0 eqn:E.
  destruct H as [x0|x0|x0 q r c l1 m0 z0 R G K|x0 q r c R|x0 st0 a0 r l1 m0 z0 F P K|x0 st0 a0 F|x0 st0 a0 F|x0 a0|x0 q0 Hq0];
    try discriminate E.
  - injection E; intros; subst. exact (Q_pass _ _ _ _ _ a' _ _ _ _ F P K).
  - injection E; intros; subst. exact (Q_passing _ _ _ _ _ a' F).
  - injection E; intros; subst. exact (Q_stop _ _ _ _ _ a' F).
Qed.

(** ** HS193: the refusal record against the client's request

    The [i]-th refusal was made on octets that begin where the client's
    [i]-th request begins ([HFServerConn.log_refused_at] with
    [HFMulti.texts_nth]), so [HFDuplex.refused_method] applies: the method
    in the record is that request's, or else it is neither HEAD nor
    CONNECT. *)
Theorem conn_refused_text c d k s i st a q : JRun c d jfresh (k, s) ->
  nth_error (s_log s) i = Some (Refused st a) -> nth_error (c_sent k) i = Some q ->
  exists e x z ui cl rest, MayRefuse d e x st a /\ ReqOctets strict ui q cl /\ ui ++ rest = x ++ z.
Proof.
  intros R N Q. destruct (conn_ends _ _ _ _ R) as (R1 & R2 & (b & B) & _).
  destruct (conn_split _ _ _ _ _ _ R N) as (u & y & E & T & K & _).
  destruct (log_refused_at _ _ _ _ _ R2 N) as (e & x & z & y0 & M & K0 & Ey).
  pose proof (sequence_boundary _ _ _ _ _ _ _ _ _ _ _ K0 K eq_refl) as <-.
  destruct (texts_nth _ _ _ _ (client_texts _ _ R1) Q) as (u0 & ui & rest & cl & Ev & T0 & Ui).
  assert (Ex : u ++ (y0 ++ b ++ c_left k) = u0 ++ (ui ++ rest)) by (rewrite <- Ev, B, E, <- !app_assoc; reflexivity).
  pose proof (texts_unique _ _ _ _ _ T T0 Ex) as <-. apply app_inv_head in Ex.
  exists e, x, (z ++ b ++ c_left k), ui, cl, rest. split; [exact M|]. split; [exact Ui|].
  rewrite <- Ex, Ey, <- !app_assoc. reflexivity.
Qed.

Theorem conn_refused_method c d k s i st a q : JRun c d jfresh (k, s) ->
  nth_error (s_log s) i = Some (Refused st a) -> nth_error (c_sent k) i = Some q ->
  a = req_method q \/ (a <> s_HEAD /\ a <> s_CONNECT).
Proof.
  intros R N Q. destruct (conn_refused_text _ _ _ _ _ _ _ _ R N Q) as (e & x & z & ui & cl & rest & M & Ui & Ex).
  exact (refused_method _ _ _ _ _ _ _ Ui Ex (proj1 (proj2 M))).
Qed.

(** ** HS196: where [HFMulti.Framings] comes from

    [Framings] asks that the method the server framed its error response
    for agrees with the client's on being HEAD.  By HS193 the only way it
    can fail is a HEAD that was refused before its request-line could be
    read ([HFMultiEx.blind_head] is that case on concrete octets).  Where
    that does not happen, [Framings] needs no premise beyond [JRun]. *)
(** HS-O44c: the connection's own 408 is framed by the server too, and
    never for a HEAD ([HFServerConn.idle_framed]): [HeadKnown] asks of it
    that no HEAD is at its place. *)
Definition HeadKnown (k : cconn) (s : sconn) : Prop :=
  forall i a m q, nth_error (s_log s) i = Some a -> framed a = Some m -> nth_error (c_sent k) i = Some q ->
    req_method q = s_HEAD -> m = s_HEAD.

Theorem conn_framings c d k s : JRun c d jfresh (k, s) -> HeadKnown k s -> Framings k s.
Proof.
  intros R Hk i a m q N Fa Q.
  destruct (bytes_eqb (req_method q) s_HEAD) eqn:Eq.
  - apply bytes_eqb_eq in Eq. rewrite (Hk _ _ _ _ N Fa Q Eq). apply bytes_eqb_eq. reflexivity.
  - assert (Nm : m = req_method q \/ m <> s_HEAD).
    { destruct a as [q'|st m'|m']; cbn [framed] in Fa; [discriminate Fa| |]; injection Fa as <-.
      - destruct (conn_refused_method _ _ _ _ _ _ _ _ R N Q) as [->|(Na & _)]; auto.
      - destruct (conn_ends _ _ _ _ R) as (_ & R2 & _). destruct (log_idled _ _ _ R2 (nth_error_In _ _ N)) as (x & Bl & _ & Af).
        right. exact (proj1 (idle_framed _ _ Bl Af)). }
    destruct Nm as [->|Na]; [exact Eq|].
    destruct (bytes_eqb m s_HEAD) eqn:Ea; [|reflexivity]. apply bytes_eqb_eq in Ea. contradiction.
Qed.

(** HS-F93: and the other way round with no premise at all, so on a
    reachable run the two are the same condition.  What this round did is
    therefore not "[Framings] needs no premise": it is to have located
    exactly where [Framings] can fail. *)
Theorem framings_head_known k s : Framings k s -> HeadKnown k s.
Proof.
  intros F i a m q N Fa Q E. pose proof (F i a m q N Fa Q) as Eb. rewrite E in Eb.
  rewrite (proj2 (bytes_eqb_eq s_HEAD s_HEAD) eq_refl) in Eb.
  exact (proj1 (bytes_eqb_eq m s_HEAD) Eb).
Qed.

Theorem head_known_iff c d k s : JRun c d jfresh (k, s) -> (HeadKnown k s <-> Framings k s).
Proof.
  intros R. split; [exact (conn_framings _ _ _ _ R)|exact (framings_head_known _ _)].
Qed.

Corollary conn_framings_no_head c d k s : JRun c d jfresh (k, s) ->
  (forall i q, nth_error (c_sent k) i = Some q -> req_method q <> s_HEAD) -> Framings k s.
Proof.
  intros R Nh. apply (conn_framings _ _ _ _ R). intros i a m q N Fa Q E. destruct (Nh _ _ Q E).
Qed.

(** ** HS195: the count [HFMulti.Steady] asks for is not a fact of [JRun]

    [Steady] requires [s_done s <= length (c_sent k)] at every state of
    the run.  HS194 bounds it by one more than that, and the extra one is
    reached.  Since HS-O44 it is reached by the connection's own 408
    ([HFSeq.Idled]): no request has begun, the server has waited as long
    as it is prepared to ([k_late]), and it **decides** a 408 that ends
    the connection.  So [Steady] is still a restriction on runs, not
    something [JRun] gives.

    Before HS-O44 the witness was a 400 decided on no octets at all, after
    an orderly close the client never made ([SS_incomplete] with
    [W_end EFin]).  Neither step is a step any more: zero octets are not an
    incomplete request ([HFServerRead.idle_no_400]), and [EFin] at the
    server needs the client to have ended its sending ([HFConn.JStep]).

    Two things the witness does **not** show.  The client here sent
    nothing, so there is no response of its own to misattribute: the
    premise cannot be discharged in general, which is not the same as
    attribution failing (HS-O42).  And the count that passes the bound is
    of **decided** groups: in the state below [s_out] is still empty and
    the octets sit in [s_left] (HS-F95, [done_can_pass_sent]). *)
Definition origin_late : scfg := mkScfg false true no_limits Should (fun _ => True).
Definition ref_s2 (m : bytes) : sconn := mkSconn [] [] EOpen [Idled m] Halted true 0 [] [] [] WOpen [].
Definition ref_s3 (m : bytes) : sconn :=
  mkSconn [] [] EOpen [Idled m] Halted true 1 [[bare_answer 408]] [] (rser (bare_answer 408)) WLast [].

Theorem ref_run : exists c d m, JRun c d jfresh (cfresh, ref_s3 m).
Proof.
  destruct (answers_for ([] : bytes)) as (m & Am).
  assert (R2 : SRun origin_late sfresh (ref_s2 m)).
  { eapply SR_step; [apply SR_here|].
    refine (W_take origin_late sfresh (Idled m) Halted [] true eq_refl _ _).
    - apply R1_idle. reflexivity.
    - apply E_idle; [reflexivity|exact I|exact Am]. }
  assert (R3 : SRun origin_late sfresh (ref_s3 m)).
  { eapply SR_step; [exact R2|].
    refine (W_answer origin_late (ref_s2 m) (Idled m) [bare_answer 408] (rser (bare_answer 408)) CClose true
              eq_refl eq_refl eq_refl _ _ _ _ _ _ _).
    - exists (bare_answer 408), false. split; [reflexivity|]. split; [reflexivity|].
      apply bare_refusal. cbn [In]. tauto.
    - discriminate.
    - intros _. reflexivity.
    - intros _ _. reflexivity.
    - intros _ _. vm_compute. reflexivity.
    - intros D. discriminate D.
    - intros D. discriminate D. }
  exists cl2, origin_late, m.
  apply (lift_server cl2 origin_late cfresh sfresh (ref_s3 m) R3); [exists []; reflexivity|apply fin_same].
Qed.

(** HS-F95: what that run has done and what it has not.  The server has
    **decided** a response group ([s_done] and [s_said] grew) and holds its
    octets in [s_left]; its written stream [s_out] is still empty.  So the
    count that passes the bound is the count of decided groups, not of
    octets that went out. *)
Theorem done_can_pass_sent : exists c d k s,
  JRun c d jfresh (k, s) /\ c_sent k = [] /\ length (s_log s) = 1 /\ s_done s = 1 /\
  s_out s = [] /\ s_left s <> [] /\ ~ Steady c d (k, s).
Proof.
  destruct ref_run as (c & d & m & J). exists c, d, cfresh, (ref_s3 m).
  split; [exact J|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [vm_compute; discriminate|].
  intros St. pose proof (steady_done _ _ _ _ St) as L. cbn [c_sent cfresh length] in L.
  cbn [s_done ref_s3] in L. lia.
Qed.

(** So the bound of HS194 is reached: a log can hold one entry more than
    the client has requests, and that entry can be answered. *)
Corollary log_can_pass_sent : exists c d k s,
  JRun c d jfresh (k, s) /\ length (s_log s) = S (length (c_sent k)).
Proof.
  destruct done_can_pass_sent as (c & d & k & s & J & Ek & El & _).
  exists c, d, k, s. split; [exact J|]. rewrite El, Ek. reflexivity.
Qed.

(** ** HS-F94: what the witness settles about necessity

    On that same run the response attribution holds — both of its
    quantifiers are empty, since the client recorded no response and owns
    none — while [Steady] and [NoRefusal] both fail.  So neither is
    necessary for attribution **run by run over the whole domain**.  The
    conclusion rests on an empty quantifier: it says nothing about runs
    where the client did read a response, nor about a condition that would
    make every permitted run safe (HS-O41a to HS-O41c). *)
Theorem resp_integrity_without_steady : exists c d k s,
  JRun c d jfresh (k, s) /\ RespAttrib k s /\ RespExact k s /\
  ~ Steady c d (k, s) /\ ~ NoRefusal s /\ c_owner k = 0 /\ c_got k = [].
Proof.
  destruct ref_run as (c & d & m & J). exists c, d, cfresh, (ref_s3 m).
  split; [exact J|].
  split; [intros i r' I0; destruct I0|].
  split; [intros i L; vm_compute in L; lia|].
  split.
  { intros St. pose proof (steady_done _ _ _ _ St) as L.
    cbn [c_sent cfresh length] in L. cbn [s_done ref_s3] in L. lia. }
  split; [intros N; destruct (N 0 _ eq_refl) as (q & X); discriminate X|].
  split; reflexivity.
Qed.

(** ** HS198: where a run can part from the client's request list

    Every entry beyond the client's requests is the connection's own 408
    ([HFSeq.Idled], HS-O44c), is the last one, sits exactly at index
    [length (c_sent k)], and the server has stopped reading there.  So the
    deviation of HS195 is the only one.  Before HS-O44 that entry was a
    refusal; a refusal is now always about a request that has begun, and
    so has a request of the client's at its place ([HFMulti.conn_asked]). *)
Theorem conn_log_extra c d k s i a : JRun c d jfresh (k, s) ->
  nth_error (s_log s) i = Some a -> length (c_sent k) <= i ->
  exists m, a = Idled m /\ i = length (c_sent k) /\ S i = length (s_log s) /\ s_mode s <> Reading.
Proof.
  intros R N L. pose proof (conn_log_bound _ _ _ _ R) as Lb.
  assert (Li : i < length (s_log s)) by (apply nth_error_Some; rewrite N; discriminate).
  destruct a as [q'|st m|m]; [exfalso; pose proof (conn_asked _ _ _ _ _ _ R N eq_refl); lia|exfalso; pose proof (conn_asked _ _ _ _ _ _ R N eq_refl); lia|].
  exists m. destruct (conn_ends _ _ _ _ R) as (_ & R2 & _).
  destruct (sequence_idled_last _ _ _ _ _ _ _ _ _ (server_log _ _ R2) N) as [Ls M].
  split; [reflexivity|]. split; [lia|]. split; [exact Ls|]. rewrite M. discriminate.
Qed.

(** The two cases for the count, with nothing left open between them. *)
Theorem conn_done_cases c d k s : JRun c d jfresh (k, s) ->
  s_done s <= length (c_sent k) \/
  (s_done s = S (length (c_sent k)) /\ s_mode s <> Reading /\
   exists m, nth_error (s_log s) (length (c_sent k)) = Some (Idled m)).
Proof.
  intros R. destruct (Nat.le_gt_cases (s_done s) (length (c_sent k))) as [L|L]; [left; exact L|right].
  pose proof (conn_done_bound _ _ _ _ R) as Lb. pose proof (conn_done_log _ _ _ _ R) as Ld.
  pose proof (conn_log_bound _ _ _ _ R) as Ll.
  assert (Ei : exists a, nth_error (s_log s) (length (c_sent k)) = Some a).
  { destruct (nth_error (s_log s) (length (c_sent k))) as [a|] eqn:E; [exists a; reflexivity|].
    apply nth_error_None in E. lia. }
  destruct Ei as (a & Na).
  destruct (conn_log_extra _ _ _ _ _ _ R Na (Nat.le_refl _)) as (m & -> & _ & El & Mo).
  split; [lia|]. split; [exact Mo|]. exists m. exact Na.
Qed.

(** ** HS197 and HS199: the response direction with [Framings] discharged

    [HSAnswer] needed [Steady] and [Framings].  By HS196 the second one
    follows from the run as soon as no HEAD was refused blind, so the
    response results hold with [HeadKnown] in its place. *)
Theorem resp_attrib_head c d k s : Steady c d (k, s) -> HeadKnown k s ->
  RespAttrib k s /\ RespExact k s.
Proof.
  intros Sy Hk. exact (resp_attrib_steady _ _ _ _ Sy (conn_framings _ _ _ _ (steady_run _ _ _ Sy) Hk)).
Qed.

Theorem resp_stages_head c d k s i : Steady c d (k, s) -> HeadKnown k s -> reads k -> i < c_owner k ->
  HFMulti.Decided s i /\ HFMulti.Begun s i /\ HFMulti.Written s i /\ (exists r, RespRead k i r).
Proof.
  intros Sy Hk Rk L. exact (resp_stages _ _ _ _ _ Sy (conn_framings _ _ _ _ (steady_run _ _ _ Sy) Hk) Rk L).
Qed.

Theorem resp_group_span_head c d k s i : Steady c d (k, s) -> HeadKnown k s -> reads k -> i < c_owner k -> i < s_done s ->
  exists a b, RespSpan k s i a b /\ a <= b.
Proof.
  intros Sy Hk Rk L Ld. exact (resp_group_span _ _ _ _ _ Sy (conn_framings _ _ _ _ (steady_run _ _ _ Sy) Hk) Rk L Ld).
Qed.

(** ** HS200: both directions of one run, side by side

    The request direction needs nothing but the run (HS-IV-F).  The
    response direction needs [HeadKnown], which is about refusals only,
    and either [Steady] or a run whose server refused nothing. *)
Theorem hs_conn_answer c d k s : JRun c d jfresh (k, s) -> HeadKnown k s ->
  ~ ChainSmuggling (conn_obs k s) 0 /\ Framings k s /\
  length (s_log s) <= S (length (c_sent k)) /\ s_done s <= S (length (c_sent k)) /\
  (NoRefusal s -> RespAttrib k s /\ RespExact k s) /\
  (Steady c d (k, s) -> RespAttrib k s /\ RespExact k s).
Proof.
  intros R Hk. split; [exact (hs_conn_no _ _ _ _ R)|].
  split; [exact (conn_framings _ _ _ _ R Hk)|].
  split; [exact (conn_log_bound _ _ _ _ R)|].
  split; [exact (conn_done_bound _ _ _ _ R)|].
  split; [intros N; exact (jrun_attrib _ _ _ _ R N)|].
  intros Sy. exact (resp_attrib_head _ _ _ _ Sy Hk).
Qed.
