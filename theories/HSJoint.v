(** * HS172-HS180 (file HSJoint): the SD 1.0 request boundary on the protocol line's connection

    HS-IV-E put one exchange's relations in the premises.  This file does
    the same for a whole connection: the premise is [HFConn.JRun], a run of
    the protocol line's client and server on one connection, and the
    conclusion is HS's: no SD 1.0 chain smuggling.  Nothing is composed by
    [HSMain.gexec] here.

    The two sides of the carrier are read off the two ends separately:

    - [WriteSpan k i a b] is the client's own account: the [i]-th request
      it sent occupies the octets [[a, b)] of the stream it wrote
      ([HFClientConn.client_texts] gives that stream, [HFSeq.Texts] the
      earlier requests' octets).
    - [ReadSpan d s i a b] is the server's own account: before its [i]-th
      log entry it had consumed [a] octets of what arrived
      ([HFSeq.Sequence] on its own log), and that entry's read stopped at
      [b] (its own remainder).

    Neither definition mentions the other end.  That the two agree is the
    theorem, not an assumption:

    - [conn_span_sent] (HS174): a log entry that took a request has a
      request of the client's at the same place ([HFConn.conn_requests]).
    - [conn_span_match] (HS175): the two spans for one place are the same
      interval ([HFMulti.conn_request_text], with [sequence_reading_det]
      to pin the server's split).
    - [conn_obs] (HS176): the SD 1.0 hop of a run.  Its cut positions
      [ncut] are a function of the stream the client wrote, computed by
      the specification's own reader, so no span is assumed anywhere;
      [conn_write_at] and [conn_read_at] prove that both ends' actual
      spans are those positions.
    - [conn_obs_si] (HS177): that hop has [StructIntegrity], and its
      recipient messages are [Exclusive].
    - [hs_conn_no] (HS178): no chain smuggling on a run of the connection,
      with [JRun] as the only premise.
    - [hs_conn_nonvacuous] (HS179): two pipelined GETs, read and answered,
      give a hop with two writers and two readers.
    - [hs_conn_final] (HS180): the statement, and what it leaves out.

    What is not covered: the response direction (the carrier's recipient
    messages are the server's reads of requests, nothing downstream),
    refusals that consume octets without taking a request (they are simply
    not recipient messages here), proxies rewriting what they forward, and
    anything about several connections. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti
  HSDomain HSMain HSOct HSTrip HFDuplexEx HFMultiEx.
Import ListNotations.

(** ** The server's own split is determined *)

Lemma sequence_reading_det px lim lv x l y1 y2 :
  Sequence px lim lv x l Reading y1 -> Sequence px lim lv x l Reading y2 -> y1 = y2.
Proof.
  intros H1. remember Reading as m eqn:Em. revert y2 Em.
  induction H1 as [x|x|x q r c l m z R G H IH|x q r c R|x st a r l m z F P H IH|x st a F|x st a F|x a|x q Hq];
    intros y2 Em H2; try discriminate Em.
  - inversion H2; subst; reflexivity.
  - inversion H2; subst; try congruence.
    match goal with
    | [ R0 : Req lenient_req x q ?r0 _, H8 : Sequence px lim lv ?r0 l Reading y2 |- _ ] =>
        destruct (req_one_cut _ _ _ _ _ _ _ _ _ R R0) as [Er _];
        rewrite <- Er in H8; exact (IH _ eq_refl H8)
    end.
  - inversion H2; subst; try congruence.
    match goal with
    | [ P0 : PassedBy px x ?r0, H8 : Sequence px lim lv ?r0 l Reading y2 |- _ ] =>
        assert (Erp : r = r0) by
          exact (passed_one _ _ _ (passed_by_passed _ _ _ P) (passed_by_passed _ _ _ P0));
        rewrite <- Erp in H8; exact (IH _ eq_refl H8)
    end.
Qed.

(** ** The two accounts *)

Definition WriteSpan (k : cconn) (i a b : nat) : Prop :=
  exists u ui q cl rest, nth_error (c_sent k) i = Some q /\
    c_out k ++ c_left k = u ++ ui ++ rest /\
    Texts (firstn i (c_sent k)) u /\ ReqOctets strict ui q cl /\
    a = length u /\ b = length u + length ui.

Definition ReadSpan (d : scfg) (s : sconn) (i a b : nat) : Prop :=
  exists u y q' r c',
    s_all s = u ++ y /\
    Sequence (k_proxy d) (k_lim d) (k_lv d) (s_all s) (firstn i (s_log s)) Reading y /\
    nth_error (s_log s) i = Some (Took q') /\
    Req lenient_req y q' r c' /\
    a = length u /\ b = length (s_all s) - length r.

(** ** HS174: a read of a request is at a place the client wrote one *)

Theorem conn_span_sent c d k s i a b : JRun c d jfresh (k, s) -> ReadSpan d s i a b ->
  exists q, nth_error (c_sent k) i = Some q.
Proof.
  intros R (u & y & q' & r & c' & _ & _ & N & _).
  destruct (conn_requests _ _ _ _ _ _ R N) as (q & Nq & _). exists q. exact Nq.
Qed.

(** ** HS175: the two accounts give the same interval *)

Theorem conn_span_match c d k s i a b a' b' : JRun c d jfresh (k, s) ->
  ReadSpan d s i a b -> WriteSpan k i a' b' -> a = a' /\ b = b'.
Proof.
  intros R (u & y & q' & r & c' & Es & Sq & N & Rq & -> & ->)
           (u' & ui' & q0 & cl' & rest & Nq0 & Ec & T' & U' & -> & ->).
  destruct (conn_ends _ _ _ _ R) as (_ & _ & (bb & B) & _).
  destruct (conn_split _ _ _ _ _ _ R N) as (u1 & y1 & E1 & T1 & Sq1 & _).
  assert (Ey : y = y1) by exact (sequence_reading_det _ _ _ _ _ _ _ Sq Sq1).
  subst y1.
  assert (Eu : u = u1) by (rewrite Es in E1; exact (app_inv_tail _ _ _ E1)).
  subst u1.
  assert (Eall : c_out k ++ c_left k = u ++ (y ++ bb ++ c_left k))
    by (rewrite B, Es, <- !app_assoc; reflexivity).
  assert (Euu : u = u').
  { apply (texts_unique (firstn i (c_sent k)) u u' (y ++ bb ++ c_left k) (ui' ++ rest) T1 T').
    rewrite <- Eall. exact Ec. }
  subst u'.
  destruct (conn_request_text _ _ _ _ _ _ _ R N Nq0)
    as (u0 & ui0 & y0 & r0 & cl0 & c'0 & E0 & T0 & U0 & Rq0 & Ey0).
  assert (Eu0 : u = u0).
  { apply (texts_unique (firstn i (c_sent k)) u u0 y y0 T1 T0). rewrite <- Es. exact E0. }
  subst u0.
  assert (Eyy : y = y0) by (rewrite Es in E0; exact (app_inv_head _ _ _ E0)).
  subst y0.
  rewrite Eyy in Rq.
  destruct (req_one_cut _ _ _ _ _ _ _ _ _ Rq0 Rq) as [Er _]. subst r0.
  split; [reflexivity|].
  assert (Erest : ui' ++ rest = ui0 ++ (r ++ bb ++ c_left k)).
  { apply (app_inv_head u). rewrite <- Ec, Eall, Eyy, <- !app_assoc. reflexivity. }
  destruct U' as [_ RU']. destruct U0 as [_ RU0].
  pose proof (RU' rest) as X1. pose proof (RU0 (r ++ bb ++ c_left k)) as X2.
  rewrite Erest in X1.
  destruct (req_one_cut _ _ _ _ _ _ _ _ _ X1 X2) as [Erst _].
  assert (Eui : ui' = ui0) by (rewrite Erst in Erest; exact (app_inv_tail _ _ _ Erest)).
  rewrite Eui, Es, Eyy, !length_app. lia.
Qed.

(** Every place the client sent a request at has a write span. *)
Lemma conn_write_span c d k s i q : JRun c d jfresh (k, s) -> nth_error (c_sent k) i = Some q ->
  exists a b, WriteSpan k i a b.
Proof.
  intros R Nq. destruct (conn_ends _ _ _ _ R) as (R1 & _ & _ & _).
  destruct (texts_nth _ _ _ _ (client_texts _ _ R1) Nq) as (u0 & ui & rest & cl & Ev & T0 & Ui).
  exists (length u0), (length u0 + length ui), u0, ui, q, cl, rest.
  split; [exact Nq|]. split; [exact Ev|]. split; [exact T0|]. split; [exact Ui|]. auto.
Qed.

(** ** HS176: the observation of a connection run on the SD 1.0 carrier

    The carrier is the byte offset of the stream the client writes.  The
    cut positions are a function of that stream alone: [ncut x n] runs the
    specification's own reader [n] times over [x], so no span is assumed.
    [conn_read_at] below proves that the server's actual reads land on
    exactly these positions. *)
Fixpoint ncut (x : bytes) (n : nat) : nat :=
  match n with
  | 0 => 0
  | S m => match spec strict x with
           | OAccept _ rest _ => (length x - length rest) + ncut rest m
           | _ => 0
           end
  end.

Lemma ncut_cons u q c v n : ReqOctets strict u q c -> ncut (u ++ v) (S n) = length u + ncut v n.
Proof.
  intros [Ne R]. destruct (spec_complete _ _ _ _ _ (R v)) as (r' & c' & Hs & _).
  cbn [ncut]. rewrite Hs, length_app.
  replace (length u + length v - length v) with (length u) by lia. reflexivity.
Qed.

Lemma skipn_cons_nth (l : list request) i q : nth_error l i = Some q -> skipn i l = q :: skipn (S i) l.
Proof.
  revert l. induction i as [|i IH]; intros [|a l] N; cbn in N; try discriminate N.
  - injection N as ->. reflexivity.
  - cbn [skipn]. exact (IH l N).
Qed.

Lemma firstn_cons_nth (l : list request) i q : nth_error l i = Some q -> firstn (S i) l = firstn i l ++ [q].
Proof.
  revert l. induction i as [|i IH]; intros [|a l] N; cbn in N; try discriminate N.
  - injection N as ->. reflexivity.
  - rewrite !firstn_cons. rewrite (IH l N). reflexivity.
Qed.

(** Where the first [i] requests of a list of texts end. *)
Lemma texts_ncut qs v : Texts qs v -> forall i, i <= length qs ->
  exists u w, v = u ++ w /\ Texts (firstn i qs) u /\ Texts (skipn i qs) w /\ ncut v i = length u.
Proof.
  induction 1 as [|q u c qs v U T IH]; intros i Li.
  - cbn in Li. assert (i = 0) as -> by lia. exists [], []. cbn [firstn skipn ncut app length].
    split; [reflexivity|]. split; [apply X_none|]. split; [apply X_none|reflexivity].
  - destruct i as [|j].
    + exists [], (u ++ v). cbn [firstn skipn ncut length app].
      split; [reflexivity|]. split; [apply X_none|].
      split; [exact (X_cons _ _ _ _ _ U T)|reflexivity].
    + cbn [length] in Li. destruct (IH j ltac:(lia)) as (u1 & w1 & Ev & T1 & T2 & Ec).
      exists (u ++ u1), w1. rewrite firstn_cons, skipn_cons.
      split; [rewrite Ev, app_assoc; reflexivity|].
      split; [exact (X_cons _ _ _ _ _ U T1)|].
      split; [exact T2|].
      rewrite (ncut_cons _ _ _ _ _ U), Ec, length_app. reflexivity.
Qed.

Lemma texts_ncut_lt qs v i : Texts qs v -> i < length qs -> ncut v i < ncut v (S i).
Proof.
  intros T. revert i. induction T as [|q u c qs v U T IH]; intros i Li; cbn [length] in Li.
  - lia.
  - destruct i as [|j].
    + rewrite (ncut_cons _ _ _ _ 0 U). cbn [ncut].
      destruct U as [Ne _]. destruct u as [|b u]; [contradiction|cbn [length]; lia].
    + rewrite (ncut_cons _ _ _ _ j U), (ncut_cons _ _ _ _ (S j) U).
      pose proof (IH j ltac:(lia)). lia.
Qed.

Lemma texts_ncut_mono qs v i j : Texts qs v -> i < j -> j <= length qs -> ncut v i < ncut v j.
Proof.
  intros T. revert i. induction j as [|j IHj]; intros i Lij Lj; [lia|].
  destruct (Nat.eq_dec i j) as [E|Ne]; [subst i; apply (texts_ncut_lt qs v j T); lia|].
  assert (Lj' : j < length qs) by lia.
  pose proof (IHj i ltac:(lia) ltac:(lia)). pose proof (texts_ncut_lt qs v j T Lj'). lia.
Qed.

(** The log entries that are requests the server read. *)
Definition took_ix (l : list entry) : list nat :=
  filter (fun i => match nth_error l i with Some (Took _) => true | _ => false end) (List.seq 0 (length l)).

Lemma took_ix_took l i : In i (took_ix l) -> exists q, nth_error l i = Some (Took q).
Proof.
  unfold took_ix. rewrite filter_In. intros [_ E].
  destruct (nth_error l i) as [[q|st m|m]|]; try discriminate E. exists q. reflexivity.
Qed.

Lemma took_ix_nodup l : NoDup (took_ix l).
Proof. apply NoDup_filter, List.seq_NoDup. Qed.

(** HS176: the hop of a connection run.  Writer [i] is the [i]th request
    the client sent, over the bytes of its text; reader [j] is the [j]th
    request the server took, over the bytes it read for it. *)
Definition conn_w_at (X : bytes) (ix : list nat) : list (wmsg nat) :=
  map (fun i => WM i (ncut X i) (iv (ncut X i) (ncut X (S i)))) ix.
Definition conn_w (X : bytes) (n : nat) : list (wmsg nat) := conn_w_at X (List.seq 0 n).
Definition conn_r (X : bytes) (ix : list nat) : list (rmsg nat) :=
  map (fun i => RM (ncut X i) (iv (ncut X i) (ncut X (S i)))) ix.

Definition conn_obs (k : cconn) (s : sconn) : nat -> hop nat :=
  fun _ => Hop (conn_w (c_out k ++ c_left k) (length (c_sent k)))
               (conn_r (c_out k ++ c_left k) (took_ix (s_log s))).

(** ** HS175 (continued): the positions are the ones both sides use *)
Lemma texts_uncons q qs w : Texts (q :: qs) w ->
  exists ui rest cl, w = ui ++ rest /\ ReqOctets strict ui q cl /\ Texts qs rest.
Proof.
  intros T. remember (q :: qs) as l eqn:El.
  destruct T as [|q0 ui c0 qs0 rest U T0]; [discriminate El|].
  injection El as -> ->. exists ui, rest, c0. auto.
Qed.

Theorem conn_write_at c d k s i q : JRun c d jfresh (k, s) -> nth_error (c_sent k) i = Some q ->
  WriteSpan k i (ncut (c_out k ++ c_left k) i) (ncut (c_out k ++ c_left k) (S i)).
Proof.
  intros R N. destruct (conn_ends _ _ _ _ R) as (R1 & _). pose proof (client_texts _ _ R1) as T.
  assert (Li : i < length (c_sent k)) by (apply nth_error_Some; rewrite N; discriminate).
  destruct (texts_ncut _ _ T i ltac:(lia)) as (u & w & Ev & T1 & T2 & Ec).
  rewrite (skipn_cons_nth _ _ _ N) in T2.
  destruct (texts_uncons _ _ _ T2) as (ui & rest & cl & Ew & U & T3).
  destruct (texts_ncut _ _ T (S i) ltac:(lia)) as (u' & w' & Ev' & T1' & _ & Ec').
  rewrite (firstn_cons_nth _ _ _ N) in T1'.
  assert (Eu : u' = u ++ ui).
  { apply (texts_unique (firstn i (c_sent k) ++ [q]) u' (u ++ ui) w' rest T1'
             (texts_app _ _ _ _ _ T1 U)).
    rewrite <- Ev', Ev, Ew, app_assoc. reflexivity. }
  rewrite Ec, Ec', Eu, length_app.
  exists u, ui, q, cl, rest.
  split; [exact N|]. split; [rewrite Ev, Ew; reflexivity|].
  split; [exact T1|]. split; [exact U|]. split; reflexivity.
Qed.

Theorem conn_read_at c d k s i q' : JRun c d jfresh (k, s) -> nth_error (s_log s) i = Some (Took q') ->
  ReadSpan d s i (ncut (c_out k ++ c_left k) i) (ncut (c_out k ++ c_left k) (S i)).
Proof.
  intros R N. destruct (conn_requests _ _ _ _ _ _ R N) as (q & Nq & _).
  destruct (conn_split _ _ _ _ _ _ R N) as (u & y & Es & T & Sq & _).
  destruct (conn_request_text _ _ _ _ _ _ _ R N Nq) as (u0 & ui & y0 & r & cl & c' & Es0 & T0 & U0 & Rq & Ey).
  assert (Eu : u = u0) by (apply (texts_unique (firstn i (c_sent k)) u u0 y y0 T T0); rewrite <- Es, Es0; reflexivity).
  subst u0. assert (Ey0 : y = y0) by (rewrite Es in Es0; exact (app_inv_head _ _ _ Es0)).
  rewrite Ey0 in Sq.
  assert (RS : ReadSpan d s i (length u) (length (s_all s) - length r)).
  { exists u, y0, q', r, c'. split; [exact Es0|]. split; [exact Sq|]. split; [exact N|].
    split; [exact Rq|]. split; reflexivity. }
  destruct (conn_span_match _ _ _ _ _ _ _ _ _ R RS (conn_write_at _ _ _ _ _ _ R Nq)) as [Ea Eb].
  rewrite Ea, Eb in RS. exact RS.
Qed.

(** ** HS177: the hop has structural integrity, and its readers are exclusive *)
Theorem conn_obs_si c d k s : JRun c d jfresh (k, s) -> forall n,
  HopSI (conn_obs k s n) /\ Exclusive (hr (conn_obs k s n)).
Proof.
  intros R n. destruct (conn_ends _ _ _ _ R) as (R1 & _). pose proof (client_texts _ _ R1) as T.
  split.
  - intros m Hm. cbn [conn_obs hw hr] in *. unfold conn_w, conn_w_at, conn_r in *.
    apply in_map_iff in Hm as (i & <- & Ii).
    destruct (took_ix_took _ _ Ii) as (q' & Nq').
    destruct (conn_requests _ _ _ _ _ _ R Nq') as (q & Nq & _).
    assert (Li : i < length (c_sent k)) by (apply nth_error_Some; rewrite Nq; discriminate).
    eexists. split.
    + apply in_map_iff. exists i. split; [reflexivity|]. apply List.in_seq. lia.
    + split; [reflexivity|]. cbn. auto.
  - intros j1 j2 a b N1 N2 Ea. cbn [conn_obs hr] in N1, N2. unfold conn_r in N1, N2.
    rewrite nth_error_map in N1, N2.
    destruct (nth_error (took_ix (s_log s)) j1) as [i1|] eqn:I1; cbn in N1; [|discriminate N1].
    destruct (nth_error (took_ix (s_log s)) j2) as [i2|] eqn:I2; cbn in N2; [|discriminate N2].
    injection N1 as <-. injection N2 as <-. cbn in Ea.
    assert (Ei : i1 = i2).
    { destruct (Nat.lt_trichotomy i1 i2) as [L|[E|L]]; [|exact E|]; exfalso.
      - destruct (took_ix_took _ _ (nth_error_In _ _ I2)) as (q2 & N2).
        destruct (conn_requests _ _ _ _ _ _ R N2) as (q & Nq & _).
        assert (Li : i2 < length (c_sent k)) by (apply nth_error_Some; rewrite Nq; discriminate).
        pose proof (texts_ncut_mono _ _ i1 i2 T L ltac:(lia)). lia.
      - destruct (took_ix_took _ _ (nth_error_In _ _ I1)) as (q1 & N1).
        destruct (conn_requests _ _ _ _ _ _ R N1) as (q & Nq & _).
        assert (Li : i1 < length (c_sent k)) by (apply nth_error_Some; rewrite Nq; discriminate).
        pose proof (texts_ncut_mono _ _ i2 i1 T L ltac:(lia)). lia. }
    subst i2. apply (proj1 (NoDup_nth_error _) (took_ix_nodup (s_log s)) j1 j2).
    + apply nth_error_Some. rewrite I1. discriminate.
    + rewrite I1, I2. reflexivity.
Qed.

(** ** HS178: no smuggling on a connection run, with [JRun] as the only premise *)
Theorem hs_conn_no c d k s : JRun c d jfresh (k, s) -> ~ ChainSmuggling (conn_obs k s) 0.
Proof.
  intros R. apply (boundary_no_smuggling _ (conn_obs k s) 0).
  intros n _. exact (conn_obs_si _ _ _ _ R n).
Qed.

(** ** HS179: the theorem is not vacuous

    [HFMultiEx.two_done] is a run of two pipelined GETs, both read and both
    answered.  Its observation has two writers and two readers, over the two
    halves of the stream, and the server's reads are at those positions. *)
Lemma gu_octets : ReqOctets strict gu gq false.
Proof.
  split; [vm_compute; discriminate|].
  intros z. exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity)).
Qed.

Lemma ncut_one u q c : ReqOctets strict u q c -> ncut u 1 = length u.
Proof.
  intros U. rewrite <- (app_nil_r u), (ncut_cons _ _ _ _ 0 U).
  cbn [ncut]. rewrite length_app. cbn [length]. lia.
Qed.

Lemma two_stream : c_out two_k ++ c_left two_k = gu ++ gu.
Proof. unfold two_k. cbn [c_out c_left]. apply app_nil_r. Qed.

Lemma ncut_two_1 : ncut (gu ++ gu) 1 = length gu.
Proof. rewrite (ncut_cons _ _ _ _ 0 gu_octets). cbn [ncut]. lia. Qed.

Lemma ncut_two_2 : ncut (gu ++ gu) 2 = length gu + length gu.
Proof. rewrite (ncut_cons _ _ _ _ 1 gu_octets), (ncut_one _ _ _ gu_octets). reflexivity. Qed.

Theorem hs_conn_nonvacuous :
  JRun cl2 origin2 jfresh (two_k, two_s) /\
  length (hw (conn_obs two_k two_s 0)) = 2 /\
  hr (conn_obs two_k two_s 0) =
    [RM 0 (iv 0 (length gu)); RM (length gu) (iv (length gu) (length gu + length gu))] /\
  (forall i, i < 2 -> ReadSpan origin2 two_s i (ncut (gu ++ gu) i) (ncut (gu ++ gu) (S i))) /\
  ~ ChainSmuggling (conn_obs two_k two_s) 0.
Proof.
  destruct two_done as (Sy & _ & _). pose proof (steady_run _ _ _ Sy) as R.
  split; [exact R|].
  split.
  { cbn [conn_obs hw]. unfold conn_w, conn_w_at. rewrite length_map, List.length_seq.
    unfold two_k. cbn [c_sent length]. reflexivity. }
  split.
  { cbn [conn_obs hr]. unfold conn_r. rewrite two_stream.
    replace (took_ix (s_log two_s)) with [0; 1] by (vm_compute; reflexivity).
    cbn [map]. rewrite ncut_two_1, ncut_two_2. cbn [ncut]. reflexivity. }
  split.
  { intros i Li.
    assert (N : nth_error (s_log two_s) i = Some (Took gq))
      by (unfold two_s; cbn [s_log]; destruct i as [|[|i]]; cbn; [reflexivity..|lia]).
    pose proof (conn_read_at _ _ _ _ _ _ R N) as RS. rewrite two_stream in RS. exact RS. }
  exact (hs_conn_no _ _ _ _ R).
Qed.

(** ** HS180: the connection-level statement, and what it leaves out

    [hs_conn_final] collects what a run of the HF connection semantics
    gives: the SD 1.0 observation of the run has structural integrity and
    exclusive readers, there is no chain smuggling on it, and both
    directions of the byte accounting are the server's and the client's
    actual spans, not assumptions.

    It is about the request direction of one connection.  Responses are
    not in the observation ([HSBridge.npi_response_blind] still applies);
    a log entry the server refused contributes no reader
    ([conn_obs_refused]), so bytes consumed by a refusal are outside the
    carrier; a proxy that rewrites what it forwards, and more than one
    connection, are not covered. *)
Theorem hs_conn_final c d k s : JRun c d jfresh (k, s) ->
  (forall n, HopSI (conn_obs k s n) /\ Exclusive (hr (conn_obs k s n))) /\
  ~ ChainSmuggling (conn_obs k s) 0 /\
  (forall i q', nth_error (s_log s) i = Some (Took q') ->
     ReadSpan d s i (ncut (c_out k ++ c_left k) i) (ncut (c_out k ++ c_left k) (S i))) /\
  (forall i q, nth_error (c_sent k) i = Some q ->
     WriteSpan k i (ncut (c_out k ++ c_left k) i) (ncut (c_out k ++ c_left k) (S i))).
Proof.
  intros R. split; [exact (conn_obs_si _ _ _ _ R)|].
  split; [exact (hs_conn_no _ _ _ _ R)|].
  split; [intros i q' N; exact (conn_read_at _ _ _ _ _ _ R N)|].
  intros i q N. exact (conn_write_at _ _ _ _ _ _ R N).
Qed.

(** A refusal is no reader of the carrier. *)
Theorem conn_obs_refused (s : sconn) i st m : nth_error (s_log s) i = Some (Refused st m) ->
  ~ In i (took_ix (s_log s)).
Proof.
  intros N I. destruct (took_ix_took _ _ I) as (q & Nq). rewrite N in Nq. discriminate Nq.
Qed.

(** ** HS-F83: begun, written out, taken

    [HFClientConn.K_start] puts a request in [c_sent] with its text in
    [c_left], before any of it is written: [c_out] is what has gone out,
    [c_left] what has not.  So three places must be kept apart. *)
Definition Started (k : cconn) (i : nat) : Prop := i < length (c_sent k).
Definition Written (k : cconn) (i : nat) : Prop :=
  i < length (c_sent k) /\ ncut (c_out k ++ c_left k) (S i) <= length (c_out k).
Definition Taken (s : sconn) (i : nat) : Prop := exists q', nth_error (s_log s) i = Some (Took q').

Lemma written_started k i : Written k i -> Started k i.
Proof. intros [L _]. exact L. Qed.

(** A request the server took ends inside what has arrived. *)
Theorem conn_read_arrived c d k s i q' : JRun c d jfresh (k, s) -> nth_error (s_log s) i = Some (Took q') ->
  ncut (c_out k ++ c_left k) (S i) <= length (s_all s).
Proof.
  intros R N. destruct (conn_read_at _ _ _ _ _ _ R N) as (u & y & q0 & r & c0 & _ & _ & _ & _ & _ & Eb).
  lia.
Qed.

(** Hence inside what the client has actually written out. *)
Theorem conn_read_written c d k s i : JRun c d jfresh (k, s) -> Taken s i -> Written k i.
Proof.
  intros R (q' & N). destruct (conn_ends _ _ _ _ R) as (_ & _ & (b & B) & _).
  destruct (conn_requests _ _ _ _ _ _ R N) as (q & Nq & _).
  split; [apply nth_error_Some; rewrite Nq; discriminate|].
  pose proof (conn_read_arrived _ _ _ _ _ _ R N) as L.
  assert (Lb : length (s_all s) <= length (c_out k)) by (rewrite B, length_app; lia).
  lia.
Qed.

(** The observation that keeps only the requests whose text is out. *)
Definition written_ix (k : cconn) : list nat :=
  filter (fun i => Nat.leb (ncut (c_out k ++ c_left k) (S i)) (length (c_out k)))
         (List.seq 0 (length (c_sent k))).

Lemma written_ix_spec k i : In i (written_ix k) <-> Written k i.
Proof.
  unfold written_ix, Written. rewrite filter_In, List.in_seq. split.
  - intros [[_ L] E]. split; [lia|exact (proj1 (Nat.leb_le _ _) E)].
  - intros [L E]. split; [lia|exact (proj2 (Nat.leb_le _ _) E)].
Qed.

Definition conn_obs_out (k : cconn) (s : sconn) : nat -> hop nat :=
  fun _ => Hop (conn_w_at (c_out k ++ c_left k) (written_ix k))
               (conn_r (c_out k ++ c_left k) (took_ix (s_log s))).

Theorem conn_obs_out_si c d k s : JRun c d jfresh (k, s) -> forall n,
  HopSI (conn_obs_out k s n) /\ Exclusive (hr (conn_obs_out k s n)).
Proof.
  intros R n. split; [|exact (proj2 (conn_obs_si _ _ _ _ R n))].
  intros m Hm. cbn [conn_obs_out hw hr] in *. unfold conn_w_at, conn_r in *.
  apply in_map_iff in Hm as (i & <- & Ii).
  destruct (took_ix_took _ _ Ii) as (q' & Nq').
  assert (W : Written k i) by (apply (conn_read_written _ _ _ _ _ R); exists q'; exact Nq').
  eexists. split.
  - apply in_map_iff. exists i. split; [reflexivity|]. exact (proj2 (written_ix_spec k i) W).
  - split; [reflexivity|]. cbn. auto.
Qed.

Theorem hs_conn_out_no c d k s : JRun c d jfresh (k, s) -> ~ ChainSmuggling (conn_obs_out k s) 0.
Proof.
  intros R. apply (boundary_no_smuggling _ (conn_obs_out k s) 0).
  intros n _. exact (conn_obs_out_si _ _ _ _ R n).
Qed.

(** The three places are different: a run where a request has begun, its
    text is not out, and the server has taken nothing.  The strict
    observation drops it; [conn_obs] keeps it. *)
Definition one_k : cconn := mkCconn [] [] EOpen [gq] [gq] [] [] gu MSend.

Theorem conn_started_not_written :
  JRun cl2 origin2 jfresh (one_k, sfresh) /\
  Started one_k 0 /\ ~ Written one_k 0 /\ ~ Taken sfresh 0 /\
  length (hw (conn_obs one_k sfresh 0)) = 1 /\
  hw (conn_obs_out one_k sfresh 0) = [] /\
  hr (conn_obs_out one_k sfresh 0) = [].
Proof.
  assert (Jr : JRun cl2 origin2 jfresh (one_k, sfresh)).
  { refine (JR_step _ _ _ _ _ (JR_here _ _ _)
      (J_client cl2 origin2 cfresh one_k sfresh
        (K_start cl2 cfresh gq gu false eq_refl eq_refl eq_refl gu_octets
           ltac:(discriminate) ltac:(reflexivity)) _ (fin_same _ _ _ _))).
    exists []. reflexivity. }
  assert (Gne : 0 < length gu).
  { destruct gu_octets as [Ne _]. destruct gu as [|b u]; [contradiction|cbn [length]; lia]. }
  assert (Ec : ncut (c_out one_k ++ c_left one_k) 1 = length gu).
  { unfold one_k. cbn [c_out c_left app]. exact (ncut_one _ _ _ gu_octets). }
  split; [exact Jr|].
  split; [unfold Started, one_k; cbn [c_sent length]; lia|].
  split.
  { intros [_ L]. rewrite Ec in L. unfold one_k in L. cbn [c_out length] in L. lia. }
  split; [intros (q' & N); discriminate N|].
  split.
  { cbn [conn_obs hw]. unfold conn_w, conn_w_at. rewrite length_map, List.length_seq.
    unfold one_k. cbn [c_sent length]. reflexivity. }
  split.
  { cbn [conn_obs_out hw]. unfold conn_w_at, written_ix.
    replace (length (c_sent one_k)) with 1 by reflexivity. cbn [List.seq filter].
    rewrite Ec. unfold one_k at 2. cbn [c_out length].
    destruct (Nat.leb_spec (length gu) 0) as [L|_]; [lia|]. reflexivity. }
  reflexivity.
Qed.

(** ** HS-F85: the connection closed after both exchanges

    [HFMultiEx.two_closed] is the upstream fact that closing keeps both
    reads as they were; here the closed state is written out, so that the
    observation before and after the close can be compared. *)
Definition two_k_closed : cconn :=
  mkCconn (c_all two_k) (c_in two_k) (c_end two_k) (c_sent two_k) (c_wait two_k)
          (c_got two_k) (c_out two_k) (c_left two_k) MClosed.

Theorem hs_conn_closed :
  KStep cl2 two_k two_k_closed /\
  JRun cl2 origin2 jfresh (two_k_closed, two_s) /\
  c_mode two_k_closed = MClosed /\
  c_got two_k_closed = c_got two_k /\
  (forall i, i < 2 -> got_of i (c_got two_k_closed) = got_of i (c_got two_k)) /\
  conn_obs two_k_closed two_s = conn_obs two_k two_s /\
  conn_obs_out two_k_closed two_s = conn_obs_out two_k two_s /\
  ~ ChainSmuggling (conn_obs two_k_closed two_s) 0.
Proof.
  destruct two_done as (Sy & _ & _). pose proof (steady_run _ _ _ Sy) as R.
  assert (Ks : KStep cl2 two_k two_k_closed) by apply K_close.
  assert (Jr : JRun cl2 origin2 jfresh (two_k_closed, two_s)).
  { refine (JR_step _ _ _ _ _ R (J_client cl2 origin2 two_k two_k_closed two_s Ks _ (fin_same _ _ _ _))).
    destruct (conn_ends _ _ _ _ R) as (_ & _ & _ & B).
    exact (begins_trans _ _ _ (proj2 (kstep_out _ _ _ Ks)) B). }
  split; [exact Ks|]. split; [exact Jr|]. split; [reflexivity|]. split; [reflexivity|].
  split; [intros i _; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|].
  exact (hs_conn_no _ _ _ _ Jr).
Qed.

(** ** HS-F86: the observation holds no response data, by its own definition

    Nothing downstream can enter [conn_obs]: it reads the client's requests
    and written octets and the server's log, and nothing else.  Changing
    every response field of either state leaves the hop equal. *)
Theorem conn_obs_response_blind k a i0 e lg md du dn1 sd1 o1 l1 w1 dn2 sd2 o2 l2 w2 :
  conn_obs k (mkSconn a i0 e lg md du dn1 sd1 o1 l1 w1 [])
  = conn_obs k (mkSconn a i0 e lg md du dn2 sd2 o2 l2 w2 []).
Proof. reflexivity. Qed.

Theorem conn_obs_got_blind s ca ci ce st wt g1 g2 o lf md :
  conn_obs (mkCconn ca ci ce st wt g1 o lf md) s
  = conn_obs (mkCconn ca ci ce st wt g2 o lf md) s.
Proof. reflexivity. Qed.
