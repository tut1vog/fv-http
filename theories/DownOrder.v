(** * U1: the downgrade write order is the stream commit order

    [CrossId.h3x_h1_identity] took [CrossId.DowngradeOrder] as a premise:
    the i-th write a downgrading front end makes on its HTTP/1.1 back-end
    connection is a translation of the i-th stream it committed.  This
    file removes that premise ([docs/trusted-base.md], item U1).

    [H3XF] is [InstIdent.H3X] with the front end's output: the commit
    step of a stream is also its forwarding step, and it appends to the
    write list [ws] one write [w] related to the stream by the front
    end's translation [fwd c sid x w] (QPACK state at commit, stream,
    stream bytes, write).  Nothing else writes.  Of this run:

    - [h3xf_h3x]: forgetting the writes gives an [H3X] run, so every
      theorem about [H3X] holds of it;
    - [h3xf_log]: the commit log and the writes run in step: the log's
      streams are the commit list, and its k-th entry is translated into
      the k-th write ([Forall2]), in either profile;
    - [h3xf_downgrade_order]: in the store-and-forward profile, one write
      per committed stream and [DowngradeOrder] holds, with the
      translation read off [fwd];
    - [h3xf_h1_identity]: [CrossId.h3x_h1_identity] without the
      [DowngradeOrder] premise;
    - [ngx_h3_writes], [ngx_h3_downgrade]: with nginx's HTTP/3 to HTTP/1.1
      translation ([NgxH2Pair.ngx_v2_fwd NgxH3.ngx3_section] on the
      decoded field section and the DATA frames), under nginx's
      configuration conditions, every write is in
      [NgxH2Pair.ngx_h3_front] -- the class the [pair_h3_ngx_*] theorems
      are about -- and the order theorem holds;
    - [h2f_downgrade_order], [h2f_h1_identity]: the same for HTTP/2,
      over [H2ReachF], [InstIdent.H2Reach] with the writes of the frame
      step that commits a stream;
    - [downgrade_order_not_free]: the premise was not vacuous: the same
      writes, in another order, fail [DowngradeOrder].

    What stays a model assumption ([docs/trusted-base.md]): that the
    front end forwards a stream when it commits it, on one back-end
    connection, and writes nothing else on it -- the shape of [H3XF]'s
    commit step.  The order is no longer assumed; it follows. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec ReqFwd CompSpec CompIdent CompRefine InstIdent InstH1 CrossId.
From FvHttp Require H3Wire H3Msg QpackH3 Qpack H2Msg NgxH3 NgxH2Pair H1Ser Pair Abnf Grammar.
Import ListNotations.

Section H3XF.
  Variables (lim : nat) (early : bool) (reject : nat -> bool) (mp : H2Msg.mprofile).
  Variables (qpf : Qpack.qprofile) (sget : nat -> option field) (promised : nat).
  (** The front end's translation: QPACK state at commit, stream id,
      stream bytes, the write it makes. *)
  Variable fwd : QpackH3.qconn -> nat -> Bytes.bytes -> qwrite -> Prop.

  Inductive H3XF : nat -> list nat -> list nat -> list nat -> QpackH3.qconn -> (nat -> Bytes.bytes) ->
                   list (nat * QpackH3.qconn * Bytes.bytes) -> list qwrite -> Prop :=
  | F0 t : H3XF 0 [] [] [] (QpackH3.qc0 t) (fun _ => []) [] []
  | FFrame n sk dr cm c rb log ws sid (d : Bytes.bytes) (fin : bool) :
      H3XF n sk dr cm c rb log ws -> sid mod 4 = 0 -> sid / 4 < lim -> ~ In sid sk ->
      H3XF (Nat.max n (S (sid / 4))) (sk ++ (if fin then [sid] else [])) dr cm c (upd rb sid (rb sid ++ d)) log ws
  | FAll n sk dr cm c rb log ws sid :
      H3XF n sk dr cm c rb log ws -> In sid sk -> ~ In sid dr -> H3XF n sk (dr ++ [sid]) cm c rb log ws
  | FQpack n sk dr cm c rb log ws ev c' :
      H3XF n sk dr cm c rb log ws -> QpackH3.qc_step qpf sget promised c ev = Some c' ->
      H3XF n sk dr cm c' rb log ws
  | FCommit n sk dr cm c rb log ws sid w :
      H3XF n sk dr cm c rb log ws -> In sid (h3_opened n) -> ~ In sid cm ->
      commit_ok early reject mp c dr rb sid -> fwd c sid (rb sid) w ->
      H3XF n sk dr (cm ++ [sid]) c rb (log ++ [(sid, c, rb sid)]) (ws ++ [w]).

  Theorem h3xf_h3x n sk dr cm c rb log ws :
    H3XF n sk dr cm c rb log ws -> H3X lim early reject mp qpf sget promised n sk dr cm c rb log.
  Proof.
    induction 1; [apply X0|eapply XFrame|eapply XAll|eapply XQpack|eapply XCommit]; eauto.
  Qed.

  Definition ent_sid (e : nat * QpackH3.qconn * Bytes.bytes) : nat := fst (fst e).
  Definition ent_fwd (e : nat * QpackH3.qconn * Bytes.bytes) (w : qwrite) : Prop :=
    fwd (snd (fst e)) (fst (fst e)) (snd e) w.

  Theorem h3xf_log n sk dr cm c rb log ws :
    H3XF n sk dr cm c rb log ws -> map ent_sid log = cm /\ Forall2 ent_fwd log ws.
  Proof.
    induction 1 as [t| | | |n sk dr cm c rb log ws sid w R [IH1 IH2] Io Nc Ok Fw]; auto.
    split.
    - rewrite map_app, IH1. reflexivity.
    - apply Forall2_app; [exact IH2|]. constructor; [exact Fw|constructor].
  Qed.

  Lemma forall2_nth_error {A B} (P : A -> B -> Prop) l1 l2 i b :
    Forall2 P l1 l2 -> nth_error l2 i = Some b -> exists a, nth_error l1 i = Some a /\ P a b.
  Proof.
    intros F. revert i. induction F as [|a0 b0 l1 l2 Hp F IH]; intros [|i] E; cbn in E; try discriminate.
    - injection E as <-. exists a0. split; [reflexivity|exact Hp].
    - exact (IH i E).
  Qed.

  (** The translation, as [DowngradeOrder] takes it. *)
  Definition fwd_tr (s : nat) (x : Bytes.bytes) (w : qwrite) : Prop := exists c0, fwd c0 s x w.

  Theorem h3xf_downgrade_order n sk dr cm c rb log ws :
    early = false -> H3XF n sk dr cm c rb log ws ->
    length ws = length cm /\ DowngradeOrder fwd_tr cm rb ws.
  Proof.
    intros Ea R. destruct (h3xf_log _ _ _ _ _ _ _ _ R) as [Hm Hf].
    destruct (h3x_inv lim early reject mp qpf sget promised _ _ _ _ _ _ _ (h3xf_h3x _ _ _ _ _ _ _ _ R))
      as (_ & _ & I3).
    assert (Lw : length ws = length cm)
      by (rewrite <- Hm, length_map; symmetry; exact (Forall2_length Hf)).
    split; [exact Lw|]. split; [lia|].
    intros i w Ew. destruct (forall2_nth_error _ _ _ _ _ Hf Ew) as ([[s c0] x] & El & Hw).
    assert (Es : nth i cm 0 = s).
    { apply nth_error_nth. rewrite <- Hm, nth_error_map, El. reflexivity. }
    rewrite Es. destruct (I3 s c0 x (nth_error_In _ _ El)) as (_ & _ & C).
    rewrite Ea in C. destruct C as (_ & _ & ->). exists c0. exact Hw.
  Qed.

  (** [CrossId.h3x_h1_identity] with the order proved instead of assumed:
      the remaining premises are the HTTP/1.1 class of the writes and the
      back end's origin record. *)
  Theorem h3xf_h1_identity {O} (org : nat -> O) conn q fuel n sk dr cm c rb log ws (orgsB : nat -> O) :
    early = false ->
    H3XF n sk dr cm c rb log ws ->
    Forall qw_ok ws ->
    (forall i, i < length (h1_read O conn orgsB q fuel ws) -> orgsB i = org (nth i cm 0)) ->
    let r := h1_read O conn orgsB q fuel ws in
    length ws = length cm /\
    Full _ _ _ _ _ _ W_h1 (fun _ => True) r (h1_sent O conn (fun i => org (nth i cm 0)) ws) /\
    IdPreserving (fun i => i < length r) (fun i => nth i cm 0) /\
    forall i a, nth_error r i = Some a ->
      exists s w, nth_error cm i = Some s /\ nth_error ws i = Some w /\
        lr_org a = org s /\ fwd_tr s (rb s) w /\ lr_content a = h1_content (qw_full w) /\
        In s (h3_opened n) /\ In s dr /\
        exists c0 q0, In (s, c0, rb s) log /\
          H3Msg.h3_outcome_q reject (QpackH3.dq_conn s c0) mp true (rb s) = H3Msg.OAccept q0 /\
          H3Msg.h3_outcome_q reject (QpackH3.dq_conn s c) mp true (rb s) = H3Msg.OAccept q0.
  Proof.
    intros Ea R Hws Ag. destruct (h3xf_downgrade_order _ _ _ _ _ _ _ _ Ea R) as [Lw D].
    split; [exact Lw|].
    exact (h3x_h1_identity lim early reject mp qpf sget promised org fwd_tr conn q fuel n sk dr cm c rb log ws orgsB
             Ea (h3xf_h3x _ _ _ _ _ _ _ _ R) Hws D Ag).
  Qed.
End H3XF.

(** ** Commit order as a list relation

    [DowngradeOrder] is implied by a position-wise relation between the
    commit list and the writes. *)
Lemma forall2_downgrade_order (tr : nat -> Bytes.bytes -> qwrite -> Prop) cm rb ws :
  Forall2 (fun s w => tr s (rb s) w) cm ws -> length ws = length cm /\ DowngradeOrder tr cm rb ws.
Proof.
  intros F. assert (L : length ws = length cm) by (symmetry; exact (Forall2_length F)).
  split; [exact L|]. split; [lia|]. intros i w Ew.
  destruct (forall2_nth_error _ _ _ _ _ F Ew) as (s & Es & H).
  rewrite (nth_error_nth _ _ 0 Es). exact H.
Qed.

(** ** HTTP/2

    [H2ReachF] is [InstIdent.H2Reach] with the writes: the frame step that
    commits a stream (at most one, [committed_by]) also writes its
    translation [fwd c' s w], at the connection state [c'] after the
    frame. *)
Section H2F.
  Variables (p : H2State.sprofile) (r : H2State.role) (limit : nat) (early : bool).
  Variable fwd : H2State.conn -> nat -> qwrite -> Prop.

  Inductive H2ReachF : H2State.conn -> list nat -> list nat -> list nat -> list nat -> list nat -> list qwrite -> Prop :=
  | HF0 : H2ReachF H2State.conn0 [] [] [] [] [] []
  | HFStep c al en hb rs cm ws f res c' nw : H2ReachF c al en hb rs cm ws ->
      H2State.conn_recv p r limit c f = res -> survives res c' ->
      Forall2 (fwd c') (committed_by early c' (en ++ ended_by c c' f) (hb_next hb f res) (rs ++ reset_by f res) cm f) nw ->
      H2ReachF c' (al ++ opened_by c c' f) (en ++ ended_by c c' f) (hb_next hb f res)
        (rs ++ reset_by f res)
        (cm ++ committed_by early c' (en ++ ended_by c c' f) (hb_next hb f res) (rs ++ reset_by f res) cm f)
        (ws ++ nw).

  Theorem h2f_h2 c al en hb rs cm ws :
    H2ReachF c al en hb rs cm ws -> H2Reach p r limit early c al en hb rs cm.
  Proof. induction 1; [apply HR0|eapply HRStep]; eauto. Qed.

  Definition fwd2_tr (s : nat) (_ : Bytes.bytes) (w : qwrite) : Prop := exists c, fwd c s w.

  Theorem h2f_downgrade_order c al en hb rs cm ws (rb : nat -> Bytes.bytes) :
    H2ReachF c al en hb rs cm ws -> length ws = length cm /\ DowngradeOrder fwd2_tr cm rb ws.
  Proof.
    intros R. apply forall2_downgrade_order.
    induction R as [|c al en hb rs cm ws f res c' nw R IH Ec Sv Fw]; [constructor|].
    apply Forall2_app; [exact IH|]. clear IH R.
    induction Fw as [|s w l1 l2 H _ IH]; constructor; [exists c'; exact H|exact IH].
  Qed.

  (** The HTTP/2 counterpart of [h3xf_h1_identity]. *)
  Theorem h2f_h1_identity {O} (org : nat -> O) conn q fuel c al en hb rs cm ws (orgsB : nat -> O) :
    H2ReachF c al en hb rs cm ws ->
    Forall qw_ok ws ->
    (forall i, i < length (h1_read O conn orgsB q fuel ws) -> orgsB i = org (nth i cm 0)) ->
    let r := h1_read O conn orgsB q fuel ws in
    length ws = length cm /\
    Full _ _ _ _ _ _ W_h1 (fun _ => True) r (h1_sent O conn (fun i => org (nth i cm 0)) ws) /\
    IdPreserving (fun i => i < length r) (fun i => nth i cm 0) /\
    forall i a, nth_error r i = Some a ->
      exists s w, nth_error cm i = Some s /\ nth_error ws i = Some w /\
        lr_org a = org s /\ fwd2_tr s [] w /\ lr_content a = h1_content (qw_full w) /\ In s al.
  Proof.
    intros R Hws Ag rr. destruct (h2f_downgrade_order _ _ _ _ _ _ _ (fun _ => []) R) as [Lw [_ Hd]].
    pose proof (h1_full_indep O conn (fun i => org (nth i cm 0)) orgsB q fuel ws Hws Ag) as F.
    destruct (h2_downgrade_id p r limit early 0 _ _ _ _ _ _ (h2f_h2 _ _ _ _ _ _ _ R)) as [Inj Dom].
    assert (Lr : length rr <= length ws).
    { apply full_iff in F as [B _]. apply prefix_by_length in B. unfold h1_sent in B.
      rewrite imap_length, ends_length in B. exact B. }
    split; [exact Lw|]. split; [exact F|]. split.
    - intros i j Li Lj E. apply Inj; [lia|lia|exact E].
    - intros i a Ea'. pose proof Ea' as Ei. apply nth_error_h1_read in Ei as [_ Eo].
      assert (Li : i < length rr) by (apply nth_error_Some; congruence).
      destruct (Forall2_nth_l _ _ _ (prefix_by_k _ _ _ F) i a Ea') as (b & Eb & He & Hm).
      apply nth_error_firstn_some in Eb.
      destruct (nth_error_h1_sent _ _ _ _ _ _ Eb) as (w & e & Ew & ->).
      assert (Lc : i < length cm) by lia.
      exists (nth i cm 0), w. split; [apply nth_error_nth'; exact Lc|]. split; [exact Ew|].
      split; [rewrite Eo; exact (Ag i Li)|]. split; [exact (Hd i w Ew)|].
      split; [destruct Hm as (Hc & _); cbn in Hc; symmetry; exact Hc|].
      exact (Dom i Lc).
  Qed.
End H2F.

(** ** nginx's HTTP/3 to HTTP/1.1 translation

    At commit, nginx decodes the stream's field section with the QPACK
    state of the connection, reads it with [NgxH3.ngx3_section], and
    writes [NgxH2Pair.ngx_v2_fwd] of it and the DATA frames' content.
    [hostv], [buffering] and [part] are the configuration; [chunked] is
    left free, as in [NgxH2Pair]. *)
Definition ngx_h3_fwd (reject : nat -> bool) (hostv : Bytes.bytes) (buffering : bool)
           (part : Bytes.bytes -> list Bytes.bytes)
           (c0 : QpackH3.qconn) (s : nat) (x : Bytes.bytes) (w : qwrite) : Prop :=
  exists m hs chunked,
    H3Wire.h3_front reject true x = H3Wire.NOk m /\
    QpackH3.dq_conn s c0 0 (H3Wire.n_header m) = H3Msg.QdOk hs /\
    NgxH2Pair.ngx_v2_fwd NgxH3.ngx3_section hostv buffering part hs chunked (concat (H3Wire.n_data m)) = Some w.

Section Ngx.
  Variables (lim : nat) (early : bool) (reject : nat -> bool) (mp : H2Msg.mprofile).
  Variables (qpf : Qpack.qprofile) (sget : nat -> option field) (promised : nat).
  Variables (hostv : Bytes.bytes) (buffering : bool) (part : Bytes.bytes -> list Bytes.bytes).
  (** nginx's configuration conditions ([Pair.ngx_front]). *)
  Hypothesis Hhost : H1Ser.field_ok (Pair.host_hdr hostv) && Abnf.matchb Grammar.host_value hostv = true.
  Hypothesis Hpart : forall b, concat (part b) = b.

  Let F := ngx_h3_fwd reject hostv buffering part.

  Theorem ngx_h3_writes n sk dr cm c rb log ws :
    H3XF lim early reject mp qpf sget promised F n sk dr cm c rb log ws -> Forall NgxH2Pair.ngx_h3_front ws.
  Proof.
    intros R. destruct (h3xf_log _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as [_ Hf].
    clear R. induction Hf as [|e w l1 l2 Hw _ IH]; constructor; [|exact IH].
    destruct Hw as (m & hs & chunked & _ & _ & Ew).
    exists hostv, buffering, part, hs, chunked, (concat (H3Wire.n_data m)).
    split; [exact Ew|]. split; [exact Hhost|]. intros _. apply Hpart.
  Qed.

  Theorem ngx_h3_downgrade n sk dr cm c rb log ws :
    early = false -> H3XF lim early reject mp qpf sget promised F n sk dr cm c rb log ws ->
    Forall NgxH2Pair.ngx_h3_front ws /\ Forall NgxH2Pair.qw_ok_ws ws /\
    length ws = length cm /\ DowngradeOrder (fwd_tr F) cm rb ws.
  Proof.
    intros Ea R. pose proof (ngx_h3_writes _ _ _ _ _ _ _ _ R) as W.
    split; [exact W|]. split; [exact (Forall_impl _ NgxH2Pair.ngx_h3_front_ws W)|].
    exact (h3xf_downgrade_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ea R).
  Qed.
End Ngx.

(** ** The premise was not free

    Two committed streams, each translated to a write that names it; the
    same two writes in the other order are not in commit order. *)
Definition tag_w (s : nat) : qwrite := mkQw (fun _ => []) (repeat x00 s) [] [] QLen [].

Theorem downgrade_order_not_free :
  let tr := fun s (_ : Bytes.bytes) w => w = tag_w s in
  let cm := [0; 4] in
  DowngradeOrder tr cm (fun _ => []) [tag_w 0; tag_w 4] /\
  ~ DowngradeOrder tr cm (fun _ => []) [tag_w 4; tag_w 0].
Proof.
  cbn. split.
  - split; [cbn; lia|]. intros [|[|[|i]]] w E; cbn in E; try discriminate; injection E as <-; reflexivity.
  - intros [_ H]. specialize (H 0 (tag_w 4) eq_refl). cbn in H. discriminate H.
Qed.

(** ** U1b: commits and writes scheduled apart

    [H3XF] writes at the commit step itself (U1a).  [QSched pool cm pend
    wr]: commits and writes are separate events; a commit appends the
    stream to the commit list [cm] and to the pending queue [pend], a
    write takes a pending stream and appends it to the written list
    [wr].  With [pool = false] the write takes the oldest pending stream
    (one FIFO queue in front of one connection); with [pool = true] it
    may take any pending stream (independent workers, or a pool handing
    streams to whichever connection is free).  The commit list is
    arbitrary here, so the results hold for the commit list of any
    [H3X] or [H2Reach] run.

    - [qsched_fifo]: FIFO keeps [cm = wr ++ pend], so the written
      streams are a prefix of the commit list and, with each write a
      translation of its stream, [DowngradeOrder] holds
      ([qsched_fifo_order]);
    - [qsched_pool_breaks]: with a pool, two commits can be written in
      the other order, and [DowngradeOrder] fails.

    Which of the two a real front end is, and how its connection pool
    assigns streams to connections, is outside the model (U1c,
    [docs/trusted-base.md] X8). *)
Inductive QSched (pool : bool) : list nat -> list nat -> list nat -> Prop :=
| QS0 : QSched pool [] [] []
| QSCommit cm pend wr s : QSched pool cm pend wr -> QSched pool (cm ++ [s]) (pend ++ [s]) wr
| QSWrite cm p1 s p2 wr : QSched pool cm (p1 ++ s :: p2) wr -> (pool = true \/ p1 = []) ->
    QSched pool cm (p1 ++ p2) (wr ++ [s]).

Theorem qsched_fifo cm pend wr : QSched false cm pend wr -> cm = wr ++ pend.
Proof.
  induction 1 as [|cm pend wr s _ IH|cm p1 s p2 wr _ IH D]; [reflexivity| |].
  - rewrite IH, app_assoc. reflexivity.
  - destruct D as [D|D]; [discriminate D|subst p1]. rewrite IH, <- app_assoc. reflexivity.
Qed.

Theorem qsched_fifo_order (tr : nat -> Bytes.bytes -> qwrite -> Prop) rb cm pend wr ws :
  QSched false cm pend wr -> Forall2 (fun s w => tr s (rb s) w) wr ws -> DowngradeOrder tr cm rb ws.
Proof.
  intros Q F. apply qsched_fifo in Q. subst cm.
  destruct (forall2_downgrade_order tr wr rb ws F) as [L [_ D]].
  split; [rewrite length_app; lia|]. intros i w E.
  assert (Li : i < length wr) by (rewrite <- L; apply nth_error_Some; congruence).
  rewrite app_nth1 by exact Li. exact (D i w E).
Qed.

Theorem qsched_pool_breaks :
  QSched true [0; 4] [] [4; 0] /\
  ~ DowngradeOrder (fun s (_ : Bytes.bytes) w => w = tag_w s) [0; 4] (fun _ => []) [tag_w 4; tag_w 0].
Proof.
  split; [|exact (proj2 downgrade_order_not_free)].
  pose proof (QSCommit true _ _ _ 0 (QS0 true)) as Q1. cbn in Q1.
  pose proof (QSCommit true _ _ _ 4 Q1) as Q2. cbn in Q2.
  pose proof (QSWrite true _ [0] 4 [] [] Q2 (or_introl eq_refl)) as Q3. cbn in Q3.
  exact (QSWrite true _ [] 0 [] [4] Q3 (or_introl eq_refl)).
Qed.
