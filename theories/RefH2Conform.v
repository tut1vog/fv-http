(** The final HTTP/2 entries hold of every run of the HTTP/2 programs,
    whatever the other side sends and however the octets are cut. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFH2Fields HFH2Frames HFH2Message HFH2Push HFH2Control HFH2State HFH2AuditSession
  RefH2 RefH2Message RefH2Watch RefH2Run.
From FvHttp Require Import H2Enc RefAim.
From FvHttp Require HFTranslateTarget HFH2Compression HFH2ControlSync HFHpackAudit HFH2DebtHistory.
Import ListNotations.

(** Everything below speaks of one log [l] of frames, whose octets are
    the octets of the run. *)
Record H2Conforms who (out inn : bytes) (l : list packet) : Prop := {
  (** The octets: this side's preface and frames, and what of the
      peer's input was read. *)
  h2_out : exists x, out = prefix who ++ x /\ carried x (side Local l) [];
  h2_in : side Remote l = [] \/ exists x rest, inn = prefix (other who) ++ x /\ carried x (side Remote l) rest;
  (** Every frame, in order, passes the envelope, the field-block and
      compression decoder, the settings exchange and the stream states. *)
  h2_frames : exists w, Kept who (judge who) l w /\
    HFH2Compression.reachable who lim (HFH2Compression.Pair (w_ctl w) (w_in w)) /\
    (exists acts s, HFHpackAudit.sequence lim (sending_side who) HFHpackAudit.start acts s /\ s (sending_side who) = w_out w) /\
    HFH2State.history who blank (streams_of w) /\
    match who with Client => HFH2AuditSession.run open_limits HFH2AuditSession.start (w_seen w) (w_snap w) | Server => True end /\
    (** Field sections this side sent. *)
    (forall i op fs, In (Frame Local i (Fields op fs)) (w_seen w) ->
      exists k, match who,k with Client,Request _ | Server,Response _ => True | _,_ => False end /\ HFH2Fields.send base k fs) /\
    (** A stream that has carried messages and is closed has carried one
        whole exchange. The server's answer is the one its service gives. *)
    (forall i, (exists o, In o (w_seen w) /\ frame_on i o) -> view (streams_of w) i = Closed ->
      exists m st rq rp, HFH2Message.exchange base [] i m st rq rp (half (asking who) (w_seen w)) (half (replying who) (w_seen w)) /\
        judge who m (body (project i (half (asking who) (w_seen w)))) st (body (project i (half (replying who) (w_seen w)))) = true);
  (** Flow control, over the same frames. *)
  h2_flow : exists items, filter framed items = map as_item l /\ HFH2DebtHistory.sender_complies HFH2DebtHistory.fresh items;
  (** Each SETTINGS and PING is answered, in order. *)
  h2_answers : exists due, flat_map wanted l = flat_map given l ++ due }.

Lemma kept_whole who l w : Kept who (judge who) l w -> forall i, (exists o, In o (w_seen w) /\ frame_on i o) -> view (streams_of w) i = Closed ->
  exists m st rq rp, HFH2Message.exchange base [] i m st rq rp (half (asking who) (w_seen w)) (half (replying who) (w_seen w)) /\
    judge who m (body (project i (half (asking who) (w_seen w)))) st (body (project i (half (replying who) (w_seen w)))) = true.
Proof.
  intros K i F C. destruct (proj2 (kept_over _ _ _ _ K i F) C) as (a & s & O).
  apply over_exchange in O as (m & st & rq & rp & [N [Q R]] & A & E1 & E2 & _). unfold request_of, reply_of in *.
  exists m, st, rq, rp. unfold HFH2Message.exchange. rewrite E1, E2. split; [split; [exact N|split; [exact Q|exact R]]|exact A].
Qed.

Theorem mux_conforms m0 t m : opened m0 -> runs m0 t m -> m_phase m <> Failed ->
  exists l, H2Conforms (m_who m) (wrote t ++ k_left (m_link m)) (came t) l.
Proof.
  intros O R F. destruct (runs_held _ _ _ O R) as [[(l & K & S & H)] A B]. specialize (B F). exists l. constructor.
  - rewrite A. exact S.
  - rewrite B. destruct (k_magic _); [left; tauto|]. destruct H as (x & X & C). right. eauto.
  - exists (k_watch (m_link m)). split; [exact K|]. split; [exact (kept_settings _ _ _ _ K)|]. split; [exact (kept_table _ _ _ _ K)|].
    split; [exact (kept_streams _ _ _ _ K)|]. split; [destruct (m_who m); [exact (kept_session _ _ _ K)|exact I]|].
    split; [exact (kept_sections _ _ _ _ K)|exact (kept_whole _ _ _ K)].
  - destruct (kept_flow _ _ _ _ K) as (items & X & _ & Y). eauto.
  - eexists. eapply kept_answers; eauto.
Qed.

(** Nothing is read before all earlier output is written, and by then no
    answer to a SETTINGS or PING is outstanding. *)
Theorem mux_prompt m0 t m : opened m0 -> runs m0 t m -> mux_next m = H2Read -> k_left (m_link m) = [].
Proof. unfold mux_next. intros _ _. destruct (m_phase m), (k_left _); try discriminate; try reflexivity. Qed.

(** A failed run has written nothing that was not released earlier: the
    connection is simply dropped. *)
Theorem mux_stops m o : m_phase m = Failed -> mux_did m o = m /\ mux_next m = H2Broken.
Proof. unfold mux_did, mux_next. intros ->. auto. Qed.
Theorem mux_failed m0 t m : opened m0 -> runs m0 t m -> m_phase m = Failed ->
  exists l x w, Kept (m_who m) (judge (m_who m)) l w /\ wrote t ++ k_left (m_link m) = prefix (m_who m) ++ x /\ carried x (side Local l) [].
Proof.
  intros O R _. destruct (runs_held _ _ _ O R) as [[(l & K & (x & X & C) & _)] A _]. exists l, x, (k_watch (m_link m)).
  rewrite A. auto.
Qed.

(** ** What the client reports *)
Definition answered_as (ij : nat * h2_job) (r : nat * nat * bytes) os :=
  let '(i,(m,_,_,b)) := ij in let '(j,st,c) := r in j = i /\
  exists prefix ex rest s rq rp, os = prefix ++ ex ++ rest /\
    HFH2AuditSession.session_exchange open_limits base prefix i m st rq rp ex s /\
    body (project i (half Local os)) = b /\ body (project i (half Remote os)) = c.
Lemma told_answer app l w ij r : Kept Client app l w -> told (w_snap w) (w_seen w) ij r = true -> answered_as ij r (w_seen w).
Proof.
  intros K T. destruct ij as [i [[[m a] p] b]], r as [[j st] c]. cbn [told] in T. rewrite !andb_true_iff in T.
  destruct T as [[[[[[[[J V] N] M] _] _] Bq] S] Bp]. apply Nat.eqb_eq in J. apply bytes_eqb_eq in Bq, Bp. split; [exact J|].
  assert (F : exists o, In o (w_seen w) /\ frame_on i o).
  { destruct (request_of Client i (w_seen w)) as [|e k] eqn:Q; [discriminate|]. unfold request_of in Q.
    apply project_in in Q as (u & I). apply half_in in I. eexists. split; [exact I|]. do 2 eexists. reflexivity. }
  assert (C : view (streams_of w) i = Closed).
  { unfold shut, streams_of in *. destruct (view (streams (w_snap w)) i); (reflexivity || discriminate). }
  destruct (proj2 (kept_over _ _ _ _ K i F) C) as (a1 & s & O). pose proof (ov_prefix _ _ _ _ _ _ O) as (z & E & _).
  destruct (over_exchange _ _ _ _ _ _ O) as (_ & _ & _ & _ & _ & _ & E1 & E2 & _).
  destruct (over_session _ _ _ _ _ O) as (pre & ex & m' & st' & rq & rp & E3 & X & L1 & d & L2 & L3).
  rewrite E1, L1 in M. rewrite E2, L2 in S. apply bytes_eqb_eq in M. apply Nat.eqb_eq in S. subst m' st' a1.
  exists pre, ex, z, s, rq, rp. split; [now rewrite E, app_assoc|]. split; [rewrite S in X; exact X|]. auto.
Qed.
Theorem mux_reports m0 t m rs : opened m0 -> runs m0 t m -> mux_next m = H2Report rs -> m_who m = Client ->
  Forall2 (fun ij r => answered_as ij r (w_seen (k_watch (m_link m)))) (numbered 1 (m_jobs m)) rs.
Proof.
  intros O R N W.
  assert (G : m_phase m = Done -> m_show m = [] \/ all_told (w_snap (k_watch (m_link m))) (w_seen (k_watch (m_link m))) (numbered 1 (m_jobs m)) (m_show m) = true).
  { clear N W rs. induction R as [|t m w n R IH N L|t m y R IH N|t m R IH N|t m rs R IH N].
    - destruct O as [O|(js & O)]; [unfold mux_server in O|unfold mux_client in O; destruct (h2_open _); [|discriminate]; destruct (strip _ _); [|discriminate]];
        destruct (say _ _ _ _); try discriminate; try (destruct (aims _ _); [|discriminate]); injection O as <-; discriminate.
    - unfold mux_did. destruct (m_phase m) eqn:P; cbn; rewrite ?P; auto; discriminate.
    - unfold mux_did. destruct (m_phase m) eqn:P; rewrite ?P; auto. destruct (k_left _); [|discriminate].
      destruct (mux_step m y) as [v|] eqn:S; [|discriminate]. intros D0. right.
      destruct (step_facts _ _ _ S) as [(_ & J & _) _ _ _ _ _ (o & _ & Q)]. rewrite D0 in Q. rewrite J. tauto.
    - unfold mux_did. destruct (m_phase m) eqn:P; rewrite ?P; auto. destruct (m_who m); cbn; auto.
    - intros _. now left. }
  unfold mux_next in N. destruct (m_phase m) eqn:P; [destruct (k_left _); discriminate| |discriminate].
  destruct (k_left _); [|discriminate]. destruct (m_show m) as [|r l] eqn:S; [discriminate|]. injection N as <-.
  destruct (G eq_refl) as [G1|T]; [discriminate|]. destruct (runs_held _ _ _ O R) as [[(lg & K & _)] _ _]. rewrite W in K.
  revert T. generalize (numbered 1 (m_jobs m)) (r :: l). induction l0 as [|j js IH]; intros [|x xs] T; try discriminate; constructor.
  - cbn [all_told] in T. apply andb_true_iff in T as [T _]. eapply told_answer; eauto.
  - cbn [all_told] in T. apply andb_true_iff in T as [_ T]. auto.
Qed.

(** ** Where the client's requests go *)
Lemma hear_seen fuel who app : forall x w v r, hear_frames fuel who app x w = Some (v,r) -> exists os, w_seen v = w_seen w ++ os.
Proof.
  induction fuel as [|n IH]; intros x w v r H; cbn [hear_frames] in H; [discriminate|].
  destruct (HFH2Envelope.extract _ _) as [| |h pl rest]; [injection H as <- _; exists []; now rewrite app_nil_r|discriminate|].
  destruct (observe _ _ _ _ _ _) as [u|] eqn:O; [|discriminate]. apply observed in O.
  destruct (pa_frame _ _ _ _ _ _ _ O) as (_ & _ & _ & os & _ & _ & _ & _ & E & _).
  destruct (IH _ _ _ _ H) as (qs & Q). exists (os ++ qs). now rewrite Q, E, app_assoc.
Qed.
Lemma say_seen fuel who app : forall x w v, say_frames fuel who app x w = Some v -> exists os, w_seen v = w_seen w ++ os.
Proof.
  induction fuel as [|n IH]; intros x w v H; destruct x as [|b x]; cbn [say_frames] in H; try discriminate; try (injection H as <-; exists []; now rewrite app_nil_r).
  destruct (HFH2Envelope.extract _ _) as [| |h pl rest]; try discriminate. destruct (tidy _); [|discriminate].
  destruct (observe _ _ _ _ _ _) as [u|] eqn:O; [|discriminate]. apply observed in O.
  destruct (pa_frame _ _ _ _ _ _ _ O) as (_ & _ & _ & os & _ & _ & _ & _ & E & _).
  destruct (IH _ _ _ H) as (qs & Q). exists (os ++ qs). now rewrite Q, E, app_assoc.
Qed.
Definition seen_of m := w_seen (k_watch (m_link m)).
Lemma step_seen m y m' : mux_step m y = Some m' -> exists os, seen_of m' = seen_of m ++ os.
Proof.
  unfold mux_step, seen_of. destruct (hear _ _ _ _) as [k|] eqn:H; [|discriminate].
  destruct (react _ _ _) as [[[c p] rs]|]; [|discriminate]. destruct (strip _ c); [|discriminate]. destruct (strip _ p); [|discriminate].
  destruct (say _ _ _ _) as [k'|] eqn:S; [|discriminate]. destruct (_ && _); [|discriminate]. intros E.
  assert (A : exists os, w_seen (k_watch k) = w_seen (k_watch (m_link m)) ++ os).
  { unfold hear in H. assert (G : forall z, match hear_frames (Datatypes.S (length z)) (m_who m) (judge (m_who m)) z (k_watch (m_link m)) with
        | Some (w,r) => Some (Link w (k_heard (m_link m) ++ y) false r (k_said (m_link m)) (k_left (m_link m))) | None => None end = Some k ->
        exists os, w_seen (k_watch k) = w_seen (k_watch (m_link m)) ++ os).
    { intros z. match goal with |- context [hear_frames ?f ?a ?b ?x ?w] => destruct (hear_frames f a b x w) as [[u r]|] eqn:Q end; [|discriminate]. intros [= <-]. exact (hear_seen _ _ _ _ _ _ _ Q). }
    destruct (k_magic _); [|exact (G _ H)]. destruct (expect _ _ _) as [| |[] z]; [injection H as <-; exists []; now rewrite app_nil_r|discriminate|exact (G _ H)]. }
  assert (B : exists os, w_seen (k_watch k') = w_seen (k_watch k) ++ os).
  { unfold say in S. destruct (say_frames _ _ _ _ _) as [w|] eqn:Q; [|discriminate]. injection S as <-. exact (say_seen _ _ _ _ _ _ Q). }
  destruct A as [a A], B as [b B].
  assert (X : m_link m' = k') by (destruct rs as [out|]; [destruct (all_told _ _ _ _); [|discriminate]|]; injection E as <-; reflexivity).
  exists (a ++ b). now rewrite X, B, A, app_assoc.
Qed.
Lemma half_app d a b : half d (a ++ b) = half d a ++ half d b.
Proof. apply flat_map_app. Qed.
(** All requests are out from the start. *)
Theorem client_asks m0 t m : opened m0 -> runs m0 t m -> m_who m = Client -> aims (m_jobs m) (seen_of m) = true.
Proof.
  intros O R. assert (A : forall jobs a b, half Local a = half Local b -> aims jobs a = true -> aims jobs b = true).
  { intros jobs a b H. unfold aims, request_of. cbn [asking]. now rewrite H. }
  induction R as [|t m w n R IH N L|t m y R IH N|t m R IH N|t m rs R IH N].
  - intros W. destruct O as [O|(js & O)].
    + unfold mux_server in O. destruct (say _ _ _ _); [|discriminate]. injection O as <-. discriminate.
    + unfold mux_client in O. destruct (h2_open _); [|discriminate]. destruct (strip _ _); [|discriminate].
      destruct (say _ _ _ _) as [k|]; [|discriminate]. destruct (aims _ _) eqn:Q; [|discriminate]. injection O as <-. exact Q.
  - destruct (did_role m (H2Wrote n)) as [-> ->]. intros W. specialize (IH W). unfold seen_of in *. unfold mux_did. destruct (m_phase m); exact IH.
  - destruct (did_role m (H2Came y)) as [-> ->]. intros W. specialize (IH W). unfold mux_did. destruct (m_phase m); try exact IH.
    destruct (k_left _); [|exact IH]. destruct (mux_step m y) as [v|] eqn:S; [|exact IH].
    destruct (step_seen _ _ _ S) as [os E]. pose proof (st_quiet _ _ _ (step_facts _ _ _ S) W) as Q. unfold local_heads in Q.
    fold (seen_of v) (seen_of m) in Q. apply (A _ (seen_of m)); [|exact IH]. rewrite E, half_app in *. rewrite length_app in Q.
    destruct (half Local os); [now rewrite app_nil_r|cbn in Q; lia].
  - destruct (did_role m H2Gone) as [-> ->]. intros W. specialize (IH W). unfold mux_did. destruct (m_phase m); try exact IH. rewrite W. exact IH.
  - exact IH.
Qed.
(** Every frame of a request on the wire belongs to a request for its
    job's target, as HF projects it. *)
Theorem client_targets m0 t m i e : opened m0 -> runs m0 t m -> m_who m = Client -> In (i,e) (half Local (seen_of m)) ->
  exists mt a p b, In (mt,a,p,b) (m_jobs m) /\ let fs := head_fields (request_of Client i (seen_of m)) in
    HFTranslateTarget.projected HFTranslateTarget.H2 mt (web_ref http_s a p) fs /\ request_origin fs = site http_s a.
Proof.
  intros O R W I. pose proof (client_asks _ _ _ O R W) as A. unfold aims in A. rewrite andb_true_iff, !forallb_forall in A. destruct A as [A B].
  specialize (B _ I). apply existsb_exists in B as ([j [[[mt a] p] b]] & J & E). apply Nat.eqb_eq in E. cbn in E. subst j.
  exists mt,a,p,b. split.
  - clear - J. revert J. generalize 1. induction (m_jobs m) as [|x l IH]; intros n J; [destruct J|]. destruct J as [J|J]; [injection J as _ ->; now left|right; eauto].
  - specialize (A _ J). cbn beta iota in A. destruct (aimed_ok HFTranslateTarget.H2 _ _ _ _ _ A) as (P & Q & _). auto.
Qed.
