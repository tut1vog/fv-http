(** * SD-TR-II: judging a record that lacks one source (TR19)

    [TRSource.last_row_safe] starts from an execution that is known to be
    right and settled.  Here nothing is known but the record.  [Ready k n0 v]
    speaks of the observation [v] alone, in which the source of stream [k] is
    not shown: every stream is over, every other forwarded request was
    answered with its own response, nothing else was relayed, stream [k] was
    answered, and every response but that to [k]'s request has a use or was
    dropped.

    [ready_safe]: then the record is safe.  What remains outside of the
    record is one fact about the gateway: it uses each response at most once
    ([TRSource.ODom]).  [ready_alone]: without that fact the same record is
    not enough, by a reachable execution whose record is ready and which is
    wrong. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec Response HFH2Frames HFH2State HFH2AuditSession HFSeq HFServerConn HFClientConn
  RefH2Watch RefH2Run RTSys RTObs RTGen RTProxy RTHops RTRight RTAbort RTAbortObs RTAbortEx RTSettled RTOver RTOverEx TRObs TRMach TRRun TRSettle TRSource TREx.
From FvHttp Require RTEx RTRightEx.
Import ListNotations.
Local Abbreviation L := HFH2State.Local.
Local Abbreviation core_of s := (x_core (k_x s)).
Local Abbreviation up_of_ s := (g_up (y_g (x_core (k_x s)))).

(** What the record shows of the gateway's end of the client's connection. *)
Definition p_gate (v : part_near) : list observation := mirror (w_seen (k_watch (p_dn v))).
Definition p_answered (v : part_near) (i : nat) : bool := negb (nilb (project i (half HFH2State.Remote (p_gate v)))).
Definition p_pairs (v : part_near) := fwd_pairs (p_events v).

Record Ready (k n0 : nat) (v : part_near) : Prop := {
  re_client : forall i e, In (i, e) (half L (p_client v)) -> closed_at (p_client v) i = true;
  re_arrived : forall i e, In (i, e) (half L (p_client v)) -> exists e', In (i, e') (half L (p_gate v));
  re_gate : forall i e, In (i, e) (half L (p_gate v)) -> closed_at (p_gate v) i = true;
  re_upstream : p_end v = true \/ length (c_got (p_up v)) = length (c_sent (p_up v));
  (** Each whole request was sent on, given up, or has an answer that is shown. *)
  re_requests : forall i, done_on (p_gate v) L i = true -> (exists n, In (i, n) (p_pairs v)) \/ In i (settles (p_events v)) \/ In (NFail i) (p_notes v) \/ In i (p_left v);
  re_responses : forall n, n < length (c_got (p_up v)) -> n = n0 \/ In n (uses (p_events v)) \/ In n (dropped (p_notes v));
  (** The rows that are shown are right, and only one is missing. *)
  re_others : forall i n, In (i, n) (p_pairs v) -> i <> k -> In (ERelay i n) (p_events v);
  re_shown : forall i n, In (ERelay i n) (p_events v) -> In (i, n) (p_pairs v);
  re_pair : In (k, n0) (p_pairs v);
  re_answered : p_answered v k = true;
  re_no_fail : ~ In (NFail k) (p_notes v) }.

Lemma gate_shown h s : p_gate (hidden h s) = gw_seen (core_of s).
Proof. reflexivity. Qed.
Lemma answered_said h s i : p_answered (hidden h s) i = true -> g_said (core_of s) i <> [].
Proof. unfold p_answered. rewrite gate_shown. unfold gw_seen. rewrite turned_half. intros H. now apply nilb_no in H. Qed.
Lemma kept_in h t e : In e (filter (kept h) t) -> In e t.
Proof. intros I. now apply filter_In in I. Qed.
Theorem ready_right jobs e k n0 : ODom jobs e -> Ready k n0 (Hidden (only k) e) -> ok e /\ st e.
Proof.
  intros De [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11]. pose proof (odom_dom _ _ De) as Dm. unfold ok, st. rewrite (ok_iff _ _ Dm : OK (fst e) <-> ~ Wrong (snd e)). destruct e as [p s]. destruct De as [O S]. cbn [fst snd] in *. pose proof (once_walk _ _ _ O) as W.
  pose proof (walk_reach _ _ _ W) as X. pose proof (proj1 (exec_facts _ _ _ X)) as F. unfold Hidden in *. cbn [snd] in *. apply answered_said in H10. rewrite gate_shown in *. unfold p_pairs in *. cbn [hidden p_client p_up p_events p_notes p_left p_end] in *. rewrite pairs_kept in *.
  assert (R : others_right (k_t s) k) by (intros i n I D; exact (kept_in _ _ _ (H7 i n I D))).
  split.
  - intros (i & n & [I N] & _). apply N. destruct (Nat.eq_dec i k) as [->|D]; [exact (last_row _ _ _ _ _ _ O R I (or_introl eq_refl))|].
    apply H8. apply filter_In. split; [exact I|]. unfold kept, only. cbn. now rewrite (proj2 (Nat.eqb_neq i k) D).
  - constructor; auto.
    + intros i D. destruct (H5 i D) as [Q|[Q|[Q|Q]]]; [now left| | |now right; right].
      * right. left. apply settle_event in Q as (g & I & T). pose proof (event_settles _ _ _ (kept_in _ _ _ I) T) as J. apply (slot_settled _ _ _ _ X) in J. unfold answer_of. destruct (slot _ i) as [[? ?]|]; [discriminate|now destruct J].
      * right. left. apply (fails_noted _ _ _ _ (desk_run _ _ (walk_at _ _ _ W))) in Q. unfold answer_of. destruct (slot _ i) as [[? ?]|]; [discriminate|exact Q].
    + intros n Ln. destruct (H6 n Ln) as [->|[Q|Q]]; [|left|now right].
      * left. destruct (walk_sourced _ _ _ _ k (desk_run _ _ (walk_at _ _ _ W)) H10) as [J|J]; [|contradiction].
        apply settle_event in J as (g & I & [->|(m & T)]).
        -- exfalso. apply (fa_true _ _ F) in I. apply fwd_pair_in in H9 as (a & b & P). apply (fa_true _ _ F) in P. cbn [true_of] in I, P.
           destruct I as (fs & bd & v & A1 & A2 & _). destruct P as (_ & fs' & bd' & v' & B1 & B2 & _). rewrite A1 in B1. injection B1 as <- <-. rewrite A2 in B2. discriminate B2.
        -- pose proof (last_row _ _ _ _ _ _ O R I T) as Q. rewrite (nodup_fst _ _ _ _ S Q H9) in T. apply uses_in. exists k. destruct T as [->| ->]; auto.
      * apply uses_in in Q as (i & [Q|Q]); apply kept_in in Q; apply uses_in; eauto.
Qed.
(** The record alone, and the gateway's rule. *)
Theorem ready_safe jobs k n0 v : Some_ (ODom jobs) (Hidden (only k)) v -> Ready k n0 v -> Safe (ODom jobs) ok st (Hidden (only k)) v.
Proof. intros S R. split; [exact S|]. intros e [D E]. apply (ready_right jobs e k n0 D). now rewrite E. Qed.

Lemma one_settle t i e f : NoDup (settles t) -> In e t -> In f t -> (exists n, takes_up e i n) -> (exists n, takes_up f i n) -> e = f.
Proof.
  intros N I J E F. assert (H : forall g, (exists n, takes_up g i n) -> settles [g] = [i]) by (intros g (n & [->| ->]); reflexivity).
  induction t as [|a t IH]; [destruct I|]. change (settles (a :: t)) with (settles ([a] ++ t)) in N. unfold settles in N. rewrite flat_map_app in N. fold (settles [a]) in N. fold (settles t) in N.
  destruct I as [->|I], J as [->|J]; [reflexivity| | |exact (IH (NoDup_app_remove_l _ _ N) I J)].
  - rewrite (H _ E) in N. exfalso. apply (nodup_apart _ _ i N (or_introl eq_refl)). exact (event_settles _ _ _ J (or_intror F)).
  - rewrite (H _ F) in N. exfalso. apply (nodup_apart _ _ i N (or_introl eq_refl)). exact (event_settles _ _ _ I (or_intror E)).
Qed.
(** Nothing is asked in vain: a settled execution whose relays are all
    right, and whose stream [k] was answered with a response, has such a
    record. *)
Theorem record_ready jobs e k n0 : Dom jobs e -> st e -> (forall i n, In (ERelay i n) (k_t (snd e)) -> In (i, n) (fwd_pairs (k_t (snd e)))) -> others_right (k_t (snd e)) k ->
  In (k, n0) (fwd_pairs (k_t (snd e))) -> In (ERelay k n0) (k_t (snd e)) -> g_said (core_of (snd e)) k <> [] -> ~ In (NFail k) (k_u (snd e)) -> Ready k n0 (Hidden (only k) e).
Proof.
  intros [W S] [H1 H2 H3 H4 H5 H6] Rr R P Rk Sd Nf. destruct e as [p s]. unfold Hidden. cbn [fst snd] in *. pose proof (walk_reach _ _ _ W) as X.
  assert (Kp : forall g i, i <> k -> (g = EOwn i \/ exists n, takes_up g i n) -> In g (k_t s) -> In g (filter (kept (only k)) (k_t s))).
  { intros g i D T I. apply filter_In. split; [exact I|]. unfold kept, only. destruct T as [->|(n & [->| ->])]; cbn; now rewrite (proj2 (Nat.eqb_neq i k) D). }
  constructor; rewrite ?gate_shown; unfold p_pairs; cbn [hidden p_client p_up p_events p_notes p_left p_end]; rewrite ?pairs_kept; auto.
  - intros i D. destruct (H5 i D) as [Q|[Q|Q]]; [now left| |auto]. destruct (Nat.eq_dec i k) as [->|Dk]; [left; eauto|]. unfold answer_of in Q. destruct (slot (y_g (core_of s)) i) as [a|] eqn:Sl.
    + right. left. assert (J : In i (settles (k_t s))) by (apply (slot_settled _ _ _ _ X); congruence). apply settle_event in J as (g & I & T). exact (event_settles _ _ _ (Kp g i Dk T I) T).
    + right. right. left. apply (fails_noted _ _ _ _ (desk_run _ _ (walk_at _ _ _ W))). exact Q.
  - intros n Ln. destruct (H6 n Ln) as [Q|Q]; [|auto]. apply uses_in in Q as (i & Q). destruct (Nat.eq_dec i k) as [->|D].
    + left. destruct Q as [Q|Q]; [exact (nodup_fst _ _ _ _ S (Rr _ _ Q) P)|]. pose proof (one_settle _ k _ _ (fa_once _ _ (proj1 (exec_facts _ _ _ X))) Rk Q (ex_intro _ n0 (or_introl eq_refl)) (ex_intro _ n (or_intror eq_refl))) as Z. discriminate Z.
    + right. left. apply uses_in. exists i. destruct Q as [Q|Q]; [left|right]; apply (Kp _ i D); auto; right; exists n; unfold takes_up; auto.
  - intros i n I D. apply (Kp _ i D); [right; exists n; now left|exact (R i n I D)].
  - intros i n I. exact (Rr i n (kept_in _ _ _ I)).
  - unfold p_answered. rewrite gate_shown. unfold gw_seen. rewrite turned_half. now apply nilb_no.
Qed.

(** ** The gateway's rule cannot be left out *)
Definition rows_right (s : desk) : bool := forallb (fun e => match e with ERelay i n => RTRightEx.paired_in (k_t s) i n | _ => true end) (k_t s) && existsb (fun e => match e with ERelay 3 1 => true | _ => false end) (k_t s).
Lemma right_two_rows : match end_of RTEx.twice right_two [] with Some s => rows_right s | None => false end = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem ready_alone : exists e f, Dom RTEx.twice e /\ Dom RTEx.twice f /\ Hidden (only 3) e = Hidden (only 3) f /\ Ready 3 1 (Hidden (only 3) e) /\ ok e /\ st e /\ ~ ok f.
Proof.
  destruct two_labels as (A & _ & B). destruct (run_of _ _ _ _ A) as (p & s & E & D & K & S). destruct (run_of _ _ _ _ B) as (p' & s' & E' & D' & K' & _). exists (p, s), (p', s'). split; [exact D|]. split; [exact D'|].
  split; [exact (some_same _ _ (eq_trans (eq_sym (view_end _ _ _ _ E)) (eq_trans same_view_one (view_end _ _ _ _ E'))))|]. split; [|split; [now apply K|split; [now apply S|intros Z; apply K' in Z; discriminate Z]]].
  pose proof right_ready as Q. rewrite E in Q. unfold row_ready in Q. rewrite !andb_true_iff in Q. destruct Q as [[[Q1 Q2] Q3] Q4]. pose proof right_two_rows as Z. rewrite E in Z. unfold rows_right in Z. apply andb_true_iff in Z as [Z1 Z2]. rewrite forallb_forall in Z1.
  assert (P : fwd_pairs (k_t s) = [(1, 0); (3, 1)]).
  { destruct (fwd_pairs (k_t s)) as [|[[|[|a]] [|b]] [|[[|[|[|[|c1]]]] [|[|d1]]] [|? ?]]]; try discriminate Q1. reflexivity. }
  apply existsb_exists in Q2 as (e & I & Qe). assert (e = ERelay 1 0) as -> by (destruct e as [| | | |[|[|a]] [|b]| |]; try discriminate Qe; reflexivity).
  apply existsb_exists in Z2 as (f & J & Qf). assert (f = ERelay 3 1) as -> by (destruct f as [| | | |[|[|[|[|a]]]] [|[|b]]| |]; try discriminate Qf; reflexivity).
  apply (record_ready _ _ _ _ D); cbn [snd]; auto.
  - now apply S.
  - intros i n V. exact (RTRightEx.paired_in_ok _ _ _ (Z1 _ V)).
  - intros i n V N. rewrite P in V. destruct V as [V|[V|[]]]; injection V as <- <-; [exact I|now destruct N].
  - rewrite P. right. now left.
  - now apply nilb_no.
  - destruct (k_u s); [intros []|discriminate Q4].
Qed.
