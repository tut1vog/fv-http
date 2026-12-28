(** * SD-TR-I: when nothing is owed any more, and who has to say so (TR04, TR05)

    [Settled s]: every exchange begun is over at both ends of the client's
    connection, or was reset there; every request sent upstream has its
    response, or the connection has ended; the gateway has decided on every
    request and every response that it read, or has given it up.  It is not
    about a connection being closed, says nothing of right or wrong, and
    does not use [TRMach.OK].  A stream that is reset is not enough for the
    gateway: it could still send the request on or use the response, until
    it has given them up.

    [settled_iff]: it is [RTOver.Over] and one thing more, that the gateway
    has seen every stream which the client began.  Without that, [Over] can
    be lost again: units under way of a request that the client has given up
    still reach the gateway ([TREx.over_lost]).

    An execution [exe] is a history with the state it led to.  [Dom] is the
    first round's domain with a gateway that may choose wrongly.

    [near] is what the client and the gateway know between them: their
    logs, the gateway's state, what it did and gave up, and that the
    connection ended.  Nothing of the origin is in it.

    [near_enough]: that settles every execution of the domain.  So whether
    the origin has read a request that got no response need not be recorded:
    neither [OK] nor [Settled] depends on it. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec Response HFH2Frames HFH2State HFH2AuditSession HFSeq HFServerConn HFClientConn
  RefH2Watch RefH2Run RTSys RTObs RTGen RTProxy RTHops RTRight RTAbort RTAbortObs RTSettled RTOver RTOverEx TRObs TRMach TRRun.
From FvHttp Require RTRightEx.
Import ListNotations.
Local Abbreviation L := HFH2State.Local.
Local Abbreviation core_of s := (x_core (k_x s)).
Local Abbreviation up_of_ s := (g_up (y_g (x_core (k_x s)))).

Record Settled (s : desk) : Prop := {
  (** For the client, each stream that it began is over. *)
  st_client : forall i e, In (i, e) (half L (cl_seen (core_of s))) -> closed_at (cl_seen (core_of s)) i = true;
  (** The gateway has seen each of them, and it is over there too. *)
  st_arrived : forall i e, In (i, e) (half L (cl_seen (core_of s))) -> exists e', In (i, e') (half L (gw_seen (core_of s)));
  st_gate : forall i e, In (i, e) (half L (gw_seen (core_of s))) -> closed_at (gw_seen (core_of s)) i = true;
  (** Upstream each request has its response, or the end has been read. *)
  st_upstream : x_end (k_x s) = true \/ length (c_got (up_of_ s)) = length (c_sent (up_of_ s));
  (** Each whole request was sent on, answered or given up. *)
  st_requests : forall i, done_on (gw_seen (core_of s)) L i = true -> (exists n, In (i, n) (fwd_pairs (k_t s))) \/ answer_of (k_x s) i <> None \/ In i (k_left s);
  (** Each response was used or dropped. *)
  st_responses : forall n, n < length (c_got (up_of_ s)) -> In n (uses (k_t s)) \/ In n (dropped (k_u s)) }.
Definition Arrived (s : desk) : Prop := forall i e, In (i, e) (half L (cl_seen (core_of s))) -> exists e', In (i, e') (half L (gw_seen (core_of s))).
Theorem settled_iff s : Settled s <-> Over s /\ Arrived s.
Proof.
  split.
  - intros [H1 H2 H3 H4 H5 H6]. split; [|exact H2]. constructor; auto. intros i D. destruct (has_frame _ _ _ D) as (e & I). exact (H2 i e I).
  - intros [[H1 H2 H3 H4 H5 H6] A]. constructor; auto.
Qed.
Definition arrivedb (s : desk) : bool := forallb (fun p => existsb (fun q => fst q =? fst p) (half L (gw_seen (core_of s)))) (half L (cl_seen (core_of s))).
Lemma arrivedb_ok s : arrivedb s = true <-> Arrived s.
Proof.
  unfold arrivedb, Arrived. rewrite forallb_forall. split.
  - intros H i e I. apply H in I. cbn [fst] in I. apply existsb_exists in I as ([j e'] & J & E). apply Nat.eqb_eq in E. cbn in E. subst j. eauto.
  - intros H [i e] I. cbn [fst]. destruct (H i e I) as (e' & J). apply existsb_exists. exists (i, e'). split; [exact J|apply Nat.eqb_refl].
Qed.
Definition settledb (s : desk) : bool := overb s && arrivedb s.
Theorem settledb_ok s : settledb s = true <-> Settled s.
Proof.
  unfold settledb. rewrite andb_true_iff, settled_iff, arrivedb_ok. split; intros [A B]; (split; [|exact B]); [exact (overb_ok _ A)|exact (overb_all _ A)].
Qed.

(** ** Executions *)
Definition exe := (list commit * desk)%type.
Definition Dom (jobs : list job) (e : exe) : Prop := Walk jobs (fst e) (snd e) /\ Single (k_t (snd e)).
Definition ok (e : exe) : Prop := OK (fst e).
Definition st (e : exe) : Prop := Settled (snd e).
Definition Wrong (s : desk) : Prop := exists i n, mispaired (k_t s) i n /\ g_said (core_of s) i <> [].
Lemma walk_reach jobs p s : Walk jobs p s -> Reach jobs (k_t s) (core_of s).
Proof. intros W. exact (run_reach _ _ _ _ (desk_run _ _ (walk_at _ _ _ W))). Qed.
Theorem ok_iff jobs e : Dom jobs e -> (ok e <-> ~ Wrong (snd e)).
Proof.
  intros [W _]. pose proof (walk_exactly _ _ _ W) as E. rewrite (misdelivered_iff _ _ _ (walk_reach _ _ _ W)) in E. unfold ok, Wrong. destruct (ok_dec (fst e)) as [K|N]; tauto.
Qed.
(** A wrong history stays wrong, settled or not, however it goes on. *)
Theorem wrong_for_good jobs p s s' : Walk jobs p s -> ~ OK p -> Deeds jobs s s' -> exists q, Walk jobs (p ++ q) s' /\ ~ OK (p ++ q).
Proof. intros W N D. destruct (walk_on _ _ _ _ W D) as (q & W'). exists q. split; [exact W'|exact (never_mended _ _ N)]. Qed.

(** ** What the client and the gateway know *)
Definition at_gate (e : event) : bool := match e with ETake _ _ _ | ESaid _ _ _ => false | _ => true end.
Record near := Near { n_client : list observation; n_gate : gate; n_events : list event; n_notes : list note; n_left : list nat; n_end : bool; n_fail : list (nat * answer) }.
Definition near_of (s : desk) : near := Near (cl_seen (core_of s)) (y_g (core_of s)) (filter at_gate (k_t s)) (k_u s) (k_left s) (x_end (k_x s)) (x_fail (k_x s)).
Definition near_exe (e : exe) : near := near_of (snd e).
Lemma pairs_gate t : fwd_pairs (filter at_gate t) = fwd_pairs t.
Proof. unfold fwd_pairs. induction t as [|e t IH]; [reflexivity|]. destruct e; cbn [filter at_gate flat_map]; rewrite ?IH; reflexivity. Qed.
Lemma uses_gate t : uses (filter at_gate t) = uses t.
Proof. unfold uses. induction t as [|e t IH]; [reflexivity|]. destruct e; cbn [filter at_gate flat_map]; rewrite ?IH; reflexivity. Qed.
Lemma relay_gate t i n : In (ERelay i n) (filter at_gate t) <-> In (ERelay i n) t.
Proof. rewrite filter_In. cbn. tauto. Qed.
Lemma near_facts s s' : near_of s = near_of s' ->
  cl_seen (core_of s) = cl_seen (core_of s') /\ y_g (core_of s) = y_g (core_of s') /\ fwd_pairs (k_t s) = fwd_pairs (k_t s') /\ uses (k_t s) = uses (k_t s') /\
  (forall i n, In (ERelay i n) (k_t s) <-> In (ERelay i n) (k_t s')) /\ k_u s = k_u s' /\ k_left s = k_left s' /\ x_end (k_x s) = x_end (k_x s') /\ x_fail (k_x s) = x_fail (k_x s').
Proof.
  intros E. injection E as E1 E2 E3 E4 E5 E6 E7. do 2 (split; [assumption|]). split; [rewrite <- pairs_gate, E3; apply pairs_gate|]. split; [rewrite <- uses_gate, E3; apply uses_gate|].
  split; [|auto]. intros i n. rewrite <- relay_gate, E3. apply relay_gate.
Qed.
Lemma near_wrong s s' : near_of s = near_of s' -> Wrong s -> Wrong s'.
Proof.
  intros E (i & n & [R N] & S). destruct (near_facts _ _ E) as (_ & Eg & Ep & _ & Er & _). exists i, n. split; [split; [now apply Er|now rewrite <- Ep]|]. unfold g_said, g_watch in *. now rewrite <- Eg.
Qed.
Lemma near_settled s s' : near_of s = near_of s' -> Settled s -> Settled s'.
Proof.
  intros E [H1 H2 H3 H4 H5 H6]. destruct (near_facts _ _ E) as (Ec & Eg & Ep & Eu & _ & En & El & Ee & Ef).
  assert (Gw : gw_seen (core_of s) = gw_seen (core_of s')) by (unfold gw_seen; now rewrite Eg).
  assert (An : forall i, answer_of (k_x s) i = answer_of (k_x s') i) by (intros i; unfold answer_of, failed; now rewrite Eg, Ef).
  rewrite Ec, ?Gw, ?Eg, ?Ep, ?Eu, ?En, ?El, ?Ee in *. constructor; auto. intros i D. rewrite <- An. auto.
Qed.
Theorem near_enough jobs : Enough (Dom jobs) ok st near_exe.
Proof.
  intros e f D D' E. split.
  - rewrite (ok_iff _ _ D), (ok_iff _ _ D'). split; intros N W; apply N; [exact (near_wrong _ _ (eq_sym E) W)|exact (near_wrong _ _ E W)].
  - split; [exact (near_settled _ _ E)|exact (near_settled _ _ (eq_sym E))].
Qed.
Corollary near_safe jobs e : Dom jobs e -> (Safe (Dom jobs) ok st near_exe (near_exe e) <-> ok e /\ st e) /\ (Viol (Dom jobs) ok near_exe (near_exe e) <-> ~ ok e) /\ (Pending (Dom jobs) ok st near_exe (near_exe e) <-> ok e /\ ~ st e).
Proof. exact (enough _ _ _ _ e (near_enough jobs)). Qed.

(** ** Labels of a run, by computation *)
Definition wrongb (s : desk) : bool := existsb (fun e => match e with ERelay i n => negb (RTRightEx.paired_in (k_t s) i n) && negb (nilb (g_said (core_of s) i)) | _ => false end) (k_t s).
Lemma wrongb_ok s : wrongb s = true <-> Wrong s.
Proof.
  unfold wrongb, Wrong. rewrite existsb_exists. split.
  - intros (e & I & H). destruct e as [| | | |i n| |]; try discriminate H. apply andb_true_iff in H as [H1 H2]. exists i, n. split; [split; [exact I|]|now apply nilb_no].
    intros P. rewrite (RTRightEx.paired_in_yes _ _ _ P) in H1. discriminate H1.
  - intros (i & n & [I N] & S). exists (ERelay i n). split; [exact I|]. apply nilb_no in S. rewrite S, andb_true_r. apply negb_true_iff. destruct (RTRightEx.paired_in _ i n) eqn:P; [|reflexivity]. destruct N. exact (RTRightEx.paired_in_ok _ _ _ P).
Qed.
Fixpoint apart (l : list nat) : bool := match l with [] => true | n :: l => negb (existsb (Nat.eqb n) l) && apart l end.
Lemma apart_ok l : apart l = true -> NoDup l.
Proof.
  induction l as [|n l IH]; [constructor|]. cbn [apart]. rewrite andb_true_iff, negb_true_iff. intros [N A]. constructor; [|exact (IH A)]. intros I.
  rewrite (proj2 (existsb_exists _ _)) in N; [discriminate N|]. exists n. split; [exact I|apply Nat.eqb_refl].
Qed.
Definition singleb (t : list event) : bool := apart (map fst (fwd_pairs t)).
Lemma singleb_ok t : singleb t = true -> Single t.
Proof. exact (apart_ok _). Qed.
(** [ends jobs ps ls s a b]: the plan [ps], followed by giving up the
    requests [ls], leads to [s], a state of the domain, where the history is
    right if and only if [a], and settled if and only if [b]. *)
Definition ends (jobs : list job) (ps : list RTAbortEx.plan) (ls : list nat) (s : desk) (a b : bool) : Prop :=
  end_of jobs ps ls = Some s /\ exists p, Dom jobs (p, s) /\ (ok (p, s) <-> a = true) /\ (st (p, s) <-> b = true).
Definition labels jobs ps ls : option (bool * bool) := match end_of jobs ps ls with Some s => if singleb (k_t s) then Some (negb (wrongb s), settledb s) else None | None => None end.
Theorem labels_ok jobs ps ls a b : labels jobs ps ls = Some (a, b) -> exists s, ends jobs ps ls s a b.
Proof.
  unfold labels. destruct (end_of jobs ps ls) as [s|] eqn:E; [|discriminate]. destruct (singleb (k_t s)) eqn:Q; [|discriminate]. intros [= <- <-]. exists s. split; [exact E|].
  destruct (at_walk _ _ (end_at _ _ _ _ E)) as (p & W). exists p. assert (D : Dom jobs (p, s)) by (split; [exact W|exact (singleb_ok _ Q)]). split; [exact D|]. split.
  - rewrite (ok_iff _ _ D). cbn [snd]. rewrite <- wrongb_ok, negb_true_iff. destruct (wrongb s); split; congruence.
  - unfold st. cbn [snd]. symmetry. apply settledb_ok.
Qed.
