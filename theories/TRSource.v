(** * SD-TR-I: a source record that need not be kept (TR07, TR08)

    [Hidden h e] is the execution as the near side sees it, without the
    gateway's choice for the streams in [h]: neither the relay nor the
    table of answers is shown.  The octets upstream, the frames to the
    client, the requests sent on and every other choice are.

    [Once] is a gateway that takes a response out of its place when it uses
    it, so that it finds nothing there the next time.  That is a rule about
    its store: it does not say on which stream the response is used, and
    the gateway that exchanges two answers obeys it ([TREx.crossed_once]).
    [once_iff]: it is no response used twice.

    [last_row]: under [Once], if every other stream was answered with its
    own response, so was the last.  [last_row_safe]: hence, for any number of
    exchanges, an execution is safe by an observation that lacks the source
    of one stream.  HCC-X v0.1 asks for the source of every response
    written ([XTwo.TComplete]).

    For a gateway that may use a response twice this fails, and with two
    sources missing it fails under [Once] too: [TREx.one_hidden_gap],
    [TREx.two_hidden_gap], each by two reachable executions. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec Response HFH2Frames HFH2State HFH2AuditSession HFSeq HFServerConn HFClientConn
  RefH2Watch RefH2Run RTSys RTObs RTGen RTProxy RTHops RTRight RTAbort RTAbortObs RTSettled RTOver RTOverEx TRObs TRMach TRRun TRSettle.
Import ListNotations.
Local Abbreviation L := HFH2State.Local.
Local Abbreviation core_of s := (x_core (k_x s)).
Local Abbreviation up_of_ s := (g_up (y_g (x_core (k_x s)))).

(** ** A response is used up *)
Definition finds_it (s : desk) (d : duty) : bool := match d with Act (AStep (GRelay _ n | GReplace _ n _)) => negb (held n (uses (k_t s))) | _ => true end.
Inductive Once (jobs : list job) : list commit -> desk -> Prop :=
| On_start s : open_desk jobs = Some s -> Once jobs [] s
| On_step p s d s' : Once jobs p s -> finds_it s d = true -> deed jobs d s = Some s' -> Once jobs (p ++ news s s') s'.
Lemma deed_uses jobs s d s' : deed jobs d s = Some s' -> uses (k_t s') = uses (k_t s) \/ exists n, uses (k_t s') = uses (k_t s) ++ [n] /\ finds_it s d = negb (held n (uses (k_t s))).
Proof.
  intros D. destruct d as [a|j]; cbn [deed] in D; [|destruct (may_leave s j); [|discriminate]; injection D as <-; now left].
  destruct (minds s a); [|discriminate]. destruct (acts jobs a (k_x s)) as [[[x' es] ns]|] eqn:A; [|discriminate]. injection D as <-. cbn [k_t]. rewrite uses_app.
  assert (Z : uses es = [] \/ exists n, uses es = [n] /\ finds_it s (Act a) = negb (held n (uses (k_t s)))).
  { destruct a as [m|j k|j| |j k|j| | | |j v|j k]; cbn [acts] in A.
    1: { destruct (allowed (k_x s) m); [|discriminate]. destruct (step m _) as [[y' es']|] eqn:S; [|discriminate]. injection A as <- <- <-. destruct m; stepped S; try (now left); right; eexists; (split; [reflexivity|reflexivity]). }
    all: left; unfold c_does, g_does in A; repeat match type of A with match ?q with _ => _ end = Some _ => destruct q; try discriminate A end; injection A as <- <- <-; reflexivity. }
  destruct Z as [->|(n & -> & F)]; [left; apply app_nil_r|right; eauto].
Qed.
Lemma once_walk jobs p s : Once jobs p s -> Walk jobs p s.
Proof. induction 1 as [s S|p s d s' _ IH _ D]; [now constructor|exact (Wa_step _ _ _ _ _ IH D)]. Qed.
Theorem once_iff jobs p s : Once jobs p s <-> Walk jobs p s /\ NoDup (uses (k_t s)).
Proof.
  split.
  - intros O. split; [exact (once_walk _ _ _ O)|]. induction O as [s S|p s d s' _ IH F D].
    + unfold open_desk in S. destruct (begin jobs); [|discriminate]. injection S as <-. constructor.
    + destruct (deed_uses _ _ _ _ D) as [->|(n & -> & E)]; [exact IH|]. rewrite E in F. apply once; [exact IH|exact (held_no _ _ F)].
  - intros [W N]. induction W as [s S|p s d s' W IH D]; [now constructor|]. destruct (deed_uses _ _ _ _ D) as [E|(n & E & F)]; rewrite E in N.
    + eapply On_step; [exact (IH N)| |exact D]. destruct d as [[m| | | | | | | | | |]|]; try reflexivity. destruct m; try reflexivity; exfalso.
      all: cbn [deed] in D; destruct (minds s _); [|discriminate]; cbn [acts] in D; destruct (allowed _ _); [|discriminate]; destruct (step _ _) as [[y' es']|] eqn:S; [|discriminate]; injection D as <-; cbn [k_t] in E; rewrite uses_app in E; stepped S; cbn in E;
        apply (f_equal (@length _)) in E; rewrite length_app in E; cbn in E; lia.
    + eapply On_step; [exact (IH (NoDup_app_remove_r _ _ N))| |exact D]. rewrite F. apply negb_true_iff. destruct (held n _) eqn:H; [|reflexivity]. apply held_in in H. destruct (nodup_last _ _ N H).
Qed.
(** One response, one event. *)
Definition takes_up (e : event) (i n : nat) : Prop := e = ERelay i n \/ e = EReplace i n.
Lemma one_use t i k n e f : NoDup (uses t) -> In e t -> In f t -> takes_up e i n -> takes_up f k n -> e = f.
Proof.
  induction t as [|a t IH]; intros N I J E F; [destruct I|]. change (a :: t) with ([a] ++ t) in N. rewrite uses_app in N.
  assert (U : forall g j, In g t -> takes_up g j n -> In n (uses t)) by (intros g j G [->| ->]; apply uses_in; eauto).
  assert (H : forall g j, takes_up g j n -> uses [g] = [n]) by (intros g j [->| ->]; reflexivity).
  destruct I as [->|I], J as [->|J]; [reflexivity| | |].
  - rewrite (H _ _ E) in N. cbn in N. inversion N as [|? ? N1 _]; subst. destruct N1. exact (U _ _ J F).
  - rewrite (H _ _ F) in N. cbn in N. inversion N as [|? ? N1 _]; subst. destruct N1. exact (U _ _ I E).
  - apply (IH (NoDup_app_remove_l _ _ N) I J E F).
Qed.

(** ** The last row *)
Lemma use_sent jobs p s i n e : Walk jobs p s -> In e (k_t s) -> takes_up e i n -> n < length (c_got (up_of_ s)) /\ exists k, In (k, n) (fwd_pairs (k_t s)).
Proof.
  intros W I E. pose proof (walk_reach _ _ _ W) as X. pose proof (fa_true _ _ (proj1 (exec_facts _ _ _ X)) _ I) as T.
  assert (F : exists v, fetched (up_of_ s) n = Some v) by (destruct E as [->| ->]; cbn [true_of] in T; destruct T as (q & r & ? & T & _); eauto).
  destruct F as (v & F). destruct (got_sent _ _ _ _ _ X F) as (N & r & G & _). split; [apply nth_error_Some; congruence|exact (fwd_pair_of _ _ _ _ X N)].
Qed.
Definition others_right (t : list event) (k : nat) : Prop := forall i n, In (i, n) (fwd_pairs t) -> i <> k -> In (ERelay i n) t.
Theorem last_row jobs p s k m e : Once jobs p s -> others_right (k_t s) k -> In e (k_t s) -> takes_up e k m -> In (k, m) (fwd_pairs (k_t s)).
Proof.
  intros O R I E. apply once_iff in O as [W N]. destruct (use_sent _ _ _ _ _ _ W I E) as (_ & j & P). destruct (Nat.eq_dec j k) as [->|D]; [exact P|exfalso].
  pose proof (one_use _ _ _ _ _ _ N I (R j m P D) E (or_introl eq_refl)) as Q. subst e. destruct E as [E|E]; [injection E as E; exact (D E)|discriminate E].
Qed.

(** ** Without some of the sources *)
Definition of_stream (h : nat -> bool) (e : event) : bool := match e with ERelay i _ | EOwn i | EReplace i _ => h i | _ => false end.
Definition kept (h : nat -> bool) (e : event) : bool := at_gate e && negb (of_stream h e).
Record part_near := PNear { p_client : list observation; p_dn : link; p_up : cconn; p_events : list event; p_notes : list note; p_left : list nat; p_end : bool; p_fail : list (nat * answer) }.
Definition hidden (h : nat -> bool) (s : desk) : part_near :=
  PNear (cl_seen (core_of s)) (g_dn (y_g (core_of s))) (up_of_ s) (filter (kept h) (k_t s)) (k_u s) (k_left s) (x_end (k_x s)) (x_fail (k_x s)).
Definition Hidden (h : nat -> bool) (e : exe) : part_near := hidden h (snd e).
Definition only (k : nat) : nat -> bool := fun i => i =? k.
Definition ODom (jobs : list job) (e : exe) : Prop := Once jobs (fst e) (snd e) /\ Single (k_t (snd e)).
Lemma odom_dom jobs e : ODom jobs e -> Dom jobs e.
Proof. intros [O S]. split; [exact (once_walk _ _ _ O)|exact S]. Qed.
Lemma pairs_kept h t : fwd_pairs (filter (kept h) t) = fwd_pairs t.
Proof. unfold fwd_pairs. induction t as [|e t IH]; [reflexivity|]. destruct e as [i j a b|j a b|j a b|n a b|i n|i|i n]; cbn; rewrite ?IH; try reflexivity; destruct (h i); cbn; rewrite ?IH; reflexivity. Qed.
Lemma event_kept h t t' e : filter (kept h) t = filter (kept h) t' -> kept h e = true -> In e t -> In e t'.
Proof. intros E K I. assert (J : In e (filter (kept h) t)) by (apply filter_In; auto). rewrite E in J. now apply filter_In in J. Qed.

Lemma settle_event t i : In i (settles t) -> exists e, In e t /\ (e = EOwn i \/ exists n, takes_up e i n).
Proof. unfold settles. rewrite in_flat_map. intros (e & I & J). exists e. split; [exact I|]. destruct e; cbn in J; first [destruct J as [->|[]]|destruct J]; unfold takes_up; eauto. Qed.
Lemma event_settles t i e : In e t -> (e = EOwn i \/ exists n, takes_up e i n) -> In i (settles t).
Proof. intros I E. unfold settles. apply in_flat_map. exists e. split; [exact I|]. destruct E as [->|(n & [->| ->])]; now left. Qed.
Theorem last_row_safe jobs e k n0 : ODom jobs e -> ok e -> st e -> In (k, n0) (fwd_pairs (k_t (snd e))) -> others_right (k_t (snd e)) k -> g_said (core_of (snd e)) k <> [] -> ~ In (NFail k) (k_u (snd e)) ->
  Safe (ODom jobs) ok st (Hidden (only k)) (Hidden (only k) e).
Proof.
  intros De Ke Se P0 R Sd Nf. split; [exists e; exact (actual _ _ e De)|]. intros f [Df E]. apply (proj1 (ok_iff _ _ (odom_dom _ _ De))) in Ke. rewrite (ok_iff _ _ (odom_dom _ _ Df)). destruct e as [p s], f as [q s']. unfold Hidden, st in *. cbn [fst snd] in *.
  pose proof (odom_dom _ _ Df) as [W' S']. pose proof (odom_dom _ _ De) as [W S]. destruct De as [O _]. destruct Df as [O' _]. cbn [fst snd] in *.
  unfold hidden in E. injection E as E1 E2 E3 E4 E5 E6 E7 E8.
  pose proof (walk_reach _ _ _ W) as X. pose proof (walk_reach _ _ _ W') as X'. pose proof (proj1 (exec_facts _ _ _ X')) as F'.
  assert (Pr : fwd_pairs (k_t s') = fwd_pairs (k_t s)) by (rewrite <- (pairs_kept (only k)), E4; apply pairs_kept).
  assert (Kp : forall g i, i <> k -> (g = EOwn i \/ exists n, takes_up g i n) -> (In g (k_t s) <-> In g (k_t s'))).
  { intros g i D T. assert (K : kept (only k) g = true) by (unfold kept, only; destruct T as [->|(n & [->| ->])]; cbn; now rewrite (proj2 (Nat.eqb_neq i k) D)). split; apply (event_kept (only k)); auto. }
  assert (R' : others_right (k_t s') k) by (intros i n I D; rewrite Pr in I; apply (Kp _ i D); [right; exists n; now left|exact (R i n I D)]).
  assert (Gs : forall i, g_said (core_of s') i = g_said (core_of s) i) by (intros i; unfold g_said, g_watch, watch_of; now rewrite E2).
  split.
  - intros (i & n & [I N] & Z). destruct (Nat.eq_dec i k) as [->|D]; [exact (N (last_row _ _ _ _ _ _ O' R' I (or_introl eq_refl)))|].
    apply Ke. exists i, n. split; [split; [apply (Kp _ i D); [right; exists n; now left|exact I]|now rewrite <- Pr]|now rewrite <- Gs].
  - destruct Se as [H1 H2 H3 H4 H5 H6]. assert (Gw : gw_seen (core_of s') = gw_seen (core_of s)) by (unfold gw_seen, watch_of; now rewrite E2).
    constructor; rewrite ?E1, ?Gw, ?E3, ?E7; auto.
    + intros i D. rewrite Pr. destruct (H5 i D) as [Q|[Q|Q]]; [now left| |right; right; now rewrite E6].
      destruct (Nat.eq_dec i k) as [->|Dk]; [left; eauto|]. right. left. unfold answer_of in *. destruct (slot (y_g (core_of s)) i) as [a|] eqn:Sl.
      * assert (J : In i (settles (k_t s))) by (apply (slot_settled _ _ _ _ X); congruence). apply settle_event in J as (g & I & T). apply (Kp g i Dk T) in I. pose proof (event_settles _ _ _ I T) as J.
        apply (slot_settled _ _ _ _ X') in J. destruct (slot (y_g (core_of s')) i) as [[? ?]|]; [discriminate|now destruct J].
      * destruct (slot (y_g (core_of s')) i) as [[? ?]|]; [discriminate|]. unfold failed in *. now rewrite E8.
    + intros n Ln. rewrite E5. destruct (H6 n Ln) as [Q|Q]; [left|now right]. apply uses_in in Q as (i & Q).
      assert (T : exists g, In g (k_t s) /\ takes_up g i n) by (destruct Q as [Q|Q]; eexists; (split; [exact Q|unfold takes_up; auto])). clear Q. destruct T as (g & I & T).
      destruct (Nat.eq_dec i k) as [->|D].
      * pose proof (last_row _ _ _ _ _ _ O R I T) as Q. assert (n = n0) as -> by exact (nodup_fst _ _ _ _ S Q P0).
        destruct (walk_sourced _ _ _ _ k (desk_run _ _ (walk_at _ _ _ W'))) as [J|J]; [now rewrite Gs| |rewrite E5 in J; contradiction].
        apply settle_event in J as (g' & I' & [->|(m & T')]).
        -- exfalso. apply (fa_true _ _ F') in I'. rewrite <- Pr in P0. apply fwd_pair_in in P0 as (a & b & P0). apply (fa_true _ _ F') in P0. cbn [true_of] in I', P0.
           destruct I' as (fs & bd & v & A1 & A2 & _). destruct P0 as (_ & fs' & bd' & v' & B1 & B2 & _). rewrite A1 in B1. injection B1 as <- <-. rewrite A2 in B2. discriminate B2.
        -- pose proof (last_row _ _ _ _ _ _ O' R' I' T') as Q'. rewrite Pr in Q'. rewrite (nodup_fst _ _ _ _ S Q' P0) in T'. apply uses_in. exists k. destruct T' as [->| ->]; auto.
      * assert (I' : In g (k_t s')) by (apply (Kp g i D); eauto). apply uses_in. exists i. destruct T as [->| ->]; auto.
Qed.
