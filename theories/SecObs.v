(** * X01: the five properties on one observation of the chain

    [SecLattice] related the five properties on a single pair of lists
    and stated the lifecycle as a separate list predicate.  On the chain
    front end -> nginx -> back end the properties compare different
    things: hop 1 compares nginx's reads with the front end's writes,
    hop 2 the back end's reads with nginx's writes (other bytes, other
    fields), end to end the back end's reads with the front end's
    writes, and the lifecycle is about where nginx stopped.  Here they
    are all stated on one record, [cobs]:

    - [o_s1] / [o_r1]: hop 1, sent by the front end, read by nginx;
    - [o_s2] / [o_r2]: hop 2, written by nginx, read by the back end;
    - [o_close]: the lifecycle, the number of requests nginx read on
      the client connection when it closed it ([None]: not closed).

    The five predicates ([BoundaryO], [RequestO], [OriginO], [OrderO],
    [ConnO]) and [Secure], their conjunction.  Then:

    - [origin_order_o]: Origin gives Order; [five_from_four]: Boundary,
      Request, Origin and Connection give all five;
    - [obs_indep_boundary], [obs_indep_request], [obs_indep_origin],
      [obs_indep_conn]: each of the four fails on some observation where
      the other three (and Order, except where Origin fails and Order is
      kept) hold, with hop 2's writes different from hop 1's (rewritten
      authority), so the end-to-end and per-hop comparisons are not
      conflated.  The witnesses are abstract observations, not runs;
    - [chain_obs_secure]: the observation of the real chain model
      ([obs_chain]: nginx's closing reader on hop 1, its relay on hop 2,
      lifecycle [close_at] from its close flag) satisfies [Secure] for
      every faithful back end.  Its [ConnO] part ([close_at_reads],
      [close_at_relay]) holds at every closing request, not only the
      first ([Security.ConnI] has only the first);
    - [trace_closed_frozen]: in the joint execution, once nginx closed
      the client connection, its commits and its hop-2 writes never
      change again: the lifecycle as a property of the trace.

    So the minimal sufficient set is {Boundary, Request, Origin,
    Connection} on [cobs], each needed, Order derived. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun FwdSer ReqFwd Pair ReqFwdSp
  CompSpec CompStream CompRefine CompTrace Middle RelayClose InstH1 SpFull NgxFull NgxPolicy NgxE2E
  ScopeCompose ClosePolicy Security SecTight ChainTrace.
From FvHttp Require NgxReq.
Import ListNotations.

Section Obs.
  Variable O : Type.
  Abbreviation L := (h1_lreq O).

  Record cobs := CObs {
    o_s1 : list L; o_r1 : list L;
    o_s2 : list L; o_r2 : list L;
    o_close : option nat;
  }.

  Definition BoundaryO (o : cobs) : Prop :=
    Boundary _ _ _ _ _ _ (o_r1 o) (o_s1 o) /\ Boundary _ _ _ _ _ _ (o_r2 o) (o_s2 o).
  Definition RequestO W N (o : cobs) : Prop := RequestI O W N (o_r2 o) (o_s1 o).
  Definition OriginO (o : cobs) : Prop := OriginI O (o_r2 o) (o_s1 o).
  Definition OrderO (o : cobs) : Prop := OrderI O (o_r2 o) (o_s1 o).
  Definition ConnO (o : cobs) : Prop :=
    forall k, o_close o = Some k -> length (o_r1 o) <= k /\ length (o_s2 o) <= k.

  Definition Secure W N (o : cobs) : Prop :=
    BoundaryO o /\ RequestO W N o /\ OriginO o /\ OrderO o /\ ConnO o.

  Theorem origin_order_o o : OriginO o -> OrderO o.
  Proof. intros I. split; [apply identity_order, I|apply identity_cardinality, I]. Qed.

  Theorem five_from_four W N o : BoundaryO o -> RequestO W N o -> OriginO o -> ConnO o -> Secure W N o.
  Proof. intros B R I C. split; [exact B|]. split; [exact R|]. split; [exact I|]. split; [apply origin_order_o, I|exact C]. Qed.

  (** Hop 2 receives no more than nginx wrote. *)
  Lemma boundary_o_card o : BoundaryO o -> length (o_r2 o) <= length (o_s2 o).
  Proof. intros [_ B]. exact (boundary_cardinality _ _ _ _ _ _ _ _ B). Qed.
End Obs.

Arguments CObs {O}.

(** ** Independence on [cobs] *)
Section Witness.
  Variables (hostv : bytes) (Nb : bytes -> Prop).
  Abbreviation Wc := (W_e2e hostv).
  Abbreviation Nc := (N_chain Nb).

  Definition lq (seq : nat) (org : bool) (e : nat) (m : bytes) (a : bytes) : h1_lreq bool :=
    LReq (IdH1 0 seq) org e (m, [], (1, 1), []) [a] (fun _ => []).

  (** Front end's request: authority [a]; nginx's write of it: authority
      [hostv], another end; the back end's read of it. *)
  Definition s1x : list (h1_lreq bool) := [lq 0 false 10 [x00] [x01]].
  Definition s2x : list (h1_lreq bool) := [lq 0 false 12 [x00] hostv].

  Lemma pb1 {X Y} (R : X -> Y -> Prop) a b : R a b -> prefix_by R [a] [b].
  Proof. intros H. exists 1. split; [cbn; lia|]. cbn. constructor; [exact H|constructor]. Qed.

  Lemma npb1 {X Y} (R : X -> Y -> Prop) a b : ~ R a b -> ~ prefix_by R [a] [b].
  Proof. intros N (k & Hk & F). destruct k as [|k]; cbn in F; inversion F; subst. contradiction. Qed.

  Lemma req1 org e m a org' e' m' :
    m = m' -> org = org' ->
    RequestI bool Wc Nc [lq 0 org e m hostv] [lq 0 org' e' m' a] /\
    OriginI bool [lq 0 org e m hostv] [lq 0 org' e' m' a] /\ OrderI bool [lq 0 org e m hostv] [lq 0 org' e' m' a].
  Proof.
    intros -> ->. assert (I : OriginI bool [lq 0 org' e m' hostv] [lq 0 org' e' m' a]) by (apply pb1; split; reflexivity).
    split; [|split; [exact I|split; [apply identity_order, I|apply identity_cardinality, I]]].
    split; [apply pb1; reflexivity|]. split; [apply pb1; reflexivity|]. apply pb1. intros; reflexivity.
  Qed.

  Definition good : cobs bool := CObs s1x s1x s2x [lq 0 false 12 [x00] hostv] None.

  Theorem obs_good : Secure bool Wc Nc good.
  Proof.
    destruct (req1 false 12 [x00] [x01] false 10 [x00] eq_refl eq_refl) as (R & I & Or).
    split; [split; apply pb1; reflexivity|]. split; [exact R|]. split; [exact I|]. split; [exact Or|].
    intros k E. discriminate E.
  Qed.

  Theorem obs_indep_boundary : exists o : cobs bool,
    RequestO bool Wc Nc o /\ OriginO bool o /\ OrderO bool o /\ ConnO bool o /\ ~ BoundaryO bool o.
  Proof.
    exists (CObs s1x s1x s2x [lq 0 false 13 [x00] hostv] None).
    destruct (req1 false 13 [x00] [x01] false 10 [x00] eq_refl eq_refl) as (R & I & Or).
    split; [exact R|]. split; [exact I|]. split; [exact Or|]. split; [intros k E; discriminate E|].
    intros [_ B]. revert B. apply npb1. cbn. discriminate.
  Qed.

  Theorem obs_indep_request : exists o : cobs bool,
    BoundaryO bool o /\ OriginO bool o /\ OrderO bool o /\ ConnO bool o /\ ~ RequestO bool Wc Nc o.
  Proof.
    exists (CObs s1x s1x s2x [lq 0 false 12 [x01] hostv] None).
    assert (I : OriginI bool [lq 0 false 12 [x01] hostv] s1x) by (apply pb1; split; reflexivity).
    split; [split; apply pb1; reflexivity|]. split; [exact I|].
    split; [split; [apply identity_order, I|apply identity_cardinality, I]|]. split; [intros k E; discriminate E|].
    intros (C & _). revert C. apply npb1. cbn. discriminate.
  Qed.

  (** Origin fails, Order holds: Order does not give Origin. *)
  Theorem obs_indep_origin : exists o : cobs bool,
    BoundaryO bool o /\ RequestO bool Wc Nc o /\ OrderO bool o /\ ConnO bool o /\ ~ OriginO bool o.
  Proof.
    exists (CObs s1x s1x s2x [lq 0 true 12 [x00] hostv] None).
    split; [split; apply pb1; reflexivity|].
    split; [split; [apply pb1; reflexivity|split; [apply pb1; reflexivity|apply pb1; intros; reflexivity]]|].
    split; [split; [constructor; constructor|unfold Cardinality; cbn; lia]|]. split; [intros k E; discriminate E|].
    apply npb1. cbn. intros [_ E]. discriminate E.
  Qed.

  (** Connection fails: nginx closed after the first request and still
      wrote a second, which the back end read faithfully. *)
  Theorem obs_indep_conn : exists o : cobs bool,
    BoundaryO bool o /\ RequestO bool Wc Nc o /\ OriginO bool o /\ OrderO bool o /\ ~ ConnO bool o.
  Proof.
    set (s1 := [lq 0 false 10 [x00] [x01]; lq 1 false 20 [x00] [x01]]).
    set (s2 := [lq 0 false 12 [x00] hostv; lq 1 false 24 [x00] hostv]).
    exists (CObs s1 [lq 0 false 10 [x00] [x01]] s2 s2 (Some 1)).
    assert (P : forall (R : h1_lreq bool -> h1_lreq bool -> Prop) l1 l2,
               Forall2 R l1 l2 -> length l2 = 2 -> prefix_by R l1 l2).
    { intros R l1 l2 F L. exists 2. split; [lia|]. rewrite firstn_all2 by lia. exact F. }
    assert (I : OriginI bool s2 s1) by (apply P; [repeat constructor|reflexivity]).
    split; [split; [exists 1; split; [cbn; lia|]; cbn; repeat constructor|apply P; [repeat constructor|reflexivity]]|].
    split; [split; [apply P; [repeat constructor|reflexivity]|split; [apply P; [repeat constructor|reflexivity]|]]|].
    { apply P; [repeat constructor; intros; reflexivity|reflexivity]. }
    split; [exact I|]. split; [split; [apply identity_order, I|apply identity_cardinality, I]|].
    intros C. destruct (C 1 eq_refl) as [_ H]. cbn in H. lia.
  Qed.
End Witness.

(** ** The chain model's observation *)

(** Where nginx's close flag stops it on hop 1: the number of requests
    its closing reader takes, if one of them closes. *)
Fixpoint close_at (lim : nat) (early : bytes -> bytes -> bool) (fuel : nat) (x : bytes) : option nat :=
  match fuel with
  | 0 => None
  | S f =>
      match ngx_close_mr lim early x with
      | MAcc _ r c => if c then Some 1 else option_map S (close_at lim early f r)
      | _ => None
      end
  end.

Lemma close_at_reads lim early fuel : forall x k, close_at lim early fuel x = Some k ->
  length (mstream (ngx_close_mr lim early) fuel x) <= k.
Proof.
  induction fuel as [|f IH]; intros x k E; [discriminate E|]. cbn in E |- *.
  destruct (ngx_close_mr lim early x) as [q r c| |]; try discriminate E.
  destruct c; [injection E as <-; cbn; lia|].
  destruct (close_at lim early f r) as [k'|] eqn:E'; [|discriminate E]. injection E as <-.
  cbn. specialize (IH r k' E'). lia.
Qed.

Lemma close_at_relay lim early hostv buffering part fuel : forall x k, close_at lim early fuel x = Some k ->
  length (ngx_relay_close lim early hostv buffering part fuel x) <= k.
Proof.
  induction fuel as [|f IH]; intros x k E; [discriminate E|]. cbn [close_at ngx_relay_close] in E |- *.
  rewrite ngx_close_mr_eq in E. unfold ngx_full_mr_close in E.
  destruct (NgxReq.ngx_req lim x) as [m t v fs b r c| |]; try discriminate E.
  destruct (c || early m t) eqn:C.
  - injection E as <-. destruct (ngx_fwd_ok hostv m t fs); cbn; lia.
  - destruct (close_at lim early f r) as [k'|] eqn:E'; [|discriminate E]. injection E as <-.
    destruct (ngx_fwd_ok hostv m t fs); cbn; [specialize (IH r k' E'); lia|lia].
Qed.

Section Chain.
  Variable O : Type.
  Variables (conn : nat) (orgs : nat -> O).

  Definition obs_chain mr lim early hostv buffering part fuel fuel2 (ws : list qwrite) : cobs O :=
    let ws2 := ngx_hop2 lim early hostv buffering part fuel ws in
    CObs (h1_sent O conn orgs ws) (ngx_read_close O conn orgs lim early fuel ws)
         (h1_sent_sp O conn orgs ws2) (chain_read O conn orgs mr fuel2 ws2)
         (close_at lim early fuel (qstream ws)).

  Theorem chain_obs_secure mr Rb Nb lim early hostv buffering part fuel fuel2 ws :
    faithful_exact byte qwrite request request qw_bytes_sp qw_full Rb qw_ok mr -> BackSem Rb Nb ->
    Forall qw_ok ws -> (forall b, concat (part b) = b) ->
    Secure O (W_e2e hostv) (N_chain Nb) (obs_chain mr lim early hostv buffering part fuel fuel2 ws).
  Proof.
    intros Hb HB Hws Hp.
    destruct (chain_security_close O conn orgs mr Rb Nb lim early hostv buffering part fuel fuel2 ws Hb HB Hws Hp)
      as (B & R & I & _ & _).
    apply five_from_four; [exact B|exact R|exact I|].
    intros k E. cbn [o_r1 o_s2 o_close obs_chain] in E |- *. split.
    - unfold ngx_read_close. rewrite imap_length, <- (length_map fst), mstream_at_fst. exact (close_at_reads _ _ _ _ _ E).
    - unfold h1_sent_sp, ngx_hop2. rewrite imap_length, ends_length. exact (close_at_relay _ _ _ _ _ _ _ _ E).
  Qed.
End Chain.

(** ** The lifecycle in the joint execution *)
Lemma step1_closed_got wb mr (s s' : CompTrace.st byte qwrite request) e :
  CompTrace.Step byte qwrite request wb qw_ok mr s e s' -> s_bclosed _ _ _ s = true ->
  s_got _ _ _ s' = s_got _ _ _ s /\ s_bclosed _ _ _ s' = true.
Proof. intros H C. inversion H; subst; cbn; auto; congruence. Qed.

Theorem trace_closed_frozen lim early hostv buffering part mr2 S S' :
  JStep lim early hostv buffering part mr2 S S' -> s_bclosed _ _ _ (j1 S) = true ->
  s_got _ _ _ (j1 S') = s_got _ _ _ (j1 S) /\ s_fwd _ _ _ (j2 S') = s_fwd _ _ _ (j2 S) /\
  s_bclosed _ _ _ (j1 S') = true.
Proof.
  intros St C. inversion St as [s1 s1' s2 e Fe S1 | s1 s1' s2 s2' q S1 G Ok S2 | s1 s1' s1'' s2 q S1 G Ok S1b
                               | s1 s1' s2 S1 G | s1 s1' s2 S1 | s1 s2 s2' e Be S2]; subst; cbn [j1 j2] in *.
  - destruct (step1_closed_got _ _ _ _ _ S1 C) as [G B]. auto.
  - destruct (step_read_open _ _ _ _ S1) as [Op _]. congruence.
  - destruct (step_read_open _ _ _ _ S1) as [Op _]. congruence.
  - destruct (step_read_open _ _ _ _ S1) as [Op _]. congruence.
  - destruct (step1_closed_got _ _ _ _ _ S1 C) as [G B]. auto.
  - destruct (back_ev_ne e Be) as [N1 N2]. rewrite (step_back _ _ _ _ _ S2 N1 N2). auto.
Qed.
