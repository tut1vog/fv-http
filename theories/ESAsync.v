(** * ES02-ES04 (file ESAsync): asynchronous FIFO forwarding

    [SDTransJoint.KStep]'s rule [KW] binds two things into one atomic
    step: the intermediary's commit of request [q] on hop 1 and its write
    of [fwd q] on hop 2.  This file takes them apart.

    ES02, the state [ast]: the front system [ax] (whose hop-1 connection
    [s1 (ax a)] carries the intermediary's commits [C]), a pending FIFO
    queue [aq] of requests taken from hop 1 and not yet written on hop
    2, the number [an] of hop-1 commits already handed to the queue, and
    hop 2's [CompTrace] state [ab].

    ES03, the step [AStep], labelled by what it shows ([obs]: a front
    step [OF x x'] or a hop-2 event [OH e]):
    - [AF]: a front step in which the intermediary commits nothing;
    - [AC]: a front step in which the intermediary commits request [r] on
      hop 1 (the front commit; nothing is queued or written);
    - [AE]: the intermediary hands its next committed request (position
      [an]) to the queue (enqueue; an internal step, no label);
    - [AD]: the queue's head [r] is removed and [fwd r] is written on hop
      2 (dequeue-and-write);
    - [AB]: a step of hop 2's reader (delivery, read, close), as [KB].
    Nothing bounds the queue, and the five rules interleave freely: the
    front may run arbitrarily far ahead of hop 2.  Out of scope in this
    phase: retries, dropping, reordering, several connections, fairness.

    ES04, the queue invariant [QInv] (a state property, [es_qinv]): with
    [C = got (s1 x)], [W = fwds s], [Q = aq a], [n = an a],

      firstn n C = Wsrc ++ Q   and   W = map fwd Wsrc   and   n <= |C|

    for some [Wsrc].  Hence ([es_conserve], [es_conserve_all])

      W ++ map fwd Q = map fwd (firstn n C)
      W ++ map fwd (Q ++ skipn n C) = map fwd C

    the second being the user-facing form [W ++ map f Q' = map f C] with
    [Q'] every request committed and not yet written.  [es_source_map]
    states it positionally: the [i]-th entry of [W ++ Q] is (the image
    of) the [i]-th commit, for every [i < n]; so nothing is made up, none
    is forwarded twice, none out of order, and the index map is the
    identity.  When [Q = []] and [n = |C|] the sync invariant [kinv]'s
    [W = map fwd C] comes back ([es_drained_inv]).

    [es_front]: the front part of a run is a run of [StpX].
    [es_drainable]: from every reachable state some continuation of
    enqueues and writes reaches a drained state (a possibility, not a
    fairness-based liveness property). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec ReqFwd CompSpec CompStream CompTrace SDObsJoint SDTransJoint.
Import ListNotations.

Section Async.
  Variables (X : Type) (x0 : X) (StpX : X -> X -> Prop) (s1 : X -> CompTrace.st byte qwrite request).
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (P3 : qwrite -> Prop) (mr3 : mreader request byte).

  Local Abbreviation St := (CompTrace.st byte qwrite request).
  Local Abbreviation Step3 := (CompTrace.Step byte qwrite request wb3 P3 mr3).
  Local Abbreviation got s := (s_got byte qwrite request s).
  Local Abbreviation fwds s := (s_fwd byte qwrite request s).

  (** ** ES02: the asynchronous state *)
  Record ast := AS {
    ax : X;              (** the front system (hop 1 is [s1 ax]) *)
    aq : list request;   (** pending FIFO queue, head first *)
    an : nat;            (** hop-1 commits handed to the queue so far *)
    ab : St;             (** hop 2 *)
  }.

  Definition a0 : ast := AS x0 [] 0 (init byte qwrite request).

  (** What a step shows: a front step, or an event of hop 2. *)
  Inductive obs := OF (x x' : X) | OH (e : ev qwrite).

  (** ** ES03: the asynchronous step *)
  Inductive AStep : ast -> list obs -> ast -> Prop :=
  | AF x x' q n s : StpX x x' -> got (s1 x') = got (s1 x) ->
      AStep (AS x q n s) [OF x x'] (AS x' q n s)
  | AC x x' q n s r : StpX x x' -> got (s1 x') = got (s1 x) ++ [r] ->
      AStep (AS x q n s) [OF x x'] (AS x' q n s)
  | AE x q n s r : nth_error (got (s1 x)) n = Some r ->
      AStep (AS x q n s) [] (AS x (q ++ [r]) (S n) s)
  | AD x r q n s s' : Step3 s (EWrite qwrite (fwd r)) s' ->
      AStep (AS x (r :: q) n s) [OH (EWrite qwrite (fwd r))] (AS x q n s')
  | AB x q n s s' e : bev e -> Step3 s e s' ->
      AStep (AS x q n s) [OH e] (AS x q n s').

  (** A run, with the concatenation of its labels. *)
  Inductive ARun : ast -> list obs -> Prop :=
  | AR0 : ARun a0 []
  | ARS a a' t o : ARun a t -> AStep a o a' -> ARun a' (t ++ o).

  (** The two projections of a label list. *)
  Definition fsteps (t : list obs) : list (X * X) :=
    flat_map (fun o => match o with OF x x' => [(x, x')] | OH _ => [] end) t.
  Definition hevs (t : list obs) : list (ev qwrite) :=
    flat_map (fun o => match o with OF _ _ => [] | OH e => [e] end) t.

  Lemma fsteps_app t u : fsteps (t ++ u) = fsteps t ++ fsteps u.
  Proof. apply flat_map_app. Qed.
  Lemma hevs_app t u : hevs (t ++ u) = hevs t ++ hevs u.
  Proof. apply flat_map_app. Qed.

  (** Every front step of a run commits at most one request on hop 1. *)
  Definition Stp1 (y y' : X) : Prop :=
    StpX y y' /\ (got (s1 y') = got (s1 y) \/ exists r, got (s1 y') = got (s1 y) ++ [r]).

  Lemma astep_front a o a' : AStep a o a' ->
    (ax a' = ax a /\ fsteps o = []) \/ (Stp1 (ax a) (ax a') /\ fsteps o = [(ax a, ax a')]).
  Proof.
    intros St. destruct St; cbn; [right|right|left|left|left]; repeat split; eauto.
  Qed.

  (** The front part of an asynchronous run is a run of [StpX]
      (as [SDTransJoint.kfront]). *)
  Theorem es_front a t : ARun a t -> exists hx, ReachH X x0 StpX (ax a) hx.
  Proof.
    induction 1 as [|a a' t o _ (hx & Hx) St]; [exists []; constructor|].
    destruct St; cbn [ax] in *; try (exists hx; exact Hx); exists (hx ++ [x]); econstructor; eassumption.
  Qed.

  (** ** ES04: the queue invariant *)
  Definition QInv (a : ast) : Prop :=
    exists Wsrc, firstn (an a) (got (s1 (ax a))) = Wsrc ++ aq a /\ fwds (ab a) = map fwd Wsrc /\
      an a <= length (got (s1 (ax a))).

  (** Hop 2 on its own, as [kinv] has it. *)
  Definition HInv (a : ast) : Prop :=
    Reach byte qwrite request wb3 P3 mr3 (ab a) /\ s_tail _ _ _ (ab a) = [] /\ s_fclosed _ _ _ (ab a) = false.

  Lemma bev_fwds s e s' : bev e -> Step3 s e s' ->
    fwds s' = fwds s /\ s_tail _ _ _ s' = s_tail _ _ _ s /\ s_fclosed _ _ _ s' = s_fclosed _ _ _ s.
  Proof. intros B St. inversion St; subst; cbn in *; try contradiction; auto. Qed.

  Lemma write_fwds s w s' : Step3 s (EWrite qwrite w) s' ->
    fwds s' = fwds s ++ [w] /\ s_tail _ _ _ s' = s_tail _ _ _ s /\ s_fclosed _ _ _ s' = false /\ P3 w.
  Proof. intros St. inversion St; subst; cbn. auto. Qed.

  Lemma firstn_app_grow (l d : list request) n : n <= length l -> firstn n (l ++ d) = firstn n l.
  Proof. intros L. rewrite firstn_app. replace (n - length l) with 0 by lia. rewrite firstn_O, app_nil_r. reflexivity. Qed.

  Lemma firstn_S_nth {T} (l : list T) j w : nth_error l j = Some w -> firstn (S j) l = firstn j l ++ [w].
  Proof.
    revert l. induction j as [|j IH]; intros [|b l] E; try discriminate E.
    - injection E as ->. reflexivity.
    - cbn in E. change (firstn (S (S j)) (b :: l)) with (b :: firstn (S j) l). rewrite (IH l E). reflexivity.
  Qed.

  Theorem es_qinv a t : ARun a t -> QInv a /\ HInv a.
  Proof.
    induction 1 as [|a a' t o H (IQ & IH) St].
    - split; [exists []; cbn; auto with arith|]. split; [constructor|]. auto.
    - destruct IQ as (Ws & E & F & L). destruct IH as (R & Tl & Fc).
      destruct St as [x x' q n s Sx G|x x' q n s r Sx G|x q n s r Er|x r q n s s' W|x q n s s' e B W];
        unfold QInv, HInv; cbn [ax aq an ab] in *.
      + split; [exists Ws; rewrite G; auto|]. split; [exact R|auto].
      + split; [|split; [exact R|auto]]. exists Ws. rewrite G, length_app, firstn_app_grow by exact L. split; [exact E|].
        split; [exact F|lia].
      + split; [|split; [exact R|auto]]. exists Ws.
        assert (Ln : n < length (got (s1 x))) by (apply nth_error_Some; congruence).
        rewrite (firstn_S_nth _ _ _ Er), E, app_assoc. auto.
      + destruct (write_fwds _ _ _ W) as (Fw & Tw & Cw & _).
        split; [|split; [econstructor; eassumption|]; rewrite ?Tw, ?Cw; auto].
        exists (Ws ++ [r]). rewrite <- app_assoc. split; [exact E|]. rewrite Fw, F, map_app. auto.
      + destruct (bev_fwds _ _ _ B W) as (Fw & Tw & Cw).
        split; [exists Ws; rewrite Fw; auto|]. split; [econstructor; eassumption|]. rewrite Tw, Cw. auto.
  Qed.

  (** The two forms of the conservation equation. *)
  Corollary es_conserve a t : ARun a t ->
    fwds (ab a) ++ map fwd (aq a) = map fwd (firstn (an a) (got (s1 (ax a)))).
  Proof. intros H. destruct (proj1 (es_qinv a t H)) as (Ws & E & F & _). rewrite E, F, map_app. reflexivity. Qed.

  Corollary es_conserve_all a t : ARun a t ->
    fwds (ab a) ++ map fwd (aq a ++ skipn (an a) (got (s1 (ax a)))) = map fwd (got (s1 (ax a))).
  Proof.
    intros H. destruct (proj1 (es_qinv a t H)) as (Ws & E & F & _).
    rewrite <- (firstn_skipn (an a) (got (s1 (ax a)))) at 2. rewrite E, F, <- !map_app, app_assoc. reflexivity.
  Qed.

  (** Positional conservation: entry [i] of [W ++ Q] comes from commit
      [i], for exactly the first [n] commits. *)
  Theorem es_source_map a t : ARun a t ->
    length (fwds (ab a)) + length (aq a) = an a /\ an a <= length (got (s1 (ax a))) /\
    forall i, i < an a -> exists r, nth_error (got (s1 (ax a))) i = Some r /\
      (i < length (fwds (ab a)) -> nth_error (fwds (ab a)) i = Some (fwd r)) /\
      (length (fwds (ab a)) <= i -> nth_error (aq a) (i - length (fwds (ab a))) = Some r).
  Proof.
    intros H. destruct (proj1 (es_qinv a t H)) as (Ws & E & F & L).
    assert (Ln : length Ws + length (aq a) = an a)
      by (apply (f_equal (@length _)) in E; rewrite length_firstn, length_app in E; lia).
    rewrite F, length_map. split; [exact Ln|]. split; [exact L|]. intros i Li.
    assert (Ei : nth_error (got (s1 (ax a))) i = nth_error (Ws ++ aq a) i)
      by (rewrite <- E, nth_error_firstn; destruct (Nat.ltb_spec i (an a)); [reflexivity|lia]).
    destruct (nth_error (Ws ++ aq a) i) as [r|] eqn:Er; [|apply nth_error_None in Er; rewrite length_app in Er; lia].
    exists r. split; [exact Ei|]. split.
    - intros Lw. rewrite nth_error_map. rewrite nth_error_app1 in Er by exact Lw. rewrite Er. reflexivity.
    - intros Lw. rewrite nth_error_app2 in Er by exact Lw. exact Er.
  Qed.

  (** Drained: nothing queued, everything committed handed over. *)
  Definition Drained (a : ast) : Prop := aq a = [] /\ an a = length (got (s1 (ax a))).

  (** At a drained state the synchronous invariant ([kinv]'s second
      conjunct) holds again. *)
  Corollary es_drained_inv a t : ARun a t -> Drained a -> fwds (ab a) = map fwd (got (s1 (ax a))).
  Proof.
    intros H (Q & N). pose proof (es_conserve a t H) as E. rewrite Q, N, firstn_all, app_nil_r in E. exact E.
  Qed.

  (** ** Drainability (a possibility property, not fair liveness)

      From every reachable state there is a continuation, made of
      enqueues and dequeue-and-writes only (no front step, no hop-2
      reader step), that ends drained, provided hop 2 accepts every
      forward ([P3 (fwd q)] for each commit; [SWrite]'s premise).  This
      is existential: no fairness assumption says a scheduler takes
      it. *)
  Lemma enq_all k a t : ARun a t -> an a + k = length (got (s1 (ax a))) ->
    exists a', ARun a' t /\ ax a' = ax a /\ ab a' = ab a /\ an a' = length (got (s1 (ax a))) /\
      aq a' = aq a ++ skipn (an a) (got (s1 (ax a))).
  Proof.
    revert a t. induction k as [|k IH]; intros [x q n s] t H L; cbn [ax aq an ab] in *.
    - exists (AS x q n s). cbn. rewrite skipn_all2 by lia. rewrite app_nil_r. repeat split; auto; lia.
    - destruct (nth_error (got (s1 x)) n) as [r|] eqn:Er; [|apply nth_error_None in Er; lia].
      assert (H' : ARun (AS x (q ++ [r]) (S n) s) (t ++ [])) by (eapply ARS; [exact H|apply AE; exact Er]).
      rewrite app_nil_r in H'. destruct (IH _ _ H' ltac:(cbn; lia)) as (a' & H2 & E1 & E2 & E3 & E4).
      cbn [ax aq an ab] in *. exists a'. repeat split; auto. rewrite E4, <- app_assoc. f_equal.
      clear - Er. revert n Er. induction (got (s1 x)) as [|b l IHl]; intros [|n] E; try discriminate E.
      + injection E as ->. reflexivity.
      + exact (IHl n E).
  Qed.

  Lemma deq_all Q a t : ARun a t -> aq a = Q -> Forall (fun q => P3 (fwd q)) Q ->
    exists a' u, ARun a' (t ++ u) /\ ax a' = ax a /\ an a' = an a /\ aq a' = [] /\ fsteps u = [].
  Proof.
    revert a t. induction Q as [|r Q IH]; intros [x q n s] t H E F; cbn [ax aq an ab] in *; subst q.
    - exists (AS x [] n s), []. rewrite app_nil_r. auto.
    - inversion F as [|? ? Pr FQ]; subst.
      destruct (proj2 (es_qinv _ _ H)) as (_ & _ & Fc). cbn [ab] in Fc.
      assert (W : Step3 s (EWrite qwrite (fwd r))
                    (CompTrace.St _ _ _ (fwds s ++ [fwd r]) (s_tail _ _ _ s) false (s_dlv _ _ _ s) (got s)
                       (s_pos _ _ _ s) (s_bclosed _ _ _ s)))
        by (apply SWrite; assumption).
      assert (H' := ARS _ _ _ _ H (AD _ _ _ _ _ _ W)).
      destruct (IH _ _ H' eq_refl FQ) as (a' & u & H2 & E1 & E2 & E3 & E4). cbn [ax an] in *.
      exists a', ([OH (EWrite qwrite (fwd r))] ++ u). rewrite app_assoc, fsteps_app, E4. auto.
  Qed.

  Theorem es_drainable a t : ARun a t -> Forall (fun q => P3 (fwd q)) (got (s1 (ax a))) ->
    exists a' u, ARun a' (t ++ u) /\ Drained a' /\ ax a' = ax a /\ fsteps u = [].
  Proof.
    intros H F. destruct (proj1 (es_qinv a t H)) as (Ws & E & _ & L).
    destruct (enq_all (length (got (s1 (ax a))) - an a) a t H ltac:(lia)) as (a1 & H1 & X1 & _ & N1 & Q1).
    assert (F1 : Forall (fun q => P3 (fwd q)) (aq a1)).
    { rewrite Q1. apply Forall_app. split.
      - rewrite <- (firstn_skipn (an a) (got (s1 (ax a)))), E in F. apply Forall_app in F as [F _].
        apply Forall_app in F as [_ F]. exact F.
      - rewrite <- (firstn_skipn (an a) (got (s1 (ax a)))) in F. apply Forall_app in F as [_ F]. exact F. }
    destruct (deq_all (aq a1) a1 t H1 eq_refl F1) as (a2 & u & H2 & X2 & N2 & Q2 & Fu).
    exists a2, u. split; [exact H2|]. split; [split; [exact Q2|rewrite N2, N1, X2, X1; reflexivity]|].
    split; [rewrite X2, X1; reflexivity|exact Fu].
  Qed.
End Async.

Arguments AS {X}.
Arguments OF {X}. Arguments OH {X}.
