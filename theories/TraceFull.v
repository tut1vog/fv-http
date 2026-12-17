(** * V02: profile trace refinement on the full observation

    [TraceRefine.profile_trace_safe_close] carries a trace property [R]
    of profile [q]'s system to profile [p]'s ([profile_le p q]) as
    [exists b, req_sim a b /\ R b y]; its H1 instance
    [h1_profile_trace_safe_close] then reads [R] at the projection
    [mtb] (method, target, content).  This file removes the existential
    for every observation compatible with [req_sim] and instantiates it
    with the whole request.

    - [ReqSimCompat R]: [req_sim a b -> R b y -> R a y].
      [profile_trace_safe_compat]: for such [R], [p]'s system satisfies
      [CompTrace.Inv] with [R] itself.
    - [req_sim_compat]: [req_sim] against the written request
      ([InstH1.qw_full]) is compatible; [h1_full_trace_safe_close]:
      every reachable state of profile [p]'s system (close flag kept)
      commits a [req_sim] prefix of the full written requests, at every
      moment of every interleaving, with the boundary invariant.
    - [h1_profile_trace_semantic]: the same read through [InstH1]'s
      logical requests: [CompSpec.Semantic] with [InstH1.W_h1] on all
      field names (content with version, Host, every header and trailer
      field), for profile [p]'s system, as [InstH1.h1_trace_semantic]
      states it for one profile.

    The trace inclusion behind these is [TraceRefine.trace_refines]: an
    inclusion after relabelling the back end's read events, not equality
    of raw event lists. *)

From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main Mono SpRun Prefix ReqFwd CompSpec CompStream CompRefine CompTrace
  ProfileRefine CloseExec TraceRefine InstH1.
From FvHttp Require Stream.
Import ListNotations.

Definition ReqSimCompat {Y} (R : request -> Y -> Prop) : Prop :=
  forall a b y, req_sim a b -> R b y -> R a y.

Lemma prefix_by_compat {Y} (R : request -> Y -> Prop) l1 l2 :
  ReqSimCompat R -> prefix_by (fun a y => exists b, req_sim a b /\ R b y) l1 l2 -> prefix_by R l1 l2.
Proof.
  intros C. apply prefix_by_impl. intros a y (b & Hs & Hr). exact (C a b y Hs Hr).
Qed.

Theorem profile_trace_safe_compat {W Q} p q (wbytes : W -> bytes) (view : W -> Q) (R : request -> Q -> Prop) (P : W -> Prop) :
  profile_le p q -> ReqSimCompat R ->
  faithful_tr wbytes view R P (Stream.spec_mr q) -> accept_stable (Stream.spec_mr q) ->
  forall s, Reach byte W request wbytes P (Stream.spec_mr p) s -> Inv byte W Q request wbytes view R P s.
Proof.
  intros Hle C Hf Hs s Re. destruct (profile_trace_safe_close p q wbytes view R P Hle Hf Hs s Re) as (I1 & I2 & I3 & I4).
  split; [exact I1|]. split; [exact (prefix_by_compat R _ _ C I2)|]. split; assumption.
Qed.

(** ** The full written request *)

Lemma req_sim_compat : ReqSimCompat req_sim.
Proof. intros a b y H1 H2. exact (req_sim_trans _ _ _ H1 H2). Qed.

Lemma spec_mr_full q : Stream.spec_mr q = spec_full_mr q.
Proof. reflexivity. Qed.

Theorem h1_full_trace_safe_close p q s :
  profile_le p q -> Reach byte qwrite request qw_bytes qw_ok (Stream.spec_mr p) s ->
  Inv byte qwrite request request qw_bytes qw_full req_sim qw_ok s.
Proof.
  intros Hle. apply (profile_trace_safe_compat p q qw_bytes qw_full req_sim qw_ok Hle req_sim_compat).
  - rewrite spec_mr_full. apply spec_full_tr.
  - rewrite spec_mr_full. apply spec_full_stable.
Qed.

Section Trace.
  Variable O : Type.
  Variables (conn : nat) (orgs : nat -> O).

  Theorem h1_profile_trace_semantic p q s :
    profile_le p q -> Reach byte qwrite request qw_bytes qw_ok (Stream.spec_mr p) s ->
    Semantic _ _ _ _ _ _ W_h1 (fun _ => True) (h1_got O conn orgs s) (h1_fwd O conn orgs s) /\
    (s_bclosed _ _ _ s = false ->
     s_pos _ _ _ s = length (CompRefine.carrier qw_bytes (firstn (length (s_got _ _ _ s)) (s_fwd _ _ _ s)))).
  Proof.
    intros Hle Re. destruct (h1_full_trace_safe_close p q s Hle Re) as (_ & P & B & _). split; [|exact B].
    apply prefix_by_map_r in P. unfold h1_got, h1_fwd.
    refine (prefix_by_imap _ _ _ _ 0 _ _ _ P).
    intros i r w Hs. apply req_sim_meaning. exact Hs.
  Qed.
End Trace.
