(** * W05: the composed execution against the batch chain

    [ChainTrace.chain_trace_safe] states the five properties at every
    reachable joint state; [CompTrace.trace_batch] relates one hop's
    trace to its batch parser.  Here the two meet: at every reachable
    joint state of [ChainTrace.JStep],

    - nginx's writes on hop 2 are exactly [fwd_of] of a prefix of its
      commits on hop 1, every one of them passing [ok_of], and that
      prefix is all of its commits or all but the last, which failed
      [ok_of] and after which nginx closed the client connection
      ([Fwd], [chain_fwd]);
    - nginx never aborts a write on hop 2 and never closes it, so the
      hop-2 wire is the carrier of those writes, with no aborted tail;
    - the commits of both receivers are prefixes of the batch pipeline
      run on the front end's wire as it stands: parse hop 1 with nginx's
      closing reader, forward the first [n] requests with [fwd_of],
      parse the result with the back end's reader ([chain_batch],
      [chain_trace_batch]).

    So the joint trace computes, at every moment, a prefix of the
    composition of the batch models: delivery schedules and
    interleavings change how far each receiver has got, not what it
    gets.  The step-by-step relation reuses [trace_batch] on each hop
    unchanged. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun FwdSer ReqFwd Pair ReqFwdSp
  CompSpec CompStream CompRefine CompTrace Middle RelayClose InstH1 SpFull NgxFull NgxPolicy NgxE2E
  ScopeCompose ClosePolicy ChainTrace.
Import ListNotations.

(** ** Hop-2 steps that are not nginx's writes *)
Lemma step_back_frame wb mr (s s' : st) e :
  CompTrace.Step byte qwrite request wb qw_ok mr s e s' -> back_ev e ->
  s_fwd _ _ _ s' = s_fwd _ _ _ s /\ s_tail _ _ _ s' = s_tail _ _ _ s /\ s_fclosed _ _ _ s' = s_fclosed _ _ _ s.
Proof. intros H B. inversion H; subst; cbn in *; auto; contradiction. Qed.

Lemma step_write_frame wb mr (s s' : st) w :
  CompTrace.Step byte qwrite request wb qw_ok mr s (EWrite qwrite w) s' ->
  s_tail _ _ _ s' = s_tail _ _ _ s /\ s_fclosed _ _ _ s' = false.
Proof. intros H. inversion H; subst; cbn; auto. Qed.

Section Batch.
  Variables (lim : nat) (early : bytes -> bytes -> bool) (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Variable mr2 : mreader request byte.

  Abbreviation fwdf := (fwd_of hostv buffering part).
  Abbreviation JReach' := (JReach lim early hostv buffering part mr2).

  (** nginx's writes are [fwd_of] of its commits, up to the first that
      fails its check. *)
  Definition Fwd (S : jst) : Prop :=
    let got1 := s_got _ _ _ (j1 S) in let n := length (s_fwd _ _ _ (j2 S)) in
    s_fwd _ _ _ (j2 S) = map fwdf (firstn n got1) /\
    Forall (fun q => ok_of hostv q = true) (firstn n got1) /\
    s_tail _ _ _ (j2 S) = [] /\ s_fclosed _ _ _ (j2 S) = false /\
    (n = length got1 \/
     (s_bclosed _ _ _ (j1 S) = true /\ exists q, got1 = firstn n got1 ++ [q] /\ ok_of hostv q = false)).

  Lemma firstn_all_len {X} (l : list X) n : n = length l -> firstn n l = l.
  Proof. intros ->. apply firstn_all. Qed.

  Theorem chain_fwd S : JReach' S -> Fwd S.
  Proof.
    induction 1 as [|S S' _ (E & Ok & T & Fc & D) St].
    - unfold Fwd. cbn. repeat split; auto.
    - inversion St as [s1 s1' s2 e Fe S1 | s1 s1' s2 s2' q S1 G Okq S2 | s1 s1' s1'' s2 q S1 G Okq S1b
                       | s1 s1' s2 S1 G | s1 s1' s2 S1 | s1 s2 s2' e Be S2]; subst; unfold Fwd in *; cbn [j1 j2] in *.
      + destruct (front_ev_ne e Fe) as [N1 N2]. destruct (step_front _ _ _ _ _ S1 N1 N2) as [Eg Eb].
        rewrite Eg, Eb. auto.
      + destruct (step_read_open _ _ _ _ S1) as [Open _].
        assert (Le : length (s_fwd _ _ _ s2) = length (s_got _ _ _ s1))
          by (destruct D as [D|[D _]]; [exact D|congruence]).
        destruct (step_write_frame _ _ _ _ _ S2) as [T' Fc'].
        rewrite (step_write _ _ _ _ _ S2), G, T', Fc'. rewrite firstn_all_len in E, Ok by exact Le.
        assert (Lq : length (s_fwd _ _ _ s2 ++ [fwdf q]) = length (s_got _ _ _ s1 ++ [q]))
          by (rewrite !length_app, Le; reflexivity).
        rewrite (firstn_all_len _ _ Lq).
        split; [rewrite map_app, <- E; reflexivity|]. split; [apply Forall_app; split; [exact Ok|constructor; auto]|].
        split; [exact T|]. split; [reflexivity|left; exact Lq].
      + destruct (step_read_open _ _ _ _ S1) as [Open _].
        assert (Le : length (s_fwd _ _ _ s2) = length (s_got _ _ _ s1))
          by (destruct D as [D|[D _]]; [exact D|congruence]).
        destruct (step_close _ _ _ _ S1b) as (Eg & Ec & _).
        rewrite Eg, G, Ec. rewrite firstn_all_len in E, Ok by exact Le.
        assert (F1 : firstn (length (s_fwd _ _ _ s2)) (s_got _ _ _ s1 ++ [q]) = s_got _ _ _ s1)
          by (rewrite firstn_app, Le, Nat.sub_diag, firstn_O, app_nil_r; apply firstn_all).
        rewrite F1. split; [exact E|]. split; [exact Ok|]. split; [exact T|]. split; [exact Fc|].
        right. split; [reflexivity|]. exists q. auto.
      + destruct (step_read_open _ _ _ _ S1) as [Open _]. rewrite G.
        split; [exact E|]. split; [exact Ok|]. split; [exact T|]. split; [exact Fc|].
        destruct D as [D|[D _]]; [left; exact D|congruence].
      + destruct (step_close _ _ _ _ S1) as (Eg & Ec & _). rewrite Eg, Ec.
        split; [exact E|]. split; [exact Ok|]. split; [exact T|]. split; [exact Fc|].
        destruct D as [D|[_ D]]; [left; exact D|right; split; [reflexivity|exact D]].
      + destruct (step_back_frame _ _ _ _ _ S2 Be) as (Ef & Et & Ec). rewrite Ef, Et, Ec. auto.
  Qed.

  Lemma fwd_len S : Fwd S -> length (s_fwd _ _ _ (j2 S)) <= length (s_got _ _ _ (j1 S)).
  Proof.
    intros (E & _). apply (f_equal (@length _)) in E. rewrite length_map, length_firstn in E. lia.
  Qed.

  (** The batch chain: hop 1 parsed by nginx's closing reader, the first
      [n] requests forwarded, the result parsed by the back end. *)
  Definition chain_batch (N1 N2 n : nat) (x : bytes) : list request :=
    mstream mr2 N2 (carrier qw_bytes_sp (map fwdf (firstn n (mstream (mr1 lim early) N1 x)))).

  Variable Rb : request -> request -> Prop.
  Hypothesis Hf2 : faithful_tr qw_bytes_sp qw_full Rb qw_ok mr2.
  Hypothesis Hs2 : accept_stable mr2.

  Theorem chain_trace_batch S N1 N2 :
    JReach' S -> length (s_got _ _ _ (j1 S)) <= N1 -> length (s_got _ _ _ (j2 S)) <= N2 ->
    let x := wire _ _ _ qw_bytes (j1 S) in let n := length (s_fwd _ _ _ (j2 S)) in
    s_got _ _ _ (j1 S) = firstn (length (s_got _ _ _ (j1 S))) (mstream (mr1 lim early) N1 x) /\
    s_fwd _ _ _ (j2 S) = map fwdf (firstn n (mstream (mr1 lim early) N1 x)) /\
    s_got _ _ _ (j2 S) = firstn (length (s_got _ _ _ (j2 S))) (chain_batch N1 N2 n x).
  Proof.
    intros H L1 L2 x n. destruct (jreach_parts _ _ _ _ _ _ S H) as (R1 & R2 & _).
    pose proof (chain_fwd S H) as Fw. pose proof (fwd_len S Fw) as Ln. destruct Fw as (E & _ & T & _).
    pose proof (trace_batch _ _ _ _ _ _ _ _ _ (mr1_tr lim early) (mr1_stable lim early) _ N1 R1 L1) as B1.
    pose proof (trace_batch _ _ _ _ _ _ _ _ _ Hf2 Hs2 _ N2 R2 L2) as B2.
    fold x in B1. fold n in E, Ln.
    assert (E' : s_fwd _ _ _ (j2 S) = map fwdf (firstn n (mstream (mr1 lim early) N1 x))).
    { rewrite E, B1 at 1. rewrite firstn_firstn, Nat.min_l by exact Ln. reflexivity. }
    split; [exact B1|]. split; [exact E'|].
    unfold chain_batch. rewrite B2 at 1. unfold wire. rewrite T, app_nil_r, E'. reflexivity.
  Qed.
End Batch.

(** ** The RFC back end *)
Corollary ngx_rfc_chain_batch q lim early hostv buffering part S N1 N2 :
  JReach lim early hostv buffering part (spec_full_mr q) S ->
  length (s_got _ _ _ (j1 S)) <= N1 -> length (s_got _ _ _ (j2 S)) <= N2 ->
  s_got _ _ _ (j2 S) = firstn (length (s_got _ _ _ (j2 S)))
    (chain_batch lim early hostv buffering part (spec_full_mr q) N1 N2 (length (s_fwd _ _ _ (j2 S)))
       (wire _ _ _ qw_bytes (j1 S))).
Proof.
  intros H L1 L2.
  exact (proj2 (proj2 (chain_trace_batch lim early hostv buffering part (spec_full_mr q) req_sim
    (spec_full_tr_sp q) (spec_full_stable q) S N1 N2 H L1 L2))).
Qed.
