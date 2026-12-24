(** * IV201-IV203, IV205: a second request on HAProxy's connection

    [HapDemux] describes one request on an [h1c].  Between two of them
    HAProxy detaches the stream when the response is done
    ([h1s_finish_detach]), decides whether the connection is kept, and
    makes a new [h1s] with a fresh [h1m]; none of these has a contract
    here, and the semantics has no event for the response or the decision.
    [HReuse] is what such a contract would have to give for a request that
    completed; that HAProxy's reuse of a connection is within it is an open
    obligation (IV-O205-1).

    - [reuse_start] (IV202): the state after [HReuse] is where a run of
      the caller begins;
    - [next_input], [next_input_quiet] (IV203): the input of the second
      request is the connection's octets after those the first one used.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapBodyObs HapIncObs HapDemux HapDemuxSem.
From IVLife Require Import HapLife.
Import ListNotations.

(** The request is complete, its last call has returned, and the peer has
    not closed; the new request starts from HAProxy's initial state
    ([dst0]) with the octets that are in the buffer. *)
Definition HReuse (K : Type) (C : istages K) (x x' : dloc * dst K) : Prop :=
  exists w, x = (LOut, w) /\ d_stat K w = DBlk /\ d_eos K w = false /\ x' = (LOut, set_buf K (dst0 K C) (d_buf K w)).

Lemma reuse_start K C rk cap w x' : HReuse K C (LOut, w) x' -> length (d_buf K w) <= cap -> DRun K C rk cap (d_buf K w) [] x'.
Proof. intros (w' & E & _ & _ & ->) L. injection E as <-. constructor. exact L. Qed.

(** A complete request is past its header section. *)
Lemma blk_past K Kok C rk cap b tr o w : IncOk K Kok C -> (forall fl k b, rk fl = Some k -> is_inv K C (ISave K 0 0 k) b) ->
  DRun K C rk cap b tr (o, w) -> d_stat K w = DBlk -> forall j, d_st K w <> MHdr j.
Proof.
  intros OK UNDO R G j S. destruct (demux_sem K Kok C rk cap OK UNDO _ _ _ R) as (r & _ & A). unfold Agrees in A. rewrite G in A.
  destruct r as [b1 s0|k0 p0|q]; [destruct A as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A); congruence|exact A|].
  destruct A as (-> & A). specialize (A eq_refl). cbn [q_state d_view] in A. congruence.
Qed.

(** [n]: what the first request used.  [m]: how far its waiting calls and
    undone sections rewrote. *)
Theorem next_input K Kok C rk cap cap2 b tr1 w1 tr2 x2 n : IncOk K Kok C -> (forall fl k b, rk fl = Some k -> is_inv K C (ISave K 0 0 k) b) -> Kok (sv_keep K (is_first K C)) ->
  Del K C rk cap b tr1 (LOut, w1) n -> d_stat K w1 = DBlk -> DRun K C rk cap2 (d_buf K w1) tr2 x2 ->
  let v := b ++ d_recvd K tr1 ++ d_recvd K tr2 in
  exists evs b0 m, Past K Kok C rk (b ++ d_recvd K tr1) w1 0 evs b0 m /\ n = length (h_used evs) /\ 0 < n /\
    length (d_buf K w1 ++ d_recvd K tr2) + n = length v /\ (m <= n -> d_buf K w1 ++ d_recvd K tr2 = skipn n v).
Proof.
  intros OK UNDO KZ D G _ v. pose proof (blk_past K Kok C rk cap _ _ _ _ OK UNDO (del_run _ _ _ _ _ _ _ _ D) G) as N.
  destruct (deleted_history K Kok C rk cap OK UNDO KZ _ _ _ _ D (or_intror G) N) as (evs & b0 & m & P & En & Hm).
  destruct (past_content K Kok C rk OK UNDO _ _ _ _ _ _ P) as (_ & _ & _ & _ & Lu & _).
  pose proof (deleted K Kok C rk cap OK UNDO KZ _ _ _ _ D) as L. cbn [snd] in L.
  exists evs, b0, m. split; [exact P|]. split; [exact En|]. split; [lia|]. unfold v. rewrite app_assoc. split; [rewrite !length_app in *; lia|].
  intros Le. rewrite (Hm Le), (skipn_app n (b ++ d_recvd K tr1)). f_equal. replace (n - length (b ++ d_recvd K tr1)) with 0 by lia. reflexivity.
Qed.

(** With no rewriting, content for content. *)
Theorem next_input_quiet K Kok C Kq cap cap2 b tr1 w1 tr2 x2 n : IncOk K Kok C -> Kok (sv_keep K (is_first K C)) ->
  Del K (quiet_stages K Kq C) (no_undo K) cap b tr1 (LOut, w1) n -> d_stat K w1 = DBlk -> DRun K (quiet_stages K Kq C) (no_undo K) cap2 (d_buf K w1) tr2 x2 ->
  let v := b ++ d_recvd K tr1 ++ d_recvd K tr2 in d_buf K w1 ++ d_recvd K tr2 = skipn n v /\ exists evs, firstn n v = h_used evs.
Proof.
  intros OK KZ D G _ v. pose proof (quiet_ok K Kok Kq C OK) as OK'.
  pose proof (blk_past K Kok (quiet_stages K Kq C) (no_undo K) cap _ _ _ _ OK' ltac:(discriminate) (del_run _ _ _ _ _ _ _ _ D) G) as N.
  destruct (deleted_quiet K Kok C Kq cap b tr1 w1 n OK KZ D (or_intror G) N) as (k & h0 & evs & _ & _ & _ & Eu & Er).
  pose proof (deleted K Kok (quiet_stages K Kq C) (no_undo K) cap OK' ltac:(discriminate) KZ _ _ _ _ D) as L. cbn [snd] in L.
  unfold v. rewrite app_assoc. split.
  - rewrite Er, (skipn_app n (b ++ d_recvd K tr1)). f_equal. replace (n - length (b ++ d_recvd K tr1)) with 0 by lia. reflexivity.
  - exists evs. rewrite <- Eu, (firstn_app n (b ++ d_recvd K tr1)). replace (n - length (b ++ d_recvd K tr1)) with 0 by lia. apply app_nil_r.
Qed.
