(** * IV201-IV203, IV205, IV296-IV298: a second request on HAProxy's connection

    [HapDemux] describes one request on an [h1c].  Between two of them
    HAProxy detaches the stream when the response is done
    ([h1s_finish_detach]), decides whether the connection is kept, and
    makes a new [h1s] with a fresh [h1m]; the semantics has no event for
    any of these.  [HReuse] is the relation that this path has to give for
    a request that completed.  [HapNext] writes the functions on the path
    as what they do to the fields of the C structures, and here [HReuse]
    follows from them.

    - [reuse_start] (IV202): the state after [HReuse] is where a run of
      the caller begins;
    - [next_input], [next_input_quiet] (IV203): the input of the second
      request is the connection's octets after those the first one used;
    - [reuse_derived] (IV298): a run at the state that [HapNext.At] reads
      off the [h1c], and the path [HapNext.Next] from there to a new
      stream: then [HReuse], with the octets that arrived in between
      counted to the first run.  What is left of IV-O205-1 is that the C
      functions do what [HapNext] says (IV-O300-1).

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapBodyObs HapIncObs HapDemux HapDemuxSem.
From FvHapBridge Require Import HapNext.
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

(** ** From the path in the C code (IV296-IV298) *)

(** The request that a state holds. *)
Definition same_request (K : Type) (w w1 : dst K) : Prop :=
  d_line K w1 = d_line K w /\ d_hdrs K w1 = d_hdrs K w /\ d_flags K w1 = d_flags K w /\ d_data K w1 = d_data K w /\ d_tlrs K w1 = d_tlrs K w.

(** A request that has reached [H1_MSG_DONE] between two calls, with
    nothing more to read: a further call only says so. *)
Lemma done_blocks K C rk cap b tr w : DRun K C rk cap b tr (LOut, w) -> d_st K w = MDone -> d_stat K w = DGo \/ d_stat K w = DBlk ->
  exists tr1 w1, DRun K C rk cap b tr1 (LOut, w1) /\ d_recvd K tr1 = d_recvd K tr /\ d_stat K w1 = DBlk /\ d_buf K w1 = d_buf K w /\ d_eos K w1 = d_eos K w /\ same_request K w w1.
Proof.
  intros R D [G|G]; [|exists tr, w; repeat split; auto].
  pose proof (DRunS _ _ _ _ _ _ _ _ _ R (XEnter K C rk cap w G)) as R1.
  pose proof (DRunS _ _ _ _ _ _ _ _ _ R1 (XDone K C rk cap w 0 D)) as R2.
  pose proof (DRunS _ _ _ _ _ _ _ _ _ R2 (XLeave K C rk cap (set_stat K w DBlk) 0 false (fun _ => or_intror D))) as R3.
  cbn [d_st set_stat] in R3. rewrite D in R3. do 2 eexists. split; [exact R3|]. split; [|repeat split; auto].
  unfold d_recvd. rewrite !flat_map_app. cbn. rewrite !app_nil_r. reflexivity.
Qed.

(** IV296, IV298.  [d]: what arrived while the connection waited for the
    next request; [e]: whether the peer's end did.  [tr1], [w1]: the first
    run, with [d] received at its end.  The new stream's state [w'] is not
    chosen: [At] reads it off the fields that [h1s_new] wrote. *)
Theorem reuse_derived K C kf rk cap b tr w c d e c' w' : InitOk K C kf -> DRun K C rk cap b tr (LOut, w) -> At K kf c w -> Next cap c d e c' -> At K kf c' w' ->
  exists tr1 w1 x', DRun K C rk cap b tr1 (LOut, w1) /\ d_recvd K tr1 = d_recvd K tr ++ d /\ d_buf K w1 = d_buf K w ++ d /\ same_request K w w1 /\
    HReuse K C (LOut, w1) x' /\ (if e then DStep K C rk cap x' (DEos K) (LOut, w') else x' = (LOut, w')).
Proof.
  intros IO R A N A'. destruct (next_start K C kf IO cap c w d e c' w' A N A') as (D & G & Eo & L & ->).
  destruct (done_blocks _ _ _ _ _ _ _ R D G) as (tr0 & w0 & R0 & V0 & G0 & B0 & E0 & S0).
  assert (X : exists tr1 w1, DRun K C rk cap b tr1 (LOut, w1) /\ d_recvd K tr1 = d_recvd K tr ++ d /\ d_buf K w1 = d_buf K w ++ d /\ same_request K w w1 /\ d_stat K w1 = DBlk /\ d_eos K w1 = false).
  { destruct d as [|a d].
    - exists tr0, w0. rewrite !app_nil_r. repeat split; try apply S0; congruence.
    - assert (Nd : a :: d <> []) by discriminate. specialize (L Nd). rewrite length_app in L.
      pose proof (DRunS _ _ _ _ _ _ _ _ _ R0 (XRecv K C rk cap w0 (a :: d) (or_intror G0) ltac:(congruence) Nd ltac:(rewrite B0; exact L))) as R1.
      do 2 eexists. split; [exact R1|]. split; [unfold d_recvd in *; rewrite flat_map_app, V0; cbn; rewrite app_nil_r; reflexivity|].
      cbn [d_buf set_buf]. rewrite B0. repeat split; try apply S0; cbn [d_stat d_eos set_buf]; congruence. }
  destruct X as (tr1 & w1 & R1 & V1 & B1 & S1 & G1 & E1). exists tr1, w1, (LOut, set_buf K (dst0 K C) (d_buf K w1)).
  split; [exact R1|]. split; [exact V1|]. split; [exact B1|]. split; [exact S1|]. split; [exists w1; auto|]. rewrite B1. destruct e; [|reflexivity]. apply XEos. reflexivity.
Qed.

(** Steps from any state. *)
Inductive DStar (K : Type) (C : istages K) (rk : N -> option K) (cap : nat) (x : dloc * dst K) : list (dev K) -> dloc * dst K -> Prop :=
| DStar0 : DStar K C rk cap x [] x
| DStarS tr y e z : DStar K C rk cap x tr y -> DStep K C rk cap y e z -> DStar K C rk cap x (tr ++ [e]) z.
Lemma star_run K C rk cap b tr x tr2 y : DRun K C rk cap b tr x -> DStar K C rk cap x tr2 y -> DRun K C rk cap b (tr ++ tr2) y.
Proof. intros R S. induction S as [|tr2 y e z S IH St]; [rewrite app_nil_r; exact R|]. rewrite app_assoc. econstructor; eassumption. Qed.
Lemma run_star K C rk cap b tr y : DRun K C rk cap b tr y -> DStar K C rk cap (LOut, set_buf K (dst0 K C) b) tr y.
Proof. induction 1; econstructor; eassumption. Qed.

(** What the new stream does from there is a run of a request on the
    octets that the first one left and those that arrived in between. *)
Theorem next_runs K C kf rk cap cap2 c w d e c' w' tr2 y : InitOk K C kf -> At K kf c w -> Next cap c d e c' -> At K kf c' w' ->
  length (d_buf K w ++ d) <= cap2 -> DStar K C rk cap2 (LOut, w') tr2 y ->
  exists tr, DRun K C rk cap2 (d_buf K w ++ d) tr y /\ d_recvd K tr = d_recvd K tr2.
Proof.
  intros IO A N A' L S. destruct (next_start K C kf IO cap c w d e c' w' A N A') as (_ & _ & _ & _ & ->).
  pose proof (DRun0 K C rk cap2 (d_buf K w ++ d) L) as R. destruct e.
  - exists ([DEos K] ++ tr2). split; [|reflexivity]. eapply star_run; [|exact S]. apply (DRunS _ _ _ _ _ [] _ _ _ R). apply XEos. reflexivity.
  - exists tr2. split; [exact (star_run _ _ _ _ _ [] _ _ _ R S)|reflexivity].
Qed.
