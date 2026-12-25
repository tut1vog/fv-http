(** * IV311 to IV313: the history of a stream's connection mode, along its run

    [HapMode.History s l] says that the list [l] of mode steps explains the
    flag [H1S_F_WANT_KAL] of the stream [s].  There it is given.  Here it
    comes out of the stream's run.

    [Stream x tr y l]: the caller's steps [tr] for one request
    ([HapDemux.DStep]), from [x] to [y], with the places at which
    HAProxy 3.5.0 writes the mode, all of them in src/mux_h1.c:

    - the step in which the header section is finished: h1_handle_headers
      calls h1_process_input_conn_mode (2163) with the flags that the parser
      left in [req.flags];
    - at any time between two steps: a header section written to the client
      (h1_process_output_conn_mode, 2959; lines 2939, 2945, 2952) and
      h1_report_glitch (538).

    [stream_history]: past the header section the list has the request's own
    pass, once, with the flags that the state still holds.  So a stream
    whose flag is what these writes made of the value that [h1s_new] gave
    it (975) has a [History] ([tracked]); IV-O310-1 is no premise of its own
    any more.  What is left is that the list of places above is complete and
    that each does what [HapMode.set_mode] says (IV-O300-2).

    [stream_any]: every run of the caller is one of a [Stream]; nothing is
    asked of the run.  No HTTP here and no axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From HapFV Require Import HapOct HapState HapObs HapInc HapBody HapDemux HapDemuxSem.
From FvHapBridge Require Import HapNext HapMode.
Import ListNotations.

Section TRACE.
Variables (K : Type) (C : istages K) (rk : N -> option K) (cap : nat).
Local Notation Step := (DStep K C rk cap).

Definition past_st (s : hmst) : bool := match s with MHdr _ => false | _ => true end.
(** The header section is finished. *)
Definition past (x : dloc * dst K) : bool := past_st (d_st K (snd x)).

Lemma run_past T q h q' : HapRun T q h q' -> past_st (q_state q) = true -> past_st (q_state q') = true.
Proof.
  induction 1 as [|q h q1 e q2 _ IH St]; [auto|]. intros P. specialize (IH P). clear P.
  destruct St; cbn [q_state q_eat q_fail] in *; try exact IH; try reflexivity;
    try (match goal with H : q_state _ = MHdr _ |- _ => rewrite H in IH; discriminate IH end); repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

(** Once past it, a request stays so, and its flags are not written again. *)
Lemma step_past x e y : Step x e y -> past x = true -> past y = true /\ d_flags K (snd y) = d_flags K (snd x).
Proof.
  unfold past. intros S P. assert (B : forall w t r ev w', BodyCall K C cap w t r ev w' -> past_st (d_st K w) = true -> past_st (d_st K w') = true /\ d_flags K w' = d_flags K w).
  { intros w t r ev w' (q' & (R & _) & _ & _ & (d & -> & _) & _) Pw. cbn [set_body d_st d_flags]. split; [exact (run_past _ _ _ _ R Pw)|reflexivity]. }
  destruct S; cbn [snd] in *; try (match goal with H : d_st K _ = MHdr _ |- _ => rewrite H in P; discriminate P end);
    try (match goal with H : BodyCall _ _ _ _ _ _ _ _ |- _ => destruct (B _ _ _ _ _ H P) as (B1 & B2) end); cbn [set_buf set_eos set_stat set_body set_tlr set_sc d_st d_flags]; auto.
  - split; [|reflexivity]. repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
  - destruct (d_st K w) eqn:E; cbn [past_st] in P; try discriminate P; cbn [set_sc set_buf d_st d_flags]; rewrite E; auto.
Qed.

Definition other (m : mstep) : bool := match m with PReq _ _ => false | _ => true end.
Inductive Stream (x : dloc * dst K) : list (dev K) -> dloc * dst K -> list mstep -> Prop :=
| StStart : Stream x [] x []
| StStep tr y l e z : Stream x tr y l -> Step y e z -> past z = past y -> Stream x (tr ++ [e]) z l
| StHead tr y l e z stop : Stream x tr y l -> Step y e z -> past y = false -> past z = true -> Stream x (tr ++ [e]) z (l ++ [PReq (d_flags K (snd z)) stop])
| StWrite tr y l m : Stream x tr y l -> other m = true -> Stream x tr y (l ++ [m]).

Theorem stream_history x tr y l : Stream x tr y l -> past x = false ->
  if past y then exists a b stop, l = a ++ PReq (d_flags K (snd y)) stop :: b /\ forallb other a = true /\ forallb other b = true else forallb other l = true.
Proof.
  intros S Px. induction S as [|tr y l e z _ IH St E|tr y l e z stop _ IH _ Py Pz|tr y l m _ IH O]; [rewrite Px; reflexivity| | |].
  - rewrite E. destruct (past y) eqn:Py; [|exact IH]. rewrite (proj2 (step_past _ _ _ St Py)). exact IH.
  - rewrite Py in IH. rewrite Pz. exists l, [], stop. auto.
  - destruct (past y); [|rewrite forallb_app, IH; cbn; rewrite O; reflexivity]. destruct IH as (a & b & stop & -> & A & B). exists a, (b ++ [m]), stop.
    rewrite <- app_assoc. split; [reflexivity|]. split; [exact A|]. rewrite forallb_app, B. cbn. rewrite O. reflexivity.
Qed.

(** Any run, with any writes at its end. *)
Theorem stream_any x tr y l e z : Stream x tr y l -> Step y e z -> exists l', Stream x (tr ++ [e]) z l'.
Proof.
  intros S St. destruct (past y) eqn:Py.
  - exists l. apply (StStep _ _ _ _ _ _ S St). rewrite Py. exact (proj1 (step_past _ _ _ St Py)).
  - destruct (past z) eqn:Pz; [exists (l ++ [PReq (d_flags K (snd z)) false]); exact (StHead _ _ _ _ _ _ _ S St Py Pz)|exists l; apply (StStep _ _ _ _ _ _ S St); congruence].
Qed.

(** The flag of the stream [s] is what the writes of its run made of it. *)
Variable kf : K -> N.
Theorem tracked x tr o w l c s : Stream x tr (o, w) l -> past x = false -> At K kf c w -> c_h1s c = Some s -> d_st K w = MDone ->
  s_kal s = is_kal (mode l) -> History s l.
Proof.
  intros S Px [_ _ _ (s0 & Es0 & (_ & _ & _ & _ & M) & _)] Es D Hk. rewrite Es in Es0. injection Es0 as <-. rewrite D in M.
  pose proof (stream_history _ _ _ _ S Px) as X. unfold past in X. cbn [snd] in X. rewrite D in X. destruct X as (a & b & stop & -> & _).
  split; [exact Hk|]. exists stop. rewrite M. apply in_or_app. right. left. reflexivity.
Qed.
End TRACE.
