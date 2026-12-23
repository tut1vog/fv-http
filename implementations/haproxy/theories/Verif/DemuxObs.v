(** * IV136 The body calls of the caller, from the C contract

    [HapDemux] takes a body call to be a [BodyCall].  Here that is derived
    from the contract of [h1_parse_msg_data] (BodySpecs, proved in
    Verif_data): where a run of the caller has come to the body, the
    contract's precondition holds of the request ([demux_body_pre]), and
    what its postcondition says is a step of the caller, for each of the
    three ends ([demux_body_step]).  So of the caller's steps those of the
    body do not rest on reading that function.

    What comes from where (IV-F43):
    - from the run of the caller: the offset is in the buffer, no error so
      far, the body invariant, the sizes of h1m's fields, and which kind of
      body it is ([demux_body_pre]);
    - from the C contract: the events, what is left in the buffer, the
      state, the payload when there is no error, the return value, and of a
      [BLimit] that there is no error, the offset is 0, no octet was used
      and a size line waits ([data_post]);
    - joined by hand (H8k4): the memory holds the caller's buffer when the
      call begins ([Holds]; after the call it is proved), the message has
      no error flag ([clean]; after [BOk] it is proved), and two facts on a
      full input buffer, which the contract does not mention: a size line
      is given up only then ([FULL]), and then it is not left waiting at
      the offset 0 with nothing used ([WAIT]).  Both are read from
      [!ofs && !buf_room_for_htx_data(srcbuf)] in h1_htx.c. *)
From FvHap.Verif Require Import BodySpecs.
From Stdlib Require Import List NArith ZArith Lia.
From compcert Require Import Integers Values.
From VST.floyd Require Import proofauto.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapBodyObs HapIncObs HapDemux HapDemuxSem.
From FvHap.Model Require Import Conv.
From FvHap.Verif Require Import Specs ExtLemmas BodyLib.
Import ListNotations.
Local Open Scope Z_scope.

Section Demux.
  Variable K : Type.
  Variables (Kok : K -> Prop) (C : istages K) (rk : N -> option K) (cap : nat).
  Hypothesis OK : IncOk K Kok C.
  Hypothesis UNDO : forall fl k b, rk fl = Some k -> is_inv K C (ISave K 0 0 k) b.
  Hypothesis KZ : Kok (sv_keep K (is_first K C)).
  Hypothesis FIT : forall k, Kok k -> HeadFit (whole K C k).
  Local Notation T := (whole K C (sv_keep K (is_first K C))).

  (** [l] is what the memory of the buffer holds, [w] the caller's state. *)
  Definition Holds (l : list Integers.byte) (w : dst K) : Prop := W l 0 = d_buf K w.

  Lemma holds_at l w t : Holds l w -> W l (Z.of_nat t) = skipn t (d_buf K w).
  Proof. intros <-. rewrite <- (Nat2Z.id t) at 2. rewrite <- W_skip by lia. reflexivity. Qed.
  Lemma holds_len l w : Holds l w -> Zlength l = Z.of_nat (length (d_buf K w)).
  Proof. intros <-. rewrite <- Zlength_correct, Zlength_W; [lia|pose proof (Zlength_nonneg l); lia]. Qed.

  (** The state of a run in the body, as the request it is. *)
  Lemma demux_at b tr o w : DRun K C rk cap b tr (o, w) -> d_stat K w = DGo -> is_body (d_view K w (offs o)) ->
    QAt K C rk (b ++ d_recvd K tr) (d_view K w (offs o)).
  Proof.
    intros R G B. destruct (demux_sem K Kok C rk cap OK UNDO b tr (o, w) R) as (r & Rs & A). unfold Agrees in A. rewrite G in A.
    destruct r as [b0 s|k p|q]; [exfalso|destruct A|].
    - destruct A as (_ & _ & S & _). unfold is_body in B. cbn [q_state d_view] in B. rewrite S in B. destruct B as [B|[B|B]]; discriminate B.
    - destruct A as (-> & _). inversion Rs; assumption.
  Qed.

  Theorem demux_body_pre b tr t w l f : DRun K C rk cap b tr (LLoop t, w) -> is_body (d_view K w t) ->
    Holds l w -> clean f -> let q := d_view K w t in
    BPre l (Z.of_nat t) q f /\ (q_flags q < 2 ^ 32)%N /\
    ((hflag F_CLEN (q_flags q) = true /\ hflag F_CHNK (q_flags q) = false /\ q_state q = MData) \/
     (hflag F_CLEN (q_flags q) = false /\ hflag F_CHNK (q_flags q) = true /\ is_body q)).
  Proof.
    intros R B H F q. pose proof (offs_in K Kok C rk cap OK UNDO KZ b tr _ w R) as Lt. cbn [offs] in Lt. pose proof (loc_run K C rk cap b tr _ R) as Lo. cbn in Lo.
    pose proof (demux_at b tr (LLoop t) w R Lo B) as Q. cbn [offs] in Q. fold q in Q.
    destruct (qat_run K Kok C rk OK UNDO _ q Q) as (k & h0 & b0 & s & m & n & ln & hs & evs & Hk & _ & _ & _ & Rq & _).
    destruct (run_fits _ (FIT k Hk) _ _ _ Rq) as [U V]. destruct (run_ready _ (ic_whole K Kok C OK k Hk) (FIT k Hk) _ _ _ Rq B) as [I A].
    pose proof (holds_len _ _ H). split; [|split; [exact U|exact A]].
    split; [lia|]. split; [exact (holds_at _ _ t H)|]. split; [reflexivity|]. split; [exact I|]. split; [exact F|exact V].
  Qed.

  (** What the postcondition makes of the caller's state. *)
  Definition after (w : dst K) (q' : hapreq) (l' : list Integers.byte) (d' : octs) : dst K :=
    set_body K w (q_state q') (q_curr q') (q_body q') d' (W l' 0).
  Definition ret_of (e : bend) (ev : list hapev) (q' : hapreq) : bdret :=
    match e with BOk => RdOk (length (b_used ev)) | BLimit => RdLimit | BErr => match q_err q' with Some (s, p) => RdErr s p | None => RdLimit end end.

  Theorem body_call w t l l' e ev q' f' ep es ep' es' ret d' :
    Holds l w -> BodyRun T (d_view K w t) ev q' -> BRep l l' (Z.of_nat t) (zlen (b_used ev)) q' ->
    data_post T e (Z.of_nat t) ev q' f' ep es ep' es' ret (d_data K w) d' ->
    forall (FULL : e = BLimit -> isfull cap (d_buf K w))
           (WAIT : e = BOk -> t = 0%nat -> b_used ev = [] -> q_state q' = MSize -> ~ isfull cap (d_buf K w)),
    BodyCall K C cap w t (ret_of e ev q') ev (after w q' l' d') /\ Holds l' (after w q' l' d').
  Proof.
    intros H R (L & Lu & Bf) P FULL WAIT. split; [|reflexivity].
    assert (Zu : zlen (b_used ev) = Z.of_nat (length (b_used ev))) by (unfold zlen; apply Zlength_correct).
    pose proof (Zlength_nonneg l') as N'.
    assert (Len : length (W l' 0) = length (d_buf K w)).
    { apply Nat2Z.inj. rewrite <- Zlength_correct, Zlength_W by lia. rewrite <- (holds_len _ _ H). lia. }
    exists q'. split; [exact R|]. cbn [after d_buf set_body]. split; [exact Len|]. split.
    { rewrite <- Bf, Zu. replace (Z.of_nat t + Z.of_nat (length (b_used ev))) with (0 + Z.of_nat (t + length (b_used ev))) by lia.
      rewrite W_skip, Nat2Z.id by lia. reflexivity. }
    split. { exists d'. split; [reflexivity|]. intros E. destruct e; cbn in P; [tauto| |tauto]. destruct P as (s & p & E' & _). congruence. }
    destruct e; cbn in P; cbn [ret_of].
    - destruct P as (E & _ & _ & _ & _ & _ & St). split; [exact E|]. split; [reflexivity|]. split; [exact St|].
      intros (U & T0 & Fu & S). exact (WAIT eq_refl T0 (proj1 (length_zero_iff_nil _) U) S Fu).
    - destruct P as (s & p & E & _). rewrite E. reflexivity.
    - destruct P as (E & O & Z & _ & S & Bw & _). assert (T0 : t = 0%nat) by lia. assert (U : b_used ev = []) by (apply length_zero_iff_nil; lia).
      pose proof (FULL eq_refl). auto 6.
  Qed.

  (** A call of the C function where the caller makes one is a step of the
      caller, and the memory still holds the caller's buffer. *)
  Theorem demux_body_step b tr t w l l' e ev q' f' ep es ep' es' ret d' :
    DRun K C rk cap b tr (LLoop t, w) -> is_body (d_view K w t) -> Holds l w ->
    BodyRun T (d_view K w t) ev q' -> BRep l l' (Z.of_nat t) (zlen (b_used ev)) q' ->
    data_post T e (Z.of_nat t) ev q' f' ep es ep' es' ret (d_data K w) d' ->
    (e = BLimit -> isfull cap (d_buf K w)) ->
    (e = BOk -> t = 0%nat -> b_used ev = [] -> q_state q' = MSize -> ~ isfull cap (d_buf K w)) ->
    exists o w', DRun K C rk cap b (tr ++ [DBody K (ret_of e ev q') ev]) (o, w') /\ Holds l' w' /\
      d_st K w' = q_state q' /\ d_curr K w' = q_curr q' /\ d_data K w' = d' /\
      match e with
      | BOk => clean f' /\ d_stat K w' = DGo /\ Z.of_nat (offs o) = Z.of_nat t + ret
      | BErr => ret = 0 /\ exists s p, d_stat K w' = DRefuse s p
      | BLimit => ret = 0 /\ d_stat K w' = DLimit
      end.
  Proof.
    intros R B H Br Bp P FULL WAIT. destruct (body_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Br Bp P FULL WAIT) as (Bc & H').
    pose proof (loc_run K C rk cap b tr _ R) as Lo. cbn in Lo. set (w1 := after w q' l' d') in *.
    destruct e; cbn [ret_of data_post] in *.
    - destruct P as (_ & -> & Cl & _). do 2 eexists. split; [eapply DRunS; [exact R|]; eapply XBody; [exact B|exact Bc]|].
      split; [exact H'|]. do 3 (split; [reflexivity|]). split; [exact Cl|]. split; [exact Lo|].
      unfold zlen. rewrite Zlength_correct. destruct (d_st K w1); cbn [offs]; lia.
    - destruct P as (s & p & E & Rt & _). rewrite E in *. do 2 eexists. split; [eapply DRunS; [exact R|]; eapply XBodyErr; [exact B|exact Bc]|].
      split; [exact H'|]. do 3 (split; [reflexivity|]). split; [exact Rt|]. exists s, p. reflexivity.
    - destruct P as (_ & _ & _ & Rt & _). do 2 eexists. split; [eapply DRunS; [exact R|]; eapply XBodyLimit; [exact B|exact Bc]|].
      split; [exact H'|]. do 3 (split; [reflexivity|]). split; [exact Rt|reflexivity].
  Qed.
End Demux.
