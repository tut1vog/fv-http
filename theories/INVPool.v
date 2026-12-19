(** * INV09-INV10 (file INVPool): the connection pool and the resource pool in the framework

    INV09.  [ESPool.PStep] and [ESRes.QStep] are instances of
    [INVCore]'s labelled transition systems; their reachability is the
    framework's ([preach_iff], [qreach_iff]).  The existing proofs plug
    in as local obligations:
    - [pinv_ind]: [ESPool.PInv] is an inductive invariant (its two
      obligations are [ESPool.pinv_init] and [ESPool.pinv_step]);
      [pinv_invariant] recovers [ESPool.es_pinv] from
      [INVCore.ind_invariant];
    - [pool_log_event], [res_log_event]: the log only grows, as event
      safety ([INVCore.event_local]);
    - [res_fwdsim]: [ESRes.Sim] is an [INVCore.FwdSim] (from
      [ESRes.sim_init] and [ESRes.res_sim_step]; a wipe is a stutter);
    - [res_ids_inv], [res_life_inv]: two resource invariants obtained by
      [INVCore.inv_transfer] from [PInv] through bridges stated on
      [Sim] alone ([ids_bridge], [life_bridge]);
    - [res_prov_inv]: under the reader contract, [ESRes.RProv] by
      [INVCore.inv_transfer_reach], whose bridge also uses the concrete
      run ([ESRes.res_src]).

    Model only. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDH1 SDMsg SDSpec ESRetry ESPool ESRes INVCore.
Import ListNotations.

Section Pool.
  Variables (A W Q Q' L : Type).
  Variables (wb : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop) (mr : mreader Q' A).
  Variable fwd : L -> W.
  Variable N : nat.

  Local Abbreviation pst := (pst A W Q' L).
  Local Abbreviation rst := (rst A W Q' L).
  Local Abbreviation PInit := (fun z : pst => z = pinit A W Q' L).
  Local Abbreviation PSt := (PStep A W Q' L wb P mr fwd N).
  Local Abbreviation QInit := (fun r : rst => r = rinit A W Q' L N).
  Local Abbreviation QSt := (QStep A W Q' L wb P mr fwd).
  Local Abbreviation PLts := (Reach pst (pev W L) PInit PSt).
  Local Abbreviation QLts := (Reach rst (rev W L) QInit QSt).

  (** ** INV09: the two systems are instances *)
  Theorem preach_iff z : PReach A W Q' L wb P mr fwd N z <-> PLts z.
  Proof.
    split.
    - induction 1 as [|z e z' _ IH St]; [apply RInit; reflexivity|exact (RNext _ _ _ _ z e z' IH St)].
    - induction 1 as [z ->|z e z' _ IH St]; [apply PR0|exact (PRS _ _ _ _ _ _ _ _ _ z e z' IH St)].
  Qed.

  Theorem qreach_iff r : QReach A W Q' L wb P mr fwd N r <-> QLts r.
  Proof.
    split.
    - induction 1 as [|r e r' _ IH St]; [apply RInit; reflexivity|exact (RNext _ _ _ _ r e r' IH St)].
    - induction 1 as [r ->|r e r' _ IH St]; [apply QR0|exact (QRS _ _ _ _ _ _ _ _ _ r e r' IH St)].
  Qed.

  Theorem pinv_ind : IndInv pst (pev W L) PInit PSt (PInv A W Q' L wb P mr fwd N).
  Proof. split; [intros z ->; apply pinv_init|intros z e z' H St; exact (pinv_step _ _ _ _ _ _ _ _ _ z e z' H St)]. Qed.

  Theorem pinv_invariant : Invariant pst (pev W L) PInit PSt (PInv A W Q' L wb P mr fwd N).
  Proof. exact (ind_invariant _ _ _ _ _ pinv_ind). Qed.

  Lemma pstep_log z e z' : PSt z e z' -> exists l, p_log A W Q' L z' = p_log A W Q' L z ++ l.
  Proof. destruct 1; cbn [p_log]; eexists; try (symmetry; apply app_nil_r); reflexivity. Qed.

  Theorem pool_log_event : EventSafe pst (pev W L) PInit PSt (fun z _ z' => exists l, p_log A W Q' L z' = p_log A W Q' L z ++ l).
  Proof. apply event_local. intros z e z' _ St. exact (pstep_log z e z' St). Qed.

  Theorem res_log_event : EventSafe rst (rev W L) QInit QSt (fun r _ r' => exists l, q_log A W Q' L r' = q_log A W Q' L r ++ l).
  Proof. apply event_local. intros r e r' _ St. exact (res_log_prefix _ _ _ _ _ _ _ _ r e r' St). Qed.

  (** ** INV08 applied: the resource pool simulates into the logical pool *)
  Theorem res_fwdsim : FwdSim pst (pev W L) rst (rev W L) PInit PSt QInit QSt (Sim A W Q' L N).
  Proof.
    split; [intros r ->; exists (pinit A W Q' L); split; [reflexivity|apply sim_init]|].
    intros r z e r' _ Sz St. destruct (res_sim_step _ _ _ _ _ _ _ _ _ r z e r' Sz St) as (z' & [(_ & ->)|(e' & Pz & _)] & Sz' & _).
    - exists z. split; [left; reflexivity|exact Sz'].
    - exists z'. split; [right; exists e'; exact Pz|exact Sz'].
  Qed.

  (** Bridges: what a resource state inherits from a related logical state with [PInv]. *)
  Definition RLife (r : rst) : Prop :=
    forall k s x, nth_error (q_slots A W Q' L r) k = Some s -> s_conn A W Q' s = Some x ->
      (r_busy A W Q' x = true -> r_open A W Q' x = true) /\ (r_open A W Q' x = true -> r_held A W Q' x = true) /\
      r_gen A W Q' x < s_gen A W Q' s.

  Lemma life_bridge r z : Sim A W Q' L N r z -> PInv A W Q' L wb P mr fwd N z -> RLife r.
  Proof.
    intros (_ & _ & _ & Ok & _) (_ & _ & _ & _ & (L1 & _) & _) k s x Ek Ex.
    destruct (Ok k s Ek) as (Sg & _ & S3). destruct (S3 x Ex) as (i & c & Ei & Es & Eg & (Ao & Ah & Ab & _)).
    destruct (L1 i c Ei) as (B1 & B2 & _).
    split; [intros Hb; rewrite <- Ao; apply B1; congruence|]. split; [intros Ho; rewrite <- Ah; apply B2; congruence|].
    rewrite Sg, <- Eg, <- Es. exact (gen_lt_cnt A W Q' _ i c Ei).
  Qed.

  Lemma ids_bridge r z : Sim A W Q' L N r z -> PInv A W Q' L wb P mr fwd N z -> RIds A W Q' L r.
  Proof.
    intros (_ & _ & _ & _ & Lg) (_ & _ & _ & _ & _ & (_ & _ & Nd)) m m' e e' Em Em' Es Eg Ei.
    destruct (forall2_nth_l _ _ _ m e Lg Em) as ([[i j] q] & Ea & (c & Ec & H1 & H2 & H3 & _)).
    destruct (forall2_nth_l _ _ _ m' e' Lg Em') as ([[i' j'] q'] & Ea' & (c' & Ec' & H1' & H2' & H3' & _)).
    assert (i = i') by exact (gen_inj A W Q' _ i i' c c' Ec Ec' ltac:(congruence) ltac:(congruence)). subst i'.
    apply (nth_error_in_nodup _ m m' (i, j) Nd); rewrite nth_error_map; [rewrite Ea|rewrite Ea']; cbn; congruence.
  Qed.

  Theorem res_life_inv : Invariant rst (rev W L) QInit QSt RLife.
  Proof. exact (inv_transfer _ _ _ _ _ _ _ _ _ _ _ res_fwdsim pinv_invariant life_bridge). Qed.

  Theorem res_ids_inv : Invariant rst (rev W L) QInit QSt (RIds A W Q' L).
  Proof. exact (inv_transfer _ _ _ _ _ _ _ _ _ _ _ res_fwdsim pinv_invariant ids_bridge). Qed.

  Section Contract.
    Hypotheses (Hf : faithful_tr wb view R P mr) (Hs : accept_stable mr).

    Theorem pool_safe_inv : Invariant pst (pev W L) PInit PSt
      (fun z => GlobalProvenance A W Q Q' L view R fwd z /\ GlobalAMO A W Q' L z).
    Proof.
      intros z H. apply preach_iff in H.
      destruct (es_pool_safe A W Q Q' L wb view R P mr fwd N Hf Hs z H) as (_ & _ & _ & _ & _ & G & M). split; assumption.
    Qed.

    (** The bridge needs the concrete run: the attribution recorded at a commit. *)
    Theorem res_prov_inv : Invariant rst (rev W L) QInit QSt (RProv A W Q Q' L view R fwd).
    Proof.
      apply (inv_transfer_reach _ _ _ _ _ _ _ _ _
               (fun z => PInv A W Q' L wb P mr fwd N z /\ GlobalProvenance A W Q Q' L view R fwd z) _ res_fwdsim).
      - exact (inv_and _ _ _ _ _ _ pinv_invariant (fun z H => proj1 (pool_safe_inv z H))).
      - intros r z Hr (_ & _ & _ & _ & Lg) _. apply qreach_iff in Hr.
        exact (proj1 (res_safe A W Q Q' L wb view R P mr fwd N Hf Hs r Hr)).
    Qed.
  End Contract.
End Pool.
