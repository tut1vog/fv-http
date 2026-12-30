(** Server view on client-initiated bidirectional request streams.
    No credit, shutdown, or application policy is inferred here. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport
 HFQpackDecode HFXH3Free HFYLocal HYDirect3.
Import ListNotations.
Definition created_at t i := created (local t) i.
Definition permitted t s i := created_at t i /\
  x_live s AtServer = true /\ x_fin s AtServer i = false /\ x_reset s AtServer i = false.
Definition emit t i b u fs s r :=
  XRun (events t) s /\ created_at t i /\ XStep s (XSay AtServer i b u fs) r.
Theorem send_iff t s i b u fs : XRun (events t) s ->
  (permitted t s i <-> exists r, emit t i b u fs s r).
Proof.
  intros R. split.
  - intros (C & L & F & X). eexists. split; [exact R|]. split; [exact C|now apply XS_say].
  - intros (r & _ & C & S). inversion S; subst. split; [exact C|auto].
Qed.

Definition initial := [send 4].
Definition implicit := initial ++ [arrive 4].
Definition buffered := ready 4 ++ [send 0;arrive 0].
Definition read := buffered ++ [take 0].
Definition decoded0 t := exists fs, In (DecodedHead 0 fs) (local t).
Theorem four_stages :
  (exists s, XRun (events initial) s /\ ~ permitted initial s 0 /\
    (exists r, XStep s (XSay AtServer 0 rt (UFrame (FHeaders rb)) (Some head503)) r)) /\
  (exists s, XRun (events implicit) s /\ permitted implicit s 0 /\ x_come s AtClient 0 = 0) /\
  (exists s, XRun (events buffered) s /\ permitted buffered s 0 /\
    x_come s AtClient 0 = 10 /\ x_took s AtClient 0 = 0) /\
  (exists s, XRun (events read) s /\ permitted read s 0 /\
    x_took s AtClient 0 = 10 /\ ~ decoded0 read) /\
  decoded0 request_prefix.
Proof.
  split; [|split; [|split; [|split]]].
  - eexists. split; [apply xgo_ok;vm_compute;reflexivity|]. split.
    + intros [[_ N] _]. inversion N.
    + eexists. apply XS_say;reflexivity.
  - eexists. split; [apply xgo_ok;vm_compute;reflexivity|].
    split; [split; [exact (implicit_open [] 1 0 (Nat.le_0_l _) ltac:(vm_compute;reflexivity))|repeat split]|reflexivity].
  - eexists. split; [apply xgo_ok;vm_compute;reflexivity|].
    split; [split; [exact (implicit_open [Arrived 0 1] 1 0 (Nat.le_0_l _) ltac:(vm_compute;reflexivity))|repeat split]|repeat split].
  - eexists. split; [apply xgo_ok;vm_compute;reflexivity|].
    split; [split; [exact (implicit_open [Arrived 0 1] 1 0 (Nat.le_0_l _) ltac:(vm_compute;reflexivity))|repeat split]|].
    split; [reflexivity|intros [fs H];vm_compute in H;intuition discriminate].
  - exists req. do 5 right. now left.
Qed.
