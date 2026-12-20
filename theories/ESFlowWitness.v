(** * ES205, ES206, ES209: flow-control instances

    Runs of [ESFlow] with requests and responses as [nat], concurrency
    limit 3, one connection slot.  Two clients submit, the connection
    opens, streams 1 and 3 start and both requests end ([pre]).

    [fw_race] (ES209): each of two DATA frames of 40000 octets, on
    streams 1 and 3, is executable alone, but the connection window
    (65535) does not cover both: after either one the other is disabled,
    so the two events are not even [Enab].

    [fw_state_not_obs]: two DATA frames on the same stream commute on
    resources and lifecycle ([StateComm]) but not on observations: the
    stream sees them in a different order.  [fw_obs_not_state]: two
    SETTINGS changes commute on observations ([ObsComm]) but not on
    state: the last one wins.

    [fw_negative] (ES205): after 60000 octets in flight on stream 1, the
    client lowers the initial window to 1000; once the change arrives the
    sender's window of stream 1 is -59000 and a one-octet frame is
    refused; a WINDOW_UPDATE of 60000 brings it back to 1000 and a
    500-octet frame is sent.

    [fw_late] (ES206): the client resets stream 1 while 1000 octets are in
    flight; the frame arrives, consumes 1000 octets of the receiver's
    connection and stream windows, and is not delivered; a connection
    WINDOW_UPDATE restores the window on both ends. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import INVCore INVJoint ESMux INVMux ESMuxWitness ESMuxTerm INVMuxTerm ESMuxTermWitness
  ESFlow INVFlow ESFlowMain.
Import ListNotations.

Definition f0 : fstate nat nat := mkFS t0 [fresh] [].

Lemma f0_init : @FInit nat nat f0.
Proof. split; [exact t0_init|]. split; reflexivity. Qed.

Lemma fw_inv es s ls : frun 3 f0 es = Some (s, ls) -> FInv 3 s.
Proof. intros H. exact (finv_run 3 f0 es s ls (finv_init 3 f0 f0_init) H). Qed.

Definition wv (s : fstate nat nat) (x : key) : option (Z * Z) := option_map (fun w => (wsw w, wrw w)) (wfind (wins s) x).
Definition cv (s : fstate nat nat) (k : nat) : option (Z * Z * Z * Z) :=
  option_map (fun c => (scw c, rcw c, sinit c, rinit c)) (fc_at s k).

Definition pre : list (fev nat nat) :=
  [FT (TCore (MSubmit 7 70)); FT (TCore (MSubmit 8 80)); FT (TCore (MOpen 0));
   FT (TCore (MStart 0 0)); FT (TCore (MStart 1 0)); FT (TCore (MEnd 0 1)); FT (TCore (MEnd 0 3))].

Theorem fw_race : exists s ls, frun 3 f0 pre = Some (s, ls) /\
  (exists r, fstep 3 s (FSend 0 1 40000 270 true) = Some r) /\
  (exists r, fstep 3 s (FSend 0 3 40000 280 true) = Some r) /\
  frun 3 s [FSend 0 1 40000 270 true; FSend 0 3 40000 280 true] = None /\
  frun 3 s [FSend 0 3 40000 280 true; FSend 0 1 40000 270 true] = None /\
  ~ Enab 3 s (FSend 0 1 40000 270 true) (FSend 0 3 40000 280 true).
Proof.
  eexists _, _. split; [vm_compute; reflexivity|].
  split; [eexists; vm_compute; reflexivity|]. split; [eexists; vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  intros ((a & A) & _). vm_compute in A. discriminate.
Qed.

Theorem fw_state_not_obs : exists s ls, frun 3 f0 pre = Some (s, ls) /\
  StateComm 3 s (FSend 0 1 10 100 false) (FSend 0 1 20 200 false) /\
  ~ ObsComm 3 s (FSend 0 1 10 100 false) (FSend 0 1 20 200 false).
Proof.
  eexists _, _. split; [vm_compute; reflexivity|]. split.
  - eexists _, _, _, _. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
    vm_compute. split; [reflexivity|split; reflexivity].
  - intros (a & la & b & lb & A & B & O). vm_compute in A, B. injection A as <- <-. injection B as <- <-.
    destruct (O (0, 1, 1)) as (F & _). vm_compute in F. discriminate.
Qed.

Theorem fw_obs_not_state : exists s ls, frun 3 f0 pre = Some (s, ls) /\
  ObsComm 3 s (FSet 0 1000) (FSet 0 2000) /\ ~ StateComm 3 s (FSet 0 1000) (FSet 0 2000).
Proof.
  eexists _, _. split; [vm_compute; reflexivity|]. split.
  - eexists _, _, _, _. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
    intros x. split; reflexivity.
  - intros (a & la & b & lb & A & B & (_ & W & _)). vm_compute in A, B. injection A as <- <-. injection B as <- <-.
    vm_compute in W. discriminate.
Qed.

Definition ev_neg1 : list (fev nat nat) := pre ++ [FSend 0 1 60000 270 false; FSet 0 1000; FUArr 0].
Definition ev_neg2 : list (fev nat nat) := ev_neg1 ++ [FUpdStr 0 1 60000; FUArr 0].

Theorem fw_negative : exists s ls s' ls', frun 3 f0 ev_neg1 = Some (s, ls) /\ FInv 3 s /\
  wv s (0, 1, 1) = Some ((-59000)%Z, 1000%Z) /\ wv s (0, 1, 3) = Some (1000%Z, 1000%Z) /\
  cv s 0 = Some (5535%Z, 65535%Z, 1000%Z, 1000%Z) /\
  fstep 3 s (FSend 0 1 1 271 false) = None /\
  frun 3 f0 ev_neg2 = Some (s', ls') /\ FInv 3 s' /\ wv s' (0, 1, 1) = Some (1000%Z, 61000%Z) /\
  (exists r, fstep 3 s' (FSend 0 1 500 271 false) = Some r).
Proof.
  eexists _, _, _, _. split; [vm_compute; reflexivity|]. split; [eapply (fw_inv ev_neg1); vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [eapply (fw_inv ev_neg2); vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  eexists. vm_compute. reflexivity.
Qed.

Definition ev_late1 : list (fev nat nat) := pre ++ [FSend 0 1 1000 270 false; FT (TRstLocal 0 1)].
Definition ev_late2 : list (fev nat nat) := ev_late1 ++ [FRecv 0].
Definition ev_late3 : list (fev nat nat) := ev_late2 ++ [FUpdConn 0 1000; FUArr 0].

Theorem fw_late : exists s ls s2 ls2 s3 ls3, frun 3 f0 ev_late1 = Some (s, ls) /\
  frun 3 f0 ev_late2 = Some (s2, ls2) /\ frun 3 f0 ev_late3 = Some (s3, ls3) /\ FInv 3 s3 /\
  why_of (base s) (0, 1, 1) = Some RLocal /\
  cv s 0 = Some (64535%Z, 65535%Z, 65535%Z, 65535%Z) /\
  cv s2 0 = Some (64535%Z, 64535%Z, 65535%Z, 65535%Z) /\ wv s2 (0, 1, 1) = Some (64535%Z, 64535%Z) /\
  core (base s2) = core (base s) /\
  fobs (0, 1, 1) ls2 = [OSend 1000 270 false; ORecv 1000 270 false false] /\
  flat_map tcore (flat_map fbase (skipn 9 ls2)) = [] /\
  cv s3 0 = Some (65535%Z, 65535%Z, 65535%Z, 65535%Z).
Proof.
  do 6 eexists. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [eapply (fw_inv ev_late3); vm_compute; reflexivity|]. vm_compute. repeat split.
Qed.
