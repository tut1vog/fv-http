(** * SD50, SD51: information, intervention, and what K3 and K4 depend on

    [SDPoint.Determined f Pr] says that the observation [f] carries enough
    information to decide [Pr] on well-formed configurations.  It is a
    statement about information, not about cause: it does not say that
    changing a boundary changes the verdict.  This file states the second
    kind of fact separately, as invariance and sensitivity under an
    *intervention* -- a change of some fields of a configuration with the
    others held fixed -- and uses both to place K3 and K4.

    - [k3_depends_on_starts]: message provenance (K3) depends on the
      upstream ends, the message starts and the message ends only.  An
      intervention that keeps these keeps the verdict; in particular any
      change of the head ends [hs], [gs] ([k3_head_invariant]).
    - [k4_head_sensitive]: an intervention on the downstream head end
      alone turns the reference (K4) from satisfied to violated.
    - [k4_not_msg_determined]: K4 is not a function of the message offsets.
    - [refviolation_split]: on well-formed configurations, K4 is K3 or a
      [HeadOnly] violation: a message that is interval-clean but whose
      head end disagrees.  A [HeadOnly] message is clean, so it is never
      a K3 witness.

    Read against the principle proposed in v5 (a boundary belongs to the
    smuggling definition iff it decides where the next message starts):
    K3 is invariant under every intervention that keeps starts and ends,
    and K4 minus K3 consists exactly of violations such interventions can
    create or remove.  So under that principle K3 is the smuggling core and
    the [HeadOnly] part of K4 is syntactic consistency.  Whether a reader's
    head end *causes* a different message start is a property of the
    reader, not of configurations: in [CompTrace] the head report and the
    message report are separate outputs ([SDSynObs.head_report_matters]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec SDExecution SDCorrespondence SDLayers SDCarrier SDSyntax SDPoint SDControls.
Import ListNotations.

Definition HeadOnly (cs hs ce me gs : list nat) : Prop :=
  exists j, j < length me /\ MClean cs ce me j /\ ~ HeadOK cs hs ce gs j.

Lemma mclean_ext cs ce me ce' me' j :
  ms ce j = ms ce' j -> nth j me 0 = nth j me' 0 -> (MClean cs ce me j <-> MClean cs ce' me' j).
Proof.
  intros Es Ee. unfold MClean, msrc. rewrite Es, Ee. reflexivity.
Qed.

Theorem k3_depends_on_starts cs ce me ce' me' :
  length me = length me' -> (forall j, j < length me -> ms ce j = ms ce' j /\ nth j me 0 = nth j me' 0) ->
  (MsgViolation cs ce me <-> MsgViolation cs ce' me').
Proof.
  intros L H. unfold MsgViolation. split.
  - intros (j & Lj & N). exists j. split; [lia|]. destruct (H j Lj) as (E1 & E2).
    rewrite <- (mclean_ext cs ce me ce' me' j E1 E2). exact N.
  - intros (j & Lj & N). exists j. split; [lia|]. destruct (H j ltac:(lia)) as (E1 & E2).
    rewrite (mclean_ext cs ce me ce' me' j E1 E2). exact N.
Qed.

Corollary k3_head_invariant c hs' gs' :
  (MsgViolation (c_cs c) (c_ce c) (c_me c) <->
   MsgViolation (c_cs (mk (c_cs c) hs' (c_ce c) (c_me c) gs')) (c_ce (mk (c_cs c) hs' (c_ce c) (c_me c) gs'))
                (c_me (mk (c_cs c) hs' (c_ce c) (c_me c) gs'))).
Proof. reflexivity. Qed.

(** One request, one message, aligned: the reference holds when the head
    ends agree and fails when only the downstream head end moves. *)
Definition q_ok := mk [10] [4] [10] [10] [4].

Theorem k4_head_sensitive :
  wfb q_ok = true /\ wfb p_head = true /\
  c_cs q_ok = c_cs p_head /\ c_ce q_ok = c_ce p_head /\ c_me q_ok = c_me p_head /\ c_hs q_ok = c_hs p_head /\
  ~ RefViolation (c_cs q_ok) (c_hs q_ok) (c_ce q_ok) (c_me q_ok) (c_gs q_ok) /\
  RefViolation (c_cs p_head) (c_hs p_head) (c_ce p_head) (c_me p_head) (c_gs p_head).
Proof.
  assert (Wq : wfb q_ok = true) by (vm_compute; reflexivity).
  assert (Wp : wfb p_head = true) by (vm_compute; reflexivity).
  split; [exact Wq|]. split; [exact Wp|]. do 4 (split; [reflexivity|]). split.
  - intros V. apply (proj1 (proj2 (proj2 (proj2 (classify_sound q_ok Wq))))) in V. vm_compute in V. discriminate V.
  - apply (proj1 (proj2 (proj2 (proj2 (classify_sound p_head Wp))))). vm_compute. reflexivity.
Qed.

Theorem k4_not_msg_determined : ~ Determined obs_msg (fun c => RefViolation (c_cs c) (c_hs c) (c_ce c) (c_me c) (c_gs c)).
Proof.
  intros D. destruct not_determined_msg_ref as (W1 & W2 & O & N1 & R2).
  assert (V1 : RefViolation (c_cs r1) (c_hs r1) (c_ce r1) (c_me r1) (c_gs r1)).
  { exists 0. split; [cbn; lia|]. intros R. apply N1. intros j L. cbn in L. destruct j; [exact R|lia]. }
  destruct (proj1 (D r1 r2 W1 W2 O) V1) as (j & Lj & N). exact (N (R2 j Lj)).
Qed.

Theorem k3_msg_determined : Determined obs_msg (fun c => MsgViolation (c_cs c) (c_ce c) (c_me c)).
Proof.
  intros [cs1 hs1 ce1 me1 gs1] [cs2 hs2 ce2 me2 gs2] _ _ E. unfold obs_msg in E. cbn in E.
  injection E as -> -> ->. reflexivity.
Qed.

Lemma mclean_dec cs hs ce me gs j : UWF cs hs -> DWF ce me gs -> InRange cs me -> j < length me ->
  MClean cs ce me j \/ ~ MClean cs ce me j.
Proof.
  intros U D Hr Lj. rewrite (mclean_iff cs hs ce me gs j U D Hr Lj).
  destruct (mcleanb cs ce me j) eqn:E; [left|right]; unfold mcleanb in E.
  - apply anyb_spec in E. destruct E as (i & Li & E). apply andb_true_iff in E. destruct E as (E1 & E2).
    exists i. split; [exact Li|]. split; [apply Nat.eqb_eq, E1|apply Nat.leb_le, E2].
  - intros (i & Li & E1 & E2). assert (T : anyb (length cs) (fun i => (ms ce j =? prev cs i) && (nth j me 0 <=? nth i cs 0)) = true).
    { apply anyb_spec. exists i. split; [exact Li|]. apply andb_true_iff. split; [apply Nat.eqb_eq, E1|apply Nat.leb_le, E2]. }
    rewrite T in E. discriminate E.
Qed.

Theorem refviolation_split cs hs ce me gs : UWF cs hs -> DWF ce me gs -> InRange cs me ->
  (RefViolation cs hs ce me gs <-> MsgViolation cs ce me \/ HeadOnly cs hs ce me gs).
Proof.
  intros U D Hr. split.
  - intros (j & Lj & N). destruct (mclean_dec cs hs ce me gs j U D Hr Lj) as [M|M].
    + right. exists j. split; [exact Lj|]. split; [exact M|]. intros H. apply N.
      apply (ref_iff cs hs ce me gs j U D Hr Lj). split; assumption.
    + left. exists j. split; [exact Lj|exact M].
  - intros [(j & Lj & N)|(j & Lj & M & N)]; exists j; split; try exact Lj; intros R;
      apply (ref_iff cs hs ce me gs j U D Hr Lj) in R; destruct R as (R1 & R2); [exact (N R1)|exact (N R2)].
Qed.
