(** No HTTP state on the raw socket. This endpoint accepts a finite
    request and responds with exactly the same data. *)
From Stdlib Require Import List.
From FvHttp Require Import Bytes Grammar Spec Response RRole H1Ser Server HFContext
  HFServerRead HFClientConn HFServerConn HFConn HFExpectConn HFExpectConnEx
  HFInterleave HFSwitch HFSwitchEx HFTunnelLink HFSwitchPath HFSwitchJoinEx
  HFJoinedRelay HFDirectTunnel.
Import ListNotations.

Definition dial (before : point) a (_ : unit) :=
  s_out (writer before) = [] /\ a = req_target q_cn.
Definition echo (_ : unit) (sent received : bytes) (_ : ending) (_ : bool) :=
  Begins received sent.
Definition test := direct dial echo (down connect) cd tt (KnownPorts [80]) True False.

Lemma established_direct : test (lift (a8 cd)) tfresh.
Proof.
  apply established.
  - split; [exact connect_down|]. split; [reflexivity|]. split.
    + split; [exact I|]. split.
      * apply (target_check strict). reflexivity.
      * intros _. left. left. reflexivity.
    + split; [split; [apply le_n|repeat constructor]|split; reflexivity].
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|apply begins_self].
Qed.

Theorem echo_path x : test (delivered cd x x) (transfer x x).
Proof.
  set (a := start_data cd x []).
  set (b := mkGst (read cd) (written_data cd x) x [] false).
  set (c := mkGst (read cd) (written_data cd x) x x false).
  set (t1 := mkTun x [] [] [] EOpen EOpen false false false false).
  set (t2 := mkTun x x [] [] EOpen EOpen false false false false).
  set (t3 := mkTun x x x [] EOpen EOpen false false false false).
  assert (A : test a tfresh).
  { eapply progress; [exact established_direct| |left; reflexivity|].
    - right. apply (G_cu _ _ _ (lift (a8 cd)) x). apply switched_early; reflexivity.
    - repeat split. apply begins_self. }
  assert (B : test b t1).
  { eapply progress; [exact A|apply server_input|right; exact (T_down_in tfresh x eq_refl eq_refl)|].
    repeat split. apply begins_self. }
  assert (C : test b t2).
  { eapply progress; [exact B|left; reflexivity|right; exact (T_up t1 x eq_refl eq_refl (begins_self x))|].
    repeat split. exists x. reflexivity. }
  assert (D : test b t3).
  { eapply progress; [exact C|left; reflexivity|right; exact (T_up_in t2 x eq_refl eq_refl)|].
    repeat split. apply begins_self. }
  assert (E : test c (transfer x x)).
  { eapply progress; [exact D|right; exact (G_su _ _ _ b x eq_refl eq_refl ltac:(discriminate))|
      right; exact (T_down t3 x eq_refl eq_refl (begins_self x))|].
    repeat split. apply begins_self. }
  eapply progress; [exact E|apply client_input|left; reflexivity|].
  repeat split. apply begins_self.
Qed.
