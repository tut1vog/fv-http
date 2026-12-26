(** Two established CONNECT hops. Upstream sends x together with the
    switching response. Downstream sends y after that response. *)
From Stdlib Require Import List Arith.
From FvHttp Require Import Bytes Spec Response HFServerRead HFClientRead HFSeq HFServerConn
  HFClientConn HFConn HFMultiEx HFExpectConn HFExpectConnEx HFInterleave
  HFSwitch HFSwitchEx HFCut HFCutEx HFTunnelLink.
Import ListNotations.

Definition ln := Line cl2 origin_up dec_e BySent.
Definition linked_hops := bridge ln ln xp xp.
Definition first x := mkTun [] [] x [] EOpen EOpen false false false false.
Definition from_down y := mkGst (after []) cs4 y [] false.
Definition inbound y := mkSconn (cn ++ y) y EOpen [Took q_cn] Halted false
  1 [[r200]] t200 [] WSwitched [].
Definition arrived y := mkGst (after []) (inbound y) y [] false.
Definition sent_down x y := mkGst (after []) (inbound y) y x false.
Definition sent_up x y := mkGst (after x) cs4 y x false.
Definition complete x y := mkTun y y x x EOpen EOpen false false false false.

Lemma initial_pair x : linked_hops (crossed []) (crossed x) (first x).
Proof.
  apply attach; try reflexivity; [exact (crossed_run [])|exact (crossed_run x)| |constructor; reflexivity].
  exact (TR_step _ _ _ (TR_here _) (T_up_in tfresh x eq_refl eq_refl)).
Qed.

Theorem relay_both x y : linked_hops (sent_down x y) (sent_up x y) (complete x y).
Proof.
  set (t1 := mkTun y [] x [] EOpen EOpen false false false false).
  set (t2 := mkTun y y x [] EOpen EOpen false false false false).
  assert (A : linked_hops (from_down y) (crossed x) (first x)).
  { eapply pass; [exact (initial_pair x)| |left; reflexivity|left; reflexivity|constructor; reflexivity].
    right. apply (G_cu xp cl2 origin_up (crossed []) y). apply switched_early; reflexivity. }
  assert (B : linked_hops (arrived y) (crossed x) t1).
  { eapply pass; [exact A| |left; reflexivity|right; exact (T_down_in (first x) y eq_refl eq_refl)|constructor; reflexivity].
    right. apply (G_server xp cl2 origin_up (from_down y) (inbound y)).
    - exact (W_arrive origin_up cs4 y eq_refl ltac:(discriminate)).
    - exact (begins_refl (cn ++ y)).
    - apply fin_same.
    - intros H. destruct (H eq_refl). }
  assert (C : linked_hops (arrived y) (sent_up x y) t2).
  { eapply pass; [exact B|left; reflexivity| |right; exact (T_up t1 y eq_refl eq_refl (begins_refl y))|constructor; reflexivity].
    right. apply (G_cu xp cl2 origin_up (crossed x) y). apply switched_early; reflexivity. }
  eapply pass; [exact C| |left; reflexivity|right; exact (T_down t2 x eq_refl eq_refl (begins_refl x))|constructor; reflexivity].
  right. exact (G_su xp cl2 origin_up (arrived y) x eq_refl eq_refl ltac:(discriminate)).
Qed.

Example relay_origins x y :
  Begins (g_cu (sent_up x y)) (g_cu (sent_down x y)) /\
  Begins (g_su (sent_down x y)) (g_su (sent_up x y)).
Proof.
  destruct (bridge_runs _ _ _ _ _ _ _ (relay_both x y)) as (_ & U & _).
  destruct (grun_ends _ _ _ _ _ U) as (_ & S & _).
  eapply through; [exact (relay_both x y)| |reflexivity|exact (server_switch _ _ S eq_refl)|reflexivity| |apply Nat.le_refl|exact (cn_history x)|reflexivity].
  all: intros a [<-|[]]; eexists; reflexivity.
Qed.
