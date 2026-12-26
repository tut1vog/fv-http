From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Response HFContext HFOctets
  HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn
  HFH1CoverageLifecycle HFExpectConn HFDuplexEx HFExpectEx HFExpectConnEx
  HFH1PersistenceReview.
Import ListNotations.

Definition nonpersistent := mkScfg false false no_limits Should (fun _ => False).

(** Same request head and the same disabled persistence. A 100 needs
    no close, whereas the 200 in f3 must signal before its first write. *)
Example allow_100 : server_path nonpersistent e2 c3.
Proof.
  eapply Advance; [apply Begin|exact (early_c3 _)|].
  - split; constructor.
  - split; constructor. unfold announced, ServerSignal. cbn. lia.
    constructor.
Qed.

Example reject_early_200 :
  SStep nonpersistent e2 f3 /\ ~ server_path nonpersistent e2 f3.
Proof.
  split; [exact (early_f3 _)|]. intro P.
  pose proof (early_signal _ _ _ ok3_r ok3 P eq_refl (or_introl eq_refl)
    ltac:(cbn; lia)) as E. vm_compute in E. discriminate.
Qed.

Example allow_persistent_200 : server_path oe e2 f3.
Proof.
  eapply Advance; [apply Begin|exact (early_f3 _)|].
  - split; constructor.
  - split; constructor; [intros _ E; discriminate|constructor].
Qed.

Example drained_before_reading :
  SRun oe f4 f6 /\ consumed oe f4 f6 /\ s_mode f6 = Reading.
Proof.
  assert (R : SRun oe f4 f6).
  { eapply SR_step; [|exact (rest_e oe f5 eq_refl eq_refl eq_refl eq_refl)].
    exact (SR_step _ _ _ _ (SR_here _ _) (W_arrive oe f4 bd eq_refl ltac:(discriminate))). }
  split; auto. split; [|reflexivity].
  destruct (drain_prefix _ _ _ R (or_intror (or_intror (ex_intro _ q_e eq_refl))))
    as [D|[[A|[A|[q A]]] _]]; auto; discriminate.
Qed.

Example abandoned_after_write :
  SRun oe f4 d5 /\ ~ ConnSettled d5 /\ SStep oe d5 d6 /\ ConnSettled d6 /\ Closed d6.
Proof.
  split.
  - exact (SR_step _ _ _ _ (SR_here _ _) (W_pass oe f4 Halted hd_e eq_refl (R1_drop _ _ _ q_e hd_e))).
  - split; [intros [[X|X]|[X _]]; discriminate|].
    split; [exact (W_shut oe d5 ltac:(discriminate))|].
    split; [left|]; left; reflexivity.
Qed.

Definition with_interim fs :=
  mkCconn [] [] EOpen [q_e] [q_e] [(0,mkResponse (1,0) 100 [] fs [] [])] [] [] MSend.

Example old_interim_blocks c t :
  client_path c (with_interim []) t -> c_sent t = [q_e].
Proof.
  intros P. exact (no_more_after_10 _ _ _ 0 (mkResponse (1,0) 100 [] [] [] [])
    P (or_introl eq_refl) eq_refl eq_refl).
Qed.

Example old_interim_keep : sendable (with_interim [(s_connection,s_keep_alive)]).
Proof.
  intros i r [E|[]]. injection E as <- <-.
  apply P_10; [reflexivity|reflexivity|reflexivity|auto].
Qed.

Example old_interim_difference c : c_persist c = true ->
  exists t, KStep c (with_interim []) t /\
    c_sent t = [q_e;q_n] /\ ~ client_step c (with_interim []) t.
Proof.
  intros C. assert (A : SaysAlways (c_persist c) (req_fields q_n)) by
    (unfold SaysAlways; congruence).
  eexists. split.
  - exact (K_start c (with_interim []) q_n u_n false eq_refl eq_refl eq_refl
      v_n A ltac:(discriminate)).
  - split; [reflexivity|]. intro S.
    pose proof (old_interim_blocks _ _ (NextStep _ _ _ _ (Start _ _) S)) as E.
    discriminate.
Qed.

Example old_interim_can_send c : c_persist c = true ->
  exists t, client_step c (with_interim [(s_connection,s_keep_alive)]) t /\
            c_sent t = [q_e;q_n].
Proof.
  intros C. exact (may_start c (with_interim [(s_connection,s_keep_alive)]) q_n u_n false eq_refl eq_refl eq_refl
    v_n ltac:(unfold SaysAlways; congruence) ltac:(discriminate) old_interim_keep).
Qed.
