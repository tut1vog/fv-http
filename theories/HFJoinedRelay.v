(** A relay that retains its particular HTTP prefix. The [bridge] proof
    alone permits any attachment. [continues] fixes its starting point. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec Response HFOctets HFSeq HFServerRead
  HFServerConn HFClientConn HFConn HFInterleave HFRelayFlow HFPositions
  HFSwitch HFTunnelLink HFSwitchPath HFSwitchJoin.
Import ListNotations.

Section Session.
Variables (p : link) (compatible : point -> point -> Prop) (d u : plan).
Let dl := down p.
Let ul := up p.

Inductive continues : gst -> gst -> tun -> Prop :=
| begin : joined p first_only (whole d u) compatible (a8 d) (a8 u) ->
    continues (lift (a8 d)) (lift (a8 u)) tfresh
| next a b t a' b' t' : continues a b t ->
    hop dl loose a a' -> hop ul loose b b' -> tick t t' ->
    tied a' b' t' -> continues a' b' t'.

Theorem anchored a b t : continues a b t ->
  joined p first_only (whole d u) compatible (a8 d) (a8 u) /\
  bridge dl ul loose loose a b t.
Proof.
  induction 1 as [J|a b t a' b' t' _ [J B] D U T X].
  - split; [exact J|exact (start_bridge _ _ _ _ _ _ J eq_refl eq_refl)].
  - split; [exact J|exact (pass _ _ _ _ _ _ _ _ _ _ B D U T X)].
Qed.

Theorem origin_bytes a b t : continues a b t ->
  Begins (g_cu b) (s_in (g_s a)) /\ Begins (g_su a) (c_in (g_k b)).
Proof. intros R. exact (byte_sources _ _ _ _ _ _ _ (proj2 (anchored _ _ _ R))). Qed.

(** [x] from downstream, [y] from upstream. No post-switch octet
    contributes to another entry in either HTTP log. *)
Definition read_data z y :=
  mkCconn (incoming z ++ y) y EOpen [request_of z] [] [(0,response_of z)]
    (outgoing z) [] MSwitched.
Definition written_data z x :=
  mkSconn (outgoing z ++ x) x EOpen [Took (request_of z)] Halted false 1
    [[response_of z]] (incoming z) [] WSwitched [].
Definition delivered z x y := mkGst (read_data z y) (written_data z x) x y false.
Definition transfer x y := mkTun x x y y EOpen EOpen false false false false.
Definition start_data z x y := mkGst (read z) (wrote z) x y false.

Lemma server_input l z x y :
  hop l loose (start_data z x y) (mkGst (read z) (written_data z x) x y false).
Proof.
  right. apply G_server.
  - exact (W_arrive _ (wrote z) x eq_refl ltac:(discriminate)).
  - exists []. symmetry. apply app_nil_r.
  - apply fin_same.
  - intros N. destruct (N eq_refl).
Qed.

Lemma client_input l z x y :
  hop l loose (mkGst (read z) (written_data z x) x y false) (delivered z x y).
Proof.
  right. apply G_client.
  - exact (K_arrive _ (read z) y eq_refl ltac:(discriminate)).
  - intros. reflexivity.
  - exists []. symmetry. apply app_nil_r.
  - apply fin_same.
  - intros N. destruct (N eq_refl).
Qed.

Theorem exchange_bytes x y :
  joined p first_only (whole d u) compatible (a8 d) (a8 u) ->
  continues (delivered d x y) (delivered u x y) (transfer x y).
Proof.
  intros J.
  set (dx := start_data d x []).
  set (uy := start_data u [] y).
  set (di := mkGst (read d) (written_data d x) x [] false).
  set (ui := mkGst (read_data u y) (wrote u) [] y false).
  set (t1 := mkTun x [] [] [] EOpen EOpen false false false false).
  set (t2 := mkTun x [] y [] EOpen EOpen false false false false).
  set (t3 := mkTun x x y [] EOpen EOpen false false false false).
  assert (S : continues dx uy tfresh).
  { eapply next; [exact (begin J)| | |left; reflexivity|constructor; reflexivity].
    - right. apply (G_cu _ _ _ (lift (a8 d)) x). apply switched_early; reflexivity.
    - right. exact (G_su _ _ _ (lift (a8 u)) y eq_refl eq_refl ltac:(discriminate)). }
  assert (D : continues di uy t1).
  { eapply next; [exact S|exact (server_input dl d x [])|left; reflexivity|
      right; exact (T_down_in tfresh x eq_refl eq_refl)|constructor; reflexivity]. }
  assert (U : continues di ui t2).
  { eapply next; [exact D|left; reflexivity| |right; exact (T_up_in t1 y eq_refl eq_refl)|constructor; reflexivity].
    right. apply G_client.
    - exact (K_arrive _ (read u) y eq_refl ltac:(discriminate)).
    - intros. reflexivity.
    - exists []. symmetry. apply app_nil_r.
    - apply fin_same.
    - intros N. destruct (N eq_refl). }
  set (uo := mkGst (read_data u y) (wrote u) x y false).
  set (dd := mkGst (read d) (written_data d x) x y false).
  assert (A : continues di uo t3).
  { eapply next; [exact U|left; reflexivity| | |constructor; reflexivity].
    - right. apply (G_cu _ _ _ ui x). apply switched_early; reflexivity.
    - right. apply (T_up t2 x eq_refl eq_refl). exists []. symmetry. apply app_nil_r. }
  assert (B : continues dd uo (transfer x y)).
  { eapply next; [exact A| |left; reflexivity| |constructor; reflexivity].
    - right. exact (G_su _ _ _ di y eq_refl eq_refl ltac:(discriminate)).
    - right. apply (T_down t3 y eq_refl eq_refl). exists []. symmetry. apply app_nil_r. }
  eapply next; [exact B|exact (client_input dl d x y)| |left; reflexivity|constructor; reflexivity].
  right. apply G_server.
  - exact (W_arrive _ (wrote u) x eq_refl ltac:(discriminate)).
  - exists []. symmetry. apply app_nil_r.
  - apply fin_same.
  - intros N. destruct (N eq_refl).
Qed.
End Session.
