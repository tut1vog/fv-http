(** A rejected flight has no reads of its early request at the peer.
    The handshake result and protection level are transport inputs. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes HFH3Transport HFH3Control HFH3SessionEarly
  HFXH3Free HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap HFXConform HFXBudget HFXBudgetEx
  HYRetry HYSettings.
Import ListNotations.
Definition old := Try H3 8 0 2 0.
Definition flight := firstn 11 late_t.
Definition early_mode t := during AtClient 11 64 1 0 0 t /\ during AtServer 10 0 0 64 1 t.
Record send := Tx { attempt_of : attempt; protection : level; index : nat; record : list xev }.
Definition data_event a x f v := XSay AtClient (stream a) x (UFrame f) v.
Definition issued s x f v :=
  nth_error (record s) (index s) = Some (data_event (attempt_of s) x f v).
Definition once := Tx old ZeroRTT 10 flight.
Definition again := Tx fresh OneRTT 13 good_t.
Definition renew a := Try H3 (transaction a) (S (serial a)) (S (connection a)) 0.
Inductive exchange : send -> send -> Prop :=
| Reissue a b x f v u w :
  XRun (record a) u -> XRun (record b) w ->
  protection a = ZeroRTT -> protection b = OneRTT ->
  early_mode (record a) -> live (record b) ->
  x_took u AtClient (stream (attempt_of a)) = 0 ->
  attempt_of b = renew (attempt_of a) ->
  issued a x f v -> issued b x f v ->
  exchange a b.
Theorem bound a b : exchange a b ->
  restart True (next (attempt_of a) (attempt_of b)) False
    (live (record b) /\ ~ early [protection b]) [protection a] /\
  (forall x f v, issued a x f v -> issued b x f v) /\
  connection (attempt_of a) <> connection (attempt_of b).
Proof.
  intros E. inversion E;subst.
  assert (N : next (attempt_of a) (attempt_of b)).
  { assert (K : attempt_of b = renew (attempt_of a)) by assumption.
    rewrite K. unfold next,renew;cbn;lia. }
  split.
  - intros _ _. split; [assumption|right;split;[assumption|]].
    assert (P : protection b = OneRTT) by assumption. rewrite P. unfold early. simpl. intuition discriminate.
  - split; [|unfold next in *;intuition congruence].
    unfold issued,data_event in *. intros y g z K.
    congruence.
Qed.
Theorem both_runs :
  exchange once again /\ ~exchange once once /\
  ~ Unsettled AtClient (record again) /\ Unsettled AtClient (record once) /\
  (forall s, XRun flight s -> x_took s AtClient 0 = 0) /\
  (exists s, XRun good_t s /\ x_took s AtClient 0 = 5).
Proof.
  assert (R : exists s, xgo ist0 flight = Some s) by (eexists;vm_compute;reflexivity).
  assert (G : exists s, xgo ist0 good_t = Some s) by (eexists;vm_compute;reflexivity).
  destruct R as [u U],G as [v V]. pose proof (xgo_ok _ _ U) as A. pose proof (xgo_ok _ _ V) as B.
  vm_compute in U,V. injection U as <-. injection V as <-.
  split.
  - eapply Reissue; [exact A|exact B|reflexivity|reflexivity| | |reflexivity| | |].
    + destruct remembered as (_ & C & D & _). split; eapply earlier with (u:=skipn 11 late_t);
        change (record once) with (firstn 11 late_t);rewrite firstn_skipn;assumption.
    + change (live good_t). rewrite <- (firstn_all good_t). apply stages.
    + reflexivity.
    + unfold issued;vm_compute;reflexivity.
    + reflexivity.
  - split; [intros E;inversion E;discriminate|]. split.
    + intros H. apply (H 11 good_pairs). onc.
    + split;[intros id ps (x & y & E & D);discriminate|].
      split;[intros s S;rewrite (xrun_det _ _ _ S A);reflexivity|eexists;split;[exact B|reflexivity]].
Qed.
