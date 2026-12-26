(** Outstanding encoder-stream bytes, including the partial instruction
    already at the receiver. Other events may interleave on either side. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes HFQpackTable HFQpackSection HFQpackState
  HFQpackWire HFQpackDecode HFQpackBridge HFQpackInput.
Import ListNotations.

Inductive replay p : table -> bytes -> table -> Prop :=
| caught t : replay p t [] t
| next t packet u suffix v :
    encoder_input p t packet = Some (u,[]) ->
    replay p u suffix v -> replay p t (packet ++ suffix) v.

Lemma extend p t x u y v :
  replay p t x u -> encoder_input p u y = Some (v,[]) -> replay p t (x ++ y) v.
Proof.
  induction 1; intros E.
  - cbn [app]. rewrite <- (app_nil_r y) at 1. econstructor; [exact E|constructor].
  - rewrite <- app_assoc. econstructor; eauto.
Qed.

Lemma consumed_prefix p t x y v u r :
  replay p t (x ++ y) v -> encoder_input p t x = Some (u,r) ->
  replay p u (r ++ y) v.
Proof.
  intros R H. pose proof (encoder_input_stable p t _ _ _ H y) as E.
  remember (x ++ y) as w. destruct R.
  - discriminate.
  - match goal with A : encoder_input _ _ packet = _ |- _ =>
      pose proof (encoder_input_stable p _ _ _ _ A suffix) as B
    end.
    rewrite B in E. injection E as <- <-. assumption.
Qed.

Lemma equal_at_empty p t v : replay p t [] v -> t = v.
Proof.
  inversion 1; subst; auto.
  match goal with H : _ ++ _ = [] |- _ =>
    apply app_eq_nil in H; destruct H; subst; discriminate end.
Qed.

Lemma count_order p t x v : replay p t x v -> inserted t <= inserted v.
Proof.
  induction 1; [apply Nat.le_refl|]. unfold encoder_input in H.
  destruct (read_instruction p packet) as [[c z]|]; [|discriminate].
  destruct (apply_instruction t c) eqn:E; [|discriminate].
  injection H as <-. pose proof (insertion_monotone _ _ _ E). lia.
Qed.

Inductive history p cap bound : encoder -> bytes -> decoder -> Prop :=
| start_pair : history p cap bound (fresh cap bound) [] (init_decoder cap bound)
| write_command e x d wire e' :
    history p cap bound e x d ->
    encoded_instruction p wire [] e e' ->
    history p cap bound e' (x ++ wire) d
| read_command e x d chunk suffix d' :
    history p cap bound e (chunk ++ x) d ->
    received_instruction p chunk suffix d d' ->
    history p cap bound e (suffix ++ x) d'
| write_section e x d s fs e' :
    history p cap bound e x d -> emit e s fs e' -> history p cap bound e' x d
| read_report e x d f e' :
    history p cap bound e x d -> respond e f = Some e' -> history p cap bound e' x d
| local_event e x d op d' :
    history p cap bound e x d -> decoder_step d op d' ->
    (forall cmd, op <> Instruction cmd) -> history p cap bound e x d'.

Lemma report_table e f e' : respond e f = Some e' -> dynamic e' = dynamic e.
Proof.
  destruct f; cbn [respond].
  - destruct (take_first _ _) as [[s t]|]; [|discriminate]. congruence || now intros [= <-].
  - now intros [= <-].
  - destruct (andb _ _); [now intros [= <-]|discriminate].
Qed.

Theorem in_transit p cap bound e x d :
  history p cap bound e x d -> replay p (resident_table d) x (dynamic e).
Proof.
  induction 1.
  - constructor.
  - apply extend with (u:=dynamic e); [assumption|].
    destruct H0 as [cmd [I [_ [t [T [_ ->]]]]]].
    unfold encoder_input. rewrite I,T. reflexivity.
  - destruct H0 as [cmd [I S]]. inversion S; subst.
    eapply consumed_prefix; [exact IHhistory|]. unfold encoder_input.
    match goal with T : apply_instruction _ _ = _ |- _ =>
      rewrite I,T; reflexivity end.
  - destruct H0 as [_ [_ [_ ->]]]. exact IHhistory.
  - rewrite (report_table _ _ _ H0). exact IHhistory.
  - inversion H0; subst; try contradiction; try exact IHhistory.
    match goal with E : enqueue _ _ = _ |- _ =>
      unfold enqueue in E; destruct (Nat.leb _ _) in E; [|discriminate];
      injection E as <-; exact IHhistory end.
  exfalso. eapply H1. reflexivity.
Qed.

Theorem synchronized p cap bound e d :
  history p cap bound e [] d -> resident_table d = dynamic e.
Proof. intros H. eapply equal_at_empty, in_transit. exact H. Qed.

Theorem never_ahead p cap bound e x d :
  history p cap bound e x d -> actual d <= inserted (dynamic e).
Proof. intros H. eapply count_order, in_transit. exact H. Qed.

Theorem fragment_safe p cap bound e x y d :
  history p cap bound e (x ++ y) d -> x ++ y <> [] ->
  ~ encoder_slice p d [] x Invalid.
Proof.
  intros H N F. pose proof (in_transit _ _ _ _ _ _ H) as R.
  assert (C : completable (encoder_input p (resident_table d)) x).
  { exists y. remember (x ++ y) as w. clear H Heqw.
    inversion R; subst; [contradiction|].
    match goal with A : encoder_input _ _ ?packet = Some (_,[]) |- _ =>
      pose proof (encoder_input_stable p _ _ _ _ A suffix) as B;
      eexists; eexists; exact B end. }
  inversion F; subst. contradiction.
Qed.
