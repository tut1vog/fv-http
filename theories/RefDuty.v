(** Every final answer of the server, whatever the request, is one that
    [HFExchange.Exchange] allows for it: methods, preconditions, the
    refusals and their reasons. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import RefServer Conditional HFContext HFConditional HFProcessing HFStatus HFMethod
  HFField HFAuthority HFTargetUri HFExchange RefApp.
Import ListNotations.

(** ** Preconditions and Range do not enter the other decisions *)

Lemma bare_value n q : ~ In n bare_names ->
  field_values n (req_fields (bare q)) = field_values n (req_fields q).
Proof. apply bare_keeps. Qed.
Ltac out := let H := fresh in intros H; cbv in H; repeat (destruct H as [H|H]; [discriminate|]); exact H.

Lemma bare_destination q : destination (bare q) = destination q.
Proof.
  unfold destination, HFAuthority.route, target_of, host_field. cbn [bare req_method req_target].
  now rewrite (bare_value s_host q ltac:(out)).
Qed.
Lemma bare_coding q : coding_ok (req_fields (bare q)) = coding_ok (req_fields q).
Proof. unfold coding_ok. now rewrite (bare_value s_transfer_encoding q ltac:(out)). Qed.
Lemma bare_content q : content_ok (req_fields (bare q)) = content_ok (req_fields q).
Proof. unfold content_ok, HFRepr.codings. now rewrite (bare_value HFRepr.s_ce q ltac:(out)). Qed.
Lemma bare_expect q : only_continue (bare q) = only_continue q.
Proof. unfold only_continue, elems_lower. now rewrite (bare_value s_expect q ltac:(out)). Qed.
Lemma bare_payload q : connect_payload (bare q) = connect_payload q.
Proof.
  unfold connect_payload. cbn [bare req_method].
  now rewrite (bare_value s_transfer_encoding q ltac:(out)), (bare_value s_content_length q ltac:(out)).
Qed.
Lemma bare_reason q s : reason q s -> reason (bare q) s.
Proof.
  unfold reason, misplaced. now rewrite bare_destination, bare_coding, bare_content, bare_expect, bare_payload.
Qed.

(** ** Refusals decided before the method is looked at *)

Definition early_problem p :=
  match p with Bad | Misdirected | Expectation | Unsupported | Forbidden => true | _ => false end.

Lemma problem_framed m cl p : p <> NotModified -> Framed m (to_resp (problem_reply m cl p)).
Proof.
  intros N. unfold problem_reply,no_body. constructor.
  - unfold bodiless,tunnel,no_body.
    destruct p; try congruence; destruct (bytes_eqb m s_HEAD), (bytes_eqb m s_CONNECT);
      intros [E|E]; first [reflexivity|discriminate].
  - unfold no_cl,tunnel. destruct p; destruct (bytes_eqb m s_CONNECT); try discriminate; congruence.
  - unfold bodiless,tunnel,no_body.
    destruct p; try congruence; destruct (bytes_eqb m s_HEAD), (bytes_eqb m s_CONNECT);
      intros E; try discriminate; right; destruct cl; reflexivity.
Qed.

Lemma problem_explained q cl p : p <> NotModified ->
  Explained Should q (to_resp (problem_reply (req_method q) cl p)).
Proof.
  intros N _ H. unfold problem_reply,no_body. destruct (bytes_eqb (req_method q) s_HEAD) eqn:M.
  - exfalso. apply H. now apply bytes_eqb_eq.
  - destruct p; try discriminate. congruence.
Qed.

Lemma early_error q cl p : early_problem p = true -> reason q (situation_of (code p)) ->
  ErrorOk Should (facts_of ordinary_app tt q) q (to_resp (problem_reply (req_method q) cl p)).
Proof.
  intros E R. split; [destruct p; try discriminate; cbn; lia|]. split; [|split].
  - assert (S : f_sit (facts_of ordinary_app tt q) (situation_of (code p))) by (left; exact R).
    destruct p; try discriminate; cbn [code to_resp status problem_reply rsp_status]; try exact S.
    + split; [exact S|discriminate].
    + split; [exact S|]. intros Z. destruct R as [[X _]|[[X _]|[[_ X]|[[X _]|[[X _]|[X _]]]]]]; try discriminate.
      unfold only_continue, elems_lower in X. rewrite Z in X. discriminate.
  - split.
    + intros n H. destruct p; try discriminate; cbn in H; intuition discriminate.
    + destruct p; try discriminate; repeat split; discriminate.
  - apply problem_explained. destruct p; discriminate.
Qed.

Lemma early_core q cl p : early_problem p = true -> reason q (situation_of (code p)) ->
  Core ordinary_app Should tt q tt (to_resp (problem_reply (req_method q) cl p)).
Proof.
  intros E R. split; [|split; [|split]].
  - apply A_error with (pr:=NotStarted); [now apply early_error|destruct p; discriminate|apply same_refl|
      reflexivity|contradiction|discriminate].
  - apply problem_framed. destruct p; discriminate.
  - split; reflexivity.
  - exists BeforeDispatch. split; [split; [destruct p; try discriminate; cbn; tauto|exact R]|].
    destruct p; try discriminate; cbn; repeat split; try lia; try discriminate; apply same_refl.
Qed.

Lemma get_reason q s : req_method q = s_HEAD_c -> reason q s -> reason (as_get q) s.
Proof.
  intros M. assert (D : destination (as_get q) = destination q).
  { unfold destination, HFAuthority.route, target_of. rewrite M. reflexivity. }
  unfold reason, misplaced. rewrite D, M.
  assert (K : connect_payload q = false) by (unfold connect_payload; now rewrite M). rewrite K.
  intros [H|[H|[H|[H|[[H [X|X]]|(_ & X & _)]]]]]; try discriminate; tauto.
Qed.

Lemma early_method q cl p : early_problem p = true -> reason q (situation_of (code p)) ->
  MethodSem ordinary_app Should tt q tt (to_resp (problem_reply (req_method q) cl p)).
Proof.
  intros E R. exists tt. split; [|exact I]. unfold Effect.
  destruct (is_m s_HEAD_c q) eqn:M; [|now apply early_core]. apply is_m_eq in M.
  exists (to_resp (problem_reply (req_method (as_get q)) cl p)).
  split; [apply early_core; [exact E|now apply get_reason]|].
  rewrite M. split; [reflexivity|].
  split; [apply problem_framed; destruct p; discriminate|].
  split; [right; destruct p, cl; try discriminate; reflexivity|].
  split; [reflexivity|intros; left; reflexivity].
Qed.

(** ** The reason behind every refusal of [policy] *)

Lemma connect_coding q : req_method q = s_CONNECT -> connect_payload q = false ->
  coding_ok (req_fields q) = true.
Proof.
  unfold connect_payload. intros -> C. change (bytes_eqb s_CONNECT s_CONNECT) with true in C.
  cbn [andb] in C. apply orb_false_iff in C as [C _]. apply negb_false_iff, is_nil_list_true in C.
  unfold coding_ok. now rewrite C.
Qed.
Lemma connect_evaluate q : req_method q = s_CONNECT -> evaluate q = PProceed false.
Proof.
  intros M. unfold evaluate. destruct (admitb (context q) q) eqn:E; [|reflexivity].
  exfalso. unfold admitb in E. rewrite M in E. cbn in E.
  repeat (apply andb_true_iff in E as [E ?]); discriminate.
Qed.
Lemma policy_reason q p : policy q = Some p ->
  (early_problem p = true /\ reason q (situation_of (code p))) \/
  (p = method_refusal (req_method q) /\ supported (req_method q) = false) \/
  (p = NotImplemented /\ In (req_method q) allowed_methods /\ coding_ok (req_fields q) = false) \/
  (In (req_method q) allowed_methods /\
   ((p = NotModified /\ evaluate q = PNotModified) \/ (p = Failed /\ evaluate q = PFailed))).
Proof.
  intros P. assert (Z : forall o, match evaluate q with
      | PProceed _ => None | PNotModified => Some NotModified | PFailed => Some Failed end = Some o ->
      (o = NotModified /\ evaluate q = PNotModified) \/ (o = Failed /\ evaluate q = PFailed)).
  { intros o. destruct (evaluate q); intros X; inversion X; auto. }
  unfold policy in P. destruct (destination q) as [u i|st|] eqn:D.
  - destruct (supported (req_method q)) eqn:S; cbn [negb] in P;
      [|injection P as <-; right; left; auto].
    assert (A : In (req_method q) allowed_methods \/ req_method q = s_CONNECT).
    { unfold supported in S. apply existsb_exists in S as (m & I & E). apply bytes_eqb_eq in E. subst m.
      destruct I as [I|[I|[I|[I|[]]]]]; [left; left; exact I|left; right; left; exact I|
        left; do 2 right; left; exact I|right; symmetry; exact I]. }
    match type of P with (if ?b then _ else _) = _ => destruct b eqn:B end.
    { injection P as <-. left. split; [reflexivity|]. unfold reason. do 5 right.
      apply andb_true_iff in B as [B1 B2]. apply bytes_eqb_eq in B1.
      split; [reflexivity|]. split; [exact B1|]. intros X. rewrite X in B2. discriminate. }
    destruct (connect_payload q) eqn:C.
    { injection P as <-. left. split; [reflexivity|]. unfold reason. do 4 right. left. auto. }
    destruct (coding_ok (req_fields q)) eqn:K; cbn [negb] in P;
      [|injection P as <-; right; right; left; destruct A as [A|A]; [auto|];
        exfalso; rewrite (connect_coding q A C) in K; discriminate].
    destruct (content_ok (req_fields q)) eqn:T; cbn [negb] in P;
      [|injection P as <-; left; split; [reflexivity|]; right; left; auto].
    destruct (only_continue q) eqn:O; unfold only_continue in O; rewrite O in P; cbn [negb] in P;
      [|injection P as <-; left; split; [reflexivity|]; do 2 right; left; auto].
    right; right; right. destruct A as [A|A]; [split; [exact A|now apply Z]|].
    rewrite (connect_evaluate q A) in P. discriminate.
  - left. destruct (Nat.eqb st 421) eqn:E; injection P as <-; (split; [reflexivity|]); unfold reason.
    + apply Nat.eqb_eq in E. subst st. do 3 right. left. auto.
    + do 4 right. left. split; [reflexivity|]. right. exists st. split; [exact D|]. now apply Nat.eqb_neq.
  - exfalso. unfold destination, HFAuthority.route in D.
    repeat match type of D with context[match ?x with _ => _ end] => destruct x; try discriminate end.
Qed.
