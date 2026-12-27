(** Every final answer of the server, whatever the request, is one that
    [HFExchange.Exchange] allows for it: methods, preconditions, the
    refusals and their reasons. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Origin.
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
Lemma bare_close q : says_close (req_fields (bare q)) = says_close (req_fields q).
Proof. unfold says_close, conn_options. now rewrite (bare_value s_connection q ltac:(out)). Qed.
Lemma bare_reason q s : reason q s -> reason (bare q) s.
Proof.
  unfold reason, misplaced. rewrite bare_destination, bare_coding, bare_content, bare_expect, bare_payload, bare_close. exact (fun H => H).
Qed.

(** ** Refusals decided before the method is looked at *)

Definition early_problem p :=
  match p with Bad | Misdirected | Expectation | Unsupported | Forbidden => true | _ => false end.

Section Dated.
Variable o : option bytes.
Ltac no := first [discriminate | repeat match goal with H : context[o] |- _ => revert H end;
  case o; [intros ?|]; intros; discriminate].
Ltac same := first [reflexivity | case o; [intros ?|]; reflexivity].

Lemma problem_framed m cl p : p <> NotModified -> Framed m (on o (problem_reply m cl p)).
Proof.
  intros N. constructor; rewrite ?on_status, ?on_body; unfold problem_reply,no_body.
  - unfold bodiless,tunnel,no_body.
    destruct p; try congruence; destruct (bytes_eqb m s_HEAD), (bytes_eqb m s_CONNECT);
      intros [E|E]; first [same|no].
  - unfold no_cl,tunnel. destruct p; destruct (bytes_eqb m s_CONNECT); try no; congruence.
  - unfold bodiless,tunnel,no_body.
    destruct p; try congruence; destruct (bytes_eqb m s_HEAD), (bytes_eqb m s_CONNECT);
      intros E; try no; right; destruct cl; same.
Qed.

Lemma problem_explained q cl p : p <> NotModified ->
  Explained Should q (on o (problem_reply (req_method q) cl p)).
Proof.
  intros N _ H. unfold problem_reply,no_body. destruct (bytes_eqb (req_method q) s_HEAD) eqn:M.
  - exfalso. apply H. now apply bytes_eqb_eq.
  - destruct p; try no. congruence.
Qed.

Lemma early_error q cl p : early_problem p = true -> reason q (situation_of (code p)) ->
  ErrorOk Should (facts_of ordinary_app tt q) q (on o (problem_reply (req_method q) cl p)).
Proof.
  intros E R. split; [rewrite on_status; destruct p; try discriminate; cbn; lia|]. split; [|split].
  - assert (S : f_sit (facts_of ordinary_app tt q) (situation_of (code p))) by (left; exact R).
    destruct p; try discriminate; rewrite on_status; cbn [code problem_reply rsp_status]; try exact S.
    + split; [exact S|no].
    + split; [exact S|]. intros Z. destruct R as [[X _]|[[X _]|[[_ X]|[[X _]|[[X _]|[[X _]|[X _]]]]]]]; try no.
      unfold only_continue, elems_lower in X. rewrite Z in X. no.
  - split.
    + intros n H. rewrite on_status in H. destruct p; try discriminate; cbn in H; intuition no.
    + destruct p; try discriminate; repeat split; no.
  - apply problem_explained. destruct p; no.
Qed.

Lemma early_core q cl p : early_problem p = true -> reason q (situation_of (code p)) ->
  Core ordinary_app Should tt q tt (on o (problem_reply (req_method q) cl p)).
Proof.
  intros E R. split; [|split; [|split]].
  - apply A_error with (pr:=NotStarted); [now apply early_error|destruct p; no|apply same_refl|
      same|contradiction|no].
  - apply problem_framed. destruct p; no.
  - split; same.
  - exists BeforeDispatch. unfold StageOk. rewrite !on_status.
    split; [split; [destruct p; try discriminate; cbn; tauto|exact R]|].
    destruct p; try discriminate; cbn; repeat split; try lia; try no; apply same_refl.
Qed.

Lemma get_reason q s : req_method q = s_HEAD_c -> reason q s -> reason (as_get q) s.
Proof.
  intros M. assert (D : destination (as_get q) = destination q).
  { unfold destination, HFAuthority.route, target_of. rewrite M. same. }
  unfold reason, misplaced. rewrite D, M.
  assert (K : connect_payload q = false) by (unfold connect_payload; now rewrite M). rewrite K.
  intros [H|[H|[H|[H|[[H [X|X]]|[(_ & X & _)|[_ X]]]]]]]; try no; try tauto.
  unfold early_upload in X. rewrite M, andb_false_r in X. no.
Qed.

Lemma early_method q cl p : early_problem p = true -> reason q (situation_of (code p)) ->
  MethodSem ordinary_app Should tt q tt (on o (problem_reply (req_method q) cl p)).
Proof.
  intros E R. exists tt. split; [|exact I]. unfold Effect.
  destruct (is_m s_HEAD_c q) eqn:M; [|now apply early_core]. apply is_m_eq in M.
  exists (on o (problem_reply (req_method (as_get q)) cl p)).
  split; [apply early_core; [exact E|now apply get_reason]|].
  rewrite M. split; [same|].
  split; [apply problem_framed; destruct p; no|].
  split; [right; destruct p, cl; try no; same|].
  split; [same|intros; left; same].
Qed.

End Dated.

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
    { injection P as <-. left. split; [reflexivity|]. unfold reason. do 5 right. left.
      apply andb_true_iff in B as [B1 B2]. apply bytes_eqb_eq in B1.
      split; [reflexivity|]. split; [exact B1|]. apply orb_true_iff in B2 as [B2|B2]; [left|right; exact B2]. intros X. rewrite X in B2. discriminate. }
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

(** ** The one exchange *)

(** What the exchange was given from this server: the status its head
    already decided on, no range support, no uncertain values. *)
Definition choices pre := mkLocal 0 false (fun _ => false) pre false false false
  (fun _ _ => UUnknown) (fun _ => false) 0.
Definition decided q :=
  match policy q with
  | None | Some NotModified | Some Failed => 200
  | Some p => code p end.

Lemma same_verdict q : v1 (method_ctx ordinary_app (choices 200) Should tt q) q = v1 (context q) q.
Proof. reflexivity. Qed.
Lemma context_admit q : Admit (context q) q ->
  Admit (method_ctx ordinary_app (choices 200) Should tt q) q.
Proof. exact (fun H => H). Qed.
Lemma evaluated q p : evaluate q = p -> p <> PProceed false ->
  Admit (method_ctx ordinary_app (choices 200) Should tt q) q /\
  exists v, Prec Should (method_ctx ordinary_app (choices 200) Should tt q) q S1 v /\
    HFConditional.agrees p v.
Proof.
  intros E N. unfold evaluate in E. destruct (admitb (context q) q) eqn:A; [|congruence].
  apply admitb_spec in A. split; [now apply context_admit|].
  exists (v1 (context q) q). split; [apply prec_should_iff; now rewrite same_verdict|].
  rewrite <- E. apply hf_eval_verdict.
Qed.

Lemma bare_supported q : In (req_method q) allowed_methods -> In (req_method (bare q)) allowed_methods.
Proof. exact (fun H => H). Qed.

Section Final.
Variable o : option bytes.
(** The answer the server would give without the conditions. *)
Lemma base_answer q cl : In (req_method q) allowed_methods ->
  exists r, MethodSem ordinary_app Should tt (bare q) tt (on o r) /\ rsp_status r = 200 /\
    forall n, n <> s_content_length -> field_values n (rsp_fields r) = field_values n (close_fields cl).
Proof.
  intros [M|[M|[M|[]]]]; symmetry in M.
  - exists (ref_get cl false). split; [now apply get_method|]. split; [reflexivity|].
    intros n N. cbn [ref_get echo rsp_fields]. rewrite fv_cons.
    destruct (bytes_eqb _ n) eqn:E; [apply bytes_eqb_eq in E; subst; contradiction|reflexivity].
  - exists (empty_ok cl). split; [now apply head_method|]. split; reflexivity.
  - exists (echo cl []). split; [exact (post_method o (bare q) cl false [] M)|]. split; [reflexivity|].
    intros n N. cbn [echo rsp_fields]. rewrite fv_cons.
    destruct (bytes_eqb _ n) eqn:E; [apply bytes_eqb_eq in E; subst; contradiction|reflexivity].
Qed.

Lemma on_type r : length (field_values Origin.s_content_type (rsp_fields r)) <= 1 -> one_ctype (on o r).
Proof.
  unfold one_ctype. intros H.
  change (length (values Origin.s_content_type (on o r)) <= 1). now rewrite on_values by discriminate.
Qed.
Lemma sem_effect q r : MethodSem ordinary_app Should tt q tt r ->
  exists s1, Effect ordinary_app Should tt q s1 r.
Proof. intros (s1 & E & _). eauto. Qed.

Lemma on_same n a b : field_values n (rsp_fields a) = field_values n (rsp_fields b) ->
  field_values n (rfields (on o a)) = field_values n (rfields (on o b)).
Proof.
  intros H. unfold on. case o; [intros v|exact H].
  change (field_values n (rsp_fields a ++ [(Origin.s_Date,v)]) =
    field_values n (rsp_fields b ++ [(Origin.s_Date,v)])).
  now rewrite !fv_app, H.
Qed.

Lemma plain_exchange q r pre :
  pre_ok (method_ctx ordinary_app (choices pre) Should tt q) = false ->
  MethodSem ordinary_app Should tt (bare q) tt (on o r) -> rsp_status r = pre ->
  length (field_values Origin.s_content_type (rsp_fields r)) <= 1 ->
  Exchange ordinary_app (choices pre) Should tt q tt (on o r).
Proof.
  intros P M S T. apply E_method; [|exact M]. apply AP_plain.
  - intros (_ & X & _). congruence.
  - split; [now apply sem_effect|]. split; [now apply on_type|]. intros _. now rewrite on_status.
Qed.

Lemma performed_exchange q r b :
  evaluate q = PProceed b ->
  MethodSem ordinary_app Should tt (bare q) tt (on o r) ->
  length (field_values Origin.s_content_type (rsp_fields r)) <= 1 ->
  Exchange ordinary_app (choices 200) Should tt q tt (on o r).
Proof.
  intros V M T. apply E_method; [|exact M].
  assert (B : x_base (method_ctx ordinary_app (choices 200) Should tt q) (on o r)).
  { split; [now apply sem_effect|]. split; [now apply on_type|]. discriminate. }
  destruct (admitb (context q) q) eqn:A.
  - apply admitb_spec in A. apply AP_perform with (b:=b); [now apply context_admit| |exact B|].
    + apply prec_should_iff. rewrite same_verdict.
      pose proof (hf_eval_verdict (context q) q) as G. apply admitb_spec in A.
      unfold evaluate in V. rewrite A in V. rewrite V in G.
      destruct (v1 (context q) q); try contradiction. now rewrite G.
    + intros _. left. intros (_ & _ & X). discriminate.
  - apply AP_plain; [|exact B]. intros X.
    apply (admitb_spec (context q) q) in X. congruence.
Qed.

(** Each final answer is allowed by [HFExchange.Exchange], with its Date
    line or without one. *)
Theorem final_exchange q cl r w k : reply q cl = (r,w,k) -> k <> CTunnel ->
  Exchange ordinary_app (choices (decided q)) Should tt q tt (on o r).
Proof.
  unfold reply, decided. destruct (policy q) as [p|] eqn:P.
  - intros [= <- <- <-] _.
    destruct (policy_reason q p P) as [[E R]|[[-> U]|[(-> & A & C)|[A [[-> V]|[-> V]]]]]].
    + replace (match p with NotModified | Failed => 200 | _ => code p end) with (code p)
        by (destruct p; try discriminate; reflexivity).
      apply plain_exchange; [destruct p; try discriminate; reflexivity| |reflexivity|
        destruct p, cl; try discriminate; cbn; lia].
      apply (early_method o (bare q) cl p E). now apply bare_reason.
    + replace (match method_refusal (req_method q) with NotModified | Failed => 200
        | _ => code (method_refusal (req_method q)) end) with (code (method_refusal (req_method q)))
        by (unfold method_refusal; destruct (is_standard_method _); reflexivity).
      apply plain_exchange; [unfold method_refusal; destruct (is_standard_method _); reflexivity| |reflexivity|
        unfold method_refusal; destruct (is_standard_method _), cl; cbn; lia].
      exact (refusal_method o (bare q) cl U).
    + apply plain_exchange; [reflexivity| |reflexivity|destruct cl; cbn; lia].
      apply (coding_method o (bare q) cl A). now rewrite bare_coding.
    + destruct (evaluated q _ V ltac:(discriminate)) as (D & v & X & G).
      destruct v; try contradiction.
      destruct (base_answer q cl A) as (b & M & S & F).
      apply E_kept with (o:=ONotModified (on o (problem_reply (req_method q) cl NotModified))); [|auto|exact I].
      apply AP_304 with (base:=on o b); [exact D|exact X| | |].
      * split; [now apply sem_effect|]. split; [|discriminate].
        apply on_type. rewrite F by discriminate. destruct cl; cbn; lia.
      * assert (N0 : rsp_body (problem_reply (req_method q) cl NotModified) = [])
          by (unfold problem_reply,no_body; destruct (bytes_eqb _ s_HEAD); reflexivity).
        assert (K : forall n, n <> s_content_length ->
          field_values n (rfields (on o (problem_reply (req_method q) cl NotModified))) =
          field_values n (rfields (on o b))) by (intros n N; apply on_same; now rewrite F).
        assert (Z : forall n, ~ In n [s_connection; Cache.s_date] ->
          field_values n (rfields (on o (problem_reply (req_method q) cl NotModified))) = []).
        { intros n N. change (values n (on o (problem_reply (req_method q) cl NotModified)) = []).
          rewrite on_values by (intros ->; apply N; right; now left).
          destruct cl; [|reflexivity]. cbn [problem_reply rsp_fields problem_fields List.app close_fields].
          rewrite fv_cons. destruct (bytes_eqb _ n) eqn:B; [|reflexivity].
          apply bytes_eqb_eq in B. exfalso. apply N. left. exact B. }
        split; [now rewrite on_status|]. split; [rewrite on_body; exact N0|].
        split; [intros n N; apply K; intros ->; cbv in N; intuition discriminate|].
        split; [left; apply Z; intros N; cbv in N; intuition discriminate|].
        intros _. split; [intros n N; apply Z; intros Y; cbv in N, Y; intuition congruence|].
        intros _. apply Z. intros N; cbv in N; intuition discriminate.
      * constructor; rewrite ?on_status, ?on_body; cbn [problem_reply rsp_status rsp_body code].
        -- intros _. unfold no_body. destruct (bytes_eqb _ s_HEAD); reflexivity.
        -- unfold no_cl,tunnel. destruct (bytes_eqb _ _); discriminate.
        -- unfold bodiless, no_body, tunnel. destruct (bytes_eqb _ s_HEAD), (bytes_eqb _ s_CONNECT); discriminate.
    + destruct (evaluated q _ V ltac:(discriminate)) as (D & v & X & G).
      destruct v as [|  |e]; try contradiction.
      apply E_kept with (o:=OFailed (on o (problem_reply (req_method q) cl Failed))); [|auto|exact I].
      apply AP_412 with (e:=e); [exact D|exact X|now rewrite on_status|
        apply problem_framed; discriminate|apply problem_explained; discriminate].
  - destruct (policy_accept q P) as (u & i & _ & U & _ & b & V).
    destruct (bytes_eqb (req_method q) s_CONNECT) eqn:C; [intros [= <- <- <-] N; congruence|].
    destruct (can_upgrade q); [intros [= <- <- <-] N; congruence|].
    assert (A : In (req_method q) allowed_methods).
    { unfold supported in U. apply existsb_exists in U as (m & I & E). apply bytes_eqb_eq in E. subst m.
      destruct I as [I|[I|[I|[I|[]]]]]; [left; exact I|right; left; exact I|do 2 right; left; exact I|].
      rewrite <- I in C. discriminate. }
    destruct (bytes_eqb (req_method q) s_HEAD) eqn:H.
    { apply bytes_eqb_eq in H. intros [= <- <- <-] _. eapply performed_exchange; [exact V| |destruct cl; cbn; lia].
      exact (head_method o (bare q) cl H). }
    destruct A as [M|[M|[M|[]]]]; symmetry in M; [|rewrite M in H; discriminate|].
    + assert (Y : echo_body q = ref_data) by (unfold echo_body; now rewrite M).
      rewrite Y. destruct (_ && _); intros [= <- <- <-] _;
        (eapply performed_exchange; [exact V| |destruct cl; cbn; lia]).
      * exact (get_method o (bare q) cl true M).
      * exact (get_method o (bare q) cl false M).
    + destruct (_ && _); intros [= <- <- <-] _;
        (eapply performed_exchange; [exact V| |destruct cl; cbn; lia]).
      * exact (post_method o (bare q) cl true _ M).
      * exact (post_method o (bare q) cl false _ M).
Qed.

(** The upload that is refused before its content is in. *)
Lemma early_sem q : early_upload q = true -> MethodSem ordinary_app Should tt q tt (on o early413).
Proof.
  intros U. pose proof U as V. unfold early_upload in V. apply andb_true_iff in V as [_ M]. apply bytes_eqb_eq in M.
  exists tt. split; [|exact I]. unfold Effect, is_m. rewrite M.
  change (bytes_eqb _ s_HEAD_c) with false. split; [|split; [|split; [split; reflexivity|]]].
  - assert (R : reason q STooLarge) by (unfold reason; do 6 right; auto).
    apply A_error with (pr:=NotStarted).
    + split; [rewrite on_status; cbn; lia|]. split; [rewrite on_status; exact (or_introl R)|]. split.
      * split; [intros n H; rewrite on_status in H; cbn in H; intuition discriminate|].
        rewrite on_status. repeat split; discriminate.
      * intros _ _. rewrite on_body. discriminate.
    + rewrite on_status. discriminate.
    + apply same_refl.
    + reflexivity.
    + contradiction.
    + discriminate.
  - rewrite M. constructor; rewrite ?on_status, ?on_body.
    + intros [E|E]; discriminate.
    + discriminate.
    + intros _. right. case o; [intros d|]; reflexivity.
  - exists BeforeDispatch. unfold StageOk. rewrite !on_status.
    split; [split; [cbn; tauto|unfold reason; do 6 right; auto]|].
    cbn. repeat split; try lia; try discriminate; apply same_refl.
Qed.
Theorem early_exchange q : early_upload q = true ->
  Exchange ordinary_app (choices 413) Should tt q tt (on o early413).
Proof.
  intros U. apply plain_exchange; [reflexivity|exact (early_sem (bare q) U)|reflexivity|cbn; lia].
Qed.
End Final.
