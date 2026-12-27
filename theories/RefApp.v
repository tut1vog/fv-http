(** The ordinary origin resources share one immutable representation.
    CONNECT has its own service in RefSwitch. Standard methods are known
    to the dispatcher even where the target does not allow them. *)
From Stdlib Require Import List Bool Arith Lia Strings.String.
From FvHttp Require Origin Cache.
From FvHttp Require Import RefServer Conditional HFStatus HFMethod HFField HFAuthority HFProcessing.
Import ListNotations.

Definition allowed_methods := [s_GET; s_HEAD_c; s_POST_h].
Definition ref_data := list_byte_of_string "REF".
Definition ref_rules : rules unit :=
  mkRules (fun _ _ _ => False) (fun _ => false) (fun _ => false)
    (fun _ => false) (fun _ _ => None) (fun _ _ => [])
    (fun _ => true) (fun _ => None).
(** Why this server refuses, as facts about the request. *)
Definition only_continue q := forallb (bytes_eqb s_100_continue) (elems_lower s_expect (req_fields q)).
Definition misplaced q := exists st, destination q = VReject st /\ st <> 421.
Definition reason q s :=
  (s = SNotImplemented /\ coding_ok (req_fields q) = false) \/
  (s = SMediaType /\ content_ok (req_fields q) = false) \/
  (s = SExpectation /\ only_continue q = false) \/
  (s = SMisdirected /\ destination q = VReject 421) \/
  (s = SBadRequest /\ (connect_payload q = true \/ misplaced q)) \/
  (s = SForbidden /\ req_method q = s_CONNECT /\ (req_target q <> list_byte_of_string "a:80" \/ says_close (req_fields q) = true)) \/
  (s = STooLarge /\ early_upload q = true).
(** Of these all but the first are found before the method is looked at. *)
Definition before_method q st :=
  In st [400;403;413;415;417;421] /\ reason q (situation_of st).
Definition ordinary_app : HFMethod.app unit :=
  mkApp unit KOrigin true (fun _ _ => Some (mkRepr ref_data [])) req_target
    is_standard_method (fun _ _ => allowed_methods)
    (fun _ => mkRepr [] []) (fun _ _ _ => False)
    (fun _ q _ created => req_method q = s_POST_h /\ created = [])
    (fun _ _ _ => False) (fun _ q st => before_method q st) (fun _ _ _ => True)
    (fun _ q s => reason q s)
    (fun _ _ => false) (fun _ _ => false) (fun _ => [])
    (fun _ _ => None) ref_rules (fun _ => false).

Lemma allowed_ordinary q :
  Allowed (facts_of ordinary_app tt q) q <-> In (req_method q) allowed_methods.
Proof. reflexivity. Qed.

Lemma served_ordinary q : In (req_method q) allowed_methods -> Served ordinary_app tt q.
Proof.
  intros A. split; [change (is_standard_method (req_method q) = true)|exact A].
  destruct A as [<-|[<-|[<-|[]]]]; reflexivity.
Qed.

Lemma ordinary_stage q r :
  (is_standard_method (req_method q) = false -> status r = 501) ->
  (is_standard_method (req_method q) = true -> ~ In (req_method q) allowed_methods -> status r = 405) ->
  StageOk ordinary_app Dispatched Should tt q tt r.
Proof.
  intros I A. split; [intros u _ _ E; discriminate|].
  intros _. split; [exact I|]. split; [exact A|].
  intros M [_ H]. change (In (req_method q) allowed_methods) in H. rewrite M in H.
  destruct H as [H|[H|[H|[]]]]; discriminate.
Qed.

Lemma served_stage q r : Served ordinary_app tt q -> StageOk ordinary_app Dispatched Should tt q tt r.
Proof.
  intros [I A]. apply ordinary_stage.
  - change (is_standard_method (req_method q) = true) in I. congruence.
  - intros _ N. contradiction.
Qed.

(** What is sent differs from the reply by at most one Date line. All of
    this section holds with and without it. *)
Definition with_date (o : option bytes) r :=
  match o with
  | None => r
  | Some v => mkResponse (rsp_version r) (rsp_status r) (rsp_reason r)
      (rsp_fields r ++ [(Origin.s_Date, v)]) (rsp_body r) (rsp_trailers r) end.
Definition on o r := to_resp (with_date o r).
Section Dated.
Variable o : option bytes.
Ltac no := first [discriminate | repeat match goal with H : context[o] |- _ => revert H end;
  case o; [intros ?|]; intros; discriminate].
Ltac same := first [reflexivity | case o; [intros ?|]; reflexivity].
Definition ref_get cl chunk :=
  if chunk : bool then chunk_message cl ref_data else echo cl ref_data.

Lemma on_status r : status (on o r) = rsp_status r.
Proof. case o; reflexivity. Qed.
Lemma on_body r : rbody (on o r) = rsp_body r.
Proof. case o; reflexivity. Qed.
Lemma on_values n r : n <> Cache.s_date -> values n (on o r) = field_values n (rsp_fields r).
Proof.
  intros N. unfold on. case o; [intros v|reflexivity].
  change (field_values n (rsp_fields r ++ [(Origin.s_Date,v)]) = field_values n (rsp_fields r)).
  rewrite fv_app, fv_cons. change (lower Origin.s_Date) with Cache.s_date.
  destruct (bytes_eqb Cache.s_date n) eqn:E; [apply bytes_eqb_eq in E; congruence|apply app_nil_r].
Qed.

Lemma get_core q cl chunk : req_method q = s_GET ->
  Core ordinary_app Should tt q tt (on o (ref_get cl chunk)).
Proof.
  intros M.
  assert (S : Served ordinary_app tt q) by (apply served_ordinary; rewrite M; now left).
  assert (V : forall n, In n validator_names -> values n (on o (ref_get cl chunk)) = []).
  { intros n [<-|[<-|[]]]; destruct chunk, cl; same. }
  split.
  - apply A_get with (p:=mkRepr ref_data []); [exact M|exact S|same|apply same_refl|..].
    + left. destruct chunk; same.
    + destruct chunk; same.
    + intros n H. left. apply V,H.
    + intros _ n H. rewrite V by assumption. same.
  - split.
    + rewrite M. destruct chunk, cl; constructor.
      all: first [intros [E|E]; no|no|intros _; first [left; same|right; same]].
    + split; [split; same|]. exists Dispatched. now apply served_stage.
Qed.

Theorem get_method q cl chunk : req_method q = s_GET ->
  MethodSem ordinary_app Should tt q tt (on o (ref_get cl chunk)).
Proof.
  intros M. exists tt. split; [|exact I]. unfold Effect,is_m. rewrite M.
  exact (get_core q cl chunk M).
Qed.

(** The HEAD witness is the length-delimited encoding of the same
    representation. Its Content-Length need not be sent on HEAD. *)
Theorem head_method q cl : req_method q = s_HEAD ->
  MethodSem ordinary_app Should tt q tt (on o (empty_ok cl)).
Proof.
  intros M. exists tt. split; [|exact I]. unfold Effect,is_m. rewrite M.
  exists (on o (ref_get cl false)). split; [apply get_core; same|].
  split; [same|]. split; [destruct cl; apply framed_bare; same|].
  split; [left; destruct cl; same|]. split.
  - intros n [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]; destruct cl; same.
  - intros _ n C _. left.
    assert (L : forall fs, field_values n fs = field_values n ((s_Content_Length,dec 3) :: fs)).
    { intros fs. rewrite fv_cons. destruct (bytes_eqb _ _) eqn:E; [|reflexivity].
      apply bytes_eqb_eq in E. subst n. contradiction. }
    case o; [intros v|]; apply L.
Qed.

Theorem retrieval_reply q cl r w k :
  policy q = None -> can_upgrade q = false ->
  (req_method q = s_GET \/ req_method q = s_HEAD) ->
  reply q cl = (r,w,k) ->
  MethodSem ordinary_app Should tt q tt (on o r) /\
  rsp_body r = (if bytes_eqb (req_method q) s_HEAD then [] else ref_data).
Proof.
  intros P U M. unfold reply,echo_body. rewrite P,U.
  destruct M as [M|M]; rewrite M.
  - change (bytes_eqb s_GET s_CONNECT) with false.
    change (bytes_eqb s_GET s_HEAD) with false.
    change (bytes_eqb s_GET s_GET) with true.
    destruct (bytes_eqb (req_target q) _ && _); intros [= <- <- <-]; split; try same.
    + exact (get_method q cl true M).
    + exact (get_method q cl false M).
  - intros [= <- <- <-]. split; [now apply head_method|same].
Qed.

Definition method_refusal m := if is_standard_method m then Disallowed else NotImplemented.

Lemma refusal_fields q cl p : p = Disallowed \/ p = NotImplemented ->
  ErrorFields Should (facts_of ordinary_app tt q)
    (on o (problem_reply (req_method q) cl p)).
Proof.
  case o; [intros d|]; intros [->| ->].
  - split.
    + intros n [E|[E|[E|[E|[E|[E|[]]]]]]]; try no.
      injection E as <-. destruct cl; no.
    + split; [no|]. split.
      * intros _. split; [destruct cl; no|]. intros m. destruct cl; same.
      * split; [no|]. split; [no|intros _; no].
  - split.
    + intros n [E|[E|[E|[E|[E|[E|[]]]]]]]; no.
    + split; [no|]. split; [no|]. split; [no|].
      split; [no|intros _; no].
  - split.
    + intros n [E|[E|[E|[E|[E|[E|[]]]]]]]; try no.
      injection E as <-. destruct cl; no.
    + split; [no|]. split.
      * intros _. split; [destruct cl; no|]. intros m. destruct cl; same.
      * split; [no|]. split; [no|intros _; no].
  - split.
    + intros n [E|[E|[E|[E|[E|[E|[]]]]]]]; no.
    + split; [no|]. split; [no|]. split; [no|].
      split; [no|intros _; no].
Qed.

Lemma unsupported_not_allowed q : supported (req_method q) = false ->
  ~ In (req_method q) allowed_methods.
Proof.
  intros U [E|[E|[E|[]]]]; rewrite <- E in U; no.
Qed.

Lemma refusal_error q cl : supported (req_method q) = false ->
  ErrorOk Should (facts_of ordinary_app tt q) q
    (on o (problem_reply (req_method q) cl (method_refusal (req_method q)))).
Proof.
  intros U. split.
  - rewrite on_status. unfold method_refusal. destruct (is_standard_method _); change (400 <= 405 < 600) || change (400 <= 501 < 600); lia.
  - split.
    + rewrite on_status. unfold method_refusal. destruct (is_standard_method _) eqn:I.
      * split; [exact I|exact (unsupported_not_allowed q U)].
      * left. exact I.
    + split; [apply refusal_fields; unfold method_refusal; destruct (is_standard_method _); auto|]. intros _ H. unfold method_refusal,problem_reply,no_body.
      destruct (bytes_eqb (req_method q) s_HEAD) eqn:M.
      * exfalso. apply H. now apply bytes_eqb_eq.
      * destruct (is_standard_method _); no.
Qed.

Lemma refusal_framed m cl p : p = Disallowed \/ p = NotImplemented ->
  Framed m (on o (problem_reply m cl p)).
Proof.
  intros D. constructor; rewrite ?on_status, ?on_body; unfold problem_reply,no_body.
  - unfold bodiless,tunnel,no_body.
    destruct D as [->| ->]; destruct (bytes_eqb m s_HEAD), (bytes_eqb m s_CONNECT);
      intros [E|E]; first [same|no].
  - unfold no_cl,tunnel. destruct D as [->| ->]; destruct (bytes_eqb m s_CONNECT); no.
  - unfold bodiless,tunnel,no_body.
    destruct D as [->| ->]; destruct (bytes_eqb m s_HEAD), (bytes_eqb m s_CONNECT);
      intros E; try no; right; destruct cl; same.
Qed.

Theorem refusal_method q cl : supported (req_method q) = false ->
  MethodSem ordinary_app Should tt q tt
    (on o (problem_reply (req_method q) cl (method_refusal (req_method q)))).
Proof.
  intros U. exists tt. split; [|exact I].
  unfold Effect. destruct (is_m s_HEAD_c q) eqn:H.
  { apply is_m_eq in H. rewrite H in U. no. }
  split.
  - apply A_error with (pr:=NotStarted).
    + now apply refusal_error.
    + unfold method_refusal. destruct (is_standard_method _); no.
    + apply same_refl.
    + same.
    + contradiction.
    + no.
  - split; [apply refusal_framed; unfold method_refusal; destruct (is_standard_method _); auto|]. split; [split; same|].
    exists Dispatched. apply ordinary_stage; unfold method_refusal; intros E; rewrite E; same.
Qed.

Theorem refused_reply q cl u i r w k :
  destination q = VServe u i -> supported (req_method q) = false ->
  reply q cl = (r,w,k) ->
  rsp_status r = (if is_standard_method (req_method q) then 405 else 501) /\
  ErrorOk Should (facts_of ordinary_app tt q) q (on o r) /\
  MethodSem ordinary_app Should tt q tt (on o r).
Proof.
  intros D U. unfold reply,policy. rewrite D,U. intros [= <- <- <-].
  split; [destruct (is_standard_method _); same|].
  split; [exact (refusal_error q cl U)|exact (refusal_method q cl U)].
Qed.

(** 501 can also mean a transfer coding the application cannot handle.
    In this case it is a fact about the message, not its method. *)
Lemma coding_error q cl : coding_ok (req_fields q) = false ->
  ErrorOk Should (facts_of ordinary_app tt q) q
    (on o (problem_reply (req_method q) cl NotImplemented)).
Proof.
  intros C. split; [rewrite on_status; change (400 <= 501 < 600); lia|].
  split; [rewrite on_status; right; left; left; split; [same|exact C]|].
  split; [apply refusal_fields; auto|]. intros _ N.
  unfold problem_reply,no_body. destruct (bytes_eqb (req_method q) s_HEAD) eqn:M.
  - exfalso. apply N. now apply bytes_eqb_eq.
  - no.
Qed.

Lemma coding_core q cl : In (req_method q) allowed_methods -> coding_ok (req_fields q) = false ->
  Core ordinary_app Should tt q tt (on o (problem_reply (req_method q) cl NotImplemented)).
Proof.
  intros A C. split.
  - apply A_error with (pr:=NotStarted); [now apply coding_error|no|apply same_refl|same|contradiction|no].
  - split; [apply refusal_framed; auto|]. split; [split; same|].
    exists Dispatched. apply served_stage, served_ordinary, A.
Qed.

Lemma coding_method q cl : In (req_method q) allowed_methods -> coding_ok (req_fields q) = false ->
  MethodSem ordinary_app Should tt q tt (on o (problem_reply (req_method q) cl NotImplemented)).
Proof.
  intros A C. exists tt. split; [|exact I]. unfold Effect.
  destruct (is_m s_HEAD_c q) eqn:M; [|now apply coding_core].
  exists (on o (problem_reply (req_method (as_get q)) cl NotImplemented)).
  split; [apply coding_core; [now left|exact C]|].
  apply is_m_eq in M. rewrite M. split; [same|].
  split; [apply refusal_framed; auto|]. split; [right; destruct cl; same|].
  split; [same|intros; left; same].
Qed.

Theorem coding_reply q cl u i r w k :
  In (req_method q) allowed_methods -> coding_ok (req_fields q) = false ->
  destination q = VServe u i -> reply q cl = (r,w,k) ->
  rsp_status r = 501 /\ ErrorOk Should (facts_of ordinary_app tt q) q (on o r) /\
  MethodSem ordinary_app Should tt q tt (on o r).
Proof.
  intros A C D.
  assert (P : policy q = Some NotImplemented).
  { unfold policy,connect_payload. rewrite D,C.
    destruct A as [<-|[<-|[<-|[]]]]; same. }
  unfold reply. rewrite P. intros [= <- <- <-].
  split; [same|]. split; [now apply coding_error|now apply coding_method].
Qed.

(** POST echoes the supplied bytes or the local representation on an
    empty input. It does not create or change resources. *)
Lemma post_method q cl (chunk : bool) b : req_method q = s_POST_h ->
  MethodSem ordinary_app Should tt q tt
    (on o (if chunk then chunk_message cl b else echo cl b)).
Proof.
  intros M.
  assert (S : Served ordinary_app tt q).
  { apply served_ordinary. rewrite M. right; right; now left. }
  exists tt. split; [|exact I]. unfold Effect,is_m. rewrite M.
  change (bytes_eqb s_POST_h s_HEAD_c) with false.
  split.
  - apply A_act with (created:=[]).
    + now left.
    + exact S.
    + split; [exact M|same].
    + left. destruct chunk; split; try same; intros [E|[E|[E|[E|[]]]]]; no.
    + intros _ _ N. contradiction.
  - split.
    + rewrite M. destruct chunk; constructor; try (intros [E|E]; no); try no.
      * intros _. left. destruct cl; same.
      * intros _. right. apply dec_cl_ok. destruct cl; same.
    + split; [split; same|]. exists Dispatched. now apply served_stage.
Qed.

Theorem post_reply q cl r w k :
  policy q = None -> can_upgrade q = false -> req_method q = s_POST_h ->
  reply q cl = (r,w,k) ->
  MethodSem ordinary_app Should tt q tt (on o r) /\ rsp_body r = echo_body q.
Proof.
  intros P U M. unfold reply. rewrite P,U,M.
  change (bytes_eqb s_POST_h s_CONNECT) with false.
  change (bytes_eqb s_POST_h s_HEAD) with false.
  destruct (bytes_eqb (req_target q) _ && _); intros [= <- <- <-]; split; try same.
  - exact (post_method q cl true (echo_body q) M).
  - exact (post_method q cl false (echo_body q) M).
Qed.

End Dated.
