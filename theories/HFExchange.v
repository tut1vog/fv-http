(** * HF-I-B, methods and status codes joined to HF-I-A (HF20)

    In HF-I-A the answer to the bare request ([x_base]) and its status
    before the content is processed ([x_pre]) were free.  Here they come
    from the method: [method_ctx] builds the context of an origin server
    from the application, its state and the request.

    [Exchange lv s q s' r]: in the state [s], RFC 9110 §9 and §13-§15 let
    the server answer [q] with [r] and be left in [s'].  A method that a
    condition stopped has no effect; what remains is the side effect
    nobody asked for. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer Conditional Range Cache CacheMore Origin Server
  HFContext HFConditional HFProcessing HFStatus HFMethod.
Import ListNotations.

(** The request without its conditions and Range. *)
Definition bare_names : list bytes := s_range :: cond_names.
Definition bare (q : request) : request :=
  mkRequest (req_method q) (req_target q) (req_version q)
    (filter (fun f => negb (mem (lower (fst f)) bare_names)) (req_fields q)) (req_body q) (req_trailers q).

Lemma bare_drops n q : In n bare_names -> field_values n (req_fields (bare q)) = [].
Proof.
  intros H. cbn [bare req_fields]. unfold field_values. induction (req_fields q) as [|f l IH]; [reflexivity|].
  cbn [filter]. destruct (mem (lower (fst f)) bare_names) eqn:E; cbn [negb]; [exact IH|]. cbn [filter].
  destruct (bytes_eqb (lower (fst f)) n) eqn:F; [|exact IH]. apply bytes_eqb_eq in F. rewrite F in E.
  apply mem_In in H. congruence.
Qed.

Lemma bare_keeps n q : ~ In n bare_names -> field_values n (req_fields (bare q)) = field_values n (req_fields q).
Proof.
  intros H. cbn [bare req_fields]. unfold field_values. induction (req_fields q) as [|f l IH]; [reflexivity|].
  cbn [filter]. destruct (bytes_eqb (lower (fst f)) n) eqn:F.
  - apply bytes_eqb_eq in F. destruct (mem (lower (fst f)) bare_names) eqn:E.
    + apply mem_In in E. rewrite F in E. destruct (H E).
    + cbn [negb filter]. rewrite F. replace (bytes_eqb n n) with true by (symmetry; apply bytes_eqb_eq; reflexivity).
      cbn [map]. rewrite IH. reflexivity.
  - destruct (mem (lower (fst f)) bare_names); cbn [negb filter]; [exact IH|]. rewrite F. exact IH.
Qed.

(** What the conditions look at, read off the current representation;
    [strong]: its Last-Modified is a strong validator (§8.8.2.2). *)
Definition rep_of_repr (year : nat) (strong : bool) (p : option repr) : rep :=
  match p with
  | None => mkRep false None None false
  | Some p =>
      mkRep true
        (match field_values s_etag (p_fields p) with
         | [v] => match read_etag v with Some (t, []) => Some t | _ => None end
         | _ => None
         end)
        (date_field year s_last_modified (p_fields p)) strong
  end.

(** What the server knows beyond the application, all of it named in
    HF-I-A. *)
Record local := mkLocal {
  l_year : nat; l_strong : bool; l_selects : bytes -> bool;
  l_pre : nat;                         (* the status the request would get, as far as its head tells *)
  l_applied : bool; l_range : bool; l_bytes : bool; l_other : bytes -> bytes -> ounit;
  l_small : list (nat * nat) -> bool; l_gap : nat
}.

Section Exchange.
Context {St : Type} (A : app St) (L : local).

(** An answer to the bare request; if its head already decided against a
    success ([l_pre]), the answer has that status (§13.2.1). *)
Definition base_of (lv : level) (s : St) (q : request) (r : resp) : Prop :=
  (exists s1, Effect A lv s (bare q) s1 r) /\ one_ctype r /\
  (is_2xx (l_pre L) || (l_pre L =? 412) = false -> status r = l_pre L).

Definition method_ctx (lv : level) (s : St) (q : request) : ctx :=
  let p := a_cur A s (a_target A (bare q)) in
  mkCtx ROrigin (l_year L) (rep_of_repr (l_year L) (l_strong L) p) (l_selects L) (l_pre L)
    (base_of lv s q) (match p with Some p => p_data p | None => [] end)
    (l_applied L) (l_range L) (l_bytes L) (l_other L) (l_small L) (l_gap L) (a_target A q) [].

(** [l_pre] is the status of an answer there is, when it is an early one. *)
Definition PreOk (lv : level) (s : St) (q : request) : Prop :=
  is_2xx (l_pre L) || (l_pre L =? 412) = false ->
  exists s1 r, Effect A lv s (bare q) s1 r /\ one_ctype r /\ status r = l_pre L.

(** The well-formedness HF-I-A asks for is now a consequence. *)
Theorem method_ctx_wf lv s q : AppOk A -> PreOk lv s q -> wf (method_ctx lv s q) q.
Proof.
  intros K P. constructor; cbn.
  - intros _. destruct (is_2xx (l_pre L) || (l_pre L =? 412)) eqn:E.
    + destruct (effect_nonempty A s (bare q) K) as (s1 & r & CT & _ & H). exists r. split; [|split].
      * exists s1. apply (effect_obeys A Should); [destruct lv; exact I|exact H].
      * unfold one_ctype. unfold values in CT. rewrite CT. cbn. lia.
      * congruence.
    + destruct (P E) as (s1 & r & H & CT & X). exists r. split; [eauto|]. auto.
  - intros E r (_ & _ & X). exact (X E).
  - intros r ((s1 & H) & _) M E. destruct (get_200 A lv s (bare q) s1 r M H E) as (p & C & D & _). rewrite C. exact D.
  - intros st [].
Qed.

(** ** The answer to an invalid Range

    §14.2 lets the server reject it and names no status ([OReject]).  An
    invalid field value is a client error, so the 400 of §15.5.1 always
    fits; another 4xx needs its own situation.  416 is not one: §15.5.17
    keeps it for ranges that could be read. *)
Definition reject_facts (s : St) (q : request) : facts :=
  let f := facts_of A s q in
  mkFacts (f_kind f) (f_implemented f) (f_allow f) (fun c => f_sit f c \/ c = SBadRequest) (f_temporary f) (f_preferred f).
Definition RejectOk (lv : level) (s : St) (q : request) (r : resp) : Prop :=
  ErrorOk lv (reject_facts s q) q r /\ is_4xx (status r) = true /\ status r <> 416 /\ Framed (req_method q) r.

(** ** One request, one final answer *)
Inductive Exchange (lv : level) (s : St) (q : request) : St -> resp -> Prop :=
| E_method s' r : Processing lv (method_ctx lv s q) q (OPerform r) -> MethodSem A lv s (bare q) s' r ->
    Exchange lv s q s' r
| E_kept o s' r : Processing lv (method_ctx lv s q) q o -> o = ONotModified r \/ o = OFailed r \/ o = OAlready r ->
    a_side A q s s' -> Exchange lv s q s' r
| E_range o s' r : Processing lv (method_ctx lv s q) q o -> o = OPartial r \/ o = OUnsat r ->
    a_side A q s s' -> Exchange lv s q s' r
| E_reject s' r : Processing lv (method_ctx lv s q) q OReject -> RejectOk lv s q r ->
    a_side A q s s' -> Exchange lv s q s' r.

(** ** Every final answer is framed (§6.4.1, §8.6)

    Whatever the route, performed, stopped by a condition, partial, or
    rejected, the content and Content-Length of the answer are those the
    status and the method of the request itself permit. *)
Theorem exchange_framed : forall lv s q s' r, Exchange lv s q s' r -> Framed (req_method q) r.
Proof.
  intros lv s q s' r H. inversion H; subst.
  - match goal with X : MethodSem _ _ _ _ _ _ |- _ => destruct X as (s1 & E & _) end.
    exact (effect_framed _ _ _ _ _ _ E).
  - match goal with X : _ \/ _ |- _ => destruct X as [->|[->| ->]] end;
      match goal with X : Processing _ _ _ _ |- _ => inversion X; subst; assumption end.
  - match goal with X : _ \/ _ |- _ => destruct X as [->| ->] end;
      match goal with X : Processing _ _ _ _ |- _ => inversion X; subst; assumption end.
  - match goal with X : RejectOk _ _ _ _ |- _ => apply X end.
Qed.

(** In particular no content after HEAD, or with 204, 205 and 304,
    whichever route led there: a HEAD stopped by If-Match gets a 412
    without its explanation. *)
Corollary exchange_no_content lv s q s' r : Exchange lv s q s' r ->
  req_method q = s_HEAD_c \/ In (status r) [204; 205; 304] -> rbody r = [].
Proof.
  intros H D. apply (fr_empty _ _ (exchange_framed _ _ _ _ _ H)). destruct D as [M|I].
  - left. rewrite M. unfold bodiless, no_body. cbn. rewrite ?orb_true_r. reflexivity.
  - cbn in I. destruct I as [E|[E|[E|[]]]]; rewrite <- E; [left|right; reflexivity|left];
      unfold bodiless, no_body; cbn; rewrite ?orb_true_r; reflexivity.
Qed.

(** What the status codes ask to be sent is there, on every route. *)
Theorem exchange_required lv s q s' r : Exchange lv s q s' r -> Required r.
Proof.
  assert (P : forall t, existsb (fun p => fst p =? status t) required_table = false -> Required t).
  { intros t E n I. exfalso. rewrite <- not_true_iff_false in E. apply E. apply existsb_exists.
    exists (status t, n). split; [exact I|apply Nat.eqb_refl]. }
  intros H. inversion H; subst.
  - match goal with X : MethodSem _ _ _ _ _ _ |- _ => destruct X as (s1 & E & _) end.
    exact (effect_required _ _ _ _ _ _ E).
  - match goal with X : _ \/ _ |- _ => destruct X as [->|[->| ->]] end;
      match goal with X : Processing _ _ _ _ |- _ => inversion X; subst end.
    + match goal with X : Gen304 _ _ _ _ _ |- _ => destruct X as (E & _) end. apply P. rewrite E. reflexivity.
    + apply P. match goal with X : status r = 412 |- _ => rewrite X end. reflexivity.
    + match goal with X : is_2xx _ = true |- _ => apply not_2xx in X end.
      intros n I. unfold required_table in I. cbn [In] in I.
      repeat (destruct I as [I|I]; [apply (f_equal fst) in I; cbn [fst] in I; lia|]). destruct I.
  - match goal with X : _ \/ _ |- _ => destruct X as [->| ->] end;
      match goal with X : Processing _ _ _ _ |- _ => inversion X; subst end.
    + match goal with X : Gen206 _ _ _ _ _ _ _ _ |- _ => destruct X as (E & _) end. apply P. rewrite E. reflexivity.
    + match goal with X : Gen416 _ _ _ _ |- _ => destruct X as (E & _) end. apply P. rewrite E. reflexivity.
  - match goal with X : RejectOk _ _ _ _ |- _ => destruct X as ((_ & _ & (X' & _) & _) & _); exact X' end.
Qed.

(** A code that says the request was not applied leaves side effects
    only, on every route ([not_applied]). *)
Theorem exchange_not_applied lv s q s' r : Exchange lv s q s' r -> In (status r) not_applied ->
  exists s1 k, Same A s s1 /\ a_side A k s1 s'.
Proof.
  intros H I. inversion H; subst; try (exists s, q; split; [apply same_refl|assumption]).
  match goal with X : MethodSem _ _ _ _ _ _ |- _ => destruct X as (s1 & E & S1) end.
  exists s1, (bare q). split; [exact (not_applied_same _ _ _ _ _ _ E I)|exact S1].
Qed.

(** Whatever HF-I-A allows can be carried out. *)
Theorem processing_realized lv s q o : (forall k a, exists b, a_side A k a b) ->
  Processing lv (method_ctx lv s q) q o -> exists s' r, Exchange lv s q s' r /\
    (o = OPerform r \/ o = ONotModified r \/ o = OFailed r \/ o = OAlready r \/ o = OPartial r \/ o = OUnsat r \/ o = OReject).
Proof.
  intros T H. destruct (T q s) as (s2 & S2).
  destruct o as [r|r|r|r|r|r| |q'].
  - assert (B : base_of lv s q r) by (inversion H; assumption). destruct B as ((s1 & E) & _).
    destruct (T (bare q) s1) as (s' & S'). exists s', r. split; [|auto]. apply E_method; [exact H|]. exists s1. auto.
  - exists s2, r. split; [|auto]. eapply E_kept; eauto.
  - exists s2, r. split; [|auto]. eapply E_kept; eauto.
  - exists s2, r. split; [|auto 6]. eapply E_kept; eauto.
  - exists s2, r. split; [|auto 7]. eapply E_range; eauto.
  - exists s2, r. split; [|auto 8]. eapply E_range; eauto.
  - exists s2, (mkResp 400 [] note). split; [|auto 9]. apply E_reject; [exact H| |exact S2].
    destruct (reject_only_invalid _ _ _ H) as (_ & (M & _) & _).
    split; [|split; [reflexivity|split; [discriminate|]]].
    + split; [cbn; lia|]. split; [right; reflexivity|]. split; [|intros _ _; discriminate].
      apply plain_fields; [reflexivity|discriminate].
    + apply framed_bare; [reflexivity|reflexivity|]. rewrite M. intros [B|B]; discriminate B.
  - exfalso. inversion H; subst; [discriminate|]. match goal with X : _ \/ _ |- _ => destruct X; discriminate end.
Qed.

(** An application that can act and a server that can log always have an
    answer that obeys every SHOULD. *)
Theorem exchange_nonempty s q : AppOk A -> PreOk Should s q -> (forall k a, exists b, a_side A k a b) ->
  exists s' r, Exchange Should s q s' r.
Proof.
  intros K P T. destruct (processing_nonempty (method_ctx Should s q) q (method_ctx_wf _ _ _ K P)) as (o & O & _).
  { intros r (_ & X & _). exact X. }
  destruct (processing_realized Should s q o T O) as (s' & r & E & _). eauto.
Qed.

(** ** Conditions protect the state

    A request whose If-Match does not hold leaves only side effects: no
    update is lost (§13.1.1). *)
Theorem if_match_protects lv s q s' r : let x := method_ctx lv s q in
  Admit x q -> present s_if_match q -> ~ IM_true x q -> Exchange lv s q s' r -> a_side A q s s'.
Proof.
  cbv zeta. intros D P N H. inversion H; subst; try assumption.
  match goal with X : Processing _ _ _ (OPerform _) |- _ =>
    destruct (im_false_not_performed _ _ _ _ D eq_refl P N X) as [(y & Y)|(y & Y)]; discriminate Y end.
Qed.

(** If-None-Match on a method other than GET and HEAD, "*" on a PUT for
    one, protects what is there (§13.1.2). *)
Theorem if_none_match_protects lv s q s' r : let x := method_ctx lv s q in
  Admit x q -> ~ present s_if_match q -> ~ present s_if_unmodified_since q ->
  present s_if_none_match q -> INM_false x q -> get_or_head (req_method q) = false ->
  Exchange lv s q s' r -> status r = 412 /\ a_side A q s s'.
Proof.
  cbv zeta. intros D N1 N2 P F G H.
  assert (N2' : forall d lm, ~ IUS_applies (method_ctx lv s q) q d lm).
  { intros d lm ((v & E & _) & _). apply N2. unfold present. rewrite E. discriminate. }
  assert (K3 : forall v, Prec lv (method_ctx lv s q) q S3 v -> v = VFail false).
  { intros v X. inversion X; subst; try contradiction; try congruence. discriminate. }
  assert (K : forall v, Prec lv (method_ctx lv s q) q S1 v -> v = VFail false).
  { intros v X. inversion X; subst; try contradiction.
    match goal with Y : Prec _ _ _ S2 _ |- _ => inversion Y; subst; auto end; exfalso; eapply N2'; eauto. }
  inversion H; subst.
  - match goal with X : Processing _ _ _ _ |- _ => inversion X; subst; [contradiction|] end.
    match goal with X : Prec _ _ _ S1 _ |- _ => apply K in X; discriminate X end.
  - split; [|assumption]. match goal with X : _ \/ _ |- _ => destruct X as [->|[->| ->]] end;
      match goal with X : Processing _ _ _ _ |- _ => inversion X; subst end; try assumption;
      match goal with X : Prec _ _ _ S1 _ |- _ => apply K in X; discriminate X end.
  - exfalso. match goal with X : _ \/ _ |- _ => destruct X as [->| ->] end;
      match goal with X : Processing _ _ _ _ |- _ => inversion X; subst end;
      match goal with X : Prec _ _ _ S1 _ |- _ => apply K in X; discriminate X end.
  - exfalso. match goal with X : Processing _ _ _ _ |- _ => inversion X; subst end.
    match goal with X : Prec _ _ _ S1 _ |- _ => apply K in X; discriminate X end.
Qed.

(** ** An early redirect or error is the answer, conditions or not *)
Theorem early_exchange lv s q s' r : AppOk A -> PreOk lv s q -> pre_ok (method_ctx lv s q) = false ->
  Exchange lv s q s' r -> status r = l_pre L /\ MethodSem A lv s (bare q) s' r.
Proof.
  intros K P E H. pose proof (method_ctx_wf lv s q K P) as W. inversion H; subst;
    match goal with X : Processing _ _ _ _ |- _ =>
      destruct (early_answer_wins _ _ _ _ W eq_refl E X) as (y & Y & _ & Z) end;
    try (match goal with X : _ \/ _ |- _ => decompose [or] X; congruence end).
  - injection Y as <-. split; [exact Z|assumption].
  - discriminate Y.
Qed.

(** ** A safe request changes no resource by itself *)
Theorem safe_exchange lv s q s' r : is_safe (req_method q) = true -> Exchange lv s q s' r ->
  exists s1 k, Same A s s1 /\ a_side A k s1 s'.
Proof.
  intros Z H. inversion H; subst; try (exists s, q; split; [apply same_refl|assumption]).
  match goal with X : MethodSem _ _ _ _ _ _ |- _ => destruct X as (s1 & E & S1) end.
  exists s1, (bare q). split; [exact (safe_effect A lv s (bare q) s1 r Z E)|exact S1].
Qed.
End Exchange.
