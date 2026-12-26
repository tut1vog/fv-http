(** RFC 9111 §4.4. One cache that actually received the response. The
    event here is only invalidation caused by this method/status pair.
    Expiry, independent eviction and other cache events are separate. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Conditional Cache Origin HFContext
  HFStatus HFMethod HFUri HFOrigin.
Import ListNotations.

Definition registry := bytes -> option props.
Definition fires (reg : registry) m st :=
  negb (c_safe (classify reg m)) && (200 <=? st) && (st <? 400).

Theorem non_error reg m st :
  fires reg m st = true <-> c_safe (classify reg m) = false /\ 200 <= st < 400.
Proof.
  unfold fires. rewrite !andb_true_iff, negb_true_iff, Nat.leb_le, Nat.ltb_lt.
  tauto.
Qed.

Theorem standard_trigger reg m st :
  is_standard_method m = true -> fires reg m st = invalidates m st.
Proof.
  intros M. unfold fires, classify, invalidates. rewrite M.
  cbn [standard_props c_safe]. unfold is_safe. rewrite negb_involutive. reflexivity.
Qed.

Theorem unknown_unsafe reg m st :
  is_standard_method m = false -> reg m = None ->
  200 <= st < 400 -> fires reg m st = true.
Proof.
  intros M R L. apply non_error. unfold classify. rewrite M, R. auto.
Qed.

Theorem safe_extension reg m st pr :
  is_standard_method m = false -> reg m = Some pr -> c_safe pr = true ->
  fires reg m st = false.
Proof.
  intros M R S. unfold fires, classify. rewrite M, R, S. reflexivity.
Qed.

(** The optional choices may come from Location, Content-Location or
    independently discovered targets. A supplied identifier is the
    normalized, fragment-free URI, including its query. *)
Definition suggested (base : uref) fs (i : ident) :=
  exists v, In v (field_values s_location fs ++ field_values s_content_location fs) /\
    ident_of (HFUri.resolve base (parse_ref v)) = Some i.

Definition chosen reg m st (t : ident) (others : list ident) i :=
  fires reg m st = true /\
  (i = t \/ (In i others /\ i_origin i = i_origin t)).

Theorem always_target reg m st t others :
  fires reg m st = true -> chosen reg m st t others t.
Proof. intros F. split; [exact F|left; reflexivity]. Qed.

Theorem never_cross_origin reg m st t others i :
  i_origin i <> i_origin t -> ~ chosen reg m st t others i.
Proof. intros D [_ [->|[_ E]]]; congruence. Qed.

Theorem optional_target reg m st t i :
  fires reg m st = true -> i <> t -> i_origin i = i_origin t ->
  chosen reg m st t [i] i /\ ~ chosen reg m st t [] i.
Proof. unfold chosen. cbn [In]. intuition. Qed.

Theorem suggested_not_mandatory reg m st t i base fs :
  suggested base fs i -> i <> t -> ~ chosen reg m st t [] i.
Proof. unfold chosen. cbn [In]. intuition. Qed.

(** Distinguish each variant. Use the same URI identity for all methods,
    Vary selections and secondary keys. A cache can remove or mark each
    match. No fresh or unmarked match may survive this operation. *)
Record slot := Slot {
  identity : ident;
  value : stored;
  invalid : bool
}.

Definition coherent s := ident_of (parse_ref (s_uri (value s))) = Some (identity s).
Definition mark s := Slot (identity s) (value s) true.

Inductive invalidate (pick : ident -> Prop) : list slot -> list slot -> Prop :=
| empty_cache : invalidate pick [] []
| unaffected s xs ys :
    ~ pick (identity s) -> invalidate pick xs ys ->
    invalidate pick (s :: xs) (s :: ys)
| remove_match s xs ys :
    pick (identity s) -> invalidate pick xs ys ->
    invalidate pick (s :: xs) ys
| mark_match s xs ys :
    pick (identity s) -> invalidate pick xs ys ->
    invalidate pick (s :: xs) (mark s :: ys).

Definition event reg m st t others := invalidate (chosen reg m st t others).

Theorem surviving pick xs ys s :
  invalidate pick xs ys -> In s ys ->
  (In s xs /\ ~ pick (identity s)) \/
  exists x, In x xs /\ pick (identity x) /\ s = mark x.
Proof.
  intros H. induction H; cbn [In]; [tauto| | |].
  - intros [<-|I]; [auto|]. destruct (IHinvalidate I) as [[P Q]|[x [P Q]]].
    + left. auto.
    + right. exists x. auto.
  - intros I. destruct (IHinvalidate I) as [[P Q]|[x [P Q]]].
    + left. auto.
    + right. exists x. auto.
  - intros [<-|I]; [right; eexists; intuition eauto|].
    destruct (IHinvalidate I) as [[P Q]|[x [P Q]]].
    + left. auto.
    + right. exists x. auto.
Qed.

Theorem every_variant reg m st t others xs ys s :
  event reg m st t others xs ys -> fires reg m st = true ->
  In s ys -> identity s = t -> invalid s = true.
Proof.
  intros H F I E. destruct (surviving _ _ _ _ H I) as [[_ N]|[x [_ [_ ->]]]].
  - exfalso. apply N. rewrite E. exact (always_target _ _ _ _ _ F).
  - reflexivity.
Qed.

Theorem preserved pick xs ys s :
  invalidate pick xs ys -> ~ pick (identity s) -> In s xs -> In s ys.
Proof.
  intros H N. induction H; cbn [In]; intuition; subst; contradiction.
Qed.

Theorem other_origin_untouched reg m st t others xs ys s :
  event reg m st t others xs ys ->
  i_origin (identity s) <> i_origin t -> In s xs -> In s ys.
Proof.
  intros E O. eapply preserved; [exact E|]. apply never_cross_origin. exact O.
Qed.

Theorem no_trigger reg m st t others xs ys :
  fires reg m st = false -> event reg m st t others xs ys -> ys = xs.
Proof.
  intros F E. induction E as [|s xs ys N _ IH|s xs ys [T _] _ _|s xs ys [T _] _ _];
    congruence.
Qed.

Theorem coherent_after pick xs ys :
  invalidate pick xs ys -> Forall coherent xs -> Forall coherent ys.
Proof.
  intros E F. rewrite Forall_forall in *. intros s I.
  destruct (surviving _ _ _ _ E I) as [[X _]|[x [X [_ ->]]]].
  - apply F. exact X.
  - exact (F x X).
Qed.

(** A validation certificate must refer to the current marked copy and
    to a successful validation since its most recent invalidation. It
    gates serving even if the ordinary freshness test would serve. *)
Definition sendable (validated : slot -> Prop) (s : slot) :=
  invalid s = false \/ validated s.
Definition reusable validated c now u m q s :=
  sendable validated s /\ reuse c now u m q (value s) = CServe.

Theorem must_revalidate reg m st t others xs ys s valid :
  event reg m st t others xs ys -> In s ys ->
  chosen reg m st t others (identity s) ->
  sendable valid s -> valid s.
Proof.
  intros E I P. destruct (surviving _ _ _ _ E I) as [[_ N]|[x [_ [_ ->]]]].
  - contradiction.
  - unfold sendable. cbn [mark invalid]. intuition discriminate.
Qed.

Theorem no_stale_bypass reg m st t others xs ys s c now u method q :
  event reg m st t others xs ys -> fires reg m st = true ->
  In s ys -> identity s = t ->
  ~ reusable (fun _ => False) c now u method q s.
Proof.
  intros E F I T [S _]. eapply must_revalidate; [exact E|exact I| |exact S].
  rewrite T. exact (always_target _ _ _ _ _ F).
Qed.
