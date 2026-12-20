(** * PS-III-A (PS46): the generic composition notions of [PSCompose]
      on the existing HTTP/1.1 single-hop theorems

    Protocol Security branch, phase PS-III-A ([docs/ps-v5.md]).  No new
    protocol behaviour: every statement here restates an existing
    theorem in the vocabulary of [PSCompose].

    - [integ_iff_nosmuggle]: [Refine.NoSmuggle F be] is exactly
      [PSCompose.Integ] on the class [F] with the relation "is the view
      of", at every fuel.  [integ_of_compose]: [Refine.compose] in that form.
    - [host_integ_spec], [host_integ_ngx]: [TwoHop.pair_hosts] is
      [Integ] on [qw_ok_ctl] with the relation "same Host" (up to [sq]
      for the spec reader).
    - [validation_each_safe_integ]: [TwoHop.validation_each_safe] follows
      from [host_integ_spec], [host_integ_ngx] and
      [PSCompose.integ_policy]; the [Keeps] condition holds because the
      policy is a function of the Host value the relation preserves.
      [host_policy_scope]: any policy the Host relation carries is kept;
      for arbitrary hops [Keeps] is also necessary
      ([PSCompose.keeps_iff_all_hops]).  A policy on other fields is not
      covered by [validation_each_safe]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun ReqFwd ReqFwdDev.
From FvHttp Require Refine TwoHop PSCompose.
Import ListNotations.

(** ** [Refine.NoSmuggle] is [Integ] *)

Lemma forall2_view {A B} (f : B -> A) (l : list B) : Forall2 (fun o w => o = f w) (map f l) l.
Proof. induction l; constructor; auto. Qed.

Lemma forall2_view_inv {A B} (f : B -> A) os (l : list B) : Forall2 (fun o w => o = f w) os l -> os = map f l.
Proof. induction 1; subst; cbn; f_equal; auto. Qed.

Theorem integ_iff_nosmuggle (F : qwrite -> Prop) be :
  Refine.NoSmuggle F be <->
  forall fuel, PSCompose.Integ F (fun o w => o = qw_view w) (Refine.observed be fuel).
Proof.
  split.
  - intros H fuel ws Hw. destruct (H fuel ws Hw) as (k & Hk & E).
    unfold Refine.forwarded in *. rewrite length_map in Hk.
    exists k. split; [exact Hk|]. rewrite E, firstn_map. apply forall2_view.
  - intros H fuel ws Hw. destruct (H fuel ws Hw) as (k & Hk & E).
    exists k. unfold Refine.forwarded. rewrite length_map, firstn_map.
    split; [exact Hk|]. exact (forall2_view_inv _ _ _ E).
Qed.

Theorem integ_of_compose (F W : qwrite -> Prop) be :
  (forall w, F w -> W w) -> Refine.gamma W be ->
  forall fuel, PSCompose.Integ F (fun o w => o = qw_view w) (Refine.observed be fuel).
Proof. intros S G. apply integ_iff_nosmuggle. exact (Refine.compose F W be S G). Qed.

(** ** [TwoHop.pair_hosts] is [Integ] with the relation "same Host" *)

Lemma map_eq_forall2 {A B C} (f : A -> C) (g : B -> C) l l' :
  map f l = map g l' -> Forall2 (fun a b => f a = g b) l l'.
Proof.
  revert l'. induction l as [|a l IH]; intros [|b l'] E; cbn in E; try discriminate; constructor.
  - injection E; auto.
  - apply IH. injection E; auto.
Qed.

Definition spec_hop q fuel : PSCompose.hop qwrite TwoHop.fview :=
  fun ws => TwoHop.fbe_stream (TwoHop.fbe_spec q) fuel (qstream ws).

Definition ngx_hop lim fuel : PSCompose.hop qwrite TwoHop.fview :=
  fun ws => TwoHop.fbe_stream (TwoHop.fbe_ngx lim) fuel (qstream ws).

Definition host_rel_spec (v : TwoHop.fview) (w : qwrite) : Prop := sq (TwoHop.v_host v) = TwoHop.w_host w.
Definition host_rel_ngx (v : TwoHop.fview) (w : qwrite) : Prop := TwoHop.v_host v = TwoHop.w_host w.

Theorem host_integ_spec q fuel : PSCompose.Integ qw_ok_ctl host_rel_spec (spec_hop q fuel).
Proof.
  intros ws H. destruct (TwoHop.pair_hosts q 0 fuel ws H) as [(k & Hk & E) _].
  exists k. split; [exact Hk|]. exact (map_eq_forall2 _ _ _ _ E).
Qed.

Theorem host_integ_ngx lim fuel : PSCompose.Integ qw_ok_ctl host_rel_ngx (ngx_hop lim fuel).
Proof.
  intros ws H. destruct (TwoHop.pair_hosts strict lim fuel ws H) as [_ (k & Hk & E)].
  exists k. split; [exact Hk|]. exact (map_eq_forall2 _ _ _ _ E).
Qed.

(** [TwoHop.validation_each_safe], recovered from [integ_policy]. *)
Theorem validation_each_safe_integ (valid : bytes -> bool) q lim fuel ws :
  Forall qw_ok_ctl ws -> Forall (fun w => valid (TwoHop.w_host w) = true) ws ->
  Forall (fun v => valid (sq (TwoHop.v_host v)) = true) (spec_hop q fuel ws) /\
  Forall (fun v => valid (TwoHop.v_host v) = true) (ngx_hop lim fuel ws).
Proof.
  intros H Hv. split.
  - refine (PSCompose.integ_policy _ _ _ _ _ _ _ (host_integ_spec q fuel) _ ws H Hv).
    intros v w E P. unfold host_rel_spec in E. rewrite E. exact P.
  - refine (PSCompose.integ_policy _ _ _ _ _ _ _ (host_integ_ngx lim fuel) _ ws H Hv).
    intros v w E P. unfold host_rel_ngx in E. rewrite E. exact P.
Qed.

(** The scope of the Host relation.  Sufficient: a policy that
    [host_rel_ngx] carries ([Keeps]) is kept by the nginx hop.  For
    arbitrary hops with [Integ] on the same relation, [Keeps] is also
    necessary ([PSCompose.keeps_iff_all_hops], under decidable equality
    on the message type; not instantiated here).  [validation_each_safe]
    is therefore about Host-only policies; a policy on other fields is
    not covered by it. *)
Theorem host_policy_scope (P : qwrite -> Prop) (P' : TwoHop.fview -> Prop) :
  PSCompose.Keeps P P' host_rel_ngx ->
  forall lim fuel, PSCompose.PolicyPres qw_ok_ctl P P' (ngx_hop lim fuel).
Proof. intros K lim fuel. exact (PSCompose.integ_policy _ _ _ _ _ _ _ (host_integ_ngx lim fuel) K). Qed.
