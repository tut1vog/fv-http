(** SK06. Conditional bridge at the client read boundary. No assumptions
    about a handler, cache or service contract occur in Answers. *)
From Stdlib Require Import List.
From FvHttp Require Import Server Response HFAssoc SKService.
Import ListNotations.

Theorem hf_slots p ro e a b x i j r s n :
  Answers ro e 0 [a;b] x [(i,r);(j,s)] n ->
  rsp_status r = 200 ->
  map fst [(i,r);(j,s)] = map fst (U p) /\ j = fst (generation p).
Proof.
  intros H R.
  pose proof (proj1 (owner_spec _ _ _ _ _ _ 0 i r H eq_refl)) as I.
  pose proof (proj1 (owner_spec _ _ _ _ _ _ 1 j s H eq_refl)) as J.
  change (i = 0) in I.
  assert (F : is_final a r = true).
  { unfold is_final, interim_up. rewrite R. destruct (offers_upgrade a); reflexivity. }
  change (j = if is_final a r then 1 else 0) in J.
  rewrite F in J. rewrite associated, delivery_slot, I, J. split; reflexivity.
Qed.
