(** RFC 9110 §§8.8.2.1,13. One origin policy with a clock, a
    determinable modification time, and an admitted request. The time
    of message origination can differ from the request receipt clock.
    This policy compares the same validator it would send on a 200. *)
From Stdlib Require Import List Bool Arith.
From FvHttp Require Import Bytes Grammar Spec Cache CacheMore Conditional Origin HFContext HFConditional
  HFProcessing HFGenerate HFValidator.
From FvHttp Require HFConditionalInstant.
Import ListNotations.
Module I := HFConditionalInstant.

Definition selected org meta := Some (I.last_modified org meta).
Definition headers org meta := lm_stamp (Some org) false (Some meta).
Definition exchange now org meta lv x q fs o :=
  civil_ok org = true /\ civil_ok meta = true /\
  fs = headers org meta /\ I.processing now (selected org meta) lv x q o.

Theorem shared_value now org meta lv x q fs o :
  exchange now org meta lv x q fs o ->
  exists t, fs = [(s_last_modified, imf_render t)] /\ I.order t org <> Gt /\
    I.processing now (Some t) lv x q o /\
    r_lm (x_rep x) = Some (Nat.min (to_seconds meta) (to_seconds org)).
Proof.
  intros [O [M [-> H]]]. exists (I.last_modified org meta).
  split; [reflexivity|]. split; [apply I.no_future|]. split; [exact H|].
  destruct H as [[_ [_ [_ [_ E]]]] _]. rewrite E. unfold selected.
  cbn [option_map]. now rewrite I.last_modified_seconds.
Qed.

Theorem execute now org meta lv x q bnd b :
  civil_ok now = true -> civil_ok org = true -> civil_ok meta = true ->
  x_role x = ROrigin -> Admit x q ->
  r_lm (x_rep x) = Some (Nat.min (to_seconds meta) (to_seconds org)) ->
  x_base x b -> one_ctype b -> (lv = Should -> Chosen x q bnd b) ->
  exchange now org meta lv x q (headers org meta)
    (I.run now (selected org meta) x q bnd b).
Proof.
  intros N O M R A L B C G. split; [exact O|]. split; [exact M|].
  split; [reflexivity|]. apply I.run_sound; try assumption.
  split; [exact N|]. split; [exact R|]. split; [exact A|]. unfold selected. split.
  - intros t E. injection E as <-. now apply modified_valid.
  - cbn [option_map]. now rewrite I.last_modified_seconds.
Qed.

Example future_metadata :
  selected I.Leap.inserted I.Leap.midnight = Some I.Leap.inserted /\
  I.verdict_at I.Leap.inserted (selected I.Leap.inserted I.Leap.midnight)
    (I.Leap.origin I.Leap.inserted) I.Leap.get = VNotModified.
Proof. split; reflexivity. Qed.
