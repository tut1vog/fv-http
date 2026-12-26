(** Ordered instruction streams. The caller retains the unconsumed bytes.
    Completion is a semantic test, not an enumeration algorithm. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes HFHpackWire HFQpackTable HFQpackWire
  HFQpackState HFQpackDecode HFQpackBridge.
From FvHttp Require HFH3Control.
Import ListNotations.

Definition stable {A} (read : bytes -> option (A * bytes)) :=
  forall x a rest, read x = Some (a,rest) ->
  forall y, read (x ++ y) = Some (a,rest ++ y).

Lemma rest_stable x a w n r :
  rest_integer x a w = Some (n,r) ->
  forall y, rest_integer (x ++ y) a w = Some (n,r ++ y).
Proof.
  revert a w. induction x as [|h t IH]; intros a w; [discriminate|].
  cbn [app rest_integer]. destruct (flag h 7).
  - apply IH.
  - intros E y. injection E as <- <-. reflexivity.
Qed.

Lemma raw_stable k : stable (raw_integer k).
Proof.
  intros [|b xs] a r; [discriminate|]. unfold raw_integer. cbn [app].
  destruct (_ && _); [|discriminate]. destruct (N.eqb _ _).
  - apply rest_stable.
  - intros E y. injection E as <- <-. reflexivity.
Qed.

Lemma integer_stable p k : stable (integer p k).
Proof.
  intros x a r H y. destruct (limits_only _ _ _ _ _ H) as [R B].
  unfold integer. rewrite (raw_stable k _ _ _ R y), !length_app.
  replace (length x + length y - (length r + length y)) with
    (length x - length r) by lia. rewrite B. reflexivity.
Qed.

Lemma number_stable p k : stable (number p k).
Proof.
  intros x a r H y. unfold number in *.
  destruct (integer p k x) as [[n t]|] eqn:E; [|discriminate].
  rewrite (integer_stable p k _ _ _ E y). injection H as <- <-. reflexivity.
Qed.

Lemma literal_stable p k : stable (literal p k).
Proof.
  intros [|b xs] a r H y; [discriminate|].
  cbn [app]. unfold literal in *.
  destruct (integer p k (b::xs)) as [[n t]|] eqn:E; [|discriminate].
  pose proof (integer_stable p k _ _ _ E y) as I. cbn [app] in I. rewrite I.
  destruct (N.leb n (N.of_nat (length t))) eqn:L; [|discriminate].
  apply N.leb_le in L.
  rewrite length_app. rewrite (proj2 (N.leb_le n (N.of_nat (length t + length y))) ltac:(lia)).
  rewrite firstn_app, skipn_app.
  replace (N.to_nat n - length t) with 0 by lia.
  cbn [firstn skipn]. rewrite app_nil_r.
  destruct (if flag _ _ then _ else _) as [v|]; [|discriminate].
  injection H as <- <-. reflexivity.
Qed.

Ltac extend_read y := let Ext := fresh in
  match goal with
  | H : number ?p ?k _ = Some (_,_) |- _ =>
      pose proof (number_stable p k _ _ _ H y) as Ext
  | H : literal ?p ?k _ = Some (_,_) |- _ =>
      pose proof (literal_stable p k _ _ _ H y) as Ext
  end; cbn [app] in Ext; rewrite Ext; clear Ext.

Ltac finish_read H y :=
  match type of H with
  | option_map _ (number ?p ?k ?x) = _ =>
    destruct (number p k x) as [[v t]|] eqn:V
  | option_map _ (literal ?p ?k ?x) = _ =>
    destruct (literal p k x) as [[v t]|] eqn:V
  end; [|discriminate]; extend_read y; injection H as <- <-; reflexivity.

Theorem instruction_stable p : stable (read_instruction p).
Proof.
  intros [|b xs] a r H y; [discriminate|]. cbn [app read_instruction] in *.
  destruct (flag b 7).
  - destruct (number p 6 (b::xs)) as [[i s]|] eqn:I; [|discriminate].
    extend_read y. clear I. finish_read H y.
  - destruct (flag b 6).
    + destruct (literal p 5 (b::xs)) as [[n s]|] eqn:I; [|discriminate].
      extend_read y. clear I. finish_read H y.
    + finish_read H y.
Qed.

Theorem feedback_stable p : stable (read_feedback p).
Proof.
  intros [|b xs] a r H y; [discriminate|]. cbn [app read_feedback] in *.
  finish_read H y.
Qed.

Theorem encoder_input_stable p t : stable (encoder_input p t).
Proof.
  intros x a r H y. unfold encoder_input in *.
  destruct (read_instruction p x) as [[cmd s]|] eqn:I; [|discriminate].
  rewrite (instruction_stable p _ _ _ I y).
  destruct (apply_instruction t cmd); [|discriminate]. injection H as <- <-. reflexivity.
Qed.

Theorem decoder_input_stable p e : stable (decoder_input p e).
Proof.
  intros x a r H y. unfold decoder_input in *.
  destruct (read_feedback p x) as [[f s]|] eqn:I; [|discriminate].
  rewrite (feedback_stable p _ _ _ I y).
  destruct (respond e f); [|discriminate]. injection H as <- <-. reflexivity.
Qed.

(** The syntax test is separate from table validity. An unknown future
    insertion cannot repair a bad instruction on an ordered stream. *)
Section Slice.
Context {A : Type} (read : bytes -> option (A * bytes)).
Definition completable (x : bytes) :=
  exists y a r, read (x ++ y) = Some (a,r).
Inductive verdict :=
| Advance (a : A) (suffix : bytes)
| More
| Invalid.
Inductive inspect x : verdict -> Prop :=
| parsed a r : read x = Some (a,r) -> inspect x (Advance a r)
| retain : read x = None -> completable x -> inspect x More
| broken : read x = None -> ~ completable x -> inspect x Invalid.

Theorem unique x a b : inspect x a -> inspect x b -> a = b.
Proof. inversion 1; inversion 1; subst; congruence. Qed.

Theorem decide_with x : (completable x \/ ~ completable x) -> exists a, inspect x a.
Proof.
  intros D. destruct (read x) as [[a r]|] eqn:R.
  - exists (Advance a r). constructor. exact R.
  - destruct D; [exists More|exists Invalid]; constructor; assumption.
Qed.

Theorem no_repair x y : inspect x Invalid -> inspect (x ++ y) Invalid.
Proof.
  assert (C : inspect x Invalid -> ~ completable x) by (inversion 1; assumption).
  intros H. specialize (C H). constructor.
  - destruct (read (x ++ y)) as [[a r]|] eqn:E; [|reflexivity].
    exfalso. apply C. exists y,a,r. assumption.
  - intros [z [a [r E]]]. apply C. exists (y ++ z),a,r. rewrite app_assoc. exact E.
Qed.

Theorem advance_append x a r y :
  stable read -> inspect x (Advance a r) -> inspect (x ++ y) (Advance a (r ++ y)).
Proof. intros S H. inversion H; subst. constructor. apply S. assumption. Qed.
End Slice.

Definition encoder_slice p d saved chunk :=
  inspect (encoder_input p (resident_table d)) (saved ++ chunk).
Definition decoder_slice p e saved chunk :=
  inspect (decoder_input p e) (saved ++ chunk).
Definition instruction_fault (encoding : bool) :=
  oversize (if encoding then Encoding else Decoding).

Theorem feedback_commit p e x e' r :
  inspect (decoder_input p e) x (Advance e' r) <->
  received_feedback p x r e e'.
Proof.
  split; [|intros H; constructor; now apply feedback_consumed].
  inversion 1; subst. unfold received_feedback.
  match goal with H : decoder_input _ _ _ = _ |- _ =>
    unfold decoder_input in H; destruct (read_feedback p x) as [[f t]|] eqn:E;
    [|discriminate]; destruct (respond e f) eqn:R; [|discriminate];
    injection H as <- <-; exists f; auto
  end.
Qed.

Theorem instruction_commit p d x t r :
  inspect (encoder_input p (resident_table d)) x (Advance t r) <->
  received_instruction p x r d (Decoder t (reported d) (pending d) (allowance d)).
Proof.
  split.
  - inversion 1; subst. unfold received_instruction.
    match goal with H : encoder_input _ _ _ = _ |- _ =>
      unfold encoder_input in H; destruct (read_instruction p x) as [[c s]|] eqn:E;
      [|discriminate]; destruct (apply_instruction _ c) eqn:R; [|discriminate];
      injection H as <- <-; exists c; split; [reflexivity|constructor; assumption]
    end.
  - intros [c [E S]]. constructor. unfold encoder_input. rewrite E.
    inversion S; subst. match goal with H : apply_instruction _ _ = _ |- _ =>
      rewrite H; reflexivity end.
Qed.

Theorem critical_end :
  HFH3Control.ended_stream (Some HFH3Control.Encoder) = Some HFH3Control.ClosedCritical /\
  HFH3Control.ended_stream (Some HFH3Control.Decoder) = Some HFH3Control.ClosedCritical.
Proof. split; reflexivity. Qed.

From Stdlib Require Import String.
Local Open Scope string_scope.
Definition error_name e : String.string :=
  match e with
  | DecompressionFailed => "QPACK_DECOMPRESSION_FAILED"
  | EncoderStreamError => "QPACK_ENCODER_STREAM_ERROR"
  | DecoderStreamError => "QPACK_DECODER_STREAM_ERROR"
  end.

Local Close Scope string_scope.
From FvHttp Require Import HFQpackSection HFTranslateMarks.
From FvHttp Require HFH3Frames.

Definition marked_delivery d s tagged_fields f d' :=
  exists fs, decoder_step d (Deliver s fs f) d' /\
    tagged_fields = qfields (lines s) fs.

Theorem marked_projection d s xs f d' :
  marked_delivery d s xs f d' ->
  deliver_fields d s (values xs) f d' (HFH3Frames.Headers (values xs)).
Proof.
  intros [fs [D ->]]. inversion D; subst.
  match goal with H : decode_section _ _ _ = Decoded _ |- _ =>
    rewrite (decoded_values _ _ _ _ H); split; [exact D|reflexivity]
  end.
Qed.

(** If the string length prefix is limited by the integer bound, this
    already bounds encoded string bytes. A smaller independent cap can
    also be used. *)
Theorem encoded_bound v k w b xs data rest :
  literal (Bound (Some v) k) w (b::xs) = Some (data,rest) ->
  exists n t, integer (Bound (Some v) k) w (b::xs) = Some (n,t) /\ (n <= v)%N.
Proof.
  unfold literal. destruct (integer _ _ _) as [[n t]|] eqn:E; [|discriminate].
  intros _. exists n,t. split; [reflexivity|].
  apply limits_only in E. destruct E as [_ B]. unfold within in B.
  apply andb_true_iff in B. exact (proj1 (N.leb_le n v) (proj1 B)).
Qed.

Example fragmented_ack :
  inspect (read_feedback unlimited) [xff] More.
Proof.
  constructor; [reflexivity|]. exists [x01], (Ack 128), []. reflexivity.
Qed.
Example failed_increment :
  inspect (decoder_input unlimited (fresh 128 1)) [x00] Invalid.
Proof.
  constructor; [reflexivity|]. intros [y [a [r H]]]. discriminate.
Qed.
