(** Decoder scheduling. A per-stream head can proceed when decodable.
    Other streams are independent. Record section identity with the
    prefix as interpreted when read, before any later insertions.
    The bound counts blocked streams and never counts sections twice. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFQpackTable HFQpackSection HFQpackState.
Import ListNotations.

Record decoder := Decoder {
  resident_table : table;
  reported : nat;
  pending : list section;
  allowance : nat
}.
Definition init_decoder max blocked := Decoder (start max) 0 [] blocked.
Definition actual d := inserted (resident_table d).
Definition decoder_bound d := within_limit (allowance d) (actual d) (pending d).
Definition enqueue d s :=
  let queue := pending d ++ [s] in
  if blocked_count (actual d) queue <=? allowance d
  then Some (Decoder (resident_table d) (reported d) queue (allowance d))
  else None.
Definition arrival_error d s :=
  match enqueue d s with None => Some DecompressionFailed | _ => None end.

Theorem excess_blocked d s :
  allowance d < blocked_count (actual d) (pending d ++ [s]) ->
  arrival_error d s = Some DecompressionFailed.
Proof. intros L. apply Nat.leb_gt in L. unfold arrival_error, enqueue. rewrite L. reflexivity. Qed.

Definition retain_window d id (in_window why : Prop) :=
  In id (blocked_ids (actual d) (pending d)) -> in_window \/ why.
Definition acknowledge s :=
  if ric s =? 0 then None else Some (Ack (stream s)).
Definition emit_cancel d id f :=
  f = Some (Cancel id) \/ (maximum (resident_table d) = 0 /\ f = None).

Inductive operation :=
| Begin (s : section)
| Instruction (cmd : instruction)
| Deliver (s : section) (fs : list field) (feedback_sent : option feedback)
| Abandon (id : nat) (notice : option feedback)
| Notify (n : nat).

Inductive decoder_step d : operation -> decoder -> Prop :=
| begin_section s d' : enqueue d s = Some d' -> decoder_step d (Begin s) d'
| decoder_update cmd t' :
    apply_instruction (resident_table d) cmd = Some t' ->
    decoder_step d (Instruction cmd)
      (Decoder t' (reported d) (pending d) (allowance d))
| deliver s rest fs policy :
    take_first (stream s) (pending d) = Some (s,rest) ->
    decode_section (resident_table d) policy s = Decoded fs ->
    decoder_step d (Deliver s fs (acknowledge s))
      (Decoder (resident_table d) (Nat.max (reported d) (ric s)) rest (allowance d))
| abandon id f :
    emit_cancel d id f ->
    decoder_step d (Abandon id f)
      (Decoder (resident_table d) (reported d) (remove_stream id (pending d)) (allowance d))
| notify n : 0 < n -> reported d + n <= actual d ->
    decoder_step d (Notify n)
      (Decoder (resident_table d) (reported d + n) (pending d) (allowance d)).

Theorem report_nonzero d s fs f d' :
  decoder_step d (Deliver s fs f) d' -> ric s <> 0 ->
  f = Some (Ack (stream s)).
Proof. inversion 1; subst. intros N. unfold acknowledge. apply Nat.eqb_neq in N. rewrite N. reflexivity. Qed.
Theorem mandatory_cancel d id f d' :
  decoder_step d (Abandon id f) d' -> 0 < maximum (resident_table d) ->
  f = Some (Cancel id).
Proof. inversion 1; subst. unfold emit_cancel in *. intuition lia. Qed.
Theorem cancel_no_information d id f d' :
  decoder_step d (Abandon id f) d' -> reported d' = reported d.
Proof. inversion 1; reflexivity. Qed.
Theorem not_early d s fs f d' :
  decoder_step d (Deliver s fs f) d' -> ric s <= actual d.
Proof.
  inversion 1; subst. match goal with
  | X : decode_section _ _ _ = Decoded _ |- _ => exact (proj1 (proj2 (decode_valid _ _ _ _ X)))
  end.
Qed.
Theorem in_stream_order d s fs f d' :
  decoder_step d (Deliver s fs f) d' ->
  exists a b, pending d = a ++ s :: b /\
    pending d' = a ++ b /\ Forall (fun x => stream x <> stream s) a.
Proof.
  inversion 1; subst. match goal with
  | X : take_first _ _ = Some _ |- _ => destruct (first_spec _ _ _ _ X) as (a & b & A & B & _ & F)
  end.
  exists a,b. auto.
Qed.

Theorem insertion_monotone t cmd t' :
  apply_instruction t cmd = Some t' -> inserted t <= inserted t'.
Proof.
  destruct cmd; cbn [apply_instruction].
  - destruct (_ <=? _); [|discriminate].
    intros E. injection E as <-. unfold resize. rewrite shrink_count. lia.
  - cbn [resolve]. destruct (_ <=? _); [|discriminate].
    intros E. injection E as <-. rewrite append_count. lia.
  - destruct (resolve t (WithName static i v)); [|discriminate].
    destruct (_ <=? _); [|discriminate].
    intros E. injection E as <-. rewrite append_count. lia.
  - destruct (resolve t (Duplicate i)); [|discriminate].
    destruct (_ <=? _); [|discriminate].
    intros E. injection E as <-. rewrite append_count. lia.
Qed.

Theorem decoder_step_bound d op d' :
  decoder_bound d -> decoder_step d op d' -> decoder_bound d'.
Proof.
  unfold decoder_bound, within_limit, actual. intros B S. destruct S.
  - unfold enqueue in H. destruct (_ <=? _) eqn:E; [|discriminate].
    injection H as <-. apply Nat.leb_le in E. exact E.
  - cbn [allowance resident_table pending].
    eapply Nat.le_trans; [eapply blocked_monotone; [eapply insertion_monotone; exact H|apply incl_refl]|exact B].
  - cbn [allowance resident_table pending].
    eapply Nat.le_trans; [eapply blocked_monotone; [apply Nat.le_refl|]|exact B].
    destruct (first_spec _ _ _ _ H) as (a & b & A & -> & _).
    rewrite A. intros x I0. apply in_app_or in I0. apply in_or_app. cbn [In]. tauto.
  - cbn [allowance resident_table pending].
    eapply Nat.le_trans; [eapply blocked_monotone; [apply Nat.le_refl|]|exact B].
    intros x F. exact (proj1 (proj1 (remove_spec _ _ _) F)).
  - exact B.
Qed.
Definition sound d :=
  fits (resident_table d) /\ reported d <= actual d /\ decoder_bound d.
Theorem decoder_preserved d op d' :
  sound d -> decoder_step d op d' -> sound d'.
Proof.
  intros [F [K B]] S. pose proof (decoder_step_bound _ _ _ B S) as M.
  split; [|split; [|exact M]].
  - destruct S; cbn [resident_table]; try exact F.
    + unfold enqueue in H. destruct (_ <=? _) eqn:E; [|discriminate].
      injection H as <-. exact F.
    + eapply instruction_fits; eassumption.
  - unfold actual in *. destruct S; cbn [reported resident_table].
    + unfold enqueue in H. destruct (_ <=? _) eqn:E; [|discriminate].
      injection H as <-. exact K.
    + eapply Nat.le_trans; [exact K|eapply insertion_monotone; eassumption].
    + destruct (decode_valid _ _ _ _ H0) as [_ [R _]]. lia.
    + exact K.
    + exact H0.
Qed.

Inductive run max limit : decoder -> Prop :=
| ready : run max limit (init_decoder max limit)
| evolve d op d' : run max limit d -> decoder_step d op d' -> run max limit d'.
Theorem decoder_invariant max limit d : run max limit d -> sound d.
Proof.
  induction 1.
  - split; [split; [apply Nat.le_0_l|apply Nat.le_refl]|].
    split; [apply Nat.le_refl|apply Nat.le_0_l].
  - eapply decoder_preserved; eassumption.
Qed.

(** Encoder invariant. Every outstanding field section still has its
    referenced entries and keeps those same absolute indices. *)
Definition pinned e s :=
  ric s <= inserted (dynamic e) /\
  forall i, In i (refs s) -> dropped (dynamic e) <= i < inserted (dynamic e).
Definition encoder_ok e :=
  fits (dynamic e) /\ known e <= inserted (dynamic e) /\
  (forall s, In s (outstanding e) -> pinned e s) /\ bounded e.

Theorem signal_known e f e' :
  encoder_ok e -> respond e f = Some e' -> known e' <= inserted (dynamic e').
Proof.
  intros [_ [K [P _]]]. destruct f; cbn [respond].
  - destruct (take_first id (outstanding e)) as [[s rest]|] eqn:S; [|discriminate].
    destruct (first_spec _ _ _ _ S) as [a [b [A _]]].
    assert (I0 : In s (outstanding e)) by (rewrite A; apply in_or_app; right; left; reflexivity).
    destruct (P s I0) as [L _].
    intros H. injection H as <-. cbn [known dynamic]. lia.
  - intros H. injection H as <-. exact K.
  - destruct (_ && _) eqn:E; [|discriminate]. apply andb_true_iff in E as [_ L].
    apply Nat.leb_le in L. intros H. injection H as <-. exact L.
Qed.

Theorem encoder_preserved e e' :
  encoder_ok e -> encoder_step e e' -> encoder_ok e'.
Proof.
  intros W H. destruct W as [F [K [P B]]].
  pose proof (budget_step _ _ B H) as B'.
  destruct H as [cmd U|s fs M|f E].
  - destruct U as [N [t' [A [R G]]]]. subst e'.
    pose proof (insertion_monotone _ _ _ A) as L.
    split; [eapply instruction_fits; eassumption|]. split; [cbn [known dynamic]; lia|].
    split; [|exact B']. intros s S. destruct (P s S) as [V J].
    unfold pinned. cbn [dynamic]. split; [lia|]. intros i I0.
    destruct (J i I0) as [D T]. split; [|lia].
    apply Nat.nlt_ge. intro O. exact (proj2 (R _ D O) s S I0).
  - pose proof (emit_available _ _ _ _ M) as A.
    destruct M as [_ [X [_ G]]]. subst e'.
    split; [exact F|]. split; [exact K|]. split; [|exact B'].
    intros t I0. change (In t (remember (outstanding e) s)) in I0.
    unfold remember in I0. destruct (ric s =? 0); [apply P; exact I0|].
    apply in_app_or in I0 as [I0|[<-|I0]]; [apply P; exact I0| |contradiction].
    split; [exact A|]. intros i I0. exact (live_reference _ _ _ _ _ X I0).
  - pose proof (signal_known _ _ _ (conj F (conj K (conj P B))) E) as L.
    destruct (feedback_progress _ _ _ E) as [_ [I0 [D _]]].
    split; [rewrite D; exact F|]. split; [exact L|]. split; [|exact B'].
    intros s S. unfold pinned. rewrite D. apply P. apply I0. exact S.
Qed.

Theorem encoder_invariant cap bound e :
  history cap bound e -> encoder_ok e.
Proof.
  induction 1.
  - split; [split; [apply Nat.le_0_l|apply Nat.le_refl]|].
    split; [apply Nat.le_refl|]. split; [intros s S; inversion S|apply Nat.le_0_l].
  - eapply encoder_preserved; eassumption.
Qed.
