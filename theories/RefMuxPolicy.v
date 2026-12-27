From Stdlib Require Import List Bool.
From FvHttp Require Import Bytes HFContext HFGenerate H2Msg H2Resp H3Send H3Stream2 RefH3.
Import ListNotations.

Lemma h3_no_clock : OriginDate Should NoClock 200 [].
Proof. constructor; [reflexivity|congruence|intros v []|discriminate]. Qed.

(** The QUIC listener supplies the one authority for which it is
    provisioned. Validate against the complete stream, including bytes
    buffered by earlier invocations, before authorizing the write. *)
Definition destination_ok a st i data :=
  match ref3_buffer st i with
  | Some pre =>
    match ref3_read (pre ++ data) with
    | Some q =>
      match q_authority q with
      | Some b => bytes_eqb b a
      | None => false end
    | None => false end
  | None => false end.
Definition scoped_step server a st i data fin :=
  let '(st',action) := ref3_step server st i data fin in
  match action with
  | H3Write w => (st', if destination_ok a st i data then H3Write w else H3Reject)
  | _ => (st',action)
  end.

Theorem scoped_write server a st i data fin st' w :
  scoped_step server a st i data fin = (st',H3Write w) ->
  ref3_step server st i data fin = (st',H3Write w) /\
  exists pre q, ref3_buffer st i = Some pre /\ ref3_read (pre ++ data) = Some q /\
    q_authority q = Some a.
Proof.
  unfold scoped_step. destruct (ref3_step _ _ _ _ _) as [s [|v|b|]]; try discriminate.
  unfold destination_ok. destruct (ref3_buffer _ _) as [pre|]; [|discriminate].
  destruct (ref3_read _) as [q|] eqn:E; [|discriminate].
  destruct (q_authority q) as [d|] eqn:Q; [|discriminate].
  destruct (bytes_eqb d a) eqn:D; [|discriminate]. apply bytes_eqb_eq in D.
  intros [= <- <-]. subst d. split; [reflexivity|]. exists pre,q. repeat split; try reflexivity; assumption.
Qed.

Theorem scoped_client a st i data fin :
  scoped_step false a st i data fin = ref3_step false st i data fin.
Proof.
  unfold scoped_step,ref3_step. destruct (client_bidi i); [|reflexivity].
  destruct (ref3_buffer st i); [|reflexivity]. destruct fin; [|reflexivity].
  unfold ref3_finish. destruct (ref3_result _); reflexivity.
Qed.

Lemma scoped_state role a st i d fin :
  fst (scoped_step role a st i d fin) = fst (ref3_step role st i d fin).
Proof. unfold scoped_step. destruct (ref3_step _ _ _ _ _) as [s []]; reflexivity. Qed.

Theorem scoped_progress post a b sid es y u w :
  client_bidi sid = true ->
  ref3_request post a b = Some u ->
  ref3_response (if post then b else [x52;x45;x46]) = Some w ->
  ref3_arrives sid es y u ->
  snd (scoped_step true a (ref3_fold true es ref3_empty) sid y true) = H3Write w.
Proof.
  intros I R W [F E].
  assert (P : ref3_buffer (ref3_fold true es ref3_empty) sid = Some (ref3_prefix sid es)).
  { rewrite ref3_mux_projection by assumption.
    exact (ref3_local_bytes sid es [] F). }
  unfold scoped_step,ref3_step,destination_ok. rewrite I,P,E.
  unfold ref3_finish. rewrite (ref3_request_ok _ _ _ _ R).
  cbn [q_authority]. rewrite (proj2 (bytes_eqb_eq a a) eq_refl).
  assert (A : has_host a = true).
  { unfold ref3_request in R. destruct (has_host a); [reflexivity|discriminate]. }
  unfold ref3_answer, secure_target. cbn [q_authority q_scheme q_method q_body].
  rewrite A. destruct post; rewrite W; reflexivity.
Qed.
