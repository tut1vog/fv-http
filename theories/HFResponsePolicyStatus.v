(** RFC 9110 §15. Supplement HFStatus, HFMethod, HFProcessing,
    HFResponseFields and HFAgent at the sender/recipient boundary. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Conditional Range Origin H1Ser Server
  HFContext HFStatus HFMethod HFProcessing HFProxy HFAgent HFResponseFields.
Import ListNotations.

(** Status classes and registry state do not depend on the reason phrase. *)
Inductive standing := Defined | Deprecated | Unused | Reserved | Extension.
Definition registration st :=
  if st =? 305 then Deprecated
  else if st =? 306 then Unused
  else if st =? 402 then Reserved
  else if st =? 418 then Unused
  else if is_standard st then Defined else Extension.
Definition handle (known : nat -> bool) st (why : Prop) result :=
  match sclass_of st with
  | Some _ => result = interpret known st
  | None => sclass_of result = Some ServerError \/ why
  end.
Theorem unrecognized known st class why result :
  sclass_of st = Some class -> known st = false ->
  handle known st why result -> result = x00 class.
Proof.
  intros C K. unfold handle, interpret, recv_class. rewrite C,K. auto.
Qed.
Theorem invalid_response known st result :
  sclass_of st = None -> handle known st False result -> sclass_of result = Some ServerError.
Proof. intros C. unfold handle. rewrite C. tauto. Qed.

(** Ignoring an unexpected interim *after* parsing is an application
    decision. 101 is the switch, not an interim to skip in a sequence. *)
Inductive report (expected : resp -> bool) : list resp -> list resp -> Prop :=
| AllReported : report expected [] []
| Show r xs ys : report expected xs ys -> report expected (r :: xs) (r :: ys)
| Ignore r xs ys :
    100 <= status r < 200 -> status r <> 101 -> expected r = false ->
    report expected xs ys -> report expected (r :: xs) ys.
Theorem retain_final expected xs ys r :
  report expected xs ys -> In r xs -> (200 <= status r \/ status r = 101) -> In r ys.
Proof.
  intros H. induction H; cbn; intuition; subst; intuition lia.
Qed.
Theorem no_interim_10 q r :
  req_version q = (1,0) -> ~ InterimOk q r.
Proof. intros V [_ [M _]]. rewrite V in M. cbn in M. lia. Qed.
Theorem upgrade_names q r :
  InterimOk q r -> status r = 101 -> elems_lower s_upgrade (rfields r) <> [].
Proof. intros [_ [_ [_ S]]] H. exact (proj1 (S H)). Qed.

Definition validators (available : list field) q r (exception : bytes -> Prop) :=
  get_or_head (req_method q) = true -> status r = 200 ->
  forall n, In n validator_names -> field_values n available <> [] ->
    values n r = field_values n available \/ exception n.
Theorem validators_sent available q r n :
  validators available q r (fun _ => False) ->
  get_or_head (req_method q) = true -> status r = 200 ->
  In n validator_names -> field_values n available <> [] -> values n r <> [].
Proof. intros V M C N A. destruct (V M C n N A); congruence || contradiction. Qed.
Definition transformation original transformed :=
  status transformed = 203 ->
    status original = 200 /\ no_transform (rfields original) = false /\
    rbody original <> rbody transformed.
Definition no_payload q r trailers :=
  Framed (req_method q) r /\
  (status r = 204 \/ status r = 304 \/ 100 <= status r < 200 ->
    trailers = ([] : list field)).
Theorem reset_empty q r trailers :
  no_payload q r trailers -> status r = 205 -> rbody r = [].
Proof. intros [F _] S. exact (fr_empty _ _ F (or_intror S)). Qed.

(** Extension representation fields require the same handling as the
    built-in ones. Multipart Content-Type belongs to the envelope. *)
Definition metadata206 (extra : bytes -> Prop) q base partial (why : bytes -> Prop) :=
  forall n, extra n -> ~ In n keep304 ->
    (~ present s_if_range q -> values n partial = values n base) /\
    (present s_if_range q -> values n partial = [] \/ why n).
Definition metadata304 (meta guides : bytes -> Prop) r (why : bytes -> Prop) :=
  forall n, meta n -> ~ In n keep304 -> values n r <> [] -> guides n \/ why n.
Definition forward304 (from_client : bool) reply (sent : list resp) (why : Prop) :=
  from_client = true -> status reply = 304 ->
    (exists r, In r sent /\ status r = 304) \/ why.
Theorem client_not_modified reply sent :
  status reply = 304 -> forward304 true reply sent False ->
  exists r, In r sent /\ status r = 304.
Proof. intros C F. destruct (F eq_refl C); tauto. Qed.

(** Metadata and URI pairs are decoded by the chosen media type. *)
Definition alternatives (read : resp -> option (list (bytes * bytes)))
    offered q r (why : Prop) :=
  (status r = 300 \/ status r = 406) -> req_method q <> s_HEAD_c ->
    (read r = Some offered /\ offered <> [] /\ rbody r <> []) \/ why.
Theorem choices_present read offered q r :
  alternatives read offered q r False -> status r = 300 -> req_method q <> s_HEAD_c ->
  read r = Some offered /\ rbody r <> [].
Proof. intros A C M. destruct (A (or_introl C) M); tauto. Qed.

Inductive disposition := ContinueReading | EndRequest | CloseConnection.
Definition oversized (can_terminate : bool) r d :=
  status r = 413 /\ match d with
    | ContinueReading => True
    | EndRequest => can_terminate = true
    | CloseConnection => can_terminate = false
    end.
Theorem no_stream_reset r :
  status r = 413 -> oversized false r CloseConnection /\ ~ oversized false r EndRequest.
Proof. intros C. unfold oversized. intuition discriminate. Qed.
Theorem stream_reset r : status r = 413 -> oversized true r EndRequest.
Proof. intros C. now split. Qed.

(** The 503 advisory delay and the temporary 413 recommendation. *)
Definition after_retry year temporary r (why : Prop) :=
  RetryOk year r /\
    (status r = 413 -> temporary = true -> values s_retry_after r <> [] \/ why).
Theorem overloaded_optional year r :
  status r = 503 -> values s_retry_after r = [] -> after_retry year true r False.
Proof. intros C E. split; [left; exact E|congruence]. Qed.
Theorem misdirected_not_proxy lv f q r :
  ErrorOk lv f q r -> status r = 421 -> f_kind f <> KProxy.
Proof. intros [_ [H _]] E. rewrite E in H. exact (proj2 H). Qed.
