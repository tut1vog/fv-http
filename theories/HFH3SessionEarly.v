(** RFC 9114 §10.9 applies RFC 8470 to QUIC streams. QUIC supplies
    the protection level of each portion of stream data and the
    handshake state at the time of the specified action. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFUri.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

Inductive level := ZeroRTT | OneRTT.
Definition early (pieces : list level) := In ZeroRTT pieces.
Example mixed : early [OneRTT; ZeroRTT; OneRTT].
Proof. unfold early. simpl. auto. Qed.

(** RFC 8470 §§2–4. Extra knowledge is about this specific request,
    not merely about the availability of a session ticket. *)
Definition permitted (safe_method extra_info : Prop) pieces :=
  early pieces -> safe_method \/ extra_info.
Definition restart (rejected restart_as_new abandoned resend : Prop) pieces :=
  rejected -> early pieces -> restart_as_new /\ (abandoned \/ resend).
Definition retry_425 pieces (retries automatically why : Prop) next :=
  (early pieces -> retries /\ (automatically \/ why)) /\
  (retries -> ~ early next).
Definition intermediary_early (earlier_hop safe_retry : Prop) pieces :=
  early pieces -> earlier_hop \/ safe_retry.

Theorem unknown_disallowed p :
  early p -> ~ permitted False False p.
Proof. intros E H. specialize (H E). tauto. Qed.
Example safe_optional :
  permitted True False [ZeroRTT] /\ permitted True False [OneRTT].
Proof. unfold permitted. tauto. Qed.
Theorem must_retry p retries auto why next :
  early p -> retry_425 p retries auto why next -> retries /\ ~ early next.
Proof. intros E [R N]. specialize (R E). tauto. Qed.

(** §5. Presence, not parsing the value, is the recipient's test.
    A sender normalizes the flag and does not nominate it in Connection. *)
Definition flag := B "early-data".
Definition marked fs := field_values flag fs <> [].
Definition outbound fs (in_connection : Prop) :=
  ~ in_connection /\
  (field_values flag fs = [] \/ field_values flag fs = [B "1"]).
Definition other_sections response request_trailer :=
  ~ marked response /\ ~ marked request_trailer.
Definition forward incoming outgoing
    (in_connection handshake_complete possible_replay possible_prior_forward : Prop) :=
  outbound outgoing in_connection /\
  (marked incoming \/ ~ handshake_complete \/
      (possible_replay /\ possible_prior_forward) -> marked outgoing).

Theorem mark_preserved i o c h r f :
  forward i o c h r f -> marked i -> field_values flag o = [B "1"].
Proof. intros [[_ [N|Y]] F] I; [exfalso; apply F; [tauto|exact N]|exact Y]. Qed.
Example invalid_mark : marked [(flag, B "0");(flag, B "n")].
Proof. vm_compute. discriminate. Qed.
Example missing_added :
  forward [] [(flag,B "1")] False False False False.
Proof. split; [split; [tauto|right;reflexivity]|intro; unfold marked; discriminate]. Qed.

Definition origin_response fs pieces (processable reject425 why : Prop) :=
  (marked fs -> ~ processable -> reject425) /\
  (reject425 -> early pieces \/ marked fs \/ why).
Inductive on425 := PassBack | Retry.
Definition proxy_response fs pieces (complete : Prop) action :=
  match action with
  | PassBack => True
  | Retry => ~ marked fs /\ early pieces /\ complete
  end.
Theorem marked_reject fs p rejected why :
  marked fs -> origin_response fs p False rejected why -> rejected.
Proof. intros M [R _]. apply R; tauto. Qed.
Theorem marked_passback fs pieces h :
  marked fs -> ~ proxy_response fs pieces h Retry.
Proof. intros M [N _]. contradiction. Qed.
Example wait_then_retry :
  ~ proxy_response [] [ZeroRTT] False Retry /\
    proxy_response [] [ZeroRTT] True Retry /\
    proxy_response [] [ZeroRTT] True PassBack.
Proof. unfold proxy_response, marked, early. simpl. tauto. Qed.

(** §2 and §6. A 425 is a disposition of the request. It need not
    involve executing the requested operation. *)
Section Handshake.
Context {Request : Type}.
Definition acceptance (accepted intermediary implements_marker
    under_load why_load : Prop)
    (parts : Request -> list level) (disposed : Request -> Prop) :=
  (under_load -> ~ accepted \/ why_load) /\
  (accepted -> (intermediary -> implements_marker) /\
    forall r, early (parts r) -> disposed r).
Theorem no_selective_accept accepted inter supports load why parts disposed req :
  acceptance accepted inter supports load why parts disposed ->
  accepted -> early (parts req) -> disposed req.
Proof. intros [_ A] Y. exact (proj2 (A Y) req). Qed.
End Handshake.

Definition resource_configuration (configurable reason : Prop) :=
  configurable \/ reason.
Definition origin_action pieces
    (configured consistent complete others_handle_replays act : Prop) :=
  early pieces -> act ->
    (configured /\ consistent \/ complete) /\
    (complete -> others_handle_replays).
Definition gateway pieces (complete understands_origin forwarded reject425 why : Prop) :=
  early pieces -> ~ understands_origin ->
    (forwarded -> complete) /\ (complete \/ reject425 \/ why).
Theorem same_decision pieces configured others :
  early pieces -> ~ origin_action pieces configured False False others True.
Proof. intros E A. specialize (A E I). tauto. Qed.
Theorem late_delivery pieces conf consistent :
  early pieces -> ~ origin_action pieces conf consistent True False True.
Proof. intros E A. exact (proj2 (A E I) I). Qed.
Theorem no_blind_forward pieces reject why :
  early pieces -> ~ gateway pieces False False True reject why.
Proof. intros E G. exact (proj1 (G E (fun H => H)) I). Qed.
