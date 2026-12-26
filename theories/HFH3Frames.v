(** Incremental HTTP/3 message assembly after frame syntax and QPACK.
    QUIC FIN is an observation on a direction, not an HTTP/3 frame.
    PUSH_PROMISE here has already passed its distinct push-ID and
    promised-request checks. Unknown includes reserved types without
    a negotiated meaning. CONNECT tunnel traffic uses HFH3Lifecycle. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFH3Fields HFH3Message.
Import ListNotations.

Inductive direction := Request | Reply (method : bytes) | Push (method : bytes).
Inductive event :=
| Headers (section : list field)
| Data (payload : bytes)
| Promise
| Unknown
| Extension (permitted_http permitted_tunnel : bool)
| InvalidPlacement.

Inductive phase :=
| Await (infos : list (list field))
| Content (infos : list (list field)) (head : list field) (pieces : list bytes)
| Ended (infos : list (list field)) (head : list field) (pieces : list bytes)
    (tr : list field).

Definition informational fs :=
  match field_values status_name fs with
  | [v] => (100 <=? decimal_value v) && (decimal_value v <? 200)
  | _ => false
  end.
Definition next_is_interim d fs :=
  match d with Request => false | _ => informational fs end.

(** The phase is determined by the stored initial section. The test
    recognizes a single syntactically valid 2xx status. Acceptance
    separately validates the entire field section in its context. *)
Definition switches d fs :=
  match d, field_values status_name fs with
  | Reply m, [v] => bytes_eqb m s_CONNECT && matchb status_code v &&
      (200 <=? decimal_value v) && (decimal_value v <? 300)
  | _, _ => false end.
Definition switched d s :=
  match s with Content _ fs _ => switches d fs | _ => false end.
Lemma switch_valid fs st : response_control fs st -> 200 <= st < 300 ->
  switches (Reply s_CONNECT) fs = true.
Proof.
  intros (v&E&M&V&_) [L U]. unfold switches. rewrite E, V.
  apply matchb_spec in M. apply Nat.leb_le in L. apply Nat.ltb_lt in U.
  now rewrite M, L, U.
Qed.

Definition step d s f : option phase :=
  match f with
  | Unknown => Some s
  | InvalidPlacement => None
  | Extension http tunnel =>
      if (if switched d s then tunnel else http) then Some s else None
  | Promise => match d with
      | Reply _ => if switched d s then None else Some s
      | _ => None end
  | Data b =>
      match s with
      | Content is_ h bs => Some (Content is_ h (bs ++ [b]))
      | _ => None
      end
  | Headers h =>
      match s with
      | Await is_ =>
          if next_is_interim d h then Some (Await (is_ ++ [h]))
          else Some (Content is_ h [])
      | Content is_ h0 bs => if switches d h0 then None else Some (Ended is_ h0 bs h)
      | Ended _ _ _ _ => None
      end
  end.

Fixpoint consume d s events :=
  match events with
  | [] => Some s
  | f :: rest =>
      match step d s f with
      | None => None
      | Some s' => consume d s' rest
      end
  end.
Definition scan d := consume d (Await []).

Theorem resume d s a b :
  consume d s (a ++ b) =
  match consume d s a with Some s' => consume d s' b | None => None end.
Proof.
  revert s. induction a as [|f fs IH]; intros s; simpl; [reflexivity|].
  destruct (step d s f); [apply IH|reflexivity].
Qed.

Theorem unknown_anywhere d a b :
  scan d (a ++ Unknown :: b) = scan d (a ++ b).
Proof. unfold scan. rewrite !resume. destruct (consume d (Await []) a); reflexivity. Qed.

Theorem promise_anywhere m a b :
  (forall s, scan (Reply m) a = Some s -> switched (Reply m) s = false) ->
  scan (Reply m) (a ++ Promise :: b) = scan (Reply m) (a ++ b).
Proof.
  unfold scan. intros H. rewrite !resume.
  destruct (consume (Reply m) (Await []) a) as [s|]; [|reflexivity].
  cbn [consume step]. now rewrite (H s eq_refl).
Qed.

Theorem promise_on_push m a b : scan (Push m) (a ++ Promise :: b) = None.
Proof. unfold scan. rewrite resume. destruct (consume (Push m) (Await []) a); reflexivity. Qed.

Theorem no_data_before_headers d b rest :
  scan d (Data b :: rest) = None.
Proof. reflexivity. Qed.

Theorem after_trailer d a is_ h bs tr rest v b :
  scan d a = Some (Ended is_ h bs tr) ->
  scan d (a ++ Headers v :: rest) = None /\ scan d (a ++ Data b :: rest) = None.
Proof. unfold scan. intros S. rewrite !resume, S. auto. Qed.

Theorem invalid_prefix d a b : scan d a = None -> scan d (a ++ b) = None.
Proof. unfold scan. intros E. rewrite resume, E. reflexivity. Qed.

Theorem gather d is_ h a b :
  consume d (Content is_ h a) (map Data b) = Some (Content is_ h (a ++ b)).
Proof.
  revert a. induction b as [|x xs IH]; intros a.
  - rewrite app_nil_r. reflexivity.
  - cbn. rewrite IH, <- app_assoc. reflexivity.
Qed.

Theorem single_request h bs :
  scan Request (Headers h :: map Data bs) = Some (Content [] h bs).
Proof. cbn [scan consume step next_is_interim]. rewrite gather. reflexivity. Qed.

Theorem interim_prefix d before is_ :
  Forall (fun h => next_is_interim d h = true) before ->
  consume d (Await is_) (map Headers before) = Some (Await (is_ ++ before)).
Proof.
  intros F. revert is_. induction F as [|h t H F IH]; intros is_.
  - rewrite app_nil_r. reflexivity.
  - cbn [map consume step]. rewrite H, IH, <- app_assoc. reflexivity.
Qed.

Theorem response_series d before h bs :
  Forall (fun i => next_is_interim d i = true) before ->
  next_is_interim d h = false ->
  scan d (map Headers before ++ Headers h :: map Data bs) =
    Some (Content before h bs).
Proof.
  intros I F. unfold scan. rewrite resume, (interim_prefix d _ _ I).
  cbn [consume step]. rewrite F, gather. reflexivity.
Qed.

Definition whole ext hop other d is_ h bs tr :=
  match d with
  | Request =>
      is_ = [] /\ exists m, request_message ext hop other m h bs tr
  | Reply m | Push m =>
      Forall (interim_message ext hop) is_ /\ final_message ext hop m h bs tr
  end.

Definition accepted ext hop other d events :=
  exists is_ h bs,
    (scan d events = Some (Content is_ h bs) /\ whole ext hop other d is_ h bs None) \/
    (exists tr, scan d events = Some (Ended is_ h bs tr) /\
                whole ext hop other d is_ h bs (Some tr)).

Definition complete_shape d events :=
  exists s, scan d events = Some s /\
    match s with Await _ => False | _ => True end.
Definition malformed ext hop other d events :=
  complete_shape d events /\ ~ accepted ext hop other d events.

Theorem error_scopes_disjoint ext hop other d events :
  scan d events = None -> ~ malformed ext hop other d events.
Proof. intros F [[s [H _]] _]. congruence. Qed.

Theorem accepted_ended ext hop other d events is_ h bs tr :
  scan d events = Some (Ended is_ h bs tr) ->
  accepted ext hop other d events -> whole ext hop other d is_ h bs (Some tr).
Proof.
  intros E (i & f & p & [[Q _]|(t & S & H)]); [congruence|].
  rewrite E in S. inversion S. subst. exact H.
Qed.

Theorem second_message ext hop other d events is_ h bs tr n v :
  scan d events = Some (Ended is_ h bs tr) ->
  In (n,v) tr -> pseudo n = true ->
  malformed ext hop other d events.
Proof.
  intros E I N. split; [exists (Ended is_ h bs tr); auto|].
  intros A. pose proof (accepted_ended _ _ _ _ _ _ _ _ _ E A) as W.
  assert (T : layout ext hop Trailer tr).
  { destruct d.
    - destruct W as [_ (m & _ & L & _)]. exact L.
    - destruct W as [_ (st & _ & _ & L & _)]. exact L.
    - destruct W as [_ (st & _ & _ & L & _)]. exact L. }
  exact (proj1 (pseudo_context _ _ _ _ _ _ T I N) eq_refl).
Qed.

Theorem second_request ext hop other h bs tr m :
  In (method_name,m) tr ->
  malformed ext hop other Request (Headers h :: map Data bs ++ [Headers tr]).
Proof.
  intros I. eapply second_message; [|exact I|reflexivity].
  unfold scan. cbn [consume step next_is_interim]. rewrite resume, gather. reflexivity.
Qed.

Theorem second_response ext hop other m h bs tr code :
  informational h = false -> switches (Reply m) h = false -> In (status_name,code) tr ->
  malformed ext hop other (Reply m) (Headers h :: map Data bs ++ [Headers tr]).
Proof.
  intros F N I. eapply second_message; [|exact I|reflexivity].
  unfold scan. cbn [consume step next_is_interim]. rewrite F, resume, gather. cbn [consume step]. now rewrite N.
Qed.

Theorem request_length ext hop other h bs n :
  field_values method_name h <> [s_CONNECT] ->
  accepted ext hop other Request (Headers h :: map Data bs) ->
  declared (field_values Grammar.s_content_length h) n ->
  length (concat bs) = n.
Proof.
  intros K (i & f & p & [[S H]|(tr & S & _)]) D; rewrite single_request in S; [|discriminate].
  inversion S. subst. destruct H as [_ (m & [_ [M _]] & _ & _ & L)].
  assert (N : m <> s_CONNECT) by congruence. apply (ordinary_size _ _ _ N) in L.
  exact (length_exact _ _ _ D L).
Qed.

Theorem wrong_length ext hop other h bs n :
  field_values method_name h <> [s_CONNECT] ->
  declared (field_values Grammar.s_content_length h) n ->
  length (concat bs) <> n ->
  malformed ext hop other Request (Headers h :: map Data bs).
Proof.
  intros K D N. split.
  - exists (Content [] h bs). split; [apply single_request|exact I].
  - intros A. exact (N (request_length _ _ _ _ _ _ K A D)).
Qed.
