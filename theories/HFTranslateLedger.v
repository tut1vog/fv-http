(** RFC 9112 §§9.2,9.3.2. Refine the final-response queue against
    the downstream request log and one actual upstream observation
    per key. Informational responses do not consume a dispatch. *)
From Stdlib Require Import List Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer SenderRules
  HFUri HFResource HFTargetUri HFH2Fields HFH2Frames HFH2Message HFH2Examples
  HFH3Fields HFH3Message HFH3Examples HFTranslateTarget HFTranslateEx
  HFTranslateQueue HFTranslateQueueEx.
Import ListNotations String.StringSyntax.

Record dispatch := Dispatch {
  inbound_ctx : inbound;
  received : Spec.request;
  emitted : list field;
  destination : slot
}.
Definition bound d := routed (inbound_ctx d) (received d) (destination d) (emitted d).

(** The log reader supplies the actual decoded sections. A missing
    entry denotes no final outcome yet. Faults carry the local reply
    selected for this specific key. *)
Inductive observation :=
| Two (c : HFH2Fields.policy) (st : nat) (fs : list field) (es : list HFH2Frames.event)
| Three (ext : additional) (hop : bytes -> Prop) (st : nat) (fs : list field) (pieces : list bytes) (tr : option (list field))
| Fault (reply : Response.response).
Definition result_of o :=
  match o with
  | Two _ n _ es => Complete n (body es)
  | Three _ _ n _ pieces _ => Complete n (concat pieces)
  | Fault _ => Failed end.
Definition observed s o :=
  match o with
  | Two c n fs es =>
    protocol (channel s) = H2 /\ 200 <= n <= 599 /\
    HFH2Message.response c (verb s) n fs es
  | Three ext hop n fs pieces tr =>
    protocol (channel s) = H3 /\ 200 <= n <= 599 /\
    initial_response ext hop n fs /\ trailers ext hop tr /\
      valid_end n tr /\ response_content (verb s) n fs pieces
  | Fault r => framed s r
  end.
Theorem verified_observation s o :
  observed s o -> result_of o = Failed \/ verified s (result_of o).
Proof.
  destruct o as [c n fs es|e h n fs pieces tr|r]; cbn [observed result_of].
  - intros (V&N&R). right. exact (from_two s c n fs es V N R).
  - intros (V&N&I&T&E&C). right. exact (from_three s e h n fs pieces tr V N I T E C).
  - auto.
Qed.

(** Names which this translation policy preserves. Equality on lists
    checks multiplicity and order, including absence on either side.
    Other fields, Via, trailers and transformations have their own rules. *)
Definition preserved (keep : bytes -> Prop) fs r :=
  forall n, keep n -> field_values n (rsp_fields r) = field_values n fs.
Definition matches_reply keep o r :=
  match o with
  | Two _ _ fs _ | Three _ _ _ fs _ _ => preserved keep fs r
  | Fault chosen => r = chosen
  end.

Section Audit.
Variable log : key -> option observation.
Variable keep : bytes -> Prop.
Definition completed k v := exists o, log k = Some o /\ result_of o = v.
Definition chosen s r := log (channel s) = Some (Fault r).
Record audited (requests : list dispatch) q a h : Prop := {
  ordering : run completed chosen q a h;
  bindings : Forall bound requests;
  slots : map destination requests = map fst h ++ q;
  checked : forall s, In s (map destination requests) ->
    forall o, log (channel s) = Some o -> observed s o;
  lines : forall s r, In (s,r) h -> forall o,
    log (channel s) = Some o -> matches_reply keep o r
}.

Theorem owner requests q a h i s r :
  audited requests q a h -> nth_error h i = Some (s,r) ->
  exists d o, nth_error requests i = Some d /\ destination d = s /\ bound d /\
    log (channel s) = Some o /\ observed s o /\ matches_reply keep o r /\
    represents chosen s (result_of o) r /\ framed s r.
Proof.
  intros [R B S C L] N. pose proof (nth_error_In _ _ N) as I.
  assert (K : nth_error (map destination requests) i = Some s).
  { rewrite S,nth_error_app1.
    - rewrite nth_error_map,N. reflexivity.
    - rewrite length_map. apply nth_error_Some. congruence. }
  rewrite nth_error_map in K. destruct (nth_error requests i) as [d|] eqn:D; [|discriminate].
  injection K as E. pose proof (nth_error_In _ _ D) as J.
  rewrite Forall_forall in B.
  destruct (sent _ _ _ _ _ R s r I) as [F [v [A P]]].
  assert (M : In s (map destination requests)) by (rewrite <- E; now apply in_map).
  pose proof M as M'. rewrite S in M'.
  destruct (origin _ _ _ _ _ R s v M' A) as [[o [O V]] _].
  exists d,o. rewrite V. split; [reflexivity|]. split; [exact E|].
  split; [now apply B|]. split; [exact O|]. split; [exact (C s M o O)|].
  split; [exact (L s r I o O)|auto].
Qed.

Theorem no_substitution requests q a h s r o :
  audited requests q a h -> In (s,r) h -> log (channel s) = Some o ->
  match o with
  | Fault chosen => r = chosen
  | Two _ n fs es => rsp_status r = n /\ rsp_body r = body es /\ preserved keep fs r
  | Three _ _ n fs pieces _ => rsp_status r = n /\ rsp_body r = concat pieces /\ preserved keep fs r
  end.
Proof.
  intros A I O. apply In_nth_error in I as [i N].
  destruct (owner _ _ _ _ _ _ _ A N) as (d&t&_&_&_&T&_&M&P&_).
  rewrite O in T. injection T as <-. destruct o; cbn [result_of represents matches_reply] in *; tauto.
Qed.
End Audit.

Definition requests2 := [Dispatch tls direct HFH2Examples.get first;
                         Dispatch tls direct HFH2Examples.get second].
Definition captures k :=
  match protocol k, connection k, stream k with
  | H2, 0, 1 => Some (Two base 200 ok two)
  | H3, 1, 0 => Some (Three unextended no_hop 200 answer [B "x";B "y"] None)
  | _, _, _ => None
  end.
Definition lengths n := n = s_content_length.
Example paired : audited captures lengths requests2 [] both output.
Proof.
  constructor.
  - apply (release _ _ second [] both [(first,former)] done2).
    + apply (release _ _ first [second] both [] done1).
      * apply arrive; [|now left|intros [E|[]]; discriminate|eexists; split; reflexivity|].
        -- apply arrive; [|now right; left|auto|eexists; split; reflexivity|right; exact valid_second].
           apply (bind _ _ [first] [] [] second).
           ++ apply (bind _ _ [] [] [] first); [constructor| |auto].
              split; [unfold HFH2State.in_range; cbn; lia|reflexivity].
           ++ split; [reflexivity|cbn; lia].
           ++ intros [E|[]]. discriminate.
        -- right. exact (from_two first base 200 _ _ eq_refl ltac:(lia) valid_two).
      * now left.
      * split; reflexivity.
      * exact (proj1 (sent _ _ _ _ _ in_order first former (or_introl eq_refl))).
    + now right; left.
    + split; reflexivity.
    + exact (proj1 (sent _ _ _ _ _ in_order second latter (or_intror (or_introl eq_refl)))).
  - constructor; [exact (proj1 same_route)|]. constructor; [exact (proj2 same_route)|constructor].
  - reflexivity.
  - intros s [<-|[<-|[]]] o O; vm_compute in O; injection O as <-.
    + split; [reflexivity|]. split; [lia|]. exact valid_two.
    + split; [reflexivity|]. split; [lia|].
      split.
      * split; [exact answer_layout|]. exists (B "200").
        split; [reflexivity|]. split; [apply matchb_spec; reflexivity|].
        split; [reflexivity|]. lia.
      * split; [exact I|]. split; [now intros _|].
        split; [intros [E _]; discriminate|]. right.
        split; [unfold no_content; intuition (discriminate || lia)|].
        right. exact answer_declared.
  - intros s r [E|[E|[]]] o O; injection E as <- <-; vm_compute in O;
      injection O as <-; intros n ->; reflexivity.
Qed.

Example swapped_rejected :
  ~audited captures lengths requests2 [] both [(first,latter);(second,former)].
Proof.
  intros A. pose proof (no_substitution _ _ _ _ _ _ first latter
    (Two base 200 ok two) A (or_introl eq_refl) eq_refl) as [_ [E _]].
  discriminate.
Qed.

Theorem no_fault_substitute log policy ds q a h s chosen_reply emitted_reply :
  audited log policy ds q a h ->
  log (channel s) = Some (Fault chosen_reply) ->
  In (s,emitted_reply) h -> emitted_reply = chosen_reply.
Proof. intros R T I. exact (no_substitution _ _ _ _ _ _ _ _ _ R I T). Qed.
