(** The reference origin serves local representations without validators.
    Its only CONNECT destination is a built-in echo service. No DNS or
    outgoing connection is selected by untrusted input. *)
From Stdlib Require Import Strings.String List Bool Arith.
From FvHttp Require Import HFAuthority HFTargetUri HFOrigin HFResource Conditional HFConditional HFMethod HFProcessing.
From FvHttp Require Export RefCore.
From FvHttp Require HFIngress.
Import ListNotations.
Local Abbreviation B := list_byte_of_string.

Definition plain_link : channel unit unit := mkChannel tt 0 None [] false.
Definition site : HFAuthority.server (Addr:=unit) (Cert:=unit) :=
  mkServer (fun _ => true) (fun _ => false) (fun _ _ => false)
    (fun _ => mkIn None false None).
Definition destination q := HFAuthority.route site plain_link q.
Definition permitted_target q :=
  exists u i, target_of (mkIn None false None) q = Some u /\ HttpUri false u /\
    ident_of u = Some i /\ o_scheme (i_origin i) = Http.

Lemma target_served q : permitted_target q ->
  exists u i, destination q = VServe u i.
Proof.
  intros (u & i & T & U & I & H). exists u,i.
  unfold destination,HFAuthority.route. cbn [site sv_inbound].
  apply http_uri_ok_iff in U. rewrite T,U,I. unfold fit. rewrite H. reflexivity.
Qed.

Definition local_rep := mkRep true None None false.
Definition context q := mkCtx ROrigin 0 local_rep (fun _ => false) 200
  (fun _ => True) (B "REF") false false false (fun _ _ => UUnknown)
  (fun _ => false) 0 (req_target q) [].
Definition evaluate q := if admitb (context q) q then hf_eval (context q) q else PProceed false.
Theorem evaluation_ok q : Admit (context q) q ->
  exists v, Prec Should (context q) q S1 v /\ HFConditional.agrees (evaluate q) v.
Proof.
  intros H. apply admitb_spec in H. unfold evaluate. rewrite H.
  exists (v1 (context q) q). split; [apply prec_should_iff; reflexivity|apply hf_eval_verdict].
Qed.

Inductive problem := Bad | Misdirected | NotImplemented | Disallowed | NotModified
  | Failed | Expectation | Unsupported | Forbidden.
Definition code p :=
  match p with Bad => 400 | Misdirected => 421 | NotImplemented => 501
  | Disallowed => 405 | NotModified => 304 | Failed => 412 | Expectation => 417
  | Unsupported => 415 | Forbidden => 403 end.

Definition supported m := mem m [s_GET;s_HEAD;B "POST";s_CONNECT].
Definition coding_ok fs :=
  match map coding_name (list_elems (field_values s_transfer_encoding fs)) with
  | [] => true | [n] => bytes_eqb n s_chunked | _ => false end.
From FvHttp Require HFRepr.
Definition accepts_encoding n := bytes_eqb n (B "identity").
Definition content_ok fs := forallb accepts_encoding (HFRepr.codings Should fs).
Lemma refused_encoding q : content_ok (req_fields q) = false ->
  HFRepr.CodingRefused accepts_encoding q.
Proof.
  unfold content_ok, HFRepr.CodingRefused.
  induction (HFRepr.codings Should (req_fields q)) as [|n ns IH]; [discriminate|].
  cbn [forallb]. destruct (accepts_encoding n) eqn:E.
  - intros H. destruct (IH H) as (v & I & A). exists v. auto using in_cons.
  - intros _. exists n. split; [left; reflexivity|exact E].
Qed.

(** A CONNECT request that announces content.  [HFIngress.compatible]
    fails exactly here: the end of the message is where its framing puts
    it, not at the end of the head.  It is answered on its head alone and
    the connection ends, so no later octet is read as a message.  A length
    whose value is zero is no content, however it is spelt. *)
Definition connect_payload q :=
  bytes_eqb (req_method q) s_CONNECT &&
  (negb (is_nil_list (field_values s_transfer_encoding (req_fields q))) ||
   negb (forallb (fun d => decimal_value d =? 0)
           (cl_elems (field_values s_content_length (req_fields q))))).
Lemma payload_compatible q : connect_payload q = false <-> HFIngress.compatible q.
Proof.
  unfold connect_payload, HFIngress.compatible.
  destruct (bytes_eqb (req_method q) s_CONNECT) eqn:M; cbn [andb].
  - apply bytes_eqb_eq in M. rewrite orb_false_iff, !negb_false_iff, forallb_forall, Forall_forall.
    split.
    + intros [T Z] _. split; [now apply is_nil_list_true|]. intros d I. apply Nat.eqb_eq. auto.
    + intros C. destruct (C M) as [T Z]. rewrite T. split; [reflexivity|].
      intros d I. apply Nat.eqb_eq. auto.
  - split; [|reflexivity]. intros _ E. apply bytes_eqb_eq in E. congruence.
Qed.
Definition connection_close q cl := connect_payload q || cl.
(** A CONNECT that says "close" is refused as well: the server would have to
    close after its answer (RFC 9112 §9.6), and an answer 2xx opens the
    tunnel at once (RFC 9110 §9.3.6). *)
Definition policy q :=
  let fs := req_fields q in let m := req_method q in
  match destination q with
  | VReject st => Some (if st =? 421 then Misdirected else Bad)
  | VDrop => Some Bad
  | VServe _ _ =>
    if negb (supported m) then Some (if is_standard_method m then Disallowed else NotImplemented)
    else if bytes_eqb m s_CONNECT && (negb (bytes_eqb (req_target q) (B "a:80")) || says_close fs) then Some Forbidden
    else if connect_payload q then Some Bad
    else if negb (coding_ok fs) then Some NotImplemented
    else if negb (content_ok fs) then Some Unsupported
    else if negb (forallb (bytes_eqb s_100_continue) (elems_lower s_expect fs)) then Some Expectation
    else match evaluate q with PProceed _ => None | PNotModified => Some NotModified | PFailed => Some Failed end
  end.

Theorem policy_accept q : policy q = None ->
  exists u i, RouteOk Should site plain_link q (VServe u i) /\
    supported (req_method q) = true /\ coding_ok (req_fields q) = true /\
    exists b, evaluate q = PProceed b.
Proof.
  pose proof (route_ok Should site plain_link q) as H.
  fold (destination q) in H.
  unfold policy. destruct (destination q) as [u i| |]; try discriminate.
  destruct (supported _), (coding_ok _); cbn [negb];
    repeat match goal with |- context [if ?b then _ else _] => destruct b; try discriminate end;
    destruct (evaluate q); try discriminate; eauto 8.
Qed.
Lemma accepted_lasting q : policy q = None -> req_method q = s_CONNECT -> says_close (req_fields q) = false.
Proof.
  unfold policy. intros P M. rewrite M in P. destruct (destination q); try discriminate.
  change (supported s_CONNECT) with true in P. change (bytes_eqb s_CONNECT s_CONNECT) with true in P. cbn [negb andb] in P.
  destruct (says_close (req_fields q)); [rewrite orb_true_r in P; discriminate|reflexivity].
Qed.
