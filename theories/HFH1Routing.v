(** RFC 9112 §§2.3, 3.2, 3.3. Request-target selection and effective
    authority are separate from rejecting missing or malformed Host. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFResource
  HFTargetUri HFH1SyntaxReview HFH1CoverageWire.
Import ListNotations String.StringSyntax.

Definition known_11 (configured : bool) (messages : list (nat * nat)) :=
  configured = true \/ exists minor, In (1,minor) messages /\ 1 <= minor.
Definition compatible {A : Type} configured messages (legacy : A -> Prop) (used : list A) :=
  known_11 configured messages \/ Forall legacy used.
Theorem only_10 {A : Type} messages (legacy : A -> Prop) used :
  Forall (fun v => v = (1,0)) messages ->
  compatible false messages legacy used -> Forall legacy used.
Proof.
  intros L [[H|[m [I M]]]|U]; [discriminate| |exact U].
  rewrite Forall_forall in L. specialize (L _ I). injection L as E. lia.
Qed.

Definition direct u :=
  (if is_nil (u_path u) then [x2f] else u_path u) ++ pre [x3f] (u_qry u).
Definition choose (proxy : bool) m u :=
  if bytes_eqb m s_CONNECT then tunnel_address u
  else if server_wide m u then Some [x2a]
  else Some (if proxy then print_ref u else direct u).
Definition outgoing proxy m u t :=
  choose proxy m u = Some t /\ target_ok strict m t = true /\
  (proxy = true -> m <> s_CONNECT -> server_wide m u = false ->
    matches absolute_form t /\ parse_ref t = u).
Theorem proxy_absolute m u t :
  outgoing true m u t -> m <> s_CONNECT -> server_wide m u = false ->
  t = print_ref u /\ matches absolute_form t /\ parse_ref t = u.
Proof.
  intros [E [_ H]] N W. split; [|auto]. unfold choose in E.
  destruct (bytes_eqb m s_CONNECT) eqn:C.
  - apply bytes_eqb_eq in C. contradiction.
  - rewrite W in E. congruence.
Qed.
Example no_authority :
  outgoing true (B "GET") (parse_ref (B "urn:a")) (B "urn:a").
Proof.
  split; [reflexivity|]. split; [vm_compute; reflexivity|].
  intros. split; [apply matchb_spec; vm_compute; reflexivity|reflexivity].
Qed.
Theorem last_options m t :
  m = s_OPTIONS -> u_path (parse_ref t) = [] -> u_qry (parse_ref t) = None ->
  choose false m (parse_ref t) = Some [x2a].
Proof. intros -> P Q. unfold choose,server_wide. rewrite P,Q. reflexivity. Qed.

(** The application decides whether to serve a parsed target.
    Parsing itself cannot be disabled for direct connections. *)
Definition absolute_input p m t :=
  m <> s_CONNECT /\ matches absolute_form t /\
  (forall rest, Spec.http_scheme t = Some rest ->
    matches (http_rest (userinfo_ok p)) rest).
Theorem direct_absolute cx p q :
  absolute_input p (req_method q) (req_target q) ->
  target_ok p (req_method q) (req_target q) = true /\
  target_of cx q = Some (parse_ref (req_target q)).
Proof.
  intros [N [A H]]. destruct (accepts_absolute p _ _ N A H) as [T F].
  split; [exact T|]. unfold target_of. now rewrite F.
Qed.

Definition host_gate minor fs status :=
  host_ok minor fs = false -> status = 400.
Definition received_host p x status :=
  forall m t minor fs data, Head p x (m,t,(1,minor)) fs data ->
    host_gate minor fs status.
Theorem reject_host p x status m t minor fs data :
  received_host p x status -> Head p x (m,t,(1,minor)) fs data ->
  (field_values s_host fs = [] /\ minor <> 0 \/
   1 < length (field_values s_host fs) \/
   exists h, In h (field_values s_host fs) /\ ~ matches host_value h) ->
  status = 400.
Proof.
  intros R H B. apply (R _ _ _ _ _ H). unfold host_ok. cbv zeta.
  destruct B as [[E N]|[M|[h [I N]]]].
  - rewrite E,(proj2 (Nat.eqb_neq _ _) N). reflexivity.
  - rewrite (proj2 (Nat.leb_gt _ _) M). reflexivity.
  - destruct (forallb _ _) eqn:A; [|now rewrite andb_false_r].
    apply forallb_forall with (x:=h) in A; [|exact I].
    exfalso. apply N. now apply matchb_spec.
Qed.

Definition supplied q :=
  let h := host_field q in
  if matchb host_value h then h else [].
Definition raw_authority q :=
  match form_of (req_method q) (req_target q) with
  | FAbsolute => u_auth (parse_ref (req_target q))
  | FAuthority => Some (req_target q)
  | _ => Some (supplied q) end.
Theorem invalid_empty q :
  ~ matches host_value (host_field q) -> supplied q = [].
Proof.
  unfold supplied. intros N. destruct (matchb _ _) eqn:E; [|reflexivity].
  exfalso. apply N. now apply matchb_spec.
Qed.
Definition configured (cx : inbound) (consistent : inbound -> bytes -> Prop) :=
  forall a, in_default cx = Some a ->
    matches host_value a /\ host_of a <> [] /\ consistent cx a.
Definition resolve cx consistent q result :=
  configured cx consistent /\ host_ok (snd (req_version q)) (req_fields q) = true /\
  target_of cx q = result.
Theorem named_fallback cx consistent q result :
  resolve cx consistent q result ->
  host_of (host_field q) = [] ->
  named_auth cx (host_field q) = None \/
  exists a, named_auth cx (host_field q) = Some a /\ consistent cx a.
Proof.
  intros [C _] H. unfold named_auth. rewrite H.
  destruct (in_default cx) as [a|] eqn:E; [right|now left].
  exists a. split; [reflexivity|exact (proj2 (proj2 (C _ E)))].
Qed.

From FvHttp Require Import Exec Facts.
Theorem no_space proxy m u t :
  outgoing proxy m u t -> Forall (fun b => is_lenient_ws b = false) t.
Proof.
  intros [_ [T _]]. destruct (form_ok _ _ _ T) as [F _].
  assert (A : alpha_ok not_lws (form_rule (form_of m t)) = true).
  { destruct (form_of m t); vm_compute; reflexivity. }
  pose proof (alpha_ok_sound _ _ _ A F) as H.
  rewrite Forall_forall in *. intros b I. apply negb_true_iff. exact (H _ I).
Qed.

Theorem valid_supplied minor q :
  host_ok minor (req_fields q) = true -> supplied q = host_field q.
Proof.
  unfold supplied,host_field,host_ok. cbv zeta.
  destruct (field_values _ _) as [|h [|k tail]]; try (intros; reflexivity).
  intros H. apply andb_true_iff in H as [_ H].
  cbn [forallb] in H. rewrite andb_true_r in H. now rewrite H.
Qed.
