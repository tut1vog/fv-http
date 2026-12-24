(** * HF-I-B, request methods (HF12-HF15, RFC 9110 §9)

    The application decides what its resources do; the protocol says what
    a method asks for and which answers agree with what happened.  [app]
    is the application over an abstract state; three relations are kept
    apart:

    - [Asked s q s1]: the change the request asks for.  Safe and
      Idempotent (§9.2) are properties of this relation only;
    - [Effect lv s q s1 r]: the server applies the method, reaches [s1]
      and answers [r];
    - [MethodSem lv s q s' r]: [Effect] followed by side effects the
      client did not ask for (a log, a counter, a revision history).

    States are compared by what the resources show ([Same]), so a log may
    also grow inside a step.  HEAD is defined from GET ([HeadOf]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Exec Response H1Ser RSer Conditional Range Cache CacheMore Origin Server
  HFContext HFStatus.
Import ListNotations.

(** ** Classification (HF12, §9.2) *)

Record props := mkProps { c_safe : bool; c_idempotent : bool; c_cacheable : bool }.

Definition standard_methods : list bytes :=
  [s_GET; s_HEAD_c; s_POST_h; s_PUT_h; s_DELETE_h; s_CONNECT_c; s_OPTIONS_c; s_TRACE_c].
Definition is_standard_method (m : bytes) : bool := mem m standard_methods.

Definition is_safe (m : bytes) : bool := negb (unsafe m).

(** §9.2.3: caching semantics are defined for GET, HEAD and POST. *)
Definition standard_props (m : bytes) : props :=
  mkProps (is_safe m) (is_safe m || bytes_eqb m s_PUT_h || bytes_eqb m s_DELETE_h)
          (get_or_head m || bytes_eqb m s_POST_h).

(** An extension method is what its definition says (§16.1); nothing may
    be assumed of a method that is not known. *)
Definition classify (reg : bytes -> option props) (m : bytes) : props :=
  if is_standard_method m then standard_props m
  else match reg m with Some p => p | None => mkProps false false false end.

Theorem standard_table :
  map standard_props standard_methods =
  [mkProps true true true; mkProps true true true; mkProps false false true; mkProps false true false;
   mkProps false true false; mkProps false false false; mkProps true true false; mkProps true true false].
Proof. vm_compute. reflexivity. Qed.

(** The cache of [Cache] stores for GET and HEAD only, which is allowed. *)
Theorem stored_method_cacheable c m st q fs : may_store c m st q fs = true -> c_cacheable (standard_props m) = true.
Proof. intros H. apply store_only_get_head in H. cbn. rewrite H. reflexivity. Qed.

(** ** Applications *)

(** A representation: its data, and metadata as fields, validators
    included. *)
Record repr := mkRepr { p_data : bytes; p_fields : list field }.

(** What the resource owner configures, for PUT, OPTIONS and TRACE
    (HF26 to HF29). *)
Record rules (St : Type) := mkRules {
  r_consistent : St -> bytes -> repr -> Prop;  (* the constraints of a target hold of a representation, §9.3.4 *)
  r_known : bytes -> bool;                     (* fields recognized in a PUT, §9.3.4 *)
  r_partial_put : bytes -> bool;               (* the target supports partial PUT, §14.5 *)
  r_extends : bytes -> bool;                   (* by agreement, also one that appends or goes past the end *)
  r_moved : St -> request -> option bytes;     (* a PUT to be applied to this other resource instead, §9.3.4 *)
  r_options : St -> bytes -> list field;       (* fields, besides Allow, that show optional features, §9.3.7 *)
  r_sensitive : bytes -> bool;                 (* fields left out of a TRACE response, §9.3.8 *)
  r_read_image : bytes -> option request       (* the format of a TRACE response, as its reader decodes it *)
}.
Arguments r_consistent {St}. Arguments r_known {St}. Arguments r_partial_put {St}. Arguments r_moved {St}.
Arguments r_options {St}. Arguments r_sensitive {St}. Arguments r_extends {St}. Arguments r_read_image {St}. Arguments mkRules {St}.

Record app (St : Type) := mkApp {
  a_kind : server_kind;
  a_general : bool;                            (* a general-purpose server, §9.1 *)
  a_cur : St -> bytes -> option repr;          (* the selected representation of each resource *)
  a_target : request -> bytes;                 (* the target resource, §7.1 *)
  a_implemented : bytes -> bool;
  a_allow : St -> bytes -> list bytes;         (* methods the resource supports now, §10.2.1 *)
  a_defined : request -> repr;                 (* the state the content of a PUT defines *)
  a_put : St -> request -> repr -> Prop;       (* what may be stored for it, perhaps transformed *)
  a_act : St -> request -> St -> list bytes -> Prop;
                                               (* POST and extension methods: new state, resources created *)
  a_partial : St -> request -> St -> Prop;     (* where an action begun but not completed may leave things *)
  a_early : St -> request -> nat -> Prop;      (* it may end with this status before the method is looked at *)
  a_side : request -> St -> St -> Prop;        (* side effects nobody asked for *)
  a_sit : St -> request -> situation -> Prop;  (* reasons to refuse, §15.5, §15.6 *)
  a_temporary : St -> request -> bool;
  a_preferred : St -> request -> bool;
  a_reflect : request -> bytes;                (* the TRACE image of a request, sensitive fields left out *)
  a_resolve : bytes -> bytes -> option bytes;  (* a Location relative to a target *)
  a_rules : rules St;
  a_late : bytes -> bool                       (* fields only known once the content is generated, §9.3.2 *)
}.
Arguments a_kind {St}. Arguments a_general {St}. Arguments a_partial {St}. Arguments a_early {St}. Arguments a_cur {St}. Arguments a_target {St}. Arguments a_implemented {St}.
Arguments a_allow {St}. Arguments a_defined {St}. Arguments a_put {St}. Arguments a_act {St}. Arguments a_side {St}.
Arguments a_sit {St}. Arguments a_temporary {St}. Arguments a_preferred {St}. Arguments a_reflect {St}.
Arguments a_resolve {St}. Arguments a_rules {St}. Arguments a_late {St}.

(** HEAD is GET without the content. *)
Definition as_get (q : request) : request :=
  mkRequest s_GET (req_target q) (req_version q) (req_fields q) (req_body q) (req_trailers q).

Definition is_m (m : bytes) (q : request) : bool := bytes_eqb (req_method q) m.

Lemma is_m_eq m q : is_m m q = true <-> req_method q = m.
Proof. unfold is_m. apply bytes_eqb_eq. Qed.

Section Method.
Context {St : Type} (A : app St).

Definition Same (s s1 : St) : Prop := forall u, a_cur A s1 u = a_cur A s u.

(** Only the resource [t] changes, to [v]. *)
Definition SetAt (t : bytes) (v : option repr) (s s1 : St) : Prop :=
  a_cur A s1 t = v /\ forall u, u <> t -> a_cur A s1 u = a_cur A s u.

Lemma same_refl s : Same s s.
Proof. intros u. reflexivity. Qed.
Lemma same_trans a b c : Same a b -> Same b c -> Same a c.
Proof. intros H K u. rewrite (K u). apply H. Qed.
Lemma set_at_twice t v s a b : SetAt t v s a -> SetAt t v a b -> Same a b.
Proof.
  intros [H1 _] [H2 K2] u. destruct (bytes_eqb u t) eqn:E.
  - apply bytes_eqb_eq in E. subst. congruence.
  - apply K2. intros ->. assert (bytes_eqb t t = true) by (apply bytes_eqb_eq; reflexivity). congruence.
Qed.

(** ** What a method asks for *)

(** [d] with the octets from [a] to [z] replaced by [b]. *)
Definition splice (a z : nat) (b d : bytes) : bytes := firstn a d ++ b ++ skipn (S z) d.

Lemma splice_twice a z b d : a <= length d -> length b = S z - a -> a <= z ->
  splice a z b (splice a z b d) = splice a z b d.
Proof.
  intros H L O. unfold splice.
  assert (F : length (firstn a d) = a) by (rewrite length_firstn; lia).
  rewrite firstn_app, F, Nat.sub_diag, firstn_O, app_nil_r, firstn_firstn, Nat.min_id. f_equal. f_equal.
  rewrite app_assoc, skipn_app. rewrite skipn_all2 by (rewrite length_app, F; lia).
  rewrite length_app, F, L. replace (S z - (a + (S z - a))) with 0 by lia. reflexivity.
Qed.

(** §14.5: a partial PUT and the current representation, of [len] octets.
    RFC 9110 speaks of replacing a part, which is a range inside it; what
    a range at or past the end asks for is up to the agreement between
    client and server ([r_extends]), and a range that begins past the end
    would leave a gap, so it asks for nothing here. *)
Inductive place := PInside | PAppend | PExtend | PBeyond.
Definition place_of (a z len : nat) : place :=
  if z <? len then PInside else if a =? len then PAppend else if a <? len then PExtend else PBeyond.

(** The range, and the complete length it declares unless that is "*". *)
Definition put_range (q : request) : option (nat * nat * option nat) :=
  match field_values s_content_range (req_fields q) with
  | [v] => match parse_content_range v with
           | Some (CRSat a z l) => Some (a, z, Some l)
           | Some (CRSatU a z) => Some (a, z, None)
           | _ => None
           end
  | _ => None
  end.
Definition place_ok (extends : bool) (p : place) : bool :=
  match p with PInside => true | PAppend | PExtend => extends | PBeyond => false end.

(** A declared length is that of the representation the part belongs to:
    the one the PUT asks for, which inside the current one has its length. *)
Definition length_ok (z len : nat) (l : option nat) : bool :=
  match l with Some l => l =? Nat.max len (S z) | None => true end.

Definition patched (s : St) (q : request) : option repr :=
  match a_cur A s (a_target A q), put_range q with
  | Some c, Some (a, z, l) =>
      let len := length (p_data c) in
      if (a <=? z) && place_ok (r_extends (a_rules A) (a_target A q)) (place_of a z len) && length_ok z len l &&
         (length (req_body q) =? S z - a)
      then Some (mkRepr (splice a z (req_body q) (p_data c)) (p_fields c)) else None
  | _, _ => None
  end.

Lemma place_start e a z len : a <= z -> place_ok e (place_of a z len) = true -> a <= len.
Proof.
  unfold place_of. intros O. destruct (Nat.ltb_spec z len); [lia|]. destruct (Nat.eqb_spec a len); [lia|].
  destruct (Nat.ltb_spec a len); [lia|discriminate].
Qed.

Lemma splice_length a z b d : a <= length d -> length b = S z - a -> a <= z -> length (splice a z b d) = Nat.max (length d) (S z).
Proof. intros H L O. unfold splice. rewrite !length_app, length_firstn, length_skipn, L. lia. Qed.

Definition put_kind (q : request) : cr_req :=
  request_content_range (r_partial_put (a_rules A) (a_target A q)) (req_method q) (req_fields q).

(** The state a PUT asks for: the one its content defines, or, for a
    partial PUT the target supports, the current one with a part replaced. *)
Definition PutAsks (s : St) (q : request) (p : repr) : Prop :=
  match put_kind q with CRPartialPut => patched s q = Some p | _ => p = a_defined A q end.

(** Asked again, a PUT asks for the same state, partial or not. *)
Lemma put_asks_again s s1 q p p1 : PutAsks s q p -> a_cur A s1 (a_target A q) = Some p -> PutAsks s1 q p1 -> p1 = p.
Proof.
  unfold PutAsks. destruct (put_kind q); [congruence| |congruence].
  unfold patched. intros H C. rewrite C. destruct (a_cur A s (a_target A q)) as [c|]; [|discriminate].
  destruct (put_range q) as [[[a z] l]|]; [|discriminate]. cbv zeta in *.
  destruct (_ && _) eqn:E in H; [|discriminate].
  rewrite !andb_true_iff in E. destruct E as [[[E1 E2] _] E3]. apply Nat.leb_le in E1. apply Nat.eqb_eq in E3.
  apply (place_start _ _ _ _ E1) in E2.
  injection H as <-. cbn [p_data p_fields]. destruct (_ && _); [|discriminate].
  rewrite splice_twice by assumption. congruence.
Qed.

Definition Asked (s : St) (q : request) (s1 : St) : Prop :=
  if is_safe (req_method q) then Same s s1
  else if is_m s_PUT_h q then exists p, PutAsks s q p /\ SetAt (a_target A q) (Some p) s s1
  else if is_m s_DELETE_h q then SetAt (a_target A q) None s s1
  else exists created, a_act A s q s1 created.

(** §9.2.1, §9.2.2.  Neither mentions the response or the side effects. *)
Definition Safe (m : bytes) : Prop := forall s q s1, req_method q = m -> Asked s q s1 -> Same s s1.
Definition Idempotent (m : bytes) : Prop :=
  forall s q s1 s2, req_method q = m -> Asked s q s1 -> Asked s1 q s2 -> Same s1 s2.

Theorem safe_idempotent m : Safe m -> Idempotent m.
Proof. intros H s q s1 s2 M _ K. exact (H _ _ _ M K). Qed.

Theorem standard_safe m : is_safe m = true -> Safe m.
Proof. intros H s q s1 M K. unfold Asked in K. rewrite M, H in K. exact K. Qed.

Theorem standard_idempotent m : c_idempotent (standard_props m) = true -> Idempotent m.
Proof.
  cbn [standard_props c_idempotent]. intros H s q s1 s2 M K1 K2. unfold Asked, is_m in K1, K2. rewrite M in K1, K2.
  destruct (is_safe m); [exact K2|]. cbn [orb] in H.
  destruct (bytes_eqb m s_PUT_h).
  { destruct K1 as (p & P & X). destruct K2 as (p1 & P1 & X1). rewrite (put_asks_again _ _ _ _ _ P (proj1 X) P1) in X1.
    exact (set_at_twice _ _ _ _ _ X X1). } cbn [orb] in H. rewrite H in K1, K2.
  exact (set_at_twice _ _ _ _ _ K1 K2).
Qed.

(** What a registration promises of an extension method. *)
Definition RegOk (reg : bytes -> option props) : Prop :=
  forall m p, is_standard_method m = false -> reg m = Some p ->
    (c_safe p = true -> Safe m) /\ (c_idempotent p = true -> Idempotent m).

Theorem classify_sound reg m : RegOk reg ->
  (c_safe (classify reg m) = true -> Safe m) /\ (c_idempotent (classify reg m) = true -> Idempotent m).
Proof.
  intros R. unfold classify. destruct (is_standard_method m) eqn:M.
  - split; [apply standard_safe|apply standard_idempotent].
  - destruct (reg m) as [p|] eqn:E; [exact (R m p M E)|]. split; discriminate.
Qed.

(** [n] more identical requests. *)
Inductive Again (q : request) : nat -> St -> St -> Prop :=
| Ag_0 s : Again q 0 s s
| Ag_S n s s1 s2 : Asked s q s1 -> Again q n s1 s2 -> Again q (S n) s s2.

(** §9.2.2: the effect of several is the effect of one. *)
Theorem idempotent_repeat q : Idempotent (req_method q) ->
  forall n s s1 s2, Asked s q s1 -> Again q n s1 s2 -> Same s1 s2.
Proof.
  intros I. induction n as [|n IH]; intros s s1 s2 H R; inversion R; subst; [apply same_refl|].
  match goal with X : Asked s1 q _, Y : Again q n _ _ |- _ =>
    exact (same_trans _ _ _ (I _ _ _ _ eq_refl H X) (IH _ _ _ X Y)) end.
Qed.

(** ** What the server answers (HF13-HF15) *)

Definition facts_of (s : St) (q : request) : facts :=
  mkFacts (a_kind A) (a_implemented A (req_method q)) (a_allow A s (a_target A q))
    (fun c => a_sit A s q c \/
       (c = SNoRepresentation /\ a_cur A s (a_target A q) = None) \/
       (c = SBadRequest /\ req_method q = s_CONNECT_c /\ port_ok (req_target q) = false) \/
       (c = SBadRequest /\ req_method q = s_PUT_h /\ put_kind q = CR400))
    (a_temporary A s q) (a_preferred A s q).

Definition Served (s : St) (q : request) : Prop :=
  f_implemented (facts_of s q) = true /\ Allowed (facts_of s q) q.

(** ETag and Last-Modified: of the representation, or left out. *)
Definition validator_names : list bytes := [s_etag; s_last_modified].
Definition ValidatorsOf (p : repr) (r : resp) : Prop :=
  forall n, In n validator_names -> values n r = [] \/ values n r = field_values n (p_fields p).

(** A 2xx that says no more than that the method succeeded: 201, 202,
    203 and 206 say more. *)
Definition PlainOk (r : resp) : Prop := is_2xx (status r) = true /\ ~ In (status r) [201; 202; 203; 206].

(** §15.3.2: 201 names what was created, by Location or as the target. *)
Definition CreatedBy (t : bytes) (created : list bytes) (r : resp) : Prop :=
  match values s_location r with
  | [] => In t created
  | [v] => matchb uri_reference v = true /\ exists u, a_resolve A t v = Some u /\ In u created
  | _ => False
  end.

(** §10.2.1, §9.3.7. *)
Definition AllowIs (l : list bytes) (r : resp) : Prop :=
  values s_allow r <> [] /\ forall m, In m (list_elems (values s_allow r)) <-> In m l.

Definition asterisk : bytes := [x2a].

(** ** How far the server has gone

    A request may be answered before the method is looked at, or after it
    was dispatched to the resource; and a dispatched action may not have
    begun, be under way, or be complete. *)
Inductive stage := BeforeDispatch | Dispatched.
Inductive progress := NotStarted | InProgress | Completed.

(** The action carried out, as this application carries it out; compare
    [Asked]. *)
Definition Done (s : St) (q : request) (s1 : St) : Prop :=
  if is_safe (req_method q) then Same s s1
  else if is_m s_PUT_h q then exists p, a_put A s q p /\ SetAt (a_target A q) (Some p) s s1
  else if is_m s_DELETE_h q then SetAt (a_target A q) None s s1
  else exists created, a_act A s q s1 created.

Definition Reached (pr : progress) (s : St) (q : request) (s1 : St) : Prop :=
  match pr with NotStarted => Same s s1 | InProgress => a_partial A s q s1 | Completed => Done s q s1 end.

(** Error codes whose definition says that the request was not applied or
    that the server refuses to act on it: 401 "has not been applied", 403,
    407, 411, 413, 414, 415, 416, 426 (refusals), 405 and 501 (not
    supported), 505 (version refused), and 412, after which §13.1 forbids
    performing the method.  The other codes say nothing of the kind; what
    they leave behind is the application's. *)
Definition not_applied : list nat := [401; 403; 405; 407; 411; 412; 413; 414; 415; 416; 426; 501; 505].

(** §9.3.4: the constraints of the target hold of what a PUT stored, and
    a field the server does not recognize was not stored. *)
Definition PutFits (s1 : St) (q : request) (p : repr) : Prop :=
  r_consistent (a_rules A) s1 (a_target A q) p /\
  forall f, In f (p_fields p) -> In f (req_fields q ++ req_trailers q) -> r_known (a_rules A) (lower (fst f)) = true.

(** §9.3.7: the fields that show optional features. *)
Definition ShowsOptions (l : list field) (r : resp) : Prop :=
  forall n, field_values n l <> [] -> values n r = field_values n l.

(** §9.3.8: the request without the fields a server will not reflect. *)
Definition drop_sensitive (sens : bytes -> bool) (q : request) : request :=
  mkRequest (req_method q) (req_target q) (req_version q)
    (filter (fun f => negb (sens (lower (fst f)))) (req_fields q)) (req_body q)
    (filter (fun f => negb (sens (lower (fst f)))) (req_trailers q)).

(** The image does not depend on those fields, and whoever knows its
    format reads the rest of the request from it.  "message/http" is one
    format ([message_http]). *)
Definition ReflectOk (q : request) : Prop :=
  a_reflect A q = a_reflect A (drop_sensitive (r_sensitive (a_rules A)) q) /\
  exists q', r_read_image (a_rules A) (a_reflect A q) = Some q' /\ req_sim (drop_sensitive (r_sensitive (a_rules A)) q) q'.

(** One rule for each way of answering a method other than HEAD.  A
    conditional or partial answer (206, 304, 412, 416) is added by
    [HFProcessing]. *)
Inductive Answers (lv : level) (s : St) (q : request) : St -> resp -> Prop :=
| A_get p s1 r : req_method q = s_GET -> Served s q -> a_cur A s (a_target A q) = Some p -> Same s s1 ->
    status r = 200 \/ (status r = 204 /\ p_data p = []) -> rbody r = p_data p -> ValidatorsOf p r ->
    (lv = Should -> forall n, In n validator_names -> values n r = field_values n (p_fields p)) ->
    Answers lv s q s1 r
| A_get_transformed p s1 r : req_method q = s_GET -> Served s q -> a_cur A s (a_target A q) = Some p -> Same s s1 ->
    a_kind A = KProxy -> status r = 203 -> Answers lv s q s1 r
| A_put p s1 r : req_method q = s_PUT_h -> Served s q -> a_put A s q p -> SetAt (a_target A q) (Some p) s s1 ->
    match a_cur A s (a_target A q) with None => status r = 201 | Some _ => status r = 200 \/ status r = 204 end ->
    LocationOk r ->
    (* §9.3.4: a validator tells the client that its data was stored as it is *)
    (forall n, In n validator_names -> values n r <> [] ->
       p_data p = req_body q /\ values n r = field_values n (p_fields p)) ->
    (* what is stored fits the target, after a transformation or a new configuration ([s1]) *)
    (lv = Should -> PutFits s1 q p) -> Answers lv s q s1 r
| A_delete s1 r : req_method q = s_DELETE_h -> Served s q -> SetAt (a_target A q) None s s1 -> PlainOk r ->
    (lv = Should -> status r = 200 \/ status r = 204) -> Answers lv s q s1 r
| A_accepted pr s1 r : is_safe (req_method q) = false -> req_method q <> s_CONNECT_c -> Served s q ->
    (* accepted, not completed; whether it has begun, §15.3.3 does not say *)
    pr <> Completed -> Reached pr s q s1 -> status r = 202 -> Answers lv s q s1 r
| A_act created s1 r : req_method q = s_POST_h \/ is_standard_method (req_method q) = false -> Served s q ->
    a_act A s q s1 created ->
    PlainOk r \/ (status r = 201 /\ created <> [] /\ CreatedBy (a_target A q) created r) ->
    (lv = Should -> req_method q = s_POST_h -> created <> [] -> status r = 201 /\ OneLocation r) ->
    Answers lv s q s1 r
| A_see_other created s1 r : req_method q = s_POST_h -> Served s q -> a_act A s q s1 created ->
    status r = 303 -> RedirectOk lv (facts_of s q) (req_method q) r -> Answers lv s q s1 r
| A_options s1 r : req_method q = s_OPTIONS_c -> Served s q -> Same s s1 -> PlainOk r ->
    (lv = Should -> req_target q <> asterisk -> AllowIs (a_allow A s (a_target A q)) r) ->
    (lv = Should -> ShowsOptions (r_options (a_rules A) s (a_target A q)) r) -> Answers lv s q s1 r
| A_trace s1 r : req_method q = s_TRACE_c -> Served s q -> Same s s1 -> PlainOk r ->
    (lv = Should -> status r = 200 /\ rbody r = a_reflect A q /\ ReflectOk q) -> Answers lv s q s1 r
| A_connect s1 r : req_method q = s_CONNECT_c -> Served s q -> Same s s1 ->
    port_ok (req_target q) = true -> is_2xx (status r) = true -> Answers lv s q s1 r
| A_redirect s1 r : Same s s1 -> RedirectOk lv (facts_of s q) (req_method q) r -> Answers lv s q s1 r
| A_error pr s1 r : ErrorOk lv (facts_of s q) q r -> (status r = 416 -> req_method q = s_GET) ->
    Reached pr s q s1 -> (In (status r) not_applied -> pr = NotStarted) ->
    (pr <> NotStarted -> Served s q /\ is_safe (req_method q) = false) ->
    (* a 4xx "cannot be fulfilled"; a server may fail after the action is complete *)
    (is_4xx (status r) = true -> pr <> Completed) -> Answers lv s q s1 r.

(** §9.1: an unknown method SHOULD get 501, a known one the target does
    not support 405.  This is about a request that was dispatched. *)
Definition RefusalCode (s : St) (q : request) (r : resp) : Prop :=
  (a_implemented A (req_method q) = false -> status r = 501) /\
  (a_implemented A (req_method q) = true -> ~ Allowed (facts_of s q) q -> status r = 405) /\
  (* §14.5 *)
  (req_method q = s_PUT_h -> Served s q -> r_moved (a_rules A) s q = None -> put_kind q = CR400 -> status r = 400).

(** §9.3.4: a PUT the server wants applied to another resource gets an
    appropriate redirect: one that a client follows by repeating the PUT.
    303 asks for a retrieval instead, 300 offers a choice, and a code the
    client may not know is read as 300 ([moved_keeps_put]). *)
Definition put_redirects : list nat := [301; 302; 307; 308].
Definition MovedOk (s : St) (q : request) (r : resp) : Prop :=
  forall u, req_method q = s_PUT_h -> Served s q -> r_moved (a_rules A) s q = Some u ->
    In (status r) put_redirects /\ forall v, values s_location r = [v] -> a_resolve A (a_target A q) v = Some u.

(** Ended early: a redirect or an error, for a reason that does not
    involve the method, and nothing was done. *)
Definition StageOk (d : stage) (lv : level) (s : St) (q : request) (s1 : St) (r : resp) : Prop :=
  match d with
  | BeforeDispatch => a_early A s q (status r) /\ 300 <= status r /\ status r <> 405 /\ status r <> 501 /\ Same s s1
  | Dispatched => MovedOk s q r /\ (lv = Should -> RefusalCode s q r)
  end.

(** §9.1: a general-purpose server implements GET and HEAD; a special one
    need not. *)
Definition ServerOk : Prop :=
  a_general A = true -> a_implemented A s_GET = true /\ a_implemented A s_HEAD_c = true.

Definition Core (lv : level) (s : St) (q : request) (s1 : St) (r : resp) : Prop :=
  Answers lv s q s1 r /\ Framed (req_method q) r /\ ServerOk /\ exists d, StageOk d lv s q s1 r.

(** §9.3.2, §8.6: the response to HEAD, from the one GET would get.  The
    fields a status code obliges the server to send stay. *)
Definition code_fields : list bytes := map snd required_table.
Definition HeadOf (lv : level) (g r : resp) : Prop :=
  status r = status g /\ Framed s_HEAD_c r /\
  (values s_content_length r = [] \/ cl_ok (rfields r) (rbody g) = true) /\
  (forall n, In n code_fields -> values n r = values n g) /\
  (lv = Should -> forall n, n <> s_content_length -> n <> s_transfer_encoding ->
     values n r = values n g \/ (a_late A n = true /\ values n r = [])).

Definition Effect (lv : level) (s : St) (q : request) (s1 : St) (r : resp) : Prop :=
  if is_m s_HEAD_c q then exists g, Core lv s (as_get q) s1 g /\ HeadOf lv g r else Core lv s q s1 r.

Definition MethodSem (lv : level) (s : St) (q : request) (s' : St) (r : resp) : Prop :=
  exists s1, Effect lv s q s1 r /\ a_side A q s1 s'.

(** ** Consequences *)

Ltac meth := match goal with
  | H : req_method ?q = _, K : req_method ?q = _ |- _ => rewrite H in K; discriminate K
  | H : req_method ?q = _, K : is_safe (req_method ?q) = false |- _ => rewrite H in K; discriminate K
  | H : req_method ?q = _, K : _ \/ is_standard_method (req_method ?q) = false |- _ =>
      rewrite H in K; destruct K; discriminate
  end.

Lemma answers_obeys a b s q s1 r : obeys a b -> Answers a s q s1 r -> Answers b s q s1 r.
Proof.
  intros O H. destruct (obeys_facts a b O) as (_ & _ & F). inversion H; subst.
  - eapply A_get; eauto.
  - eapply A_get_transformed; eauto.
  - eapply A_put; eauto.
  - eapply A_delete; eauto.
  - eapply A_accepted; eauto.
  - eapply A_act; eauto.
  - eapply A_see_other; eauto using redirect_obeys.
  - eapply A_options; eauto.
  - eapply A_trace; eauto.
  - eapply A_connect; eauto.
  - eapply A_redirect; eauto using redirect_obeys.
  - eapply A_error; eauto using error_obeys.
Qed.

Theorem effect_obeys a b s q s1 r : obeys a b -> Effect a s q s1 r -> Effect b s q s1 r.
Proof.
  intros O. destruct (obeys_facts a b O) as (_ & _ & F). unfold Effect, Core, HeadOf.
  destruct (is_m s_HEAD_c q).
  - intros (g & (H1 & H2 & H3 & d & H4) & K1 & K2 & K3 & K4 & K5). exists g.
    apply (answers_obeys _ _ _ _ _ _ O) in H1. split; [|auto 12]. repeat (split; [assumption|]).
    exists d. destruct d; cbn in *; [auto|]. destruct H4. auto.
  - intros (H1 & H2 & H3 & d & H4). apply (answers_obeys _ _ _ _ _ _ O) in H1. repeat (split; [assumption|]).
    exists d. destruct d; cbn in *; [auto|]. destruct H4. auto.
Qed.

Theorem effect_framed lv s q s1 r : Effect lv s q s1 r -> Framed (req_method q) r.
Proof.
  unfold Effect, Core, HeadOf. destruct (is_m s_HEAD_c q) eqn:M.
  - apply is_m_eq in M. rewrite M. intros (g & _ & _ & F & _). exact F.
  - tauto.
Qed.

(** A safe method, whatever the answer, changes no resource by itself;
    [a_side] is not constrained. *)
Lemma answers_safe lv s q s1 r : is_safe (req_method q) = true -> Answers lv s q s1 r -> Same s s1.
Proof.
  intros Z H. inversion H; subst; try assumption;
    try (match goal with E : req_method q = _ |- _ => rewrite E in Z; discriminate Z end); try congruence.
  - match goal with X : _ \/ is_standard_method _ = false |- _ => destruct X as [E|E] end; [rewrite E in Z; discriminate|].
    exfalso. revert E Z. unfold is_standard_method, is_safe, unsafe, get_or_head, mem, standard_methods. cbn [existsb].
    destruct (bytes_eqb (req_method q) s_GET), (bytes_eqb (req_method q) s_HEAD_c),
      (bytes_eqb (req_method q) s_OPTIONS_c), (bytes_eqb (req_method q) s_TRACE_c);
      rewrite ?orb_true_r; intros E Z; first [discriminate E|discriminate Z].
  - destruct pr; [assumption| |];
      match goal with X : _ <> NotStarted -> _ |- _ => destruct (X ltac:(discriminate)) as [_ X']; congruence end.
Qed.

Theorem safe_effect lv s q s1 r : is_safe (req_method q) = true -> Effect lv s q s1 r -> Same s s1.
Proof.
  intros Z. unfold Effect, Core. destruct (is_m s_HEAD_c q).
  - intros (g & (H & _) & _). exact (answers_safe lv s (as_get q) s1 g eq_refl H).
  - intros (H & _). exact (answers_safe _ _ _ _ _ Z H).
Qed.

Lemma effect_core lv s q s1 r : req_method q <> s_HEAD_c -> Effect lv s q s1 r -> Core lv s q s1 r.
Proof. intros N. unfold Effect. destruct (is_m s_HEAD_c q) eqn:M; [apply is_m_eq in M; congruence|auto]. Qed.

Lemma not_2xx r : is_2xx (status r) = true -> 200 <= status r < 300.
Proof. unfold is_2xx. intros H. apply andb_true_iff in H as [H K]. apply Nat.leb_le in H. apply Nat.ltb_lt in K. lia. Qed.

Lemma redirect_not_2xx lv f m r : RedirectOk lv f m r -> is_2xx (status r) = true -> False.
Proof. intros (H & _) K. apply not_2xx in K. lia. Qed.
Lemma error_not_2xx lv f q r : ErrorOk lv f q r -> is_2xx (status r) = true -> False.
Proof. intros (H & _) K. apply not_2xx in K. lia. Qed.

Ltac no2 := match goal with
  | X : RedirectOk _ _ _ _, Y : is_2xx _ = true |- _ => destruct (redirect_not_2xx _ _ _ _ X Y)
  | X : ErrorOk _ _ _ _, Y : is_2xx _ = true |- _ => destruct (error_not_2xx _ _ _ _ X Y)
  end.

(** The answers are final responses: [HFStatus.Replies] puts the interim
    ones before them. *)
Lemma answers_final lv s q s1 r : Answers lv s q s1 r -> 200 <= status r < 600.
Proof.
  intros H. inversion H; subst;
    repeat match goal with
    | X : RedirectOk _ _ _ _ |- _ => destruct X as (? & _)
    | X : ErrorOk _ _ _ _ |- _ => destruct X as (? & _)
    | X : PlainOk _ |- _ => destruct X as [? _]
    | X : is_2xx _ = true |- _ => apply not_2xx in X
    | X : _ /\ _ |- _ => destruct X
    | X : status r = _ \/ _ |- _ => destruct X
    | X : PlainOk _ \/ _ |- _ => destruct X
    | X : match ?c with _ => _ end |- _ => destruct c
    end; lia.
Qed.

Theorem effect_final lv s q s1 r : Effect lv s q s1 r -> 200 <= status r < 600 /\ Replies q [r].
Proof.
  intros H. assert (F : 200 <= status r < 600).
  { unfold Effect, Core, HeadOf in H. destruct (is_m s_HEAD_c q).
    - destruct H as (g & (H & _) & E & _). rewrite E. exact (answers_final _ _ _ _ _ H).
    - destruct H as (H & _). exact (answers_final _ _ _ _ _ H). }
  split; [exact F|]. apply R_final; [exact F|]. exact (effect_framed _ _ _ _ _ H).
Qed.

(** §9.3.1: a 200 to GET is the current representation. *)
Theorem get_200 lv s q s1 r : req_method q = s_GET -> Effect lv s q s1 r -> status r = 200 ->
  exists p, a_cur A s (a_target A q) = Some p /\ rbody r = p_data p /\ ValidatorsOf p r.
Proof.
  intros M H E. apply effect_core in H; [|rewrite M; discriminate]. destruct H as (H & _).
  assert (Z : is_2xx (status r) = true) by (rewrite E; reflexivity).
  inversion H; subst; try meth; try no2; try congruence. eauto.
Qed.

(** §9.3.2, §8.6. *)
Theorem head_like_get lv s q s1 r : req_method q = s_HEAD_c -> Effect lv s q s1 r ->
  rbody r = [] /\ exists g, Effect lv s (as_get q) s1 g /\ status r = status g /\
    (values s_content_length r = [] \/ cl_ok (rfields r) (rbody g) = true).
Proof.
  intros M. unfold Effect at 1. rewrite (proj2 (is_m_eq _ _) M). intros (g & G & E & F & L & _). split.
  - apply (fr_empty _ _ F). left. unfold bodiless, no_body. change (bytes_eqb s_HEAD_c s_HEAD) with true.
    cbn [orb]. apply orb_true_r.
  - exists g. auto.
Qed.

(** §9.3.4: 201 exactly when the target had no representation; and after
    any success but 202 the target has one that may stand for the
    content. *)
Theorem put_success lv s q s1 r : req_method q = s_PUT_h -> Effect lv s q s1 r ->
  is_2xx (status r) = true -> status r <> 202 ->
  (status r = 201 <-> a_cur A s (a_target A q) = None) /\
  exists p, a_put A s q p /\ SetAt (a_target A q) (Some p) s s1 /\
    (values s_etag r <> [] \/ values s_last_modified r <> [] -> p_data p = req_body q).
Proof.
  intros M H Z N. apply effect_core in H; [|rewrite M; discriminate]. destruct H as (H & _).
  inversion H; subst; try meth; try no2; try congruence.
  split.
  - destruct (a_cur A s (a_target A q)); [|tauto]. split; [|discriminate].
    match goal with X : _ \/ _ |- _ => destruct X; congruence end.
  - exists p. split; [assumption|]. split; [assumption|].
    match goal with X : forall n, In n validator_names -> _ |- _ => intros [V|V]; [apply (X s_etag)|apply (X s_last_modified)] end;
      cbn; auto.
Qed.

(** §9.3.5: after a success other than 202 the target is gone. *)
Theorem delete_success lv s q s1 r : req_method q = s_DELETE_h -> Effect lv s q s1 r ->
  is_2xx (status r) = true -> status r <> 202 -> SetAt (a_target A q) None s s1.
Proof.
  intros M H Z N. apply effect_core in H; [|rewrite M; discriminate]. destruct H as (H & _).
  inversion H; subst; try meth; try no2; try congruence; assumption.
Qed.

(** §9.3.3: POST never gets 206, 304 or 416. *)
Theorem post_exceptions lv s q s1 r : req_method q = s_POST_h -> Effect lv s q s1 r ->
  status r <> 206 /\ status r <> 304 /\ status r <> 416.
Proof.
  intros M H. apply effect_core in H; [|rewrite M; discriminate]. destruct H as (H & _).
  inversion H; subst; try meth.
  - repeat split; congruence.
  - match goal with X : PlainOk r \/ _ |- _ => destruct X as [[P1 P2]|(P1 & _)] end.
    + apply not_2xx in P1. repeat split; try lia. intros E. apply P2. rewrite E. cbn. auto.
    + repeat split; congruence.
  - repeat split; congruence.
  - match goal with X : RedirectOk _ _ _ _ |- _ => destruct X as (P1 & P2 & _) end. repeat split; lia.
  - match goal with X : ErrorOk _ _ _ _ |- _ => destruct X as (P1 & _) end. repeat split; try lia.
    intros E. match goal with X : status r = 416 -> _ |- _ => pose proof (X E) as P2 end. rewrite M in P2. discriminate.
Qed.

(** §9.3.6: a success is a tunnel, without content or framing fields; and
    a CONNECT to an invalid port never succeeds. *)
Theorem connect_success lv s q s1 r : req_method q = s_CONNECT_c -> Effect lv s q s1 r -> is_2xx (status r) = true ->
  mode_after (req_method q) r = MTunnel /\ rbody r = [] /\
  values s_content_length r = [] /\ values s_transfer_encoding r = [] /\ port_ok (req_target q) = true.
Proof.
  intros M H Z. pose proof (effect_framed _ _ _ _ _ H) as F.
  apply effect_core in H; [|rewrite M; discriminate]. destruct H as (H & _).
  assert (T : tunnel (req_method q) (status r) = true).
  { unfold tunnel. rewrite M. change (bytes_eqb s_CONNECT_c s_CONNECT) with true. unfold is_2xx in Z. cbn [andb].
    rewrite Z. reflexivity. }
  split.
  { unfold mode_after. rewrite T. destruct (Nat.eqb_spec (status r) 101) as [E|_]; [|reflexivity].
    rewrite E in Z. discriminate. }
  split. { apply (fr_empty _ _ F). left. unfold bodiless. rewrite T. reflexivity. }
  destruct (fr_no_length _ _ F) as [L1 L2]. { unfold no_cl. rewrite T. reflexivity. }
  split; [exact L1|]. split; [exact L2|]. inversion H; subst; try meth; try no2; try congruence.
Qed.

(** §9.1: a method that is not implemented or not allowed never
    succeeds; with the SHOULDs the code is fixed, unless the server
    stopped before it looked at the method. *)
Theorem refused lv s q s1 r : req_method q <> s_HEAD_c -> Effect lv s q s1 r -> ~ Served s q ->
  is_2xx (status r) = false /\
  (lv = Should -> status r = 501 \/ status r = 405 \/ a_early A s q (status r)).
Proof.
  intros M H N. apply effect_core in H; [|exact M]. destruct H as (H & _ & _ & d & C). split.
  - destruct (is_2xx (status r)) eqn:Z; [exfalso|reflexivity]. inversion H; subst; try contradiction; no2.
  - intros L. destruct d; [right; right; apply C|]. destruct (proj2 C L) as (C1 & C2 & _).
    destruct (a_implemented A (req_method q)) eqn:I; [right; left|left; auto].
    apply C2; [reflexivity|]. intros X. apply N. split; [exact I|exact X].
Qed.

(** §9.1: a general-purpose server never answers that it does not know GET
    or HEAD. *)
Theorem general_knows_get lv s q s1 r : a_general A = true -> Effect lv s q s1 r ->
  a_implemented A s_GET = true /\ a_implemented A s_HEAD_c = true.
Proof.
  intros G. unfold Effect, Core. destruct (is_m s_HEAD_c q).
  - intros (g & (_ & _ & X & _) & _). exact (X G).
  - intros (_ & _ & X & _). exact (X G).
Qed.

(** ** When the resources are known to be as they were (§15.5, §13.1)

    By what the code says, or because the server stopped early.  There is
    no such theorem for 4xx in general: [error_may_leave_traces]. *)
Theorem not_applied_same lv s q s1 r : Effect lv s q s1 r -> In (status r) not_applied -> Same s s1.
Proof.
  intros H I. destruct (is_safe (req_method q)) eqn:Z; [exact (safe_effect _ _ _ _ _ Z H)|].
  apply effect_core in H; [|intros X; rewrite X in Z; discriminate]. destruct H as (H & _).
  assert (E : 400 <= status r) by (cbn in I; repeat (destruct I as [<-|I]; [lia|]); destruct I).
  inversion H; subst; try assumption;
    try (match goal with X : PlainOk _ |- _ => destruct X as [X' _]; apply not_2xx in X'; lia end);
    try (match goal with X : is_2xx _ = true |- _ => apply not_2xx in X; lia end);
    try (exfalso; repeat match goal with X : status r = _ \/ _ |- _ => destruct X | X : status r = _ /\ _ |- _ => destruct X end; lia).
  - exfalso. match goal with X : match ?c with _ => _ end |- _ => destruct c; [destruct X|]; lia end.
  - exfalso. match goal with X : PlainOk _ \/ _ |- _ => destruct X as [[X' _]|(X' & _)]; [apply not_2xx in X'|]; lia end.
  - match goal with X : In _ not_applied -> pr = _ |- _ => rewrite (X I) in * end. assumption.
Qed.

(** §15.3.3: 202 says accepted and not completed, no more. *)
Theorem accepted_not_completed lv s q s1 r : Effect lv s q s1 r -> status r = 202 ->
  exists pr, pr <> Completed /\ Reached pr s q s1.
Proof.
  intros H E. unfold Effect in H. destruct (is_m s_HEAD_c q) eqn:M.
  - destruct H as (g & (H & _) & S & _). apply is_m_eq in M. exists NotStarted. split; [discriminate|].
    exact (answers_safe lv s (as_get q) s1 g eq_refl H).
  - destruct H as (H & _). assert (Z : is_2xx (status r) = true) by (rewrite E; reflexivity).
    inversion H; subst; try no2; try (exists NotStarted; split; [discriminate|assumption]); eauto;
      exfalso;
      repeat match goal with
      | X : PlainOk _ |- _ => destruct X as [_ X']; apply X'; rewrite E; cbn; auto 6
      | X : PlainOk _ \/ _ |- _ => destruct X
      | X : status r = _ /\ _ |- _ => destruct X
      | X : match ?c with _ => _ end |- _ => destruct c
      | X : status r = _ \/ _ |- _ => destruct X
      end; congruence.
Qed.

(** ** What is asked and what is done (§9.2.2, §9.3.4)

    [Asked] is the client's intent; [Done] is what this application does.
    They meet as far as the application stores what it was sent. *)
Theorem success_done lv s q s1 r : req_method q = s_PUT_h \/ req_method q = s_DELETE_h ->
  Effect lv s q s1 r -> is_2xx (status r) = true -> status r <> 202 -> Done s q s1.
Proof.
  intros [M|M] H Z N; unfold Done, is_m; rewrite M; cbn [is_safe].
  - destruct (put_success _ _ _ _ _ M H Z N) as (_ & p & P & X & _). exists p. auto.
  - exact (delete_success _ _ _ _ _ M H Z N).
Qed.

(** Stored as sent: exactly what was asked. *)
Theorem done_as_asked s q s1 : (forall p, a_put A s q p -> PutAsks s q p) -> Done s q s1 -> Asked s q s1.
Proof.
  intros D. unfold Done, Asked. destruct (is_safe _); [auto|]. destruct (is_m s_PUT_h q); [|auto].
  intros (p & P & X). eauto.
Qed.

(** Stored transformed (§9.3.4 allows it): what was asked, up to the
    transformation, on the same resource and no other. *)
Theorem done_up_to (R : repr -> repr -> Prop) s q s1 : req_method q = s_PUT_h ->
  (forall p, a_put A s q p -> exists p0, PutAsks s q p0 /\ R p0 p) -> Done s q s1 ->
  exists p0 p, PutAsks s q p0 /\ R p0 p /\ SetAt (a_target A q) (Some p) s s1.
Proof. intros M D. unfold Done, is_m. rewrite M. cbn. intros (p & P & X). destruct (D p P) as (p0 & D1 & D2). eauto. Qed.

(** A transformation that gives the same result when the same content is
    stored again. *)
Definition Stable (q : request) : Prop := forall s s1 p p1,
  a_put A s q p -> SetAt (a_target A q) (Some p) s s1 -> a_put A s1 q p1 -> p1 = p.

(** Then PUT is idempotent in fact, not only in intent.  DELETE always is.
    Without it only the intent is: [unstable_put]. *)
Theorem done_idempotent s q s1 s2 : req_method q = s_PUT_h /\ Stable q \/ req_method q = s_DELETE_h ->
  Done s q s1 -> Done s1 q s2 -> Same s1 s2.
Proof.
  unfold Done, is_m. intros [[M T]|M]; rewrite M; cbn.
  - intros (p & P & X) (p1 & P1 & X1). rewrite (T _ _ _ _ P X P1) in X1. exact (set_at_twice _ _ _ _ _ X X1).
  - apply set_at_twice.
Qed.

(** §9.3.2, §15.5: what a code obliges the server to send is there in the
    response to HEAD too. *)
Theorem effect_required lv s q s1 r : Effect lv s q s1 r -> Required r.
Proof.
  assert (C : forall k t, Core lv s k s1 t -> Required t).
  { intros k t (H & _). pose proof (answers_final _ _ _ _ _ H) as F.
    assert (P : is_2xx (status t) = true -> Required t).
    { intros X n I. apply not_2xx in X. unfold required_table in I. cbn [In] in I.
      repeat (destruct I as [I|I]; [apply (f_equal fst) in I; cbn [fst] in I; lia|]). destruct I. }
    inversion H; subst; try (match goal with X : RedirectOk _ _ _ _ |- _ => exact (redirect_required _ _ _ _ X) end);
      try (match goal with X : ErrorOk _ _ _ _ |- _ => apply X end); apply P;
      repeat match goal with
      | X : PlainOk _ |- _ => exact (proj1 X)
      | X : PlainOk _ \/ _ |- _ => destruct X
      | X : _ /\ _ |- _ => destruct X
      | X : match ?c with _ => _ end |- _ => destruct c
      | X : status _ = _ \/ _ |- _ => destruct X
      end; try assumption; match goal with X : status _ = _ |- _ => rewrite X; reflexivity end. }
  unfold Effect. destruct (is_m s_HEAD_c q); [|apply C].
  intros (g & G & E & _ & _ & K & _) n I. pose proof (C _ _ G n) as X. rewrite E in I.
  rewrite K; [exact (X I)|]. apply in_map_iff. exists (status g, n). auto.
Qed.

(** ** There is always an answer *)

(** What the application has to be able to do. *)
Record AppOk : Prop := mkAppOk {
  ok_server : ServerOk;
  (* a PUT is stored so that it fits, or there is a reason to refuse it *)
  ok_put : forall s q, (exists p s1, a_put A s q p /\ SetAt (a_target A q) (Some p) s s1 /\ PutFits s1 q p) \/
             a_sit A s q SConflict \/ a_sit A s q SMediaType;
  ok_moved : forall s q u, r_moved (a_rules A) s q = Some u ->
             exists v, a_resolve A (a_target A q) v = Some u /\ matchb uri_reference v = true;
  ok_options : forall s u n, In n [s_allow; s_content_type; s_content_length; s_transfer_encoding] ->
             field_values n (r_options (a_rules A) s u) = [];
  (* a request it can reflect, or a reason to refuse it *)
  ok_reflect : forall s q, ReflectOk q \/ a_sit A s q SBadRequest;
  ok_delete : forall s q, exists s1, SetAt (a_target A q) None s s1;
  ok_act : forall s q, exists created s1, a_act A s q s1 created /\
             (created <> [] -> exists u v, In u created /\ a_resolve A (a_target A q) v = Some u /\ matchb uri_reference v = true);
  ok_allow : forall s u m, In m (a_allow A s u) -> list_elems [m] = [m]
}.

Lemma list_elems_app a b : list_elems (a ++ b) = list_elems a ++ list_elems b.
Proof. unfold list_elems. rewrite flat_map_app, map_app, filter_app. reflexivity. Qed.

(** One line for each method; one empty line when there is none. *)
Definition allow_lines (l : list bytes) : list bytes := match l with [] => [[]] | _ => l end.
Lemma allow_lines_some l : allow_lines l <> [].
Proof. destruct l; discriminate. Qed.
Lemma allow_elems l : (forall m, In m l -> list_elems [m] = [m]) -> list_elems (allow_lines l) = l.
Proof.
  intros H. destruct l as [|m0 l0]; [reflexivity|]. cbn [allow_lines]. revert H. generalize (m0 :: l0). clear. intros l H.
  induction l as [|m l IH]; [reflexivity|]. change (m :: l) with ([m] ++ l). rewrite list_elems_app.
  rewrite (H m (or_introl eq_refl)), IH; [reflexivity|]. intros k K. apply H. right. exact K.
Qed.

(** *** Fit to be sent (HF-F26)

    [Wire r]: the fields of [r] are legal field lines and lists, and those
    about the connection, the length and the path (Via, §7.6.3) are left
    to who writes the message.  [AppWire]: what the application has to supply for that, all
    of it about its own data in the state [s]. *)
Definition wire_free : list bytes := [s_te_n; s_connection; s_upgrade; s_content_length; s_transfer_encoding; [x76; x69; x61]; s_date].
Definition Wire (r : resp) : Prop :=
  forallb field_ok (rfields r) = true /\ sender_lists_ok (rfields r) = true /\
  (forall n, In n wire_free -> field_values n (rfields r) = []) /\ status r <> 426.
Record AppWire (s : St) : Prop := mkAppWire {
  aw_fields : forall u p, a_cur A s u = Some p -> forallb field_ok (p_fields p) = true;
  aw_allow : forall u m, In m (a_allow A s u) -> matchb token m = true;
  aw_options : forall u, Wire (mkResp 200 (r_options (a_rules A) s u) [])
}.

(** An octet string of visible characters is a field value. *)
Definition visible (b : byte) : bool := matchb field_vchar [b] && negb (is_sp_htab b).
Lemma visible_value w : Forall (fun b => visible b = true) w -> matchb field_line_rest w = true /\ trim w = w.
Proof.
  intros H. split.
  - apply matchb_spec. change w with ([] ++ w). apply MSeq; [apply MStarNil|]. rewrite <- (app_nil_r w). apply MSeq; [|apply MStarNil].
    induction H as [|b l X _ IH]; [apply MStarNil|]. apply andb_true_iff in X as [X _]. change (b :: l) with ([b] ++ l). apply MStarCons; [|exact IH].
    rewrite <- (app_nil_r [b]). apply MSeq; [apply matchb_spec; exact X|]. apply MAltR. constructor.
  - assert (H' : Forall (fun b => is_sp_htab b = false) w).
    { eapply Forall_impl; [|exact H]. intros b X. apply andb_true_iff in X as [_ X]. apply negb_true_iff in X. exact X. }
    assert (LT : forall u, Forall (fun b => is_sp_htab b = false) u -> ltrim u = u) by (intros u X; destruct X as [|b u X _]; [reflexivity|cbn [ltrim]; rewrite X; reflexivity]).
    unfold trim, rtrim. rewrite (LT w H'), (LT (rev w)) by (apply Forall_rev; exact H'). apply rev_involutive.
Qed.
Lemma visible_rule g w : alpha_ok visible g = true -> matchb g w = true -> matchb field_line_rest w = true /\ trim w = w.
Proof. intros G M. apply visible_value. apply matchb_spec in M. exact (alpha_ok_sound visible g w G M). Qed.
Lemma visible_field n g w : matchb field_name n = true -> alpha_ok visible g = true -> matchb g w = true -> field_ok (n, w) = true.
Proof.
  intros N G M. destruct (visible_rule g w G M) as [X Y]. unfold field_ok. cbn [fst snd]. rewrite N, X, Y. cbn [andb]. apply bytes_eqb_eq. reflexivity.
Qed.

Lemma wire_none st b : st <> 426 -> Wire (mkResp st [] b).
Proof. intros N. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|exact N]. Qed.
Lemma wire_location st v b : matchb uri_reference v = true -> st <> 426 -> Wire (mkResp st [(s_location, v)] b).
Proof.
  intros M N. split; [|split; [reflexivity|split; [|exact N]]].
  - cbn [rfields forallb]. rewrite (visible_field _ uri_reference v) by (exact M || vm_compute; reflexivity). reflexivity.
  - intros n I. cbn in I. repeat (destruct I as [<-|I]; [reflexivity|]). destruct I.
Qed.
Lemma token_elem m : matchb token m = true -> full_line m = true.
Proof.
  unfold full_line.
  intros M. assert (S1 : split_list m = [m]).
  { apply matchb_spec in M. pose proof (alpha_ok_sound (fun b => negb (byte_eqb b COMMA || byte_eqb b x22)) token m ltac:(vm_compute; reflexivity) M) as F.
    clear M. unfold split_list. induction F as [|b u H _ IH]; [reflexivity|]. cbn [split_list_aux].
    apply negb_true_iff, orb_false_iff in H as [H1 H2]. rewrite H1, H2, IH. reflexivity. }
  rewrite S1. cbn [forallb]. rewrite (proj2 (visible_rule token m ltac:(vm_compute; reflexivity) M)).
  destruct m; [vm_compute in M; discriminate M|reflexivity].
Qed.
(** Two sets of fields go together when no list is in both: a blank line
    is a whole list, not a part of one. *)
Definition apart (fs gs : list field) : Prop := forall n, In n sl_list_names -> field_values n fs = [] \/ field_values n gs = [].
Lemma apart_right fs gs : (forall n, In n sl_list_names -> field_values n gs = []) -> apart fs gs.
Proof. intros H n I. right. exact (H n I). Qed.
Lemma wire_app st fs gs b b1 b2 : apart fs gs -> Wire (mkResp st fs b1) -> Wire (mkResp st gs b2) -> Wire (mkResp st (fs ++ gs) b).
Proof.
  intros AP (A1 & A2 & A3 & A4) (B1 & B2 & B3 & _). cbn [rfields status] in *. unfold sender_lists_ok, no_empty_elems, cc_delta_ok in *.
  apply andb_true_iff in A2 as [A2 A5], B2 as [B2 B5]. split; [|split; [|split; [|exact A4]]]; cbn [rfields].
  - rewrite forallb_app, A1, B1. reflexivity.
  - assert (FA : forall T (P : T -> bool) l1 l2, forallb P l1 = true -> forallb P l2 = true -> forallb P (l1 ++ l2) = true)
      by (intros T P l1 l2 X Y; rewrite forallb_app, X, Y; reflexivity).
    unfold sender_lists_ok, no_empty_elems, cc_delta_ok. apply andb_true_iff. split.
    { apply forallb_forall. intros n I. rewrite forallb_forall in A2, B2. rewrite H1Ser.field_values_app.
      destruct (AP n I) as [E|E]; rewrite E; [exact (B2 n I)|rewrite app_nil_r; exact (A2 n I)]. }
    rewrite H1Ser.field_values_app. exact (FA _ _ _ _ A5 B5).
  - intros n I. rewrite H1Ser.field_values_app, A3, B3 by exact I. reflexivity.
Qed.
Lemma wire_status st st' fs b b' : Wire (mkResp st fs b) -> st' <> 426 -> Wire (mkResp st' fs b').
Proof. intros (X1 & X2 & X3 & _) N. split; [exact X1|]. split; [exact X2|]. split; [exact X3|exact N]. Qed.
(** Fields may be left out. *)
Lemma field_values_filter_sub g n fs v : In v (field_values n (filter g fs)) -> In v (field_values n fs).
Proof.
  unfold field_values. intros I. apply in_map_iff in I as (f & <- & I). apply filter_In in I as [I E]. apply filter_In in I as [I _].
  apply in_map. apply filter_In. auto.
Qed.
Lemma lines_ok_filter g n fs : list_lines_ok n (field_values n fs) = true -> list_lines_ok n (field_values n (filter g fs)) = true.
Proof.
  unfold list_lines_ok. intros H. apply orb_true_iff in H as [H|H].
  - apply orb_true_iff. left. apply forallb_forall. intros v I. rewrite forallb_forall in H. exact (H v (field_values_filter_sub g n fs v I)).
  - destruct (field_values n fs) as [|v [|? ?]] eqn:E; try discriminate H.
    assert (L : length (field_values n (filter g fs)) <= 1).
    { change 1 with (length [v]). rewrite <- E. unfold field_values. rewrite !length_map. clear. induction fs as [|f l IH]; [auto|].
      cbn [filter]. destruct (g f); cbn [filter]; destruct (bytes_eqb (lower (fst f)) n); cbn [length]; lia. }
    destruct (field_values n (filter g fs)) as [|w [|? ?]] eqn:F; [reflexivity| |cbn in L; lia].
    assert (J : In w [v]) by (rewrite <- E; apply (field_values_filter_sub g); rewrite F; left; reflexivity).
    destruct J as [<-|[]]. rewrite H. apply orb_true_r.
Qed.
Lemma empties_filter g fs : no_empty_elems fs = true -> no_empty_elems (filter g fs) = true.
Proof. unfold no_empty_elems. rewrite !forallb_forall. intros H n I. exact (lines_ok_filter g n fs (H n I)). Qed.
Lemma wire_filter g st fs b b' : Wire (mkResp st fs b) -> Wire (mkResp st (filter g fs) b').
Proof.
  intros (X1 & X2 & X3 & X4). cbn [rfields status] in *.
  assert (FF : forall P : field -> bool, forallb P fs = true -> forallb P (filter g fs) = true).
  { intros P H. apply forallb_forall. intros f I. apply filter_In in I as [I _]. rewrite forallb_forall in H. exact (H f I). }
  unfold sender_lists_ok, no_empty_elems, cc_delta_ok in X2. apply andb_true_iff in X2 as [X2 X5].
  split; [exact (FF _ X1)|]. split; [|split; [|exact X4]]; cbn [rfields].
  - unfold sender_lists_ok, no_empty_elems, cc_delta_ok. apply andb_true_iff. split; [exact (empties_filter g fs X2)|]. apply forallb_forall. intros v I. apply field_values_filter_sub in I.
    rewrite forallb_forall in X5. exact (X5 v I).
  - intros n I. destruct (field_values n (filter g fs)) as [|v l] eqn:E; [reflexivity|]. exfalso.
    assert (J : In v (field_values n fs)) by (apply (field_values_filter_sub g); rewrite E; left; reflexivity).
    rewrite (X3 n I) in J. exact J.
Qed.

(** Of a representation, only the validators. *)
Definition is_validator (f : field) : bool := bytes_eqb (lower (fst f)) s_etag || bytes_eqb (lower (fst f)) s_last_modified.
Lemma validators_none fs n : bytes_eqb s_etag n = false -> bytes_eqb s_last_modified n = false -> field_values n (filter is_validator fs) = [].
Proof.
  intros N1 N2. unfold field_values. induction fs as [|f l IH]; [reflexivity|]. cbn [filter].
  destruct (is_validator f) eqn:Kf; [|exact IH]. cbn [filter]. unfold is_validator in Kf. apply orb_true_iff in Kf.
  destruct Kf as [E|E]; apply bytes_eqb_eq in E; rewrite E; [rewrite N1|rewrite N2]; exact IH.
Qed.
Lemma wire_validators st fs b : forallb field_ok fs = true -> st <> 426 -> Wire (mkResp st (filter is_validator fs) b).
Proof.
  intros F N. split; [|split; [|split; [|exact N]]]; cbn [rfields].
  - apply forallb_forall. intros f I. apply filter_In in I as [I _]. rewrite forallb_forall in F. exact (F f I).
  - unfold sender_lists_ok, no_empty_elems, cc_delta_ok. apply andb_true_iff. split.
    + apply forallb_forall. intros n I. rewrite validators_none; [reflexivity| |];
        (cbn in I; repeat (destruct I as [<-|I]; [reflexivity|]); destruct I).
    + rewrite validators_none by reflexivity. reflexivity.
  - intros n I. cbn in I. repeat (destruct I as [<-|I]; [apply validators_none; reflexivity|]). destruct I.
Qed.

Definition allow_resp (st : nat) (l : list bytes) (b : bytes) : resp := mkResp st (map (pair s_allow) (allow_lines l)) b.

Lemma allow_values n st l b : values n (allow_resp st l b) = if bytes_eqb s_allow n then allow_lines l else [].
Proof.
  unfold values, allow_resp. cbn [rfields]. generalize (allow_lines l). intros k. unfold field_values.
  induction k as [|x k IH]; [destruct (bytes_eqb s_allow n); reflexivity|]. cbn [map filter fst].
  change (lower s_allow) with s_allow. destruct (bytes_eqb s_allow n); cbn; rewrite IH; reflexivity.
Qed.

Lemma allow_is s u st b : AppOk -> AllowIs (a_allow A s u) (allow_resp st (a_allow A s u) b).
Proof.
  intros K. unfold AllowIs. rewrite allow_values. change (bytes_eqb s_allow s_allow) with true. cbv iota.
  split; [apply allow_lines_some|]. rewrite allow_elems; [tauto|]. apply (ok_allow K).
Qed.

Lemma allow_values_pair l n : field_values n (map (pair s_allow) l) = if bytes_eqb s_allow n then l else [].
Proof.
  unfold field_values. induction l as [|x k IH]; [destruct (bytes_eqb s_allow n); reflexivity|]. cbn [map filter fst].
  change (lower s_allow) with s_allow. destruct (bytes_eqb s_allow n); cbn; rewrite IH; reflexivity.
Qed.
(** Also when no method is allowed: the one blank line (HF-D9). *)
Lemma wire_allow s u st b : AppWire s -> st <> 426 -> Wire (allow_resp st (a_allow A s u) b).
Proof.
  intros W N. pose proof (aw_allow s W u) as T. unfold allow_resp. split; [|split; [|split; [|exact N]]]; cbn [rfields].
  - destruct (a_allow A s u) as [|m l]; [vm_compute; reflexivity|]. apply forallb_forall. intros f I. apply in_map_iff in I as (k & <- & I).
    apply (visible_field _ token k); [vm_compute; reflexivity|vm_compute; reflexivity|exact (T k I)].
  - unfold sender_lists_ok. apply andb_true_iff. split.
    + apply forallb_forall. intros n _. rewrite allow_values_pair. destruct (bytes_eqb s_allow n) eqn:E; [|reflexivity]. apply bytes_eqb_eq in E. subst n.
      destruct (a_allow A s u) as [|m l]; [reflexivity|]. unfold list_lines_ok. apply orb_true_iff. left. apply forallb_forall. intros k I. exact (token_elem k (T k I)).
    + unfold cc_delta_ok. rewrite allow_values_pair. reflexivity.
  - intros n I. rewrite allow_values_pair. cbn in I. repeat (destruct I as [<-|I]; [reflexivity|]). destruct I.
Qed.

Lemma answers_err lv s q r : ErrorOk lv (facts_of s q) q r -> status r <> 416 -> Answers lv s q s r.
Proof.
  intros E N. apply A_error with (pr := NotStarted); try assumption; try congruence; try discriminate.
Qed.

Ltac srv := split; [apply ok_server; assumption|exists Dispatched; split; [auto|intros _; auto]].
Ltac ct := first [reflexivity|rewrite allow_values; reflexivity|match goal with F : forall n, _ -> _ -> field_values n _ = [] |- _ => apply F; reflexivity end].

Ltac wr := lazymatch goal with
  | |- _ -> Wire (allow_resp _ (a_allow A ?s ?u) _) => intros W0; apply wire_allow; [exact W0|discriminate]
  | |- _ -> Wire (mkResp _ [] _) => intros _; apply wire_none; try destruct (a_cur _ _ _); discriminate
  | |- _ -> Wire (mkResp _ [(s_location, _)] _) => intros _; apply wire_location; [assumption|discriminate]
  | C : a_cur A ?s ?u = Some ?p |- _ => intros W0; apply wire_validators; [exact (aw_fields s W0 u p C)|discriminate]
  end.

Lemma core_nonempty s q : AppOk -> req_method q <> s_HEAD_c -> exists s1 r, values s_content_type r = [] /\ (AppWire s -> Wire r) /\ Core Should s q s1 r.
Proof.
  intros K M.
  assert (Bare : forall st, 400 <= st < 600 -> Framed (req_method q) (mkResp st [] note)).
  { intros st L. apply framed_bare; [reflexivity|reflexivity|]. cbn [status]. intros [B|B]; [|lia].
    rewrite bodiless_error in B; [discriminate|exact M|lia]. }
  destruct (a_implemented A (req_method q)) eqn:I.
  2:{ exists s, (mkResp 501 [] note). split; [ct|]. split; [wr|]. split; [|split; [apply Bare; lia|]].
      - apply answers_err; [|discriminate]. split; [cbn; lia|]. split; [left; exact I|].
        split; [|intros _ _; discriminate]. apply plain_fields; [reflexivity|discriminate].
      - split; [apply ok_server; assumption|]. exists Dispatched. split; [intros u _ [X _]; cbn in X; congruence|].
        intros _. split; [reflexivity|]. split; [congruence|]. intros _ [X _]. cbn in X. congruence. }
  destruct (mem (req_method q) (a_allow A s (a_target A q))) eqn:W.
  2:{ assert (N : ~ Allowed (facts_of s q) q) by (intros X; unfold Allowed in X; cbn [facts_of f_allow] in X; apply mem_In in X; congruence).
      exists s, (allow_resp 405 (a_allow A s (a_target A q)) note). split; [ct|]. split; [wr|]. split; [|split].
      - apply answers_err; [|discriminate]. split; [cbn; lia|]. split; [split; [exact I|exact N]|].
        split; [|intros _ _; discriminate]. assert (V : AllowIs (a_allow A s (a_target A q)) (allow_resp 405 (a_allow A s (a_target A q)) note)) by (apply allow_is; exact K).
        split; [|split; [discriminate|split; [intros _; exact V|repeat split; intros; discriminate]]].
        intros n In1. unfold required_table in In1. cbn [In] in In1.
        repeat (destruct In1 as [In1|In1]; [pose proof (f_equal fst In1) as E1; pose proof (f_equal snd In1) as E2;
          cbn [fst snd status allow_resp] in E1, E2; try discriminate E1; subst n; exact (proj1 V)|]). destruct In1.
      - apply framed_bare; [rewrite allow_values; reflexivity|rewrite allow_values; reflexivity|].
        cbn [status allow_resp]. intros [B|B]; [|discriminate]. rewrite bodiless_error in B; [discriminate|exact M|lia].
      - split; [apply ok_server; assumption|]. exists Dispatched. split; [intros u _ [_ X]; destruct (N X)|].
        intros _. split; [congruence|]. split; [reflexivity|]. intros _ [_ X]. destruct (N X). }
  assert (V : Served s q) by (split; [exact I|apply mem_In; exact W]).
  assert (R0 : forall r, (req_method q = s_PUT_h -> r_moved (a_rules A) s q = None -> put_kind q = CR400 -> status r = 400) ->
                RefusalCode s q r).
  { intros r X. split; [congruence|]. split; [intros _ Y; destruct (Y (proj2 V))|auto]. }
  destruct (is_m s_PUT_h q) eqn:MP; [apply is_m_eq in MP|].
  { assert (Err : forall st c, situation_of st = c -> In c [SConflict; SMediaType; SBadRequest] ->
        f_sit (facts_of s q) c -> 400 <= st < 500 -> st <> 413 -> st <> 416 ->
        existsb (fun p => fst p =? st) required_table = false -> Answers Should s q s (mkResp st [] note)).
    { intros st c E Ic F L N1 N2 T. apply answers_err; [|exact N2]. split; [cbn [status]; lia|]. cbn [status].
      split; [rewrite E; cbn in Ic; destruct Ic as [<-|[<-|[<-|[]]]]; exact F|].
      split; [|intros _ _; discriminate]. apply plain_fields; [exact T|exact N1]. }
    destruct (r_moved (a_rules A) s q) as [u|] eqn:MV.
    { destruct (ok_moved K _ _ _ MV) as (v & U1 & U2). exists s, (mkResp 307 [(s_location, v)] []).
      split; [ct|]. split; [wr|]. split; [|split; [apply framed_bare; reflexivity|split; [apply ok_server; exact K|exists Dispatched; split]]].
      - apply A_redirect; [apply same_refl|]. assert (O : OneLocation (mkResp 307 [(s_location, v)] [])) by (exists v; auto).
        split; [cbn; lia|]. repeat (split; [discriminate|]). split; [right; exact O|]. split; [auto|]. split; [auto|discriminate].
      - intros w _ _ W2. split; [cbn; auto|]. intros v0 V0. change [v] with [v] in V0. unfold values in V0. cbn in V0.
        injection V0 as <-. congruence.
      - intros _. apply R0. congruence. }
    assert (Mv : forall r, MovedOk s q r) by (intros r u _ _ X; congruence).
    destruct (put_kind q) eqn:PK.
    3:{ exists s, (mkResp 400 [] note). split; [ct|]. split; [wr|]. split; [|split; [apply Bare; lia|srv]].
        apply (Err 400 SBadRequest); try reflexivity; try lia; [cbn; auto|]. right; right; right. auto. }
    all: assert (R : forall r, RefusalCode s q r) by (intros r; apply R0; congruence);
      destruct (ok_put K s q) as [(p & s1 & P & X & Y)|[Z|Z]];
      [|exists s, (mkResp 409 [] note); split; [ct|]; split; [wr|]; split; [|split; [apply Bare; lia|srv]];
        apply (Err 409 SConflict); try reflexivity; try lia; [cbn; auto|left; exact Z]
       |exists s, (mkResp 415 [] note); split; [ct|]; split; [wr|]; split; [|split; [apply Bare; lia|srv]];
        apply (Err 415 SMediaType); try reflexivity; try lia; [cbn; auto|left; exact Z]];
      exists s1, (mkResp (match a_cur A s (a_target A q) with None => 201 | Some _ => 204 end) [] []);
      (split; [ct|]; split; [wr|]); (split; [|split; [apply framed_bare; reflexivity|srv]]);
      (eapply A_put; eauto; [destruct (a_cur A s (a_target A q)); cbn; auto|left; reflexivity|]);
      intros n _ N; destruct (N eq_refl). }
  assert (NP : req_method q <> s_PUT_h) by (intros X; apply is_m_eq in X; congruence).
  assert (R : forall r, RefusalCode s q r) by (intros r; apply R0; congruence).
  assert (Mv : forall r, MovedOk s q r) by (intros r u X; congruence).
  destruct (is_m s_GET q) eqn:MG; [apply is_m_eq in MG|].
  { destruct (a_cur A s (a_target A q)) as [p|] eqn:C.
    - set (keep := is_validator).
      assert (FV : forall n, In n validator_names -> field_values n (filter keep (p_fields p)) = field_values n (p_fields p)).
      { intros n Hn. unfold field_values. induction (p_fields p) as [|f l IH]; [reflexivity|]. cbn [filter].
        destruct (keep f) eqn:Kf; cbn [filter].
        - destruct (bytes_eqb (lower (fst f)) n); cbn [map]; rewrite IH; reflexivity.
        - rewrite IH. destruct (bytes_eqb (lower (fst f)) n) eqn:En; [|reflexivity]. apply bytes_eqb_eq in En.
          unfold keep, is_validator in Kf. rewrite En in Kf. destruct Hn as [<-|[<-|[]]]; discriminate Kf. }
      assert (FN : forall n, bytes_eqb s_etag n = false -> bytes_eqb s_last_modified n = false ->
                     field_values n (filter keep (p_fields p)) = [])
        by (intros n N1 N2; exact (validators_none _ n N1 N2)).
      exists s, (mkResp 200 (filter keep (p_fields p)) (p_data p)). split; [ct|]. split; [wr|]. split; [|split; [|srv]].
      + eapply A_get; eauto using same_refl. intros n Hn. right. exact (FV n Hn).
      + apply framed_bare; [apply FN; reflexivity|apply FN; reflexivity|]. rewrite MG. intros [B|B]; discriminate B.
    - exists s, (mkResp 404 [] note). split; [ct|]. split; [wr|]. split; [|split; [apply Bare; lia|srv]].
      apply answers_err; [|discriminate]. split; [cbn; lia|].
      split; [left; right; left; auto|]. split; [|intros _ _; discriminate]. apply plain_fields; [reflexivity|discriminate]. }
  destruct (is_m s_DELETE_h q) eqn:MD; [apply is_m_eq in MD|].
  { destruct (ok_delete K s q) as (s1 & X). exists s1, (mkResp 204 [] []).
    split; [ct|]. split; [wr|]. split; [|split; [apply framed_bare; reflexivity|srv]]. apply A_delete; auto.
    split; [reflexivity|]. cbn. intuition discriminate. }
  destruct (is_m s_OPTIONS_c q) eqn:MO; [apply is_m_eq in MO|].
  { set (al := a_allow A s (a_target A q)). set (os := r_options (a_rules A) s (a_target A q)).
    assert (OF : forall n, values n (mkResp 200 (rfields (allow_resp 200 al []) ++ os) []) =
                   values n (allow_resp 200 al []) ++ field_values n os).
    { intros n. unfold values. cbn [rfields]. apply field_values_app. }
    assert (ON : forall n, In n [s_allow; s_content_type; s_content_length; s_transfer_encoding] -> field_values n os = [])
      by (intros n; apply (ok_options K)).
    exists s, (mkResp 200 (rfields (allow_resp 200 al []) ++ os) []).
    split; [rewrite OF, allow_values, ON by (cbn; auto); reflexivity|]. split; [intros W0; apply wire_app with (b1 := []) (b2 := []);
      [intros n _; destruct (bytes_eqb s_allow n) eqn:E; [right; apply bytes_eqb_eq in E; subst n; apply ON; cbn; auto|left; cbn [rfields allow_resp]; rewrite allow_values_pair, E; reflexivity]|exact (wire_allow s (a_target A q) 200 [] W0 ltac:(discriminate))|exact (aw_options s W0 (a_target A q))]|]. split; [|split; [|srv]].
    - apply A_options; auto using same_refl; [split; [reflexivity|cbn; intuition discriminate]| |].
      + intros _ _. pose proof (allow_is s (a_target A q) 200 [] K) as X. unfold AllowIs in *.
        rewrite OF, (ON s_allow), app_nil_r by (cbn; auto). exact X.
      + intros _ n Hn. rewrite OF, allow_values. destruct (bytes_eqb s_allow n) eqn:E; [|reflexivity].
        apply bytes_eqb_eq in E. subst n. destruct Hn. apply ON. cbn. auto.
    - apply framed_bare; [rewrite OF, allow_values, ON by (cbn; auto); reflexivity|
        rewrite OF, allow_values, ON by (cbn; auto 6); reflexivity|reflexivity]. }
  destruct (is_m s_TRACE_c q) eqn:MT; [apply is_m_eq in MT|].
  { destruct (ok_reflect K s q) as [RO|Z].
    2:{ exists s, (mkResp 400 [] note). split; [ct|]. split; [wr|]. split; [|split; [apply Bare; lia|srv]].
        apply answers_err; [|discriminate]. split; [cbn; lia|].
        split; [left; exact Z|]. split; [|intros _ _; discriminate]. apply plain_fields; [reflexivity|discriminate]. }
    exists s, (mkResp 200 [] (a_reflect A q)). split; [ct|]. split; [wr|]. split; [|split; [|srv]].
    - apply A_trace; auto using same_refl. split; [reflexivity|cbn; intuition discriminate].
    - apply framed_bare; [reflexivity|reflexivity|]. rewrite MT. intros [B|B]; discriminate B. }
  destruct (is_m s_CONNECT_c q) eqn:MC; [apply is_m_eq in MC|].
  { destruct (port_ok (req_target q)) eqn:PO.
    - exists s, (mkResp 200 [] []). split; [ct|]. split; [wr|]. split; [|split; [apply framed_bare; reflexivity|srv]].
      apply A_connect; auto using same_refl.
    - exists s, (mkResp 400 [] note). split; [ct|]. split; [wr|]. split; [|split; [apply Bare; lia|srv]].
      apply answers_err; [|discriminate]. split; [cbn; lia|].
      split; [right; right; left; auto|]. split; [|intros _ _; discriminate]. apply plain_fields; [reflexivity|discriminate]. }
  assert (MA : req_method q = s_POST_h \/ is_standard_method (req_method q) = false).
  { destruct (is_m s_POST_h q) eqn:MS; [left; apply is_m_eq; exact MS|right]. unfold is_m in *.
    unfold is_standard_method, mem, standard_methods. cbn [existsb]. rewrite MG, MP, MD, MO, MT, MC, MS.
    destruct (bytes_eqb (req_method q) s_HEAD_c) eqn:H; [apply bytes_eqb_eq in H; congruence|reflexivity]. }
  destruct (ok_act K s q) as (cr & s1 & X & Y). destruct cr as [|c cr].
  - exists s1, (mkResp 204 [] []). split; [ct|]. split; [wr|]. split; [|split; [apply framed_bare; reflexivity|srv]].
    eapply A_act; eauto; [left; split; [reflexivity|cbn; intuition discriminate]|congruence].
  - destruct Y as (u & v & U1 & U2 & U3); [discriminate|]. exists s1, (mkResp 201 [(s_location, v)] []).
    split; [ct|]. split; [wr|]. split; [|split; [apply framed_bare; reflexivity|srv]]. eapply A_act; eauto.
    + right. split; [reflexivity|]. split; [discriminate|]. unfold CreatedBy. change (values s_location _) with [v].
      split; [exact U3|]. exists u. auto.
    + intros _ _ _. split; [reflexivity|]. exists v. auto.
Qed.

(** Every request has an answer that obeys every SHOULD. *)
Theorem effect_nonempty s q : AppOk -> exists s1 r, values s_content_type r = [] /\ (AppWire s -> Wire r) /\ Effect Should s q s1 r.
Proof.
  intros K. unfold Effect. destruct (is_m s_HEAD_c q) eqn:M.
  - destruct (core_nonempty s (as_get q) K) as (s1 & g & CT & WG & G); [discriminate|]. exists s1.
    assert (F : exists fs, (AppWire s -> Wire (mkResp (status g) fs [])) /\ forall n, field_values n fs = if bytes_eqb n s_content_length || bytes_eqb n s_transfer_encoding then [] else values n g).
    { exists (filter (fun f => negb (bytes_eqb (lower (fst f)) s_content_length || bytes_eqb (lower (fst f)) s_transfer_encoding)) (rfields g)).
      split; [intros W0; apply wire_filter with (b := rbody g); destruct g; exact (WG W0)|].
      intros n. clear. unfold values, field_values. induction (rfields g) as [|f l IH]; [destruct (_ || _); reflexivity|].
      cbn [filter]. destruct (bytes_eqb (lower (fst f)) n) eqn:E.
      - apply bytes_eqb_eq in E. rewrite E. destruct (_ || _); cbn [negb]; [exact IH|]. cbn [filter]. rewrite E.
        replace (bytes_eqb n n) with true by (symmetry; apply bytes_eqb_eq; reflexivity). cbn [map]. rewrite IH. reflexivity.
      - destruct (bytes_eqb (lower (fst f)) s_content_length || _); cbn [negb]; [exact IH|]. cbn [filter]. rewrite E. exact IH. }
    destruct F as (fs & WF & F). exists (mkResp (status g) fs []).
    split; [unfold values; cbn [rfields]; rewrite F; exact CT|]. split; [exact WF|]. exists g. split; [exact G|].
    split; [reflexivity|]. split; [apply framed_bare; [apply F|apply F|reflexivity]|]. split; [left; apply F|].
    split.
    + intros n Hn. unfold values at 1. cbn [rfields]. rewrite F. cbn in Hn. repeat (destruct Hn as [<-|Hn]; [reflexivity|]). destruct Hn.
    + intros _ n Hn Ht. unfold values at 1 3. cbn [rfields]. rewrite F.
      destruct (bytes_eqb n s_content_length) eqn:E; [apply bytes_eqb_eq in E; congruence|]. cbn [orb].
      destruct (bytes_eqb n s_transfer_encoding) eqn:E2; [apply bytes_eqb_eq in E2; congruence|left; reflexivity].
  - apply core_nonempty; [exact K|]. intros X. apply is_m_eq in X. congruence.
Qed.
End Method.

Arguments ReflectOk {St}. Arguments Asked {St}. Arguments Safe {St}. Arguments Idempotent {St}. Arguments Same {St}. Arguments SetAt {St}.
Arguments Effect {St}. Arguments Done {St}. Arguments StageOk {St}. Arguments MethodSem {St}. Arguments Served {St}. Arguments AppOk {St}. Arguments facts_of {St}.

(** ** The table is exact

    An application on which every method not listed as safe changes a
    resource when asked, and every method not listed as idempotent
    changes it again when repeated: a POST appends one octet.  Each
    request is also logged. *)
Definition toy_state : Type := (bytes -> option repr) * nat.
Definition data_at (s : toy_state) (t : bytes) : bytes := match fst s t with Some p => p_data p | None => [] end.
Definition put_at (t : bytes) (v : option repr) (s : toy_state) : toy_state :=
  (fun u => if bytes_eqb u t then v else fst s u, snd s).

Lemma filter_twice {T} (f : T -> bool) l : filter f (filter f l) = filter f l.
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn. destruct (f x) eqn:E; [|exact IH]. cbn. rewrite E, IH. reflexivity.
Qed.

(** The image in the format "message/http": the request as [H1Ser.ser]
    writes it; and its reader, a strict recipient. *)
Definition message_http (sens : bytes -> bool) (q : request) : bytes := ser (drop_sensitive sens q).
Definition read_message_http (b : bytes) : option request :=
  match spec strict b with OAccept q [] _ => Some q | _ => None end.

Theorem message_http_reflects {St} (A : app St) q :
  (forall k, a_reflect A k = message_http (r_sensitive (a_rules A)) k) -> r_read_image (a_rules A) = read_message_http ->
  ser_ok (drop_sensitive (r_sensitive (a_rules A)) q) = true -> ReflectOk A q.
Proof.
  intros H R O. unfold ReflectOk. rewrite !H, R. split.
  - unfold message_http, drop_sensitive. cbn. rewrite !filter_twice. reflexivity.
  - destruct (ser_all_profiles strict _ [] O) as (q' & c & E & S). rewrite app_nil_r in E. exists q'.
    split; [|exact S]. unfold read_message_http, message_http. rewrite E. reflexivity.
Qed.

Definition no_rules (St : Type) : rules St :=
  mkRules (fun _ _ _ => True) (fun _ => true) (fun _ => false) (fun _ => false) (fun _ _ => None) (fun _ _ => []) (fun _ => false)
    read_message_http.

(** [tg]: how it finds the resource a request is for. *)
Definition toy_at (tg : request -> bytes) (put : toy_state -> request -> repr -> Prop) : app toy_state := mkApp _ KOrigin true (fun s u => fst s u) tg
  (fun _ => true) (fun _ _ => standard_methods)
  (fun q => mkRepr (req_body q) []) put
  (fun s q s1 created => s1 = put_at (tg q) (Some (mkRepr (x61 :: data_at s (tg q)) [])) s /\ created = [])
  (fun s q s1 => s1 = put_at (tg q) (Some (mkRepr (x61 :: data_at s (tg q)) [])) s) (fun _ _ _ => False)
  (fun _ s s1 => s1 = (fst s, S (snd s)))
  (fun _ q c => c = SConflict \/ (c = SBadRequest /\ ser_ok (drop_sensitive (fun _ => false) q) = false))
  (fun _ _ => false) (fun _ _ => false) (message_http (fun _ => false))
  (fun _ v => Some v) (no_rules _) (fun _ => false).
Definition toy_with := toy_at (fun q => req_target q).
Definition toy : app toy_state := toy_with (fun _ q p => p = mkRepr (req_body q) []).

Definition toy_q (m : bytes) : request := mkRequest m [x2f] (1, 1) [] [] [].
Definition toy_s : toy_state := (fun u => if bytes_eqb u [x2f] then Some (mkRepr [x62] []) else None, 0).

Lemma toy_act s m : is_safe m = false -> bytes_eqb m s_PUT_h = false -> bytes_eqb m s_DELETE_h = false ->
  Asked toy s (toy_q m) (put_at [x2f] (Some (mkRepr (x61 :: data_at s [x2f]) [])) s).
Proof. intros H1 H2 H3. unfold Asked, is_m. cbn [toy_q req_method]. rewrite H1, H2, H3. exists []. split; reflexivity. Qed.

Theorem unsafe_exact m : is_safe m = false -> ~ Safe toy m.
Proof.
  intros U H. destruct (bytes_eqb m s_PUT_h) eqn:P; [|destruct (bytes_eqb m s_DELETE_h) eqn:D].
  - apply bytes_eqb_eq in P. subst m.
    assert (K : Asked toy toy_s (toy_q s_PUT_h) (put_at [x2f] (Some (mkRepr [] [])) toy_s)).
    { eexists. split; [reflexivity|]. split; [reflexivity|]. intros u N. cbn. destruct (bytes_eqb u [x2f]) eqn:E; [apply bytes_eqb_eq in E; destruct (N E)|reflexivity]. }
    pose proof (H toy_s (toy_q _) _ eq_refl K [x2f]) as X. discriminate X.
  - apply bytes_eqb_eq in D. subst m.
    assert (K : Asked toy toy_s (toy_q s_DELETE_h) (put_at [x2f] None toy_s)).
    { split; [reflexivity|]. intros u N. cbn. destruct (bytes_eqb u [x2f]) eqn:E; [apply bytes_eqb_eq in E; destruct (N E)|reflexivity]. }
    pose proof (H toy_s (toy_q _) _ eq_refl K [x2f]) as X. discriminate X.
  - pose proof (H toy_s (toy_q m) _ eq_refl (toy_act toy_s m U P D) [x2f]) as X. discriminate X.
Qed.

Theorem not_idempotent_exact m : c_idempotent (standard_props m) = false -> ~ Idempotent toy m.
Proof.
  cbn [standard_props c_idempotent]. intros H I. apply orb_false_iff in H as [H D]. apply orb_false_iff in H as [U P].
  pose proof (I toy_s (toy_q m) _ _ eq_refl (toy_act toy_s m U P D) (toy_act _ m U P D) [x2f]) as X. discriminate X.
Qed.

Lemma toy_dispatched lv s m s1 r : In m standard_methods -> exists d, StageOk toy d lv s (toy_q m) s1 r.
Proof.
  intros I. exists Dispatched. split; [intros u _ _ X; discriminate X|]. intros _. split; [discriminate|].
  split; [intros _ X; destruct (X I)|]. intros M _ _ X. cbn in M. subst m. vm_compute in X. discriminate X.
Qed.

Lemma toy_at_ok tg : AppOk (toy_at tg (fun _ q p => p = mkRepr (req_body q) [])).
Proof.
  constructor.
  - intros _. split; reflexivity.
  - intros s q. left. eexists. exists (put_at (tg q) (Some (mkRepr (req_body q) [])) s). split; [reflexivity|].
    split; [|split; [exact I|reflexivity]].
    split; cbn; [replace (bytes_eqb _ _) with true by (symmetry; apply bytes_eqb_eq; reflexivity); reflexivity|].
    intros u N. destruct (bytes_eqb u (tg q)) eqn:E; [apply bytes_eqb_eq in E; destruct (N E)|reflexivity].
  - discriminate.
  - reflexivity.
  - intros s q. destruct (ser_ok (drop_sensitive (fun _ => false) q)) eqn:E; [left|right; right; auto].
    apply message_http_reflects; [reflexivity|reflexivity|exact E].
  - intros s q. exists (put_at (tg q) None s).
    split; cbn; [replace (bytes_eqb _ _) with true by (symmetry; apply bytes_eqb_eq; reflexivity); reflexivity|].
    intros u N. destruct (bytes_eqb u (tg q)) eqn:E; [apply bytes_eqb_eq in E; destruct (N E)|reflexivity].
  - intros s q. exists [], (put_at (tg q) (Some (mkRepr (x61 :: data_at s (tg q)) [])) s).
    split; [split; reflexivity|]. congruence.
  - intros s u m Hm. cbn in Hm. repeat (destruct Hm as [<-|Hm]; [vm_compute; reflexivity|]). destruct Hm.
Qed.
Lemma toy_ok : AppOk toy.
Proof. exact (toy_at_ok _). Qed.

(** A safe request may be logged: the server's state changes, no resource
    does. *)
Theorem safe_may_log : exists s' r, MethodSem toy Should toy_s (toy_q s_GET) s' r /\ s' <> toy_s /\ Same toy toy_s s'.
Proof.
  destruct (effect_nonempty toy toy_s (toy_q s_GET) toy_ok) as (s1 & r & _ & _ & E).
  exists (fst s1, S (snd s1)), r. split; [exists s1; split; [exact E|reflexivity]|]. split; [discriminate|].
  exact (safe_effect toy Should toy_s (toy_q s_GET) s1 r eq_refl E).
Qed.

(** Repeating a DELETE has the same effect, but the answer may differ:
    204, then 404. *)
Theorem idempotent_answers_differ : exists s1 s2 r1 r2,
  Effect toy Should toy_s (toy_q s_DELETE_h) s1 r1 /\ Effect toy Should s1 (toy_q s_DELETE_h) s2 r2 /\
  Same toy s1 s2 /\ status r1 = 204 /\ status r2 = 404.
Proof.
  exists (put_at [x2f] None toy_s), (put_at [x2f] None toy_s), (mkResp 204 [] []), (mkResp 404 [] note).
  split; [|split; [|split; [apply same_refl|split; reflexivity]]].
  - split; [|split; [apply framed_bare; reflexivity|]].
    + apply A_delete; [reflexivity|split; [reflexivity|cbn; auto 10]| |split; [reflexivity|cbn; intuition discriminate]|auto].
      split; [reflexivity|]. intros u N. cbn. destruct (bytes_eqb u [x2f]) eqn:E; [apply bytes_eqb_eq in E; destruct (N E)|reflexivity].
    + split; [apply (ok_server _ toy_ok)|]. apply toy_dispatched. cbn. auto 10.
  - split; [|split; [apply framed_bare; [reflexivity|reflexivity|intros [B|B]; discriminate B]|]].
    + apply answers_err; [|discriminate]. split; [cbn; lia|].
      split; [left; right; left; split; reflexivity|]. split; [|intros _ _; discriminate].
      apply plain_fields; [reflexivity|discriminate].
    + split; [apply (ok_server _ toy_ok)|]. apply toy_dispatched. cbn. auto 10.
Qed.

Definition begun : toy_state := put_at [x2f] (Some (mkRepr [x61; x62] [])) toy_s.

(** A 4xx does not say that nothing happened: here a POST ends in a
    conflict after it has begun to append. *)
Theorem error_may_leave_traces : exists s1 r,
  Effect toy Should toy_s (toy_q s_POST_h) s1 r /\ status r = 409 /\ ~ Same toy toy_s s1.
Proof.
  exists begun, (mkResp 409 [] note).
  split; [|split; [reflexivity|intros H; pose proof (H [x2f]) as X; discriminate X]].
  split; [|split; [apply framed_bare; [reflexivity|reflexivity|intros [B|B]; discriminate B]|
           split; [apply (ok_server _ toy_ok)|apply toy_dispatched; cbn; auto 10]]].
  apply A_error with (pr := InProgress); [|discriminate|reflexivity| |intros _; split; [split; [reflexivity|cbn; auto 10]|reflexivity]|discriminate].
  - split; [cbn; lia|]. split; [left; left; reflexivity|]. split; [|intros _ _; discriminate].
    apply plain_fields; [reflexivity|discriminate].
  - cbn. intros I. repeat (destruct I as [I|I]; [discriminate I|]). destruct I.
Qed.

(** Nor does 202 say that nothing has happened yet. *)
Theorem accepted_may_have_begun : exists s1 r,
  Effect toy Should toy_s (toy_q s_POST_h) s1 r /\ status r = 202 /\ ~ Same toy toy_s s1.
Proof.
  exists begun, (mkResp 202 [] []).
  split; [|split; [reflexivity|intros H; pose proof (H [x2f]) as X; discriminate X]].
  split; [|split; [apply framed_bare; reflexivity|split; [apply (ok_server _ toy_ok)|apply toy_dispatched; cbn; auto 10]]].
  apply A_accepted with (pr := InProgress); [reflexivity|discriminate|split; [reflexivity|cbn; auto 10]|discriminate|reflexivity|reflexivity].
Qed.

(** An application that stores each PUT with one more octet than what is
    there: what PUT asks for is idempotent, what it does is not. *)
Definition growing : app toy_state := toy_with (fun s q p => p = mkRepr (x61 :: data_at s (req_target q)) []).

Theorem unstable_put : Idempotent growing s_PUT_h /\
  exists s1 s2, Done growing toy_s (toy_q s_PUT_h) s1 /\ Done growing s1 (toy_q s_PUT_h) s2 /\ ~ Same growing s1 s2.
Proof.
  split; [apply standard_idempotent; reflexivity|].
  assert (P : forall s, Done growing s (toy_q s_PUT_h) (put_at [x2f] (Some (mkRepr (x61 :: data_at s [x2f]) [])) s)).
  { intros s. eexists. split; [reflexivity|]. split; [reflexivity|]. intros u N. cbn.
    destruct (bytes_eqb u [x2f]) eqn:E; [apply bytes_eqb_eq in E; destruct (N E)|reflexivity]. }
  eexists. eexists. split; [apply P|]. split; [apply P|]. intros H. pose proof (H [x2f]) as X. discriminate X.
Qed.
