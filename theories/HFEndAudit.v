(** RFC 9110 §§14–16. Recommendations below describe the preferred path.
    Media interpretation and feasibility are supplied by the application. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser Conditional Range Cache
  Origin HFContext HFUri HFStatus HFProxy HFAgent HFResponseFields HFResponsePolicyRange
  HFResponsePolicyStatus HFRegistry HFCacheRangeHeaders HFCacheRange HFCacheRangeUnion.
Import ListNotations String.StringSyntax.

Definition byte_support (possible : Prop) x :=
  possible -> x_role x <> RRelay -> x_range x = true /\ x_bytes x = true.
Theorem cache_support x :
  byte_support True x -> In (x_role x) [RCacheHit; RCacheMiss] ->
  x_range x = true /\ x_bytes x = true.
Proof. intros H [E|[E|[]]]; apply H; congruence || trivial. Qed.

Definition early_advertisement supported loc names w :=
  advertise supported loc names w /\ loc = Header.
Theorem prefer_header supported names w :
  advertise supported Trailer names w -> early_advertisement supported Header names w.
Proof. intros A. split; auto. Qed.

(** The status line is already parsed. *)
Definition interpret_line known (line : nat * option bytes) := handle known (fst line).
Theorem local_phrase known st phrase :
  interpret_line known (st,Some phrase) = interpret_line known (st,None).
Proof. reflexivity. Qed.

Inductive monitor := Link (uri : uref) | Embedded (data : bytes).
Definition accepted_report (decode : bytes -> option (bytes * monitor))
    (estimate : monitor -> option nat) current r :=
  status r = 202 /\ exists m t, decode (rbody r) = Some (current,m) /\ estimate m = Some t.
Theorem report_requires_monitor decode estimate current r :
  accepted_report decode estimate current r -> decode (rbody r) <> None.
Proof. intros [_ (m & t & D & _)]; congruence. Qed.

(** Desired effect on the initiating view, not a mandate for a UA. *)
Definition reset_intent (view : nat) (original : bytes) (before : nat -> bytes) i :=
  if Nat.eqb view i then original else before i.
Theorem intended_reset view original before :
  reset_intent view original before view = original /\
  forall i, i <> view -> reset_intent view original before i = before i.
Proof.
  unfold reset_intent. rewrite Nat.eqb_refl. split; auto.
  intros i N. destruct (Nat.eqb_spec view i); congruence.
Qed.

(** §15.3.7.3. At the client, before reconstructing the message framing.
    [new :: older] is an already matched group in receipt order, newest
    first. A cache's RFC 9111 storage exclusions are applied separately. *)
Definition client_fields new older :=
  match recent_200 (new::older), older with
  | Some fs, _ => fs
  | None, [] => headers (fragment new)
  | None, y::_ => update_raw (headers (fragment y))
      (select_fields (fun n => bytes_eqb n s_content_range) (rfields (response_from new)))
  end.
Definition client_copies new older :=
  if received (fragment new) =? 200 then
    map (fun _ : sample => headers (fragment new)) older
  else map (fun y => headers (fragment y)) older.
Theorem complete_replacement new older :
  received (fragment new) = 200 ->
  client_fields new older = headers (fragment new) /\
  Forall (eq (headers (fragment new))) (client_copies new older).
Proof.
  intros E. unfold client_fields, client_copies. cbn [recent_200]. rewrite E.
  split; [reflexivity|]. simpl. induction older; simpl; auto.
Qed.
Theorem overlay_fields x y ys n :
  recent_200 (x::y::ys) = None ->
  n <> s_content_range -> field_values n (rfields (response_from x)) <> [] ->
  field_values n (client_fields x (y::ys)) = field_values n (rfields (response_from x)).
Proof.
  intros H N V. unfold client_fields. rewrite H.
  assert (B : bytes_eqb n s_content_range = false).
  { apply not_true_iff_false. intros E. apply N, bytes_eqb_eq, E. }
  rewrite update_raw_replaces; rewrite selected, B; auto.
Qed.
Theorem preserve_range x y ys :
  recent_200 (x::y::ys) = None ->
  field_values s_content_range (client_fields x (y::ys)) =
  field_values s_content_range (headers (fragment y)).
Proof.
  intros H. unfold client_fields. rewrite H. apply update_raw_keeps.
  rewrite selected. reflexivity.
Qed.

(** URI witnesses come from the enclosed references and the server's
    preferred assignment. Only future references to this resource occur
    in [later]. Following immediately is a separate operation. *)
Definition future (st : nat) (original : uref) (enclosed later : list uref) :=
  (In st [301;308] -> Forall (fun u => In u enclosed) later) /\
  (In st [302;307] -> Forall (eq original) later).
Theorem temporary_keeps st old refs later u :
  In st [302;307] -> future st old refs later -> In u later -> old = u.
Proof. intros S [_ F]. exact (proj1 (Forall_forall _ _) (F S) u). Qed.
Theorem permanent_enclosed st old refs later u :
  In st [301;308] -> future st old refs later -> In u later -> In u refs.
Proof. intros S [F _]. exact (proj1 (Forall_forall _ _) (F S) u). Qed.
Definition preferred_location original (assigned : uref -> Prop) preferred r :=
  assigned preferred /\ OneLocation r /\ exists v, values s_location r = [v] /\
    location_meant (status r) original v = Some preferred.
Theorem follows_preferred original assigned preferred r ag d q v next q' lv :
  preferred_location original assigned preferred r ->
  values s_location r = [v] ->
  Redirects lv ag d original q (status r) v next q' -> next = preferred.
Proof.
  intros [_ [_ (w & E & M)]] V R.
  pose proof (location_redirects _ _ _ _ _ _ _ _ _ R). congruence.
Qed.

(** For one exchange. [out] includes legitimate intermediary edits. *)
Definition deliver304 (client : nat) reply out (sent : list (nat * resp)) (why : Prop) :=
  status reply = 304 -> (status out = 304 /\ In (client,out) sent) \/ why.
Theorem delivery_refines client reply out sent why :
  deliver304 client reply out sent why -> forward304 true reply (map snd sent) why.
Proof.
  intros D _ S. destruct (D S) as [[O I]|W]; [left|now right].
  exists out. split; auto. exact (in_map snd _ _ I).
Qed.
Example wrong_client :
  let r := mkResp 304 [] [] in
  forward304 true r [r] False /\ ~deliver304 0 r r [(1,r)] False.
Proof.
  cbv zeta. split.
  - intros _ _. left. exists (mkResp 304 [] []). simpl. auto.
  - intros H. destruct (H eq_refl) as [[_ [E|[]]]|[]]. discriminate.
Qed.

Definition retry408 usable k q r q' :=
  status r = 408 /\ at_transit k = true /\ q' = (q : request) /\
  (usable = false -> at_fresh k = true).
Theorem retry_refines usable k q r q' lv :
  retry408 usable k q r q' -> Recovers lv k q r q'.
Proof. intros [S [T [Q _]]]. now apply Rc_408. Qed.
Example unusable q :
  let k := mkAtt false false true false false in
  let r := mkResp 408 [] [] in
  Recovers Should k q r q /\ ~retry408 false k q r q.
Proof.
  cbv zeta. split; [apply Rc_408; reflexivity|].
  intros [_ [_ [_ F]]]. discriminate (F eq_refl).
Qed.

(** Registry records include submission data and the observed approval. *)
Inductive submission :=
| MethodRequest (m : method_entry)
| CodeRequest (s : status_entry)
| FieldRequest (f : field_entry)
| SchemeRequest (a : auth_entry)
| UnitRequest (u : named_entry).
Definition destination s :=
  match s with
  | MethodRequest _ => Methods | CodeRequest _ => Codes
  | FieldRequest _ => Fields | SchemeRequest _ => Authentication
  | UnitRequest _ => Units
  end.
Definition approved s proc :=
  proc = review (destination s) /\
  match s with
  | MethodRequest m => method_ok m
  | CodeRequest r => status_ok r
  | FieldRequest f => field_ok Must f
  | SchemeRequest a => auth_ok a
  | UnitRequest u => HFRegistry.range_unit u
  end.
Theorem ietf_admission s proc :
  approved s proc -> destination s <> Fields -> proc = IETFReview.
Proof. intros [-> _] N. destruct s; cbn in *; congruence. Qed.
Theorem expert_admission f proc :
  approved (FieldRequest f) proc -> state f = HFRegistry.Permanent ->
  proc = ExpertReview /\ documents f <> [].
Proof. intros [-> [_ [D _]]] S. split; [reflexivity|apply D; congruence]. Qed.
Theorem code_submission s proc :
  approved (CodeRequest s) proc ->
  100 <= code s < 1000 /\ description s <> [] /\ reference (status_spec s) <> [].
Proof. intros [_ [C D]]. split; [lia|]. split; [exact D|apply present]. Qed.

(** No RFC-wide byte limit. Compare names for the same use, supplied
    by the designer, counting only descriptive candidates. *)
Definition begins (p n : bytes) := exists suffix, lower n = lower p ++ suffix.
Definition candidate (descriptive : bytes -> Prop) (uses : option (list bytes)) n :=
  design Should n /\ descriptive n /\ ~ begins (B "X-") n /\
  match uses with
  | None => True
  | Some ps => exists p, In p ps /\ p <> [] /\ begins p n
  end.
Definition concise (descriptive : bytes -> Prop) uses alternatives n :=
  candidate descriptive uses n /\
  forall m, In m alternatives -> candidate descriptive uses m -> length n <= length m.
Theorem avoid_x descriptive uses alternatives n :
  concise descriptive uses alternatives n -> ~ begins (B "x-") n.
Proof. intros [[_ [_ [H _]]] _]. exact H. Qed.

Inductive extension_policy := IgnoreUnknown | RejectUnknown.
Inductive usage := OriginOnly | ProxyOnly | BothRoles.
Record scheme_notes := Notes {
  applicable : usage;
  extensions : extension_policy;
  add_parameters : specification;
  authorization_field : bool;
  cache_prohibition : option specification;
  response_headers : list bytes;
  risks : bytes -> option specification
}.
Definition scheme_advice n :=
  extensions n = IgnoreUnknown /\
  (authorization_field n = false -> cache_prohibition n <> None) /\
  forall h, In h (response_headers n) -> risks n h <> None.
Theorem custom_credentials n :
  scheme_advice n -> authorization_field n = false ->
  exists doc, cache_prohibition n = Some doc.
Proof.
  intros [_ [H _]] C. specialize (H C).
  destruct (cache_prohibition n); [eauto|contradiction].
Qed.

Definition history_for k log :=
  filter (fun p => bytes_eqb (key p) k) log.
Theorem available_history lv log act result k :
  record_change lv log act result ->
  exists additions, history_for k result = additions ++ history_for k log.
Proof.
  intros C. destruct (HFRegistry.retained _ _ _ _ C) as [p ->].
  exists (history_for k [p]). unfold history_for. rewrite <- filter_app. reflexivity.
Qed.

Definition proxy304 lv px m client reply (sent : list (nat * resp)) (why : Prop) :=
  status (to_resp reply) = 304 ->
  (exists out, FwdResp lv px m reply out /\ In (client,to_resp out) sent) \/ why.
Theorem forwarded_to_client lv px m client reply sent :
  proxy304 lv px m client reply sent False -> status (to_resp reply) = 304 ->
  exists out, In (client,to_resp out) sent /\ status (to_resp out) = 304 /\
    forall n, EndToEnd px remade_resp (conn_options (rfields (to_resp reply))) n ->
      values n (to_resp out) = values n (to_resp reply).
Proof.
  intros P S. destruct (P S) as [(out & F & I)|[]]. exists out. split; [exact I|].
  split; [|exact (fr_fields _ _ _ _ _ F)].
  cbn [to_resp status] in *. destruct (fr_status _ _ _ _ _ F) as [E|[_ [E _]]]; congruence.
Qed.

Definition many_choices read offered q r why :=
  alternatives read offered q r why /\
  exists a b, In a offered /\ In b offered /\ snd a <> snd b.
Theorem singleton_not_many read a q r why :
  ~ many_choices read [a] q r why.
Proof. intros [_ (x & y & [<-|[]] & [<-|[]] & N)]. contradiction. Qed.

Definition lookup_history (asked : bool) k log :=
  if asked then Some (history_for k log) else None.
Theorem query_keeps_old lv log act result k :
  record_change lv log act result ->
  exists additions, lookup_history true k result = Some (additions ++ history_for k log).
Proof.
  intros H. destruct (available_history _ _ _ _ k H) as [a E].
  exists a. unfold lookup_history. rewrite E. reflexivity.
Qed.
