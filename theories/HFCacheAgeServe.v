(** RFC 9111 §§4, 4.2.4, 5.1, 5.2. Reusing a previously stored
    response without validation, subject to other selection rules. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Grammar Spec Conditional Cache HFCacheAge HFCacheAgeFresh.
Import ListNotations.
Local Open Scope N_scope.

Definition client_allows p q past :=
  match first_arg d_max_stale (cc q) with
  | None => False
  | Some None => True
  | Some (Some v) => exists bound, parse p v = Some bound /\ past <= bound
  end.

(** [permission] records explicit origin or client permission, including
    an applicable extension rule or an out-of-band contract. It cannot
    compensate for a prohibitive response directive. *)
Definition permission p c q past (extra : Prop) :=
  k_disconnected c = true \/ client_allows p q past \/ extra.

Definition forbids_stale c fs :=
  has d_must_reval (cc fs) = true \/
  (k_shared c = true /\ (has d_proxy_reval (cc fs) = true \/ has d_s_maxage (cc fs) = true)).

Definition no_cache_ok c fs out :=
  has d_no_cache (cc fs) = true ->
  let names := arg_fields d_no_cache (cc fs) in
  qualified c names = true /\
  forall n, In n names -> field_values n out = [].

(** An explicit prohibition from any additional applicable directive
    must be checked before the stale permission. *)
Definition gate p c q fs out eligible_ life age (extra prohibited : Prop) :=
  k_clock c = true /\ no_cache_ok c fs out /\
  (fresh_at life age \/
   (stale_at eligible_ life age /\ ~ forbids_stale c fs /\ ~ prohibited /\
    permission p c q (elapsed p age (duration life)) extra)).

Theorem clockless p c q fs out ok life age extra ban :
  k_clock c = false -> ~ gate p c q fs out ok life age extra ban.
Proof. intros K [C _]. congruence. Qed.

Theorem unqualified p c q fs out ok life age extra ban :
  has d_no_cache (cc fs) = true -> arg_fields d_no_cache (cc fs) = [] ->
  ~ gate p c q fs out ok life age extra ban.
Proof.
  intros N E [_ [A _]]. destruct (A N) as [K _].
  rewrite E in K. unfold qualified in K. rewrite andb_false_r in K. discriminate.
Qed.

Theorem qualified_drop p c q fs out ok life age extra ban n :
  gate p c q fs out ok life age extra ban ->
  has d_no_cache (cc fs) = true -> In n (arg_fields d_no_cache (cc fs)) ->
  field_values n out = [].
Proof. intros [_ [A _]] N. exact (proj2 (A N) n). Qed.

Theorem stale_requires p c q fs out ok life age extra ban :
  gate p c q fs out ok life age extra ban -> duration life <= age ->
  ~ forbids_stale c fs /\ ~ ban /\
  permission p c q (elapsed p age (duration life)) extra.
Proof.
  intros [_ [_ [F|[_ S]]]] L; [unfold fresh_at in F; lia|exact S].
Qed.

Theorem disconnected_still_bound p c q fs out ok life age extra ban :
  duration life <= age -> has d_must_reval (cc fs) = true ->
  ~ gate p c q fs out ok life age extra ban.
Proof.
  intros L M G. apply (proj1 (stale_requires _ _ _ _ _ _ _ _ _ _ G L)).
  left. exact M.
Qed.

Theorem shared_revalidate p c q fs out ok life age extra ban :
  k_shared c = true -> duration life <= age ->
  (has d_proxy_reval (cc fs) = true \/ has d_s_maxage (cc fs) = true) ->
  ~ gate p c q fs out ok life age extra ban.
Proof.
  intros S L B G. apply (proj1 (stale_requires _ _ _ _ _ _ _ _ _ _ G L)).
  right. auto.
Qed.

Theorem stale_without_permission p c q fs out ok life age :
  k_disconnected c = false -> ~ client_allows p q (elapsed p age (duration life)) ->
  duration life <= age -> forall ban, ~ gate p c q fs out ok life age False ban.
Proof.
  intros K D L ban G.
  destruct (stale_requires _ _ _ _ _ _ _ _ _ _ G L) as [_ [_ [C|[A|F]]]];
    [congruence|contradiction|contradiction].
Qed.

(** Applicable when a disconnected cache has to answer but the stored
    stale representation requires mandatory revalidation. *)
Definition disconnected_error (more_applicable : nat -> Prop) (reason : Prop) code :=
  (400 <= code < 600)%nat /\ (code = 504%nat \/ more_applicable code \/ reason).

Definition offline_duty c fs life age better why code :=
  k_disconnected c = true -> duration life <= age ->
  has d_must_reval (cc fs) = true -> disconnected_error better why code.

Theorem offline_504 c fs life age code :
  offline_duty c fs life age (fun _ => False) False code ->
  k_disconnected c = true -> duration life <= age ->
  has d_must_reval (cc fs) = true -> code = 504%nat.
Proof. intros D K L M. destruct (D K L M) as [_ X]. tauto. Qed.

(** Honoring max-age and min-fresh preferences is discretionary. The
    sender preference about staleness with max-age is kept distinct from
    the receiver's mandatory stale gate. *)
Record preferences := Preferences {
  honor_max : bool;
  honor_min : bool;
  honor_no_cache : bool
}.

Definition preferred p pref q age life :=
  (honor_max pref = true -> forall v n,
    first_arg d_max_age (cc q) = Some (Some v) -> parse p v = Some n ->
    age <= n /\ (first_arg d_max_stale (cc q) = None -> fresh_at life age)) /\
  (honor_min pref = true -> forall v n,
    first_arg d_min_fresh (cc q) = Some (Some v) -> parse p v = Some n ->
    add p age n <= duration life) /\
  (honor_no_cache pref = true -> has d_no_cache (cc q) = false).

Theorem optional_preferences p q age life :
  preferred p (Preferences false false false) q age life.
Proof. unfold preferred. cbn [honor_min honor_max honor_no_cache]. intuition discriminate. Qed.

Definition timeline p st instant :=
  let t := N.of_nat (s_resp_time st) in
  Times (N.of_nat (s_req_time st)) t
    (date_or_received (calendar_read p) (s_resp st) t) instant.

(** The caller supplies the actual clock/zone reader, evidence for
    justified deviations and status or directive extensions. [other]
    includes URI/method/variant selection, invalidation and any remaining
    conditions for this hit. [out] is the outgoing list after all field
    processing. No field ordering policy is imposed. *)
Record circumstances := Context {
  other : Prop;
  extra_heuristic : Prop;
  explicit_permission : Prop;
  additional_ban : Prop;
  list_reason : Prop;
  invalid_reason : Prop;
  received_utc : civil;
  date_reader : calendar;
  zone : bytes;
  case_reason : Prop;
  date_exception : bytes -> N -> Prop
}.

(** All times in a cache use the same UTC epoch as Conditional.to_seconds. *)
Definition dated ctx c st :=
  to_seconds (received_utc ctx) = s_resp_time st /\
  date_policy (received_utc ctx) c (case_reason ctx) (date_exception ctx) (date_reader ctx).

Record hit ctx p c q st instant model pref value life out : Prop := Hit {
  candidate_ok : other ctx;
  agree_shared : shared p = k_shared c;
  date_discipline : dated ctx c st;
  uses_calendar : calendar_read p = date_reader ctx (zone ctx);
  valid_times : ordered (timeline p st instant);
  age_input : interpretation (arithmetic p) (s_resp st)
    (list_reason ctx) (invalid_reason ctx) value;
  representable_input : cap (arithmetic p) value = value;
  freshness : determine p (s_resp st) (N.of_nat (s_resp_time st))
    (eligible c st (extra_heuristic ctx)) life;
  directive_gate : gate (arithmetic p) c q (s_resp st) out
    (eligible c st (extra_heuristic ctx)) life
    (current (arithmetic p) model (timeline p st instant) value)
    (explicit_permission ctx) (additional_ban ctx);
  preferences_ok : preferred (arithmetic p) pref q
    (current (arithmetic p) model (timeline p st instant) value) life;
  age_output : field_values s_age out =
    [wire (current (arithmetic p) model (timeline p st instant) value)]
}.

Theorem hit_age ctx p c q st instant model pref v life out :
  hit ctx p c q st instant model pref v life out ->
  k_clock c = true /\
  field_values s_age out =
    [wire (current (arithmetic p) model (timeline p st instant) v)].
Proof.
  intros H. destruct H as [_ _ _ _ _ _ _ _ [K _] _ O]. auto.
Qed.

Theorem no_zone_effect now p c st instant reader reason exception z z' :
  date_policy now c reason exception reader ->
  let at_zone := fun loc =>
    Policy (arithmetic p) (tick p) (duplicate p) (recovery p) (reader loc) (shared p) in
  timeline (at_zone z) st instant = timeline (at_zone z') st instant /\
  lifetime_source (at_zone z) (s_resp st) (N.of_nat (s_resp_time st)) =
  lifetime_source (at_zone z') (s_resp st) (N.of_nat (s_resp_time st)).
Proof.
  intros D at_zone. pose proof (no_local_zone _ _ _ _ _ D z z') as E.
  split.
  - unfold timeline, date_or_received, at_zone. cbn [calendar_read].
    destruct (field_values s_date (s_resp st)) as [|d [|]]; try reflexivity.
    rewrite E. reflexivity.
  - unfold lifetime_source, expires, date_or_received, at_zone.
    cbn [calendar_read arithmetic tick duplicate recovery shared].
    destruct (choose _ _ _); [reflexivity|].
    destruct (field_values s_expires (s_resp st)) as [|e [|e' es]]; [reflexivity| |];
      destruct (duplicate p); cbn [choose]; try reflexivity;
      unfold expires; rewrite E;
      destruct (field_values s_date (s_resp st)) as [|d [|]]; try reflexivity;
      rewrite E; reflexivity.
Qed.
