(** RFC 9111 §§4.2, 4.2.1, 4.2.2, 5.3. Freshness policy depends on
    cache type, available timing data and explicit implementation choices. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Grammar Spec Conditional Cache HFCacheAge HFFieldPolicyDate.
Import ListNotations.
Local Open Scope N_scope.

(** A date source can expose a local-zone setting to test that varying
    it does not change the HTTP interpretation. The zone setting is
    never an input to arithmetic on UTC seconds. *)
Definition calendar := bytes -> bytes -> option N.
Definition standard_calendar (now : civil) c : calendar :=
  fun _ v => option_map (fun d => N.of_nat (to_seconds d))
    (ReadDate now (if k_date_ci c then canon_case v else v)).

Definition date_policy now c (case_reason : Prop)
    (exception : bytes -> N -> Prop) (read : calendar) :=
  (civil_ok now = true /\ c_year now = k_year c /\ (k_date_ci c = true \/ case_reason)) /\
  (forall z z' v, read z v = read z' v) /\
  (forall z v, read z v = standard_calendar now c z v \/
     (standard_calendar now c z v = None /\ exists n, read z v = Some n /\ exception v n)).

Theorem ordinary_date now c : civil_ok now = true -> c_year now = k_year c -> k_date_ci c = true ->
  date_policy now c False (fun _ _ => False) (standard_calendar now c).
Proof.
  intros V Y H. split; [auto|]. split; [reflexivity|]. intros. left. reflexivity.
Qed.

Theorem ordinary_case now c z z' v v' :
  k_date_ci c = true -> lower v = lower v' ->
  standard_calendar now c z v = standard_calendar now c z' v'.
Proof.
  intros K E. unfold standard_calendar, canon_case. rewrite K,E. reflexivity.
Qed.

Theorem no_local_zone now c reason exception read :
  date_policy now c reason exception read ->
  forall z z' v, read z v = read z' v.
Proof. intros [_ [H _]]. exact H. Qed.

Theorem unsupported_zone now c reason read v z :
  date_policy now c reason (fun _ _ => False) read ->
  standard_calendar now c z v = None -> read z v = None.
Proof.
  intros [_ [_ R]] U. destruct (R z v) as [E|[_ (n & H & F)]]; [|contradiction].
  now rewrite E.
Qed.

(** General obligation, independent of a particular clock grid. *)
Definition nearest_before (representable : N -> Prop) exact rounded :=
  representable rounded /\ rounded <= exact /\
  forall x, representable x -> x <= exact -> x <= rounded.

Definition on_grid (tick : positive) y := exists k, y = Npos tick * k.
Definition round_down (tick : positive) x := Npos tick * (x / Npos tick).

Theorem nearest_tick tick x :
  nearest_before (on_grid tick) x (round_down tick x).
Proof.
  unfold nearest_before, on_grid, round_down.
  split; [eexists; reflexivity|]. split.
  - rewrite (N.div_mod x (Npos tick) ltac:(discriminate)) at 2. apply N.le_add_r.
  - intros y [k ->] H. apply N.mul_le_mono_l.
    apply N.div_le_lower_bound; [discriminate|exact H].
Qed.

Theorem one_second x : round_down 1 x = x.
Proof. unfold round_down. rewrite N.div_1_r, N.mul_1_l. reflexivity. Qed.

(** Duplicate policy applies to the first applicable directive only.
    Invalid deltas in the recommended policy yield a zero lifetime.
    Recovery callbacks describe decisions on nonconforming inputs. *)
Inductive duplicates := TakeFirst | TreatStale.
Definition arguments key fs :=
  map d_arg (filter (fun d => bytes_eqb (d_name d) key) (cc fs)).

Definition priority (shared : bool) fs :=
  let shared_values := if shared then arguments d_s_maxage fs else [] in
  match shared_values with
  | [] => arguments d_max_age fs
  | l => l
  end.

Definition choose {A} policy (l : list A) (decode : A -> N) :=
  match l with
  | [] => None
  | [v] => Some (decode v)
  | v :: _ :: _ =>
      match policy with TakeFirst => Some (decode v) | TreatStale => Some 0 end
  end.

Definition seconds p (bad : option bytes -> N) v :=
  match v with
  | Some u => match parse p u with Some n => n | None => cap p (bad v) end
  | None => cap p (bad v)
  end.

Definition date_or_received (read : bytes -> option N) fs received :=
  match field_values s_date fs with
  | [v] => match read v with Some d => d | None => received end
  | _ => received
  end.

Definition expires p tick (read : bytes -> option N) date_value v :=
  match read v with
  | Some e => elapsed p (round_down tick e) date_value
  | None => 0
  end.

Record policy := Policy {
  arithmetic : precision;
  tick : positive;
  duplicate : duplicates;
  recovery : option bytes -> N;
  calendar_read : bytes -> option N;
  shared : bool
}.

Definition lifetime_source p fs receipt :=
  match choose (duplicate p) (priority (shared p) fs)
           (seconds (arithmetic p) (recovery p)) with
  | Some n => Some n
  | None => choose (duplicate p) (field_values s_expires fs)
             (expires (arithmetic p) (tick p) (calendar_read p)
               (date_or_received (calendar_read p) fs receipt))
  end.

Theorem s_maxage_first p fs t v vs :
  shared p = true -> arguments d_s_maxage fs = v :: vs ->
  lifetime_source p fs t = choose (duplicate p) (v :: vs)
    (seconds (arithmetic p) (recovery p)).
Proof.
  intros S V. unfold lifetime_source, priority. rewrite S, V.
  destruct vs; [reflexivity|destruct (duplicate p); reflexivity].
Qed.

Theorem maxage_first p fs t v vs :
  (shared p = false \/ arguments d_s_maxage fs = []) ->
  arguments d_max_age fs = v :: vs ->
  lifetime_source p fs t = choose (duplicate p) (v :: vs)
    (seconds (arithmetic p) (recovery p)).
Proof.
  intros S V. unfold lifetime_source, priority.
  assert (E : (if shared p then arguments d_s_maxage fs else []) = []).
  { destruct S as [->| ->]; [reflexivity|destruct (shared p); reflexivity]. }
  rewrite E, V. destruct vs; [reflexivity|destruct (duplicate p); reflexivity].
Qed.

Theorem duplicate_zero p fs t v w vs :
  duplicate p = TreatStale -> priority (shared p) fs = v :: w :: vs ->
  lifetime_source p fs t = Some 0.
Proof. intros D H. unfold lifetime_source. rewrite D, H. reflexivity. Qed.

Theorem duplicate_first p fs t v vs :
  duplicate p = TakeFirst -> priority (shared p) fs = v :: vs ->
  lifetime_source p fs t = Some (seconds (arithmetic p) (recovery p) v).
Proof. intros D H. unfold lifetime_source. rewrite D, H. destruct vs; reflexivity. Qed.

Theorem invalid_expires p fs t v vs :
  priority (shared p) fs = [] -> field_values s_expires fs = v :: vs ->
  calendar_read p v = None -> lifetime_source p fs t = Some 0.
Proof.
  intros D H E. unfold lifetime_source. rewrite D, H.
  destruct vs, (duplicate p); cbn [choose]; try reflexivity; unfold expires; rewrite E; reflexivity.
Qed.

Theorem receipt_fallback p fs t v :
  priority (shared p) fs = [] -> field_values s_expires fs = [v] ->
  field_values s_date fs = [] ->
  lifetime_source p fs t = Some (expires (arithmetic p) (tick p) (calendar_read p) t v).
Proof.
  intros D H E. unfold lifetime_source, date_or_received. rewrite D, H, E. reflexivity.
Qed.

(** A clockless origin can also use a value associated with this
    resource by another system with a clock. *)
Definition origin_expires (has_clock : bool)
    (fixed_past associated_by_clock : bytes -> Prop) fs :=
  forall v, In v (field_values s_expires fs) ->
    has_clock = true \/ fixed_past v \/ associated_by_clock v.

Theorem no_clock_rule fixed associated fs v :
  origin_expires false fixed associated fs ->
  In v (field_values s_expires fs) -> ~ fixed v -> associated v.
Proof. intros O I F. specialize (O _ I). intuition discriminate. Qed.

(** Extra eligibility is evidence from extension status definitions
    or explicit cacheability. No URI query exclusion or fixed heuristic
    fraction is imposed. *)
Definition eligible c st (extension : Prop) :=
  heuristic_ok c st = true \/ extension.

Inductive lifetime_result := Given (n : N) | Estimated (n : N) | NotAssigned.
Definition duration x :=
  match x with Given n | Estimated n => n | NotAssigned => 0 end.

Inductive determine (p : policy) fs receipt (can_estimate : Prop)
    : lifetime_result -> Prop :=
| explicit_lifetime n : lifetime_source p fs receipt = Some n ->
    determine p fs receipt can_estimate (Given n)
| heuristic_lifetime n : lifetime_source p fs receipt = None ->
    can_estimate -> determine p fs receipt can_estimate (Estimated (cap (arithmetic p) n))
| no_estimate : lifetime_source p fs receipt = None ->
    determine p fs receipt can_estimate NotAssigned.

Theorem explicit_exclusive p fs t eligible_ n result :
  lifetime_source p fs t = Some n -> determine p fs t eligible_ result -> result = Given n.
Proof. intros E H. destruct H; congruence. Qed.

Theorem heuristic_gate p fs t allowed n :
  determine p fs t allowed (Estimated n) -> lifetime_source p fs t = None /\ allowed.
Proof. intros H. inversion H; auto. Qed.

Theorem optional_heuristic p fs t allowed n :
  lifetime_source p fs t = None -> allowed ->
  determine p fs t allowed NotAssigned /\
  determine p fs t allowed (Estimated (cap (arithmetic p) n)).
Proof. intros E A. split; constructor; assumption. Qed.

(** Use the strict comparison in the §4.2 formula. An entry that has
    no explicit and no permitted heuristic freshness cannot be justified
    solely through an exception for stale responses. *)
Definition fresh_at result age := age < duration result.
Definition stale_at allowed result age :=
  (match result with NotAssigned => allowed | _ => True end) /\ duration result <= age.

Theorem equality_not_fresh result : ~ fresh_at result (duration result).
Proof. unfold fresh_at. lia. Qed.

Theorem classified allowed result age :
  allowed -> fresh_at result age \/ stale_at allowed result age.
Proof. unfold fresh_at, stale_at. destruct result; cbn [duration]; intuition lia. Qed.

(** A successfully read timestamp cannot be overridden by a date
    exception, including at the obsolete two-digit-century boundary. *)
Theorem decoded_date now c reason exception read z v d :
  date_policy now c reason exception read ->
  ReadDate now (if k_date_ci c then canon_case v else v) = Some d ->
  read z v = Some (N.of_nat (to_seconds d)).
Proof.
  intros [_ [_ P]] D. specialize (P z v).
  unfold standard_calendar in P. rewrite D in P. cbn [option_map] in P.
  destruct P as [H|[E _]]; [exact H|discriminate].
Qed.
