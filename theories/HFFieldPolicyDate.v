(** RFC 9110 §§5.6.7, 6.6.1 and 8.8.2.1. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Conditional Cache Origin HFContext HFUri.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Definition DateWritten (c : civil) (v : bytes) :=
  civil_ok c = true /\ c_year c < 10 ^ 4 /\ v = imf_render c.
Lemma date_reads y c v : DateWritten c v -> http_date y v = Some (to_seconds c).
Proof. intros [O [Y ->]]. apply http_date_render; auto. Qed.
Lemma three_readers y x : http_date_civil y x =
  match imf_fixdate x with
  | Some c => Some c
  | None => match rfc850_date y x with Some c => Some c | None => asctime_date x end
  end.
Proof. reflexivity. Qed.
Example historic :
  http_date_civil 2025 (B "Sun, 06 Nov 1994 08:49:37 GMT") = Some (mkCivil 1994 11 6 8 49 37) /\
  http_date_civil 2025 (B "Sunday, 06-Nov-94 08:49:37 GMT") = Some (mkCivil 1994 11 6 8 49 37) /\
  http_date_civil 2025 (B "Sun Nov  6 08:49:37 1994") = Some (mkCivil 1994 11 6 8 49 37).
Proof. repeat split; reflexivity. Qed.

(** Resolving the boundary within the fiftieth year requires a full
    current timestamp, not just the year argument of http_date_civil.
    Compare month, day and time directly, including seconds = 60. *)
Definition calendarKey (c : civil) :=
  (((c_month c * 32 + c_day c) * 24 + c_hour c) * 60 + c_min c) * 61 + c_sec c.
(** Use binary arithmetic when executing the comparison. *)
Definition rank (c : civil) :=
  ((((N.of_nat (c_month c) * 32 + N.of_nat (c_day c)) * 24 +
     N.of_nat (c_hour c)) * 60 + N.of_nat (c_min c)) * 61 + N.of_nat (c_sec c))%N.
Lemma rank_correct c : rank c = N.of_nat (calendarKey c).
Proof. unfold rank, calendarKey. repeat first [rewrite Nat2N.inj_add | rewrite Nat2N.inj_mul]. reflexivity. Qed.
Definition beyond (now c : civil) :=
  (c_year now + 50 <? c_year c) ||
  ((c_year now + 50 =? c_year c) && (rank now <? rank c)%N).
Definition resolve (now c : civil) :=
  if beyond now c then
    mkCivil (c_year c - 100) (c_month c) (c_day c) (c_hour c) (c_min c) (c_sec c)
  else c.
Lemma century_back now c : beyond now c = true -> 100 <= c_year c ->
  c_year (resolve now c) + 100 = c_year c.
Proof. unfold resolve. intros -> H. cbn [c_year]. lia. Qed.
Lemma previous_year now c yy : c_year c = rfc850_year (c_year now) yy ->
  yy < 100 -> 100 <= c_year now -> beyond now c = true ->
  c_year (resolve now c) < c_year now /\ c_year (resolve now c) mod 100 = yy /\
  c_year now < c_year (resolve now c) + 100.
Proof.
  intros Y L N B.
  destruct (rfc850_year_window (c_year now) yy L N) as [M [U _]].
  rewrite <- Y in M,U.
  assert (D : c_year now + 50 <= c_year c).
  { unfold beyond in B. rewrite Bool.orb_true_iff in B.
    destruct B as [H|H]; [apply Nat.ltb_lt in H|apply Bool.andb_true_iff in H as [H _]; apply Nat.eqb_eq in H]; lia. }
  pose proof (century_back now c B ltac:(lia)) as E.
  split; [lia|]. split; [|lia].
  replace (c_year c) with (c_year (resolve now c) + 1 * 100) in M by lia.
  rewrite Nat.Div0.mod_add in M. exact M.
Qed.
Definition ReadDate (now : civil) (x : bytes) :=
  match imf_fixdate x with
  | Some c => Some c
  | None =>
      match rfc850_date (c_year now) x with
      | Some c => finish (resolve now c) []
      | None => asctime_date x
      end
  end.
Lemma boundary now c :
  c_year c = c_year now + 50 -> calendarKey now < calendarKey c ->
  beyond now c = true.
Proof.
  intros Y H. unfold beyond. rewrite Y,Nat.eqb_refl, !rank_correct.
  apply Bool.orb_true_iff. right. apply N.ltb_lt. lia.
Qed.

(** Receipt observations apply when a clock is available. An absent
    field is recorded even when there is no cache or forwarding step. *)
Definition MissingDate (received : civil) (stored relayed : bool)
    (recorded : option civil) (before after : list field) :=
  field_values s_date before = [] /\ recorded = Some received /\
  (stored = true \/ relayed = true ->
    exists v, DateWritten received v /\ after = before ++ [(s_date,v)]).
Lemma recorded_on_relay t cached recorded fs gs :
  MissingDate t cached true recorded fs gs ->
  recorded = Some t /\ gs = fs ++ [(s_date, imf_render t)].
Proof.
  intros [_ [E H]]. destruct (H (or_intror eq_refl)) as [v [[_ [_ ->]] G]]. auto.
Qed.
Definition InvalidDate (received : civil) (old new : bytes) :=
  ReadDate received old = None /\ (new = old \/ DateWritten received new).
Definition AgentDate (v : option bytes) :=
  match v with None => True | Some d => exists c, DateWritten c d end.

(** Compare feasible acquisition times to the instant Date is generated.
    The distance is independent of the representation's modification age. *)
Definition gap (a b : nat) := a - b + (b - a).
Definition Acquired (lv : level) (feasible : nat -> Prop) (dateTime chosen : nat) :=
  feasible chosen /\ (lv = Should -> forall t, feasible t -> gap chosen dateTime <= gap t dateTime).
Lemma closest lv feasible t c : lv = Should -> feasible t ->
  Acquired lv feasible t c -> c = t.
Proof. intros -> H [_ N]. specialize (N eq_refl t H). unfold gap in N. lia. Qed.

Example at_limit :
  ReadDate (mkCivil 2023 11 14 22 13 20) (B "Tuesday, 14-Nov-73 22:13:20 GMT") =
    Some (mkCivil 2073 11 14 22 13 20).
Proof. vm_compute. reflexivity. Qed.
Example one_second_later :
  ReadDate (mkCivil 2023 11 14 22 13 20) (B "Wednesday, 14-Nov-73 22:13:21 GMT") =
    Some (mkCivil 1973 11 14 22 13 21).
Proof. vm_compute. reflexivity. Qed.
Example leap_century :
  ReadDate (mkCivil 2050 1 1 0 0 0) (B "Tuesday, 29-Feb-00 00:00:00 GMT") =
    Some (mkCivil 2000 2 29 0 0 0).
Proof. vm_compute. reflexivity. Qed.
