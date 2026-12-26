(** RFC 9111 freshness and overflow witnesses. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec Conditional Cache HFUri HFCacheAge
  HFCacheAgeFresh HFCacheAgeServe.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope N_scope.

Definition signed31 := Finite 2147483647 Historical.
Definition limited31 := Finite 2147483647 Greatest.
Definition wide := Finite 9223372036854775807 Greatest.

Example parse_boundary :
  parse signed31 (B "2147483647") = Some 2147483647 /\
  parse signed31 (B "2147483648") = Some 2147483648 /\
  parse limited31 (B "2147483648") = Some 2147483647 /\
  parse wide (B "2147483649") = Some 2147483649.
Proof. vm_compute. repeat split. Qed.

Example parse_very_large :
  parse signed31 (B "100000000000000000000000000000000") = Some marker /\
  parse wide (B "100000000000000000000000000000000") = Some 9223372036854775807 /\
  parse signed31 (B "100000000000000000000000000000000x") = None.
Proof. vm_compute. repeat split. Qed.

Example overflow_after_receipt :
  current signed31 Corrected (Times 100 110 80 120) 2147483632 = 2147483648 /\
  current limited31 Corrected (Times 100 110 80 120) 2147483632 = 2147483647.
Proof. vm_compute. repeat split. Qed.

Example two_initial_ages :
  current Exact Corrected (Times 100 110 80 120) 3 = 23 /\
  current Exact Conservative (Times 100 110 80 120) 3 = 40.
Proof. vm_compute. repeat split. Qed.

Example invalid_first :
  ordinary Exact [(s_age,B "x, 4")] = 0 /\
  ordinary Exact [(s_age,B "3");(s_age,B "4")] = 3.
Proof. vm_compute. repeat split. Qed.

(** Ten seconds after the formal epoch, so the timeline stays small. *)
Definition wall := mkCivil 0 1 1 0 0 10.
Definition no_extra : circumstances := Context True False False False False False wall
  (standard_calendar wall (mkCfg false true false false 0 0 true true true None))
  [] False (fun _ _ => False).
Definition local_cache := mkCfg false true false false 0 0 true true true None.
Definition local_policy := Policy Exact 1 TakeFirst (fun _ => 0)
  (standard_calendar wall local_cache []) false.
Definition directives := [(s_cache_control,B "max-age=21");(s_age,B "6, 7")].
Definition object := mkSt (B "http://a/") s_GET [] 200 directives 5 10.
Definition ignore_preferences := Preferences false false false.

Example no_validation_hit :
  hit no_extra local_policy local_cache [] object 14 Corrected ignore_preferences
    6 (Given 21) (emit 15 directives).
Proof.
  constructor.
  - exact I.
  - reflexivity.
  - split; [reflexivity|apply ordinary_date; reflexivity].
  - reflexivity.
  - split; discriminate.
  - left. reflexivity.
  - reflexivity.
  - constructor. reflexivity.
  - split; [reflexivity|]. split.
    + intros H. discriminate.
    + left. reflexivity.
  - apply optional_preferences.
  - rewrite one_age. reflexivity.
Qed.

Definition private_age := [(s_cache_control,B "s-maxage=1, max-age=30");(s_expires,B "0")].
Definition shared_policy := Policy Exact 1 TakeFirst (fun _ => 0)
  (standard_calendar wall local_cache []) true.
Definition duplicate_age := [(s_cache_control,B "max-age=8, max-age=10")].

Example policy_sensitive :
  lifetime_source shared_policy private_age 8 = Some 1 /\
  lifetime_source local_policy private_age 8 = Some 30 /\
  lifetime_source local_policy duplicate_age 8 = Some 8 /\
  lifetime_source (Policy Exact 1 TreatStale (fun _ => 0)
    (standard_calendar wall local_cache []) false) duplicate_age 8 = Some 0.
Proof. repeat split; reflexivity. Qed.

Example rounded_expiry :
  expires Exact 60 (fun _ => Some 179) 90 [] = 30.
Proof. reflexivity. Qed.

Example missing_date :
  lifetime_source (Policy Exact 60 TakeFirst (fun _ => 0) (fun _ => Some 179) false)
    [(s_expires,B "date")] 90 = Some 30.
Proof. reflexivity. Qed.

Example invalid_expiration :
  lifetime_source local_policy [(s_expires,B "0")] 90 = Some 0.
Proof. reflexivity. Qed.

Example stale_if_allowed :
  gate Exact local_cache [(s_cache_control,B "max-stale=5")]
    [] [] True (Given 10) 15 False False.
Proof.
  split; [reflexivity|]. split; [intros H; discriminate|].
  right. split; [split; [exact I|apply N.le_succ_diag_r || discriminate]|].
  split; [intros [H|[H _]]; discriminate|]. split; [tauto|].
  right. left. exists 5. split; [reflexivity|apply N.le_refl].
Qed.

Example stale_past_bound :
  ~ gate Exact local_cache [(s_cache_control,B "max-stale=5")]
    [] [] True (Given 10) 16 False False.
Proof.
  apply stale_without_permission; [reflexivity| |discriminate].
  intros (n & E & L). change (Some 5 = Some n) in E.
  injection E as <-. apply L. reflexivity.
Qed.

Example prohibition_wins :
  ~ gate Exact local_cache [(s_cache_control,B "max-stale")]
    [(s_cache_control,B "must-revalidate")] [] True (Given 10) 15 True False.
Proof. apply disconnected_still_bound; [discriminate|reflexivity]. Qed.

Example associated_expires :
  origin_expires false (fun _ => False) (fun v => v = B "stamp")
    [(s_expires,B "stamp")].
Proof.
  intros v V. right. right. change (In v [B "stamp"]) in V.
  destruct V as [<-|[]]. reflexivity.
Qed.

Example old_expires read z reason exception :
  date_policy (mkCivil 2023 11 14 22 13 20)
    (mkCfg false true false false 2023 0 true true true None)
    reason exception read ->
  read z (B "Wednesday, 14-Nov-73 22:13:21 GMT") =
    Some (N.of_nat (to_seconds (mkCivil 1973 11 14 22 13 21))).
Proof.
  intros H. eapply decoded_date; [exact H|].
  exact HFFieldPolicyDate.one_second_later.
Qed.
