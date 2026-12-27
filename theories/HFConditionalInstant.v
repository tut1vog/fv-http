(** RFC 9110 §§5.6.7, 13.1.3–5. A civil date can end in :60.
    [to_seconds] loses the distinction between that instant and the start
    of the following minute. Keep both operands civil through comparison.
    This entry point covers an origin that has admitted the request. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec Conditional Cache CacheMore Origin
  HFContext HFStatus HFConditional HFFieldPolicyDate HFConditionalDate
  HFProcessing HFProcessingDate HFUri.
Import ListNotations String.StringSyntax.

(** Years are ordered first. Within a year [rank] uses 61 slots per
    minute. This is a comparison key only, never a duration or age. *)
Definition order (a b : civil) :=
  match Nat.compare (c_year a) (c_year b) with
  | Eq => N.compare (rank a) (rank b)
  | c => c
  end.

Lemma order_refl a : order a a = Eq.
Proof. unfold order. rewrite Nat.compare_refl, N.compare_refl. reflexivity. Qed.

Lemma earlier_year a b : c_year a < c_year b -> order a b = Lt.
Proof. intros H. unfold order. rewrite (proj2 (Nat.compare_lt_iff _ _) H). reflexivity. Qed.

Lemma earlier_in_year a b : c_year a = c_year b ->
  calendarKey a < calendarKey b -> order a b = Lt.
Proof.
  intros Y H. unfold order. rewrite Y, Nat.compare_refl, !rank_correct.
  apply N.compare_lt_iff. lia.
Qed.

(** Supply the actual last modification date, before conversion to the
    legacy context. Absence and the old projection must agree. *)
Definition ready now lm x q :=
  civil_ok now = true /\ x_role x = ROrigin /\ Admit x q /\
  (forall t, lm = Some t -> civil_ok t = true) /\
  r_lm (x_rep x) = option_map to_seconds lm.

Definition compare_field now lm n q :=
  match field_values n (req_fields q), lm with
  | [v], Some t => option_map (fun d => order d t) (ReadDate now v)
  | _, _ => None
  end.

(** Only a date-valued If-Range needs a different comparison. Missing,
    malformed and entity-tag values retain the existing step 5 rules. *)
Definition range_step now lm x q :=
  match compare_field now lm s_if_range q with
  | None => last_step now x q
  | Some Eq => VGo (bytes_eqb (req_method q) s_GET && presentb s_range q &&
                     r_lm_strong (x_rep x))
  | _ => VGo false
  end.

Definition unchanged now lm q :=
  get_or_head (req_method q) &&
    match compare_field now lm s_if_modified_since q with
    | Some Eq | Some Gt => true
    | _ => false
    end.

Definition fails now lm x q :=
  if presentb s_if_match q then
    negb (match_any strong_cmp (x_rep x) (listval (field_values s_if_match (req_fields q))))
  else match compare_field now lm s_if_unmodified_since q with
       | Some Lt => true
       | _ => false
       end.

Definition verdict_at now lm x q :=
  if fails now lm x q then VFail true
  else if presentb s_if_none_match q then
    if match_any weak_cmp (x_rep x) (listval (field_values s_if_none_match (req_fields q)))
    then if get_or_head (req_method q) then VNotModified else VFail false
    else range_step now lm x q
  else if unchanged now lm q then VNotModified else range_step now lm x q.

Definition check now lm lv x q v :=
  v = verdict_at now lm x q \/
  (lv <> Should /\ fails now lm x q = false /\ ~ present s_if_none_match q /\
   unchanged now lm q = true /\ v = range_step now lm x q).

(** Reuse the response and range obligations for admitted requests. *)
Definition answer lv x q v o :=
  match v with
  | VGo h => RangeResult lv x q h o
  | VNotModified => exists base r, o = ONotModified r /\ x_base x base /\
      Gen304 lv x q base r /\ Framed (req_method q) r
  | VFail e =>
      (exists r, o = OFailed r /\ status r = 412 /\ Framed (req_method q) r /\ Explained lv q r) \/
      (e = true /\ x_applied x = true /\ state_changing (req_method q) = true /\
       exists r, o = OAlready r /\ is_2xx (status r) = true /\ status r <> 206 /\ Framed (req_method q) r)
  end.

Definition processing now lm lv x q o :=
  ready now lm x q /\ exists v, check now lm lv x q v /\ answer lv x q v o.

Definition run now lm x q bnd b :=
  match verdict_at now lm x q with
  | VNotModified => ONotModified (mkResp 304 (gen_304 (rfields b)) [])
  | VFail _ => OFailed (mkResp 412 [] (err_body q))
  | VGo h => exec_range x q bnd h b
  end.

Theorem agrees now lm x q bnd b :
  ready now lm x q -> verdict_at now lm x q = decide now x q ->
  run now lm x q bnd b = execAt now x q bnd b.
Proof.
  intros [_ [_ [A _]]] E. unfold run, execAt.
  rewrite (proj1 A), (proj2 (admitb_spec _ _) A), E. reflexivity.
Qed.

Lemma open_range now lm x q :
  verdict_at now lm x q = VGo true -> req_method q = s_GET /\ present s_range q.
Proof.
  assert (G : range_step now lm x q = VGo true -> req_method q = s_GET /\ present s_range q).
  { unfold range_step. destruct (compare_field _ _ _ _) as [[| |]|]; try discriminate.
    - intros E. injection E as E. rewrite !andb_true_iff, bytes_eqb_eq, presentb_spec in E. tauto.
    - unfold last_step, step5. cbn [c_range].
      destruct (bytes_eqb (req_method q) s_GET && presentb s_range q) eqn:E; [|discriminate].
      rewrite andb_true_iff, bytes_eqb_eq, presentb_spec in E. auto. }
  unfold verdict_at. repeat match goal with
  | |- context [if ?b then _ else _] => destruct b
  end; try discriminate; exact G.
Qed.

Theorem run_sound now lm lv x q bnd b :
  ready now lm x q -> x_base x b -> one_ctype b ->
  (lv = Should -> Chosen x q bnd b) ->
  processing now lm lv x q (run now lm x q bnd b).
Proof.
  intros R B C H. split; [exact R|]. exists (verdict_at now lm x q).
  split; [left; reflexivity|]. unfold run.
  destruct (verdict_at now lm x q) as [h| |e] eqn:E; cbn [answer].
  - apply exec_range_result; try assumption. intros ->. exact (open_range _ _ _ _ E).
  - pose proof (gen_304_ok lv x q b) as G. exists b, (mkResp 304 (gen_304 (rfields b)) []).
    split; [reflexivity|]. split; [exact B|]. split; [exact G|]. exact (framed_304 lv x q b _ G).
  - left. exists (mkResp 412 [] (err_body q)). split; [reflexivity|]. split; [reflexivity|].
    split; [apply err_framed; [lia|reflexivity|reflexivity]|apply err_explained].
Qed.

Theorem stale_write now lm lv x q o :
  ~ present s_if_match q ->
  compare_field now lm s_if_unmodified_since q = Some Lt ->
  x_applied x = false -> processing now lm lv x q o ->
  exists r, o = OFailed r /\ status r = 412.
Proof.
  intros M L A [_ [v [D R]]]. apply presentb_false in M.
  assert (F : fails now lm x q = true) by (unfold fails; now rewrite M, L).
  destruct D as [->|[_ [D _]]]; [|congruence].
  unfold verdict_at in R. rewrite F in R. cbn [answer] in R.
  destruct R as [(r & -> & Z & _)|[_ [E _]]]; [eauto|congruence].
Qed.

(** §8.8.2.1 paragraph 4. When a server clock and a modification time
    are both available, clamp the latter before rendering Last-Modified. *)
Definition last_modified org meta :=
  match order meta org with Gt => org | _ => meta end.

Theorem no_future org meta : order (last_modified org meta) org <> Gt.
Proof.
  unfold last_modified. destruct (order meta org) eqn:E;
    [rewrite E|rewrite E|rewrite order_refl]; discriminate.
Qed.

Module Leap.
Definition inserted := mkCivil 2016 12 31 23 59 60.
Definition midnight := mkCivil 2017 1 1 0 0 0.
Definition wire := B "Sat, 31 Dec 2016 23:59:60 GMT".
Definition base := mkResp 200 [] [x61; x62].
Definition origin t := origin_ctx 2017 200 (mkRep true None (Some (to_seconds t)) true)
  false true base (rbody base).
Definition request_for m n := mkRequest m (B "/") (1,1) [(n, wire)] [] [].
Definition update := request_for s_PUT_h s_if_unmodified_since.
Definition get := request_for s_GET s_if_modified_since.
Definition partial := mkRequest s_GET (B "/") (1,1)
  [(s_if_range,wire);(s_range,B "bytes=0-0")] [] [].

End Leap.
Import Leap.
Example boundary :
  ReadDate midnight wire = Some inserted /\
  order inserted midnight = Lt /\ last_modified inserted midnight = inserted /\
  order (mkCivil 2015 6 30 23 59 60) (mkCivil 2015 7 1 0 0 0) = Lt.
Proof. repeat split; reflexivity. Qed.

Example update_ready :
  ready midnight (Some midnight) (origin midnight) update.
Proof.
  repeat split; try reflexivity. intros t H. injection H as <-. reflexivity.
Qed.

Example responses :
  run midnight (Some midnight) (origin midnight) update [] base =
    OFailed (mkResp 412 [] (err_body update)) /\
  run midnight (Some midnight) (origin midnight) get [] base = OPerform base /\
  run midnight (Some midnight) (origin midnight) partial [] base = OPerform base /\
  verdict_at midnight (Some inserted) (origin inserted) partial = VGo true /\
  verdict_at midnight (Some inserted) (origin inserted) get = VNotModified.
Proof. repeat split; reflexivity. Qed.

(** Compatibility with the coarse projection used for elapsed time.
    Strict order can collapse to equality at a leap second. *)
Lemma month_step y a b : 1 <= a -> a < b ->
  days_before_month y a + month_days y a <= days_before_month y b.
Proof.
  intros A H. induction H.
  - destruct a; [lia|]. reflexivity.
  - destruct m; [lia|]. cbn [days_before_month] in *. lia.
Qed.

Lemma year_step a b : a < b ->
  days_before_year a + (if leap a then 366 else 365) <= days_before_year b.
Proof.
  intros H. induction H; [reflexivity|]. cbn [days_before_year]. lia.
Qed.

Lemma last_month y :
  days_before_month y 13 = (if leap y then 366 else 365).
Proof. cbn [days_before_month month_days]. destruct (leap y); reflexivity. Qed.

Lemma order_seconds a b :
  civil_ok a = true -> civil_ok b = true -> order a b <> Gt ->
  to_seconds a <= to_seconds b.
Proof.
  unfold civil_ok, order, to_seconds. rewrite !andb_true_iff, !Nat.leb_le.
  destruct a as [y m d h i s], b as [Y M D H I S].
  cbn [c_year c_month c_day c_hour c_min c_sec].
  replace 86400 with (24 * 3600) by reflexivity.
  intros A B K. destruct (Nat.compare y Y) eqn:E; [| |contradiction].
  - apply Nat.compare_eq in E. subst Y.
    rewrite !rank_correct, <- Nat2N.inj_compare in K.
    apply Nat.compare_le_iff in K. unfold calendarKey in K.
    cbn [c_month c_day c_hour c_min c_sec] in K.
    pose proof (month_days_le y M).
    destruct (Nat.lt_trichotomy m M) as [L|[L|L]].
    + pose proof (month_step y m M ltac:(lia) L). lia.
    + subst M. lia.
    + lia.
  - apply Nat.compare_lt_iff in E. pose proof (year_step _ _ E).
    pose proof (month_step y m 13 ltac:(lia) ltac:(lia)) as T.
    rewrite last_month in T. lia.
Qed.

Lemma last_modified_seconds org meta :
  civil_ok org = true -> civil_ok meta = true ->
  to_seconds (last_modified org meta) = Nat.min (to_seconds meta) (to_seconds org).
Proof.
  intros O M. unfold last_modified. destruct (order meta org) eqn:E; symmetry.
  - apply Nat.min_l, order_seconds; congruence.
  - apply Nat.min_l, order_seconds; congruence.
  - apply Nat.min_r, order_seconds; try assumption.
    unfold order in E |- *. rewrite Nat.compare_antisym, N.compare_antisym.
    destruct (Nat.compare _ _), (N.compare _ _); cbn in *; congruence.
Qed.

(** §13.1.5 exact equality includes the seconds digit, even when it is 60. *)
Theorem exact_match a b :
  civil_ok a = true -> civil_ok b = true -> (order a b = Eq <-> a = b).
Proof.
  intros A B. split; [|intros ->; apply order_refl].
  unfold order. destruct (Nat.compare _ _) eqn:E; try discriminate.
  apply Nat.compare_eq in E. rewrite !rank_correct, <- Nat2N.inj_compare.
  intros H. apply Nat.compare_eq in H.
  pose proof (month_days_le (c_year a) (c_month a)).
  pose proof (month_days_le (c_year b) (c_month b)).
  unfold civil_ok in A, B. rewrite !andb_true_iff, !Nat.leb_le in A, B.
  unfold calendarKey in H. destruct a as [y m d h i s], b as [Y M D hh I S].
  cbn [c_year c_month c_day c_hour c_min c_sec] in *. f_equal; lia.
Qed.
