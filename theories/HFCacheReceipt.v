(** RFC 9110 §5.6.7 and RFC 9111 §§3.2, 4.2, 4.3.4.
    A retained field can predate the most recent validation. Keep the
    interpretation context separately from the bytes used on the wire. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Grammar Spec Conditional Cache CacheMore HFContext HFCacheRangeHeaders HFCacheValidate HFCacheValidateRequest
  HFCacheValidateUpdate HFCacheValidateDate HFCacheAge HFCacheAgeFresh HFCacheAgeServe.
Import ListNotations.

Record entry := Item { value : stored; received : bytes -> civil;
  latest : list field }.
Definition initial s t := Item s (fun _ => t) (s_resp s).
Definition replace p fs n :=
  if skipped p n then false else
  match field_values n fs with [] => false | _ => true end.
Definition update p fs old sent t :=
  Item (refreshed p fs (value old) sent (to_seconds t))
    (fun n => if replace p fs n then t else received old n) fs.

Inductive history : entry -> Prop :=
| first s t : civil_ok t = true -> s_resp_time s = to_seconds t ->
    history (initial s t)
| later p fs old sent t : history old -> refresh_ok p fs ->
    civil_ok t = true -> sent <= to_seconds t ->
    history (update p fs old sent t).

Definition fields e := s_resp (value e).
Definition date c n e := read_field (received e n) c n (fields e).
Theorem origin_ok e : history e -> forall n, civil_ok (received e n) = true.
Proof.
  induction 1; intros n; [assumption|]. cbn [update received].
  destruct (replace p fs n); auto.
Qed.
Theorem changed p fs old sent t c n :
  replace p fs n = true ->
  date c n (update p fs old sent t) = read_field t c n fs.
Proof.
  intros E. unfold date, fields, read_field.
  cbn [update value received refreshed s_resp]. rewrite E.
  unfold replace in E. destruct (skipped p n) eqn:S; [discriminate|].
  rewrite replaced; [reflexivity|exact S|]. intros F. rewrite F in E. discriminate.
Qed.
Theorem unchanged p fs old sent t c n :
  replace p fs n = false ->
  date c n (update p fs old sent t) = date c n old.
Proof.
  intros E. unfold date, fields, read_field.
  cbn [update value received refreshed s_resp]. rewrite E.
  rewrite retained; [reflexivity|]. unfold replace in E.
  destruct (skipped p n); [auto|]. destruct (field_values n fs); [auto|discriminate].
Qed.

(** The same raw string can legitimately be interpreted twice.
    An unchanged field keeps its old reading even if the new receipt
    time would give the string a different century. *)
Theorem retained_lm p fs old sent t c :
  field_values s_last_modified fs = [] ->
  date c s_last_modified (update p fs old sent t) = date c s_last_modified old.
Proof.
  intros H. apply unchanged. unfold replace. rewrite H.
  now destruct (skipped p s_last_modified).
Qed.

Definition reader c e n := standard_calendar (received e n) c [].
Definition reference c e :=
  date_or_received (reader c e s_date) (fields e) (N.of_nat (s_resp_time (value e))).
Definition series c e instant :=
  Times (N.of_nat (s_req_time (value e))) (N.of_nat (s_resp_time (value e)))
    (reference c e) instant.
Definition lifetime p c e :=
  match choose (duplicate p) (priority (shared p) (fields e))
      (seconds (arithmetic p) (recovery p)) with
  | Some n => Some n
  | None => choose (duplicate p) (field_values s_expires (fields e))
      (expires (arithmetic p) (tick p) (reader c e s_expires) (reference c e))
  end.

Theorem reference_stamp c e :
  reference c e = N.of_nat (stamp (received e s_date) c (value e)).
Proof. symmetry. apply calendar_agrees. Qed.

Definition same_reading p c e n :=
  forall v, In v (field_values n (fields e)) ->
    reader c e n v = calendar_read p v.
Lemma same_reference p c e :
  same_reading p c e s_date ->
  reference c e = date_or_received (calendar_read p) (fields e)
      (N.of_nat (s_resp_time (value e))).
Proof.
  unfold same_reading, reference, date_or_received.
  destruct (field_values s_date (fields e)) as [|v [|w vs]]; try reflexivity.
  intros H. now rewrite (H v (or_introl eq_refl)).
Qed.
Theorem same_series p c e instant :
  same_reading p c e s_date ->
  series c e instant = timeline p (value e) instant.
Proof. intro D. unfold series. now rewrite (same_reference _ _ _ D). Qed.
Theorem same_lifetime p c e :
  same_reading p c e s_date -> same_reading p c e s_expires ->
  lifetime p c e =
    lifetime_source p (fields e) (N.of_nat (s_resp_time (value e))).
Proof.
  intros D E. unfold lifetime, lifetime_source. rewrite (same_reference _ _ _ D).
  destruct (choose _ _ _); [reflexivity|].
  unfold same_reading in E.
  destruct (field_values s_expires (fields e)) as [|v [|w vs]]; [reflexivity| |];
    destruct (duplicate p); cbn [choose]; try reflexivity;
    unfold expires; now rewrite (E v (or_introl eq_refl)).
Qed.

Lemma single_receipt p c s t :
  calendar_read p = standard_calendar t c [] ->
  forall n, same_reading p c (initial s t) n.
Proof. intros H n v _. rewrite H. reflexivity. Qed.

(** RFC 9111 §4.3.4. Keep the timestamps of both stored validators
    when comparing them with the freshly received 304. *)
Section Selection.
Variable c : cache_cfg.
Variable conf : list field -> bool.
Variable t : civil.
Variable fs : list field.

Definition same_time e :=
  match modified t c fs, date c s_last_modified e with
  | Some x, Some y => x =? y | _, _ => false end.
Definition reliable e :=
  match date c s_last_modified e, date c s_date e with
  | Some lm, Some d => conf (fields e) && (S lm <=? d)
  | _, _ => false end.
Definition matches_strong e :=
  tags_match strong_cmp fs (fields e) ||
    (strong_date t c conf fs && reliable e && same_time e).
Definition matches_weak e :=
  tags_match weak_cmp fs (fields e) || same_time e.
Definition newest xs ys :=
  (xs = [] /\ ys = []) \/
  exists x, In x xs /\ ys = [x] /\
    forall y, In y xs -> (reference c y <= reference c x)%N.
Definition targets (pool hits : list entry) :=
  if strong t c conf fs then hits = filter matches_strong pool
  else if present t c fs then newest (filter matches_weak pool) hits
  else hits = match pool with
    | [e] => if is_some (resp_etag (fields e)) || is_some (date c s_last_modified e)
             then [] else [e]
    | _ => [] end.

Theorem single_weak pool hits x :
  strong t c conf fs = false -> present t c fs = true ->
  targets pool hits -> In x hits ->
  hits = [x] /\ In x pool /\ matches_weak x = true /\
    forall y, In y pool -> matches_weak y = true ->
      (reference c y <= reference c x)%N.
Proof.
  unfold targets. intros S P. rewrite S,P.
  intros [[_ ->]|(e&I&->&H)] A; [contradiction|].
  destruct A as [<-|[]]. apply filter_In in I as [B C].
  repeat split; auto. intros y Y W. apply H,filter_In. auto.
Qed.

Theorem all_strong pool hits e :
  strong t c conf fs = true -> targets pool hits ->
  (In e hits <-> In e pool /\ matches_strong e = true).
Proof. unfold targets. intros S. rewrite S. intros ->. apply filter_In. Qed.
End Selection.

Inductive candidates (fits : stored -> Prop) : list entry -> list entry -> Prop :=
| Done : candidates fits [] []
| Include e db pool : fits (value e) -> candidates fits db pool ->
    candidates fits (e::db) (e::pool)
| Exclude e db pool : ~fits (value e) -> candidates fits db pool ->
    candidates fits (e::db) pool.

Lemma projected fits db pool :
  candidates fits db pool -> restrict fits (map value db) (map value pool).
Proof. induction 1; cbn [map]; constructor; assumption. Qed.

Lemma in_pool fits db pool e :
  candidates fits db pool -> In e pool -> In e db.
Proof. induction 1; cbn [In]; intuition. Qed.

Lemma in_targets c conf t fs pool hits e :
  targets c conf t fs pool hits -> In e hits -> In e pool.
Proof.
  unfold targets. destruct (strong t c conf fs).
  - intros -> I. apply filter_In in I. tauto.
  - destruct (present t c fs).
    + intros [[_ ->]|(x&I&->&_)] J; [contradiction|].
      destruct J as [<-|[]]. apply filter_In in I. tauto.
    + destruct pool as [|x [|y ys]]; try (intros -> J; contradiction).
      destruct (_ || _); intros -> J; [contradiction|exact J].
Qed.

Definition validation r u m q db reply conf pol sent t pool hits changes :=
  status reply = 304 /\ civil_ok t = true /\ sent <= to_seconds t /\
  Forall history db /\
  candidates (HFCacheValidate.initial r u m q) db pool /\
  targets (config r) conf t (rfields reply) pool hits /\
  (forall e, In e hits -> refresh_ok (pol e) (rfields reply)) /\
  changes = map (fun e => (e,update (pol e) (rfields reply) e sent t)) hits.
Theorem preserved r u m q db reply conf pol sent t pool hits changes e f :
  validation r u m q db reply conf pol sent t pool hits changes ->
  In (e,f) changes ->
  In e db /\ history f /\ s_resp_time (value f) = to_seconds t.
Proof.
  intros [_ [V [L [H [P [T [K ->]]]]]]] I. apply in_map_iff in I as (a&E&A).
  injection E as <- <-.
  pose proof (in_targets _ _ _ _ _ _ _ T A) as J.
  pose proof (in_pool _ _ _ _ P J) as U. split; [exact U|]. split; [|reflexivity].
  apply later; [eapply Forall_forall; eauto|apply K; auto|assumption|assumption].
Qed.
