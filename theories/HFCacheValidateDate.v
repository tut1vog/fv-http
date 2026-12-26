(** RFC 9111 §§4, 4.1, 4.3.4-5. Full timestamp version of cache
    selection and 304 identification. Use a single fixed reading
    context, also used by the freshness computation. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec Conditional Cache CacheMore
  HFUri HFContext HFFieldPolicyDate HFConditionalDate HFCacheAgeFresh HFCacheRangeHeaders
  HFCacheValidate HFCacheValidateRequest HFCacheValidateUpdate.
Import ListNotations String.StringSyntax.

Definition spelling c v := if k_date_ci c then canon_case v else v.
Definition seconds_at t c v :=
  option_map to_seconds (ReadDate t (spelling c v)).
Definition read_field t c name fs :=
  match field_values name fs with [v] => seconds_at t c v | _ => None end.
Definition stamp t c s :=
  match read_field t c s_date (s_resp s) with
  | Some d => d | None => s_resp_time s end.
Definition modified t c := read_field t c s_last_modified.

Lemma calendar_agrees t c zone s :
  N.of_nat (stamp t c s) =
  date_or_received (standard_calendar t c zone) (s_resp s) (N.of_nat (s_resp_time s)).
Proof.
  unfold stamp, read_field, seconds_at, spelling, date_or_received, standard_calendar.
  destruct (field_values _ _) as [|v [|]]; try reflexivity.
  destruct (ReadDate _ _); reflexivity.
Qed.

(** A sufficient test on the actual wire value. All IMF-fixdates pass.
    Successful RFC850 parses must be valid and within the full window. *)
Definition compatible_field t c n fs :=
  forall v, field_values n fs = [v] -> stable t (spelling c v).
Definition compatible_dates t c fs :=
  compatible_field t c s_date fs /\ compatible_field t c s_last_modified fs.

Lemma agrees t c n fs :
  c_year t = k_year c -> compatible_field t c n fs ->
  read_field t c n fs = cache_date_field c n fs.
Proof.
  intros Y H. unfold read_field, cache_date_field.
  destruct (field_values n fs) as [|v [|]] eqn:E; try reflexivity.
  unfold seconds_at. rewrite (stable_read _ _ (H v E)),Y. reflexivity.
Qed.

Lemma stamp_agrees t c s :
  c_year t = k_year c -> compatible_dates t c (s_resp s) ->
  stamp t c s = date_value c s.
Proof. intros Y [D _]. unfold stamp, date_value. now rewrite (agrees _ _ _ _ Y D). Qed.

Definition choose_at t r uri m q db rank (known : (stored -> nat) -> Prop)
    (reason : Prop) chosen :=
  let fits := usable r uri m q in
  let date := stamp t (config r) in
  let explicit := (exists x, In x db /\ missing x) ->
    (exists x, In x db /\ fits x /\ valid_vary x) ->
    valid_vary chosen /\
    forall x, In x db -> fits x -> valid_vary x -> date x <= date chosen in
  In chosen db /\ fits chosen /\ (forall f, rank = Some f -> known f) /\
  (explicit \/ reason) /\
  forall x, In x db -> fits x ->
    ((exists y, In y db /\ missing y) /\ valid_vary chosen /\ ~valid_vary x /\ explicit) \/
    (score rank x < score rank chosen \/
     (score rank chosen = score rank x /\ date x <= date chosen)).

Theorem chosen_latest t r u m q db rank known why s x :
  choose_at t r u m q db rank known why s ->
  In x db -> usable r u m q x -> valid_vary x -> score rank s = score rank x ->
  stamp t (config r) x <= stamp t (config r) s.
Proof.
  intros [_ [_ [_ [_ H]]]] I F V E.
  destruct (H x I F) as [[_ [_ [N _]]]|[L|[_ P]]]; [contradiction|lia|exact P].
Qed.

Section Update.
Variable t : civil.
Variable c : cache_cfg.
Variable conf : list field -> bool.

Definition strong_date fs :=
  match modified t c fs, read_field t c s_date fs with
  | Some lm, Some d => conf fs && (S lm <=? d)
  | _, _ => false end.
Definition strong fs :=
  (match resp_etag fs with Some e => negb (weak e) | None => false end) || strong_date fs.
Definition present fs := is_some (resp_etag fs) || is_some (modified t c fs).
Definition same_lm a b :=
  match modified t c a, modified t c b with
  | Some x, Some y => x =? y | _, _ => false end.
Definition strong_hit fs s :=
  tags_match strong_cmp fs (s_resp s) ||
  (strong_date fs && strong_date (s_resp s) && same_lm fs (s_resp s)).
Definition weak_hit fs s :=
  tags_match weak_cmp fs (s_resp s) || same_lm fs (s_resp s).

Inductive newest_at : list stored -> list stored -> Prop :=
| empty : newest_at [] []
| recent xs x : In x xs ->
    (forall y, In y xs -> stamp t c y <= stamp t c x) -> newest_at xs [x].

Definition targets_at fs pool hits :=
  if strong fs then hits = filter (strong_hit fs) pool
  else if present fs then newest_at (filter (weak_hit fs) pool) hits
  else hits = match pool with
    | [s] => if present (s_resp s) then [] else [s]
    | _ => [] end.

Theorem weak_newest fs pool hits x :
  targets_at fs pool hits -> strong fs = false -> present fs = true -> In x hits ->
  hits = [x] /\ In x pool /\ weak_hit fs x = true /\
  forall y, In y pool -> weak_hit fs y = true -> stamp t c y <= stamp t c x.
Proof.
  unfold targets_at. intros H S P I. rewrite S,P in H.
  inversion H as [|xs z J K]; subst; [contradiction|].
  destruct I as [<-|[]]. apply filter_In in J as [A B].
  repeat split; try assumption. intros y Y W. apply K, filter_In. auto.
Qed.

Hypothesis year_ok : c_year t = k_year c.
Definition domain xs := forall s, In s xs -> compatible_dates t c (s_resp s).

Lemma strong_agrees fs :
  compatible_dates t c fs -> strong_date fs = strong_time c conf fs.
Proof.
  intros [D L]. unfold strong_date, modified, strong_time.
  now rewrite (agrees _ _ _ _ year_ok D), (agrees _ _ _ _ year_ok L).
Qed.

Lemma present_agrees fs :
  compatible_dates t c fs -> present fs = any_validator c fs.
Proof.
  intros [_ L]. unfold present, modified, any_validator. now rewrite (agrees _ _ _ _ year_ok L).
Qed.

Lemma newest_agrees xs hits : domain xs ->
  (newest_at xs hits <-> latest c xs hits).
Proof.
  intros H. split; intros E; inversion E as [|ys z J K]; subst; constructor; auto;
    intros y Y; specialize (K y Y);
    rewrite (stamp_agrees _ _ _ year_ok (H y Y)),
      (stamp_agrees _ _ _ year_ok (H z J)) in *; assumption.
Qed.

Theorem targets_agree fs pool hits :
  compatible_dates t c fs -> domain pool ->
  (targets_at fs pool hits <-> targets c conf fs pool hits).
Proof.
  intros F P.
  assert (LM : forall s, In s pool ->
    same_lm fs (s_resp s) = times_match c fs (s_resp s)).
  { intros s I. unfold same_lm, modified, times_match.
    rewrite (agrees _ _ _ _ year_ok (proj2 F)),
      (agrees _ _ _ _ year_ok (proj2 (P s I))). reflexivity. }
  unfold targets_at, targets, strong, has_strong.
  rewrite (strong_agrees _ F), (present_agrees _ F).
  destruct (_ || _).
  - assert (E : filter (strong_hit fs) pool = filter (strong_match c conf fs) pool).
    { apply filter_ext_in. intros s I. unfold strong_hit, strong_match.
      now rewrite (strong_agrees _ F), (strong_agrees _ (P s I)), (LM s I). }
    now rewrite E.
  - destruct (any_validator c fs).
    + assert (E : filter (weak_hit fs) pool = filter (weak_match c fs) pool).
      { apply filter_ext_in. intros s I. unfold weak_hit, weak_match. now rewrite (LM s I). }
      rewrite E. apply newest_agrees. intros s I. apply P. now apply filter_In in I as [I _].
    + destruct pool as [|s [|y ys]]; try reflexivity.
      rewrite (present_agrees _ (P s (or_introl eq_refl))). reflexivity.
Qed.
End Update.

Definition validation_at t r uri m q db reply conf (policy : stored -> field_policy)
    sent received pool hits changes :=
  status reply = 304 /\ sent <= received /\
  restrict (initial r uri m q) db pool /\
  targets_at t (config r) conf (rfields reply) pool hits /\
  (forall s, In s hits -> refresh_ok (policy s) (rfields reply)) /\
  changes = map (fun s => (s,refreshed (policy s) (rfields reply) s sent received)) hits.

Theorem validation_agrees t r u m q db reply conf p a b pool hits changes :
  c_year t = k_year (config r) -> compatible_dates t (config r) (rfields reply) ->
  domain t (config r) pool ->
  (validation_at t r u m q db reply conf p a b pool hits changes <->
   validation r u m q db reply conf p a b pool hits changes).
Proof.
  intros Y D P. unfold validation_at. rewrite (targets_agree _ _ _ Y _ _ _ D P).
  split; [intros [A [B [C [E [F G]]]]]; constructor|intros [A B C E F G]]; auto 8.
Qed.

Lemma under P Q R : (P -> (Q <-> R)) -> (P /\ Q <-> P /\ R).
Proof. tauto. Qed.

Theorem selection_agrees t r u m q db rank known why s :
  c_year t = k_year (config r) -> domain t (config r) db ->
  (choose_at t r u m q db rank known why s <-> select r u m q db rank known why s).
Proof.
  intros Y D. unfold choose_at, select, better, recommended.
  apply under. intros I.
  assert (E : forall x, In x db -> stamp t (config r) x = date_value (config r) x)
    by (intros x X; exact (stamp_agrees _ _ _ Y (D x X))).
  rewrite (E s I).
  assert (K : forall P : stored -> Prop,
    (forall x, In x db -> P x -> valid_vary x ->
      stamp t (config r) x <= date_value (config r) s) <->
    (forall x, In x db -> P x -> valid_vary x ->
      date_value (config r) x <= date_value (config r) s)).
  { intros P. split; intros H x X; specialize (H x X); now rewrite (E x X) in *. }
  rewrite !K. apply under. intros _. apply under. intros _. apply under. intros _.
  split; intros G x X; specialize (G x X); rewrite (E x X) in *; now rewrite K in *.
Qed.

(** Use with head_batch. An absent Last-Modified is handled by
    same_header before invoking this equality. *)
Definition head_equal t c (other : bytes -> list bytes -> list bytes -> Prop)
    n a b :=
  if bytes_eqb n s_last_modified then
    exists x y d, a = [x] /\ b = [y] /\
      seconds_at t c x = Some d /\ seconds_at t c y = Some d
  else other n a b.

Definition representation t c trusted s (fallback : bool) :=
  let fs := s_resp s in
  mkRep true (stored_etag s)
    (match modified t c fs with
     | Some d => Some d
     | None => if fallback then Some (stamp t c s) else None end)
    (strong_date t c (fun _ => trusted) fs).

Lemma no_strong_fallback t c trusted s d :
  modified t c (s_resp s) = None ->
  if_range_true (representation t c trusted s true) (inr d) = false.
Proof.
  intros E. unfold representation, strong_date, if_range_true.
  rewrite E. reflexivity.
Qed.

Definition decision_at t c trusted s fallback q :=
  eval_pre (req_method q) (representation t c trusted s fallback)
    (mkConds None None (inm_field (req_fields q))
      (single_date t s_if_modified_since q) (range_field t q)
      (c_range (received_conditions c (req_fields q)))).

Theorem decision_agrees t c trusted s fallback q :
  c_year t = k_year c -> compatible_dates t c (s_resp s) ->
  safe_field t s_if_modified_since q -> safe_field t s_if_range q ->
  decision_at t c trusted s fallback q =
    decision c trusted s fallback (req_method q) (req_fields q).
Proof.
  intros Y D M R.
  assert (A : range_field t q = if_range_field (k_year c) (req_fields q)).
  { unfold range_field, if_range_field, HFConditionalDate.seconds, http_date. unfold safe_field in R.
    destruct (field_values _ _) as [|v [|w l]]; try reflexivity.
    rewrite (stable_read _ _ (R _ eq_refl)),Y. reflexivity. }
  unfold decision_at, decision, representation.
  rewrite (safe_single _ _ _ M), Y, A,
    (strong_agrees _ _ _ Y _ D), (stamp_agrees _ _ _ Y D).
  unfold modified. rewrite (agrees _ _ _ _ Y (proj2 D)).
  unfold received_conditions, cache_conds, parse_conds.
  cbn [c_range c_inm c_ims c_ir].
  unfold cache_rep, stored_rep, cache_lm_strong, stored_lm, strong_time.
  destruct fallback, (cache_date_field c s_last_modified (s_resp s)) as [lm|];
    try rewrite Nat.add_1_r; reflexivity.
Qed.

(** The very next second can change the century. Avoid computing a
    unary count of seconds since year zero in the executable example. *)
Example boundary_second :
  let t := mkCivil 2026 1 1 0 0 0 in
  let v := B "Thursday, 01-Jan-76 00:00:01 GMT" in
  http_date_civil (c_year t) v = Some (mkCivil 2076 1 1 0 0 1) /\
  ReadDate t v = Some (mkCivil 1976 1 1 0 0 1).
Proof. vm_compute. auto. Qed.

(** Entity tag transport in carries only tests the inl branch.
    The three date-valued alternatives use the full reader. *)
Definition generating_at t c trusted base validating before after (reason : Prop) :=
  start_from base before /\ conditions_only before after /\
  (forall s, In s validating -> s_uri s = req_target before) /\
  ((exists s tag, In s validating /\ stored_etag s = Some tag /\ carries c after tag) \/
   (exists s lm, validating = [s] /\ modified t c (s_resp s) = Some lm /\
    ((~ subrange after /\ single_date t s_if_modified_since after = Some lm) \/
     (subrange after /\ stored_etag s = None /\
      (single_date t s_if_unmodified_since after = Some lm \/
       (strong_date t c (fun _ => trusted) (s_resp s) = true /\
        range_field t after = Some (Some (inr lm)))))))) /\
  (forall s tag, In s validating -> stored_etag s = Some tag -> carries c after tag) /\
  (forall s lm, validating = [s] -> ~ subrange after ->
   modified t c (s_resp s) = Some lm ->
   single_date t s_if_modified_since after = Some lm \/ reason).

Theorem include_modified t c trusted base s before after lm :
  generating_at t c trusted base [s] before after False ->
  ~ subrange after -> modified t c (s_resp s) = Some lm ->
  single_date t s_if_modified_since after = Some lm.
Proof.
  intros [_ [_ [_ [_ [_ H]]]]] N L. destruct (H s lm eq_refl N L); tauto.
Qed.

Theorem all_strong_updates t r u m q db reply conf p a b pool hits changes s :
  validation_at t r u m q db reply conf p a b pool hits changes ->
  strong t (config r) conf (rfields reply) = true ->
  (In s hits <->
    In s db /\ initial r u m q s /\ strong_hit t (config r) conf (rfields reply) s = true).
Proof.
  intros [_ [_ [R [H _]]]] S. unfold targets_at in H. rewrite S in H.
  rewrite H, filter_In, (restricted _ _ _ _ R). tauto.
Qed.
