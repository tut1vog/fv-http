(** RFC 9111 §§4.3.4–5. Use the same civil clock and per-field receipt
    history as [HFCacheInstant] for validation and HEAD freshening. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec Conditional Cache CacheMore
  HFUri HFContext HFFieldPolicyDate HFCacheRangeHeaders HFCacheValidate
  HFCacheValidateRequest HFCacheValidateUpdate.
From FvHttp Require HFConditionalInstant HFCacheInstant HFCacheReceipt HFCacheValidateDate.
Import ListNotations String.StringSyntax.
Module I := HFConditionalInstant.
Module C := HFCacheInstant.
Module R := HFCacheReceipt.
Module D := HFCacheValidateDate.

(** Read only the fields and receipt clock of the incoming response. *)
Definition received t fs := R.initial (mkSt [] s_GET [] 304 fs 0 (to_seconds t)) t.
Definition lm c e := C.field c s_last_modified e.
Definition reliable c conf e := C.strong c (conf (R.fields e)) e.
Definition strong c conf t fs :=
  (match resp_etag fs with Some tag => negb (weak tag) | None => false end)
    || reliable c conf (received t fs).
Definition present c e := is_some (resp_etag (R.fields e)) || is_some (lm c e).
Definition same_time c a b :=
  match lm c a, lm c b with
  | Some x, Some y => match I.order x y with Eq => true | _ => false end
  | _, _ => false end.
Definition matches_strong c conf t fs e :=
  let a := received t fs in
  tags_match strong_cmp fs (R.fields e) ||
    (reliable c conf a && reliable c conf e && same_time c a e).
Definition matches_weak c t fs e :=
  tags_match weak_cmp fs (R.fields e) || same_time c (received t fs) e.

Definition newest arrival c xs ys :=
  (xs = [] /\ ys = []) \/
  exists x, In x xs /\ ys = [x] /\ forall y, In y xs -> C.before arrival c y x.

Definition targets arrival c conf t fs pool hits :=
  if strong c conf t fs then hits = filter (matches_strong c conf t fs) pool
  else if present c (received t fs) then newest arrival c (filter (matches_weak c t fs) pool) hits
  else hits = match pool with
    | [e] => if present c e then [] else [e]
    | _ => [] end.

Theorem all_strong arrival c conf t fs pool hits e :
  strong c conf t fs = true -> targets arrival c conf t fs pool hits ->
  (In e hits <-> In e pool /\ matches_strong c conf t fs e = true).
Proof. unfold targets. intros S. rewrite S. intros ->. apply filter_In. Qed.

Theorem single_weak arrival c conf t fs pool hits x :
  strong c conf t fs = false -> present c (received t fs) = true ->
  targets arrival c conf t fs pool hits -> In x hits ->
  hits = [x] /\ In x pool /\ matches_weak c t fs x = true /\
    forall y, In y pool -> matches_weak c t fs y = true -> C.before arrival c y x.
Proof.
  unfold targets. intros S P. rewrite S,P.
  intros [[_ ->]|(e&J&->&H)] A; [contradiction|].
  destruct A as [<-|[]]. apply filter_In in J as [B K].
  repeat split; auto. intros y Y W. apply H,filter_In. auto.
Qed.

Lemma in_targets arrival c conf t fs pool hits e :
  targets arrival c conf t fs pool hits -> In e hits -> In e pool.
Proof.
  unfold targets. destruct (strong _ _ _ _).
  - intros -> J. apply filter_In in J. tauto.
  - destruct (present _ _).
    + intros [[_ ->]|(x&J&->&_)] X; [contradiction|].
      destruct X as [<-|[]]. apply filter_In in J. tauto.
    + destruct pool as [|x [|y ys]]; try (intros -> J; contradiction).
      destruct (present _ _); intros -> J; [contradiction|exact J].
Qed.

Definition validation arrival r u m q db reply conf pol sent t pool hits changes :=
  status reply = 304 /\ civil_ok t = true /\ sent <= to_seconds t /\
  C.recorded arrival db /\ R.candidates (initial r u m q) db pool /\
  targets arrival (config r) conf t (rfields reply) pool hits /\
  (forall e, In e hits -> refresh_ok (pol e) (rfields reply)) /\
  changes = map (fun e => (e,R.update (pol e) (rfields reply) e sent t)) hits.

Theorem preserved arrival r u m q db reply conf pol sent t pool hits changes e f :
  validation arrival r u m q db reply conf pol sent t pool hits changes ->
  In (e,f) changes ->
  In e db /\ f = R.update (pol e) (rfields reply) e sent t /\ C.arrived f t.
Proof.
  intros [_ [V [L [H [P [T [K ->]]]]]]] J. apply in_map_iff in J as (a&E&A).
  injection E as <- <-.
  pose proof (in_targets _ _ _ _ _ _ _ _ T A) as W.
  pose proof (R.in_pool _ _ _ _ P W) as U. split; [exact U|]. split; [reflexivity|].
  apply C.later; [exact (C.history _ _ (H _ U))|apply K; auto|assumption|assumption].
Qed.

Lemma retained_time p fs old sent t c n :
  R.replace p fs n = false ->
  C.field c n (R.update p fs old sent t) = C.field c n old.
Proof.
  intros E. unfold C.field, R.fields.
  cbn [R.update R.value R.received refreshed s_resp]. rewrite E.
  rewrite retained; [reflexivity|]. unfold R.replace in E.
  destruct (skipped p n); [auto|]. destruct (field_values n fs); [auto|discriminate].
Qed.

Lemma replaced_time p fs old sent t c n :
  R.replace p fs n = true ->
  C.field c n (R.update p fs old sent t) = C.field c n (received t fs).
Proof.
  intros E. unfold C.field, R.fields.
  cbn [R.update R.value R.received refreshed s_resp]. rewrite E.
  unfold R.replace in E. destruct (skipped p n) eqn:S; [discriminate|].
  rewrite replaced; [reflexivity|exact S|]. intros F. rewrite F in E. discriminate.
Qed.

(** Compatibility only involves dates compared during selection.
    Neither missing nor invalid field values need a fabricated date. *)
Definition strength_safe c e := C.pair (lm c e) (C.field c s_date e).
Definition safe arrival c t fs pool :=
  let a := received t fs in
  strength_safe c a /\
  forall e, In e pool ->
    strength_safe c e /\ C.pair (lm c a) (lm c e) /\ C.ordered_dates arrival c pool e.

Lemma reliable_same c conf e :
  strength_safe c e -> reliable c conf e = R.reliable c conf e.
Proof. intros H. exact (C.strong_same _ _ _ H). Qed.

Lemma present_same c e :
  present c e = (is_some (resp_etag (R.fields e)) || is_some (R.date c s_last_modified e)).
Proof.
  unfold present, lm. rewrite C.projection. destruct (C.field _ _ _); reflexivity.
Qed.

Lemma same_time_agrees c t fs e :
  C.pair (lm c (received t fs)) (lm c e) ->
  same_time c (received t fs) e = R.same_time c t fs e.
Proof.
  unfold same_time,lm,R.same_time.
  change (D.modified t c fs) with (R.date c s_last_modified (received t fs)).
  rewrite !C.projection.
  destruct (C.field _ _ _) as [x|], (C.field _ _ _) as [y|]; try reflexivity.
  intros P. rewrite (P x y eq_refl eq_refl). cbn [option_map].
  destruct (Nat.compare _ _) eqn:E; symmetry.
  - apply Nat.compare_eq in E. apply Nat.eqb_eq. exact E.
  - apply Nat.compare_lt_iff in E. apply Nat.eqb_neq. lia.
  - apply Nat.compare_gt_iff in E. apply Nat.eqb_neq. lia.
Qed.

Lemma newest_same arrival c xs ys :
  C.recorded arrival xs ->
  (forall e, In e xs -> C.ordered_dates arrival c xs e) ->
  (newest arrival c xs ys <-> R.newest c xs ys).
Proof.
  intros A O.
  assert (E : forall x y, In x xs -> In y xs ->
      (C.before arrival c y x <-> (R.reference c y <= R.reference c x)%N)).
  { intros x y X Y. unfold C.before. rewrite (O x X y Y), !R.reference_stamp.
    rewrite <- (C.date_projection _ c _ (A y Y)), <- (C.date_projection _ c _ (A x X)).
    rewrite Nat.compare_le_iff. unfold C.D.timestamp. lia. }
  split; intros [F|(x&X&Z&J)]; try (left; assumption);
    right; exists x; repeat split; try assumption; intros y Y;
    apply (E x y X Y); auto.
Qed.

Theorem targets_same arrival c conf t fs pool hits :
  C.recorded arrival pool -> safe arrival c t fs pool ->
  (targets arrival c conf t fs pool hits <-> R.targets c conf t fs pool hits).
Proof.
  intros A [B P]. unfold targets,R.targets,strong,D.strong.
  rewrite (reliable_same _ conf _ B),present_same.
  change (R.reliable c conf (received t fs)) with (D.strong_date t c conf fs).
  change (is_some (resp_etag (R.fields (received t fs))) ||
          is_some (R.date c s_last_modified (received t fs))) with (D.present t c fs).
  destruct (_ || _).
  - assert (E : filter (matches_strong c conf t fs) pool =
                filter (R.matches_strong c conf t fs) pool).
    { apply filter_ext_in. intros e J. destruct (P e J) as [H [L _]].
      unfold matches_strong,R.matches_strong. cbv zeta.
      rewrite (reliable_same _ conf _ B), (reliable_same _ conf _ H),
        (same_time_agrees _ _ _ _ L). reflexivity. }
    now rewrite E.
  - destruct (D.present _ _ _).
    + assert (E : filter (matches_weak c t fs) pool = filter (R.matches_weak c t fs) pool).
      { apply filter_ext_in. intros e J. unfold matches_weak,R.matches_weak.
        now rewrite (same_time_agrees _ _ _ _ (proj1 (proj2 (P e J)))). }
      rewrite E. apply newest_same.
      * intros e J. apply filter_In in J. apply A. tauto.
      * intros e J f K. apply filter_In in J as [J _], K as [K _].
        exact (proj2 (proj2 (P e J)) f K).
    + destruct pool as [|e [|y ys]]; try reflexivity. rewrite present_same. reflexivity.
Qed.

Theorem validation_same arrival r u m q db reply conf pol sent t pool hits changes :
  C.recorded arrival db -> safe arrival (config r) t (rfields reply) pool ->
  (validation arrival r u m q db reply conf pol sent t pool hits changes <->
   R.validation r u m q db reply conf pol sent t pool hits changes).
Proof.
  intros A S. assert (H : Forall R.history db).
  { apply Forall_forall. intros e J. exact (C.history _ _ (A e J)). }
  assert (T : R.candidates (initial r u m q) db pool ->
              C.recorded arrival pool).
  { intros P e J. apply A. exact (R.in_pool _ _ _ _ P J). }
  unfold validation,R.validation.
  split; intros (X&Y&Z&_&P&U&L).
  - rewrite (targets_same _ _ _ _ _ _ _ (T P) S) in U. tauto.
  - rewrite <- (targets_same _ _ _ _ _ _ _ (T P) S) in U. tauto.
Qed.

(** §4.3.5. Read the HEAD date with the HEAD receipt time, and the
    stored date with its own receipt. Delegate ETag and Content-Length
    equivalence to the same field policy as [HFCacheValidateDate]. *)
Definition head_equal t c e (other : bytes -> list bytes -> list bytes -> Prop) n a b :=
  if bytes_eqb n s_last_modified then
    exists x y d, a = [x] /\ b = [y] /\
      ReadDate t (D.spelling c x) = Some d /\
      ReadDate (R.received e s_last_modified) (D.spelling c y) = Some d
  else other n a b.

Definition head_step t c e other fs p sent why act (next : option R.entry) :=
  head_effect (head_equal t c e other) fs (R.value e) p sent (to_seconds t) why act /\
  next = match act with Updated _ => Some (R.update p fs e sent t) | _ => None end.

Definition head_batch r uri q db reply other pol sent t why acts next :=
  status reply = 200 /\ civil_ok t = true /\ sent <= to_seconds t /\
  Forall R.history db /\
  forall e, In e db -> s_req_method (R.value e) = s_GET ->
    usable r uri s_HEAD_c q (R.value e) ->
    head_step t (config r) e other (rfields reply) (pol e) sent (why e) (acts e) (next e).

Theorem head_updated_at t c e other fs p sent why act f :
  R.history e -> civil_ok t = true -> sent <= to_seconds t ->
  head_step t c e other fs p sent why act (Some f) ->
  act = Updated (R.value f) /\ C.arrived f t.
Proof.
  intros H V L [[_ K] E]. destruct act as [s| | |]; try discriminate.
  injection E as ->. destruct (K s eq_refl) as [P ->]. split; [reflexivity|].
  apply C.later; assumption.
Qed.

Theorem head_changed t c e other fs p sent act next a b :
  lm c (received t fs) = Some a -> lm c e = Some b -> a <> b ->
  head_step t c e other fs p sent False act next ->
  (act = Stale \/ act = Invalidated) /\ next = None.
Proof.
  intros A B N [K E].
  assert (D0 : ~ head_matches (head_equal t c e other) fs (R.value e)).
  { intros H. specialize (H s_last_modified (or_intror (or_introl eq_refl))).
    unfold same_header,head_equal in H. rewrite (proj2 (bytes_eqb_eq _ _) eq_refl) in H.
    unfold lm,C.field,R.fields in A,B. change (R.value (received t fs)) with
      (mkSt [] s_GET [] 304 fs 0 (to_seconds t)) in A.
    cbn [s_resp R.received received R.initial] in A.
    destruct H as [Z|[_ (x&y&d&X&Y&F&G)]]; [rewrite Z in A; discriminate|].
    rewrite X,F in A. rewrite Y,G in B. congruence. }
  pose proof (head_conflict _ _ _ _ _ _ _ K D0) as J.
  split; [exact J|]. destruct J as [-> | ->]; exact E.
Qed.

Theorem head_same t c e other n a b :
  R.received e s_last_modified = t ->
  (forall x y d f, a = [x] -> b = [y] ->
    ReadDate t (D.spelling c x) = Some d ->
    ReadDate t (D.spelling c y) = Some f ->
    to_seconds d = to_seconds f -> d = f) ->
  (head_equal t c e other n a b <-> D.head_equal t c other n a b).
Proof.
  intros T K. unfold head_equal,D.head_equal,D.seconds_at. rewrite T.
  destruct (bytes_eqb _ _); [|reflexivity]. split.
  - intros (x&y&d&X&Y&A&B). exists x,y,(to_seconds d). rewrite A,B. auto.
  - intros (x&y&d&X&Y&A&B).
    destruct (ReadDate t (D.spelling c x)) as [a0|] eqn:F; [|discriminate].
    destruct (ReadDate t (D.spelling c y)) as [b0|] eqn:G; [|discriminate].
    cbn [option_map] in A,B. assert (E : a0 = b0) by (apply (K x y _ _ X Y F G); congruence).
    exists x,y,b0. rewrite F,G,E. auto.
Qed.

(** Both directions across midnight, including a real weak tag match.
    Use the clock and wire dates from the request-side regression. *)
Section Examples.
Definition cfg := HFCacheReceiptDecision.cfg.
Definition trust (_ : list field) := true.
Definition at_leap := [(s_last_modified,C.leap_second);(s_date,C.first_second)].
Definition at_midnight := [(s_last_modified,C.first_second);
                           (s_date,B "Sun, 01 Jan 2017 00:00:01 GMT")].
Definition strong_pool := [C.item at_midnight; C.item at_leap].

Example distinct_validators :
  strong cfg trust C.midnight at_leap = true /\
  matches_strong cfg trust C.midnight at_leap (C.item at_midnight) = false /\
  matches_weak cfg C.midnight at_leap (C.item at_midnight) = false /\
  targets C.receipt cfg trust C.midnight at_leap strong_pool [C.item at_leap] /\
  targets C.receipt cfg trust C.midnight at_midnight [C.item at_leap] [].
Proof. repeat split; reflexivity. Qed.

Definition weak_header := [(s_etag,B "W/""same""")].
Definition older := C.item ((s_date,C.leap_second)::weak_header).
Definition newer := C.item ((s_date,C.first_second)::weak_header).
Definition weak_targets := targets C.receipt cfg trust C.midnight weak_header [older;newer].

Example weak_order : weak_targets [newer] /\ ~ weak_targets [older].
Proof.
  change (newest C.receipt cfg [older;newer] [newer] /\
          ~ newest C.receipt cfg [older;newer] [older]).
  split.
  - right. exists newer. split; [right;left;reflexivity|]. split; [reflexivity|].
    intros y [<-|[<-|[]]]; discriminate.
  - intros [[H _]|(x&_&E&L)]; [discriminate|]. injection E as <-.
    apply (L newer (or_intror (or_introl eq_refl))). reflexivity.
Qed.

Example no_head_refresh other p sent act next :
  head_step C.midnight cfg (C.item at_leap) other at_midnight p sent False act next ->
  (act = Stale \/ act = Invalidated) /\ next = None.
Proof.
  apply (head_changed _ _ _ _ _ _ _ _ _ C.midnight (mkCivil 2016 12 31 23 59 60));
    [reflexivity|reflexivity|discriminate].
Qed.
End Examples.
