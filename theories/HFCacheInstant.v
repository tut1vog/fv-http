(** RFC 9111 §§4.1 and 4.3.2. Civil comparisons for the selected response.
    Keep the cache's existing elapsed seconds for age and freshness. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec Conditional Cache CacheMore
  HFUri HFContext HFConditional HFConditionalDate HFFieldPolicyDate
  HFCacheRangeHeaders HFCacheValidate HFCacheValidateRequest HFCachePolicyStore HFCachePolicyUse.
From FvHttp Require HFConditionalInstant HFCacheValidateDate
  HFCacheReceipt HFCacheReceiptDecision HFCacheReceiptServe.
Import ListNotations String.StringSyntax.
Module I := HFConditionalInstant.
Module R := HFCacheReceipt.
Module D := HFCacheReceiptDecision.
Module S := HFCacheReceiptServe.

(** [arrival] records the most recent receipt, which may differ from any
    one retained field's receipt. [s_resp_time] alone can be ambiguous. *)
Inductive arrived : R.entry -> civil -> Prop :=
| first st t : s_resp_time st = to_seconds t ->
    civil_ok t = true -> arrived (R.initial st t) t
| later p fs e sent t : R.history e -> refresh_ok p fs ->
    civil_ok t = true -> sent <= to_seconds t -> arrived (R.update p fs e sent t) t.

Lemma arrival_time e t : arrived e t -> s_resp_time (R.value e) = to_seconds t.
Proof. intros H. destruct H; [assumption|reflexivity]. Qed.

Definition field c n e :=
  match field_values n (R.fields e) with
  | [v] => ReadDate (R.received e n) (HFCacheValidateDate.spelling c v)
  | _ => None
  end.
Definition date arrival c e :=
  match field c s_date e with Some d => d | None => arrival e end.
Definition modified arrival c e (fallback : bool) :=
  match field c s_last_modified e with
  | Some t => Some t
  | None => if fallback then Some (date arrival c e) else None
  end.

Lemma projection c n e : R.date c n e = option_map to_seconds (field c n e).
Proof.
  unfold R.date, field, HFCacheValidateDate.read_field.
  destruct (field_values _ _) as [|v [|]]; reflexivity.
Qed.

Lemma date_projection arrival c e : arrived e (arrival e) ->
  D.timestamp c e = to_seconds (date arrival c e).
Proof.
  intros A. change (match R.date c s_date e with
                    | Some d => d | None => s_resp_time (R.value e) end = to_seconds (date arrival c e)).
  unfold date. rewrite projection, (arrival_time _ _ A).
  destruct (field _ _ _); reflexivity.
Qed.

Definition strong c (trusted : bool) e :=
  match field c s_last_modified e, field c s_date e with
  | Some lm, Some d => trusted && match I.order lm d with Lt => true | _ => false end
  | _, _ => false
  end.

(** A date-valued If-Range needs a real Last-Modified. Without one,
    Date or the receipt time can still supply the IMS fallback. *)
Definition last now c trusted e fallback q :=
  match range_field now q with
  | Some (Some (inr _)) =>
      PProceed (bytes_eqb (req_method q) s_GET && c_range (D.tests now c q) &&
        strong c trusted e &&
        match I.compare_field now (field c s_last_modified e) s_if_range q with
        | Some Eq => true | _ => false end)
  | _ => step5 (req_method q) (D.rep_at c trusted e fallback) (D.tests now c q)
  end.

Definition evaluate arrival now c trusted e fallback q :=
  let next := last now c trusted e fallback q in
  match inm_field (req_fields q) with
  | Some l => if match_any weak_cmp (D.rep_at c trusted e fallback) l then
                if get_or_head (req_method q) then PNotModified else PFailed
              else next
  | None => if I.unchanged now (modified arrival c e fallback) q
            then PNotModified else next
  end.

Definition result arrival now c x q e trusted fallback skip :=
  if admitb x q then Some (if skip : bool then last now c trusted e fallback q
    else evaluate arrival now c trusted e fallback q) else None.

Definition compatible a b := I.order a b = Nat.compare (to_seconds a) (to_seconds b).
Lemma separate a b : civil_ok a = true -> civil_ok b = true ->
  (to_seconds a = to_seconds b -> a = b) -> compatible a b.
Proof.
  intros A B H. unfold compatible.
  destruct (Nat.compare _ _) eqn:E.
  - apply Nat.compare_eq in E. rewrite (H E). apply I.order_refl.
  - apply Nat.compare_lt_iff in E.
    destruct (I.order a b) eqn:F; [apply (proj1 (I.exact_match a b A B)) in F; subst; lia|reflexivity|].
    exfalso. apply (proj1 (Nat.lt_nge _ _)) in E. apply E. apply I.order_seconds; try assumption.
    unfold I.order in F |- *. rewrite Nat.compare_antisym,N.compare_antisym.
    destruct (Nat.compare _ _), (N.compare _ _); cbn in *; congruence.
  - apply Nat.compare_gt_iff in E.
    destruct (I.order a b) eqn:F; try reflexivity;
      pose proof (I.order_seconds _ _ A B ltac:(congruence)); lia.
Qed.

Definition incoming now n q :=
  match field_values n (req_fields q) with [v] => ReadDate now v | _ => None end.
Definition pair a b := forall t u, a = Some t -> b = Some u -> compatible t u.
Definition safe arrival now c e fallback q :=
  pair (field c s_last_modified e) (field c s_date e) /\
  pair (incoming now s_if_range q) (field c s_last_modified e) /\
  pair (incoming now s_if_modified_since q) (modified arrival c e fallback).

Lemma strong_same c trusted e : pair (field c s_last_modified e) (field c s_date e) ->
  strong c trusted e = R.reliable c (fun _ => trusted) e.
Proof.
  unfold strong,R.reliable. rewrite !projection.
  destruct (field _ _ _) as [t|], (field _ _ _) as [u|]; try reflexivity.
  intros H. rewrite (H t u eq_refl eq_refl). cbn [option_map].
  f_equal. destruct (Nat.compare _ _) eqn:E; symmetry.
  - apply Nat.compare_eq in E. apply Nat.leb_gt. lia.
  - apply Nat.compare_lt_iff in E. apply Nat.leb_le. lia.
  - apply Nat.compare_gt_iff in E. apply Nat.leb_gt. lia.
Qed.

Lemma comparison now lm n q :
  pair (incoming now n q) lm ->
  I.compare_field now lm n q =
    match single_date now n q, option_map to_seconds lm with
    | Some a, Some b => Some (Nat.compare a b)
    | _, _ => None end.
Proof.
  unfold incoming, I.compare_field, single_date, HFConditionalDate.seconds.
  destruct (field_values _ _) as [|v [|]]; try reflexivity.
  destruct (ReadDate _ _) as [a|], lm as [b|]; try reflexivity.
  intros H. cbn [option_map]. now rewrite (H a b eq_refl eq_refl).
Qed.

Lemma range_date now q d : range_field now q = Some (Some (inr d)) ->
  single_date now s_if_range q = Some d.
Proof.
  unfold range_field, single_date. destruct (field_values _ _) as [|v [|]]; try discriminate.
  destruct (read_etag v) as [[t [|]]|]; try discriminate;
    destruct (HFConditionalDate.seconds now v); cbn [option_map]; congruence.
Qed.

Lemma last_same now c trusted e fallback q :
  pair (field c s_last_modified e) (field c s_date e) ->
  pair (incoming now s_if_range q) (field c s_last_modified e) ->
  last now c trusted e fallback q =
    step5 (req_method q) (D.rep_at c trusted e fallback) (D.tests now c q).
Proof.
  intros T R0. unfold last. destruct (range_field now q) as [[[t|d]|]|] eqn:G; try reflexivity.
  rewrite (comparison _ _ _ _ R0), (range_date _ _ _ G), (strong_same _ _ _ T).
  unfold step5. cbn [D.tests c_ir]. rewrite G.
  destruct (bytes_eqb _ _ && c_range _) eqn:F; [|reflexivity].
  cbn [if_range_true D.rep_at r_lm r_lm_strong].
  unfold R.reliable. rewrite (projection _ s_last_modified _).
  destruct (field _ _ _) as [lm|]; [|destruct fallback; reflexivity].
  cbn [option_map]. rewrite Nat.eqb_sym. destruct (Nat.compare d (to_seconds lm)) eqn:K.
  - apply Nat.compare_eq in K. rewrite K, Nat.eqb_refl. reflexivity.
  - apply Nat.compare_lt_iff in K. rewrite (proj2 (Nat.eqb_neq _ _) (Nat.lt_neq _ _ K)). reflexivity.
  - apply Nat.compare_gt_iff in K. rewrite (proj2 (Nat.eqb_neq _ _) (Nat.neq_sym _ _ (Nat.lt_neq _ _ K))). reflexivity.
Qed.

Theorem evaluation_same arrival now c trusted e fallback q :
  arrived e (arrival e) -> safe arrival now c e fallback q ->
  evaluate arrival now c trusted e fallback q = D.evaluate now c trusted e fallback q.
Proof.
  intros A [T [G M]]. unfold evaluate, D.evaluate, eval_pre, ius_step, step34.
  cbn [D.tests c_im c_ius c_inm c_ims].
  rewrite (last_same _ _ _ _ _ _ T G). destruct (inm_field _); [reflexivity|].
  assert (P : r_lm (D.rep_at c trusted e fallback) =
              option_map to_seconds (modified arrival c e fallback)).
  { cbn [D.rep_at r_lm]. unfold modified. rewrite projection, (date_projection _ _ _ A).
    destruct (field _ _ _),fallback; reflexivity. }
  unfold I.unchanged, ims_step. rewrite (comparison _ _ _ _ M), P.
  destruct (single_date _ _ _), (option_map _ _); try (rewrite andb_false_r; reflexivity).
  destruct (Nat.compare n n0) eqn:H.
  - apply Nat.compare_eq in H. rewrite H,Nat.leb_refl. reflexivity.
  - apply Nat.compare_lt_iff in H. rewrite (proj2 (Nat.leb_gt _ _) H). reflexivity.
  - apply Nat.compare_gt_iff in H. rewrite (proj2 (Nat.leb_le _ _) (Nat.lt_le_incl _ _ H)). reflexivity.
Qed.

Definition choice_by (before : R.entry -> R.entry -> Prop) r q db rank
    (known : (stored -> nat) -> Prop) (why : Prop) chosen :=
  let valid e := valid_vary (R.value e) in
  let any_missing := exists e, In e db /\ missing (R.value e) in
  let prefer := any_missing -> (exists e, In e db /\ D.fits r q e /\ valid e) ->
    valid chosen /\ forall e, In e db -> D.fits r q e -> valid e -> before e chosen in
  let rating e := score rank (R.value e) in
  In chosen db /\ D.fits r q chosen /\ (forall f, rank = Some f -> known f) /\
  (prefer \/ why) /\
  forall e, In e db -> D.fits r q e ->
    (any_missing /\ valid chosen /\ ~valid e /\ prefer) \/
    rating e < rating chosen \/ (rating chosen = rating e /\ before e chosen).

Definition before arrival c e f := I.order (date arrival c e) (date arrival c f) <> Gt.
Definition choice arrival r := choice_by (before arrival (config r)) r.

Theorem latest arrival r q db rank known why e f :
  choice arrival r q db rank known why e -> In f db -> D.fits r q f ->
  valid_vary (R.value f) -> score rank (R.value e) = score rank (R.value f) ->
  before arrival (config r) f e.
Proof.
  intros (_&_&_&_&P) I0 F V E. destruct (P f I0 F) as [[_ [_ [N _]]]|[L|[_ D0]]].
  - contradiction.
  - lia.
  - exact D0.
Qed.

Lemma transfer (a b : R.entry -> R.entry -> Prop) r q db rank known why e :
  (forall f, In f db -> a f e -> b f e) ->
  choice_by a r q db rank known why e -> choice_by b r q db rank known why e.
Proof.
  intros T (I0&F&K&H&C). split; [exact I0|]. split; [exact F|]. split; [exact K|].
  split.
  - destruct H as [H|H]; [left|right; exact H].
    intros X Y. destruct (H X Y) as [Z G]. split; [exact Z|eauto].
  - intros f J L. destruct (C f J L) as [[X [Y [Z G]]]|[B|[B D0]]].
    + left. split; [exact X|]. split; [exact Y|]. split; [exact Z|].
      intros P Q. destruct (G P Q) as [V W]. split; [exact V|eauto].
    + right; left; exact B.
    + right; right. split; eauto.
Qed.

Definition recorded arrival db := forall e, In e db -> arrived e (arrival e).
Definition ordered_dates arrival c db e := forall f, In f db ->
  compatible (date arrival c f) (date arrival c e).
Lemma choice_same arrival r q db rank known why e :
  recorded arrival db -> ordered_dates arrival (config r) db e ->
  (choice arrival r q db rank known why e <-> D.choice r q db rank known why e).
Proof.
  intros A C. set (old := fun f g => D.timestamp (config r) f <= D.timestamp (config r) g).
  change (choice arrival r q db rank known why e <-> choice_by old r q db rank known why e).
  assert (T : In e db -> forall f, In f db -> (before arrival (config r) f e <-> old f e)).
  { intros E f F. unfold before,old.
    rewrite (C f F), (date_projection _ _ _ (A f F)), (date_projection _ _ _ (A e E)).
    apply Nat.compare_le_iff. }
  split; intros H; eapply transfer; [|exact H| |exact H];
    intros f F; apply (T (proj1 H) f F).
Qed.

Lemma history e t : arrived e t -> R.history e.
Proof. intros A. destruct A; constructor; assumption. Qed.

Definition hit arrival now lv x q r db rank known why e trusted fallback skip
    (date_reason skip_reason : Prop) answer :=
  recorded arrival db /\ civil_ok now = true /\
  choice arrival r q db rank known why e /\
  (x_role x = RCacheHit /\ x_uri x = req_target q /\ x_pre x = s_status (R.value e)) /\
  x_rep x = D.rep_at (config r) trusted e fallback /\
  (skip = true -> Admit x q -> lv = Lax /\ skip_reason) /\
  (Admit x q -> skip = false -> R.date (config r) s_last_modified e = None ->
    fallback = true \/ (lv <> Should /\ date_reason)) /\
  answer = result arrival now (config r) x q e trusted fallback skip.

(** [x_rep] is the old context projection. The computed decision derives
    strength directly from the stored civil dates, even on the Lax path. *)
Theorem hit_same arrival now lv x q r db rank known why e trusted fallback skip dr sr answer :
  recorded arrival db -> ordered_dates arrival (config r) db e ->
  safe arrival now (config r) e fallback q ->
  (hit arrival now lv x q r db rank known why e trusted fallback skip dr sr answer <->
   D.hit now lv x q r db rank known why e trusted fallback skip dr sr answer).
Proof.
  intros A C P.
  assert (E : In e db ->
    result arrival now (config r) x q e trusted fallback skip =
    D.result now (config r) x q e trusted fallback skip).
  { intros J. unfold result,D.result.
    rewrite (evaluation_same _ _ _ _ _ _ _ (A e J) P).
    rewrite (last_same _ _ _ _ _ _ (proj1 P) (proj1 (proj2 P))). reflexivity. }
  unfold hit. rewrite (choice_same _ _ _ _ _ _ _ _ A C). split.
  - intros (_&B&H&X&M&O&F&Z). rewrite (E (proj1 H)) in Z.
    constructor; try assumption. rewrite Forall_forall. intros f J. exact (history _ _ (A f J)).
  - intros [B _ H X M O F Z]. rewrite (E (proj1 H)). tauto.
Qed.

Definition served arrival now lv x q r db rank known why e trusted fallback skip dr sr answer obs s out :=
  hit arrival now lv x q r db rank known why e trusted fallback skip dr sr answer /\
  S.direct_slot r q obs s e out /\ (N.of_nat (to_seconds now) <= at_time obs)%N.

Theorem served_same arrival now lv x q r db rank known why e trusted fallback skip dr sr answer obs s out :
  recorded arrival db -> ordered_dates arrival (config r) db e ->
  safe arrival now (config r) e fallback q ->
  (served arrival now lv x q r db rank known why e trusted fallback skip dr sr answer obs s out <->
   S.served now lv x q r db rank known why e trusted fallback skip dr sr answer obs s out).
Proof.
  intros A C P. unfold served,S.served.
  rewrite (hit_same _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A C P). reflexivity.
Qed.

Theorem binding arrival now lv x q r db rank known why e trusted fallback skip dr sr answer obs s out :
  served arrival now lv x q r db rank known why e trusted fallback skip dr sr answer obs s out ->
  In e db /\ (exists v life, S.reuse (evidence obs) (freshness_policy obs) (config r)
    (req_fields q) e (at_time obs) (age_model obs) (wishes obs) v life out) /\
  (lv <> Lax -> Admit x q ->
     answer = Some (evaluate arrival now (config r) trusted e fallback q)).
Proof.
  intros [(_&_&[J _]&_&_&O&_&->) [(_&_&_&_&_&G) _]]. split; [exact J|].
  split; [exact G|]. intros L A. unfold result. rewrite (proj2 (admitb_spec _ _) A).
  destruct skip; [exact (False_rect _ (L (proj1 (O eq_refl A))))|reflexivity].
Qed.

(** Two neighboring instants. Neither the Date nor the receipt fallback
    may turn an older IMS into a cache hit, or supply an If-Range date. *)
Section Examples.
Definition midnight := mkCivil 2017 1 1 0 0 0.
Definition first_second := B "Sun, 01 Jan 2017 00:00:00 GMT".
Definition leap_second := B "Sat, 31 Dec 2016 23:59:60 GMT".
Definition receipt (_ : R.entry) := midnight.
Definition item fs := R.initial (mkSt (B "/") s_GET [] 200 fs 0 (to_seconds midnight)) midnight.
Definition ims := mkRequest s_GET (B "/") (1,1) [(s_if_modified_since,leap_second)] [] [].
Definition part := mkRequest s_GET (B "/") (1,1)
    [(s_if_range,leap_second);(s_range,B "bytes=0-0")] [] [].
Definition cache_test fs := evaluate receipt midnight D.cfg true (item fs) true.
Example examples_recorded fs : arrived (item fs) (receipt (item fs)).
Proof. apply first; reflexivity. Qed.
Example modified_at_midnight :
  cache_test [(s_last_modified,first_second)] ims = PProceed false /\
  cache_test [(s_date,first_second)] ims = PProceed false /\
  cache_test [] ims = PProceed false /\
  cache_test [(s_last_modified,leap_second)] ims = PNotModified.
Proof. repeat split; reflexivity. Qed.
Example exact_range :
  cache_test [(s_last_modified,leap_second);(s_date,first_second)] part = PProceed true /\
  cache_test [(s_last_modified,first_second);(s_date,B "Sun, 01 Jan 2017 00:00:01 GMT")] part =
    PProceed false /\
  cache_test [(s_date,leap_second)] part = PProceed false.
Proof. repeat split; reflexivity. Qed.
Example latest_date :
  let a := item [(s_date,leap_second)] in
  let b := item [(s_date,first_second)] in
  before receipt D.cfg a b /\ ~ before receipt D.cfg b a.
Proof. split; [discriminate|intros F; apply F; reflexivity]. Qed.
End Examples.
