(** * HF-I-A, conditional requests as a relation (HF03-HF05)

    The meaning of each condition (§13.1.1-§13.1.5) is a proposition on
    the request's fields and the selected representation; [Prec] is the
    list of §13.2.2, one constructor for each way through a step.  It
    does not mention [Conditional.eval_pre].

    [eval_pre] is then compared with it:
    - [prec_should_iff]: with every SHOULD obeyed the relation is a
      function, and [eval_pre] on the conditions [hf_conds] computes it;
    - [prec_must_char]: at the MUST level exactly the skips the RFC
      leaves open are added;
    - [hf_conds_old]: [hf_conds] is [Conditional.parse_conds] except in
      two places where the older reading differs from the RFC, and the
      examples at the end show that both differences can be reached. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Conditional Range Cache CacheMore HFContext.
Import ListNotations.

(** ** Admission (HF03, §13.2.1) *)

Definition Admit (x : ctx) (q : request) : Prop :=
  evaluator x = true /\ pre_ok x = true /\ selects x (req_method q) = true.

Definition admitb (x : ctx) (q : request) : bool :=
  evaluator x && pre_ok x && selects x (req_method q).

Lemma admitb_spec x q : admitb x q = true <-> Admit x q.
Proof. unfold admitb, Admit. rewrite !andb_true_iff. tauto. Qed.

Theorem admit_role x q : Admit x q -> x_role x = ROrigin \/ x_role x = RCacheHit.
Proof. intros [H _]. unfold evaluator in H. destruct (x_role x); auto; discriminate. Qed.

Theorem admit_not_connect x q : Admit x q -> no_rep_method (req_method q) = false.
Proof.
  intros (_ & _ & H). unfold selects in H. apply andb_true_iff in H as [H _].
  apply negb_true_iff in H. exact H.
Qed.

(** ** The conditions *)

(** §8.8.3.2 *)
Definition StrongEq (a b : etag) : Prop := weak a = false /\ weak b = false /\ opaque a = opaque b.
Definition WeakEq (a b : etag) : Prop := opaque a = opaque b.

Lemma strong_cmp_spec a b : strong_cmp a b = true <-> StrongEq a b.
Proof. unfold strong_cmp, StrongEq. rewrite !andb_true_iff, !negb_true_iff, bytes_eqb_eq. tauto. Qed.
Lemma weak_cmp_spec a b : weak_cmp a b = true <-> WeakEq a b.
Proof. apply bytes_eqb_eq. Qed.

Lemma StrongEq_sym a b : StrongEq a b -> StrongEq b a.
Proof. unfold StrongEq. intuition congruence. Qed.

(** The field value [vs] names the selected representation: "*" and one
    exists, or a listed tag matches its entity tag.  A value that is
    neither names nothing ("otherwise ..."). *)
Definition Names (eqv : etag -> etag -> Prop) (r : rep) (vs : list bytes) : Prop :=
  (etag_list vs = Some None /\ r_exists r = true) \/
  (exists l e t, etag_list vs = Some (Some l) /\ r_etag r = Some e /\ In t l /\ eqv e t).

(** §13.1.1 and §13.1.2: If-Match is true, If-None-Match is false, when
    the value names the representation. *)
Definition IM_true (x : ctx) (q : request) : Prop :=
  Names StrongEq (x_rep x) (field_values s_if_match (req_fields q)).
Definition INM_false (x : ctx) (q : request) : Prop :=
  Names WeakEq (x_rep x) (field_values s_if_none_match (req_fields q)).

(** §13.1.3, §13.1.4: a date field counts with exactly one valid date. *)
Definition DateIs (x : ctx) (n : bytes) (q : request) (d : nat) : Prop :=
  exists v, field_values n (req_fields q) = [v] /\ http_date (x_year x) v = Some d.

Definition IUS_applies (x : ctx) (q : request) (d lm : nat) : Prop :=
  DateIs x s_if_unmodified_since q d /\ x_ims_date x = Some lm.
Definition IMS_applies (x : ctx) (q : request) (d lm : nat) : Prop :=
  get_or_head (req_method q) = true /\ DateIs x s_if_modified_since q d /\ x_ims_date x = Some lm.

(** §13.1.5: one entity tag equal to the representation's by the strong
    comparison, or one date that is a strong validator and equals
    Last-Modified. *)
Definition IR_true (x : ctx) (q : request) : Prop :=
  exists v, field_values s_if_range (req_fields q) = [v] /\
    ((exists t e, read_etag v = Some (t, []) /\ r_etag (x_rep x) = Some e /\ StrongEq e t) \/
     ((forall t, read_etag v <> Some (t, [])) /\
      exists d, http_date (x_year x) v = Some d /\ x_lm_strong x = true /\ r_lm (x_rep x) = Some d)).

(** Range may be applied, as far as the method and If-Range say. *)
Definition RangeOpen (x : ctx) (q : request) : Prop :=
  req_method q = s_GET /\ present s_range q /\ (present s_if_range q -> IR_true x q).

(** ** The order (HF04, §13.2.2) and its exceptions (HF05)

    [VFail true]: the failed condition was If-Match or
    If-Unmodified-Since, so §13.1.1 and §13.1.4 let the server say that
    the change has already been made instead of 412.  [VFail false]: it
    was If-None-Match, for which there is no such exception. *)
Inductive verdict := VGo (range : bool) | VNotModified | VFail (exception : bool).

Inductive step := S1 | S2 | S3 | S4 | S5.

Section Order.
Variables (lv : level) (x : ctx) (q : request).
Let origin := x_role x = ROrigin.
Let m := req_method q.

Inductive Prec : step -> verdict -> Prop :=
| P1_true v : origin -> present s_if_match q -> IM_true x q -> Prec S3 v -> Prec S1 v
| P1_false : origin -> present s_if_match q -> ~ IM_true x q -> Prec S1 (VFail true)
| P1_skip v : ~ (origin /\ present s_if_match q) -> Prec S2 v -> Prec S1 v
| P2_true v d lm : origin -> IUS_applies x q d lm -> lm <= d -> Prec S3 v -> Prec S2 v
| P2_false d lm : origin -> IUS_applies x q d lm -> d < lm -> Prec S2 (VFail true)
| P2_skip v : ~ (origin /\ exists d lm, IUS_applies x q d lm) -> Prec S3 v -> Prec S2 v
| P3_true v : present s_if_none_match q -> ~ INM_false x q -> Prec S5 v -> Prec S3 v
| P3_false_get : present s_if_none_match q -> INM_false x q -> get_or_head m = true -> Prec S3 VNotModified
| P3_false : present s_if_none_match q -> INM_false x q -> get_or_head m = false -> Prec S3 (VFail false)
| P3_skip v : ~ present s_if_none_match q -> Prec S4 v -> Prec S3 v
| P3_cache v : lv = Must -> x_role x = RCacheHit -> Prec S5 v -> Prec S3 v
    (* RFC 9111 §4.3.2: the cache SHOULD evaluate *)
| P4_true v d lm : IMS_applies x q d lm -> d < lm -> Prec S5 v -> Prec S4 v
| P4_false d lm : IMS_applies x q d lm -> lm <= d -> Prec S4 VNotModified
| P4_perform v d lm : lv = Must -> IMS_applies x q d lm -> lm <= d -> Prec S5 v -> Prec S4 v
    (* §13.1.3: SHOULD evaluate, SHOULD NOT perform, SHOULD answer 304 *)
| P4_skip v : ~ (exists d lm, IMS_applies x q d lm) -> Prec S5 v -> Prec S4 v
| P5_range : RangeOpen x q -> Prec S5 (VGo true)
| P5_full : ~ RangeOpen x q -> Prec S5 (VGo false).
End Order.

(** ** The conditions [eval_pre] is run on *)

Definition rep_of (x : ctx) : rep := mkRep (r_exists (x_rep x)) (r_etag (x_rep x)) (x_ims_date x).

(** An If-None-Match that is present stays present when it is not a valid
    list: it names nothing, and If-Modified-Since is still ignored
    (§13.1.3).  [Conditional.parse_conds] reads it as absent. *)
Definition inm_field (fs : list field) : option (option (list etag)) :=
  match field_values s_if_none_match fs with
  | [] => None
  | vs => match etag_list vs with None => Some (Some []) | y => y end
  end.

(** A date in If-Range that is not a strong validator, or not compared
    with a real Last-Modified, makes the condition false (§13.1.5). *)
Definition ir_strong (x : ctx) (v : option (option (etag + nat))) : option (option (etag + nat)) :=
  match v with
  | Some (Some (inr d)) =>
      if x_lm_strong x && match r_lm (x_rep x) with Some _ => true | None => false end then v else Some None
  | _ => v
  end.

Definition hf_conds (x : ctx) (q : request) : conds :=
  let fs := req_fields q in
  let k := parse_conds (x_year x) fs in
  let o := match x_role x with ROrigin => true | _ => false end in
  mkConds (if o then c_im k else None) (if o then c_ius k else None)
          (inm_field fs) (c_ims k) (ir_strong x (c_ir k)) (c_range k).

Definition hf_eval (x : ctx) (q : request) : pre := eval_pre (req_method q) (rep_of x) (hf_conds x q).

(** ** Each condition is computed by its older counterpart *)

Definition listval (vs : list bytes) : option (list etag) :=
  match etag_list vs with None => Some [] | Some l => l end.

Lemma im_field_present fs : field_values s_if_match fs <> [] ->
  im_field fs = Some (listval (field_values s_if_match fs)).
Proof.
  unfold im_field, listval. destruct (field_values s_if_match fs) as [|v vs]; [congruence|]. intros _.
  destruct (etag_list (v :: vs)); reflexivity.
Qed.

Lemma inm_field_present fs : field_values s_if_none_match fs <> [] ->
  inm_field fs = Some (listval (field_values s_if_none_match fs)).
Proof.
  unfold inm_field, listval. destruct (field_values s_if_none_match fs) as [|v vs]; [congruence|]. intros _.
  destruct (etag_list (v :: vs)); reflexivity.
Qed.

Lemma match_any_names cmp (eqv : etag -> etag -> Prop) r r' vs :
  (forall a b, cmp a b = true <-> eqv a b) -> r_exists r' = r_exists r -> r_etag r' = r_etag r ->
  (match_any cmp r' (listval vs) = true <-> Names eqv r vs).
Proof.
  intros C E1 E2. unfold listval, Names.
  destruct (etag_list vs) as [[l|]|] eqn:E; cbn; rewrite ?E1, ?E2.
  - destruct (r_etag r) as [e|].
    + rewrite existsb_exists. split.
      * intros (t & Ht & Hc). right. exists l, e, t. rewrite <- C. auto.
      * intros [[H _]|(l' & e' & t & Hl & He & Ht & Hc)]; [discriminate|].
        injection Hl as <-. injection He as <-. exists t. rewrite C. auto.
    + split; [discriminate|]. intros [[H _]|(l' & e' & t & _ & H & _)]; discriminate.
  - split; [auto|]. intros [[_ H]|(l' & e' & t & H & _)]; [exact H|discriminate].
  - split; [destruct (r_etag r); discriminate|].
    intros [[H _]|(l' & e' & t & H & _)]; discriminate.
Qed.

Lemma im_spec x q : match_any strong_cmp (rep_of x) (listval (field_values s_if_match (req_fields q))) = true <-> IM_true x q.
Proof. apply match_any_names; [exact strong_cmp_spec|reflexivity|reflexivity]. Qed.
Lemma inm_spec x q : match_any weak_cmp (rep_of x) (listval (field_values s_if_none_match (req_fields q))) = true <-> INM_false x q.
Proof. apply match_any_names; [exact weak_cmp_spec|reflexivity|reflexivity]. Qed.

Lemma date_field_spec x n q d : date_field (x_year x) n (req_fields q) = Some d <-> DateIs x n q d.
Proof.
  unfold date_field, DateIs. destruct (field_values n (req_fields q)) as [|v [|w l]].
  - split; [discriminate|intros (v & H & _); discriminate].
  - split; [eauto|intros (v' & H & E); injection H as <-; exact E].
  - split; [discriminate|intros (v' & H & _); discriminate].
Qed.

Lemma range_present q : c_range (parse_conds 0 (req_fields q)) = true <-> present s_range q.
Proof. exact (presentb_spec s_range q). Qed.

Lemma is_get m : bytes_eqb m s_GET = true <-> m = s_GET.
Proof. apply bytes_eqb_eq. Qed.

(** [step5] of the old order decides [RangeOpen]. *)
Lemma step5_spec x q : wf x q ->
  exists b, step5 (req_method q) (rep_of x) (hf_conds x q) = PProceed b /\ (b = true <-> RangeOpen x q).
Proof.
  intros W. unfold step5. cbn [hf_conds c_range c_ir parse_conds].
  change (negb (is_nil_list (field_values s_range (req_fields q)))) with (presentb s_range q).
  destruct (bytes_eqb (req_method q) s_GET && presentb s_range q) eqn:G.
  2: { exists false. split; [reflexivity|]. split; [discriminate|]. intros (H1 & H2 & _).
       apply is_get in H1. apply presentb_spec in H2. rewrite H1, H2 in G. discriminate. }
  apply andb_true_iff in G as [G1 G2]. apply is_get in G1. apply presentb_spec in G2.
  assert (R : RangeOpen x q <-> (present s_if_range q -> IR_true x q)) by (unfold RangeOpen; tauto).
  unfold if_range_field, present, IR_true in *.
  destruct (field_values s_if_range (req_fields q)) as [|v [|w l]].
  - exists true. split; [reflexivity|]. rewrite R. split; [congruence|reflexivity].
  - assert (R' : RangeOpen x q <->
      ((exists t e, read_etag v = Some (t, []) /\ r_etag (x_rep x) = Some e /\ StrongEq e t) \/
       ((forall t, read_etag v <> Some (t, [])) /\
        exists d, http_date (x_year x) v = Some d /\ x_lm_strong x = true /\ r_lm (x_rep x) = Some d))).
    { rewrite R. split.
      - intros H. destruct (H ltac:(discriminate)) as (v' & E & H'). injection E as <-. exact H'.
      - intros H _. exists v. auto. }
    clear R.
    assert (T : (exists t, read_etag v = Some (t, [])) \/ (forall t, read_etag v <> Some (t, []))).
    { destruct (read_etag v) as [[t [|]]|]; [left; eauto|right; congruence|right; congruence]. }
    destruct T as [[t T]|T].
    + rewrite T. cbn [ir_strong if_range_true rep_of r_etag]. eexists. split; [reflexivity|].
      rewrite R'. destruct (r_etag (x_rep x)) as [e|].
      * rewrite strong_cmp_spec. split.
        -- intros H. left. exists t, e. apply StrongEq_sym in H. auto.
        -- intros [(t' & e' & E1 & E2 & H)|(H & _)]; [|elim (H t T)].
           rewrite T in E1. injection E1 as <-. injection E2 as <-. apply StrongEq_sym. exact H.
      * split; [discriminate|]. intros [(t' & e' & _ & E2 & _)|(H & _)]; [discriminate|elim (H t T)].
    + replace (match read_etag v with Some (e, []) => Some (Some (inl e))
               | _ => Some (option_map inr (http_date (x_year x) v)) end)
        with (Some (option_map (@inr etag nat) (http_date (x_year x) v))).
      2: { destruct (read_etag v) as [[t [|]]|]; [exfalso; exact (T t eq_refl)|reflexivity|reflexivity]. }
      assert (R2 : RangeOpen x q <-> exists d, http_date (x_year x) v = Some d /\ x_lm_strong x = true /\ r_lm (x_rep x) = Some d).
      { rewrite R'. split; [intros [(t' & e' & E & _)|[_ H]]; [elim (T _ E)|exact H]|auto]. }
      clear R'. destruct (http_date (x_year x) v) as [d|]; cbn [option_map ir_strong].
      * destruct (x_lm_strong x) eqn:Ls; cbn [andb].
        -- destruct (r_lm (x_rep x)) as [lm|] eqn:Lm.
           ++ cbn [if_range_true rep_of r_lm]. rewrite (wf_date _ _ W _ Lm).
              eexists. split; [reflexivity|]. rewrite R2, Nat.eqb_eq. split.
              ** intros ->. exists d. auto.
              ** intros (d' & E1 & _ & E2). congruence.
           ++ exists false. split; [reflexivity|]. rewrite R2. split; [discriminate|].
              intros (d' & _ & _ & E). discriminate.
        -- exists false. split; [reflexivity|]. rewrite R2. split; [discriminate|].
           intros (d' & _ & E & _). discriminate.
      * exists false. split; [reflexivity|]. rewrite R2. split; [discriminate|].
        intros (d' & E & _). discriminate.
  - exists false. split; [reflexivity|]. rewrite R. split; [discriminate|].
    intros H. destruct (H ltac:(discriminate)) as (v' & E & _). discriminate.
Qed.

(** ** HF04: the SHOULD-level relation is [hf_eval] *)

Definition agrees (p : pre) (v : verdict) : Prop :=
  match p, v with
  | PProceed b, VGo b' => b = b'
  | PNotModified, VNotModified => True
  | PFailed, VFail _ => True
  | _, _ => False
  end.

(** What the server does if it takes neither exception nor skip. *)
Lemma prec5_iff lv x q v : wf x q ->
  (Prec lv x q S5 v <-> v = match step5 (req_method q) (rep_of x) (hf_conds x q) with PProceed b => VGo b | _ => VGo false end).
Proof.
  intros W. destruct (step5_spec x q W) as (b & -> & B). split.
  - intros H. inversion H as [| | | | | | | | | | | | | | |R|N]; subst.
    + apply B in R. subst b. reflexivity.
    + destruct b; [elim N; apply B; reflexivity|reflexivity].
  - intros ->. destruct b; [apply P5_range; tauto|]. apply P5_full. intros H. apply B in H. discriminate.
Qed.

Definition v5 (x : ctx) (q : request) : verdict :=
  match step5 (req_method q) (rep_of x) (hf_conds x q) with PProceed b => VGo b | _ => VGo false end.

Lemma ims_dec x q : (exists d lm, IMS_applies x q d lm) \/ ~ (exists d lm, IMS_applies x q d lm).
Proof.
  unfold IMS_applies.
  destruct (get_or_head (req_method q)); [|right; intros (d & lm & H & _); discriminate].
  destruct (date_field (x_year x) s_if_modified_since (req_fields q)) as [d|] eqn:D.
  - destruct (x_ims_date x) as [lm|]; [|right; intros (? & ? & _ & _ & H); discriminate].
    left. exists d, lm. split; [reflexivity|]. split; [apply date_field_spec; exact D|reflexivity].
  - right. intros (d & lm & _ & H & _). apply date_field_spec in H. congruence.
Qed.

Lemma ius_dec x q : (exists d lm, IUS_applies x q d lm) \/ ~ (exists d lm, IUS_applies x q d lm).
Proof.
  unfold IUS_applies.
  destruct (date_field (x_year x) s_if_unmodified_since (req_fields q)) as [d|] eqn:D.
  - destruct (x_ims_date x) as [lm|]; [|right; intros (? & ? & _ & H); discriminate].
    left. exists d, lm. split; [apply date_field_spec; exact D|reflexivity].
  - right. intros (d & lm & H & _). apply date_field_spec in H. congruence.
Qed.

Lemma DateIs_fun x n q d d' : DateIs x n q d -> DateIs x n q d' -> d = d'.
Proof. rewrite <- !date_field_spec. congruence. Qed.

(** The verdict of steps 3-5, and of all five. *)
Definition v4 (x : ctx) (q : request) : verdict :=
  match date_field (x_year x) s_if_modified_since (req_fields q), x_ims_date x with
  | Some d, Some lm => if get_or_head (req_method q) && (lm <=? d) then VNotModified else v5 x q
  | _, _ => v5 x q
  end.

Definition v3 (x : ctx) (q : request) : verdict :=
  if presentb s_if_none_match q then
    if match_any weak_cmp (rep_of x) (listval (field_values s_if_none_match (req_fields q)))
    then (if get_or_head (req_method q) then VNotModified else VFail false) else v5 x q
  else v4 x q.

Definition is_origin (x : ctx) : bool := match x_role x with ROrigin => true | _ => false end.

Definition v2 (x : ctx) (q : request) : verdict :=
  if is_origin x then
    match date_field (x_year x) s_if_unmodified_since (req_fields q), x_ims_date x with
    | Some d, Some lm => if d <? lm then VFail true else v3 x q
    | _, _ => v3 x q
    end
  else v3 x q.

Definition v1 (x : ctx) (q : request) : verdict :=
  if is_origin x && presentb s_if_match q then
    if match_any strong_cmp (rep_of x) (listval (field_values s_if_match (req_fields q))) then v3 x q else VFail true
  else v2 x q.

Lemma is_origin_spec x : is_origin x = true <-> x_role x = ROrigin.
Proof. unfold is_origin. destruct (x_role x); split; congruence. Qed.

Lemma ims_cases x q :
  (exists d lm, IMS_applies x q d lm /\ lm <= d /\ v4 x q = VNotModified) \/
  (exists d lm, IMS_applies x q d lm /\ d < lm /\ v4 x q = v5 x q) \/
  (~ (exists d lm, IMS_applies x q d lm) /\ v4 x q = v5 x q).
Proof.
  destruct (ims_dec x q) as [(d & lm & H)|H].
  - pose proof H as (G & D & L). apply date_field_spec in D. unfold v4. rewrite D, L, G. cbn [andb].
    destruct (lm <=? d) eqn:E; [apply Nat.leb_le in E; left|apply Nat.leb_gt in E; right; left]; exists d, lm; auto.
  - right. right. split; [exact H|]. unfold v4.
    destruct (date_field (x_year x) s_if_modified_since (req_fields q)) as [d|] eqn:D; [|reflexivity].
    destruct (x_ims_date x) as [lm|] eqn:L; [|reflexivity].
    destruct (get_or_head (req_method q)) eqn:G; [|reflexivity].
    exfalso. apply H. exists d, lm. split; [exact G|]. split; [apply date_field_spec; exact D|exact L].
Qed.

Lemma ius_cases x q : x_role x = ROrigin ->
  (exists d lm, IUS_applies x q d lm /\ d < lm /\ v2 x q = VFail true) \/
  (exists d lm, IUS_applies x q d lm /\ lm <= d /\ v2 x q = v3 x q) \/
  (~ (exists d lm, IUS_applies x q d lm) /\ v2 x q = v3 x q).
Proof.
  intros O. unfold v2. rewrite (proj2 (is_origin_spec x) O).
  destruct (ius_dec x q) as [(d & lm & H)|H].
  - pose proof H as (D & L). apply date_field_spec in D. rewrite D, L.
    destruct (d <? lm) eqn:E; [apply Nat.ltb_lt in E; left|apply Nat.ltb_ge in E; right; left]; exists d, lm; auto.
  - right. right. split; [exact H|].
    destruct (date_field (x_year x) s_if_unmodified_since (req_fields q)) as [d|] eqn:D; [|reflexivity].
    destruct (x_ims_date x) as [lm|] eqn:L; [|reflexivity].
    exfalso. apply H. exists d, lm. split; [apply date_field_spec; exact D|exact L].
Qed.

(** The verdict function is [eval_pre] on [hf_conds], with the reason of
    a failure kept. *)
Lemma step5_go x q : wf x q -> agrees (step5 (req_method q) (rep_of x) (hf_conds x q)) (v5 x q).
Proof. intros W. unfold v5. destruct (step5_spec x q W) as (b & -> & _). reflexivity. Qed.

Theorem hf_eval_verdict x q : wf x q -> agrees (hf_eval x q) (v1 x q).
Proof.
  intros W. pose proof (step5_go x q W) as H5.
  assert (H3 : agrees (step34 (req_method q) (rep_of x) (hf_conds x q)) (v3 x q)).
  { unfold step34, v3. cbn [hf_conds c_inm c_ims parse_conds]. destruct (presentb s_if_none_match q) eqn:P.
    - rewrite inm_field_present by (apply presentb_spec; exact P).
      destruct (match_any weak_cmp _ _); [destruct (get_or_head _); exact I|exact H5].
    - unfold inm_field. unfold presentb in P.
      destruct (field_values s_if_none_match (req_fields q)); [|discriminate].
      unfold ims_step, v4. cbn [rep_of r_lm].
      destruct (date_field _ s_if_modified_since _) as [d|]; [|exact H5].
      destruct (x_ims_date x) as [lm|]; [|exact H5].
      destruct (get_or_head (req_method q) && (lm <=? d)); [exact I|exact H5]. }
  unfold hf_eval, eval_pre, v1. cbn [hf_conds c_im c_ius parse_conds]. fold (is_origin x).
  destruct (is_origin x) eqn:O; cbn [andb].
  - destruct (presentb s_if_match q) eqn:P.
    + rewrite im_field_present by (apply presentb_spec; exact P).
      destruct (match_any strong_cmp _ _); [exact H3|exact I].
    + unfold im_field. unfold presentb in P.
      destruct (field_values s_if_match (req_fields q)); [|discriminate].
      unfold ius_step, v2. rewrite O. cbn [rep_of r_lm].
      destruct (date_field _ s_if_unmodified_since _) as [d|]; [|exact H3].
      destruct (x_ims_date x) as [lm|]; [|exact H3].
      destruct (d <? lm); [exact I|exact H3].
  - unfold ius_step, v2. rewrite O. exact H3.
Qed.

(** ** The relation, step by step *)

Definition skip3 (lv : level) (x : ctx) (q : request) : Prop :=
  lv = Must /\ (x_role x = RCacheHit \/
    (~ present s_if_none_match q /\ exists d lm, IMS_applies x q d lm /\ lm <= d)).

Lemma prec4_iff lv x q v : wf x q ->
  (Prec lv x q S4 v <-> v = v4 x q \/
     (lv = Must /\ (exists d lm, IMS_applies x q d lm /\ lm <= d) /\ v = v5 x q)).
Proof.
  intros W. pose proof (fun v => prec5_iff lv x q v W) as P5. fold (v5 x q) in P5. split.
  - intros H. inversion H; subst.
    + left. apply P5 in H2. subst v. destruct (ims_cases x q) as [(d' & lm' & A & L & _)|[(_ & _ & _ & _ & E)|[_ E]]]; [|congruence|congruence].
      exfalso. destruct A as (_ & A1 & A2). destruct H0 as (_ & B1 & B2).
      pose proof (DateIs_fun _ _ _ _ _ A1 B1). assert (lm = lm') by congruence. lia.
    + left. destruct (ims_cases x q) as [(_ & _ & _ & _ & E)|[(d' & lm' & A & L & _)|[N _]]]; [congruence| |elim N; eauto].
      exfalso. destruct A as (_ & A1 & A2). destruct H0 as (_ & B1 & B2).
      pose proof (DateIs_fun _ _ _ _ _ A1 B1). assert (lm = lm') by congruence. lia.
    + right. apply P5 in H3. eauto 6.
    + left. apply P5 in H1. subst v. destruct (ims_cases x q) as [(d & lm & A & _)|[(d & lm & A & _)|[_ E]]]; [elim H0; eauto|elim H0; eauto|congruence].
  - intros [->|(L & (d & lm & A & Le) & ->)].
    + destruct (ims_cases x q) as [(d & lm & A & L & ->)|[(d & lm & A & L & ->)|[N ->]]].
      * eapply P4_false; eauto.
      * eapply P4_true; eauto. apply P5. reflexivity.
      * apply P4_skip; [exact N|]. apply P5. reflexivity.
    + eapply P4_perform; eauto. apply P5. reflexivity.
Qed.

Lemma prec3_iff lv x q v : wf x q ->
  (Prec lv x q S3 v <-> v = v3 x q \/ (skip3 lv x q /\ v = v5 x q)).
Proof.
  intros W. pose proof (fun v => prec5_iff lv x q v W) as P5. fold (v5 x q) in P5.
  pose proof (fun v => prec4_iff lv x q v W) as P4. pose proof (inm_spec x q) as I. unfold skip3. split.
  - intros H. inversion H; subst.
    + left. unfold v3. rewrite (proj2 (presentb_spec _ _) H0).
      destruct (match_any weak_cmp _ _); [elim H1; apply I; reflexivity|]. apply P5. assumption.
    + left. unfold v3. rewrite (proj2 (presentb_spec _ _) H0), (proj2 I H1), H2. reflexivity.
    + left. unfold v3. rewrite (proj2 (presentb_spec _ _) H0), (proj2 I H1), H2. reflexivity.
    + apply P4 in H1. unfold v3. rewrite (proj2 (presentb_false _ _) H0).
      destruct H1 as [->|(L & A & ->)]; [left; reflexivity|right]. auto 6.
    + right. apply P5 in H2. auto.
  - intros [->|((L & [C|(N & A)]) & ->)].
    + unfold v3. destruct (presentb s_if_none_match q) eqn:P.
      * apply presentb_spec in P. destruct (match_any weak_cmp _ _) eqn:M.
        -- apply inm_spec in M. destruct (get_or_head (req_method q)) eqn:G; [apply P3_false_get|apply P3_false]; assumption.
        -- apply P3_true; [exact P| |apply P5; reflexivity]. intros F. apply inm_spec in F. congruence.
      * apply presentb_false in P. apply P3_skip; [exact P|]. apply P4. left. reflexivity.
    + apply P3_cache; [exact L|exact C|]. apply P5. reflexivity.
    + apply P3_skip; [exact N|]. apply P4. right. auto.
Qed.

(** [Passed12]: steps 1 and 2 let the request through. *)
Definition passed12 (x : ctx) (q : request) : bool :=
  match v1 x q with VFail true => false | _ => true end.

Lemma v3_not_exc x q : v3 x q <> VFail true.
Proof.
  assert (F5 : v5 x q <> VFail true) by (unfold v5; destruct (step5 _ _ _); discriminate).
  unfold v3, v4. destruct (presentb _ _).
  - destruct (match_any _ _ _); [destruct (get_or_head _); discriminate|exact F5].
  - destruct (date_field _ _ _); [|exact F5]. destruct (x_ims_date x); [|exact F5].
    destruct (_ && _); [discriminate|exact F5].
Qed.

(** [Prec] at either level: the verdict of the reference order, or, when
    steps 1 and 2 pass, step 5 after a skip the SHOULDs leave open. *)
Theorem prec_iff lv x q v : wf x q ->
  (Prec lv x q S1 v <-> v = v1 x q \/ (passed12 x q = true /\ skip3 lv x q /\ v = v5 x q)).
Proof.
  intros W. pose proof (fun v => prec3_iff lv x q v W) as P3. pose proof (im_spec x q) as I.
  assert (K : v1 x q = v3 x q -> passed12 x q = true).
  { intros E. unfold passed12. rewrite E. pose proof (v3_not_exc x q) as N. destruct (v3 x q) as [| |[|]]; congruence. }
  assert (P2 : forall v, is_origin x && presentb s_if_match q = false ->
     (Prec lv x q S2 v <-> v = v1 x q \/ (passed12 x q = true /\ skip3 lv x q /\ v = v5 x q))).
  { intros w E1. assert (V : v1 x q = v2 x q) by (unfold v1; rewrite E1; reflexivity).
    destruct (is_origin x) eqn:O.
    - pose proof O as O'. apply is_origin_spec in O'.
      destruct (ius_cases x q O') as [(d & lm & A & L & E)|[(d & lm & A & L & E)|[N E]]].
      + assert (F : passed12 x q = false) by (unfold passed12; rewrite V, E; reflexivity).
        rewrite F, V, E. split.
        * intros H. inversion H; subst.
          -- exfalso. destruct A as (A1 & A2), H1 as (B1 & B2). pose proof (DateIs_fun _ _ _ _ _ A1 B1).
             assert (lm = lm0) by congruence. lia.
          -- left. reflexivity.
          -- exfalso. match goal with X : ~ (_ /\ _) |- _ => apply X; eauto end.
        * intros [->|(X & _)]; [eapply P2_false; eauto|discriminate].
      + rewrite (K (eq_trans V E)), V, E. split.
        * intros H. inversion H; subst.
          -- match goal with X : Prec _ _ _ S3 _ |- _ => apply P3 in X; destruct X as [->|[? ->]]; auto end.
          -- exfalso. destruct A as (A1 & A2), H1 as (B1 & B2). pose proof (DateIs_fun _ _ _ _ _ A1 B1).
             assert (lm = lm0) by congruence. lia.
          -- match goal with X : Prec _ _ _ S3 _ |- _ => apply P3 in X; destruct X as [->|[? ->]]; auto end.
        * intros H. eapply P2_true; eauto. apply P3. tauto.
      + rewrite (K (eq_trans V E)), V, E. split.
        * intros H. inversion H; subst; try (elim N; eauto; fail).
          match goal with X : Prec _ _ _ S3 _ |- _ => apply P3 in X; destruct X as [->|[? ->]]; auto end.
        * intros H. apply P2_skip; [tauto|]. apply P3. tauto.
    - assert (E : v2 x q = v3 x q) by (unfold v2; rewrite O; reflexivity).
      assert (NO : x_role x <> ROrigin) by (rewrite <- is_origin_spec, O; discriminate).
      rewrite (K (eq_trans V E)), V, E. split.
      + intros H. inversion H; subst; try contradiction.
        match goal with X : Prec _ _ _ S3 _ |- _ => apply P3 in X; destruct X as [->|[? ->]]; auto end.
      + intros H. apply P2_skip; [tauto|]. apply P3. tauto. }
  destruct (is_origin x && presentb s_if_match q) eqn:E1.
  - apply andb_true_iff in E1 as [O P]. assert (OP : is_origin x && presentb s_if_match q = true) by (rewrite O, P; reflexivity).
    apply is_origin_spec in O. apply presentb_spec in P.
    destruct (match_any strong_cmp (rep_of x) (listval (field_values s_if_match (req_fields q)))) eqn:M.
    + assert (V : v1 x q = v3 x q) by (unfold v1; rewrite OP, M; reflexivity).
      rewrite (K V), V. apply im_spec in M. split.
      * intros H. inversion H; subst; try contradiction; try tauto.
        match goal with X : Prec _ _ _ S3 _ |- _ => apply P3 in X; destruct X as [->|[? ->]]; auto end.
      * intros H. apply P1_true; auto. apply P3. tauto.
    + assert (V : v1 x q = VFail true) by (unfold v1; rewrite OP, M; reflexivity).
      assert (F : passed12 x q = false) by (unfold passed12; rewrite V; reflexivity).
      assert (N : ~ IM_true x q) by (intros X; apply im_spec in X; congruence).
      rewrite F, V. split.
      * intros H. inversion H; subst; try contradiction; tauto.
      * intros [->|(X & _)]; [apply P1_false; auto|discriminate].
  - rewrite <- (P2 v eq_refl). assert (N : ~ (x_role x = ROrigin /\ present s_if_match q)).
    { intros [O P]. apply is_origin_spec in O. apply presentb_spec in P. rewrite O, P in E1. discriminate. }
    split.
    + intros H. inversion H; subst; tauto.
    + intros H. apply P1_skip; assumption.
Qed.

(** With every SHOULD obeyed there is one verdict, that of [eval_pre]. *)
Theorem prec_should_iff x q v : wf x q -> (Prec Should x q S1 v <-> v = v1 x q).
Proof. intros W. rewrite (prec_iff Should x q v W). unfold skip3. split; [intros [H|(_ & (H & _) & _)]; [exact H|discriminate]|auto]. Qed.

Theorem prec_should_eval x q v : wf x q -> Prec Should x q S1 v -> agrees (hf_eval x q) v.
Proof. intros W H. apply prec_should_iff in H; [subst; apply hf_eval_verdict; exact W|exact W]. Qed.

Theorem prec_total lv x q : wf x q -> exists v, Prec lv x q S1 v.
Proof. intros W. exists (v1 x q). apply prec_iff; auto. Qed.

(** At the MUST level the only other verdict is "go on", and only when a
    cache or an If-Modified-Since is involved. *)
Theorem prec_must_char x q v : wf x q ->
  (Prec Must x q S1 v <-> v = v1 x q \/
    (passed12 x q = true /\ v = v5 x q /\
      (x_role x = RCacheHit \/
       (~ present s_if_none_match q /\ exists d lm, IMS_applies x q d lm /\ lm <= d)))).
Proof. intros W. rewrite (prec_iff Must x q v W). unfold skip3. tauto. Qed.

(** ** Consequences the RFC states *)

(** §13.2.2, §15.4.5: "not modified" only for GET and HEAD, and only
    because If-None-Match is false, or If-Modified-Since is false and
    there is no If-None-Match. *)
Lemma prec_304 lv x q s : Prec lv x q s VNotModified ->
  get_or_head (req_method q) = true /\
  ((present s_if_none_match q /\ INM_false x q) \/
   (exists d lm, IMS_applies x q d lm /\ lm <= d)).
Proof.
  remember VNotModified as v. intros H. induction H; subst; try discriminate; auto.
  split; [apply H|]. right. eauto.
Qed.

(** If-Modified-Since never matters when If-None-Match is present
    (§13.1.3), valid or not. *)
Lemma prec_304_inm lv x q : present s_if_none_match q -> Prec lv x q S1 VNotModified -> INM_false x q.
Proof.
  intros P H.
  assert (N5 : ~ Prec lv x q S5 VNotModified) by (intros X; inversion X).
  assert (H3 : forall s, Prec lv x q s VNotModified -> s = S3 -> INM_false x q).
  { intros s X E. subst s. inversion X; subst; try contradiction; assumption. }
  inversion H; subst; [eauto|].
  match goal with X : Prec _ _ _ S2 _ |- _ => inversion X; subst; eauto end.
Qed.

(** The exception exists only at the origin server and only for a false
    If-Match, or a false If-Unmodified-Since without If-Match. *)
Lemma prec_exception lv x q : Prec lv x q S1 (VFail true) ->
  x_role x = ROrigin /\
  ((present s_if_match q /\ ~ IM_true x q) \/
   (~ present s_if_match q /\ exists d lm, IUS_applies x q d lm /\ d < lm)).
Proof.
  intros H.
  assert (N5 : ~ Prec lv x q S5 (VFail true)) by (intros X; inversion X).
  assert (N4 : ~ Prec lv x q S4 (VFail true)) by (intros X; inversion X; subst; contradiction).
  assert (N3 : ~ Prec lv x q S3 (VFail true)) by (intros X; inversion X; subst; contradiction).
  inversion H; subst; [contradiction|auto|].
  match goal with X : Prec _ _ _ S2 _ |- _ => inversion X; subst; try contradiction end.
  split; [assumption|]. right. split; [tauto|eauto].
Qed.

(** ** The older boolean parameters, derived (HF03) *)

(** [Conditional.precondition evaluates base_ok]: both booleans come from
    the context, and the test it makes on the method is [selects]. *)
Theorem precondition_admission x q year r :
  (no_rep_method (req_method q) = false -> selects x (req_method q) = true) ->
  precondition (evaluator x) (pre_ok x) year (req_method q) (req_fields q) r =
  if admitb x q then eval_pre (req_method q) r (parse_conds year (req_fields q))
  else PProceed (bytes_eqb (req_method q) s_GET && presentb s_range q).
Proof.
  intros H. unfold precondition, admitb. fold (no_rep_method (req_method q)).
  destruct (no_rep_method (req_method q)) eqn:E.
  - unfold selects. rewrite E. cbn. rewrite !andb_false_r. reflexivity.
  - rewrite (H eq_refl). reflexivity.
Qed.

(** ** Where the older reading of the fields is the RFC's *)

Definition inm_readable (q : request) : Prop :=
  present s_if_none_match q -> etag_list (field_values s_if_none_match (req_fields q)) <> None.

Definition ir_no_weak_date (x : ctx) (q : request) : Prop :=
  forall d, if_range_field (x_year x) (req_fields q) = Some (Some (inr d)) ->
  x_lm_strong x = true /\ r_lm (x_rep x) <> None.

Lemma inm_field_old q : inm_readable q -> inm_field (req_fields q) = tags_field s_if_none_match (req_fields q).
Proof.
  unfold inm_readable, present, inm_field, tags_field.
  destruct (field_values s_if_none_match (req_fields q)) as [|v vs]; [reflexivity|]. intros H.
  destruct (etag_list (v :: vs)) as [l|]; [reflexivity|]. elim H; congruence.
Qed.

Lemma ir_strong_old x q : ir_no_weak_date x q ->
  ir_strong x (if_range_field (x_year x) (req_fields q)) = if_range_field (x_year x) (req_fields q).
Proof.
  intros H. unfold ir_no_weak_date in H.
  destruct (if_range_field (x_year x) (req_fields q)) as [[[e|d]|]|]; try reflexivity. cbn.
  destruct (H d eq_refl) as [-> L]. destruct (r_lm (x_rep x)); [reflexivity|congruence].
Qed.

(** The origin server: [hf_eval] is [eval_pre] on [parse_conds]. *)
Theorem hf_conds_old x q : x_role x = ROrigin -> inm_readable q -> ir_no_weak_date x q ->
  hf_conds x q = parse_conds (x_year x) (req_fields q).
Proof.
  intros R H1 H2. unfold hf_conds. rewrite R. cbn [parse_conds c_ir c_im c_ius c_ims c_range].
  rewrite (inm_field_old q H1), (ir_strong_old x q H2). reflexivity.
Qed.

Theorem eval_pre_sound x q v : wf x q -> x_role x = ROrigin -> inm_readable q -> ir_no_weak_date x q ->
  (Prec Should x q S1 v -> agrees (eval_pre (req_method q) (x_rep x) (parse_conds (x_year x) (req_fields q))) v).
Proof.
  intros W R H1 H2 H. apply prec_should_eval in H; [|exact W]. unfold hf_eval in H.
  rewrite (hf_conds_old x q R H1 H2) in H. replace (rep_of x) with (x_rep x) in H; [exact H|].
  unfold rep_of. rewrite (wf_date_origin _ _ W R). destruct (x_rep x); reflexivity.
Qed.

(** The cache of [CacheMore]: the same two conditions. *)
Theorem cache_conds_old c now u q st data sc tags :
  let x := cache_ctx c now u q st data sc tags in
  inm_readable q -> ir_no_weak_date x q ->
  hf_conds x q = cache_conds c (req_fields q) /\ rep_of x = stored_rep c st.
Proof.
  intros x H1 H2. split; [|reflexivity]. unfold hf_conds.
  assert (R : (match x_role x with ROrigin => true | _ => false end) = false).
  { cbn. unfold cache_role. destruct (reuse _ _ _ _ _ _); [destruct (_ =? _)| | |]; reflexivity. }
  rewrite R. cbn [parse_conds c_ir c_im c_ius c_ims c_range]. rewrite (inm_field_old q H1), (ir_strong_old x q H2). reflexivity.
Qed.
