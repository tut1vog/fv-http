(** Independent review of [HFCacheAdmission], [HFH3PushChecked] and
    [HFH2FlowHistory] (docs/hf-final-review.md, HF-F114).

    Each of the three was written by the reviewer who had found the gap
    it closes. The results here connect them to the relations a role
    already has to satisfy, which were written separately. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Grammar Spec Conditional Range Cache CacheMore
  HFContext HFStatus HFConditional HFProcessing HFCacheValidate HFCacheValidateRequest
  HFCacheAdmission.
From FvHttp Require HFH3PushChecked HFH3Control HFH3PushOrder HFH3ControlWire
  HFInterimSeries HFH3Frames HFH2FlowHistory HFH2DebtHistory.
Import ListNotations.

(** ** A cache hit and the processing of a request

    [local_hit] computes an answer; [Prec] and [Processing] are the
    relations of RFC 9110 §13.2 that hold for every recipient. *)
Section Hit.
Variables (lv : level) (x : ctx) (q : request) (r : HFCacheValidate.rules)
  (db : list stored) (rank : option (stored -> nat)) (known : (stored -> nat) -> Prop)
  (why : Prop) (s : stored) (trusted fallback skip : bool)
  (date_reason skip_reason : Prop) (answer : option pre).
Hypothesis H : local_hit lv x q r db rank known why s trusted fallback skip
  date_reason skip_reason answer.

(** A cache without range support reports no applicable range. *)
Definition corresponds (ranges : bool) (p : pre) (v : verdict) :=
  match p, v with
  | PProceed b, VGo b' => b = ranges && b'
  | PNotModified, VNotModified => True
  | PFailed, VFail _ => True
  | _, _ => False
  end.

Lemma masked5 k m rp i d ir g v :
  agrees (step5 m rp (mkConds None None i d ir g)) v ->
  corresponds k (step5 m rp (mkConds None None i d ir (k && g))) v.
Proof.
  unfold step5. cbn [c_range c_ir].
  destruct k; cbn [andb]; destruct (bytes_eqb m s_GET), g; cbn [andb];
    try destruct ir as [[?|]|]; destruct v; cbn [agrees corresponds andb];
    intros E; try contradiction; try exact E; reflexivity.
Qed.
Lemma masked k m rp i d ir g v :
  agrees (eval_pre m rp (mkConds None None i d ir g)) v ->
  corresponds k (eval_pre m rp (mkConds None None i d ir (k && g))) v.
Proof.
  unfold eval_pre, ius_step, step34. cbn [c_im c_ius c_inm c_ims].
  destruct i as [l|].
  - destruct (match_any weak_cmp rp l); [|apply masked5].
    destruct (get_or_head m), v; cbn; auto.
  - unfold ims_step. destruct d as [d|]; [|apply masked5].
    destruct (r_lm rp) as [lm|]; [|apply masked5].
    destruct (get_or_head m && (lm <=? d)); [|apply masked5]. destruct v; cbn; auto.
Qed.

Theorem hit_verdict : Admit x q ->
  exists p v, answer = Some p /\ Prec lv x q S1 v /\ corresponds (k_range (config r)) p v.
Proof.
  intros A. destruct H as [R _ _ _ Y P S _ ->].
  unfold local_result. rewrite (proj2 (admitb_spec _ _) A).
  destruct skip.
  - destruct (S eq_refl A) as [-> _].
    assert (N : x_role x <> ROrigin) by congruence.
    exists (step5 (req_method q) (cache_rep (config r) trusted s fallback)
              (received_conditions (config r) (req_fields q))).
    assert (E : exists b, agrees (step5 (req_method q) (x_rep x) (hf_conds x q)) (VGo b) /\
      Prec Lax x q S5 (VGo b)).
    { destruct (step5_spec x q) as (b & G & _). exists b. rewrite G. split; [reflexivity|].
      apply prec5_iff. now rewrite G. }
    destruct E as (b & G & Q). exists (VGo b). split; [reflexivity|]. split.
    + apply P1_skip; [intros [O _]; contradiction|].
      apply P2_skip; [intros [O _]; contradiction|]. now apply P3_cache.
    + unfold hf_conds in G. rewrite R, P, Y in G. apply masked5. exact G.
  - exists (decision (config r) trusted s fallback (req_method q) (req_fields q)), (v1 x q).
    split; [reflexivity|]. split; [apply prec_iff; auto|].
    pose proof (hf_eval_verdict x q) as G. unfold hf_eval, hf_conds in G.
    rewrite R, P, Y in G. apply masked. exact G.
Qed.

(** The two ends of a hit: an ignored condition gives the unconditional
    response, and "not modified" licenses the 304 of [Processing]. *)
Theorem hit_ignored reply : answer = None -> x_base x reply ->
  Processing lv x q (OPerform reply).
Proof.
  intros E B. apply AP_plain; [|exact B]. eapply ignored_iff; [exact H|exact E].
Qed.
Theorem hit_not_modified base reply : answer = Some PNotModified ->
  x_base x base -> Gen304 lv x q base reply -> Framed (req_method q) reply ->
  Processing lv x q (ONotModified reply).
Proof.
  intros E B G F.
  assert (A : Admit x q).
  { destruct (admitb x q) eqn:D; [now apply admitb_spec|].
    assert (answer = None); [|congruence].
    eapply ignored_iff; [exact H|]. intros A. apply admitb_spec in A. congruence. }
  destruct (hit_verdict A) as (p & v & Q & V & C). rewrite E in Q. injection Q as <-.
  destruct v; try contradiction. eapply AP_304; eassumption.
Qed.
(** A 412 never comes from If-Match or If-Unmodified-Since, which only
    the origin evaluates, and never on GET or HEAD. Whether a stored
    response may serve another method is up to [permits_method]. *)
Theorem hit_failed : answer = Some PFailed ->
  present s_if_none_match q /\ get_or_head (req_method q) = false.
Proof.
  intros E. destruct H as [_ _ _ _ _ _ _ _ F]. rewrite E in F. unfold local_result in F.
  destruct (admitb x q); [|discriminate]. injection F as F.
  assert (N5 : forall rp c, PFailed <> step5 (req_method q) rp c).
  { intros rp c. unfold step5. destruct (_ && _); [destruct (c_ir c) as [[?|]|]|]; discriminate. }
  destruct skip; [now apply N5 in F|].
  unfold decision, eval_pre, ius_step, step34, ims_step, received_conditions, cache_conds,
    parse_conds in F. cbn [c_im c_ius c_inm c_ims] in F.
  destruct (inm_field (req_fields q)) as [l|] eqn:I.
  - destruct (match_any _ _ _); [|now apply N5 in F].
    destruct (get_or_head _); [discriminate|]. split; [|reflexivity].
    unfold present. intros Z. unfold inm_field in I. rewrite Z in I. discriminate.
  - destruct (date_field _ _ _); [|now apply N5 in F].
    destruct (r_lm _); [|now apply N5 in F].
    destruct (_ && _); [discriminate|now apply N5 in F].
Qed.
End Hit.

(** ** HTTP/3 push while MAX_PUSH_ID grows

    [checked] has one limit for its whole input. A client can raise the
    limit during a reply, so input has to be cut there. *)
Module Push.
Import HFH3PushChecked HFH3Control HFH3PushOrder HFH3ControlWire HFInterimSeries.

Definition raises (a b : option nat) := forall id, within a id -> within b id.
Lemma raise_some a b : a <= b -> raises (Some a) (Some b).
Proof. unfold raises, within. lia. Qed.
Lemma raise_first b : raises None b.
Proof. intros id []. Qed.

Theorem checked_app p pol ext hop other limit sid d h a es t k b fs u log :
  checked p pol ext hop other limit sid d h a es t k ->
  checked p pol ext hop other limit sid t k b fs u log ->
  checked p pol ext hop other limit sid d h (a ++ b) (es ++ fs) u log.
Proof.
  intros A B. induction A.
  - exact B.
  - cbn [app]. eapply ordinary; [apply suffix3; eassumption|assumption|eassumption|auto].
  - cbn [app]. eapply promised; [apply suffix3; eassumption|eassumption|assumption|auto].
Qed.
Theorem checked_raise p pol ext hop other a b sid d h input es u log :
  raises a b -> checked p pol ext hop other a sid d h input es u log ->
  checked p pol ext hop other b sid d h input es u log.
Proof.
  intros R. induction 1.
  - constructor.
  - eapply ordinary; eassumption.
  - eapply promised; [eassumption|eassumption| |assumption].
    destruct H1 as [W C]. split; [apply R, W|exact C].
Qed.
(** The part before the raise is judged by the limit of its time; the
    whole then satisfies the relation at the new limit. *)
Theorem raised_midway p pol ext hop other a b sid d h x es t k y fs u log :
  raises a b ->
  checked p pol ext hop other a sid d h x es t k ->
  checked p pol ext hop other b sid t k y fs u log ->
  checked p pol ext hop other b sid d h (x ++ y) (es ++ fs) u log.
Proof. intros R A B. eapply checked_app; [eapply checked_raise; eassumption|exact B]. Qed.

(** The converse needs the cut: at the final limit alone an early
    excess looks fine. *)
Example late_limit_hides :
  checked HFHpackWire.unlimited pol HFH3Fields.unextended HFH3Examples.no_hop
    HFH3Examples.no_extra (Some 0) 0 q0 [] input
    [HFH3Frames.Promise; HFH3Frames.Headers no_content] q0 log /\
  forall es t l, ~ checked HFHpackWire.unlimited pol HFH3Fields.unextended HFH3Examples.no_hop
    HFH3Examples.no_extra None 0 q0 [] input es t l.
Proof.
  split; [exact (proj1 (proj2 on_request))|].
  intros es t l. eapply no_credit with (pl:=Byte.x00::HFH3PushChecked.block) (rest:=h3final). reflexivity.
Qed.

(** An accepted promise calls for none of the errors and refusals of
    the general client rules. *)
Theorem accepted_no_error pol ext hop other limit history id fs noticed :
  allow_promise pol ext hop other limit history id fs ->
  promise_result limit (prior history) id fs noticed None.
Proof. intros [W [C _]]. split; intros; contradiction. Qed.
Theorem accepted_not_refused pol ext hop other limit history id fs m a used stored :
  allow_promise pol ext hop other limit history id fs ->
  usable pol ext hop other fs m -> field_values HFH3Fields.authority_name fs = [a] ->
  refusal id (cacheable pol fs) (safe pol m) (indicates_content pol fs)
    (authoritative pol fs a) [] False used stored.
Proof.
  intros _ [_ [C [S [N [_ (b & E & _ & B)]]]]] F [X|[X|[X|X]]]; try contradiction.
  rewrite F in E. injection E as ->. contradiction.
Qed.
End Push.

(** ** HTTP/2 sending

    Every strict interval is a history, so the balance equations of
    [HFH2FlowHistory] hold on it unchanged. *)
Theorem strict_balances live w old m es v new n i :
  HFH2DebtHistory.strict live w old m es v new n -> In (S i) live ->
  HFH2StateFlow.total v = (HFH2StateFlow.total w + HFH2FlowHistory.net 0 es)%Z /\
  HFH2StateFlow.credit v (S i) =
    (HFH2StateFlow.credit w (S i) + (new - old) + HFH2FlowHistory.net (S i) es)%Z.
Proof.
  intros C I. eapply HFH2FlowHistory.balances; [|exact I].
  eapply HFH2DebtHistory.strict_history, C.
Qed.
