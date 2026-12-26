(** Additional receiver obligations once the recipient has chosen
    its parsing profile. A limit already acted on at an earlier prefix
    is a separate decision on that prefix. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Sound Complete Response SpRun Mono
  HFContext HFOctets HFServerRead HFSeq HFClientRead HFPersist HFGiven HFH1Detail
  HFProxy HFRequestFields HFIngress HFIngressRun HFIngressDecision HFIngressTotal
  HFIngressDecisionRun.
Import ListNotations.

Definition bad_frame fs := TeNotFinal fs \/ InvalidCL fs.
Definition bad_header minor fs := host_ok minor fs = false \/ bad_frame fs.
Definition recognized_bad p x :=
  exists m t n fs data, Head p x (m,t,(1,n)) fs data /\ bad_header n fs.

(** RFC 9110 §§6.2 and 15.6.6. Refusing a major version for this
    request is a service decision, independent of parsing capability. *)
Definition decline_major (declines : nat -> Prop) x :=
  exists m t v n tail, ReqStart lenient_req x (m,t,(v,n)) tail /\ declines v.

Inductive checked (p : Profile) declines lim lv e x : sverdict -> Prop :=
| Required : (Only400 x \/ recognized_bad p x) ->
    checked p declines lim lv e x (SRefuse (Some 400))
| Version : ~ Only400 x -> ~ recognized_bad p x -> decline_major declines x ->
    checked p declines lim lv e x (SRefuse (Some 505))
| Other v : ~ recognized_bad p x -> decision lim lv e x v ->
    checked p declines lim lv e x v.

Theorem checked_progress p declines lim lv e x :
  (recognized_bad p x \/ ~ recognized_bad p x) ->
  exists v, checked p declines lim lv e x v.
Proof.
  intros [B|N].
  - eexists. apply Required. auto.
  - destruct (progress lim lv e x) as [v D]. exists v. now apply Other.
Qed.
Theorem priority p declines lim lv e x v :
  recognized_bad p x -> checked p declines lim lv e x v ->
  v = SRefuse (Some 400).
Proof. intros B C. inversion C; subst; auto; contradiction. Qed.
Theorem frame_closes p n fs f :
  bad_frame fs -> ~ Framing p n fs f.
Proof.
  intro F. eapply faulty_not_framed; [apply fs_sim_refl|exact F].
Qed.
Theorem optional_major p declines lim lv e x :
  ~ Only400 x -> ~ recognized_bad p x -> decline_major declines x ->
  checked p declines lim lv e x (SRefuse (Some 505)).
Proof. now constructor. Qed.
Theorem no_505_on_strict lim lv x q r c :
  FramedRequest strict x q r c ->
  ~ decision lim lv EOpen x (SRefuse (Some 505)).
Proof.
  intros H D. inversion D as [|st [G _]| |a E|]; subst; [|contradiction].
  destruct G as [[_ [N _]]|[[F _]|[[F _]|[[F _]|[[F _]|[[F _]|[[F _]|F]]]]]]];
    try discriminate; [|unfold limit in F; intuition discriminate].
  apply N. exists [],q,r,c. now rewrite app_nil_r.
Qed.

(** RFC 9110 §10.1.1. [got] requires a nonempty decoded prefix.
    A chunk-size line alone cannot supply it. *)
Definition some_content fs data :=
  exists prefix, prefix <> [] /\ Gives (request_kind fs) fs data prefix.
Definition due x q :=
  exists data, header x q data /\ Owed q (indicates (req_fields q)) /\
               ~ some_content (req_fields q) data.
Definition silent_wait lim lv x :=
  decision lim lv EOpen x SWait /\ forall q, ~ due x q.
Theorem cannot_delay lim lv x q : due x q -> ~ silent_wait lim lv x.
Proof. intros D [_ S]. exact (S q D). Qed.

(** A proxy-generated 100 can accompany forwarding, but is not by
    itself the mandatory forwarding or immediate final decision. *)
Definition immediate lv who old by_head x q a :=
  early_action lv who old false by_head x q a /\
  (who <> None -> a <> Continue).
Theorem origin_choice lv old by_head x q a :
  due x q -> immediate lv None old by_head x q a ->
  a = Continue \/ exists r, a = Final r /\ final_by by_head q r.
Proof.
  intros (d&_&O&_) [A _]. pose proof (owes_action _ _ _ _ _ _ _ A O) as N.
  destruct A as (bytes&_&_&H). inversion H; subst; eauto; contradiction || discriminate.
Qed.
Theorem proxy_choice lv px old by_head x q a :
  due x q -> immediate lv (Some px) old by_head x q a ->
  (exists r, a = Final r /\ final_by by_head q r) \/
  exists p, a = Forward p /\ FwdReq lv px q p.
Proof.
  intros _ [(bytes&_&_&H) B]. specialize (B ltac:(discriminate)).
  inversion H; subst; try contradiction; try discriminate; [left|right]; eexists; split; try reflexivity; try eassumption. congruence.
Qed.

(** Link the response's close indication to the existing request
    persistence and consume checks. The identity of the response is
    supplied by the exchange log. *)
Definition reusable px q c r :=
  MayGoOn px q c /\ RspPersists px r.
Definition kept_exchange px x q rest c r wire :=
  FramedRequest lenient_req x q rest c /\ reusable px q c r /\
  RspOctets rstrict (req_method q) wire r CKeep.
Theorem neither_close px q c r :
  reusable px q c r ->
  says_close (req_fields q) = false /\ says_close (rsp_fields r) = false.
Proof.
  intros [[_ Q] R]. apply persists_iff in Q as [Q _]. apply persists_iff in R as [R _].
  unfold persistent in Q,R. apply andb_true_iff in Q as [Q _].
  apply andb_true_iff in R as [R _]. split; apply negb_true_iff; assumption.
Qed.
Theorem dangerous_no_reuse px x q rest c r :
  FramedRequest lenient_req x q rest c ->
  Suspect (snd (req_version q)) (req_fields q) -> ~ reusable px q c r.
Proof. intros H S [G _]. eapply forced_stop; eauto. Qed.
Theorem proxy_10_close q c r :
  snd (req_version q) = 0 -> ~ reusable true q c r.
Proof.
  intros E [[_ Q] _]. apply persists_iff in Q as [_ [F|F]].
  - lia.
  - intuition discriminate.
Qed.

Lemma valid_excludes_bad x : HeadValid x -> ~ recognized_bad lenient_req x.
Proof.
  intros (m&t&n&fs&d&f&H&_&V&_&F) (k&a&j&gs&u&G&D).
  destruct (head_one _ _ _ _ _ _ _ _ G H) as [E [S _]].
  injection E as _ _ L. subst j. destruct D as [B|B].
  - rewrite (host_ok_sim _ _ _ S), V in B. discriminate.
  - exact (faulty_not_framed _ _ _ _ _ S B F).
Qed.

(** Refusal of a supported version cannot be inferred from the request.
    Supply the policy choice in addition to the strict reading. *)
Theorem strict_choice lim lv x q rest c :
  FramedRequest strict x q rest c ->
  checked lenient_req (fun v => v = 1) lim lv EOpen x (SRefuse (Some 505)) /\
  checked lenient_req (fun v => v = 1) lim lv EOpen x (SRead q rest c).
Proof.
  intros R. apply (request_mono _ _ _ _ _ _ (profile_le_strict lenient_req)) in R.
  pose proof (valid_excludes_bad _ (complete_head _ _ _ _ R)) as V. split.
  - apply Version.
    + exact (read_safe lim lv EOpen _ _ _ _ (Read _ _ _ _ _ _ _ R)).
    + exact V.
    + destruct R as [x m t v n fs d b tr r f close H E _ _ _ _ _].
      destruct (Head_start _ _ _ _ _ H) as [w G]. exists m,t,v,n,w. auto.
  - apply Other; [exact V|now apply Read].
Qed.
Definition faulty_request p x :=
  exists m t n fs data, Head p x (m,t,(1,n)) fs data /\ bad_frame fs.
Definition disposition p declines lim lv e x v phase :=
  checked p declines lim lv e x v /\
  (faulty_request p x -> phase = Ended).
Theorem framing_error p declines lim lv e x v mode :
  faulty_request p x -> disposition p declines lim lv e x v mode ->
  v = SRefuse (Some 400) /\ mode = Ended.
Proof.
  intros F [C T]. split; [|now apply T].
  eapply priority; [|exact C].
  destruct F as (m&t&n&fs&d&H&B). exists m,t,n,fs,d. split; auto. now right.
Qed.
