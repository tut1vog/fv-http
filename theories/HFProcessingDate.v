(** Processing with an explicit civil clock, including the execution
    path outside the compatibility domain of year-only parsing. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Conditional Range Cache CacheMore Origin
  HFContext HFStatus HFConditional HFConditionalDate HFProcessing.
Import ListNotations.

Inductive ProcessingAt (now : civil) (lv : level) (x : ctx) (q : request) : outcome -> Prop :=
| AT_forward q' : x_role x = RRelay -> FwdKeeps x q q' -> ProcessingAt now lv x q (OForward q')
| AT_cache_forward q' : x_role x = RCacheHit \/ x_role x = RCacheMiss -> FwdCache x q q' ->
    ProcessingAt now lv x q (OForward q')
| AT_plain r : ~ Admit x q -> x_base x r -> ProcessingAt now lv x q (OPerform r)
| AT_304 base r : Admit x q -> PrecAt now lv x q VNotModified ->
    x_base x base -> Gen304 lv x q base r -> Framed (req_method q) r ->
    ProcessingAt now lv x q (ONotModified r)
| AT_412 e r : Admit x q -> PrecAt now lv x q (VFail e) -> status r = 412 ->
    Framed (req_method q) r -> Explained lv q r -> ProcessingAt now lv x q (OFailed r)
| AT_already r : Admit x q -> PrecAt now lv x q (VFail true) ->
    x_applied x = true -> state_changing (req_method q) = true -> is_2xx (status r) = true ->
    status r <> 206 -> Framed (req_method q) r -> ProcessingAt now lv x q (OAlready r)
| AT_go h o : Admit x q -> PrecAt now lv x q (VGo h) -> RangeResult lv x q h o ->
    ProcessingAt now lv x q o.

Theorem compatible_processing now lv x q o :
  compatible now x q -> (ProcessingAt now lv x q o <-> Processing lv x q o).
Proof.
  intros D. pose proof (fun v => proj1 (compatible_prec now lv x q v D)) as F.
  pose proof (fun v => proj2 (compatible_prec now lv x q v D)) as B.
  split; intros H; destruct H.
  - apply AP_forward; assumption.
  - apply AP_cache_forward; assumption.
  - apply AP_plain; assumption.
  - eapply AP_304; eauto.
  - eapply AP_412; eauto.
  - eapply AP_already; eauto.
  - destruct H1; eauto using AP_perform, AP_206, AP_416, AP_reject.
  - apply AT_forward; assumption.
  - apply AT_cache_forward; assumption.
  - apply AT_plain; assumption.
  - eapply AT_304; eauto.
  - eapply AT_412; eauto.
  - eapply AT_already; eauto.
  - eapply AT_go; [eassumption|apply B; eassumption|eapply RR_perform; eauto].
  - eapply AT_go; [eassumption|apply B; eassumption|eapply RR_206; eauto].
  - eapply AT_go; [eassumption|apply B; eassumption|eapply RR_416; eauto].
  - eapply AT_go; [eassumption|apply B; eassumption|eapply RR_reject; eauto].
Qed.

Definition execAt now x q bnd b :=
  if evaluator x then
    if admitb x q then
      match decide now x q with
      | VNotModified => ONotModified (mkResp 304 (gen_304 (rfields b)) [])
      | VFail _ => OFailed (mkResp 412 [] (err_body q))
      | VGo h => exec_range x q bnd h b
      end
    else OPerform b
  else OForward q.

Theorem compatible_exec now x q bnd b :
  compatible now x q -> execAt now x q bnd b = exec x q bnd b.
Proof.
  intros D. unfold execAt, exec. rewrite (decision_same _ _ _ D).
  pose proof (hf_eval_verdict x q) as H.
  destruct (hf_eval x q) as [h| |], (v1 x q) as [k| |e]; try contradiction; try reflexivity.
  cbn in H. subst k. reflexivity.
Qed.

Lemma open_gate now x q :
  decide now x q = VGo true -> req_method q = s_GET /\ present s_range q.
Proof.
  assert (G : last_step now x q = VGo true -> req_method q = s_GET /\ present s_range q).
  { unfold last_step, step5. cbn [c_range].
    destruct (bytes_eqb (req_method q) s_GET && presentb s_range q) eqn:E; [|discriminate].
    apply andb_true_iff in E as [M R]. intros _. split.
    - apply bytes_eqb_eq. exact M.
    - apply presentb_spec. exact R. }
  unfold decide, unmodified, none_match, modified.
  repeat match goal with
  | |- context [if ?b then _ else _] => destruct b
  | |- context [match ?d with Some _ => _ | None => _ end] => destruct d
  end; try discriminate; exact G.
Qed.

(** Neither a compatibility witness nor the previous [Prec] is needed. *)
Theorem execAt_level now lv x q bnd b :
  civil_ok now = true -> wf x q -> (evaluator x = true -> x_base x b) ->
  one_ctype b -> (lv = Should -> Chosen x q bnd b) ->
  ProcessingAt now lv x q (execAt now x q bnd b).
Proof.
  intros _ _ B C CH. unfold execAt. destruct (evaluator x) eqn:Ev.
  2: { unfold evaluator in Ev. destruct (x_role x) eqn:R; try discriminate.
       - apply AT_cache_forward; [auto|apply fwd_cache_refl].
       - apply AT_forward; [exact R|apply fwd_keeps_refl]. }
  specialize (B eq_refl). destruct (admitb x q) eqn:A.
  2: { apply AT_plain; [|exact B]. rewrite <- admitb_spec, A. discriminate. }
  apply admitb_spec in A.
  assert (P : PrecAt now lv x q (decide now x q)) by (left; reflexivity).
  destruct (decide now x q) as [h| |e] eqn:E.
  - eapply AT_go; [exact A|exact P|]. apply exec_range_result; try assumption.
    intros ->. exact (open_gate _ _ _ E).
  - pose proof (gen_304_ok Should x q b) as G. eapply AT_304; eauto.
    + apply (gen304_obeys Should lv); [destruct lv; exact I|exact G].
    + exact (framed_304 Should x q b _ G).
  - eapply AT_412; eauto using err_explained. apply err_framed; [lia|reflexivity|reflexivity].
Qed.

(** A changed IMS verdict reaches the response selection itself.
    With no permission to apply Range, the new path performs the
    underlying request and excludes a 304. *)
Theorem changed_response now x q bnd b :
  admitted now Should x q (VGo false) -> Prec Should x q S1 VNotModified ->
  x_base x b ->
  exec x q bnd b = ONotModified (mkResp 304 (gen_304 (rfields b)) []) /\
  execAt now x q bnd b = OPerform b /\
  ProcessingAt now Should x q (OPerform b) /\
  (forall r, ~ ProcessingAt now Should x q (ONotModified r)).
Proof.
  intros [_ [A P]] O B. pose proof (proj1 (strict_order _ _ _ _) P) as E.
  pose proof (prec_should_eval _ _ _ O) as H.
  pose proof (proj2 (admitb_spec _ _) A) as D.
  unfold exec, execAt. rewrite (proj1 A), D, <- E.
  split; [destruct (hf_eval x q); try contradiction; reflexivity|].
  split; [reflexivity|]. split.
  - eapply AT_go; [exact A|exact P|]. apply RR_perform; [exact B|].
    intros _. left. intros [F _]. discriminate.
  - intros r R. inversion R; subst.
    + match goal with K : PrecAt _ Should _ _ VNotModified |- _ =>
        apply strict_order in K; congruence end.
    + match goal with K : RangeResult _ _ _ _ (ONotModified _) |- _ => inversion K end.
Qed.
