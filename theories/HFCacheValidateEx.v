(** Validation paths for a concrete pair of cached responses. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser Conditional Range Cache CacheMore
  HFUri HFContext HFAccept HFVary HFCacheRangeHeaders HFCacheRange HFCacheRangeEx
  HFCacheValidate HFCacheValidateRequest HFCacheValidateUpdate.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.

Definition key := B "http://a/".
Definition host_line : field := (s_host,B "a").
Definition t1 := mkEtag false [x61].
Definition t2 := mkEtag false [x76].
Definition both : bytes := [x22;x76;x22;COMMA;x22;x61;x22].
Definition newer_fields := [(s_etag,[x22;x76;x22]);(s_cache_control,B "public")].
Definition original := mkSt key s_GET [host_line] 200
  [(s_etag,[x22;x76;x22]);(s_content_length,B "2")] 1 2.
Definition previous := mkSt key s_GET [host_line] 200
  [(s_etag,[x22;x61;x22]);(s_content_length,B "1")] 0 1.
Definition held := Held original 2 None.
Definition held_prev := Held previous 1 None.

Definition local_rules :=
  Rules clocked (fun _ => None) (fun _ _ _ => False) eq
    (fun m s => method_ok m s = true) (fun _ => False)
    (fun _ _ => False) (fun _ => True) (fun _ => False).
Definition always_untrusted := fun _ : list field => false.

Definition fresh_request := mkRequest s_GET key (1,1) [host_line] [] [].
Definition query v := mkRequest s_GET key (1,1)
  [(s_if_none_match,v);host_line] [] [].
Definition user := query [x22;x61;x22].
Definition forwarded := query both.
Definition reply := mkResp 304 newer_fields [].
Definition updated := refreshed raw newer_fields original 10 11.
Definition body (s : stored) := if s_req_time s =? 1 then B "ab" else B "x".
Definition complete (s : stored) (b : bytes) :=
  field_values s_content_length (s_resp s) = [dec (length b)].
Definition delivered := mkResp 200 (s_resp updated) (B "ab").

Lemma conditional_only v n :
  ~ In n cond_names ->
  field_values n (req_fields (query v)) = field_values n [host_line].
Proof.
  intros N. cbn [query req_fields]. unfold field_values.
  cbn [filter fst]. destruct (bytes_eqb (lower s_if_none_match) n) eqn:E;
    [|reflexivity]. apply bytes_eqb_eq in E. subst. exfalso.
  apply N. right. left. reflexivity.
Qed.

Lemma merge_request :
  combined_request clocked false user [held;held_prev] [t1] forwarded.
Proof.
  split; [reflexivity|]. split.
  - repeat split; try reflexivity. intros n N.
    unfold forwarded,user. rewrite !conditional_only by exact N. reflexivity.
  - exists [t2;t1]. split; [reflexivity|]. apply (add_one _ _ _ _ _ held).
    + left. reflexivity.
    + split; [reflexivity|discriminate].
    + reflexivity.
Qed.

Example independently_generated :
  generating clocked false (Independent original) [original]
    fresh_request (query [x22;x76;x22]) False.
Proof.
  constructor.
  - split; [reflexivity|]. split; [reflexivity|]. intros n [].
  - repeat split; try reflexivity. intros n N. apply conditional_only. exact N.
  - intros s [<-|[]]. reflexivity.
  - left. exists original,t2. split; [left; reflexivity|]. split; [reflexivity|].
    right. left. exists [t2]. split; [reflexivity|left; reflexivity].
  - intros s t [<-|[]] T. change (Some t2 = Some t) in T. injection T as <-.
    right. left. exists [t2]. split; [reflexivity|left; reflexivity].
  - intros s lm E _ T. injection E as <-. discriminate.
Qed.

Lemma can_update s : In s [original;previous] ->
  initial local_rules key s_GET (req_fields forwarded) s.
Proof.
  intros [<-|[<-|[]]]; split; [reflexivity| |reflexivity|];
    split; [reflexivity| |reflexivity|];
    split; [apply conservative_match; reflexivity| |apply conservative_match; reflexivity|];
    split; [intros H; discriminate|exact I|intros H; discriminate|exact I].
Qed.

Example strong_update :
  validation local_rules key s_GET (req_fields forwarded)
    [original;previous] reply always_untrusted (fun _ => raw) 10 11
    [original;previous] [original] [(original,updated)].
Proof.
  constructor.
  - reflexivity.
  - apply Nat.le_succ_diag_r.
  - constructor; [apply can_update; left; reflexivity|].
    constructor; [apply can_update; right; left; reflexivity|constructor].
  - reflexivity.
  - intros. apply raw_updates.
  - reflexivity.
Qed.

Theorem client_gets_200 :
  union_exchange local_rules false user [held;held_prev] [t1] forwarded
    reply always_untrusted (fun _ => raw) 10 11 [original;previous] [original]
    [(original,updated)] complete body delivered.
Proof.
  split; [exact merge_request|]. split; [exact strong_update|].
  intros t [_ [E _]]. change (Some t2 = Some t) in E. injection E as <-.
  exists original,updated. split; [left; reflexivity|]. split.
  - exists t2. split; reflexivity.
  - split; reflexivity.
Qed.

Example output_checked : status delivered = 200 /\ rbody delivered = B "ab" /\
  field_values s_content_length (rfields delivered) = [B "2"] /\
  field_values s_cache_control (rfields delivered) = [B "public"].
Proof. repeat split; reflexivity. Qed.

Example no_weak_fallback :
  targets clocked always_untrusted newer_fields [previous] [].
Proof. reflexivity. Qed.

Definition another := mkSt key s_GET [host_line] 200
  [(s_etag,[x22;x76;x22])] 3 4.
Example latest_weak :
  targets clocked always_untrusted [(s_etag,[x57;x2f;x22;x76;x22])]
    [original;another] [another].
Proof.
  apply best; [right; left; reflexivity|]. intros s [<-|[<-|[]]];
    change (2 <= 4) || change (4 <= 4); lia.
Qed.

Example all_strong :
  targets clocked always_untrusted newer_fields [original;another] [original;another].
Proof. reflexivity. Qed.

Definition blank := mkSt key s_GET [] 200 [] 1 2.
Example sole_unvalidated :
  targets clocked always_untrusted [] [blank] [blank] /\
  targets clocked always_untrusted [] [blank;blank] [].
Proof. split; reflexivity. Qed.

Definition partial := Held (mkSt key s_GET [] 206 first_fields 0 1)
  2 (Some [mkPiece 0 [x61]]).
Definition range_query v :=
  mkRequest s_GET key (1,1) [(s_range,v)] [] [].

Example covered_addition :
  union clocked false (range_query (B "bytes=0-0")) [partial] [t1] [t2;t1].
Proof.
  apply (add_one _ _ _ _ _ partial); [left; reflexivity| |reflexivity].
  split; [reflexivity|]. exists [(0,0)]. split; [reflexivity|]. split; [discriminate|].
  constructor; [apply span_single; reflexivity|constructor].
Qed.

Example gap_exclusion :
  ~ eligible_tag clocked false (range_query (B "bytes=0-1")) partial.
Proof.
  intros [_ (rs & R & _ & F)]. change (RPartial [(0,1)] = RPartial rs) in R.
  injection R as <-. inversion F as [|x xs H _]; subst. apply span_single in H.
  discriminate.
Qed.

Definition auth_st fs := mkSt key s_GET [(s_authorization,B "credentials")] 200 fs 0 1.
Definition shared_cfg := mkCfg true true false false 2026 0 true true true None.
Example authorization_public :
  authorized shared_cfg (fun _ => False) (fun _ n => n = d_public)
    (auth_st [(s_cache_control,B "public")]).
Proof.
  intros _ _. exists d_public. split; [split; [reflexivity|right; left; reflexivity]|reflexivity].
Qed.

Example authorization_denied :
  ~ authorized shared_cfg (fun _ => False) (fun _ _ => True) (auth_st []).
Proof. intros A. destruct (A eq_refl ltac:(discriminate)) as [n [[H _] _]]. discriminate. Qed.

Example head_changed :
  head_effect (fun _ a b => a = b) [(s_content_length,B "3")]
    original raw 12 13 False Stale.
Proof.
  split; [|intros s H; discriminate].
  right. left. split; [|left; reflexivity].
  intros M. destruct (M s_content_length (or_intror (or_intror (or_introl eq_refl)))) as [E|[_ E]];
    discriminate.
Qed.

Example failure_options :
  let r := mkResp 503 [] [] in
  outcome (fun _ => False) (fun s => s = original) (fun _ => True) r (RelayError r) /\
  outcome (fun _ => False) (fun s => s = original) (fun _ => True) r Retry /\
  outcome (fun _ => False) (fun s => s = original) (fun _ => True) r (UsePrevious original).
Proof. intros. apply server_failure; [lia || (cbn; lia)|reflexivity]. Qed.

Example empty_not_absent :
  let item := mkSt key s_GET [] 200 [(s_vary,B "X-Choice")] 0 1 in
  ~ variant (fun _ => None) (fun _ _ _ => True) [(B "X-Choice",[])] item.
Proof.
  intros item V. pose proof (absence _ _ _ _ (B "x-choice") V (or_introl eq_refl)) as E.
  destruct E as [_ H]. specialize (H eq_refl). discriminate.
Qed.

Example list_tag_precedes_date :
  decision clocked false original true s_GET
    [(s_if_none_match,[x22;x76;x22]);(s_if_modified_since,B "invalid")] = PNotModified.
Proof. reflexivity. Qed.

Example origin_only_ignored :
  decision clocked false original true s_GET
    [(s_if_match,[x22;x61;x22])] = PProceed false.
Proof. reflexivity. Qed.

Example weak_on_range :
  decision clocked false original true s_GET
    [(s_range,B "bytes=0-0");(s_if_range,[x57;x2f;x22;x76;x22])] = PProceed false.
Proof. reflexivity. Qed.

Example ineligible_not_evaluated :
  ~ evaluation local_rules key s_GET [] [original] false True False
      (Some (original,true,PProceed false)).
Proof. intros [_ [[_ F] _]]. exact F. Qed.
