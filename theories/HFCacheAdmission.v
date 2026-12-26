(** RFC 9110 §13.2.1 and RFC 9111 §4.3.2. A local reply from
    one selected entry. Forwarding and misses have separate paths. *)
From Stdlib Require Import List Bool Arith.
From FvHttp Require Import Bytes Grammar Spec Conditional Cache CacheMore
  HFContext HFConditional HFProcessing HFMethod HFCacheValidate HFCacheValidateRequest.
Import ListNotations.

(** None means ignore the preconditions. The Lax alternative may omit
    steps 3 and 4 but never turns a failed If-Range into a range grant. *)
Definition local_result x q c trusted s fallback (skip : bool) :=
  if admitb x q then
    Some (if skip then
      step5 (req_method q) (cache_rep c trusted s fallback)
            (received_conditions c (req_fields q))
    else decision c trusted s fallback (req_method q) (req_fields q))
  else None.

Record local_hit lv x q r db rank known why s trusted fallback skip
    (date_reason skip_reason : Prop) answer : Prop := LocalHit {
  hit_role : x_role x = RCacheHit;
  hit_target : x_uri x = req_target q;
  hit_selected : select r (x_uri x) (req_method q) (req_fields q) db rank known why s;
  hit_status : x_pre x = s_status s;
  hit_year : x_year x = k_year (config r);
  hit_rep : x_rep x = cache_rep (config r) trusted s fallback;
  hit_skip : skip = true -> Admit x q -> lv = Lax /\ skip_reason;
  hit_date : Admit x q -> skip = false -> stored_lm (config r) s = None ->
    fallback = true \/ (lv <> Should /\ date_reason);
  hit_answer : answer = local_result x q (config r) trusted s fallback skip
}.

Section Consequences.
Variables (lv : level) (x : ctx) (q : request) (r : HFCacheValidate.rules)
  (db : list stored) (rank : option (stored -> nat)) (known : (stored -> nat) -> Prop)
  (why : Prop) (s : stored) (trusted fallback skip : bool)
  (date_reason skip_reason : Prop) (answer : option pre).
Hypothesis H : local_hit lv x q r db rank known why s trusted fallback skip date_reason skip_reason answer.

Theorem ignored_iff : answer = None <-> ~ Admit x q.
Proof.
  destruct H as [_ _ _ _ _ _ _ _ ->]. unfold local_result.
  rewrite <- admitb_spec. destruct (admitb x q); intuition discriminate.
Qed.

Theorem cached_error : is_2xx (s_status s) = false -> s_status s <> 412 -> answer = None.
Proof.
  intros B N. apply ignored_iff. intros [_ [P _]].
  destruct H as [_ _ _ E _ _ _ _ _]. unfold pre_ok in P.
  rewrite E,B,(proj2 (Nat.eqb_neq _ _) N) in P. discriminate.
Qed.

Theorem no_selection : selects x (req_method q) = false -> answer = None.
Proof. intros N. apply ignored_iff. intros [_ [_ A]]. congruence. Qed.

Theorem strict_decision : lv <> Lax -> Admit x q ->
  answer = Some (decision (config r) trusted s fallback (req_method q) (req_fields q)) /\
  evaluation r (x_uri x) (req_method q) (req_fields q) db trusted False date_reason
    (Some (s,fallback,decision (config r) trusted s fallback (req_method q) (req_fields q))).
Proof.
  intros L A. destruct H as [_ _ [I [U _]] _ _ _ S D ->].
  destruct skip; [exact (False_rect _ (L (proj1 (S eq_refl A))))|].
  unfold local_result. rewrite (proj2 (admitb_spec _ _) A).
  split; [reflexivity|]. split; [exact I|]. split; [exact U|].
  split; [intros M; specialize (D A eq_refl M); tauto|reflexivity].
Qed.

Theorem recommended_date : lv = Should -> Admit x q ->
  stored_lm (config r) s = None -> fallback = true.
Proof.
  intros -> A M. destruct H as [_ _ _ _ _ _ S D _].
  destruct skip; [specialize (S eq_refl A); intuition discriminate|].
  specialize (D A eq_refl M). tauto.
Qed.
End Consequences.

(** The old decision by itself does not know the response status. *)
Example wildcard_redirect c trusted u :
  decision c trusted (mkSt u s_GET [] 301 [] 0 1) true s_GET
    [(s_if_none_match,[x2a])] = PNotModified.
Proof. reflexivity. Qed.

(** The registry also matters when recognizing a previously applied
    change at the origin. Unknown extensions need independent evidence
    of their requested change, not just a default classification. *)
Definition registered_processing reg lv x q o :=
  Processing lv x q o /\
  forall response, o = OAlready response ->
    c_safe (classify reg (req_method q)) = false /\
    (is_standard_method (req_method q) = true \/ exists p, reg (req_method q) = Some p).

Theorem safe_no_exception reg lv x q response :
  c_safe (classify reg (req_method q)) = true ->
  ~ registered_processing reg lv x q (OAlready response).
Proof. intros E [_ H]. destruct (H response eq_refl) as [F _]. congruence. Qed.

Theorem standard_unchanged reg lv x q o :
  is_standard_method (req_method q) = true ->
  (registered_processing reg lv x q o <-> Processing lv x q o).
Proof.
  intros M. split; [intros [P _]; exact P|]. intros P. split; [exact P|].
  intros response ->. split; [|auto]. unfold classify. rewrite M.
  change (negb (state_changing (req_method q)) = false).
  inversion P; subst. match goal with E : state_changing _ = true |- _ => now rewrite E end.
Qed.

(** A singleton snapshot whose entry is usable now. Both branches
    are inhabited, with no deviation from a SHOULD. *)
Definition sample_rules c :=
  Rules c (fun _ => None) (fun _ _ _ => False) eq
    (fun m st => method_ok m st = true) (fun _ => False)
    (fun _ _ => False) (fun _ => True) (fun _ => True).
Definition sample_entry u code := mkSt u s_GET [] code [] 0 1.
Definition sample_ctx c u code :=
  mkCtx RCacheHit (k_year c) (cache_rep c false (sample_entry u code) true)
    (fun _ => false) code (fun b => b = mkResp code [] []) [] false (k_range c)
    true (fun _ _ => UUnknown) (fun _ => false) 0 u [].
Definition sample_query u := mkRequest s_GET u (1,1) [(s_if_none_match,[x2a])] [] [].
Definition sample c u code answer :=
  local_hit Should (sample_ctx c u code) (sample_query u) (sample_rules c)
    [sample_entry u code] None (fun _ => False) False (sample_entry u code)
    false true false False False answer.

Lemma sample_result c u code :
  sample c u code (local_result (sample_ctx c u code) (sample_query u) c false
    (sample_entry u code) true false).
Proof.
  constructor; try reflexivity; try (intros; discriminate); try (intros; left; reflexivity).
  unfold select. split; [now left|]. split.
  - unfold usable,initial,variant,HFVary.Matches,HFVary.Agree,authorized.
    repeat split; try reflexivity; try exact I.
    + intros [].
    + match goal with H : In _ _ |- _ => destruct H end.
    + match goal with H : In _ _ |- _ => destruct H end.
    + intros _ N. exfalso. apply N. reflexivity.
  - split; [intros f E; discriminate|]. split.
    + left. intros _ [s [[E|[]] [_ [N _]]]]. subst s. exfalso. apply N. reflexivity.
    + intros s [E|[]] _. subst s. right. right. split; reflexivity.
Qed.

Example local_pair c u : sample c u 301 None /\ sample c u 200 (Some PNotModified).
Proof. split; [exact (sample_result c u 301)|exact (sample_result c u 200)]. Qed.
