(** RFC 9111. Compositions of the syntax, storage, reuse and exchange
    relations. The ordinary cache path has no extension overrides. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import HFCacheStorage Server HFProxy Bytes Abnf Grammar Spec H1Ser Conditional Range Cache CacheMore
  Origin Client206 HFContext HFReceive HFPartial HFUri HFVia HFSyntax HFFieldPolicyDate
  HFCacheAge HFCacheAgeFresh HFCacheAgeServe HFCacheRangeHeaders HFCacheRange
  HFCacheRangeInvalidation HFCacheValidate HFCacheValidateRequest HFCacheValidateUpdate
  HFCachePolicy HFCachePolicyStore HFCachePolicyUse HFCacheReview HFCachePolicyEx HFCacheAudit.
Import ListNotations String.StringSyntax.

(** Appendix A expands sender syntax. Recipients also accept empty
    elements according to RFC 9110 §5.6.1. *)
Definition abnf_directive w :=
  exists n : bytes, matches Grammar.token n /\ (w = n \/ exists a,
    w = n ++ EQ :: a /\ (matches Grammar.token a \/ matches quoted_string a)).
Theorem directive_equiv w : abnf_directive w <-> element w.
Proof.
  split.
  - intros (n & N & [->|(a & -> & [T|Q])]).
    + exists n,Bare. split; auto.
    + exists n,(Atom a). split; auto.
    + apply quoted_iff in Q as [v D]. exists n,(QuotedArg v). split; eauto.
  - intros (n & [|v|v] & N & A); exists n; split; auto.
    + right. destruct A as [T ->]. exists v; auto.
    + right. destruct A as (a & Q & ->). exists a. split; [reflexivity|].
      right. apply quoted_iff. eauto.
Qed.
Lemma import_ows w : matches OWS w <-> Blank w.
Proof.
  split.
  - apply (alpha_ok_sound is_sp_htab OWS). vm_compute. reflexivity.
  - intros B. apply charclass_star_of. eapply Forall_impl; [|exact B].
    intros b H. destruct b; vm_compute in *; congruence.
Qed.
Inductive commas : list bytes -> bytes -> Prop :=
| EmptyTail : commas [] []
| Comma o p e es w : matches OWS o -> matches OWS p -> abnf_directive e ->
    commas es w -> commas (e::es) (o ++ COMMA :: p ++ e ++ w).
Lemma tail_equiv es w : commas es w <-> More COMMA element es w.
Proof.
  split; induction 1; constructor; auto;
    first [apply import_ows; assumption|apply directive_equiv; assumption].
Qed.
Definition abnf_control items wire :=
  (items = [] /\ wire = []) \/ exists e es w, items = e::es /\ wire = e ++ w /\
    abnf_directive e /\ commas es w.
Theorem expanded_list items wire :
  abnf_control items wire <-> Send COMMA element items wire.
Proof.
  split.
  - intros [[-> ->]|(e & es & w & -> & -> & D & T)]; constructor.
    + apply directive_equiv; auto.
    + apply tail_equiv; auto.
  - intros [|e es w D T]; [left; auto|].
    right. exists e,es,w. apply directive_equiv in D. apply tail_equiv in T. auto.
Qed.
Theorem expanded_received items wire :
  abnf_control items wire -> receive items wire.
Proof. intros H. apply send_recv, expanded_list, H. Qed.

Definition abnf_age := matches (RPlus DIGIT).
Definition abnf_expires now w := exists d, ReadDate now w = Some d.
Theorem import_fields now w :
  (matches field_name w <-> Token w) /\
  (abnf_age w <-> matches content_length w) /\
  (abnf_expires now w <-> ReadDate now w <> None).
Proof.
  split; [reflexivity|]. split; [reflexivity|].
  unfold abnf_expires. destruct (ReadDate now w); split; try congruence; eauto.
  intros [d E]. discriminate.
Qed.

(** A present, recognized directive can invoke only the declared
    change for this exact base, duty and response. *)
Record grant := Grant {
  trigger : directive; original_directive : directive; obligation : duty;
  applicable : stored -> Prop
}.
Definition bounded (ext : extensions) (catalog : list grant) :=
  forall d b k s, modifies ext d b k s ->
  exists g, In g catalog /\ trigger g = d /\ original_directive g = b /\
    obligation g = k /\ applicable g s.
Theorem exception_evidence ext catalog s k P :
  bounded ext catalog -> check ext s k P -> ~ P ->
  exists g, In g catalog /\ obligation g = k /\ applicable g s /\
    active ext s (trigger g) /\ In (original_directive g) (cc (s_resp s)) /\
    d_name (trigger g) <> d_name (original_directive g).
Proof.
  intros B [C|(d & b & A & I & N & M)] F; [contradiction|].
  destruct (B _ _ _ _ M) as (g & G & <- & <- & K & X).
  exists g. auto 8.
Qed.

Definition save_checked catalog impl ext r st pol ignore reason cap q reply ended fs part :=
  bounded ext catalog /\ screened (config r) (s_resp st) pol /\
  store impl ext r st pol ignore reason cap q reply ended (Some (fs,part)).
Theorem saved_restrictions catalog impl ext r st pol ig why cap q reply ended fs part n :
  save_checked catalog impl ext r st pol ig why cap q reply ended fs part ->
  restricted (config r) (s_resp st) n -> field_values n fs = [].
Proof.
  intros [_ [S T]] N. pose proof (no_named_storage _ _ _ n S N).
  inversion T; subst; congruence.
Qed.
Theorem release_required catalog impl ext r st pol ig why cap q reply ended fs part :
  save_checked catalog impl ext r st pol ig why cap q reply ended fs part ->
  ~ release impl (config r) st ig why ->
  exists g, In g catalog /\ obligation g = NoStore /\ applicable g st /\
    active ext st (trigger g) /\ In (original_directive g) (cc (s_resp st)) /\
    d_name (trigger g) <> d_name (original_directive g).
Proof.
  intros [B [_ T]]. apply admitted in T. destruct T as [_ [_ [_ [C _]]]].
  exact (exception_evidence _ _ _ _ _ B C).
Qed.

(** Each merge may bridge an overlap or a small gap, provided even
    the intervening octets are available. The gap budget comes from
    the response's multipart overhead. *)
Inductive cluster (requested : list (nat * nat)) (overhead : nat)
    : nat -> nat -> Prop :=
| Single a z : In (a,z) requested -> a <= z -> cluster requested overhead a z
| Join a b c d : cluster requested overhead a b -> cluster requested overhead c d ->
    a <= c -> b <= d -> (c <= b \/ c - S b < overhead) ->
    cluster requested overhead a d.
Theorem contains_request req limit a z :
  cluster req limit a z -> exists b, In (a,b) req /\ a <= b <= z.
Proof.
  induction 1 as [a z I L|a b c d L [u [I B]] R J A D G].
  - exists z; auto.
  - exists u. split; auto. lia.
Qed.
Definition coalesced ps req limit r :=
  exists out, out <> [] /\ Holds206 r (placements out) /\ subset_bytes out ps /\
    Forall (fun p => exists z, cluster req limit (fst p) z /\
      held_span ps (fst p) z /\ length (snd p) = S z - fst p) (placements out).
Theorem coalesced_coverage ps req limit r decoded a bytes :
  coalesced ps req limit r -> Holds206 r decoded -> In (a,bytes) decoded ->
  exists b z, In (a,b) req /\ held_span ps a b /\ held_span ps a z /\
    length bytes = S z - a /\ cluster req limit a z.
Proof.
  intros (out & _ & H & _ & F) D I. rewrite (holds_one _ _ _ D H) in I.
  destruct (proj1 (Forall_forall _ _) F _ I) as (z & C & V & E).
  cbn in C,V,E. destruct (contains_request _ _ _ _ C) as (b & B & A).
  exists b,z. split; [exact B|]. split; [|auto].
  split; [lia|]. intros i M. apply (proj2 V). lia.
Qed.
Example adjacent : cluster [(0,2);(3,5)] 1 0 5.
Proof.
  eapply Join with (b:=2) (c:=3); try (constructor; [simpl; auto|lia]); lia.
Qed.

(** Bundle a distinct observed transaction for each waiting client. *)
Record exchange := Exchange {
  policy_rules : rules; incoming : request; outgoing_request : request;
  database : list stored; candidates : list stored; matches304 : list stored;
  upstream : resp; confidence : list field -> bool; policies : stored -> field_policy;
  sent_time : nat; arrival : nat; changed : list (stored * stored);
  trusted_clock : bool; validating : list stored; exception : Prop;
  omit : bytes -> bool; observation_at : observation; result_fields : list field
}.
Definition verified e :=
  confirmed (policy_rules e) (incoming e) (outgoing_request e)
    (database e) (candidates e) (matches304 e) (upstream e) (confidence e)
    (policies e) (sent_time e) (arrival e) (changed e) (trusted_clock e)
    (validating e) (exception e) (omit e).
Definition reuse e s :=
  serve (policy_rules e) (incoming e) (outgoing_request e)
    (database e) (candidates e) (matches304 e) (upstream e) (confidence e)
    (policies e) (sent_time e) (arrival e) (changed e) (trusted_clock e)
    (validating e) (exception e) (omit e) (observation_at e) s (result_fields e).
Definition ordinary e s :=
  let obs := observation_at e in
  invalid s = false /\
  all_no_cache (config (policy_rules e)) (s_resp (value s)) (result_fields e) /\
  exists v life, hit (evidence obs) (freshness_policy obs)
    (config (policy_rules e)) (req_fields (incoming e)) (value s)
    (at_time obs) (age_model obs) (wishes obs) v life (result_fields e).
Theorem alternatives e s :
  reuse e s ->
  initial (policy_rules e) (req_target (incoming e)) (req_method (incoming e))
    (req_fields (incoming e)) (value s) /\
  ((verified e s (result_fields e) /\ status (upstream e) = 304 /\
    In (value s) (matches304 e)) \/ ordinary e s).
Proof.
  intros R. split; [eapply must_match; exact R|].
  destruct R as [_ [V|[I [N (v & life & D)]]]].
  - left. split; [exact V|]. destruct V as [_ [_ [[updated [[A M] _]] _]]].
    split; [exact (not_modified _ _ _ _ _ _ _ _ _ _ _ _ _ A)|].
    exact (proj1 (changed_only _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ A M)).
  - right. split; [exact I|]. split; [apply base_only in N; exact N|].
    exists v,life. apply ordinary_hit. exact D.
Qed.

(** If the waiting request forbids forwarding and the cache honors
    that preference, a miss gets 504. Otherwise an unsatisfied request
    is forwarded with its own id and original request. *)
Definition cache_only honor e :=
  honor && Cache.has d_only_if_cached (cc (req_fields (incoming e))).
Definition dispatch honor (jobs : nat -> exchange) s ids (results : nat -> answer)
    (trace : list (nat * request)) :=
  NoDup ids /\ Forall (fun i => let e := jobs i in
    match results i with
    | Cached t out => t = s /\ out = result_fields e /\ reuse e t
    | Generated n => cache_only honor e = true /\ n = 504
    | Forwarded => cache_only honor e = false /\ In (i,incoming e) trace
    end) ids.
Theorem waiting_client honor jobs s ids results trace i :
  dispatch honor jobs s ids results trace -> In i ids -> ~ reuse (jobs i) s ->
  if cache_only honor (jobs i)
  then results i = Generated 504
  else results i = Forwarded /\ In (i,incoming (jobs i)) trace.
Proof.
  intros [_ F] I N. pose proof (proj1 (Forall_forall _ _) F i I) as H.
  cbn beta zeta in H. destruct (results i).
  - destruct H as [-> [_ R]]. contradiction.
  - destruct H as [B ->]. now rewrite B.
  - destruct H as [B T]. rewrite B. auto.
Qed.
Theorem dispatched_valid honor jobs s ids results trace i t out :
  dispatch honor jobs s ids results trace -> In i ids -> results i = Cached t out ->
  t = s /\ out = result_fields (jobs i) /\
  (verified (jobs i) s out \/ ordinary (jobs i) s).
Proof.
  intros [_ F] I E. pose proof (proj1 (Forall_forall _ _) F i I) as H.
  cbn beta zeta in H. rewrite E in H. destruct H as [-> [-> R]].
  destruct (alternatives _ _ R) as [_ [[V _]|O]]; auto.
Qed.

(** Ordinary retained response. Policies see all original directives
    even when outgoing named fields have been removed. A later 304
    might itself introduce no-transform. *)
Definition lifecycle impl e s pol ignore why retained before after :=
  let r := policy_rules e in let st := value s in
  screened (config r) (s_resp st) pol /\
  retained = store_headers pol (s_resp st) /\
  admission impl standard r st retained ignore why /\
  reuse e s /\
  content_policy ToUser false (s_resp st) before after /\
  (verified e s (result_fields e) ->
   content_policy ToUser false (rfields (upstream e)) before after).
Theorem duties impl e s pol ignore why retained before after knows :
  lifecycle impl e s pol ignore why retained before after ->
  let r := policy_rules e in let st := value s in
  (forall d, In d (cc (s_resp st)) -> mem (d_name d) responses = true ->
     In d (local ToUser knows (cc (s_resp st)))) /\
  status_rule impl (config r) st /\
  release impl (config r) st ignore why /\
  limited (config r) (s_resp st) retained /\
  (forall n, restricted (config r) (s_resp st) n -> field_values n retained = []) /\
  (verified e s (result_fields e) \/ ordinary e s) /\
  (Cache.has s_no_transform (cc (s_resp st)) = true -> before = after).
Proof.
  intros [P [-> [A [R [T _]]]]]. cbn zeta.
  destruct A as [_ [_ [S [N [L _]]]]]. apply base_only in S,N,L.
  split; [intros; apply applies_response; assumption|].
  split; [exact S|]. split; [exact N|]. split; [exact L|].
  split; [intros n; now apply no_named_storage|].
  split; [destruct (alternatives _ _ R) as [_ [[V _]|O]]; auto|].
  exact (any_intermediary _ _ _ _ T).
Qed.
Theorem new_no_transform impl e s pol ignore why retained before after :
  lifecycle impl e s pol ignore why retained before after ->
  verified e s (result_fields e) ->
  Cache.has s_no_transform (cc (rfields (upstream e))) = true -> before = after.
Proof. intros [_ [_ [_ [_ [_ T]]]]] V. exact (any_intermediary _ _ _ _ (T V)). Qed.

(** §7. An arbitrary family of representations (e.g. live cache,
    snapshots, retained indexes). [origin_of] resolves stored targets.
    [pick] can select an origin set or all origins. *)
Section Copies.
Context {channel origin : Type}.
Variable origin_of : stored -> origin.
Variable owner : nat.
Variable access : channel -> nat -> stored -> bool.
Variable db : channel -> list stored.
Definition protected := forall ch, locked owner (access ch).
Definition clear (pick : origin -> bool) user ch :=
  erase owner user (fun st => pick (origin_of st)) (db ch).
Theorem user_control pick ch st :
  In st (clear pick owner ch) <-> In st (db ch) /\ pick (origin_of st) = false.
Proof. apply user_purge. Qed.
Theorem clear_all ch : clear (fun _ => true) owner ch = [].
Proof.
  destruct (clear (fun _ => true) owner ch) as [|s rest] eqn:E; [reflexivity|].
  pose proof (user_control (fun _ => true) ch s) as H.
  rewrite E in H. destruct (proj1 H (or_introl eq_refl)); discriminate.
Qed.
Theorem private_after_clear pick user ch :
  protected -> user <> owner ->
  inspect (access ch) user (clear pick owner ch) = [].
Proof. intros L U. eapply other_user_empty; eauto. Qed.
Theorem hidden_after_clear pick ch st :
  pick (origin_of st) = true ->
  forall user, ~In st (inspect (access ch) user (clear pick owner ch)).
Proof.
  intros E user I. apply filter_In in I as [I _].
  apply user_control in I. destruct I. congruence.
Qed.
End Copies.

(** EID 9166 is held. This separate, optional HTTP field extension
    changes how the target key is compared. No change to [standard]. *)
Definition field_key (enabled : bool) name (special : bytes -> bytes -> Prop)
    (ordinary_key : bytes -> bytes -> Prop) st uri :=
  if enabled && negb (is_nil_list (field_values name (s_resp st)))
  then special uri (s_uri st) else ordinary_key uri (s_uri st).
Theorem extension_fallback enabled name special regular st u :
  enabled = false \/ field_values name (s_resp st) = [] ->
  (field_key enabled name special regular st u <-> regular u (s_uri st)).
Proof. unfold field_key. intros [->|E]; [reflexivity|rewrite E; destruct enabled; reflexivity]. Qed.
Example other_field :
  let st := mkSt [x61] s_GET [] 200 [([x78],[x31])] 0 0 in
  cc (s_resp st) = [] /\
  field_key true [x78] (fun u v => lower u = lower v) eq st [x41] /\
  ~ field_key false [x78] (fun u v => lower u = lower v) eq st [x41].
Proof. cbv zeta. split; [reflexivity|]. split; [reflexivity|discriminate]. Qed.

(** Directives on paths without a successful hit. A rejection must
    still respect restrictions on the original response and copies. *)
Definition miss c st ignore why observed prompt before after life age better reason code :=
  let fs := s_resp st in
  storage c (s_status st) (cc_view (cc (s_req st))) (cc_view (cc fs))
    ignore why observed prompt /\
  content_policy ToUser false fs before after /\
  offline_duty c fs life age better reason code.
Theorem blocked_copy c st ignore why observed prompt before after life age better reason code o :
  miss c st ignore why observed prompt before after life age better reason code ->
  enforced (cc_view (cc (s_resp st))) ignore = true ->
  observed o -> HFCacheStorage.origin o = NewResponse ->
  respectful (prompt o) o /\ ~ reused_for_another o.
Proof.
  intros [[_ F] _] E I O. specialize (F _ I). rewrite E in F.
  split; [eapply any_part; [exact F|congruence|apply orb_true_r]|
          eapply response_reuse; eauto].
Qed.
Theorem offline_miss c st ignore why observed prompt before after life age code :
  miss c st ignore why observed prompt before after life age (fun _ => False) False code ->
  k_disconnected c = true -> (duration life <= age)%N ->
  Cache.has d_must_reval (cc (s_resp st)) = true -> code = 504.
Proof. intros [_ [_ D]]. exact (offline_504 _ _ _ _ _ D). Qed.

Theorem unqualified_hit e s :
  reuse e s -> In (mkDir d_no_cache None) (cc (s_resp (value s))) ->
  status (upstream e) = 304 /\ In (value s) (matches304 e).
Proof.
  intros R N. destruct (alternatives _ _ R) as [_ [[_ V]|[_ [A _]]]]; auto.
  destruct (A _ N) as [v [E _]]. discriminate.
Qed.

(** The extension may explicitly permit storage without modifying
    another directive. Such permission contributes only to [basis]. *)
Definition permits_listed (ext : extensions) (permissions : list (directive * (stored -> Prop))) :=
  forall d st, permits ext d st -> exists applies, In (d,applies) permissions /\ applies st.
Theorem extra_basis impl ext c st permissions :
  permits_listed ext permissions -> basis impl ext c st -> ~ basis impl standard c st ->
  exists d applies, active ext st d /\ In (d,applies) permissions /\ applies st.
Proof.
  intros P B N. unfold basis in B,N.
  destruct B as [A|[A|[A|[(d & D & H)|A]]]]; try tauto.
  destruct (P _ _ H) as [T [I X]]. exists d,T. auto.
Qed.

(** Exceptions to named-field removal must modify the exact occurrence
    imposing the restriction. A waiver for one occurrence cannot lift
    a restriction imposed by another occurrence. *)
Definition field_duty c (d : directive) n :=
  (d_name d = d_no_cache \/ (k_shared c = true /\ d_name d = d_private)) /\
  exists v name, d_arg d = Some v /\ In name (list_elems [v]) /\ n = lower name.
Definition field_rule d :=
  if bytes_eqb (d_name d) d_private then Private else Validation.
Definition named_policy ext c st kept :=
  forall d n, In d (cc (s_resp st)) -> field_duty c d n ->
  field_values n kept = [] \/ exists x,
    active ext st x /\ d_name x <> d_name d /\ modifies ext x d (field_rule d) st.
Theorem waiver ext c st kept catalog d n :
  bounded ext catalog -> named_policy ext c st kept ->
  In d (cc (s_resp st)) -> field_duty c d n -> field_values n kept <> [] ->
  exists g, In g catalog /\ applicable g st /\ active ext st (trigger g) /\
    original_directive g = d /\ obligation g = field_rule d.
Proof.
  intros B P I D N. destruct (P d n I D) as [E|(x & A & _ & M)]; [contradiction|].
  destruct (B _ _ _ _ M) as (g & G & <- & O & K & S). exists g. auto.
Qed.
Theorem standard_fields c st kept :
  named_policy standard c st kept ->
  forall d n, In d (cc (s_resp st)) -> field_duty c d n -> field_values n kept = [].
Proof.
  intros P d n I F. destruct (P d n I F) as [E|(x & [_ [_ A]] & _)]; auto.
  discriminate.
Qed.
