(** RFC 9111 §§2-7. Witnesses and optional application/privacy policies. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec Conditional Cache Origin
  HFContext HFUri HFMethod HFCacheRangeHeaders HFCacheRange HFCacheRangeInvalidation
  HFCacheRangeEx HFCacheAge HFCacheAgeFresh HFCacheAgeServe HFCacheAgeEx
  HFCacheValidate HFCachePolicy HFCachePolicyStore HFCachePolicyUse HFCachePolicyWire.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.

Definition client := Implementation (fun _ => None)
  (fun m => get_or_head m = true \/ m = s_POST_h)
  (fun status => 200 <= status < 600) (fun _ => False) eq true.
Definition cfg := mkCfg true true false false 2026 0 true true true None.
Definition test_rules c := Rules c (fun _ => None) (fun _ _ _ => False) eq
  (fun m s => method_ok m s = true \/ (s_req_method s = s_POST_h /\ get_or_head m = true))
  (fun _ => False) (fun _ key => key = d_public) (fun _ => True) (fun _ => True).
Definition uri := B "http://a/".
Definition for_user := mkSt uri s_GET [] 302 [(s_cache_control,B "private")] 0 1.
Definition cacheable := mkSt uri s_GET [(s_authorization,B "Basic dTpw")] 302
  [(s_cache_control,B "public")] 0 1.
Definition token := B "set-cookie".
Definition cookie : field := (token,B "k=v").
Definition with_cookie := mkSt uri s_GET [] 404 [cookie] 0 1.
Definition subset := mkSt uri s_GET [] 200
  [(s_cache_control,B "private=" ++ [x22] ++ B "Set-Cookie" ++ [x22]);cookie] 0 1.
Definition special := HFCacheRangeHeaders.Policy true (fun n => n = token)
  (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)
  (fun _ => False) (fun _ => False) (bytes_eqb token) (fun _ => false).

Lemma get_ok c st : s_req_method st = s_GET -> method_rule client c st.
Proof. intros E. unfold method_rule,post_rule. rewrite E. split; [reflexivity|].
  split; [left; reflexivity|discriminate]. Qed.
Lemma ordinary_release c st :
  Cache.has d_no_store (cc (s_resp st)) = false ->
  Cache.has d_no_store (cc (s_req st)) = false -> release client c st false False.
Proof.
  intros R Q. unfold release, HFCacheStorage.disposition, HFCacheStorage.enforced.
  cbn [v_no_store cc_view]. rewrite R. intuition discriminate.
Qed.
Lemma local_headers fs kept : limited local_cache fs kept.
Proof. discriminate. Qed.
Lemma private_grants st : grant_policy standard (test_rules local_cache) st.
Proof. split; [intros n F; contradiction|discriminate]. Qed.
Lemma no_credentials st : field_values s_authorization (s_req st) = [] ->
  grant_policy standard (test_rules cfg) st.
Proof. intros E. split; [intros n F; contradiction|intros _ H; contradiction]. Qed.

Example private_location :
  admission client standard (test_rules local_cache) for_user (s_resp for_user) false False /\
  forall kept, ~ admission client standard (test_rules cfg) for_user kept false False.
Proof.
  split.
  - unfold admission. rewrite !base_only.
    split; [apply get_ok; reflexivity|]. split; [cbn [s_status for_user]; lia|].
    split; [split; [intros [E|[E|E]]; discriminate|discriminate]|].
    split; [apply ordinary_release; reflexivity|]. split; [apply local_headers|].
    split; [apply private_grants|apply private_basis; reflexivity].
  - intros kept [_ [_ [_ [_ [P _]]]]]. apply base_only in P.
    exact (no_shared cfg (s_resp for_user) kept eq_refl (or_introl eq_refl) P).
Qed.

Example public_auth :
  admission client standard (test_rules cfg) cacheable (s_resp cacheable) false False.
Proof.
  unfold admission. rewrite !base_only.
  split; [apply get_ok; reflexivity|]. split; [cbn [s_status subset cacheable with_cookie]; lia|].
  split; [split; [intros [E|[E|E]]; discriminate|discriminate]|].
  split; [apply ordinary_release; reflexivity|].
  split; [intros _ a [H|F]; [discriminate|contradiction]|].
  split; [|apply public_basis; reflexivity]. split; [intros n F; contradiction|].
  intros _ _. exists d_public. split; [split; [reflexivity|right; left; reflexivity]|reflexivity].
Qed.

Example cookie_survives :
  admission client standard (test_rules cfg) with_cookie [cookie] false False /\
  storage_ok raw [cookie] /\ store_headers raw [cookie] = [cookie].
Proof.
  split; [|split; [apply raw_keeps|reflexivity]].
  unfold admission. rewrite !base_only.
  split; [apply get_ok; reflexivity|]. split; [cbn [s_status subset cacheable with_cookie]; lia|].
  split; [split; [intros [E|[E|E]]; discriminate|discriminate]|].
  split; [apply ordinary_release; reflexivity|].
  split; [intros _ a F; contradiction|]. split; [apply no_credentials; reflexivity|].
  right. right. right. right. left. cbn [heur_status In with_cookie s_status]. tauto.
Qed.

Example drop_private :
  storage_ok special (s_resp subset) /\
  admission client standard (test_rules cfg) subset (store_headers special (s_resp subset)) false False /\
  field_values token (store_headers special (s_resp subset)) = [].
Proof.
  split.
  - intros n _. split.
    + intros [H|[_ H]]; [change (n = token) in H; subst; reflexivity|discriminate].
    + intros H. change (bytes_eqb token n = true) in H. apply bytes_eqb_eq in H.
      left. left. symmetry. assumption.
  - split; [|reflexivity]. unfold admission. rewrite !base_only.
    split; [apply get_ok; reflexivity|]. split; [cbn [s_status subset cacheable with_cookie]; lia|].
    split; [split; [intros [E|[E|E]]; discriminate|discriminate]|].
    split; [apply ordinary_release; reflexivity|]. split.
    + intros _ a H. change (mkDir d_private (Some (B "Set-Cookie")) = mkDir d_private a \/ False) in H.
      destruct H as [H|F]; [|contradiction]. injection H as <-. exists (B "Set-Cookie").
      split; [reflexivity|]. split; [discriminate|]. split; [reflexivity|].
      intros n [<-|F]; [reflexivity|contradiction].
    + split; [apply no_credentials; reflexivity|].
      right. right. right. right. left. left. reflexivity.
Qed.

Example advisory_timeout :
  let q := [(s_cache_control,B "only-if-cached")] in
  only_cached true q (fun _ _ => False) False (Generated 504) /\
  ~ only_cached true q (fun _ _ => False) False Forwarded /\
  only_cached false q (fun _ _ => False) False Forwarded.
Proof.
  cbv zeta. split; [intros _ _; left; reflexivity|]. split; [|apply advisory].
  intros H. destruct (H eq_refl eq_refl); contradiction.
Qed.

Example direct_reuse :
  permission_to_use standard (test_rules local_cache) uri s_GET [] (fun _ _ => False)
    (Observed no_extra local_policy 14%N Corrected ignore_preferences)
    (Slot root_uri object false) (emit 15 directives).
Proof.
  split.
  - unfold key_matches. rewrite !base_only.
    split; [reflexivity|]. split; [split; [left; reflexivity|intros _; left; reflexivity]|].
    split; [split; [intros H; contradiction|intros n I; contradiction]|].
    split; [apply private_grants|exact I].
  - right. split; [reflexivity|]. split.
    + left. intros arg [E|F]; [discriminate|contradiction].
    + exists 6%N,(Given 21%N).
    apply ordinary_hit. exact no_validation_hit.
Qed.

(** Application redisplay after HTTP retrieval is outside the reuse gate.
    A history mechanism can also elect to apply HTTP rules. *)
Inductive purpose := HttpRequest | History.
Definition replay purpose_ (honor : bool) (http : Prop) :=
  purpose_ = HttpRequest \/ honor = true -> http.
Example expired_history : replay History false False /\ ~ replay HttpRequest false False.
Proof. unfold replay. intuition discriminate. Qed.

(** Optional controls. A purge covers every variant from the chosen
    origin, including already stale responses. *)
Definition purge (belongs : stored -> bool) := filter (fun st => negb (belongs st)).
Theorem purged belongs db st :
  In st (purge belongs db) -> belongs st = false.
Proof. unfold purge. rewrite filter_In. intros [_ N]. now apply negb_true_iff. Qed.
Definition partition (enabled : bool) (stored_site current_site : bytes) :=
  enabled = true -> stored_site = current_site.
Theorem double_key a b : a <> b -> ~ partition true a b.
Proof. intros N P. apply N. auto. Qed.
Definition trusted_write (issued : stored -> Prop) (before after : list stored) :=
  forall st, In st after -> In st before \/ issued st.
Theorem no_insertion issued before after st :
  trusted_write issued before after -> ~ issued st -> ~ In st before -> ~ In st after.
Proof. unfold trusted_write. firstorder. Qed.
Example deprecated_fields :
  cc [(B "Pragma",B "no-cache");(B "Warning",B "110 cache stale")] = [].
Proof. reflexivity. Qed.
