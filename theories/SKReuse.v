(** * SK-Q7-E3-A (file SKReuse): when a stored response may be used again

    The rules of RFC 9111 for one cache, on what its own client has seen.
    Nothing here speaks of the source of an octet, of a use of one, or of a
    verdict of SD: that is put next to it in [SKReuseSD].

    An exchange is a request with the response that the client read as the
    answer to it ([Saw x ex]; [x] is its name).  The request may be one of
    the client or one that a server promised.

    - [entry]: a stored response, with the exchange that it came of
      ([e_from]) and those that have validated it since ([e_checks]);
    - [Confirms b st y st']: the exchange [y], made for [b] with conditions
      added, was answered 304, and by RFC 9111 §4.3.4 this updates [st] to
      [st'];
    - [Kept]: how an entry comes to be: RFC 9111 §3 lets the exchange be
      stored; a 304 updates it; it is marked invalid;
    - [Permit b e obs out]: RFC 9111 §4 lets [e] answer [b] with the fields
      [out].  The validation it may rest on is [Grounds]: a 304 as above, or
      that the response was pushed and still counts as validated ([Window],
      RFC 9113 §8.4, RFC 9114 §4.6);
    - [AuthorizedReuse]: and no newer one may.

    What follows:
    - [kept_from]: the content is that of the first exchange, whatever 304
      came later; [kept_checks]: each of these was for the same resource;
    - [permit_key], [permit_why]: target, method, Vary and Authorization
      fit, and it was validated or may be used as it is;
    - [still_current]: if the origin says the truth in the two exchanges
      ([Truthful]), a strong entity tag in the 304 makes the stored content
      the current one.  This needs the 304 to be the origin's answer to this
      very request; [SKReuseSD] is where that comes from.  [Current] is given,
      speaks of a request and has no time: of the request that was validated,
      not of a later moment at which the content is used.

    [Confirms] asks that some cache, with some candidates, makes the 304
    update [st].  That it is the cache as it was then is not shown, nor that
    it is the [db] of [AuthorizedReuse].

    The rules are those of HF ([HFCachePolicyUse.permission_to_use],
    [HFCachePolicyStore.store], [HFCacheValidateUpdate.validation]).  Partial
    responses are not here.  No axiom. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec Conditional Cache CacheMore HFContext HFCacheRangeHeaders HFCacheRangeInvalidation HFCacheValidate HFCacheValidateRequest HFCacheValidateUpdate HFCachePolicyStore HFCachePolicyUse HFCacheReview.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Record exch := Exch { x_ask : request; x_ans : resp; x_sent : nat; x_got : nat }.
Definition record_of (ex : exch) : stored :=
  mkSt (req_target (x_ask ex)) (req_method (x_ask ex)) (req_fields (x_ask ex)) (status (x_ans ex)) (rfields (x_ans ex)) (x_sent ex) (x_got ex).

Section Cache.
Context {X : Type}.
Variable Saw : X -> exch -> Prop.
(** A pushed response that still counts as validated. *)
Variable Window : X -> Prop.
Variable rl : rules.
(** Whether the client takes the dates of a message for a strong validator. *)
Variable sure : list field -> bool.

Record entry := Entry { e_st : stored; e_body : bytes; e_from : X; e_checks : list X; e_off : bool }.

Definition Confirms (b : request) (st : stored) (y : X) (ey : exch) (st' : stored) : Prop :=
  Saw y ey /\ conditions_only b (x_ask ey) /\ s_resp_time st <= x_sent ey /\
  exists db pol pool hits changes sl, value sl = st /\
    success304 rl (req_target (x_ask ey)) (req_method (x_ask ey)) (req_fields (x_ask ey)) db (x_ans ey) sure pol (x_sent ey) (x_got ey) pool hits changes sl st'.

Inductive Kept : entry -> Prop :=
| K_store x ex impl policy ignore reason cap fs : Saw x ex ->
    store impl standard rl (record_of ex) policy ignore reason cap (x_ask ex) (x_ans ex) true (Some (fs, None)) ->
    Kept (Entry (record_of ex) (rbody (x_ans ex)) x [] false)
| K_check e b y ey st' impl policy i why j why' fs : Kept e -> Confirms b (e_st e) y ey st' ->
    persist304 impl rl (x_ans ey) st' policy i why j why' fs ->
    Kept (Entry st' (e_body e) (e_from e) (y :: e_checks e) false)
| K_off e : Kept e -> Kept (Entry (e_st e) (e_body e) (e_from e) (e_checks e) true).

Inductive Grounds (b : request) (e : entry) : list field -> Prop :=
| By_304 y ey st' : Confirms b (e_st e) y ey st' -> Grounds b e (s_resp st')
| By_push : Window (e_from e) -> e_checks e = [] -> Grounds b e (s_resp (e_st e)).
Definition Permit (b : request) (e : entry) (obs : observation) (out : list field) : Prop := exists id,
  permission_to_use standard rl (req_target b) (req_method b) (req_fields b) (fun _ => Grounds b e) obs (Slot id (e_st e) (e_off e)) out.
Definition AuthorizedReuse (db : list entry) (b : request) (e : entry) (obs : observation) (out : list field) : Prop :=
  Forall Kept db /\ In e db /\ Permit b e obs out /\
  forall e' out', In e' db -> Permit b e' obs out' -> date_value (config rl) (e_st e') <= date_value (config rl) (e_st e).

(** ** Where an entry is from *)
Lemma confirms_same b st y ey st' : Confirms b st y ey st' -> s_uri st' = s_uri st /\ s_req_method st' = s_req_method st /\ s_req st' = s_req st /\ s_status st' = s_status st /\
  status (x_ans ey) = 304 /\ initial rl (req_target (x_ask ey)) (req_method (x_ask ey)) (req_fields (x_ask ey)) st.
Proof.
  intros (_ & _ & _ & db & pol & pool & hits & changes & sl & <- & U). pose proof (real_update _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U) as (S & _ & I & _). destruct U as [V U].
  pose proof (changes_exact _ _ _ _ _ _ _ _ _ _ _ _ _ V) as E. rewrite E in U. apply in_map_iff in U as (x & Q & _). injection Q as Q1 Q2. rewrite <- Q2, Q1. auto 8.
Qed.
Theorem kept_from e : Kept e -> exists ex, Saw (e_from e) ex /\ e_body e = rbody (x_ans ex) /\ s_uri (e_st e) = req_target (x_ask ex) /\ s_req_method (e_st e) = req_method (x_ask ex) /\
  s_req (e_st e) = req_fields (x_ask ex) /\ s_status (e_st e) = status (x_ans ex).
Proof.
  induction 1 as [x ex impl pol ig why cap fs S A|e b y ey st' impl pol i why j why' fs K (ex & S & B & U & M & Q & T) C P|e K IH]; [exists ex; cbn; auto 8| |exact IH].
  destruct (confirms_same _ _ _ _ _ C) as (E1 & E2 & E3 & E4 & _). exists ex. cbn. rewrite E1, E2, E3, E4. auto 8.
Qed.
Theorem kept_checks e : Kept e -> forall y, In y (e_checks e) -> exists ey, Saw y ey /\ status (x_ans ey) = 304 /\ same_target rl (req_target (x_ask ey)) (s_uri (e_st e)).
Proof.
  induction 1 as [x ex impl pol ig why cap fs S A|e b y ey st' impl pol i why j why' fs K IH C P|e K IH]; intros z I; cbn in *; [destruct I| |exact (IH _ I)].
  destruct (confirms_same _ _ _ _ _ C) as (E1 & _ & _ & _ & S & (T & _)). rewrite E1. destruct I as [<-|I]; [|exact (IH _ I)]. exists ey. split; [exact (proj1 C)|auto].
Qed.
Theorem permit_key b e obs out : Permit b e obs out -> initial rl (req_target b) (req_method b) (req_fields b) (e_st e).
Proof. intros (id & P). exact (must_match _ _ _ _ _ _ _ _ P). Qed.
(** Validated by a 304, pushed and still valid, or used as it is: then it
    was not marked invalid, and is fresh or may be used stale. *)
Theorem permit_why b e obs out : Permit b e obs out ->
  (exists y ey st', Confirms b (e_st e) y ey st' /\ out = s_resp st') \/ (Window (e_from e) /\ e_checks e = [] /\ out = s_resp (e_st e)) \/
  (e_off e = false /\ exists v life, direct standard (evidence obs) (freshness_policy obs) (config rl) (req_fields b) (e_st e) (at_time obs) (age_model obs) (wishes obs) v life out).
Proof.
  intros (id & _ & [G|(I & _ & v & life & D)]); [destruct G as [y ey st' C|W E]; [left; eauto 6|right; left; auto]|right; right]. split; [exact I|eauto].
Qed.

(** ** Is it still the resource's own content *)
(** What is so at the origin: a representation of the resource had this tag
    and this content; this is what it would select for the request now. *)
Variable Tagged : bytes -> etag -> bytes -> Prop.
Variable Current : request -> bytes -> Prop.
(** RFC 9110 §8.8.1, §8.8.3, §15.4.5: what the origin says by a 200 and by a
    304 with an entity tag. *)
Definition Truthful (ex : exch) : Prop := forall t, resp_etag (rfields (x_ans ex)) = Some t ->
  (status (x_ans ex) = 200 -> Tagged (req_target (x_ask ex)) t (rbody (x_ans ex))) /\
  (status (x_ans ex) = 304 -> exists c, Tagged (req_target (x_ask ex)) t c /\ Current (x_ask ex) c).
Definition Strong_tags : Prop := forall u t c c', weak t = false -> Tagged u t c -> Tagged u t c' -> c = c'.

Lemma strong_same a b : strong_cmp a b = true -> a = b /\ weak a = false.
Proof.
  unfold strong_cmp. rewrite !andb_true_iff, !negb_true_iff, bytes_eqb_eq. destruct a as [w x], b as [w' x']. cbn. intros [[-> ->] ->]. auto.
Qed.
Lemma tag_of_same fs fs' : field_values s_etag fs = field_values s_etag fs' -> resp_etag fs = resp_etag fs'.
Proof. unfold resp_etag. now intros ->. Qed.
Hypothesis No_dates : forall fs, sure fs = false.
(** With a strong tag in the 304 only an entry with this tag is updated. *)
Lemma confirmed_hit b st y ey st' t : Confirms b st y ey st' -> resp_etag (rfields (x_ans ey)) = Some t -> weak t = false -> resp_etag (s_resp st) = Some t.
Proof.
  intros (_ & _ & _ & db & pol & pool & hits & changes & sl & <- & V & I) T W. destruct (changed_only _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V I) as (H & _).
  pose proof (use_validators _ _ _ _ _ _ _ _ _ _ _ _ _ V) as Tg. assert (Hs : has_strong (config rl) sure (rfields (x_ans ey)) = true) by (unfold has_strong; rewrite T, W; reflexivity).
  apply (strong_exactly _ _ _ _ _ _ Tg Hs) in H as [_ M]. unfold strong_match, strong_time in M. rewrite No_dates in M. unfold tags_match in M. rewrite T in M. destruct (resp_etag (s_resp (value sl))) as [u|] eqn:U.
  - apply orb_true_iff in M as [M|M]; [apply strong_same in M as [-> _]; reflexivity|]. destruct (cache_date_field _ _ _) as [?|], (cache_date_field _ _ _) as [?|]; discriminate M.
  - cbn [orb] in M. destruct (cache_date_field _ _ _) as [?|], (cache_date_field _ _ _) as [?|]; discriminate M.
Qed.
(** So no strong tag comes to an entry from outside. *)
Lemma confirmed_tag b st y ey st' t : Confirms b st y ey st' -> resp_etag (s_resp st') = Some t -> weak t = false -> resp_etag (s_resp st) = Some t.
Proof.
  intros C T W. pose proof C as (_ & _ & _ & db & pol & pool & hits & changes & sl & E & V & I). destruct (changed_only _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V I) as (_ & R & _). rewrite E in R. rewrite R in T.
  destruct (skipped (pol st) s_etag) eqn:K; [rewrite <- T; apply tag_of_same; symmetry; apply retained; now left|].
  destruct (field_values s_etag (rfields (x_ans ey))) as [|v l] eqn:F; [rewrite <- T; apply tag_of_same; symmetry; apply retained; now right|].
  refine (confirmed_hit _ _ _ _ _ _ C _ W). rewrite <- T. apply tag_of_same. symmetry. apply replaced; [exact K|congruence].
Qed.
Theorem kept_tag e : Kept e -> s_status (e_st e) = 200 -> (forall ex, Saw (e_from e) ex -> Truthful ex) ->
  forall t, resp_etag (s_resp (e_st e)) = Some t -> weak t = false -> Tagged (s_uri (e_st e)) t (e_body e).
Proof.
  induction 1 as [x ex impl pol ig why cap fs S A|e b y ey st' impl pol i why j why' fs K IH C P|e K IH]; intros St Tr t T W; cbn in *.
  - exact (proj1 (Tr _ S _ T) St).
  - destruct (confirms_same _ _ _ _ _ C) as (E1 & _ & _ & E4 & _). rewrite E1. apply IH; [congruence|exact Tr|exact (confirmed_tag _ _ _ _ _ _ C T W)|exact W].
  - exact (IH St Tr t T W).
Qed.
Theorem still_current b e y ey st' t : (forall u v, same_target rl u v -> u = v) -> Strong_tags -> Kept e -> s_status (e_st e) = 200 ->
  Confirms b (e_st e) y ey st' -> resp_etag (rfields (x_ans ey)) = Some t -> weak t = false ->
  (forall ex, Saw (e_from e) ex -> Truthful ex) -> Truthful ey -> Current (x_ask ey) (e_body e).
Proof.
  intros Su So K St C T W Ta Ty. destruct (confirms_same _ _ _ _ _ C) as (_ & _ & _ & _ & S & (U & _)). apply Su in U. destruct (proj2 (Ty _ T) S) as (c & Tc & Cu).
  pose proof (kept_tag _ K St Ta _ (confirmed_hit _ _ _ _ _ _ C T W) W) as Te. rewrite <- U in Te. now rewrite (So _ _ _ _ W Te Tc).
Qed.
End Cache.
