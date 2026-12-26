(** RFC 9111 §§3.5, 4 and 4.1. Candidate selection is kept separate
    from freshness and from the narrower exception for 304 updates. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Conditional Cache CacheMore
  HFContext HFField HFAccept HFVary HFCacheRange.
Import ListNotations.

(** Even a field-specific normalization may not equate an absent field
    and an empty value. [sem] describes only transformations known to
    preserve meaning according to the nominated field's specification. *)
Definition guarded (eq : field_eq) : field_eq :=
  fun n a b => (a = [] <-> b = []) /\ eq n a b.

Definition variant d sem q st :=
  Matches (guarded (rfc_eq d sem)) q st.

Theorem absence d sem q st n :
  variant d sem q st -> In n (vary_names (s_resp st)) ->
  (field_values n q = [] <-> field_values n (s_req st) = []).
Proof. intros [_ A] N. exact (proj1 (A n N)). Qed.

Theorem wildcard d sem q st :
  In star (vary_names (s_resp st)) -> ~ variant d sem q st.
Proof. apply star_no_match. Qed.

Theorem conservative_match d sem q st :
  vary_match q st = true -> variant d sem q st.
Proof.
  intros M. apply match_agrees in M as [S A]. split; [exact S|].
  intros n N. specialize (A n N). split; [|left; exact A].
  unfold exact_eq in A.
  destruct (field_values n q), (field_values n (s_req st)); intuition discriminate.
Qed.

(** Only explicit grant directives with their requirements satisfied.
    Proxy-revalidate alone cannot grant reuse of an authorized response.
    Extension grants must have an applicable field definition. *)
Definition grants (extension : bytes -> Prop) (ds : list directive) n :=
  has n ds = true /\
  (n = d_must_reval \/ n = d_public \/
   (n = d_s_maxage /\ exists v k, first_arg n ds = Some (Some v) /\ delta v = Some k) \/
   (extension n /\ ~ In n known_directives)).

Definition authorized (c : cache_cfg) (extension : bytes -> Prop)
    (obey : stored -> bytes -> Prop) st :=
  k_shared c = true -> field_values s_authorization (s_req st) <> [] ->
  exists n, grants extension (cc (s_resp st)) n /\ obey st n.

Theorem grant_required c ext obey st :
  authorized c ext obey st -> k_shared c = true ->
  field_values s_authorization (s_req st) <> [] ->
  exists n, has n (cc (s_resp st)) = true /\ obey st n.
Proof. intros H S A. destruct (H S A) as [n [[G _] K]]. eauto. Qed.

Theorem proxy_revalidate_insufficient c obey st :
  k_shared c = true -> field_values s_authorization (s_req st) <> [] ->
  (forall n, has n (cc (s_resp st)) = true -> n = d_proxy_reval) ->
  ~ authorized c (fun _ => False) obey st.
Proof.
  intros S A P H. destruct (H S A) as [n [[N G] _]].
  specialize (P _ N). subst. destruct G as [E|[E|[[E _]|[F _]]]]; discriminate || contradiction.
Qed.

(** [same_target] compares resolved target URIs. [permits_method]
    includes the stored method's reuse semantics and known extensions.
    [other_key] covers negotiated secondary keys and remaining non-age
    requirements. [allowed_now] covers freshness or validation. *)
Record rules := Rules {
  config : cache_cfg;
  dictionary : defs;
  semantic : field_eq;
  same_target : bytes -> bytes -> Prop;
  permits_method : bytes -> stored -> Prop;
  additional_grant : bytes -> Prop;
  satisfies : stored -> bytes -> Prop;
  other_key : stored -> Prop;
  allowed_now : stored -> Prop
}.

Definition initial r uri m q st :=
  same_target r uri (s_uri st) /\ permits_method r m st /\
  variant (dictionary r) (semantic r) q st /\
  authorized (config r) (additional_grant r) (satisfies r) st /\
  other_key r st.

Definition usable r uri m q st :=
  initial r uri m q st /\ allowed_now r st.

Definition missing st := field_values s_vary (s_resp st) = [].
Definition valid_vary st :=
  ~ missing st /\ Forall (matches token) (vary_names (s_resp st)).

(** Rank is derived from a known preference mechanism of a nominated
    request field. With ranking disabled all candidates tie. *)
Definition score (rank : option (stored -> nat)) st :=
  match rank with None => 0 | Some f => f st end.

Definition better c rank x y :=
  score rank y < score rank x \/
  (score rank x = score rank y /\ date_value c y <= date_value c x).

Definition recommended c (eligible : stored -> Prop) db chosen :=
  (exists s, In s db /\ missing s) ->
  (exists s, In s db /\ eligible s /\ valid_vary s) ->
  valid_vary chosen /\
  forall s, In s db -> eligible s -> valid_vary s ->
    date_value c s <= date_value c chosen.

(** [db] is the set for this target URI. A cache can also forward
    instead of making a local choice. *)
Definition select r uri m q db rank (known : (stored -> nat) -> Prop)
    (reason : Prop) chosen :=
  let fits := usable r uri m q in
  In chosen db /\ fits chosen /\
  (forall f, rank = Some f -> known f) /\
  (recommended (config r) fits db chosen \/ reason) /\
  forall s, In s db -> fits s ->
    ((exists x, In x db /\ missing x) /\ valid_vary chosen /\ ~ valid_vary s /\
      recommended (config r) fits db chosen) \/
    better (config r) rank chosen s.

Theorem chosen_matches r uri m q db rank known why st :
  select r uri m q db rank known why st ->
  variant (dictionary r) (semantic r) q st.
Proof. intros [_ [[[_ [_ [V _]]] _] _]]. exact V. Qed.

Theorem none_matching r uri m q db rank known reason :
  (forall s, In s db -> ~ variant (dictionary r) (semantic r) q s) ->
  forall st, ~ select r uri m q db rank known reason st.
Proof.
  intros N st H. apply (N st (proj1 H)).
  exact (chosen_matches _ _ _ _ _ _ _ _ _ H).
Qed.

Theorem newest_on_tie r uri m q db rank known why st s :
  select r uri m q db rank known why st ->
  In s db -> usable r uri m q s -> valid_vary s ->
  score rank st = score rank s -> date_value (config r) s <= date_value (config r) st.
Proof.
  intros [_ [_ [_ [_ P]]]] I F V T.
  destruct (P s I F) as [[_ [_ [N _]]]|[L|[_ H]]]; [contradiction|lia|assumption].
Qed.

Theorem prefer_explicit r uri m q db rank known st s :
  select r uri m q db rank known False st ->
  (exists x, In x db /\ missing x) -> In s db -> usable r uri m q s -> valid_vary s ->
  valid_vary st /\ date_value (config r) s <= date_value (config r) st.
Proof.
  intros [_ [_ [_ [[P|F] _]]]] M I S V; [|contradiction].
  destruct (P M (ex_intro _ s (conj I (conj S V)))) as [A B]. auto.
Qed.
