(** * SK-Q7-E3-B (file SKCacheRun): a cache that changes, and when

    [SKReuse] says of one moment whether a stored response may be used.  Here
    the cache has a history: what it takes from the connection, what a 304
    updates, what an unsafe request makes invalid, what it drops, and what it
    answers with, each at a time ([run]).

    - T112, [step]: the five things that change or read a cache;
    - T113, [S_checked]: the candidates of a 304 are those of the cache as it
      is then.  [real_confirms], [real_kept], [real_permit]: what such a run
      does is a [SKReuse.Confirms], [SKReuse.Kept] or [SKReuse.Permit], with
      that cache for the database which [SKReuse.Confirms] leaves open.  It
      is not [SKReuse.AuthorizedReuse]: this also compares the candidates,
      and not in the same way ([SKCacheGrant.grant_authorized]);
    - T114: four times.  A response is made, arrives ([x_got]), a 304 is made,
      and the content is used: [checked_content] is of the third;
    - T115, [World]: what the resource has to show, at each time and for each
      request.  Nothing of a cache or of a connection is in it;
    - T116, [True_made]: what the origin makes is true when it is made, for
      the request that it is made for, wherever it is delivered later.
      [Owned]: what the client has as the answer to a request is what was
      made for it.  Neither is a condition of the other;
    - T117, [clean_after], [after_write]: when the answer to an unsafe
      request has come, and is no error, nothing stored for its target
      answers but what came later, or what a later request confirmed.

    [strict]: whether a 304 to a request that was sent before the cache
    marked a response invalid leaves the mark.  RFC 9111 §4.4 asks for a
    validation and does not say from when; both are here.

    Partial responses are not here.  No axiom. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec Conditional Cache CacheMore HFContext HFMethod HFUri HFOrigin HFCacheRangeHeaders HFCacheRangeInvalidation HFCacheValidate HFCacheValidateRequest HFCacheValidateUpdate HFCachePolicyStore HFCachePolicyUse HFCacheReview SKReuse.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** T115: the resource *)
Record shown := Show { sh_rep : Conditional.rep; sh_body : bytes }.
Definition world := nat -> request -> option shown.
Definition tag_is (r : shown) (e : etag) : Prop := r_etag (sh_rep r) = Some e.
(** Conditions are judged against what is selected, and select nothing (RFC
    9110 §13.1). *)
Definition Plain_world (W : world) : Prop := forall t q q', conditions_only q q' -> W t q' = W t q.
(** RFC 9110 §8.8.1, §8.8.3: of one resource, at any two times, for any two
    requests. *)
Definition Strong_world (W : world) : Prop := forall t t' q q' r r' e, req_target q = req_target q' -> W t q = Some r -> W t' q' = Some r' -> tag_is r e -> tag_is r' e -> weak e = false -> sh_body r = sh_body r'.

(** ** T116: the origin, when it makes a response *)
Section Origin.
Variable W : world.
(** The year, for dates of two digits. *)
Variable year : nat.
Definition Warrants (q : request) (r : shown) : Prop := eval_pre (req_method q) (sh_rep r) (parse_conds year (req_fields q)) = PNotModified.
Definition Tells (r : shown) (a : resp) : Prop := forall e, resp_etag (rfields a) = Some e -> tag_is r e.
Definition True_at (t : nat) (q : request) (a : resp) : Prop :=
  (status a = 200 -> req_method q = s_GET -> exists r, W t q = Some r /\ Tells r a /\ rbody a = sh_body r) /\
  (status a = 304 -> exists r, W t q = Some r /\ Tells r a /\ Warrants q r).
(** [Made q t a]: the origin made [a] at [t], for [q]. *)
Definition True_made (Made : request -> nat -> resp -> Prop) : Prop := forall q t a, Made q t a -> True_at t q a.
End Origin.

(** ** T112: the cache *)
Section Run.
Context {X : Type}.
Variable Saw : X -> exch -> Prop.
Variable Window : X -> nat -> Prop.
Variable rl : rules.
Variable sure : list field -> bool.
Variable reg : registry.
Variable strict : bool.

(** What it came of, with each 304 since, the latest first; [it_mark]: when it
    was last made invalid, if it is. *)
Record item := Item { it_slot : slot; it_body : bytes; it_from : X; it_first : exch; it_checks : list (X * exch); it_mark : nat }.
Definition it_st (i : item) : stored := value (it_slot i).
Definition it_off (i : item) : bool := invalid (it_slot i).
Definition entry_of (i : item) : @entry X := Entry (it_st i) (it_body i) (it_from i) (map fst (it_checks i)) (it_off i).
Definition target_of (q : request) : option ident := ident_of (parse_ref (req_target q)).
Definition marked (t : nat) (i : item) : item := Item (mark (it_slot i)) (it_body i) (it_from i) (it_first i) (it_checks i) t.
Definition lifts (ey : exch) (i : item) : bool := negb strict || (it_mark i <=? x_sent ey).
Definition renewed (y : X) (ey : exch) (i : item) (st' : stored) : item :=
  Item (Slot (identity (it_slot i)) st' (it_off i && negb (lifts ey i))) (it_body i) (it_from i) (it_first i) ((y, ey) :: it_checks i) (it_mark i).

Inductive sweep (pick : ident -> Prop) (t : nat) : list item -> list item -> Prop :=
| W_nil : sweep pick t [] []
| W_keep i l l' : ~ pick (identity (it_slot i)) -> sweep pick t l l' -> sweep pick t (i :: l) (i :: l')
| W_mark i l l' : pick (identity (it_slot i)) -> sweep pick t l l' -> sweep pick t (i :: l) (marked t i :: l')
| W_drop i l l' : sweep pick t l l' -> sweep pick t (i :: l) l'.
Definition Swept (t : nat) (ex : exch) (c c' : list item) : Prop := match target_of (x_ask ex) with
  | Some tg => exists others, sweep (chosen reg (req_method (x_ask ex)) (status (x_ans ex)) tg others) t c c'
  | None => c' = c end.
Definition New_item (x : X) (ex : exch) (i : item) : Prop := exists tg impl policy ignore reason cap fs, target_of (x_ask ex) = Some tg /\
  store impl standard rl (record_of ex) policy ignore reason cap (x_ask ex) (x_ans ex) true (Some (fs, None)) /\ i = Item (Slot tg (record_of ex) false) (rbody (x_ans ex)) x ex [] 0.
Definition Persists (ey : exch) (st' : stored) : Prop := exists impl policy i why j why' fs, persist304 impl rl (x_ans ey) st' policy i why j why' fs.
Definition pairs := list (stored * stored).
Inductive renew (y : X) (ey : exch) (hits : list stored) (changes : pairs) : list item -> list item -> Prop :=
| N_nil : renew y ey hits changes [] []
| N_same i l l' : ~ In (it_st i) hits -> renew y ey hits changes l l' -> renew y ey hits changes (i :: l) (i :: l')
| N_new i st' l l' : In (it_st i, st') changes -> Persists ey st' -> renew y ey hits changes l l' -> renew y ey hits changes (i :: l) (renewed y ey i st' :: l')
| N_drop i l l' : renew y ey hits changes l l' -> renew y ey hits changes (i :: l) l'.

(** What gives leave: stored and usable as it is; a 304 that came at [t0], to
    the request [y]; or pushed, and taken as validated. *)
Inductive leave := Direct_ (obs : observation) | Checked_ (t0 : nat) (y : X) | Pushed_.
Inductive act :=
| Took (x : X) (ex : exch)
| Checked (b : request) (y : X) (ey : exch) (changes : pairs)
| Dropped
| Used (b : request) (i : item) (out : list field) (v : leave).
Record note := Note { n_at : nat; n_act : act; n_cache : list item }.

Definition Key (b : request) (i : item) : Prop := key_matches standard rl (req_target b) (req_method b) (req_fields b) (it_st i).
Definition Direct (b : request) (i : item) (obs : observation) (out : list field) : Prop := Key b i /\ it_off i = false /\
  check standard (it_st i) Validation (all_no_cache (config rl) (s_resp (it_st i)) out) /\
  exists v life, direct standard (evidence obs) (freshness_policy obs) (config rl) (req_fields b) (it_st i) (at_time obs) (age_model obs) (wishes obs) v life out.
Definition date_of (st : stored) : nat := date_value (config rl) st.
Definition Leave (past : list note) (t : nat) (c : list item) (b : request) (i : item) (out : list field) (v : leave) : Prop := match v with
  | Direct_ obs => at_time obs = N.of_nat t /\ In i c /\ Direct b i obs out /\ forall i' out', In i' c -> Direct b i' obs out' -> date_of (it_st i') <= date_of (it_st i)
  | Checked_ t0 y => exists ey changes c0 st', In (Note t0 (Checked b y ey changes) c0) past /\ In i c0 /\ Key b i /\ In (it_st i, st') changes /\ out = s_resp st' /\
      forall i' st'', In i' c0 -> In (it_st i', st'') changes -> date_of st'' <= date_of st'
  | Pushed_ => In i c /\ Key b i /\ Window (it_from i) t /\ it_checks i = [] /\ (strict = true -> it_off i = false) /\ out = s_resp (it_st i) end.

Inductive step (past : list note) (t : nat) (c : list item) : act -> list item -> Prop :=
| S_took x ex c0 c' : Saw x ex -> x_got ex = t -> Swept t ex c c0 -> c' = c0 \/ (exists i, New_item x ex i /\ c' = i :: c0) -> step past t c (Took x ex) c'
| S_checked b y ey pol pool hits changes c' : Saw y ey -> x_got ey = t -> conditions_only b (x_ask ey) ->
    validation rl (req_target (x_ask ey)) (req_method (x_ask ey)) (req_fields (x_ask ey)) (map it_st c) (x_ans ey) sure pol (x_sent ey) (x_got ey) pool hits changes ->
    renew y ey hits changes c c' -> step past t c (Checked b y ey changes) c'
| S_dropped c' : incl c' c -> step past t c Dropped c'
| S_used b i out v : Leave past t c b i out v -> step past t c (Used b i out v) c.
(** The latest first. *)
Inductive run : list note -> nat -> list item -> Prop :=
| R_new : run [] 0 []
| R_step past t0 c t a c' : run past t0 c -> t0 <= t -> step past t c a c' -> run (Note t a c :: past) t c'.

(** ** What a run keeps *)
Lemma sweep_in pick t c c' i' : sweep pick t c c' -> In i' c' -> exists i, In i c /\ ((i' = i /\ ~ pick (identity (it_slot i))) \/ (i' = marked t i /\ pick (identity (it_slot i)))).
Proof.
  induction 1 as [|i l l' N S IH|i l l' P S IH|i l l' S IH]; intros I; [destruct I|destruct I as [<-|I]|destruct I as [<-|I]|]; try (destruct (IH I) as (j & J & H); exists j; split; [now right|exact H]); exists i; split; [now left|auto|now left|auto].
Qed.
Lemma renew_in y ey hits changes c c' i' : renew y ey hits changes c c' -> In i' c' -> exists i, In i c /\ ((i' = i /\ ~ In (it_st i) hits) \/ exists st', i' = renewed y ey i st' /\ In (it_st i, st') changes /\ Persists ey st').
Proof.
  induction 1 as [|i l l' N S IH|i st' l l' P Q S IH|i l l' S IH]; intros I; [destruct I|destruct I as [<-|I]|destruct I as [<-|I]|]; try (destruct (IH I) as (j & J & H); exists j; split; [now right|exact H]); exists i; split; [now left|auto|now left|right; eauto].
Qed.
(** Each item, step by step. *)
Theorem step_in past t c a c' i' : step past t c a c' -> In i' c' ->
  In i' c \/ (exists i x ex, a = Took x ex /\ In i c /\ i' = marked t i) \/ (exists x ex, a = Took x ex /\ Saw x ex /\ x_got ex = t /\ New_item x ex i') \/
  (exists i b y ey changes st', a = Checked b y ey changes /\ In i c /\ In (it_st i, st') changes /\ Persists ey st' /\ i' = renewed y ey i st').
Proof.
  intros S I. destruct S as [x ex c0 c' S G Sw O|b y ey pol pool hits changes c' S G Co V Rn|c' Ic|b i out v L]; [| |left; exact (Ic _ I)|now left].
  - assert (K : In i' c0 -> In i' c \/ (exists i x0 ex0, Took x ex = Took x0 ex0 /\ In i c /\ i' = marked t i)).
    { intros J. unfold Swept in Sw. destruct (target_of _) as [tg|]; [destruct Sw as (os & Sw)|subst c0; now left]. destruct (sweep_in _ _ _ _ _ Sw J) as (i & Ii & [[-> _]|[-> _]]); [now left|right; eauto 6]. }
    destruct O as [->|(i & N & ->)]; [destruct (K I); auto|]. destruct I as [<-|I]; [right; right; left; eauto 6|destruct (K I); auto].
  - destruct (renew_in _ _ _ _ _ _ _ Rn I) as (i & Ii & [[-> _]|(st' & -> & J & P)]); [now left|]. right; right; right. exists i, b, y, ey, changes, st'. auto.
Qed.
Lemma run_time past t c : run past t c -> forall n, In n past -> n_at n <= t.
Proof. induction 1 as [|past t0 c t a c' R IH L S]; intros n I; [destruct I|]. destruct I as [<-|I]; [cbn; lia|]. specialize (IH _ I). lia. Qed.
(** Every moment of a run is the end of a run. *)
Theorem run_back past t c n : run past t c -> In n past -> exists p t0 c' l, run p t0 (n_cache n) /\ t0 <= n_at n /\ step p (n_at n) (n_cache n) (n_act n) c' /\ past = l ++ n :: p.
Proof.
  induction 1 as [|past t0 c t a c' R IH L S]; intros I; [destruct I|]. destruct I as [<-|I]; [exists past, t0, c', []; cbn; auto|]. destruct (IH I) as (p & t1 & c1 & l & H1 & H2 & H3 & ->). exists p, t1, c1, (Note t a c :: l). auto.
Qed.
(** All that an item rests on was seen, and by now. *)
Theorem run_seen past t c : run past t c -> forall i, In i c -> forall z ez, In (z, ez) ((it_from i, it_first i) :: it_checks i) -> Saw z ez /\ x_got ez <= t.
Proof.
  induction 1 as [|past t0 c t a c' R IH L S]; intros i' I z ez Z; [destruct I|].
  destruct (step_in _ _ _ _ _ _ S I) as [J|[(i & x & ex & _ & J & ->)|[(x & ex & _ & Sx & G & (tg & im & po & ig & re & ca & fs & _ & _ & ->))|(i & b & y & ey & ch & st' & -> & J & _ & _ & ->)]]].
  - destruct (IH _ J _ _ Z). split; [assumption|lia].
  - destruct (IH _ J _ _ Z). split; [assumption|lia].
  - destruct Z as [Z|[]]. injection Z as <- <-. split; [exact Sx|lia].
  - assert (Sy : Saw y ey /\ x_got ey = t) by (inversion S; auto). destruct Z as [Z|[Z|Z]]; [|injection Z as <- <-; split; [exact (proj1 Sy)|lia]|]; (destruct (IH _ J z ez) as [A B]; [first [left; exact Z|right; exact Z]|]); (split; [exact A|lia]).
Qed.
Lemma checked_at past t c t0 b y ey changes c0 : run past t c -> In (Note t0 (Checked b y ey changes) c0) past -> Saw y ey /\ x_got ey = t0 /\ conditions_only b (x_ask ey) /\ t0 <= t /\
  exists pol pool hits, validation rl (req_target (x_ask ey)) (req_method (x_ask ey)) (req_fields (x_ask ey)) (map it_st c0) (x_ans ey) sure pol (x_sent ey) (x_got ey) pool hits changes.
Proof.
  intros R I. pose proof (run_time _ _ _ R _ I) as L. destruct (run_back _ _ _ _ R I) as (p & t1 & c' & l & _ & _ & S & _). cbn in S, L. inversion S; subst. eauto 12.
Qed.
Lemma changed ey db pol pool hits changes st st' : validation rl (req_target (x_ask ey)) (req_method (x_ask ey)) (req_fields (x_ask ey)) db (x_ans ey) sure pol (x_sent ey) (x_got ey) pool hits changes ->
  In (st, st') changes -> st' = refreshed (pol st) (rfields (x_ans ey)) st (x_sent ey) (x_got ey) /\ In st hits.
Proof. intros V I. rewrite (changes_exact _ _ _ _ _ _ _ _ _ _ _ _ _ V) in I. apply in_map_iff in I as (x & E & J). injection E as -> <-. auto. Qed.

(** ** T113: the same as [SKReuse], on the cache as it is *)
(** The 304 comes of a request sent after the response was stored.
    [SKReuse.Confirms] has that, and RFC 9111 has not: a 304 may also update
    what was stored while it was on its way. *)
Definition Waited (past : list note) : Prop := forall t b y ey changes c i st', In (Note t (Checked b y ey changes) c) past -> In i c -> In (it_st i, st') changes -> s_resp_time (it_st i) <= x_sent ey.
Theorem real_confirms past t c t0 b y ey changes c0 i st' : run past t c -> Waited past -> In (Note t0 (Checked b y ey changes) c0) past -> In i c0 -> In (it_st i, st') changes ->
  Confirms Saw rl sure b (it_st i) y ey st' /\ exists pol pool hits, success304 rl (req_target (x_ask ey)) (req_method (x_ask ey)) (req_fields (x_ask ey)) (map it_st c0) (x_ans ey) sure pol (x_sent ey) (x_got ey) pool hits changes (it_slot i) st'.
Proof.
  intros R Wa I Ii J. destruct (checked_at _ _ _ _ _ _ _ _ _ R I) as (S & _ & Co & _ & pol & pool & hits & V). assert (U : success304 rl (req_target (x_ask ey)) (req_method (x_ask ey)) (req_fields (x_ask ey)) (map it_st c0) (x_ans ey) sure pol (x_sent ey) (x_got ey) pool hits changes (it_slot i) st') by (split; [exact V|exact J]).
  split; [|eauto]. split; [exact S|]. split; [exact Co|]. split; [exact (Wa _ _ _ _ _ _ _ _ I Ii J)|]. exists (map it_st c0), pol, pool, hits, changes, (it_slot i). auto.
Qed.
Lemma waited_less n past : Waited (n :: past) -> Waited past.
Proof. intros H t b y ey ch c i st' I. apply (H t b y ey ch c i st'). now right. Qed.
Theorem real_kept past t c : run past t c -> Waited past -> forall i, In i c -> Kept Saw rl sure (entry_of i).
Proof.
  intros R. induction R as [|past t0 c t a c' R IH L S]; intros Wa i' I; [destruct I|]. specialize (IH (waited_less _ _ Wa)).
  destruct (step_in _ _ _ _ _ _ S I) as [J|[(i & x & ex & -> & J & ->)|[(x & ex & -> & Sx & _ & (tg & im & po & ig & re & ca & fs & _ & St & ->))|(i & b & y & ey & ch & st' & -> & J & K & (im & po & j & wh & j' & wh' & fs & P) & ->)]]].
  - exact (IH _ J).
  - exact (K_off _ _ _ _ (IH _ J)).
  - exact (K_store _ _ _ _ _ _ _ _ _ _ _ Sx St).
  - assert (C : Confirms Saw rl sure b (e_st (entry_of i)) y ey st').
    { apply (real_confirms (Note t (Checked b y ey ch) c :: past) t c' t b y ey ch c i st'); auto; [econstructor; eauto|now left]. }
    pose proof (K_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (IH _ J) C P) as Kp. unfold entry_of, renewed, it_off, it_st. cbn [it_slot it_body it_from it_checks value invalid].
    destruct (invalid (it_slot i) && negb (lifts ey i)); [exact (K_off _ _ _ _ Kp)|exact Kp].
Qed.
(** Each use is one that [SKReuse] permits. *)
Theorem real_permit past t c b i out v : run past t c -> Waited past -> Leave past t c b i out v ->
  match v with Direct_ obs => Permit Saw (fun x => Window x t) rl sure b (entry_of i) obs out | _ => forall obs, Permit Saw (fun x => Window x t) rl sure b (entry_of i) obs out end.
Proof.
  intros R Wa L. destruct v as [obs|t0 y|]; cbn in L.
  - destruct L as (_ & I & (K & F & N & D) & _). exists (identity (it_slot i)). split; [exact K|]. right. auto.
  - destruct L as (ey & ch & c0 & st' & I & Ii & K & J & -> & _). intros obs. exists (identity (it_slot i)). split; [exact K|]. left. exact (By_304 _ _ _ _ _ (entry_of i) _ _ _ (proj1 (real_confirms _ _ _ _ _ _ _ _ _ _ _ R Wa I Ii J))).
  - destruct L as (I & K & Wi & N & _ & ->). intros obs. exists (identity (it_slot i)). split; [exact K|]. left. apply (By_push _ _ _ _ _ (entry_of i) Wi). cbn. now rewrite N.
Qed.

(** ** What a 304 selects *)
Hypothesis No_dates : forall fs, sure fs = false.
Lemma hit_tag ey db pol pool hits changes st st' e : validation rl (req_target (x_ask ey)) (req_method (x_ask ey)) (req_fields (x_ask ey)) db (x_ans ey) sure pol (x_sent ey) (x_got ey) pool hits changes ->
  In (st, st') changes -> resp_etag (rfields (x_ans ey)) = Some e -> weak e = false -> resp_etag (s_resp st) = Some e.
Proof.
  intros V I T K. destruct (changed _ _ _ _ _ _ _ _ V I) as [_ H]. pose proof (use_validators _ _ _ _ _ _ _ _ _ _ _ _ _ V) as Tg.
  assert (Hs : has_strong (config rl) sure (rfields (x_ans ey)) = true) by (unfold has_strong; rewrite T, K; reflexivity).
  apply (strong_exactly _ _ _ _ _ _ Tg Hs) in H as [_ M]. unfold strong_match, strong_time in M. rewrite No_dates in M. unfold tags_match in M. rewrite T in M. destruct (resp_etag (s_resp st)) as [u|] eqn:U.
  - apply orb_true_iff in M as [M|M]; [apply strong_same in M as [-> _]; reflexivity|]. destruct (cache_date_field _ _ _) as [?|], (cache_date_field _ _ _) as [?|]; discriminate M.
  - cbn [orb] in M. destruct (cache_date_field _ _ _) as [?|], (cache_date_field _ _ _) as [?|]; discriminate M.
Qed.
Lemma kept_strong ey db pol pool hits changes st st' e : validation rl (req_target (x_ask ey)) (req_method (x_ask ey)) (req_fields (x_ask ey)) db (x_ans ey) sure pol (x_sent ey) (x_got ey) pool hits changes ->
  In (st, st') changes -> resp_etag (s_resp st') = Some e -> weak e = false -> resp_etag (s_resp st) = Some e.
Proof.
  intros V I T K. pose proof (proj1 (changed _ _ _ _ _ _ _ _ V I)) as E. rewrite E in T. cbn [refreshed s_resp] in T.
  destruct (skipped (pol st) s_etag) eqn:Sk; [rewrite <- T; apply tag_of_same; symmetry; apply retained; now left|].
  destruct (field_values s_etag (rfields (x_ans ey))) as [|v l] eqn:F; [rewrite <- T; apply tag_of_same; symmetry; apply retained; now right|].
  refine (hit_tag _ _ _ _ _ _ _ _ _ V I _ K). rewrite <- T. apply tag_of_same. symmetry. apply replaced; [exact Sk|congruence].
Qed.

(** ** T114 to T116: content and times *)
Variable W : world.
Variable year : nat.
Variable Made : request -> nat -> resp -> Prop.
(** The request was sent by the client; a promised one was not. *)
Variable Asked_by : X -> Prop.
(** What the client has for [x] was made for its request, before it came. *)
Definition Owned (x : X) (ex : exch) : Prop := exists g, Made (x_ask ex) g (x_ans ex) /\ g <= x_got ex /\ (Asked_by x -> x_sent ex <= g).
(** When the origin made it, this is what the resource had. *)
Definition Was (x : X) (ex : exch) (g : nat) (r : shown) : Prop := Saw x ex /\ Made (x_ask ex) g (x_ans ex) /\ g <= x_got ex /\ (Asked_by x -> x_sent ex <= g) /\ W g (x_ask ex) = Some r.
Definition Full_get (i : item) : Prop := s_status (it_st i) = 200 /\ s_req_method (it_st i) = s_GET.
Hypothesis True_ : True_made W year Made.
Hypothesis Own : forall x ex, Saw x ex -> Owned x ex.
Hypothesis Same_uri : forall u v, same_target rl u v -> u = v.

Record Sound (t : nat) (i : item) : Prop := Sound_ {
  so_got : x_got (it_first i) <= t;
  so_uri : s_uri (it_st i) = req_target (x_ask (it_first i));
  so_get : s_req_method (it_st i) = req_method (x_ask (it_first i)) /\ s_req (it_st i) = req_fields (x_ask (it_first i)) /\ s_status (it_st i) = status (x_ans (it_first i));
  so_body : it_body i = rbody (x_ans (it_first i));
  so_was : Full_get i -> exists g r, Was (it_from i) (it_first i) g r /\ it_body i = sh_body r /\ forall e, resp_etag (s_resp (it_st i)) = Some e -> weak e = false -> tag_is r e }.
Theorem run_sound past t c : run past t c -> forall i, In i c -> Sound t i.
Proof.
  induction 1 as [|past t0 c t a c' R IH L S]; intros i' I; [destruct I|].
  destruct (step_in _ _ _ _ _ _ S I) as [J|[(i & x & ex & _ & J & ->)|[(x & ex & _ & Sx & G & (tg & im & po & ig & re & ca & fs & _ & _ & ->))|(i & b & y & ey & ch & st' & Ea & J & K & _ & ->)]]].
  - destruct (IH _ J) as [A B C D E]. constructor; auto. lia.
  - destruct (IH _ J) as [A B C D E]. constructor; auto. cbn. lia.
  - constructor; cbn; auto; [lia|]. intros [Q1 Q2]. cbn in Q1, Q2. destruct (Own _ _ Sx) as (g & M & Lg & Lo). destruct (proj1 (True_ _ _ _ M) Q1 Q2) as (r & E & Te & Bo). exists g, r. split; [repeat split; auto|]. split; [exact Bo|]. intros e T _. exact (Te _ T).
  - destruct (IH _ J) as [A B C D E]. rewrite Ea in S. inversion S as [|? ? ? pol pool hits ? ? _ _ _ V _| |]; subst. pose proof (proj1 (changed _ _ _ _ _ _ _ _ V K)) as Q.
    assert (Qs : s_uri st' = s_uri (it_st i) /\ s_req_method st' = s_req_method (it_st i) /\ s_req st' = s_req (it_st i) /\ s_status st' = s_status (it_st i)) by (rewrite Q; auto). destruct Qs as (Q1 & Q2 & Q3 & Q4).
    constructor; cbn; rewrite ?Q1, ?Q2, ?Q3, ?Q4; auto; [lia|]. unfold Full_get. cbn. rewrite Q2, Q4. intros F. destruct (E F) as (g & r & Wa & Bo & Te). exists g, r. split; [exact Wa|]. split; [exact Bo|]. intros e T N. exact (Te e (kept_strong _ _ _ _ _ _ _ _ _ V K T N) N).
Qed.

Hypothesis Plain_ : Plain_world W.
Hypothesis Strong_ : Strong_world W.
Lemma strong_304 past t c t0 b y ey changes c0 i st' e : run past t c -> In (Note t0 (Checked b y ey changes) c0) past -> In i c0 -> In (it_st i, st') changes -> Full_get i ->
  resp_etag (rfields (x_ans ey)) = Some e -> weak e = false -> exists g r, Was y ey g r /\ tag_is r e /\ it_body i = sh_body r.
Proof.
  intros R I Ii J F T N. destruct (checked_at _ _ _ _ _ _ _ _ _ R I) as (S & _ & _ & _ & pol & pool & hits & V). destruct (run_back _ _ _ _ R I) as (p & t1 & _ & l & R1 & _ & _ & _). cbn in R1.
  destruct (run_sound _ _ _ R1 _ Ii) as [_ U _ _ Wa]. destruct (Wa F) as (g & r & (_ & _ & _ & _ & E) & Bo & Te). destruct (Own _ _ S) as (g' & M & Lg & Lo).
  destruct (proj2 (True_ _ _ _ M) (not_modified _ _ _ _ _ _ _ _ _ _ _ _ _ V)) as (r' & E' & Te' & _). exists g', r'. split; [repeat split; auto|]. split; [exact (Te' _ T)|]. rewrite Bo.
  destruct (changed_applicable _ _ _ _ _ _ _ _ _ _ _ _ _ _ V (proj2 (changed _ _ _ _ _ _ _ _ V J))) as (_ & (Ut & _)). apply Same_uri in Ut.
  refine (Strong_ _ _ _ _ _ _ _ _ E E' (Te _ (hit_tag _ _ _ _ _ _ _ _ _ V J T N) N) (Te' _ T) N). congruence.
Qed.
(** The guarantee.  The 304 carries a strong tag.  Then the content is what
    the resource had for this request when the 304 was made: after the
    request for it was sent, before it came, and before the use. *)
Theorem checked_content past t c b i out t0 y : run past t c -> Leave past t c b i out (Checked_ t0 y) -> Full_get i ->
  exists ey, Saw y ey /\ status (x_ans ey) = 304 /\ x_got ey = t0 /\ t0 <= t /\ forall e, resp_etag (rfields (x_ans ey)) = Some e -> weak e = false ->
    exists g r, Made (x_ask ey) g (x_ans ey) /\ g <= t0 /\ (Asked_by y -> x_sent ey <= g) /\ W g b = Some r /\ tag_is r e /\ it_body i = sh_body r.
Proof.
  intros R (ey & ch & c0 & st' & I & Ii & _ & J & _) F. destruct (checked_at _ _ _ _ _ _ _ _ _ R I) as (S & G & Co & L & pol & pool & hits & V). exists ey. split; [exact S|]. split; [exact (not_modified _ _ _ _ _ _ _ _ _ _ _ _ _ V)|]. split; [exact G|]. split; [exact L|].
  intros e T N. destruct (strong_304 _ _ _ _ _ _ _ _ _ _ _ _ R I Ii J F T N) as (g & r & (_ & M & Lg & Lo & E) & Te & Bo). exists g, r. split; [exact M|]. split; [now rewrite <- G|]. split; [exact Lo|]. split; [|auto]. now rewrite <- (Plain_ g _ _ Co).
Qed.

(** What is stored was the content at each time it was confirmed, not only
    the last. *)
Definition Strong_304 (past : list note) : Prop := forall t b y ey changes c, In (Note t (Checked b y ey changes) c) past -> changes <> [] -> exists e, resp_etag (rfields (x_ans ey)) = Some e /\ weak e = false.
Theorem every_content past t c : run past t c -> Strong_304 past -> forall i, In i c -> Full_get i -> forall z ez, In (z, ez) ((it_from i, it_first i) :: it_checks i) ->
  x_got ez <= t /\ req_target (x_ask ez) = s_uri (it_st i) /\ exists g r, Was z ez g r /\ it_body i = sh_body r.
Proof.
  intros R. pose proof R as R0. induction R as [|past t0 c t a c' R IH L S]; intros St i' I F z ez Z; [destruct I|].
  assert (St0 : Strong_304 past) by (intros ? ? ? ? ? ? K; exact (St _ _ _ _ _ _ (or_intror K))). specialize (IH R St0). destruct Z as [Z|Z].
  { injection Z as <- <-. destruct (run_sound _ _ _ R0 _ I) as [A B _ _ D]. split; [exact A|]. split; [now rewrite B|]. destruct (D F) as (g & r & Wa & Bo & _). eauto. }
  destruct (step_in _ _ _ _ _ _ S I) as [J|[(i & x & ex & _ & J & ->)|[(x & ex & _ & _ & _ & (tg & im & po & ig & re & ca & fs & _ & _ & ->))|(i & b & y & ey & ch & st' & -> & J & K & _ & ->)]]].
  - destruct (IH _ J F z ez (or_intror Z)) as (A & B). split; [lia|exact B].
  - destruct (IH _ J F z ez (or_intror Z)) as (A & B). split; [lia|exact B].
  - destruct Z.
  - assert (N0 : In (Note t (Checked b y ey ch) c) (Note t (Checked b y ey ch) c :: past)) by now left. destruct (checked_at _ _ _ _ _ _ _ _ _ R0 N0) as (_ & G & _ & _ & pol & pool & hits & V).
    pose proof (proj1 (changed _ _ _ _ _ _ _ _ V K)) as Q. assert (Fi : Full_get i) by (destruct F as [F1 F2]; cbn in F1, F2; rewrite Q in F1, F2; now split). cbn [renewed it_st it_slot value it_body it_checks]. replace (s_uri st') with (s_uri (it_st i)) by (rewrite Q; reflexivity).
    cbn [renewed it_checks] in Z. destruct Z as [Z|Z].
    + injection Z as <- <-. split; [lia|]. destruct (changed_applicable _ _ _ _ _ _ _ _ _ _ _ _ _ _ V (proj2 (changed _ _ _ _ _ _ _ _ V K))) as (_ & (Ut & _)). split; [exact (Same_uri _ _ Ut)|].
      destruct (St _ _ _ _ _ _ N0) as (e & T & N); [intros X0; rewrite X0 in K; destruct K|]. destruct (strong_304 _ _ _ _ _ _ _ _ _ _ _ _ R0 N0 J K Fi T N) as (g & r & Wa & _ & Bo). eauto.
    + destruct (IH _ J Fi z ez (or_intror Z)) as (A & B). split; [lia|exact B].
Qed.

(** ** T117: after an unsafe request *)
(** What begins the duty: an answer that is no error, to a method that is not
    safe or not known, when it comes. *)
Definition Unsafe_done (ex : exch) (tg : ident) : Prop := target_of (x_ask ex) = Some tg /\ c_safe (classify reg (req_method (x_ask ex))) = false /\ 200 <= status (x_ans ex) < 400.
Definition Clean (t0 : nat) (i : item) : Prop := (it_off i = true /\ t0 <= it_mark i) \/ t0 <= x_got (it_first i) \/ exists y ey, In (y, ey) (it_checks i) /\ t0 <= x_sent ey.
Theorem clean_after l : forall past t c t0 x ex c0 p tg, strict = true -> run past t c -> past = l ++ Note t0 (Took x ex) c0 :: p -> Unsafe_done ex tg -> forall i, In i c -> identity (it_slot i) = tg -> Clean t0 i.
Proof.
  induction l as [|n l IH]; intros past t c t0 x ex c0 p tg Sr R E (Tg & Us & Ok) i' I Ti; (destruct R as [|past t1 c t a c' R L S]; [discriminate E|]); [injection E as -> -> -> ->|injection E as <- Ep].
  - inversion S as [? ? c1 ? _ G Sw O| | |]; subst. unfold Swept in Sw. rewrite Tg in Sw. destruct Sw as (os & Sw). assert (P : chosen reg (req_method (x_ask ex)) (status (x_ans ex)) (identity (it_slot i')) os (identity (it_slot i'))) by (apply always_target; apply non_error; auto).
    assert (K : In i' c1 -> Clean (x_got ex) i').
    { intros J. destruct (sweep_in _ _ _ _ _ Sw J) as (i & _ & [[-> N]|[-> _]]); [destruct (N P)|]. left. split; [reflexivity|cbn; lia]. }
    destruct O as [->|(i & (? & ? & ? & ? & ? & ? & ? & _ & _ & ->) & ->)]; [exact (K I)|]. destruct I as [<-|I]; [|exact (K I)]. right. left. cbn. lia.
  - assert (Lt : t0 <= t1) by (apply (run_time _ _ _ R (Note t0 (Took x ex) c0)); rewrite Ep; apply in_elt). specialize (IH _ _ _ _ _ _ _ _ _ Sr R Ep (conj Tg (conj Us Ok))).
    destruct (step_in _ _ _ _ _ _ S I) as [J|[(i & x1 & ex1 & _ & J & ->)|[(x1 & ex1 & _ & _ & G & (tg1 & im & po & ig & re & ca & fs & _ & _ & ->))|(i & b & y & ey & ch & st' & _ & J & K & _ & ->)]]].
    + exact (IH _ J Ti).
    + left. split; [reflexivity|cbn; lia].
    + right. left. cbn. lia.
    + destruct (IH _ J Ti) as [[O M]|[G|(z & ez & Iz & G)]]; [|right; left; exact G|right; right; exists z, ez; split; [now right|exact G]].
      destruct (lifts ey i) eqn:Li.
      * right. right. exists y, ey. split; [now left|]. unfold lifts in Li. rewrite Sr in Li. cbn in Li. apply Nat.leb_le in Li. lia.
      * left. cbn. rewrite Li. unfold it_off in *. cbn. rewrite O. split; [reflexivity|exact M].
Qed.
Lemma note_split past t c n : run past t c -> In n past -> exists l p, past = l ++ n :: p.
Proof. intros _ I. apply in_split in I as (l & p & E). eauto. Qed.
(** A use without a 304 of its own. *)
Theorem after_write past t c t0 x ex c0 tg b i out v : strict = true -> run past t c -> In (Note t0 (Took x ex) c0) past -> Unsafe_done ex tg -> Leave past t c b i out v -> identity (it_slot i) = tg ->
  match v with Checked_ _ _ => True | _ => t0 <= x_got (it_first i) \/ exists y ey, In (y, ey) (it_checks i) /\ t0 <= x_sent ey end.
Proof.
  intros Sr R I U L Ti. destruct (note_split _ _ _ _ R I) as (l & p & E). assert (K : In i c -> it_off i = false -> t0 <= x_got (it_first i) \/ exists y ey, In (y, ey) (it_checks i) /\ t0 <= x_sent ey).
  { intros J O. destruct (clean_after l _ _ _ _ _ _ _ _ _ Sr R E U _ J Ti) as [[O' _]|H]; [congruence|exact H]. }
  destruct v as [obs|t1 y|]; cbn in L; [|exact Logic.I|]; [destruct L as (_ & J & (_ & O & _) & _)|destruct L as (J & _ & _ & _ & O & _)]; auto.
Qed.
(** So its content is not older than the write, if what was stored since was
    also asked for since.  [SKCacheRunEx] has that this is needed. *)
Corollary after_write_content past t c t0 x ex c0 tg b i out v : strict = true -> run past t c -> Strong_304 past -> In (Note t0 (Took x ex) c0) past -> Unsafe_done ex tg -> Leave past t c b i out v -> identity (it_slot i) = tg -> Full_get i ->
  (t0 <= x_got (it_first i) -> t0 <= x_sent (it_first i)) -> (forall z ez, In (z, ez) ((it_from i, it_first i) :: it_checks i) -> Asked_by z) -> match v with Checked_ _ _ => True | _ =>
    exists z ez g r, Saw z ez /\ t0 <= g <= t /\ req_target (x_ask ez) = s_uri (it_st i) /\ W g (x_ask ez) = Some r /\ it_body i = sh_body r end.
Proof.
  intros Sr R St I U L Ti F Nf As. pose proof (after_write _ _ _ _ _ _ _ _ _ _ _ _ Sr R I U L Ti) as H. assert (J : match v with Checked_ _ _ => True | _ => In i c end) by (destruct v; cbn in L; [exact (proj1 (proj2 L))|exact Logic.I|exact (proj1 L)]).
  assert (K : In i c -> t0 <= x_got (it_first i) \/ (exists y ey, In (y, ey) (it_checks i) /\ t0 <= x_sent ey) -> exists z ez g r, Saw z ez /\ t0 <= g <= t /\ req_target (x_ask ez) = s_uri (it_st i) /\ W g (x_ask ez) = Some r /\ it_body i = sh_body r).
  { intros Ic H0. assert (Z : exists z ez, In (z, ez) ((it_from i, it_first i) :: it_checks i) /\ t0 <= x_sent ez) by (destruct H0 as [H0|(y & ey & Iy & H0)]; [exists (it_from i), (it_first i); split; [now left|auto]|exists y, ey; split; [now right|exact H0]]).
    destruct Z as (z & ez & Iz & Lz). destruct (every_content _ _ _ R St _ Ic F _ _ Iz) as (G & Ur & g & r & (Sz & _ & Lg & Lo & E) & Bo). exists z, ez, g, r. specialize (Lo (As _ _ Iz)). split; [exact Sz|]. split; [lia|]. auto. }
  destruct v; auto.
Qed.
End Run.
