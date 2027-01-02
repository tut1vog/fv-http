(** * SK-Q7-E3-C (file SKCacheGrantEx): where the leave of SK-Q7-E3-B is
      wider than that of one request

    - [late_leave] (T124): a 304 confirms a stored response at 12, a write is
      answered at 13, and a request comes at 14.  [SKCacheRun.Leave] lets it
      have the old content, on the 304 of 12.  [SKCacheGrant] does not, in
      any way, with this cache;
    - [window_rank] (T123): two pushed responses for one target, both still
      counted as validated.  [SKCacheRun.Leave] lets the older answer;
    - [other_rank] (T122): a 304 comes that is about neither of two stored
      responses.  The older may answer, as the newer has to be validated and
      was not.  [SKReuse.AuthorizedReuse] does not let it: there the newer
      counts as permitted, since some other cache could have updated it;
    - [blind] (T126): [SKCacheGrant.no_evidence] is not empty.

    Exchanges are given with their times, and are not on a connection.  These
    are executions of the model.  No axiom. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFOrigin Conditional Cache CacheMore HFContext HFCacheRange HFCacheRangeEx HFCacheRangeHeaders HFCacheRangeInvalidation HFCacheValidate HFCacheValidateRequest HFCacheValidateUpdate HFCacheAge HFCacheAgeFresh HFCacheAgeServe HFCacheAgeEx HFCachePolicyStore HFCachePolicyUse HFCachePolicyEx SKReuse SKReuseEx SKCacheRun SKCacheRunEx SKCacheGrant.
From FvHttp Require SKCacheLinkEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Lemma keyed b st : req_target b = s_uri st -> req_method b = s_GET -> s_req_method st = s_GET -> field_values s_vary (s_resp st) = [] -> key_matches standard rl (req_target b) (req_method b) (req_fields b) st.
Proof. intros U M G V. exact (key_ok _ _ _ _ U M G V). Qed.
Lemma quiet_store Saw Window strict past (t : nat) (c : list (@item nat)) x ex tg : Saw x ex -> x_got ex = t -> target_of (x_ask ex) = Some tg -> HFMethod.c_safe (HFMethod.classify no_extensions (req_method (x_ask ex))) = true ->
  req_method (x_ask ex) = s_GET -> status (x_ans ex) = 200 -> Cache.has d_no_store (cc (rfields (x_ans ex))) = false -> Cache.has d_no_store (cc (req_fields (x_ask ex))) = false -> Cache.has d_must_understand (cc (rfields (x_ans ex))) = false ->
  step Saw Window rl sure no_extensions strict past t c (Took x ex) (Item (Slot tg (record_of ex) false) (rbody (x_ans ex)) x ex [] 0 :: c).
Proof.
  intros S G T Sf M Ok N1 N2 N3. apply (S_took _ _ _ _ _ _ _ _ _ _ _ c); [exact S|exact G| |].
  - unfold Swept. rewrite T. exists []. assert (Q : forall i : @item nat, ~ chosen no_extensions (req_method (x_ask ex)) (status (x_ans ex)) tg [] (identity (it_slot i))).
    { intros i (F & _). unfold fires in F. rewrite Sf in F. discriminate F. }
    clear -Q. induction c as [|i c IH]; [constructor|]. apply W_keep; [apply Q|exact IH].
  - right. eexists. split; [|reflexivity]. exists tg, client, raw, false, False, no_ranges, (HFCacheRangeHeaders.store_headers raw (rfields (x_ans ex))). split; [exact T|]. split; [|reflexivity]. apply plain_store; assumption.
Qed.

(** ** A 304 from before the request came (T124) *)
Definition wrote_13 := Exch put_ (mkResp 204 [] []) 12 13.
Definition then_write := [(ex_a, 6); (ex_if, 11); (wrote_13, 13)].
Local Abbreviation item_ := (first_item 0 ex_a tg_a).
Theorem late_leave strict : let Saw := seen_of (map fst then_write) in let c := [next_item strict 0 1 ex_a ex_if tg_a] in let c' := [marked 13 (next_item strict 0 1 ex_a ex_if tg_a)] in let past := Note 13 (Took 2 wrote_13) c :: two_notes 0 1 ex_a ex_if tg_a in
  run Saw (fun _ _ => False) rl sure no_extensions strict past 13 c' /\ Unsafe_done no_extensions wrote_13 tg_a /\
  Leave (fun _ _ => False) rl strict past 15 c' ask_a item_ (s_resp (new_st ex_a ex_if)) (Checked_ 12 1) /\
  (forall t w obs i out g, 12 < w_at w -> ~ Grant (fun _ _ => False) rl strict past t c' w obs i out g) /\
  (forall t w obs i out, 13 < w_at w -> ~ Delivery Saw (fun _ _ => False) rl sure no_extensions strict past t w obs i out By_check) /\
  True_made (written 13) 2027 (made_at then_write) /\ (forall x ex, Saw x ex -> Owned (made_at then_write) (fun _ => True) x ex) /\ it_body item_ = B "hi" /\ forall t, 13 <= t -> written 13 t ask_a = Some new_.
Proof.
  cbv zeta. destruct (asked_again (seen_of (map fst then_write)) (fun _ _ => False) strict 0 1 ex_a ex_if tg_a 15 SKCacheLinkEx.the_pair eq_refl eq_refl ltac:(cbn; lia)) as (R & L & _).
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [reflexivity|]]]]]]]].
  - refine (R_step _ _ _ _ _ _ _ _ _ _ _ _ R _ _); [cbn; lia|]. eapply (S_took _ _ _ _ _ _ _ _ _ _ _ [_]); [reflexivity|reflexivity| |now left]. unfold Swept. replace (target_of (x_ask wrote_13)) with (Some tg_a) by (vm_compute; reflexivity). exists []. apply W_mark; [|constructor]. apply always_target. vm_compute. reflexivity.
  - split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|cbn; lia].
  - destruct L as (ey & ch & c0 & st' & I & H). exists ey, ch, c0, st'. split; [right; exact I|exact H].
  - intros t w obs i out g _ (_ & (_ & O & G) & _). destruct g.
    + destruct G as ((y & ey & ch & c0 & rest & i0 & st' & E & _) & _). discriminate E.
    + destruct G as ([<-|[]] & _). discriminate O.
    + destruct G as ([<-|[]] & _). discriminate O.
  - intros t w obs i out Lw (l & p & t0 & tg & c & E & Lt & _ & _ & (Lg & (_ & _ & (y & ey & ch & c0 & rest & i0 & st' & Ep & _) & _) & _)). subst p. assert (Q : In (Note tg (Checked (w_ask w) y ey ch) c0) (l ++ Note tg (Checked (w_ask w) y ey ch) c0 :: rest)) by apply in_elt. rewrite <- E in Q.
    destruct Q as [Q|[Q|[Q|[]]]]; [discriminate Q|injection Q as Q; cbn in Q; lia|discriminate Q].
  - intros q g a (ex & [I|[I|[I|[]]]] & -> & ->); injection I as <- <-; [| |split; discriminate].
    + split; [|discriminate]. intros _ _. exists old_. split; [reflexivity|]. split; [now apply tells_old|reflexivity].
    + split; [discriminate|]. intros _. exists old_. split; [reflexivity|]. split; [now apply tells_old|exact ask_if_right].
  - intros x ex H. apply owned_of; [exact H|]. intros ex' g [Q|[Q|[Q|[]]]]; injection Q as <- <-; cbn; lia.
  - intros t L0. unfold written. apply Nat.ltb_ge in L0. now rewrite L0.
Qed.

(** ** Two pushed responses (T123) *)
Definition one_ := bare_ (B "one") 9.
Definition two_ := bare_ (B "two") 10.
Definition kept_ (x : nat) (ex : exch) : @item nat := Item (Slot tg_a (record_of ex) false) (rbody (x_ans ex)) x ex [] 0.
Theorem window_rank strict obs : let Saw := seen_of [one_; two_] in let past := [Note 10 (Took 1 two_) [kept_ 0 one_]; Note 9 (Took 0 one_) []] in let c := [kept_ 1 two_; kept_ 0 one_] in
  run Saw (fun _ _ => True) rl sure no_extensions strict past 10 c /\ Leave (fun _ _ => True) rl strict past 10 c ask_a (kept_ 0 one_) [] Pushed_ /\
  Grant (fun _ _ => True) rl strict past 10 c (Want ask_a 10) obs (kept_ 1 two_) [] By_window /\ forall w out g, w_ask w = ask_a -> ~ Grant (fun _ _ => True) rl strict past 10 c w obs (kept_ 0 one_) out g.
Proof.
  cbv zeta. assert (K : forall x ex, x_ask ex = ask_a -> rfields (x_ans ex) = [] -> Key rl ask_a (kept_ x ex)) by (intros x [q a s g] E F; cbn in E, F; subst q; apply keyed; try (vm_compute; reflexivity); cbn; rewrite F; reflexivity).
  assert (Sw : forall ex, rfields (x_ans ex) = [] -> x_ask ex = ask_a -> forall past' x c, Suits (fun _ _ => True) rl strict past' 10 (kept_ x ex :: c) ask_a obs (kept_ x ex) [] By_window) by (intros ex F E past' x c; split; [now apply K|]; split; [reflexivity|]; split; [now left|]; split; [exact I|]; split; [reflexivity|exact (eq_sym F)]).
  split; [|split; [|split]].
  - eapply R_step with (t0 := 9); [eapply R_step with (t0 := 0); [constructor|lia|]|lia|]; (apply quiet_store; [reflexivity|reflexivity|vm_compute; reflexivity..]).
  - split; [right; now left|]. split; [now apply K|]. split; [exact I|]. split; [reflexivity|]. split; reflexivity.
  - split; [apply Nat.le_refl|]. split; [now apply Sw|]. intros i o g (_ & _ & G). assert (Q : In i [kept_ 1 two_; kept_ 0 one_]).
    { destruct g; [|exact (proj1 G)|exact (proj1 G)]. destruct G as ((y & ey & ch & c0 & rest & i0 & st' & E & _) & _). discriminate E. }
    destruct Q as [<-|[<-|[]]]; vm_compute; repeat constructor.
  - intros w out g E (_ & _ & M). rewrite E in M. specialize (M (kept_ 1 two_) [] By_window (Sw two_ eq_refl eq_refl _ _ _)). vm_compute in M. lia.
Qed.

(** ** The order by Date (T122) *)
Definition no_cache_ : list field := [(s_cache_control, B "no-cache")].
Definition first_10 := Exch ask_a (mkResp 200 [] (B "one")) 5 10.
Definition next_11 := Exch ask_a (mkResp 200 no_cache_ (B "two")) 5 11.
Definition bare_13 := Exch ask_a (mkResp 304 [] []) 12 13.
Theorem other_rank strict : let Saw := seen_of [first_10; next_11; bare_13] in let past := [Note 13 (Checked ask_a 2 bare_13 []) [kept_ 1 next_11; kept_ 0 first_10]; Note 11 (Took 1 next_11) [kept_ 0 first_10]; Note 10 (Took 0 first_10) []] in
  let c := [kept_ 1 next_11; kept_ 0 first_10] in let out := emit 9 [] in
  run Saw (fun _ _ => False) rl sure no_extensions strict past 13 c /\ Waited past /\ Grant (fun _ _ => False) rl strict past 14 c (Want ask_a 14) seen_at (kept_ 0 first_10) out By_self /\
  ~ AuthorizedReuse Saw (fun _ => False) rl sure (map entry_of c) ask_a (entry_of (kept_ 0 first_10)) seen_at out.
Proof.
  cbv zeta. assert (K : forall x ex, x_ask ex = ask_a -> field_values s_vary (rfields (x_ans ex)) = [] -> Key rl ask_a (kept_ x ex)) by (intros x [q a s g] E F; cbn in E, F; subst q; apply keyed; try (vm_compute; reflexivity); exact F).
  assert (Ki : forall (x : nat) ex, x_ask ex = ask_a -> field_values s_vary (rfields (x_ans ex)) = [] -> HFCacheValidate.initial rl (req_target ask_a) (req_method ask_a) (req_fields ask_a) (record_of ex)).
  { intros x ex E F. destruct (K x ex E F) as (K1 & K2 & K3 & K4 & K5). apply base_only in K1, K2, K3, K4. destruct K2 as [K2 _], K4 as [_ K4]. repeat (split; [assumption|]). exact K5. }
  split; [|split; [|split]].
  - eapply R_step with (t0 := 11); [eapply R_step with (t0 := 10); [eapply R_step with (t0 := 0); [constructor|lia|]|lia|]|lia|]; [apply quiet_store; [reflexivity|reflexivity|vm_compute; reflexivity..]|apply quiet_store; [reflexivity|reflexivity|vm_compute; reflexivity..]|].
    eapply S_checked with (pol := fun _ => raw) (pool := [record_of next_11; record_of first_10]) (hits := []); [reflexivity|reflexivity|repeat split| |].
    + constructor; [reflexivity|cbn; lia|apply use_it; [now apply (Ki 1)|apply use_it; [now apply (Ki 0)|constructor]]|vm_compute; reflexivity|intros s []|reflexivity].
    + apply N_same; [intros []|]. apply N_same; [intros []|constructor].
  - intros t b y ey ch c i st' [Q|[Q|[Q|[]]]] _ J; [|discriminate Q|discriminate Q]. injection Q as _ _ _ _ <- _. destruct J.
  - split; [apply Nat.le_refl|]. split.
    + split; [now apply K|]. split; [reflexivity|]. split; [right; now left|]. split; [reflexivity|]. split; [now apply K|]. split; [reflexivity|]. split; [left; intros arg []|].
      exact (hit_now _ [] 5 ask_a (or_introl eq_refl) (or_introl eq_refl) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
    + intros i o g (_ & _ & G). destruct g.
      * destruct G as ((y & ey & ch & c0 & rest & i0 & st' & E & _) & _). discriminate E.
      * destruct (proj1 (proj2 G)).
      * destruct G as ([<-|[<-|[]]] & _ & (_ & _ & N & _)); [|apply Nat.le_refl]. exfalso. apply base_only in N. destruct (N None ltac:(vm_compute; now left)) as (v & E & _). discriminate E.
  - intros (_ & _ & _ & M). specialize (M (entry_of (kept_ 1 next_11)) (s_resp (refreshed raw [] (record_of next_11) 12 13)) (or_introl eq_refl)). cut (date_value (config rl) (e_st (entry_of (kept_ 1 next_11))) <= date_value (config rl) (e_st (entry_of (kept_ 0 first_10)))); [vm_compute; lia|]. apply M.
    exists tg_a. split; [now apply (K 1)|]. left. apply (By_304 _ _ _ _ _ (entry_of (kept_ 1 next_11)) 2 bare_13). split; [reflexivity|]. split; [repeat split|]. split; [cbn; lia|].
    set (st := record_of next_11). exists [st], (fun _ => raw), [st], [st], [(st, refreshed raw [] st 12 13)], (Slot root_uri st false). split; [reflexivity|]. split; [|now left].
    constructor; [reflexivity|cbn; lia|apply use_it; [now apply (Ki 1)|constructor]|vm_compute; reflexivity|intros s _; apply raw_updates|reflexivity].
Qed.

(** ** What the cache cannot know (T126) *)
Theorem blind : exists Wo Made, True_made Wo 2027 Made /\ Plain_world Wo /\ Strong_world Wo /\ (forall z ez, In (z, ez) [(1, wrote_); (0, early_); (2, slow_304)] -> Owned Made (fun _ => True) z ez) /\
  forall g q, 9 <= g -> exists r', Wo g q = Some r' /\ sh_body r' <> sh_body old_.
Proof.
  apply no_evidence; [reflexivity|cbn; lia|discriminate|vm_compute; discriminate|]. intros z ez [I|[I|[]]]; injection I as <- <-; (split; [cbn; lia|]; split; [cbn; lia|]).
  - split; [|discriminate]. intros _ _. exists old_. split; [reflexivity|]. split; [now apply tells_old|reflexivity].
  - split; [discriminate|]. intros _. exists old_. split; [reflexivity|]. split; [now apply tells_old|exact ask_if_right].
Qed.
