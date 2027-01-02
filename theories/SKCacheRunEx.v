(** * SK-Q7-E3-B (file SKCacheRunEx): what the guarantees of a cache with a
      history say, and what they do not

    - [asked_again]: a cache stores a response, and a 304 confirms it: this
      is a run of [SKCacheRun], for any two exchanges that fit
      ([Plain_pair]).  The witnesses of the three versions use it;
    - [stored_after_write] (T117): the response was made before a write and
      comes after it.  The cache keeps every rule here and uses it, as RFC
      9111 §4.4 is of what is stored when the write is answered;
    - [lifted_after_write] (T117): the same with a 304 that was on its way.
      If any 304 lifts the mark, the old content is used as fresh; if it has
      to be the answer to a later request ([strict]), it is not;
    - [not_this_cache] (T113): [SKReuse.Confirms] can be met with a database
      that the cache never had.  The same 304, in a run, changes nothing.

    The exchanges of the two witnesses on writes are given with their times,
    and are not on a connection.  These are executions of the model; nothing
    here is about a program.  No axiom. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import FSEarly Bytes Abnf Grammar Spec HFUri HFOrigin HFH2Push HFH2Control HFXH2Unit HFXH2Wire HFXH2Free HFXH2Ex QABound TRHop TRCommon TRFreeTwo TRFreeRun TRUnits2 TRMade2 TRMade2Ex TRRelay FSH2Local FSH2Conf FSH2Msg FSH2Use FSH2Resp SKH2Push SKH2PushDuty SKH2PushEx SKH2PushServe SKH2PushServeEx FS23H2 FS23Nine FS23Trust SKH2Push23 SKH2Push23Ex SKReuse SKReuseSD SKReuseEx SKCacheRun SKCacheLink.
From FvHttp Require Import TRGate TRTalk TRLink FSPush23 FS23H2Old FSPush23Ex.
From FvHttp Require HFContext HFMethod Conditional Cache CacheMore HFH2Frames HFH2Fields HFH2Message FSH3Push SKH2Reach HFCacheRange HFCacheRangeHeaders HFCacheRangeEx HFCacheRangeInvalidation HFCacheValidate HFCacheValidateRequest HFCacheValidateUpdate HFCacheAge HFCacheAgeFresh HFCacheAgeServe HFCacheAgeEx HFCachePolicyStore HFCachePolicyUse HFCachePolicyEx HFCacheReview.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Import Conditional Cache CacheMore HFContext HFCacheValidate HFCacheValidateUpdate HFCacheRangeInvalidation HFCacheRangeEx HFCachePolicyStore HFCachePolicyUse HFCachePolicyEx HFCacheAge HFCacheAgeFresh HFCacheAgeServe HFCacheAgeEx.
Local Abbreviation len := List.length.
Local Abbreviation TReq := FSH3Push.TReq.
Local Abbreviation lims := (fun _ : endpoint => lim).
Local Abbreviation tops := (fun _ : endpoint => HFXH2Ex.top).
Local Abbreviation conn := TRMade2.conn.
Local Abbreviation base := HFH2Fields.base.

Lemma same_rl u v : same_target rl u v -> u = v. Proof. intros H. exact H. Qed.
Lemma no_sure : forall fs, sure fs = false. Proof. reflexivity. Qed.

(** ** One response, and a 304 that confirms it *)
Record Plain_pair (a1 a2 : exch) (tg : ident) : Prop := Plain_pair_ {
  pp_target : target_of (x_ask a1) = Some tg;
  pp_get : req_method (x_ask a1) = s_GET;
  pp_ok : status (x_ans a1) = 200;
  pp_304 : status (x_ans a2) = 304;
  pp_ask : HFCacheValidateRequest.conditions_only (x_ask a1) (x_ask a2);
  pp_free : Cache.has d_no_store (cc (rfields (x_ans a1))) = false /\ Cache.has d_no_store (cc (req_fields (x_ask a1))) = false /\ Cache.has d_must_understand (cc (rfields (x_ans a1))) = false;
  pp_free' : Cache.has d_no_store (cc (rfields (x_ans a2))) = false;
  pp_vary : field_values s_vary (rfields (x_ans a1)) = [];
  pp_hit : targets (config rl) sure (rfields (x_ans a2)) [record_of a1] [record_of a1];
  pp_new : let st' := refreshed raw (rfields (x_ans a2)) (record_of a1) (x_sent a2) (x_got a2) in Cache.has d_no_store (cc (s_resp st')) = false /\ Cache.has d_must_understand (cc (s_resp st')) = false /\ field_values s_vary (s_resp st') = [] }.
Section Two.
Context {X : Type}.
Variables (Saw : X -> exch -> Prop) (Window : X -> nat -> Prop) (strict : bool) (x1 x2 : X) (a1 a2 : exch) (tg : ident) (t : nat).
Hypothesis P : Plain_pair a1 a2 tg.
Hypothesis S1 : Saw x1 a1.
Hypothesis S2 : Saw x2 a2.
Hypothesis Times : x_got a1 <= x_got a2 /\ x_sent a2 <= x_got a2 /\ x_got a2 <= t.
Definition first_item : @item X := Item (Slot tg (record_of a1) false) (rbody (x_ans a1)) x1 a1 [] 0.
Definition new_st : stored := refreshed raw (rfields (x_ans a2)) (record_of a1) (x_sent a2) (x_got a2).
Definition next_item : @item X := renewed strict x2 a2 first_item new_st.
Definition two_notes : list note := [Note (x_got a2) (Checked (x_ask a1) x2 a2 [(record_of a1, new_st)]) [first_item]; Note (x_got a1) (Took x1 a1) []].
Theorem asked_again : run Saw Window rl sure no_extensions strict two_notes (x_got a2) [next_item] /\ Leave Window rl strict two_notes t [next_item] (x_ask a1) first_item (s_resp new_st) (Checked_ (x_got a2) x2) /\ Full_get first_item.
Proof.
  destruct P as [Tg Gt Ok Nm Co (F1 & F2 & F3) F4 Va Hi (F5 & F6 & F7)], Times as (T1 & T2 & T3).
  assert (K0 : forall b, req_target b = req_target (x_ask a1) -> req_method b = s_GET -> key_matches standard rl (req_target b) (req_method b) (req_fields b) (record_of a1)) by (intros b U M; apply SKReuseEx.key_ok; [exact U|exact M|exact Gt|exact Va]).
  pose proof Co as (Cm & Ct & _). split; [|split; [|split; [exact Ok|exact Gt]]].
  - eapply R_step; [|exact T1|].
    + eapply R_step; [constructor|lia|]. eapply (S_took _ _ _ _ _ _ _ _ _ _ _ []); [exact S1|reflexivity| |].
      * unfold Swept. rewrite Tg. exists []. constructor.
      * right. exists first_item. split; [|reflexivity]. exists tg, client, raw, false, False, no_ranges, (HFCacheRangeHeaders.store_headers raw (rfields (x_ans a1))). split; [exact Tg|]. split; [|reflexivity]. apply plain_store; auto.
    + eapply S_checked with (pol := fun _ => raw) (pool := [record_of a1]) (hits := [record_of a1]); [exact S2|reflexivity|exact Co| |].
      * constructor; [exact Nm|exact T2| |exact Hi|intros s _; apply raw_updates|reflexivity]. cbn [map it_st it_slot first_item value]. apply use_it; [|constructor].
        destruct (K0 (x_ask a2)) as (K1 & K2 & K3 & K4 & K5); [congruence|congruence|]. apply base_only in K1, K2, K3, K4. destruct K2 as [K2 _], K4 as [_ K4]. repeat (split; [assumption|]). exact K5.
      * apply N_new; [now left| |constructor]. exists client, raw, false, False, false, False, (HFCacheRangeHeaders.store_headers raw (s_resp new_st)).
        destruct (ordinary_release local_cache (mkSt [] s_GET [] 304 (rfields (x_ans a2)) 0 0) F4 ltac:(reflexivity)) as (D & N & _).
        split; [exact Nm|]. split; [exact D|]. split; [exact N|]. split; [apply local_headers|]. split; [apply raw_keeps|]. split; [reflexivity|]. apply plain_admits; auto.
  - exists a2, [(record_of a1, new_st)], [first_item], new_st. split; [now left|]. split; [now left|]. split; [apply K0; auto|]. split; [now left|]. split; [reflexivity|]. intros i' st'' [<-|[]] [Q|[]]. injection Q as <-. apply Nat.le_refl.
Qed.
End Two.

(** ** What was on its way when the write was done (T117) *)
Definition own_tag : etag := mkEtag false (B "x").
Definition old_ : shown := Show (mkRep true (Some own_tag) None false) (B "hi").
Definition new_ : shown := Show (mkRep true (Some (mkEtag false (B "y"))) None false) (B "new").
(** A resource that is written at the time [w]. *)
Definition written (w : nat) : world := fun t _ => Some (if t <? w then old_ else new_).
Lemma written_plain w : Plain_world (written w). Proof. intros t q q' _. reflexivity. Qed.
Lemma written_strong w : Strong_world (written w).
Proof. intros t t' q q' r r' e _ [= <-] [= <-]. destruct (t <? w), (t' <? w); cbn; unfold tag_is; cbn; intros A B' _; congruence || (rewrite <- A in B'; discriminate B'). Qed.
Lemma tag_read : CacheMore.resp_etag the_tag = Some own_tag. Proof. vm_compute. reflexivity. Qed.
Lemma ask_if_right : eval_pre (req_method ask_if) (sh_rep old_) (parse_conds 2027 (req_fields ask_if)) = PNotModified. Proof. vm_compute. reflexivity. Qed.

Definition put_ : request := mkRequest (B "PUT") (B "http://a/") (2, 0) [] (B "new") [].
Definition seen_of (l : list exch) (x : nat) (ex : exch) : Prop := nth_error l x = Some ex.
Lemma hit_now u hs sent b : hs = [] \/ hs = the_tag -> sent = 5 \/ sent = 7 -> req_method b = s_GET -> req_fields b = [] ->
  exists v life, direct standard (evidence seen_at) (freshness_policy seen_at) (config rl) (req_fields b) (mkSt u s_GET [] 200 hs sent 10) (at_time seen_at) (age_model seen_at) (wishes seen_at) v life (emit (N.of_nat (14 - sent)) hs).
Proof.
  intros H T M G. rewrite G. exists 0%N, (Estimated 21%N). destruct H as [->| ->], T as [-> | ->].
  all: apply ordinary_hit; constructor.
  all: try exact I; try reflexivity; try (split; [reflexivity|apply ordinary_date; reflexivity]); try (split; discriminate); try apply optional_preferences; try (rewrite one_age; reflexivity); try (split; [reflexivity|]; split; [intros Q; discriminate Q|left; reflexivity]).
  all: try (change (Estimated 21%N) with (Estimated (cap (arithmetic local_policy) 21%N)); apply (heuristic_lifetime local_policy _ _ _ 21%N); [reflexivity|left; reflexivity]).
Qed.

(** The write is answered at 9.  The response was made at 6 and comes at 10;
    or the 304 was made at 7 and comes at 10. *)
Definition wrote_ := Exch put_ (mkResp 204 [] []) 8 9.
Definition slow_ := Exch ask_a (mkResp 200 the_tag (B "hi")) 5 10.
Definition early_ := Exch ask_a (mkResp 200 the_tag (B "hi")) 5 6.
Definition slow_304 := Exch ask_if (mkResp 304 the_tag []) 7 10.
Definition made_at (l : list (exch * nat)) (q : request) (g : nat) (a : resp) : Prop := exists ex, In (ex, g) l /\ q = x_ask ex /\ a = x_ans ex.
Definition late_store := [(wrote_, 8); (slow_, 6)].
Definition late_304 := [(early_, 6); (wrote_, 8); (slow_304, 7)].
Lemma made_true l : (forall ex g, In (ex, g) l -> True_at (written 8) 2027 g (x_ask ex) (x_ans ex)) -> True_made (written 8) 2027 (made_at l).
Proof. intros H q g a (ex & I & -> & ->). exact (H _ _ I). Qed.
Lemma tells_old a : rfields a = the_tag -> Tells old_ a. Proof. intros E e T. rewrite E, tag_read in T. injection T as <-. reflexivity. Qed.
Lemma wrote_true : True_at (written 8) 2027 8 put_ (mkResp 204 [] []). Proof. split; discriminate. Qed.
Lemma first_true g : g < 8 -> True_at (written 8) 2027 g ask_a (mkResp 200 the_tag (B "hi")).
Proof. intros L. apply Nat.ltb_lt in L. split; [|discriminate]. intros _ _. exists old_. unfold written. rewrite L. split; [reflexivity|]. split; [now apply tells_old|reflexivity]. Qed.
Lemma again_true g : g < 8 -> True_at (written 8) 2027 g ask_if (mkResp 304 the_tag []).
Proof. intros L. apply Nat.ltb_lt in L. split; [discriminate|]. intros _. exists old_. unfold written. rewrite L. split; [reflexivity|]. split; [now apply tells_old|exact ask_if_right]. Qed.
Lemma owned_of l Ab : forall x ex, seen_of (map fst l) x ex -> (forall ex g, In (ex, g) l -> x_sent ex <= g <= x_got ex) -> Owned (made_at l) Ab x ex.
Proof. intros x ex H T. apply nth_error_In, in_map_iff in H as ([ex' g] & <- & I). destruct (T _ _ I). exists g. split; [exists ex'; auto|]. split; [assumption|auto]. Qed.
Definition tg_a : ident := match target_of ask_a with Some t => t | None => root_uri end.
Lemma put_done : Unsafe_done no_extensions wrote_ tg_a.
Proof. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|cbn; lia]. Qed.

(** The write has ended, and the cache knows of it; then an answer comes that
    was on its way, is stored, and is used.  Each rule is kept, the origin
    says the truth, and every exchange is as it was made. *)
Definition slow_item : @item nat := Item (Slot tg_a (record_of slow_) false) (B "hi") 1 slow_ [] 0.
Theorem stored_after_write strict : let Saw := seen_of (map fst late_store) in let past := [Note 10 (Took 1 slow_) []; Note 9 (Took 0 wrote_) []] in
  run Saw (fun _ _ => False) rl sure no_extensions strict past 10 [slow_item] /\ Leave (fun _ _ => False) rl strict past 14 [slow_item] ask_a slow_item (emit 9 the_tag) (Direct_ seen_at) /\
  Unsafe_done no_extensions wrote_ tg_a /\ True_made (written 8) 2027 (made_at late_store) /\ (forall x ex, Saw x ex -> Owned (made_at late_store) (fun _ => True) x ex) /\
  it_body slow_item = B "hi" /\ forall t, 8 <= t -> written 8 t ask_a = Some new_.
Proof.
  cbv zeta. split; [|split; [|split; [exact put_done|split; [|split; [|split; [reflexivity|]]]]]].
  - eapply R_step with (t0 := 9); [eapply R_step with (t0 := 0); [constructor|lia|]|lia|].
    + eapply (S_took _ _ _ _ _ _ _ _ _ _ _ []); [reflexivity|reflexivity| |now left]. unfold Swept. destruct (target_of _); [exists []; constructor|reflexivity].
    + eapply (S_took _ _ _ _ _ _ _ _ _ _ _ []); [reflexivity|reflexivity| |]; [unfold Swept; destruct (target_of _); [exists []; constructor|reflexivity]|]. right. exists slow_item. split; [|reflexivity].
      exists tg_a, client, raw, false, False, no_ranges, (HFCacheRangeHeaders.store_headers raw the_tag). split; [vm_compute; reflexivity|]. split; [|reflexivity]. apply plain_store; vm_compute; reflexivity.
  - split; [reflexivity|]. split; [now left|]. split; [|intros i' o' [<-|[]] _; apply Nat.le_refl]. split; [apply SKReuseEx.key_ok; vm_compute; reflexivity|]. split; [reflexivity|]. split; [left; intros arg []|].
    exact (hit_now _ the_tag 5 ask_a (or_intror eq_refl) (or_introl eq_refl) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
  - apply made_true. intros ex g [Q|[Q|[]]]; injection Q as <- <-; [exact wrote_true|apply first_true; lia].
  - intros x ex H. apply owned_of; [exact H|]. intros ex' g [Q|[Q|[]]]; injection Q as <- <-; cbn; lia.
  - intros t L. unfold written. apply Nat.ltb_ge in L. now rewrite L.
Qed.

(** The 304 that was on its way.  Where any 304 makes valid again what a write
    made invalid ([strict] is [false]), the old content is used as fresh;
    where the 304 has to be asked for since, it is not. *)
Definition early_item : @item nat := Item (Slot tg_a (record_of early_) false) (B "hi") 0 early_ [] 0.
Definition lifted_st : stored := refreshed raw the_tag (record_of early_) 7 10.
Definition lifted_item (strict : bool) : @item nat := renewed strict 2 slow_304 (marked 9 early_item) lifted_st.
Theorem lifted_after_write strict : let Saw := seen_of (map fst late_304) in
  let past := [Note 10 (Checked ask_a 2 slow_304 [(record_of early_, lifted_st)]) [marked 9 early_item]; Note 9 (Took 1 wrote_) [early_item]; Note 6 (Took 0 early_) []] in
  run Saw (fun _ _ => False) rl sure no_extensions strict past 10 [lifted_item strict] /\ it_off (lifted_item strict) = strict /\
  (strict = false -> Leave (fun _ _ => False) rl strict past 14 [lifted_item strict] ask_a (lifted_item strict) (emit 7 the_tag) (Direct_ seen_at)) /\
  (strict = true -> forall b t obs out, ~ Leave (fun _ _ => False) rl strict past t [lifted_item strict] b (lifted_item strict) out (Direct_ obs)) /\
  True_made (written 8) 2027 (made_at late_304) /\ (forall x ex, Saw x ex -> Owned (made_at late_304) (fun _ => True) x ex) /\ it_body (lifted_item strict) = B "hi".
Proof.
  cbv zeta. split; [|split; [destruct strict; reflexivity|split; [|split; [|split; [|split; [|reflexivity]]]]]].
  - eapply R_step with (t0 := 9); [eapply R_step with (t0 := 6); [eapply R_step with (t0 := 0); [constructor|lia|]|lia|]|lia|].
    + eapply (S_took _ _ _ _ _ _ _ _ _ _ _ []); [reflexivity|reflexivity| |]; [unfold Swept; destruct (target_of _); [exists []; constructor|reflexivity]|]. right. exists early_item. split; [|reflexivity].
      exists tg_a, client, raw, false, False, no_ranges, (HFCacheRangeHeaders.store_headers raw the_tag). split; [vm_compute; reflexivity|]. split; [|reflexivity]. apply plain_store; vm_compute; reflexivity.
    + eapply (S_took _ _ _ _ _ _ _ _ _ _ _ [marked 9 early_item]); [reflexivity|reflexivity| |now left]. unfold Swept. replace (target_of (x_ask wrote_)) with (Some tg_a) by (vm_compute; reflexivity). exists []. apply W_mark; [|constructor]. apply always_target. vm_compute. reflexivity.
    + eapply S_checked with (pol := fun _ => raw) (pool := [record_of early_]) (hits := [record_of early_]); [reflexivity|reflexivity| | |].
      * repeat (split; [reflexivity|]). intros n N. change (field_values n [(B "if-none-match", SKH2Reach.tag_)] = field_values n []). unfold field_values. cbn [filter map]. destruct (bytes_eqb _ _) eqn:E; [|reflexivity]. destruct N. apply bytes_eqb_eq in E. vm_compute in E |- *. subst n. tauto.
      * constructor; [reflexivity|cbn; lia| |vm_compute; reflexivity|intros s _; apply raw_updates|reflexivity]. apply use_it; [|constructor].
        pose proof (SKReuseEx.key_ok (req_target ask_if) (req_method ask_if) (req_fields ask_if) (record_of early_) eq_refl eq_refl eq_refl eq_refl) as (K1 & K2 & K3 & K4 & K5). apply base_only in K1, K2, K3, K4. destruct K2 as [K2 _], K4 as [_ K4]. repeat (split; [assumption|]). exact K5.
      * apply N_new; [now left| |constructor]. exists client, raw, false, False, false, False, (HFCacheRangeHeaders.store_headers raw (s_resp lifted_st)).
        destruct (ordinary_release local_cache (mkSt [] s_GET [] 304 the_tag 0 0) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as (D & N & _).
        split; [reflexivity|]. split; [exact D|]. split; [exact N|]. split; [apply local_headers|]. split; [apply raw_keeps|]. split; [reflexivity|]. apply plain_admits; vm_compute; reflexivity.
  - intros ->. split; [reflexivity|]. split; [now left|]. split; [|intros i' o' [<-|[]] _; apply Nat.le_refl]. split; [apply SKReuseEx.key_ok; vm_compute; reflexivity|]. split; [reflexivity|]. split; [left; intros arg []|].
    exact (hit_now _ the_tag 7 ask_a (or_intror eq_refl) (or_intror eq_refl) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
  - intros -> b t obs out (_ & _ & (_ & O & _) & _). discriminate O.
  - apply made_true. intros ex g [Q|[Q|[Q|[]]]]; injection Q as <- <-; [apply first_true; lia|exact wrote_true|apply again_true; lia].
  - intros x ex H. apply owned_of; [exact H|]. intros ex' g [Q|[Q|[Q|[]]]]; injection Q as <- <-; cbn; lia.
Qed.

(** ** A cache that is not the real one (T113) *)
(** A 304 without a validator says something of a stored response only if it
    is the only one that it can be about.  The cache has two.
    [SKReuse.Confirms] may take a cache with one of them. *)
Definition bare_ (b : bytes) (got : nat) := Exch ask_a (mkResp 200 [] b) 5 got.
Definition bare_304 := Exch ask_a (mkResp 304 [] []) 11 12.
Theorem not_this_cache : let Saw := seen_of [bare_ (B "one") 9; bare_ (B "two") 10; bare_304] in let st := record_of (bare_ (B "one") 9) in let st' := refreshed raw [] st 11 12 in
  Confirms Saw rl sure ask_a st 2 bare_304 st' /\
  forall W strict past t (c c' : list (@item nat)) changes (i : @item nat), map it_st c = [st; record_of (bare_ (B "two") 10)] -> step Saw W rl sure no_extensions strict past t c (Checked ask_a 2 bare_304 changes) c' -> ~ In (it_st i, st') changes.
Proof.
  cbv zeta. assert (K : forall ex, x_ask ex = ask_a -> rfields (x_ans ex) = [] -> HFCacheValidate.initial rl (req_target ask_a) (req_method ask_a) (req_fields ask_a) (record_of ex)).
  { intros [q a s g] E F. cbn in E, F. subst q. pose proof (SKReuseEx.key_ok (req_target ask_a) (req_method ask_a) (req_fields ask_a) (record_of (Exch ask_a a s g)) eq_refl eq_refl eq_refl ltac:(cbn; rewrite F; reflexivity)) as (K1 & K2 & K3 & K4 & K5). apply base_only in K1, K2, K3, K4. destruct K2 as [K2 _], K4 as [_ K4]. repeat (split; [assumption|]). exact K5. }
  split.
  - split; [reflexivity|]. split; [repeat split|]. split; [cbn; lia|]. set (st := record_of (bare_ (B "one") 9)). exists [st], (fun _ => raw), [st], [st], [(st, refreshed raw [] st 11 12)], (Slot root_uri st false). split; [reflexivity|]. split; [|now left].
    constructor; [reflexivity|cbn; lia|apply use_it; [now apply K|constructor]|vm_compute; reflexivity|intros s _; apply raw_updates|reflexivity].
  - intros W strict past t c c' changes i E S I. inversion S as [|? ? ? pol pool hits ? ? _ _ _ V _| |]; subst. destruct V as [_ _ Ca Tg _ ->]. rewrite E in Ca. inversion Ca as [|? ? ys1 _ Ca1|? ? ? N _]; subst; [|exact (N (K (bare_ (B "one") 9) eq_refl eq_refl))]. inversion Ca1 as [|? ? ys2 _ Ca2|? ? ? N _]; subst; [|exact (N (K (bare_ (B "two") 10) eq_refl eq_refl))]. inversion Ca2; subst.
    replace hits with (@nil stored) in I by (symmetry; exact Tg). destruct I.
Qed.
