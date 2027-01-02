(** * SK-Q7-E3-A (file SKReuseEx): stored responses and HTTP/2 connections

    One connection at a time; a name is that of a stream.

    On [SKH2Reach.held_c]: a GET, a response with an entity tag, the GET
    again with If-None-Match, a 304.
    - [checked_reuse]: each response is used for its own request, and the
      stored content is read for the second: every prefix is [Trusted_of],
      and RFC 9111 gives leave.  The same reading put down as a second use of
      the octets ([held_twice]) is a desync;
    - [crossed_304]: the same octets, but the response on stream 3 was made
      for the request on stream 1.  The cache sees no difference and has the
      same leave, and the connection is a desync.  With [Honest] and strong
      tags the content need not be the one that is given as current: so
      [reuse_current] cannot do without the verdict.  No more than that:
      [Honest] asks nothing of this 304, whose own request has no condition;
      what is current is given by [now_], with no history of the resource;

    On [SKH2PushEx.push_c]:
    - [pushed_reuse]: the content of stream 2, used for the promised request
      and stored, answers a later request for the same target that is never
      sent.  Trusted, with leave;
    - [pushed_refused]: for another target there is no leave, whatever is
      observed, on the same connection with the same verdict.  So the verdict
      does not do without the leave.

    On [SKH2Push23Ex.gap_c]:
    - [gap_unbooked]: trusted, but what the client has of streams 1 and 2 was
      not taken for their requests: no entry rests on it.

    The times of an exchange are not in the connection and are chosen here.
    No axiom. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import FSEarly Bytes Abnf Grammar Spec HFUri HFH2Push HFH2Control HFXH2Unit HFXH2Wire HFXH2Free HFXH2Ex QABound TRHop TRCommon TRFreeTwo TRFreeRun TRUnits2 TRMade2 TRMade2Ex TRRelay FSH2Local FSH2Conf FSH2Msg FSH2Use FSH2Resp SKH2Push SKH2PushDuty SKH2PushEx SKH2PushServe SKH2PushServeEx FS23H2 FS23Nine FS23Trust SKH2Push23 SKH2Push23Ex SKReuse SKReuseSD.
From FvHttp Require Import TRGate TRTalk FSPush23 FS23H2Old FSPush23Ex.
From FvHttp Require HFContext Conditional Cache CacheMore HFH2Frames HFH2Fields HFH2Message FSH3Push SKH2Reach SKH2Duty HFCacheRange HFCacheRangeHeaders HFCacheRangeEx HFCacheRangeInvalidation HFCacheValidate HFCacheValidateRequest HFCacheValidateUpdate HFCacheAge HFCacheAgeFresh HFCacheAgeServe HFCacheAgeEx HFCachePolicyStore HFCachePolicyUse HFCachePolicyEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation lims := (fun _ : endpoint => lim).
Local Abbreviation tops := (fun _ : endpoint => HFXH2Ex.top).
Local Abbreviation TReq := FSH3Push.TReq.
Local Abbreviation TPush := FSH3Push.TPush.
Local Abbreviation conn := TRMade2.conn.
Local Abbreviation base := HFH2Fields.base.
Import Conditional Cache CacheMore HFCacheValidate HFCacheAge HFCacheAgeFresh HFCacheAgeServe HFCacheRangeEx HFCacheAgeEx HFCachePolicyStore HFCachePolicyUse HFCachePolicyEx.

(** ** Reading and taking, by computation *)
Definition octets (t : list rev2) (i : nat) : list nat := flat_map (fun m => flat_map (fun f => seq (fst f) (snd f - fst f)) (m_fr m)) (mess_of false (TRFreeTwo.own i (took2 (conn t) false))).
Definition takenb (t : list rev2) (p i : nat) : bool := existsb (fun e => match e with RTake p' n => (p' =? p) && (n =? i) | _ => false end) t.
Lemma octets_are t i p : Octs2 (lift t) i p <-> In p (octets t i).
Proof.
  unfold Octs2, octets. rewrite lift_conn. split.
  - intros (m & a & z & I & J & L). apply in_flat_map. exists m. split; [exact I|]. apply in_flat_map. exists (a, z). split; [exact J|]. cbn [fst snd]. apply in_seq. lia.
  - intros H. apply in_flat_map in H as (m & I & H). apply in_flat_map in H as ([a z] & J & H). cbn [fst snd] in H. apply in_seq in H. exists m, a, z. split; [exact I|]. split; [exact J|lia].
Qed.
Lemma taken_is t p i : takenb t p i = true <-> Takes t p i.
Proof.
  unfold takenb, Takes. rewrite existsb_exists. split; [intros (e & I & E)|intros I; exists (RTake p i); split; [exact I|now rewrite !Nat.eqb_refl]].
  destruct e; try discriminate E. apply andb_true_iff in E as [E1 E2]. apply Nat.eqb_eq in E1 as ->, E2 as ->. exact I.
Qed.
Lemma booked_ok t i : forallb (fun p => takenb t p i) (octets t i) = true -> Booked2 (lift t) i.
Proof. intros H p O. apply octets_are in O. apply (proj1 (forallb_forall _ _) H) in O. apply lift_use, taken_is. exact O. Qed.
Lemma unbooked_ok t i p : existsb (Nat.eqb p) (octets t i) = true -> takenb t p i = false -> ~ Booked2 (lift t) i.
Proof.
  intros H N B. apply existsb_exists in H as (q & I & E). apply Nat.eqb_eq in E as <-. specialize (B p (proj2 (octets_are t i p) I)). apply lift_takes in B as (n & E & T). apply lane_inj in E as <-. apply taken_is in T. congruence.
Qed.
Lemma use_at t p i x : x = lane i -> takenb t p i = true -> Takes2 (lift t) p x.
Proof. intros -> H. apply lift_use, taken_is. exact H. Qed.
Lemma first_use t i b : forallb (fun p => negb (takenb t p i)) (seq 0 b) = true -> forall p, Takes2 (lift t) p (lane i) -> b <= p.
Proof.
  intros A p T. apply lift_takes in T as (n & Q & T). apply lane_inj in Q as <-. apply taken_is in T. destruct (le_lt_dec b p) as [L|L]; [exact L|].
  specialize (proj1 (forallb_forall _ _) A p ltac:(apply in_seq; lia)) as H. cbv beta in H. rewrite T in H. discriminate H.
Qed.
Definition at_ (i : nat) : unit * nat := (tt, code2 (lane i)).
Local Abbreviation Logs t := (Logged2 (fun _ : unit => lift t)).
Lemma logs_ok t i ex : Saw2 (lift t) i ex -> forallb (fun p => takenb t p i) (octets t i) = true -> Logs t (at_ i) ex.
Proof. intros S B. exists i. split; [reflexivity|]. split; [exact S|exact (booked_ok _ _ B)]. Qed.

(** ** The cache: private, of GET, with no extension *)
Definition rl := test_rules local_cache.
Definition sure : list field -> bool := fun _ => false.
Definition seen_at := Observed no_extra local_policy 14%N Corrected ignore_preferences.
Lemma plain_admits st kept : s_req_method st = s_GET -> s_status st = 200 -> Cache.has d_no_store (cc (s_resp st)) = false -> Cache.has d_no_store (cc (s_req st)) = false ->
  Cache.has d_must_understand (cc (s_resp st)) = false -> admission client standard rl st kept false False.
Proof.
  intros M S N N' U. unfold admission. rewrite !base_only. split; [now apply get_ok|]. split; [lia|]. split; [unfold status_rule; rewrite S, U; split; [intros [E|[E|E]]; discriminate E|discriminate]|].
  split; [now apply ordinary_release|]. split; [apply local_headers|]. split; [apply private_grants|]. right. right. right. right. left. rewrite S. cbn. tauto.
Qed.
Definition no_ranges : HFCacheRange.capability := HFCacheRange.Cap false false (fun _ => false).
Lemma plain_store ex : req_method (x_ask ex) = s_GET -> HFContext.status (x_ans ex) = 200 -> Cache.has d_no_store (cc (HFContext.rfields (x_ans ex))) = false -> Cache.has d_no_store (cc (req_fields (x_ask ex))) = false ->
  Cache.has d_must_understand (cc (HFContext.rfields (x_ans ex))) = false ->
  store client standard rl (record_of ex) raw false False no_ranges (x_ask ex) (x_ans ex) true (Some (HFCacheRangeHeaders.store_headers raw (HFContext.rfields (x_ans ex)), None)).
Proof. intros M S N N' U. apply (Save client standard rl (record_of ex)); [repeat split|cbn; lia|apply raw_keeps|now apply plain_admits|reflexivity|cbn; lia]. Qed.
Lemma key_ok u m q st : u = s_uri st -> m = s_GET -> s_req_method st = s_GET -> field_values s_vary (s_resp st) = [] -> key_matches standard rl u m q st.
Proof.
  intros U M G V. unfold key_matches. rewrite !base_only. split; [exact U|]. rewrite M. split; [split; [left; unfold method_ok; rewrite G; reflexivity|intros _; left; unfold method_ok; rewrite G; reflexivity]|].
  assert (E : vary_names (s_resp st) = []) by (unfold vary_names; rewrite V; reflexivity).
  split; [split; [rewrite E; intros H; contradiction|rewrite E; intros n I; contradiction]|]. split; [apply private_grants|exact I].
Qed.

(** ** A 304 *)
Import SKH2Reach.
Definition kept_by (src : nat) : list rev2 := let a := length (run_ asks_a) in let b := length (run_ asks_b) in
  label lane3 [] (firstn a held_c) ++ RMake (Some 1) :: label lane3 (firstn a held_c) (firstn (b - a) (skipn a held_c)) ++
  RMake (Some src) :: label lane3 (firstn b held_c) (skipn b held_c) ++ use 24 50 1 ++ use 50 61 3.
Definition right_ := kept_by 3.
Definition cross_ := kept_by 1.
(** The stored content for the second request, put down as a use. *)
Definition twice_ := right_ ++ use 48 50 3.
Lemma held_pconf v r : PConf v r lims tops held_c.
Proof.
  assert (C : FSH2Conf.Conf v r lims tops held_c) by (destruct (proj1 (held2_viol v r)) as [[_ C] _]; replace (conn held2) with held_c in C by (vm_compute; reflexivity); exact C).
  apply pconf_old; [|exact C]. assert (Q : forallb (fun e => negb (promise_ev e) && negb (opens_promise e)) held_c = true) by (vm_compute; reflexivity).
  intros e I. apply (proj1 (forallb_forall _ _) Q) in I. apply andb_true_iff in I as [A B']. apply negb_true_iff in A, B'. exact (conj A B').
Qed.
Lemma held_any t v r : pgo true [] ist0 t = true -> conn t = held_c -> PConf21 v r lims tops t.
Proof. intros G E. exact (goes_pconf t _ v r G E (held_pconf v r)). Qed.
Definition the_tag : list field := [(B "etag", tag_)].
Definition ask_a := ask_of (B "GET") (get_by (B "a")) [].
Definition ask_if := ask_of (B "GET") again [].
Definition ex_a := Exch ask_a (HFContext.mkResp 200 the_tag (B "hi")) 5 10.
Definition ex_if := Exch ask_if (HFContext.mkResp 304 the_tag []) 11 12.
Lemma saw_a h : hconn h = held_c -> Saw2 h 1 ex_a.
Proof.
  intros E. exists (B "GET"), (get_by (B "a")), [], 200, (tagged (B "200")). rewrite E. split; [|split; [|split; [reflexivity|vm_compute; reflexivity]]].
  - change (HFH2Message.request base (B "GET") (get_by (B "a")) (said_on Client 1 held_c) /\ [] = HFH2Message.body (said_on Client 1 held_c)). replace (said_on Client 1 held_c) with [HFH2Frames.Head true (get_by (B "a"))] by (vm_compute; reflexivity). split; [apply get_request; auto|reflexivity].
  - replace (heard_on Client 1 held_c) with [HFH2Frames.Head false (tagged (B "200")); HFH2Frames.Chunk true (B "hi")] by (vm_compute; reflexivity). apply tagged_ok.
Qed.
Lemma saw_if h : hconn h = held_c -> Saw2 h 3 ex_if.
Proof.
  intros E. exists (B "GET"), again, [], 304, (tagged (B "304")). rewrite E. split; [|split; [|split; [reflexivity|vm_compute; reflexivity]]].
  - change (HFH2Message.request base (B "GET") again (said_on Client 3 held_c) /\ [] = HFH2Message.body (said_on Client 3 held_c)). replace (said_on Client 3 held_c) with [HFH2Frames.Head true again] by (vm_compute; reflexivity). split; [|reflexivity].
    split; [exact again_valid|]. exists true, []. split; [reflexivity|]. split; [reflexivity|]. intros n [N _]. exfalso. apply N. reflexivity.
  - replace (heard_on Client 3 held_c) with [HFH2Frames.Head true (tagged (B "304"))] by (vm_compute; reflexivity). exact not_modified.
Qed.
(** The stored response, and as the 304 updates it. *)
Definition stored_a : stored := record_of ex_a.
Definition fresh_a : stored := HFCacheValidateUpdate.refreshed raw the_tag stored_a 11 12.
Definition entry_a : @entry (unit * nat) := Entry stored_a (B "hi") (at_ 1) [] false.
Definition entry_b : @entry (unit * nat) := Entry fresh_a (B "hi") (at_ 1) [at_ 3] false.
Lemma confirms_a t : Logs t (at_ 3) ex_if -> Confirms (Logs t) rl sure ask_a stored_a (at_ 3) ex_if fresh_a.
Proof.
  intros S. split; [exact S|]. split; [|split; [cbn; lia|]].
  - repeat (split; [reflexivity|]). intros n N. change (field_values n [(B "if-none-match", tag_)] = field_values n []). unfold field_values. cbn [filter map]. destruct (bytes_eqb _ _) eqn:E; [|reflexivity]. destruct N. apply bytes_eqb_eq in E. vm_compute in E |- *. subst n. tauto.
  - exists [stored_a], (fun _ => raw), [stored_a], [stored_a], [(stored_a, fresh_a)], (HFCacheRangeInvalidation.Slot root_uri stored_a false). split; [reflexivity|]. split; [|now left]. constructor.
    + reflexivity.
    + cbn. lia.
    + apply HFCacheValidateUpdate.use_it; [|constructor]. pose proof (key_ok (req_target ask_if) (req_method ask_if) (req_fields ask_if) stored_a eq_refl eq_refl eq_refl eq_refl) as (K1 & K2 & K3 & K4 & K5). apply base_only in K1, K2, K3, K4. destruct K2 as [K2 _], K4 as [_ K4]. repeat (split; [assumption|]). exact K5.
    + vm_compute. reflexivity.
    + intros s _. apply raw_updates.
    + reflexivity.
Qed.
Lemma kept_a t : Logs t (at_ 1) ex_a -> Kept (Logs t) rl sure entry_a.
Proof. intros S. refine (K_store _ _ _ _ _ _ _ _ _ _ _ S (plain_store ex_a _ _ _ _ _)); vm_compute; reflexivity. Qed.
(** The updated entry may be kept as well. *)
Lemma kept_b t : Logs t (at_ 1) ex_a -> Logs t (at_ 3) ex_if -> Kept (Logs t) rl sure entry_b.
Proof.
  intros S S'. refine (K_check _ _ _ entry_a _ _ _ _ client raw false False false False _ (kept_a _ S) (confirms_a _ S') _).
  destruct (ordinary_release local_cache (mkSt [] s_GET [] 304 the_tag 0 0) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as (D & N & _).
  split; [reflexivity|]. split; [exact D|]. split; [exact N|]. split; [apply local_headers|]. split; [apply raw_keeps|]. split; [reflexivity|].
  apply plain_admits; vm_compute; reflexivity.
Qed.
Lemma leave_a t W : Logs t (at_ 1) ex_a -> Logs t (at_ 3) ex_if -> AuthorizedReuse (Logs t) W rl sure [entry_a] ask_a entry_a seen_at (s_resp fresh_a).
Proof.
  intros S S'. split; [constructor; [exact (kept_a _ S)|constructor]|]. split; [now left|]. split.
  - exists root_uri. split; [apply key_ok; reflexivity|]. left. exact (By_304 (Logs t) W rl sure ask_a entry_a (at_ 3) ex_if fresh_a (confirms_a _ S')).
  - intros e' out' [<-|[]] _. apply Nat.le_refl.
Qed.
Lemma held_logs t : conn t = held_c -> forallb (fun p => takenb t p 1) (octets t 1) = true -> forallb (fun p => takenb t p 3) (octets t 3) = true -> Logs t (at_ 1) ex_a /\ Logs t (at_ 3) ex_if.
Proof. intros E B1 B3. split; (apply logs_ok; [|assumption]); [apply saw_a|apply saw_if]; exact (eq_trans (lift_conn _) E). Qed.

(** Each response for its own request, and the stored content read for the
    second.  The entry, as updated, can answer for it again. *)
Theorem checked_reuse v r : HConf v r lims tops (lift right_) /\ hconn (lift right_) = held_c /\ By_lane2 (lift right_) /\ Serves2 (lift right_) /\
  (forall ru cc sc x y, lift right_ = x ++ y -> Trusted_of ru cc sc Http2 x) /\
  AuthorizedReuse (Logs right_) (fun _ => False) rl sure [entry_a] ask_a entry_a seen_at (s_resp fresh_a) /\ Kept (Logs right_) rl sure entry_b /\
  e_from entry_a = at_ 1 /\ forall p, Takes2 (lift right_) p (TReq 3) -> 50 <= p.
Proof.
  assert (E : conn right_ = held_c) by (vm_compute; reflexivity). pose proof (held_any right_ v r ltac:(vm_compute; reflexivity) E) as C. pose proof C as ((s & R) & _).
  assert (F : By_filing right_) by (apply filedb_ok; vm_compute; reflexivity). assert (O : Own_source right_) by (apply ownb_ok; vm_compute; reflexivity).
  assert (S : Serves2 (lift right_)) by (apply serves_back; split; [apply makesb_ok; vm_compute; reflexivity|exact (proj1 (sends_own _ _ R) O)]).
  pose proof (conf_back _ _ _ _ _ C) as Ch. pose proof (lift_lane _ F) as Fl. destruct (held_logs right_ E ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as [L1 L3].
  split; [exact Ch|]. split; [exact (eq_trans (lift_conn _) E)|]. split; [exact Fl|]. split; [exact S|]. split; [exact (trusted23 _ _ _ _ _ Ch Fl S)|]. split; [exact (leave_a right_ _ L1 L3)|]. split; [exact (kept_b right_ L1 L3)|]. split; [reflexivity|].
  exact (first_use right_ 3 50 ltac:(vm_compute; reflexivity)).
Qed.
(** The same put down as a second use. *)
Theorem held_twice v r : HConf v r lims tops (lift twice_) /\ hconn (lift twice_) = held_c /\ Serves2 (lift twice_) /\ Takes2 (lift twice_) 48 (TReq 1) /\ Takes2 (lift twice_) 48 (TReq 3) /\
  AuthorizedReuse (Logs twice_) (fun _ => False) rl sure [entry_a] ask_a entry_a seen_at (s_resp fresh_a) /\ forall ru cc sc, Solid ru -> ~ Trusted_of ru cc sc Http2 (lift twice_).
Proof.
  assert (E : conn twice_ = held_c) by (vm_compute; reflexivity). pose proof (held_any twice_ v r ltac:(vm_compute; reflexivity) E) as C. pose proof C as ((s & R) & _). assert (O : Own_source twice_) by (apply ownb_ok; vm_compute; reflexivity).
  assert (S : Serves2 (lift twice_)) by (apply serves_back; split; [apply makesb_ok; vm_compute; reflexivity|exact (proj1 (sends_own _ _ R) O)]). pose proof (conf_back _ _ _ _ _ C) as Ch.
  assert (T1 : Takes2 (lift twice_) 48 (TReq 1)) by (exact (use_at twice_ 48 1 _ eq_refl ltac:(vm_compute; reflexivity))). assert (T3 : Takes2 (lift twice_) 48 (TReq 3)) by (exact (use_at twice_ 48 3 _ eq_refl ltac:(vm_compute; reflexivity))).
  destruct (held_logs twice_ E ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as [L1 L3].
  split; [exact Ch|]. split; [exact (eq_trans (lift_conn _) E)|]. split; [exact S|]. split; [exact T1|]. split; [exact T3|]. split; [exact (leave_a twice_ _ L1 L3)|]. intros ru cc sc So.
  apply (two_uses ru cc sc So Http2 (lift twice_) tt 48 (code2 (TReq 1)) (code2 (TReq 3))); [exact (proj1 Ch)|exact I|exact (ex_intro _ (TReq 1) (conj T1 eq_refl))|exact (ex_intro _ (TReq 3) (conj T3 eq_refl))|discriminate].
Qed.

(** ** A 304 that was made for another request *)
(** An interpretation: what is current is laid down for each request, not
    got from a history of the resource. *)
Definition tags_ (_ : bytes) (_ : etag) (c : bytes) : Prop := c = B "hi".
Definition now_ (q : request) (c : bytes) : Prop := c = match field_values (B "if-none-match") (req_fields q) with [] => B "hi" | _ => B "new" end.
Local Abbreviation Src t ru cc sc := (Sourced ru cc sc (fun _ => Http2) (fun _ : unit => lift t) (Octs_of (fun _ : unit => lift t))).
Lemma held_only t i ex : conn t = held_c -> Saw2 (lift t) i ex -> i = 1 \/ i = 3.
Proof.
  intros E (m & fs & d & st & gs & _ & Rs & _). rewrite lift_conn, E in Rs. destruct (Nat.eq_dec i 1) as [->|N1]; [now left|]. destruct (Nat.eq_dec i 3) as [->|N3]; [now right|]. exfalso.
  assert (Q : heard_on Client i held_c = []). { refine (else_quiet [1; 3] (iread Client held_c) i _ _); [vm_compute; reflexivity|]. intros [<-|[<-|[]]]; auto. }
  rewrite Q in Rs. destruct Rs as (_ & _ & _ & pre & fin & rest & X & _). destruct pre; discriminate X.
Qed.
Lemma not_made ru cc sc p : Made_for (side23_of ru cc sc Http2 (lift cross_)) (code2 (TReq 3)) tt p -> False.
Proof.
  intros (l & (x & k & t0 & _ & M & _ & Sp) & A). destruct (asked2_code _ _ _ A) as (y & Q & Sp'). apply code2_inj in Q as <-. rewrite <- (spot2_inj _ _ _ _ Sp' Sp) in M. apply made2_nth in M.
  replace (hmakes (lift cross_)) with [Some (TReq 1); Some (TReq 1)] in M by (vm_compute; reflexivity). destruct k as [|[|k]]; [discriminate M|discriminate M|destruct k; discriminate M].
Qed.
(** The cache has the same leave as in [checked_reuse].  The connection is a
    desync.  [Honest] holds, asking nothing of the 304, which is not
    [Sourced]; the tags are strong; and the content is not what [now_] gives
    for the second request. *)
Theorem crossed_304 v r : HConf v r lims tops (lift cross_) /\ hconn (lift cross_) = held_c /\ By_lane2 (lift cross_) /\
  AuthorizedReuse (Logs cross_) (fun _ => False) rl sure [entry_a] ask_a entry_a seen_at (s_resp fresh_a) /\ Kept (Logs cross_) rl sure entry_b /\
  (forall ru cc sc, Solid ru -> ~ Trusted_of ru cc sc Http2 (lift cross_) /\ ~ Src cross_ ru cc sc (at_ 3) /\
    Honest ru cc sc (fun _ => Http2) (fun _ : unit => lift cross_) (Logs cross_) (Octs_of (fun _ : unit => lift cross_)) tags_ now_) /\
  Strong_tags tags_ /\ ~ now_ ask_if (e_body entry_a).
Proof.
  assert (E : conn cross_ = held_c) by (vm_compute; reflexivity). pose proof (held_any cross_ v r ltac:(vm_compute; reflexivity) E) as C. pose proof (conf_back _ _ _ _ _ C) as Ch.
  assert (F : By_filing cross_) by (apply filedb_ok; vm_compute; reflexivity). destruct (held_logs cross_ E ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as [L1 L3].
  assert (T3 : Takes2 (lift cross_) 50 (TReq 3)) by (exact (use_at cross_ 50 3 _ eq_refl ltac:(vm_compute; reflexivity))). assert (O3 : Octs2 (lift cross_) 3 50) by (apply octets_are; vm_compute; tauto).
  split; [exact Ch|]. split; [exact (eq_trans (lift_conn _) E)|]. split; [exact (lift_lane _ F)|]. split; [exact (leave_a cross_ _ L1 L3)|]. split; [exact (kept_b cross_ L1 L3)|]. split; [|split; [intros u t c c' _ -> ->; reflexivity|intros X; vm_compute in X; discriminate X]].
  intros ru cc sc So. assert (N3 : ~ Src cross_ ru cc sc (at_ 3)) by (intros S; apply (not_made ru cc sc 50), (S tt 50); exists 3; split; [reflexivity|exact O3]). split; [|split; [exact N3|]].
  - intros Tr. apply (not_made ru cc sc 50). apply (use_says ru cc sc So Http2 (lift cross_) tt 50 (code2 (TReq 3))); [exact (proj1 Ch)|exact I|exact (proj1 (proj1 Tr))|exact (ex_intro _ (TReq 3) (conj T3 eq_refl))].
  - intros [[] n] ex (i & Q & Sw & _) S. cbn [fst snd] in *. destruct (held_only _ _ _ E Sw) as [->| ->]; [|destruct N3; unfold at_; rewrite <- Q; exact S].
    destruct Sw as (m & fs & d & st & gs & (Rq & _) & _ & Ak & An). rewrite lift_conn, E in Rq, An. intros t _. rewrite An, Ak. cbn [HFContext.rbody]. split; [intros _; vm_compute; reflexivity|]. intros _. exists (B "hi"). split; [reflexivity|].
    replace (said_on Client 1 held_c) with [HFH2Frames.Head true (get_by (B "a"))] in Rq by (vm_compute; reflexivity). destruct Rq as (_ & fin & rest & X & _). injection X as _ <- _. vm_compute. reflexivity.
Qed.

(** ** A pushed response *)
Definition ex_push := Exch ask_a (HFContext.mkResp 200 [] (B "css")) 5 10.
Definition entry_p : @entry (unit * nat) := Entry (record_of ex_push) (B "css") (at_ 2) [] false.
Definition ask_b := ask_of (B "GET") (get_by (B "b")) [].
Lemma saw_push h : hconn h = push_c -> Saw2 h 2 ex_push.
Proof.
  intros E. exists (B "GET"), (get_by (B "a")), [], 200, (status_ (B "200")). rewrite E. split; [|split; [|split; [reflexivity|vm_compute; reflexivity]]].
  - split; [reflexivity|]. split; [apply get_valid; auto|]. exists 1. vm_compute. eexists _, _. repeat (first [left; reflexivity|right]).
  - replace (heard_on Client 2 push_c) with [HFH2Frames.Head false (status_ (B "200")); HFH2Frames.Chunk true (B "css")] by (vm_compute; reflexivity). apply ok_response.
Qed.
Lemma leave_push t W b : Logs t (at_ 2) ex_push -> req_target b = B "http://a/" -> req_method b = s_GET -> req_fields b = [] ->
  Permit (Logs t) W rl sure b entry_p seen_at (emit 9 []).
Proof.
  intros S U M G. exists root_uri. rewrite U, M, G. split; [apply key_ok; reflexivity|]. right. split; [reflexivity|]. split; [left; intros arg []|]. exists 0%N, (Estimated 21%N). apply ordinary_hit. constructor.
  - exact I.
  - reflexivity.
  - split; [reflexivity|apply ordinary_date; reflexivity].
  - reflexivity.
  - split; discriminate.
  - reflexivity.
  - reflexivity.
  - change (Estimated 21%N) with (Estimated (cap (arithmetic local_policy) 21%N)). apply (heuristic_lifetime local_policy _ _ _ 21%N); [reflexivity|left; reflexivity].
  - split; [reflexivity|]. split; [intros H; discriminate H|left; reflexivity].
  - apply optional_preferences.
  - rewrite one_age. reflexivity.
Qed.
(** The content is used once, for the promised request, and stored.  Later
    the client wants the same target: nothing goes on the wire, and no octet
    is used.  Not one of the client's octets on record is for a request other
    than the one it was made for.  For another target, such as that of stream
    3, no observation gives leave. *)
Theorem pushed_reuse o v r : Full23 base (fun _ => gets_) o v r lims tops (lift before_) /\ hconn (lift before_) = push_c /\
  (forall ru cc sc x y, lift before_ = x ++ y -> Trusted_of ru cc sc Http2 x) /\ Logs before_ (at_ 2) ex_push /\
  AuthorizedReuse (Logs before_) (fun _ => False) rl sure [entry_p] ask_a entry_p seen_at (emit 9 []) /\ e_body entry_p = B "css".
Proof.
  destruct (full_push23 o v r) as (Fu & E & _ & _ & _ & _ & _ & _ & _ & Tr). assert (L : Logs before_ (at_ 2) ex_push) by (apply logs_ok; [exact (saw_push _ E)|vm_compute; reflexivity]).
  split; [exact Fu|]. split; [exact E|]. split; [exact Tr|]. split; [exact L|]. split; [|reflexivity]. split; [constructor; [|constructor]|split; [now left|split]].
  - refine (K_store _ _ _ _ _ _ _ _ _ _ _ L (plain_store ex_push _ _ _ _ _)); vm_compute; reflexivity.
  - apply leave_push; [exact L|vm_compute; reflexivity..].
  - intros e' out' [<-|[]] _. apply Nat.le_refl.
Qed.
Theorem pushed_refused t W obs out : ~ Permit (Logs t) W rl sure ask_b entry_p obs out.
Proof. intros P. apply permit_key in P as (T & _). vm_compute in T. discriminate T. Qed.

(** ** Used for a request on whose stream it never came *)
Theorem gap_unbooked o v r : Full23 base (fun _ => gets_) o v r lims tops (lift gap_) /\ (forall ru cc sc x y, lift gap_ = x ++ y -> Trusted_of ru cc sc Http2 x) /\
  Takes2 (lift gap_) 24 (TPush 2) /\ ~ Booked2 (lift gap_) 1 /\ ~ Booked2 (lift gap_) 2 /\ forall i ex, i = 1 \/ i = 2 -> ~ Logs gap_ (at_ i) ex.
Proof.
  destruct (gap23 o v r) as (Fu & _ & _ & _ & _ & T & _ & Tr). assert (N1 : ~ Booked2 (lift gap_) 1) by (apply (unbooked_ok _ 1 24); vm_compute; reflexivity).
  assert (N2 : ~ Booked2 (lift gap_) 2) by (apply (unbooked_ok _ 2 66); vm_compute; reflexivity). split; [exact Fu|]. split; [exact Tr|]. split; [exact T|]. split; [exact N1|]. split; [exact N2|].
  intros i ex D (j & Q & _ & B). apply code2_inj, lane_inj in Q as <-. destruct D as [->| ->]; auto.
Qed.
