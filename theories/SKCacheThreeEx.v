(** * SK-Q7-E3-B (file SKCacheThreeEx): a cache over HTTP/3 (T119)

    - [confirmed3]: two requests on one connection, the second with a
      condition; its 304 confirms the stored content, which is used again.
      The field sections are decoded there, and the record is [Trusted_of];
    - [pushed3]: a pushed response, of which the promise was decoded, is
      stored and answers a later request that is never sent.

    Under any checks on order, any decoder state, and any reading of when a
    promise is known ([reuse3_linked], [push3_linked]).

    Times are not on the wire; the clock is chosen here.  These are
    executions of the model.  No axiom. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFHpackWire HFXH3Free HFXH3Units HFXH3Plays HFXH3Joint HFXH3JointEx HFXH3End HFXBackH3 HXMade3 HSH3Fit HFXPairEx TRConn3 TRCommon TRGate TRDesyncThree TRUnits3 TRSpots TRExact3 TRVia3Ex TRMade3Ex TRTalk FSJoinGap FSH3Side FSH3Local FSH3Conf FSH3Runs FSH3Stage FSH3Done FSH3Msg FSH3Entry FSH3Push FSH3Push23 FSH3PushConf FSH3PushMsg FSH3PushCheck FSH3Push23Ex FS23Nine FS23Trust.
From FvHttp Require HFH3Fields HFH3Frames HFH3Message HFH3Examples HFH2Push HFXH2PairEx HFContext HFCacheRangeEx SKH3Push23 SKH3Push23Ex SKReuse SKReuseSD SKReuseEx SKCacheRun SKCacheLink SKCacheRunEx SKCacheLinkEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Import SKReuse SKCacheRun SKCacheLink SKCacheRunEx.
Local Abbreviation len := List.length.
Local Abbreviation conn := FSH3Push.conn.
Local Abbreviation Takes := FSH3Push.Takes.
Local Abbreviation the_tag := SKReuseEx.the_tag.
Local Abbreviation tag_ := SKH2Reach.tag_.
Local Abbreviation fields2 := HFXH2PairEx.fields2.
Local Abbreviation clock_ := SKCacheLinkEx.clock_.
Local Abbreviation mkResp := HFContext.mkResp.

(** ** HTTP/3: a 304 *)
Definition frame_of (b : bytes) : bytes := x01 :: nth (len b) (map (fun n => match Byte.of_nat n with Some c => c | None => x00 end) (seq 0 64)) x00 :: b.
Definition tag_by (ix : byte) : bytes := [ix; x03; x22; x78; x22].
Definition blk_if : bytes := blk_ x61 ++ tag_by x59.
Definition blk_200 : bytes := [x00; x00; xd9] ++ tag_by x57.
Definition blk_304 : bytes := [x00; x00; xda] ++ tag_by x57.
Definition head_200 : list field := [(B ":status", B "200"); (B "etag", tag_)].
Definition head_304 : list field := [(B ":status", B "304"); (B "etag", tag_)].
Definition again3 : list field := fields2 qa ++ [(B "if-none-match", tag_)].
Definition says_ (w : HFH3Control.side) (i : nat) (b : bytes) (fs : list field) : cev := CX (XSay w i (frame_of b) (UFrame (FHeaders b)) (Some fs)).
Definition reads_ (w : HFH3Control.side) (i : nat) (b : bytes) (fs : list field) : list cev := [CX (XArrive (opposite w) i (len (frame_of b))); CX (XRead w i (frame_of b) (UFrame (FHeaders b))); CX (XDec w (Deliver (sec_ i b) fs None) 0)].
Definition asks_ (i : nat) (b : bytes) (fs : list field) : list qev := wire_ ([says_ AtClient i b fs; CX (XFin AtClient i)] ++ reads_ AtServer i b fs ++ [CEnd AtServer i]).
Definition hi_t : bytes := [x00; x02] ++ B "hi".
Definition takes_ (i a z : nat) (x : tx) : list qev := map (fun p => QTake i p x) (seq a (z - a)).
Definition first3 : list qev := asks_ 0 (blk_ x61) (fields2 qa) ++ mk (TReq 0) ++ [QPut 0 (says_ AtServer 0 blk_200 head_200); QPut 0 (CX (XSay AtServer 0 hi_t (UFrame (FData (B "hi"))) None)); QConn (fin_ 0)] ++
  wire_ (reads_ AtClient 0 blk_200 head_200 ++ [come 0 4; CX (XRead AtClient 0 hi_t (UFrame (FData (B "hi"))))]) ++ takes_ 0 0 14 (TReq 0).
Definition next3 : list qev := asks_ 4 blk_if again3 ++ mk (TReq 4) ++ [QPut 1 (says_ AtServer 4 blk_304 head_304); QConn (fin_ 4)] ++ wire_ (reads_ AtClient 4 blk_304 head_304) ++ takes_ 4 0 10 (TReq 4).
Definition reuse3 : list qev := wire_ greet ++ first3 ++ next3.

Lemma linked_plain o v r t : goes_q t = true -> goes_c (conn t) = true -> push_plays (conn t) -> push_fits o v r (conn t) = true -> Forall (fun x => snd x = asks_for (fst x)) (promises_of (conn t)) -> (forall w, Whole_units lanes_p w (xs (own w (conn t)))) ->
  some_at (unlabelled t) [] t = false -> forallb (fun x => match x with CDone _ _ => false | _ => true end) (conn t) = true -> FSH3PushMsg.Linked lanes_p o v r plain t.
Proof. intros G C P F O U L D. apply linked_by; [exact G|exact (push_plain _ _ _ _ _ C P F O U)|exact L|exact D]. Qed.
Theorem reuse3_linked o v r : FSH3PushMsg.Linked lanes_p o v r plain reuse3.
Proof.
  apply linked_plain; [vm_compute; reflexivity|vm_compute; reflexivity|push_play| |vm_compute; repeat constructor|unit_lanes|vm_compute; reflexivity|vm_compute; reflexivity].
  unfold push_fits. cbv zeta. generalize (v AtClient) (v AtServer). intros a b. destruct o, r, a, b; vm_compute; reflexivity.
Qed.

(** *** The messages *)
Lemma tag_line : Forall (HFH3Fields.ordinary_line HFH3Examples.no_hop HFH3Fields.ResponseHead) [(B "etag", tag_)].
Proof.
  constructor; [|constructor]. split; [reflexivity|]. split; [reflexivity|]. split; [apply matchb_spec; reflexivity|]. split; [apply matchb_spec; reflexivity|]. split; [unfold HFH3Fields.fixed_hop; cbn [In fst]; intuition discriminate|]. split; [intro X; destruct X|discriminate].
Qed.
Lemma status_304 : HFH3Fields.response_control head_304 304.
Proof. exists (B "304"). split; [reflexivity|]. split; [apply matchb_spec; reflexivity|]. split; [reflexivity|]. lia. Qed.
Lemma right_200 b : accepted base3 (HFH3Frames.Reply get_) [HFH3Frames.Headers head_200; HFH3Frames.Data b].
Proof. exists [], head_200, [b]. left. split; [reflexivity|]. split; [constructor|]. destruct get_plain. apply (ok_final get_ [(B "etag", tag_)] [b] None); auto; [exact tag_line|now left|exact I]. Qed.
Lemma right_304 : accepted base3 (HFH3Frames.Reply get_) [HFH3Frames.Headers head_304].
Proof.
  exists [], head_304, []. left. split; [reflexivity|]. split; [constructor|]. exists 304. split; [split; [|exact status_304]|].
  - exists [(B ":status", B "304")], [(B "etag", tag_)]. split; [reflexivity|]. split; [|exact tag_line]. constructor; [|constructor]. split; [reflexivity|]. split; [reflexivity|]. split; [discriminate|]. left. reflexivity.
  - split; [lia|]. split; [exact I|]. split; [intros _; reflexivity|]. right. split; [intros [E _]; discriminate E|]. left. split; [right; right; now right|reflexivity].
Qed.
Lemma right_if : accepted base3 HFH3Frames.Request [HFH3Frames.Headers again3].
Proof.
  exists [], again3, []. left. split; [reflexivity|]. split; [reflexivity|]. exists get_. split; [split|].
  - exists (ask_ get_ (B "/a")), [(B "if-none-match", tag_)]. split; [reflexivity|]. split; [unfold ask_; repeat (apply Forall_cons; [split; [reflexivity|]; split; [reflexivity|]; split; [discriminate|]; left; cbn; auto 6|]); constructor|].
    constructor; [|constructor]. split; [reflexivity|]. split; [reflexivity|]. split; [apply matchb_spec; reflexivity|]. split; [apply matchb_spec; reflexivity|]. split; [unfold HFH3Fields.fixed_hop; cbn [In fst]; intuition discriminate|]. split; [intro X; destruct X|discriminate].
  - split; [reflexivity|]. right. exists (B "http"), (B "/a"), (Some (B "a")), None. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [discriminate|]. split; [apply matchb_spec; reflexivity|]. split; [apply matchb_spec; reflexivity|]. left.
    split; [left; reflexivity|]. split; [left; apply matchb_spec; reflexivity|]. split; [apply matchb_spec; reflexivity|]. split; [exact I|]. unfold HFWebTarget.h3_required. cbn. intuition discriminate.
  - split; [exact I|]. split; [intros X; discriminate X|]. left; reflexivity.
Qed.

(** *** The exchanges *)
Definition uri_ : bytes := B "http://a/a".
Definition ask3_a : request := mkRequest (B "GET") uri_ (3, 0) [] [] [].
Definition ask3_if : request := mkRequest (B "GET") uri_ (3, 0) [(B "if-none-match", tag_)] [] [].
Definition ex3_a := Exch ask3_a (mkResp 200 the_tag (B "hi")) 5 10.
Definition ex3_if := Exch ask3_if (mkResp 304 the_tag []) 11 12.
Local Abbreviation R3 := (reads3 base3).
Lemma req_first t : events AtClient 0 (conn t) = [HFH3Frames.Headers (fields2 qa)] -> req3 base3 t (code (TReq 0)) ask3_a.
Proof. intros E. exists (TReq 0). split; [reflexivity|]. exists (B "GET"), (fields2 qa), []. split; [reflexivity|]. split; [vm_compute; reflexivity|]. rewrite E. split; [exact (ask_right get_ (B "/a") (or_introl eq_refl) (or_introl eq_refl))|]. exists [], []. split; [reflexivity|]. left. reflexivity. Qed.
Lemma req_next t : events AtClient 4 (conn t) = [HFH3Frames.Headers again3] -> req3 base3 t (code (TReq 4)) ask3_if.
Proof. intros E. exists (TReq 4). split; [reflexivity|]. exists (B "GET"), again3, []. split; [reflexivity|]. split; [vm_compute; reflexivity|]. rewrite E. split; [exact right_if|]. exists [], []. split; [reflexivity|]. left. reflexivity. Qed.
Lemma ans_first : ans3 base3 reuse3 (code (TReq 0)) (B "GET") (x_ans ex3_a).
Proof.
  exists (TReq 0), 0, [HFH3Frames.Headers head_200; HFH3Frames.Data (B "hi")], 200, head_200, (B "hi"). split; [reflexivity|]. split; [left; auto|]. split.
  - replace (skipn (skips 0) (heard AtClient 0 (xs (conn reuse3)))) with [(frame_of blk_200, UFrame (FHeaders blk_200)); (hi_t, UFrame (FData (B "hi")))] by (vm_compute; reflexivity).
    eapply (G_head _ 0 0 (frame_of blk_200) blk_200 (sec_ 0 blk_200) head_200 None); [vm_compute; tauto|vm_compute; reflexivity|apply G_data, G_end].
  - split; [split; [exact (right_200 _)|exists [], [B "hi"]; split; [reflexivity|left; reflexivity]]|]. split; [exact (ok_status [(B "etag", tag_)] eq_refl)|vm_compute; reflexivity].
Qed.
Lemma ans_next : ans3 base3 reuse3 (code (TReq 4)) (B "GET") (x_ans ex3_if).
Proof.
  exists (TReq 4), 4, [HFH3Frames.Headers head_304], 304, head_304, []. split; [reflexivity|]. split; [left; auto|]. split.
  - replace (skipn (skips 4) (heard AtClient 4 (xs (conn reuse3)))) with [(frame_of blk_304, UFrame (FHeaders blk_304))] by (vm_compute; reflexivity).
    eapply (G_head _ 4 0 (frame_of blk_304) blk_304 (sec_ 4 blk_304) head_304 None); [vm_compute; tauto|vm_compute; reflexivity|apply G_end].
  - split; [split; [exact right_304|exists [], []; split; [reflexivity|left; reflexivity]]|]. split; [exact status_304|vm_compute; reflexivity].
Qed.

(** *** Octets and times *)
Lemma request_lane c i j : on_lane c i (TReq j) -> i = j.
Proof. intros [(_ & [= ->])|(q & _ & X)]; [reflexivity|discriminate X]. Qed.
Lemma octs_request t j i p : octs3 t (code (TReq j)) i p -> i = j /\ in_message 0 (heard AtClient j (xs (conn t))) p = true.
Proof. intros (x & E & L & M). apply code_inj in E as <-. apply request_lane in L as ->. split; [reflexivity|now apply in_message_dec]. Qed.
Lemma all_taken t j z : len (octets (heard AtClient j (xs (conn t)))) = z -> forallb (fun p => negb (in_message 0 (heard AtClient j (xs (conn t))) p) || SKH3Push23Ex.takeb j p (TReq j) t) (seq 0 z) = true ->
  forall i p, octs3 t (code (TReq j)) i p -> exists x, Takes t i p x /\ code (TReq j) = code x.
Proof.
  intros Z F i p O. apply octs_request in O as [-> M]. assert (L : p < z). { apply in_message_dec in M as (v & txt & u & w & E & _ & L). rewrite <- Z, E. unfold octets in *. rewrite flat_map_app, length_app. cbn [flat_map fst]. rewrite length_app. destruct L as [_ L]. eapply Nat.lt_le_trans; [exact L|]. apply Nat.add_le_mono_l, Nat.le_add_r. }
  pose proof (proj1 (forallb_forall _ _) F p ltac:(apply in_seq; lia)) as Q. cbv beta in Q. rewrite M in Q. exists (TReq j). split; [|reflexivity]. exact (SKH3Push23Ex.takeb_ok _ _ _ _ Q).
Qed.
Lemma open_late t k i a b : openedb i (conn (firstn k t)) = false -> t = a ++ b -> Opened i (conn a) -> k <= len a.
Proof.
  intros N E G. destruct (le_lt_dec k (len a)) as [L|L]; [exact L|]. exfalso. rewrite E, firstn_app, (firstn_all2 a) in N by lia. apply openedb_is in G. revert N G. unfold openedb. rewrite conn_app, xs_app, said_app. destruct (said AtClient i (xs (conn a))); [discriminate|cbn; discriminate].
Qed.
Lemma take_soon t k i a b p x n : forallb (fun e => match e with QTake _ _ x => negb (code x =? n) | _ => true end) (skipn k t) = true -> t = a ++ QTake i p x :: b -> n = code x -> len a < k.
Proof.
  intros F E ->. destruct (le_lt_dec k (len a)) as [L|L]; [exfalso|exact L]. rewrite E, skipn_app in F. replace (k - len a) with 0 in F by lia. rewrite forallb_app in F. apply andb_true_iff in F as [_ F]. cbn in F. rewrite Nat.eqb_refl in F. discriminate F.
Qed.
Definition k3 : nat := len (wire_ greet ++ first3).
Lemma times3_first : Times _ R3 reuse3 (clock_ k3) (code (TReq 0)) ex3_a.
Proof.
  split; [intros a b _ _; cbn; unfold SKCacheLinkEx.clock_; destruct (_ <? _); lia|]. intros a e b i p E (x & -> & Ex) _.
  pose proof (take_soon reuse3 k3 i a b p x (code (TReq 0)) ltac:(vm_compute; reflexivity) E Ex) as L. etransitivity; [apply Nat.eq_le_incl, SKCacheLinkEx.clock_lo; exact L|cbn; lia].
Qed.
Lemma times3_next : Times _ R3 reuse3 (clock_ k3) (code (TReq 4)) ex3_if.
Proof.
  split; [|intros a e b i p _ _ _; cbn; unfold SKCacheLinkEx.clock_; destruct (_ <? _); lia]. intros a b E (j & Q & G). apply (code_inj (TReq 4) (TReq j)) in Q. injection Q as <-.
  pose proof (open_late reuse3 k3 4 a b ltac:(vm_compute; reflexivity) E G) as L. etransitivity; [|apply Nat.eq_le_incl; symmetry; apply SKCacheLinkEx.clock_hi; exact L]. cbn. lia.
Qed.
Lemma message_at t j p : on_request j = true -> in_message 0 (heard AtClient j (xs (conn t))) p = true -> exists i p, octs3 t (code (TReq j)) i p.
Proof. intros Q M. exists j, p, (TReq j). split; [reflexivity|]. split; [left; auto|now apply in_message_dec]. Qed.
Lemma log3_first : SKCacheLink.Log _ R3 reuse3 (clock_ k3) (code (TReq 0)) ex3_a.
Proof. split; [apply req_first; vm_compute; reflexivity|]. split; [exact ans_first|]. split; [apply (message_at _ 0 0); vm_compute; reflexivity|]. split; [exact (all_taken reuse3 0 14 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity))|exact times3_first]. Qed.
Lemma log3_next : SKCacheLink.Log _ R3 reuse3 (clock_ k3) (code (TReq 4)) ex3_if.
Proof. split; [apply req_next; vm_compute; reflexivity|]. split; [exact ans_next|]. split; [apply (message_at _ 4 0); vm_compute; reflexivity|]. split; [exact (all_taken reuse3 4 10 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity))|exact times3_next]. Qed.

Definition tg_3 := match target_of ask3_a with Some t => t | None => HFCacheRangeEx.root_uri end.
Lemma pair3 : Plain_pair ex3_a ex3_if tg_3.
Proof.
  constructor; try (vm_compute; reflexivity).
  - repeat (split; [reflexivity|]). intros n N. change (field_values n [(B "if-none-match", tag_)] = field_values n []). unfold field_values. cbn [filter map]. destruct (bytes_eqb _ _) eqn:E; [|reflexivity]. destruct N. apply bytes_eqb_eq in E. vm_compute in E |- *. subst n. tauto.
  - repeat split; vm_compute; reflexivity.
  - cbv zeta. repeat split; vm_compute; reflexivity.
Qed.

(** *** What was made there *)
Fixpoint spots3 (n : nat) (t : list qev) : list (option tx * nat) := match t with [] => [] | QMake src :: r => (src, n) :: spots3 (S n) r | _ :: r => spots3 (S n) r end.
Lemma spots3_at src b : forall a n, nth_error (spots3 n (a ++ QMake src :: b)) (len (FSH3Push.makes a)) = Some (src, n + len a).
Proof. induction a as [|e a IH]; intros n; [cbn; now rewrite Nat.add_0_r|]. replace (n + len (e :: a)) with (S n + len a) by (cbn; lia). destruct e; exact (IH (S n)). Qed.
Definition no_lane (t : list qev) (i : nat) : Prop := heard AtClient i (xs (conn t)) = [].
Lemma two_lanes i : i <> 0 -> i <> 4 -> no_lane reuse3 i \/ i = 3.
Proof. intros N0 N4. destruct (Nat.eq_dec i 3) as [|N3]; [now right|left]. destruct i as [|[|[|[|[|i]]]]]; try congruence; vm_compute; reflexivity. Qed.
Lemma asked3_is t j m X q : events AtClient j (conn t) = [HFH3Frames.Headers X] -> method_in X = Some m -> asked3 base3 (conn t) (TReq j) q -> q = ask3 m X [].
Proof.
  intros E M (m' & fs & d & M' & -> & (_ & is_ & bs & -> & Sc)). rewrite E in Sc. destruct Sc as [Sc|(tr & Sc)]; [|discriminate Sc]. injection Sc as _ <- <-. rewrite M in M'. injection M' as <-. reflexivity.
Qed.
Lemma decoded_there s fs f n : In (XDec AtClient (Deliver s fs f) n) (xs (conn reuse3)) -> (stream s = 0 /\ fs = head_200) \/ (stream s = 4 /\ fs = head_304).
Proof. intros I. vm_compute in I. repeat (destruct I as [I|I]; [try discriminate I; injection I as <- <- <- <-; first [left; split; reflexivity|right; split; reflexivity]|]). destruct I. Qed.
Theorem made3_known q time a : Gen _ R3 reuse3 (clock_ k3) q time a -> (q = ask3_a /\ time = 6 /\ a = x_ans ex3_a) \/ (q = ask3_if /\ time = 11 /\ a = x_ans ex3_if).
Proof.
  intros (j & n & m & i & p & k & t0 & (xj & Ej & A) & (xn & ii & es & st & gs & d & En & L & G & (Acc & is_ & bs & Eb & Sc) & Rc & ->) & (xo & Eo & Lo & Mo) & F & Oc & (x & Ex & M) & -> & _).
  rewrite Ej in Ex. apply code_inj in Ex as <-. rewrite En in Eo. apply code_inj in Eo as <-. destruct M as (b & Et & K). pose proof (spots3_at (Some xj) b t0 0) as Q. rewrite <- Et, K in Q.
  assert (Sp : spots3 0 reuse3 = [(Some (TReq 0), 16); (Some (TReq 4), 45)]) by (vm_compute; reflexivity). assert (Qt : nth_error [(Some (TReq 0), 16); (Some (TReq 4), 45)] k = Some (Some xj, len t0)) by (rewrite <- Sp; exact Q). clear Q Et Sp.
  assert (Z : es <> []) by (intros ->; destruct Sc as [Sc|(tr & Sc)]; discriminate Sc).
  assert (First : p = 0 \/ on_request ii = false). { destruct (on_request ii) eqn:Rq; [left|now right]. destruct L as [(_ & ->)|(q' & (U & _) & _)]; [|rewrite (SKH3Push23.uni_req _ U) in Rq; discriminate Rq].
    assert (D : ii = 0 \/ ii = 4) by (destruct (Nat.eq_dec ii 0); [now left|]; destruct (Nat.eq_dec ii 4); [now right|]; destruct (two_lanes ii) as [X| ->]; auto; [|discriminate Rq]; unfold no_lane in X; rewrite X in G; rewrite skipn_nil in G; inversion G; congruence).
    enough (p <= 0) by lia. destruct D as [->| ->].
    - destruct (message_at reuse3 0 0 eq_refl ltac:(vm_compute; reflexivity)) as (i' & p' & O'). pose proof (octs_request _ _ _ _ O') as [-> _]. assert (i = 0) as -> by (apply request_lane in Lo; exact Lo). apply F. exists (TReq 0). split; [exact En|]. split; [left; auto|apply in_message_dec; vm_compute; reflexivity].
    - assert (i = 4) as -> by (apply request_lane in Lo; exact Lo). apply F. exists (TReq 4). split; [exact En|]. split; [left; auto|apply in_message_dec; vm_compute; reflexivity]. }
  destruct (Nat.eq_dec ii 0) as [->|N0]; [|destruct (Nat.eq_dec ii 4) as [->|N4]].
  - left. destruct First as [->|X]; [|discriminate X]. destruct L as [(_ & ->)|(q' & (U & _) & _)]; [|discriminate U]. apply request_lane in Lo as ->. apply owner_is in Oc. assert (W : owner reuse3 0 0 = Some 0) by (vm_compute; reflexivity). rewrite W in Oc. injection Oc as <-. cbn in Qt. injection Qt as <- Ln.
    split; [exact (asked3_is reuse3 0 (B "GET") (fields2 qa) q ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) A)|]. split; [etransitivity; [exact (f_equal (clock_ k3) (eq_sym Ln))|vm_compute; reflexivity]|].
    replace (skipn (skips 0) (heard AtClient 0 (xs (conn reuse3)))) with [(frame_of blk_200, UFrame (FHeaders blk_200)); (hi_t, UFrame (FData (B "hi")))] in G by (vm_compute; reflexivity).
    inversion G as [|? ? ? s fs f l es1 I S G1| | |]; subst. inversion G1 as [| |? ? ? ? es2 G2| |]; subst. inversion G2; subst. destruct (decoded_there _ _ _ _ I) as [[_ ->]|[X _]]; [|congruence]. destruct Sc as [Sc|(tr & Sc)]; [|discriminate Sc]. injection Sc as _ <- <-. rewrite (HFH3Fields.status_unique _ _ _ Rc (ok_status [(B "etag", tag_)] eq_refl)). vm_compute. reflexivity.
  - right. destruct First as [->|X]; [|discriminate X]. destruct L as [(_ & ->)|(q' & (U & _) & _)]; [|discriminate U]. apply request_lane in Lo as ->. apply owner_is in Oc. assert (W : owner reuse3 4 0 = Some 1) by (vm_compute; reflexivity). rewrite W in Oc. injection Oc as <-. cbn in Qt. injection Qt as <- Ln.
    split; [exact (asked3_is reuse3 4 (B "GET") again3 q ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) A)|]. split; [etransitivity; [exact (f_equal (clock_ k3) (eq_sym Ln))|vm_compute; reflexivity]|].
    replace (skipn (skips 4) (heard AtClient 4 (xs (conn reuse3)))) with [(frame_of blk_304, UFrame (FHeaders blk_304))] in G by (vm_compute; reflexivity).
    inversion G as [|? ? ? s fs f l es1 I S G1| | |]; subst. inversion G1; subst. destruct (decoded_there _ _ _ _ I) as [[X _]|[_ ->]]; [congruence|]. destruct Sc as [Sc|(tr & Sc)]; [|discriminate Sc]. injection Sc as _ <- <-. rewrite (HFH3Fields.status_unique _ _ _ Rc status_304). vm_compute. reflexivity.
  - exfalso. destruct (two_lanes ii N0 N4) as [X| ->]; [unfold no_lane in X; rewrite X, skipn_nil in G; inversion G; congruence|]. destruct L as [(X & _)|(q' & (_ & H) & _)]; [discriminate X|]. apply SKH3Push23.heads_is in H. vm_compute in H. discriminate H.
Qed.

Section Cache3.
Variables (ru : QARead.rule) (cc : HFClientConn.ccfg) (sc : HFServerConn.scfg).
Local Abbreviation all3 := (fun _ : unit => Http3).
Definition seen3 (t : list qev) (k : nat) := Seen_ ru cc sc base3 unit all3 (fun _ => []) (fun _ => t) (fun _ => clock_ k).
Definition made3 (t : list qev) (k : nat) := Made_ ru cc sc base3 unit all3 (fun _ => []) (fun _ => t) (fun _ => clock_ k).
Definition on3 (x : tx) : unit * nat := (tt, code x).
Local Abbreviation notes_ := (two_notes (on3 (TReq 0)) (on3 (TReq 4)) ex3_a ex3_if tg_3).
Local Abbreviation item_ := (first_item (on3 (TReq 0)) ex3_a tg_3).
Local Abbreviation item' strict := (next_item strict (on3 (TReq 0)) (on3 (TReq 4)) ex3_a ex3_if tg_3).
(** As [SKCacheLinkEx.confirmed_then_written]. *)
Theorem confirmed3 o v r strict : FSH3PushMsg.Linked lanes_p o v r plain reuse3 /\ Runs_ ru cc sc unit all3 (fun _ => reuse3) /\ Trusted_all ru cc sc unit all3 (fun _ => reuse3) /\ Clocks unit (fun _ => clock_ k3) /\
  True_made (written 13) 2027 (made3 reuse3 k3) /\ Plain_world (written 13) /\ Strong_world (written 13) /\
  run (seen3 reuse3 k3) (fun _ _ => False) SKReuseEx.rl SKReuseEx.sure HFCacheRangeEx.no_extensions strict notes_ 12 [item' strict] /\
  Leave (fun _ _ => False) SKReuseEx.rl strict notes_ 14 [item' strict] ask3_a item_ (Cache.s_resp (new_st ex3_a ex3_if)) (Checked_ 12 (on3 (TReq 4))) /\ Full_get item_ /\
  it_body item_ = B "hi" /\ written 13 11 ask3_a = Some old_ /\ written 13 14 ask3_a = Some new_.
Proof.
  pose proof (reuse3_linked o v r) as K. destruct (asked_again (seen3 reuse3 k3) (fun _ _ => False) strict (on3 (TReq 0)) (on3 (TReq 4)) ex3_a ex3_if tg_3 14 pair3 log3_first log3_next ltac:(cbn; lia)) as (Ru & Lv & Fu).
  split; [exact K|]. split; [intros c; split; [exact (proj1 K)|exact (FSH3PushMsg.push_good _ _ _ _ _ _ K)]|]. split; [intros c; exact (SKH3Push23Ex.trusted_by _ _ _ _ _ ru cc sc _ K ltac:(vm_compute; reflexivity) reuse3 [] (eq_sym (app_nil_r _)))|]. split; [intros c; apply SKCacheLinkEx.clock_ok|].
  split; [|split; [apply written_plain|split; [apply written_strong|split; [exact Ru|split; [exact Lv|split; [exact Fu|split; [reflexivity|split; reflexivity]]]]]]].
  intros q g a (c & G). apply made3_known in G as [(-> & -> & ->)|(-> & -> & ->)].
  - split; [|discriminate]. intros _ _. exists old_. split; [reflexivity|]. split; [now apply tells_old|reflexivity].
  - split; [discriminate|]. intros _. exists old_. split; [reflexivity|]. split; [now apply tells_old|vm_compute; reflexivity].
Qed.

(** ** HTTP/3: a pushed response *)
Definition push3 : list qev := start_ ++ mk (TReq 0) ++ vow 0 0 x00 ++ mk (TPush 0) ++ answer 0 0 ++ begin_ 7 0 x00 ++ answer 1 7 ++ hear 0 0 x00 ++ learn 0 0 ++ page 0 1 ++ takes_ 0 14 24 (TReq 0) ++ fetch 7 0 x00 ++ takes_ 7 2 12 (TPush 0).
Theorem push3_linked o v r : FSH3PushMsg.Linked lanes_p o v r plain push3.
Proof.
  apply linked_plain; [vm_compute; reflexivity|vm_compute; reflexivity|push_play| |vm_compute; repeat constructor|unit_lanes|vm_compute; reflexivity|vm_compute; reflexivity].
  unfold push_fits. cbv zeta. generalize (v AtClient) (v AtServer). intros a b. destruct o, r, a, b; vm_compute; reflexivity.
Qed.
(** The request is the promised one; the client never sends it. *)
Definition ask3_b : request := mkRequest (B "GET") (B "http://a/b") (3, 0) [] [] [].
Definition ex3_p := Exch ask3_b (mkResp 200 [] (B "abc")) 5 10.
Lemma promised_b : FSH3PushConf.Decoded_promise (conn push3) 0 (fields2 qb).
Proof.
  assert (I : nth_error (heard AtClient 0 (xs (conn push3))) 0 = Some (vow_t x00, UFrame (FPromise 0 blk_b))) by (vm_compute; reflexivity).
  assert (J : In (CX (XDec AtClient (Deliver (sec_ 0 blk_b) (fields2 qb) None) 0)) (conn push3)) by (vm_compute; tauto). apply SKH3Push.in_xs in J. apply in_split in J as (a & b & J). exists a, b, (sec_ 0 blk_b), None, 0, (vow_t x00), blk_b. auto.
Qed.
Lemma push_seen7 : Push_seen (conn push3) 7 0.
Proof. split; [reflexivity|]. apply SKH3Push23.heads_is. vm_compute. reflexivity. Qed.
Lemma push_only i q : Push_seen (conn push3) i q -> i = 7 /\ q = 0.
Proof.
  intros P. assert (D : i = 7) by (destruct P as [U H]; apply SKH3Push23.heads_is in H; do 8 (destruct i as [|i]; [first [reflexivity|discriminate U|vm_compute in H; discriminate H]|]); exfalso; vm_compute in H; discriminate H).
  subst i. split; [reflexivity|]. destruct P as [_ H]. apply SKH3Push23.heads_is in H. vm_compute in H. injection H as <-. reflexivity.
Qed.
Lemma log3_push : SKCacheLink.Log _ R3 push3 (fun _ => 6) (code (TPush 0)) ex3_p.
Proof.
  split; [|split; [|split; [|split; [|split]]]].
  - exists (TPush 0). split; [reflexivity|]. exists (B "GET"), (fields2 qb), []. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [reflexivity|exact promised_b].
  - exists (TPush 0), 7, [HFH3Frames.Headers ok_; HFH3Frames.Data (B "abc")], 200, ok_, (B "abc"). split; [reflexivity|]. split; [right; exists 0; split; [exact push_seen7|reflexivity]|]. split.
    + replace (skipn (skips 7) (heard AtClient 7 (xs (conn push3)))) with [(head_t, UFrame (FHeaders blk_ok)); (data_t, UFrame (FData (B "abc")))] by (vm_compute; reflexivity).
      eapply (G_head _ 7 2 head_t blk_ok (sec_ 7 blk_ok) ok_ None); [vm_compute; tauto|vm_compute; reflexivity|apply G_data, G_end].
    + split; [split; [exact (ok_right (B "abc"))|exists [], [B "abc"]; split; [reflexivity|left; reflexivity]]|]. split; [exact (ok_status [] eq_refl)|vm_compute; reflexivity].
  - exists 7, 2, (TPush 0). split; [reflexivity|]. split; [right; exists 0; split; [exact push_seen7|reflexivity]|apply in_message_dec; vm_compute; reflexivity].
  - intros i p (x & E & L & M). apply code_inj in E as <-. destruct L as [(_ & X)|(q & P & X)]; [discriminate X|]. apply push_only in P as [-> ->]. exists (TPush 0). split; [|reflexivity]. apply in_message_dec in M.
    assert (L : p < 12). { apply in_message_dec in M as (v & txt & u & w & E & _ & L). assert (Z : len (octets (heard AtClient 7 (xs (conn push3)))) = 12) by (vm_compute; reflexivity). rewrite <- Z, E. unfold octets in *. rewrite flat_map_app, length_app. cbn [flat_map fst]. rewrite length_app. destruct L as [_ L]. eapply Nat.lt_le_trans; [exact L|]. apply Nat.add_le_mono_l, Nat.le_add_r. }
    assert (F : forallb (fun p => negb (in_message 0 (heard AtClient 7 (xs (conn push3))) p) || SKH3Push23Ex.takeb 7 p (TPush 0) push3) (seq 0 12) = true) by (vm_compute; reflexivity).
    pose proof (proj1 (forallb_forall _ _) F p ltac:(apply in_seq; lia)) as Q. cbv beta in Q. rewrite M in Q. exact (SKH3Push23Ex.takeb_ok _ _ _ _ Q).
  - intros a b _ (j & X & _). apply (code_inj (TPush 0) (TReq j)) in X. discriminate X.
  - intros a e b i p _ _ _. cbn. lia.
Qed.
(** All that the origin made here says "abc", and has no entity tag. *)
Definition steady : world := fun _ _ => Some (Show (Conditional.mkRep true None None false) (B "abc")).
Lemma decoded_all s fs f n : In (XDec AtClient (Deliver s fs f) n) (xs (conn push3)) -> n = 0 \/ fs = ok_.
Proof. intros I. vm_compute in I. repeat (destruct I as [I|I]; [try discriminate I; injection I as <- <- <- <-; first [left; reflexivity|right; reflexivity]|]). destruct I. Qed.
Lemma answers_abc n m a : ans3 base3 push3 n m a -> a = mkResp 200 [] (B "abc").
Proof.
  intros (x & i & es & st & gs & d & _ & L & G & (_ & is_ & bs & -> & Sc) & Rc & ->). assert (D : i = 0 \/ i = 7).
  { destruct L as [(Rq & _)|(q & P & _)]; [left|right; exact (proj1 (push_only _ _ P))]. destruct i as [|[|[|[|[|[|[|[|i]]]]]]]]; try discriminate Rq; [reflexivity|exfalso..];
      (replace (heard AtClient _ (xs (conn push3))) with (@nil (bytes * unit3)) in G by (vm_compute; reflexivity)); rewrite skipn_nil in G; inversion G; subst; destruct Sc as [Sc|(tr & Sc)]; discriminate Sc. }
  assert (H : gs = ok_ /\ bs = [B "abc"]); [|destruct H as [-> ->]; rewrite (HFH3Fields.status_unique _ _ _ Rc (ok_status [] eq_refl)); vm_compute; reflexivity]. destruct D as [->| ->].
  - replace (skipn (skips 0) (heard AtClient 0 (xs (conn push3)))) with [(vow_t x00, UFrame (FPromise 0 blk_b)); (head_t, UFrame (FHeaders blk_ok)); (data_t, UFrame (FData (B "abc")))] in G by (vm_compute; reflexivity).
    inversion G as [| | |? ? ? ? ? es1 G1|]; subst. inversion G1 as [|? ? ? s fs f l es2 I S G2| | |]; subst. inversion G2 as [| |? ? ? ? es3 G3| |]; subst. inversion G3; subst. destruct (decoded_all _ _ _ _ I) as [X| ->]; [discriminate X|]. destruct Sc as [Sc|(tr & Sc)]; [|discriminate Sc]. injection Sc as _ <- <-. auto.
  - replace (skipn (skips 7) (heard AtClient 7 (xs (conn push3)))) with [(head_t, UFrame (FHeaders blk_ok)); (data_t, UFrame (FData (B "abc")))] in G by (vm_compute; reflexivity).
    inversion G as [|? ? ? s fs f l es2 I S G2| | |]; subst. inversion G2 as [| |? ? ? ? es3 G3| |]; subst. inversion G3; subst. destruct (decoded_all _ _ _ _ I) as [X| ->]; [discriminate X|]. destruct Sc as [Sc|(tr & Sc)]; [|discriminate Sc]. injection Sc as _ <- <-. auto.
Qed.
Definition tg_p := match target_of ask3_b with Some t => t | None => HFCacheRangeEx.root_uri end.
Definition item_p : @item (unit * nat) := Item (HFCacheRangeInvalidation.Slot tg_p (record_of ex3_p) false) (B "abc") (on3 (TPush 0)) ex3_p [] 0.
Local Abbreviation seen_p := (Seen_ ru cc sc base3 unit all3 (fun _ => []) (fun _ => push3) (fun _ _ => 6)).
(** The promise is decoded, the response is made for the promised request,
    stored, and answers a request for the same target that is never sent.
    It is used by its freshness, as any stored response.  So no push stream
    has to be open. *)
Theorem pushed3 o v r strict : FSH3PushMsg.Linked lanes_p o v r plain push3 /\ Runs_ ru cc sc unit all3 (fun _ => push3) /\ Trusted_all ru cc sc unit all3 (fun _ => push3) /\ Clocks unit (fun _ _ => 6) /\
  True_made steady 2027 (Made_ ru cc sc base3 unit all3 (fun _ => []) (fun _ => push3) (fun _ _ => 6)) /\ seen_p (on3 (TPush 0)) ex3_p /\ ~ Opened 4 (conn push3) /\
  run seen_p (fun _ _ => False) SKReuseEx.rl SKReuseEx.sure HFCacheRangeEx.no_extensions strict [Note 10 (Took (on3 (TPush 0)) ex3_p) []] 10 [item_p] /\
  Leave (fun _ _ => False) SKReuseEx.rl strict [Note 10 (Took (on3 (TPush 0)) ex3_p) []] 14 [item_p] ask3_b item_p (HFCacheAge.emit 9 []) (Direct_ SKReuseEx.seen_at) /\ Full_get item_p /\ it_body item_p = B "abc".
Proof.
  pose proof (push3_linked o v r) as K. split; [exact K|]. split; [intros c; split; [exact (proj1 K)|exact (FSH3PushMsg.push_good _ _ _ _ _ _ K)]|]. split; [intros c; exact (SKH3Push23Ex.trusted_by _ _ _ _ _ ru cc sc _ K ltac:(vm_compute; reflexivity) push3 [] (eq_sym (app_nil_r _)))|].
  split; [intros c a b _; apply Nat.le_refl|]. split; [|split; [exact log3_push|split; [intros O; apply openedb_is in O; vm_compute in O; discriminate O|split; [|split; [|split; [split; reflexivity|reflexivity]]]]]].
  - intros q g a (c & j & n & m & i & p & k & t0 & _ & An & _). apply answers_abc in An as ->. split; [|discriminate]. intros _ _. eexists. split; [reflexivity|]. split; [intros e X; vm_compute in X; discriminate X|reflexivity].
  - eapply R_step with (t0 := 0); [constructor|lia|]. eapply (S_took _ _ _ _ _ _ _ _ _ _ _ []); [exact log3_push|reflexivity| |]; [unfold Swept; destruct (target_of _); [exists []; constructor|reflexivity]|]. right. exists item_p. split; [|reflexivity].
    exists tg_p, HFCachePolicyEx.client, HFCacheRangeEx.raw, false, False, SKReuseEx.no_ranges, (HFCacheRangeHeaders.store_headers HFCacheRangeEx.raw []). split; [vm_compute; reflexivity|]. split; [|reflexivity]. apply SKReuseEx.plain_store; vm_compute; reflexivity.
  - split; [reflexivity|]. split; [now left|]. split; [|intros i' o' [<-|[]] _; apply Nat.le_refl]. split; [apply SKReuseEx.key_ok; vm_compute; reflexivity|]. split; [reflexivity|]. split; [left; intros arg []|].
    exact (hit_now _ [] 5 ask3_b (or_introl eq_refl) (or_introl eq_refl) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
Qed.
End Cache3.
