(** * SK-Q7-E3-C2 (file SKCutThreeEx): beginnings and ends over HTTP/3
      (T132, T136, T140)

    - [short_cut]: of the response of [SKPartThreeEx.short3] the client has
      the field section and no content.  At no moment can a cache put it down
      as a whole, and at the last one it can as a beginning;
    - [reset_cut]: the server resets its stream, and the client has the field
      section and "hi": it is given up ([SKCut.Given_up]);
    - [push_unended]: the pushed response of [SKCacheThreeEx.push3] is not
      seen to its end, and cannot be put down as a whole;
    - [push_ended] (the regression): with the end seen, it can.  Every
      condition of [SKCutLink.push_after_write] holds on that connection, the
      one on when pushed responses are made with them ([push_prompted]).

    These are executions of the model.  No axiom. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFHpackWire HFXH3Free HFXH3Units HFXH3Plays HFXH3Joint HFXH3JointEx HFXH3End HFXBackH3 HXMade3 HSH3Fit HFXPairEx TRConn3 TRCommon TRGate TRDesyncThree TRUnits3 TRSpots TRExact3 TRVia3Ex TRMade3Ex TRTalk FSJoinGap FSH3Side FSH3Local FSH3Conf FSH3Runs FSH3Stage FSH3Done FSH3Msg FSH3Entry FSH3Push FSH3Push23 FSH3PushConf FSH3PushMsg FSH3PushCheck FSH3Push23Ex FS23Nine FS23Trust.
From FvHttp Require HFH3Fields HFH3Frames HFH3Message HFH3Examples HFContext SKH3Push23 SKH3Push23Ex SKReuseSD SKReuseEx SKCacheLinkEx.
From FvHttp Require Import SKReuse SKCacheRun SKCacheLink SKCacheGrant SKCacheRunEx SKCacheThreeEx SKPart SKPartRun SKPartLink SKPartThreeEx SKCut SKCutLink.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation conn := FSH3Push.conn.
Local Abbreviation mkResp := HFContext.mkResp.
Local Abbreviation the_tag := SKReuseEx.the_tag.
Local Abbreviation fields2 := HFXH2PairEx.fields2.
Local Abbreviation all3 := (fun _ : unit => Http3).


(** ** What has come is a beginning *)
Definition at3 (x : tx) : unit * nat := (tt, code x).
Section Caches.
Variables (ru : QARead.rule) (cc : HFClientConn.ccfg) (sc : HFServerConn.scfg).
Local Abbreviation Seen3 t clk par := (Seen_at ru cc sc base3 unit all3 (fun _ => []) (fun _ => t) (fun _ => clk) (fun _ => par)).
Local Abbreviation alone := (fun _ _ : nat => False).
Lemma no_end_whole t clk par x ex : (forall i, ~ In (CEnd AtClient i) (conn t)) -> ~ Seen3 t clk par x ex true.
Proof.
  intros N (a & b & E & (_ & (y & i & es & st & gs & d & _ & I) & _) & _). apply (N i). cbn in E. rewrite E, conn_app. apply in_or_app. now left.
Qed.
Lemma short_cut3 m : m = B "GET" -> cut3 short3 (code (TReq 0)) m (x_ans ex_short).
Proof.
  intros ->. exists (TReq 0), 0, [HFH3Frames.Headers head_200], 200, head_200, []. split; [reflexivity|]. split; [left; auto|]. split; [|split; [|split; [|split; [|split; [|vm_compute; reflexivity]]]]].
  - replace (skipn (skips 0) (heard AtClient 0 (xs (conn short3)))) with [(frame_of blk_200, UFrame (FHeaders blk_200))] by (vm_compute; reflexivity).
    eapply (G_head _ 0 0 (frame_of blk_200) blk_200 (sec_ 0 blk_200) head_200 None); [vm_compute; tauto|vm_compute; reflexivity|apply G_end].
  - exists []. left. vm_compute. reflexivity.
  - exact (ok_status [(B "etag", SKH2Reach.tag_)] eq_refl).
  - vm_compute. reflexivity.
  - apply no_ends.
Qed.
Theorem short_cut o v r : FSH3PushMsg.Linked lanes_p o v r plain short3 /\ Trusted_of ru cc sc Http3 short3 /\ Seen3 short3 (fun _ => 6) alone (at3 (TReq 0)) ex_short false /\
  (forall clk par x ex, ~ Seen3 short3 clk par x ex true) /\ Says (ans3_end base3 short3 (code (TReq 0)) (B "GET")) (cut3 short3 (code (TReq 0)) (B "GET")) (broke3 short3 (code (TReq 0))) (Beginning (x_ans ex_short)).
Proof.
  destruct (short_as_whole ru cc sc o v r) as (K & T & (Rq & _ & So & Tk & T1 & T2) & _). split; [exact K|]. split; [exact T|]. split; [|split].
  - exists short3, []. split; [symmetry; apply app_nil_r|]. split; [|split; [|intros j []]].
    + split; [exact Rq|]. split; [exact (short_cut3 _ eq_refl)|]. split; [exact So|]. split; [intros; cbn; lia|cbn; lia].
    + right. exact Tk.
  - intros clk par x ex. apply no_end_whole, no_ends.
  - apply Sy_some; [exact (short_cut3 _ eq_refl)|]. intros [(x & i & _ & _ & [I|I])|[I|(w & I)]]; vm_compute in I; repeat (destruct I as [I|I]; [discriminate I|]); destruct I.
Qed.

(** ** A reset *)
Definition reset3 : list qev := wire_ greet ++ asks_ 0 (blk_ x61) (fields2 qa) ++ mk (TReq 0) ++ [QPut 0 (says_ AtServer 0 blk_200 head_200); QPut 0 (CX (XSay AtServer 0 hi_t (UFrame (FData (B "hi"))) None))] ++
  wire_ (reads_ AtClient 0 blk_200 head_200 ++ [come 0 4; CX (XRead AtClient 0 hi_t (UFrame (FData (B "hi"))))]) ++ takes_ 0 0 14 (TReq 0) ++ [QConn (CX (XReset AtServer 0))].
Theorem reset3_linked o v r : FSH3PushMsg.Linked lanes_p o v r plain reset3.
Proof.
  apply linked_plain; [vm_compute; reflexivity|vm_compute; reflexivity|push_play| |vm_compute; repeat constructor|unit_lanes|vm_compute; reflexivity|vm_compute; reflexivity].
  unfold push_fits. cbv zeta. generalize (v AtClient) (v AtServer). intros a b. destruct o, r, a, b; vm_compute; reflexivity.
Qed.
Lemma reset_open i : ~ In (CEnd AtClient i) (conn reset3).
Proof. intros I. vm_compute in I. repeat (destruct I as [I|I]; [discriminate I|]). destruct I. Qed.
Lemma reset_cut3 : cut3 reset3 (code (TReq 0)) (B "GET") (x_ans ex3_a).
Proof.
  exists (TReq 0), 0, [HFH3Frames.Headers head_200; HFH3Frames.Data (B "hi")], 200, head_200, [B "hi"]. split; [reflexivity|]. split; [left; auto|]. split; [|split; [|split; [|split; [|split; [|vm_compute; reflexivity]]]]].
  - replace (skipn (skips 0) (heard AtClient 0 (xs (conn reset3)))) with [(frame_of blk_200, UFrame (FHeaders blk_200)); (hi_t, UFrame (FData (B "hi")))] by (vm_compute; reflexivity).
    eapply (G_head _ 0 0 (frame_of blk_200) blk_200 (sec_ 0 blk_200) head_200 None); [vm_compute; tauto|vm_compute; reflexivity|apply G_data, G_end].
  - exists []. left. vm_compute. reflexivity.
  - exact (ok_status [(B "etag", SKH2Reach.tag_)] eq_refl).
  - vm_compute. reflexivity.
  - apply reset_open.
Qed.
Theorem reset_cut o v r : FSH3PushMsg.Linked lanes_p o v r plain reset3 /\ Trusted_of ru cc sc Http3 reset3 /\ Seen3 reset3 (fun _ => 6) alone (at3 (TReq 0)) ex3_a false /\
  (forall clk par x ex, ~ Seen3 reset3 clk par x ex true) /\ Says (ans3_end base3 reset3 (code (TReq 0)) (B "GET")) (cut3 reset3 (code (TReq 0)) (B "GET")) (broke3 reset3 (code (TReq 0))) (Given_up (x_ans ex3_a)).
Proof.
  pose proof (reset3_linked o v r) as K. split; [exact K|]. split; [exact (SKH3Push23Ex.trusted_by _ _ _ _ _ ru cc sc _ K ltac:(vm_compute; reflexivity) reset3 [] (eq_sym (app_nil_r _)))|]. split; [|split].
  - exists reset3, []. split; [symmetry; apply app_nil_r|]. split; [|split; [right; exact (all_taken reset3 0 14 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity))|intros j []]].
    split; [apply (req_first reset3); vm_compute; reflexivity|]. split; [exact reset_cut3|]. split; [apply (message_at _ 0 0); vm_compute; reflexivity|]. split; [intros; cbn; lia|cbn; lia].
  - intros clk par x ex. apply no_end_whole, reset_open.
  - apply Sy_cut; [exact reset_cut3|]. left. exists (TReq 0), 0. split; [reflexivity|]. split; [left; auto|]. left. vm_compute. tauto.
Qed.

(** ** A pushed response *)
Theorem push_unended clk par x ex : ~ Seen3 push3 clk par x ex true.
Proof. apply no_end_whole. intros i I. vm_compute in I. repeat (destruct I as [I|I]; [discriminate I|]). destruct I. Qed.
Definition push3e : list qev := push3 ++ [QConn (CEnd AtClient 7)].
Theorem push3e_linked o v r : FSH3PushMsg.Linked lanes_p o v r plain push3e.
Proof.
  apply linked_plain; [vm_compute; reflexivity|vm_compute; reflexivity|push_play| |vm_compute; repeat constructor|unit_lanes|vm_compute; reflexivity|vm_compute; reflexivity].
  unfold push_fits. cbv zeta. generalize (v AtClient) (v AtServer). intros a b. destruct o, r, a, b; vm_compute; reflexivity.
Qed.
Lemma same_seen i q : Push_seen (conn push3e) i q <-> Push_seen (conn push3) i q.
Proof. unfold Push_seen. replace (xs (conn push3e)) with (xs (conn push3)) by (unfold push3e; rewrite conn_app, xs_app; symmetry; apply app_nil_r). tauto. Qed.
Lemma same_xs : xs (conn push3e) = xs (conn push3). Proof. unfold push3e. rewrite conn_app, xs_app. apply app_nil_r. Qed.
Lemma whole_push : ans3_end base3 push3e (code (TPush 0)) (B "GET") (x_ans ex3_p).
Proof.
  exists (TPush 0), 7, [HFH3Frames.Headers ok_; HFH3Frames.Data (B "abc")], 200, ok_, (B "abc"). split; [|vm_compute; tauto]. split; [reflexivity|]. split; [right; exists 0; split; [apply same_seen; exact push_seen7|reflexivity]|]. split.
  - replace (skipn (skips 7) (heard AtClient 7 (xs (conn push3e)))) with [(head_t, UFrame (FHeaders blk_ok)); (data_t, UFrame (FData (B "abc")))] by (vm_compute; reflexivity).
    eapply (G_head _ 7 2 head_t blk_ok (sec_ 7 blk_ok) ok_ None); [vm_compute; tauto|vm_compute; reflexivity|apply G_data, G_end].
  - split; [split; [exact (ok_right (B "abc"))|exists [], [B "abc"]; split; [reflexivity|left; reflexivity]]|]. split; [exact (ok_status [] eq_refl)|vm_compute; reflexivity].
Qed.
Local Abbreviation Par := (parent3 push3e).
Lemma seen_pushed : Seen3 push3e (fun _ => 6) Par (at3 (TPush 0)) ex3_p true.
Proof.
  destruct log3_push as (_ & _ & _ & Tk & _). exists push3e, []. split; [symmetry; apply app_nil_r|]. split; [|split].
  - split; [|split; [exact whole_push|split; [|split; [|cbn; lia]]]].
    + exists (TPush 0). split; [reflexivity|]. exists (B "GET"), (fields2 qb), []. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [reflexivity|]. unfold Decoded_promise. rewrite same_xs. exact promised_b.
    + exists 7, 2, (TPush 0). split; [reflexivity|]. split; [right; exists 0; split; [apply same_seen; exact push_seen7|reflexivity]|apply in_message_dec; vm_compute; reflexivity].
    + intros a b _ (j & X & _). apply (code_inj (TPush 0) (TReq j)) in X. discriminate X.
  - right. intros i p (x & E & L & M). cbn [fst snd at3] in *. rewrite same_xs in M. assert (O : octs3 push3 (code (TPush 0)) i p).
    { exists x. split; [exact E|]. split; [|exact M]. destruct L as [L|(q & P & L)]; [now left|right; exists q; split; [now apply same_seen|exact L]]. }
    destruct (Tk _ _ O) as (y & T & Ey). exists y. split; [|exact Ey]. apply in_or_app. now left.
  - intros j _ a1 a2 _ _. cbn. lia.
Qed.

(** What the origin made there is true, in whole and in part. *)
Lemma front_abc a b i m es gs bs st : push3e = a ++ b -> (exists x, on_lane (conn a) i x) -> got3 (conn a) i (skips i) (skipn (skips i) (heard AtClient i (xs (conn a)))) es -> Scans (dir3 i m) es gs bs -> HFH3Fields.response_control gs st ->
  st = 200 /\ SKReuseSD.regular gs = [] /\ (concat bs = [] \/ concat bs = B "abc") /\ (b = [] -> concat bs = B "abc").
Proof.
  intros E (x & L) G (is_ & Sc) Rc. assert (Ex : xs (conn push3) = xs (conn a) ++ xs (conn b)) by (rewrite <- same_xs, E, conn_app; apply xs_app).
  assert (D : i = 0 \/ i = 7).
  { destruct L as [(Rq & _)|(q & P & _)]; [left|right; refine (proj1 (push_only i q _)); destruct P as [U P]; split; [exact U|]; rewrite Ex, heard_app; destruct P as (t1 & t2 & r0 & P); rewrite P; exists t1, t2, (r0 ++ heard AtClient i (xs (conn b))); reflexivity].
    destruct (Nat.eq_dec i 0) as [|N]; [assumption|exfalso]. assert (Z : heard AtClient i (xs (conn push3)) = []) by (destruct i as [|[|[|[|[|[|[|[|i]]]]]]]]; try discriminate Rq; [congruence|vm_compute; reflexivity..]).
    rewrite Ex, heard_app in Z. apply app_eq_nil in Z as [Z _]. rewrite Z, skipn_nil in G. inversion G; subst. destruct Sc as [Sc|(tr & Sc)]; discriminate Sc. }
  assert (Dc : forall s fs f n, In (XDec AtClient (Deliver s fs f) n) (xs (conn a)) -> n = 0 \/ fs = ok_) by (intros s fs f n I; apply (decoded_all s fs f n); rewrite Ex; apply in_or_app; now left).
  assert (Fin : gs = ok_ /\ (bs = [] \/ bs = [B "abc"]) /\ (b = [] -> bs = [B "abc"])); [|destruct Fin as (-> & Fb & Fe); split; [exact (HFH3Fields.status_unique _ _ _ Rc (ok_status [] eq_refl))|split; [vm_compute; reflexivity|split; [destruct Fb as [->| ->]; [now left|now right]|intros Z; now rewrite (Fe Z)]]]].
  assert (Le : b = [] -> heard AtClient i (xs (conn a)) = heard AtClient i (xs (conn push3))) by (intros ->; rewrite Ex, app_nil_r; reflexivity).
  destruct D as [->| ->]; cbn [skips] in G; change (skips 0) with 0 in G || change (skips 7) with 2 in G.
  - assert (H : heard AtClient 0 (xs (conn a)) ++ heard AtClient 0 (xs (conn b)) = [(vow_t x00, UFrame (FPromise 0 blk_b)); (head_t, UFrame (FHeaders blk_ok)); (data_t, UFrame (FData (B "abc")))]) by (rewrite <- heard_app, <- Ex; vm_compute; reflexivity).
    assert (Hb : b = [] -> heard AtClient 0 (xs (conn b)) = []) by (intros ->; reflexivity). cbn [skipn] in G. revert G H Hb. generalize (heard AtClient 0 (xs (conn a))) (heard AtClient 0 (xs (conn b))). intros l l' G H Hb.
    destruct l as [|u1 [|u2 [|u3 l]]]; cbn [app] in H.
    + inversion G; subst. destruct Sc as [Sc|(tr & Sc)]; discriminate Sc.
    + injection H as -> ->. inversion G as [| | |? ? ? ? ? es1 G1|]; subst. inversion G1; subst. destruct Sc as [Sc|(tr & Sc)]; discriminate Sc.
    + injection H as -> -> ->. inversion G as [| | |? ? ? ? ? es1 G1|]; subst. inversion G1 as [|? ? ? s fs f l es2 I S G2| | |]; subst. inversion G2; subst. destruct (Dc _ _ _ _ I) as [X| ->]; [discriminate X|]. destruct Sc as [Sc|(tr & Sc)]; [|discriminate Sc]. injection Sc as _ <- <-. split; [reflexivity|]. split; [now left|]. intros Z. discriminate (Hb Z).
    + injection H as -> -> -> Z. apply app_eq_nil in Z as [-> _]. inversion G as [| | |? ? ? ? ? es1 G1|]; subst. inversion G1 as [|? ? ? s fs f l es2 I S G2| | |]; subst. inversion G2 as [| |? ? ? ? es3 G3| |]; subst. inversion G3; subst. destruct (Dc _ _ _ _ I) as [X| ->]; [discriminate X|]. destruct Sc as [Sc|(tr & Sc)]; [|discriminate Sc]. injection Sc as _ <- <-. auto.
  - assert (H : heard AtClient 7 (xs (conn a)) ++ heard AtClient 7 (xs (conn b)) = heard AtClient 7 (xs (conn push3))) by (rewrite <- heard_app, <- Ex; reflexivity).
    assert (Hb : b = [] -> heard AtClient 7 (xs (conn b)) = []) by (intros ->; reflexivity). revert G H Hb. generalize (heard AtClient 7 (xs (conn a))) (heard AtClient 7 (xs (conn b))). intros l l' G H Hb. vm_compute (heard AtClient 7 (xs (conn push3))) in H.
    destruct l as [|u1 [|u2 [|u3 [|u4 l]]]]; cbn [app] in H; try (cbn [skipn] in G; inversion G; subst; destruct Sc as [Sc|(tr & Sc)]; discriminate Sc).
    + injection H as -> -> -> ->. cbn [skipn] in G. inversion G as [|? ? ? s fs f l es2 I S G2| | |]; subst. inversion G2; subst. destruct (Dc _ _ _ _ I) as [X| ->]; [discriminate X|]. destruct Sc as [Sc|(tr & Sc)]; [|discriminate Sc]. injection Sc as _ <- <-. split; [reflexivity|]. split; [now left|]. intros Z. discriminate (Hb Z).
    + injection H as -> -> -> -> Z. apply app_eq_nil in Z as [-> _]. cbn [skipn] in G. inversion G as [|? ? ? s fs f l es2 I S G2| | |]; subst. inversion G2 as [| |? ? ? ? es3 G3| |]; subst. inversion G3; subst. destruct (Dc _ _ _ _ I) as [X| ->]; [discriminate X|]. destruct Sc as [Sc|(tr & Sc)]; [|discriminate Sc]. injection Sc as _ <- <-. auto.
Qed.
Lemma ended_last a b i : push3e = a ++ b -> In (CEnd AtClient i) (conn a) -> b = [].
Proof.
  intros E I. destruct b as [|e b _] using rev_ind; [reflexivity|exfalso]. unfold push3e in E. rewrite app_assoc in E. apply app_inj_tail in E as [E _].
  assert (J : In (CEnd AtClient i) (conn push3)) by (rewrite E, conn_app; apply in_or_app; now left). vm_compute in J. repeat (destruct J as [J|J]; [discriminate J|]). destruct J.
Qed.
Theorem begun_steady : True_begun ru cc sc base3 unit all3 (fun _ => []) (fun _ => push3e) (fun _ _ => 6) steady 2027.
Proof.
  intros q g a' e (c & a & b & E & j & n & m & i0 & p & k & t0 & _ & An & _). exists (mkResp 200 [] (B "abc")). change (push3e = a ++ b) in E.
  assert (T : True_all steady 2027 g q (mkResp 200 [] (B "abc"))).
  { split; [split; [intros _ _; eexists; split; [reflexivity|]; split; [intros x X; vm_compute in X; discriminate X|reflexivity]|discriminate]|]. split; [intros X; discriminate X|].
    intros _ r n0 _ To. inversion To as [n1 _ V|x z n1 S V|v w h ts ps p0 x z n1 S V]; subst; [vm_compute in V; discriminate V|discriminate S|discriminate S]. }
  split; [|exact T]. destruct e; [change (ans3_end base3 a n m a') in An|change (cut3 a n m a') in An].
  - destruct An as (x & i & es & st & gs & d & (_ & Ol & G & (Acc & is_ & bs & Ed & Sc) & Rc & ->) & I). pose proof (ended_last _ _ _ E I) as Eb.
    destruct (front_abc a b i m es gs bs st E (ex_intro _ x Ol) G) as (-> & Rg & _ & F); [exists is_; destruct Sc as [Sc|(tr & Sc)]; [left|right; exists tr]; (destruct (on_request i) eqn:Rq; unfold dir3; rewrite Rq; exact Sc)|exact Rc|].
    split; [reflexivity|]. split; [exact Rg|]. exists []. cbn. split; [rewrite Ed, (F Eb); reflexivity|reflexivity].
  - destruct An as (x & i & es & st & gs & bs & _ & Ol & G & Sc & Rc & _ & _ & ->). destruct (front_abc a b i m es gs bs st E (ex_intro _ x Ol) G Sc Rc) as (-> & Rg & [F|F] & _); (split; [reflexivity|]; split; [exact Rg|]); cbn; rewrite F; [exists (B "abc")|exists []]; (split; [reflexivity|discriminate]).
Qed.
Lemma steady_strong : Strong_res steady. Proof. intros t t' q q' tg r r' e _ _ E E' _ _ _. injection E as <-. injection E' as <-. reflexivity. Qed.

(** Each pushed response is made when the request is there. *)
Theorem push_prompted : After3 push3e.
Proof.
  intros a b k q t0 E (b' & Ea & Ek). pose proof (spots3_at (Some (TPush q)) (b' ++ b) t0 0) as Q. assert (E' : push3e = t0 ++ QMake (Some (TPush q)) :: b' ++ b) by (rewrite E, Ea, <- app_assoc; reflexivity). rewrite <- E' in Q.
  assert (Sp : exists n0 n1, spots3 0 push3e = [(Some (TReq 0), n0); (Some (TPush 0), n1)] /\ openedb 0 (conn (firstn n1 push3e)) = true) by (eexists _, _; split; [vm_compute; reflexivity|vm_compute; reflexivity]). destruct Sp as (n0 & n1 & Sp & Op).
  rewrite Sp in Q. destruct (len (makes t0)) as [|[|m]]; cbn in Q; [discriminate Q| |destruct m; discriminate Q]. injection Q as <- ->. exists 0. split; [do 3 eexists; vm_compute; tauto|].
  apply openedb_is. rewrite E', firstn_app, firstn_all, Nat.sub_diag in Op. cbn [firstn] in Op. now rewrite app_nil_r in Op.
Qed.

Local Abbreviation No := (fun (_ : unit * nat) (_ : nat) => False).
Local Abbreviation rl := SKReuseEx.rl.
Local Abbreviation sure := SKReuseEx.sure.
Local Abbreviation seen_e := (Seen3 push3e (fun _ => 6) Par).
Definition group_p : @group (unit * nat) := Group (HFCacheRangeInvalidation.Slot tg_p (record_of ex3_p) false) (Bit (at3 (TPush 0)) ex3_p true [CacheMore.mkPiece 0 (B "abc")]) [] [] 0.
Theorem push_ended o v r strict : FSH3PushMsg.Linked lanes_p o v r plain push3e /\ Runs_ ru cc sc unit all3 (fun _ => push3e) /\ Trusted_all ru cc sc unit all3 (fun _ => push3e) /\ Clocks unit (fun _ _ => 6) /\
  (forall c : unit, Turned ru cc sc base3 [] Http3 push3e) /\ True_begun ru cc sc base3 unit all3 (fun _ => []) (fun _ => push3e) (fun _ _ => 6) steady 2027 /\ Strong_res steady /\
  Prompted_ ru cc sc base3 unit all3 (fun _ => []) (fun _ => push3e) (fun _ => Par) /\ seen_e (at3 (TPush 0)) ex3_p true /\
  prun seen_e rl sure HFCacheRangeEx.no_extensions strict SKReuseEx.no_ranges [PNote 10 (SKPartRun.PTook (at3 (TPush 0)) ex3_p true) []] 10 [group_p] /\
  PGrant No rl strict [PNote 10 (SKPartRun.PTook (at3 (TPush 0)) ex3_p true) []] 14 [group_p] (Want ask3_b 14) SKReuseEx.seen_at group_p (HFCacheAge.emit 9 []) On_self /\ Body_get group_p /\ Whole_of group_p (B "abc").
Proof.
  pose proof (push3e_linked o v r) as K. split; [exact K|]. split; [intros c; split; [exact (proj1 K)|exact (FSH3PushMsg.push_good _ _ _ _ _ _ K)]|]. split; [intros c; exact (SKH3Push23Ex.trusted_by _ _ _ _ _ ru cc sc _ K ltac:(vm_compute; reflexivity) push3e [] (eq_sym (app_nil_r _)))|].
  split; [intros c a b _; apply Nat.le_refl|]. split; [intros _ X; discriminate X|]. split; [exact begun_steady|]. split; [exact steady_strong|]. split; [exact (after3_prompted _ _ _ _ _ _ push_prompted)|]. split; [exact seen_pushed|]. split; [|split; [|split]].
  - eapply PR_step with (t0 := 0); [constructor|lia|]. eapply P_took with (c0 := []); [exact seen_pushed|reflexivity|unfold Swept_g; destruct (target_of _); [exists []; constructor|reflexivity]|].
    eapply (St_new _ _ _ _ _ _ _ _ tg_p); [|vm_compute; reflexivity]. exists HFCachePolicyEx.client, HFCacheRangeEx.raw, false, False, (HFCacheRangeHeaders.store_headers HFCacheRangeEx.raw []), None. split; [|reflexivity]. apply SKReuseEx.plain_store; vm_compute; reflexivity.
  - split; [cbn; lia|]. split.
    + split; [apply SKReuseEx.key_ok; vm_compute; reflexivity|]. split; [reflexivity|]. split; [now left|]. split; [reflexivity|]. split; [left; intros arg []|].
      exact (hit_now _ [] 5 ask3_b (or_introl eq_refl) (or_introl eq_refl) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
    + intros G' o' g' (_ & _ & H). assert (Q : In G' [group_p]); [|destruct Q as [<-|[]]; apply Nat.le_refl]. destruct g'; [|exact (proj1 H)..]. destruct H as ((y & ey & ch & c0 & rest & G0 & st' & E & _) & _). discriminate E.
  - constructor; [split; [vm_compute; reflexivity|now left]|constructor].
  - split; [intros i v0; reflexivity|]. eexists. split; [now left|]. right. repeat split; vm_compute; reflexivity.
Qed.
End Caches.
