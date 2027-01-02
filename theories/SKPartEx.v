(** * SK-Q7-E3-C (file SKPartEx): parts that are put together, rightly and
      not

    - [filled] (T130): a 200 breaks off after two octets of four; a request
      comes at 11; the rest is asked for and comes at 12, with the same strong
      tag; the whole answers the request.  Every condition of
      [SKPartRun.fill_while_waiting] holds, and the resource is written at 20
      to show that the world is not a constant one;
    - [mixed_weak] (T129): the same with a weak tag, and a write between: each
      response is true when it is made, the octets have no gap and the length
      is right, and the whole is what the resource never had;
    - [mixed_targets]: the same with a strong tag and two resources.  Each
      resource keeps the rule for strong tags; the tag alone is no identity;
    - [guessed_length]: the same with one resource, one strong tag and a
      length that nobody stated: a beginning that looks like the whole.

    Exchanges are given with their times, and are not on a connection.  These
    are executions of the model.  No axiom. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require SKReuseSD FSH2Resp.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HFUri HFOrigin Conditional Range Cache CacheMore Origin Client206 HFContext HFStatus HFMedia HFMultipart HFReceive HFRepr HFCacheRange HFCacheRangeEx HFCacheRangeUnion HFCacheRangeHeaders HFCacheRangeInvalidation HFCacheValidate HFCacheValidateRequest HFCachePolicyStore HFCachePolicyUse HFCachePolicyEx HFCacheAgeServe HFCacheAgeEx SKReuse SKReuseEx SKCacheRun SKCacheRunEx SKCacheGrant SKPart SKPartRun.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Octets and truth, by looking *)
Lemma joins_two u v i x : has_byte [mkPiece 0 u; mkPiece (len u) v] i x <-> has_byte [mkPiece 0 (u ++ v)] i x.
Proof.
  split.
  - intros (p & j & [<-|[<-|[]]] & -> & N); cbn [p_first p_data] in *.
    + exists (mkPiece 0 (u ++ v)), j. split; [now left|]. split; [reflexivity|]. cbn [p_data]. rewrite nth_error_app1; [exact N|]. apply nth_error_Some. congruence.
    + exists (mkPiece 0 (u ++ v)), (len u + j). split; [now left|]. split; [reflexivity|]. cbn [p_data]. rewrite nth_error_app2 by lia. now replace (len u + j - len u) with j by lia.
  - intros (p & j & [<-|[]] & -> & N). cbn [p_first p_data] in *. destruct (le_lt_dec (len u) j) as [L|L].
    + exists (mkPiece (len u) v), (j - len u). split; [right; now left|]. cbn. split; [lia|]. now rewrite nth_error_app2 in N by lia.
    + exists (mkPiece 0 u), j. split; [now left|]. split; [reflexivity|]. now rewrite nth_error_app1 in N by lia.
Qed.
Lemma holds_single a p l : placed (rfields a) (rbody a) = Some p -> Holds206 a l -> l = [p].
Proof.
  intros P (_ & [(p' & P' & ->)|(N & _)]); [congruence|]. unfold placed, client_part in P. unfold values in N. rewrite N in P. discriminate P.
Qed.
Lemma true_200 W y t q r a : W t q = Some r -> Tells r a -> status a = 200 -> rbody a = sh_body r -> (values s_content_length a = [] \/ values s_content_length a = [dec (len (sh_body r))]) -> (forall m n, dec m = dec n -> m = n) -> True_all W y t q a.
Proof.
  intros E T S Bo Cl Inj. split; [split; [intros _ _; exists r; auto|intros X; congruence]|]. split; [intros X; congruence|]. intros _ r' n E' To. rewrite E in E'. injection E' as <-. inversion To as [n0 _ V|x z n0 S'|v m b ts ps p x z n0 S']; subst; [|congruence..]. destruct Cl as [C|C]; rewrite C in V; [discriminate V|]. injection V as V. symmetry. now apply Inj.
Qed.
Lemma true_206 W y t q r a x z o : W t q = Some r -> Tells r a -> status a = 206 -> client_part (rfields a) = Some o -> (o = CRSat x z (len (sh_body r)) \/ o = CRSatU x z) -> placed (rfields a) (rbody a) = Some (x, rbody a) -> InData (sh_body r) (x, rbody a) -> True_all W y t q a.
Proof.
  intros E T S C O P I. split; [split; intros X; congruence|]. split.
  - intros _ _. exists r. split; [exact E|]. split; [exact T|]. split; [exists [(x, rbody a)]; split; [exact S|left; eauto]|]. intros ps H. rewrite (holds_single _ _ _ P H). constructor; [exact I|constructor].
  - intros _ r' n E' To. rewrite E in E'. injection E' as <-. inversion To as [n0 S'|x' z' n0 _ V|v m b ts ps p x' z' n0 _ N]; subst; [congruence| |].
    + rewrite C in V. destruct O as [-> | ->]; [congruence|discriminate V].
    + unfold client_part in C. unfold values in N. rewrite N in C. discriminate C.
Qed.
Lemma dec_one m n : dec m = dec n -> m = n.
Proof. intros E. rewrite <- (proj2 (H1Ser.dec_ok m)), E. apply H1Ser.dec_ok. Qed.

(** ** The responses *)
Definition rest_ask (q : request) : request := mkRequest (req_method q) (req_target q) (req_version q) ((s_range, B "bytes=2-") :: req_fields q) (req_body q) (req_trailers q).
Definition shown_ (e : etag) (b : bytes) : shown := Show (mkRep true (Some e) None false) b.
Definition start_ (t : field) : resp := mkResp 200 [t; (s_content_length, B "4")] (B "ab").
Definition tail_ (t : field) (cr b : bytes) : resp := mkResp 206 [t; (s_content_range, cr)] b.
Definition weak_tag : field := (s_etag, B "W/" ++ [x22; x76; x22]).
Definition strong_v := mkEtag false (B "v").
Definition weak_v := mkEtag true (B "v").

(** ** Rightly (T130) *)
Definition cut_ := Exch ask_a (start_ tag) 5 10.
Definition rest_ := Exch (rest_ask ask_a) (tail_ tag (B "bytes 2-3/4") (B "cd")) 11 12.
Definition world_ : world := fun t _ => Some (if t <? 20 then shown_ strong_v (B "abcd") else new_).
Definition Saw_ (x : nat) (ex : exch) (ended : bool) : Prop := (x = 0 /\ ex = cut_ /\ ended = false) \/ (x = 1 /\ ex = rest_ /\ ended = true).
Definition made_ (q : request) (g : nat) (a : resp) : Prop := (q = ask_a /\ g = 6 /\ a = mkResp 200 [tag; (s_content_length, B "4")] (B "abcd")) \/ (q = rest_ask ask_a /\ g = 11 /\ a = x_ans rest_).
Definition bit_0 : @bit nat := Bit 0 cut_ false [mkPiece 0 (B "ab")].
Definition bit_1 : @bit nat := Bit 1 rest_ true [mkPiece 2 (B "cd")].
Definition first_ : @group nat := Group (Slot tg_a (record_of cut_) false) bit_0 [] [] 0.
Definition both_ strict : @group nat := joined strict (mkSt (s_uri (g_st first_)) s_GET (s_req (g_st first_)) 200 (overlay raw (s_resp (g_st first_)) (rfields (x_ans rest_))) 11 12) bit_1 first_ [].
Definition past_ : list (@pnote nat) := [PNote 12 (PTook 1 rest_ true) [first_]; PNote 10 (PTook 0 cut_ false) []].
Local Abbreviation cap_ := (byte_cache clocked).
Lemma admits_ st kept : s_req_method st = s_GET -> s_status st = 200 \/ s_status st = 206 -> Cache.has d_no_store (cc (s_resp st)) = false -> Cache.has d_no_store (cc (s_req st)) = false ->
  Cache.has d_must_understand (cc (s_resp st)) = false -> admission client standard rl st kept false False.
Proof.
  intros M S N N' U. unfold admission. rewrite !base_only. split; [now apply get_ok|]. split; [lia|]. split; [unfold status_rule; rewrite U; split; [intros _; cbn; lia|discriminate]|].
  split; [now apply ordinary_release|]. split; [apply local_headers|]. split; [apply private_grants|]. right. right. right. right. left. destruct S as [-> | ->]; cbn; tauto.
Qed.
Lemma quiet_sweep t ex c : HFMethod.c_safe (HFMethod.classify no_extensions (req_method (x_ask ex))) = true -> target_of (x_ask ex) = Some tg_a -> @Swept_g nat no_extensions t ex c c.
Proof.
  intros Sf T. unfold Swept_g. rewrite T. exists []. assert (Q : forall G : @group nat, ~ chosen no_extensions (req_method (x_ask ex)) (status (x_ans ex)) tg_a [] (g_id G)) by (intros G (F & _); unfold fires in F; rewrite Sf in F; discriminate F).
  induction c as [|G c IH]; [constructor|]. apply GW_keep; [apply Q|exact IH].
Qed.
Lemma new_0 : New_bit rl cap_ 0 cut_ false bit_0.
Proof.
  exists client, raw, false, False, (rfields (x_ans cut_)), (Some (HFCacheRange.Entry 200 (rfields (x_ans cut_)) [mkPiece 0 (B "ab")] true)). split; [|split; [reflexivity|discriminate]].
  apply (Partial client standard rl (record_of cut_) raw false False cap_ (x_ask cut_) (x_ans cut_) false (HFCacheRange.Entry 200 (rfields (x_ans cut_)) [mkPiece 0 (B "ab")] true)); [repeat split|apply raw_keeps|reflexivity|]. split.
  - split; [apply admits_; vm_compute; auto|]. split; [apply known_bytes; vm_compute; repeat constructor|]. split; [vm_compute; reflexivity|]. split; [reflexivity|now left].
  - split; [now apply interrupted_get|]. split; [reflexivity|]. split; [exists raw; split; [apply raw_keeps|reflexivity]|reflexivity].
Qed.
Lemma new_1 : New_bit rl cap_ 1 rest_ true bit_1.
Proof.
  exists client, raw, false, False, (rfields (x_ans rest_)), (Some (HFCacheRange.Entry 206 (rfields (x_ans rest_)) [mkPiece 2 (B "cd")] true)). split; [|split; [reflexivity|discriminate]].
  apply (Partial client standard rl (record_of rest_) raw false False cap_ (x_ask rest_) (x_ans rest_) true (HFCacheRange.Entry 206 (rfields (x_ans rest_)) [mkPiece 2 (B "cd")] true)); [repeat split|apply raw_keeps|reflexivity|]. split.
  - split; [apply admits_; vm_compute; auto|]. split; [apply known_bytes; vm_compute; repeat constructor|]. split; [vm_compute; reflexivity|]. split; [reflexivity|now right].
  - split; [apply read_parts; [|discriminate]; split; [reflexivity|]; left; exists (2, B "cd"); split; [vm_compute; reflexivity|reflexivity]|]. split; [reflexivity|]. split; [exists raw; split; [apply raw_keeps|reflexivity]|reflexivity].
Qed.
Lemma join_ : Joins raw bit_1 strong_v first_ [].
Proof.
  constructor.
  - split; vm_compute; reflexivity.
  - split; [split; [vm_compute; reflexivity|now right]|vm_compute; reflexivity].
  - intros H [<-|[]]. split; [vm_compute; reflexivity|]. split; [reflexivity|]. constructor; [split; [vm_compute; reflexivity|now left]|constructor].
  - intros H [].
  - apply raw_updates.
Qed.
Lemma strong_ : Strong_res world_.
Proof.
  intros t t' q q' tg r r' e _ _ E E' T T' _. unfold world_ in *. injection E as <-. injection E' as <-. unfold tag_is in *. destruct (t <? 20), (t' <? 20); try reflexivity; cbn in T, T'; rewrite <- T in T'; discriminate T'.
Qed.
Lemma tells_ e b a : resp_etag (rfields a) = Some e -> Tells (shown_ e b) a. Proof. intros E e' T. rewrite E in T. injection T as <-. reflexivity. Qed.
Lemma all_true : forall q t a, made_ q t a -> True_all world_ 2027 t q a.
Proof.
  intros q t a [(-> & -> & ->)|(-> & -> & ->)].
  - apply (true_200 _ _ _ _ (shown_ strong_v (B "abcd"))); [reflexivity|apply tells_; vm_compute; reflexivity|reflexivity|reflexivity|right; vm_compute; reflexivity|exact dec_one].
  - apply (true_206 _ _ _ _ (shown_ strong_v (B "abcd")) _ 2 3 (CRSat 2 3 4)); [reflexivity|apply tells_; vm_compute; reflexivity|reflexivity|vm_compute; reflexivity|now left|vm_compute; reflexivity|split; [vm_compute; reflexivity|cbn; lia]].
Qed.
Theorem filled strict obs : let G := both_ strict in let w := Want ask_a 11 in let No := (fun (_ : nat) (_ : nat) => False) in
  prun Saw_ rl sure no_extensions strict cap_ past_ 12 [G] /\ Strong_checks past_ /\ PGrant No rl strict past_ 12 [G] w obs G (s_resp (g_st G)) On_fill /\ Body_get G /\ Whole_of G (B "abcd") /\
  (forall q t a, made_ q t a -> True_all world_ 2027 t q a) /\ (forall x ex ended, Saw_ x ex ended -> Owned_part made_ (fun _ => True) x ex ended) /\ Strong_res world_ /\ Ranged_world world_ /\
  w_at w <= x_sent rest_ /\ x_got cut_ < w_at w /\ world_ 20 ask_a = Some new_ /\ sh_body new_ <> B "abcd".
Proof.
  cbv zeta. split; [|split; [|split; [|split; [|split; [|split; [exact all_true|split; [|split; [exact strong_|split; [|split; [cbn; lia|split; [cbn; lia|split; [reflexivity|intros X; vm_compute in X; discriminate X]]]]]]]]]]]].
  - eapply PR_step with (t0 := 10); [eapply PR_step with (t0 := 0); [constructor|lia|]|lia|].
    + eapply P_took with (c0 := []); [left; auto|reflexivity|apply quiet_sweep; vm_compute; reflexivity|]. apply (St_new rl strict cap_ 0 cut_ false [] bit_0 tg_a); [exact new_0|vm_compute; reflexivity].
    + eapply P_took with (c0 := [first_]); [right; auto|reflexivity|apply quiet_sweep; vm_compute; reflexivity|]. apply (St_join rl strict cap_ 1 rest_ true [first_] bit_1 raw strong_v _ first_ [] []); [exact new_1|exact join_|exact (H_over raw rest_ first_ [] eq_refl)|apply incl_refl|intros ? []].
  - intros t b y ey ch c [I|[I|[]]]; discriminate I.
  - split; [cbn; lia|]. split.
    + split; [apply key_ok; vm_compute; reflexivity|]. split; [reflexivity|]. split; [now left|]. split; [|reflexivity]. exists 1, rest_, true, [mkPiece 2 (B "cd")], [], [first_], [PNote 10 (PTook 0 cut_ false) []]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      intros n N _. cbn [rest_ask x_ask rest_ req_fields]. unfold field_values. cbn [filter map fst]. destruct (bytes_eqb _ _) eqn:E; [|reflexivity]. destruct N. apply bytes_eqb_eq in E. symmetry. exact E.
    + intros G' o g (_ & _ & H). assert (Q : In G' [both_ strict]); [|destruct Q as [<-|[]]; apply Nat.le_refl]. destruct g; [|exact (proj1 H)..]. destruct H as ((y & ey & ch & c0 & rest & G0 & st' & E & _) & _). discriminate E.
  - constructor; [split; [vm_compute; reflexivity|now left]|]. constructor; [split; [vm_compute; reflexivity|now right]|constructor].
  - split; [exact (joins_two (B "ab") (B "cd"))|]. exists bit_0. split; [now left|]. left. apply T_all; vm_compute; reflexivity.
  - intros x ex ended [(-> & -> & ->)|(-> & -> & ->)].
    + exists 6, (mkResp 200 [tag; (s_content_length, B "4")] (B "abcd")). split; [now left|]. split; [split; [reflexivity|]; split; [reflexivity|]; exists (B "cd"); split; [reflexivity|discriminate]|]. cbn. split; [lia|intros _; lia].
    + exists 11, (x_ans rest_). split; [right; auto|]. split; [split; [reflexivity|]; split; [reflexivity|]; exists []; split; [symmetry; apply app_nil_r|reflexivity]|]. cbn. split; [lia|intros _; lia].
  - intros t b q _. reflexivity.
Qed.

(** ** Not with a weak tag (T129) *)
Definition part_0 (q : request) (t : field) (b : bytes) : source := Source q 6 (mkResp 200 [t; (s_content_length, B "4")] b) (mkResp 200 [t; (s_content_length, B "4")] (firstn 2 b)) false [mkPiece 0 (firstn 2 b)].
Definition part_2 (q : request) (t : field) (b : bytes) : source := Source (rest_ask q) 11 (tail_ t (B "bytes 2-3/4") (skipn 2 b)) (tail_ t (B "bytes 2-3/4") (skipn 2 b)) true [mkPiece 2 (skipn 2 b)].
Lemma fine_0 W q f e u v : req_method q = s_GET -> len u = 2 -> len v = 2 -> resp_etag [f; (s_content_length, B "4")] = Some e -> values s_content_length (mkResp 200 [f; (s_content_length, B "4")] (u ++ v)) = [B "4"] -> W 6 q = Some (shown_ e (u ++ v)) -> Fine W 2027 (part_0 q f (u ++ v)).
Proof.
  intros G Lu Lv T C E. split; [|split; [|split; [|split; [exact G|now left]]]].
  - apply (true_200 _ _ _ _ _ _ E); [apply tells_; exact T|reflexivity|reflexivity| |exact dec_one]. right. cbn [sh_body shown_]. rewrite length_app, Lu, Lv. exact C.
  - split; [reflexivity|]. split; [reflexivity|]. exists (skipn 2 (u ++ v)). split; [symmetry; apply firstn_skipn|discriminate].
  - apply (R_200 (mkResp 200 _ (firstn 2 (u ++ v)))). reflexivity.
Qed.
Lemma fine_2 W q f e u v : req_method q = s_GET -> len u = 2 -> len v = 2 -> resp_etag [f; (s_content_range, B "bytes 2-3/4")] = Some e -> client_part [f; (s_content_range, B "bytes 2-3/4")] = Some (CRSat 2 3 4) -> W 11 (rest_ask q) = Some (shown_ e (u ++ v)) -> Fine W 2027 (part_2 q f (u ++ v)).
Proof.
  intros G Lu Lv T C E. assert (Sk : skipn 2 (u ++ v) = v) by (rewrite skipn_app, <- Lu, skipn_all, Nat.sub_diag; reflexivity).
  assert (P : placed [f; (s_content_range, B "bytes 2-3/4")] (skipn 2 (u ++ v)) = Some (2, skipn 2 (u ++ v))) by (unfold placed; rewrite C, Sk, Lv; reflexivity). split; [|split; [|split; [|split; [exact G|now right]]]].
  - apply (true_206 _ _ _ _ _ _ 2 3 (CRSat 2 3 4) E); [apply tells_; exact T|reflexivity|exact C|left; cbn [sh_body shown_]; rewrite length_app, Lu, Lv; reflexivity|exact P|].
    cbn [sh_body shown_ part_2 tail_ rbody so_made]. split; [unfold true_piece; cbn [p_data p_first fst snd]; symmetry; apply firstn_all|]. cbn [fst snd]. rewrite Sk, length_app, Lu, Lv. lia.
  - split; [reflexivity|]. split; [reflexivity|]. exists []. split; [symmetry; apply app_nil_r|reflexivity].
  - apply R_206; [reflexivity|]. split; [reflexivity|]. left. exists (2, skipn 2 (u ++ v)). split; [exact P|reflexivity].
Qed.
Definition weak_world : world := fun t _ => Some (shown_ weak_v (if t <? 8 then B "abcd" else B "wxyz")).
Theorem mixed_weak : let l := [part_0 ask_a weak_tag (B "abcd"); part_2 ask_a weak_tag (B "wxyz")] in
  (forall s, In s l -> Fine weak_world 2027 s /\ target_of (so_ask s) = Some tg_a /\ resp_etag (rfields (so_has s)) = Some weak_v) /\ Strong_res weak_world /\
  (forall s, In s l -> Told s 4) /\ (forall i v, has_byte (held l) i v <-> has_byte [mkPiece 0 (B "abyz")] i v) /\ forall t q r, weak_world t q = Some r -> sh_body r <> B "abyz".
Proof.
  cbv zeta. split; [|split; [|split; [|split; [exact (joins_two (B "ab") (B "yz"))|]]]].
  - intros s [<-|[<-|[]]]; (split; [|split; vm_compute; reflexivity]); [apply (fine_0 _ _ _ weak_v (B "ab") (B "cd"))|apply (fine_2 _ _ _ weak_v (B "wx") (B "yz"))]; vm_compute; reflexivity.
  - intros t t' q q' tg r r' e _ _ E _ T _ K. injection E as <-. unfold tag_is in T. injection T as <-. discriminate K.
  - intros s [<-|[<-|[]]]; left; [apply T_all|apply (T_one _ 2 3)]; vm_compute; reflexivity.
  - intros t q r E. unfold weak_world in E. destruct (t <? 8); injection E as <-; intros X; vm_compute in X; discriminate X.
Qed.

(** ** Not for two resources *)
Definition ask_b2 := SKReuseSD.ask_of (B "GET") (FSH2Resp.get_by (B "b")) [].
Definition two_world : world := fun _ q => Some (shown_ strong_v (if bytes_eqb (req_target q) (B "http://a/") then B "abcd" else B "wxyz")).
Theorem mixed_targets : let l := [part_0 ask_a tag (B "abcd"); part_2 ask_b2 tag (B "wxyz")] in
  (forall s, In s l -> Fine two_world 2027 s /\ resp_etag (rfields (so_has s)) = Some strong_v /\ weak strong_v = false) /\ Strong_world two_world /\
  (forall s, In s l -> Told s 4) /\ (forall i v, has_byte (held l) i v <-> has_byte [mkPiece 0 (B "abyz")] i v) /\ forall t q r, two_world t q = Some r -> sh_body r <> B "abyz".
Proof.
  cbv zeta. split; [|split; [|split; [|split; [exact (joins_two (B "ab") (B "yz"))|]]]].
  - intros s [<-|[<-|[]]]; (split; [|split; vm_compute; reflexivity]); [apply (fine_0 _ _ _ strong_v (B "ab") (B "cd"))|apply (fine_2 _ _ _ strong_v (B "wx") (B "yz"))]; vm_compute; reflexivity.
  - intros t t' q q' r r' e U E E' _ _ _. injection E as <-. injection E' as <-. cbn. now rewrite U.
  - intros s [<-|[<-|[]]]; left; [apply T_all|apply (T_one _ 2 3)]; vm_compute; reflexivity.
  - intros t q r E. unfold two_world in E. destruct (bytes_eqb _ _); injection E as <-; intros X; vm_compute in X; discriminate X.
Qed.

(** ** Not with a length that nobody stated *)
Definition six_world : world := fun _ _ => Some (shown_ strong_v (B "abcdef")).
Definition open_0 : source := Source ask_a 6 (mkResp 200 [tag] (B "abcdef")) (mkResp 200 [tag] (B "ab")) false [mkPiece 0 (B "ab")].
Definition open_2 : source := Source (rest_ask ask_a) 11 (tail_ tag (B "bytes 2-3/*") (B "cd")) (tail_ tag (B "bytes 2-3/*") (B "cd")) true [mkPiece 2 (B "cd")].
Theorem guessed_length : let l := [open_0; open_2] in (forall s, In s l -> Fine six_world 2027 s /\ Part_of tg_a strong_v s) /\ Strong_res six_world /\
  (forall i v, has_byte (held l) i v <-> has_byte [mkPiece 0 (B "abcd")] i v) /\ (forall s n, In s l -> ~ Told s n) /\ forall t q r, six_world t q = Some r -> sh_body r <> B "abcd".
Proof.
  cbv zeta. split; [|split; [|split; [exact (joins_two (B "ab") (B "cd"))|split]]].
  - intros s [<-|[<-|[]]]; (split; [|split; [|split]; vm_compute; reflexivity]).
    + split; [|split; [|split; [|split; [vm_compute; reflexivity|now left]]]].
      * apply (true_200 _ _ _ _ (shown_ strong_v (B "abcdef"))); [reflexivity|apply tells_; vm_compute; reflexivity|reflexivity|reflexivity|left; vm_compute; reflexivity|exact dec_one].
      * split; [reflexivity|]. split; [reflexivity|]. exists (B "cdef"). split; [reflexivity|discriminate].
      * apply (R_200 (mkResp 200 [tag] (B "ab"))). reflexivity.
    + split; [|split; [|split; [|split; [vm_compute; reflexivity|now right]]]].
      * apply (true_206 _ _ _ _ (shown_ strong_v (B "abcdef")) _ 2 3 (CRSatU 2 3)); [reflexivity|apply tells_; vm_compute; reflexivity|reflexivity|vm_compute; reflexivity|now right|vm_compute; reflexivity|split; [vm_compute; reflexivity|cbn; lia]].
      * split; [reflexivity|]. split; [reflexivity|]. exists []. split; [symmetry; apply app_nil_r|reflexivity].
      * apply R_206; [reflexivity|]. split; [reflexivity|]. left. exists (2, B "cd"). split; [vm_compute; reflexivity|reflexivity].
  - intros t t' q q' tg r r' e _ _ E E' _ _ _. injection E as <-. injection E' as <-. reflexivity.
  - intros s n [<-|[<-|[]]] [T|(S & E & _)]; try discriminate E; try discriminate S; inversion T as [n0 S V|x z n0 S V|v m b ts ps p x z n0 S V]; try discriminate S; vm_compute in V; discriminate V.
  - intros t q r E. injection E as <-. vm_compute. discriminate.
Qed.
