(** * SK-Q7-E3-C3 (file SKHistEx): parts that broke off, and dates, in the
      history of a cache (T147, T148)

    - [many_kept]: a 206 of two parts breaks off in the second one.  The cache
      puts down the pieces it has ([SKHistRun.Cut_bit]), a later 206 has what
      is missing, and a GET is answered from both;
    - [dates_kept]: two 206s without a tag, with one Last-Modified and each
      with a later Date of its own, from after a change.  They go together by
      [SKHistRun.Date_link], and the whole is what the resource was;
    - [date_lent]: the same, but the first part is from before the change and
      in the second of it.  It has no later Date, and could not go with the
      other.  A 304 that confirms a weak tag then updates what is stored, as
      RFC 9111 §3.2 has it, and so gives it its own Date beside the old
      Last-Modified.  Now HF's rule for what may be combined
      ([HFCacheRangeUnion.compatible]) holds, every message is true, and the
      whole is what the resource never was.  [SKHistRun.Date_link] asks one
      response as it was received, and this one has none ([lent_no_link],
      [lent_apart]).

    These are executions of the model.  No axiom. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SenderRules H1Ser HFUri HFOrigin Conditional Range Cache CacheMore Origin Client206 HFContext HFStatus HFMedia HFMultipart HFReceive HFRepr HFCacheRange HFCacheRangeEx HFCacheRangeUnion HFCacheRangeHeaders HFCacheRangeInvalidation HFCacheValidate HFCacheValidateRequest HFCacheValidateUpdate HFCachePolicyStore HFCachePolicyUse HFCachePolicyEx HFCacheAgeEx SKReuse SKReuseEx SKCacheRun SKCacheGrant SKPart SKPartRun SKPartMany SKPartDate SKHistRun.
From FvHttp Require HFMethod SKPartEx SKPartManyEx SKPartDateEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation rl := SKReuseEx.rl.
Local Abbreviation cap_ := (byte_cache clocked).
Local Abbreviation No := (fun (_ : nat) (_ : nat) => False).

(** ** Two exchanges, put together, and a GET that waited *)
Section Two.
Context {X : Type}.
Variables (x0 x1 : X) (Saw : X -> exch -> bool -> Prop) (sure : list field -> bool) (strict : bool) (Sel : request -> request -> Prop) (ea eb : exch) (e : bool) (za zb : @bit X) (tg : ident) (w : want).
Definition alone_ : @group X := Group (Slot tg (record_of ea) false) za [] [] 0.
Definition both_ : @group X := joined strict (mkSt (s_uri (g_st alone_)) s_GET (s_req (g_st alone_)) (s_status (g_st alone_)) (overlay raw (s_resp (g_st alone_)) (rfields (x_ans eb))) (x_sent eb) (x_got eb)) zb alone_ [].
Definition story : list (@pnote X) := [PNote (x_got eb) (PTook x1 eb true) [alone_]; PNote (x_got ea) (PTook x0 ea e) []].
Hypothesis Sa : Saw x0 ea e.
Hypothesis Sb : Saw x1 eb true.
Hypothesis Na : New_part rl cap_ x0 ea e za.
Hypothesis Nb : New_part rl cap_ x1 eb true zb.
Hypothesis Ta : target_of (x_ask ea) = Some tg.
Hypothesis Pb : status (x_ans eb) = 206.
Hypothesis Zb : exists ps, zb = Bit x1 eb true ps.
Hypothesis Jo : Joins_by rl sure Sel raw zb alone_ [].
Hypothesis Ga : HFMethod.c_safe (HFMethod.classify no_extensions (req_method (x_ask ea))) = true.
Hypothesis Gb : HFMethod.c_safe (HFMethod.classify no_extensions (req_method (x_ask eb))) = true.
Hypothesis Le : x_got ea <= x_got eb /\ w_at w <= x_got eb.
Hypothesis Ke : key_matches standard rl (req_target (w_ask w)) (req_method (w_ask w)) (req_fields (w_ask w)) (g_st both_).
Hypothesis Fp : For_part (w_ask w) (x_ask eb).
Lemma still t ex c : HFMethod.c_safe (HFMethod.classify no_extensions (req_method (x_ask ex))) = true -> @Swept_g X no_extensions t ex c c.
Proof.
  intros Sf. unfold Swept_g. destruct (target_of (x_ask ex)) as [tg'|]; [|reflexivity]. exists []. assert (Q : forall G : @group X, ~ chosen no_extensions (req_method (x_ask ex)) (status (x_ans ex)) tg' [] (g_id G)) by (intros G (F & _); unfold fires in F; rewrite Sf in F; discriminate F).
  induction c as [|G c IH]; [constructor|]. apply GW_keep; [apply Q|exact IH].
Qed.
Theorem two_kept obs : hrun Saw rl sure no_extensions strict cap_ Sel story (x_got eb) [both_] /\ HGrant (fun (_ : X) (_ : nat) => False) rl sure strict Sel story (x_got eb) [both_] w obs both_ (s_resp (g_st both_)) On_fill.
Proof.
  split.
  - eapply HR_step with (t0 := x_got ea); [eapply HR_step with (t0 := 0); [constructor|lia|]|lia|].
    + eapply H_took with (c0 := []); [exact Sa|reflexivity|exact (still _ _ _ Ga)|]. exact (Hs_new rl sure strict cap_ Sel x0 ea e [] za tg Na Ta).
    + eapply H_took with (c0 := [alone_]); [exact Sb|reflexivity|exact (still _ _ _ Gb)|]. apply (Hs_join rl sure strict cap_ Sel x1 eb true [alone_] zb raw _ alone_ [] []); [exact Nb|exact Jo|exact (H_over raw eb alone_ [] Pb)|apply incl_refl|intros ? []].
  - split; [|intros Y; discriminate Y]. split; [lia|]. split.
    + split; [exact Ke|]. split; [reflexivity|]. split; [now left|]. split; [|reflexivity]. destruct Zb as (ps & Qz). exists x1, eb, true, ps, [], [alone_], [PNote (x_got ea) (PTook x0 ea e) []]. split; [reflexivity|]. split; [exact (f_equal (fun z => z :: []) Qz)|exact Fp].
    + intros G' o g (_ & _ & H). assert (Q : In G' [both_]); [|destruct Q as [<-|[]]; apply Nat.le_refl]. destruct g; [|exact (proj1 H)..]. destruct H as ((y & ey & ch & c0 & rest & G0 & st' & E & _) & _). discriminate E.
Qed.
End Two.
Lemma but_range (h v n : bytes) : n <> s_range -> field_values n [(B "Host", h); (B "Range", v)] = field_values n [(B "Host", h)].
Proof.
  intros N. unfold field_values. cbn [filter map fst snd]. assert (Z : bytes_eqb (lower (B "Range")) n = false); [|rewrite Z; reflexivity]. destruct (bytes_eqb _ _) eqn:E; [|reflexivity]. destruct N. apply bytes_eqb_eq in E. symmetry. exact E.
Qed.
Definition get_all : request := mkRequest (B "GET") (B "http://a/") (1, 1) [(B "Host", B "a")] [] [].

(** ** Several parts *)
Import SKPartManyEx.
Definition mex0 := Exch SKPartManyEx.ask0 (seen (B "e")) 5 10.
Definition mex1 := Exch SKPartManyEx.ask1 rest_ 11 12.
Definition msaw (x : nat) (ex : exch) (e : bool) : Prop := (x = 0 /\ ex = mex0 /\ e = false) \/ (x = 1 /\ ex = mex1 /\ e = true).
Definition mmade (q : request) (g : nat) (a : resp) : Prop := (q = SKPartManyEx.ask0 /\ g = 6 /\ a = full_) \/ (q = SKPartManyEx.ask1 /\ g = 11 /\ a = rest_).
Definition mbit0 : @bit nat := Bit 0 mex0 false [mkPiece 0 (B "ab"); mkPiece 4 (B "e")].
Definition mbit1 : @bit nat := Bit 1 mex1 true [mkPiece 2 (B "cdef")].
Definition unsure : list field -> bool := fun _ => false.
Definition nosel (_ _ : request) : Prop := False.
Lemma rest_true t q : True_all SKPartManyEx.world_ 2027 t q rest_.
Proof.
  apply (SKPartEx.true_206 _ _ _ _ SKPartManyEx.shown_ _ 2 5 (CRSat 2 5 6)); [reflexivity| |reflexivity|vm_compute; reflexivity|now left|vm_compute; reflexivity|split; [vm_compute; reflexivity|cbn; lia]].
  intros e E. vm_compute in E. injection E as <-. reflexivity.
Qed.
Lemma mnew0 : Cut_bit rl cap_ 0 mex0 false mbit0.
Proof.
  split; [reflexivity|]. exists client, raw, false, False, [p0; open_ (B "e")], [mkPiece 0 (B "ab"); mkPiece 4 (B "e")]. split; [apply raw_keeps|]. split; [|split; [exact (seen_read (B "e"))|split; [discriminate|reflexivity]]].
  split; [apply SKPartEx.admits_; vm_compute; auto|]. split; [apply known_bytes; vm_compute; repeat constructor|]. split; [vm_compute; reflexivity|]. split; [reflexivity|now right].
Qed.
Lemma mnew1 : New_bit rl cap_ 1 mex1 true mbit1.
Proof.
  exists client, raw, false, False, (rfields (x_ans mex1)), (Some (HFCacheRange.Entry 206 (rfields (x_ans mex1)) [mkPiece 2 (B "cdef")] true)). split; [|split; [reflexivity|discriminate]].
  apply (Partial client standard rl (record_of mex1) raw false False cap_ (x_ask mex1) (x_ans mex1) true (HFCacheRange.Entry 206 (rfields (x_ans mex1)) [mkPiece 2 (B "cdef")] true)); [repeat split|apply raw_keeps|reflexivity|]. split.
  - split; [apply SKPartEx.admits_; vm_compute; auto|]. split; [apply known_bytes; vm_compute; repeat constructor|]. split; [vm_compute; reflexivity|]. split; [reflexivity|now right].
  - split; [apply read_parts; [|discriminate]; split; [reflexivity|]; left; exists (2, B "cdef"); split; [vm_compute; reflexivity|reflexivity]|]. split; [reflexivity|]. split; [exists raw; split; [apply raw_keeps|reflexivity]|reflexivity].
Qed.
Theorem many_kept strict obs : let G := both_ strict mex0 mex1 mbit0 mbit1 root_ in let w := Want get_all 11 in let past := story 0 1 mex0 mex1 false mbit0 root_ in
  (forall q t a, mmade q t a -> True_all SKPartManyEx.world_ 2027 t q a) /\ (forall x ex e, msaw x ex e -> Owned_part mmade (fun _ => True) x ex e) /\ Strong_res SKPartManyEx.world_ /\ Ranged_world SKPartManyEx.world_ /\ (forall sec, Dated_world SKPartManyEx.world_ sec nosel) /\
  hrun msaw rl unsure no_extensions strict cap_ nosel past 12 [G] /\ HGrant No rl unsure strict nosel past 12 [G] w obs G (s_resp (g_st G)) On_fill /\ Body_get G /\ Whole_by G (B "abcdef").
Proof.
  cbv zeta. split; [intros q t a [(_ & _ & ->)|(_ & _ & ->)]; [apply full_true|apply rest_true]|].
  split; [intros x ex e [(-> & -> & ->)|(-> & -> & ->)]; [exists 6, full_|exists 11, rest_]; (split; [red; tauto|]); split; [exact (proj1 cut_mid)|cbn; lia|split; [reflexivity|split; [reflexivity|exists []; split; [symmetry; apply app_nil_r|reflexivity]]]|cbn; lia]|].
  split; [exact strong_|]. split; [intros t b q _; reflexivity|]. split; [intros sec t q r l E L; injection E as <-; discriminate L|].
  assert (Jo : Joins_by rl unsure nosel raw mbit1 (alone_ mex0 mbit0 root_) []).
  { constructor; [left; exists (mkEtag false (B "v")); intros H [<-|[]]; split; [vm_compute; reflexivity|split; [reflexivity|vm_compute; reflexivity]]|split; [split; [vm_compute; reflexivity|now right]|vm_compute; reflexivity]| |intros H []|apply raw_updates].
    intros H [<-|[]]. split; [reflexivity|]. constructor; [split; [vm_compute; reflexivity|now right]|constructor]. }
  destruct (two_kept 0 1 msaw unsure strict nosel mex0 mex1 false mbit0 mbit1 root_ (Want get_all 11)) with (obs := obs) as (R & Gr).
  1: left; auto. 1: right; auto. 1: right; exact mnew0. 1: left; exact mnew1. 1: vm_compute; reflexivity. 1: reflexivity. 1: eexists; reflexivity. 1: exact Jo. 1, 2: vm_compute; reflexivity. 1: cbn; lia.
  1: apply SKReuseEx.key_ok; vm_compute; reflexivity. 1: split; [reflexivity|split; [reflexivity|intros n N _; exact (but_range (B "a") (B "bytes=2-") n N)]].
  split; [exact R|]. split; [exact Gr|]. split; [constructor; [split; [vm_compute; reflexivity|now right]|constructor; [split; [vm_compute; reflexivity|now right]|constructor]]|].
  split.
  - intros i v. rewrite <- no_gap. split; intros (p & j & I & H); exists p, j; (split; [|exact H]); cbn in I |- *; tauto.
  - exists mbit0. split; [now left|]. right. exists [p0; open_ (B "e")], p0, 0, 1. split; [exact (seen_read (B "e"))|]. split; [now left|vm_compute; reflexivity].
Qed.

(** ** Dates *)
Import SKPartDateEx.
Local Abbreviation lc := local_cache.
Definition trusted_ : list field -> bool := fun _ => true.
(** [injection] would compute the number of seconds. *)
Lemma some_same {A} (a b : A) : Some a = Some b -> a = b.
Proof. intros E. exact (f_equal (fun o => match o with Some x => x | None => a end) E). Qed.
Lemma same_date t n : http_date_civil (k_year lc) (if k_date_ci lc then canon_case t else t) = Some (at_civil n) -> http_date_civil (k_year dcfg) (if k_date_ci dcfg then canon_case t else t) = Some (at_civil n) -> cache_date lc t = cache_date dcfg t.
Proof. intros E E'. unfold cache_date, http_date. now rewrite E, E'. Qed.
Lemma lc_early : cache_date lc early = Some l0.
Proof. rewrite (same_date early 36); [exact read_early|vm_compute; reflexivity|vm_compute; reflexivity]. Qed.
Lemma lc_late : cache_date lc late = Some (S l0).
Proof. rewrite (same_date late 37); [exact read_late|vm_compute; reflexivity|vm_compute; reflexivity]. Qed.
Lemma lc_lm fs : field_values s_last_modified fs = [early] -> modified lc fs = Some l0.
Proof. intros E. unfold modified, cache_date_field. rewrite E. exact lc_early. Qed.
Lemma lc_date fs d : field_values s_date fs = [d] -> dated lc fs = cache_date lc d.
Proof. intros E. unfold dated, cache_date_field. now rewrite E. Qed.
Lemma lc_after fs : field_values s_last_modified fs = [early] -> field_values s_date fs = [late] -> Told_after lc fs l0.
Proof. intros M D. split; [exact (lc_lm _ M)|]. exists (S l0). split; [rewrite (lc_date _ _ D); exact lc_late|lia]. Qed.
Lemma lc_tells W t q a d n : (forall r, W t q = Some r -> r_lm (sh_rep r) = Some l0) -> field_values s_last_modified (rfields a) = [early] \/ field_values s_last_modified (rfields a) = [] -> field_values s_date (rfields a) = [d] -> cache_date lc d = Some n -> n <= sec_ t -> Tells_dates W lc sec_ t q a.
Proof.
  intros R M D N L. split.
  - intros r l E Ml. destruct M as [M|M]; [rewrite (lc_lm _ M) in Ml; apply some_same in Ml; subst; exact (R _ E)|]. unfold modified, cache_date_field in Ml. rewrite M in Ml. discriminate Ml.
  - intros m Dm. rewrite (lc_date _ _ D), N in Dm. apply some_same in Dm; subst. exact L.
Qed.
Definition dex0 := Exch SKPartDateEx.ask0 (front_ late (B "ef")) 11 12.
Definition dex1 := Exch ask2 (back_ late (B "gh")) 13 14.
Definition dsaw (x : nat) (ex : exch) (e : bool) : Prop := (x = 0 /\ ex = dex0 /\ e = true) \/ (x = 1 /\ ex = dex1 /\ e = true).
Definition dmade (q : request) (g : nat) (a : resp) : Prop := (q = SKPartDateEx.ask0 /\ g = 12 /\ a = x_ans dex0) \/ (q = ask2 /\ g = 13 /\ a = x_ans dex1).
Definition dbit0 : @bit nat := Bit 0 dex0 true [mkPiece 0 (B "ef")].
Definition dbit1 : @bit nat := Bit 1 dex1 true [mkPiece 2 (B "gh")].
Lemma dnew0 : New_bit rl cap_ 0 dex0 true dbit0.
Proof.
  exists client, raw, false, False, (rfields (x_ans dex0)), (Some (HFCacheRange.Entry 206 (rfields (x_ans dex0)) [mkPiece 0 (B "ef")] true)). split; [|split; [reflexivity|discriminate]].
  apply (Partial client standard rl (record_of dex0) raw false False cap_ (x_ask dex0) (x_ans dex0) true (HFCacheRange.Entry 206 (rfields (x_ans dex0)) [mkPiece 0 (B "ef")] true)); [repeat split|apply raw_keeps|reflexivity|]. split.
  - split; [apply SKPartEx.admits_; vm_compute; auto|]. split; [apply known_bytes; vm_compute; repeat constructor|]. split; [vm_compute; reflexivity|]. split; [reflexivity|now right].
  - split; [apply read_parts; [|discriminate]; split; [reflexivity|]; left; exists (0, B "ef"); split; [vm_compute; reflexivity|reflexivity]|]. split; [reflexivity|]. split; [exists raw; split; [apply raw_keeps|reflexivity]|reflexivity].
Qed.
Lemma dnew1 : New_bit rl cap_ 1 dex1 true dbit1.
Proof.
  exists client, raw, false, False, (rfields (x_ans dex1)), (Some (HFCacheRange.Entry 206 (rfields (x_ans dex1)) [mkPiece 2 (B "gh")] true)). split; [|split; [reflexivity|discriminate]].
  apply (Partial client standard rl (record_of dex1) raw false False cap_ (x_ask dex1) (x_ans dex1) true (HFCacheRange.Entry 206 (rfields (x_ans dex1)) [mkPiece 2 (B "gh")] true)); [repeat split|apply raw_keeps|reflexivity|]. split.
  - split; [apply SKPartEx.admits_; vm_compute; auto|]. split; [apply known_bytes; vm_compute; repeat constructor|]. split; [vm_compute; reflexivity|]. split; [reflexivity|now right].
  - split; [apply read_parts; [|discriminate]; split; [reflexivity|]; left; exists (2, B "gh"); split; [vm_compute; reflexivity|reflexivity]|]. split; [reflexivity|]. split; [exists raw; split; [apply raw_keeps|reflexivity]|reflexivity].
Qed.
Theorem dates_kept strict obs : let G := both_ strict dex0 dex1 dbit0 dbit1 root_ in let w := Want get_all 13 in let past := story 0 1 dex0 dex1 true dbit0 root_ in
  (forall q t a, dmade q t a -> True_all one_change 2027 t q a /\ Tells_dates one_change (config rl) sec_ t q a) /\ (forall x ex e, dsaw x ex e -> Owned_part dmade (fun _ => True) x ex e) /\ Strong_res one_change /\ Ranged_world one_change /\ Dated_world one_change sec_ all_ /\
  hrun dsaw rl trusted_ no_extensions strict cap_ all_ past 14 [G] /\ HGrant No rl trusted_ strict all_ past 14 [G] w obs G (s_resp (g_st G)) On_fill /\ Body_get G /\ Whole_by G (B "efgh") /\ (forall x ex, In (x, ex) (exchanges G) -> resp_etag (rfields (x_ans ex)) = None).
Proof.
  cbv zeta.
  split; [intros q t a [(-> & -> & ->)|(-> & -> & ->)]; (split; [|apply (lc_tells _ _ _ _ late (S l0)); [intros r E; injection E as <-; reflexivity|left; reflexivity|reflexivity|exact lc_late|apply Nat.le_refl]])|].
  { refine (proj1 (_ : Fine one_change 2027 (src SKPartDateEx.ask0 12 (front_ late (B "ef")) 0))). fine (B "efgh"). }
  { refine (proj1 (_ : Fine one_change 2027 (src ask2 13 (back_ late (B "gh")) 2))). fine (B "efgh"). }
  split; [intros x ex e [(-> & -> & ->)|(-> & -> & ->)]; [exists 12, (x_ans dex0)|exists 13, (x_ans dex1)]; (split; [red; tauto|]); (split; [split; [reflexivity|split; [reflexivity|exists []; split; [symmetry; apply app_nil_r|reflexivity]]]|cbn; lia])|].
  split; [intros t t' q q' tg r r' e _ _ E _ T _ _; injection E as <-; discriminate T|]. split; [intros t b q _; reflexivity|]. split; [exact change_dated|].
  assert (S0 : Says_date rl trusted_ l0 dex0) by (split; [apply lc_after; reflexivity|reflexivity]). assert (S1 : Says_date rl trusted_ l0 dex1) by (split; [apply lc_after; reflexivity|reflexivity]).
  assert (Jo : Joins_by rl trusted_ all_ raw dbit1 (alone_ dex0 dbit0 root_) []).
  { constructor; [right; intros H [<-|[]]; exists l0, 0, dex0; split; [exact S1|]; split; [now left|]; split; [exact S0|split; exact I]|split; [split; [vm_compute; reflexivity|now right]|vm_compute; reflexivity]| |intros H []|apply raw_updates].
    intros H [<-|[]]. split; [reflexivity|]. constructor; [split; [vm_compute; reflexivity|now right]|constructor]. }
  destruct (two_kept 0 1 dsaw trusted_ strict all_ dex0 dex1 true dbit0 dbit1 root_ (Want get_all 13)) with (obs := obs) as (R & Gr).
  1: left; auto. 1: right; auto. 1: left; exact dnew0. 1: left; exact dnew1. 1: vm_compute; reflexivity. 1: reflexivity. 1: eexists; reflexivity. 1: exact Jo. 1, 2: vm_compute; reflexivity. 1: cbn; lia.
  1: apply SKReuseEx.key_ok; vm_compute; reflexivity. 1: split; [reflexivity|split; [reflexivity|intros n N _; exact (but_range (B "a") (B "bytes=2-3") n N)]].
  split; [exact R|]. split; [exact Gr|]. split; [constructor; [split; [vm_compute; reflexivity|now right]|constructor; [split; [vm_compute; reflexivity|now right]|constructor]]|].
  split; [|intros x ex [I|[I|[]]]; injection I as <- <-; vm_compute; reflexivity]. split; [exact (SKPartEx.joins_two (B "ef") (B "gh"))|]. exists dbit0. split; [now left|]. left. split; [split; [|discriminate]|left; apply (T_one _ 0 1); vm_compute; reflexivity].
  apply (R_cut (b_ans dbit0) true 0 1); [reflexivity|]. right. exists 4. vm_compute. reflexivity.
Qed.

(** ** A Date that a 304 lends *)
Definition weak_v := mkEtag true (B "v").
Definition wtag : field := (B "ETag", B "W/" ++ [x22; x76; x22]).
(** The change at 11 keeps the weak tag and, for it is in one second, the
    Last-Modified. *)
Definition lshown (b : bytes) : shown := Show (mkRep true (Some weak_v) (Some l0) false) b.
Definition lent_world : world := fun t _ => Some (lshown (if t <? 11 then B "abcd" else B "efgh")).
Definition lent0 : resp := mkResp 206 [wtag; (B "Last-Modified", early); (B "Date", early); (B "Content-Range", B "bytes 0-1/4")] (B "ab").
Definition lent1 : resp := mkResp 304 [wtag; (B "Date", late)] [].
Definition lent2 : resp := mkResp 206 [wtag; (B "Last-Modified", early); (B "Date", late); (B "Content-Range", B "bytes 2-3/4")] (B "gh").
Definition ask_w : request := mkRequest (B "GET") (B "http://a/") (1, 1) [(B "Host", B "a"); (B "If-None-Match", B "W/" ++ [x22; x76; x22])] [] [].
Definition lst0 : stored := record_of (Exch SKPartDateEx.ask0 lent0 9 10).
Definition lst1 : stored := refreshed raw (rfields lent1) lst0 12 13.
(** What HF's rule for a union looks at. *)
Definition sample_ (q : request) (a : resp) (fs : list field) (ps : list piece) (t : nat) : sample := Sample root_ q a (HFCacheRange.Entry 206 fs ps true) t true.
Definition old_s := sample_ SKPartDateEx.ask0 lent0 (s_resp lst1) [mkPiece 0 (B "ab")] 13.
Definition new_s := sample_ ask2 lent2 (rfields lent2) [mkPiece 2 (B "gh")] 15.
Lemma lent_tells b a : resp_etag (rfields a) = Some weak_v -> Tells (lshown b) a.
Proof. intros E e T. rewrite E in T. injection T as <-. reflexivity. Qed.
Lemma lent_dated : Dated_world lent_world sec_ all_.
Proof.
  intros t q r l E M t' q' r1 r2 L Ls _ E1 E2. unfold lent_world in *. injection E as <-. apply some_same in M; subst. injection E1 as <-. injection E2 as <-. cbn [lshown sh_body]. unfold sec_ in Ls.
  destruct (Nat.ltb_spec t' 12); [lia|]. destruct (Nat.ltb_spec t' 11); [lia|]. destruct (Nat.ltb_spec t 11); [lia|reflexivity].
Qed.
Theorem date_lent : (forall t t', t <= t' -> sec_ t <= sec_ t') /\ Dated_world lent_world sec_ all_ /\
  (True_all lent_world 2027 10 SKPartDateEx.ask0 lent0 /\ Tells_dates lent_world lc sec_ 10 SKPartDateEx.ask0 lent0) /\ (True_all lent_world 2027 13 ask_w lent1 /\ Tells_dates lent_world lc sec_ 13 ask_w lent1) /\ (True_all lent_world 2027 14 ask2 lent2 /\ Tells_dates lent_world lc sec_ 14 ask2 lent2) /\
  validation rl (req_target ask_w) (req_method ask_w) (req_fields ask_w) [lst0] lent1 trusted_ (fun _ => raw) 12 13 [lst0] [lst0] [(lst0, lst1)] /\
  HFCacheRangeUnion.compatible lc new_s [old_s] /\ contiguous (HFCacheRangeUnion.pool [new_s; old_s]) 0 (B "abgh") /\ forall t q r, lent_world t q = Some r -> sh_body r <> B "abgh".
Proof.
  split; [exact sec_forward|]. split; [exact lent_dated|]. split; [split|split; [split|split; [split|split; [|split; [|split]]]]].
  - apply (SKPartEx.true_206 _ _ _ _ (lshown (B "abcd")) _ 0 1 (CRSat 0 1 4)); [reflexivity|apply lent_tells; vm_compute; reflexivity|reflexivity|vm_compute; reflexivity|now left|vm_compute; reflexivity|cbn [lshown sh_body]; split; [vm_compute; reflexivity|cbn; lia]].
  - apply (lc_tells _ _ _ _ early l0); [intros r E; injection E as <-; reflexivity|left; reflexivity|reflexivity|exact lc_early|apply Nat.le_refl].
  - split; [split; [discriminate|]|split; [discriminate|]].
    + intros _. exists (lshown (B "efgh")). split; [reflexivity|]. split; [apply lent_tells; vm_compute; reflexivity|unfold lshown; generalize l0; intros l; vm_compute; reflexivity].
    + intros _ r n _ To. inversion To; discriminate.
  - apply (lc_tells _ _ _ _ late (S l0)); [intros r E; injection E as <-; reflexivity|right; reflexivity|reflexivity|exact lc_late|apply Nat.le_refl].
  - apply (SKPartEx.true_206 _ _ _ _ (lshown (B "efgh")) _ 2 3 (CRSat 2 3 4)); [reflexivity|apply lent_tells; vm_compute; reflexivity|reflexivity|vm_compute; reflexivity|now left|vm_compute; reflexivity|cbn [lshown sh_body]; split; [vm_compute; reflexivity|cbn; lia]].
  - apply (lc_tells _ _ _ _ late (S l0)); [intros r E; injection E as <-; reflexivity|left; reflexivity|reflexivity|exact lc_late|apply Nat.le_refl].
  - constructor; [reflexivity|lia| | |intros s _; apply raw_updates|reflexivity].
    + apply use_it; [|constructor]. destruct (SKReuseEx.key_ok (req_target ask_w) (req_method ask_w) (req_fields ask_w) lst0 eq_refl eq_refl eq_refl eq_refl) as (K1 & K2 & K3 & K4 & K5). apply base_only in K1, K2, K3, K4. destruct K2 as [K2 _], K4 as [_ K4]. repeat (split; [assumption|]). exact K5.
    + assert (Hs : has_strong lc trusted_ (rfields lent1) = false) by (vm_compute; reflexivity). assert (Hv : any_validator lc (rfields lent1) = true) by (vm_compute; reflexivity). assert (Hw : weak_match lc (rfields lent1) lst0 = true) by (unfold weak_match; replace (tags_match weak_cmp (rfields lent1) (s_resp lst0)) with true by (vm_compute; reflexivity); reflexivity).
      change (targets lc trusted_ (rfields lent1) [lst0] [lst0]). unfold targets. rewrite Hs, Hv. cbn [filter]. rewrite Hw. apply best; [now left|]. intros y [<-|[]]. apply Nat.le_refl.
  - split; [discriminate|]. split; [cbn; split; [lia|exact I]|]. exists (VDate l0). intros x [<-|[<-|[]]]; (split; [reflexivity|]).
    + split; [exact (lc_lm (rfields lent2) eq_refl)|]. exists (S l0). split; [exact (eq_trans (lc_date (rfields lent2) late eq_refl) lc_late)|]. split; [lia|reflexivity].
    + split; [exact (lc_lm (s_resp lst1) ltac:(vm_compute; reflexivity))|]. exists (S l0). split; [exact (eq_trans (lc_date (s_resp lst1) late ltac:(vm_compute; reflexivity)) lc_late)|]. split; [lia|reflexivity].
  - intros i v. rewrite <- (SKPartEx.joins_two (B "ab") (B "gh")). split; intros (p & j & I & H); exists p, j; (split; [|exact H]); cbn in I |- *; tauto.
  - intros t q r E. injection E as <-. cbn [lshown sh_body]. destruct (t <? 11); discriminate.
Qed.
(** Neither the old part nor the 304 has both dates for it; and before the 304 the
    union was not allowed. *)
Theorem lent_no_link : ~ Told_after lc (rfields lent0) l0 /\ (forall l, ~ Told_after lc (rfields lent1) l) /\ ~ HFCacheRangeUnion.compatible lc new_s [sample_ SKPartDateEx.ask0 lent0 (rfields lent0) [mkPiece 0 (B "ab")] 10].
Proof.
  assert (A : ~ Told_after lc (rfields lent0) l0). { intros (_ & d & D & L). rewrite (lc_date (rfields lent0) early eq_refl), lc_early in D. apply some_same in D; subst. lia. }
  split; [exact A|]. split; [intros l (M & _); unfold modified, cache_date_field in M; vm_compute in M; discriminate M|].
  intros (_ & _ & v & V). destruct (V _ (or_introl eq_refl)) as (_ & V1). destruct (V _ (or_intror (or_introl eq_refl))) as (_ & V2). destruct v as [o|l]; [vm_compute in V1; discriminate V1|].
  destruct V1 as (M1 & _). destruct V2 as (M2 & d & D & L & _). cbn [sample_ fragment headers] in M1, M2, D. change (modified lc (rfields lent0) = Some l) in M2. rewrite (lc_lm (rfields lent0) eq_refl) in M2. apply some_same in M2; subst. apply A. split; [exact (lc_lm (rfields lent0) eq_refl)|]. exists d. split; [exact D|lia].
Qed.
(** So [Link] does not hold: no group that rests on the old part and the 304
    alone goes with the later part, whichever dates the client trusts and
    whichever requests select one representation.  Their tags are weak. *)
Corollary lent_apart sure Sel (X : Type) (ex : exch) (G : @group X) : x_ans ex = lent2 -> (forall y ey, In (y, ey) (exchanges G) -> x_ans ey = lent0 \/ x_ans ey = lent1) -> ~ Date_link rl sure Sel ex G /\ ~ Link rl sure Sel ex G.
Proof.
  intros E A. assert (D : ~ Date_link rl sure Sel ex G).
  { intros (l & y & ey & (T & _) & I & (T' & _) & _). rewrite E in T. destruct T as (M & _). change (modified lc (rfields lent2) = Some l) in M. rewrite (lc_lm (rfields lent2) eq_refl) in M. apply some_same in M; subst l.
    destruct lent_no_link as (N0 & N1 & _). destruct (A _ _ I) as [Q|Q]; rewrite Q in T'; [exact (N0 T')|exact (N1 _ T')]. }
  split; [exact D|]. intros [(e & T & W & _)|T]; [|exact (D T)]. rewrite E in T. assert (Q : resp_etag (rfields lent2) = Some weak_v) by (vm_compute; reflexivity). rewrite Q in T. injection T as <-. discriminate W.
Qed.
