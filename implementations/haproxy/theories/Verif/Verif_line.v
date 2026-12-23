(** [h1_chunk_size_line] (the size-line parser of [h1_parse_chunk_size],
    split out without goto) refines the model [HapChunk.size_line]. *)
Require Import VST.floyd.proofauto.
Require Import FvHap.Clight.hap_chunk_nogoto.
Require Import FvHap.Verif.Specs FvHap.Verif.Classes FvHap.Verif.Lib FvHap.Verif.ExtLemmas FvHap.Verif.Tac.
Require HapFV.HapChunk FvHap.Model.ExtFlow.
Import HapFV.HapChunk.
Definition Gprog : funspecs := ltac:(with_library prog [hex2i_spec; h1_parse_chunk_ext_spec; h1_chunk_size_line_spec]).

Definition is_hex (c : Corelib.Init.Byte.byte) : bool := match HapFV.HapOct.hc_hexv c with Some _ => true | None => false end.

Lemma hexval_hexdig c d : HapFV.HapOct.hc_hexv c = Some d -> is_hex c = true.
Proof. unfold is_hex. intros ->. reflexivity. Qed.

Lemma W0 l : W l 0 = tobs l.
Proof. unfold W. rewrite sublist_same by lia. reflexivity. Qed.

Lemma line_more x c r : x = c :: r -> is_hex c = true -> digs 0 x = DgMore -> size_line x = SzWait.
Proof. unfold is_hex, size_line. intros -> Hc Hs. destruct (HapFV.HapOct.hc_hexv c); [|discriminate]. rewrite Hs. reflexivity. Qed.
Lemma line_err x c r : x = c :: r -> is_hex c = true -> digs 0 x = DgErr -> size_line x = SzBad.
Proof. unfold is_hex, size_line. intros -> Hc Hs. destruct (HapFV.HapOct.hc_hexv c); [|discriminate]. rewrite Hs. reflexivity. Qed.
Lemma line_nothex x c r : x = c :: r -> is_hex c = false -> size_line x = SzBad.
Proof. unfold is_hex, size_line. intros -> Hc. destruct (HapFV.HapOct.hc_hexv c); [discriminate|reflexivity]. Qed.
Lemma line_ok x c r n y : x = c :: r -> is_hex c = true -> digs 0 x = DgOk n y ->
  size_line x = match xscan (XTop false) y with
                 | XMore => SzWait | XErr => SzBad
                 | XCR z => match z with [] => SzWait | d :: z' => if HapFV.HapOct.oct_eqb d HapFV.HapOct.oLF then SzLine n z' else SzBad end
                 end.
Proof. unfold is_hex, size_line. intros -> Hc Hs. destruct (HapFV.HapOct.hc_hexv c); [|discriminate]. rewrite Hs. reflexivity. Qed.

Lemma i64_zero a : Int64.min_signed <= a <= Int64.max_signed -> Int64.repr a = Int64.zero -> a = 0.
Proof. intros Ha E. assert (Int64.signed (Int64.repr a) = 0) by (rewrite E; reflexivity). rewrite Int64.signed_repr in H by lia. exact H. Qed.
Lemma i64_nonzero a : Int64.repr a <> Int64.zero -> a <> 0.
Proof. intros E ->. apply E. reflexivity. Qed.

Lemma hexval_lt16 b d : HapFV.HapOct.hc_hexv b = Some d -> (d < 16)%N.
Proof. apply HapFV.HapOct.hc_hexv_lt. Qed.

Lemma hex2i_cases (c : byte) :
  (hex2i_res (ub c) = -1 /\ HapFV.HapOct.hc_hexv (tob c) = None) \/
  (exists d, HapFV.HapOct.hc_hexv (tob c) = Some d /\ hex2i_res (ub c) = Z.of_N d /\ (d < 16)%N).
Proof.
  unfold hex2i_res. change (FvHap.Model.Conv.zb (ub c)) with (tob c).
  destruct (HapFV.HapOct.hc_hexv (tob c)) as [d|] eqn:E; [right; exists d; repeat split; auto; eapply hexval_lt16; eauto | left; auto].
Qed.

Lemma shl4 acc d : 0 <= acc < 2 ^ 52 -> 0 <= d < 16 ->
  Int64.add (Int64.shl (Int64.repr acc) (Int64.repr (Int.unsigned (Int.repr 4)))) (Int64.repr (Int.signed (Int.repr d)))
  = Int64.repr (acc * 16 + d).
Proof.
  intros Ha Hd. rewrite Int.unsigned_repr, Int.signed_repr by rep_lia.
  rewrite Int64.shl_mul_two_p, Int64.unsigned_repr by rep_lia. change (two_p 4) with 16.
  rewrite Int64.mul_signed, !Int64.signed_repr by rep_lia.
  rewrite Int64.add_signed, !Int64.signed_repr by rep_lia. reflexivity.
Qed.

Lemma land_M x : 0 <= x < 2 ^ 56 ->
  Z.land x (Z.ldiff (Z.ones 56) (Z.ones 52)) = x / 2 ^ 52 * 2 ^ 52.
Proof.
  intros Hx.
  assert (E : Z.land x (Z.ldiff (Z.ones 56) (Z.ones 52)) = Z.ldiff x (Z.ones 52)).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, !Z.ldiff_spec.
    destruct (Z.lt_ge_cases n 56).
    - rewrite Z.ones_spec_low by lia. rewrite andb_true_l. reflexivity.
    - rewrite (Z.ones_spec_high 56) by lia. rewrite (Z.ones_spec_high 52) by lia. simpl.
      rewrite andb_false_r, andb_true_r. symmetry.
      destruct (Z.eq_dec x 0); [subst; apply Z.bits_0|].
      apply Z.bits_above_log2; [lia|]. assert (Z.log2 x < 56) by (apply Z.log2_lt_pow2; lia). lia. }
  rewrite E, Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma mask_and x : 0 <= x < 2 ^ 56 ->
  (Int64.and (Int64.repr x) (Int64.repr 67553994410557440) = Int64.zero <-> x < 2 ^ 52).
Proof.
  intros Hx. unfold Int64.and. rewrite !Int64.unsigned_repr by rep_lia.
  change 67553994410557440 with (Z.ldiff (Z.ones 56) (Z.ones 52)).
  rewrite land_M by lia.
  assert (0 <= x / 2 ^ 52 < 16) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  split; intros E.
  - apply (f_equal Int64.unsigned) in E. rewrite Int64.unsigned_repr in E by rep_lia.
    change (Int64.unsigned Int64.zero) with 0 in E.
    assert (x / 2 ^ 52 = 0) by lia. apply Z.div_small_iff in H0; lia.
  - rewrite Z.div_small by lia. reflexivity.
Qed.

Lemma mask_land x : 0 <= x < 2 ^ 56 ->
  (Int64.repr (Z.land x 67553994410557440) = Int64.zero <-> x < 2 ^ 52).
Proof. intros Hx. rewrite <- (mask_and x Hx). unfold Int64.and. rewrite !Int64.unsigned_repr by rep_lia. reflexivity. Qed.

Lemma first_hex l k d : 0 <= k < Zlength l -> (0 < k -> is_hex (tob (Znth 0 l)) = true) ->
  HapFV.HapOct.hc_hexv (tob (Znth k l)) = Some d -> is_hex (tob (Znth 0 l)) = true.
Proof. intros Hk H3 Hd. destruct (Z.eq_dec k 0); [subst; eapply hexval_hexdig; eauto | apply H3; lia]. Qed.

Lemma hs_step acc c r d : HapFV.HapOct.hc_hexv c = Some d -> 0 <= acc ->
  digs (Z.to_N acc) (c :: r) =
  if 2 ^ 52 <=? acc * 16 + Z.of_N d then DgErr else digs (Z.to_N (acc * 16 + Z.of_N d)) r.
Proof.
  intros H Ha. simpl. rewrite H. unfold size_max.
  replace (Z.to_N acc * 16 + d)%N with (Z.to_N (acc * 16 + Z.of_N d)) by lia.
  change (Z.pow_pos 2 52) with 4503599627370496. change (2 ^ 52)%N with 4503599627370496%N.
  destruct (Z.leb_spec 4503599627370496 (acc * 16 + Z.of_N d)); destruct (N.leb_spec 4503599627370496 (Z.to_N (acc * 16 + Z.of_N d))); auto; lia.
Qed.


Lemma escan_split st x z : xscan st x = XCR z -> exists u, x = u ++ HapFV.HapOct.oCR :: z.
Proof.
  revert st. induction x as [|b x IH]; intros st H; simpl in H; [discriminate|].
  destruct (HapFV.HapOct.oct_eqb b HapFV.HapOct.oCR) eqn:E.
  - destruct (xacc st); [|discriminate]. injection H as <-. apply HapFV.HapOct.oct_eqb_eq in E. subst.
    exists []. reflexivity.
  - destruct (xsstep st b) as [st'|]; [|discriminate]. destruct (IH st' H) as [u ->]. exists (b :: u). reflexivity.
Qed.

Lemma W_suffix l k u z : 0 <= k <= Zlength l -> W l k = u ++ HapFV.HapOct.oCR :: z ->
  W l (Zlength l - Zlength z) = z /\ Zlength z < Zlength l - k.
Proof.
  intros Hk E.
  assert (L : Zlength (W l k) = Zlength u + 1 + Zlength z)
    by (rewrite E, Zlength_app, Zlength_cons; lia).
  rewrite Zlength_W in L by lia.
  pose proof (Zlength_nonneg u). pose proof (Zlength_nonneg z). split; [|lia].
  assert (S : sublist (Zlength u + 1) (Zlength l - k) (W l k) = z).
  { rewrite E. rewrite sublist_app2 by lia. replace (Zlength u + 1 - Zlength u) with 1 by lia.
    replace (Zlength l - k - Zlength u) with (Zlength (HapFV.HapOct.oCR :: z)) by (rewrite Zlength_cons; lia).
    rewrite sublist_1_cons, sublist_same by (rewrite ?Zlength_cons; lia). reflexivity. }
  transitivity (sublist (Zlength u + 1) (Zlength l - k) (W l k)); [|exact S].
  unfold W, tobs. rewrite sublist_map. f_equal.
  rewrite sublist_sublist; try lia. f_equal; lia.
Qed.

Lemma ridx_is_start k n : 0 <= k < n -> n <= Int64.max_signed ->
  Int64.repr (k - n) = Int64.neg (Int64.repr n) -> k = 0.
Proof.
  intros Hk Hn E. rewrite Int64.neg_repr in E.
  apply (f_equal Int64.signed) in E. rewrite !Int64.signed_repr in E by rep_lia. lia.
Qed.

Lemma hs_nothex acc c r : HapFV.HapOct.hc_hexv c = None -> digs acc (c :: r) = DgOk acc (c :: r).
Proof. intros H. simpl. rewrite H. reflexivity. Qed.

Lemma ext_cases E r : ext_ret E r ->
  (r = 0 /\ E = XMore) \/ (0 < r /\ E = XErr) \/ (exists z, E = XCR z /\ r = - (Zlength z + 1)).
Proof. destruct E; simpl; intros; eauto. Qed.

Ltac err_at k := split; [reflexivity|]; exists k; split; [try lia|f_equal; f_equal; try lia].

Lemma body_line : semax_body Vprog Gprog f_h1_chunk_size_line h1_chunk_size_line_spec.
Proof.
  start_function.
  forward; [entailer!; pose proof (Zlength_nonneg l); neg_ok|]. rewrite Int64.neg_repr.
  forward.
  forward_loop (EX k : Z, EX acc : Z,
    PROP (0 <= k <= Zlength l; 0 <= acc < 2 ^ 52; k = 0 -> acc = 0;
          0 < k -> is_hex (tob (Znth 0 l)) = true;
          digs 0 (W l 0) = digs (Z.to_N acc) (W l k))
    LOCAL (temp _ridx (Vlong (Int64.repr (k - Zlength l))); temp _chunk (Vlong (Int64.repr acc));
           gvars gv; temp _end (offset_val (Zlength l) p); temp _avail (Vlong (Int64.repr (Zlength l)));
           temp _pridx pr; temp _pchunk pc)
    SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv;
         data_at_ shw tlong pr; data_at_ shw tulong pc))
  break: (EX k : Z, EX acc : Z,
    PROP (0 <= k < Zlength l; 0 <= acc < 2 ^ 52; k = 0 -> acc = 0;
          0 < k -> is_hex (tob (Znth 0 l)) = true;
          digs 0 (W l 0) = digs (Z.to_N acc) (W l k);
          HapFV.HapOct.hc_hexv (tob (Znth k l)) = None)
    LOCAL (temp _ridx (Vlong (Int64.repr (k - Zlength l))); temp _chunk (Vlong (Int64.repr acc));
           gvars gv; temp _end (offset_val (Zlength l) p); temp _avail (Vlong (Int64.repr (Zlength l)));
           temp _pridx pr; temp _pchunk pc)
    SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv;
         data_at_ shw tlong pr; data_at_ shw tulong pc)).
  { Exists 0 0. entailer!. }
  { Intros k acc. forward_if.
    { forward. Exists 0 Vundef Vundef. entailer!.
      match goal with Hz : Int64.repr (k - Zlength l) = Int64.zero |- _ =>
        apply i64_zero in Hz; [|change Ptrofs.max_signed with Int64.max_signed in *; rep_lia] end.
      assert (k = Zlength l) by lia. subst k. rewrite <- W0.
      destruct (Z.eq_dec (Zlength l) 0) as [E|E].
      - apply Zlength_nil_inv in E. subst l. reflexivity.
      - rewrite (line_more (W l 0) (tob (Znth 0 l)) (W l (0 + 1))); [reflexivity | apply W_cons; lia | apply H3; lia | ].
        rewrite H4, W_end. reflexivity. }
    match goal with Hz : Int64.repr (k - Zlength l) <> Int64.zero |- _ => apply i64_nonzero in Hz end.
    load_end. forward_call (Znth k l). forward.
    destruct (hex2i_cases (Znth k l)) as [[Hm Hn] | (d & Hd & Hm & Hd16)]; rewrite Hm.
    { forward_if.
      { forward. Exists k acc. entailer!. }
      { exfalso. rep_lia. } }
    forward_if.
    { exfalso. pose proof (N2Z.is_nonneg d). rep_lia. }
    forward. rewrite shl4 by lia.
    assert (Hb : 0 <= acc * 16 + Z.of_N d < 2 ^ 56) by lia.
    forward_if.
    { forward. forward. Exists (-1) (Vlong (Int64.repr (k - Zlength l))) Vundef. entailer!.
      assert (Hge : 2 ^ 52 <= acc * 16 + Z.of_N d)
        by (destruct (Z.lt_ge_cases (acc * 16 + Z.of_N d) (2 ^ 52)); [|lia];
            match goal with Hn : Int64.repr (Z.land _ _) <> Int64.zero |- _ => exfalso; apply Hn; apply mask_land; auto end).
      rewrite <- W0. rewrite (line_err (W l 0) (tob (Znth 0 l)) (W l (0 + 1))); [err_at (Zlength l - k) | apply W_cons; lia | eapply first_hex; eauto; lia | ].
      rewrite H4, (W_cons l k) by lia. rewrite (hs_step _ _ _ d) by (auto; lia).
      rewrite (proj2 (Z.leb_le _ _) Hge). reflexivity. }
    assert (Hlt : acc * 16 + Z.of_N d < 2 ^ 52)
      by (match goal with Hz : Int64.and _ _ = Int64.zero |- _ => apply mask_and in Hz; auto end).
    forward. Exists (k + 1) (acc * 16 + Z.of_N d). entailer!.
    split; [intros; eapply first_hex; eauto; lia|].
    split; [|f_equal; f_equal; lia].
    rewrite H4, (W_cons l k) by lia. rewrite (hs_step _ _ _ d) by (auto; lia).
    rewrite (proj2 (Z.leb_gt _ _) Hlt). reflexivity. }
  Intros k acc.
  forward_if.
  { entailer!. change (Int64.signed Int64.zero) with 0. pose proof (Zlength_nonneg l).
    change Ptrofs.max_signed with Int64.max_signed in *. rep_lia. }
  { (* empty size *)
    match goal with Hq : Int64.eq _ _ = true |- _ => apply Int64.same_if_eq in Hq end.
    assert (k = 0) by (eapply ridx_is_start; eauto; change Int64.max_signed with Ptrofs.max_signed; lia). subst k.
    forward. forward. Exists (-1) (Vlong (Int64.repr (0 - Zlength l))) Vundef. entailer!.
    rewrite <- W0. rewrite (line_nothex (W l 0) (tob (Znth 0 l)) (W l (0 + 1))); [err_at (Zlength l) | apply W_cons; lia |].
    unfold is_hex. rewrite H5. reflexivity. }
  assert (Hk : 0 < k).
  { destruct (Z.eq_dec k 0); [subst; exfalso|lia]. rewrite Int64.neg_repr in H6.
    replace (0 - Zlength l) with (- Zlength l) in H6 by lia. apply H6; reflexivity. }
  assert (HS : digs 0 (W l 0) = DgOk (Z.to_N acc) (W l k)) by (rewrite H4, (W_cons l k) by lia; rewrite hs_nothex by auto; rewrite <- W_cons by lia; reflexivity).
  assert (Hx : is_hex (tob (Znth 0 l)) = true) by auto.
  clear H4 H6.
  assert (Hline : size_line (tobs l) = match xscan (XTop false) (W l k) with
               | XMore => SzWait | XErr => SzBad
               | XCR z => match z with [] => SzWait | d :: z' => if HapFV.HapOct.oct_eqb d HapFV.HapOct.oLF then SzLine (Z.to_N acc) z' else SzBad end
               end) by (rewrite <- W0; eapply line_ok; [apply (W_cons l 0); lia | exact Hx | exact HS]).
  load_end.
  forward_if (EX z : HapFV.HapOct.octs,
    PROP (xscan (XTop false) (W l k) = XCR z; W l (Zlength l - Zlength z) = z; Zlength z < Zlength l - k)
    LOCAL (temp _ridx (Vlong (Int64.repr (- (Zlength z + 1)))); temp _chunk (Vlong (Int64.repr acc)); gvars gv;
           temp _end (offset_val (Zlength l) p); temp _avail (Vlong (Int64.repr (Zlength l)));
           temp _pridx pr; temp _pchunk pc)
    SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv; data_at_ shw tlong pr; data_at_ shw tulong pc)).
  { forward_call (sh, p, l, k, sht, gv). Intros r.
    change (tobs (sublist k (Zlength l) l)) with (W l k) in *.

    destruct (ext_cases _ _ H6) as [[-> HE] | [[Hr HE] | (z & HE & ->)]].
    - forward_if; [|exfalso; apply H8; reflexivity].
      forward. Exists 0 Vundef Vundef. entailer!. rewrite Hline, HE. reflexivity.
    - forward_if.
      { exfalso. apply (f_equal Int64.signed) in H8. rewrite Int64.signed_repr in H8 by rep_lia. change (Int64.signed Int64.zero) with 0 in H8. lia. }
      forward_if.
      { forward; [entailer!; rewrite ?Int64.signed_repr by rep_lia; neg_ok |].
        rewrite Int64.neg_repr. forward. forward.
        Exists (-1) (Vlong (Int64.repr (- r))) Vundef. entailer!.
        rewrite Hline, HE. err_at r. }
      { exfalso. rewrite !Int64.signed_repr in * by rep_lia. lia. }
    - pose proof (Zlength_nonneg z).
      forward_if.
      { exfalso. apply (f_equal Int64.signed) in H9. rewrite Int64.signed_repr in H9 by rep_lia.
        change (Int64.signed Int64.zero) with 0 in H9. lia. }
      forward_if.
      { exfalso. rewrite !Int64.signed_repr in * by rep_lia. lia. }
      forward. destruct (escan_split _ _ _ HE) as [u Hu].
      destruct (W_suffix l k u z) as [Wz Lz]; [lia | exact Hu |].
      Exists z. entailer!. }
  { forward. Exists (W l (k + 1)).
    assert (Hc : tob (Znth k l) = HapFV.HapOct.oCR) by (apply tob_is; [assumption|]; simpl; lia).
    entailer!. rewrite Zlength_W by lia. split; [|split; [f_equal; lia | split; [lia | f_equal; f_equal; lia]]].
    rewrite (W_cons l k) by lia. rewrite Hc. reflexivity. }
  Intros z. pose proof (Zlength_nonneg z).
  forward. forward. rewrite i64_add1.
  forward_if.
  { forward. Exists 0 Vundef Vundef. entailer!.
    match goal with Hz : Int64.repr _ = Int64.zero |- _ => apply i64_zero in Hz; [|rep_lia] end.
    destruct z; [|rewrite Zlength_cons in *; pose proof (Zlength_nonneg z); lia].
    rewrite Hline; match goal with HE : xscan (XTop false) (W l k) = _ |- _ => rewrite HE end. reflexivity. }
  match goal with Hz : Int64.repr _ <> Int64.zero |- _ => apply i64_nonzero in Hz end.
  destruct z as [|d z']; [rewrite Zlength_nil in *; lia|].
  set (m := Zlength l - Zlength (d :: z')) in *.
  assert (Hm : 0 <= m < Zlength l) by (subst m; rewrite Zlength_cons in *; lia).
  match goal with Hw : W l m = d :: z' |- _ => rewrite (W_cons l m) in Hw by lia; injection Hw as Hd Hz' end.
  replace (- (Zlength (d :: z') + 1) + 1) with (m - Zlength l) by (subst m; lia).
  load_end. forward_if.
  { forward. forward. Exists (-1) (Vlong (Int64.repr (m - Zlength l))) Vundef. entailer!.
    rewrite Hline; match goal with HE : xscan (XTop false) (W l k) = _ |- _ => rewrite HE end; rewrite <- Hd. rewrite tob_isnt by (first [assumption | simpl; lia]). err_at (Zlength l - m). }
  forward. forward. forward. forward.
  Exists 1 (Vlong (Int64.repr (m - Zlength l + 1))) (Vlong (Int64.repr acc)). entailer!.
  assert (Hlf : tob (Znth m l) = HapFV.HapOct.oLF) by (apply tob_is; [assumption|]; simpl; lia).
  rewrite Hline; match goal with HE : xscan (XTop false) (W l k) = _ |- _ => rewrite HE end; rewrite <- Hd, Hlf. simpl. rewrite Z2N.id by lia.
  split; [reflexivity|]. split; [|reflexivity]. f_equal. f_equal. subst m. rewrite Zlength_cons in *. lia.
Qed.

(** The postcondition in the terms of [model/HapChunk.v]: with [n] octets
    after the line, [h1_parse_chunk_size] returns [Zlength x - n], the
    line's own length ([SizeRet]); on an error it returns the opposite of
    the number of octets from the one it stopped at. *)
Theorem line_post_ret x r vr vc : line_post (Zlength x) (size_line x) r vr vc ->
  exists ret n, SizeRet x ret n /\
    (r = 1 -> 0 < ret <= Zlength x /\ vr = Vlong (Int64.repr (ret - Zlength x)) /\ vc = Vlong (Int64.repr (Z.of_N n))) /\
    (r = 0 <-> ret = 0) /\ (r = -1 <-> ret < 0) /\ (r = -1 -> - Zlength x <= ret < 0 /\ vr = Vlong (Int64.repr ret)).
Proof.
  unfold line_post, SizeRet. destruct (size_line x) as [m z| |] eqn:E; intros H.
  - destruct H as (-> & -> & ->). pose proof (size_line_len _ _ _ E) as L.
    exists (Zlength x - Zlength z), m. rewrite !Zlength_correct.
    split; [split; [lia|reflexivity]|]. split; [|split; [split; intros; lia|split; [split; intros; lia|intros; lia]]].
    intros _. split; [lia|]. split; [|reflexivity]. do 2 f_equal. lia.
  - destruct H as (-> & d & Hd & ->). exists (- d), 0%N. repeat split; intros; try lia.
  - subst r. exists 0, 0%N. repeat split; intros; try lia.
Qed.
