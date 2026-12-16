(** * VST: the helpers around [str_num_base]

    [curlx_str_number], [curlx_str_hex], [curlx_str_passblanks] and
    [curlx_str_numblanks] of curl 8.24.0 (see [c/strnum.c]) against
    their specifications in [verif_strnum.v]. *)

Require Import VST.floyd.proofauto.
Require Import CurlC.strnum.
From FvHttp Require Bytes CurlCore.
Require Import CurlV.verif_strnum.

Lemma body_str_number : semax_body Vprog Gprog f_curlx_str_number str_number_spec.
Proof.
  start_function.
  forward_call (gv, sh, shp, shn, linep, str, s, nump, max, 10).
  forward.
Qed.

Lemma body_str_hex : semax_body Vprog Gprog f_curlx_str_hex str_hex_spec.
Proof.
  start_function.
  forward_call (gv, sh, shp, shn, linep, str, s, nump, max, 16).
  forward.
Qed.

Lemma isb_else b : Byte.signed b <> 32 ->
  Vint (Int.repr (Z.b2z (isb b))) = bool2val (Int.eq (Int.repr (Byte.signed b)) (Int.repr 9)).
Proof.
  intros H. unfold isb. rewrite (proj2 (Z.eqb_neq _ _) H). simpl.
  destruct (Z.eq_dec (Byte.signed b) 9) as [E|E].
  - rewrite E, Int.eq_true. reflexivity.
  - rewrite (proj2 (Z.eqb_neq _ _) E), Int.eq_false; [reflexivity|].
    intro X. apply (f_equal Int.signed) in X. pose proof (Byte.signed_range b).
    rewrite !Int.signed_repr in X by rep_lia. contradiction.
Qed.

Lemma body_str_passblanks : semax_body Vprog Gprog f_curlx_str_passblanks str_passblanks_spec.
Proof.
  start_function.
  unfold cstring. Intros.
  set (n := Zlength s + 1).
  assert_PROP (field_compatible (tarray tschar n) [] str) as FC by entailer!.
  pose proof (nblank_range s) as Hr.
  forward_loop (EX i : Z,
    PROP (0 <= i <= nblank s)
    LOCAL (temp _linep linep)
    SEP (data_at shp (tptr tschar) (offset_val i str) linep;
         data_at sh (tarray tschar n) (map Vbyte (s ++ [Byte.zero])) str))
    break: (PROP () LOCAL ()
    SEP (data_at shp (tptr tschar) (offset_val (nblank s) str) linep;
         data_at sh (tarray tschar n) (map Vbyte (s ++ [Byte.zero])) str)).
  { Exists 0. entailer!!. apply derives_refl. }
  { Intros i. set (c := Znth i (s ++ [Byte.zero])).
    assert (Efa : offset_val i str = field_address (tarray tschar n) (SUB i) str)
      by (rewrite arr_field_address by (auto; lia); simpl; f_equal; lia).
    forward. rewrite Efa. forward. rewrite <- Efa.
    forward_if (temp _t'1 (Vint (Int.repr (Z.b2z (isb c))))).
    { forward. entailer!!. unfold isb, c. rewrite H1. reflexivity. }
    { forward. rewrite Efa. forward. rewrite <- Efa. forward. entailer!!. apply isb_else; auto. }
    forward_if.
    { assert (Hlt : i < nblank s).
      { destruct (Z.eq_dec i (nblank s)) as [E|E]; [|lia].
        exfalso. pose proof (nblank_at s) as Hn. rewrite <- E in Hn. fold c in Hn. rewrite Hn in *.
        discriminate. }
      forward. forward. Exists (i + 1). entailer!!. apply derives_refl. }
    { forward.
      assert (Hi : i = nblank s).
      { destruct (Z.eq_dec i (nblank s)) as [E|E]; [exact E|].
        exfalso. pose proof (nblank_before s i ltac:(lia)) as Hn. fold c in Hn. rewrite Hn in *. discriminate. }
      subst i. entailer!!. } }
  unfold cstring. entailer!!.
Qed.

Lemma numblanks_model s :
  CurlCore.str_numblanks (map cb s) = model 10 9223372036854775807 (sublist (nblank s) (Zlength s) s).
Proof. unfold CurlCore.str_numblanks, model. rewrite nblank_sublist, dropb_cb. reflexivity. Qed.

Lemma bytes_split s k : 0 <= k <= Zlength s ->
  map Vbyte (s ++ [Byte.zero]) = map Vbyte (sublist 0 k s) ++ map Vbyte (sublist k (Zlength s) s ++ [Byte.zero]).
Proof.
  intros Hk. rewrite <- map_app, app_assoc, <- sublist_split by lia. rewrite sublist_same by lia. reflexivity.
Qed.

Lemma body_str_numblanks : semax_body Vprog Gprog f_curlx_str_numblanks str_numblanks_spec.
Proof.
  start_function.
  forward_call (sh, shp, linep, str, s).
  unfold cstring. Intros.
  set (n := Zlength s + 1).
  assert_PROP (field_compatible (tarray tschar n) [] str) as FC by entailer!.
  pose proof (nblank_range s) as Hr. set (k := nblank s) in *.
  set (s' := sublist k (Zlength s) s).
  assert (Ls' : Zlength s' = Zlength s - k) by (unfold s'; rewrite Zlength_sublist; lia).
  rewrite (bytes_split s k) by lia. fold s'.
  rewrite (split2_data_at_Tarray_app k n sh tschar) by (rewrite Zlength_map; try rewrite Zlength_app; try rewrite Ls'; try (rewrite Zlength_sublist by lia); unfold n; rewrite ?Zlength_cons, ?Zlength_nil; lia).
  rewrite arr_field_address0 by (auto; lia).
  replace (n - k) with (Zlength s' + 1) by (unfold n; lia).
  assert (Hs' : ~ In Byte.zero s') by (intro X; apply H; unfold s' in X; eapply sublist_In; eauto).
  change (sizeof tschar) with 1. rewrite Z.mul_1_l. Intros.
  replace_SEP 2 (cstring sh s' (offset_val k str)) by (unfold cstring; entailer!!).
  forward_call (gv, sh, shp, shn, linep, offset_val k str, s', nump, 9223372036854775807).
  forward.
  unfold nb_used. rewrite numblanks_model. fold s'. rewrite <- Ls'.
  unfold cstring. Intros. entailer!!.
  rewrite (bytes_split s (nblank s)) by lia. fold s'.
  rewrite (split2_data_at_Tarray_app (nblank s) (Zlength s + 1) sh tschar) by (rewrite Zlength_map; try rewrite Zlength_app; try rewrite Ls'; try (rewrite Zlength_sublist by lia); rewrite ?Zlength_cons, ?Zlength_nil; lia).
  rewrite arr_field_address0 by (auto; lia). change (sizeof tschar) with 1. rewrite Z.mul_1_l.
  replace (Zlength s + 1 - nblank s) with (Zlength s' + 1) by lia.
  cancel.
Qed.

(** [DEBUGASSERT(x)] is [do { } while(0)] in a release build. *)
Ltac skip_assert' :=
  match goal with |- semax _ ?P (Ssequence (Sloop Sskip Sbreak) _) _ =>
    forward_loop P break: P
  end.

Lemma body_str_single : semax_body Vprog Gprog f_curlx_str_single str_single_spec.
Proof.
  start_function.
  skip_assert'; [entailer!! | forward; apply ENTAIL_refl | ].
  unfold cstring. Intros.
  set (n := Zlength s + 1).
  assert_PROP (field_compatible (tarray tschar n) [] str) as FC by entailer!.
  pose proof (Zlength_nonneg s).
  assert (Efa : str = field_address (tarray tschar n) (SUB 0) str)
    by (rewrite arr_field_address by (auto; unfold n; lia); simpl; rewrite isptr_offset_val_zero; auto).
  forward. forward.
  forward_if.
  { forward. unfold c0. rewrite (proj2 (Z.eqb_neq _ _) H2). unfold cstring.
    entailer!!; rewrite ?isptr_offset_val_zero by auto; cancel. }
  { forward. forward. forward. unfold c0. rewrite Z.eqb_refl. unfold cstring. entailer!!. }
Qed.

Lemma isnl_else z : z <> 10 -> -128 <= z <= 127 ->
  Vint (Int.repr (Z.b2z (isnl z))) = bool2val (Int.eq (Int.repr z) (Int.repr 13)).
Proof.
  intros H R. unfold isnl. rewrite (proj2 (Z.eqb_neq _ _) H). simpl.
  destruct (Z.eq_dec z 13) as [E|E].
  - rewrite E, Int.eq_true. reflexivity.
  - rewrite (proj2 (Z.eqb_neq _ _) E), Int.eq_false; [reflexivity|].
    intro X. apply (f_equal Int.signed) in X. rewrite !Int.signed_repr in X by rep_lia. contradiction.
Qed.

Lemma body_str_newline : semax_body Vprog Gprog f_curlx_str_newline str_newline_spec.
Proof.
  start_function.
  skip_assert'; [entailer!! | forward; apply ENTAIL_refl | ].
  unfold cstring. Intros.
  set (n := Zlength s + 1).
  assert_PROP (field_compatible (tarray tschar n) [] str) as FC by entailer!.
  pose proof (Zlength_nonneg s).
  assert (Efa : str = field_address (tarray tschar n) (SUB 0) str)
    by (rewrite arr_field_address by (auto; unfold n; lia); simpl; rewrite isptr_offset_val_zero; auto).
  forward. forward.
  forward_if (temp _t'1 (Vint (Int.repr (Z.b2z (isnl (c0 s)))))).
  { forward. entailer!!. unfold isnl, c0. rewrite H1. reflexivity. }
  { forward. forward. forward. entailer!!. apply isnl_else; auto. pose proof (Byte.signed_range (Znth 0 (s ++ [Byte.zero]))). rep_lia. }
  forward_if.
  { destruct (isnl (c0 s)) eqn:E. 2: discriminate.
    forward. forward. forward. unfold cstring. entailer!!. }
  { destruct (isnl (c0 s)) eqn:E; [discriminate|].
    forward. unfold cstring. entailer!!; rewrite ?isptr_offset_val_zero by auto; cancel. }
Qed.

(** Only the axioms VST itself uses (classical logic, extensionality). *)
Print Assumptions body_str_numblanks.
Print Assumptions body_str_single.
Print Assumptions body_str_newline.
Print Assumptions body_str_hex.
