(** * VST proof: ngx_strcasestrn (nginx-1.31.10 src/core/ngx_string.c:754) *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import LibcGeneral LibcAdaptStr SpecStrn StrnLemmas ngx_string_strn StrnDefs.

Ltac fix_cmp := repeat match goal with H : context [Int64.unsigned (Int64.repr ?x)] |- _ =>
  rewrite (Int64.unsigned_repr x) in H by rep_lia end.

(** The two branches of [(c >= 'A' && c <= 'Z') ? (c | 0x20) : c], given the test's value. *)
Ltac fold_then z :=
  destruct (Z.leb_spec 65 z), (Z.leb_spec z 90); simpl in *;
  try match goal with H : Int.repr 0 <> Int.zero |- _ => contradiction H; reflexivity end;
  try lia; rewrite lor32_lc by lia; reflexivity.
Ltac fold_else z :=
  destruct (Z.leb_spec 65 z), (Z.leb_spec z 90); simpl in *;
  try match goal with H : Int.one = Int.zero |- _ => discriminate H end;
  rewrite lc_id by lia; reflexivity.

Lemma body_ngx_strcasestrn : semax_body Vprog Gprog f_ngx_strcasestrn ngx_strcasestrn_spec.
Proof.
  start_function.
  rename H into Hz, H0 into Hn, H1 into Hl2, H2 into Hne.
  set (t := sublist 0 (n + 1) l2). set (s := cstr l1).
  pose proof (nul_lt l1 Hz) as Hnul.
  assert (Hne1 : Forall ascii_nz (sublist 1 (n + 1) l2)).
  { pose proof (Forall_sublist _ 1 (n + 1) _ Hne) as F.
    rewrite sublist_sublist, !Z.add_0_r in F by lia. exact F. }
  assert (Hc0 : ascii_nz (Znth 0 l2)).
  { rewrite Forall_Znth in Hne. specialize (Hne 0). rewrite Zlength_sublist, Znth_sublist in Hne by lia.
    apply Hne. lia. }
  apply ascii_nz_ub in Hc0 as Hc0'.
  assert_PROP (field_compatible (tarray tuchar (Zlength l1)) [] p1) as FC1 by entailer!.
  assert_PROP (field_compatible (tarray tschar (Zlength l2)) [] p2) as FC2 by entailer!.
  forward. forward.
  rewrite (arr_first_s sh2 (Zlength l2)) by first [assumption | rewrite Zlength_map; lia | lia].
  Intros.
  forward.
  forward.
  set (z0 := ub (Znth 0 l2)).
  replace (Int.signed (Int.repr (Byte.signed (Znth 0 l2)))) with z0.
  2: { rewrite Int.signed_repr by rep_lia. unfold z0, ub.
       unfold ascii_nz in Hc0. rewrite Byte.signed_eq_unsigned; auto.
       unfold ub in Hc0'. rep_lia. }
  set (SEPs := [data_at sh1 (tarray tuchar (Zlength l1)) (map Vubyte l1) p1;
                data_at sh2 tschar (Znth 0 (map Vbyte l2)) p2;
                data_at sh2 (tarray tschar (Zlength l2 - 1)) (sublist 1 (Zlength l2) (map Vbyte l2))
                  (offset_val 1 p2)]).
  forward_if (PROP () LOCAL (temp _t'2 (Vint (if andb (65 <=? z0) (z0 <=? 90) then Int.one else Int.zero));
                             temp _c2 (Vlong (Int64.repr z0)); temp _s2 (offset_val 1 p2); temp _s1 p1;
                             temp _n (Vlong (Int64.repr n)))
              (SEPx SEPs)).
  { forward. entailer!. rewrite cmpu_le_small by rep_lia. fix_cmp.
    destruct (Z.leb_spec 65 z0); [|lia]. reflexivity. }
  { forward. entailer!. fix_cmp. destruct (Z.leb_spec 65 z0); [lia|]. reflexivity. }
  forward_if (PROP () LOCAL (temp _t'3 (Vlong (Int64.repr (lc z0)));
                             temp _s2 (offset_val 1 p2); temp _s1 p1; temp _n (Vlong (Int64.repr n)))
              (SEPx SEPs)).
  { forward. entailer!. fold_then z0. }
  { forward. entailer!. fold_else z0. }
  forward. unfold SEPs. rewrite Znth_map by lia.
  forward_loop
    (EX j : Z,
     PROP (0 <= j <= nul l1; notocc true t s j)
     LOCAL (temp _c2 (Vlong (Int64.repr (lc z0))); temp _s2 (offset_val 1 p2); temp _s1 (offset_val j p1);
            temp _n (Vlong (Int64.repr n)))
     SEP (data_at sh1 (tarray tuchar (Zlength l1)) (map Vubyte l1) p1;
          data_at sh2 tschar (Vbyte (Znth 0 l2)) p2;
          data_at sh2 (tarray tschar (Zlength l2 - 1)) (sublist 1 (Zlength l2) (map Vbyte l2))
            (offset_val 1 p2)))
  continue:
    (EX j : Z,
     PROP (0 <= j < nul l1; notocc true t s j; beq true (Znth 0 l2) (Znth j l1) = true)
     LOCAL (temp _c2 (Vlong (Int64.repr (lc z0))); temp _s2 (offset_val 1 p2);
            temp _s1 (offset_val (j + 1) p1); temp _n (Vlong (Int64.repr n)))
     SEP (data_at sh1 (tarray tuchar (Zlength l1)) (map Vubyte l1) p1;
          data_at sh2 tschar (Vbyte (Znth 0 l2)) p2;
          data_at sh2 (tarray tschar (Zlength l2 - 1)) (sublist 1 (Zlength l2) (map Vbyte l2))
            (offset_val 1 p2)))
  break:
    (EX j : Z,
     PROP (0 <= j < nul l1; notocc true t s j; pre_eq true t (sublist j (Zlength s) s) = true)
     LOCAL (temp _s1 (offset_val (j + 1) p1))
     SEP (data_at sh1 (tarray tuchar (Zlength l1)) (map Vubyte l1) p1;
          data_at sh2 tschar (Vbyte (Znth 0 l2)) p2;
          data_at sh2 (tarray tschar (Zlength l2 - 1)) (sublist 1 (Zlength l2) (map Vbyte l2))
            (offset_val 1 p2))).
  { Exists 0. entailer!. intros i Hi; lia. }
  - forward_loop
      (EX j : Z,
       PROP (0 <= j <= nul l1; notocc true t s j)
       LOCAL (temp _c2 (Vlong (Int64.repr (lc z0))); temp _s2 (offset_val 1 p2); temp _s1 (offset_val j p1);
              temp _n (Vlong (Int64.repr n)))
       SEP (data_at sh1 (tarray tuchar (Zlength l1)) (map Vubyte l1) p1;
            data_at sh2 tschar (Vbyte (Znth 0 l2)) p2;
            data_at sh2 (tarray tschar (Zlength l2 - 1)) (sublist 1 (Zlength l2) (map Vbyte l2))
              (offset_val 1 p2)))
    continue:
      (EX j : Z,
       PROP (0 <= j < nul l1; notocc true t s j)
       LOCAL (temp _c1 (Vlong (Int64.repr (lc (ub (Znth j l1))))); temp _c2 (Vlong (Int64.repr (lc z0)));
              temp _s2 (offset_val 1 p2);
              temp _s1 (offset_val (j + 1) p1); temp _n (Vlong (Int64.repr n)))
       SEP (data_at sh1 (tarray tuchar (Zlength l1)) (map Vubyte l1) p1;
            data_at sh2 tschar (Vbyte (Znth 0 l2)) p2;
            data_at sh2 (tarray tschar (Zlength l2 - 1)) (sublist 1 (Zlength l2) (map Vbyte l2))
              (offset_val 1 p2))).
    + Intros j. Exists j. entailer!.
    + Intros j.
      forward. forward.
      rewrite (arr_mid sh1 (Zlength l1) (map Vubyte l1) p1 j) by (rewrite ?Zlength_map; lia).
      Intros.
      forward.
      { rewrite Znth_map by lia. entailer!. rep_lia. }
      forward.
      rewrite Znth_map by lia.
      gather_SEP 0 1 2.
      replace_SEP 0 (data_at sh1 (tarray tuchar (Zlength l1)) (map Vubyte l1) p1).
      { rewrite (arr_mid sh1 (Zlength l1) (map Vubyte l1) p1 j) by (rewrite ?Zlength_map; lia).
        rewrite Znth_map by lia. entailer!. }
      set (z1 := ub (Znth j l1)).
      replace (force_val (sem_cast tuchar tulong (Vubyte (Znth j l1)))) with (Vlong (Int64.repr z1))
        by (unfold Vubyte; simpl; rewrite ub_int; reflexivity).
      pose proof (ub_range (Znth j l1)) as Hz1.
      forward_if.
      * (* c1 == 0: the end of the string, no occurrence *)
        assert (Ej : Znth j l1 = Byte.zero).
        { apply ub_zero. apply (f_equal Int64.unsigned) in H1.
          rewrite !Int64.unsigned_repr in H1 by rep_lia. exact H1. }
        assert (j = nul l1).
        { destruct (zlt j (nul l1)); [|lia]. exfalso. apply (Znth_before_nul l1 j); auto; lia. }
        subst j.
        forward.
        unfold found. rewrite findsub_none.
        { entailer!.
          rewrite (arr_first_s sh2 (Zlength l2) (map Vbyte l2) p2)
            by first [assumption | rewrite Zlength_map; lia | lia].
          rewrite Znth_map by lia. cancel. }
        { unfold t. intro E. apply (f_equal (@Zlength byte)) in E.
          rewrite Zlength_sublist, Zlength_nil in E by lia. lia. }
        { exact H0. }
      * assert (Ej : Znth j l1 <> Byte.zero).
        { intro E. apply H1. unfold z1. rewrite E. reflexivity. }
        assert (j < nul l1).
        { destruct (zeq j (nul l1)); [|lia]. subst j. exfalso. apply Ej, Znth_nul, Hz. }
        forward_if (PROP () LOCAL (temp _t'6 (Vint (if andb (65 <=? z1) (z1 <=? 90) then Int.one else Int.zero));
                                   temp _c1 (Vlong (Int64.repr z1));
                                   temp _c2 (Vlong (Int64.repr (lc z0))); temp _s2 (offset_val 1 p2);
                                   temp _s1 (offset_val (j + 1) p1); temp _n (Vlong (Int64.repr n)))
                    (SEP (data_at sh1 (tarray tuchar (Zlength l1)) (map Vubyte l1) p1;
                          data_at sh2 tschar (Vbyte (Znth 0 l2)) p2;
                          data_at sh2 (tarray tschar (Zlength l2 - 1)) (sublist 1 (Zlength l2) (map Vbyte l2))
                            (offset_val 1 p2)))).
        { forward. entailer!. rewrite cmpu_le_small by rep_lia. fix_cmp.
          destruct (Z.leb_spec 65 z1); [|lia]. reflexivity. }
        { forward. entailer!. fix_cmp. destruct (Z.leb_spec 65 z1); [lia|]. reflexivity. }
        forward_if (PROP () LOCAL (temp _t'7 (Vlong (Int64.repr (lc z1)));
                                   temp _c2 (Vlong (Int64.repr (lc z0))); temp _s2 (offset_val 1 p2);
                                   temp _s1 (offset_val (j + 1) p1); temp _n (Vlong (Int64.repr n)))
                    (SEP (data_at sh1 (tarray tuchar (Zlength l1)) (map Vubyte l1) p1;
                          data_at sh2 tschar (Vbyte (Znth 0 l2)) p2;
                          data_at sh2 (tarray tschar (Zlength l2 - 1)) (sublist 1 (Zlength l2) (map Vbyte l2))
                            (offset_val 1 p2)))).
        { forward. entailer!. fold_then z1. }
        { forward. entailer!. fold_else z1. }
        forward.
        Exists j. entailer!.
    + Intros j.
      pose proof (lc_range _ (ub_range (Znth j l1))). pose proof (lc_range _ (ub_range (Znth 0 l2))).
      forward_if.
      * (* no occurrence at j *)
        forward. Exists (j + 1). entailer!.
        { apply notocc_succ; [lia | auto |].
          unfold t. rewrite (sublist_split 0 1 (n + 1)) by lia. rewrite sublist_len_1 by lia.
          apply pre_eq_first; [unfold s; fold (nul l1); lia |].
          unfold s. rewrite Znth_cstr by lia. unfold beq.
          apply Z.eqb_neq. intro E. apply H3. unfold z0. rewrite E. reflexivity. }
      * forward. Exists j. entailer!.
        unfold beq. apply Z.eqb_eq.
        match goal with H : Int64.eq ?x ?y = true |- _ => pose proof (Int64.eq_spec x y) as E; rewrite H in E end.
        apply (f_equal Int64.unsigned) in E. rewrite !Int64.unsigned_repr in E by rep_lia.
        rewrite Int64.unsigned_repr in E by (unfold z0; rep_lia). symmetry. exact E.
  - (* the rest of the needle: ngx_strncasecmp *)
    Intros j.
    destruct (step_common true l1 l2 n j Hz Hn Hl2 ltac:(lia) H1) as (Eq1 & Hz1 & Hlen & Hf).
    rewrite (split2_data_at_Tarray_tuchar sh1 (Zlength l1) (j + 1)) by (rewrite ?Zlength_map; lia).
    rewrite field_address0_offset by auto with field_compatible.
    simpl nested_field_offset. rewrite Z.mul_1_l, Z.add_0_l.
    rewrite !sublist_map.
    forward_call (sh1, offset_val (j + 1) p1, sublist (j + 1) (Zlength l1) l1,
                  sh2, offset_val 1 p2, sublist 1 (Zlength l2) l2, n).
    { rewrite !Zlength_sublist by lia. cancel. }
    { pose proof (fc_tch_len Signed (Zlength l2) p2 (Zlength_nonneg _) FC2).
      split; [rep_lia | left; rewrite Zlength_sublist by lia; lia]. }
    Intros r.
    rewrite !Zlength_sublist by lia.
    gather_SEP 0 2.
    replace_SEP 0 (data_at sh1 (tarray tuchar (Zlength l1)) (map Vubyte l1) p1).
    { rewrite (split2_data_at_Tarray_tuchar sh1 (Zlength l1) (j + 1)) by (rewrite ?Zlength_map; lia).
      rewrite field_address0_offset by auto with field_compatible.
      simpl nested_field_offset. rewrite Z.mul_1_l, Z.add_0_l. rewrite !sublist_map. entailer!. }
    rewrite <- (sublist_map Vbyte 1 (Zlength l2) l2).
    forward_if.
    + forward. Exists (j + 1). entailer!.
      apply notocc_succ; [lia | auto |].
      unfold t, s. rewrite Eq1, Hf.
      destruct (pre_eq true (sublist 1 (n + 1) l2) _) eqn:E; auto. exfalso.
      rewrite <- Hf in E. apply (ncase_pre_eq _ _ _ Hlen) in E.
      * match goal with H : r = Int64.zero <-> _ |- _ => apply H in E end. subst r. contradiction.
      * rewrite Hf. exact Hne1.
      * exact Hz1.
    + forward. Exists j. entailer!.
      unfold t, s. rewrite Eq1, Hf. rewrite <- Hf.
      apply (ncase_pre_eq _ _ _ Hlen).
      * rewrite Hf. exact Hne1.
      * exact Hz1.
      * match goal with H : _ = Int64.zero <-> _ |- _ => apply H end. auto.
  - (* found at j *)
    Intros j.
    forward. forward. forward.
    unfold found. rewrite (findsub_some true (sublist 0 (n + 1) l2) (cstr l1) j); auto.
    entailer!.
    { destruct p1; try contradiction. simpl. f_equal.
      rewrite Ptrofs.sub_add_opp, Ptrofs.add_assoc. f_equal. normalize.
      rewrite Ptrofs.neg_repr, ptrofs_add_repr. f_equal. lia. }
    rewrite (arr_first_s sh2 (Zlength l2) (map Vbyte l2) p2)
      by first [assumption | rewrite Zlength_map; lia | lia].
    rewrite Znth_map by lia. cancel.
Qed.