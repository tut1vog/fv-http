(** * VST proof: ngx_strncasecmp (nginx-1.31.10 src/core/ngx_string.c:662) *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import LibcGeneral LibcAdaptStr SpecStrn StrnLemmas StrncasecmpLemmas
  ngx_strncasecmp StrncasecmpDefs.

Ltac fix_cmp := repeat match goal with H : context [Int64.unsigned (Int64.repr ?x)] |- _ =>
  rewrite (Int64.unsigned_repr x) in H by rep_lia end.

Ltac fold_then z :=
  destruct (Z.leb_spec 65 z), (Z.leb_spec z 90); simpl in *;
  try match goal with H : Int.repr 0 <> Int.zero |- _ => contradiction H; reflexivity end;
  try lia; rewrite lor32_lc by lia; reflexivity.
Ltac fold_else z :=
  destruct (Z.leb_spec 65 z), (Z.leb_spec z 90); simpl in *;
  try match goal with H : Int.one = Int.zero |- _ => discriminate H end;
  rewrite lc_id by lia; reflexivity.

Lemma body_ngx_strncasecmp : semax_body Vprog Gprog f_ngx_strncasecmp ngx_strncasecmp_spec.
Proof.
  start_function.
  rename H into Hn, H0 into Hz1, H1 into Hz2.
  rewrite data_at_tarray_tschar_tuchar.
  assert_PROP (field_compatible (tarray tuchar (Zlength l1)) [] p1) as FC1 by entailer!.
  assert_PROP (field_compatible (tarray tuchar (Zlength l2)) [] p2) as FC2 by entailer!.
  forward_loop
    (EX i : Z,
     PROP (0 <= i <= n;
           forall j, 0 <= j < i -> Znth j l1 <> Byte.zero /\ Znth j l2 <> Byte.zero;
           i <= Zlength l1; i <= Zlength l2;
           ncase (Z.to_nat n) l1 l2 =
           ncase (Z.to_nat (n - i)) (sublist i (Zlength l1) l1) (sublist i (Zlength l2) l2))
     LOCAL (temp _s1 (offset_val i p1); temp _s2 (offset_val i p2);
            temp _n (Vlong (Int64.repr (n - i))))
     SEP (data_at sh1 (tarray tuchar (Zlength l1)) (map Vubyte l1) p1;
          data_at sh2 (tarray tuchar (Zlength l2)) (map Vubyte l2) p2))
  break:
    (PROP (ncase (Z.to_nat n) l1 l2 = true)
     LOCAL ()
     SEP (data_at sh1 (tarray tuchar (Zlength l1)) (map Vubyte l1) p1;
          data_at sh2 (tarray tuchar (Zlength l2)) (map Vubyte l2) p2)).
  { Exists 0. rewrite Z.sub_0_r, (sublist_same 0 (Zlength l1) l1), (sublist_same 0 (Zlength l2) l2) by lia.
    entailer!. }
  Intros i. rename H into Hi, H0 into Hnz, H1 into Hl1, H2 into Hl2, H3 into Hnc.
  forward_if.
  { (* n != 0: one step *)
    assert (Hin : i < n).
    { destruct (zeq i n); [|lia]. subst i. rewrite Z.sub_diag in H. contradiction H. reflexivity. }
    assert (Hi1 : i < Zlength l1).
    { destruct Hz1 as [Hz1|Hz1]; [lia|]. apply (In_zero_before l1 i Hz1); [|lia].
      intros j Hj. apply Hnz; auto. }
    assert (Hi2 : i < Zlength l2).
    { destruct Hz2 as [Hz2|Hz2]; [lia|]. apply (In_zero_before l2 i Hz2); [|lia].
      intros j Hj. apply Hnz; auto. }
    forward. forward.
    rewrite (arr_mid sh1 (Zlength l1) (map Vubyte l1) p1 i) by (rewrite ?Zlength_map; lia).
    Intros.
    forward.
    { rewrite Znth_map by lia. entailer!. rep_lia. }
    forward.
    rewrite Znth_map by lia.
    gather_SEP 0 1 2.
    replace_SEP 0 (data_at sh1 (tarray tuchar (Zlength l1)) (map Vubyte l1) p1).
    { rewrite (arr_mid sh1 (Zlength l1) (map Vubyte l1) p1 i) by (rewrite ?Zlength_map; lia).
      rewrite Znth_map by lia. entailer!. }
    forward. forward.
    rewrite (arr_mid sh2 (Zlength l2) (map Vubyte l2) p2 i) by (rewrite ?Zlength_map; lia).
    Intros.
    forward.
    { rewrite Znth_map by lia. entailer!. rep_lia. }
    forward.
    rewrite Znth_map by lia.
    gather_SEP 1 2 3.
    replace_SEP 0 (data_at sh2 (tarray tuchar (Zlength l2)) (map Vubyte l2) p2).
    { rewrite (arr_mid sh2 (Zlength l2) (map Vubyte l2) p2 i) by (rewrite ?Zlength_map; lia).
      rewrite Znth_map by lia. entailer!. }
    set (z1 := ub (Znth i l1)). set (z2 := ub (Znth i l2)).
    replace (force_val (sem_cast tuchar tulong (Vubyte (Znth i l1)))) with (Vlong (Int64.repr z1))
      by (unfold Vubyte; simpl; rewrite ub_int; reflexivity).
    replace (force_val (sem_cast tuchar tulong (Vubyte (Znth i l2)))) with (Vlong (Int64.repr z2))
      by (unfold Vubyte; simpl; rewrite ub_int; reflexivity).
    pose proof (ub_range (Znth i l1)) as Hr1. pose proof (ub_range (Znth i l2)) as Hr2.
    set (SEPs := [data_at sh2 (tarray tuchar (Zlength l2)) (map Vubyte l2) p2;
                  data_at sh1 (tarray tuchar (Zlength l1)) (map Vubyte l1) p1]).
    forward_if (PROP () LOCAL (temp _t'3 (Vint (if andb (65 <=? z1) (z1 <=? 90) then Int.one else Int.zero));
                               temp _c1 (Vlong (Int64.repr z1)); temp _c2 (Vlong (Int64.repr z2));
                               temp _s1 (offset_val (i + 1) p1); temp _s2 (offset_val (i + 1) p2);
                               temp _n (Vlong (Int64.repr (n - i))))
                (SEPx SEPs)).
    { forward. entailer!. rewrite cmpu_le_small by rep_lia. fix_cmp.
      destruct (Z.leb_spec 65 z1); [|lia]. reflexivity. }
    { forward. entailer!. fix_cmp. destruct (Z.leb_spec 65 z1); [lia|]. reflexivity. }
    forward_if (PROP () LOCAL (temp _t'4 (Vlong (Int64.repr (lc z1))); temp _c2 (Vlong (Int64.repr z2));
                               temp _s1 (offset_val (i + 1) p1); temp _s2 (offset_val (i + 1) p2);
                               temp _n (Vlong (Int64.repr (n - i))))
                (SEPx SEPs)).
    { forward. entailer!. fold_then z1. }
    { forward. entailer!. fold_else z1. }
    forward.
    forward_if (PROP () LOCAL (temp _t'5 (Vint (if andb (65 <=? z2) (z2 <=? 90) then Int.one else Int.zero));
                               temp _c1 (Vlong (Int64.repr (lc z1))); temp _c2 (Vlong (Int64.repr z2));
                               temp _s1 (offset_val (i + 1) p1); temp _s2 (offset_val (i + 1) p2);
                               temp _n (Vlong (Int64.repr (n - i))))
                (SEPx SEPs)).
    { forward. entailer!. rewrite cmpu_le_small by rep_lia. fix_cmp.
      destruct (Z.leb_spec 65 z2); [|lia]. reflexivity. }
    { forward. entailer!. fix_cmp. destruct (Z.leb_spec 65 z2); [lia|]. reflexivity. }
    forward_if (PROP () LOCAL (temp _t'6 (Vlong (Int64.repr (lc z2))); temp _c1 (Vlong (Int64.repr (lc z1)));
                               temp _s1 (offset_val (i + 1) p1); temp _s2 (offset_val (i + 1) p2);
                               temp _n (Vlong (Int64.repr (n - i))))
                (SEPx SEPs)).
    { forward. entailer!. fold_then z2. }
    { forward. entailer!. fold_else z2. }
    forward.
    unfold SEPs.
    pose proof (lc_range z1 Hr1). pose proof (lc_range z2 Hr2).
    assert (Hstep := ncase_step (Z.to_nat (n - i - 1)) l1 l2 i ltac:(lia) ltac:(lia)).
    replace (S (Z.to_nat (n - i - 1))) with (Z.to_nat (n - i)) in Hstep by lia.
    fold z1 z2 in Hstep.
    forward_if.
    - (* c1 == c2 *)
      assert (Heq : lc z1 = lc z2).
      { match goal with H : Int64.eq ?x ?y = true |- _ => pose proof (Int64.eq_spec x y) as E; rewrite H in E end.
        apply (f_equal Int64.unsigned) in E. rewrite !Int64.unsigned_repr in E by rep_lia. exact E. }
      rewrite Heq, Z.eqb_refl in Hstep.
      forward_if.
      + (* c1 != 0: continue *)
        match goal with H : lc z1 <> 0 |- _ => rename H into Hc1 end.
        assert (Hz1n : z1 <> 0) by (intro E; apply Hc1; rewrite E; reflexivity).
        assert (Hz2n : z2 <> 0) by (intro E; apply Hc1; rewrite Heq, E; reflexivity).
        replace (z1 =? 0) with false in Hstep by (symmetry; apply Z.eqb_neq; auto).
        forward. forward.
        Exists (i + 1). entailer!.
        split; [|split].
        * intros j Hj. destruct (zeq j i).
          { subst j. split; intro E; [apply Hz1n; unfold z1; rewrite E | apply Hz2n; unfold z2; rewrite E]; reflexivity. }
          apply Hnz; lia.
        * rewrite Hnc, Hstep. f_equal. lia.
        * f_equal. f_equal. lia.
      + (* c1 == 0: common NUL *)
        forward.
        Exists Int64.zero. entailer!.
        split; auto. intros _.
        rewrite Hnc, Hstep.
        assert (Ez : z1 = 0).
        { apply lc_zero; auto.
          match goal with H : Int64.repr (lc z1) = Int64.zero |- _ => apply (f_equal Int64.unsigned) in H;
            rewrite Int64.unsigned_repr in H by rep_lia; exact H end. }
        rewrite Ez. reflexivity.
        rewrite data_at_tarray_tschar_tuchar. cancel.
    - (* c1 != c2 *)
      assert (Hne : lc z1 <> lc z2).
      { intro E. match goal with H : Int64.eq _ _ = false |- _ => rewrite E, Int64.eq_true in H; discriminate H
          | H : Int64.repr (lc z1) <> Int64.repr (lc z2) |- _ => apply H; rewrite E; reflexivity end. }
      replace (lc z1 =? lc z2) with false in Hstep by (symmetry; apply Z.eqb_neq; auto).
      forward.
      Exists (Int64.sub (Int64.repr (lc z1)) (Int64.repr (lc z2))). entailer!.
      all: try (rewrite data_at_tarray_tschar_tuchar; cancel).
      rewrite Hnc, Hstep. split; [|discriminate]. intro E. exfalso.
      apply Hne.
      apply (f_equal Int64.unsigned) in E. rewrite Int64.unsigned_repr_eq, Int64.unsigned_zero in E.
      apply Z.mod_divide in E; [| compute; discriminate].
      destruct E as [k Hk]. change Int64.modulus with 18446744073709551616 in Hk. nia.
  }
  { (* n == 0 *)
    forward. entailer!.
    assert (i = n).
    { destruct (zeq i n); auto. exfalso.
      apply (f_equal Int64.unsigned) in H. rewrite Int64.unsigned_repr, Int64.unsigned_zero in H by rep_lia. lia. }
    subst i. rewrite Hnc, Z.sub_diag. reflexivity. }
  forward.
  Exists Int64.zero. entailer!.
  all: try (rewrite data_at_tarray_tschar_tuchar; cancel).
  split; auto.
Qed.

Print Assumptions body_ngx_strncasecmp.
