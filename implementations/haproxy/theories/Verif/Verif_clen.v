(** * [http_parse_cont_len_header] computes [HapClen.clen_call].

    The proof is about the Clight of [c/hap_clen_nogoto.c]: the function
    of src/http.c:788-878 (HAProxy v3.5.0) with its 7 [goto fail] written
    as [return -1] and the struct copy [*value = word] written as its two
    field copies (README: goto-free copy, checked by a difftest).
    [http_harden] is 1, the "untrusted" profile.

    [body_clen]: for a value of [1 <= len] bytes, [not_first] 0 or 1 and
    any [*body_len], the function returns -1 exactly when [clen_call]
    refuses the value; otherwise it returns 1 (index it: [not_first] was
    0), [*body_len] is the value of [clen_call], and [*value] points at
    its word inside the original value.  With an earlier length
    ([not_first = 1]) it always refuses, so the [0] return of the C code
    is unreachable in this profile.  [clen_post_ret] says it in the terms
    of the interface [HapClen.ClenRet]. *)
Require Import VST.floyd.proofauto.
Require Import FvHap.Clight.hap_clen_nogoto.
Require FvHap.Model.Conv.
Require HapFV.HapOct HapFV.HapClen.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.


(** ** Octets and the class table *)

Definition ub (c : byte) : Z := Byte.unsigned c.
Definition tob (c : byte) := FvHap.Model.Conv.zb (ub c).
Definition tobs (l : list byte) : HapFV.HapOct.octs := map tob l.

Fixpoint init_octets (d : list init_data) : list Z :=
  match d with
  | Init_int8 i :: r => Int.unsigned i :: init_octets r
  | Init_space k :: r => repeat 0 (Z.to_nat k) ++ init_octets r
  | _ => nil
  end.

Definition cls : list Z := init_octets (gvar_init v_http_char_classes).

Lemma Zlength_cls : Zlength cls = 256.
Proof. reflexivity. Qed.

Definition classes (sh : share) (gv : globals) : mpred :=
  data_at sh (tarray tuchar 256) (map (fun z => Vint (Int.repr z)) cls) (gv _http_char_classes).

(** A fact about every byte, checked by computation. *)
Lemma every_byte (P : byte -> bool) :
  forallb (fun n => P (Byte.repr (Z.of_nat n))) (seq 0 256) = true -> forall c, P c = true.
Proof.
  intros H c. rewrite forallb_forall in H. rewrite <- (Byte.repr_unsigned c).
  pose proof (Byte.unsigned_range c) as R. change Byte.modulus with 256 in R.
  specialize (H (Z.to_nat (Byte.unsigned c))). rewrite Z2Nat.id in H by lia. apply H.
  apply in_seq. lia.
Qed.

Lemma zext_byte (c : byte) : Int.zero_ext 8 (Int.repr (Byte.signed c)) = Int.repr (Byte.unsigned c).
Proof.
  pose proof (every_byte (fun c => Int.eq (Int.zero_ext 8 (Int.repr (Byte.signed c))) (Int.repr (Byte.unsigned c))))
    as H. specialize (H ltac:(vm_compute; reflexivity) c).
  apply Int.same_if_eq in H. exact H.
Qed.

Lemma ub_range (c : byte) : 0 <= ub c < 256.
Proof. unfold ub. pose proof (Byte.unsigned_range c). change Byte.modulus with 256 in H. lia. Qed.

(** [HTTP_IS_LWS] is the model's [hap_lws]. *)
Lemma cls_lws (c : byte) :
  Int.eq (Int.and (Int.repr (Znth (Byte.unsigned c) cls)) (Int.repr 4)) Int.zero
  = negb (HapFV.HapOct.hc_lws (tob c)).
Proof.
  pose proof (every_byte (fun c => Bool.eqb
    (Int.eq (Int.and (Int.repr (Znth (Byte.unsigned c) cls)) (Int.repr 4)) Int.zero)
    (negb (HapFV.HapOct.hc_lws (tob c))))) as H.
  specialize (H ltac:(vm_compute; reflexivity) c). apply Bool.eqb_prop in H. exact H.
Qed.

Lemma cls_range (c : byte) : 0 <= Znth (Byte.unsigned c) cls <= Byte.max_unsigned.
Proof.
  pose proof (every_byte (fun c => andb (0 <=? Znth (Byte.unsigned c) cls) (Znth (Byte.unsigned c) cls <=? 255))) as H.
  specialize (H ltac:(vm_compute; reflexivity) c). apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. change Byte.max_unsigned with 255. lia.
Qed.

(** [c = *n - '0'] and [c > 9]: a digit, and its value. *)
Definition cdig (c : byte) : int := Int.sub (Int.repr (Byte.signed c)) (Int.repr 48).

Lemma cdig_isdig (c : byte) : Int.ltu (Int.repr 9) (cdig c) = negb (HapFV.HapOct.hc_dig (tob c)).
Proof.
  pose proof (every_byte (fun c => Bool.eqb (Int.ltu (Int.repr 9) (cdig c)) (negb (HapFV.HapOct.hc_dig (tob c))))) as H.
  specialize (H ltac:(vm_compute; reflexivity) c). apply Bool.eqb_prop in H. exact H.
Qed.

Lemma cdig_val (c : byte) : HapFV.HapOct.hc_dig (tob c) = true ->
  Int.unsigned (cdig c) = Z.of_N (HapFV.HapOct.hc_dval (tob c)).
Proof.
  pose proof (every_byte (fun c => implb (HapFV.HapOct.hc_dig (tob c))
    (Int.unsigned (cdig c) =? Z.of_N (HapFV.HapOct.hc_dval (tob c))))) as H.
  specialize (H ltac:(vm_compute; reflexivity) c). cbv beta in H. intros D. rewrite D in H. apply Z.eqb_eq, H.
Qed.

Lemma dval_le9 (c : byte) : HapFV.HapOct.hc_dig (tob c) = true -> (HapFV.HapOct.hc_dval (tob c) <= 9)%N.
Proof.
  pose proof (every_byte (fun c => implb (HapFV.HapOct.hc_dig (tob c))
    (N.leb (HapFV.HapOct.hc_dval (tob c)) 9))) as H.
  specialize (H ltac:(vm_compute; reflexivity) c). cbv beta in H. intros D. rewrite D in H. apply N.leb_le, H.
Qed.

Lemma dig_test (c : byte) :
  (9 <? Int.unsigned (Int.repr (Byte.signed c - 48))) = negb (HapFV.HapOct.hc_dig (tob c)).
Proof.
  pose proof (every_byte (fun c => Bool.eqb (9 <? Int.unsigned (Int.repr (Byte.signed c - 48)))
                                            (negb (HapFV.HapOct.hc_dig (tob c))))) as H.
  specialize (H ltac:(vm_compute; reflexivity) c). apply Bool.eqb_prop in H. exact H.
Qed.

(** [*n != ','] *)
Lemma comma_eq (c : byte) :
  HapFV.HapOct.oct_eqb (tob c) HapFV.HapOct.oCOMMA = (Byte.signed c =? 44).
Proof.
  pose proof (every_byte (fun c => Bool.eqb (HapFV.HapOct.oct_eqb (tob c) HapFV.HapOct.oCOMMA) (Byte.signed c =? 44))) as H.
  specialize (H ltac:(vm_compute; reflexivity) c). apply Bool.eqb_prop in H. exact H.
Qed.

(** ** The specification *)

(** The value's part and [*body_len] after the call, in the C memory. *)
Definition clen_post (nf : Z) (cs : list byte) (p : val) (r : Z) (v' : val * val) (b' : val) : Prop :=
  match HapFV.HapClen.clen_call (negb (nf =? 0)) (tobs cs) with
  | None => r = -1
  | Some (cl, w) =>
      r = 1 /\ b' = Vlong (Int64.repr (Z.of_N cl)) /\
      exists off, 0 <= off /\ off + Zlength w <= Zlength cs /\
        tobs (sublist off (off + Zlength w) cs) = w /\
        v' = (offset_val off p, Vlong (Int64.repr (Zlength w)))
  end.

Definition clen_spec :=
 DECLARE _http_parse_cont_len_header
  WITH shv : share, shb : share, sh : share, sht : share, vp : val, blp : val, p : val,
       cs : list byte, b0 : Z, nf : Z, gv : globals
  PRE [ tptr (Tstruct _ist noattr), tptr tulong, tint ]
    PROP (writable_share shv; writable_share shb; readable_share sh; readable_share sht;
          1 <= Zlength cs <= Ptrofs.max_signed; 0 <= b0 <= Int64.max_unsigned; nf = 0 \/ nf = 1)
    PARAMS (vp; blp; Vint (Int.repr nf)) GLOBALS (gv)
    SEP (data_at shv (Tstruct _ist noattr) (p, Vlong (Int64.repr (Zlength cs))) vp;
         data_at shb tulong (Vlong (Int64.repr b0)) blp;
         data_at sh (tarray tschar (Zlength cs)) (map Vbyte cs) p;
         classes sht gv)
  POST [ tint ]
    EX r : Z, EX v' : (val * val)%type, EX b' : val,
    PROP (clen_post nf cs p r v' b')
    RETURN (Vint (Int.repr r))
    SEP (data_at shv (Tstruct _ist noattr) v' vp; data_at shb tulong b' blp;
         data_at sh (tarray tschar (Zlength cs)) (map Vbyte cs) p; classes sht gv).

Definition Gprog : funspecs := [clen_spec].

(** ** The loop invariants' model side *)

Definition fails (nf : Z) cs := HapFV.HapClen.clen_call (negb (nf =? 0)) (tobs cs) = None.

(** At the head of the outer loop: either the first word, with
    [word.ptr] at [i] and only blanks before it, or a later word, after
    which the function can only fail. *)
Definition outer_ok nf cs i cp :=
  (cp = 0 /\ nf = 0 /\ HapFV.HapClen.clen_scan (tobs (sublist i (Zlength cs) cs)) = HapFV.HapClen.clen_scan (tobs cs))
  \/ (cp = 1 /\ fails nf cs).

Lemma ret_fail nf cs p v' b' : fails nf cs -> clen_post nf cs p (-1) v' b'.
Proof. unfold fails, clen_post. intros ->. reflexivity. Qed.

Lemma fail_at nf cs i cp : outer_ok nf cs i cp ->
  HapFV.HapClen.clen_scan (tobs (sublist i (Zlength cs) cs)) = None -> fails nf cs.
Proof.
  intros [[_ [-> E]] | [_ F]] N; [|exact F].
  unfold fails. cbn. rewrite <- E, N. reflexivity.
Qed.

Lemma fails_nf1 cs : fails 1 cs.
Proof. reflexivity. Qed.

Lemma ok_post nf cs p cl i0 j : nf = 0 -> 0 <= i0 <= j -> j <= Zlength cs ->
  HapFV.HapClen.clen_scan (tobs cs) = Some (cl, tobs (sublist i0 j cs)) ->
  clen_post nf cs p 1 (offset_val i0 p, Vlong (Int64.repr (j - i0)))
            (Vlong (Int64.repr (Z.of_N cl))).
Proof.
  intros -> Hi Hj E. unfold clen_post. cbn.
  rewrite E.
  assert (Zw : Zlength (tobs (sublist i0 j cs)) = j - i0)
    by (unfold tobs; rewrite Zlength_map, Zlength_sublist by lia; lia).
  rewrite Zw. split; [reflexivity|]. split; [reflexivity|].
  exists i0. repeat split; try lia. f_equal. f_equal. lia.
Qed.

Lemma sublist_cons_tobs i n (cs : list byte) : 0 <= i < n -> n = Zlength cs ->
  tobs (sublist i n cs) = tob (Znth i cs) :: tobs (sublist (i + 1) n cs).
Proof.
  intros Hi ->. rewrite (sublist_split i (i + 1)) by lia. rewrite sublist_len_1 by lia. reflexivity.
Qed.

(** A [struct ist] value. *)
Definition istv (a b : val) : reptype (Tstruct _ist noattr) := (a, b).

Lemma add_long_ptr p k : isptr p -> 0 <= k <= Ptrofs.max_signed ->
  force_val (sem_binary_operation' Oadd (tptr tschar) tulong p (Vlong (Int64.repr k))) = offset_val k p.
Proof.
  intros Hp Hk. destruct p; try contradiction. simpl. unfold sem_add_ptr_long. simpl. f_equal. f_equal.
  unfold Ptrofs.of_int64. rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
  rewrite Int64.unsigned_repr by (unfold Ptrofs.max_signed in Hk; simpl in Hk; rep_lia). reflexivity.
Qed.

Lemma arr_wvp sh cs p i : readable_share sh -> 0 <= i <= Zlength cs -> 1 <= Zlength cs ->
  data_at sh (tarray tschar (Zlength cs)) (map Vbyte cs) p |-- weak_valid_pointer (offset_val i p).
Proof.
  intros. eapply derives_trans; [apply data_at_memory_block|].
  apply memory_block_weak_valid_pointer; [| |apply readable_nonidentity; auto];
  simpl sizeof; rewrite Z.max_r by lia; lia.
Qed.

Lemma arr_vp sh cs p i : readable_share sh -> 0 <= i < Zlength cs ->
  data_at sh (tarray tschar (Zlength cs)) (map Vbyte cs) p |-- valid_pointer (offset_val i p).
Proof.
  intros. eapply derives_trans; [apply data_at_memory_block|].
  apply memory_block_valid_pointer; [|apply readable_nonidentity; auto].
  simpl sizeof. rewrite Z.max_r by lia. lia.
Qed.

Lemma tc_order_arr sh cs p i j : readable_share sh -> 0 <= i <= Zlength cs -> 0 <= j <= Zlength cs -> 1 <= Zlength cs ->
  data_at sh (tarray tschar (Zlength cs)) (map Vbyte cs) p
  |-- denote_tc_test_order (offset_val i p) (offset_val j p).
Proof.
  intros. assert_PROP (isptr p) as Hp by entailer!.
  destruct p; try contradiction. simpl.
  unfold test_order_ptrs. simpl. destruct (peq b b); [|congruence]. simpl.
  apply andp_right; [apply (arr_wvp sh cs (Vptr b i0) i) | apply (arr_wvp sh cs (Vptr b i0) j)]; auto.
Qed.

#[local] Hint Extern 1 (data_at _ (tarray tschar _) _ _ |-- weak_valid_pointer _) =>
  (apply arr_wvp; auto; rep_lia) : valid_pointer.
#[local] Hint Extern 1 (data_at _ (tarray tschar _) _ _ |-- valid_pointer _) =>
  (apply arr_vp; auto; rep_lia) : valid_pointer.

Definition zcmp (c : comparison) (a b : Z) : bool :=
  match c with Ceq => a =? b | Cne => negb (a =? b) | Clt => a <? b | Cle => a <=? b
             | Cgt => b <? a | Cge => b <=? a end.

Lemma cmp_offsets c p n i j : field_compatible (tarray tschar n) [] p -> 0 <= i <= n -> 0 <= j <= n ->
  sem_cmp_pp c (offset_val i p) (offset_val j p) = Some (Val.of_bool (zcmp c i j)).
Proof.
  intros FC Hi Hj. destruct p; try (destruct FC; contradiction).
  destruct FC as [_ [_ [SC _]]]. simpl in SC. rewrite Z.mul_1_l, Z.max_r in SC by lia.
  pose proof (Ptrofs.unsigned_range i0) as R.
  unfold sem_cmp_pp, offset_val. simpl. rewrite peq_true. simpl.
  unfold Ptrofs.cmpu, Ptrofs.ltu, Ptrofs.eq.
  rewrite !Ptrofs.add_unsigned, !(Ptrofs.unsigned_repr i), !(Ptrofs.unsigned_repr j) by rep_lia.
  rewrite !Ptrofs.unsigned_repr by rep_lia.
  f_equal. destruct c; simpl;
  repeat match goal with |- context [zlt ?a ?b] => destruct (zlt a b) | |- context [zeq ?a ?b] => destruct (zeq a b) end;
  repeat match goal with |- context [?a =? ?b] => destruct (Z.eqb_spec a b) | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
                       | |- context [?a <=? ?b] => destruct (Z.leb_spec a b) end;
  simpl; try reflexivity; lia.
Qed.

Lemma compare_offsets c p n i j : field_compatible (tarray tschar n) [] p -> 0 <= i <= n -> 0 <= j <= n ->
  compare_pp c (offset_val i p) (offset_val j p) = Val.of_bool (zcmp c i j).
Proof.
  intros FC Hi Hj. destruct p; try (destruct FC; contradiction).
  destruct FC as [_ [_ [SC _]]]. simpl in SC. rewrite Z.mul_1_l, Z.max_r in SC by lia.
  pose proof (Ptrofs.unsigned_range i0) as R.
  unfold compare_pp, offset_val. destruct (eq_block b b); [|congruence].
  unfold Ptrofs.cmpu, Ptrofs.ltu, Ptrofs.eq.
  rewrite !Ptrofs.add_unsigned, !(Ptrofs.unsigned_repr i), !(Ptrofs.unsigned_repr j) by rep_lia.
  rewrite !Ptrofs.unsigned_repr by rep_lia.
  destruct c; simpl;
  repeat match goal with |- context [zlt ?a ?b] => destruct (zlt a b) | |- context [zeq ?a ?b] => destruct (zeq a b) end;
  repeat match goal with |- context [?a =? ?b] => destruct (Z.eqb_spec a b) | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
                       | |- context [?a <=? ?b] => destruct (Z.leb_spec a b) end;
  simpl; try reflexivity; lia.
Qed.

Lemma offset_inj p n a b : field_compatible (tarray tschar n) [] p -> 0 <= a <= n -> 0 <= b <= n ->
  offset_val a p = offset_val b p -> a = b.
Proof.
  intros FC Ha Hb E.
  pose proof (cmp_offsets Ceq p n a b FC Ha Hb) as C1.
  pose proof (cmp_offsets Ceq p n b b FC Hb Hb) as C2.
  rewrite E, C2 in C1. cbn [zcmp] in C1. rewrite Z.eqb_refl in C1.
  destruct (Z.eqb_spec a b); [assumption|]. discriminate.
Qed.

Lemma order_offsets p i j : isptr p ->
  denote_tc_test_order (offset_val i p) (offset_val j p)
  = (weak_valid_pointer (offset_val i p) && weak_valid_pointer (offset_val j p))%logic.
Proof.
  intros Hp. rewrite isptr_denote_tc_test_order by (destruct p; auto).
  unfold test_order_ptrs. destruct p; try contradiction. simpl.
  destruct (peq b b); [reflexivity|congruence].
Qed.

(** [SEP] lists end in [classes]; the array is the fourth item. *)
Ltac wvp_arr := repeat first
  [ apply arr_wvp; auto; rep_lia
  | apply sepcon_weak_valid_pointer2; apply arr_wvp; auto; rep_lia
  | apply sepcon_weak_valid_pointer1 ].

Transparent denote_tc_test_eq.
Lemma tc_eq_arr sh cs p i j : readable_share sh -> 0 <= i <= Zlength cs -> 0 <= j <= Zlength cs -> 1 <= Zlength cs ->
  data_at sh (tarray tschar (Zlength cs)) (map Vbyte cs) p
  |-- denote_tc_test_eq (offset_val i p) (offset_val j p).
Proof.
  intros. assert_PROP (isptr p) as Hp by entailer!.
  destruct p; try contradiction. simpl.
  unfold denote_tc_test_eq, test_eq_ptrs. simpl. destruct (peq b b); [|congruence]. simpl.
  apply andp_right; [apply (arr_wvp sh cs (Vptr b i0) i) | apply (arr_wvp sh cs (Vptr b i0) j)]; auto.
Qed.

Lemma eq_offsets p i j : isptr p ->
  denote_tc_test_eq (offset_val i p) (offset_val j p)
  = (weak_valid_pointer (offset_val i p) && weak_valid_pointer (offset_val j p))%logic.
Proof.
  intros Hp. destruct p; try contradiction.
  unfold denote_tc_test_eq, test_eq_ptrs. simpl. destruct (peq b b); [reflexivity|congruence].
Qed.
Opaque denote_tc_test_eq.

Lemma lws_and (c : byte) :
  Int.and (Int.repr (Znth (Byte.unsigned c) cls)) (Int.repr 4) = Int.zero
  <-> HapFV.HapOct.hc_lws (tob c) = false.
Proof.
  pose proof (cls_lws c) as E. split.
  - intros Z. rewrite Z, Int.eq_true in E. destruct (HapFV.HapOct.hc_lws (tob c)); [discriminate|reflexivity].
  - intros F. rewrite F in E. apply Int.same_if_eq. exact E.
Qed.

Lemma outer_lws nf cs i cp : outer_ok nf cs i cp -> 0 <= i < Zlength cs ->
  HapFV.HapOct.hc_lws (tob (Znth i cs)) = true -> outer_ok nf cs (i + 1) cp.
Proof.
  intros [[? [? E]] | ?] Hi Hl; [left | right; auto].
  repeat split; auto. rewrite <- E, (sublist_cons_tobs i) by auto.
  rewrite HapFV.HapClen.clen_scan_lws by exact Hl. reflexivity.
Qed.

Lemma fail_dig nf cs i cp : outer_ok nf cs i cp -> 0 <= i < Zlength cs ->
  HapFV.HapOct.hc_lws (tob (Znth i cs)) = false ->
  HapFV.HapClen.clen_word true 0 [] (tobs (sublist i (Zlength cs) cs)) = None -> fails nf cs.
Proof.
  intros O Hi Hl D. apply (fail_at nf cs i cp O).
  rewrite (sublist_cons_tobs i) in * by auto. rewrite HapFV.HapClen.clen_scan_word by exact Hl.
  rewrite D. reflexivity.
Qed.

Lemma tobs_snoc i k (cs : list byte) : 0 <= i <= k -> k < Zlength cs ->
  rev (tobs (sublist i (k + 1) cs)) = tob (Znth k cs) :: rev (tobs (sublist i k cs)).
Proof.
  intros. rewrite (sublist_split i k (k + 1)) by lia. rewrite sublist_len_1 by lia.
  unfold tobs. rewrite map_app, rev_app_distr. reflexivity.
Qed.

Lemma dig_digit f cl W c R : HapFV.HapOct.hc_dig c = true ->
  HapFV.HapClen.clen_word f cl W (c :: R) =
  if andb (cl =? 0)%N (negb f) then None
  else if (HapFV.HapClen.ull_max / 10 <? cl)%N then None
  else if (HapFV.HapClen.ull_max <? cl * 10 + HapFV.HapOct.hc_dval c)%N then None
  else HapFV.HapClen.clen_word false (cl * 10 + HapFV.HapOct.hc_dval c)%N (c :: W) R.
Proof.
  intros D. cbn [HapFV.HapClen.clen_word]. rewrite D. reflexivity.
Qed.

Lemma lz_false i k clv : i <= k -> 0 <= clv -> andb (clv =? 0) (i <? k) = false ->
  andb (Z.to_N clv =? 0)%N (negb (k =? i)) = false.
Proof.
  intros Hik Hc E. destruct (Z.eqb_spec clv 0) as [->|N].
  - cbn in E |- *. destruct (Z.ltb_spec i k); [discriminate|]. rewrite (proj2 (Z.eqb_eq k i)) by lia. reflexivity.
  - assert (Z.to_N clv <> 0%N) by lia. rewrite (proj2 (N.eqb_neq _ _) H). reflexivity.
Qed.

Lemma ovf1 clv : 0 <= clv <= Int64.max_unsigned ->
  Int64.ltu (Int64.divu (Int64.add (Int64.mul (Int64.repr 9223372036854775807) (Int64.repr 2)) (Int64.repr 1))
                        (Int64.repr 10)) (Int64.repr clv)
  = (HapFV.HapClen.ull_max / 10 <? Z.to_N clv)%N.
Proof.
  intros Hc.
  change (Int64.divu (Int64.add (Int64.mul (Int64.repr 9223372036854775807) (Int64.repr 2)) (Int64.repr 1))
                     (Int64.repr 10)) with (Int64.repr 1844674407370955161).
  change (HapFV.HapClen.ull_max / 10)%N with 1844674407370955161%N.
  unfold Int64.ltu. rewrite !Int64.unsigned_repr by rep_lia.
  destruct (zlt _ _); symmetry; [apply N.ltb_lt | apply N.ltb_ge]; lia.
Qed.

Lemma ovf2 clv d : 0 <= clv <= 1844674407370955161 -> 0 <= d <= 9 ->
  Int64.ltu (Int64.add (Int64.mul (Int64.repr clv) (Int64.repr 10)) (Int64.repr d))
            (Int64.mul (Int64.repr clv) (Int64.repr 10))
  = (HapFV.HapClen.ull_max <? Z.to_N clv * 10 + Z.to_N d)%N.
Proof.
  intros Hc Hd.
  assert (M : Int64.mul (Int64.repr clv) (Int64.repr 10) = Int64.repr (clv * 10)).
  { unfold Int64.mul. rewrite !Int64.unsigned_repr by rep_lia. reflexivity. }
  rewrite M. unfold Int64.ltu, Int64.add.
  rewrite (Int64.unsigned_repr (clv * 10)) by rep_lia. rewrite (Int64.unsigned_repr d) by rep_lia.
  change HapFV.HapClen.ull_max with 18446744073709551615%N.
  destruct (Z.leb_spec (clv * 10 + d) Int64.max_unsigned) as [Le|Gt].
  - rewrite Int64.unsigned_repr by rep_lia. destruct (zlt _ _); [lia|].
    symmetry. apply N.ltb_ge. change Int64.max_unsigned with 18446744073709551615 in Le. lia.
  - assert (E : Int64.unsigned (Int64.repr (clv * 10 + d)) = clv * 10 + d - Int64.modulus).
    { rewrite Int64.unsigned_repr_eq.
      replace (clv * 10 + d) with ((clv * 10 + d - Int64.modulus) + 1 * Int64.modulus) at 1 by ring.
      rewrite Z_mod_plus_full. apply Z.mod_small.
      change Int64.modulus with 18446744073709551616 in *.
      change Int64.max_unsigned with 18446744073709551615 in *. lia. }
    rewrite E. change Int64.modulus with 18446744073709551616. destruct (zlt _ _); [|lia].
    symmetry. apply N.ltb_lt. change Int64.max_unsigned with 18446744073709551615 in Gt. lia.
Qed.

Ltac vp_arr := repeat first
  [ apply arr_vp; auto; rep_lia
  | apply sepcon_valid_pointer2; apply arr_vp; auto; rep_lia
  | apply sepcon_valid_pointer1 ].

Ltac cmp_hyps n :=
  repeat match goal with
  | H : context [sem_cmp_pp ?c (offset_val ?a ?p) (offset_val ?b ?p)] |- _ =>
      rewrite (cmp_offsets c p n a b) in H by (auto; lia)
  end;
  repeat match goal with
  | H : typed_true _ (Val.of_bool ?b) |- _ =>
      let E := fresh "E" in
      assert (E : b = true) by (destruct b; [reflexivity | unfold typed_true in H; simpl in H; discriminate]);
      clear H; cbn [zcmp] in E
  | H : typed_false _ (Val.of_bool ?b) |- _ =>
      let E := fresh "E" in
      assert (E : b = false) by (destruct b; [unfold typed_false in H; simpl in H; discriminate | reflexivity]);
      clear H; cbn [zcmp] in E
  end.

Lemma sub_offsets p n k i : field_compatible (tarray tschar n) [] p -> 0 <= i <= k -> k <= n -> n <= Ptrofs.max_signed ->
  sem_sub_pp tschar (offset_val k p) (offset_val i p) = Some (Vlong (Int64.repr (k - i))).
Proof.
  intros FC Hi Hk Hn. destruct p; try (destruct FC; contradiction).
  destruct FC as [_ [_ [SC _]]]. simpl in SC. rewrite Z.mul_1_l, Z.max_r in SC by lia.
  pose proof (Ptrofs.unsigned_range i0) as R.
  unfold sem_sub_pp, offset_val. simpl. rewrite peq_true. simpl.
  rewrite (Ptrofs.add_commut i0), (Ptrofs.add_commut i0), Ptrofs.sub_shifted.
  unfold Ptrofs.sub. rewrite !Ptrofs.unsigned_repr by rep_lia.
  unfold Ptrofs.divs. rewrite (Ptrofs.signed_repr 1) by rep_lia.
  rewrite Ptrofs.signed_repr by rep_lia. rewrite Z.quot_1_r.
  unfold Vptrofs. simpl. f_equal. f_equal. unfold Ptrofs.to_int64.
  rewrite Ptrofs.unsigned_repr by rep_lia. reflexivity.
Qed.

Lemma outer_cp1 nf cs i : outer_ok nf cs i 1 -> fails nf cs.
Proof. intros [[C _] | [_ F]]; [discriminate | exact F]. Qed.

Lemma tail_fail nf cs i cp cl w r : outer_ok nf cs i cp -> 0 <= i < Zlength cs ->
  HapFV.HapOct.hc_lws (tob (Znth i cs)) = false ->
  HapFV.HapClen.clen_word true 0 [] (tobs (sublist i (Zlength cs) cs)) = Some (cl, w, r) ->
  (forall x, HapFV.HapClen.clen_tail r <> Some (false, x)) -> fails nf cs.
Proof.
  intros O Hi Hl D T. apply (fail_at nf cs i cp O).
  rewrite (sublist_cons_tobs i) in D |- * by auto. rewrite HapFV.HapClen.clen_scan_word by exact Hl.
  rewrite D. destruct (HapFV.HapClen.clen_tail r) as [[[|] x]|]; auto.
  exfalso. apply (T x). reflexivity.
Qed.

Lemma tail_ok nf cs i cl w r x : outer_ok nf cs i 0 -> 0 <= i < Zlength cs ->
  HapFV.HapOct.hc_lws (tob (Znth i cs)) = false ->
  HapFV.HapClen.clen_word true 0 [] (tobs (sublist i (Zlength cs) cs)) = Some (cl, w, r) ->
  HapFV.HapClen.clen_tail r = Some (false, x) ->
  nf = 0 /\ HapFV.HapClen.clen_scan (tobs cs) = Some (cl, w).
Proof.
  intros [[_ [Hnf E]] | [C _]] Hi Hl D T; [|discriminate]. split; [exact Hnf|].
  rewrite <- E. rewrite (sublist_cons_tobs i) in D |- * by auto.
  rewrite HapFV.HapClen.clen_scan_word by exact Hl. rewrite D, T. reflexivity.
Qed.

Lemma tail_lws cs n : 0 <= n < Zlength cs -> HapFV.HapOct.hc_lws (tob (Znth n cs)) = true ->
  HapFV.HapClen.clen_tail (tobs (sublist n (Zlength cs) cs))
  = HapFV.HapClen.clen_tail (tobs (sublist (n + 1) (Zlength cs) cs)).
Proof. intros. rewrite (sublist_cons_tobs n) by auto. apply HapFV.HapClen.clen_tail_lws. assumption. Qed.

Lemma tail_other cs n : 0 <= n < Zlength cs -> HapFV.HapOct.hc_lws (tob (Znth n cs)) = false ->
  HapFV.HapClen.clen_tail (tobs (sublist n (Zlength cs) cs))
  = if Byte.signed (Znth n cs) =? 44 then Some (true, tobs (sublist (n + 1) (Zlength cs) cs)) else None.
Proof.
  intros. rewrite (sublist_cons_tobs n) by auto. cbn [HapFV.HapClen.clen_tail].
  rewrite H0, comma_eq. reflexivity.
Qed.

Lemma body_clen : semax_body Vprog Gprog f_http_parse_cont_len_header clen_spec.
Proof.
  start_function.
  set (L := Zlength cs).
  assert_PROP (field_compatible (tarray tschar L) [] p) as FC by entailer!.
  assert (Hp : isptr p) by (apply field_compatible_isptr in FC; exact FC).
  forward. forward. forward. forward. forward. forward.
  rewrite add_long_ptr by (auto; rep_lia).
  forward_loop (EX i : Z, EX cp : Z, EX v1 : val, EX v2 : val, EX bl : int64, EX wl : val,
    PROP (0 <= i <= L; outer_ok nf cs i cp)
    LOCAL (temp _check_prev (Vint (Int.repr cp)); temp _e (offset_val L p);
           lvar _word (Tstruct _ist noattr) v_word; gvars gv; temp _value vp; temp _body_len blp;
           temp _not_first (Vint (Int.repr nf)))
    SEP (data_at Tsh (Tstruct _ist noattr) (istv (offset_val i p) wl) v_word;
         data_at shv (Tstruct _ist noattr) (istv v1 v2) vp; data_at shb tulong (Vlong bl) blp;
         data_at sh (tarray tschar L) (map Vbyte cs) p; classes sht gv))
  break: (EX cl : N, EX i0 : Z, EX j : Z, EX wl : val,
    PROP (nf = 0; 0 <= i0 <= j; j <= L;
          HapFV.HapClen.clen_scan (tobs cs) = Some (cl, tobs (sublist i0 j cs)))
    LOCAL (lvar _word (Tstruct _ist noattr) v_word; gvars gv; temp _value vp; temp _body_len blp;
           temp _not_first (Vint (Int.repr nf)))
    SEP (data_at Tsh (Tstruct _ist noattr) (istv (offset_val i0 p) wl) v_word;
         data_at shv (Tstruct _ist noattr) (istv (offset_val i0 p) (Vlong (Int64.repr (j - i0)))) vp;
         data_at shb tulong (Vlong (Int64.repr (Z.of_N cl))) blp;
         data_at sh (tarray tschar L) (map Vbyte cs) p; classes sht gv)).
  { Exists 0 nf p (Vlong (Int64.repr L)) (Int64.repr b0) (snd (default_val (Tstruct _ist noattr))).
    entailer!.
    - unfold outer_ok. rewrite sublist_same by reflexivity.
      destruct H1 as [-> | ->]; [left; auto | right; split; [reflexivity|apply fails_nf1]].
    - apply derives_refl. }
  2:{ (* after the loop *)
    Intros cl i0 j wl. forward.
    Exists 1 (istv (offset_val i0 p) (Vlong (Int64.repr (j - i0)))) (Vlong (Int64.repr (Z.of_N cl))).
    entailer!. apply ok_post; auto. }
  Intros i cp v1 v2 bl wl. unfold istv.
  forward. forward.
  forward_if.
  { entailer!. rewrite order_offsets by auto. apply andp_right; wvp_arr. }
  { rewrite (cmp_offsets _ _ (Zlength cs)) in H4 by (auto; lia). simpl in H4.
    unfold L in *. destruct (Z.leb_spec (Zlength cs) i) as [Hge|Hlt]; [|inv H4]. assert (i = Zlength cs) by lia. subst i.
    forward. Exists (-1) (v1, v2) (Vlong bl). entailer!.
    apply ret_fail. apply (fail_at nf cs (Zlength cs) cp H3). rewrite sublist_nil. reflexivity. }
  match goal with H : typed_false _ _ |- _ => rename H into Hf end.
  rewrite (cmp_offsets _ _ L) in Hf by (auto; lia).
  assert (Hlt : i < Zlength cs). { destruct (Z_lt_ge_dec i (Zlength cs)) as [|Hge]; auto. exfalso. change L with (Zlength cs) in Hf. cbn [zcmp] in Hf. rewrite (proj2 (Z.leb_le (Zlength cs) i) ltac:(lia)) in Hf. unfold typed_false in Hf; simpl in Hf; discriminate. } unfold L in *.
  assert_PROP (offset_val i p = field_address (tarray tschar (Zlength cs)) [ArraySubsc i] p) as Ei.
  { entailer!. rewrite arr_field_address by (auto; lia). simpl. f_equal. lia. }
  forward. forward.
  assert (Hix : 0 <= Int.signed (Int.zero_ext 8 (Int.repr (Byte.signed (Znth i cs)))) < Zlength cls).
  { rewrite zext_byte, Zlength_cls. pose proof (Byte.unsigned_range (Znth i cs)).
    change Byte.modulus with 256 in *. rewrite Int.signed_repr by rep_lia. lia. }
  assert (Ezx : Int.signed (Int.zero_ext 8 (Int.repr (Byte.signed (Znth i cs)))) = Byte.unsigned (Znth i cs)).
  { rewrite zext_byte. pose proof (Byte.unsigned_range (Znth i cs)). change Byte.modulus with 256 in *.
    rewrite Int.signed_repr by rep_lia. reflexivity. }
  unfold classes. forward.
  { entailer!. rewrite Ezx. pose proof (cls_range (Znth i cs)) as CR. simpl.
    rewrite Int.unsigned_repr by (change Byte.max_unsigned with 255 in CR; rep_lia). lia. }
  rewrite Ezx.
  forward_if.
  { assert (Hl : HapFV.HapOct.hc_lws (tob (Znth i cs)) = true)
      by (destruct (HapFV.HapOct.hc_lws (tob (Znth i cs))) eqn:E; [reflexivity | apply lws_and in E; contradiction]).
    forward. forward. forward.
    Exists (i + 1) cp v1 v2 bl wl. unfold classes, istv. entailer!.
    - apply outer_lws; auto; lia.
    - simpl sizeof. apply derives_refl. }
  pose proof (Byte.signed_range (Znth i cs)) as RS.
  assert (Hnl : HapFV.HapOct.hc_lws (tob (Znth i cs)) = false) by (apply lws_and; assumption).
  forward. forward.
  forward_loop (EX k : Z, EX clv : Z,
    PROP (i <= k <= Zlength cs; 0 <= clv <= Int64.max_unsigned;
          HapFV.HapClen.clen_word true 0 [] (tobs (sublist i (Zlength cs) cs))
          = HapFV.HapClen.clen_word (k =? i) (Z.to_N clv) (rev (tobs (sublist i k cs))) (tobs (sublist k (Zlength cs) cs)))
    LOCAL (temp _n (offset_val k p); temp _cl (Vlong (Int64.repr clv));
           temp _check_prev (Vint (Int.repr cp)); temp _e (offset_val (Zlength cs) p);
           lvar _word (Tstruct _ist noattr) v_word; gvars gv; temp _value vp; temp _body_len blp;
           temp _not_first (Vint (Int.repr nf)))
    SEP (data_at Tsh (Tstruct _ist noattr) (istv (offset_val i p) wl) v_word;
         data_at shv (Tstruct _ist noattr) (istv v1 v2) vp; data_at shb tulong (Vlong bl) blp;
         data_at sh (tarray tschar (Zlength cs)) (map Vbyte cs) p; classes sht gv))
  continue: (EX k : Z, EX clv : Z,
    PROP (i <= k < Zlength cs; 0 <= clv <= Int64.max_unsigned;
          HapFV.HapClen.clen_word true 0 [] (tobs (sublist i (Zlength cs) cs))
          = HapFV.HapClen.clen_word false (Z.to_N clv) (rev (tobs (sublist i (k + 1) cs))) (tobs (sublist (k + 1) (Zlength cs) cs)))
    LOCAL (temp _n (offset_val k p); temp _cl (Vlong (Int64.repr clv));
           temp _check_prev (Vint (Int.repr cp)); temp _e (offset_val (Zlength cs) p);
           lvar _word (Tstruct _ist noattr) v_word; gvars gv; temp _value vp; temp _body_len blp;
           temp _not_first (Vint (Int.repr nf)))
    SEP (data_at Tsh (Tstruct _ist noattr) (istv (offset_val i p) wl) v_word;
         data_at shv (Tstruct _ist noattr) (istv v1 v2) vp; data_at shb tulong (Vlong bl) blp;
         data_at sh (tarray tschar (Zlength cs)) (map Vbyte cs) p; classes sht gv))
  break: (EX k : Z, EX clv : Z,
    PROP (i < k <= Zlength cs; 0 <= clv <= Int64.max_unsigned;
          HapFV.HapClen.clen_word true 0 [] (tobs (sublist i (Zlength cs) cs))
          = Some (Z.to_N clv, tobs (sublist i k cs), tobs (sublist k (Zlength cs) cs)))
    LOCAL (temp _n (offset_val k p); temp _cl (Vlong (Int64.repr clv));
           temp _check_prev (Vint (Int.repr cp)); temp _e (offset_val (Zlength cs) p);
           lvar _word (Tstruct _ist noattr) v_word; gvars gv; temp _value vp; temp _body_len blp;
           temp _not_first (Vint (Int.repr nf)))
    SEP (data_at Tsh (Tstruct _ist noattr) (istv (offset_val i p) wl) v_word;
         data_at shv (Tstruct _ist noattr) (istv v1 v2) vp; data_at shb tulong (Vlong bl) blp;
         data_at sh (tarray tschar (Zlength cs)) (map Vbyte cs) p; classes sht gv)).
  { Exists i 0. unfold classes, istv. entailer!.
    rewrite Z.eqb_refl, sublist_nil. reflexivity. }
  { Intros k clv. unfold istv.
    forward_if.
    { entailer!. rewrite order_offsets by auto. apply andp_right; wvp_arr. }
    2:{ cmp_hyps (Zlength cs). apply Z.ltb_ge in E. assert (k = Zlength cs) by lia. subst k.
        forward. Exists (Zlength cs) clv. unfold classes, istv. entailer!.
        match goal with Hd : HapFV.HapClen.clen_word true _ nil _ = _ |- _ => rewrite Hd end.
        rewrite (proj2 (Z.eqb_neq _ _)) by lia. rewrite sublist_nil. cbn [HapFV.HapClen.clen_word tobs map].
        rewrite rev_involutive. reflexivity. }
    cmp_hyps (Zlength cs). apply Z.ltb_lt in E.
    assert_PROP (offset_val k p = field_address (tarray tschar (Zlength cs)) [ArraySubsc k] p) as Ek.
    { entailer!. rewrite arr_field_address by (auto; lia). simpl. f_equal. lia. }
    forward. forward.
    pose proof (Byte.signed_range (Znth k cs)) as RSk.
    forward_if.
    { (* not a digit *)
      match goal with H : 9 < _ |- _ => rename H into Hgt end.
      assert (Hnd : HapFV.HapOct.hc_dig (tob (Znth k cs)) = false).
      { pose proof (dig_test (Znth k cs)) as DT. rewrite (proj2 (Z.ltb_lt _ _) Hgt) in DT.
        destruct (HapFV.HapOct.hc_dig _); [discriminate|reflexivity]. }
      forward.
      forward_if.
      { match goal with H : offset_val k p = offset_val i p |- _ => apply (offset_inj p (Zlength cs)) in H; [|auto; lia..] end.
        subst k. forward. Exists (-1) (v1, v2) (Vlong bl). unfold classes. entailer!.
        apply ret_fail. apply (fail_dig nf cs i cp); [auto|lia|auto|].
        rewrite H7.
        rewrite Z.eqb_refl, sublist_nil, (sublist_cons_tobs i) by (auto; lia).
        cbn [HapFV.HapClen.clen_word]. rewrite Hnd. reflexivity. }
      assert (k <> i) by (intro; subst; contradiction).
      forward. Exists k clv. unfold classes, istv. entailer!.
      match goal with Hd : HapFV.HapClen.clen_word true _ nil _ = _ |- _ => rewrite Hd end.
      rewrite (proj2 (Z.eqb_neq _ _)) by lia. rewrite (sublist_cons_tobs k) by (auto; lia).
      cbn [HapFV.HapClen.clen_word]. rewrite Hnd, rev_involutive. reflexivity. }
    match goal with H : 9 >= _ |- _ => rename H into Hle9 end.
    assert (Hd9 : HapFV.HapOct.hc_dig (tob (Znth k cs)) = true).
    { pose proof (dig_test (Znth k cs)) as DT. rewrite (proj2 (Z.ltb_ge _ _)) in DT by lia.
      destruct (HapFV.HapOct.hc_dig _); [reflexivity|discriminate]. }
    pose proof (cdig_val _ Hd9) as Ecd. pose proof (dval_le9 _ Hd9) as D9. unfold cdig in Ecd.
    forward_if (PROP ()
      LOCAL (temp _t'1 (Vint (if andb (clv =? 0) (i <? k) then Int.one else Int.zero));
             temp _c (Vint (Int.sub (Int.repr (Byte.signed (Znth k cs))) (Int.repr 48)));
             temp _n (offset_val k p); temp _cl (Vlong (Int64.repr clv));
             temp _check_prev (Vint (Int.repr cp)); temp _e (offset_val (Zlength cs) p);
             lvar _word (Tstruct _ist noattr) v_word; gvars gv; temp _value vp; temp _body_len blp;
             temp _not_first (Vint (Int.repr nf)))
      SEP (data_at Tsh (Tstruct _ist noattr) (istv (offset_val i p) wl) v_word;
           data_at shv (Tstruct _ist noattr) (istv v1 v2) vp; data_at shb tulong (Vlong bl) blp;
           data_at sh (tarray tschar (Zlength cs)) (map Vbyte cs) p; classes sht gv)).
    { match goal with H : Int64.repr clv = Int64.zero |- _ => rename H into Hz end.
      apply (f_equal Int64.unsigned) in Hz. rewrite Int64.unsigned_repr in Hz by rep_lia.
      change (Int64.unsigned Int64.zero) with 0 in Hz. subst clv.
      forward. forward.
      { entailer!. rewrite order_offsets by auto. apply andp_right; wvp_arr. }
      unfold classes, istv. entailer!.
      rewrite (compare_offsets _ _ (Zlength cs)) by (auto; lia). cbn [zcmp andb].
      destruct (i <? k); reflexivity. }
    { match goal with H : Int64.repr clv <> Int64.zero |- _ => rename H into Hnz end.
      assert (clv <> 0) by (intro; subst; apply Hnz; reflexivity).
      forward. unfold classes, istv. entailer!.
      rewrite (proj2 (Z.eqb_neq _ _)) by assumption. reflexivity. }
    forward_if (andb (clv =? 0) (i <? k) = false).
    { (* leading zero *)
      match goal with H : (if ?b then Int.one else _) <> Int.zero |- _ =>
        assert (Hlz : b = true) by (destruct b; [reflexivity | contradiction]) end.
      apply andb_prop in Hlz as [Hc0 Hik]. apply Z.eqb_eq in Hc0. apply Z.ltb_lt in Hik. subst clv.
      forward_if.
      { forward. Exists (-1) (v1, v2) (Vlong bl). unfold classes. entailer!.
        apply ret_fail. apply (fail_dig nf cs i cp); [auto|lia|auto|].
        match goal with Hd : HapFV.HapClen.clen_word true _ nil _ = _ |- _ => rewrite Hd end.
        rewrite (proj2 (Z.eqb_neq k i)) by lia. rewrite (sublist_cons_tobs k) by (auto; lia).
        cbn [HapFV.HapClen.clen_word]. rewrite Hd9. reflexivity. }
      exfalso. match goal with H : Int.repr 1 = Int.zero |- _ => inv H end. }
    { forward. entailer!.
      match goal with H : (if ?b then Int.one else _) = Int.zero |- _ =>
        destruct b; [inv H|reflexivity] end. }
    Intros. match goal with H : andb (clv =? 0) (i <? k) = false |- _ => rename H into Hnlz end.
    pose proof (lz_false i k clv ltac:(lia) ltac:(lia) Hnlz) as Hlz.
    forward_if.
    { match goal with H : Int64.ltu _ _ = true |- _ => rewrite ovf1 in H by lia; rename H into Ho end.
      forward. Exists (-1) (v1, v2) (Vlong bl). unfold classes. entailer!.
      apply ret_fail. apply (fail_dig nf cs i cp); [auto|lia|auto|].
      match goal with Hd : HapFV.HapClen.clen_word true _ nil _ = _ |- _ => rewrite Hd end.
      rewrite (sublist_cons_tobs k) by (auto; lia). rewrite dig_digit by exact Hd9.
      rewrite Hlz, Ho. reflexivity. }
    match goal with H : Int64.ltu _ _ = false |- _ => rewrite ovf1 in H by lia; rename H into Ho end.
    assert (Hcm : clv <= 1844674407370955161).
    { change (HapFV.HapClen.ull_max / 10)%N with 1844674407370955161%N in Ho. apply N.ltb_ge in Ho. lia. }
    set (dv := Z.of_N (HapFV.HapOct.hc_dval (tob (Znth k cs)))) in *.
    assert (Hdv : 0 <= dv <= 9) by (unfold dv; lia).
    assert (Ec : Int.unsigned (Int.repr (Byte.signed (Znth k cs) - 48)) = dv) by (rewrite <- sub_repr; exact Ecd).
    forward.
    forward_if.
    { match goal with H : Int64.unsigned _ < Int64.unsigned _ |- _ => rename H into Hw end.
      rewrite Ec in Hw.
      assert (Hw' : Int64.ltu (Int64.add (Int64.mul (Int64.repr clv) (Int64.repr 10)) (Int64.repr dv))
                              (Int64.mul (Int64.repr clv) (Int64.repr 10)) = true)
        by (unfold Int64.ltu; destruct (zlt _ _); [reflexivity | lia]).
      rewrite ovf2 in Hw' by lia.
      forward. Exists (-1) (v1, v2) (Vlong bl). unfold classes. entailer!.
      apply ret_fail. apply (fail_dig nf cs i cp); [auto|lia|auto|].
      match goal with Hd : HapFV.HapClen.clen_word true _ nil _ = _ |- _ => rewrite Hd end.
      rewrite (sublist_cons_tobs k) by (auto; lia). rewrite dig_digit by exact Hd9.
      rewrite Hlz, Ho. rewrite ?N2Z.id in Hw'. rewrite Hw'. reflexivity. }
    match goal with H : Int64.unsigned _ >= Int64.unsigned _ |- _ => rename H into Hw end.
    rewrite Ec in Hw.
    assert (Hw' : Int64.ltu (Int64.add (Int64.mul (Int64.repr clv) (Int64.repr 10)) (Int64.repr dv))
                            (Int64.mul (Int64.repr clv) (Int64.repr 10)) = false)
      by (unfold Int64.ltu; destruct (zlt _ _); [lia | reflexivity]).
    rewrite ovf2 in Hw' by lia. unfold dv in Hw'. rewrite N2Z.id in Hw'.
    assert (Hmax : clv * 10 + dv <= Int64.max_unsigned).
    { apply N.ltb_ge in Hw'. change HapFV.HapClen.ull_max with 18446744073709551615%N in Hw'.
      change Int64.max_unsigned with 18446744073709551615. unfold dv. lia. }
    forward.
    Exists k (clv * 10 + dv). unfold classes, istv. entailer!.
    - idtac.
      match goal with Hd : HapFV.HapClen.clen_word true _ nil _ = _ |- _ => rewrite Hd end.
      rewrite (sublist_cons_tobs k) by (auto; lia). rewrite dig_digit by exact Hd9.
      rewrite Hlz, Ho, Hw'. rewrite tobs_snoc by lia. f_equal. lia. }
  { Intros k clv. forward. Exists (k + 1) clv. unfold istv. entailer!.
    rewrite (proj2 (Z.eqb_neq (k + 1) i)) by lia. assumption. }
  Intros k clv. unfold istv.
  match goal with Hd : HapFV.HapClen.clen_word true _ nil _ = _ |- _ => rename Hd into Hdig end.
  forward. forward.
  { entailer!. apply prop_right. destruct p; try contradiction. unfold sameblock. simpl.
    destruct (peq b b); [reflexivity|congruence]. }
  rewrite (sub_offsets p (Zlength cs) k i) by (auto; lia). simpl force_val.
  forward_loop (EX n : Z,
    PROP (k <= n <= Zlength cs;
          HapFV.HapClen.clen_tail (tobs (sublist k (Zlength cs) cs))
          = HapFV.HapClen.clen_tail (tobs (sublist n (Zlength cs) cs)))
    LOCAL (temp _n (offset_val n p); temp _cl (Vlong (Int64.repr clv));
           temp _check_prev (Vint (Int.repr cp)); temp _e (offset_val (Zlength cs) p);
           lvar _word (Tstruct _ist noattr) v_word; gvars gv; temp _value vp; temp _body_len blp;
           temp _not_first (Vint (Int.repr nf)))
    SEP (data_at Tsh (Tstruct _ist noattr) (istv (offset_val i p) (Vlong (Int64.repr (k - i)))) v_word;
         data_at shv (Tstruct _ist noattr) (istv v1 v2) vp; data_at shb tulong (Vlong bl) blp;
         data_at sh (tarray tschar (Zlength cs)) (map Vbyte cs) p; classes sht gv))
  continue: (EX n : Z,
    PROP (k <= n < Zlength cs;
          HapFV.HapClen.clen_tail (tobs (sublist k (Zlength cs) cs))
          = HapFV.HapClen.clen_tail (tobs (sublist (n + 1) (Zlength cs) cs)))
    LOCAL (temp _n (offset_val n p); temp _cl (Vlong (Int64.repr clv));
           temp _check_prev (Vint (Int.repr cp)); temp _e (offset_val (Zlength cs) p);
           lvar _word (Tstruct _ist noattr) v_word; gvars gv; temp _value vp; temp _body_len blp;
           temp _not_first (Vint (Int.repr nf)))
    SEP (data_at Tsh (Tstruct _ist noattr) (istv (offset_val i p) (Vlong (Int64.repr (k - i)))) v_word;
         data_at shv (Tstruct _ist noattr) (istv v1 v2) vp; data_at shb tulong (Vlong bl) blp;
         data_at sh (tarray tschar (Zlength cs)) (map Vbyte cs) p; classes sht gv))
  break: (EX n : Z,
    PROP (k <= n <= Zlength cs;
          (n = Zlength cs /\ HapFV.HapClen.clen_tail (tobs (sublist k (Zlength cs) cs)) = Some (false, []))
          \/ (n < Zlength cs /\ HapFV.HapClen.clen_tail (tobs (sublist k (Zlength cs) cs))
                                = Some (true, tobs (sublist (n + 1) (Zlength cs) cs))))
    LOCAL (temp _n (offset_val n p); temp _cl (Vlong (Int64.repr clv));
           temp _check_prev (Vint (Int.repr cp)); temp _e (offset_val (Zlength cs) p);
           lvar _word (Tstruct _ist noattr) v_word; gvars gv; temp _value vp; temp _body_len blp;
           temp _not_first (Vint (Int.repr nf)))
    SEP (data_at Tsh (Tstruct _ist noattr) (istv (offset_val i p) (Vlong (Int64.repr (k - i)))) v_word;
         data_at shv (Tstruct _ist noattr) (istv v1 v2) vp; data_at shb tulong (Vlong bl) blp;
         data_at sh (tarray tschar (Zlength cs)) (map Vbyte cs) p; classes sht gv)).
  { Exists k. unfold classes, istv. entailer!. }
  { Intros n. unfold istv.
    match goal with H : HapFV.HapClen.clen_tail _ = HapFV.HapClen.clen_tail _ |- _ => rename H into Htk end.
    forward_if.
    { entailer!. rewrite order_offsets by auto. apply andp_right; wvp_arr. }
    2:{ cmp_hyps (Zlength cs). apply Z.ltb_ge in E. assert (n = Zlength cs) by lia. subst n.
        forward. Exists (Zlength cs). unfold classes, istv. entailer!.
        left. split; [reflexivity|]. rewrite Htk, sublist_nil. reflexivity. }
    cmp_hyps (Zlength cs). apply Z.ltb_lt in E.
    assert_PROP (offset_val n p = field_address (tarray tschar (Zlength cs)) [ArraySubsc n] p) as En.
    { entailer!. rewrite arr_field_address by (auto; lia). simpl. f_equal. lia. }
    forward.
    assert (Hixn : 0 <= Int.signed (Int.zero_ext 8 (Int.repr (Byte.signed (Znth n cs)))) < Zlength cls).
    { rewrite zext_byte, Zlength_cls. pose proof (Byte.unsigned_range (Znth n cs)).
      change Byte.modulus with 256 in *. rewrite Int.signed_repr by rep_lia. lia. }
    assert (Ezn : Int.signed (Int.zero_ext 8 (Int.repr (Byte.signed (Znth n cs)))) = Byte.unsigned (Znth n cs)).
    { rewrite zext_byte. pose proof (Byte.unsigned_range (Znth n cs)). change Byte.modulus with 256 in *.
      rewrite Int.signed_repr by rep_lia. reflexivity. }
    pose proof (Byte.signed_range (Znth n cs)) as RSn.
    unfold classes. forward.
    { entailer!. rewrite Ezn. pose proof (cls_range (Znth n cs)) as CR. simpl.
      rewrite Int.unsigned_repr by (change Byte.max_unsigned with 255 in CR; rep_lia). lia. }
    rewrite Ezn.
    forward_if.
    { (* not a blank *)
      assert (Hnb : HapFV.HapOct.hc_lws (tob (Znth n cs)) = false) by (apply lws_and; assumption).
      forward.
      forward_if.
      { match goal with H : Byte.signed _ <> 44 |- _ => rename H into Hc end.
        assert (Hc' : (Byte.signed (Znth n cs) =? 44) = false) by (apply Z.eqb_neq; exact Hc).
        forward. Exists (-1) (v1, v2) (Vlong bl). entailer!.
        apply ret_fail. apply (tail_fail nf cs i cp _ _ _ H3 ltac:(lia) Hnl Hdig).
        intros x. rewrite Htk, tail_other by (auto; lia). rewrite Hc'. discriminate. }
      match goal with H : Byte.signed _ = 44 |- _ => rename H into Hc end.
      assert (Hc' : (Byte.signed (Znth n cs) =? 44) = true) by (apply Z.eqb_eq; exact Hc).
      forward. Exists n. unfold classes, istv. entailer!.
      right. split; [lia|]. rewrite Htk, tail_other by (auto; lia). rewrite Hc'. reflexivity. }
    { assert (Hb : HapFV.HapOct.hc_lws (tob (Znth n cs)) = true)
        by (destruct (HapFV.HapOct.hc_lws (tob (Znth n cs))) eqn:Eb; [reflexivity | apply lws_and in Eb; contradiction]).
      forward. Exists n. unfold classes, istv. entailer!.
      rewrite Htk. apply tail_lws; auto; lia. } }
  { Intros n. forward. Exists (n + 1). unfold istv. entailer!. }
  Intros n.
  match goal with H : _ /\ _ \/ _ /\ _ |- _ => rename H into Hbrk end.
  assert (Hcp : cp = 0 \/ cp = 1) by (destruct H3 as [[? _] | [? _]]; auto).
  forward_if (PROP ()
    LOCAL (temp _t'2 (Vint (Int.repr cp)); temp _n (offset_val n p); temp _cl (Vlong (Int64.repr clv));
           temp _check_prev (Vint (Int.repr cp)); temp _e (offset_val (Zlength cs) p);
           lvar _word (Tstruct _ist noattr) v_word; gvars gv; temp _value vp; temp _body_len blp;
           temp _not_first (Vint (Int.repr nf)))
    SEP (data_at Tsh (Tstruct _ist noattr) (istv (offset_val i p) (Vlong (Int64.repr (k - i)))) v_word;
         data_at shv (Tstruct _ist noattr) (istv v1 v2) vp; data_at shb tulong (Vlong bl) blp;
         data_at sh (tarray tschar (Zlength cs)) (map Vbyte cs) p; classes sht gv)).
  { assert (cp = 1) by (destruct Hcp; [subst; first [contradiction | lia | exfalso; match goal with H : Int.repr 0 <> _ |- _ => apply H; reflexivity end] | assumption]). subst cp.
    forward.
    forward_if (PROP ()
      LOCAL (temp _t'2 (Vint (Int.repr 1)); temp _n (offset_val n p); temp _cl (Vlong (Int64.repr clv));
             temp _check_prev (Vint (Int.repr 1)); temp _e (offset_val (Zlength cs) p);
             lvar _word (Tstruct _ist noattr) v_word; gvars gv; temp _value vp; temp _body_len blp;
             temp _not_first (Vint (Int.repr nf)))
      SEP (data_at Tsh (Tstruct _ist noattr) (istv (offset_val i p) (Vlong (Int64.repr (k - i)))) v_word;
           data_at shv (Tstruct _ist noattr) (istv v1 v2) vp; data_at shb tulong (Vlong bl) blp;
           data_at sh (tarray tschar (Zlength cs)) (map Vbyte cs) p; classes sht gv)).
    { forward. entailer!. }
    { forward. forward. entailer!. } }
  { assert (cp = 0) by (destruct Hcp; [assumption | subst; first [contradiction | lia | match goal with H : Int.repr 1 = _ |- _ => inv H end]]). subst cp.
    forward. entailer!. }
  forward_if.
  { assert (cp = 1) by (destruct Hcp; [subst; first [contradiction | lia | exfalso; match goal with H : Int.repr 0 <> _ |- _ => apply H; reflexivity end] | assumption]). subst cp.
    forward. Exists (-1) (v1, v2) (Vlong bl). unfold classes. entailer!.
    apply ret_fail. apply (outer_cp1 nf cs i H3). }
  assert (cp = 0) by (destruct Hcp; [assumption | subst; first [contradiction | lia | match goal with H : Int.repr 1 = _ |- _ => inv H end]]). subst cp.
  forward. forward. forward. forward. forward. forward. forward.
  forward_if.
  { entailer!. rewrite eq_offsets by auto. apply andp_right; wvp_arr. }
  { match goal with H : offset_val n p = offset_val (Zlength cs) p |- _ =>
      apply (offset_inj p (Zlength cs)) in H; [|auto; lia..] end.
    subst n. destruct Hbrk as [[_ Ht] | [? _]]; [|lia].
    destruct (tail_ok nf cs i _ _ _ _ H3 ltac:(lia) Hnl Hdig Ht) as [Hnf Hl0].
    forward. Exists (Z.to_N clv) i k (Vlong (Int64.repr (k - i))). unfold classes, istv.
    rewrite Z2N.id by lia. entailer!. }
  assert (n <> Zlength cs).
  { intro; subst n. match goal with H : offset_val _ p <> offset_val _ p |- _ => apply H; reflexivity end. }
  destruct Hbrk as [[? _] | [_ Ht]]; [lia|].
  forward. forward.
  Exists (n + 1) 1 (offset_val i p) (Vlong (Int64.repr (k - i))) (Int64.repr clv) (Vlong (Int64.repr (k - i))).
  unfold classes, istv. entailer!.
  - right. split; [reflexivity|]. apply (tail_fail nf cs i 0 _ _ _ H3 ltac:(lia) Hnl Hdig).
    intros x. rewrite Ht. discriminate.
  - simpl sizeof. apply derives_refl.
Qed.

(** The postcondition is the interface of [model/HapClen.v]. *)
Lemma tobs_sublist off n cs : 0 <= off -> 0 <= n -> off + n <= Zlength cs ->
  HapFV.HapOct.oslice (Z.to_nat off) (Z.to_nat n) (tobs cs) = tobs (sublist off (off + n) cs).
Proof.
  intros Ho Hn H. unfold HapFV.HapOct.oslice, tobs, sublist. rewrite skipn_map, firstn_map. f_equal.
  rewrite firstn_skipn_comm. repeat f_equal. lia.
Qed.

Theorem clen_post_ret nf cs p r v' b' : clen_post nf cs p r v' b' ->
  exists cr, HapFV.HapClen.ClenRet (negb (nf =? 0)) (tobs cs) cr /\ r = HapFV.HapClen.cr_ret cr /\
    (r = 1 -> b' = Vlong (Int64.repr (Z.of_N (HapFV.HapClen.cr_len cr))) /\
              v' = (offset_val (Z.of_nat (HapFV.HapClen.cr_off cr)) p, Vlong (Int64.repr (Z.of_nat (HapFV.HapClen.cr_n cr))))).
Proof.
  unfold clen_post, HapFV.HapClen.clen_call, HapFV.HapClen.ClenRet. destruct (negb (nf =? 0)).
  - intros ->. exists (HapFV.HapClen.ClenR (-1) 0 0 0). repeat split; auto; lia.
  - destruct (HapFV.HapClen.clen_scan (tobs cs)) as [[cl w]|].
    + intros (-> & -> & off & Ho & Hl & Hw & ->). pose proof (Zlength_nonneg w).
      exists (HapFV.HapClen.ClenR 1 cl (Z.to_nat off) (Z.to_nat (Zlength w))).
      cbn [HapFV.HapClen.cr_ret HapFV.HapClen.cr_len HapFV.HapClen.cr_off HapFV.HapClen.cr_n]. rewrite !Z2Nat.id by lia.
      repeat split; auto.
      * unfold tobs. rewrite length_map. rewrite !Zlength_correct in *. lia.
      * rewrite tobs_sublist by lia. exact Hw.
    + intros ->. exists (HapFV.HapClen.ClenR (-1) 0 0 0). repeat split; auto; lia.
Qed.
