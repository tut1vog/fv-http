(** * VST: curl's [str_num_base] computes [CurlCore.str_num_base]

    [c/strnum.c] holds [str_num_base] of curl 8.24.0
    (lib/curlx/strparse.c), copied verbatim.  curl reads both framing
    numbers through it: Content-Length ([curlx_str_numblanks], base 10)
    and the chunk size ([curlx_str_hex], base 16), each with
    [max = CURL_OFF_T_MAX].  [body_str_num_base] proves that for base 10
    or 16 and [base <= max] the C function returns what the model
    [CurlCore.str_num_base] says: the return code, the number written
    to [*nump], and how far [*linep] moves.  Deviation C7 and the
    chunk-size limit 2^63 - 1 of [curl_cdev] rest on this function. *)

Require Import VST.floyd.proofauto.
Require Import CurlC.strnum.
From FvHttp Require Bytes CurlCore.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

(** A C byte as a byte of the model. *)
Definition cb (b : byte) : Init.Byte.byte :=
  match Stdlib.Strings.Byte.of_nat (Z.to_nat (Byte.unsigned b)) with
  | Some x => x | None => Init.Byte.x00 end.

Definition table : list Z :=
  [16; 1; 2; 3; 4; 5; 6; 7; 8; 9; 0; 0; 0; 0; 0; 0; 0; 10; 11; 12; 13; 14; 15;
   0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0;
   10; 11; 12; 13; 14; 15].

Definition res_code (r : CurlCore.numres) : Z :=
  match r with CurlCore.NumOk _ _ => 0 | CurlCore.NumOverflow => 7 | CurlCore.NumNoNum => 8 end.
Definition res_num (r : CurlCore.numres) : Z :=
  match r with CurlCore.NumOk n _ => Z.of_N n | _ => 0 end.
Definition res_used (r : CurlCore.numres) (len : Z) : Z :=
  match r with CurlCore.NumOk _ rest => len - Z.of_nat (length rest) | _ => 0 end.

Definition model (base max : Z) (s : list byte) : CurlCore.numres :=
  CurlCore.str_num_base (Z.to_N base) (Z.to_N max) (map cb s).

Definition str_num_base_spec :=
 DECLARE _str_num_base
  WITH gv : globals, sh : share, shp : share, shn : share,
       linep : val, str : val, s : list byte, nump : val, max : Z, base : Z
  PRE [ tptr (tptr tschar), tptr tlong, tlong, tint ]
    PROP (readable_share sh; writable_share shp; writable_share shn;
          base = 10 \/ base = 16; base <= max <= Int64.max_signed)
    PARAMS (linep; nump; Vlong (Int64.repr max); Vint (Int.repr base))
    GLOBALS (gv)
    SEP (data_at shp (tptr tschar) str linep; cstring sh s str; data_at_ shn tlong nump;
         data_at Ers (tarray tuchar 55) (map Vint (map Int.repr table)) (gv _curlx_hexasciitable))
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr (res_code (model base max s))))
    SEP (data_at shp (tptr tschar) (offset_val (res_used (model base max s) (Zlength s)) str) linep;
         cstring sh s str;
         data_at shn tlong (Vlong (Int64.repr (res_num (model base max s)))) nump;
         data_at Ers (tarray tuchar 55) (map Vint (map Int.repr table)) (gv _curlx_hexasciitable)).

(** ** Bytes: the C test [valid_digit] and the model's [digit_ok] *)

Definition mval (base : Z) : Z := if Z.eq_dec base 10 then 57 else 102.

Definition vd (base : Z) (b : byte) : bool :=
  (48 <=? Byte.signed b) && (Byte.signed b <=? mval base) && negb (Znth (Byte.signed b - 48) table =? 0).

(** [curlx_hexval]: the table entry, masked with 15, as an unsigned char. *)
Definition hv (b : byte) : Z :=
  Int.unsigned (Int.zero_ext 8 (Int.repr (Z.land (Znth (Byte.signed b - 48) table) 15))).

Definition byte_ok (base : Z) (b : byte) : bool :=
  Bool.eqb (vd base b) (CurlCore.digit_ok (Z.to_N base) (cb b)) &&
  (if vd base b then (hv b =? Z.of_N (CurlCore.hexval (cb b))) && (hv b <? base) &&
                     (0 <=? Byte.signed b - 48) && (Byte.signed b - 48 <? 55)
   else true).

Lemma all_bytes_ok base : base = 10 \/ base = 16 ->
  forallb (fun z => byte_ok base (Byte.repr z)) (map Z.of_nat (seq 0 256)) = true.
Proof. intros [-> | ->]; vm_compute; reflexivity. Qed.

Lemma byte_ok_all base b : base = 10 \/ base = 16 -> byte_ok base b = true.
Proof.
  intros Hb. pose proof (all_bytes_ok base Hb) as H. rewrite forallb_forall in H.
  assert (R : 0 <= Byte.unsigned b < 256) by (pose proof (Byte.unsigned_range b) as R; exact R).
  rewrite <- (Byte.repr_unsigned b). apply H. apply in_map_iff.
  exists (Z.to_nat (Byte.unsigned b)). split; [rewrite Z2Nat.id; [reflexivity|lia]|apply in_seq; lia].
Qed.

Lemma vd_digit base b : base = 10 \/ base = 16 -> vd base b = CurlCore.digit_ok (Z.to_N base) (cb b).
Proof.
  intros Hb. pose proof (byte_ok_all base b Hb) as H. unfold byte_ok in H.
  apply andb_prop in H as [H _]. apply Bool.eqb_prop in H. exact H.
Qed.

Lemma vd_facts base b : base = 10 \/ base = 16 -> vd base b = true ->
  hv b = Z.of_N (CurlCore.hexval (cb b)) /\ hv b < base /\ 0 <= Byte.signed b - 48 < 55.
Proof.
  intros Hb Hv. pose proof (byte_ok_all base b Hb) as H. unfold byte_ok in H. rewrite Hv in H.
  apply andb_prop in H as [_ H]. repeat rewrite andb_true_iff in H.
  destruct H as [[[H1 H2] H3] H4]. apply Z.eqb_eq in H1. apply Z.ltb_lt in H2.
  apply Z.leb_le in H3. apply Z.ltb_lt in H4. auto.
Qed.

Lemma vd_zero base : vd base Byte.zero = false.
Proof. reflexivity. Qed.

(** ** The model on the prefix read so far *)

Definition dvs (base : Z) (s : list byte) (i : Z) : Z :=
  Z.of_N (CurlCore.digits_value (Z.to_N base) (map cb (sublist 0 i s))).

Definition dstep (base : N) (acc : N) (b : Init.Byte.byte) : N := (acc * base + CurlCore.hexval b)%N.

Lemma digits_value_app base u v :
  CurlCore.digits_value base (u ++ v) = fold_left (dstep base) v (CurlCore.digits_value base u).
Proof. unfold CurlCore.digits_value. rewrite fold_left_app. reflexivity. Qed.

Lemma fold_dstep_ge base v : forall acc, (1 <= base)%N -> (acc <= fold_left (dstep base) v acc)%N.
Proof.
  induction v as [|b v IH]; intros acc Hb; simpl; [lia|].
  specialize (IH (dstep base acc b) Hb). unfold dstep in *. nia.
Qed.

Lemma dvs_zero base s : dvs base s 0 = 0.
Proof. reflexivity. Qed.

Lemma dvs_step base s i : base = 10 \/ base = 16 -> 0 <= i < Zlength s -> vd base (Znth i s) = true ->
  dvs base s (i + 1) = dvs base s i * base + hv (Znth i s).
Proof.
  intros Hb Hi Hv. unfold dvs.
  rewrite (sublist_split 0 i (i + 1) s) by lia. rewrite sublist_len_1 by lia.
  rewrite map_app, digits_value_app. simpl.
  destruct (vd_facts base _ Hb Hv) as (-> & _ & _). unfold dstep.
  rewrite N2Z.inj_add, N2Z.inj_mul, Z2N.id by lia. reflexivity.
Qed.

Lemma Forall_vd base u : base = 10 \/ base = 16 -> Forall (fun b => vd base b = true) u ->
  Forall (fun c => CurlCore.digit_ok (Z.to_N base) c = true) (map cb u).
Proof.
  intros Hb H. apply Forall_map. eapply Forall_impl; [|exact H]. intros b Hv. unfold Basics.compose. cbv beta in *. rewrite <- (vd_digit base b Hb). exact Hv.
Qed.

Lemma span_prefix (P : Init.Byte.byte -> bool) pre r :
  Forall (fun b => P b = true) pre ->
  Bytes.span P (pre ++ r) = let (a, b) := Bytes.span P r in (pre ++ a, b).
Proof.
  induction 1 as [|b pre Hb _ IH]; simpl; [destruct (Bytes.span P r); reflexivity|].
  rewrite Hb, IH. destruct (Bytes.span P r). reflexivity.
Qed.

Lemma split_at {A} {d : Inhabitant A} (s : list A) i : 0 <= i <= Zlength s ->
  s = sublist 0 i s ++ sublist i (Zlength s) s.
Proof. intros H. rewrite <- sublist_split by lia. rewrite sublist_same by lia. reflexivity. Qed.

(** The digits end at [i]: the model reads them all. *)
Lemma model_ok base max s i : base = 10 \/ base = 16 -> 0 < i <= Zlength s ->
  Forall (fun b => vd base b = true) (sublist 0 i s) ->
  vd base (Znth i (s ++ [Byte.zero])) = false -> dvs base s i <= max -> 0 <= max ->
  model base max s = CurlCore.NumOk (Z.to_N (dvs base s i)) (map cb (sublist i (Zlength s) s)).
Proof.
  intros Hb Hi Hf Hn Hle Hmax. unfold model, CurlCore.str_num_base.
  rewrite (split_at s i) at 1 by lia. rewrite map_app.
  rewrite Bytes.span_app.
  2:{ apply Forall_vd; auto. }
  2:{ destruct (sublist i (Zlength s) s) as [|c r] eqn:E; [exact I|]. simpl.
      rewrite <- vd_digit by auto.
      assert (Hlt : i < Zlength s).
      { pose proof (Zlength_sublist i (Zlength s) s) as L. rewrite E, Zlength_cons in L.
        pose proof (Zlength_nonneg r). lia. }
      assert (Ec : Znth i (s ++ [Byte.zero]) = c).
      { rewrite app_Znth1 by lia. replace c with (Znth 0 (c :: r)) by (rewrite Znth_0_cons; reflexivity). rewrite <- E.
        rewrite Znth_sublist by lia. try (f_equal; lia). }
      rewrite <- Ec. exact Hn. }
  destruct (map cb (sublist 0 i s)) eqn:E.
  { exfalso. apply (f_equal (@length _)) in E. rewrite length_map in E.
    assert (L : Zlength (sublist 0 i s) = i) by (rewrite Zlength_sublist; lia). rewrite Zlength_correct in L. cbn [length] in E. lia. }
  rewrite <- E. unfold dvs in Hle.
  replace (Z.to_N max <? CurlCore.digits_value (Z.to_N base) (map cb (sublist 0 i s)))%N with false
    by (symmetry; apply N.ltb_ge; lia).
  unfold dvs. rewrite N2Z.id. reflexivity.
Qed.

Lemma model_nonum base max s : base = 10 \/ base = 16 ->
  vd base (Znth 0 (s ++ [Byte.zero])) = false -> model base max s = CurlCore.NumNoNum.
Proof.
  intros Hb Hn. unfold model, CurlCore.str_num_base.
  destruct s as [|c r]; [reflexivity|]. simpl. rewrite <- vd_digit by auto.
  change ((c :: r) ++ [Byte.zero]) with (c :: (r ++ [Byte.zero])) in Hn. rewrite Znth_0_cons in Hn. rewrite Hn. reflexivity.
Qed.

Lemma model_ovf base max s i : base = 10 \/ base = 16 -> 0 <= i -> i + 1 <= Zlength s ->
  Forall (fun b => vd base b = true) (sublist 0 (i + 1) s) -> max < dvs base s (i + 1) -> 0 <= max ->
  model base max s = CurlCore.NumOverflow.
Proof.
  intros Hb Hi Hl Hf Hgt Hmax. unfold model, CurlCore.str_num_base.
  rewrite (split_at s (i + 1)) at 1 by lia. rewrite map_app.
  rewrite span_prefix by (apply Forall_vd; auto).
  destruct (Bytes.span _ (map cb (sublist (i + 1) (Zlength s) s))) as [a b].
  destruct (map cb (sublist 0 (i + 1) s) ++ a) eqn:E.
  { exfalso. apply app_eq_nil in E as [E _]. apply (f_equal (@length _)) in E. rewrite length_map in E.
    assert (L : Zlength (sublist 0 (i + 1) s) = i + 1) by (rewrite Zlength_sublist; lia). rewrite Zlength_correct in L. cbn [length] in E. lia. }
  rewrite <- E. rewrite digits_value_app.
  pose proof (fold_dstep_ge (Z.to_N base) a (CurlCore.digits_value (Z.to_N base) (map cb (sublist 0 (i + 1) s)))) as G.
  unfold dvs in Hgt.
  replace (Z.to_N max <? _)%N with true. reflexivity.
  symmetry. apply N.ltb_lt.
  assert (B1 : (1 <= Z.to_N base)%N) by (destruct Hb as [-> | ->]; vm_compute; discriminate).
  specialize (G B1). apply N2Z.inj_lt. rewrite Z2N.id by lia. apply N2Z.inj_le in G. lia.
Qed.

Lemma vd_lt base s i : 0 <= i <= Zlength s -> vd base (Znth i (s ++ [Byte.zero])) = true -> i < Zlength s.
Proof.
  intros Hi Hv. destruct (Z.eq_dec i (Zlength s)) as [->|]; [|lia].
  rewrite app_Znth2 in Hv by lia. rewrite Z.sub_diag, Znth_0_cons in Hv. discriminate.
Qed.

Lemma Forall_sublist_snoc base s i : 0 <= i < Zlength s ->
  Forall (fun b => vd base b = true) (sublist 0 i s) -> vd base (Znth i s) = true ->
  Forall (fun b => vd base b = true) (sublist 0 (i + 1) s).
Proof.
  intros Hi Hf Hv. rewrite (sublist_split 0 i (i + 1)) by lia. rewrite sublist_len_1 by lia.
  apply Forall_app. auto.
Qed.

Lemma vd_bounds base b : vd base b = true -> 48 <= Byte.signed b <= mval base.
Proof. unfold vd. intros H. repeat rewrite andb_true_iff in H. destruct H as [[H1 H2] _]. lia. Qed.

Lemma mval_le base : base = 10 \/ base = 16 -> mval base <= 102.
Proof. intros [-> | ->]; unfold mval; simpl; lia. Qed.

Lemma byte_signed_range b : -128 <= Byte.signed b <= 127.
Proof. pose proof (Byte.signed_range b) as R. exact R. Qed.

Lemma t2_then z m : 48 <= z -> -128 <= z <= 127 -> 0 <= m <= 102 ->
  Vint (Int.repr (Z.b2z ((48 <=? z) && (z <=? m)))) = bool2val (negb (Int.lt (Int.repr m) (Int.repr z))).
Proof.
  intros H1 H2 H3. unfold Int.lt. rewrite !Int.signed_repr by rep_lia.
  destruct (zlt m z); [replace (z <=? m) with false by lia | replace (z <=? m) with true by lia];
  replace (48 <=? z) with true by lia; reflexivity.
Qed.

Lemma t2_else z m : z < 48 -> Vint (Int.repr (Z.b2z ((48 <=? z) && (z <=? m)))) = Vint (Int.repr 0).
Proof. intros H. replace (48 <=? z) with false by lia. reflexivity. Qed.

Lemma table_range j : 0 <= Znth j table <= 16.
Proof.
  destruct (zlt j 0); [rewrite Znth_underflow by lia; compute; split; congruence|].
  assert (Lt : Zlength table = 55) by reflexivity.
  destruct (zlt j 55); [|rewrite Znth_overflow by lia; compute; split; congruence].
  assert (F : Forall (fun z => 0 <= z <= 16) table) by (repeat constructor; lia).
  rewrite Forall_Znth in F. apply F. lia.
Qed.

Lemma t3_then base b : ((48 <=? Byte.signed b) && (Byte.signed b <=? mval base))%bool = true ->
  Vint (if Int.eq (Int.repr (Znth (Byte.signed b - 48) table)) Int.zero then Int.zero else Int.one) =
  Vint (Int.repr (Z.b2z (vd base b))).
Proof.
  intros H. unfold vd. rewrite H. simpl. pose proof (table_range (Byte.signed b - 48)) as R.
  destruct (Znth (Byte.signed b - 48) table =? 0) eqn:E.
  - apply Z.eqb_eq in E. rewrite E. reflexivity.
  - apply Z.eqb_neq in E. rewrite Int.eq_false; [reflexivity|].
    intros C. apply (f_equal Int.unsigned) in C. rewrite Int.unsigned_repr in C by rep_lia. apply E. exact C.
Qed.

Lemma divs_nonneg a b : 0 <= a <= Int64.max_signed -> 0 < b <= Int64.max_signed ->
  Int64.divs (Int64.repr a) (Int64.repr b) = Int64.repr (a / b).
Proof.
  intros Ha Hb. unfold Int64.divs. rewrite !Int64.signed_repr by rep_lia.
  rewrite Z.quot_div_nonneg by lia. reflexivity.
Qed.

Lemma base_ok_tc base max : base = 10 \/ base = 16 ->
  Int.repr base <> Int.zero /\ ~ (Int64.repr max = Int64.repr Int64.min_signed /\ Int.repr base = Int.mone).
Proof.
  intros Hb. split.
  - intros C. apply (f_equal Int.unsigned) in C. destruct Hb as [-> | ->]; vm_compute in C; discriminate.
  - intros [_ C]. apply (f_equal Int.unsigned) in C. destruct Hb as [-> | ->]; vm_compute in C; discriminate.
Qed.

Lemma step_le d max base h : 0 < base -> 0 <= h < base -> d <= (max - (base - 1)) / base -> d * base + h <= max.
Proof. intros Hb Hh Hd. pose proof (Z.mul_div_le (max - (base - 1)) base Hb). nia. Qed.

Lemma lt64_false a b : Int64.min_signed <= a <= Int64.max_signed -> Int64.min_signed <= b <= Int64.max_signed ->
  Int64.lt (Int64.repr a) (Int64.repr b) = false -> b <= a.
Proof. intros Ha Hb H. unfold Int64.lt in H. rewrite !Int64.signed_repr in H by lia. destruct (zlt a b); [discriminate|lia]. Qed.

Lemma lt64_true a b : Int64.min_signed <= a <= Int64.max_signed -> Int64.min_signed <= b <= Int64.max_signed ->
  Int64.lt (Int64.repr a) (Int64.repr b) = true -> a < b.
Proof. intros Ha Hb H. unfold Int64.lt in H. rewrite !Int64.signed_repr in H by lia. destruct (zlt a b); [lia|discriminate]. Qed.

Lemma cut_range max base : 0 < base <= max -> 0 <= (max - (base - 1)) / base <= max.
Proof.
  intros H. split; [apply Z.div_pos; lia|]. apply Z.div_le_upper_bound; [lia|]. nia.
Qed.

Lemma n_hv b : Int.zero_ext 8 (Int.and (Int.repr (Znth (Byte.signed b - 48) table)) (Int.repr 15)) = Int.repr (hv b).
Proof.
  unfold hv. rewrite Int.repr_unsigned. f_equal. unfold Int.and.
  pose proof (table_range (Byte.signed b - 48)). rewrite !Int.unsigned_repr by rep_lia. reflexivity.
Qed.

Lemma ovf_gt d max base h : 0 < base -> (max - h) / base < d -> max < d * base + h.
Proof. intros Hb Hd. pose proof (Z.mul_succ_div_gt (max - h) base Hb). nia. Qed.

Lemma ovf_le d max base h : 0 < base -> d <= (max - h) / base -> d * base + h <= max.
Proof. intros Hb Hd. pose proof (Z.mul_div_le (max - h) base Hb). nia. Qed.

Lemma sub64 a b : Int64.sub (Int64.repr a) (Int64.repr b) = Int64.repr (a - b).
Proof.
  apply Int64.eqm_samerepr. unfold Int64.sub. apply Int64.eqm_sub; apply Int64.eqm_sym; apply Int64.eqm_unsigned_repr.
Qed.

Lemma div_tc base x : base = 10 \/ base = 16 ->
  Int.repr base <> Int.zero /\ ~ (Int64.repr x = Int64.repr Int64.min_signed /\ Int.repr base = Int.mone).
Proof.
  intros Hb. assert (Hr : 0 <= base <= 16) by (destruct Hb; lia). split.
  - intro E. apply (f_equal Int.unsigned) in E. rewrite Int.unsigned_repr in E by rep_lia.
    rewrite Int.unsigned_zero in E. lia.
  - intros [_ E]. apply (f_equal Int.signed) in E. rewrite Int.signed_repr in E by rep_lia.
    rewrite Int.signed_mone in E. lia.
Qed.

(** ** Specifications of the wrappers and helpers *)

Definition OFF_T_MAX : Z := Z.of_N CurlCore.OFF_T_MAX.

Definition str_number_spec :=
 DECLARE _curlx_str_number
  WITH gv : globals, sh : share, shp : share, shn : share,
       linep : val, str : val, s : list byte, nump : val, max : Z
  PRE [ tptr (tptr tschar), tptr tlong, tlong ]
    PROP (readable_share sh; writable_share shp; writable_share shn; 10 <= max <= Int64.max_signed)
    PARAMS (linep; nump; Vlong (Int64.repr max))
    GLOBALS (gv)
    SEP (data_at shp (tptr tschar) str linep; cstring sh s str; data_at_ shn tlong nump;
         data_at Ers (tarray tuchar 55) (map Vint (map Int.repr table)) (gv _curlx_hexasciitable))
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr (res_code (model 10 max s))))
    SEP (data_at shp (tptr tschar) (offset_val (res_used (model 10 max s) (Zlength s)) str) linep;
         cstring sh s str;
         data_at shn tlong (Vlong (Int64.repr (res_num (model 10 max s)))) nump;
         data_at Ers (tarray tuchar 55) (map Vint (map Int.repr table)) (gv _curlx_hexasciitable)).

Definition str_hex_spec :=
 DECLARE _curlx_str_hex
  WITH gv : globals, sh : share, shp : share, shn : share,
       linep : val, str : val, s : list byte, nump : val, max : Z
  PRE [ tptr (tptr tschar), tptr tlong, tlong ]
    PROP (readable_share sh; writable_share shp; writable_share shn; 16 <= max <= Int64.max_signed)
    PARAMS (linep; nump; Vlong (Int64.repr max))
    GLOBALS (gv)
    SEP (data_at shp (tptr tschar) str linep; cstring sh s str; data_at_ shn tlong nump;
         data_at Ers (tarray tuchar 55) (map Vint (map Int.repr table)) (gv _curlx_hexasciitable))
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr (res_code (model 16 max s))))
    SEP (data_at shp (tptr tschar) (offset_val (res_used (model 16 max s) (Zlength s)) str) linep;
         cstring sh s str;
         data_at shn tlong (Vlong (Int64.repr (res_num (model 16 max s)))) nump;
         data_at Ers (tarray tuchar 55) (map Vint (map Int.repr table)) (gv _curlx_hexasciitable)).

(** [ISBLANK] on a C [char], and the blanks at the start of a string. *)
Definition isb (b : byte) : bool := (Byte.signed b =? 32) || (Byte.signed b =? 9).

Fixpoint dropb (s : list byte) : list byte :=
  match s with b :: s' => if isb b then dropb s' else s | [] => [] end.

Definition nblank (s : list byte) : Z := Zlength s - Zlength (dropb s).

Definition str_passblanks_spec :=
 DECLARE _curlx_str_passblanks
  WITH sh : share, shp : share, linep : val, str : val, s : list byte
  PRE [ tptr (tptr tschar) ]
    PROP (readable_share sh; writable_share shp)
    PARAMS (linep)
    SEP (data_at shp (tptr tschar) str linep; cstring sh s str)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at shp (tptr tschar) (offset_val (nblank s) str) linep; cstring sh s str).

(** [curlx_str_numblanks] computes [CurlCore.str_numblanks]: the code,
    the number, and the pointer, which on success stands after the digits
    and on an error after the blanks. *)
Definition nb_used (s : list byte) : Z :=
  nblank s + res_used (CurlCore.str_numblanks (map cb s)) (Zlength s - nblank s).

Definition str_numblanks_spec :=
 DECLARE _curlx_str_numblanks
  WITH gv : globals, sh : share, shp : share, shn : share,
       linep : val, str : val, s : list byte, nump : val
  PRE [ tptr (tptr tschar), tptr tlong ]
    PROP (readable_share sh; writable_share shp; writable_share shn)
    PARAMS (linep; nump)
    GLOBALS (gv)
    SEP (data_at shp (tptr tschar) str linep; cstring sh s str; data_at_ shn tlong nump;
         data_at Ers (tarray tuchar 55) (map Vint (map Int.repr table)) (gv _curlx_hexasciitable))
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr (res_code (CurlCore.str_numblanks (map cb s)))))
    SEP (data_at shp (tptr tschar) (offset_val (nb_used s) str) linep;
         cstring sh s str;
         data_at shn tlong (Vlong (Int64.repr (res_num (CurlCore.str_numblanks (map cb s))))) nump;
         data_at Ers (tarray tuchar 55) (map Vint (map Int.repr table)) (gv _curlx_hexasciitable)).

(** ** Blanks *)

Lemma all_blank_ok : forallb (fun z => Bool.eqb (isb (Byte.repr z)) (CurlCore.isblank (cb (Byte.repr z))))
  (map Z.of_nat (seq 0 256)) = true.
Proof. vm_compute; reflexivity. Qed.

Lemma isb_cb b : isb b = CurlCore.isblank (cb b).
Proof.
  pose proof all_blank_ok as H. rewrite forallb_forall in H.
  assert (R : 0 <= Byte.unsigned b < 256) by (pose proof (Byte.unsigned_range b) as R; exact R).
  rewrite <- (Byte.repr_unsigned b). apply Bool.eqb_prop. apply H. apply in_map_iff.
  exists (Z.to_nat (Byte.unsigned b)). split; [rewrite Z2Nat.id; [reflexivity|lia]|apply in_seq; lia].
Qed.

Lemma dropb_cb s : map cb (dropb s) = CurlCore.drop_blanks (map cb s).
Proof. induction s as [|b s IH]; simpl; [reflexivity|]. rewrite <- isb_cb. destruct (isb b); auto. Qed.

Lemma dropb_split s : exists pre, s = pre ++ dropb s /\ Forall (fun b => isb b = true) pre /\
  (forall b s', dropb s = b :: s' -> isb b = false).
Proof.
  induction s as [|b s IH]; simpl.
  - exists []. split; [reflexivity|split; [constructor|discriminate]].
  - destruct IH as (pre & E & F & H). destruct (isb b) eqn:Eb.
    + exists (b :: pre). split; [simpl; f_equal; exact E|split; [constructor; auto|exact H]].
    + exists []. split; [reflexivity|split; [constructor|intros b' s' Hc; inversion Hc; subst; exact Eb]].
Qed.

Lemma nblank_facts s : exists pre, s = pre ++ dropb s /\ nblank s = Zlength pre /\
  Forall (fun b => isb b = true) pre /\ (forall b s', dropb s = b :: s' -> isb b = false).
Proof.
  destruct (dropb_split s) as (pre & E & F & H). exists pre. split; [exact E|].
  split; [|auto]. unfold nblank. rewrite E at 1. rewrite Zlength_app. lia.
Qed.

Lemma nblank_range s : 0 <= nblank s <= Zlength s.
Proof.
  destruct (nblank_facts s) as (pre & E & Hn & _). rewrite Hn. rewrite E at 1.
  rewrite Zlength_app. pose proof (Zlength_nonneg pre). pose proof (Zlength_nonneg (dropb s)). lia.
Qed.

Lemma nblank_sublist s : sublist (nblank s) (Zlength s) s = dropb s.
Proof.
  destruct (nblank_facts s) as (pre & E & Hn & _). rewrite Hn. rewrite E at 1 2.
  rewrite Zlength_app, sublist_app2 by (pose proof (Zlength_nonneg (dropb s)); pose proof (Zlength_nonneg pre); lia). rewrite Z.sub_diag.
  replace (Zlength pre + Zlength (dropb s) - Zlength pre) with (Zlength (dropb s)) by lia.
  apply sublist_same; lia.
Qed.

Lemma nblank_before s i : 0 <= i < nblank s -> isb (Znth i (s ++ [Byte.zero])) = true.
Proof.
  intros Hi. destruct (nblank_facts s) as (pre & E & Hn & F & _). rewrite Hn in Hi.
  rewrite E. rewrite <- app_assoc, app_Znth1 by lia. apply Forall_Znth; auto.
Qed.

Lemma nblank_at s : isb (Znth (nblank s) (s ++ [Byte.zero])) = false.
Proof.
  destruct (nblank_facts s) as (pre & E & Hn & _ & H). rewrite Hn. rewrite E at 1.
  rewrite <- app_assoc, app_Znth2 by lia. rewrite Z.sub_diag.
  destruct (dropb s) as [|b s'] eqn:D; [reflexivity|]. rewrite <- app_comm_cons, Znth_0_cons. eapply H; eauto.
Qed.

(** [curlx_str_single] and [curlx_str_newline]: look at the first byte. *)
Definition c0 (s : list byte) : Z := Byte.signed (Znth 0 (s ++ [Byte.zero])).
Definition isnl (z : Z) : bool := (z =? 10) || (z =? 13).

Definition str_single_spec :=
 DECLARE _curlx_str_single
  WITH sh : share, shp : share, linep : val, str : val, s : list byte, c : Z
  PRE [ tptr (tptr tschar), tschar ]
    PROP (readable_share sh; writable_share shp; Byte.min_signed <= c <= Byte.max_signed)
    PARAMS (linep; Vint (Int.repr c))
    SEP (data_at shp (tptr tschar) str linep; cstring sh s str)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr (if c0 s =? c then 0 else 5)))
    SEP (data_at shp (tptr tschar) (offset_val (if c0 s =? c then 1 else 0) str) linep; cstring sh s str).

Definition str_newline_spec :=
 DECLARE _curlx_str_newline
  WITH sh : share, shp : share, linep : val, str : val, s : list byte
  PRE [ tptr (tptr tschar) ]
    PROP (readable_share sh; writable_share shp)
    PARAMS (linep)
    SEP (data_at shp (tptr tschar) str linep; cstring sh s str)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr (if isnl (c0 s) then 0 else 6)))
    SEP (data_at shp (tptr tschar) (offset_val (if isnl (c0 s) then 1 else 0) str) linep; cstring sh s str).

Definition Gprog : funspecs := [str_num_base_spec; str_number_spec; str_hex_spec;
  str_passblanks_spec; str_numblanks_spec; str_single_spec; str_newline_spec].

(** [DEBUGASSERT(x)] is [do { } while(0)] in a release build. *)
Ltac skip_assert :=
  match goal with |- semax _ ?P (Ssequence (Sloop Sskip Sbreak) _) _ =>
    forward_loop P break: P
  end.

Lemma body_str_num_base : semax_body Vprog Gprog f_str_num_base str_num_base_spec.
Proof.
  start_function.
  assert (Hb := H). destruct H0 as [Hbm Hmax].
  forward.
  forward_if (temp _t'1 (Vint (Int.repr (mval base)))).
  { forward. subst base. entailer!!. }
  { forward_if (temp _t'1 (Vint (Int.repr (mval base)))).
    - forward. forward. entailer!!.
    - destruct Hb; subst base; contradiction. }
  forward.
  do 3 (skip_assert; [entailer!! | forward; apply ENTAIL_refl | ]).
  forward. forward.
  unfold cstring. Intros.
  set (n := Zlength s + 1).
  assert_PROP (field_compatible (tarray tschar n) [] str) as FC by entailer!.
  pose proof (Zlength_nonneg s) as Ls.
  apply semax_pre with
    (PROP () LOCAL (temp _p (field_address (tarray tschar n) (SUB 0) str);
       temp _m (Vint (Int.repr (mval base))); temp _num (Vlong (Int64.repr 0)); gvars gv;
       temp _linep linep; temp _nump nump; temp _max (Vlong (Int64.repr max));
       temp _base (Vint (Int.repr base)))
     SEP (data_at shp (tptr tschar) str linep;
          data_at sh (tarray tschar n) (map Vbyte (s ++ [Byte.zero])) str;
          data_at shn tlong (Vlong (Int64.repr 0)) nump;
          data_at Ers (tarray tuchar 55) (map Vint (map Int.repr table)) (gv _curlx_hexasciitable))).
  { entailer!!. rewrite arr_field_address by (auto; lia). simpl. normalize. }
  set (c := Znth 0 (s ++ [Byte.zero])).
  forward.
  forward_if (temp _t'2 (Vint (Int.repr (Z.b2z ((48 <=? Byte.signed c) && (Byte.signed c <=? mval base)))))).
  { forward. forward. entailer!!. unfold c. apply t2_then; [lia|apply byte_signed_range|pose proof (mval_le base Hb); unfold mval in *; destruct (Z.eq_dec base 10); lia]. }
  { forward. entailer!!. unfold c. apply t2_else. lia. }
  forward_if (temp _t'3 (Vint (Int.repr (Z.b2z (vd base c))))).
  { forward.
    assert (Ri : 0 <= Byte.signed c - 48 < 55).
    { apply andb_true_iff in H1 as [Ha Hb']. pose proof (mval_le base Hb). lia. }
    forward.
    { entailer!!. pose proof (table_range (Byte.signed (Znth 0 (s ++ [Byte.zero])) - 48)).
      change Byte.max_unsigned with 255. rewrite Int.unsigned_repr by rep_lia. lia. }
    forward. entailer!!. unfold c in *. first [apply t3_then | symmetry; apply t3_then]; exact H1. }
  { forward. entailer!!. unfold vd. rewrite H1. reflexivity. }
  forward_if.
  { forward.
    assert (Hv : vd base c = false).
    { destruct (vd base c); [|reflexivity]. exfalso. apply Int.one_not_zero. exact H1. }
    rewrite (model_nonum base max s Hb Hv). simpl res_code; simpl res_used; simpl res_num.
    assert_PROP (isptr str) by entailer!.
    rewrite isptr_offset_val_zero by auto.
    unfold cstring. entailer!!. }
  assert (Hv0 : vd base c = true).
  { destruct (vd base c); [reflexivity|]. contradiction. }
  forward_if (EX i : Z,
    PROP (0 < i <= Zlength s; Forall (fun b => vd base b = true) (sublist 0 i s);
          0 <= dvs base s i <= max; vd base (Znth i (s ++ [Byte.zero])) = false)
    LOCAL (temp _p (offset_val i str);
           temp _num (Vlong (Int64.repr (dvs base s i))); gvars gv;
           temp _linep linep; temp _nump nump)
    SEP (data_at shp (tptr tschar) str linep; data_at sh (tarray tschar n) (map Vbyte (s ++ [Byte.zero])) str;
         data_at shn tlong (Vlong (Int64.repr 0)) nump; data_at Ers (tarray tuchar 55) (map Vint (map Int.repr table)) (gv _curlx_hexasciitable))).
  { exfalso. rewrite !Int64.signed_repr in H2 by rep_lia. lia. }
  { forward.
    { entailer!!. apply base_ok_tc; auto. }
    forward_loop (EX i : Z,
      PROP (0 <= i <= Zlength s; Forall (fun b => vd base b = true) (sublist 0 i s);
            0 <= dvs base s i <= max)
      LOCAL (temp _p (offset_val i str);
             temp _num (Vlong (Int64.repr (dvs base s i)));
             temp _cutoff (Vlong (Int64.repr ((max - (base - 1)) / base)));
             temp _m (Vint (Int.repr (mval base))); gvars gv;
             temp _linep linep; temp _nump nump;
             temp _max (Vlong (Int64.repr max)); temp _base (Vint (Int.repr base)))
      SEP (data_at shp (tptr tschar) str linep; data_at sh (tarray tschar n) (map Vbyte (s ++ [Byte.zero])) str;
           data_at shn tlong (Vlong (Int64.repr 0)) nump; data_at Ers (tarray tuchar 55) (map Vint (map Int.repr table)) (gv _curlx_hexasciitable)))
    break: (EX i : Z,
      PROP (0 < i <= Zlength s; Forall (fun b => vd base b = true) (sublist 0 i s);
            0 <= dvs base s i <= max; vd base (Znth i (s ++ [Byte.zero])) = false)
      LOCAL (temp _p (offset_val i str);
             temp _num (Vlong (Int64.repr (dvs base s i))); gvars gv;
             temp _linep linep; temp _nump nump)
      SEP (data_at shp (tptr tschar) str linep; data_at sh (tarray tschar n) (map Vbyte (s ++ [Byte.zero])) str;
           data_at shn tlong (Vlong (Int64.repr 0)) nump; data_at Ers (tarray tuchar 55) (map Vint (map Int.repr table)) (gv _curlx_hexasciitable))).
    { Exists 0. entailer!!. split; [unfold dvs; simpl; lia|split].
      - rewrite arr_field_address by (auto; lia). simpl. rewrite isptr_offset_val_zero; auto.
      - rewrite divs_nonneg by (destruct Hb as [-> | ->]; rep_lia). reflexivity. }
    { Intros i. set (c' := Znth i (s ++ [Byte.zero])).
      assert (Efa : offset_val i str = field_address (tarray tschar n) (SUB i) str)
        by (rewrite arr_field_address by (auto; lia); simpl; f_equal; lia).
      forward.
      forward_if (temp _t'7 (Vint (Int.repr (Z.b2z ((48 <=? Byte.signed c') && (Byte.signed c' <=? mval base)))))).
      { forward. forward. entailer!!. unfold c'. apply t2_then; [lia|apply byte_signed_range|pose proof (mval_le base Hb); unfold mval in *; destruct (Z.eq_dec base 10); lia]. }
      { forward. entailer!!. unfold c'. apply t2_else. lia. }
      forward_if (temp _t'8 (Vint (Int.repr (Z.b2z (vd base c'))))).
      { forward.
        assert (Ri : 0 <= Byte.signed c' - 48 < 55).
        { match goal with Hx : ((48 <=? _) && _)%bool = true |- _ => pose proof Hx as Hx' end.
          apply andb_true_iff in Hx' as [Ha Hb']. pose proof (mval_le base Hb). lia. }
        forward.
        { entailer!!. pose proof (table_range (Byte.signed (Znth i (s ++ [Byte.zero])) - 48)).
          change Byte.max_unsigned with 255. rewrite Int.unsigned_repr by rep_lia. lia. }
        forward. entailer!!. unfold c' in *. first [apply t3_then | symmetry; apply t3_then]; assumption. }
      { forward. entailer!!. unfold vd.
        match goal with Hx : ((48 <=? _) && _)%bool = false |- _ => rewrite Hx end. reflexivity. }
      forward_if (PROP (vd base c' = true)
        LOCAL (temp _p (offset_val i str);
               temp _num (Vlong (Int64.repr (dvs base s i)));
               temp _cutoff (Vlong (Int64.repr ((max - (base - 1)) / base)));
               temp _m (Vint (Int.repr (mval base))); gvars gv;
               temp _linep linep; temp _nump nump;
               temp _max (Vlong (Int64.repr max)); temp _base (Vint (Int.repr base)))
        SEP (data_at shp (tptr tschar) str linep; data_at sh (tarray tschar n) (map Vbyte (s ++ [Byte.zero])) str;
             data_at shn tlong (Vlong (Int64.repr 0)) nump;
             data_at Ers (tarray tuchar 55) (map Vint (map Int.repr table)) (gv _curlx_hexasciitable))).
      { forward. entailer!!. }
      { forward.
        assert (Hv : vd base c' = false).
        { unfold c' in *. destruct (vd base (Znth i (s ++ [Byte.zero]))) eqn:E; [|reflexivity]. discriminate. }
        assert (Hi0 : i <> 0) by (intros ->; unfold c, c' in *; congruence).
        Exists i. entailer!!. }
      Intros. rename H6 into Hvi.
      assert (Hlt : i < Zlength s) by (apply (vd_lt base s i); auto).
      assert (Ec : c' = Znth i s) by (unfold c'; rewrite app_Znth1 by lia; reflexivity).
      rewrite Ec in Hvi.
      destruct (vd_facts base _ Hb Hvi) as (Hhv & Hhb & Hri).
      pose proof (dvs_step base s i Hb ltac:(lia) Hvi) as Hstep.
      assert (Hhr : 0 <= hv (Znth i s)) by (unfold hv; apply Int.unsigned_range).
      forward_if (EX j : Z,
        PROP (0 <= j <= Zlength s; Forall (fun b => vd base b = true) (sublist 0 j s);
              0 <= dvs base s j <= max)
        LOCAL (temp _p (offset_val j str);
               temp _num (Vlong (Int64.repr (dvs base s j)));
               temp _cutoff (Vlong (Int64.repr ((max - (base - 1)) / base)));
               temp _m (Vint (Int.repr (mval base))); gvars gv;
               temp _linep linep; temp _nump nump;
               temp _max (Vlong (Int64.repr max)); temp _base (Vint (Int.repr base)))
        SEP (data_at shp (tptr tschar) str linep; data_at sh (tarray tschar n) (map Vbyte (s ++ [Byte.zero])) str;
             data_at shn tlong (Vlong (Int64.repr 0)) nump;
             data_at Ers (tarray tuchar 55) (map Vint (map Int.repr table)) (gv _curlx_hexasciitable))).
      { match goal with Hx : Int64.lt _ _ = false |- _ => rename Hx into Hc end.
        pose proof (cut_range max base ltac:(destruct Hb as [-> | ->]; lia)) as Hcr.
        apply (lt64_false ((max - (base - 1)) / base)) in Hc; [|rep_lia|rep_lia].
        assert (Hsl : dvs base s i * base + hv (Znth i s) <= max) by (apply step_le; [lia|split; assumption|exact Hc]).
        forward. forward.
        assert (Ec2 : Znth i (s ++ [Byte.zero]) = Znth i s) by (rewrite app_Znth1 by lia; reflexivity).
        forward. rewrite Ec2.
        forward.
        { entailer!!. pose proof (table_range (Byte.signed (Znth i s) - 48)).
          change Byte.max_unsigned with 255. rewrite Int.unsigned_repr by rep_lia. lia. }
        forward.
        { entailer!!. fold (hv (Znth i s)). pose proof (Z.mul_nonneg_nonneg (dvs base s i) base ltac:(lia) ltac:(lia)). rep_lia. }
        Exists (i + 1). entailer!!. fold (hv (Znth i s)). rewrite <- Hstep.
        split; [apply Forall_sublist_snoc; auto; lia|]. reflexivity. }
      { match goal with Hx : Int64.lt _ _ = true |- _ => rename Hx into Hc end.
        pose proof (cut_range max base ltac:(destruct Hb as [-> | ->]; lia)) as Hcr.
        apply (lt64_true ((max - (base - 1)) / base)) in Hc; [|rep_lia|rep_lia].
        forward. forward.
        assert (Ec2 : Znth i (s ++ [Byte.zero]) = Znth i s) by (rewrite app_Znth1 by lia; reflexivity).
        forward. rewrite Ec2.
        forward.
        { entailer!!. pose proof (table_range (Byte.signed (Znth i s) - 48)).
          change Byte.max_unsigned with 255. rewrite Int.unsigned_repr by rep_lia. lia. }
        forward. rewrite n_hv.
        assert (Hdr : 0 <= (max - hv (Znth i s)) / base <= max)
          by (split; [apply Z.div_pos|apply Z.div_le_upper_bound]; destruct Hb as [-> | ->]; nia).
        forward_if.
        { entailer!!. apply div_tc; auto. }
        { rewrite sub64, divs_nonneg, !Int64.signed_repr in H6 by (destruct Hb as [-> | ->]; rep_lia).
          pose proof (ovf_gt (dvs base s i) max base (hv (Znth i s)) ltac:(destruct Hb; lia) H6) as Hg. rewrite <- Hstep in Hg.
          assert (Hm : model base max s = CurlCore.NumOverflow)
            by (apply (model_ovf base max s i); auto; try lia; apply Forall_sublist_snoc; auto; lia).
          forward. rewrite Hm. unfold res_code, res_used, res_num, cstring. entailer!!. apply derives_refl. }
        rewrite sub64, divs_nonneg, !Int64.signed_repr in H6 by (destruct Hb as [-> | ->]; rep_lia).
        assert (Hsl : dvs base s i * base + hv (Znth i s) <= max)
          by (apply ovf_le; [destruct Hb; lia|lia]).
        forward.
        Exists (i + 1). entailer!!. rewrite <- Hstep.
        split; [apply Forall_sublist_snoc; auto; lia|]. reflexivity. }
      }
  }
  Intros i. rename H2 into Hi, H3 into Hf, H4 into Hd, H5 into Hnv.
  assert (Hm : model base max s = CurlCore.NumOk (Z.to_N (dvs base s i)) (map cb (sublist i (Zlength s) s)))
    by (apply model_ok; auto; lia).
  forward. forward. forward.
  rewrite Hm. unfold res_code, res_used, res_num, cstring.
  rewrite Z2N.id by lia. rewrite length_map, <- ZtoNat_Zlength, Zlength_sublist by lia.
  rewrite Z2Nat.id by lia. replace (Zlength s - (Zlength s - i)) with i by lia.
  entailer!!.
Qed.

(** Only the axioms VST itself uses (classical logic, extensionality). *)
Print Assumptions body_str_num_base.
