(** * Lemmas about the header lists of [HdrDefs] *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import LibcGeneral LibcAdaptStr SpecStrn StrnLemmas HdrModel HdrDefs ngx_http_header_handlers.
Local Open Scope logic.

Lemma cells_app c ps1 ps2 : cells c (ps1 ++ ps2) = seg c ps1 * cells (endc c ps1) ps2.
Proof.
  revert c. induction ps1 as [|p ps1 IH]; intro c; simpl.
  - rewrite emp_sepcon. auto.
  - rewrite IH, sepcon_assoc. auto.
Qed.

Lemma seg_snoc c ps p : seg c (ps ++ [p]) = seg c ps * data_at Tsh (tptr telt) p (endc c ps).
Proof.
  revert c. induction ps as [|p' ps IH]; intro c; simpl.
  - rewrite emp_sepcon, sepcon_emp. auto.
  - rewrite IH, sepcon_assoc. auto.
Qed.

Lemma endc_snoc c ps p : endc c (ps ++ [p]) = nx p.
Proof. revert c. induction ps as [|p' ps IH]; intro c; simpl; auto. Qed.

Lemma hashes_valid es p : In p (map fst es) -> hashes es |-- valid_pointer p.
Proof.
  induction es as [|[a v] es IH]; simpl; intros H; [contradiction|].
  unfold hashes in *. simpl.
  destruct H as [<- | H].
  - apply sepcon_valid_pointer1. apply field_at_valid_ptr0;
      [apply top_share_nonidentity | simpl; lia | reflexivity].
  - apply sepcon_valid_pointer2. apply IH; auto.
Qed.

Lemma hashes_tc_test es p : In p (map fst es) ->
  hashes es |-- denote_tc_test_eq p (Vlong Int64.zero).
Proof.
  intros H. apply denote_tc_test_eq_split.
  - apply hashes_valid, H.
  - apply valid_pointer_zero64; auto.
Qed.

Lemma nx_field sh v p : data_at sh (tptr telt) v (nx p) = field_at sh telt (DOT _next) v p.
Proof. unfold nx. rewrite field_at_data_at. reflexivity. Qed.

Lemma nx_field_ sh p : data_at_ sh (tptr telt) (nx p) = field_at_ sh telt (DOT _next) p.
Proof. unfold data_at_, field_at_. rewrite <- nx_field. reflexivity. Qed.

Lemma hash_valid sh v p : readable_share sh -> field_at sh telt (DOT _hash) v p |-- valid_pointer p.
Proof.
  intro. apply field_at_valid_ptr0; [apply readable_nonidentity; auto | simpl; lia | reflexivity].
Qed.

Lemma fc_root {cs : compspecs} t gfs p : field_compatible t gfs p -> field_compatible t [] p.
Proof. intros (A & B & C & D & E). repeat split; auto. Qed.

(** A byte of a readable array is a valid pointer. *)
Lemma arr_valid {cs : compspecs} sg sh n (v : list val) p i :
  readable_share sh -> 0 <= i < n -> Zlength v = n ->
  data_at sh (tarray (tch sg) n) v p |-- valid_pointer (offset_val i p).
Proof.
  intros SH Hi Hv. rewrite (split3_tch sg sh n i 1 v p) by lia.
  Intros. apply sepcon_valid_pointer1, sepcon_valid_pointer2.
  apply data_at_valid_ptr; [apply readable_nonidentity; auto | simpl; lia].
Qed.

Lemma found_tc ci t sh vb vd :
  readable_share sh -> In Byte.zero vb ->
  data_at sh (tarray tuchar (Zlength vb)) (map Vubyte vb) vd
  |-- denote_tc_test_eq (found ci t vb vd) (Vlong Int64.zero).
Proof.
  intros SH Hz. unfold found. destruct (findsub ci t (cstr vb)) as [i|] eqn:F.
  - apply findsub_cstr_range in F; auto.
    apply denote_tc_test_eq_split; [| apply valid_pointer_zero64; auto].
    apply (arr_valid Unsigned); auto. rewrite Zlength_map; auto.
  - apply denote_tc_test_eq_split; apply valid_pointer_zero64; auto.
Qed.

Lemma found_has ci t vb vd : isptr vd ->
  (found ci t vb vd = nullval <-> has ci t (cstr vb) = false).
Proof.
  intros P. unfold found, has. destruct (findsub ci t (cstr vb)); split; intro H; auto; try discriminate.
  destruct vd; try contradiction; discriminate.
Qed.

Lemma found_ptr ci t vb vd : isptr vd -> is_pointer_or_null (found ci t vb vd).
Proof.
  intros P. unfold found. destruct (findsub ci t (cstr vb)); [| simpl; auto].
  destruct vd; try contradiction; simpl; auto.
Qed.

Lemma found_tc_frame ci t sh vb vd R :
  readable_share sh -> In Byte.zero vb ->
  data_at sh (tarray tuchar (Zlength vb)) (map Vubyte vb) vd * R
  |-- denote_tc_test_eq (found ci t vb vd) (Vlong Int64.zero).
Proof.
  intros SH Hz. unfold found. destruct (findsub ci t (cstr vb)) as [i|] eqn:F.
  - apply findsub_cstr_range in F; auto.
    apply denote_tc_test_eq_split; [| apply valid_pointer_zero64; auto].
    apply sepcon_valid_pointer1.
    apply (arr_valid Unsigned); auto. rewrite Zlength_map; auto.
  - apply denote_tc_test_eq_split; apply valid_pointer_zero64; auto.
Qed.

Lemma found_isptr_has ci t vb vd : isptr (found ci t vb vd) -> has ci t (cstr vb) = true.
Proof. unfold found, has. destruct (findsub ci t (cstr vb)); simpl; auto; contradiction. Qed.

Lemma found_null_has ci t vb vd : isptr vd -> found ci t vb vd = nullval -> has ci t (cstr vb) = false.
Proof. intros P H. apply (found_has ci t vb vd P). auto. Qed.
