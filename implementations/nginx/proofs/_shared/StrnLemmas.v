(** * Facts about [cstr], [findsub], [sncmp] and [ncase] (no program) *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import LibcGeneral LibcAdaptStr SpecStrn.

Lemma sublist_skipn {A} (l : list A) i :
  0 <= i <= Zlength l -> sublist i (Zlength l) l = skipn (Z.to_nat i) l.
Proof.
  intro. unfold sublist. f_equal. apply firstn_all2.
  rewrite Zlength_correct. lia.
Qed.

(** ** The string of an array *)

Definition nul (l : list byte) : Z := Zlength (cstr l).

Lemma cstr_prefix l : cstr l = sublist 0 (nul l) l.
Proof.
  unfold nul. induction l as [|a l IH]; simpl; [reflexivity|].
  destruct (Byte.eq_dec a Byte.zero); [rewrite Zlength_nil, sublist_nil'; auto|].
  rewrite Zlength_cons, sublist_0_cons by (pose proof (Zlength_nonneg (cstr l)); lia).
  f_equal. replace (Z.succ (Zlength (cstr l)) - 1) with (Zlength (cstr l)) by lia. auto.
Qed.

Lemma nul_lt l : In Byte.zero l -> 0 <= nul l < Zlength l.
Proof.
  unfold nul. induction l as [|a l IH]; simpl; intros H; [contradiction|].
  pose proof (Zlength_nonneg l).
  destruct (Byte.eq_dec a Byte.zero).
  - rewrite Zlength_nil, Zlength_cons. lia.
  - rewrite !Zlength_cons. destruct H as [H|H]; [congruence|]. specialize (IH H). lia.
Qed.

Lemma Znth_nul l : In Byte.zero l -> Znth (nul l) l = Byte.zero.
Proof.
  unfold nul. induction l as [|a l IH]; simpl; intros H; [contradiction|].
  destruct (Byte.eq_dec a Byte.zero).
  - rewrite Zlength_nil, Znth_0_cons. auto.
  - rewrite Zlength_cons, Znth_pos_cons by (pose proof (Zlength_nonneg (cstr l)); lia).
    replace (Z.succ (Zlength (cstr l)) - 1) with (Zlength (cstr l)) by lia.
    destruct H as [H|H]; [congruence|]. auto.
Qed.

Lemma Znth_before_nul l i : 0 <= i < nul l -> Znth i l <> Byte.zero.
Proof.
  unfold nul. revert i. induction l as [|a l IH]; simpl; intros i H.
  - rewrite Zlength_nil in H. lia.
  - destruct (Byte.eq_dec a Byte.zero).
    + rewrite Zlength_nil in H. lia.
    + rewrite Zlength_cons in H. destruct (zeq i 0).
      * subst. rewrite Znth_0_cons. auto.
      * rewrite Znth_pos_cons by lia. apply IH. lia.
Qed.

Lemma Znth_cstr l i : 0 <= i < nul l -> Znth i (cstr l) = Znth i l.
Proof.
  intro. rewrite cstr_prefix. rewrite Znth_sublist by lia. f_equal; lia.
Qed.

Lemma cstr_skipn l j : (j <= length (cstr l))%nat -> cstr (skipn j l) = skipn j (cstr l).
Proof.
  revert l. induction j as [|j IH]; intros l H; [reflexivity|].
  destruct l as [|a l]; [reflexivity|]. simpl in H |- *.
  destruct (Byte.eq_dec a Byte.zero); [simpl in H; lia|].
  simpl in H. apply IH. lia.
Qed.

Lemma In_zero_skipn l j : (j <= length (cstr l))%nat -> In Byte.zero l -> In Byte.zero (skipn j l).
Proof.
  revert l. induction j as [|j IH]; intros l H Hz; [exact Hz|].
  destruct l as [|a l]; [contradiction|]. simpl in H |- *.
  destruct (Byte.eq_dec a Byte.zero); [simpl in H; lia|].
  destruct Hz as [Hz|Hz]; [congruence|]. simpl in H. apply IH; auto. lia.
Qed.

(** ** The first occurrence *)

Definition notocc (ci : bool) (t s : list byte) (j : Z) : Prop :=
  forall i, 0 <= i < j -> pre_eq ci t (sublist i (Zlength s) s) = false.

Lemma pre_eq_nil_r ci t : t <> [] -> pre_eq ci t [] = false.
Proof. destruct t; [congruence | reflexivity]. Qed.

Lemma findsub_some ci t s i :
  0 <= i < Zlength s -> notocc ci t s i -> pre_eq ci t (sublist i (Zlength s) s) = true ->
  findsub ci t s = Some i.
Proof.
  revert i. induction s as [|b s IH]; intros i Hi Hn Hp.
  - rewrite Zlength_nil in Hi. lia.
  - rewrite Zlength_cons in Hi. simpl.
    destruct (zeq i 0).
    + subst. rewrite sublist_same in Hp by (rewrite ?Zlength_cons; lia). rewrite Hp. auto.
    + assert (H0 := Hn 0 ltac:(lia)). rewrite sublist_same in H0 by (rewrite ?Zlength_cons; lia).
      rewrite H0.
      rewrite (IH (i - 1)); [simpl; f_equal; lia | lia | |].
      * intros i' Hi'. specialize (Hn (i' + 1) ltac:(lia)).
        rewrite Zlength_cons, sublist_S_cons in Hn by lia.
        replace (Z.succ (Zlength s) - 1) with (Zlength s) in Hn by lia.
        replace (i' + 1 - 1) with i' in Hn by lia. exact Hn.
      * rewrite Zlength_cons, sublist_S_cons in Hp by lia.
        replace (Z.succ (Zlength s) - 1) with (Zlength s) in Hp by lia. exact Hp.
Qed.

Lemma findsub_none ci t s : t <> [] -> notocc ci t s (Zlength s) -> findsub ci t s = None.
Proof.
  intro Ht. induction s as [|b s IH]; intros Hn; [reflexivity|].
  simpl. assert (H0 := Hn 0 ltac:(rewrite Zlength_cons; pose proof (Zlength_nonneg s); lia)).
  rewrite sublist_same in H0 by (rewrite ?Zlength_cons; lia). rewrite H0.
  rewrite IH; [reflexivity|].
  intros i' Hi'. specialize (Hn (i' + 1) ltac:(rewrite Zlength_cons; lia)).
  rewrite Zlength_cons, sublist_S_cons in Hn by lia.
  replace (Z.succ (Zlength s) - 1) with (Zlength s) in Hn by lia.
  replace (i' + 1 - 1) with i' in Hn by lia. exact Hn.
Qed.

Lemma notocc_succ ci t s j :
  0 <= j -> notocc ci t s j -> pre_eq ci t (sublist j (Zlength s) s) = false -> notocc ci t s (j + 1).
Proof.
  intros Hj Hn Hp i Hi. destruct (zeq i j); [subst; auto | apply Hn; lia].
Qed.

(** Position [j] of [s] with a first byte that differs is no occurrence. *)
Lemma pre_eq_first ci c t s j :
  0 <= j < Zlength s -> beq ci c (Znth j s) = false -> pre_eq ci (c :: t) (sublist j (Zlength s) s) = false.
Proof.
  intros Hj Hb. rewrite (sublist_split j (j + 1)) by lia. rewrite sublist_len_1 by lia.
  simpl. rewrite Hb. reflexivity.
Qed.

(** With an equal first byte, an occurrence is one of the rest. *)
Lemma pre_eq_cons ci c t s j :
  0 <= j < Zlength s -> beq ci c (Znth j s) = true ->
  pre_eq ci (c :: t) (sublist j (Zlength s) s) = pre_eq ci t (sublist (j + 1) (Zlength s) s).
Proof.
  intros Hj Hb. rewrite (sublist_split j (j + 1)) by lia. rewrite sublist_len_1 by lia.
  simpl. rewrite Hb. reflexivity.
Qed.

(** ** The comparisons as prefix tests *)

Lemma lc_range z : 0 <= z <= 255 -> 0 <= lc z <= 255.
Proof. unfold lc. destruct (65 <=? z) eqn:?, (z <=? 90) eqn:?; simpl; lia. Qed.

Lemma lc_zero z : 0 <= z <= 255 -> (lc z = 0 <-> z = 0).
Proof.
  unfold lc. intro. destruct (65 <=? z) eqn:E1, (z <=? 90) eqn:E2; simpl;
    rewrite ?Z.leb_le, ?Z.leb_gt in *; lia.
Qed.

Lemma ub_range b : 0 <= ub b <= 255.
Proof. unfold ub. pose proof (Byte.unsigned_range b). change Byte.modulus with 256 in H. lia. Qed.

(** [strncmp] over [n] bytes against a needle of [n] non-NUL bytes: 0
    exactly when the needle is a prefix of the string of the first side. *)
Lemma sncmp_pre_eq n L1 L2 :
  (n <= length L2)%nat -> Forall (fun b => b <> Byte.zero) (firstn n L2) -> In Byte.zero L1 ->
  (sncmp n L1 L2 = Eq <-> pre_eq false (firstn n L2) (cstr L1) = true).
Proof.
  revert L1 L2. induction n as [|n IH]; intros L1 L2 Hl Hf Hz; [simpl; tauto|].
  destruct L2 as [|b L2]; [simpl in Hl; lia|].
  destruct L1 as [|a L1]; [contradiction|].
  simpl in Hf. inversion Hf as [|? ? Hb Hf']; subst.
  simpl. unfold beq.
  destruct (Z.eq_dec (ub a) (ub b)) as [E|E].
  - apply ub_inj in E. subst b.
    destruct (Byte.eq_dec a Byte.zero) as [|N]; [congruence|].
    rewrite Z.eqb_refl. simpl. apply IH; [simpl in Hl; lia | auto |].
    destruct Hz as [Hz|Hz]; [congruence | auto].
  - split; intro H.
    + rewrite Z.compare_eq_iff in H. contradiction.
    + destruct (Byte.eq_dec a Byte.zero); [discriminate|].
      simpl in H. apply andb_prop in H as [H _]. apply Z.eqb_eq in H. congruence.
Qed.

Definition ascii_nz (b : byte) : Prop := 0 < Byte.signed b.

Lemma ascii_nz_ub b : ascii_nz b -> 0 < ub b <= 127.
Proof.
  unfold ascii_nz, ub, Byte.signed. intro H. pose proof (Byte.unsigned_range b).
  change Byte.modulus with 256 in *. change Byte.half_modulus with 128 in *.
  destruct (zlt (Byte.unsigned b) 128); lia.
Qed.

(** [ngx_strncasecmp] likewise, up to the case of A-Z. *)
Lemma ncase_pre_eq n L1 L2 :
  (n <= length L2)%nat -> Forall ascii_nz (firstn n L2) -> In Byte.zero L1 ->
  (ncase n L1 L2 = true <-> pre_eq true (firstn n L2) (cstr L1) = true).
Proof.
  revert L1 L2. induction n as [|n IH]; intros L1 L2 Hl Hf Hz; [simpl; tauto|].
  destruct L2 as [|b L2]; [simpl in Hl; lia|].
  destruct L1 as [|a L1]; [contradiction|].
  simpl in Hf. inversion Hf as [|? ? Hb Hf']; subst.
  apply ascii_nz_ub in Hb.
  pose proof (ub_range a).
  simpl. unfold beq.
  destruct (Byte.eq_dec a Byte.zero) as [Ea|Na].
  - subst a. change (ub Byte.zero) with 0. change (lc 0) with 0.
    assert (lc (ub b) <> 0) by (rewrite lc_zero; [lia | lia]).
    replace (0 =? lc (ub b)) with false by (symmetry; apply Z.eqb_neq; lia).
    simpl. split; discriminate.
  - assert (ub a <> 0) by (intro E; apply Na, ub_zero, E).
    replace (ub a =? 0) with false by (symmetry; apply Z.eqb_neq; auto).
    simpl. rewrite (Z.eqb_sym (lc (ub b))).
    destruct (lc (ub a) =? lc (ub b)); simpl; [|tauto].
    apply IH; [simpl in Hl; lia | auto |].
    destruct Hz as [Hz|Hz]; [congruence | auto].
Qed.

(** ** Arrays *)

(** The first element of an array of [unsigned char]. *)
Lemma arr_first {cs : compspecs} sh n (v : list val) p :
  0 < n -> Zlength v = n -> field_compatible (tarray tuchar n) [] p ->
  data_at sh (tarray tuchar n) v p =
  (data_at sh tuchar (Znth 0 v) p * data_at sh (tarray tuchar (n - 1)) (sublist 1 n v) (offset_val 1 p))%logic.
Proof.
  intros Hn Hv FC.
  rewrite (split2_data_at_Tarray_tuchar sh n 1 v p) by lia.
  rewrite field_address0_offset by auto with field_compatible.
  rewrite sublist_one by lia.
  rewrite (data_at_singleton_array_eq sh tuchar (Znth 0 v) [Znth 0 v] p) by reflexivity.
  simpl. auto.
Qed.

(** Element [j] of an array of [unsigned char], and the two sides. *)
Lemma arr_mid {cs : compspecs} sh n (v : list val) p j :
  0 <= j < n -> Zlength v = n ->
  data_at sh (tarray tuchar n) v p =
  (!! field_compatible (tarray tuchar n) [] p &&
  (data_at sh (tarray tuchar j) (sublist 0 j v) p *
   data_at sh tuchar (Znth j v) (offset_val j p) *
   data_at sh (tarray tuchar (n - (j + 1))) (sublist (j + 1) n v) (offset_val (j + 1) p)))%logic.
Proof.
  intros Hj Hv.
  rewrite (split3_tch Unsigned sh n j 1 v p) by first [exact Hv | lia].
  change (reptype (tch Unsigned)) with val.
  rewrite (sublist_len_1 j v) by lia.
  rewrite (data_at_singleton_array_eq sh (tch Unsigned) (Znth j v) [Znth j v]) by reflexivity.
  replace (j + 1 - j) with 1 by lia. reflexivity.
Qed.

Lemma ub_ze b : Int.zero_ext 8 (Int.repr (Byte.unsigned b)) = Int.repr (Byte.unsigned b).
Proof.
  apply zero_ext_inrange. rewrite Int.unsigned_repr by rep_lia. simpl. rep_lia.
Qed.

Lemma ub_int b : Int.unsigned (Int.repr (Byte.unsigned b)) = Byte.unsigned b.
Proof. rewrite Int.unsigned_repr by rep_lia. reflexivity. Qed.

(** ** One step of the search: a first byte that matches at [j] *)

Lemma step_common ci l1 l2 n j :
  In Byte.zero l1 -> 0 <= n -> n + 1 <= Zlength l2 -> 0 <= j < nul l1 ->
  beq ci (Znth 0 l2) (Znth j l1) = true ->
  pre_eq ci (sublist 0 (n + 1) l2) (sublist j (Zlength (cstr l1)) (cstr l1)) =
  pre_eq ci (firstn (Z.to_nat n) (sublist 1 (Zlength l2) l2))
    (cstr (sublist (j + 1) (Zlength l1) l1)) /\
  In Byte.zero (sublist (j + 1) (Zlength l1) l1) /\
  (Z.to_nat n <= length (sublist 1 (Zlength l2) l2))%nat /\
  firstn (Z.to_nat n) (sublist 1 (Zlength l2) l2) = sublist 1 (n + 1) l2.
Proof.
  intros Hz Hn Hl Hj Hb. pose proof (nul_lt l1 Hz).
  assert (Hf : firstn (Z.to_nat n) (sublist 1 (Zlength l2) l2) = sublist 1 (n + 1) l2).
  { rewrite <- sublist_firstn, sublist_sublist by lia. f_equal; lia. }
  assert (Hc : (Z.to_nat (j + 1) <= length (cstr l1))%nat)
    by (unfold nul in Hj; rewrite Zlength_correct in Hj; lia).
  split; [|split; [|split]]; auto.
  - rewrite (sublist_split 0 1 (n + 1)) by lia. rewrite sublist_len_1 by lia. simpl app.
    rewrite pre_eq_cons; [| fold (nul l1); lia | rewrite Znth_cstr by lia; exact Hb].
    rewrite Hf. f_equal.
    rewrite !sublist_skipn by (try fold (nul l1); lia).
    rewrite cstr_skipn by exact Hc. reflexivity.
  - rewrite sublist_skipn by lia. apply In_zero_skipn; auto.
  - pose proof (Zlength_sublist 1 (Zlength l2) l2 ltac:(lia) ltac:(lia)) as E.
    rewrite Zlength_correct in E. lia.
Qed.

Lemma arr_first_s {cs : compspecs} sh n (v : list val) p :
  0 < n -> Zlength v = n -> field_compatible (tarray tschar n) [] p ->
  data_at sh (tarray tschar n) v p =
  (data_at sh tschar (Znth 0 v) p * data_at sh (tarray tschar (n - 1)) (sublist 1 n v) (offset_val 1 p))%logic.
Proof.
  intros Hn Hv FC.
  rewrite (split2_data_at_Tarray_tschar sh n 1 v p) by lia.
  rewrite field_address0_offset by auto with field_compatible.
  rewrite sublist_one by lia.
  rewrite (data_at_singleton_array_eq sh tschar (Znth 0 v) [Znth 0 v] p) by reflexivity.
  simpl. auto.
Qed.

(** The case fold of the code, [(c >= 'A' && c <= 'Z') ? (c | 0x20) : c], on [ngx_uint_t]. *)
Lemma or32_lc z : 65 <= z <= 90 -> Int64.or (Int64.repr z) (Int64.repr 32) = Int64.repr (lc z).
Proof.
  intro H. unfold Int64.or. rewrite !Int64.unsigned_repr by rep_lia.
  unfold lc. replace (andb (65 <=? z) (z <=? 90)) with true by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
  f_equal.
  assert (forallb (fun c => Z.lor c 32 =? c + 32) (map Z.of_nat (seq 65 26)) = true) as E by reflexivity.
  rewrite forallb_forall in E.
  apply Z.eqb_eq, E. replace z with (Z.of_nat (Z.to_nat z)) by lia.
  apply in_map, in_seq. lia.
Qed.

Lemma lc_id z : ~ (65 <= z <= 90) -> lc z = z.
Proof.
  unfold lc. intro H. destruct (65 <=? z) eqn:E1, (z <=? 90) eqn:E2; simpl; auto.
  rewrite Z.leb_le in E1, E2. lia.
Qed.

Lemma cmpu_le_small z k : 0 <= z <= 255 -> 0 <= k <= 255 ->
  bool2val (Int64.cmpu Cle (Int64.repr z) (Int64.repr k)) = Vint (if z <=? k then Int.one else Int.zero).
Proof.
  intros. unfold Int64.cmpu, Int64.ltu. rewrite !Int64.unsigned_repr by rep_lia.
  destruct (zlt k z), (Z.leb_spec z k); simpl; try lia; reflexivity.
Qed.

Lemma lor32_lc z : 65 <= z <= 90 -> Z.lor z 32 = lc z.
Proof.
  intro H.
  unfold lc. replace (andb (65 <=? z) (z <=? 90)) with true by (symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
  assert (forallb (fun c => Z.lor c 32 =? c + 32) (map Z.of_nat (seq 65 26)) = true) as E by reflexivity.
  rewrite forallb_forall in E.
  apply Z.eqb_eq, E. replace z with (Z.of_nat (Z.to_nat z)) by lia.
  apply in_map, in_seq. lia.
Qed.

Lemma findsub_range ci t s i : findsub ci t s = Some i -> 0 <= i < Zlength s.
Proof.
  revert i. induction s as [|b s IH]; intros i H; simpl in H; [discriminate|].
  rewrite Zlength_cons. pose proof (Zlength_nonneg s).
  destruct (pre_eq ci t (b :: s)); [injection H as <-; lia|].
  destruct (findsub ci t s) eqn:E; simpl in H; [|discriminate].
  injection H as <-. specialize (IH z eq_refl). lia.
Qed.

Lemma findsub_cstr_range ci t l i : In Byte.zero l -> findsub ci t (cstr l) = Some i -> 0 <= i < Zlength l.
Proof.
  intros Hz H. apply findsub_range in H. pose proof (nul_lt l Hz). unfold nul in *. lia.
Qed.
