(** * VST: curl's [Curl_verify_header] computes [CurlCore.verify_header]

    [c/verify_header.c] holds [Curl_verify_header] of curl 8.24.0
    (lib/http.c:3697-3725), copied verbatim, with the one field of
    [struct Curl_easy] it reads and a [memchr] with the C standard's
    meaning.  curl calls it on every line of a response header section
    (status line, field lines, and trailer lines of a chunked body) before
    it parses the line; the model of the whole response reader
    ([CurlResp.v], [CurlChunkAgree.v]) uses [CurlCore.verify_header] for it.

    [body_Curl_verify_header]: for a line of [hdlen >= 1] bytes and any
    [headerline], the C function returns [CURLE_OK] (0) exactly when
    [CurlCore.verify_header] holds, and [CURLE_WEIRD_SERVER_REPLY] (8)
    otherwise.  [body_memchr] proves the [memchr] given in the file. *)

Require Import VST.floyd.proofauto.
Require Import CurlC.curl.
From FvHttp Require Bytes CurlCore.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

(** A C byte as a byte of the model. *)
Definition cb (b : byte) : Init.Byte.byte :=
  match Stdlib.Strings.Byte.of_nat (Z.to_nat (Byte.unsigned b)) with
  | Some x => x | None => Init.Byte.x00 end.

(** ** [memchr] *)

(** The index of the first byte equal to [c], read as a C [char]. *)
Fixpoint findz (c : Z) (l : list byte) : option Z :=
  match l with
  | [] => None
  | b :: l' => if Byte.signed b =? c then Some 0 else option_map Z.succ (findz c l')
  end.

Definition memchr_res (p : val) (c : Z) (l : list byte) : val :=
  match findz c l with Some i => offset_val i p | None => nullval end.

Definition memchr_spec :=
 DECLARE _memchr
  WITH sh : share, p : val, cs : list byte, c : Z, n : Z
  PRE [ tptr tvoid, tint, tulong ]
    PROP (readable_share sh; 0 <= n <= Zlength cs; Zlength cs <= Ptrofs.max_signed; c = 0 \/ c = 13 \/ c = 58)
    PARAMS (p; Vint (Int.repr c); Vlong (Int64.repr n))
    SEP (data_at sh (tarray tschar (Zlength cs)) (map Vbyte cs) p)
  POST [ tptr tvoid ]
    PROP ()
    RETURN (memchr_res p c (sublist 0 n cs))
    SEP (data_at sh (tarray tschar (Zlength cs)) (map Vbyte cs) p).

(** ** [Curl_verify_header] *)

Definition verify_header_spec :=
 DECLARE _Curl_verify_header
  WITH sh : share, shd : share, data : val, hl : Z, hd : val, cs : list byte
  PRE [ tptr (Tstruct _Curl_easy noattr), tptr tschar, tulong ]
    PROP (readable_share sh; readable_share shd; 1 <= Zlength cs <= Ptrofs.max_signed;
          Int.min_signed <= hl <= Int.max_signed)
    PARAMS (data; hd; Vlong (Int64.repr (Zlength cs)))
    SEP (field_at sh (Tstruct _Curl_easy noattr) [StructField _headerline; StructField _req] (Vint (Int.repr hl)) data;
         data_at shd (tarray tschar (Zlength cs)) (map Vbyte cs) hd)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr (if CurlCore.verify_header (map cb cs) (Z.to_nat hl) then 0 else 8)))
    SEP (field_at sh (Tstruct _Curl_easy noattr) [StructField _headerline; StructField _req] (Vint (Int.repr hl)) data;
         data_at shd (tarray tschar (Zlength cs)) (map Vbyte cs) hd).

Definition Gprog : funspecs := [memchr_spec; verify_header_spec].

(** ** Facts about [findz] *)

Lemma findz_range c l i : findz c l = Some i -> 0 <= i < Zlength l.
Proof.
  revert i. induction l as [|b l IH]; intros i H; [discriminate|].
  cbn in H. rewrite Zlength_cons. destruct (Byte.signed b =? c).
  - injection H as <-. pose proof (Zlength_nonneg l). lia.
  - destruct (findz c l) as [j|] eqn:E; [|discriminate]. injection H as <-.
    specialize (IH j eq_refl). lia.
Qed.

Lemma findz_some c l i : findz c l = Some i ->
  Byte.signed (Znth i l) = c /\ forall j, 0 <= j < i -> Byte.signed (Znth j l) <> c.
Proof.
  revert i. induction l as [|b l IH]; intros i H; [discriminate|].
  cbn in H. destruct (Byte.signed b =? c) eqn:Eb.
  - injection H as <-. apply Z.eqb_eq in Eb. split; [rewrite Znth_0_cons; exact Eb|intros; lia].
  - destruct (findz c l) as [j|] eqn:E; [|discriminate]. injection H as <-.
    destruct (IH j eq_refl) as [H1 H2]. pose proof (findz_range c l j E).
    split.
    + rewrite Znth_pos_cons by lia. replace (Z.succ j - 1) with j by lia. exact H1.
    + intros k Hk. destruct (Z.eq_dec k 0) as [->|Hk0].
      * rewrite Znth_0_cons. apply Z.eqb_neq, Eb.
      * rewrite Znth_pos_cons by lia. apply H2. lia.
Qed.

Lemma findz_none c l : findz c l = None -> forall j, 0 <= j < Zlength l -> Byte.signed (Znth j l) <> c.
Proof.
  induction l as [|b l IH]; intros H j Hj; [rewrite Zlength_nil in Hj; lia|].
  cbn in H. destruct (Byte.signed b =? c) eqn:Eb; [discriminate|].
  destruct (findz c l) eqn:E; [discriminate|]. rewrite Zlength_cons in Hj.
  destruct (Z.eq_dec j 0) as [->|Hj0].
  - rewrite Znth_0_cons. apply Z.eqb_neq, Eb.
  - rewrite Znth_pos_cons by lia. apply IH; [reflexivity|lia].
Qed.

(** [findz] on a prefix that ends right after a byte that is not [c]. *)
Lemma findz_snoc_none c l b : findz c l = None -> Byte.signed b <> c -> findz c (l ++ [b]) = None.
Proof.
  induction l as [|a l IH]; intros H Hb; cbn [findz app] in *.
  - rewrite (proj2 (Z.eqb_neq _ _) Hb). reflexivity.
  - destruct (Byte.signed a =? c); [discriminate|]. destruct (findz c l); [discriminate|].
    rewrite IH by auto. reflexivity.
Qed.

Lemma findz_snoc_hit c l b : findz c l = None -> Byte.signed b = c -> findz c (l ++ [b]) = Some (Zlength l).
Proof.
  induction l as [|a l IH]; intros H Hb; cbn [findz app] in *.
  - rewrite (proj2 (Z.eqb_eq _ _) Hb). reflexivity.
  - destruct (Byte.signed a =? c); [discriminate|]. destruct (findz c l); [discriminate|].
    rewrite IH by auto. rewrite Zlength_cons. reflexivity.
Qed.

(** ** [memchr] *)

Lemma findz_app c l1 l2 : findz c l1 = None ->
  findz c (l1 ++ l2) = option_map (Z.add (Zlength l1)) (findz c l2).
Proof.
  induction l1 as [|a l1 IH]; intros H; cbn [findz app] in *.
  - rewrite Zlength_nil. destruct (findz c l2); reflexivity.
  - destruct (Byte.signed a =? c); [discriminate|]. destruct (findz c l1); [discriminate|].
    rewrite IH by reflexivity. rewrite Zlength_cons. destruct (findz c l2); cbn; f_equal; lia.
Qed.

Lemma sign_ext_c c : c = 0 \/ c = 13 \/ c = 58 -> Int.sign_ext 8 (Int.repr c) = Int.repr c.
Proof. intros [-> | [-> | ->]]; reflexivity. Qed.

Lemma body_memchr : semax_body Vprog Gprog f_memchr memchr_spec.
Proof.
  start_function.
  forward.
  assert_PROP (field_compatible (tarray tschar (Zlength cs)) [] p) as FC by entailer!.
  forward_for_simple_bound n (EX i : Z,
      PROP (findz c (sublist 0 i cs) = None)
      LOCAL (temp _p p; temp _c (Vint (Int.repr c)); temp _n (Vlong (Int64.repr n)))
      SEP (data_at sh (tarray tschar (Zlength cs)) (map Vbyte cs) p)).
  - entailer!!.
  - cbv beta. forward.
    forward_if.
    + forward.
      entailer!!.
      assert (Hb : Byte.signed (Znth i cs) = c).
      { rewrite sign_ext_c in H4 by auto. apply repr_inj_signed in H4; auto.
        - pose proof (Byte.signed_range (Znth i cs)). rep_lia.
        - destruct H1 as [-> | [-> | ->]]; rep_lia. }
      unfold memchr_res.
      rewrite (sublist_split 0 i n) by lia. rewrite findz_app by auto.
      rewrite (sublist_split i (i + 1) n) by lia. rewrite sublist_len_1 by lia.
      cbn [findz app]. rewrite (proj2 (Z.eqb_eq _ _) Hb). cbn [option_map].
      f_equal. rewrite Zlength_sublist by lia. lia.
    + forward. entailer!!.
      rewrite (sublist_split 0 i (i + 1)) by lia. rewrite sublist_len_1 by lia.
      apply findz_snoc_none; auto.
      intro E. apply H4. rewrite sign_ext_c by auto. f_equal. exact E.
  - forward. entailer!!. unfold memchr_res. rewrite H2. reflexivity.
Qed.

(** ** [Curl_verify_header], read the way the C code reads *)

Definition is_some (o : option Z) : bool := match o with Some _ => true | None => false end.

Definition crlen (cs : list byte) : Z :=
  match findz 0 cs with Some i => i | None => Zlength cs end.

Definition crbad (cs : list byte) : bool :=
  match findz 13 (sublist 0 (crlen cs) cs) with
  | Some i => Int64.ltu (Int64.repr i) (Int64.sub (Int64.repr (Zlength cs)) (Int64.repr 2))
  | None => false
  end.

Definition blank0 (cs : list byte) : bool :=
  orb (Byte.signed (Znth 0 cs) =? 32) (Byte.signed (Znth 0 cs) =? 9).

Definition cverify (cs : list byte) (hl : Z) : bool :=
  if crbad cs then false
  else if is_some (findz 0 cs) then false
  else if hl <? 2 then true
  else if andb (blank0 cs) (2 <? hl) then true
  else is_some (findz 58 cs).

(** The bytes NUL, HTAB, CR, SP and ':' as C [char]s and as model bytes. *)
Definition byte_ok (b : byte) : bool :=
  forallb (fun k => Bool.eqb (Byte.signed b =? k)
                             (Bytes.byte_eqb (cb b) (match Stdlib.Strings.Byte.of_nat (Z.to_nat k) with
                                                    | Some x => x | None => Init.Byte.x00 end)))
          [0; 9; 13; 32; 58].

Lemma all_bytes_ok : forallb (fun z => byte_ok (Byte.repr z)) (map Z.of_nat (seq 0 256)) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma byte_ok_all b : byte_ok b = true.
Proof.
  pose proof all_bytes_ok as H. rewrite forallb_forall in H.
  pose proof (Byte.unsigned_range b) as R. change Byte.modulus with 256 in R.
  rewrite <- (Byte.repr_unsigned b). apply H. apply in_map_iff.
  exists (Z.to_nat (Byte.unsigned b)). split; [rewrite Z2Nat.id; [reflexivity|lia]|apply in_seq; lia].
Qed.

Lemma signed_eq_cb b k kb : In k [0; 9; 13; 32; 58] ->
  Stdlib.Strings.Byte.of_nat (Z.to_nat k) = Some kb ->
  (Byte.signed b =? k) = Bytes.byte_eqb (cb b) kb.
Proof.
  intros Hk Hkb. pose proof (byte_ok_all b) as H. unfold byte_ok in H. rewrite forallb_forall in H.
  specialize (H k Hk). rewrite Hkb in H. apply Bool.eqb_prop in H. rewrite H. reflexivity.
Qed.

Lemma findz_index k kb cs : In k [0; 9; 13; 32; 58] ->
  Stdlib.Strings.Byte.of_nat (Z.to_nat k) = Some kb ->
  findz k cs = option_map Z.of_nat (CurlCore.index_of kb (map cb cs)).
Proof.
  intros Hk Hkb. induction cs as [|b cs IH]; [reflexivity|].
  cbn [findz map CurlCore.index_of]. rewrite (signed_eq_cb b k kb Hk Hkb).
  destruct (Bytes.byte_eqb (cb b) kb); [reflexivity|].
  rewrite IH. destruct (CurlCore.index_of kb (map cb cs)); cbn; f_equal; lia.
Qed.

Lemma findz_exists k kb cs : In k [0; 9; 13; 32; 58] ->
  Stdlib.Strings.Byte.of_nat (Z.to_nat k) = Some kb ->
  is_some (findz k cs) = existsb (Bytes.byte_eqb kb) (map cb cs).
Proof.
  intros Hk Hkb. induction cs as [|b cs IH]; [reflexivity|].
  cbn [findz map existsb]. rewrite (signed_eq_cb b k kb Hk Hkb).
  replace (Bytes.byte_eqb kb (cb b)) with (Bytes.byte_eqb (cb b) kb)
    by (apply eq_true_iff_eq; rewrite !Bytes.byte_eqb_eq; split; auto).
  destruct (Bytes.byte_eqb (cb b) kb); [reflexivity|].
  rewrite <- IH. destruct (findz k cs); reflexivity.
Qed.

Lemma crbad_ok cs : 1 <= Zlength cs <= Ptrofs.max_signed -> findz 0 cs = None ->
  crbad cs = negb (match CurlCore.index_of Bytes.CR (map cb cs) with
                   | Some i => negb ((length (map cb cs) <? 2)%nat || (i + 2 <? length (map cb cs))%nat)
                   | None => true end).
Proof.
  intros HL H0. unfold crbad, crlen. rewrite H0, sublist_same by lia.
  rewrite (findz_index 13 Bytes.CR) by (cbn; tauto || reflexivity).
  rewrite length_map. destruct (CurlCore.index_of Bytes.CR (map cb cs)) as [n|] eqn:E; [|reflexivity].
  cbn [option_map].
  assert (Hn : findz 13 cs = Some (Z.of_nat n))
    by (rewrite (findz_index 13 Bytes.CR) by (cbn; tauto || reflexivity); rewrite E; reflexivity).
  apply findz_range in Hn. rewrite Zlength_correct in Hn, HL |- *.
  unfold Int64.ltu, Int64.sub. rewrite Bool.negb_involutive.
  rewrite (Int64.unsigned_repr (Z.of_nat n)) by (unfold Ptrofs.max_signed in HL; cbn in HL; rep_lia).
  rewrite (Int64.unsigned_repr (Z.of_nat (length cs))) by (unfold Ptrofs.max_signed in HL; cbn in HL; rep_lia).
  rewrite (Int64.unsigned_repr 2) by rep_lia.
  destruct (Z.eq_dec (Z.of_nat (length cs)) 1) as [E1|E1].
  - rewrite E1. change (Int64.unsigned (Int64.repr (1 - 2))) with (Int64.modulus - 1).
    destruct (zlt _ _); [|rep_lia].
    replace (length cs) with 1%nat by lia. reflexivity.
  - rewrite Int64.unsigned_repr by (unfold Ptrofs.max_signed in HL; cbn in HL; rep_lia).
    destruct (zlt _ _) as [Hl|Hl]; symmetry.
    + apply Bool.orb_true_iff. right. apply Nat.ltb_lt. lia.
    + apply Bool.orb_false_iff. split; apply Nat.ltb_ge; lia.
Qed.

Lemma cverify_ok cs hl : 1 <= Zlength cs <= Ptrofs.max_signed ->
  cverify cs hl = CurlCore.verify_header (map cb cs) (Z.to_nat hl).
Proof.
  intros HL. unfold cverify, CurlCore.verify_header.
  rewrite (findz_exists 0 Init.Byte.x00) by (cbn; tauto || reflexivity).
  change CurlCore.NUL with Init.Byte.x00.
  destruct (existsb (Bytes.byte_eqb Init.Byte.x00) (map cb cs)) eqn:EN.
  - cbn [negb]. rewrite Bool.andb_false_r, Bool.andb_false_l. destruct (crbad cs); reflexivity.
  - assert (H0 : findz 0 cs = None).
    { pose proof (findz_exists 0 Init.Byte.x00 cs ltac:(cbn; tauto) eq_refl) as E. rewrite EN in E.
      destruct (findz 0 cs); [discriminate E|reflexivity]. }
    rewrite (crbad_ok cs HL H0).
    destruct (match CurlCore.index_of _ _ with Some _ => _ | None => _ end); [|reflexivity].
    cbn [negb andb].
    assert (Hb : andb (blank0 cs) (2 <? hl) = andb (CurlCore.isblank (CurlCore.at_ (map cb cs) 0)) (2 <? Z.to_nat hl)%nat).
    { destruct cs as [|b cs']; [rewrite Zlength_nil in HL; lia|].
      unfold blank0, CurlCore.isblank, Bytes.is_sp_htab, CurlCore.at_. rewrite Znth_0_cons. cbn [map nth].
      rewrite (signed_eq_cb b 32 Bytes.SP), (signed_eq_cb b 9 Bytes.HTAB) by (cbn; tauto || reflexivity).
      f_equal. destruct (Z.lt_ge_cases 2 hl).
      - rewrite (proj2 (Z.ltb_lt _ _)) by lia. symmetry. apply Nat.ltb_lt. lia.
      - rewrite (proj2 (Z.ltb_ge _ _)) by lia. symmetry. apply Nat.ltb_ge. lia. }
    rewrite (findz_exists 58 Bytes.COLON) by (cbn; tauto || reflexivity).
    destruct (Z.ltb_spec hl 2).
    + rewrite (proj2 (Nat.ltb_lt _ _)) by lia. reflexivity.
    + rewrite (proj2 (Nat.ltb_ge _ _)) by lia. rewrite Hb. cbn [orb].
      destruct (andb _ _); reflexivity.
Qed.

(** ** [Curl_verify_header] *)

Lemma vp_in sh cs hd z : readable_share sh -> 0 <= z < Zlength cs ->
  data_at sh (tarray tschar (Zlength cs)) (map Vbyte cs) hd |-- valid_pointer (offset_val z hd).
Proof.
  intros. eapply derives_trans; [apply data_at_memory_block|].
  apply memory_block_valid_pointer; [|apply readable_nonidentity; auto].
  simpl sizeof. rewrite Z.max_r by lia. lia.
Qed.

Lemma sub_pp_off b i z : 0 <= z <= Ptrofs.max_signed ->
  force_val (sem_sub_pp tschar (offset_val z (Vptr b i)) (Vptr b i)) = Vlong (Int64.repr z).
Proof.
  intros. unfold sem_sub_pp, offset_val; simpl.
  destruct (eq_block b b); [|congruence]. simpl. unfold Vptrofs; simpl. f_equal.
  rewrite Ptrofs.sub_add_l, Ptrofs.sub_idem, Ptrofs.add_zero_l.
  change (Ptrofs.repr 1) with Ptrofs.one. rewrite Ptrofs.divs_one by reflexivity.
  unfold Ptrofs.to_int64. rewrite Ptrofs.unsigned_repr by rep_lia. reflexivity.
Qed.

(** [failf]'s [do { } while(0)]. *)
Ltac dowhile0 :=
  match goal with |- semax _ ?P _ _ =>
    forward_loop P continue: P break: P; [entailer!! | forward; try entailer!! | forward; try entailer!! | ] end.

Lemma body_Curl_verify_header : semax_body Vprog Gprog f_Curl_verify_header verify_header_spec.
Proof.
  start_function.
  assert_PROP (field_compatible (tarray tschar (Zlength cs)) [] hd) as FC by entailer!.
  forward.
  forward_call (shd, hd, cs, 0, Zlength cs).
  rewrite sublist_same by lia.
  assert (Ecv : cverify cs hl = CurlCore.verify_header (map cb cs) (Z.to_nat hl)) by (apply cverify_ok; lia).
  match goal with |- context [temp _k ?kv] => set (kp := kv) end.
  assert (Hp : isptr hd) by (apply field_compatible_isptr in FC; auto).
  pose proof (findz_range 0 cs) as R0.
  assert (Hcl : 0 <= crlen cs <= Zlength cs)
    by (unfold crlen; destruct (findz 0 cs) eqn:E; [specialize (R0 _ eq_refl); lia|lia]).
  forward_if (PROP () LOCAL (temp _t'2 (Vlong (Int64.repr (crlen cs))); temp _nul (memchr_res hd 0 cs);
              temp _k kp; temp _hd hd; temp _hdlen (Vlong (Int64.repr (Zlength cs))))
              SEP (data_at shd (tarray tschar (Zlength cs)) (map Vbyte cs) hd;
                   field_at sh (Tstruct _Curl_easy noattr) [StructField _headerline; StructField _req] (Vint (Int.repr hl)) data)).
  { unfold memchr_res. destruct (findz 0 cs) as [z|] eqn:Ez; entailer!!;
      apply denote_tc_test_eq_split; try apply valid_pointer_null.
    apply sepcon_valid_pointer1. apply vp_in; auto. }
  { unfold memchr_res in *. destruct (findz 0 cs) as [z|] eqn:Ez.
    all: try (exfalso; destruct hd; try contradiction; simpl in H1; contradiction).
    specialize (R0 z eq_refl).
    forward.
    - entailer!. destruct hd; try contradiction. apply prop_right. unfold sameblock; simpl.
      destruct (peq b b); [reflexivity|congruence].
    - entailer!. unfold crlen. rewrite Ez. destruct hd; try contradiction.
      rewrite sub_pp_off by rep_lia. reflexivity. }
  { unfold memchr_res in *. destruct (findz 0 cs) as [z|] eqn:Ez.
    { exfalso. destruct hd; try contradiction. discriminate. }
    forward. entailer!. unfold crlen. rewrite Ez. reflexivity. }
  forward_call (shd, hd, cs, 13, crlen cs).
  forward.
  pose proof (findz_range 13 (sublist 0 (crlen cs) cs)) as R13.
  rewrite Zlength_sublist in R13 by lia.
  forward_if (PROP () LOCAL (temp _t'4 (Vint (if crbad cs then Int.one else Int.zero)); temp _nul (memchr_res hd 0 cs);
              temp _k kp; temp _hd hd; temp _hdlen (Vlong (Int64.repr (Zlength cs))))
              SEP (data_at shd (tarray tschar (Zlength cs)) (map Vbyte cs) hd;
                   field_at sh (Tstruct _Curl_easy noattr) [StructField _headerline; StructField _req] (Vint (Int.repr hl)) data)).
  { unfold memchr_res. destruct (findz 13 _) as [j|] eqn:Ej; entailer!!.
    all: apply denote_tc_test_eq_split; try apply valid_pointer_null.
    apply sepcon_valid_pointer1. apply vp_in; auto. specialize (R13 j eq_refl). lia. }
  { unfold memchr_res in *. destruct (findz 13 _) as [j|] eqn:Ej.
    all: try (exfalso; destruct hd; try contradiction; simpl in H1; contradiction).
    specialize (R13 j eq_refl).
    forward.
    - entailer!. destruct hd; try contradiction. apply prop_right. unfold sameblock; simpl.
      destruct (peq b b); [reflexivity|congruence].
    - entailer!. destruct hd; try contradiction. rewrite sub_pp_off by rep_lia.
      unfold crbad. rewrite Ej. unfold Int64.sub.
      rewrite (Int64.unsigned_repr (Zlength cs)), (Int64.unsigned_repr 2) by rep_lia. simpl.
      destruct (Int64.ltu _ _); reflexivity. }
  { unfold memchr_res in *. destruct (findz 13 _) as [j|] eqn:Ej.
    { exfalso. destruct hd; try contradiction. discriminate. }
    forward. entailer!. unfold crbad. rewrite Ej. reflexivity. }
  assert (Hret8 : cverify cs hl = false -> Vint (Int.repr 8) =
     Vint (Int.repr (if CurlCore.verify_header (map cb cs) (Z.to_nat hl) then 0 else 8)))
    by (intros E; rewrite <- Ecv, E; reflexivity).
  destruct (crbad cs) eqn:Ecb.
  { forward_if.
    - dowhile0. forward. entailer!!. apply Hret8. unfold cverify. rewrite Ecb. reflexivity.
    - exfalso. apply Int.one_not_zero; assumption. }
  forward_if.
  { exfalso. apply H1; reflexivity. }
  unfold memchr_res. destruct (findz 0 cs) as [z|] eqn:Ez.
  { specialize (R0 z eq_refl).
    forward_if.
    - entailer!!. apply denote_tc_test_eq_split; [|apply valid_pointer_null].
      apply sepcon_valid_pointer1. apply vp_in; auto.
    - dowhile0. forward. entailer!!. apply Hret8. unfold cverify. rewrite Ecb, Ez. reflexivity.
    - exfalso. destruct hd; try contradiction. discriminate. }
  forward_if.
  { contradiction. }
  assert_PROP (kp = field_address (Tstruct _Curl_easy noattr) [StructField _req] data) as Ekp.
  { entailer!. unfold field_address. rewrite if_true; [reflexivity|].
    match goal with H : field_compatible _ (_ :: _) _ |- _ =>
      apply field_compatible_cons in H; destruct H; auto end. }
  forward.
  assert (Hret0 : cverify cs hl = true -> Vint (Int.repr 0) =
     Vint (Int.repr (if CurlCore.verify_header (map cb cs) (Z.to_nat hl) then 0 else 8)))
    by (intros E; rewrite <- Ecv, E; reflexivity).
  assert (Hcv : cverify cs hl = if hl <? 2 then true else if andb (blank0 cs) (2 <? hl) then true
                                else is_some (findz 58 cs))
    by (unfold cverify; rewrite Ecb, Ez; reflexivity).
  forward_if.
  { forward. entailer!!. apply Hret0. rewrite Hcv. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity. }
  rewrite (proj2 (Z.ltb_ge _ _)) in Hcv by lia.
  forward.
  pose proof (Byte.signed_range (Znth 0 cs)) as Rb.
  forward_if (PROP () LOCAL (temp _t'6 (Vint (if blank0 cs then Int.one else Int.zero));
              temp _t'11 (Vint (Int.repr hl)); temp _k kp; temp _hd hd;
              temp _hdlen (Vlong (Int64.repr (Zlength cs))))
              SEP (data_at shd (tarray tschar (Zlength cs)) (map Vbyte cs) hd;
                   field_at sh (Tstruct _Curl_easy noattr) [StructField _headerline; StructField _req] (Vint (Int.repr hl)) data)).
  { forward. entailer!!. unfold blank0.
    rewrite H4. reflexivity. }
  { forward. forward. entailer!!. unfold blank0.
    assert (N32 : Byte.signed (Znth 0 cs) <> 32) by (intro E; apply H4; rewrite E; reflexivity).
    rewrite (proj2 (Z.eqb_neq _ _) N32). cbn [orb].
    destruct (Z.eq_dec (Byte.signed (Znth 0 cs)) 9) as [E9|E9].
    - rewrite E9. reflexivity.
    - rewrite (proj2 (Z.eqb_neq _ _) E9).
      rewrite Int.eq_false; [reflexivity|]. intro E. apply E9.
      apply repr_inj_signed; [unfold repable_signed, Byte.min_signed, Byte.max_signed in *; simpl in Rb; rep_lia|rep_lia|exact E]. }
  forward_if (PROP () LOCAL (temp _t'7 (Vint (if andb (blank0 cs) (2 <? hl) then Int.one else Int.zero));
              temp _k kp; temp _hd hd; temp _hdlen (Vlong (Int64.repr (Zlength cs))))
              SEP (data_at shd (tarray tschar (Zlength cs)) (map Vbyte cs) hd;
                   field_at sh (Tstruct _Curl_easy noattr) [StructField _headerline; StructField _req] (Vint (Int.repr hl)) data)).
  { destruct (blank0 cs); [|exfalso; apply H4; reflexivity].
    forward. forward. entailer!!. cbn [andb].
    destruct (zlt 2 hl); [rewrite (proj2 (Z.ltb_lt _ _)) by lia|rewrite (proj2 (Z.ltb_ge _ _)) by lia]; reflexivity. }
  { destruct (blank0 cs); [exfalso; apply Int.one_not_zero; assumption|].
    forward. entailer!!. }
  forward_if (PROP (cverify cs hl = true) LOCAL ()
              SEP (data_at shd (tarray tschar (Zlength cs)) (map Vbyte cs) hd;
                   field_at sh (Tstruct _Curl_easy noattr) [StructField _headerline; StructField _req] (Vint (Int.repr hl)) data)).
  { destruct (andb (blank0 cs) (2 <? hl)) eqn:Ea.
    - forward. entailer!!.
    - exfalso. apply H4. reflexivity. }
  { destruct (andb (blank0 cs) (2 <? hl)) eqn:Ea.
    { exfalso. apply Int.one_not_zero. assumption. }
    forward_call (shd, hd, cs, 58, Zlength cs).
    rewrite sublist_same by lia.
    unfold memchr_res. destruct (findz 58 cs) as [c|] eqn:E58.
    - pose proof (findz_range 58 cs c E58).
      forward_if.
      + entailer!!. apply denote_tc_test_eq_split; [|apply valid_pointer_null].
        apply sepcon_valid_pointer1. apply vp_in; auto.
      + exfalso. destruct hd; try contradiction. discriminate.
      + forward. entailer!!.
    - forward_if.
      + dowhile0. forward. entailer!!.
      + exfalso. destruct hd; try contradiction. }
  forward. entailer!!.
Qed.

Print Assumptions body_memchr.
Print Assumptions body_Curl_verify_header.
