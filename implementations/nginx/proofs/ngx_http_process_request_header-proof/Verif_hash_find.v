(** * VST proof: ngx_hash_find (nginx-1.30.6), restructured without goto.

    The C code is [c/ngx_hash_find.c]: the original with its two [goto next]
    replaced by structured control flow (VST has no usable rule for [goto]),
    checked against the verbatim original by [scripts/hash_find_difftest.sh].
    [ngx_align_ptr] is the helper [ngx_align_ptr8], specified below. *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash VerifLib ngx_hash_find.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Notation telt := (Tstruct _ngx_hash_elt_s noattr).
Notation thash := (Tstruct _ngx_hash_s noattr).

(** ** Memory layout of a bucket (as built by [ngx_hash_init])

    An element at offset [o] of block [b]: [value] (8 bytes), [len] (2 bytes),
    then [len] name bytes at [o + 10]; the next element starts at the next
    multiple of 8.  The bucket ends with an element whose [value] is NULL. *)

Definition align8 (o : Z) : Z := (o + 7) / 8 * 8.

Definition entry := (list byte * val)%type.

Definition next_off (o : Z) (e : entry) : Z := align8 (o + 10 + Zlength (fst e)).

(** One element; [valid_pointer] on the value is the permission CompCert needs
    to test [elt->value] against NULL (the caller holds some share of each
    value object). *)
Definition head_rep (sh : share) (b : block) (o : Z) (e : entry) : mpred :=
  (field_at sh telt (DOT _value) (snd e) (Vptr b (Ptrofs.repr o)) *
   field_at sh telt (DOT _len) (Vint (Int.repr (Zlength (fst e)))) (Vptr b (Ptrofs.repr o)) *
   data_at sh (tarray tuchar (Zlength (fst e))) (map Vubyte (fst e)) (Vptr b (Ptrofs.repr (o + 10))) *
   valid_pointer (snd e))%logic.

Fixpoint bucket_rep (sh : share) (b : block) (o : Z) (es : list entry) : mpred :=
  match es with
  | [] => field_at sh telt (DOT _value) nullval (Vptr b (Ptrofs.repr o))
  | e :: r => (head_rep sh b o e * bucket_rep sh b (next_off o e) r)%logic
  end.

(** The elements already passed by the loop. *)
Fixpoint seg (sh : share) (b : block) (o : Z) (es : list entry) : mpred :=
  match es with
  | [] => emp
  | e :: r => (head_rep sh b o e * seg sh b (next_off o e) r)%logic
  end.

Fixpoint off_after (o : Z) (es : list entry) : Z :=
  match es with [] => o | e :: r => off_after (next_off o e) r end.

(** Offsets stay in range, names fit in [u_short], values are non-NULL pointers. *)
Fixpoint bucket_ok (o : Z) (es : list entry) : Prop :=
  0 <= o /\ o + 16 <= Ptrofs.max_unsigned /\
  match es with
  | [] => True
  | e :: r => Zlength (fst e) <= 65535 /\ isptr (snd e) /\ bucket_ok (next_off o e) r
  end.

(** A table: [size] buckets, each NULL or (block, offset, elements). *)
Notation cbucket := (option (block * Z * list entry)).

Definition bucket_val (x : cbucket) : val :=
  match x with None => nullval | Some (b, o, _) => Vptr b (Ptrofs.repr o) end.

Definition bucket_opt (sh : share) (x : cbucket) : mpred :=
  match x with None => emp | Some (b, o, es) => bucket_rep sh b o es end.

(** [base_aligned8 b]: the address where block [b] starts is a multiple of 8.
    CompCert's memory model gives blocks no addresses, so this is an
    uninterpreted predicate (a [Parameter]); it only links the trusted
    [ngx_align_ptr8_spec] to the table layout.  [ngx_hash_init] places the
    element area in pool memory ([ngx_memalign] / [ngx_alloc]) and aligns it to
    [ngx_cacheline_size] ([ngx_hash.c:409]). *)
Parameter base_aligned8 : block -> Prop.

Definition table_ok (tbl : list cbucket) : Prop :=
  Forall (fun x => match x with None => True
                   | Some (b, o, es) => base_aligned8 b /\ bucket_ok o es end) tbl.

(** The abstract table of [SpecHash]: names as byte values. *)
Definition conv (es : list entry) : list (list Z * val) :=
  map (fun e => (bytes (fst e), snd e)) es.

Definition to_table (tbl : list cbucket) : table val :=
  map (fun x => match x with None => None | Some (_, _, es) => Some (conv es) end) tbl.

Definition find_val (tbl : list cbucket) (key : Z) (s : list byte) : val :=
  match hash_find val (to_table tbl) key (bytes s) with Some v => v | None => nullval end.

(** ** Specifications *)

(** [ngx_align_ptr(p, sizeof(void * ))]: the macro rounds the address up to a
    multiple of 8; when block [b] starts at a multiple of 8 ([base_aligned8 b])
    that is rounding the offset up to a multiple of 8.  Trusted: CompCert has
    no semantics for masking a pointer. *)
Definition ngx_align_ptr8_spec :=
 DECLARE _ngx_align_ptr8
  WITH b : block, o : Z
  PRE [ tptr tuchar ]
    PROP (base_aligned8 b; 0 <= o; align8 o <= Ptrofs.max_unsigned)
    PARAMS (Vptr b (Ptrofs.repr o))
    SEP ()
  POST [ tptr tuchar ]
    PROP ()
    RETURN (Vptr b (Ptrofs.repr (align8 o)))
    SEP ().

Notation hash_at sh bp n h := (@data_at CompSpecs sh thash (bp, Vlong (Int64.repr n)) h).

Definition ngx_hash_find_spec :=
 DECLARE _ngx_hash_find
  WITH sh : share, h : val, bp : val, tbl : list cbucket, key : Z,
       shn : share, nm : val, s : list byte
  PRE [ tptr thash, tulong, tptr tuchar, tulong ]
    PROP (readable_share sh; readable_share shn; 0 < Zlength tbl;
          0 <= key <= Int64.max_unsigned; table_ok tbl)
    PARAMS (h; Vlong (Int64.repr key); nm; Vlong (Int64.repr (Zlength s)))
    SEP (hash_at sh bp (Zlength tbl) h;
         data_at sh (tarray (tptr telt) (Zlength tbl)) (map bucket_val tbl) bp;
         iter_sepcon (bucket_opt sh) tbl;
         data_at shn (tarray tuchar (Zlength s)) (map Vubyte s) nm)
  POST [ tptr tvoid ]
    PROP ()
    RETURN (find_val tbl key s)
    SEP (hash_at sh bp (Zlength tbl) h;
         data_at sh (tarray (tptr telt) (Zlength tbl)) (map bucket_val tbl) bp;
         iter_sepcon (bucket_opt sh) tbl;
         data_at shn (tarray tuchar (Zlength s)) (map Vubyte s) nm).

Definition Gprog : funspecs := [ngx_align_ptr8_spec].

(** ** Lemmas *)

Lemma align8_ge o : o <= align8 o.
Proof. unfold align8. pose proof (Z.mod_pos_bound (o + 7) 8). pose proof (Z.div_mod (o + 7) 8). lia. Qed.

Lemma bucket_split sh b o pre rest :
  bucket_rep sh b o (pre ++ rest) =
  (seg sh b o pre * bucket_rep sh b (off_after o pre) rest)%logic.
Proof.
  revert o. induction pre as [|e pre IH]; intro o; simpl.
  - rewrite emp_sepcon. reflexivity.
  - rewrite IH, sepcon_assoc. reflexivity.
Qed.

Lemma seg_snoc sh b o pre e :
  seg sh b o (pre ++ [e]) = (seg sh b o pre * head_rep sh b (off_after o pre) e)%logic.
Proof.
  revert o. induction pre as [|e' pre IH]; intro o; simpl.
  - rewrite sepcon_emp, emp_sepcon. reflexivity.
  - rewrite IH, sepcon_assoc. reflexivity.
Qed.

Lemma off_after_snoc o pre e : off_after o (pre ++ [e]) = next_off (off_after o pre) e.
Proof. revert o. induction pre; simpl; auto. Qed.

Lemma bucket_ok_split o pre rest : bucket_ok o (pre ++ rest) -> bucket_ok (off_after o pre) rest.
Proof. revert o. induction pre as [|e pre IH]; simpl; auto. intros o (_ & _ & _ & _ & H). auto. Qed.

Lemma bucket_ok_head o es : bucket_ok o es -> 0 <= o /\ o + 16 <= Ptrofs.max_unsigned.
Proof. destruct es; simpl; tauto. Qed.

Lemma find_bucket_app (l1 l2 : list (list Z * val)) s :
  find_bucket val (l1 ++ l2) s =
  match find_bucket val l1 s with Some v => Some v | None => find_bucket val l2 s end.
Proof.
  induction l1 as [|[n v] l1 IH]; simpl; auto.
  destruct (list_eq_dec Z.eq_dec n s); auto.
Qed.

Lemma conv_app l1 l2 : conv (l1 ++ l2) = conv l1 ++ conv l2.
Proof. apply map_app. Qed.

Lemma bytes_inj s t : bytes s = bytes t -> s = t.
Proof.
  unfold bytes. revert t. induction s as [|x s IH]; intros [|y t]; simpl; try discriminate; auto.
  intro E. injection E as Ex Es. f_equal; auto.
  rewrite <- (Byte.repr_unsigned x), <- (Byte.repr_unsigned y), Ex. reflexivity.
Qed.

(** [hash_find] on the abstract table looks in bucket [key mod size]. *)
Lemma hash_find_at tbl key s :
  0 < Zlength tbl -> 0 <= key ->
  hash_find val (to_table tbl) key s =
  match Znth (key mod Zlength tbl) tbl with
  | None => None
  | Some (_, _, es) => find_bucket val (conv es) s
  end.
Proof.
  intros Hn Hk. unfold hash_find, to_table.
  rewrite length_map, <- Zlength_correct.
  pose proof (Z.mod_pos_bound key (Zlength tbl) Hn) as Hm.
  rewrite nth_error_map.
  assert (Hl : (Z.to_nat (key mod Zlength tbl) < length tbl)%nat).
  { rewrite Zlength_correct in *. remember (key mod Z.of_nat (length tbl)) as m. lia. }
  assert (E : nth_error tbl (Z.to_nat (key mod Zlength tbl)) = Some (Znth (key mod Zlength tbl) tbl)).
  { unfold Znth. destruct (Z_lt_dec (key mod Zlength tbl) 0); [remember (key mod Zlength tbl); lia|].
    apply nth_error_nth. exact Hl. }
  rewrite E. simpl.
  destruct (Znth (key mod Zlength tbl) tbl) as [[[? ?] ?]|]; reflexivity.
Qed.

Lemma Znth_bucket_val {d : Inhabitant val} tbl k :
  0 <= k < Zlength tbl -> @Znth val d k (map bucket_val tbl) = bucket_val (Znth k tbl).
Proof. intro. rewrite Znth_map by lia. reflexivity. Qed.

Lemma value_field_valid sh v p :
  readable_share sh -> field_at sh telt (DOT _value) v p |-- valid_pointer p.
Proof.
  intro. apply field_at_valid_ptr0;
  try (apply readable_nonidentity; auto); try (simpl; lia); reflexivity.
Qed.

Lemma bucket_rep_valid sh b o es :
  readable_share sh -> bucket_rep sh b o es |-- valid_pointer (Vptr b (Ptrofs.repr o)).
Proof.
  intro. destruct es as [|e es]; cbn [bucket_rep].
  - apply value_field_valid; auto.
  - unfold head_rep. rewrite !sepcon_assoc. apply sepcon_valid_pointer1.
    apply value_field_valid; auto.
Qed.

Lemma idx_eq key n :
  0 <= key <= Int64.max_unsigned -> 0 < n <= Int64.max_unsigned ->
  Ptrofs.unsigned (Ptrofs.of_int64 (Int64.modu (Int64.repr key) (Int64.repr n))) = key mod n.
Proof.
  intros Hk Hn. pose proof (Z.mod_pos_bound key n ltac:(lia)).
  unfold Int64.modu. rewrite !Int64.unsigned_repr by rep_lia.
  unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by rep_lia.
  rewrite Ptrofs.unsigned_repr by rep_lia. reflexivity.
Qed.

(** ** The proof *)

Lemma body_ngx_hash_find : semax_body Vprog Gprog f_ngx_hash_find ngx_hash_find_spec.
Proof.
  start_function.
  rename H into Hn, H0 into Hkey, H1 into Hok.
  assert_PROP (field_compatible (tarray (tptr telt) (Zlength tbl)) [] bp) as FCb by entailer!.
  assert (Hnmax : Zlength tbl <= Int64.max_unsigned).
  { destruct FCb as (Hp & _ & Hsz & _). destruct bp; try contradiction.
    simpl in Hsz. pose proof (Ptrofs.unsigned_range i).
    rewrite Z.max_r in Hsz by lia.
    unfold Ptrofs.modulus, Ptrofs.wordsize, Wordsize_Ptrofs.wordsize in *. simpl in *.
    change (two_power_nat 64) with Int64.modulus in *. unfold Int64.max_unsigned. lia. }
  forward. forward.
  set (k := key mod Zlength tbl).
  assert (Hk : 0 <= k < Zlength tbl) by (apply Z.mod_pos_bound; lia).
  forward.
  { entailer!!. rewrite idx_eq by lia. fold k. lia. }
  { entailer!!. rewrite idx_eq by lia. fold k. rewrite Znth_bucket_val by lia.
    destruct (Znth k tbl) as [[[? ?] ?]|]; simpl; auto. }
  { entailer!!. match goal with Hz : Int64.repr (Zlength tbl) = Int64.zero |- _ =>
      apply repr_inj_unsigned64 in Hz; rep_lia end. }
  rewrite idx_eq by lia. fold k. rewrite Znth_bucket_val by lia.
  rewrite (iter_sepcon_Znth (bucket_opt sh) tbl k) by lia.
  destruct (Znth k tbl) as [[[b o] es]|] eqn:Ek.
  2: { (* NULL bucket *)
    simpl bucket_val. forward_if.
    - forward. unfold find_val. rewrite hash_find_at by lia. fold k. rewrite Ek.
      entailer!!. rewrite (iter_sepcon_Znth (bucket_opt sh) tbl k) by lia. rewrite Ek.
      simpl bucket_opt. cancel.
    - match goal with Hz : ?x <> ?x |- _ => contradiction (Hz eq_refl) end. }
  (* bucket (b, o, es) *)
  assert (Hbal : base_aligned8 b /\ bucket_ok o es).
  { unfold table_ok in Hok. rewrite Forall_forall in Hok.
    specialize (Hok (Znth k tbl) ltac:(apply Znth_In; lia)). rewrite Ek in Hok. exact Hok. }
  destruct Hbal as [Hbal Hbok].
  simpl bucket_val. simpl bucket_opt.
  forward_if (PROP () LOCAL (temp _elt (Vptr b (Ptrofs.repr o));
                    temp _hash h; temp _key (Vlong (Int64.repr key));
                    temp _name nm; temp _len (Vlong (Int64.repr (Zlength s))))
              SEP (hash_at sh bp (Zlength tbl) h;
                   data_at sh (tarray (tptr telt) (Zlength tbl)) (map bucket_val tbl) bp;
                   bucket_rep sh b o es; iter_sepcon (bucket_opt sh) (remove_Znth k tbl);
                   data_at shn (tarray tuchar (Zlength s)) (map Vubyte s) nm)).
  { apply denote_tc_test_eq_split; [|apply valid_pointer_null].
    apply sepcon_valid_pointer1, sepcon_valid_pointer1, sepcon_valid_pointer2.
    apply bucket_rep_valid; auto. }
  { match goal with Hz : false = true |- _ => discriminate Hz end. }
  { forward. entailer!!. }
  forward_loop (EX pre : list entry, EX rest : list entry,
    PROP (es = pre ++ rest; find_bucket val (conv pre) (bytes s) = None)
    LOCAL (temp _elt (Vptr b (Ptrofs.repr (off_after o pre)));
           temp _hash h; temp _key (Vlong (Int64.repr key));
           temp _name nm; temp _len (Vlong (Int64.repr (Zlength s))))
    SEP (hash_at sh bp (Zlength tbl) h;
         data_at sh (tarray (tptr telt) (Zlength tbl)) (map bucket_val tbl) bp;
         seg sh b o pre; bucket_rep sh b (off_after o pre) rest;
         iter_sepcon (bucket_opt sh) (remove_Znth k tbl);
         data_at shn (tarray tuchar (Zlength s)) (map Vubyte s) nm))
  break: (PROP (find_bucket val (conv es) (bytes s) = None)
    LOCAL ()
    SEP (hash_at sh bp (Zlength tbl) h;
         data_at sh (tarray (tptr telt) (Zlength tbl)) (map bucket_val tbl) bp;
         bucket_rep sh b o es;
         iter_sepcon (bucket_opt sh) (remove_Znth k tbl);
         data_at shn (tarray tuchar (Zlength s)) (map Vubyte s) nm)).
  - (* entry *)
    Exists (@nil entry) es. entailer!!. simpl seg. cbn [off_after]. cancel.
  - (* body *)
    Intros pre rest. rename H into Hes, H0 into Hpre.
    assert (Hrok : bucket_ok (off_after o pre) rest) by (subst es; apply bucket_ok_split; auto).
    set (o' := off_after o pre) in *.
    destruct rest as [|[nmv v] rest'].
    + (* terminator: value is NULL *)
      cbn [bucket_rep]. forward.
      forward_if.
      { match goal with Hz : isptr _ |- _ => simpl in Hz; contradiction end. }
      forward. entailer!!.
      * rewrite app_nil_r, Hpre. auto.
      * rewrite (bucket_split sh b o pre []). cbn [bucket_rep]. fold o'. cancel.
    + (* element (nmv, v) *)
      destruct Hrok as (Ho1 & Ho2 & Hl & Hv & Hrest').
      cbn [fst snd] in Hl, Hv.
      cbn [bucket_rep]. unfold head_rep. cbn [fst snd].
      Intros.
      forward.
      forward_if (True).
      { forward. entailer!!. }
      { forward. entailer!!. }
      Intros.
      forward.
      forward_if (nmv <> s).
      { (* len == elt->len: compare the bytes *)
        assert_PROP (field_compatible (tarray tuchar (Zlength s)) [] nm) as FCn by entailer!.
        assert (LENs := array_len_fits _ _ FCn).
        assert (Hlen : Zlength s = Zlength nmv).
        { match goal with Hz : Int64.eq _ _ = true |- _ => apply Int64.same_if_eq in Hz end.
          rewrite Int.unsigned_repr in H by rep_lia.
          apply repr_inj_unsigned64 in H; rep_lia. }
        assert_PROP (field_compatible (tarray tuchar (Zlength nmv)) [] (Vptr b (Ptrofs.repr (o' + 10))))
          as FCe by entailer!.
        forward_for (fun i : Z =>
          PROP (0 <= i <= Zlength s; sublist 0 i s = sublist 0 i nmv)
          LOCAL (temp _i (Vlong (Int64.repr i)); temp _t'3 (Vint (Int.repr (Zlength nmv))); temp _t'7 v;
           temp _elt (Vptr b (Ptrofs.repr o')); temp _hash h; temp _key (Vlong (Int64.repr key));
           temp _name nm; temp _len (Vlong (Int64.repr (Zlength s))))
          SEP (hash_at sh bp (Zlength tbl) h;
           data_at sh (tarray (tptr telt) (Zlength tbl)) (map bucket_val tbl) bp;
           seg sh b o pre;
           @field_at CompSpecs sh telt (DOT _value) v (Vptr b (Ptrofs.repr o'));
           @field_at CompSpecs sh telt (DOT _len) (Vint (Int.repr (Zlength nmv))) (Vptr b (Ptrofs.repr o'));
           data_at sh (tarray tuchar (Zlength nmv)) (map Vubyte nmv) (Vptr b (Ptrofs.repr (o' + 10)));
           valid_pointer v; bucket_rep sh b (next_off o' (nmv, v)) rest';
           iter_sepcon (bucket_opt sh) (remove_Znth k tbl);
           data_at shn (tarray tuchar (Zlength s)) (map Vubyte s) nm))
        continue: (fun i : Z =>
          PROP (0 <= i < Zlength s; sublist 0 (i + 1) s = sublist 0 (i + 1) nmv)
          LOCAL (temp _i (Vlong (Int64.repr i)); temp _t'3 (Vint (Int.repr (Zlength nmv))); temp _t'7 v;
           temp _elt (Vptr b (Ptrofs.repr o')); temp _hash h; temp _key (Vlong (Int64.repr key));
           temp _name nm; temp _len (Vlong (Int64.repr (Zlength s))))
          SEP (hash_at sh bp (Zlength tbl) h;
           data_at sh (tarray (tptr telt) (Zlength tbl)) (map bucket_val tbl) bp;
           seg sh b o pre;
           @field_at CompSpecs sh telt (DOT _value) v (Vptr b (Ptrofs.repr o'));
           @field_at CompSpecs sh telt (DOT _len) (Vint (Int.repr (Zlength nmv))) (Vptr b (Ptrofs.repr o'));
           data_at sh (tarray tuchar (Zlength nmv)) (map Vubyte nmv) (Vptr b (Ptrofs.repr (o' + 10)));
           valid_pointer v; bucket_rep sh b (next_off o' (nmv, v)) rest';
           iter_sepcon (bucket_opt sh) (remove_Znth k tbl);
           data_at shn (tarray tuchar (Zlength s)) (map Vubyte s) nm))
        break: (EX i : Z,
          PROP (0 <= i <= Zlength s; i = Zlength s <-> s = nmv)
          LOCAL (temp _i (Vlong (Int64.repr i)); temp _t'3 (Vint (Int.repr (Zlength nmv))); temp _t'7 v;
           temp _elt (Vptr b (Ptrofs.repr o')); temp _hash h; temp _key (Vlong (Int64.repr key));
           temp _name nm; temp _len (Vlong (Int64.repr (Zlength s))))
          SEP (hash_at sh bp (Zlength tbl) h;
           data_at sh (tarray (tptr telt) (Zlength tbl)) (map bucket_val tbl) bp;
           seg sh b o pre;
           @field_at CompSpecs sh telt (DOT _value) v (Vptr b (Ptrofs.repr o'));
           @field_at CompSpecs sh telt (DOT _len) (Vint (Int.repr (Zlength nmv))) (Vptr b (Ptrofs.repr o'));
           data_at sh (tarray tuchar (Zlength nmv)) (map Vubyte nmv) (Vptr b (Ptrofs.repr (o' + 10)));
           valid_pointer v; bucket_rep sh b (next_off o' (nmv, v)) rest';
           iter_sepcon (bucket_opt sh) (remove_Znth k tbl);
           data_at shn (tarray tuchar (Zlength s)) (map Vubyte s) nm)).
        - forward. Exists 0. entailer!!.
        - entailer!!.
        - Intros. rename a into i.
          match goal with Hz : sublist 0 i s = _ |- _ => rename Hz into Hpfx end.
          assert_PROP (offset_val i nm = field_address (tarray tuchar (Zlength s)) [ArraySubsc i] nm) as Hn1.
          { entailer!. rewrite field_address_offset by auto with field_compatible. simpl. f_equal. lia. }
          forward.
          { entailer!!. rewrite ?Znth_map by lia. simpl. rewrite Int.unsigned_repr; rep_lia. }
          assert_PROP (force_val (sem_add_ptr_long tuchar (offset_val 10 (Vptr b (Ptrofs.repr o')))
                                   (Vlong (Int64.repr i))) =
                       field_address (tarray tuchar (Zlength nmv)) [ArraySubsc i]
                         (Vptr b (Ptrofs.repr (o' + 10)))) as Hn2.
          { entailer!. rewrite field_address_offset by auto with field_compatible. simpl.
            rewrite !ptrofs_add_repr. f_equal. f_equal. lia. }
          forward.
          { entailer!!. rewrite ?Znth_map by lia. simpl. rewrite Int.unsigned_repr; rep_lia. }
          rewrite !Znth_map by lia.
          forward_if (Znth i s = Znth i nmv).
          + (* mismatch: break *)
            forward. Exists i. entailer!!. split; [lia|].
            intro E. subst nmv. contradiction.
          + forward. entailer!!.
            match goal with Hz : Byte.unsigned _ = Byte.unsigned _ |- _ =>
              rewrite <- (Byte.repr_unsigned (Znth i s)), <- (Byte.repr_unsigned (Znth i nmv)), Hz end.
            reflexivity.
          + Intros. try forward. Exists i. entailer!!.
            rewrite !(sublist_split 0 i (i + 1)) by lia. rewrite !sublist_len_1 by lia.
            rewrite Hpfx. congruence.
        - forward. Exists (a + 1). entailer!!.
        - (* test false: i == len, all bytes equal *)
          Exists a. entailer!!.
          match goal with Hz : sublist 0 a s = _ |- _ => rename Hz into Hp end.
          assert (a = Zlength s) by lia. subst a.
          rewrite sublist_same in Hp by lia. rewrite Hlen, sublist_same in Hp by lia. tauto.
        - Intros i.
          match goal with Hz : (i = Zlength s <-> s = nmv) |- _ => rename Hz into Heq end.
          forward_if (nmv <> s).
          + (* i == len: found *)
            assert (Hs : s = nmv).
            { apply Heq. match goal with Hz : Int64.eq _ _ = true |- _ => apply Int64.same_if_eq in Hz;
                 apply repr_inj_unsigned64 in Hz; rep_lia end. }
            forward. forward.
            unfold find_val. rewrite hash_find_at by lia. fold k. rewrite Ek.
            entailer!!.
            * rewrite conv_app, find_bucket_app, Hpre. simpl.
              destruct (list_eq_dec Z.eq_dec (bytes nmv) (bytes nmv)) as [_|C]; [auto|contradiction C; auto].
            * rewrite (iter_sepcon_Znth (bucket_opt sh) tbl k) by lia. rewrite Ek. cbn [bucket_opt].
              rewrite bucket_split. cbn [bucket_rep]. unfold head_rep. cbn [fst snd]. fold o'. cancel.
          + forward. entailer!!.
            match goal with Hz : Int64.repr i <> Int64.repr (Zlength s) |- _ => apply Hz end.
            f_equal. apply Heq. auto.
          + Intros. entailer!!. }
      { forward. entailer!!.
        match goal with Hz : Int64.repr _ <> _ |- _ => apply Hz end.
        rewrite Int.unsigned_repr by rep_lia. reflexivity. }
      Intros. rename H into Hne.
      forward.
      forward_call (b, o' + 10 + Zlength nmv).
      { destruct (bucket_ok_head _ _ Hrest') as (Hn1 & Hn2). unfold next_off in *. cbn [fst] in *.
        pose proof (align8_ge (o' + 10 + Zlength nmv)). pose proof (Zlength_nonneg nmv).
        repeat split; first [exact Hbal | lia]. }
      forward. forward.
      Exists (pre ++ [(nmv, v)]) rest'. entailer!!.
      * split; [rewrite <- app_assoc; reflexivity|].
        split; [|rewrite off_after_snoc; reflexivity].
        rewrite conv_app, find_bucket_app, Hpre. simpl.
        destruct (list_eq_dec Z.eq_dec (bytes nmv) (bytes s)) as [E|]; [|reflexivity].
        apply bytes_inj in E. contradiction.
      * rewrite seg_snoc, off_after_snoc. unfold head_rep. cbn [fst snd]. fold o'. cancel.
  - (* after the loop: return NULL *)
    forward.
    unfold find_val. rewrite hash_find_at by lia. fold k. rewrite Ek.
    entailer!!.
    * match goal with Hz : find_bucket _ _ _ = None |- _ => rewrite Hz end. auto.
    * rewrite (iter_sepcon_Znth (bucket_opt sh) tbl k) by lia. rewrite Ek.
      cbn [bucket_opt]. cancel.
Qed.

(** ** End to end: with the key [ngx_hash_val] and a table as built by
    [ngx_hash_init], the C function returns exactly the stored value. *)

Lemma to_table_nonempty tbl : 0 < Zlength tbl -> to_table tbl <> [].
Proof.
  intros H E. apply (f_equal (@length _)) in E. unfold to_table in E.
  rewrite length_map in E. rewrite Zlength_correct in H. simpl in E. lia.
Qed.

Corollary find_val_present tbl s v :
  0 < Zlength tbl -> well_formed val (to_table tbl) ->
  In (bytes s, v) (entries val (to_table tbl)) ->
  find_val tbl (ngx_hash_val (bytes s)) s = v.
Proof.
  intros Hn Hw Hin. unfold find_val.
  rewrite (proj2 (hash_find_correct val _ _ _ (to_table_nonempty _ Hn) Hw) Hin). reflexivity.
Qed.

Corollary find_val_absent tbl s :
  0 < Zlength tbl -> well_formed val (to_table tbl) ->
  (forall v, ~ In (bytes s, v) (entries val (to_table tbl))) ->
  find_val tbl (ngx_hash_val (bytes s)) s = nullval.
Proof.
  intros Hn Hw Hab. unfold find_val.
  rewrite (hash_find_absent val _ _ (to_table_nonempty _ Hn) Hw Hab). reflexivity.
Qed.
