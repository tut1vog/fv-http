(** * VST proof: ngx_http_parse_header_line (nginx-1.31.10), restructured
    without [goto] in [c/ngx_http_parse_header_line.c]. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecHash SpecHeader VerifLib ngx_http_parse_header_line.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Notation treq := (Tstruct _ngx_http_request_s noattr).
Notation tbuf := (Tstruct _ngx_buf_s noattr).
(** [data_at] with explicit [CompSpecs]: inference fails under [EX]. *)
Notation dat := (@data_at CompSpecs).

(** ** The static [lowcase] table and the "HTTP" literal *)

Definition vb (z : Z) : val := Vint (Int.repr z).

(** The initializer of [lowcase] in the C is [lowcase_table]. *)
Lemma lowcase_init :
  gvar_init v_lowcase = map (fun z => Init_int8 (Int.repr z)) lowcase_table.
Proof. reflexivity. Qed.

Definition http_lit : list byte := map Byte.repr [72; 84; 84; 80; 0].

Lemma http_lit_init :
  gvar_init v___stringlit_1 = map (fun b => Init_int8 (Int.repr (Byte.signed b))) http_lit.
Proof. reflexivity. Qed.

(** ** strncmp (libc; specified, not verified) *)

(** [strncmp(a, b, n) == 0]: equal up to [n] bytes or up to a common NUL. *)
Fixpoint strncmp_eq (n : nat) (a b : list Z) : bool :=
  match n with
  | O => true
  | S n' =>
      match a, b with
      | x :: a', y :: b' => (x =? y) && ((x =? 0) || strncmp_eq n' a' b')
      | _, _ => false
      end
  end.

(** The first argument may point into an array [l1] at offset [o1]. *)
Definition strncmp_spec :=
 DECLARE _strncmp
  WITH sh1 : share, b1 : val, l1 : list byte, o1 : Z,
       sh2 : share, p2 : val, l2 : list byte, n : Z
  PRE [ tptr tschar, tptr tschar, tulong ]
    PROP (readable_share sh1; readable_share sh2;
          0 <= o1; 0 <= n; o1 + n <= Zlength l1; n <= Zlength l2)
    PARAMS (offset_val o1 b1; p2; Vlong (Int64.repr n))
    SEP (data_at sh1 (tarray tuchar (Zlength l1)) (map Vubyte l1) b1;
         data_at sh2 (tarray tschar (Zlength l2)) (map Vbyte l2) p2)
  POST [ tint ]
    EX v : int,
    PROP (v = Int.zero <->
          strncmp_eq (Z.to_nat n) (bytes (sublist o1 (o1 + n) l1))
                                  (bytes (sublist 0 n l2)) = true)
    RETURN (Vint v)
    SEP (data_at sh1 (tarray tuchar (Zlength l1)) (map Vubyte l1) b1;
         data_at sh2 (tarray tschar (Zlength l2)) (map Vbyte l2) p2).

(** ** The contract *)

(** Fields of [*r] the function does not change except through the model:
    [upstream], and the values of [invalid_header] and of the four pointers
    before the call. *)
Record fixed := Fx { f_up : val; f_inv : val; f_hns : val; f_hne : val; f_hvs : val; f_hve : val }.

Definition opt_ptr (buf : val) (o : option Z) (v0 : val) : val :=
  match o with Some k => offset_val k buf | None => v0 end.
Definition opt_int (o : option Z) (v0 : val) : val :=
  match o with Some z => vb z | None => v0 end.

(** The fields of [*r] the function reads or writes, one [field_at] each,
    with [state], [header_hash], [lowcase_index] = [stv], [hv], [iv] and
    the other written fields from [m].  [*r] is the [ngx_http_request_t] of
    [clight/_shared/ngx_http_shim.h] (UL, 47 fields), shared with the
    caller: the contract owns these 10 fields and leaves the others (and the
    padding) to the caller's frame.  Before UL the unit had its own
    10-field struct and the contract held all of it with one [data_at]. *)
Definition req_at (shr : share) (fx : fixed) (buf : val) (stv hv iv : Z) (m : pm) (r : val)
    : list mpred :=
  [ field_at shr treq (DOT _upstream) (f_up fx) r;
    field_at shr treq (DOT _invalid_header) (opt_int (inv m) (f_inv fx)) r;
    field_at shr treq (DOT _state) (Vlong (Int64.repr stv)) r;
    field_at shr treq (DOT _header_hash) (Vlong (Int64.repr hv)) r;
    field_at shr treq (DOT _lowcase_index) (Vlong (Int64.repr iv)) r;
    field_at shr treq (DOT _lowcase_header) (map vb (lc m)) r;
    field_at shr treq (DOT _header_name_start) (opt_ptr buf (hns m) (f_hns fx)) r;
    field_at shr treq (DOT _header_name_end) (opt_ptr buf (hne m) (f_hne fx)) r;
    field_at shr treq (DOT _header_start) (opt_ptr buf (hvs m) (f_hvs fx)) r;
    field_at shr treq (DOT _header_end) (opt_ptr buf (hve m) (f_hve fx)) r ].

(** [b->pos] and [b->last], the two fields of [*b] the function uses
    (before UL the unit's [ngx_buf_t] had only these two). *)
Definition buf_at (shb : share) (p l : val) (b : val) : list mpred :=
  [ field_at shb tbuf (DOT _pos) p b; field_at shb tbuf (DOT _last) l b ].

(** What the call stores in [r->state], [header_hash], [lowcase_index]
    and [b->pos]. *)
Definition out_state (o : out) (st0 : pst) : Z :=
  match o with
  | OAgain m => pst_code (st m) | ODone _ _ | OHDone _ _ => 0 | OInval _ => pst_code st0
  end.
Definition out_hash (o : out) (h0 : Z) : Z :=
  match o with OAgain m | ODone _ m => hsh m | _ => h0 end.
Definition out_idx (o : out) (i0 : Z) : Z :=
  match o with OAgain m | ODone _ m => idx m | _ => i0 end.
Definition out_pos (o : out) (pos n : Z) : Z :=
  match o with OAgain _ => n | ODone k _ | OHDone k _ => k + 1 | OInval _ => pos end.

Definition is_up (v : val) : bool := if eq_dec v nullval then false else true.

Definition phl (s : list byte) (pos au : Z) (fx : fixed) (st0 : pst) (h0 i0 : Z)
  (lc0 : list byte) (hs0 : Z) : out :=
  parse (negb (au =? 0)) (is_up (f_up fx)) (bytes s) pos (init st0 h0 i0 (bytes lc0) hs0).

(** Contract.  [buf .. buf + |s|) is readable and [b->last = buf + |s|],
    [b->pos = buf + pos]; [*r] and [*b] are writable; [r->upstream] is NULL
    or a valid pointer.  If the saved state is [sw_name], then
    [lowcase_index < 32] and [header_name_start] points into the buffer at
    or before [b->pos] (nginx keeps it there when it moves the buffer).
    [|s| > 0] only so that [p < b->last] is defined when the buffer is empty
    (CompCert needs the pointers to be in an allocated block); any nginx
    buffer has [b->start] before [b->pos].
    Postcondition: the result, [*r] and [b->pos] are given by [phl]; the
    buffer and the tables are unchanged. *)
Definition ngx_http_parse_header_line_spec :=
 DECLARE _ngx_http_parse_header_line
  WITH shr : share, shb : share, shs : share, shl : share,
       r : val, b : val, buf : val, s : list byte, pos : Z, au : Z,
       fx : fixed, st0 : pst, h0 : Z, i0 : Z, lc0 : list byte, hs0 : Z, gv : globals
  PRE [ tptr treq, tptr tbuf, tulong ]
    PROP (writable_share shr; writable_share shb; readable_share shs; readable_share shl;
          0 <= pos <= Zlength s; 0 < Zlength s;
          0 <= au <= Int64.max_unsigned; 0 <= h0 <= Int64.max_unsigned;
          0 <= i0 <= Int64.max_unsigned; Zlength lc0 = 32;
          st0 = SName -> 0 <= i0 < 32 /\ f_hns fx = offset_val hs0 buf /\ 0 <= hs0 <= pos;
          is_pointer_or_null (f_up fx))
    PARAMS (r; b; Vlong (Int64.repr au))
    GLOBALS (gv)
    SEP (fold_right_sepcon (req_at shr fx buf (pst_code st0) h0 i0 (init st0 h0 i0 (bytes lc0) hs0) r);
         field_at shb tbuf (DOT _pos) (offset_val pos buf) b;
         field_at shb tbuf (DOT _last) (offset_val (Zlength s) buf) b;
         data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) buf;
         data_at shl (tarray tuchar 256) (map vb lowcase_table) (gv _lowcase);
         data_at Ers (tarray tschar 5) (map Vbyte http_lit) (gv ___stringlit_1);
         valid_pointer (f_up fx))
  POST [ tlong ]
    PROP ()
    RETURN (Vlong (Int64.repr (ret_code (phl s pos au fx st0 h0 i0 lc0 hs0))))
    SEP (fold_right_sepcon
           (req_at shr fx buf (out_state (phl s pos au fx st0 h0 i0 lc0 hs0) st0)
                              (out_hash (phl s pos au fx st0 h0 i0 lc0 hs0) h0)
                              (out_idx (phl s pos au fx st0 h0 i0 lc0 hs0) i0)
                              (out_m (phl s pos au fx st0 h0 i0 lc0 hs0)) r);
         field_at shb tbuf (DOT _pos)
           (offset_val (out_pos (phl s pos au fx st0 h0 i0 lc0 hs0) pos (Zlength s)) buf) b;
         field_at shb tbuf (DOT _last) (offset_val (Zlength s) buf) b;
         data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) buf;
         data_at shl (tarray tuchar 256) (map vb lowcase_table) (gv _lowcase);
         data_at Ers (tarray tschar 5) (map Vbyte http_lit) (gv ___stringlit_1);
         valid_pointer (f_up fx)).

Definition Gprog : funspecs := [strncmp_spec].

(** ** Pure lemmas *)

Lemma lowc_range c : 0 <= c <= 255 -> 0 <= lowc c <= 255.
Proof.
  unfold lowc. intro.
  destruct (Z.leb_spec 65 c), (Z.leb_spec c 90); simpl; try lia;
  destruct (Z.leb_spec 97 c), (Z.leb_spec c 122), (Z.leb_spec 48 c), (Z.leb_spec c 57),
           (Z.eqb_spec c 45); simpl; lia.
Qed.

Lemma Znth_lowcase c : 0 <= c < 256 -> Znth c lowcase_table = lowc c.
Proof.
  intro. unfold lowcase_table. rewrite Znth_map.
  2: rewrite Zlength_map, Zlength_correct, length_seq; simpl; lia.
  rewrite Znth_map by (rewrite Zlength_correct, length_seq; simpl; lia).
  f_equal. rewrite <- nth_Znth by (rewrite Zlength_correct, length_seq; simpl; lia).
  rewrite seq_nth by lia. lia.
Qed.

Lemma Zlength_lowcase : Zlength lowcase_table = 256.
Proof. reflexivity. Qed.

Lemma strncmp_http a :
  Zlength a = 4 ->
  (strncmp_eq 4 a [72; 84; 84; 80] = true <-> a = [72; 84; 84; 80]).
Proof.
  intro H. assert (L : length a = 4%nat) by (rewrite Zlength_correct in H; lia). clear H.
  destruct a as [|x0 [|x1 [|x2 [|x3 [|x4 a]]]]]; simpl in L; try lia.
  simpl. destruct (Z.eqb_spec x0 72), (Z.eqb_spec x1 84), (Z.eqb_spec x2 84),
                (Z.eqb_spec x3 80); subst; simpl;
  split; intro E; try discriminate; try congruence; auto.
Qed.

Lemma upd_upd_Znth (l : list Z) i x :
  0 <= i < Zlength l -> upd l i x = upd_Znth i l x.
Proof.
  intro. unfold upd. rewrite upd_Znth_unfold by lia.
  rewrite sublist_firstn, sublist_skip by lia. reflexivity.
Qed.

Lemma Zlength_upd (l : list Z) i x : 0 <= i < Zlength l -> Zlength (upd l i x) = Zlength l.
Proof. intro. rewrite upd_upd_Znth by auto. apply upd_Znth_Zlength. lia. Qed.

Lemma slice_sublist (s : list Z) h len :
  0 <= h -> 0 <= len -> h + len <= Zlength s -> slice s h len = sublist h (h + len) s.
Proof.
  intros. unfold slice, sublist. rewrite firstn_skipn_comm, <- Z2Nat.inj_add by lia. reflexivity.
Qed.

(** The loop's bookkeeping: [lowcase_header] stays 32 bytes; in [sw_name],
    [i < 32] and [header_name_start] is a known offset at or before [k]. *)
Definition ok (k : Z) (m : pm) : Prop :=
  Zlength (lc m) = 32 /\
  (st m = SName -> 0 <= idx m < 32 /\ exists h, hns m = Some h /\ 0 <= h <= k).

(** Splitting [run]. *)
Definition lift (k : Z) (r : res) : out :=
  match r with
  | RCont m => OAgain m | RDone m => ODone k m | RHDone m => OHDone k m | RInval m => OInval m
  end.

Lemma run_app au up s k l1 l2 m :
  run au up s k (l1 ++ l2) m =
  match run au up s k l1 m with
  | OAgain m' => run au up s (k + Z.of_nat (length l1)) l2 m'
  | o => o
  end.
Proof.
  revert k m. induction l1 as [|c l1 IH]; intros k m; simpl.
  - rewrite Z.add_0_r. reflexivity.
  - destruct (step au up s k c m); try reflexivity.
    rewrite IH. destruct (run au up s (k + 1) l1 m0); try reflexivity.
    f_equal. lia.
Qed.

Lemma run_next au up s pos k m0 m :
  0 <= pos <= k -> k < Zlength s ->
  run au up s pos (sublist pos k s) m0 = OAgain m ->
  run au up s pos (sublist pos (k + 1) s) m0 = lift k (step au up s k (Znth k s) m).
Proof.
  intros Hk Hn Hr. rewrite (sublist_split pos k (k + 1)) by lia.
  rewrite sublist_len_1 by lia. rewrite run_app, Hr.
  rewrite <- Zlength_correct, Zlength_sublist by lia.
  replace (pos + (k - pos)) with k by lia.
  simpl. destruct (step au up s k (Znth k s) m); reflexivity.
Qed.

Lemma parse_full au up s pos m0 :
  0 <= pos <= Zlength s ->
  parse au up s pos m0 = run au up s pos (sublist pos (Zlength s) s) m0.
Proof. intro. unfold parse. rewrite sublist_skip by lia. reflexivity. Qed.

(** A call that stops at offset [k] stops there for the whole buffer. *)
Lemma parse_stop au up s pos k m0 o :
  0 <= pos <= k -> k < Zlength s ->
  run au up s pos (sublist pos (k + 1) s) m0 = o ->
  (forall m, o <> OAgain m) ->
  parse au up s pos m0 = o.
Proof.
  intros Hk Hn Hr Ho. rewrite parse_full by lia.
  rewrite (sublist_split pos (k + 1) (Zlength s)) by lia.
  rewrite run_app, Hr. destruct o; auto. exfalso. eapply Ho. reflexivity.
Qed.

Lemma init_ok st0 h0 i0 lc0 hs0 pos :
  Zlength lc0 = 32 -> (st0 = SName -> 0 <= i0 < 32 /\ 0 <= hs0 <= pos) ->
  ok pos (init st0 h0 i0 lc0 hs0).
Proof.
  intros Hl Hn. split; auto. simpl. intro E. subst. destruct Hn as [Hi Hh]; auto.
  split; auto. exists hs0. auto.
Qed.

(** [ngx_hash(key, c)] on [ngx_uint_t] is [hstep] modulo 2^64. *)
Lemma hstep_repr k c :
  Int64.add (Int64.mul (Int64.repr k) (Int64.repr 31)) (Int64.repr c) =
  Int64.repr (hstep k c).
Proof.
  unfold hstep, Int64.add, Int64.mul.
  apply Int64.eqm_samerepr.
  apply Int64.eqm_add; [|apply Int64.eqm_sym, Int64.eqm_unsigned_repr].
  eapply Int64.eqm_trans; [apply Int64.eqm_sym, Int64.eqm_unsigned_repr|].
  apply Int64.eqm_mult; [apply Int64.eqm_sym, Int64.eqm_unsigned_repr|].
  rewrite Int64.unsigned_repr by rep_lia. apply Int64.eqm_refl.
Qed.

Lemma add64_repr a b : Int64.add (Int64.repr a) (Int64.repr b) = Int64.repr (a + b).
Proof.
  unfold Int64.add. apply Int64.eqm_samerepr.
  apply Int64.eqm_add; apply Int64.eqm_sym, Int64.eqm_unsigned_repr.
Qed.

Lemma map_upd (l : list Z) i x :
  0 <= i < Zlength l -> map vb (upd l i x) = upd_Znth i (map vb l) (vb x).
Proof. intro. rewrite upd_upd_Znth by auto. rewrite upd_Znth_map. reflexivity. Qed.

Lemma step_ok au up s k c m m' :
  0 <= k -> ok k m -> step au up s k c m = RCont m' -> ok (k + 1) m'.
Proof.
  intros Hk [Hl Hn] H. destruct m as [q hh ii ll iv a1 a2 a3 a4]. simpl in *.
  unfold step in H; simpl in H.
  destruct q; simpl in H;
  repeat match type of H with
  | context [if ?b then _ else _] => destruct b
  end; inversion H; subst; clear H; unfold ok; simpl.
  all: try match goal with Hn : SName = SName -> _ |- _ =>
         destruct (Hn eq_refl) as (Hi & h & Eh & Hh) end.
  all: (split; [try (rewrite Zlength_upd; lia); auto | intro E; try discriminate]).
  all: split; [try apply Z.mod_pos_bound; lia | eexists; split; [eassumption || reflexivity | lia]].
Qed.

Lemma typed_true_uchar z : 0 <= z <= 255 -> typed_true tuchar (Vint (Int.repr z)) -> z <> 0.
Proof.
  intros R H E. subst. unfold typed_true in H. simpl in H. discriminate.
Qed.

Lemma typed_false_uchar z : 0 <= z <= 255 -> typed_false tuchar (Vint (Int.repr z)) -> z = 0.
Proof.
  intros R H. unfold typed_false in H. simpl in H.
  destruct (Int.eq (Int.repr z) Int.zero) eqn:E; try discriminate.
  apply Int.same_if_eq in E. apply repr_inj_unsigned in E; rep_lia.
Qed.

Lemma typed_true_ulong z :
  0 <= z <= Int64.max_unsigned -> typed_true tulong (Vlong (Int64.repr z)) -> z <> 0.
Proof.
  intros R H E. subst. unfold typed_true in H. simpl in H. discriminate.
Qed.

Lemma typed_false_ulong z :
  0 <= z <= Int64.max_unsigned -> typed_false tulong (Vlong (Int64.repr z)) -> z = 0.
Proof.
  intros R H. unfold typed_false in H. simpl in H.
  destruct (Int64.eq (Int64.repr z) Int64.zero) eqn:E; try discriminate.
  apply Int64.same_if_eq in E. apply repr_inj_unsigned64 in E; rep_lia.
Qed.

Lemma and31 x :
  0 <= x <= Int64.max_unsigned ->
  Int64.and (Int64.repr x) (Int64.repr 31) = Int64.repr (x mod 32).
Proof.
  intro. unfold Int64.and. rewrite !Int64.unsigned_repr by rep_lia.
  change 31 with (Z.ones 5). rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma land31 x : 0 <= x -> Z.land x (32 - 1) = x mod 32.
Proof. intro. change (32 - 1) with (Z.ones 5). apply Z.land_ones. lia. Qed.

Lemma up_cast v :
  is_pointer_or_null v ->
  force_val (sem_cast (tptr (Tstruct _ngx_http_upstream_s noattr)) tbool v) =
  Vint (if is_up v then Int.one else Int.zero).
Proof.
  intro H. destruct v; try contradiction; unfold is_up.
  - simpl in H. subst. reflexivity.
  - rewrite if_false by discriminate. reflexivity.
Qed.

(** ** Pointer comparisons within the buffer *)

Lemma buf_wvp sh n l buf k :
  readable_share sh -> 0 < n -> 0 <= k <= n ->
  dat sh (tarray tuchar n) l buf |-- weak_valid_pointer (offset_val k buf).
Proof.
  intros. eapply derives_trans; [apply data_at_memory_block|].
  replace (sizeof (tarray tuchar n)) with n by (simpl; lia).
  apply memory_block_weak_valid_pointer; try lia. apply readable_nonidentity; auto.
Qed.

Lemma test_order_offsets P buf k1 k2 :
  isptr buf ->
  P |-- weak_valid_pointer (offset_val k1 buf) ->
  P |-- weak_valid_pointer (offset_val k2 buf) ->
  P |-- denote_tc_test_order (offset_val k1 buf) (offset_val k2 buf).
Proof.
  intros Hp H1 H2. destruct buf; try contradiction.
  unfold denote_tc_test_order, test_order_ptrs. simpl.
  unfold sameblock. simpl. destruct (peq b b) as [E|C]; [|congruence]. simpl.
  apply andp_right; auto.
Qed.

Lemma cmp_lt_buf n buf k1 k2 :
  field_compatible (tarray tuchar n) [] buf -> 0 <= k1 <= n -> 0 <= k2 <= n ->
  sem_cmp_pp Clt (offset_val k1 buf) (offset_val k2 buf) = Some (bool2val (k1 <? k2)).
Proof.
  intros (Hp & _ & Hsz & _) ? ?. destruct buf; try contradiction.
  simpl in Hsz. pose proof (Ptrofs.unsigned_range i).
  unfold sem_cmp_pp. simpl. rewrite dec_eq_true. simpl.
  unfold Ptrofs.ltu. rewrite Z.mul_1_l, Z.max_r in Hsz by lia.
  rewrite !Ptrofs.add_unsigned.
  rewrite (Ptrofs.unsigned_repr k1), (Ptrofs.unsigned_repr k2) by rep_lia.
  rewrite !Ptrofs.unsigned_repr by rep_lia.
  destruct (zlt _ _), (Z.ltb_spec k1 k2); try lia; reflexivity.
Qed.

Lemma sub_buf n buf k h :
  field_compatible (tarray tuchar n) [] buf -> 0 <= h <= k -> k <= n ->
  sem_sub_pp tuchar (offset_val k buf) (offset_val h buf) = Some (Vlong (Int64.repr (k - h))).
Proof.
  intros (Hp & _ & Hsz & _) ? ?. destruct buf; try contradiction.
  simpl in Hsz. rewrite Z.mul_1_l, Z.max_r in Hsz by lia. pose proof (Ptrofs.unsigned_range i).
  unfold sem_sub_pp. simpl. rewrite dec_eq_true. simpl.
  f_equal. unfold Vptrofs. simpl. f_equal.
  change (Ptrofs.repr 1) with Ptrofs.one.
  rewrite Ptrofs.divs_one by (unfold Ptrofs.zwordsize, Ptrofs.wordsize, Wordsize_Ptrofs.wordsize; simpl; lia).
  unfold Ptrofs.sub. rewrite !Ptrofs.add_unsigned.
  rewrite (Ptrofs.unsigned_repr k), (Ptrofs.unsigned_repr h) by rep_lia.
  rewrite !Ptrofs.unsigned_repr by rep_lia.
  unfold Ptrofs.to_int64. rewrite Ptrofs.unsigned_repr by rep_lia. f_equal. lia.
Qed.

Lemma eval_sub_buf n buf k h :
  field_compatible (tarray tuchar n) [] buf -> 0 <= h <= k -> k <= n ->
  eval_binop Osub (tptr tuchar) (tptr tuchar) (offset_val k buf) (offset_val h buf) =
  Vlong (Int64.repr (k - h)).
Proof. intros. unfold eval_binop. simpl. rewrite (sub_buf n) by auto. reflexivity. Qed.

Lemma samebase_buf P buf k h :
  isptr buf ->
  P |-- denote_tc_samebase (offset_val k buf) (offset_val h buf) &&
        !! isptr (offset_val k buf) && !! isptr (offset_val h buf).
Proof.
  intro Hp. destruct buf; try contradiction. unfold denote_tc_samebase. simpl.
  repeat apply andp_right; apply prop_right; auto.
  destruct (peq b b); [reflexivity | congruence].
Qed.

Lemma eq4_cast z :
  0 <= z <= Int64.max_unsigned ->
  force_val (sem_cast tint tbool (eval_binop Oeq tlong tint (Vlong (Int64.repr z)) (Vint (Int.repr 4)))) =
  Vint (if z =? 4 then Int.one else Int.zero).
Proof.
  intro. unfold eval_binop. simpl. unfold Int64.eq.
  change (Int64.unsigned (Int64.repr (Int.signed (Int.repr 4)))) with 4.
  rewrite Int64.unsigned_repr by rep_lia.
  destruct (zeq z 4), (Z.eqb_spec z 4); try lia; reflexivity.
Qed.

Lemma eq0_cast v :
  force_val (sem_cast tint tbool (eval_binop Oeq tint tint (Vint v) (Vint (Int.repr 0)))) =
  Vint (if Int.eq v Int.zero then Int.one else Int.zero).
Proof.
  unfold eval_binop. simpl. change (Int.repr 0) with Int.zero.
  destruct (Int.eq v Int.zero); reflexivity.
Qed.

(** The IIS check: [ngx_strncmp(header_name_start, "HTTP", 4) == 0]. *)
Lemma http_check s h v :
  0 <= h -> h + 4 <= Zlength s ->
  (v = Int.zero <->
   strncmp_eq (Z.to_nat 4) (bytes (sublist h (h + 4) s)) (bytes (sublist 0 4 http_lit)) = true) ->
  Int.eq v Int.zero =
  (if list_eq_dec Z.eq_dec (slice (bytes s) h 4) [72; 84; 84; 80] then true else false).
Proof.
  intros H0 H1 Hv.
  rewrite slice_sublist by (unfold bytes; rewrite ?Zlength_map; lia).
  change (bytes (sublist 0 4 http_lit)) with [72; 84; 84; 80] in Hv.
  unfold bytes in *. rewrite sublist_map. change (Z.to_nat 4) with 4%nat in Hv.
  rewrite strncmp_http in Hv by (rewrite ?Zlength_map, Zlength_sublist; lia).
  destruct (list_eq_dec Z.eq_dec _ _) as [E|E].
  - apply Hv in E. subst. reflexivity.
  - destruct (Int.eq_dec v Int.zero) as [Z|Z].
    + exfalso. apply E, Hv, Z.
    + apply Int.eq_false. exact Z.
Qed.

(** [P1 * .. * Pn |-- weak_valid_pointer (buf + k)] from the buffer. *)
Ltac wvp_buf :=
  repeat first [ apply sepcon_weak_valid_pointer2; apply buf_wvp; [auto | lia | lia]
               | apply sepcon_weak_valid_pointer1 ].

(** ** The proof *)

(** Keep [simpl] from unfolding the 256-entry table. *)
Opaque lowcase_table.

(** [*r]'s and [*b]'s fields as separate items of [SEP]. *)
Ltac ro := unfold req_at, buf_at in *; cbn [app] in *.

Lemma sep_open (P : list Prop) (Q : list localdef) (L R : list mpred) (A : mpred) :
  A = fold_right_sepcon L ->
  PROPx P (LOCALx Q (SEPx (A :: R))) = PROPx P (LOCALx Q (SEPx (L ++ R))).
Proof.
  intros ->. unfold PROPx, LOCALx, SEPx. extensionality rho.
  rewrite fold_right_sepcon_app. reflexivity.
Qed.

(** The loop's [continue] assertion: the byte at [k] has been consumed. *)
Definition CONT shr shb shs shl r b buf s pos au fx st0 h0 i0 lc0 hs0 gv : environ -> mpred :=
  EX k : Z, EX m : pm,
  PROPx [pos <= k < Zlength s;
        run (negb (au =? 0)) (is_up (f_up fx)) (bytes s) pos (sublist pos (k + 1) (bytes s))
            (init st0 h0 i0 (bytes lc0) hs0) = OAgain m;
        ok (k + 1) m]
  (LOCALx [temp _p (offset_val k buf); temp _state (Vint (Int.repr (pst_code (st m))));
         temp _hash (Vlong (Int64.repr (hsh m))); temp _i (Vlong (Int64.repr (idx m)));
         gvars gv; temp _r r; temp _b b; temp _allow_underscores (Vlong (Int64.repr au))]
  (SEPx (req_at shr fx buf (pst_code st0) h0 i0 m r ++
        buf_at shb (offset_val pos buf) (offset_val (Zlength s) buf) b ++
      [dat shs (tarray tuchar (Zlength s)) (map Vubyte s) buf;
       dat shl (tarray tuchar 256) (map vb lowcase_table) (gv _lowcase);
       dat Ers (tarray tschar 5) (map Vbyte http_lit) (gv ___stringlit_1);
       valid_pointer (f_up fx)]))).

(** Turn comparison facts in hypotheses into [Z] facts. *)
Ltac zhyps :=
  repeat match goal with
  | H : context [Int64.unsigned (Int64.repr ?x)] |- _ => rewrite (Int64.unsigned_repr x) in H by rep_lia
  | H : context [Int.unsigned (Int.repr ?x)] |- _ => rewrite (Int.unsigned_repr x) in H by rep_lia
  | H : context [Int.signed (Int.repr ?x)] |- _ => rewrite (Int.signed_repr x) in H by rep_lia
  | H : context [Int.zero_ext 8 (Int.repr ?x)] |- _ => rewrite (ze8 x) in H by rep_lia
  | H : Int.repr ?a = Int.repr ?b |- _ =>
      apply repr_inj_unsigned in H; [|rep_lia|rep_lia]
  | H : Int.repr ?a <> Int.repr ?b |- _ =>
      let E := fresh in assert (E : a <> b) by (intro; subst; apply H; reflexivity); clear H
  | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H; destruct H
  | H : (_ && _)%bool = false |- _ => apply andb_false_iff in H; destruct H
  | H : (_ || _)%bool = true |- _ => apply orb_true_iff in H; destruct H
  | H : (_ || _)%bool = false |- _ => apply orb_false_iff in H; destruct H
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  | H : (_ =? _) = false |- _ => apply Z.eqb_neq in H
  end.

(** [t = lowcase[ch]; c = (u_char) t;] *)
Ltac load_low c :=
  forward;
  [ entailer!!; rewrite Znth_lowcase by lia; unfold vb; simpl;
    pose proof (lowc_range c ltac:(lia)); rewrite Int.unsigned_repr; rep_lia
  | rewrite Znth_lowcase by lia; unfold vb;
    forward; rewrite ze8 by (apply lowc_range; lia) ].

(** Learn [z <> 0] / [z = 0] from [if (z)]. *)
Ltac truth :=
  repeat match goal with
  | H : typed_true tuchar (Vint (Int.repr ?z)) |- _ =>
      apply typed_true_uchar in H; [|first [apply lowc_range; lia | lia]]
  | H : typed_false tuchar (Vint (Int.repr ?z)) |- _ =>
      apply typed_false_uchar in H; [|first [apply lowc_range; lia | lia]]
  | H : typed_true tulong (Vlong (Int64.repr ?z)) |- _ => apply typed_true_ulong in H; [|lia]
  | H : typed_false tulong (Vlong (Int64.repr ?z)) |- _ => apply typed_false_ulong in H; [|lia]
  | H : Int64.repr ?z = Int64.zero |- _ => apply repr_inj_unsigned64 in H; [|rep_lia|rep_lia]
  | H : Int.repr ?z = Int.zero |- _ =>
      apply repr_inj_unsigned in H; [|first [apply lowc_range; lia | rep_lia] | rep_lia]
  end.

(** Prove [step .. = r] from the facts collected along the C branch. *)
Ltac solve_step :=
  repeat match goal with X := _ |- _ => subst X end;
  unfold step; match goal with E : st _ = _ |- _ => rewrite E end;
  zhyps;
  repeat match goal with
  | H : ?b = true |- context [?b] => progress rewrite H
  | H : ?b = false |- context [?b] => progress rewrite H
  end;
  rewrite ?andb_false_r, ?andb_true_r;
  zdec; try congruence.

(** Compute the fields of a model state built with the setters. *)
Ltac simpl_m :=
  cbn [hsh idx lc inv hns hne hvs hve st first push reset set_st set_inv set_hns
       set_hne set_hvs set_hve opt_int opt_ptr];
  repeat match goal with E : st ?m = _ |- context [st ?m] => rewrite E end;
  repeat match goal with E : hns ?m = _ |- context [hns ?m] => rewrite E end;
  cbn [hsh idx lc inv hns hne hvs hve st first push reset set_st set_inv set_hns
       set_hne set_hvs set_hve opt_int opt_ptr pst_code];
  rewrite ?ze8 by (first [apply lowc_range; lia | lia]);
  rewrite ?map_upd by lia.

(** Leftover equalities between C values and model values. *)
Ltac fix_vals :=
  unfold vb, hstep in *;
  repeat match goal with
  | |- context [Int.unsigned (Int.repr ?x)] => rewrite (Int.unsigned_repr x) by rep_lia
  end;
  repeat match goal with
  | |- context [Int.signed (Int.repr ?x)] => rewrite (Int.signed_repr x) by rep_lia
  end;
  rewrite ?add64_repr, ?hstep_repr;
  rewrite ?and31 by rep_lia; rewrite ?land31 by lia;
  rewrite ?(Int64.unsigned_repr (idx _)) by rep_lia;
  try reflexivity;
  try (f_equal; f_equal; lia);
  try (apply derives_refl'; repeat f_equal; lia).

(** [break] out of the switch: the loop continues with state [m']. *)
Ltac cont_gen brk m' :=
  match goal with Hn : run _ _ _ _ _ _ = lift ?k (step ?au ?up ?s ?k ?c ?m) |- _ =>
    let Hs := fresh "Hs" in
    assert (Hs : step au up s k c m = RCont m') by solve_step;
    rewrite Hs in Hn; simpl lift in Hn;
    (match brk with true => forward | false => idtac end);
    unfold CONT; Exists k m'; ro; simpl_m;
    entailer!!;
    [ first [ solve [eapply step_ok; [lia | eassumption | exact Hs]]
            | split; [eapply step_ok; [lia | eassumption | exact Hs] | fix_vals]
            | fix_vals ] .. ]
  end.
Ltac cont m' := cont_gen true m'.
(** Establish [CONT] without leaving the switch (an [if] joins first). *)
Ltac cont0 m' := cont_gen false m'.

(** [return ..] from inside the loop: the step result is [R]. *)
Ltac stop R :=
  match goal with Hn : run _ _ _ _ _ _ = lift ?k (step ?au ?up ?s ?k ?c ?m) |- _ =>
    let Hs := fresh "Hs" in let Hp := fresh "Hp" in
    assert (Hs : step au up s k c m = R) by solve_step;
    match goal with Hst : context [phl _ _ _ _ _ _ _ _ _] |- _ =>
      pose proof (Hst (lift k R)) as Hp end;
    rewrite Hs in Hp; specialize (Hp eq_refl);
    let Hq := fresh "Hq" in
    assert (Hq : forall m', lift k R <> OAgain m') by (simpl; let E := fresh in intros ? E; discriminate E);
    specialize (Hp Hq); clear Hq;
    repeat forward;
    rewrite Hp; unfold out_state, out_hash, out_idx, out_pos, out_m, ret_code, lift;
    ro; cbn [fold_right_sepcon]; simpl_m; entailer!!; fix_vals
  end.

(** [forward_if] on [if (..) t = ..; else t = ..;]: the post is the current
    precondition plus [temp x v]. *)
Ltac fif x v :=
  match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?R))) _ _ =>
    forward_if (PROPx P (LOCALx (temp x v :: Q) (SEPx R)))
  end.

(** A hypothesis [a <> b] with [a] and [b] equal by computation. *)
Ltac kill_ne :=
  try solve [exfalso; match goal with H : ?a <> ?b |- _ => apply H; reflexivity end];
  try solve [match goal with H : context [if ?b then Int.one else _] |- _ =>
    let Eb := fresh "Eb" in
    destruct b eqn:Eb; simpl in Eb; zhyps; try lia; try discriminate;
    try (exfalso; apply H; reflexivity);
    try (exfalso; apply Int.one_not_zero; exact H) end].

(** [if (..) t = 1; else t = (tbool) ..;] with [t] = [bexp]. *)
Ltac fifb x bexp :=
  fif x (Vint (if bexp then Int.one else Int.zero));
  [ forward; entailer!!; unfold bool2val; zhyps; zdec; kill_ne
  | forward; entailer!!; unfold bool2val; zhyps; zdec; kill_ne
  | idtac ].

(** After [if (t)] on [t = (if b then 1 else 0)]: learn [b]. *)
Ltac bool_branch :=
  match goal with
  | H : context [if ?b then Int.one else _] |- _ =>
      let E := fresh "Eb" in
      destruct b eqn:E; try discriminate; try contradiction;
      try (exfalso; apply H; reflexivity); clear H
  end.

(** After the inner [switch (ch)], [break] out of the outer one. *)
Ltac after_inner :=
  unfold CONT; let k' := fresh "k'" in let m' := fresh "m'" in
  Intros k' m'; forward; Exists k' m'; ro; entailer!!.

(** Discharge the switch cases that cannot be taken. *)
Ltac kill_cases :=
  try (exfalso; lia);
  try match goal with NE : ?x <> ?x |- _ => contradiction (NE eq_refl) end.


Lemma body_ngx_http_parse_header_line :
  semax_body Vprog Gprog f_ngx_http_parse_header_line ngx_http_parse_header_line_spec.
Proof.
  start_function.
  set (n := Zlength s) in *.
  set (bs := bytes s).
  set (AU := negb (au =? 0)).
  set (UP := is_up (f_up fx)).
  set (m0 := init st0 h0 i0 (bytes lc0) hs0).
  assert (Hbs : Zlength bs = n) by (subst bs n; unfold bytes; apply Zlength_map).
  rewrite (sep_open _ _ (req_at _ _ _ _ _ _ _ _)) by reflexivity.
  ro.
  forward. forward. forward. forward. forward.
  rewrite Int64.unsigned_repr by (destruct st0; simpl; rep_lia).
  assert_PROP (field_compatible (tarray tuchar n) [] buf) as FCb by entailer!.
  assert (Pbuf : isptr buf) by (destruct FCb; auto).
  assert (LEN := array_len_fits _ _ FCb).
  forward_loop (EX k : Z, EX m : pm,
    PROPx [pos <= k <= n; run AU UP bs pos (sublist pos k bs) m0 = OAgain m; ok k m]
  (LOCALx [temp _p (offset_val k buf); temp _state (Vint (Int.repr (pst_code (st m))));
           temp _hash (Vlong (Int64.repr (hsh m))); temp _i (Vlong (Int64.repr (idx m)));
           gvars gv; temp _r r; temp _b b; temp _allow_underscores (Vlong (Int64.repr au))]
  (SEPx (req_at shr fx buf (pst_code st0) h0 i0 m r ++
          buf_at shb (offset_val pos buf) (offset_val n buf) b ++
         [dat shs (tarray tuchar n) (map Vubyte s) buf;
          dat shl (tarray tuchar 256) (map vb lowcase_table) (gv _lowcase);
          dat Ers (tarray tschar 5) (map Vbyte http_lit) (gv ___stringlit_1);
          valid_pointer (f_up fx)]))))
  continue: (CONT shr shb shs shl r b buf s pos au fx st0 h0 i0 lc0 hs0 gv)
  break: (EX m : pm,
    PROPx [run AU UP bs pos (sublist pos n bs) m0 = OAgain m; ok n m]
  (LOCALx [temp _p (offset_val n buf); temp _state (Vint (Int.repr (pst_code (st m))));
           temp _hash (Vlong (Int64.repr (hsh m))); temp _i (Vlong (Int64.repr (idx m)));
           gvars gv; temp _r r; temp _b b; temp _allow_underscores (Vlong (Int64.repr au))]
  (SEPx (req_at shr fx buf (pst_code st0) h0 i0 m r ++
          buf_at shb (offset_val pos buf) (offset_val n buf) b ++
         [dat shs (tarray tuchar n) (map Vubyte s) buf;
          dat shl (tarray tuchar 256) (map vb lowcase_table) (gv _lowcase);
          dat Ers (tarray tschar 5) (map Vbyte http_lit) (gv ___stringlit_1);
          valid_pointer (f_up fx)])))).
  - Exists pos m0. ro. entailer!!.
    rewrite sublist_nil. split; [reflexivity|]. apply init_ok.
    + unfold bytes. rewrite Zlength_map. auto.
    + intro E. destruct (H5 E) as (? & ? & ?). auto.
  - Intros k m. rename H7 into Hk, H8 into Hrun, H9 into Hok.
    pose proof Hok as [Hlc Hnm].
    ro.
    forward.
    forward_if.
    { apply test_order_offsets; [auto | wvp_buf | wvp_buf]. }
    2: { rewrite (cmp_lt_buf n) in H7 by (auto; lia).
         destruct (Z.ltb_spec k n); [unfold typed_false in H7; simpl in H7; discriminate|].
         forward. Exists m. replace k with n in * by lia. ro. entailer!!. }
    rewrite (cmp_lt_buf n) in H7 by (auto; lia).
    destruct (Z.ltb_spec k n) as [Hkn|]; [|unfold typed_true in H7; simpl in H7; discriminate].
    clear H7.
    assert_PROP (offset_val k buf = field_address (tarray tuchar n) [ArraySubsc k] buf) as Hpk.
    { entailer!. rewrite field_address_offset by auto with field_compatible. simpl. f_equal. lia. }
    forward.
    { entailer!!. unfold Vubyte. simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
    rewrite Znth_map by lia. unfold Vubyte.
    remember (Byte.unsigned (Znth k s)) as c eqn:Ec.
    assert (Hc : 0 <= c <= 255) by (subst c; rep_lia).
    assert (Hcz : Znth k bs = c) by (subst c bs; unfold bytes; rewrite Znth_map; auto; lia).
    forward.
    rewrite ze8 by lia.
    assert (Hnext : run AU UP bs pos (sublist pos (k + 1) bs) m0 = lift k (step AU UP bs k c m)).
    { rewrite <- Hcz. apply run_next; auto; lia. }
    assert (Hstop : forall o, lift k (step AU UP bs k c m) = o -> (forall m', o <> OAgain m') ->
                    phl s pos au fx st0 h0 i0 lc0 hs0 = o).
    { intros o E Ho. unfold phl. fold bs AU UP m0.
      apply (parse_stop _ _ _ _ k); auto; try lia. rewrite Hnext; auto. }
    clear Ec Hcz.
    assert (Hcl : 0 <= c < Zlength lowcase_table) by (rewrite Zlength_lowcase; lia).
    pose proof (lowc_range c ltac:(lia)) as Hlr.
    destruct (st m) eqn:Est; simpl pst_code.
    1: { forward_if; kill_cases.
         forward. forward.
         forward_if (CONT shr shb shs shl r b buf s pos au fx st0 h0 i0 lc0 hs0 gv).
         - forward. forward. cont (set_st SHAlmost (set_hve k (set_inv 0 (set_hns k m)))).
         - forward. stop (RHDone (set_hve k (set_inv 0 (set_hns k m)))).
         - zhyps. forward.
           load_low c.
           forward_if.
           { truth. forward. forward. forward.
             cont (first (lowc c) (set_st SName (set_inv 0 (set_hns k m)))). }
           truth.
           forward_if.
           { forward_if (CONT shr shb shs shl r b buf s pos au fx st0 h0 i0 lc0 hs0 gv).
             { truth. forward. forward. forward.
               cont0 (first c (set_st SName (set_inv 0 (set_hns k m)))). }
             { truth. forward. forward. forward.
               cont0 (reset (set_st SName (set_inv 0 (set_hns k m)))). }
             after_inner. }
           zhyps.
           fifb _t'1 (orb (c <=? 32) (c =? 127)).
           fifb _t'2 (orb (orb (c <=? 32) (c =? 127)) (c =? 58)).
           forward_if.
           { bool_branch. forward.
             stop (RInval (set_hve k (set_st SName (set_inv 0 (set_hns k m))))). }
           { bool_branch. forward. forward. forward.
             cont (reset (set_st SName (set_inv 0 (set_hns k m)))). }
         - after_inner. }
    1: { (* sw_name *)
         destruct (Hnm eq_refl) as (Hi & h & Eh & Hh).
         forward_if; kill_cases.
         load_low c.
         forward_if.
         { truth. forward. forward. forward. forward. forward.
           cont (push (lowc c) m). }
         truth.
         forward_if.
         { forward_if (CONT shr shb shs shl r b buf s pos au fx st0 h0 i0 lc0 hs0 gv).
           { truth. forward. forward. forward. forward. forward. cont0 (push c m). }
           { truth. forward. cont0 (set_inv 1 m). }
           after_inner. }
         zhyps.
         forward_if.
         { forward. forward. cont (set_st SSpBefore (set_hne k m)). }
         zhyps.
         fif _t'5 (Vint (if andb (c =? 47) UP then Int.one else Int.zero)).
         { forward. forward. entailer!!. rewrite up_cast by auto. zhyps. try subst c. reflexivity. }
         { forward. entailer!!. zhyps. zdec. }
         fif _t'6 (Vint (if andb (andb (c =? 47) UP) (k - h =? 4) then Int.one else Int.zero)).
         { forward.
           { entailer!!. rewrite Eh. simpl. destruct buf; try contradiction. simpl. auto. }
           rewrite Eh. simpl opt_ptr.
           forward.
           { go_lower. apply samebase_buf; auto. }
           rewrite (eval_sub_buf n) by (auto; lia).
           rewrite eq4_cast by rep_lia.
           bool_branch. drop_LOCAL 1%nat. rewrite Eh. simpl opt_ptr. apply ENTAIL_refl. }
         { forward. entailer!!. bool_branch. reflexivity. }
         fif _t'7 (Vint (if andb (andb (c =? 47) UP) (http_line bs k m) then Int.one else Int.zero)).
         { bool_branch. zhyps.
           forward.
           { entailer!!. rewrite Eh. simpl. destruct buf; try contradiction. simpl. auto. }
           rewrite Eh. simpl opt_ptr.
           forward_call (shs, buf, s, h, Ers, gv ___stringlit_1, http_lit, 4).
           { change (Zlength http_lit) with 5. split; lia. }
           Intros v.
           forward.
           assert (B : ((c =? 47) && UP)%bool = true)
             by (apply andb_true_iff; split; [apply Z.eqb_eq|]; auto).
           assert (EQ : bool2val (Int.eq v (Int.repr 0)) =
                        Vint (if andb (andb (c =? 47) UP) (http_line bs k m)
                              then Int.one else Int.zero)).
           { change (Int.repr 0) with Int.zero.
             rewrite (http_check s h v) by (first [assumption | lia]).
             unfold http_line. rewrite Eh, B.
             replace (k - h =? 4) with true by (symmetry; apply Z.eqb_eq; lia).
             simpl. fold bs.
             destruct (list_eq_dec Z.eq_dec _ _); reflexivity. }
           rewrite EQ. rewrite Eh. simpl opt_ptr. entailer!!. }
         { forward. entailer!!. bool_branch. unfold http_line. rewrite Eh.
           rewrite andb_assoc.
           match goal with E : ((c =? 47) && UP && (k - h =? 4))%bool = false |- _ =>
             rewrite E end.
           reflexivity. }
         forward_if.
         { bool_branch. forward. cont (set_st SIgnore m). }
         { bool_branch.
           fifb _t'9 (orb (c <=? 32) (c =? 127)).
           forward_if.
           { bool_branch. forward. stop (RInval (set_hve k m)). }
           { bool_branch. forward.
             cont (set_inv 1 m). } } }
    1: { (* sw_space_before_value *)
         forward_if; kill_cases.
         forward_if (CONT shr shb shs shl r b buf s pos au fx st0 h0 i0 lc0 hs0 gv).
         - cont m.
         - forward. forward. forward. cont (set_st SAlmost (set_hve k (set_hvs k m))).
         - forward. forward. stop (RDone (set_hve k (set_hvs k m))).
         - forward. stop (RInval (set_hve k m)).
         - zhyps. forward. forward. cont (set_st SValue (set_hvs k m)).
         - after_inner. }
    1: { (* sw_value *)
         forward_if; kill_cases.
         forward_if (CONT shr shb shs shl r b buf s pos au fx st0 h0 i0 lc0 hs0 gv).
         - forward. forward. cont (set_st SSpAfter (set_hve k m)).
         - forward. forward. cont (set_st SAlmost (set_hve k m)).
         - forward. stop (RDone (set_hve k m)).
         - forward. stop (RInval (set_hve k m)).
         - zhyps. cont m.
         - after_inner. }
    1: { (* sw_space_after_value *)
         forward_if; kill_cases.
         forward_if (CONT shr shb shs shl r b buf s pos au fx st0 h0 i0 lc0 hs0 gv).
         - cont m.
         - forward. cont (set_st SAlmost m).
         - stop (RDone m).
         - forward. stop (RInval (set_hve k m)).
         - zhyps. forward. cont (set_st SValue m).
         - after_inner. }
    1: { (* sw_ignore_line *)
         forward_if; kill_cases.
         forward_if (CONT shr shb shs shl r b buf s pos au fx st0 h0 i0 lc0 hs0 gv).
         - forward. cont (set_st SStart m).
         - zhyps. cont m.
         - after_inner. }
    1: { (* sw_almost_done *)
         forward_if; kill_cases.
         forward_if (CONT shr shb shs shl r b buf s pos au fx st0 h0 i0 lc0 hs0 gv).
         - stop (RDone m).
         - cont m.
         - zhyps. stop (RInval m).
         - after_inner. }
    1: { (* sw_header_almost_done *)
         forward_if; kill_cases.
         forward_if (CONT shr shb shs shl r b buf s pos au fx st0 h0 i0 lc0 hs0 gv).
         - stop (RHDone m).
         - zhyps. stop (RInval m). }

  - (* p++ *)
    unfold CONT. Intros k m. forward.
    Exists (k + 1) m. ro. entailer!!.
  - Intros m. rename H7 into Hrun, H8 into Hok.
    assert (Hp : phl s pos au fx st0 h0 i0 lc0 hs0 = OAgain m).
    { unfold phl. fold bs AU UP m0. rewrite parse_full by lia. rewrite Hbs. exact Hrun. }
    ro. repeat forward.
    rewrite Hp; unfold out_state, out_hash, out_idx, out_pos, out_m, ret_code.
    ro; cbn [fold_right_sepcon].
    rewrite Int.signed_repr by (destruct (st m); simpl; rep_lia).
    entailer!!.
Qed.
