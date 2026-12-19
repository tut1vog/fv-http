(** * VST proofs: ngx_strlow and ngx_http_validate_host (nginx-1.30.6). *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecHost HostProps VerifLib ngx_http_host_extract.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Notation tstr := (Tstruct _ngx_str_s noattr).
Notation tpool := (Tstruct _ngx_pool_s noattr).
(** [*host = { len, data }] (explicit [CompSpecs]: inference fails under [EX]). *)
Notation host_at sh len dat p := (@data_at CompSpecs sh tstr (len, dat) p).

(** ** Specifications *)

(** ngx_pnalloc is not verified: it returns NULL or a fresh writable block
    of [n] bytes (owned by the pool; never freed individually). *)
Definition ngx_pnalloc_spec :=
 DECLARE _ngx_pnalloc
  WITH pool : val, n : Z
  PRE [ tptr tpool, tulong ]
    PROP (0 <= n <= Int64.max_unsigned)
    PARAMS (pool; Vlong (Int64.repr n))
    SEP ()
  POST [ tptr tvoid ]
    EX q : val,
    PROP ()
    RETURN (q)
    SEP (if eq_dec q nullval then emp else data_at_ Tsh (tarray tuchar n) q).

Definition ngx_strlow_spec :=
 DECLARE _ngx_strlow
  WITH shd : share, shs : share, dst : val, src : val, s : list byte, n : Z
  PRE [ tptr tuchar, tptr tuchar, tulong ]
    PROP (writable_share shd; readable_share shs; 0 <= n <= Zlength s)
    PARAMS (dst; src; Vlong (Int64.repr n))
    SEP (data_at_ shd (tarray tuchar n) dst;
         data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) src)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at shd (tarray tuchar n) (lowered n s) dst;
         data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) src).

(** ** ngx_strlow *)

Definition Gprog_strlow : funspecs := [ngx_strlow_spec].

Lemma body_ngx_strlow : semax_body Vprog Gprog_strlow f_ngx_strlow ngx_strlow_spec.
Proof.
  start_function.
  assert_PROP (field_compatible (tarray tuchar (Zlength s)) [] src) as FCs by entailer!.
  assert (LEN := array_len_fits _ _ FCs).
  assert_PROP (field_compatible (tarray tuchar n) [] dst) as FCd by entailer!.
  forward_loop (EX k : Z,
    PROP (0 <= k <= n)
    LOCAL (temp _dst (offset_val k dst); temp _src (offset_val k src);
           temp _n (Vlong (Int64.repr (n - k))))
    SEP (data_at shd (tarray tuchar n)
           (lowered k s ++ Zrepeat Vundef (n - k)) dst;
         data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) src))
  break: (PROP ()
    LOCAL ()
    SEP (data_at shd (tarray tuchar n) (lowered n s) dst;
         data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) src)).
  - Exists 0. entailer!!.
    unfold lowered. rewrite sublist_nil. simpl. rewrite data_at__eq. apply derives_refl.
  - Intros k. forward_if.
    + assert (Hk : k < n).
      { assert (k <> n); [|lia]. intro E; subst. apply H1. f_equal. f_equal. lia. }
      set (c := Byte.unsigned (Znth k s)).
      assert (Hc : 0 <= c <= 255) by (subst c; rep_lia).
      assert_PROP (offset_val k src =
                   field_address (tarray tuchar (Zlength s)) [ArraySubsc k] src) as Hsrc.
      { entailer!. rewrite field_address_offset by auto with field_compatible.
        simpl. f_equal. lia. }
      assert_PROP (offset_val k dst =
                   field_address (tarray tuchar n) [ArraySubsc k] dst) as Hdst.
      { entailer!. rewrite field_address_offset by auto with field_compatible.
        simpl. f_equal. lia. }
      load_byte.
      rewrite Znth_map by lia. unfold Vubyte. fold c.
      forward_if (PROP ()
        LOCAL (temp _t'1 (Vint (if is_upper c then Int.one else Int.zero));
               temp _dst (offset_val k dst); temp _src (offset_val k src);
               temp _n (Vlong (Int64.repr (n - k))))
        SEP (data_at shd (tarray tuchar n) (lowered k s ++ Zrepeat Vundef (n - k)) dst;
             data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) src)).
      { load_byte.
        rewrite Znth_map by lia. unfold Vubyte. fold c.
        forward. entailer!!. unfold is_upper, bool2val. zdec. }
      { forward. entailer!!. unfold is_upper. zdec. }
      forward_if (PROP ()
        LOCAL (temp _t'2 (vlow c);
               temp _dst (offset_val k dst); temp _src (offset_val k src);
               temp _n (Vlong (Int64.repr (n - k))))
        SEP (data_at shd (tarray tuchar n) (lowered k s ++ Zrepeat Vundef (n - k)) dst;
             data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) src)).
      { load_byte.
        rewrite Znth_map by lia. unfold Vubyte. fold c.
        forward. entailer!!.
        destruct (is_upper c) eqn:U; [|contradiction].
        unfold vlow, tolower. rewrite U.
        unfold is_upper in U. rewrite andb_true_iff, !Z.leb_le in U.
        rewrite or32_upper by lia. reflexivity. }
      { load_byte.
        rewrite Znth_map by lia. unfold Vubyte. fold c.
        forward. entailer!!.
        destruct (is_upper c) eqn:U; [discriminate|].
        unfold vlow, tolower. rewrite U. reflexivity. }
      forward.
      forward. forward. forward.
      Exists (k + 1). entailer!!.
      * replace (n - (k + 1)) with (n - k - 1) by lia; reflexivity.
      * rewrite !ze8 by (apply tolower_range; lia). fold (vlow c).
        unfold data_at. apply derives_refl'. f_equal.
        rewrite lowered_snoc by lia.
        rewrite upd_Znth_app2 by (rewrite Zlength_lowered, Zlength_Zrepeat; lia).
        rewrite Zlength_lowered by lia. rewrite Z.sub_diag.
        replace (n - k) with (1 + (n - (k + 1))) by lia.
        rewrite <- Zrepeat_app by lia. change (Zrepeat Vundef 1) with [Vundef].
        rewrite upd_Znth_app1 by (rewrite Zlength_cons; simpl; lia).
        rewrite upd_Znth0. rewrite <- app_assoc. reflexivity.
    + forward. entailer!!.
      assert (k = n).
      { assert (Int64.repr (n - k) = Int64.zero) by (apply H1).
        apply repr_inj_unsigned64 in H2; rep_lia. }
      subst. rewrite Z.sub_diag, Zrepeat_0, app_nil_r. auto.
  - forward.
Qed.

(** ** ngx_http_validate_host *)

(** [*portp], when [portp] is not NULL. *)
Definition port_at (sh : share) (portp : val) (v : val) : mpred :=
  if eq_dec portp nullval then emp else data_at sh tushort v portp.

(** Does the C take the [if (alloc)] branch? *)
Definition does_alloc (alloc : Z) (up : bool) : bool := negb (alloc =? 0) || up.

(** Results, as functions of [host_model] and of [q], the pointer returned
    by [ngx_pnalloc] (irrelevant when nothing is allocated). *)
Definition vh_ret (m : option (Z * Z * bool)) (alloc : Z) (q : val) : Z :=
  match m with
  | None => NGX_DECLINED
  | Some (_, _, up) =>
      if does_alloc alloc up then (if eq_dec q nullval then NGX_ERR else NGX_OK)
      else NGX_OK
  end.

(** New contents of [*host]: (len, data). *)
Definition vh_host (m : option (Z * Z * bool)) (n : Z) (d : val) (alloc : Z) (q : val)
  : val * val :=
  match m with
  | None => (Vlong (Int64.repr n), d)
  | Some (h, _, up) =>
      if does_alloc alloc up then
        (if eq_dec q nullval then (Vlong (Int64.repr n), nullval)
         else (Vlong (Int64.repr h), q))
      else (Vlong (Int64.repr h), d)
  end.

(** The lowercased copy in the pool, if one was made. *)
Definition vh_buf (m : option (Z * Z * bool)) (s : list byte) (alloc : Z) (q : val)
  : mpred :=
  match m with
  | Some (h, _, up) =>
      if does_alloc alloc up then
        (if eq_dec q nullval then emp
         else data_at Tsh (tarray tuchar h) (lowered h s) q)
      else emp
  | None => emp
  end.

(** New contents of [*portp]. *)
Definition vh_port (m : option (Z * Z * bool)) (alloc : Z) (q : val) (pv : val) : val :=
  match m with
  | Some (_, p, up) =>
      if does_alloc alloc up then
        (if eq_dec q nullval then pv else Vint (Int.repr p))
      else Vint (Int.repr p)
  | None => pv
  end.

(** Contract.  Precondition: [host->data] points to [n = |s|] readable bytes
    with [n < SIZE_MAX] (any real object), [*host] is writable, [portp] is
    NULL or points to a writable [in_port_t].
    Postcondition: the result, [*host], [*portp] and the pool block are
    exactly as given by [host_model]; [s] is unchanged.  VST additionally
    guarantees no undefined behaviour (no out-of-bounds access, no signed
    overflow in [port * 10 + d]). *)
Definition ngx_http_validate_host_spec :=
 DECLARE _ngx_http_validate_host
  WITH shh : share, shs : share, shp : share, host : val, d : val, s : list byte,
       portp : val, pv : val, pool : val, alloc : Z
  PRE [ tptr tstr, tptr tushort, tptr tpool, tulong ]
    PROP (writable_share shh; readable_share shs; writable_share shp;
          Zlength s < Int64.max_unsigned; 0 <= alloc <= Int64.max_unsigned)
    PARAMS (host; portp; pool; Vlong (Int64.repr alloc))
    SEP (data_at shh tstr (Vlong (Int64.repr (Zlength s)), d) host;
         data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) d;
         port_at shp portp pv)
  POST [ tlong ]
    EX q : val,
    PROP ()
    RETURN (Vlong (Int64.repr (vh_ret (host_model (bytes s)) alloc q)))
    SEP (data_at shh tstr (vh_host (host_model (bytes s)) (Zlength s) d alloc q) host;
         data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) d;
         vh_buf (host_model (bytes s)) s alloc q;
         port_at shp portp (vh_port (host_model (bytes s)) alloc q pv)).

Definition Gprog : funspecs := [ngx_pnalloc_spec; ngx_strlow_spec].

(** *** Glue between [run] on prefixes and the loop index *)

Lemma length_sublist0 {A} i (l : list A) :
  0 <= i <= Zlength l -> Z.of_nat (length (sublist 0 i l)) = i.
Proof. intro. rewrite <- Zlength_correct, Zlength_sublist; lia. Qed.

Lemma run_next bs n i a :
  0 <= i < Zlength bs -> run 0 (sublist 0 i bs) (init n) = Some a ->
  run 0 (sublist 0 (i + 1) bs) (init n) = step i (Znth i bs) a.
Proof.
  intros Hi Hr. rewrite (sublist_split 0 i (i + 1)) by lia.
  rewrite sublist_len_1 by lia. rewrite run_snoc, Hr.
  rewrite length_sublist0 by lia. reflexivity.
Qed.

Lemma run_none bs i a :
  0 <= i < Zlength bs -> run 0 (sublist 0 i bs) (init (Zlength bs)) = Some a ->
  step i (Znth i bs) a = None -> host_model bs = None.
Proof.
  intros Hi Hr Hs. unfold host_model. rewrite <- Zlength_correct.
  assert (E : bs = sublist 0 (i + 1) bs ++ sublist (i + 1) (Zlength bs) bs)
    by (rewrite <- sublist_split by lia; rewrite sublist_same by lia; reflexivity).
  rewrite E at 1. rewrite run_prefix_none; auto.
  rewrite run_next with (a := a); auto.
Qed.

Lemma run_full bs n :
  run 0 (sublist 0 (Zlength bs) bs) (init n) = run 0 bs (init n).
Proof. rewrite sublist_same by lia. reflexivity. Qed.

(** [x == y - 1] on [size_t], for [x] and [y] in [0, n] with [n < SIZE_MAX]. *)
Lemma eq_minus1 x y :
  0 <= x < Int64.max_unsigned -> 0 <= y <= Int64.max_unsigned ->
  (Int64.repr x = Int64.sub (Int64.repr y) (Int64.repr 1) <-> x = y - 1).
Proof.
  intros Hx Hy. unfold Int64.sub. rewrite !Int64.unsigned_repr by rep_lia.
  split; [|intros ->; reflexivity].
  intro E. destruct (Z.eq_dec y 0).
  - subst. exfalso. apply (f_equal Int64.unsigned) in E.
    rewrite Int64.unsigned_repr in E by rep_lia.
    change (Int64.unsigned (Int64.repr (0 - 1))) with Int64.max_unsigned in E. lia.
  - apply repr_inj_unsigned64 in E; rep_lia.
Qed.

Lemma eq_minus1' x y :
  0 <= x < Int64.max_unsigned -> 0 <= y <= Int64.max_unsigned ->
  (Int64.repr x = Int64.repr (y - 1) <-> x = y - 1).
Proof.
  intros Hx Hy. rewrite <- (eq_minus1 x y) by lia.
  unfold Int64.sub. rewrite !Int64.unsigned_repr by rep_lia. reflexivity.
Qed.

Lemma ze16 c : 0 <= c <= 65535 -> Int.zero_ext 16 (Int.repr c) = Int.repr c.
Proof.
  intro. apply Int.same_bits_eq. intros k Hk.
  rewrite Int.bits_zero_ext by lia.
  destruct (zlt k 16); auto.
  rewrite Int.testbit_repr by auto.
  symmetry. apply (Z.bits_above_log2 c k); [lia|].
  destruct (Z.eq_dec c 0); [subst; simpl; lia|].
  assert (Z.log2 c < 16) by (apply Z.log2_lt_pow2; simpl; lia). lia.
Qed.

Definition alloc_v (a : acc) (alloc : Z) : Z := if up a then 1 else alloc.

(** The loop's [continue] assertion at index [i]. *)
Definition CONT shh shs shp host d s portp pv pool alloc (i : Z) : environ -> mpred :=
  EX a : acc,
    PROP (0 <= i < Zlength s;
          run 0 (sublist 0 (i + 1) (bytes s)) (init (Zlength s)) = Some a;
          acc_ok (Zlength s) a)
    LOCAL (temp _i (Vlong (Int64.repr i));
           temp _state (Vint (Int.repr (hst_code (st a))));
           temp _dot_pos (Vlong (Int64.repr (dot a)));
           temp _host_len (Vlong (Int64.repr (hl a)));
           temp _port (Vlong (Int64.repr (port a)));
           temp _alloc (Vlong (Int64.repr (alloc_v a alloc)));
           temp _h d; temp _host host; temp _portp portp; temp _pool pool)
    SEP (host_at shh (Vlong (Int64.repr (Zlength s))) d host;
         data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) d;
         port_at shp portp pv).

(** Turn boolean comparison facts in hypotheses into [Z] facts. *)
Ltac zhyps :=
  repeat match goal with
  | H : context [Int64.signed (Int64.repr ?x)] |- _ => rewrite (Int64.signed_repr x) in H by rep_lia
  | H : context [Int.signed (Int.repr ?x)] |- _ => rewrite (Int.signed_repr x) in H by rep_lia
  | H : context [Int64.unsigned (Int64.repr ?x)] |- _ => rewrite (Int64.unsigned_repr x) in H by rep_lia
  | H : context [Int.unsigned (Int.repr ?x)] |- _ => rewrite (Int.unsigned_repr x) in H by rep_lia
  | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H; destruct H
  | H : (_ && _)%bool = false |- _ => apply andb_false_iff in H; destruct H
  | H : (_ || _)%bool = true |- _ => apply orb_true_iff in H; destruct H
  | H : (_ || _)%bool = false |- _ => apply orb_false_iff in H; destruct H
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  | H : (_ =? _) = false |- _ => apply Z.eqb_neq in H
  end.

(** After [if (t)] on [t = (if b then 1 else 0)]: learn [b]. *)
Ltac bool_branch :=
  match goal with
  | H : context [if ?b then Int.one else _] |- _ =>
      let E := fresh "Eb" in
      destruct b eqn:E; try discriminate; try contradiction;
      try (exfalso; apply H; reflexivity); clear H
  end.

(** From [Int.repr (hst_code (st a)) = Int.repr k], learn [st a]. *)
Ltac state_eq :=
  match goal with H : Int.repr (hst_code (st ?a)) = Int.repr _ |- _ =>
    assert (0 <= hst_code (st a) <= 4) by (destruct (st a); simpl; lia);
    apply repr_inj_unsigned in H; try rep_lia;
    destruct (st a); simpl in H; congruence
  end.

(** Discharge the switch cases that cannot be taken. *)
Ltac kill_cases :=
  try (exfalso; lia);
  try match goal with NE : ?x <> ?x |- _ => contradiction (NE eq_refl) end.

Ltac unfold_preds :=
  repeat match goal with
  | H : context [is_upper _] |- _ => unfold is_upper in H
  | H : context [is_lower _] |- _ => unfold is_lower in H
  | H : context [is_digit _] |- _ => unfold is_digit in H
  | H : context [is_punct _] |- _ => unfold is_punct, punct in H; simpl existsb in H
  end.

Ltac unfold_model :=
  unfold step, name_step, lit_step, dot_step, set_st, set_up, set_hl, set_dot,
         set_port, is_upper, is_lower, is_digit, is_punct, punct.

(** Prove [step i c a = r] from the facts collected along the C branch. *)
Ltac solve_step :=
  unfold_preds; unfold_model;
  repeat match goal with E : st _ = _ |- _ => rewrite E end;
  simpl; zhyps; zdec; try congruence.

(** [break] out of the switch: the loop continues with state [a']. *)
Ltac cont_ i c a a' :=
  let Hs := fresh "Hs" in
  assert (Hs : step i c a = Some a') by solve_step;
  forward; Exists i; unfold CONT; Exists a'; entailer!!;
  try match goal with Hn : run _ _ _ = step i c a |- _ => rewrite Hn end;
  repeat split; try exact Hs;
  try (eapply step_ok; [| |eassumption|exact Hs]; lia);
  unfold alloc_v, set_st, set_up, set_hl, set_dot, set_port; simpl;
  repeat match goal with E : st _ = _ |- _ => rewrite E end;
  try reflexivity.
Ltac cont a' :=
  match goal with Hn : run _ _ _ = step ?i ?c ?a |- _ => cont_ i c a a' end.

(** [return NGX_DECLINED]: the model rejects. *)
Ltac decline :=
  forward; Exists nullval;
  match goal with Hn : step _ _ _ = None -> _ |- _ => rewrite Hn by solve_step end;
  unfold vh_ret, vh_host, vh_buf, vh_port; entailer!!.

(** [case '.']: [if (dot_pos == i - 1) return NGX_DECLINED; dot_pos = i; break;] *)
Ltac dot_case i a a' :=
  forward_if (dot a <> i - 1);
  [ match goal with H : Int64.eq (Int64.repr _) (Int64.sub _ _) = true |- _ =>
      apply Int64.same_if_eq in H; apply eq_minus1 in H; try rep_lia end; decline
  | forward; entailer!!;
    match goal with H : Int64.repr _ <> Int64.sub _ _ |- _ =>
      let E := fresh "E" in
      intro E; apply H; apply eq_minus1; try rep_lia; exact E end
  | Intros; forward; cont a' ].

(** [forward_if] on [if (..) t = ..; else t = ..;]: the post is the current
    precondition plus [temp x v]. *)
Ltac fif x v :=
  match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?R))) _ _ =>
    forward_if (PROPx P (LOCALx (temp x v :: Q) (SEPx R)))
  end.

(** [t = (ch >= lo) ? (ch <= hi) : 0;] *)
Ltac range_if t pred :=
  fif t (Vint (if pred then Int.one else Int.zero));
  [ forward; entailer!!; unfold is_upper, is_lower, is_digit, bool2val; zdec
  | forward; entailer!!; unfold is_upper, is_lower, is_digit; zdec
  | idtac ].

(** [if (t) { body; break; }] where [body; break] continues with [a']. *)
Ltac class_if_gen pred up a' :=
  forward_if (pred = false);
  [ bool_branch; (match up with true => forward | false => idtac end); cont a'
  | forward; entailer!!;
    match goal with H : context [if ?b then Int.one else _] |- _ =>
      destruct b; [discriminate | reflexivity] end
  | Intros ].
Ltac class_if pred a' := class_if_gen pred false a'.
Ltac class_if_up pred a' := class_if_gen pred true a'.

(** After the inner [switch (ch)], [break] out of the outer one. *)
Ltac after_inner :=
  let i0 := fresh "i0" in
  Intros i0; forward; Exists i0; apply andp_left2, derives_refl.

(** First statement of a case body. *)
Ltac head_stmt S :=
  lazymatch S with Ssequence ?S1 _ => head_stmt S1 | _ => S end.

(** One case of the inner [switch (ch)], dispatched on its code:
    [host_len = ..; state = q; break] (':' in a name, ']' in a literal),
    the '.' check, [return NGX_DECLINED] (default), or a plain [break]. *)
Ltac inner_case i a A q h :=
  lazymatch goal with |- semax _ _ ?S _ =>
    let S0 := head_stmt S in
    lazymatch S0 with
    | Sset _host_len _ => forward; forward; cont (set_hl q h A)
    | Sifthenelse _ _ _ => dot_case i a (set_dot i A)
    | Sreturn _ => decline
    | Sbreak => cont A
    | Sskip => forward; inner_case i a A q h
    end
  end.

(** [case sw_host:] with the C locals holding [A]. *)
Ltac name_block i c a A Post :=
  range_if _t'1 (is_upper c);
  class_if_up (is_upper c) (set_up A);
  range_if _t'2 (is_lower c);
  class_if (is_lower c) A;
  range_if _t'3 (is_digit c);
  class_if (is_digit c) A;
  forward_if Post;
  [ zhyps; inner_case i a A HPort i .. | after_inner ].

(** [case sw_host_ip_literal:] *)
Ltac lit_block i c a A Post :=
  range_if _t'4 (is_upper c);
  class_if_up (is_upper c) (set_up A);
  range_if _t'5 (is_lower c);
  class_if (is_lower c) A;
  range_if _t'6 (is_digit c);
  class_if (is_digit c) A;
  forward_if Post;
  [ zhyps; inner_case i a A HEnd (i + 1) .. | after_inner ].



Lemma body_ngx_http_validate_host :
  semax_body Vprog Gprog f_ngx_http_validate_host ngx_http_validate_host_spec.
Proof.
  start_function.
  set (n := Zlength s) in *.
  set (bs := bytes s).
  assert (Hn : 0 <= n) by (subst n; apply Zlength_nonneg).
  assert (Hbs : Zlength bs = n) by (subst bs n; unfold bytes; apply Zlength_map).
  forward. forward. forward. forward. forward. forward.
  forward_loop (EX i : Z, EX a : acc,
    PROP (0 <= i <= n; run 0 (sublist 0 i bs) (init n) = Some a; acc_ok n a)
    LOCAL (temp _i (Vlong (Int64.repr i));
           temp _state (Vint (Int.repr (hst_code (st a))));
           temp _dot_pos (Vlong (Int64.repr (dot a)));
           temp _host_len (Vlong (Int64.repr (hl a)));
           temp _port (Vlong (Int64.repr (port a)));
           temp _alloc (Vlong (Int64.repr (alloc_v a alloc)));
           temp _h d; temp _host host; temp _portp portp; temp _pool pool)
    SEP (host_at shh (Vlong (Int64.repr n)) d host;
         data_at shs (tarray tuchar n) (map Vubyte s) d;
         port_at shp portp pv))
  continue: (EX i : Z, CONT shh shs shp host d s portp pv pool alloc i)
  break: (EX a : acc,
    PROP (run 0 bs (init n) = Some a; acc_ok n a)
    LOCAL (temp _state (Vint (Int.repr (hst_code (st a))));
           temp _dot_pos (Vlong (Int64.repr (dot a)));
           temp _host_len (Vlong (Int64.repr (hl a)));
           temp _port (Vlong (Int64.repr (port a)));
           temp _alloc (Vlong (Int64.repr (alloc_v a alloc)));
           temp _h d; temp _host host; temp _portp portp; temp _pool pool)
    SEP (host_at shh (Vlong (Int64.repr n)) d host;
         data_at shs (tarray tuchar n) (map Vubyte s) d;
         port_at shp portp pv)).
  - Exists 0 (init n). entailer!!. apply init_ok; lia.
  - Intros i a. rename H1 into Hi, H2 into Hrun, H3 into Hok.
    forward.
    forward_if.
    2:{ (* i == n: leave the loop *)
      forward. Exists a. entailer!!.
      replace i with (Zlength bs) in Hrun by lia.
      rewrite run_full in Hrun. exact Hrun. }
    rename H1 into Hin.
    assert_PROP (field_compatible (tarray tuchar n) [] d) as FCd by entailer!.
    forward.
    { entailer!!. rewrite ?Znth_map by lia. simpl. rewrite Int.unsigned_repr; rep_lia. }
    rewrite Znth_map by lia. unfold Vubyte.
    remember (Byte.unsigned (Znth i s)) as c eqn:Ec.
    assert (Hc : 0 <= c <= 255) by (subst c; rep_lia).
    assert (Hcz : Znth i bs = c) by (subst c bs; unfold bytes; rewrite Znth_map; auto; lia).
    assert (Hnext : run 0 (sublist 0 (i + 1) (bytes s)) (init (Zlength s)) = step i c a).
    { rewrite <- Hcz. apply run_next; [lia|exact Hrun]. }
    assert (Hnone : step i c a = None -> host_model (bytes s) = None).
    { intro E. apply (run_none bs i a); fold bs; try lia.
      - rewrite Hbs. exact Hrun.
      - rewrite Hcz. exact E. }
    forward. rewrite ze8 by lia.
    clear Ec Hcz.
    pose proof Hok as (Hdot & Hhl & Hport).
    destruct (st a) eqn:Est; simpl hst_code.
    5: { (* sw_port *)
      forward_if; kill_cases.
      fif _t'8 (Vint (if is_digit c then Int.one else Int.zero)).
      { forward. entailer!!. unfold is_digit. zdec. }
      { forward. entailer!!. unfold is_digit. zdec. }
      forward_if.
      2:{ bool_branch. decline. }
      bool_branch.
      fif _t'7 (Vint (if 65535 <? port a * 10 + (c - 48) then Int.one else Int.zero)).
      { forward_if.
        - forward. entailer!!. unfold is_digit in *. zhyps. zdec.
        - forward. forward. entailer!!. unfold is_digit, bool2val in *. zhyps. zdec. }
      { forward. entailer!!. unfold is_digit in *. zhyps. zdec. }
      forward_if.
      { bool_branch. decline. }
      bool_branch.
      forward.
      cont (set_port (port a * 10 + (c - 48)) a). }
    4: { (* sw_host_end *)
      forward_if; kill_cases.
      forward_if (c <> 58).
      { forward. cont (set_st HPort a). }
      { forward. entailer!!. }
      decline. }
    2: { (* sw_host *)
      forward_if; kill_cases.
      name_block i c a a (EX i0 : Z, CONT shh shs shp host d s portp pv pool alloc i0). }
    2: { (* sw_host_ip_literal *)
      forward_if; kill_cases.
      lit_block i c a a (EX i0 : Z, CONT shh shs shp host d s portp pv pool alloc i0). }
    (* sw_host_start *)
    forward_if; kill_cases.
    forward_if (c <> 91).
    { forward. cont (set_st HLit a). }
    { forward. entailer!!. }
    Intros. forward.
    name_block i c a (set_st HName a) (EX i0 : Z, CONT shh shs shp host d s portp pv pool alloc i0).
  - (* i++ *)
    Intros i. unfold CONT. Intros a. forward.
    Exists (i + 1) a. entailer!!.
  - (* after the loop *)
    Intros a. rename H1 into Hrun, H2 into Hok.
    pose proof Hok as (Hdot & Hhl & Hport).
    assert (Hm : host_model (bytes s) = finish a).
    { unfold host_model. rewrite <- Zlength_correct. fold bs. rewrite Hbs, Hrun. reflexivity. }
    (* if (state == sw_host_ip_literal) return NGX_DECLINED; *)
    forward_if (st a <> HLit).
    { forward. Exists nullval. rewrite Hm.
      assert (Hl : st a = HLit) by state_eq.
      unfold finish. rewrite Hl. unfold vh_ret, vh_host, vh_buf, vh_port. entailer!!. }
    { forward. entailer!!. match goal with H : st a = HLit |- _ => rewrite H in * end. contradiction. }
    Intros. rename H1 into Hnlit.
    (* if (dot_pos == host_len - 1) host_len--; *)
    set (h' := if dot a =? hl a - 1 then hl a - 1 else hl a).
    forward_if (PROP ()
      LOCAL (temp _host_len (Vlong (Int64.repr h'));
             temp _port (Vlong (Int64.repr (port a)));
             temp _alloc (Vlong (Int64.repr (alloc_v a alloc)));
             temp _h d; temp _host host; temp _portp portp; temp _pool pool)
      SEP (host_at shh (Vlong (Int64.repr n)) d host;
           data_at shs (tarray tuchar n) (map Vubyte s) d;
           port_at shp portp pv)).
    { forward. entailer!!.
      match goal with H : Int64.eq _ _ = true |- _ => apply Int64.same_if_eq in H;
        apply eq_minus1' in H; try rep_lia end.
      unfold h'. rewrite (proj2 (Z.eqb_eq _ _)) by auto. reflexivity. }
    { forward. entailer!!.
      match goal with H : Int64.repr _ <> Int64.repr _ |- _ =>
        assert (dot a <> hl a - 1) by (intro E; apply H; rewrite E; reflexivity) end.
      unfold h'. rewrite (proj2 (Z.eqb_neq _ _)) by auto. reflexivity. }
    assert (Hh' : 0 <= h' <= n) by (unfold h'; zdec).
    (* if (host_len == 0) return NGX_DECLINED; *)
    forward_if (h' <> 0).
    { forward. Exists nullval. rewrite Hm.
      assert (Hz : h' = 0) by (apply repr_inj_unsigned64; rep_lia || auto).
      unfold finish. destruct (st a); try contradiction;
      fold h'; rewrite Hz; simpl;
      unfold vh_ret, vh_host, vh_buf, vh_port; entailer!!. }
    { forward. entailer!!. }
    Intros. rename H1 into Hh0.
    assert (Hfin : finish a = Some (h', port a, up a)).
    { unfold finish. destruct (st a); try contradiction; fold h';
      rewrite (proj2 (Z.eqb_neq _ _)) by auto; reflexivity. }
    rewrite Hfin in Hm. clear Hfin.
    set (DA := does_alloc alloc (up a)).
    assert (HDA : alloc_v a alloc = 0 <-> DA = false).
    { unfold DA, does_alloc, alloc_v.
      destruct (up a), (Z.eqb_spec alloc 0); simpl; rewrite ?orb_true_r;
      split; intro; try lia; try discriminate; auto. }
    assert (Hav : 0 <= alloc_v a alloc <= Int64.max_unsigned)
      by (unfold alloc_v; destruct (up a); rep_lia).
    (* if (alloc) { ... } *)
    forward_if (EX q : val,
      PROP (DA = true -> q <> nullval)
      LOCAL (temp _host_len (Vlong (Int64.repr h'));
             temp _port (Vlong (Int64.repr (port a)));
             temp _host host; temp _portp portp)
      SEP (host_at shh (Vlong (Int64.repr n)) (if DA then q else d) host;
           data_at shs (tarray tuchar n) (map Vubyte s) d;
           (if DA then data_at Tsh (tarray tuchar h') (lowered h' s) q else emp);
           port_at shp portp pv)).
    { assert (EDA : DA = true).
      { destruct DA eqn:E; auto. exfalso. apply H1.
        rewrite (proj2 HDA eq_refl). reflexivity. }
      forward_call (pool, h').
      Intros q.
      forward. forward.
      destruct (eq_dec q nullval) as [Hq|Hq].
      - subst q. forward_if (False).
        + forward. Exists nullval. rewrite Hm.
          unfold vh_ret, vh_host, vh_buf, vh_port. rewrite EDA.
          rewrite !if_true by auto. entailer!!.
        + match goal with H : ?x <> ?x |- _ => contradiction (H eq_refl) end.
      - forward_if (True).
        + contradiction.
        + forward. entailer!!.
        + forward.
          forward_call (Tsh, shs, q, d, s, h').
          Exists q. rewrite EDA. entailer!!. }
    { assert (EDA : DA = false).
      { apply HDA. apply repr_inj_unsigned64; [rep_lia|rep_lia|]. apply H1. }
      forward. Exists d. rewrite EDA. entailer!!. }
    Intros q. rename H1 into Hq.
    (* host->len = host_len; *)
    forward.
    (* if (portp) *portp = port;  return NGX_OK; *)
    unfold DA in *.
    unfold port_at. destruct (eq_dec portp nullval) as [Hp|Hp].
    + forward_if (True).
      { subst portp. contradiction. }
      { forward. entailer!!. }
      forward. Exists q. rewrite Hm.
      unfold vh_ret, vh_host, vh_buf, vh_port, port_at.
      destruct (eq_dec nullval nullval) as [_|C]; [|contradiction C; reflexivity].
      destruct (does_alloc alloc (up a)).
      * destruct (eq_dec q nullval) as [E|_]; [exfalso; apply Hq; auto|]. entailer!!.
      * entailer!!.
    + forward_if (PROP () LOCAL ()
        SEP (host_at shh (Vlong (Int64.repr h')) (if does_alloc alloc (up a) then q else d) host;
             data_at shs (tarray tuchar n) (map Vubyte s) d;
             (if does_alloc alloc (up a) then data_at Tsh (tarray tuchar h') (lowered h' s) q else emp);
             data_at shp tushort (Vint (Int.repr (port a))) portp)).
      { forward. entailer!!.
        rewrite Int64.Z_mod_modulus_eq, Z.mod_small by rep_lia.
        rewrite ze16 by lia. auto. }
      { contradiction. }
      forward. Exists q. rewrite Hm.
      unfold vh_ret, vh_host, vh_buf, vh_port, port_at.
      destruct (eq_dec portp nullval) as [C|_]; [contradiction|].
      destruct (does_alloc alloc (up a)).
      * destruct (eq_dec q nullval) as [E|_]; [exfalso; apply Hq; auto|]. entailer!!.
      * entailer!!.
Qed.
