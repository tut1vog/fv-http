(** * VST proof: ngx_http_parse_status_line (nginx-1.31.10), restructured
    without [goto] in [c/ngx_http_parse_status_line.c]. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecStatusLine VerifLib ngx_http_parse_status_line.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Notation treq := (Tstruct _ngx_http_request_s noattr).
Notation tbuf := (Tstruct _ngx_buf_s noattr).
Notation tstat := (Tstruct _ngx_http_status_s noattr).
Notation dat := (@data_at CompSpecs).

Definition vl (z : Z) : val := Vlong (Int64.repr z).
Definition vs (z : Z) : val := Vint (Int.repr z).
(** A field that is written ([Some]) or keeps its value [v0]. *)
Definition opt_l (o : option Z) (v0 : val) : val :=
  match o with Some z => vl z | None => v0 end.
(** A pointer into the buffer, or [v0]. *)
Definition opt_p (o : option Z) (v0 buf : val) : val :=
  match o with Some z => offset_val z buf | None => v0 end.

Definition res_of (s : list byte) (pos : Z) (q0 : sst) (mj mn code0 count0 : Z)
    (e0 : option Z) : result :=
  parse (bytes s) pos (St q0 mj mn code0 count0 None e0 None).

(** Contract.  [buf .. buf + |s|) is readable, [b->pos = buf + pos],
    [b->last = buf + |s|]; [*r], [*b] and [*status] are writable.
    [buf .. buf + cap) is the allocated part of the buffer ([cap > 0]); the
    bytes after [b->last] need not be initialised and are not read.
    [r->state] is one of the 13 states, [r->http_major] and [r->http_minor]
    are any 16-bit values, [status->code] and [status->count] any
    [ngx_uint_t], [status->http_version], [status->line_start] and
    [status->start] anything ([hv0], [ls0], [start0]; they are not read), [status->end] is NULL or points
    into the buffer (it is compared with NULL).
    [min_pos q0 <= pos]: the bytes of the line consumed by earlier calls
    are in the buffer, so that [p - 2] and [p - 1] stay inside it.
    The input may be empty ([|s| = 0]: the proxy calls the parser on an
    empty buffer when a 103 response ends where the read ended); [cap > 0]
    is what makes [p < b->last] defined then.
    Postcondition: the result and every field written are those of
    [parse]; the buffer is unchanged. *)
Definition ngx_http_parse_status_line_spec :=
 DECLARE _ngx_http_parse_status_line
  WITH shr : share, shb : share, sht : share, shs : share,
       r : val, b : val, status : val, buf : val, s : list byte, cap : Z, pos : Z,
       q0 : sst, mj : Z, mn : Z, code0 : Z, count0 : Z, e0 : option Z,
       hv0 : val, ls0 : val, start0 : val
  PRE [ tptr treq, tptr tbuf, tptr tstat ]
    PROP (writable_share shr; writable_share shb; writable_share sht; readable_share shs;
          0 <= pos <= Zlength s; Zlength s <= cap; 0 < cap;
          0 <= mj <= 65535; 0 <= mn <= 65535;
          0 <= code0 <= Int64.max_unsigned; 0 <= count0 <= Int64.max_unsigned;
          match e0 with Some e => 0 <= e <= Zlength s | None => True end;
          min_pos q0 <= pos)
    PARAMS (r; b; status)
    SEP (data_at shr treq (vl (sst_code q0), (vs mn, vs mj)) r;
         data_at shb tbuf (offset_val pos buf, offset_val (Zlength s) buf) b;
         data_at sht tstat (hv0, (vl code0, (vl count0, (ls0, (start0, opt_p e0 nullval buf))))) status;
         data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) buf;
         memory_block shs (cap - Zlength s) (offset_val (Zlength s) buf))
  POST [ tlong ]
    PROP ()
    RETURN (vl (r_rc (res_of s pos q0 mj mn code0 count0 e0)))
    SEP (data_at shr treq
           (opt_l (r_state (res_of s pos q0 mj mn code0 count0 e0)) (vl (sst_code q0)),
            (vs (r_minor (res_of s pos q0 mj mn code0 count0 e0)),
             vs (r_major (res_of s pos q0 mj mn code0 count0 e0)))) r;
         data_at shb tbuf
           (offset_val (pos_after pos (res_of s pos q0 mj mn code0 count0 e0)) buf,
            offset_val (Zlength s) buf) b;
         data_at sht tstat
           (opt_l (r_version (res_of s pos q0 mj mn code0 count0 e0)) hv0,
            (vl (r_code (res_of s pos q0 mj mn code0 count0 e0)),
             (vl (r_count (res_of s pos q0 mj mn code0 count0 e0)),
              (opt_p (r_line_start (res_of s pos q0 mj mn code0 count0 e0)) ls0 buf,
               (opt_p (r_start (res_of s pos q0 mj mn code0 count0 e0)) start0 buf,
                opt_p (r_end (res_of s pos q0 mj mn code0 count0 e0)) nullval buf))))) status;
         data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) buf;
         memory_block shs (cap - Zlength s) (offset_val (Zlength s) buf)).

Definition Gprog : funspecs := [].

(** ** Pure lemmas *)

(** The result of the loop at the byte at [k]. *)
Definition lift (k : Z) (r : res) : out :=
  match r with
  | RCont m => OAgain (k + 1) m
  | RDone m => ODone k m
  | RInval m => OInval m
  end.

Lemma run_next bs pos k m0 m :
  0 <= pos <= k -> k < Zlength bs ->
  run pos (sublist pos k bs) m0 = OAgain k m ->
  run pos (sublist pos (k + 1) bs) m0 = lift k (step k m (Znth k bs)).
Proof.
  intros Hk Hn Hr. rewrite (sublist_split pos k (k + 1)) by lia.
  rewrite sublist_len_1 by lia. rewrite run_app, Hr. simpl.
  destruct (step k m (Znth k bs)); reflexivity.
Qed.

Lemma run_full bs pos m :
  0 <= pos <= Zlength bs ->
  run pos (skipn (Z.to_nat pos) bs) m = run pos (sublist pos (Zlength bs) bs) m.
Proof. intro. rewrite sublist_skip by lia. reflexivity. Qed.

(** A loop that stops at [k] stops there for the whole buffer. *)
Lemma run_stop bs pos k m0 o :
  0 <= pos <= k -> k < Zlength bs ->
  run pos (sublist pos (k + 1) bs) m0 = o ->
  (forall k' m, o <> OAgain k' m) ->
  run pos (skipn (Z.to_nat pos) bs) m0 = o.
Proof.
  intros Hk Hn Hr Ho. rewrite run_full by lia.
  rewrite (sublist_split pos (k + 1) (Zlength bs)) by lia.
  rewrite run_app, Hr. destruct o as [k' m| |]; auto.
  exfalso. eapply Ho. reflexivity.
Qed.

(** What the loop knows about the fields at offset [k] of [n] bytes: they
    fit their C types, the consumed bytes are in the buffer, and
    [status->end] can be compared with NULL. *)
Definition inv (n k : Z) (m : st) : Prop :=
  0 <= s_major m <= 65535 /\ 0 <= s_minor m <= 65535 /\
  0 <= s_code m <= Int64.max_unsigned /\ 0 <= s_count m <= Int64.max_unsigned /\
  min_pos (s_q m) <= k /\
  match s_end m with Some e => 0 <= e <= n | None => True end.

Lemma M64_eq : M64 = Int64.modulus.
Proof. reflexivity. Qed.

Lemma mod64_range x : 0 <= x mod M64 <= Int64.max_unsigned.
Proof.
  rewrite M64_eq. pose proof (Z.mod_pos_bound x Int64.modulus ltac:(reflexivity)).
  unfold Int64.max_unsigned. lia.
Qed.

Lemma step_inv n k m c m' :
  0 <= c <= 255 -> inv n k m -> step k m c = RCont m' -> inv n (k + 1) m'.
Proof.
  intros Hc (Hmj & Hmn & Hcd & Hcn & Hmin & He) S.
  pose proof (step_min k m c m' Hmin S) as Hmin'.
  unfold inv. revert S Hmin'. unfold step, is_digit.
  destruct (s_q m) eqn:Q;
  repeat match goal with |- context [if ?b then _ else _] =>
    let E := fresh "E" in destruct b eqn:E end;
  intro S; try discriminate; injection S as <-; cbn [s_q s_major s_minor s_code s_count s_start s_end setq];
  intro Hmin'; zb;
  repeat split; try lia; try apply mod64_range; try exact He.
Qed.

Lemma add64_repr a b : Int64.add (Int64.repr a) (Int64.repr b) = Int64.repr (a + b).
Proof.
  unfold Int64.add. apply Int64.eqm_samerepr.
  apply Int64.eqm_add; apply Int64.eqm_sym, Int64.eqm_unsigned_repr.
Qed.

Lemma mul64_repr a b : Int64.mul (Int64.repr a) (Int64.repr b) = Int64.repr (a * b).
Proof.
  unfold Int64.mul. apply Int64.eqm_samerepr.
  apply Int64.eqm_mult; apply Int64.eqm_sym, Int64.eqm_unsigned_repr.
Qed.

Lemma repr_mod64 x : Int64.repr (x mod M64) = Int64.repr x.
Proof.
  rewrite M64_eq. apply Int64.eqm_samerepr. apply Int64.eqm_sym.
  apply Zbits.eqmod_mod. reflexivity.
Qed.

Lemma repr64_eq_mod x y :
  0 <= y <= Int64.max_unsigned -> Int64.repr x = Int64.repr y -> x mod M64 = y.
Proof.
  intros Hy E. apply (f_equal Int64.unsigned) in E.
  rewrite !Int64.unsigned_repr_eq in E. rewrite M64_eq, E.
  apply Z.mod_small. unfold Int64.max_unsigned in Hy. lia.
Qed.

Lemma repr64_neq_mod x y : Int64.repr x <> Int64.repr y -> x mod M64 <> y.
Proof. intros H E. apply H. rewrite <- E. symmetry. apply repr_mod64. Qed.

Lemma eq64_false x y : Int64.eq x y = false -> x <> y.
Proof. intros H E. subst. rewrite Int64.eq_true in H. discriminate. Qed.

(** [p - j] for a pointer into the buffer. *)
Lemma sub_pi_buf p k j :
  isptr p -> 0 <= j <= Int.max_signed ->
  force_val (sem_sub_pi tuchar Signed (offset_val k p) (Vint (Int.repr j))) = offset_val (k - j) p.
Proof.
  intros Hp Hj. destruct p; try contradiction. unfold sem_sub_pi. simpl. f_equal.
  unfold Ptrofs.of_ints. rewrite Int.signed_repr by rep_lia.
  change (Ptrofs.repr 1) with Ptrofs.one. rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
  rewrite Ptrofs.sub_add_opp, Ptrofs.add_assoc. f_equal.
  rewrite <- Ptrofs.sub_add_opp.
  unfold Ptrofs.sub. apply Ptrofs.eqm_samerepr.
  apply Ptrofs.eqm_sub; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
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

(** ** Pointer comparisons within the buffer (as in Verif_header.v) *)

Lemma buf_wvp sh n l buf k :
  readable_share sh -> 0 < n -> 0 <= k <= n ->
  dat sh (tarray tuchar n) l buf |-- weak_valid_pointer (offset_val k buf).
Proof.
  intros. eapply derives_trans; [apply data_at_memory_block|].
  replace (sizeof (tarray tuchar n)) with n by (simpl; lia).
  apply memory_block_weak_valid_pointer; try lia. apply readable_nonidentity; auto.
Qed.

(** The same when the input may be empty but the buffer has room. *)
Lemma buf_wvp2 sh n cap l buf k :
  readable_share sh -> 0 <= n <= cap -> 0 < cap -> 0 <= k <= n ->
  dat sh (tarray tuchar n) l buf * memory_block sh (cap - n) (offset_val n buf)
  |-- weak_valid_pointer (offset_val k buf).
Proof.
  intros Hsh Hn Hcap Hk. destruct (Z.eq_dec n 0) as [E|E].
  - subst n. assert (k = 0) by lia. subst k.
    apply sepcon_weak_valid_pointer2.
    eapply derives_trans;
      [apply (memory_block_weak_valid_pointer sh (cap - 0) (offset_val 0 buf) 0);
       [lia | lia | apply readable_nonidentity; auto] |].
    rewrite offset_offset_val. apply derives_refl.
  - apply sepcon_weak_valid_pointer1. apply buf_wvp; auto; lia.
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

(** [status->end == NULL] is defined when [status->end] points into the
    buffer (or one past its end). *)
Transparent denote_tc_test_eq.
Lemma test_eq_null P buf e :
  isptr buf ->
  P |-- weak_valid_pointer (offset_val e buf) ->
  P |-- denote_tc_test_eq (offset_val e buf) nullval.
Proof.
  intros Hp H. destruct buf; try contradiction.
  unfold denote_tc_test_eq, nullval. simpl.
  apply andp_right; [apply prop_right; reflexivity | exact H].
Qed.
Opaque denote_tc_test_eq.

Ltac wvp_buf :=
  rewrite sepcon_assoc; apply sepcon_weak_valid_pointer2;
  apply buf_wvp2; [auto | lia | lia | lia].

(** ** The proof *)

Ltac st_simpl :=
  cbn [s_q s_major s_minor s_code s_count s_start s_end s_ls setq sst_code min_pos] in *.

(** The loop's [continue] assertion: the byte at [k] has been consumed. *)
Definition CONT shr shb sht shs r b status buf (s : list byte) (cap pos : Z) (q0 : sst)
    (hv0 ls0 start0 : val) (m0 : st) : environ -> mpred :=
  EX k : Z, EX m : st,
  PROP (pos <= k < Zlength s;
        run pos (sublist pos (k + 1) (bytes s)) m0 = OAgain (k + 1) m;
        inv (Zlength s) (k + 1) m)
  LOCAL (temp _p (offset_val k buf); temp _state (vs (sst_code (s_q m)));
         temp _r r; temp _b b; temp _status status)
  SEP (dat shr treq (vl (sst_code q0), (vs (s_minor m), vs (s_major m))) r;
       dat shb tbuf (offset_val pos buf, offset_val (Zlength s) buf) b;
       dat sht tstat (hv0, (vl (s_code m), (vl (s_count m),
                      (opt_p (s_ls m) ls0 buf, (opt_p (s_start m) start0 buf, opt_p (s_end m) nullval buf))))) status;
       dat shs (tarray tuchar (Zlength s)) (map Vubyte s) buf;
       memory_block shs (cap - Zlength s) (offset_val (Zlength s) buf)).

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
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  | H : (_ >? _) = true |- _ => rewrite Z.gtb_ltb in H; apply Z.ltb_lt in H
  | H : (_ >? _) = false |- _ => rewrite Z.gtb_ltb in H; apply Z.ltb_ge in H
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  | H : (_ =? _) = false |- _ => apply Z.eqb_neq in H
  end.

(** Decide the comparisons of [step] in the goal. *)
Ltac sdec :=
  repeat (match goal with
  | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b)
  | |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b)
  | |- context [Z.gtb ?a ?b] => rewrite (Z.gtb_ltb a b)
  | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b)
  end; cbn [andb orb negb]; try lia); try reflexivity.

(** Prove [step .. = r] from the facts collected along the C branch. *)
Ltac solve_step :=
  repeat match goal with X := _ |- _ => subst X end;
  unfold step, is_digit; st_simpl;
  zhyps; sdec; try congruence.

(** Leftover equalities between C values and model values. *)
Ltac fix_vals :=
  unfold vl, vs in *;
  rewrite ?sub_repr;
  rewrite ?sub_pi_buf by (auto; rep_lia);
  repeat match goal with
  | |- context [Int.unsigned (Int.repr ?x)] => rewrite (Int.unsigned_repr x) by rep_lia
  end;
  repeat match goal with
  | |- context [Int.signed (Int.repr ?x)] => rewrite (Int.signed_repr x) by rep_lia
  end;
  rewrite ?add64_repr, ?mul64_repr, ?repr_mod64;
  repeat match goal with
  | |- context [Int.zero_ext 16 (Int.repr ?x)] => rewrite (ze16 x) by rep_lia
  end;
  try reflexivity;
  try (f_equal; f_equal; lia);
  try (apply derives_refl'; repeat f_equal; lia).

(** [break] out of the switch: the loop continues with fields [m']. *)
Ltac cont_gen brk m' :=
  match goal with Hn : run _ _ _ = lift ?k (step ?k ?m ?c) |- _ =>
    let Hs := fresh "Hs" in
    assert (Hs : step k m c = RCont m') by solve_step;
    rewrite Hs in Hn; simpl lift in Hn;
    (match brk with true => forward | false => idtac end);
    unfold CONT; Exists k m'; st_simpl;
    entailer!!;
    [ first [ solve [eapply step_inv; [| eassumption | exact Hs]; lia]
            | split; [eapply step_inv; [| eassumption | exact Hs]; lia | fix_vals]
            | fix_vals ] .. ]
  end.
Ltac cont m' := cont_gen true m'.
(** Establish [CONT] without leaving the switch (an [if] joins first). *)
Ltac cont0 m' := cont_gen false m'.

Ltac res_simpl :=
  unfold r_major, r_minor, r_code, r_count, r_line_start, r_start, r_end, pos_after;
  cbn [finish lift r_rc r_pos r_state r_st r_version opt_l opt_p];
  st_simpl.

(** [return ..] from inside the loop: the step result is [R]. *)
Ltac stop_with R tac :=
  match goal with Hn : run _ _ _ = lift ?k (step ?k ?m ?c) |- _ =>
    let Hs := fresh "Hs" in let Hp := fresh "Hp" in
    assert (Hs : step k m c = R) by solve_step;
    match goal with Hst : context [res_of _ _ _ _ _ _ _ _] |- _ =>
      pose proof (Hst (lift k R)) as Hp end;
    rewrite Hs in Hp; specialize (Hp eq_refl);
    let Hq := fresh "Hq" in
    assert (Hq : forall k' m', lift k R <> OAgain k' m')
      by (simpl; let E := fresh in intros ? ? E; discriminate E);
    specialize (Hp Hq); clear Hq;
    tac;
    rewrite Hp; res_simpl; entailer!!; fix_vals
  end.
Ltac stop R := stop_with R ltac:(repeat forward).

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
  Intros k' m'; forward; Exists k' m'; entailer!!.

(** Discharge the switch cases that cannot be taken. *)
Ltac kill_cases :=
  try (exfalso; lia);
  try match goal with NE : ?x <> ?x |- _ => contradiction (NE eq_refl) end.

(** Load a 16-bit field. *)
Ltac load16 :=
  forward; try solve [entailer!!; unfold vs; simpl; rewrite ?Int.unsigned_repr by rep_lia; rep_lia].

(** [if (status->end == NULL) status->end = p;] with [ev] the value of
    [status->end] afterwards. *)
Ltac if_end ev :=
  match goal with
  |- semax _ (PROPx ?P (LOCALx ?Q (SEPx [?R1; ?R2;
        dat ?sh tstat (?hv, (?cd, (?cnt, (?ls, (?sta, _))))) ?st; ?R4; ?R5]))) _ _ =>
    forward_if (PROPx P (LOCALx Q (SEPx [R1; R2;
        dat sh tstat (hv, (cd, (cnt, (ls, (sta, ev))))) st; R4; R5])))
  end.

(** Facts about [++status->count == 3]. *)
Ltac cnt_hyp :=
  repeat match goal with
  | H : context [Int64.add (Int64.repr ?a) (Int64.repr ?b)] |- _ => rewrite (add64_repr a b) in H
  | H : context [Int.signed (Int.repr ?x)] |- _ => rewrite (Int.signed_repr x) in H by rep_lia
  | H : Int64.eq (Int64.repr ?x) (Int64.repr 3) = true |- _ => apply Int64.same_if_eq in H
  | H : Int64.eq (Int64.repr ?x) (Int64.repr 3) = false |- _ => apply eq64_false in H
  | H : Int64.repr ?x = Int64.repr 3 |- _ => apply repr64_eq_mod in H; [|rep_lia]
  | H : Int64.repr ?x <> Int64.repr 3 |- _ => apply repr64_neq_mod in H
  end.

(** No signed overflow in the [int] arithmetic on the version numbers. *)
Ltac ovf := repeat split; rewrite ?Int.signed_repr by rep_lia; rep_lia.

(** The code after [done:] when [status->end] is NULL ([k]: offset of [p]). *)
Ltac done_null k :=
  cbn [opt_p]; forward; forward;
  match goal with Pb : isptr ?buf |- _ => if_end (offset_val k buf) end;
  [ forward; entailer!!
  | exfalso; match goal with H : _ <> _ |- _ => apply H; reflexivity end
  | load16; load16; forward; try solve [entailer!!; ovf]; forward; forward ].

(** The same when [status->end] is [buf + e]. *)
Ltac done_ptr e :=
  cbn [opt_p]; forward; forward;
  match goal with Pb : isptr ?buf |- _ => if_end (offset_val e buf) end;
  [ apply test_eq_null; [auto | wvp_buf]
  | exfalso; match goal with H : offset_val _ ?buf = nullval |- _ =>
      destruct buf; try contradiction; discriminate H end
  | forward; entailer!!
  | load16; load16; forward; try solve [entailer!!; ovf]; forward; forward ].

Lemma body_ngx_http_parse_status_line :
  semax_body Vprog Gprog f_ngx_http_parse_status_line ngx_http_parse_status_line_spec.
Proof.
  start_function.
  rename SH into Wshr.   (* [SH] is a state of the model *)
  set (n := Zlength s) in *.
  set (bs := bytes s).
  set (m0 := St q0 mj mn code0 count0 None e0 None).
  assert (Hbs : Zlength bs = n) by (subst bs n; unfold bytes; apply Zlength_map).
  assert_PROP (field_compatible (tarray tuchar n) [] buf) as FCb by entailer!.
  assert (Pbuf : isptr buf) by (destruct FCb; auto).
  assert (LEN := array_len_fits _ _ FCb).
  assert (Hq0 : 0 <= sst_code q0 <= 12) by (destruct q0; simpl; lia).
  forward.
  forward.
  rewrite Int64.unsigned_repr by rep_lia.
  forward.
  forward_loop (EX k : Z, EX m : st,
    PROP (pos <= k <= n; run pos (sublist pos k bs) m0 = OAgain k m; inv n k m)
    LOCAL (temp _p (offset_val k buf); temp _state (vs (sst_code (s_q m)));
           temp _r r; temp _b b; temp _status status)
    SEP (dat shr treq (vl (sst_code q0), (vs (s_minor m), vs (s_major m))) r;
         dat shb tbuf (offset_val pos buf, offset_val n buf) b;
         dat sht tstat (hv0, (vl (s_code m), (vl (s_count m),
                        (opt_p (s_ls m) ls0 buf, (opt_p (s_start m) start0 buf, opt_p (s_end m) nullval buf))))) status;
         dat shs (tarray tuchar n) (map Vubyte s) buf;
         memory_block shs (cap - n) (offset_val n buf)))
  continue: (CONT shr shb sht shs r b status buf s cap pos q0 hv0 ls0 start0 m0)
  break: (EX m : st,
    PROP (run pos (sublist pos n bs) m0 = OAgain n m; inv n n m)
    LOCAL (temp _p (offset_val n buf); temp _state (vs (sst_code (s_q m)));
           temp _r r; temp _b b; temp _status status)
    SEP (dat shr treq (vl (sst_code q0), (vs (s_minor m), vs (s_major m))) r;
         dat shb tbuf (offset_val pos buf, offset_val n buf) b;
         dat sht tstat (hv0, (vl (s_code m), (vl (s_count m),
                        (opt_p (s_ls m) ls0 buf, (opt_p (s_start m) start0 buf, opt_p (s_end m) nullval buf))))) status;
         dat shs (tarray tuchar n) (map Vubyte s) buf;
         memory_block shs (cap - n) (offset_val n buf))).
  - Exists pos m0. subst m0. st_simpl. entailer!!.
    rewrite sublist_nil. split; [reflexivity|]. unfold inv. st_simpl. repeat split; auto; lia.
  - Intros k m.
    match goal with H : run _ _ _ = OAgain _ _ |- _ => rename H into Hrun end.
    match goal with H : inv _ _ _ |- _ => rename H into Hinv end.
    match goal with H : pos <= k <= n |- _ => rename H into Hk end.
    forward.
    forward_if.
    { apply test_order_offsets; [auto | wvp_buf | wvp_buf]. }
    2: { match goal with H : context [sem_cmp_pp Clt _ _] |- _ => rename H into HF end.
         rewrite (cmp_lt_buf n) in HF by (auto; lia).
         destruct (Z.ltb_spec k n); [unfold typed_false in HF; simpl in HF; discriminate|].
         forward. Exists m. replace k with n in * by lia. entailer!!. }
    match goal with H : context [sem_cmp_pp Clt _ _] |- _ => rename H into HT end.
    rewrite (cmp_lt_buf n) in HT by (auto; lia).
    destruct (Z.ltb_spec k n) as [Hkn|]; [|unfold typed_true in HT; simpl in HT; discriminate].
    clear HT.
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
    assert (Hnext : run pos (sublist pos (k + 1) bs) m0 = lift k (step k m c)).
    { rewrite <- Hcz. apply run_next; auto; lia. }
    assert (Hstop : forall o, lift k (step k m c) = o -> (forall k' m', o <> OAgain k' m') ->
                    res_of s pos q0 mj mn code0 count0 e0 = finish o).
    { intros o E Ho. unfold res_of, parse. fold bs m0. f_equal.
      apply (run_stop bs pos k m0); auto; try lia. rewrite Hnext; auto. }
    clear Ec Hcz.
    pose proof Hinv as (Hmj & Hmn & Hcd & Hcn & Hmin & Hen).
    destruct m as [q mj' mn' cd cnt sta en ls]. st_simpl.
    destruct q; st_simpl.
    1: { (* sw_start *)
         forward_if; kill_cases.
         forward.   (* status->line_start = p; *)
         forward_if (CONT shr shb sht shs r b status buf s cap pos q0 hv0 ls0 start0 m0).
         - forward. cont (St SH mj' mn' cd cnt sta en (Some k)).
         - stop (RInval (St SStart mj' mn' cd cnt sta en (Some k))).
         - after_inner. }
    1: { (* sw_H *)
         forward_if; kill_cases.
         forward_if (CONT shr shb sht shs r b status buf s cap pos q0 hv0 ls0 start0 m0).
         - forward. cont (St SHT mj' mn' cd cnt sta en ls).
         - stop (RInval (St SpecStatusLine.SH mj' mn' cd cnt sta en ls)).
         - after_inner. }
    1: { (* sw_HT *)
         forward_if; kill_cases.
         forward_if (CONT shr shb sht shs r b status buf s cap pos q0 hv0 ls0 start0 m0).
         - forward. cont (St SHTT mj' mn' cd cnt sta en ls).
         - stop (RInval (St SHT mj' mn' cd cnt sta en ls)).
         - after_inner. }
    1: { (* sw_HTT *)
         forward_if; kill_cases.
         forward_if (CONT shr shb sht shs r b status buf s cap pos q0 hv0 ls0 start0 m0).
         - forward. cont (St SHTTP mj' mn' cd cnt sta en ls).
         - stop (RInval (St SHTT mj' mn' cd cnt sta en ls)).
         - after_inner. }
    1: { (* sw_HTTP *)
         forward_if; kill_cases.
         forward_if (CONT shr shb sht shs r b status buf s cap pos q0 hv0 ls0 start0 m0).
         - forward. cont (St SFirstMajor mj' mn' cd cnt sta en ls).
         - stop (RInval (St SHTTP mj' mn' cd cnt sta en ls)).
         - after_inner. }
    1: { (* sw_first_major_digit *)
         forward_if; kill_cases.
         fifb _t'1 ((c <? 49) || (57 <? c))%bool.
         forward_if.
         { bool_branch. stop (RInval (St SFirstMajor mj' mn' cd cnt sta en ls)). }
         bool_branch.
         forward. forward.
         cont (St SMajor (c - 48) mn' cd cnt sta en ls). }
    1: { (* sw_major_digit *)
         forward_if; kill_cases.
         forward_if.
         { forward. cont (St SFirstMinor mj' mn' cd cnt sta en ls). }
         zhyps.
         fifb _t'2 ((c <? 48) || (57 <? c))%bool.
         forward_if.
         { bool_branch. stop (RInval (St SMajor mj' mn' cd cnt sta en ls)). }
         bool_branch.
         load16.
         forward_if.
         { zhyps. stop (RInval (St SMajor mj' mn' cd cnt sta en ls)). }
         zhyps.
         load16.
         forward.
         cont (St SMajor (mj' * 10 + (c - 48)) mn' cd cnt sta en ls). }
    1: { (* sw_first_minor_digit *)
         forward_if; kill_cases.
         fifb _t'3 ((c <? 48) || (57 <? c))%bool.
         forward_if.
         { bool_branch. stop (RInval (St SFirstMinor mj' mn' cd cnt sta en ls)). }
         bool_branch.
         forward. forward.
         cont (St SMinor mj' (c - 48) cd cnt sta en ls). }
    1: { (* sw_minor_digit *)
         forward_if; kill_cases.
         forward_if.
         { forward. cont (St SStatus mj' mn' cd cnt sta en ls). }
         zhyps.
         fifb _t'4 ((c <? 48) || (57 <? c))%bool.
         forward_if.
         { bool_branch. stop (RInval (St SMinor mj' mn' cd cnt sta en ls)). }
         bool_branch.
         load16.
         forward_if.
         { zhyps. stop (RInval (St SMinor mj' mn' cd cnt sta en ls)). }
         zhyps.
         load16.
         forward.
         cont (St SMinor mj' (mn' * 10 + (c - 48)) cd cnt sta en ls). }
    1: { (* sw_status *)
         forward_if; kill_cases.
         forward_if.
         { cont (St SStatus mj' mn' cd cnt sta en ls). }
         zhyps.
         fifb _t'5 ((c <? 48) || (57 <? c))%bool.
         forward_if.
         { bool_branch. stop (RInval (St SStatus mj' mn' cd cnt sta en ls)). }
         bool_branch.
         forward. forward.
         forward. forward. forward.
         apply semax_if_seq.
         forward_if.
         { cnt_hyp. forward. forward.
           cont (St SSpaceAfter mj' mn' ((cd * 10 + (c - 48)) mod M64) ((cnt + 1) mod M64)
                   (Some (k - 2)) en ls). }
         { cnt_hyp.
           cont (St SStatus mj' mn' ((cd * 10 + (c - 48)) mod M64) ((cnt + 1) mod M64) sta en ls). } }
    1: { (* sw_space_after_status *)
         forward_if; kill_cases.
         forward_if (CONT shr shb sht shs r b status buf s cap pos q0 hv0 ls0 start0 m0).
         - forward. cont (St SText mj' mn' cd cnt sta en ls).
         - forward. cont (St SText mj' mn' cd cnt sta en ls).
         - forward. cont (St SAlmost mj' mn' cd cnt sta en ls).
         - destruct en as [e|]; st_simpl.
           + stop_with (RDone (St SSpaceAfter mj' mn' cd cnt sta (Some e) ls)) ltac:(done_ptr e).
           + stop_with (RDone (St SSpaceAfter mj' mn' cd cnt sta None ls)) ltac:(done_null k).
         - stop (RInval (St SSpaceAfter mj' mn' cd cnt sta en ls)).
         - after_inner. }
    1: { (* sw_status_text *)
         forward_if; kill_cases.
         forward_if (CONT shr shb sht shs r b status buf s cap pos q0 hv0 ls0 start0 m0).
         - forward. cont (St SAlmost mj' mn' cd cnt sta en ls).
         - destruct en as [e|]; st_simpl.
           + stop_with (RDone (St SText mj' mn' cd cnt sta (Some e) ls)) ltac:(done_ptr e).
           + stop_with (RDone (St SText mj' mn' cd cnt sta None ls)) ltac:(done_null k).
         - cont (St SText mj' mn' cd cnt sta en ls).
         - after_inner. }
    1: { (* sw_almost_done *)
         forward_if; kill_cases.
         forward.
         rewrite sub_pi_buf by (auto; rep_lia).
         forward_if (CONT shr shb sht shs r b status buf s cap pos q0 hv0 ls0 start0 m0).
         - stop_with (RDone (St SAlmost mj' mn' cd cnt sta (Some (k - 1)) ls)) ltac:(done_ptr (k - 1)).
         - stop (RInval (St SAlmost mj' mn' cd cnt sta (Some (k - 1)) ls)). }
  - (* p++ *)
    unfold CONT. Intros k m. forward.
    Exists (k + 1) m. entailer!!.
  - Intros m.
    match goal with H : run _ _ _ = OAgain _ _ |- _ => rename H into Hrun end.
    match goal with H : inv _ _ _ |- _ => rename H into Hinv end.
    assert (Hp : res_of s pos q0 mj mn code0 count0 e0 = finish (OAgain n m)).
    { unfold res_of, parse. fold bs m0. rewrite run_full by lia. rewrite Hbs, Hrun. reflexivity. }
    repeat forward.
    rewrite Hp. res_simpl.
    rewrite Int.signed_repr by (destruct (s_q m); simpl; rep_lia).
    entailer!!.
Qed.
