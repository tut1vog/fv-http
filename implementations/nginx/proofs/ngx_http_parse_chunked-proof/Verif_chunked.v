(** * VST proof: ngx_http_parse_chunked (nginx-1.30.6), restructured
    without [goto] in [c/ngx_http_parse_chunked.c]. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecChunked VerifLib ngx_http_parse_chunked.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Notation treq := (Tstruct _ngx_http_request_s noattr).
Notation tbuf := (Tstruct _ngx_buf_s noattr).
Notation tctx := (Tstruct _ngx_http_chunked_s noattr).
Notation dat := (@data_at CompSpecs).
Notation fat := (@field_at CompSpecs).

Definition vl (z : Z) : val := Vlong (Int64.repr z).
Definition opt_l (o : option Z) (v0 : val) : val :=
  match o with Some z => vl z | None => v0 end.

Definition res_of (s : list byte) (pos kt : Z) (q0 : cst) (sz0 : Z) : result :=
  chunked (negb (kt =? 0)) (bytes s) pos q0 sz0.

(** Contract.  [buf .. buf + |s|) is readable, [b->pos = buf + pos],
    [b->last = buf + |s|]; [*b] and [*ctx] are writable; [ctx->state] is a
    state of the machine and [0 <= ctx->size <= NGX_MAX_OFF_T_VALUE].
    [r] is not used.  [|s| > 0] only so that [pos < b->last] is defined
    when the buffer is empty (see Verif_header.v).
    Postcondition: the result and the new [*ctx] and [b->pos] are those of
    [chunked]; the buffer is unchanged. *)
Definition ngx_http_parse_chunked_spec :=
 DECLARE _ngx_http_parse_chunked
  WITH shb : share, shc : share, shs : share,
       r : val, b : val, ctx : val, buf : val, s : list byte, pos : Z, kt : Z,
       q0 : cst, sz0 : Z, len0 : val
  PRE [ tptr treq, tptr tbuf, tptr tctx, tulong ]
    PROP (writable_share shb; writable_share shc; readable_share shs;
          0 <= pos <= Zlength s; 0 < Zlength s;
          0 <= kt <= Int64.max_unsigned; 0 <= sz0 <= MAXOFF)
    PARAMS (r; b; ctx; Vlong (Int64.repr kt))
    SEP (data_at shc tctx (vl (cst_code q0), (vl sz0, len0)) ctx;
         fat shb tbuf (DOT _pos) (offset_val pos buf) b;
         fat shb tbuf (DOT _last) (offset_val (Zlength s) buf) b;
         data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) buf)
  POST [ tlong ]
    PROP ()
    RETURN (vl (r_rc (res_of s pos kt q0 sz0)))
    SEP (data_at shc tctx (opt_l (r_state (res_of s pos kt q0 sz0)) (vl (cst_code q0)),
                           (vl (r_size (res_of s pos kt q0 sz0)),
                            opt_l (r_length (res_of s pos kt q0 sz0)) len0)) ctx;
         fat shb tbuf (DOT _pos) (match r_pos (res_of s pos kt q0 sz0) with
                           | Some k => offset_val k buf | None => offset_val pos buf end) b;
         fat shb tbuf (DOT _last) (offset_val (Zlength s) buf) b;
         data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) buf).

Definition Gprog : funspecs := [].

(** ** Pure lemmas *)

Lemma run_app kt k l1 l2 q sz :
  run kt k (l1 ++ l2) q sz =
  match run kt k l1 q sz with
  | OEnd rc k' q' sz' => if rc =? NGX_AGAIN then run kt k' l2 q' sz' else OEnd rc k' q' sz'
  | o => o
  end.
Proof.
  revert k q sz. induction l1 as [|c l1 IH]; intros k q sz; simpl; [reflexivity|].
  destruct (step kt q sz c); auto.
Qed.

Lemma run_agains kt k l q sz rc k' q' sz' :
  run kt k l q sz = OEnd rc k' q' sz' -> rc = NGX_AGAIN -> k' = k + Z.of_nat (length l).
Proof.
  revert k q sz. induction l as [|c l IH]; intros k q sz; simpl.
  - intros E _. injection E as <- <- <- <-. lia.
  - destruct (step kt q sz c) eqn:S; try discriminate.
    + intros E H. apply IH in E; auto. lia.
    + intros E H. injection E as <- <- <- <-. discriminate.
Qed.

(** The result of the loop at the byte at [k]. *)
Definition lift (k : Z) (q : cst) (sz : Z) (r : res) : out :=
  match r with
  | RCont q' sz' => OEnd NGX_AGAIN (k + 1) q' sz'
  | RData => OEnd NGX_OK k q sz
  | RDone => ODone k sz
  | RInval => OInval sz
  end.

Lemma run_next kt bs pos k q0 sz0 q sz :
  0 <= pos <= k -> k < Zlength bs ->
  run kt pos (sublist pos k bs) q0 sz0 = OEnd NGX_AGAIN k q sz ->
  run kt pos (sublist pos (k + 1) bs) q0 sz0 = lift k q sz (step kt q sz (Znth k bs)).
Proof.
  intros Hk Hn Hr. rewrite (sublist_split pos k (k + 1)) by lia.
  rewrite sublist_len_1 by lia. rewrite run_app, Hr. simpl.
  destruct (step kt q sz (Znth k bs)); reflexivity.
Qed.

Lemma run_full kt bs pos q sz :
  0 <= pos <= Zlength bs -> run kt pos (skipn (Z.to_nat pos) bs) q sz = run kt pos (sublist pos (Zlength bs) bs) q sz.
Proof. intro. rewrite sublist_skip by lia. reflexivity. Qed.

(** A loop that stops at [k] stops there for the whole buffer. *)
Lemma run_stop kt bs pos k q0 sz0 o :
  0 <= pos <= k -> k < Zlength bs ->
  run kt pos (sublist pos (k + 1) bs) q0 sz0 = o ->
  (forall k' q sz, o <> OEnd NGX_AGAIN k' q sz) ->
  run kt pos (skipn (Z.to_nat pos) bs) q0 sz0 = o.
Proof.
  intros Hk Hn Hr Ho. rewrite run_full by lia.
  rewrite (sublist_split pos (k + 1) (Zlength bs)) by lia.
  rewrite run_app, Hr. destruct o as [rc k' q sz| |]; auto.
  destruct (Z.eqb_spec rc NGX_AGAIN); auto. subst. exfalso. eapply Ho. reflexivity.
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

Lemma or32_repr c : 0 <= c <= 255 -> Int.or (Int.repr c) (Int.repr 32) = Int.repr (Z.lor c 32).
Proof. intro. unfold Int.or. rewrite !Int.unsigned_repr by rep_lia. reflexivity. Qed.

Lemma typed_true_ulong z :
  0 <= z <= Int64.max_unsigned -> typed_true tulong (Vlong (Int64.repr z)) -> z <> 0.
Proof. intros R H E. subst. unfold typed_true in H. simpl in H. discriminate. Qed.

Lemma typed_false_ulong z :
  0 <= z <= Int64.max_unsigned -> typed_false tulong (Vlong (Int64.repr z)) -> z = 0.
Proof.
  intros R H. unfold typed_false in H. simpl in H.
  destruct (Int64.eq (Int64.repr z) Int64.zero) eqn:E; try discriminate.
  apply Int64.same_if_eq in E. apply repr_inj_unsigned64 in E; rep_lia.
Qed.

Lemma divs_max16 :
  Int64.divs (Int64.repr 9223372036854775807) (Int64.repr 16) = Int64.repr 576460752303423487.
Proof. reflexivity. Qed.

Lemma sub_max9 :
  Int64.sub (Int64.repr 9223372036854775807) (Int64.repr 9) = Int64.repr 9223372036854775798.
Proof. reflexivity. Qed.

(** ** Pointer comparisons within the buffer (as in Verif_header.v) *)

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

Ltac wvp_buf :=
  repeat first [ apply sepcon_weak_valid_pointer2; apply buf_wvp; [auto | lia | lia]
               | apply sepcon_weak_valid_pointer1 ].

(** ** Tactics *)


Ltac zhyps :=
  repeat match goal with
  | H : context [Int64.divs (Int64.repr 9223372036854775807) (Int64.repr 16)] |- _ =>
      rewrite divs_max16 in H
  | H : context [Int64.sub (Int64.repr 9223372036854775807) (Int64.repr 9)] |- _ =>
      rewrite sub_max9 in H
  | H : context [Int64.signed (Int64.repr ?x)] |- _ =>
      rewrite (Int64.signed_repr x) in H by (unfold MAXOFF in *; rep_lia)
  | H : context [Int64.unsigned (Int64.repr ?x)] |- _ => rewrite (Int64.unsigned_repr x) in H by rep_lia
  | H : context [Int64.signed (Int64.repr ?x)] |- _ => rewrite (Int64.signed_repr x) in H by rep_lia
  | H : context [Int.unsigned (Int.repr ?x)] |- _ => rewrite (Int.unsigned_repr x) in H by rep_lia
  | H : context [Int.signed (Int.repr ?x)] |- _ => rewrite (Int.signed_repr x) in H by rep_lia
  | H : context [Int.zero_ext 8 (Int.repr ?x)] |- _ => rewrite (ze8 x) in H by rep_lia
  | H : Int.repr ?a = Int.repr ?b |- _ =>
      apply repr_inj_unsigned in H; [|rep_lia|rep_lia]
  | H : context [Int64.zero] |- _ => change Int64.zero with (Int64.repr 0) in H
  | H : Int64.repr ?a = Int64.repr ?b |- _ =>
      apply repr_inj_unsigned64 in H; [|unfold MAXOFF in *; rep_lia|unfold MAXOFF in *; rep_lia]
  | H : Int64.repr ?a <> Int64.repr ?b |- _ =>
      let E := fresh in assert (E : a <> b) by (intro; subst; apply H; reflexivity); clear H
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

Ltac fif x v :=
  match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?R))) _ _ =>
    forward_if (PROPx P (LOCALx (temp x v :: Q) (SEPx R)))
  end.

Ltac kill_ne :=
  try solve [exfalso; match goal with H : ?a <> ?b |- _ => apply H; reflexivity end];
  try solve [match goal with H : context [if ?b then Int.one else _] |- _ =>
    let Eb := fresh "Eb" in
    destruct b eqn:Eb; simpl in Eb; zhyps; try lia; try discriminate;
    try (exfalso; apply H; reflexivity);
    try (exfalso; apply Int.one_not_zero; exact H) end].

Ltac fifb x bexp :=
  fif x (Vint (if bexp then Int.one else Int.zero));
  [ forward; entailer!!; unfold bool2val; zhyps; zdec; kill_ne
  | forward; entailer!!; unfold bool2val; zhyps; zdec; kill_ne
  | idtac ].

Ltac bool_branch :=
  match goal with
  | H : context [if ?b then Int.one else _] |- _ =>
      let E := fresh "Eb" in
      destruct b eqn:E; try discriminate; try contradiction;
      try (exfalso; apply H; reflexivity); clear H
  end.

Ltac kill_cases :=
  try (exfalso; lia);
  try match goal with NE : ?x <> ?x |- _ => contradiction (NE eq_refl) end.

(** ** The proof *)

(** The [switch (state)] in the loop is left (by [break]) with: *)
Definition SWP shb shc shs r b ctx buf s pos kt q0 sz0 len0 (k : Z) : environ -> mpred :=
  (EX q : cst, EX sz : Z, EX rc : Z,
  PROP (0 <= sz <= MAXOFF;
        run (negb (kt =? 0)) pos (sublist pos (k + 1) (bytes s)) (adjust q0 sz0) sz0 =
          (if rc =? NGX_OK then OEnd NGX_OK k q sz else OEnd NGX_AGAIN (k + 1) q sz);
        rc = NGX_OK \/ rc = NGX_AGAIN)
  LOCAL (temp _pos (offset_val k buf); temp _state (Vint (Int.repr (cst_code q)));
         temp _rc (vl rc); temp _r r; temp _b b; temp _ctx ctx;
         temp _keep_trailers (Vlong (Int64.repr kt)))
  SEP (dat shc tctx (vl (cst_code q0), (vl sz, len0)) ctx;
       fat shb tbuf (DOT _pos) (offset_val pos buf) b;
       fat shb tbuf (DOT _last) (offset_val (Zlength s) buf) b;
       dat shs (tarray tuchar (Zlength s)) (map Vubyte s) buf))%assert.

(** Prove [step .. = r] from the facts collected along the C branch. *)
Ltac solve_step :=
  repeat match goal with X := _ |- _ => subst X end;
  unfold step, is_digit, is_hexl, is_ext;
  repeat match goal with H : context [Z.lor (Zpos ?a) 32] |- _ =>
    let v := eval vm_compute in (Z.lor (Zpos a) 32) in change (Z.lor (Zpos a) 32) with v in H end;
  repeat match goal with |- context [Z.lor (Zpos ?a) 32] =>
    let v := eval vm_compute in (Z.lor (Zpos a) 32) in change (Z.lor (Zpos a) 32) with v end;
  zhyps;
  rewrite ?Z.gtb_ltb;
  unfold MAXOFF in *; change (9223372036854775807 / 16) with 576460752303423487 in *;
  repeat match goal with
  | H : ?b = true |- context [?b] => progress rewrite H
  | H : ?b = false |- context [?b] => progress rewrite H
  end;
  rewrite ?andb_false_r, ?andb_true_r;
  zdec; try congruence.

(** Leftover equalities between C values and model values. *)
Ltac fix_vals :=
  unfold vl in *;
  repeat match goal with
  | |- context [Int.unsigned (Int.repr ?x)] => rewrite (Int.unsigned_repr x) by rep_lia
  end;
  repeat match goal with
  | |- context [Int.signed (Int.repr ?x)] => rewrite (Int.signed_repr x) by rep_lia
  end;
  rewrite ?add64_repr, ?mul64_repr;
  repeat match goal with |- context [?a - 97 + 10] => replace (a - 97 + 10) with (a - 87) by lia end;
  try reflexivity;
  try (f_equal; f_equal; lia);
  try (apply derives_refl'; repeat f_equal; lia).

(** No signed overflow in [ctx->size * 16 + d]. *)
Ltac ovf :=
  unfold MAXOFF in *; change (9223372036854775807 / 16) with 576460752303423487 in *;
  zhyps; repeat split; rewrite ?Int64.signed_repr by rep_lia; rep_lia.

(** [break] out of [switch (state)]: the loop goes on with [(q', sz')]. *)
Ltac cont_gen brk q' sz' :=
  match goal with Hn : run _ _ _ _ _ = lift ?k ?q ?sz (step ?kt ?q ?sz ?c) |- _ =>
    let Hs := fresh "Hs" in
    assert (Hs : step kt q sz c = RCont q' sz') by solve_step;
    rewrite Hs in Hn; simpl lift in Hn;
    (match brk with true => forward | false => idtac end);
    unfold SWP; Exists q' sz' NGX_AGAIN; entailer!!; fix_vals;
    try apply derives_refl;
    try (unfold MAXOFF in *; change (9223372036854775807 / 16) with 576460752303423487 in *; zhyps; lia)
  end.
Ltac cont q' sz' := cont_gen true q' sz'.
Ltac cont0 q' sz' := cont_gen false q' sz'.

(** [return ..] from inside the loop: the step result is [R]. *)
Ltac stop R :=
  match goal with Hn : run _ _ _ _ _ = lift ?k ?q ?sz (step ?kt ?q ?sz ?c) |- _ =>
    let Hs := fresh "Hs" in
    assert (Hs : step kt q sz c = R) by solve_step;
    match goal with Hst : forall o, lift _ _ _ _ = o -> _ |- _ =>
      let Hp := fresh "Hp" in
      pose proof (Hst (lift k q sz R)) as Hp;
      rewrite Hs in Hp; specialize (Hp eq_refl);
      let Hq := fresh "Hq" in
      assert (Hq : forall k' q' sz', lift k q sz R <> OEnd NGX_AGAIN k' q' sz')
        by (simpl; let E := fresh in intros ? ? ? E; discriminate E);
      specialize (Hp Hq); clear Hq;
      repeat forward;
      rewrite Hp; simpl; entailer!!; fix_vals
    end
  end.

(** After an inner [switch (ch)], [break] out of the outer one. *)
Ltac after_inner :=
  unfold SWP; let q' := fresh "q'" in let sz' := fresh "sz'" in let rc' := fresh "rc'" in
  Intros q' sz' rc'; forward; Exists q' sz' rc'; entailer!!.

Lemma body_ngx_http_parse_chunked :
  semax_body Vprog Gprog f_ngx_http_parse_chunked ngx_http_parse_chunked_spec.
Proof.
  start_function.
  set (n := Zlength s) in *.
  set (bs := bytes s).
  set (KT := negb (kt =? 0)).
  set (qa := adjust q0 sz0).
  assert (Hbs : Zlength bs = n) by (subst bs n; unfold bytes; apply Zlength_map).
  assert_PROP (field_compatible (tarray tuchar n) [] buf) as FCb by entailer!.
  assert (Pbuf : isptr buf) by (destruct FCb; auto).
  assert (LEN := array_len_fits _ _ FCb).
  assert (Hq0 : 0 <= cst_code q0 <= 12) by (destruct q0; simpl; lia).
  forward.
  forward.
  rewrite Int64.unsigned_repr by rep_lia.
  fif _t'1 (Vint (if ((cst_code q0 =? 4) && (sz0 =? 0))%bool then Int.one else Int.zero)).
  { forward. forward. entailer!!. unfold vl. zhyps.
    destruct (Z.eqb_spec (cst_code q0) 4); [|lia]. simpl.
    unfold Int64.eq. rewrite !Int64.unsigned_repr by (unfold MAXOFF in *; rep_lia).
    destruct (zeq sz0 0), (Z.eqb_spec sz0 0); try lia; reflexivity. }
  { forward. entailer!!. zhyps. destruct (Z.eqb_spec (cst_code q0) 4); [lia|reflexivity]. }
  forward_if (PROP () LOCAL (temp _state (Vint (Int.repr (cst_code qa))); temp _r r; temp _b b;
      temp _ctx ctx; temp _keep_trailers (Vlong (Int64.repr kt)))
    SEP (dat shc tctx (vl (cst_code q0), (vl sz0, len0)) ctx;
         fat shb tbuf (DOT _pos) (offset_val pos buf) b;
         fat shb tbuf (DOT _last) (offset_val n buf) b;
         dat shs (tarray tuchar n) (map Vubyte s) buf)).
  { bool_branch. forward. entailer!!. zhyps. subst qa. destruct q0; simpl in *; try lia. subst. reflexivity. }
  { bool_branch. forward. entailer!!. subst qa.
    destruct q0; simpl in *; auto. destruct (Z.eqb_spec sz0 0); [discriminate|reflexivity]. }
  forward.
  forward.
  forward_loop (EX k : Z, EX q : cst, EX sz : Z,
    PROP (pos <= k <= n; run KT pos (sublist pos k bs) qa sz0 = OEnd NGX_AGAIN k q sz;
          0 <= sz <= MAXOFF)
    LOCAL (temp _pos (offset_val k buf); temp _state (Vint (Int.repr (cst_code q)));
           temp _rc (vl NGX_AGAIN); temp _r r; temp _b b; temp _ctx ctx;
           temp _keep_trailers (Vlong (Int64.repr kt)))
    SEP (dat shc tctx (vl (cst_code q0), (vl sz, len0)) ctx;
         fat shb tbuf (DOT _pos) (offset_val pos buf) b;
         fat shb tbuf (DOT _last) (offset_val n buf) b;
         dat shs (tarray tuchar n) (map Vubyte s) buf))
  continue: (EX k : Z, EX q : cst, EX sz : Z,
    PROP (pos <= k < n; run KT pos (sublist pos (k + 1) bs) qa sz0 = OEnd NGX_AGAIN (k + 1) q sz;
          0 <= sz <= MAXOFF)
    LOCAL (temp _pos (offset_val k buf); temp _state (Vint (Int.repr (cst_code q)));
           temp _rc (vl NGX_AGAIN); temp _r r; temp _b b; temp _ctx ctx;
           temp _keep_trailers (Vlong (Int64.repr kt)))
    SEP (dat shc tctx (vl (cst_code q0), (vl sz, len0)) ctx;
         fat shb tbuf (DOT _pos) (offset_val pos buf) b;
         fat shb tbuf (DOT _last) (offset_val n buf) b;
         dat shs (tarray tuchar n) (map Vubyte s) buf))
  break: (EX rc : Z, EX k : Z, EX q : cst, EX sz : Z,
    PROP (pos <= k <= n; run KT pos (skipn (Z.to_nat pos) bs) qa sz0 = OEnd rc k q sz;
          0 <= sz <= MAXOFF; rc = NGX_OK \/ rc = NGX_AGAIN)
    LOCAL (temp _pos (offset_val k buf); temp _state (Vint (Int.repr (cst_code q)));
           temp _rc (vl rc); temp _r r; temp _b b; temp _ctx ctx;
           temp _keep_trailers (Vlong (Int64.repr kt)))
    SEP (dat shc tctx (vl (cst_code q0), (vl sz, len0)) ctx;
         fat shb tbuf (DOT _pos) (offset_val pos buf) b;
         fat shb tbuf (DOT _last) (offset_val n buf) b;
         dat shs (tarray tuchar n) (map Vubyte s) buf)).
  - Exists pos qa sz0. entailer!!. rewrite sublist_nil. reflexivity.
  - Intros k q sz. rename H3 into Hk, H4 into Hrun, H5 into Hsz.
    forward.
    forward_if.
    { apply test_order_offsets; [auto | wvp_buf | wvp_buf]. }
    2: { rewrite (cmp_lt_buf n) in H3 by (auto; lia).
         destruct (Z.ltb_spec k n); [unfold typed_false in H3; simpl in H3; discriminate|].
         forward. Exists NGX_AGAIN k q sz. replace k with n in * by lia. entailer!!.
         rewrite run_full by lia. rewrite Hbs. auto. }
    rewrite (cmp_lt_buf n) in H3 by (auto; lia).
    destruct (Z.ltb_spec k n) as [Hkn|]; [|unfold typed_true in H3; simpl in H3; discriminate].
    clear H3.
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
    assert (Hnext : run KT pos (sublist pos (k + 1) bs) qa sz0 = lift k q sz (step KT q sz c)).
    { rewrite <- Hcz. apply run_next; auto; lia. }
    assert (Hstop : forall o, lift k q sz (step KT q sz c) = o ->
                    (forall k' q' sz', o <> OEnd NGX_AGAIN k' q' sz') ->
                    res_of s pos kt q0 sz0 = finish o).
    { intros o E Ho. unfold res_of, chunked. fold bs KT. f_equal.
      apply (run_stop KT bs pos k qa sz0); auto; try lia. rewrite Hnext; auto. }
    clear Ec Hcz.
    assert (repable_signed (cst_code q)) by (destruct q; simpl; split; rep_lia).
    destruct q eqn:Eq; simpl cst_code.
    all: forward_if (SWP shb shc shs r b ctx buf s pos kt q0 sz0 len0 k); kill_cases.
    all: try (exfalso; lia).
    (* after the switch: [if (rc == NGX_OK) break;] *)
    all: try (lazymatch goal with |- context [SWP] => idtac end;
      unfold SWP; Intros q' sz' rc';
      match goal with H : run _ _ _ _ _ = (if _ =? NGX_OK then _ else _) |- _ =>
        fold bs KT qa in H end;
      match goal with Hrc : _ = NGX_OK \/ _ = NGX_AGAIN |- _ => destruct Hrc; subst end;
      forward_if;
      try (match goal with E : Int64.repr _ = Int64.zero |- _ =>
             apply (f_equal Int64.unsigned) in E; vm_compute in E; discriminate E end);
      try (exfalso; match goal with E : Int64.repr _ <> Int64.repr 0 |- _ =>
             apply E; reflexivity end);
      first
      [ solve [forward; Exists NGX_OK k q' sz'; entailer!!;
          match goal with H5 : run _ _ (sublist _ _ _) _ _ = (if _ then _ else _) |- _ =>
            apply (run_stop KT bs pos k qa sz0); [lia | lia | exact H5 | intros ? ? ? E; discriminate E]
          end]
      | solve [forward; Exists k q' sz'; entailer!!] ]).
    1: { (* sw_chunk_start *)
      fifb _t'2 ((48 <=? c) && (c <=? 57))%bool.
      forward_if.
      { bool_branch. forward. forward. cont CSize (c - 48). }
      bool_branch.
      forward.
      rewrite or32_repr by lia. rewrite !ze8 by (apply lor32_range; lia).
      pose proof (lor32_range c Hc).
      fifb _t'3 ((97 <=? Z.lor c 32) && (Z.lor c 32 <=? 102))%bool.
      forward_if.
      { bool_branch. forward. forward. cont CSize (Z.lor c 32 - 87). }
      bool_branch.
      stop RInval. }
    1: { (* sw_chunk_size *)
      forward.
      forward_if.
      { zhyps. stop RInval. }
      zhyps.
      fifb _t'4 ((48 <=? c) && (c <=? 57))%bool.
      forward_if.
      { bool_branch. forward. forward. all: try solve [entailer!!; ovf].
        cont CSize (sz * 16 + (c - 48)). }
      bool_branch.
      forward.
      rewrite or32_repr by lia. rewrite !ze8 by (apply lor32_range; lia).
      pose proof (lor32_range c Hc).
      fifb _t'5 ((97 <=? Z.lor c 32) && (Z.lor c 32 <=? 102))%bool.
      forward_if.
      { bool_branch. forward. forward. all: try solve [entailer!!; ovf].
        cont CSize (sz * 16 + (Z.lor c 32 - 87)). }
      bool_branch.
      forward.
      match goal with |- semax _ (PROPx ?P (LOCALx ?Q (SEPx ?R))) _ _ =>
        forward_if (PROPx ((sz <> 0) :: P) (LOCALx Q (SEPx R))) end.
      { forward_if (SWP shb shc shs r b ctx buf s pos kt q0 sz0 len0 k).
        - forward. cont CLastExtAlmost sz.
        - forward. cont CLastExt sz.
        - forward. cont CLastExt sz.
        - forward. cont CLastExt sz.
        - stop RInval.
        - after_inner. }
      { forward. entailer!!. }
      Intros.
      forward_if (SWP shb shc shs r b ctx buf s pos kt q0 sz0 len0 k).
      - forward. cont CExtAlmost sz.
      - forward. cont CExt sz.
      - forward. cont CExt sz.
      - forward. cont CExt sz.
      - stop RInval.
      - after_inner. }
    1: { (* sw_chunk_extension *)
      forward_if (SWP shb shc shs r b ctx buf s pos kt q0 sz0 len0 k).
      - forward. cont CExtAlmost sz.
      - stop RInval.
      - cont CExt sz.
      - after_inner. }
    1: { (* sw_chunk_extension_almost_done *)
      forward_if.
      - forward. cont CData sz.
      - stop RInval. }
    1: { (* sw_chunk_data *)
      forward. forward. unfold SWP. Exists CData sz NGX_OK. entailer!!. }
    1: { (* sw_after_data *)
      forward_if (SWP shb shc shs r b ctx buf s pos kt q0 sz0 len0 k).
      - forward. cont CAfterAlmost sz.
      - stop RInval.
      - after_inner. }
    1: { (* sw_after_data_almost_done *)
      forward_if.
      - forward. cont CStart sz.
      - stop RInval. }
    1: { (* sw_last_chunk_extension *)
      forward_if (SWP shb shc shs r b ctx buf s pos kt q0 sz0 len0 k).
      - forward. cont CLastExtAlmost sz.
      - stop RInval.
      - cont CLastExt sz.
      - after_inner. }
    1: { (* sw_last_chunk_extension_almost_done *)
      forward_if.
      - forward_if.
        + stop RDone.
        + forward. cont CTrailer sz.
      - stop RInval. }
    1: { (* sw_trailer *)
      forward_if (SWP shb shc shs r b ctx buf s pos kt q0 sz0 len0 k).
      - forward. cont CTrailerAlmost sz.
      - stop RInval.
      - forward. cont CTHeader sz.
      - after_inner. }
    1: { (* sw_trailer_almost_done *)
      forward_if.
      - stop RDone.
      - stop RInval. }
    1: { (* sw_trailer_header *)
      forward_if (SWP shb shc shs r b ctx buf s pos kt q0 sz0 len0 k).
      - forward. cont CTHeaderAlmost sz.
      - stop RInval.
      - cont CTHeader sz.
      - after_inner. }
    1: { (* sw_trailer_header_almost_done *)
      forward_if.
      - forward. cont CTrailer sz.
      - stop RInval. }
  - (* pos++ *)
    Intros k q sz. forward. Exists (k + 1) q sz. entailer!!.
  - Intros rc k q sz. rename H3 into Hk, H4 into Hrun, H5 into Hsz, H6 into Hrc.
    assert (Hres : res_of s pos kt q0 sz0 = finish (OEnd rc k q sz)).
    { unfold res_of, chunked. fold bs KT qa. rewrite Hrun. reflexivity. }
    assert (repable_signed (cst_code q)) by (destruct q; simpl; split; rep_lia).
    forward. forward. forward.
    forward_if.
    + forward. rewrite Hres. unfold finish. zhyps.
      destruct (Z.gtb_spec sz (MAXOFF - 9)); [|unfold MAXOFF in *; lia].
      simpl. entailer!!.
    + zhyps.
      assert (Hres' : res_of s pos kt q0 sz0 =
                      Result rc (Some (cst_code q)) sz (Some (clen q sz)) (Some k)).
      { rewrite Hres. unfold finish. destruct (Z.gtb_spec sz (MAXOFF - 9)); [unfold MAXOFF in *; lia|].
        reflexivity. }
      clear Hres.
      assert (Hsz9 : sz <= MAXOFF - 9) by (unfold MAXOFF in *; lia).
      forward_if (PROP () LOCAL (temp _rc (vl rc))
        SEP (dat shc tctx (vl (cst_code q), (vl sz, vl (clen q sz))) ctx;
             fat shb tbuf (DOT _pos) (offset_val k buf) b;
             fat shb tbuf (DOT _last) (offset_val n buf) b;
             dat shs (tarray tuchar n) (map Vubyte s) buf)).
      15: { forward. rewrite Hres'. simpl. entailer!!. }
      all: destruct q; simpl cst_code in *; zhyps; try lia; try discriminate;
           try match goal with E : ?x <> ?x |- _ => contradiction (E eq_refl) end.
      2: { (* sw_chunk_size: [ctx->size ? ctx->size + 7 : 2] *)
           forward.
           fif _t'6 (vl (if sz =? 0 then 2 else sz + 7)).
           { forward. forward. zhyps. entailer!!. destruct (Z.eqb_spec sz 0); [contradiction|]. fix_vals. }
           { forward. zhyps. entailer!!. }
           forward.
           { entailer!!. destruct (Z.eqb_spec sz 0);
             rewrite ?Int64.signed_repr by (unfold MAXOFF in *; rep_lia); unfold MAXOFF in *; rep_lia. }
           forward. entailer!!. }
      all: solve [repeat forward; entailer!!; simpl; fix_vals].
Qed.
