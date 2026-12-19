(** * The four script codes a one-variable header compiles to

    ngx_http_script_copy_len_code, ngx_http_script_copy_code,
    ngx_http_script_copy_var_len_code, ngx_http_script_copy_var_code
    (src/http/ngx_http_script.c, 1.31.10, verbatim) meet the contracts of
    Verif_pcr_defs.v that ngx_http_proxy_create_request calls them by. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import ngx_http_proxy_create_request Verif_pcr_defs.

Section Codes.

Variable Rv : mpred.
Variable gv : Z -> bool -> Z -> option (list Z).

Definition Gcodes : funspecs :=
  [ngx_http_get_indexed_variable_spec Rv gv; ngx_http_script_check_length_spec; memcpy_spec].

Lemma ptr_add_long p x :
  isptr p -> 0 <= x <= Int64.max_unsigned ->
  force_val (sem_binary_operation' Oadd (tptr tuchar) tulong p (Vlong (Int64.repr x)))
  = offset_val x p.
Proof.
  intros Pp Hx. destruct p; try contradiction. simpl.
  f_equal. f_equal.
  unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by lia.
  change (Ptrofs.repr 1) with Ptrofs.one. rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
  reflexivity.
Qed.

Lemma vview_some sh s x1 x2 x3 dp v :
  data_at sh tvv (vz (Zlength s), (x1, (x2, (vz 0, (x3, dp))))) v * bytes_at sh s dp
  |-- vview sh (Some s) (x1, x2, x3) dp v.
Proof. unfold vview. apply derives_refl. Qed.

Lemma vview_none sh x1 x2 x3 dp v :
  v <> nullval ->
  data_at sh tvv (vz 0, (x1, (x2, (vz 1, (x3, dp))))) v |-- vview sh None (x1, x2, x3) dp v.
Proof. intro Hn. unfold vview. rewrite if_false by auto. apply derives_refl. Qed.

Lemma body_copy_len :
  semax_body Vprog Gcodes f_ngx_http_script_copy_len_code ngx_http_script_copy_len_code_spec.
Proof.
  start_function. unfold eng_val.
  assert_PROP (isptr (g_ip g)) as Pip by entailer!.
  forward. forward. forward. forward. forward. forward.
Qed.

Lemma body_var_len :
  semax_body Vprog Gcodes f_ngx_http_script_copy_var_len_code (ngx_http_script_copy_var_len_code_spec Rv gv).
Proof.
  start_function.
  destruct g as [ip pos end_ sp buf line args fl sk qu ia lg st rq].
  match goal with Hf : g_flushed _ = true |- _ => cbv [g_flushed] in Hf; subst fl end.
  unfold eng_val; simpl.
  assert_PROP (isptr ip) as Pip by entailer!.
  forward. forward. forward. forward. forward.
  set (g := {| g_ip := ip; g_pos := pos; g_end := end_; g_sp := sp; g_buf := buf; g_line := line;
               g_args := args; g_flushed := true; g_skip := sk; g_quote := qu; g_isargs := ia;
               g_log := lg; g_status := st; g_req := rq |}).
  change ip with (g_ip g). change rq with (g_req g).
  set (g' := g_set_ip (offset_val 16 (g_ip g)) g).
  forward_if (EX v : val, EX dp : val, EX shv : share, EX fl : val * val * val,
    PROP (readable_share shv; is_pointer_or_null v)
    LOCAL (temp _value v; temp _code (g_ip g); temp _e e)
    SEP (data_at Tsh teng (eng_val g') e; data_at sh tvarc (fp, vl i) (g_ip g);
         vview shv (gv ibl ich i) fl dp v; (vview shv (gv ibl ich i) fl dp v -* Rv)%logic;
         ctx_vars shc c ibl ich))%assert.
  - forward. forward.
    forward_call (g_req g, i, c, shc, ibl, ich).
    Intros vret. destruct vret as [[[v dp] shv] fl]. simpl fst in *. simpl snd in *.
    forward. Exists v dp shv fl. entailer!.
    unfold g', g, g_set_ip, eng_val; simpl. apply derives_refl.
  - discriminate.
  - Intros v dp shv fl. destruct fl as [[x1 x2] x3].
    assert (Hvok := H1).
    destruct (gv ibl ich i) as [s|] eqn:Eo.
    + destruct Hvok as [Hb Hs].
      unfold vview at 1. Intros.
      forward_if (PROP () LOCAL (temp _t'3 (Vint Int.one); temp _value v; temp _e e)
        SEP (data_at Tsh teng (eng_val g') e; data_at sh tvarc (fp, vl i) (g_ip g);
             data_at shv tvv (vz (Zlength s), (x1, (x2, (vz 0, (x3, dp))))) v; bytes_at shv s dp;
             (vview shv (Some s) (x1, x2, x3) dp v -* Rv)%logic; ctx_vars shc c ibl ich)).
      * forward. forward. entailer!.
      * assert_PROP (isptr v) as Pv by entailer!. subst v. contradiction.
      * forward_if.
        -- forward.
           sep_apply (vview_some shv s x1 x2 x3 dp v).
           sep_apply (modus_ponens_wand (vview shv (Some s) (x1, x2, x3) dp v) Rv).
           forward. entailer!.
           unfold vz, vlen; simpl. rewrite Int.unsigned_repr by rep_lia. reflexivity.
        -- discriminate.
    + destruct (eq_dec v nullval) as [Hn|Hn].
      * subst v.
        forward_if (PROP () LOCAL (temp _t'3 (Vint Int.zero); temp _value nullval; temp _e e)
          SEP (data_at Tsh teng (eng_val g') e; data_at sh tvarc (fp, vl i) (g_ip g);
               vview shv None (x1, x2, x3) dp nullval;
               (vview shv None (x1, x2, x3) dp nullval -* Rv)%logic; ctx_vars shc c ibl ich)).
        -- contradiction.
        -- forward. entailer!.
        -- forward_if; [contradiction|].
           sep_apply (modus_ponens_wand (vview shv None (x1, x2, x3) dp nullval) Rv).
           forward. entailer!.
      * unfold vview at 1. rewrite if_false by auto.
        forward_if (PROP () LOCAL (temp _t'3 (Vint Int.zero); temp _value v; temp _e e)
          SEP (data_at Tsh teng (eng_val g') e; data_at sh tvarc (fp, vl i) (g_ip g);
               data_at shv tvv (vz 0, (x1, (x2, (vz 1, (x3, dp))))) v;
               (vview shv None (x1, x2, x3) dp v -* Rv)%logic; ctx_vars shc c ibl ich)).
        -- forward. forward. entailer!.
        -- subst v. contradiction.
        -- forward_if; [contradiction|].
           sep_apply (vview_none shv x1 x2 x3 dp v Hn).
           sep_apply (modus_ponens_wand (vview shv None (x1, x2, x3) dp v) Rv).
           forward. entailer!.
Unshelve. all: exact 0.
Qed.

Lemma align8_repr n :
  0 <= n -> n + 7 <= Int64.max_unsigned ->
  Int64.and (Int64.repr (n + 7)) (Int64.not (Int64.repr 7)) = Int64.repr (align8 n).
Proof.
  intros H0 H1. unfold align8. apply Int64.same_bits_eq. intros i Hi.
  rewrite Int64.bits_and, Int64.bits_not, !Int64.testbit_repr by auto.
  change 7 with (Z.ones 3) at 2.
  replace ((n + 7) / 8 * 8) with (Z.shiftl (Z.shiftr (n + 7) 3) 3)
    by (rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia; reflexivity).
  destruct (Z.ltb_spec i 3).
  - rewrite Z.ones_spec_low by lia. rewrite Z.shiftl_spec_low by lia. apply andb_false_r.
  - rewrite Z.ones_spec_high by lia. rewrite Z.shiftl_spec, Z.shiftr_spec by lia.
    replace (i - 3 + 3) with i by lia. apply andb_true_r.
Qed.

(** Close a branch whose test the context decides the other way. *)
Ltac dead :=
  exfalso;
  match goal with
  | H : ?a <> ?a |- _ => apply H; reflexivity
  | H : Int.repr 1 = Int.zero |- _ => apply Int.one_not_zero; exact H
  | H : Int.one = Int.zero |- _ => apply Int.one_not_zero; exact H
  | H : Int.repr 0 <> Int.zero |- _ => apply H; reflexivity
  | H : false = true |- _ => discriminate H
  | H : true = false |- _ => discriminate H
  end.

Lemma add64_repr a b : Int64.add (Int64.repr a) (Int64.repr b) = Int64.repr (a + b).
Proof.
  unfold Int64.add. apply Int64.eqm_samerepr.
  apply Int64.eqm_add; apply Int64.eqm_sym, Int64.eqm_unsigned_repr.
Qed.

Lemma sub64_repr a b : Int64.sub (Int64.repr a) (Int64.repr b) = Int64.repr (a - b).
Proof.
  unfold Int64.sub. apply Int64.eqm_samerepr.
  apply Int64.eqm_sub; apply Int64.eqm_sym, Int64.eqm_unsigned_repr.
Qed.

Lemma add_ptr_long p x :
  isptr p -> 0 <= x <= Int64.max_unsigned ->
  force_val (sem_add_ptr_long tuchar p (Vlong (Int64.repr x))) = offset_val x p.
Proof.
  intros Pp Hx. destruct p; try contradiction. unfold sem_add_ptr_long. simpl.
  f_equal. f_equal.
  unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by lia.
  change (Ptrofs.repr 1) with Ptrofs.one. rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
  reflexivity.
Qed.

Lemma add_ptr_uint p x :
  isptr p -> 0 <= x <= Int.max_unsigned ->
  force_val (sem_add_ptr_int tuchar Unsigned p (Vint (Int.repr x))) = offset_val x p.
Proof.
  intros Pp Hx. destruct p; try contradiction. unfold sem_add_ptr_int. simpl.
  f_equal. f_equal.
  unfold Ptrofs.of_intu, Ptrofs.of_int. rewrite Int.unsigned_repr by lia.
  change (Ptrofs.repr 1) with Ptrofs.one. rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
  reflexivity.
Qed.

(** [e->ip += sizeof(ngx_http_script_copy_code_t) + align(code->len)] *)
Lemma ip_step p n :
  isptr p -> 0 <= n <= Int.max_signed ->
  force_val (sem_add_ptr_long tuchar p
    (Vlong (Int64.add (Ptrofs.to_int64 (Ptrofs.repr 16))
      (Int64.and (Int64.sub (Int64.add (Int64.repr n) (Ptrofs.to_int64 (Ptrofs.repr 8)))
                            (Int64.repr (Int.signed (Int.repr 1))))
                 (Int64.not (Int64.sub (Ptrofs.to_int64 (Ptrofs.repr 8))
                                       (Int64.repr (Int.signed (Int.repr 1))))))))) =
  offset_val (16 + align8 n) p.
Proof.
  intros Pp Hn.
  change (Ptrofs.to_int64 (Ptrofs.repr 16)) with (Int64.repr 16).
  change (Ptrofs.to_int64 (Ptrofs.repr 8)) with (Int64.repr 8).
  change (Int.signed (Int.repr 1)) with 1.
  rewrite add64_repr, !sub64_repr. replace (n + 8 - 1) with (n + 7) by lia.
  change (8 - 1) with 7. rewrite align8_repr by rep_lia. rewrite add64_repr.
  pose proof (align8_le n ltac:(lia)). pose proof (align8_nonneg n ltac:(lia)).
  apply add_ptr_long; auto. rep_lia.
Qed.

Lemma body_copy :
  semax_body Vprog Gcodes f_ngx_http_script_copy_code ngx_http_script_copy_code_spec.
Proof.
  start_function. unfold eng_val.
  pose proof (align8_ge (Zlength s) ltac:(rep_lia)).
  pose proof (align8_le (Zlength s) ltac:(rep_lia)).
  assert_PROP (isptr (g_ip g)) as Pip by entailer!.
  forward. forward. forward. forward.
  destruct (g_skip g) eqn:Esk.
  - (* skipped *) unfold bv at 1 2. simpl (if true then _ else _).
    forward_if (PROP ()
      LOCAL (temp _code (g_ip g); temp _e e)
      SEP (data_at Tsh teng (eng_val g) e;
           data_at sh tcopy (fp, vl (Zlength s)) (g_ip g); bytes_at sh s (offset_val 16 (g_ip g)))).
    + match goal with Hc : Int.repr 1 = Int.zero |- _ => exfalso; apply Int.one_not_zero; exact Hc end.
    + forward. unfold eng_val; rewrite Esk. entailer!.
    + unfold eng_val; rewrite Esk. forward. forward. forward.
      rewrite ip_step by (auto; rep_lia).
      unfold g_set_ip, eng_val; cbn [g_ip g_pos g_end g_sp g_buf g_line g_args g_flushed g_skip g_quote g_isargs g_log g_status g_req]. rewrite Esk. entailer!.
  - (* copied *)
    destruct (H2 eq_refl) as (Hk & Hkc & Hcap & Hpos & Hend & Pd).
    unfold bv at 1 2. simpl (if false then _ else _).
    forward_if (PROP ()
      LOCAL (temp _code (g_ip g); temp _e e)
      SEP (data_at Tsh teng (eng_val (g_set_pos (offset_val (k + Zlength s) d) g)) e;
           data_at sh tcopy (fp, vl (Zlength s)) (g_ip g); bytes_at sh s (offset_val 16 (g_ip g));
           bytes_at Tsh s (g_pos g))).
    + forward.
      replace_SEP 0 (data_at Tsh teng (eng_val g) e).
      { unfold eng_val. rewrite Esk. entailer!. }
      forward_call (e, g, d, k, cap, Zlength s).
      forward_if; [discriminate|].
      forward. forward.
      forward_call (Tsh, g_pos g, sh, offset_val 16 (g_ip g), @inl (list Z * signedness) (reptype tbuf) (s, Unsigned)).
      { simpl. unfold bytes_at. cancel. }
      simpl mc_dst. forward. forward.
      { assert (isptr (g_pos g)) by (rewrite Hpos; destruct d; try contradiction; simpl; auto). entailer!. }
      rewrite add_ptr_long by (try rewrite Hpos; auto; rep_lia).
      rewrite Hpos, offset_offset_val.
      simpl mc_src. unfold bytes_at.
      destruct g as [ip0 pos0 end0 sp0 buf0 line0 args0 fl0 sk0 qu0 ia0 lg0 st0 rq0].
      unfold eng_val, g_set_pos; cbn [fst snd g_ip g_pos g_end g_sp g_buf g_line g_args g_flushed
        g_skip g_quote g_isargs g_log g_status g_req] in *.
      subst pos0. entailer!.
    + dead.
    + unfold eng_val at 1. forward. forward. forward.
      rewrite ip_step by (auto; rep_lia).
      unfold g_set_ip, g_set_pos, eng_val; cbn [g_ip g_pos g_end g_sp g_buf g_line g_args g_flushed
        g_skip g_quote g_isargs g_log g_status g_req]. entailer!.
Qed.


Lemma data_at_0 sh p : data_at_ sh (tarray tuchar 0) p |-- bytes_at sh [] p.
Proof. unfold bytes_at, data_at_. simpl. entailer!. Qed.

Lemma body_copy_var :
  semax_body Vprog Gcodes f_ngx_http_script_copy_var_code (ngx_http_script_copy_var_code_spec Rv gv).
Proof.
  start_function. unfold eng_val.
  assert_PROP (isptr (g_ip g)) as Pip by entailer!.
  forward. forward. forward. forward. forward.
  set (g' := g_set_ip (offset_val 16 (g_ip g)) g).
  replace_SEP 0 (data_at Tsh teng (eng_val g') e).
  { change (Vptrofs (Ptrofs.repr 16)) with (vl 16).
    rewrite add_ptr_long by (auto; rep_lia). unfold g', g_set_ip, eng_val. entailer!. }
  destruct (g_skip g) eqn:Esk.
  - (* skipped *)
    forward_if (PROP () LOCAL ()
      SEP (data_at Tsh teng (eng_val g') e; data_at sh tvarc (fp, vl i) (g_ip g); Rv;
           ctx_vars shc c ibl ich)).
    + dead.
    + forward. entailer!.
    + entailer!.
  - (* copied *)
    match goal with Hs : false = false -> _ |- _ => destruct (Hs eq_refl) as (Hk & Hkc & Hcap & Hpos & Hend & Pd) end.
    match goal with H : g_flushed g = true |- _ => rename H into Hfl end.
    set (o := gv ibl ich i) in *.
    set (gq := g_set_pos (offset_val (k + vlen o) d) g').
    forward_if (PROP () LOCAL ()
      SEP (data_at Tsh teng (eng_val gq) e; data_at sh tvarc (fp, vl i) (g_ip g); Rv;
           ctx_vars shc c ibl ich; bytes_at Tsh (S.vval (gv ibl ich) i) (g_pos g))).
    + forward. unfold eng_val at 1. try rewrite Hfl.
      forward_if (EX v : val, EX dp : val, EX shv : share, EX fl : val * val * val,
        PROP (readable_share shv; is_pointer_or_null v)
        LOCAL (temp _value v; temp _code (g_ip g); temp _e e)
        SEP (data_at Tsh teng (eng_val g') e; data_at sh tvarc (fp, vl i) (g_ip g);
             vview shv o fl dp v; (vview shv o fl dp v -* Rv)%logic;
             ctx_vars shc c ibl ich; data_at_ Tsh (tarray tuchar (vlen o)) (g_pos g)))%assert.
      * forward. forward.
        forward_call (g_req g, i, c, shc, ibl, ich).
        Intros vret. destruct vret as [[[v dp] shv] fl]. simpl fst in *. simpl snd in *.
        forward. Exists v dp shv fl. unfold eng_val. try rewrite Hfl. entailer!. apply derives_refl.
      * match goal with H : Int.repr (if g_flushed g then 1 else 0) = Int.zero |- _ =>
          rewrite Hfl in H end. dead.
      * Intros v dp shv fl. destruct fl as [[x1 x2] x3].
        subst gq. subst o. unfold S.vval.
        match goal with H : vok (gv ibl ich i) |- _ => rename H into Hvok end.
        destruct (gv ibl ich i) as [s|] eqn:Eo.
        -- destruct Hvok as [Hb Hs]. unfold vview at 1. Intros.
           change (vlen (Some s)) with (Zlength s) in *.
           forward_if (PROP () LOCAL (temp _t'5 (Vint Int.one); temp _value v; temp _e e)
             SEP (data_at Tsh teng (eng_val g') e; data_at sh tvarc (fp, vl i) (g_ip g);
                  data_at shv tvv (vz (Zlength s), (x1, (x2, (vz 0, (x3, dp))))) v; bytes_at shv s dp;
                  (vview shv (Some s) (x1, x2, x3) dp v -* Rv)%logic; ctx_vars shc c ibl ich;
                  data_at_ Tsh (tarray tuchar (Zlength s)) (g_pos g))).
           ++ forward. forward. entailer!.
           ++ assert_PROP (isptr v) as Pv by entailer!. subst v. contradiction.
           ++ forward_if.
              ** forward.
                 forward_call (e, g', d, k, cap, Zlength s).
                 forward_if; [discriminate|].
                 unfold eng_val at 1. forward. change (g_pos g') with (g_pos g).
                 assert_PROP (isptr dp) as Pdp by (unfold bytes_at; entailer!).
                 forward. forward.
                 forward_call (Tsh, g_pos g, shv, dp, @inl (list Z * signedness) (reptype tbuf) (s, Unsigned)).
                 all: try solve [simpl; unfold bytes_at; cancel].
                 simpl mc_dst. simpl mc_src.
                 assert (Pq : isptr (g_pos g)) by (rewrite Hpos; destruct d; try contradiction; simpl; auto).
                 forward. forward.
                 replace (force_val (sem_add_ptr_int tuchar Unsigned (g_pos g) (vz (Zlength s))))
                   with (offset_val (Zlength s) (g_pos g))
                   by (symmetry; apply add_ptr_uint; auto; rep_lia).
                 unfold S.vval. rewrite Eo.
                 change (Tint I8 Unsigned noattr) with tuchar.
                 sep_apply (modus_ponens_wand
                   (data_at shv tvv (vz (Zlength s), (x1, (x2, (vz 0, (x3, dp))))) v *
                    data_at shv (tarray tuchar (Zlength s)) (map vz s) dp)%logic Rv).
                 rewrite Hpos, offset_offset_val.
                 unfold eng_val, g', g_set_pos, g_set_ip.
                 cbn [g_ip g_pos g_end g_sp g_buf g_line g_args g_flushed g_skip g_quote g_isargs g_log g_status g_req].
                 entailer!.
              ** dead.
        -- change (vlen None) with 0 in *.
           assert (Eq : g_set_pos (offset_val (k + 0) d) g' = g')
             by (rewrite Z.add_0_r, <- Hpos; unfold g', g_set_pos, g_set_ip; destruct g; reflexivity).
           destruct (eq_dec v nullval) as [Hn|Hn].
           ++ subst v.
              forward_if (PROP () LOCAL (temp _t'5 (Vint Int.zero); temp _value nullval; temp _e e)
                SEP (data_at Tsh teng (eng_val g') e; data_at sh tvarc (fp, vl i) (g_ip g);
                     vview shv None (x1, x2, x3) dp nullval;
                     (vview shv None (x1, x2, x3) dp nullval -* Rv)%logic; ctx_vars shc c ibl ich;
                     data_at_ Tsh (tarray tuchar 0) (g_pos g))).
              ** contradiction.
              ** forward. entailer!.
              ** forward_if; [contradiction|].
                 sep_apply (modus_ponens_wand (vview shv None (x1, x2, x3) dp nullval) Rv).
                 forward. rewrite Eq. unfold S.vval. rewrite Eo.
                 sep_apply (data_at_0 Tsh (g_pos g)). entailer!.
           ++ unfold vview at 1. rewrite if_false by auto.
              forward_if (PROP () LOCAL (temp _t'5 (Vint Int.zero); temp _value v; temp _e e)
                SEP (data_at Tsh teng (eng_val g') e; data_at sh tvarc (fp, vl i) (g_ip g);
                     data_at shv tvv (vz 0, (x1, (x2, (vz 1, (x3, dp))))) v;
                     (vview shv None (x1, x2, x3) dp v -* Rv)%logic; ctx_vars shc c ibl ich;
                     data_at_ Tsh (tarray tuchar 0) (g_pos g))).
              ** forward. forward. entailer!.
              ** subst v. contradiction.
              ** forward_if; [contradiction|].
                 sep_apply (vview_none shv x1 x2 x3 dp v Hn).
                 sep_apply (modus_ponens_wand (vview shv None (x1, x2, x3) dp v) Rv).
                 forward. rewrite Eq. unfold S.vval. rewrite Eo.
                 sep_apply (data_at_0 Tsh (g_pos g)). entailer!.
    + dead.
    + entailer!.
Unshelve. all: exact 0.
Qed.

End Codes.
