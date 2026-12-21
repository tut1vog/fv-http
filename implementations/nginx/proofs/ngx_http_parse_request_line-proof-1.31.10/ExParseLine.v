(** * EX04–EX08: the request-line parser in a verified whole program

    The route of VST 2.17's soundness theorem: a whole Clight program whose
    every function has a [semax_body] ([semax_prog]) runs safely from its
    initial memory ([VstInitSafe.NullExtension_whole_program_sequential_safety_init]).

    [ex_prog s]: the witness program of SAT ([SatParseLine.sat_defs s]:
    nginx's [usual] table, the request, the buffer descriptor and the bytes
    [s]), the unit's own [ngx_http_parse_request_line] (clightgen's
    [f_ngx_http_parse_request_line], unchanged) and a [main] that calls it
    on the static objects and then checks, against constants of the model
    for [s] ([expect_res s = res_of s 0 fresh]), three observable results:
    the return code ([expect_rc]), [b->pos - buf] ([expect_pos]) and
    [r->state] ([expect_state]).  A failed check dereferences a null
    pointer, so the run is stuck there ([check], [crash]).
    - [body_main_ex]: [main]'s body against [main_pre] (the initialised
      globals): SAT's witness gives the parser's whole precondition
      ([ex_glob]), the call uses the unit's contract, and the failing
      branches are unreachable because the contract's results are the model's;
    - [prog_correct]: [semax_prog] of [ex_prog s], with the parser's body
      proof ([Verif_request_line.body_ngx_http_parse_request_line]) and
      [main]'s; the composite environment is the unit's ([cenvP]; compared
      on its data, [comp_env_map]);
    - [ex_init_mem]: the program has an initial memory;
    - [ex_safe] (EX07): from that memory itself, the Clight execution of
      [ex_prog s] is safe for any number of steps.  VST's own
      [NullExtension_whole_program_sequential_safety] states safety in an
      existentially quantified memory; [VstInitSafe] re-proves it keeping
      the equality with the initial memory that VST's proof establishes.
      What safety implies for the parser's results is derived in
      [ExRefine]; nothing here is on termination.

    Premises: [|s| + 1 < 2^64], and [tcb.ec_mem_sub] (that CompCert's
    inline builtins behave the same on a memory with more permissions), the
    hypothesis of VST's own top-level theorem ([tcb.VST_sound]). *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import ngx_http_parse_request_line Verif_request_line_defs SatPre SatParseLine.
From NginxFV Require Verif_request_line.
From NginxFV Require VstInitSafe.
Require VST.floyd.SeparationLogicAsLogicSoundness VST.veric.semax_prog VST.veric.tcb VST.veric.NullExtension VST.sepcomp.step_lemmas VST.sepcomp.semantics VST.veric.Clight_core.
Require Import compcert.export.Clightdefs.
Import Clightdefs.ClightNotations.
Local Open Scope string_scope.
Local Open Scope clight_scope.

Definition _ex_t : ident := $"ex_t".
Definition _ex_p : ident := $"ex_p".
Definition _ex_d : ident := $"ex_d".
Definition _ex_u : ident := $"ex_u".
Definition _ex_z : ident := $"ex_z".

Definition expect_res (s : list byte) := res_of s 0 SpecRequestLine.fresh.
Definition expect_rc (s : list byte) : Z := SpecRequestLine.r_rc (expect_res s).
Definition expect_pos (s : list byte) : Z := SpecRequestLine.pos_after 0 (expect_res s).
Definition expect_state (s : list byte) : Z :=
  match SpecRequestLine.r_state (expect_res s) with
  | Some z => z
  | None => SpecRequestLine.sst_code (SpecRequestLine.s_q SpecRequestLine.fresh)
  end.

Lemma expect_state_vl s :
  opt_l (SpecRequestLine.r_state (expect_res s))
        (vl (SpecRequestLine.sst_code (SpecRequestLine.s_q SpecRequestLine.fresh))) = vl (expect_state s).
Proof. unfold expect_state. destruct (SpecRequestLine.r_state _); reflexivity. Qed.

Definition crash : statement :=
  Sset _ex_z (Ederef (Ecast (Econst_int (Int.repr 0) tint) (tptr tint)) tint).

Definition check (a : expr) (ty : type) (z : Z) : statement :=
  Sifthenelse (Ebinop Cop.One a (Econst_long (Int64.repr z) ty) tint) crash Sskip.

Definition parser_call : statement :=
  Scall (Some _ex_t)
    (Evar _ngx_http_parse_request_line (Tfunction [tptr treq; tptr tbuf] tlong cc_default))
    [Eaddrof (Evar _sat_req treq) (tptr treq); Eaddrof (Evar _sat_b tbuf) (tptr tbuf)].

Definition after_call (s : list byte) : statement :=
  Ssequence (check (Etempvar _ex_t tlong) tlong (expect_rc s))
  (Ssequence (Sset _ex_p (Efield (Evar _sat_b tbuf) _pos (tptr tuchar)))
  (Ssequence (Sset _ex_d (Ebinop Osub (Etempvar _ex_p (tptr tuchar))
                            (Evar _sat_buf (tarray tuchar (Zlength s + 1))) tlong))
  (Ssequence (check (Etempvar _ex_d tlong) tlong (expect_pos s))
  (Ssequence (Sset _ex_u (Efield (Evar _sat_req treq) _state tulong))
  (Ssequence (check (Etempvar _ex_u tulong) tulong (expect_state s))
  (Sreturn (Some (Econst_int (Int.repr 0) tint)))))))).

Definition f_main (s : list byte) : function :=
  {| fn_return := tint; fn_callconv := cc_default; fn_params := nil; fn_vars := nil;
     fn_temps := [(_ex_t, tlong); (_ex_p, tptr tuchar); (_ex_d, tlong); (_ex_u, tulong); (_ex_z, tint)];
     fn_body := Ssequence parser_call (after_call s) |}.

Definition ex_defs (s : list byte) : list (ident * globdef (Ctypes.fundef function) type) :=
  app (sat_defs s)
  [(_ngx_http_parse_request_line, Gfun (Internal f_ngx_http_parse_request_line));
   (_main, Gfun (Internal (f_main s)))].

Definition cenvP := prog_comp_env prog.

Definition ex_prog (s : list byte) : Clight.program :=
  {| prog_defs := ex_defs s; prog_public := [_main]; prog_main := _main;
     prog_types := prog_types prog; prog_comp_env := cenvP;
     prog_comp_env_eq := prog_comp_env_eq prog |}.

Definition Vex (s : list byte) : varspecs :=
  [(_usual, tarray tuint 8); (_sat_req, treq); (_sat_b, tbuf); (_sat_buf, tarray tuchar (Zlength s + 1))].

Definition main_spec_ex (s : list byte) :=
  DECLARE _main
  WITH gv : globals
  PRE [] main_pre (ex_prog s) tt gv
  POST [ tint ] PROP () RETURN (Vint (Int.repr 0)) SEP (TT).

Definition Gex (s : list byte) : funspecs := [ngx_http_parse_request_line_spec; main_spec_ex s].

Lemma ex_vars s : initial_world.prog_vars (ex_prog s) = initial_world.prog_vars (sat_prog s).
Proof. reflexivity. Qed.

Definition ex_R (s : list byte) (gv : globals) : list mpred :=
  [fold_right_sepcon (req_at Ews fx0 (gv _sat_buf)
      (vl (SpecRequestLine.sst_code (SpecRequestLine.s_q SpecRequestLine.fresh)))
      (f_ver fx0) SpecRequestLine.fresh (gv _sat_req));
   field_at Ews tbuf (DOT _pos) (offset_val 0 (gv _sat_buf)) (gv _sat_b);
   field_at Ews tbuf (DOT _last) (offset_val (Zlength s) (gv _sat_buf)) (gv _sat_b);
   dat Ews (tarray tuchar (Zlength s)) (map Vubyte s) (gv _sat_buf);
   memory_block Ews (Zlength s + 1 - Zlength s) (offset_val (Zlength s) (gv _sat_buf));
   dat Ews (tarray tuint 8) usual_vals (gv _usual)].

Lemma ex_glob s (gv : globals) : Zlength s + 1 < Ptrofs.modulus ->
  headptr (gv _usual) -> headptr (gv _sat_req) -> headptr (gv _sat_b) -> headptr (gv _sat_buf) ->
  initialize.globvars2pred gv (initial_world.prog_vars (ex_prog s)) |-- fold_right_sepcon (ex_R s gv) * TT.
Proof.
  intros Hs [bu Hu] [br Hr] [bb Hb] [bf Hf]. rewrite ex_vars.
  unfold initialize.globvars2pred.
  cbn [initial_world.prog_vars initial_world.prog_vars' prog_defs sat_prog sat_defs map fold_right app].
  unfold initialize.globvar2pred. cbn [fst snd gvar_volatile gvar_readonly v_usual req_gv b_gv buf_gv initialize.readonly2share].
  rewrite ?sl_sepcon, ?sl_emp.
  unfold ex_R. rewrite Hu, Hr, Hb, Hf.
  eapply derives_trans.
  { apply sepcon_derives; [apply usual_wit|].
    apply sepcon_derives; [apply req_wit|].
    apply sepcon_derives; [apply (b_wit gv bb bf (Zlength s) Hf)|].
    apply sepcon_derives; [apply (buf_wit gv bf s Hs)|].
    apply derives_refl. }
  rewrite (req_at_buf nullval (Vptr bf Ptrofs.zero)).
  unfold fold_right_sepcon at 2. cancel.
  Unshelve. all: exact 0.
Qed.

Lemma ex_R_eq s gv : fold_right_sepcon (ex_R s gv) =
  (fold_right_sepcon (req_at Ews fx0 (gv _sat_buf)
      (vl (SpecRequestLine.sst_code (SpecRequestLine.s_q SpecRequestLine.fresh)))
      (f_ver fx0) SpecRequestLine.fresh (gv _sat_req)) *
   (field_at Ews tbuf (DOT _pos) (offset_val 0 (gv _sat_buf)) (gv _sat_b) *
   (field_at Ews tbuf (DOT _last) (offset_val (Zlength s) (gv _sat_buf)) (gv _sat_b) *
   (dat Ews (tarray tuchar (Zlength s)) (map Vubyte s) (gv _sat_buf) *
   (memory_block Ews (Zlength s + 1 - Zlength s) (offset_val (Zlength s) (gv _sat_buf)) *
   (dat Ews (tarray tuint 8) usual_vals (gv _usual) * emp))))))%logic.
Proof. reflexivity. Qed.

Opaque ex_R.

Lemma sub_buf (b : block) k n :
  force_val (sem_binary_operation' Osub (tptr tuchar) (tarray tuchar n)
     (offset_val k (Vptr b Ptrofs.zero)) (Vptr b Ptrofs.zero)) = Vlong (Int64.repr k).
Proof.
  unfold sem_binary_operation', Clight_Cop2.sem_sub. simpl.
  unfold Clight_Cop2.sem_sub_pp. simpl.
  destruct (eq_block b b); [|congruence]. simpl.
  rewrite Ptrofs.add_zero_l, Ptrofs.sub_zero_l.
  unfold Ptrofs.divs. rewrite (Ptrofs.signed_repr 1) by (vm_compute; split; discriminate).
  rewrite Z.quot_1_r, Ptrofs.repr_signed.
  unfold Vptrofs. simpl. f_equal. unfold Ptrofs.to_int64. apply Int64.eqm_samerepr.
  unfold Int64.eqm. rewrite <- (Ptrofs.modulus_eq64 eq_refl).
  apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
Qed.

Lemma body_main_ex s : Zlength s + 1 < Ptrofs.modulus ->
  semax_body (Vex s) (Gex s) (f_main s) (main_spec_ex s).
Proof.
  intros Hs. start_function.
  eapply semax_pre with (PROP (headptr (gv _sat_buf)) LOCAL (gvars gv) SEP (fold_right_sepcon (ex_R s gv) * TT)).
  { unfold main_pre_old. intro rho.
    eapply derives_trans with (!! tc_environ Delta rho && (!! (gv = globals_of_env rho) &&
       (globvars2pred gv (prog_vars (ex_prog s)) * has_ext tt)))%logic; [apply derives_refl|].
    apply derives_extract_prop; intro TC. apply derives_extract_prop; intro Eg.
    assert (GD : gvars_denote gv rho) by exact Eg.
    assert (HU : headptr (gv _usual)) by (eapply gvars_denote_HP; eauto; reflexivity).
    assert (HR : headptr (gv _sat_req)) by (eapply gvars_denote_HP; eauto; reflexivity).
    assert (HB : headptr (gv _sat_b)) by (eapply gvars_denote_HP; eauto; reflexivity).
    assert (HF : headptr (gv _sat_buf)) by (eapply gvars_denote_HP; eauto; reflexivity).
    unfold PROPx, LOCALx, SEPx, local, lift1. simpl.
    apply andp_right; [apply prop_right; split; [exact HF | exact I]|].
    apply andp_right; [apply prop_right; split; [exact GD | exact I]|].
    rewrite sepcon_emp.
    eapply derives_trans; [apply sepcon_derives; [apply ex_glob; auto | apply TT_right]|].
    rewrite sepcon_assoc. apply sepcon_derives; [apply derives_refl | apply TT_right]. }
  rewrite (ex_R_eq s gv). Intros. match goal with H: headptr _ |- _ => rename H into HF end.
  unfold f_main, parser_call, after_call, check, crash. cbn [fn_body].
  forward_call (Ews, Ews, Ews, Ews, gv _sat_req, gv _sat_b, gv _sat_buf, s, Zlength s + 1, 0,
                SpecRequestLine.fresh, fx0, gv).
  { apply SpecRequestLine.safe_fresh. }
  fold (expect_res s). rewrite expect_state_vl. fold (expect_rc s) (expect_pos s).
  unfold req_at. cbn [fold_right_sepcon]. Intros.
  unfold after_call, check, crash. forward_if True.
  { exfalso. apply H. reflexivity. }
  { forward. entailer!. }
  Intros. forward. forward.
  { entailer!.
    repeat match goal with |- context [Z.eqb ?a ?b] =>
      replace (Z.eqb a b) with true by (symmetry; apply Z.eqb_eq; reflexivity) end.
    simpl. destruct HF as [bf Hbf]. rewrite Hbf. unfold denote_tc_samebase.
    simpl. unfold sameblock. simpl. destruct (peq bf bf); [|congruence].
    apply andp_right; [apply andp_right|]; apply prop_right; simpl; auto. }
  destruct HF as [bf Hbf]. rewrite Hbf in *. rewrite (sub_buf bf (expect_pos s) (Zlength s + 1)).
  forward_if True.
  { exfalso. apply H. reflexivity. }
  { forward. entailer!. }
  Intros. forward. forward_if True.
  { exfalso. apply H. reflexivity. }
  { forward. entailer!. }
  forward.
Qed.
Definition cdata (c : composite) := (co_su c, co_members c, co_attr c, co_sizeof c, co_alignof c, co_rank c).

Lemma comp_env_map (ce1 ce2 : list (ident * composite)) :
  map (fun pc => (fst pc, cdata (snd pc))) ce1 = map (fun pc => (fst pc, cdata (snd pc))) ce2 -> ce1 = ce2.
Proof.
  revert ce2; induction ce1 as [|[i c] ce1 IH]; intros [|[j d] ce2] H; try discriminate; auto.
  simpl in H. destruct c, d. unfold cdata in H; simpl in H. inversion H; subst.
  f_equal; [f_equal; f_equal; apply proof_irr | apply IH; assumption].
Qed.

Lemma prog_correct s : Zlength s + 1 < Ptrofs.modulus ->
  @semax_prog NullExtension.Espec CompSpecs (ex_prog s) tt (Vex s) (Gex s).
Proof.
  intros Hs.
  split3; [ | | split3; [ | | split]].
  - reflexivity.
  - pose proof (sat_aligned s Hs) as A. unfold initialize.all_initializers_aligned in *.
    exact A.
  - change (prog_comp_env (ex_prog s)) with cenvP. unfold cenvP.
    apply comp_env_map. vm_compute. reflexivity.
  - assert (AUG : augment_funspecs (ex_prog s) (Gex s) = Gex s) by reflexivity.
    rewrite AUG.
    change (prog_funct (ex_prog s)) with
      [(_ngx_http_parse_request_line, Internal f_ngx_http_parse_request_line); (_main, Internal (f_main s))].
    assert (NR : list_norepet (prog_defs_names (ex_prog s))).
    { apply compute_list_norepet_e. reflexivity. }
    destruct (semax_prog.find_funct_ptr_exists (ex_prog s) _ngx_http_parse_request_line
                (Internal f_ngx_http_parse_request_line) NR ltac:(simpl; auto 10)) as (b1 & S1 & F1).
    destruct (semax_prog.find_funct_ptr_exists (ex_prog s) _main (Internal (f_main s)) NR ltac:(simpl; auto 10))
      as (b2 & S2 & F2).
    try_prove_tycontext_subVG Verif_request_line.body_ngx_http_parse_request_line.
    eapply semax_func_cons;
      [ reflexivity | repeat apply Forall_cons; try apply Forall_nil; reflexivity
      | unfold var_sizes_ok; repeat constructor | reflexivity | exact S1 | exact F1 | | ].
    { apply_semax_body Verif_request_line.body_ngx_http_parse_request_line. }
    eapply semax_func_cons;
      [ reflexivity | repeat apply Forall_cons; try apply Forall_nil; reflexivity
      | unfold var_sizes_ok; repeat constructor | reflexivity | exact S2 | exact F2 | | ].
    { apply (body_main_ex s Hs). }
    apply semax_func_nil.
  - unfold match_globvars. simpl. rewrite ?Z.eqb_refl. reflexivity.
  - assert (AUG : augment_funspecs (ex_prog s) (Gex s) = Gex s) by reflexivity.
    rewrite AUG. change (prog_main (ex_prog s)) with _main.
    hnf. eexists.
    try (unfold NDmk_funspec'; rewrite_old_main_pre). reflexivity.
Qed.

Ltac aligned_tac :=
  simpl; repeat split; try exact I;
  first [apply Z.divide_1_l | apply Zmod_divide; [vm_compute; discriminate | vm_compute; reflexivity]].

Lemma ex_init_mem s : exists m, Genv.init_mem (ex_prog s) = Some m.
Proof.
  apply Genv.init_mem_exists. intros id v Hin.
  cbn [prog_defs ex_prog ex_defs sat_defs app In] in Hin.
  repeat (destruct Hin as [Hin|Hin]; [inversion Hin; subst; clear Hin|]); try contradiction.
  - split; [aligned_tac | intros i o Hi; simpl in Hi; repeat (destruct Hi as [Hi|Hi]; [discriminate|]); contradiction].
  - split; [aligned_tac | intros i o Hi; simpl in Hi; repeat (destruct Hi as [Hi|Hi]; [discriminate|]); contradiction].
  - split; [aligned_tac |].
    intros i o Hi. simpl in Hi.
    assert (i = _sat_buf) by (repeat (destruct Hi as [Hi|Hi]; [inversion Hi; reflexivity|]); contradiction). subst i.
    apply Genv.find_symbol_exists with (g := Gvar (buf_gv s)). cbn [prog_defs ex_prog ex_defs sat_defs app In].
    right; right; right; left; reflexivity.
  - split; [apply aligned_int8 |].
    intros i o Hi. apply in_app_or in Hi as [Hi|Hi].
    + apply in_map_iff in Hi as (? & Hi & _). discriminate.
    + simpl in Hi. destruct Hi as [Hi|[]]. discriminate.
Qed.

(** EX07: the Clight execution of the witness program, from its initial
    memory, is safe: it never gets stuck, at any number of steps. *)
Theorem ex_safe s : Zlength s + 1 < Ptrofs.modulus -> tcb.ec_mem_sub ->
  exists m, Genv.init_mem (ex_prog s) = Some m /\
  exists b q,
    Genv.find_symbol (Genv.globalenv (ex_prog s)) (prog_main (ex_prog s)) = Some b /\
    semantics.initial_core (Clight_core.cl_core_sem (Clight.globalenv (ex_prog s)))
      0 m q m (Vptr b Ptrofs.zero) nil /\
    forall n,
      @step_lemmas.dry_safeN _ _ _ unit (semax.genv_symb_injective)
        (Clight_core.cl_core_sem (Clight.globalenv (ex_prog s))) NullExtension.dryspec
        (Clight.genv_genv (Clight.Build_genv (Genv.globalenv (ex_prog s)) (Ctypes.prog_comp_env (ex_prog s))))
        n tt q m.
Proof.
  intros Hs J. destruct (ex_init_mem s) as [m Hm]. exists m. split; [exact Hm|].
  pose proof (prog_correct s Hs) as P.
  pose proof (@SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound NullExtension.Espec CompSpecs
     (ex_prog s) tt (Vex s) (Gex s) P) as P'.
  exact (VstInitSafe.NullExtension_whole_program_sequential_safety_init J (ex_prog s) (Vex s) (Gex s) m P' Hm).
Qed.
