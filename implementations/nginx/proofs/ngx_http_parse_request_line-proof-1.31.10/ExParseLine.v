(** * EX04–EX08: the request-line parser in a verified whole program

    The route of VST 2.17's soundness theorem: a whole Clight program whose
    every function has a [semax_body] ([semax_prog]) runs safely from its
    initial memory ([NullExtension_whole_program_sequential_safety]).

    [ex_prog s]: the witness program of SAT ([SatParseLine.sat_defs s]:
    nginx's [usual] table, the request, the buffer descriptor and the bytes
    [s]) plus [sat_expect], the model's return code for [s]
    ([expect_rc s = r_rc (res_of s 0 fresh)]), the unit's own
    [ngx_http_parse_request_line] (clightgen's [f_ngx_http_parse_request_line],
    unchanged) and a [main] that calls it on the static objects and then
    compares its return value with [sat_expect]: when they differ, [main]
    dereferences a null pointer, so the run is stuck.
    - [body_main_ex]: [main]'s body against [main_pre] (the initialised
      globals): SAT's witness gives the parser's whole precondition
      ([ex_glob]), the call uses the unit's contract, and the comparison
      branch is unreachable because the contract's result is the model's;
    - [prog_correct]: [semax_prog] of [ex_prog s], with the parser's body
      proof ([Verif_request_line.body_ngx_http_parse_request_line]) and
      [main]'s; the composite environment is the unit's ([cenvP]; compared
      on its data, [comp_env_map]);
    - [ex_init_mem]: the program has an initial memory;
    - [ex_safe] (EX07, EX08): from that memory the Clight execution of
      [ex_prog s] is safe for any number of steps.  The run calls the real
      parser body, so it never reaches undefined behaviour, and, if the
      parser returns, its return code is the model's (otherwise the run
      would be stuck).  It says nothing on termination.

    Premises: [|s| + 1 < 2^64], and [tcb.ec_mem_sub] (that CompCert's
    inline builtins behave the same on a memory with more permissions), the
    hypothesis of VST's own top-level theorem ([tcb.VST_sound]). *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import ngx_http_parse_request_line Verif_request_line_defs SatPre SatParseLine.
From NginxFV Require Verif_request_line.
Require VST.floyd.SeparationLogicAsLogicSoundness VST.veric.semax_prog VST.veric.tcb VST.veric.NullExtension VST.sepcomp.step_lemmas VST.sepcomp.semantics VST.veric.Clight_core.
Require Import compcert.export.Clightdefs.
Import Clightdefs.ClightNotations.
Local Open Scope string_scope.
Local Open Scope clight_scope.

Definition _ex_t : ident := $"ex_t".
Definition _sat_expect : ident := $"sat_expect".
Definition _ex_e : ident := $"ex_e".
Definition _ex_z : ident := $"ex_z".

(** The model's return code, stored by the witness program next to the input. *)
Definition expect_rc (s : list byte) : Z :=
  SpecRequestLine.r_rc (res_of s 0 SpecRequestLine.fresh).

Definition expect_gv (s : list byte) : globvar type :=
  {| gvar_info := tulong; gvar_init := [Init_int64 (Int64.repr (expect_rc s))];
     gvar_readonly := false; gvar_volatile := false |}.

Definition f_main : function :=
  {| fn_return := tint; fn_callconv := cc_default; fn_params := nil; fn_vars := nil;
     fn_temps := [(_ex_t, tlong); (_ex_e, tulong); (_ex_z, tint)];
     fn_body :=
       Ssequence
         (Scall (Some _ex_t)
            (Evar _ngx_http_parse_request_line
               (Tfunction [tptr treq; tptr tbuf] tlong cc_default))
            [Eaddrof (Evar _sat_req treq) (tptr treq); Eaddrof (Evar _sat_b tbuf) (tptr tbuf)])
         (Ssequence (Sset _ex_e (Evar _sat_expect tulong))
         (Ssequence
            (Sifthenelse (Ebinop Cop.One (Etempvar _ex_t tlong) (Etempvar _ex_e tulong) tint)
               (* the C result differs from the model's: a null dereference, so the run is stuck *)
               (Sset _ex_z (Ederef (Ecast (Econst_int (Int.repr 0) tint) (tptr tint)) tint))
               Sskip)
            (Sreturn (Some (Econst_int (Int.repr 0) tint))))) |}.

Definition ex_defs (s : list byte) : list (ident * globdef (Ctypes.fundef function) type) :=
  app (sat_defs s)
  [(_sat_expect, Gvar (expect_gv s));
   (_ngx_http_parse_request_line, Gfun (Internal f_ngx_http_parse_request_line));
   (_main, Gfun (Internal f_main))].

(** The unit's composite environment under its own name, so that the
    conversion [prog_comp_env (ex_prog s) = cenvP] never unfolds [prog]. *)
Definition cenvP := prog_comp_env prog.

Definition ex_prog (s : list byte) : Clight.program :=
  {| prog_defs := ex_defs s; prog_public := [_main]; prog_main := _main;
     prog_types := prog_types prog; prog_comp_env := cenvP;
     prog_comp_env_eq := prog_comp_env_eq prog |}.

Definition Vex (s : list byte) : varspecs :=
  [(_usual, tarray tuint 8); (_sat_req, treq); (_sat_b, tbuf); (_sat_buf, tarray tuchar (Zlength s + 1)); (_sat_expect, tulong)].

Definition main_spec_ex (s : list byte) :=
  DECLARE _main
  WITH gv : globals
  PRE [] main_pre (ex_prog s) tt gv
  POST [ tint ] PROP () RETURN (Vint (Int.repr 0)) SEP (TT).

Definition Gex (s : list byte) : funspecs := [ngx_http_parse_request_line_spec; main_spec_ex s].

Lemma ex_vars s : initial_world.prog_vars (ex_prog s) =
  app (initial_world.prog_vars (sat_prog s)) [(_sat_expect, expect_gv s)].
Proof. reflexivity. Qed.

Definition ex_R (s : list byte) (gv : globals) : list mpred :=
  [fold_right_sepcon (req_at Ews fx0 (gv _sat_buf)
      (vl (SpecRequestLine.sst_code (SpecRequestLine.s_q SpecRequestLine.fresh)))
      (f_ver fx0) SpecRequestLine.fresh (gv _sat_req));
   field_at Ews tbuf (DOT _pos) (offset_val 0 (gv _sat_buf)) (gv _sat_b);
   field_at Ews tbuf (DOT _last) (offset_val (Zlength s) (gv _sat_buf)) (gv _sat_b);
   dat Ews (tarray tuchar (Zlength s)) (map Vubyte s) (gv _sat_buf);
   memory_block Ews (Zlength s + 1 - Zlength s) (offset_val (Zlength s) (gv _sat_buf));
   dat Ews (tarray tuint 8) usual_vals (gv _usual);
   dat Ews tulong (Vlong (Int64.repr (expect_rc s))) (gv _sat_expect)].

Lemma expect_init (gv : globals) s :
  initialize.init_data_list2pred gv (gvar_init (expect_gv s)) Ews (gv _sat_expect) =
  (mapsto Ews tulong (gv _sat_expect) (Vlong (Int64.repr (expect_rc s))) * emp)%logic.
Proof. reflexivity. Qed.

Lemma ex_glob s (gv : globals) : Zlength s + 1 < Ptrofs.modulus ->
  headptr (gv _usual) -> headptr (gv _sat_req) -> headptr (gv _sat_b) -> headptr (gv _sat_buf) ->
  headptr (gv _sat_expect) ->
  initialize.globvars2pred gv (initial_world.prog_vars (ex_prog s)) |-- fold_right_sepcon (ex_R s gv) * TT.
Proof.
  intros Hs [bu Hu] [br Hr] [bb Hb] [bf Hf] HE. rewrite ex_vars.
  unfold initialize.globvars2pred.
  cbn [initial_world.prog_vars initial_world.prog_vars' prog_defs sat_prog sat_defs map fold_right app].
  unfold initialize.globvar2pred. cbn [fst snd gvar_volatile gvar_readonly v_usual req_gv b_gv buf_gv expect_gv initialize.readonly2share].
  rewrite ?sl_sepcon, sl_emp.
  unfold ex_R. rewrite Hu, Hr, Hb, Hf.
  eapply derives_trans.
  { apply sepcon_derives; [apply usual_wit|].
    apply sepcon_derives; [apply req_wit|].
    apply sepcon_derives; [apply (b_wit gv bb bf (Zlength s) Hf)|].
    apply sepcon_derives; [apply (buf_wit gv bf s Hs)|].
    apply derives_refl. }
  rewrite (expect_init gv s), sepcon_emp.
  rewrite (req_at_buf nullval (Vptr bf Ptrofs.zero)).
  rewrite (mapsto_data_at'' Ews tulong (Vlong (Int64.repr (expect_rc s))) (Vlong (Int64.repr (expect_rc s)))
             (gv _sat_expect) ltac:(reflexivity) HE (JMeq_refl _)).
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
   (dat Ews (tarray tuint 8) usual_vals (gv _usual) *
   (dat Ews tulong (Vlong (Int64.repr (expect_rc s))) (gv _sat_expect) * emp)))))))%logic.
Proof. reflexivity. Qed.

Opaque ex_R.

Lemma body_main_ex s : Zlength s + 1 < Ptrofs.modulus ->
  semax_body (Vex s) (Gex s) f_main (main_spec_ex s).
Proof.
  intros Hs. start_function.
  eapply semax_pre with (PROP () LOCAL (gvars gv) SEP (fold_right_sepcon (ex_R s gv) * TT)).
  { unfold main_pre_old. intro rho.
    eapply derives_trans with (!! tc_environ Delta rho && (!! (gv = globals_of_env rho) &&
       (globvars2pred gv (prog_vars (ex_prog s)) * has_ext tt)))%logic; [apply derives_refl|].
    apply derives_extract_prop; intro TC. apply derives_extract_prop; intro Eg.
    assert (GD : gvars_denote gv rho) by exact Eg.
    assert (HU : headptr (gv _usual)) by (eapply gvars_denote_HP; eauto; reflexivity).
    assert (HR : headptr (gv _sat_req)) by (eapply gvars_denote_HP; eauto; reflexivity).
    assert (HB : headptr (gv _sat_b)) by (eapply gvars_denote_HP; eauto; reflexivity).
    assert (HF : headptr (gv _sat_buf)) by (eapply gvars_denote_HP; eauto; reflexivity).
    assert (HE : headptr (gv _sat_expect)) by (eapply gvars_denote_HP; eauto; reflexivity).
    unfold PROPx, LOCALx, SEPx, local, lift1. simpl.
    apply andp_right; [apply prop_right; exact I|].
    apply andp_right; [apply prop_right; split; [exact GD | exact I]|].
    rewrite sepcon_emp.
    eapply derives_trans; [apply sepcon_derives; [apply ex_glob; auto | apply TT_right]|].
    rewrite sepcon_assoc. apply sepcon_derives; [apply derives_refl | apply TT_right]. }
  rewrite (ex_R_eq s gv). Intros.
  forward_call (Ews, Ews, Ews, Ews, gv _sat_req, gv _sat_b, gv _sat_buf, s, Zlength s + 1, 0,
                SpecRequestLine.fresh, fx0, gv).
  { apply SpecRequestLine.safe_fresh. }
  forward.
  forward_if (PROP () LOCAL () SEP (TT)).
  { (* unreachable: the C result is the model's *)
    exfalso. apply H. reflexivity. }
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
      [(_ngx_http_parse_request_line, Internal f_ngx_http_parse_request_line); (_main, Internal f_main)].
    assert (NR : list_norepet (prog_defs_names (ex_prog s))).
    { apply compute_list_norepet_e. reflexivity. }
    destruct (semax_prog.find_funct_ptr_exists (ex_prog s) _ngx_http_parse_request_line
                (Internal f_ngx_http_parse_request_line) NR ltac:(simpl; auto 10)) as (b1 & S1 & F1).
    destruct (semax_prog.find_funct_ptr_exists (ex_prog s) _main (Internal f_main) NR ltac:(simpl; auto 10))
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
  - split; [aligned_tac | intros i o Hi; simpl in Hi; repeat (destruct Hi as [Hi|Hi]; [discriminate|]); contradiction].
Qed.

(** EX07: the Clight execution of the witness program, from its initial
    memory, is safe: it never gets stuck, at any number of steps. *)
Theorem ex_safe s : Zlength s + 1 < Ptrofs.modulus -> tcb.ec_mem_sub ->
  exists m, Genv.init_mem (ex_prog s) = Some m /\
  exists b q m',
    Genv.find_symbol (Genv.globalenv (ex_prog s)) (prog_main (ex_prog s)) = Some b /\
    semantics.initial_core (Clight_core.cl_core_sem (Clight.globalenv (ex_prog s)))
      0 m q m' (Vptr b Ptrofs.zero) nil /\
    forall n,
      @step_lemmas.dry_safeN _ _ _ unit (semax.genv_symb_injective)
        (Clight_core.cl_core_sem (Clight.globalenv (ex_prog s))) NullExtension.dryspec
        (Clight.genv_genv (Clight.Build_genv (Genv.globalenv (ex_prog s)) (Ctypes.prog_comp_env (ex_prog s))))
        n tt q m'.
Proof.
  intros Hs J. destruct (ex_init_mem s) as [m Hm]. exists m. split; [exact Hm|].
  pose proof (prog_correct s Hs) as P.
  pose proof (@SeparationLogicAsLogicSoundness.MainTheorem.CSHL_Sound.semax_prog_sound NullExtension.Espec CompSpecs
     (ex_prog s) tt (Vex s) (Gex s) P) as P'.
  exact (NullExtension.NullExtension_whole_program_sequential_safety J (ex_prog s) (Vex s) (Gex s) m P' Hm).
Qed.
