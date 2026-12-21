(** * EX11–EX19: explicit execution refinement of the request-line parser

    The run of [ExParseLine.ex_prog s] in VST's Clight_core semantics (the
    semantics of [ExParseLine.ex_safe]), with its states named, and what
    the safety of that run gives about them.  No hypothesis here assumes
    the model's values: the relations are Clight's, and the model enters
    only through the constants [main] compares with.
    - EX11 [ex_steps], [ex_reach]: [n] steps, any number of steps;
    - EX12 [ex_init] (initial memory and [main]'s call), [parser_entry]
      (the call of the real parser body on the static request and buffer
      descriptor, returning into [main]), [parser_returns v m'] (a reached
      state where the parser has returned [v] into [main], memory [m']);
    - EX13 [reach_entry]: three steps lead from the initial state to the
      parser's entry, without changing the memory;
    - EX14 [entry_witness]: at that entry, [b->pos] and [b->last] point to
      the buffer's offsets [0] and [|s|], and the buffer holds the bytes of
      [s]: SAT's witness, read in the initial memory;
    - EX15 [init_safe], [safe_reach]: the initial state is safe and so is
      every reachable state ([safe_all]: [dry_safeN] at every [n]);
    - EX16 [crash_unsafe], [check_tmp]: a failed check is stuck, so in a
      safe run each check passes and pins the checked value;
    - EX17 [parser_return_correct], [parser_rc]: if the parser returns [v],
      then [v = Vlong (Int64.repr (expect_rc s))], and read as a signed
      64-bit integer it is the model's return code ([expect_rc_range]);
    - EX19 (same theorem): in the memory at that return, [b->pos] (offset
      0 of [sat_b]) is [&sat_buf[expect_pos s]] and [r->state] (offset 576
      of [sat_req], an [unsigned long]) is [expect_state s].

    Safety, partial correctness and termination stay separate: the results
    hold for a run that returns; that the parser returns is not shown. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import ngx_http_parse_request_line Verif_request_line_defs SatParseLine.
From NginxFV Require Import ExParseLine.
Require VST.veric.Clight_core VST.sepcomp.semantics VST.sepcomp.semantics_lemmas VST.sepcomp.step_lemmas
        VST.veric.semax_lemmas VST.veric.NullExtension VST.veric.semax.
Import Clight_core.

Strategy opaque [cenvP].

(** ** Generic facts on Clight_core runs *)
Section Gen.
Variable ge : Clight.genv.

Definition csem := cl_core_sem ge.

Definition safe_all (q : CC_core) (m : mem) : Prop :=
  forall n, @step_lemmas.dry_safeN _ _ _ unit semax.genv_symb_injective csem NullExtension.dryspec
              (Clight.genv_genv ge) n tt q m.

Lemma csem_fun : step_lemmas.corestep_fun csem.
Proof. intros m q m1 q1 m2 q2 H1 H2. exact (semax_lemmas.cl_corestep_fun _ _ _ _ _ _ _ H1 H2). Qed.

Lemma safe_reach q m n q' m' :
  safe_all q m -> semantics_lemmas.corestepN csem n q m q' m' -> safe_all q' m'.
Proof.
  intros S H k. eapply step_lemmas.safe_corestepN_forward; [apply csem_fun | exact H | apply S].
Qed.

Lemma safe_step q m :
  safe_all q m -> cl_halted q = None -> cl_at_external q = None ->
  exists q' m', cl_step ge q m q' m' /\ safe_all q' m'.
Proof.
  intros S H1 H2. pose proof (S 1%nat) as S1. inversion S1; subst.
  - exists c', m'. split; [exact H0|].
    intros k. eapply step_lemmas.safe_corestep_forward; [apply csem_fun | exact H0 | apply S].
  - simpl in H0. congruence.
  - simpl in H0. congruence.
Qed.

Lemma crash_stuck f k e le m q' m' : ~ cl_step ge (State f crash k e le) m q' m'.
Proof.
  intros H. unfold crash in H. inversion H; subst.
  match goal with H : Clight.eval_expr _ _ _ _ _ _ |- _ => inversion H; subst; clear H end.
  match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H; subst; clear H end.
  match goal with H : Clight.eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inversion H; subst; clear H end;
  [| match goal with H : Clight.eval_lvalue _ _ _ _ (Ecast _ _) _ _ _ |- _ => inversion H end].
  match goal with H : Clight.eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inversion H; subst; clear H end;
  [| match goal with H : Clight.eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inversion H end].
  all: try (simpl in *; discriminate).
  all: match goal with H : _ \/ _ |- _ => destruct H; discriminate end.
Qed.

Lemma crash_unsafe f k e le m : ~ safe_all (State f crash k e le) m.
Proof.
  intros S. destruct (safe_step _ _ S eq_refl eq_refl) as (q' & m' & H & _).
  exact (crash_stuck _ _ _ _ _ _ _ H).
Qed.

End Gen.

(** ** EX11–EX12: the run of [ex_prog s], its parser entry and return states *)
Section Run.
Variable s : list byte.

Definition gex : Clight.genv := Clight.globalenv (ex_prog s).

(** EX11: [n] steps of the Clight_core semantics, the relation of [ex_safe]. *)
Definition ex_steps (n : nat) (q : CC_core) (m : mem) (q' : CC_core) (m' : mem) : Prop :=
  semantics_lemmas.corestepN (csem gex) n q m q' m'.
Definition ex_reach (q : CC_core) (m : mem) (q' : CC_core) (m' : mem) : Prop :=
  exists n, ex_steps n q m q' m'.

(** The program's initial state: its initial memory and [main]'s call. *)
Definition ex_init (m : mem) (q : CC_core) : Prop :=
  Genv.init_mem (ex_prog s) = Some m /\
  exists b, Genv.find_symbol (Genv.globalenv (ex_prog s)) _main = Some b /\
    semantics.initial_core (csem gex) 0 m q m (Vptr b Ptrofs.zero) nil.

(** [main]'s temporaries at entry and its continuation during the call. *)
Definition le0 : temp_env := Clight.create_undef_temps (fn_temps (f_main s)).
Definition main_k : cont := Kcall (Some _ex_t) (f_main s) empty_env le0 (Kseq (after_call s) Kstop).

(** EX12: the parser's entry state: the call of the real body on the
    addresses of the static request and buffer descriptor, returning into [main]. *)
Definition parser_entry (q : CC_core) : Prop :=
  exists br bb, Genv.find_symbol (Genv.globalenv (ex_prog s)) _sat_req = Some br /\ Genv.find_symbol (Genv.globalenv (ex_prog s)) _sat_b = Some bb /\
    q = Callstate (Internal f_ngx_http_parse_request_line)
          [Vptr br Ptrofs.zero; Vptr bb Ptrofs.zero] main_k.

(** EX12: a normal return of the parser with value [v] in memory [m'], reached from the initial state. *)
Definition parser_returns (v : val) (m' : mem) : Prop :=
  exists m0 q0, ex_init m0 q0 /\ ex_reach q0 m0 (Returnstate v main_k) m'.

Lemma ex_norepet : list_norepet (prog_defs_names (ex_prog s)).
Proof. apply compute_list_norepet_e. reflexivity. Qed.

Lemma sym_exists id g : In (id, g) (prog_defs (ex_prog s)) -> exists b, Genv.find_symbol (Genv.globalenv (ex_prog s)) id = Some b.
Proof. intros H. exact (Genv.find_symbol_exists (program_of_program (ex_prog s)) id g H). Qed.

Lemma init_state m q : ex_init m q -> q = Callstate (Internal (f_main s)) nil Kstop.
Proof.
  intros [_ (b & Hb & Hi)].
  destruct (semax_prog.find_funct_ptr_exists (ex_prog s) _main (Internal (f_main s)) ex_norepet
              ltac:(simpl; auto 10)) as (b' & S' & F').
  rewrite Hb in S'. inversion S'; subst b'.
  simpl in Hi. unfold cl_initial_core in Hi.
  destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [|congruence].
  change (Genv.find_funct_ptr gex b) with (Genv.find_funct_ptr (Genv.globalenv (ex_prog s)) b) in Hi.
  change (@Genv.find_funct_ptr Clight.fundef type) with (@Genv.find_funct_ptr (fundef function) type) in Hi. rewrite F' in Hi. injection Hi as <-. reflexivity.
Qed.

(** EX13: three steps lead from the initial state to the parser's entry,
    without touching the memory. *)
Theorem reach_entry m q0 : ex_init m q0 ->
  exists q, ex_steps 3 q0 m q m /\ parser_entry q.
Proof.
  intros I. rewrite (init_state m q0 I).
  destruct (semax_prog.find_funct_ptr_exists (ex_prog s) _ngx_http_parse_request_line
              (Internal f_ngx_http_parse_request_line) ex_norepet ltac:(simpl; auto 10)) as (bp & Sp & Fp).
  destruct (sym_exists _sat_req (Gvar req_gv) ltac:(simpl; auto 10)) as [br Hr].
  destruct (sym_exists _sat_b (Gvar (b_gv (Zlength s))) ltac:(simpl; auto 10)) as [bb Hbb].
  exists (Callstate (Internal f_ngx_http_parse_request_line)
          [Vptr br Ptrofs.zero; Vptr bb Ptrofs.zero] main_k).
  split; [| exists br, bb; auto].
  unfold ex_steps. simpl.
  exists (State (f_main s) (fn_body (f_main s)) Kstop empty_env le0), m. split.
  { apply step_internal_function. econstructor; simpl.
    - constructor.
    - constructor.
    - intros ? ? [].
    - constructor.
    - reflexivity. }
  exists (State (f_main s) parser_call (Kseq (after_call s) Kstop) empty_env le0), m. split.
  { apply step_seq. }
  exists (Callstate (Internal f_ngx_http_parse_request_line)
          [Vptr br Ptrofs.zero; Vptr bb Ptrofs.zero] main_k), m. split; [| reflexivity].
  eapply step_call with (vf := Vptr bp Ptrofs.zero); [reflexivity | | | | reflexivity].
  - eapply Clight.eval_Elvalue.
    + apply Clight.eval_Evar_global; [reflexivity | exact Sp].
    + apply Clight.deref_loc_reference. reflexivity.
  - econstructor.
    + apply Clight.eval_Eaddrof. apply Clight.eval_Evar_global; [reflexivity | exact Hr].
    + reflexivity.
    + econstructor.
      * apply Clight.eval_Eaddrof. apply Clight.eval_Evar_global; [reflexivity | exact Hbb].
      * reflexivity.
      * constructor.
  - simpl. destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [|congruence]. exact Fp.
Qed.

End Run.

(** ** EX16: a failed check is stuck; a passed check pins the value *)

Ltac inv_eval :=
  repeat match goal with
  | H : Clight.eval_expr _ _ _ _ _ _ |- _ => inversion H; subst; clear H
  | H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H; subst; clear H
  end.

Lemma check_tmp ge f id ty z k e le m q' m' :
  (ty = tlong \/ ty = tulong) ->
  cl_step ge (State f (check (Etempvar id ty) ty z) k e le) m q' m' -> safe_all ge q' m' ->
  Maps.PTree.get id le = Some (Vlong (Int64.repr z)) /\ q' = State f Sskip k e le /\ m' = m.
Proof.
  intros Hty H S. unfold check in H. inversion H; subst; clear H.
  all: try (match goal with H : (Sifthenelse _ _ _ = _) \/ _ |- _ => destruct H; discriminate end).
  match goal with H : Cop.bool_val _ _ _ = Some ?b |- _ => destruct b end.
  - exfalso. exact (crash_unsafe _ _ _ _ _ _ S).
  - split; [|split; reflexivity].
    inv_eval.
    rename H2 into Hle. rename H6 into Hop. rename H12 into Hb.
    destruct Hty; subst; destruct v0; simpl in Hop; try discriminate.
    all: unfold Cop.sem_cmp in Hop; simpl in Hop; inversion Hop; subst; clear Hop.
    all: revert Hb; simpl.
    all: match goal with |- context [Int64.eq ?a ?b] => destruct (Int64.eq a b) eqn:E end.
    all: simpl; intro Hb; try discriminate.
    all: apply Int64.same_if_eq in E; subst; assumption.
Qed.


(** ** Deterministic steps of [main]'s straight-line code *)

Lemma inv_skip_seq ge f s0 k e le m q' m' :
  cl_step ge (State f Sskip (Kseq s0 k) e le) m q' m' -> q' = State f s0 k e le /\ m' = m.
Proof.
  intros H. inversion H; subst; auto.
  - simpl in *. contradiction.
Qed.

Lemma inv_seq ge f s1 s2 k e le m q' m' :
  cl_step ge (State f (Ssequence s1 s2) k e le) m q' m' -> q' = State f s1 (Kseq s2 k) e le /\ m' = m.
Proof.
  intros H. inversion H; subst; auto.
  all: match goal with H' : _ \/ _ |- _ => destruct H'; discriminate end.
Qed.

Lemma inv_set ge f id a k e le m q' m' :
  cl_step ge (State f (Sset id a) k e le) m q' m' ->
  exists v, Clight.eval_expr ge e le m a v /\ q' = State f Sskip k e (Maps.PTree.set id v le) /\ m' = m.
Proof.
  intros H. inversion H; subst; eauto.
  all: match goal with H' : _ \/ _ |- _ => destruct H'; discriminate end.
Qed.

Lemma inv_ret ge v o f e le k m q' m' :
  cl_step ge (Returnstate v (Kcall o f e le k)) m q' m' ->
  q' = State f Sskip k e (set_opttemp o v le) /\ m' = m.
Proof. intros H. inversion H; subst; auto. Qed.

Ltac get_step :=
  match goal with Hsf : safe_all _ _ _ |- _ =>
    let q := fresh "q" in let mm := fresh "mm" in let H := fresh "Hst" in let S' := fresh "Sf" in
    destruct (safe_step _ _ _ Hsf eq_refl eq_refl) as (q & mm & H & S'); clear Hsf; revert H
  end.

Ltac adv lem := get_step; let H := fresh "Hst" in intro H; apply lem in H; destruct H as [-> ->].

Ltac adv_set v Hv := get_step; let H := fresh "Hst" in intro H; apply inv_set in H; destruct H as (v & Hv & -> & ->).

Ltac adv_check Hle := get_step; let H := fresh "Hst" in intro H;
  let Hty := fresh "Hty" in
  match type of H with cl_step _ (State _ (check _ ?ty _) _ _ _) _ _ _ =>
    assert (Hty : ty = tlong \/ ty = tulong) by (first [left; reflexivity | right; reflexivity]) end;
  match goal with Hsf : safe_all _ _ _ |- _ =>
    destruct (check_tmp _ _ _ _ _ _ _ _ _ _ _ Hty H Hsf) as (Hle & -> & ->) end.

(** ** Field offsets of the unit's composite environment *)

Lemma off_pos co d bf :
  Maps.PTree.get _ngx_buf_s cenvP = Some co ->
  Ctypes.field_offset cenvP _pos (co_members co) = Errors.OK (d, bf) -> d = 0 /\ bf = Full.
Proof.
  intros H1 H2.
  assert (A : option_map co_members (Maps.PTree.get _ngx_buf_s cenvP) = Some (co_members co)) by (rewrite H1; reflexivity).
  revert H2. generalize (co_members co) A. intros ms Hm. vm_compute in Hm. inversion Hm; subst.
  vm_compute. intros H; inversion H; auto.
Qed.

Lemma off_state co d bf :
  Maps.PTree.get _ngx_http_request_s cenvP = Some co ->
  Ctypes.field_offset cenvP _state (co_members co) = Errors.OK (d, bf) -> d = 576 /\ bf = Full.
Proof.
  intros H1 H2.
  assert (A : option_map co_members (Maps.PTree.get _ngx_http_request_s cenvP) = Some (co_members co)) by (rewrite H1; reflexivity).
  revert H2. generalize (co_members co) A. intros ms Hm. vm_compute in Hm. inversion Hm; subst.
  vm_compute. intros H; inversion H; auto.
Qed.

(** ** EX15–EX17, EX19: from a normal return of the parser *)
Section After.
Variable s : list byte.
Hypothesis Hs : Zlength s + 1 < Ptrofs.modulus.
Hypothesis J : tcb.ec_mem_sub.

(** EX15: the initial state is safe, and so is every state reached from it. *)
Lemma init_safe m q : ex_init s m q -> safe_all (gex s) q m.
Proof.
  intros I0. destruct (ex_safe s Hs J) as (m1 & Hm1 & b & q1 & Hb & Hi & S).
  assert (I1 : ex_init s m1 q1) by (split; [exact Hm1 | exists b; split; [exact Hb | exact Hi]]).
  pose proof (init_state s m q I0) as E0. pose proof (init_state s m1 q1 I1) as E1.
  destruct I0 as (Hm & _). rewrite Hm in Hm1. inversion Hm1; subst m1.
  rewrite E0, <- E1. exact S.
Qed.

Lemma after_return_chain v m' :
  safe_all (gex s) (Returnstate v (main_k s)) m' ->
  v = Vlong (Int64.repr (expect_rc s)) /\
  (exists vp vd vu,
     Clight.eval_expr (gex s) empty_env (Maps.PTree.set _ex_t v (le0 s)) m'
        (Efield (Evar _sat_b tbuf) _pos (tptr tuchar)) vp /\
     Clight.eval_expr (gex s) empty_env (Maps.PTree.set _ex_p vp (Maps.PTree.set _ex_t v (le0 s))) m'
        (Ebinop Osub (Etempvar _ex_p (tptr tuchar)) (Evar _sat_buf (tarray tuchar (Zlength s + 1))) tlong) vd /\
     vd = Vlong (Int64.repr (expect_pos s)) /\
     Clight.eval_expr (gex s) empty_env
        (Maps.PTree.set _ex_d vd (Maps.PTree.set _ex_p vp (Maps.PTree.set _ex_t v (le0 s)))) m'
        (Efield (Evar _sat_req treq) _state tulong) vu /\
     vu = Vlong (Int64.repr (expect_state s))).
Proof.
  intros Sf. unfold main_k in Sf.
  adv inv_ret. simpl set_opttemp in *.
  adv inv_skip_seq. unfold after_call in *.
  adv inv_seq.
  adv_check H1. rewrite Maps.PTree.gss in H1. inversion H1; subst v. split; [reflexivity|].
  adv inv_skip_seq. adv inv_seq.
  adv_set vp Hp.
  adv inv_skip_seq. adv inv_seq.
  adv_set vd Hd.
  adv inv_skip_seq. adv inv_seq.
  adv_check H2. rewrite Maps.PTree.gss in H2. inversion H2; subst vd.
  adv inv_skip_seq. adv inv_seq.
  adv_set vu Hu.
  adv inv_skip_seq. adv inv_seq.
  adv_check H3. rewrite Maps.PTree.gss in H3. inversion H3; subst vu.
  exists vp, (Vlong (Int64.repr (expect_pos s))), (Vlong (Int64.repr (expect_state s))).
  repeat split; assumption.
Qed.
End After.
Ltac dacc := try (match goal with Ha : access_mode _ = _ |- _ => discriminate Ha end).

Lemma eval_pos s le m vp :
  Clight.eval_expr (gex s) empty_env le m (Efield (Evar _sat_b tbuf) _pos (tptr tuchar)) vp ->
  exists bb, Genv.find_symbol (gex s) _sat_b = Some bb /\ Mem.loadv Mptr m (Vptr bb Ptrofs.zero) = Some vp.
Proof.
  intros H.
  inversion H; subst; clear H.
  inversion H0; subst; clear H0; [| discriminate H5].
  inversion H5; subst; clear H5.
  inversion H4; subst; clear H4.
  inversion H; subst; clear H; [rewrite Maps.PTree.gempty in *; discriminate |].
  change (typeof (Evar _sat_b tbuf)) with tbuf in H0.
  inversion H0; subst; clear H0; dacc.
  all: change (genv_cenv (gex s)) with cenvP in H9, H10.
  all: destruct (off_pos _ _ _ H9 H10) as [-> ->].
  all: change (typeof (Efield (Evar _sat_b tbuf) _pos (tptr tuchar))) with (tptr tuchar) in H1.
  all: inversion H1; subst; clear H1; dacc.
  simpl in H. inversion H; subst; clear H.
  exists loc. split; [exact H8|]. rewrite Ptrofs.add_zero_l in H0. exact H0.
Qed.

Lemma eval_state s le m vu :
  Clight.eval_expr (gex s) empty_env le m (Efield (Evar _sat_req treq) _state tulong) vu ->
  exists br, Genv.find_symbol (gex s) _sat_req = Some br /\ Mem.loadv Mint64 m (Vptr br (Ptrofs.repr 576)) = Some vu.
Proof.
  intros H.
  inversion H; subst; clear H.
  inversion H0; subst; clear H0; [| discriminate H5].
  inversion H5; subst; clear H5.
  inversion H4; subst; clear H4.
  inversion H; subst; clear H; [rewrite Maps.PTree.gempty in *; discriminate |].
  change (typeof (Evar _sat_req treq)) with treq in H0.
  inversion H0; subst; clear H0; dacc.
  all: change (genv_cenv (gex s)) with cenvP in H9, H10.
  all: destruct (off_state _ _ _ H9 H10) as [-> ->].
  all: change (typeof (Efield (Evar _sat_req treq) _state tulong)) with tulong in H1.
  all: inversion H1; subst; clear H1; dacc.
  simpl in H. inversion H; subst; clear H.
  exists loc. split; [exact H8|]. rewrite Ptrofs.add_zero_l in H0. exact H0.
Qed.

Lemma eval_sub s le m vp z :
  Maps.PTree.get _ex_p le = Some vp ->
  Clight.eval_expr (gex s) empty_env le m
    (Ebinop Osub (Etempvar _ex_p (tptr tuchar)) (Evar _sat_buf (tarray tuchar (Zlength s + 1))) tlong)
    (Vlong (Int64.repr z)) ->
  exists bf, Genv.find_symbol (gex s) _sat_buf = Some bf /\ vp = Vptr bf (Ptrofs.repr z).
Proof.
  intros Hp H.
  inversion H; subst; clear H; [| inversion H0].
  inversion H5; subst; clear H5; [| inversion H]. rewrite Hp in H2. inversion H2; subst; clear H2.
  inversion H6; subst; clear H6.
  inversion H; subst; clear H; [rewrite Maps.PTree.gempty in *; discriminate |].
  change (typeof (Evar _sat_buf (tarray tuchar (Zlength s + 1)))) with (tarray tuchar (Zlength s + 1)) in H0, H7.
  change (typeof (Etempvar _ex_p (tptr tuchar))) with (tptr tuchar) in H7.
  inversion H0; subst; clear H0; dacc.
  match type of H7 with sem_binary_operation _ _ ?x _ _ _ _ = _ => destruct x; simpl in H7; try discriminate end.
  unfold Cop.sem_sub in H7. simpl in H7.
  destruct (eq_block b loc); [subst | discriminate]. simpl in H7.
  inversion H7 as [E]; clear H7.
  exists loc. split; [exact H8|]. f_equal.
  rewrite Ptrofs.sub_zero_l in E.
  unfold Ptrofs.divs in E. rewrite (Ptrofs.signed_repr 1) in E by (vm_compute; split; discriminate).
  rewrite Z.quot_1_r, Ptrofs.repr_signed in E.
  rewrite !Int64.Z_mod_modulus_eq in E.
  rewrite <- (Ptrofs.repr_unsigned i). apply Ptrofs.eqm_samerepr.
  unfold Ptrofs.eqm. rewrite (Ptrofs.modulus_eq64 eq_refl).
  exists (Ptrofs.unsigned i / Int64.modulus - z / Int64.modulus).
  pose proof (Z.div_mod (Ptrofs.unsigned i) Int64.modulus ltac:(discriminate)) as D1.
  pose proof (Z.div_mod z Int64.modulus ltac:(discriminate)) as D2.
  rewrite E in D1. remember (Ptrofs.unsigned i) as a. remember Int64.modulus as M.
  remember (a / M) as A. remember (z / M) as B. remember (z mod M) as r.
  nia.
Qed.

(** EX17, EX19 *)
Theorem parser_return_correct s v m' :
  Zlength s + 1 < Ptrofs.modulus -> tcb.ec_mem_sub -> parser_returns s v m' ->
  v = Vlong (Int64.repr (expect_rc s)) /\
  (exists bb bf, Genv.find_symbol (gex s) _sat_b = Some bb /\ Genv.find_symbol (gex s) _sat_buf = Some bf /\
     Mem.loadv Mptr m' (Vptr bb Ptrofs.zero) = Some (Vptr bf (Ptrofs.repr (expect_pos s)))) /\
  (exists br, Genv.find_symbol (gex s) _sat_req = Some br /\
     Mem.loadv Mint64 m' (Vptr br (Ptrofs.repr 576)) = Some (Vlong (Int64.repr (expect_state s)))).
Proof.
  intros Hs J (m0 & q0 & I0 & n & R).
  pose proof (safe_reach _ _ _ _ _ _ (init_safe s Hs J m0 q0 I0) R) as S.
  destruct (after_return_chain s v m' S) as (-> & vp & vd & vu & Hp & Hd & -> & Hu & ->).
  split; [reflexivity|].
  destruct (eval_pos _ _ _ _ Hp) as (bb & Hbb & Lp).
  destruct (eval_sub s _ m' vp (expect_pos s) ltac:(rewrite Maps.PTree.gss; reflexivity) Hd)
    as (bf & Hbf & ->).
  destruct (eval_state _ _ _ _ Hu) as (br & Hbr & Lu).
  split; [exists bb, bf; auto | exists br; auto].
Qed.

Lemma expect_rc_range s : -2 <= expect_rc s <= 13.
Proof.
  unfold expect_rc, expect_res, res_of, SpecRequestLine.parse.
  destruct (SpecRequestLine.run _ _ _ _) as [k s'|k s'|rc s'] eqn:E; cbn [SpecRequestLine.finish SpecRequestLine.r_rc].
  - unfold SpecRequestLine.NGX_AGAIN. lia.
  - destruct (andb _ _); unfold SpecRequestLine.INVALID_09_METHOD, SpecRequestLine.NGX_OK; lia.
  - apply SpecRequestLine.run_err_rc in E. lia.
Qed.

(** EX17: the parser's return value, as a signed 64-bit integer, is the model's return code. *)
Corollary parser_rc s rc m' :
  Zlength s + 1 < Ptrofs.modulus -> tcb.ec_mem_sub -> parser_returns s (Vlong rc) m' ->
  Int64.signed rc = expect_rc s.
Proof.
  intros Hs J R. destruct (parser_return_correct s _ m' Hs J R) as (E & _). inversion E; subst.
  apply Int64.signed_repr. pose proof (expect_rc_range s).
  assert (Int64.min_signed < -2 /\ 13 < Int64.max_signed) by (vm_compute; split; reflexivity). lia.
Qed.

(** ** EX14: at the parser's entry, the arguments and the memory are SAT's witness *)

Lemma var_info s id v : In (id, Gvar v) (prog_defs (ex_prog s)) ->
  exists b, Genv.find_symbol (Genv.globalenv (ex_prog s)) id = Some b /\
            Genv.find_var_info (Genv.globalenv (ex_prog s)) b = Some v.
Proof.
  intros H. pose proof (prog_defmap_norepet (program_of_program (ex_prog s)) id (Gvar v) (ex_norepet s) H) as H'.
  apply Genv.find_def_symbol in H' as (b & Hs & Hd). exists b; split; [exact Hs|].
  unfold Genv.find_var_info. rewrite Hd. reflexivity.
Qed.

Lemma lsid_bytes (ge : Genv.t Clight.fundef type) m b l rest : forall p,
  Genv.load_store_init_data ge m b p (map (fun c => Init_int8 (Int.repr (Byte.unsigned c))) l ++ rest) ->
  forall i, 0 <= i < Zlength l ->
  Mem.load Mint8unsigned m b (p + i) = Some (Vint (Int.repr (Byte.unsigned (Znth i l)))).
Proof.
  induction l as [|c l IH]; intros p H i Hi.
  - rewrite Zlength_nil in Hi. lia.
  - simpl in H. destruct H as [H0 H1]. rewrite Zlength_cons in Hi.
    destruct (Z.eq_dec i 0) as [->|Hn].
    + rewrite Z.add_0_r, Znth_0_cons, H0. do 2 f_equal.
      rewrite <- (Int.repr_unsigned (Int.zero_ext 8 _)).
      rewrite Int.zero_ext_mod by (compute; split; congruence).
      rewrite Int.unsigned_repr by (pose proof (Byte.unsigned_range_2 c); rep_lia).
      rewrite Z.mod_small; [reflexivity|]. pose proof (Byte.unsigned_range c). exact H.
    + rewrite Znth_pos_cons by lia.
      replace (p + i) with ((p + 1) + (i - 1)) by lia. apply IH; [exact H1 | lia].
Qed.

Theorem entry_witness s m q0 : ex_init s m q0 ->
  exists q br bb bf,
    ex_steps s 3 q0 m q m /\
    Genv.find_symbol (Genv.globalenv (ex_prog s)) _sat_req = Some br /\
    Genv.find_symbol (Genv.globalenv (ex_prog s)) _sat_b = Some bb /\
    Genv.find_symbol (Genv.globalenv (ex_prog s)) _sat_buf = Some bf /\
    q = Callstate (Internal f_ngx_http_parse_request_line) [Vptr br Ptrofs.zero; Vptr bb Ptrofs.zero] (main_k s) /\
    Mem.load Mptr m bb 0 = Some (Vptr bf Ptrofs.zero) /\
    Mem.load Mptr m bb 8 = Some (Vptr bf (Ptrofs.repr (Zlength s))) /\
    (forall i, 0 <= i < Zlength s ->
       Mem.load Mint8unsigned m bf i = Some (Vint (Int.repr (Byte.unsigned (Znth i s))))).
Proof.
  intros I0. pose proof I0 as (Hm & _).
  destruct (reach_entry s m q0 I0) as (q & St & br & bb & Hbr & Hbb & ->).
  destruct (var_info s _sat_b (b_gv (Zlength s)) ltac:(simpl; auto 10)) as (bb' & Hbb' & Vb).
  rewrite Hbb in Hbb'. inversion Hbb'; subst bb'. clear Hbb'.
  destruct (var_info s _sat_buf (buf_gv s) ltac:(simpl; auto 10)) as (bf & Hbf & Vf).
  destruct (@Genv.init_mem_characterization _ _ _ _ _ _ Vb Hm) as (_ & _ & Lb & _).
  destruct (@Genv.init_mem_characterization _ _ _ _ _ _ Vf Hm) as (_ & _ & Lf & _).
  specialize (Lb eq_refl). specialize (Lf eq_refl).
  cbn [gvar_init b_gv Genv.load_store_init_data] in Lb.
  destruct Lb as ((b1 & S1 & L1) & (b2 & S2 & L2) & _).
  rewrite Hbf in S1, S2. inversion S1; subst b1. inversion S2; subst b2.
  exists (Callstate (Internal f_ngx_http_parse_request_line) [Vptr br Ptrofs.zero; Vptr bb Ptrofs.zero] (main_k s)),
    br, bb, bf.
  repeat split; auto.
  intros i Hi. cbn [gvar_init buf_gv] in Lf.
  exact (lsid_bytes _ m bf s _ 0 Lf i Hi).
Qed.
