(** * EX09, EX18: the request-line call of the end-to-end run, executed

    [ExParseLine.ex_safe] runs nginx's [ngx_http_parse_request_line]
    (the unit's Clight body) inside a whole program verified with VST
    ([semax_prog]) and instantiates VST's soundness: from the program's
    initial memory itself the Clight execution is safe for any number of
    steps, and the program is stuck if the parser's return code, [b->pos]
    or [r->state] differs from the model's.  This file takes it on the decision's buffer
    [Joint.xw] of [Joint.nginx_c_sat] and identifies that expected code
    with the one the decision uses ([Joint.rw], via [Link.rl_call]).

    - [nginx_c_exec_rl]: under VST's hypothesis [tcb.ec_mem_sub], the
      program on [cbytes xw] has an initial memory from which its Clight
      execution is safe, and the code it checks is [RLm.r_rc rw];
    - [nginx_c_exec_rl_ret] (EX18): [ExRefine]'s execution refinement on
      the same input: the initial state exists, reaches the parser's entry
      in three steps, and any normal return of the parser carries
      [Vlong (Int64.repr (RLm.r_rc rw))], whose signed reading is
      [RLm.r_rc rw].

    So for this call the request-line result the decision reads is the
    result of a Clight execution of the C body, when that execution
    returns; termination is not shown.  The program's objects are static
    (SAT), not nginx's pool allocations, and nothing here derives the
    composed theorem's conclusion from the execution (docs/ex.md). *)

Require Import VST.floyd.proofauto.
Require VST.veric.tcb VST.veric.NullExtension VST.veric.Clight_core VST.sepcomp.semantics VST.sepcomp.step_lemmas VST.veric.semax.
From NginxFV Require SpecRequestLine.
From NginxFV.RL Require Verif_request_line_defs SatParseLine ExParseLine ExRefine.
From FvNgxE2E Require Link Joint SatE2E.

Module L := FvNgxE2E.Link.
Module J := FvNgxE2E.Joint.
Module RLm := NginxFV.SpecRequestLine.
Module ExPL := NginxFV.RL.ExParseLine.
Module ExR := NginxFV.RL.ExRefine.

Lemma expect_rw : ExPL.expect_rc (L.cbytes J.xw) = RLm.r_rc J.rw.
Proof.
  unfold ExPL.expect_rc, ExPL.expect_res, J.rw.
  destruct (L.rl_call J.xw nullval nullval nullval NginxFV.RL.SatParseLine.fx0 (fun _ => nullval)) as (_ & R & _).
  rewrite R. reflexivity.
Qed.

Theorem nginx_c_exec_rl : VST.veric.tcb.ec_mem_sub ->
  let s := L.cbytes J.xw in
  ExPL.expect_rc s = RLm.r_rc J.rw /\
  exists m, Genv.init_mem (ExPL.ex_prog s) = Some m /\
  exists b q,
    Genv.find_symbol (Genv.globalenv (ExPL.ex_prog s)) (prog_main (ExPL.ex_prog s)) = Some b /\
    semantics.initial_core (Clight_core.cl_core_sem (Clight.globalenv (ExPL.ex_prog s)))
      0 m q m (Vptr b Ptrofs.zero) nil /\
    forall n,
      @step_lemmas.dry_safeN _ _ _ unit (semax.genv_symb_injective)
        (Clight_core.cl_core_sem (Clight.globalenv (ExPL.ex_prog s))) VST.veric.NullExtension.dryspec
        (Clight.genv_genv (Clight.Build_genv (Genv.globalenv (ExPL.ex_prog s)) (Ctypes.prog_comp_env (ExPL.ex_prog s))))
        n tt q m.
Proof.
  intros J0 s. split; [exact expect_rw|].
  exact (ExPL.ex_safe s FvNgxE2E.SatE2E.xw_fits J0).
Qed.

Theorem nginx_c_exec_rl_ret : VST.veric.tcb.ec_mem_sub ->
  let s := L.cbytes J.xw in
  (exists m q0, ExR.ex_init s m q0) /\
  (forall m q0, ExR.ex_init s m q0 -> exists q, ExR.ex_steps s 3 q0 m q m /\ ExR.parser_entry s q) /\
  (forall v m', ExR.parser_returns s v m' -> v = Vlong (Int64.repr (RLm.r_rc J.rw))) /\
  (forall rc m', ExR.parser_returns s (Vlong rc) m' -> Int64.signed rc = RLm.r_rc J.rw).
Proof.
  intros J0 s. pose proof FvNgxE2E.SatE2E.xw_fits as fits. split; [|split; [|split]].
  - destruct (ExPL.ex_safe s fits J0) as (m & Hm & b & q & Hb & Hi & _).
    exists m, q. split; [exact Hm|]. exists b. split; [exact Hb | exact Hi].
  - intros m q0 I0. exact (ExR.reach_entry s m q0 I0).
  - intros v m' P. rewrite <- expect_rw. exact (proj1 (ExR.parser_return_correct s v m' fits J0 P)).
  - intros rc m' P. rewrite <- expect_rw. exact (ExR.parser_rc s rc m' fits J0 P).
Qed.
