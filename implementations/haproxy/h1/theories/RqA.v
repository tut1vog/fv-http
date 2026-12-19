(** * Request-line labels: [rqbefore], [rqbefore_cr], [rqmeth] *)

From Stdlib Require Import List ZArith Lia Bool Permutation.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Steps Run Ist Glob Callee Mach Lbl RqBase.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

Section RQ.
Variables (kc : cont) (bf : ident -> block) (m0 : mem) (fpw : block -> Z -> Prop) (Rother : list massert).
Variables (bb : block) (so : Z) (x : list byte) (pbuf : permission).
Variables (vhdr vslp : val) (hnum : int) (bm : block) (om : Z) (h_state h_next h_ec h_es : int) (h_cl h_bl : int64).
Variable rules : int.
Hypothesis Hkc : is_call_cont kc.
Hypothesis Hbuf : 0 <= so /\ so + nb x < Ptrofs.modulus.
Hypothesis Hom : 0 <= om /\ om + 40 < Ptrofs.modulus /\ (8 | om).
Hypothesis Hfp_h1m : forall o, om <= o < om + 40 -> fpw bm o.
Hypothesis Hfp_hdng : forall o, 0 <= o < 12 -> fpw b_hdng o.
Hypothesis Hxlen : nb x <= Int.max_signed.
Hypothesis Hfr_sl : ~ Mem.valid_block m0 (bf _sl).
Hypothesis Hfr_26 : ~ Mem.valid_block m0 (bf __res__26).

Local Notation e := (env_of bf).
Local Notation REL := (RqBase.REL bf m0 fpw Rother bb so x pbuf vhdr vslp hnum bm om h_state h_next h_ec h_es h_cl h_bl rules).
Local Notation POST := (RqBase.POST kc bf m0 fpw Rother bb so x pbuf vhdr vslp hnum bm om h_state h_next h_ec h_es h_cl h_bl rules).
Local Notation WF := (RqBase.WF x).

Lemma step_rqbefore_cr s k le m :
  call_cont k = kc -> WF s -> REL s le m ->
  reaches (State fmain (Sgoto (lbl_id RqBeforeCr)) k e le m) (POST (rstep x hnum rules RqBeforeCr s)).
Proof.
  enter_lbl. repeat step. split_if; repeat step; try split_if; repeat step; fin_label.
Qed.

Lemma step_rqbefore s k le m :
  call_cont k = kc -> WF s -> REL s le m ->
  reaches (State fmain (Sgoto (lbl_id RqBefore)) k e le m) (POST (rstep x hnum rules RqBefore s)).
Proof.
  enter_lbl. repeat step. split_if; repeat step.
  - repeat step. fin_label.
  - repeat (split_if; repeat step); fin_label.
Qed.
Lemma step_rqmeth s k le m :
  call_cont k = kc -> WF s -> mp (sl s) = sk s -> REL s le m ->
  reaches (State fmain (Sgoto (lbl_id RqMeth)) k e le m) (POST (rstep x hnum rules RqMeth s)).
Proof.
  intros Hk Hw Hinv. revert Hk Hw. enter_lbl. repeat step. split_if; repeat step.
  - call_ro f_islower ltac:(eapply islower_spec; [exact I | zrng]).
    destruct (islower_z _) eqn:EL; repeat step.
    + call_harden Hfp_hdng.
      destruct (harden _ _ _ _) as [[fo fx] r] eqn:EH. cbn [snd] in *.
      repeat step. split_if; repeat step; try split_if; repeat step; fin_label.
    + repeat step. split_if; repeat step; fin_label.
  - split_if; repeat step.
    + call_ro f_find_http_meth ltac:(idtac; fhm_tac Rother (sk s) (pi s - mp (sl s))).
      destruct (meth (sl s)) eqn:EM; repeat step; split_if; repeat step; fin_label.
    + split_if; repeat step.
      * call_ro f_find_http_meth ltac:(idtac; fhm_tac Rother (mp (sl s)) (pi s - mp (sl s))).
        destruct (meth (sl s)) eqn:EM; repeat step.
        all: call_ist2; repeat step; fin_label.
      * fin_label.
Qed.
End RQ.
