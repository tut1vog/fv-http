(** * Request-line labels: [rqmeth_sp], [req09_*], [invalid_char] *)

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

Lemma step_rqmethsp s k le m :
  call_cont k = kc -> WF s -> REL s le m ->
  reaches (State fmain (Sgoto (lbl_id RqMethSp)) k e le m) (POST (rstep x hnum rules RqMethSp s)).
Proof.
  enter_lbl. run. all: fin_label.
Qed.

Lemma step_req09uri s k le m :
  call_cont k = kc -> WF s -> REL s le m ->
  reaches (State fmain (Sgoto (lbl_id Req09Uri)) k e le m) (POST (rstep x hnum rules Req09Uri s)).
Proof.
  enter_lbl. run. all: fin_label.
Qed.

Lemma step_req09urie s k le m :
  call_cont k = kc -> WF s -> REL s le m ->
  reaches (State fmain (Sgoto (lbl_id Req09UriE)) k e le m) (POST (rstep x hnum rules Req09UriE s)).
Proof.
  enter_lbl. run. all: fin_label.
Qed.

Lemma step_req09ver s k le m :
  call_cont k = kc -> WF s -> REL s le m ->
  reaches (State fmain (Sgoto (lbl_id Req09Ver)) k e le m) (POST (rstep x hnum rules Req09Ver s)).
Proof.
  enter_lbl. run. all: fin_label.
Qed.

Lemma step_invalidchar s k le m :
  call_cont k = kc -> WF s -> REL s le m ->
  reaches (State fmain (Sgoto (lbl_id InvalidChar)) k e le m) (POST (rstep x hnum rules InvalidChar s)).
Proof.
  enter_lbl. run. all: fin_label.
Qed.

End RQ.
