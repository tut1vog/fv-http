(** * Request-line labels: URI, version, end of line *)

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

Lemma step_rquri s k le m :
  call_cont k = kc -> WF s -> REL s le m ->
  reaches (State fmain (Sgoto (lbl_id RqUri)) k e le m) (POST (rstep x hnum rules RqUri s)).
Proof.
  enter_lbl. run. all: fin_label.
Qed.

Lemma step_rquri2 s k le m :
  call_cont k = kc -> WF s -> REL s le m ->
  reaches (State fmain (Sgoto (lbl_id RqUri2)) k e le m) (POST (rstep x hnum rules RqUri2 s)).
Proof.
  enter_lbl. run. all: fin_label.
Qed.

Lemma step_rqurisp s k le m :
  call_cont k = kc -> WF s -> REL s le m ->
  reaches (State fmain (Sgoto (lbl_id RqUriSp)) k e le m) (POST (rstep x hnum rules RqUriSp s)).
Proof.
  enter_lbl. run. all: fin_label.
Qed.

Lemma step_rqver s k le m :
  call_cont k = kc -> WF s -> REL s le m ->
  reaches (State fmain (Sgoto (lbl_id RqVer)) k e le m) (POST (rstep x hnum rules RqVer s)).
Proof.
  enter_lbl. run. all: fin_label.
Qed.

Lemma step_rqlineeol s k le m :
  call_cont k = kc -> WF s -> REL s le m ->
  reaches (State fmain (Sgoto (lbl_id RqLineEol)) k e le m) (POST (rstep x hnum rules RqLineEol s)).
Proof.
  enter_lbl. run. all: fin_label.
Qed.

Lemma step_rqlineend s k le m :
  call_cont k = kc -> WF s -> REL s le m ->
  reaches (State fmain (Sgoto (lbl_id RqLineEnd)) k e le m) (POST (rstep x hnum rules RqLineEnd s)).
Proof.
  enter_lbl. run. all: fin_label.
Qed.

End RQ.
