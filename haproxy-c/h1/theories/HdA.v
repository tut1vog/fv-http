(** * Header labels: from [hdr_first] to [hdr_l2_lws] *)

From Stdlib Require Import List ZArith Lia Bool Permutation.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Steps Run Ist Glob Callee Mach MachH Lbl RqBase HdBase.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

Section HD.
Variables (kc : cont) (bf : ident -> block) (m0 : mem) (fpw : block -> Z -> Prop) (Rother : list massert).
Variables (bb : block) (so : Z) (x : list byte) (pbuf : permission).
Variables (vslp : val) (hnum : int) (bm : block) (om : Z) (h_state h_next h_ec h_es : int).
Variables (hb : block) (ho : Z).
Variable rules : int.
Variables (sk : Z) (sl0 : sls).
Hypothesis Hkc : is_call_cont kc.
Hypothesis Hbuf : 0 <= so /\ so + nb x < Ptrofs.modulus.
Hypothesis Hom : 0 <= om /\ om + 40 < Ptrofs.modulus /\ (8 | om).
Hypothesis Hfp_h1m : forall o, om <= o < om + 40 -> fpw bm o.
Hypothesis Hfp_hdng : forall o, 0 <= o < 12 -> fpw b_hdng o.
Hypothesis Hxlen : nb x <= Int.max_signed.
Hypothesis Hfr_sl : ~ Mem.valid_block m0 (bf _sl).
Hypothesis Hfr_26 : ~ Mem.valid_block m0 (bf __res__26).

Local Notation e := (env_of bf).
Local Notation RELH := (HdBase.RELH bf m0 fpw Rother bb so x pbuf vslp hnum bm om h_state h_next h_ec h_es hb ho rules sk sl0).
Local Notation POSTH := (HdBase.POSTH kc bf m0 fpw Rother bb so x pbuf vslp hnum bm om h_state h_next h_ec h_es hb ho rules sk sl0).
Local Notation atl := (HdBase.atl kc bf).
Local Notation WFH := (HdBase.WFH x hnum sk).

Lemma step_hdrfirst s S le m :
  atl (hlbl_id HdrFirst') S le m -> WFH s -> RELH s le m ->
  reaches S (POSTH (hstep x sk rules h_state HdrFirst' s)).
Proof.
  enter_hlbl. hrun2. all: fin_hlabel.
Qed.

Lemma step_hdrname s S le m :
  atl (hlbl_id HdrName) S le m -> WFH s -> RELH s le m ->
  reaches S (POSTH (hstep x sk rules h_state HdrName s)).
Proof.
  enter_hlbl. hrun2. all: fin_hlabel.
Qed.

Lemma step_hdrl1sp s S le m :
  atl (hlbl_id HdrL1Sp) S le m -> WFH s -> RELH s le m ->
  reaches S (POSTH (hstep x sk rules h_state HdrL1Sp s)).
Proof.
  enter_hlbl. hrun2. all: fin_hlabel.
Qed.

Lemma step_hdrl1lf s S le m :
  atl (hlbl_id HdrL1Lf) S le m -> WFH s -> RELH s le m ->
  reaches S (POSTH (hstep x sk rules h_state HdrL1Lf s)).
Proof.
  enter_hlbl. hrun2. all: fin_hlabel.
Qed.

Lemma step_hdrl1lws s S le m :
  atl (hlbl_id HdrL1Lws) S le m -> WFH s -> RELH s le m ->
  reaches S (POSTH (hstep x sk rules h_state HdrL1Lws s)).
Proof.
  enter_hlbl. hrun2. all: fin_hlabel.
Qed.

Lemma step_hdrval s S le m :
  atl (hlbl_id HdrVal) S le m -> WFH s -> RELH s le m ->
  reaches S (POSTH (hstep x sk rules h_state HdrVal s)).
Proof.
  enter_hlbl. hrun2. all: fin_hlabel.
Qed.

Lemma step_hdrval2 s S le m :
  atl (hlbl_id HdrVal2) S le m -> WFH s -> RELH s le m ->
  reaches S (POSTH (hstep x sk rules h_state HdrVal2 s)).
Proof.
  enter_hlbl. hrun2. all: fin_hlabel.
Qed.

Lemma step_hdrl2lf s S le m :
  atl (hlbl_id HdrL2Lf) S le m -> WFH s -> RELH s le m ->
  reaches S (POSTH (hstep x sk rules h_state HdrL2Lf s)).
Proof.
  enter_hlbl. hrun2. all: fin_hlabel.
Qed.

Lemma step_hdrl2lws s S le m :
  atl (hlbl_id HdrL2Lws) S le m -> WFH s -> RELH s le m ->
  reaches S (POSTH (hstep x sk rules h_state HdrL2Lws s)).
Proof.
  enter_hlbl. hrun2. all: fin_hlabel.
Qed.

End HD.
