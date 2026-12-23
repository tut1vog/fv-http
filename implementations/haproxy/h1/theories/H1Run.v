(** * From the request line to the end of the header section

    [RqRun.run_ok] runs the request line, [HdRun.hdrs_ok] the header
    section and [http_msg_last_lf].  This file joins them: the request
    line ends at [http_msg_hdr_first] (or, for HTTP/0.9, at
    [http_msg_last_lf]) with the variables the header labels read, and
    the method and URI that [http_msg_last_lf] reads are set
    ([INV2]). *)

From Stdlib Require Import List ZArith Lia Bool Permutation.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Sep2 Steps Run Ist Glob Callee Mach Lbl RqBase RqA RqB RqC RqRun MachH HdBase HdA
  MachC HdCBase SetHdr Find HdC HdC2 UriM UriFn UriFn2 MachL LastBase LastTac LastHost LastLf HdRunM HdRun.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

(** ** The method and the URI *)

Lemma fmeth_range s : 0 <= fmeth s <= 8.
Proof. unfold fmeth. repeat match goal with |- context [if ?c then _ else _] => destruct c end; lia. Qed.

Section INV2.
Variables (x : list byte) (hnum : int) (rules : int).

Definition mok (l : sls) : Prop := exists mt, meth l = Some mt /\ 0 <= mt <= 8.

Definition INV2 (L : lbl) (s : rq) : Prop :=
  hc s = 0 /\
  match L with
  | RqBefore | RqBeforeCr | RqMeth => True
  | RqMethSp | Req09Uri => mok (sl s)
  | RqUri | RqUri2 | RqUriSp | RqVer | Req09UriE | Req09Ver | RqLineEol | RqLineEnd | InvalidChar =>
      mok (sl s) /\ up (sl s) < nb x
  | HdrFirst | LastLf => mok (sl s) /\ up (sl s) < nb x /\ WF x s
  | Ood | Invalid | Full => 0 <= sk s <= nb x /\ 0 <= pi s <= nb x
  | _ => True
  end.

Lemma inv2_step L s :
  term L = false -> INV x L s -> INV2 L s ->
  let r := rstep x hnum rules L s in INV2 (fst r) (snd r).
Proof.
  unfold INV, INV2, WF, mok; intros HL [Hw HI] [Hc H2]; unfold nb in *; cbv zeta.
  destruct L; try discriminate HL;
  cbv [rstep eat rqline_eol rquri2];
  repeat match goal with
  | |- context [harden ?a ?b ?c ?d] => let fo := fresh "fo" in let fx := fresh "fx" in let r := fresh "r" in
      destruct (harden a b c d) as [[fo fx] r]
  | |- context [if ?c then _ else _] =>
      let E := fresh "E" in destruct c eqn:E; [try apply Z.ltb_lt in E | try apply Z.ltb_ge in E]
  end;
  cbn [fst snd];
  cbv [sl_m sl_u sl_v sl_meth set_st set_pi set_sl set_sol set_flags set_hd];
  cbn [pi sk sol hc st sl flags found fixed mp ml up ul vp vl meth] in *; unfold nb in *;
  repeat match goal with |- _ /\ _ => split end; try exact I; try lia;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  try (eexists; split; [reflexivity | apply fmeth_range]);
  try (match goal with H : exists _, _ |- _ => exact H end);
  try (repeat match goal with |- _ /\ _ => split end; [match goal with H : exists _, _ |- _ => exact H end | lia]);
  try lia.

Qed.

Lemma mrun_inv n L s :
  INV x L s -> INV2 L s -> let r := mrun x hnum rules n L s in INV2 (fst r) (snd r).
Proof.
  revert L s. induction n as [|n IH]; intros L s HI H2; cbn [mrun]; [exact H2|].
  destruct (term L) eqn:HT; [exact H2|].
  pose proof (inv_step x hnum rules L s HT HI) as HI'. pose proof (inv2_step L s HT HI H2) as H2'. cbv zeta in HI', H2'.
  destruct (rstep x hnum rules L s) as [L' s'] eqn:E. cbn [fst snd] in HI', H2'.
  destruct (term L') eqn:HT'.
  - destruct n; cbn [mrun]; [|rewrite HT']; exact H2'.
  - apply IH; [apply HI'; reflexivity | exact H2'].
Qed.

End INV2.

(** ** From the request line into the header section *)

Section BR.
Variables (kc : cont) (bf : ident -> block) (m0 : mem) (fpw : block -> Z -> Prop).
Variables (bb : block) (so : Z) (x : list byte) (pbuf : permission).
Variables (vslp : val) (hnum : int) (bm : block) (om : Z) (h_state h_next h_ec h_es : int) (h_cl h_bl : int64).
Variable rules : int.
Variables (hb : block) (ho : Z) (ht0 : list memval).
Variable cc : ccs.
Variables (c : lx) (yc : ly) (Ry : list massert).
Hypothesis Hlx : lxok c.
Hypothesis Hht0 : Z.of_nat (length ht0) = 32 * Int.unsigned hnum.

Local Notation e := (env_of bf).
Local Notation Rx := (LY bf yc ++ Ry).
(** What the request-line labels carry besides their own regions: the
    header table (empty) and the locals of the later blocks. *)
Definition RQO : list massert := mb Writable hb ho ht0 :: EXT bf c ++ g2_regions ++ Rx.
Local Notation vhdr := (Vptr hb (Ptrofs.repr ho)).
Local Notation RELQ := (RqBase.REL bf m0 fpw RQO bb so x pbuf vhdr vslp hnum bm om h_state h_next h_ec h_es h_cl h_bl rules).

Definition hs_of (s : rq) : hs := mkHs (pi s) (sol s) 0 0 0 0 (st s) (flags s) (found s) (fixed s) (-1) [] h_cl h_bl.

Lemma bridge_rel s le m :
  hc s = 0 -> RELQ s le m ->
  HdRun.REL bf m0 fpw bb so pbuf vslp hnum bm om h_state h_next h_ec h_es hb ho rules (sk s) (sl s) Rx x (hs_of s) le m.
Proof.
  intros Hc [HL (c26 & Hc26 & Hm)]. exists c. split; [exact Hlx|]. split.
  - unfold TLH, hs_of. cbn [hpi hsol hcol hsov heol hhc hst hidx]. unfold TL in HL. rewrite Hc in HL. solve_temps HL.
  - exists c26, ht0. split; [|split; [exact Hc26 | cbn [hs_of hhc]; lia]].
    unfold RPH, RP, RQO, hs_of in *. cbn [hl hflags hcl hbl hfound hfixed hdrs_c flat_map cmv concat map app] in *.
    eapply minv_perm; [|exact Hm]. unfold h1c, h1cH. perm_solve.
  all: apply Permutation_sym, Permutation_middle.
Qed.

Lemma bridge_atl L k le m :
  call_cont k = kc -> (L = HdrFirst \/ L = LastLf) ->
  atl kc bf (lbl_id L) (State fmain (Sgoto (lbl_id L)) k e le m) le m.
Proof.
  intros Hk [-> | ->]; do 2 eexists; (split; [vm_compute; reflexivity | right; eexists; split; [exact Hk | reflexivity]]).
Qed.

End BR.

Section W.
Variables (kc : cont) (bf : ident -> block) (m0 : mem) (fpw : block -> Z -> Prop).
Variables (bb : block) (so : Z) (x : list byte) (pbuf : permission).
Variables (vslp : val) (hnum : int) (bm : block) (om : Z) (h_state h_next h_ec h_es : int) (h_cl h_bl : int64).
Variable rules : int.
Variables (hb : block) (ho : Z) (ht0 : list memval).
Variable cc : ccs.
Variables (c : lx) (yc : ly) (Ry : list massert).
Hypothesis Hlx : lxok c.
Hypothesis Hly : lyok yc.
Hypothesis Hht0 : Z.of_nat (length ht0) = 32 * Int.unsigned hnum.
Hypothesis Hkc : is_call_cont kc.
Hypothesis Hbuf : 0 <= so /\ so + nb x < Ptrofs.modulus.
Hypothesis Hom : 0 <= om /\ om + 40 < Ptrofs.modulus /\ (8 | om).
Hypothesis Hfp_h1m : forall o, om <= o < om + 40 -> fpw bm o.
Hypothesis Hfp_hdng : forall o, 0 <= o < 12 -> fpw b_hdng o.
Hypothesis Hfp_buf : forall o, so <= o < so + nb x -> fpw bb o.
Hypothesis Hfp_hdr : forall o, ho <= o < ho + 32 * Int.unsigned hnum -> fpw hb o.
Hypothesis Hhb : Mem.valid_block m0 hb.
Hypothesis Hho : (8 | ho).
Hypothesis Hhob : 0 <= ho /\ ho + 32 * Int.unsigned hnum < Ptrofs.modulus.
Hypothesis Hhn : Int.unsigned hnum <= Int.max_signed.
Hypothesis Hxlen : nb x <= Int.max_signed.
Hypothesis Hx0 : (0 < length x)%nat.
Hypothesis Hfr_sl : ~ Mem.valid_block m0 (bf _sl).
Hypothesis Hfr_26 : ~ Mem.valid_block m0 (bf __res__26).
Hypothesis Hpbuf : perm_order pbuf Writable.
Hypothesis Hfr_x : forall id, In id [_n; _v; _body_len; __res__13; __res__14; __res__15; __res__16; __res__17;
                                    __res__18; __res__19; __res__20; __res__21] -> ~ Mem.valid_block m0 (bf id).
Hypothesis Hfr_y : forall id, In id [_parser; _scheme; _authority; _host__1; _uri_host; _uri_port; _new_host; _port;
                                    __res__1; __res__2; __res__3; __res__4; __res__5; __res__6; __res__7; __res__8;
                                    __res__9; __res__10; __res__11; __res__12] -> ~ Mem.valid_block m0 (bf id).
Hypothesis Hte : te_ok cc.
Hypothesis Hcl : cl_ok cc.
Hypothesis Hconn : conn_ok cc.
Hypothesis Hupg : upg_ok cc.
Hypothesis Hauth : auth_ok cc.
Hypothesis Hwf : ccs_wf cc.
Hypothesis Hst29 : Int.eq h_state (Int.repr 29) = false.
Hypothesis Hr64 : iand rules 64 = false.

Local Notation e := (env_of bf).
Local Notation Rx := (LY bf yc ++ Ry).
Local Notation vhdr := (Vptr hb (Ptrofs.repr ho)).
Local Notation RQO := (RQO bf hb ho ht0 c yc Ry).
Local Notation RELQ := (RqBase.REL bf m0 fpw RQO bb so x pbuf vhdr vslp hnum bm om h_state h_next h_ec h_es h_cl h_bl rules).
Local Notation hs_of := (hs_of h_cl h_bl).

(** Where the request line and the header section end: [n1] and [n2]
    bound the transitions of each. *)
Definition WPOST (n1 n2 : nat) (L : lbl) (s : rq) : state -> Prop :=
  let (L1, s1) := mrun x hnum rules n1 L s in
  match L1 with
  | HdrFirst =>
      HPOST kc bf m0 fpw bb so x pbuf vslp hnum bm om h_state h_next h_ec h_es hb ho rules (sk s1) (sl s1) cc Rx Ry
        (hrun hnum h_state rules (sk s1) cc n2 HdrFirst' x (hs_of s1))
  | LastLf =>
      POSTL kc bf m0 fpw bb so vslp bm om h_state h_next h_ec h_es hb ho (sk s1) (sl s1) Ry (mb pbuf bb so (map Byte x)) (lf_k kc)
        (lstep cc rules hnum (sl s1) x (hs_of s1))
  | _ => RqBase.POST kc bf m0 fpw RQO bb so x pbuf vhdr vslp hnum bm om h_state h_next h_ec h_es h_cl h_bl rules (L1, s1)
  end.

Theorem rq_hdrs_ok n1 n2 L s k le m :
  call_cont k = kc -> INV x L s -> INV2 x L s -> RELQ s le m ->
  reaches (State fmain (Sgoto (lbl_id L)) k e le m) (WPOST n1 n2 L s).
Proof.
  intros Hk HI H2 HR. unfold WPOST.
  pose proof (mrun_inv x hnum rules n1 L s HI H2) as H2'. cbv zeta in H2'.
  eapply reaches_trans;
    [exact (RqRun.run_ok kc bf m0 fpw RQO bb so x pbuf vhdr vslp hnum bm om h_state h_next h_ec h_es h_cl h_bl rules
              Hkc Hbuf Hom Hfp_h1m Hfp_hdng Hxlen Hfr_sl Hfr_26 n1 L s k le m Hk HI HR)|].
  intros S HP. destruct (mrun x hnum rules n1 L s) as [L1 s1]. cbn [fst snd] in H2'.
  destruct L1; try (apply reaches_now; exact HP).
  - (* HdrFirst *)
    destruct H2' as (Hc & Hmk & Hu & Hw).
    destruct HP as (k' & le' & m' & -> & Hk' & HR').
    assert (Hup : 0 <= up (sl s1) /\ 0 <= ul (sl s1) /\ up (sl s1) + ul (sl s1) <= nb x /\ up (sl s1) < nb x)
      by (unfold WF in Hw; unfold nb in *; lia).
    assert (HI0 : HdRunM.HINV (sk s1) hnum HdrFirst' x (hs_of s1)).
    { cbn [HdRunM.HINV]. unfold hcom, WFH, WF, hs_of in *. cbn [hpi hsol hcol hsov heol hhc hst hidx hl length].
      pose proof (Int.unsigned_range hnum). unfold nb in *.
      repeat match goal with |- _ /\ _ => split end; try lia; try (left; reflexivity).
      intros [|i] ? ? ? ? Hne; discriminate Hne. }
    exact (hdrs_ok kc bf m0 fpw bb so x pbuf vslp hnum bm om h_state h_next h_ec h_es hb ho rules (sk s1) (sl s1) cc Rx
             Hkc Hbuf Hom Hfp_h1m Hfp_hdng Hfp_buf Hfp_hdr Hhb Hho Hhob Hhn Hxlen Hpbuf Hfr_x Hte Hcl Hconn Hupg Hauth Hwf
             Hst29 Hr64 yc Ry eq_refl Hly Hx0 Hfr_y Hmk Hup n2 HdrFirst' x (hs_of s1) _ le' m' eq_refl HI0
             (bridge_atl kc bf HdrFirst k' le' m' Hk' (or_introl eq_refl))
             (bridge_rel bf m0 fpw bb so x pbuf vslp hnum bm om h_state h_next h_ec h_es h_cl h_bl rules hb ho ht0 c yc Ry
                Hlx Hht0 s1 le' m' Hc HR')).
  - (* LastLf: HTTP/0.9 *)
    destruct H2' as (Hc & Hmk & Hu & Hw).
    destruct HP as (k' & le' & m' & -> & Hk' & HR').
    assert (Hup : 0 <= up (sl s1) /\ 0 <= ul (sl s1) /\ up (sl s1) + ul (sl s1) <= nb x /\ up (sl s1) < nb x)
      by (unfold WF in Hw; unfold nb in *; lia).
    assert (HI0 : HdRunM.HINV (sk s1) hnum LastLf' x (hs_of s1)).
    { cbn [HdRunM.HINV]. unfold hcom, WFH, WF, hs_of in *. cbn [hpi hsol hcol hsov heol hhc hst hidx hl length].
      pose proof (Int.unsigned_range hnum). unfold nb in *.
      repeat match goal with |- _ /\ _ => split end; try lia; try (left; reflexivity).
      intros [|i] ? ? ? ? Hne; discriminate Hne. }
    eapply reaches_mono; [exact (hdrs_ok kc bf m0 fpw bb so x pbuf vslp hnum bm om h_state h_next h_ec h_es hb ho rules (sk s1) (sl s1) cc Rx
             Hkc Hbuf Hom Hfp_h1m Hfp_hdng Hfp_buf Hfp_hdr Hhb Hho Hhob Hhn Hxlen Hpbuf Hfr_x Hte Hcl Hconn Hupg Hauth Hwf
             Hst29 Hr64 yc Ry eq_refl Hly Hx0 Hfr_y Hmk Hup O LastLf' x (hs_of s1) _ le' m' eq_refl HI0
             (bridge_atl kc bf LastLf k' le' m' Hk' (or_intror eq_refl))
             (bridge_rel bf m0 fpw bb so x pbuf vslp hnum bm om h_state h_next h_ec h_es h_cl h_bl rules hb ho ht0 c yc Ry
                Hlx Hht0 s1 le' m' Hc HR')) | intros S' HP'; exact (proj2 HP')].
Qed.

End W.
