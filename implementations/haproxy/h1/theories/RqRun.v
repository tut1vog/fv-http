(** * The request line: composing the label lemmas

    [mrun n L s] runs the label machine for at most [n] transitions,
    stopping at the first label outside the request line.  [INV] is what
    each label needs of the machine state; it holds initially and is kept
    by every transition, so the Clight code from any request-line label
    reaches the state the machine run ends in. *)

From Stdlib Require Import List ZArith Lia Bool Permutation.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Steps Run Ist Glob Callee Mach Lbl RqBase RqA RqB RqC.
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


Definition term (L : lbl) : bool :=
  match L with HdrFirst | LastLf | Ood | Invalid | Full | Unsup => true | _ => false end.

Fixpoint mrun (n : nat) (L : lbl) (s : rq) : lbl * rq :=
  match n with
  | O => (L, s)
  | S n' => if term L then (L, s) else let (L', s') := rstep x hnum rules L s in mrun n' L' s'
  end.

Definition INV (L : lbl) (s : rq) : Prop :=
  WF s /\
  match L with
  | RqBefore | RqBeforeCr => ml (sl s) = 0 /\ ul (sl s) = 0 /\ vl (sl s) = 0
  | RqMeth => mp (sl s) = sk s /\ ul (sl s) = 0 /\ vl (sl s) = 0
  | RqMethSp => ul (sl s) = 0 /\ vl (sl s) = 0
  | RqUri | RqUri2 => up (sl s) <= pi s /\ vl (sl s) = 0
  | RqUriSp => vl (sl s) = 0
  | RqVer => vp (sl s) <= pi s
  | Req09UriE => up (sl s) <= pi s
  | _ => True
  end.

Lemma inv_step L s :
  term L = false -> INV L s ->
  let r := rstep x hnum rules L s in term (fst r) = false -> INV (fst r) (snd r).
Proof.
  unfold INV, WF; intros HL [Hw HI]; unfold nb in *; cbv zeta.
  destruct L; try discriminate HL;
  cbv [rstep eat rqline_eol rquri2];
  repeat match goal with
  | |- term (fst (if ?c then _ else _)) = false -> _ =>
      let E := fresh "E" in destruct c eqn:E; [try apply Z.ltb_lt in E | try apply Z.ltb_ge in E]
  | |- term (fst (let '(_, _) := ?h in _)) = false -> _ => destruct h as [[? ?] ?]
  end;
  cbn [fst snd term]; intros Ht; try discriminate Ht;
  cbv [sl_m sl_u sl_v sl_meth set_st set_pi set_sl set_sol set_flags set_hd];
  cbn [pi sk sol hc st sl flags found fixed mp ml up ul vp vl meth];
  cbv [set_st set_pi set_sl set_sol set_flags set_hd] in *;
  cbn [pi sk sol hc st sl flags found fixed mp ml up ul vp vl meth] in *;
  unfold nb in *; repeat split; lia.
Qed.

Lemma step_any L s k le m :
  term L = false -> call_cont k = kc -> INV L s -> REL s le m ->
  reaches (State fmain (Sgoto (lbl_id L)) k e le m) (POST (rstep x hnum rules L s)).
Proof.
  intros HL Hk [Hw HI] HR.
  destruct L; try discriminate HL.
  - eapply step_rqbefore; eassumption.
  - eapply step_rqbefore_cr; eassumption.
  - eapply step_rqmeth; try eassumption. apply HI.
  - eapply step_rqmethsp; eassumption.
  - eapply step_rquri; eassumption.
  - eapply step_rquri2; eassumption.
  - eapply step_rqurisp; eassumption.
  - eapply step_rqver; eassumption.
  - eapply step_req09uri; eassumption.
  - eapply step_req09urie; eassumption.
  - eapply step_req09ver; eassumption.
  - eapply step_rqlineeol; eassumption.
  - eapply step_rqlineend; eassumption.
  - eapply step_invalidchar; eassumption.
Qed.

Lemma run_ok n L s k le m :
  call_cont k = kc -> INV L s -> REL s le m ->
  reaches (State fmain (Sgoto (lbl_id L)) k e le m) (POST (mrun n L s)).
Proof.
  revert L s k le m. induction n as [|n IH]; intros L s k le m Hk HI HR; cbn [mrun].
  - apply reaches_now. destruct L; cbn [POST]; try exact I; exists k, le, m; auto.
  - destruct (term L) eqn:HT.
    + apply reaches_now. destruct L; cbn [POST]; try exact I; exists k, le, m; auto.
    + pose proof (inv_step L s HT HI) as HI'. cbv zeta in HI'.
      destruct (rstep x hnum rules L s) as [L' s'] eqn:E. cbn [fst snd] in HI'.
      pose proof (step_any L s k le m HT Hk HI HR) as Hs. rewrite E in Hs.
      eapply reaches_trans; [exact Hs|]. intros S' HP.
      destruct (term L') eqn:HT'.
      * destruct n; cbn [mrun]; [|rewrite HT']; apply reaches_now; exact HP.
      * destruct L'; try discriminate HT';
        destruct HP as (k' & le' & m' & -> & Hk' & HR'); apply IH; auto.
Qed.

End RQ.
