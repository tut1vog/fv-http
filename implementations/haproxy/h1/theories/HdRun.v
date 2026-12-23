(** * The header section: composing the label lemmas

    [hrun n L X s] runs the header machine for at most [n] transitions
    ([hstep] at the labels from [hdr_first] to [hdr_l2_lws], [hcomplete]
    at [complete_header], which may rewrite the buffer [X]) and stops at
    [http_msg_last_lf] or at an exit.  [run_ok]: the Clight code from any
    header label reaches the state the run ends in.  [hdrs_ok]: from
    [http_msg_hdr_first], the code goes on through [http_msg_last_lf] to
    the state [MachL.lstep] gives. *)

From Stdlib Require Import List ZArith Lia Bool Permutation.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Clightdefs Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Tac Sep Sep2 Steps Run Ist Glob Callee Mach MachH Lbl RqBase HdBase HdA
  MachC HdCBase SetHdr Find HdC HdC2 UriM UriFn UriFn2 MachL LastBase LastTac LastHost LastLf HdRunM.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

Section HR.
Variables (kc : cont) (bf : ident -> block) (m0 : mem) (fpw : block -> Z -> Prop).
Variables (bb : block) (so : Z) (x : list byte) (pbuf : permission).
Variables (vslp : val) (hnum : int) (bm : block) (om : Z) (h_state h_next h_ec h_es : int).
Variables (hb : block) (ho : Z).
Variable rules : int.
Variables (sk : Z) (sl0 : sls).
Variable cc : ccs.
Variable Rx : list massert.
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
Hypothesis Hfr_sl : ~ Mem.valid_block m0 (bf _sl).
Hypothesis Hfr_26 : ~ Mem.valid_block m0 (bf __res__26).
Hypothesis Hpbuf : perm_order pbuf Writable.
Hypothesis Hfr_x : forall id, In id [_n; _v; _body_len; __res__13; __res__14; __res__15; __res__16; __res__17;
                                    __res__18; __res__19; __res__20; __res__21] -> ~ Mem.valid_block m0 (bf id).
Hypothesis Hte : te_ok cc.
Hypothesis Hcl : cl_ok cc.
Hypothesis Hconn : conn_ok cc.
Hypothesis Hupg : upg_ok cc.
Hypothesis Hauth : auth_ok cc.
Hypothesis Hwf : ccs_wf cc.
Hypothesis Hst29 : Int.eq h_state (Int.repr 29) = false.
Hypothesis Hr64 : iand rules 64 = false.
(** What [http_msg_last_lf] needs on top: its own locals, a request line
    with a method and a URI inside the buffer. *)
Variables (yc : ly) (Ry : list massert).
Hypothesis HRx : Rx = LY bf yc ++ Ry.
Hypothesis Hly : lyok yc.
Hypothesis Hx0 : (0 < length x)%nat.
Hypothesis Hfr_y : forall id, In id [_parser; _scheme; _authority; _host__1; _uri_host; _uri_port; _new_host; _port;
                                    __res__1; __res__2; __res__3; __res__4; __res__5; __res__6; __res__7; __res__8;
                                    __res__9; __res__10; __res__11; __res__12] -> ~ Mem.valid_block m0 (bf id).
Hypothesis Hmeth : exists mt, meth sl0 = Some mt /\ 0 <= mt <= 8.
Hypothesis Hup : 0 <= up sl0 /\ 0 <= ul sl0 /\ up sl0 + ul sl0 <= nb x /\ up sl0 < nb x.

Local Notation e := (env_of bf).
Local Notation atl := (HdBase.atl kc bf).
Local Notation RELHx R X := (HdBase.RELH bf m0 fpw R bb so X pbuf vslp hnum bm om h_state h_next h_ec h_es hb ho rules sk sl0).
Local Notation POSTHx R X := (HdBase.POSTH kc bf m0 fpw R bb so X pbuf vslp hnum bm om h_state h_next h_ec h_es hb ho rules sk sl0).
Local Notation HINV := (HdRunM.HINV sk hnum).

Definition REL (X : list byte) (s : hs) (le : temp_env) (m : mem) : Prop :=
  exists c, lxok c /\ RELHx (EXT bf c ++ g2_regions ++ Rx) X s le m.

Fixpoint hrun (n : nat) (L : hlbl) (X : list byte) (s : hs) : hlbl * hs * list byte :=
  match n with
  | O => (L, s, X)
  | S n' =>
      if hlab L then let (L', s') := hstep X sk rules h_state L s in hrun n' L' X s'
      else match L with
           | Complete => let '(L', s', X') := hcomplete cc sk rules h_state hnum X s in hrun n' L' X' s'
           | _ => (L, s, X)
           end
  end.

Definition POST (r : hlbl * hs * list byte) (S : state) : Prop :=
  match r with
  | (HUnsup, _, _) => True
  | (L, s, X) => length X = length x /\ HINV L X s /\ exists le m, atl (hlbl_id L) S le m /\ REL X s le m
  end.

Lemma nb_eq X : length X = length x -> nb X = nb x.
Proof. intros H. unfold nb. rewrite H. reflexivity. Qed.

Lemma hstep_any L X s S le m R :
  hlab L = true -> length X = length x -> WFH X hnum sk s ->
  atl (hlbl_id L) S le m -> RELHx R X s le m ->
  reaches S (POSTHx R X (hstep X sk rules h_state L s)).
Proof.
  intros HL Hn Hw Hat HR. pose proof (nb_eq X Hn) as Hnb.
  assert (Hb : 0 <= so /\ so + nb X < Ptrofs.modulus) by (rewrite Hnb; exact Hbuf).
  assert (Hl : nb X <= Int.max_signed) by (rewrite Hnb; exact Hxlen).
  destruct L; try discriminate HL;
    first [ eapply step_hdrfirst | eapply step_hdrname | eapply step_hdrl1sp | eapply step_hdrl1lf
          | eapply step_hdrl1lws | eapply step_hdrval | eapply step_hdrval2 | eapply step_hdrl2lf
          | eapply step_hdrl2lws ]; eassumption.
Qed.

Lemma hinv_wfh L X s : hlab L = true -> HINV L X s -> WFH X hnum sk s.
Proof. intros HL HI. destruct L; try discriminate HL; cbn [HdRunM.HINV] in HI; apply HI. Qed.

Lemma complete_any X s S le m :
  length X = length x -> HINV Complete X s ->
  atl (hlbl_id Complete) S le m -> REL X s le m ->
  reaches S (fun S' => let '(L', s', X') := hcomplete cc sk rules h_state hnum X s in
                       match L' with HUnsup => True
                       | _ => length X' = length X /\ exists le' m', atl (hlbl_id L') S' le' m' /\ REL X' s' le' m' end).
Proof.
  intros Hn HI Hat HR. pose proof (nb_eq X Hn) as Hnb.
  assert (Hb : 0 <= so /\ so + nb X < Ptrofs.modulus) by (rewrite Hnb; exact Hbuf).
  assert (Hl : nb X <= Int.max_signed) by (rewrite Hnb; exact Hxlen).
  assert (Hfb : forall o, so <= o < so + nb X -> fpw bb o) by (rewrite Hnb; exact Hfp_buf).
  assert (Hw : WFC X hnum sk s).
  { destruct HI as (((W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9) & C2 & C3 & C4) & (Hs1 & Hs2) & Hs3 & Hs4 & Hs5).
    unfold WFC, WFH. repeat match goal with |- _ /\ _ => split end; try assumption; try lia. }
  pose proof (step_complete kc bf m0 fpw bb so X pbuf vslp hnum bm om h_state h_next h_ec h_es hb ho rules sk sl0 cc Rx
                Hkc Hb Hom Hfp_h1m Hfp_hdng Hfb Hfp_hdr Hhb Hho Hhob Hhn Hl Hpbuf Hfr_x
                Hte Hcl Hconn Hupg Hauth Hst29 Hr64 s S le m Hat Hw HR) as H.
  eapply reaches_mono; [exact H|]. intros S' HP.
  destruct (hcomplete cc sk rules h_state hnum X s) as [[L' s'] X'].
  destruct L'; cbn [POSTC] in HP; try exact I; exact HP.
Qed.

Lemma run_ok n L X s S le m :
  length X = length x -> HINV L X s -> atl (hlbl_id L) S le m -> REL X s le m ->
  reaches S (POST (hrun n L X s)).
Proof.
  revert L X s S le m. induction n as [|n IH]; intros L X s S le m Hn HI Hat HR.
  - apply reaches_now. cbn [hrun POST]. destruct L; try exact I; (split; [exact Hn | split; [exact HI | eauto]]).
  - cbn [hrun]. destruct (hlab L) eqn:HL.
    + pose proof (hinv_step sk rules h_state hnum L X s HL HI) as HI'. cbv zeta in HI'.
      destruct HR as (c & Hc & HR).
      pose proof (hstep_any L X s S le m _ HL Hn (hinv_wfh L X s HL HI) Hat HR) as Hs.
      destruct (hstep X sk rules h_state L s) as [L' s'] eqn:E. cbn [fst snd] in HI'.
      eapply reaches_trans; [exact Hs|]. intros S' HP.
      destruct L'; cbn [POSTH] in HP;
        try (destruct n; cbn [hrun]; apply reaches_now; exact I);
        destruct HP as (le' & m' & Hat' & HR'); apply IH with (le := le') (m := m'); auto; exists c; split; assumption.
    + destruct L; try discriminate HL;
        try (apply reaches_now; cbn [POST]; try exact I; (split; [exact Hn | split; [exact HI | eauto]])).
      pose proof (hinv_complete sk rules h_state hnum cc Hwf X s HI) as HI'. cbv zeta in HI'.
      pose proof (complete_any X s S le m Hn HI Hat HR) as Hs.
      destruct (hcomplete cc sk rules h_state hnum X s) as [[L' s'] X'] eqn:E. cbn [fst snd] in HI'.
      eapply reaches_trans; [exact Hs|]. intros S' HP.
      destruct L';
        try (destruct n; cbn [hrun]; apply reaches_now; exact I);
        destruct HP as (Hn' & le' & m' & Hat' & HR'); apply IH with (le := le') (m := m'); auto; congruence.
Qed.

Local Notation POSTL := (LastBase.POSTL kc bf m0 fpw bb so vslp bm om h_state h_next h_ec h_es hb ho sk sl0 Ry).

(** The run, and then [http_msg_last_lf] if it gets there. *)
Definition HPOST (r : hlbl * hs * list byte) : state -> Prop :=
  match r with
  | (LastLf', s', X') => fun S => (length X' = length x /\ HINV LastLf' X' s') /\ POSTL (mb pbuf bb so (map Byte X')) (lf_k kc) (lstep cc rules hnum sl0 X' s') S
  | _ => POST r
  end.

Theorem hdrs_ok n L X s S le m :
  length X = length x -> HINV L X s -> atl (hlbl_id L) S le m -> REL X s le m ->
  reaches S (HPOST (hrun n L X s)).
Proof.
  intros Hn HI Hat HR.
  eapply reaches_trans; [exact (run_ok n L X s S le m Hn HI Hat HR)|]. intros S' HP.
  destruct (hrun n L X s) as [[L' s'] X'].
  destruct L'; try (apply reaches_now; exact HP).
  cbn [HPOST]. destruct HP as (Hn' & HI' & le' & m' & Hat' & c & Hc & HL & c26 & ht & Hm & Hc26 & Hht).
  cbn [HdRunM.HINV] in HI'. destruct HI' as (Hw & Hlen & Hidx & Hvok).
  rewrite HRx in Hm.
  pose proof (nb_eq X' Hn') as Hnb.
  assert (Hb : 0 <= so /\ so + nb X' < Ptrofs.modulus) by (rewrite Hnb; exact Hbuf).
  assert (Hl : nb X' <= Int.max_signed) by (rewrite Hnb; exact Hxlen).
  assert (Hx0' : (0 < length X')%nat) by (rewrite Hn'; exact Hx0).
  assert (Hup' : 0 <= up sl0 /\ 0 <= ul sl0 /\ up sl0 + ul sl0 <= nb X' /\ up sl0 < nb X') by (rewrite Hnb; exact Hup).
  assert (Hfr : forall id, In id [_n; _v; _body_len; __res__13; __res__14; __res__15; __res__16; __res__17;
                                    __res__18; __res__19; __res__20; __res__21;
                                    _parser; _scheme; _authority; _host__1; _uri_host; _uri_port; _new_host; _port;
                                    __res__1; __res__2; __res__3; __res__4; __res__5; __res__6; __res__7; __res__8;
                                    __res__9; __res__10; __res__11; __res__12] -> ~ Mem.valid_block m0 (bf id)).
  { intros id Hid. cbn [In] in Hid.
    repeat (destruct Hid as [<- | Hid]; [first [apply Hfr_x; cbn [In]; tauto | apply Hfr_y; cbn [In]; tauto] |]).
    destruct Hid. }
  eapply reaches_mono; [eapply step_lastlf; eassumption|].
  intros S'' HP. split; [split; [exact Hn' | exact (conj Hw (conj Hlen (conj Hidx Hvok)))] | exact HP].
Qed.

End HR.
