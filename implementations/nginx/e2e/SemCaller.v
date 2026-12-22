(** * IV82-IV89 on the program: the caller's steps from the contracts

    [IVNgxCaller] is nginx's caller of one request as a machine.  This
    file derives its steps for the two loops whose C functions have a
    contract:

    - [line_steps]: every run of the contract of
      [ngx_http_process_request_line] ([Verif_process_line_defs.Run]) on a
      new request, with any reads, NGX_AGAIN returns and buffer changes, is
      a run of the caller, and [LineEnds] says which: it waits; the parser
      refused; the Host check refused; HTTP/0.9; the request is handed to
      the header loop, the memory holds the request of the caller's state
      ([StateLine.HeldLine]), and [r->header_in] is its buffer at its
      position; or it ended with no result, for a reason [LCut] that the
      contract recorded;
    - [head_steps]: every call of [ngx_http_process_request_headers], as
      its contract gives it ([PrhModel.chain]), is a run of the caller,
      with the same distinctions ([HeadEnds], [HCut]);
    - IV-F20 [line_sure], [head_sure], [empty_not_cut]: an ending that a
      contract identifies as complete, handed on or refused is not given
      as one with no result;
    - IV-F21 [loop_order]: the order of the calls and that nothing follows
      a refusal, from the loop's contract alone; [Handled]: what is assumed
      of the handlers; [handled_lines]: the two together;
    - [fields_kept]: an iteration that stores nothing and reads nothing
      leaves the handlers' fields as they were.  For an iteration with a
      read the contract does not say it;
    - [caller_refines_c]: IV89 with nginx's functions as the callees;
      IV-F22 [contracts_refine]: from the two contracts to [WRun].

    By reading: that the state in which the first contract ends is the one
    in which the second begins (they name the request by two copies of its
    struct); and the calls after the header loop: [ngx_http_process_request],
    [ngx_http_handler], and the body filters (docs/iv-final.md).

    No candidate is loaded. *)

Require Import VST.floyd.proofauto.
From Stdlib Require Import List.
From NginxFV Require SpecHeader SpecHostCheck SpecRequestLine SpecLineCaller SpecProcessLineMove.
From NginxFV.RL Require VerifLib Verif_process_line_defs Verif_process_line_proj.
From NginxFV.Hdr Require PrhModel PrhProj.
From NginxFV.Hnd Require KaDefs.
From FvNgxBridge Require IVNgxReqState IVNgxCaller IVNgxCallerRun.
From FvNgxBridge Require IVNgxSemCall IVNgxSemRun.
From FvNgxE2E Require SemHost StateLine SemPrh SemTarget SemKeep SemLink.
Import ListNotations.

Module CA := FvNgxBridge.IVNgxCaller.
Module CR := FvNgxBridge.IVNgxCallerRun.
Module Q := FvNgxBridge.IVNgxReqState.
Module HK := NginxFV.SpecHostCheck.
Module RL := NginxFV.SpecRequestLine.
Module CL := NginxFV.SpecLineCaller.
Module HO := FvNgxE2E.SemHost.
Module SL := FvNgxE2E.StateLine.
Module LP := NginxFV.RL.Verif_process_line_proj.
Module LK := FvNgxE2E.SemLink.
Module PL := NginxFV.RL.Verif_process_line_defs.
Module PM := NginxFV.Hdr.PrhModel.
Module PP := NginxFV.Hdr.PrhProj.

Local Notation ub := (map Byte.unsigned).

(** ** The request line *)

Section Line.
  Import NginxFV.RL.Verif_process_line_defs.
  Import NginxFV.RL.Verif_process_line_proj.

  Variables (t : Z) (rm ra : val) (F : fx) (gv : globals).

  (** The last event of a run. *)
  Definition ends (E : list ev) (e : ev) : Prop := exists E0, E = E0 ++ [e].

  Lemma ends_app E1 E2 e : ends E2 e -> ends (E1 ++ E2) e.
  Proof. intros [E0 ->]. exists (E1 ++ E0). apply app_assoc. Qed.

  Lemma ends_eq E e e' : ends E e -> ends E e' -> e = e'.
  Proof. intros [E0 ->] [E1 H]. apply app_inj_tail in H as [_ H]. exact H. Qed.

  (** IV-F20: what the contract recorded when the request ended with no
      result of the semantics, by its reason: the last read returned
      NGX_ERROR; closed with 500 for want of memory; 414, the line does not
      fit the buffers; ngx_http_process_request_uri or
      ngx_http_set_virtual_server returned an error. *)
  Definition LCut (E : list ev) (y : CA.cut) : Prop :=
    match y with
    | CA.CutRead => (exists E0 Er S S', E = E0 ++ Er /\ RD t rm ra F S NGX_ERROR Er S') /\ exists c X, (c = 400 /\ ends E (EvFinalize c X)) \/ ends E (EvClose c X)
    | CA.CutMem => exists X, ends E (EvClose 500 X)
    | CA.CutCap => exists X, ends E (EvFinalize 414 X)
    | CA.CutUri => exists X rc, rc <> RL.NGX_OK /\ ends E (EvUri X rc)
    | CA.CutServer => exists h, ends E (EvVS h NGX_ERROR)
    | CA.CutAfter => False
    end.

  Lemma lcut_app E1 E2 y : LCut E2 y -> LCut (E1 ++ E2) y.
  Proof.
    destruct y; cbn [LCut].
    - intros [(E0 & Er & S & S' & -> & R) (c & X & H)]. split; [exists (E1 ++ E0), Er, S, S'; split; [apply app_assoc|exact R]|].
      exists c, X. destruct H as [[A B]|B]; [left; split; [exact A|]|right]; apply ends_app; exact B.
    - intros [X H]. exists X. apply ends_app. exact H.
    - intros [X H]. exists X. apply ends_app. exact H.
    - intros (X & rc & N & H). exists X, rc. split; [exact N|]. apply ends_app. exact H.
    - intros [h H]. exists h. apply ends_app. exact H.
    - intros [].
  Qed.

  (** A read that returned NGX_ERROR was made on a buffer whose bytes the
      parser had all taken: it was waiting. *)
  Lemma rd_error_waits c S s E S' : RD t rm ra F S NGX_ERROR E S' -> LRepS c S s ->
    RL.r_rc (CA.line_call c) = RL.NGX_AGAIN /\ LCut E CA.CutRead.
  Proof.
    intros HR (Hcp & Hpl & Hcap & Fr & Hd & Hb & Hsl & _). pose proof HR as (q' & _ & PP & PR & PA & PC & _ & _ & RNG).
    assert (Heq : q_pos (x_q S) = q_last (x_q S)).
    { destruct (Z.lt_ge_cases (q_pos (x_q S)) (q_last (x_q S))) as [Hlt|Hge]; [|lia]. destruct (PP Hlt) as (Hr & _). unfold NGX_ERROR in Hr. lia. }
    split.
    { unfold CA.line_call, RL.parse. rewrite skipn_all2; [reflexivity|]. change CL.cbuf with SpecLineCaller.cbuf. rewrite Hb, Hcp, Heq, <- Hsl.
      unfold NginxFV.RL.VerifLib.bytes. rewrite length_map, Zlength_correct. lia. }
    split; [exists [], E, S, S'; auto|].
    assert (Again : forall pre q1 rest, again_start S pre q1 -> E = pre ++ rest -> exists X, ends E (EvClose 500 X)).
    { intros pre q1 rest A Eq. destruct (PA Heq pre q1 rest A Eq) as (rc & Hr & Hs & _). destruct (rc =? RL.NGX_OK); [discriminate Hs|].
      eexists. rewrite Eq, Hr. apply ends_app. apply ends_app. exists [EvHandleRead 0 rc]. reflexivity. }
    destruct Fr as [R0|R1].
    - destruct (Again [] (x_q S) E (or_introl (conj R0 (conj eq_refl eq_refl))) eq_refl) as [X H]. exists 500, X. right. exact H.
    - destruct (PR Heq R1) as (n & out & rdy & ts & rest & HE & Hn).
      assert (Cl : n = 0 \/ n = NGX_ERROR -> exists c X, (c = 400 /\ ends E (EvFinalize c X)) \/ ends E (EvClose c X)).
      { intros N. destruct (PC Heq R1 n out rdy ts rest HE N) as (_ & Hr). eexists 400, _. left. split; [reflexivity|]. rewrite HE, Hr. apply (ends_app [_]). apply ends_app. exists []. reflexivity. }
      destruct (RNG Heq R1 n out rdy ts rest HE) as [Na|[Ne|Nz]]; [|exact (Cl (or_intror Ne))|].
      + subst n. destruct (Again [EvRecv (rbuf S) (rsize S) RL.NGX_AGAIN out rdy ts] (after_recv (x_q S) out rdy ts) rest) as [X H]; [right; split; [exact R1|]; exists out, rdy, ts; auto|exact HE|].
        exists 500, X. right. exact H.
      + destruct (Z.eq_dec n 0) as [N0|N0]; [exact (Cl (or_introl N0))|]. destruct (Hn ltac:(lia)) as (Hr & _). unfold NGX_ERROR in Hr. lia.
  Qed.

  Definition line_cut (E : list ev) (c : CL.cfg) : Prop :=
    RL.r_rc (CA.line_call c) = RL.NGX_AGAIN /\ exists y, (y = CA.CutRead \/ y = CA.CutMem \/ y = CA.CutCap) /\ LCut E y.

  Lemma line_cut_app E1 E2 c : line_cut E2 c -> line_cut (E1 ++ E2) c.
  Proof. intros (A & y & B & D). split; [exact A|]. exists y. split; [exact B|]. exact (lcut_app _ _ _ D). Qed.

  (** The handover: the run of the contract as [LStep]s, and the state at
      the call that ended the line; [server] is as it was. *)
  Lemma run_line S m E fin : Run t rm ra F gv S m E fin ->
    forall c, LRep c S -> CL.c_m c = m ->
    exists c', CL.LStar c c' /\
      ((exists S', fin = Some S' /\ LRep c' S' /\ nohdr E) \/
       (exists S1 s o Ep E2, LRepS c' S1 s /\ parse_pre S1 s (CL.c_m c') o /\ x_L S1 = x_L S /\ E = Ep ++ E2 /\ nohdr Ep /\
          RL.r_rc (CA.line_call c') = RL.NGX_OK /\
          Ok F gv (parse_upd S1 s (CL.c_m c') o) (RL.r_st (CA.line_call c')) (match RL.r_version (CA.line_call c') with Some v => v | None => 0 end) E2 fin) \/
       (RL.r_rc (CA.line_call c') <> RL.NGX_OK /\ RL.r_rc (CA.line_call c') <> RL.NGX_AGAIN /\ fin = None /\ nohdr E /\ exists X, ends E (EvFinalize (code_of (RL.r_rc (CA.line_call c'))) X)) \/
       (fin = None /\ nohdr E /\ line_cut E c')).
  Proof.
    induction 1 as
      [S m res E S' HRD Hres HLI
      |S m n E1 S1 s o E2 fin HRD Hn PP Eok HOk
      |S m n E1 S1 s o rc HRD Hn PP Erc Nok Na
      |S m n E1 S1 s o E2 fin HRD Hn PP Ea Hnf HRn IH
      |S m n E1 S1 s o S3 HRD Hn PP Ea Hf HAL
      |S m n E1 S1 s o HRD Hn PP Ea Hf HAL
      |S m n E1 S1 s o S3 E2 fin HRD Hn PP Ea Hf HAL Hal HRn IH];
      intros c (s0 & Rp) Hm.
    1: { pose proof Rp as (_ & Hpl & _ & Fr & _). pose proof (rd_stop_nohdr t rm ra F S res E S' HRD Hres Hpl Fr) as Nh.
         exists c. split; [apply CL.LS0|]. destruct Hres as [-> | ->]; [|right; right; right; split; [reflexivity|]; split; [exact Nh|]; destruct (rd_error_waits c S s0 E S' HRD Rp) as [W1 W2]; split; [exact W1|]; exists CA.CutRead; auto].
         left. exists S'. split; [reflexivity|]. split; [exists s0; exact (rd_again t rm ra F c S s0 E S' HRD Rp)|exact Nh]. }
    all: destruct (rd_proj t rm ra F c S s0 n E1 S1 s m o HRD Hn Rp PP) as (NH & c1 & L1 & R1 & M1); rewrite Hm in M1.
    all: pose proof (res_eq _ _ _ _ R1 M1) as Er; change (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) with (CA.line_call c1) in Er.
    all: assert (KL : x_L S1 = x_L S) by (destruct HRD as (q' & -> & _); reflexivity).
    - exists c1. split; [exact L1|]. right. left. exists S1, s, o, E1, E2. rewrite Er in Eok, HOk. rewrite <- M1 in PP, HOk. auto 10.
    - exists c1. split; [exact L1|]. right. right. left. rewrite Er in Erc. subst rc. split; [exact Nok|]. split; [exact Na|]. split; [reflexivity|].
      split; [apply nohdr_app; [exact NH|]; apply nohdr_app; [apply nohdr_logif; discriminate|apply nohdr_one; discriminate]|].
      eexists. apply ends_app, ends_app. exists []. reflexivity.
    - destruct (again_proj c1 S1 s m o R1 M1 PP Ea) as (St & R2 & M2 & _).
      destruct (IH _ (ex_intro _ s R2) M2) as (c' & L' & X). exists c'. split; [exact (CL.lstar_trans _ _ _ L1 (CL.LS1 _ _ _ St L'))|].
      destruct X as [(S' & A1 & A2 & A3)|[(S2 & s2 & o2 & Ep & E3 & A1 & A2 & A3 & -> & A5 & A6)|[(A1 & A2 & A3 & A4 & A5)|(A1 & A2 & A3)]]].
      + left. exists S'. split; [exact A1|]. split; [exact A2|]. exact (nohdr_app _ _ NH A3).
      + right. left. exists S2, s2, o2, (E1 ++ Ep), E3. split; [exact A1|]. split; [exact A2|]. split; [rewrite A3; exact KL|]. split; [apply app_assoc|]. split; [exact (nohdr_app _ _ NH A5)|exact A6].
      + right. right. left. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact (nohdr_app _ _ NH A4)|]. destruct A5 as [X5 A5]. exists X5. exact (ends_app _ _ _ A5).
      + right. right. right. split; [exact A1|]. split; [exact (nohdr_app _ _ NH A2)|exact (line_cut_app _ _ _ A3)].
    - exists c1. split; [exact L1|]. right. right. right. split; [reflexivity|]. split; [apply nohdr_app; [exact NH|apply nohdr_one; discriminate]|].
      apply line_cut_app. split; [rewrite <- Er; exact Ea|]. exists CA.CutMem. split; [auto|]. eexists. exists []. reflexivity.
    - exists c1. split; [exact L1|]. right. right. right. split; [reflexivity|]. split; [apply nohdr_app; [exact NH|]; apply nohdr_app; [apply nohdr_logif; discriminate|apply nohdr_one; discriminate]|].
      apply line_cut_app, line_cut_app. split; [rewrite <- Er; exact Ea|]. exists CA.CutCap. split; [auto|]. eexists. exists []. reflexivity.
    - destruct (again_proj c1 S1 s m o R1 M1 PP Ea) as (St & R2 & M2 & Pf & _ & Pst). rewrite M2 in Pst.
      destruct (al_proj _ _ _ _ _ R2 M2 Pf Pst HAL Hal) as (c3 & St3 & R3 & M3).
      assert (KL3 : x_L S3 = x_L S).
      { rewrite <- KL. destruct HAL as [Z0 Z1]. destruct (eq_dec (p_state (x_P (parse_upd S1 s m o))) (Vlong (Int64.repr 0))) as [Q0|Q0].
        - destruct (Z0 Q0) as [_ ->]. reflexivity.
        - destruct (Z1 Q0) as [[X _]|[[X _]|(_ & a & hb & st' & cap & cts & P' & _ & _ & _ & _ & _ & _ & ->)]]; [discriminate X|discriminate X|reflexivity]. }
      destruct (IH c3 R3 M3) as (c' & L' & X). exists c'. split; [exact (CL.lstar_trans _ _ _ L1 (CL.LS1 _ _ _ St (CL.LS1 _ _ _ St3 L')))|].
      destruct X as [(S' & A1 & A2 & A3)|[(S2 & s2 & o2 & Ep & E3 & A1 & A2 & A3 & -> & A5 & A6)|[(A1 & A2 & A3 & A4 & A5)|(A1 & A2 & A3)]]].
      + left. exists S'. split; [exact A1|]. split; [exact A2|]. exact (nohdr_app _ _ NH A3).
      + right. left. exists S2, s2, o2, (E1 ++ Ep), E3. split; [exact A1|]. split; [exact A2|]. split; [rewrite A3; exact KL3|]. split; [apply app_assoc|]. split; [exact (nohdr_app _ _ NH A5)|exact A6].
      + right. right. left. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact (nohdr_app _ _ NH A4)|]. destruct A5 as [X5 A5]. exists X5. exact (ends_app _ _ _ A5).
      + right. right. right. split; [exact A1|]. split; [exact (nohdr_app _ _ NH A2)|exact (line_cut_app _ _ _ A3)].
  Qed.

  (** What the events and the state left by the C function say of the
      caller's state. *)
  Definition LineEnds (E : list ev) (fin : option xs) (s : CA.cst) : Prop :=
    match CA.c_ph s with
    | CA.PLine c => exists S', fin = Some S' /\ LRep c S' /\ nohdr E
    | CA.PHead h => exists X, ends E (EvHeaders X) /\ SL.HeldLine X (CA.c_rq s) /\
        q_pos (x_q X) = CA.HSC.h_pos h /\ exists b, CA.HSC.hbuf h = ub b /\ q_last (x_q X) = Zlength b /\ sublist 0 (Zlength b) (q_cts (x_q X)) = map Vubyte b
    | CA.PEnd (CA.ELine _ rc) => fin = None /\ nohdr E /\ exists X, ends E (EvFinalize (code_of rc) X)
    | CA.PEnd (CA.EHost _) => fin = None /\ exists X, ends E (EvFinalize 400 X)
    | CA.PEnd (CA.E09 _) => fin = None /\ exists X, ends E (EvProcess X)
    | CA.PEnd (CA.EEarly _ y) => fin = None /\ nohdr E /\ LCut E y
    | _ => False
    end.

  Variable C : Q.conf.
  Variable Call : CA.S.CallR.
  Variable Disp : CA.S.DispR.
  Variable PCall : CA.P.prh_in -> CA.P.prh_out -> Prop.
  Variable KR : CA.K.ka_in -> Z -> Prop.
  Local Notation Star := (CA.CStar C HO.CheckC Call Disp PCall KR).

  Lemma star_line c c' q ls tr : CL.LStar c c' -> Star (CA.St (CA.PLine c) q ls tr) (CA.St (CA.PLine c') q ls tr).
  Proof. induction 1 as [c|c c1 c2 X _ IH]; [constructor|]. exact (CA.CS1 _ _ _ _ _ _ _ _ _ (CA.SLine _ _ _ _ _ _ _ _ _ _ _ X) IH). Qed.

  Lemma next_cases S ver E fin : Next F gv S ver E fin -> fin = None /\
    ((ver < 1000 /\ exists X, ends E (EvProcess X)) \/ (1000 <= ver /\ exists X, ends E (EvHeaders X)) \/ (nohdr E /\ (LCut E CA.CutServer \/ LCut E CA.CutMem))).
  Proof.
    intros N. destruct N; (split; [reflexivity|]).
    - left. split; [assumption|]. eexists. exists []. reflexivity.
    - left. split; [assumption|]. eexists. exists [EvVS (l_srv (x_L S)) rcv]. reflexivity.
    - right. right. split; [apply nohdr_one; discriminate|]. left. eexists. exists []. reflexivity.
    - right. right. split; [apply nohdr_one; discriminate|]. right. eexists. exists []. reflexivity.
    - right. left. split; [assumption|]. eexists. exists []. reflexivity.
  Qed.

  Lemma ends_in E e : ends E e -> In e E.
  Proof. intros [E0 ->]. apply in_or_app. right. left. reflexivity. Qed.

  (** IV83, IV84, at the program: every run of the contract of
      [ngx_http_process_request_line], on a new request with the bytes [s0]
      read, is a run of the caller, with any reads, parser calls and buffer
      changes; and when it hands the request over, the memory holds the
      request of the caller's state. *)
  Theorem line_steps S0 s0 o E fin q0 :
    line_inv S0 s0 0 RL.PNull RL.fresh o -> q_pos (x_q S0) = 0 -> Q.Fresh q0 -> Run t rm ra F gv S0 RL.fresh E fin ->
    exists s, Star (CA.start (ub s0) q0) s /\ LineEnds E fin s.
  Proof.
    intros LI P0 Fr HR.
    assert (Sv : exists n, fst (l_srv (x_L S0)) = Vlong (Int64.repr n)).
    { destruct LI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & sl & sd & ->). exists sl. reflexivity. }
    pose proof (line_inv_rep S0 s0 0 RL.PNull RL.fresh o (ub s0) 0 LI ltac:(unfold SpecProcessLine.blen; lia) eq_refl) as Rp. rewrite P0 in Rp.
    destruct (run_line _ _ _ _ HR _ (ex_intro _ s0 Rp) eq_refl) as (c & L & X).
    pose proof (star_line _ _ q0 [] [] L) as St. fold (CA.start (ub s0) q0) in St.
    assert (Early : forall p y q, CA.may_cut p y -> Star (CA.start (ub s0) q0) (CA.St p q [] []) -> fin = None -> nohdr E -> LCut E y ->
      exists s, Star (CA.start (ub s0) q0) s /\ LineEnds E fin s).
    { intros p y q Ne Sp Ef Nh Lc. eexists. split; [exact (CA.cstar_trans _ _ _ _ _ _ _ _ _ Sp (CA.cstar_one _ _ _ _ _ _ _ _ (CA.SEarly _ _ _ _ _ _ p y q [] [] Ne)))|]. split; [exact Ef|]. split; assumption. }
    destruct X as [(S' & A1 & A2 & A3)|[(S1 & s & o1 & Ep & E2 & R1 & PP & KL & -> & Np & Rc & HOk)|[(A1 & A2 & A3 & A4 & A5)|(A1 & A2 & A3 & y & Yk & Lc)]]].
    - eexists. split; [exact St|]. exists S'. auto.
    - destruct (CR.line_cases c) as [Rb|[(_ & k & ver & Ps & Vr)|[_ Rb]]]; [change CA.RL.r_rc with RL.r_rc in Rb; rewrite Rc in Rb; discriminate Rb| |contradiction].
      change CA.RL.r_pos with RL.r_pos in Ps. change CA.RL.r_version with RL.r_version in Vr.
      rewrite Vr in HOk.
      assert (Ln : CR.Line c k ver) by (split; [exists (ub s0); exact L|auto]).
      destruct (CR.line_continuity c k ver [] Ln) as (_ & _ & _ & _ & Lb & D & K).
      pose proof R1 as (Hcp & Hpl & Hcap & _ & _ & Hb & Hsl & Hsub).
      assert (Ls : Zlength s < Int64.max_unsigned) by rep_lia.
      assert (Er : res_of s (q_pos (x_q S1)) (CL.c_m c) = RL.parse (ub s) 0 RL.fresh).
      { rewrite (res_eq _ _ _ _ R1 eq_refl). change (CA.line_call c = RL.parse (ub s) 0 RL.fresh). rewrite Lb, Hb. reflexivity. }
      assert (Eb : CA.line_call c = RL.parse (ub s) 0 RL.fresh) by (rewrite Lb, Hb; reflexivity).
      set (q1 := Q.with_line q0 (CL.cbuf c) (RL.r_st (CA.line_call c)) ver).
      assert (St1 : Star (CA.start (ub s0) q0) (CA.St (CA.PHost c k) q1 [] [])).
      { exact (CA.cstar_trans _ _ _ _ _ _ _ _ _ St (CA.cstar_one _ _ _ _ _ _ _ _ (CA.SLineOk _ _ _ _ _ _ c k ver q0 [] [] Rc Ps Vr))). }
      assert (Go : forall s', CA.CStep C HO.CheckC Call Disp PCall KR (CA.St (CA.PHost c k) q1 [] []) s' -> LineEnds (Ep ++ E2) fin s' ->
        exists s, Star (CA.start (ub s0) q0) s /\ LineEnds (Ep ++ E2) fin s).
      { intros s' X Y. exists s'. split; [exact (CA.cstar_trans _ _ _ _ _ _ _ _ _ St1 (CA.cstar_one _ _ _ _ _ _ _ _ X))|exact Y]. }
      assert (Q0 : ub s = CL.cbuf c) by (symmetry; exact Hb).
      (* the memory at the Host check *)
      inversion HOk as [rc Nz|qu pl ux ars E' fin' Hs]; subst E2 fin.
      { apply (Early (CA.PHost c k) CA.CutUri q1 (or_introl eq_refl) St1 eq_refl); [apply nohdr_app; [exact Np|apply nohdr_one; discriminate]|]. apply lcut_app. do 2 eexists. split; [exact Nz|]. exists []. reflexivity. }
      set (Sh := schema_set (with_uri (line_set (parse_upd S1 s (CL.c_m c) o1) (RL.r_st (CA.line_call c))) qu pl ux ars) (RL.r_st (CA.line_call c))) in *.
      assert (Cts : sublist 0 (Zlength s) (q_cts (x_q Sh)) = map Vubyte s).
      { replace (q_cts (x_q Sh)) with (q_cts (x_q (parse_upd S1 s (CL.c_m c) o1))) by (unfold Sh, schema_set; destruct (RL.s_se _); reflexivity).
        rewrite parse_upd_q. cbn [q_cts]. pose proof (LP.ubyte_len _ _ Hsub) as Lc.
        rewrite sublist0_app1 by (rewrite Zlength_sublist by rep_lia; rep_lia). rewrite sublist_sublist00 by rep_lia. exact Hsub. }
      assert (Il : HO.in_line (RL.r_st (CA.line_call c)) (Zlength s)).
      { rewrite Eb. rewrite Eb in Rc. pose proof (HK.host_seg (ub s) Rc) as G. cbv zeta in G. rewrite HO.blen_ub in G. exact G. }
      assert (HL : forall b, (b = true /\ HO.passed E') \/ (b = false /\ HO.refused E') -> HK.HostP HO.CheckC (Q.rq_line q1) (Q.rq_p q1) b).
      { intros b Hb'. cbn [q1 Q.with_line Q.rq_line Q.rq_p]. rewrite <- Q0. apply HO.host_line. exists F, gv, Sh, ver, E', fin', s. auto 10. }
      assert (Nh : nohdr E' -> nohdr (Ep ++ EvUri (line_set (parse_upd S1 s (CL.c_m c) o1) (RL.r_st (CA.line_call c))) RL.NGX_OK :: E')).
      { intros N. apply nohdr_app; [exact Np|]. intros X [I|I]; [discriminate I|exact (N X I)]. }
      assert (Cases : fin' = None /\ ((ver < 1000 /\ exists X, ends E' (EvProcess X)) \/ (1000 <= ver /\ exists X, ends E' (EvHeaders X)) \/ (exists X, ends E' (EvFinalize 400 X)) \/ (nohdr E' /\ (LCut E' CA.CutServer \/ LCut E' CA.CutMem)))).
      { destruct Hs as [E' fin' He HN|hs he sh q H1 H2 H3 H4|hs he sh q H1 H2 H3 H4|hs he sh q H1 H2 H3 H4|hs he sh q rcv E' fin' H1 H2 H3 H4 H5 HN].
        - destruct (next_cases _ _ _ _ HN) as [A [B|[B|B]]]; auto.
        - split; [reflexivity|]. right. right. left. exists Sh. apply ends_app. exists []. reflexivity.
        - split; [reflexivity|]. right. right. right. split; [apply nohdr_one; discriminate|]. right. eexists. exists []. reflexivity.
        - split; [reflexivity|]. right. right. right. split; [apply nohdr_one; discriminate|]. left. eexists. exists []. reflexivity.
        - destruct (next_cases _ _ _ _ HN) as [A [(W & X & I)|[(W & X & I)|[B B2]]]]; (split; [exact A|]).
          + left. split; [exact W|]. exists X. exact (ends_app [_] _ _ I).
          + right. left. split; [exact W|]. exists X. exact (ends_app [_] _ _ I).
          + right. right. right. split; [intros X [I|I]; [discriminate I|exact (B X I)]|]. destruct B2 as [B2|B2]; [left|right]; exact (lcut_app [_] _ _ B2). }
      assert (In2 : forall e, ends E' e -> ends (Ep ++ EvUri (line_set (parse_upd S1 s (CL.c_m c) o1) (RL.r_st (CA.line_call c))) RL.NGX_OK :: E') e) by (intros e I; apply ends_app; exact (ends_app [_] _ _ I)).
      destruct Cases as [Ef [(W & X & I)|[(W & X & I)|[[X I]|[B B2]]]]].
      + apply (Go _ (CA.SHost09 _ _ _ _ _ _ c k q1 0 [] [] (HL true (or_introl (conj eq_refl (ex_intro _ X (or_intror (ends_in _ _ I)))))) W)).
        split; [exact Ef|]. exists X. exact (In2 _ I).
      + rewrite Eb in HOk. rewrite Eb in Rc, Vr.
        assert (SvX : exists n, fst (l_srv (x_L X)) = Vlong (Int64.repr n)).
        { apply (SL.ok_srv _ _ _ _ _ _ _ _ HOk (or_intror (ends_in _ _ I))). change (exists n, fst (l_srv (x_L S1)) = Vlong (Int64.repr n)). rewrite KL. exact Sv. }
        destruct (SL.line_to_state_at F gv S1 s (CL.c_m c) o1 ver _ _ X q0 Er PP Ls SvX Rc Vr HOk (or_intror (ends_in _ _ I))) as (n & _ & Hc & Hd).
        apply (Go _ (CA.SHostOk _ _ _ _ _ _ c k q1 n [] [] (HL true (or_introl (conj eq_refl (ex_intro _ X (or_introl (ends_in _ _ I)))))) W)).
        exists X. split; [exact (In2 _ I)|]. split; [unfold q1; cbn [CA.c_rq]; rewrite <- Q0, Eb; exact Hd|].
        destruct (host_hdr _ _ _ _ _ _ _ _ Hs (ends_in _ _ I)) as (_ & Q1 & Q2 & Q3).
        assert (Kq : q_pos (x_q Sh) = RL.pos_after (q_pos (x_q S1)) (res_of s (q_pos (x_q S1)) (CL.c_m c)) /\ q_last (x_q Sh) = q_last (x_q S1))
          by (unfold Sh, schema_set; destruct (RL.s_se _); split; reflexivity).
        destruct Kq as [K1 K2]. split; [rewrite Q1, K1, Er, <- Eb; unfold RL.pos_after; change (RL.r_pos (CA.line_call c)) with (CA.RL.r_pos (CA.line_call c)); rewrite Ps; reflexivity|].
        exists s. split; [exact Hb|]. split; [rewrite Q2, K2; symmetry; exact Hsl|]. rewrite Q3. exact Cts.
      + apply (Go _ (CA.SHostNo _ _ _ _ _ _ c k q1 [] [] (HL false (or_intror (conj eq_refl (ex_intro _ X (ends_in _ _ I))))))). split; [exact Ef|]. exists X. exact (In2 _ I).
      + assert (U : forall y, LCut E' y -> LCut (Ep ++ EvUri (line_set (parse_upd S1 s (CL.c_m c) o1) (RL.r_st (CA.line_call c))) RL.NGX_OK :: E') y) by (intros y I; apply lcut_app; exact (lcut_app [_] _ _ I)).
        destruct B2 as [B2|B2]; [exact (Early (CA.PHost c k) CA.CutServer q1 (or_intror (or_intror eq_refl)) St1 Ef (Nh B) (U _ B2))|exact (Early (CA.PHost c k) CA.CutMem q1 (or_intror (or_introl eq_refl)) St1 Ef (Nh B) (U _ B2))].
    - eexists. split; [exact (CA.cstar_trans _ _ _ _ _ _ _ _ _ St (CA.cstar_one _ _ _ _ _ _ _ _ (CA.SLineErr _ _ _ _ _ _ c q0 [] [] A2 A1)))|]. split; [exact A3|]. split; [exact A4|exact A5].
    - exact (Early (CA.PLine c) y q0 (conj A3 Yk) St A1 A2 Lc).
  Qed.

  (** IV-F20: an ending that the contract identifies is never given as one
      with no result.  Handed to the header loop, or to
      ngx_http_process_request with HTTP/0.9: that is where the caller
      stands.  And where none of the reasons of [LCut] is recorded, the
      caller waits, has a complete result, or has refused. *)
  Theorem line_sure E fin s : LineEnds E fin s ->
    (forall X, ends E (EvHeaders X) -> exists h, CA.c_ph s = CA.PHead h) /\
    (fin = None -> forall X, ends E (EvProcess X) -> exists w, CA.c_ph s = CA.PEnd (CA.E09 w)) /\
    (fin = None -> (forall y, ~ LCut E y) -> (exists h, CA.c_ph s = CA.PHead h) \/ CR.Done s).
  Proof.
    intros L. unfold LineEnds in L. unfold CR.Done.
    destruct (CA.c_ph s) as [c|c k|h|h k|h k|c|c|[w rc|w|w|w|w|w o|w|w pos out|w y]] eqn:P; try contradiction.
    - destruct L as (S' & Ef & _ & Nh). split; [intros X I; destruct (Nh X (ends_in _ _ I))|]. split; intros X; congruence.
    - destruct L as (X0 & I0 & _). split; [eauto|]. split; [|eauto]. intros _ X I. discriminate (ends_eq _ _ _ I0 I).
    - destruct L as (_ & _ & X0 & I0). split; [intros X I; discriminate (ends_eq _ _ _ I0 I)|]. split; [intros _ X I; discriminate (ends_eq _ _ _ I0 I)|]. right. exact Logic.I.
    - destruct L as (_ & X0 & I0). split; [intros X I; discriminate (ends_eq _ _ _ I0 I)|]. split; [intros _ X I; discriminate (ends_eq _ _ _ I0 I)|]. right. exact Logic.I.
    - destruct L as (_ & X0 & I0). split; [intros X I; discriminate (ends_eq _ _ _ I0 I)|]. split; [eauto|]. right. exact Logic.I.
    - destruct L as (_ & Nh & Lc). split; [intros X I; destruct (Nh X (ends_in _ _ I))|]. split; [|intros _ N; destruct (N y Lc)].
      intros _ X I. exfalso. destruct y; cbn [LCut] in Lc.
      + destruct Lc as (_ & c & X0 & [[_ I0]|I0]); discriminate (ends_eq _ _ _ I0 I).
      + destruct Lc as (X0 & I0); discriminate (ends_eq _ _ _ I0 I).
      + destruct Lc as (X0 & I0); discriminate (ends_eq _ _ _ I0 I).
      + destruct Lc as (X0 & rc & _ & I0); discriminate (ends_eq _ _ _ I0 I).
      + destruct Lc as (X0 & I0); discriminate (ends_eq _ _ _ I0 I).
      + exact Lc.
  Qed.
End Line.

(** ** The header loop *)

Section Head.
  Import NginxFV.SpecHeader.
  Import NginxFV.Hdr.PrhModel.
  Import NginxFV.Hdr.PrhProj.

  Variable G : gl.
  Variable C : Q.conf.
  Variable V : list Z -> bool -> Prop.
  Variable Call : CA.S.CallR.
  Variable Disp : CA.S.DispR.
  Variable PCall : CA.P.prh_in -> CA.P.prh_out -> Prop.
  Variable KR : CA.K.ka_in -> Z -> Prop.
  Local Notation Star := (CA.CStar C V Call Disp PCall KR).
  Local Notation Step := (CA.CStep C V Call Disp PCall KR).

  (** The lookup of a stored element found a handler. *)
  Definition listed (E : el) : bool := match find_val G (e_hash E) (e_lkb E) with Vptr _ _ => true | _ => false end.

  (** IV-F21: what is assumed of the handlers, and nothing else.  Of each
      stored line [l], on the state [h] that the calls before left:
      - [Handle1]: its lookup and its handler answered [o] (the handler's
        own contract: the loop's contract says which handler is called, on
        which element and when, not what it does to the fields);
      - a name with a handler: the loop ended at this call if and only if
        the handler refused.  The loop's contract has both ends after the
        call and does not say which return code led to which;
      - a name without one: the lookup of [Handle1] finds none either.
      That the loop has no iteration after a refusal, that it goes on after
      a name without a handler, that a stored line is one line, and the
      order are not assumed: [loop_order]. *)
  Inductive Handled : list itr -> CA.S.hst -> CA.S.hst -> Prop :=
  | HdNil h : Handled [] h h
  | HdNone it its h h' : i_el it = None -> Handled its h h' -> Handled (it :: its) h h'
  | HdCall it its E h o h' : i_el it = Some E ->
      (forall l, it_fs it = [l] -> CA.S.Handle1 Call Disp l h o) ->
      (if listed E then (o = None <-> i_r it = RGone) else o <> None) ->
      (forall x, o = Some x -> Handled its x h') -> (o = None -> h' = h) -> Handled (it :: its) h h'.

  Lemma stored_inv it E : iter_ok G it -> i_el it = Some E ->
    (exists l, it_fs it = [l]) /\ (forall rl rc, ~ In (EvProcHeader rl rc) (i_e2 it)) /\
    ((listed E = true /\ i_r it = RGone) \/ exists S', i_r it = RNext false S').
  Proof.
    intros Ok El. unfold iter_ok in Ok. destruct (i_mid it) as [S2|] eqn:Mid; [|destruct Ok as (_ & _ & _ & Ok); congruence]. destruct Ok as [_ Pb].
    unfold it_fs, listed. rewrite Mid, El in *. remember (Some E) as oe eqn:Eo. remember (i_e2 it) as ee eqn:Ee. remember (i_r it) as rr eqn:Er.
    destruct Pb as [| | | |S2 k m1 p0 q0 lv E' hev r Dn Hs Hc Hp Hq HE Hev Hh| | |]; try discriminate Eo. injection Eo as ->.
    split; [unfold line_fs; rewrite Dn; eexists; reflexivity|]. split; [subst hev; intros rl rc I; cbn [app In] in I; intuition discriminate|].
    destruct (find_val G (e_hash E) (e_lkb E)); try (right; eexists; exact Hh).
    destruct Hh as (off & f & _ & [X|(S' & _ & X)]); [left; auto|right; eauto].
  Qed.

  (** IV-F21: the order of the calls, from the loop's contract alone.  An
      iteration that ends the loop is the last one; each stored line is one
      line, whose iteration calls the lookup and at most one handler, and
      not the header processing; that is called at most once, in the last
      iteration, which stores nothing; and after a name without a handler
      the loop goes on. *)
  Theorem loop_order : forall its S a fin, chain G S a its fin ->
    (forall i0 it i1, its = i0 ++ it :: i1 -> i_r it = RGone \/ (exists S', i_r it = RAlive S') -> i1 = [] /\ fin = i_r it) /\
    (forall it E, In it its -> i_el it = Some E -> (exists l, it_fs it = [l]) /\ (forall rl rc, ~ In (EvProcHeader rl rc) (i_e2 it)) /\
      (listed E = false -> exists S', i_r it = RNext false S')) /\
    (forall it rl rc, In it its -> In (EvProcHeader rl rc) (i_e2 it) -> i_el it = None /\ i_r it = RGone /\ exists i0, its = i0 ++ [it]).
  Proof.
    induction its as [|it its IH]; intros S a fin Ch; cbn [chain] in Ch.
    { split; [intros [|] ? ? H; discriminate H|]. split; intros ? ? ; [intros []|intros ? []]. }
    destruct Ch as (_ & _ & Ok & Rest).
    assert (Hd : i_r it = RGone \/ (exists S', i_r it = RAlive S') -> its = [] /\ fin = i_r it) by (intros [E|[S' E]]; rewrite E in *; exact Rest).
    assert (Ph : forall rl rc, In (EvProcHeader rl rc) (i_e2 it) -> i_el it = None /\ i_r it = RGone).
    { intros rl rc I. destruct (i_el it) as [E|] eqn:El; [exfalso; exact (proj1 (proj2 (stored_inv it E Ok El)) rl rc I)|]. split; [reflexivity|].
      unfold iter_ok in Ok. destruct (i_mid it) as [S2|]; [|destruct Ok as (_ & _ & X & _); rewrite X in I; destruct I]. destruct Ok as [_ Pb]. rewrite El in Pb.
      remember (@None el) as oe eqn:Eo. remember (i_e2 it) as ee eqn:Ee.
      destruct Pb as [| | | |S3 k3 m3 p3 q3 lv3 E3 hev3 r3 D3| | |]; try reflexivity; try discriminate Eo; exfalso; cbn [app In] in I; [destruct I as [I|[]]; discriminate I|destruct I]. }
    assert (Tl : (exists S' a', chain G S' a' its fin) \/ its = []) by (destruct (i_r it); [left; eauto|right; exact (proj1 Rest)|right; exact (proj1 Rest)]).
    assert (T : (forall i0 it' i1, its = i0 ++ it' :: i1 -> i_r it' = RGone \/ (exists S', i_r it' = RAlive S') -> i1 = [] /\ fin = i_r it') /\
      (forall it' E, In it' its -> i_el it' = Some E -> (exists l, it_fs it' = [l]) /\ (forall rl rc, ~ In (EvProcHeader rl rc) (i_e2 it')) /\ (listed E = false -> exists S', i_r it' = RNext false S')) /\
      (forall it' rl rc, In it' its -> In (EvProcHeader rl rc) (i_e2 it') -> i_el it' = None /\ i_r it' = RGone /\ exists i0, its = i0 ++ [it'])).
    { destruct Tl as [(S' & a' & Ch')| ->]; [exact (IH _ _ _ Ch')|]. split; [intros [|] ? ? H; discriminate H|]. split; intros ? ?; [intros []|intros ? []]. }
    destruct T as (T1 & T2 & T3). split; [|split].
    - intros [|x i0] it' i1 E R; injection E as <- E; [subst i1; exact (Hd R)|]. exact (T1 i0 it' i1 E R).
    - intros it' E [<-|I] El; [|exact (T2 it' E I El)]. destruct (stored_inv it E Ok El) as (A & B & D). split; [exact A|]. split; [exact B|].
      intros L. destruct D as [[D _]|D]; [congruence|exact D].
    - intros it' rl rc [<-|I] P; [|destruct (T3 it' rl rc I P) as (A & B & i0 & ->); split; [exact A|]; split; [exact B|]; exists (it :: i0); reflexivity].
      destruct (Ph rl rc P) as [A B]. split; [exact A|]. split; [exact B|]. exists []. rewrite (proj1 (Hd (or_introl B))). reflexivity.
  Qed.

  (** With the premise, the stored lines went through the handlers in
      order ([S.Lines]), and the loop ended at a refusal if there was one. *)
  Theorem handled_lines : forall its S a fin h h', chain G S a its fin -> Handled its h h' ->
    CA.S.Lines Call Disp (fs_of its) h (Some h') \/
    (exists i0 it E, its = i0 ++ [it] /\ i_el it = Some E /\ i_r it = RGone /\ CA.S.Lines Call Disp (fs_of its) h None).
  Proof.
    induction its as [|it its IH]; intros S a fin h h' Ch Hd; cbn [chain] in Ch; [inversion Hd; subst; left; constructor|].
    destruct Ch as (_ & _ & Ok & Rest). inversion Hd as [|it0 its0 h0 h1 N0 A0|it0 its0 E h0 o h1 N0 H0 L0 A0 A1]; subst.
    - assert (Fs : it_fs it = []) by (unfold it_fs; rewrite N0; destruct (i_mid it); reflexivity).
      assert (Ef : fs_of (it :: its) = fs_of its) by (unfold fs_of; cbn [map concat]; rewrite Fs; reflexivity). rewrite Ef.
      assert (X : (exists S' a', chain G S' a' its fin) \/ its = []) by (destruct (i_r it); [left; eauto|right; exact (proj1 Rest)|right; exact (proj1 Rest)]).
      destruct X as [(S' & a' & Ch')| ->]; [|inversion A0; subst; left; constructor].
      destruct (IH _ _ _ _ _ Ch' A0) as [Y|(i0 & it' & E & -> & B1 & B2 & B3)]; [left; exact Y|right]. exists (it :: i0), it', E. auto.
    - destruct (stored_inv it E Ok N0) as ((l & Fs) & _ & R). specialize (H0 l Fs).
      assert (Ef : fs_of (it :: its) = l :: fs_of its) by (unfold fs_of; cbn [map concat]; rewrite Fs; reflexivity). rewrite Ef. destruct o as [x|]; [specialize (A0 x eq_refl)|specialize (A1 eq_refl); subst h'].
      + assert (Nx : exists S', i_r it = RNext false S') by (destruct R as [[L R]|R]; [rewrite L in L0; destruct (proj2 L0 R); discriminate|exact R] || (destruct R as [[L R]|R]; [rewrite L in L0; discriminate (proj2 L0 R)|exact R])).
        destruct Nx as [S' Er]. rewrite Er in Rest. destruct (IH _ _ _ _ _ Rest A0) as [Y|(i0 & it' & E' & -> & B1 & B2 & B3)]; [left; exact (CA.S.LNext _ _ _ _ _ _ _ H0 Y)|right].
        exists (it :: i0), it', E'. split; [reflexivity|]. split; [exact B1|]. split; [exact B2|]. exact (CA.S.LNext _ _ _ _ _ _ _ H0 B3).
      + assert (Er : i_r it = RGone) by (destruct (listed E); [exact (proj1 L0 eq_refl)|destruct (L0 eq_refl)]). rewrite Er in Rest. destruct Rest as [-> ->].
        right. exists [], it, E. split; [reflexivity|]. split; [exact N0|]. split; [exact Er|]. exact (CA.S.LStop _ _ _ _ _ H0).
  Qed.

  (** IV-F20: what the last iteration recorded when the request ended with
      no result: the read returned NGX_ERROR; closed with 500; 494, the
      buffers or the number of lines. *)
  Definition HCut (it : itr) (y : CA.cut) : Prop :=
    match y with
    | CA.CutRead => i_mid it = None /\ exists e nb, i_e1 it = e ++ [EvRead NGX_ERROR nb]
    | CA.CutMem => exists e, it_evs it = e ++ [EvClose 500]
    | CA.CutCap => exists e, it_evs it = e ++ [EvFinalize 494]
    | _ => False
    end.

  (** How the loop stands after the iterations [its]. *)
  Definition HeadEnds (its : list itr) (fin : result) (p : CA.phase) : Prop :=
    match p with
    | CA.PHead h => exists S', (fin = RAlive S' \/ exists a, fin = RNext a S') /\ HRel S' h
    | CA.PPrh h k => fin = RGone /\ exists it its0 rl rc, its = its0 ++ [it] /\ i_el it = None /\
        i_e2 it = EvProcHeader rl rc :: (if rc =? 0 then [EvProcRequest] else [])
    | CA.PEnd (CA.EHeader _) => fin = RGone /\ exists it its0 e, its = its0 ++ [it] /\ i_e2 it = [e; EvFinalize 400]
    | CA.PEnd (CA.EHand _) => fin = RGone /\ exists it its0 E, its = its0 ++ [it] /\ i_el it = Some E
    | CA.PEnd (CA.EEarly _ y) => fin = RGone /\ exists it its0, its = its0 ++ [it] /\ i_el it = None /\ HCut it y
    | _ => False
    end.

  (** Steps that store no line are steps of the loop. *)
  Lemma star_head c c' : SC.HStar c c' -> SC.h_fs c' = SC.h_fs c -> forall q ls tr,
    Star (CA.St (CA.PHead c) q ls tr) (CA.St (CA.PHead c') q ls tr).
  Proof.
    assert (Gr : forall c c', SC.HStar c c' -> exists m, SC.h_fs c' = SC.h_fs c ++ m).
    { clear. induction 1 as [c|c c1 c2 X _ (m & IH)]; [exists []; rewrite app_nil_r; reflexivity|]. rewrite IH.
      destruct X; cbn [SC.h_fs]; try (exists m; reflexivity). eexists. rewrite <- app_assoc. reflexivity. }
    induction 1 as [c|c c1 c2 X S2 IH]; intros E q ls tr; [constructor|]. destruct (Gr _ _ S2) as (m & Em).
    assert (E1 : SC.h_fs c1 = SC.h_fs c).
    { destruct X; cbn [SC.h_fs] in *; try reflexivity. rewrite Em, <- app_assoc in E. rewrite <- (app_nil_r (SC.h_fs c)) in E at 2. apply app_inv_head in E.
      destruct (SC.field _ _); [apply app_nil_r|discriminate E]. }
    assert (S1 : Step (CA.St (CA.PHead c) q ls tr) (CA.St (CA.PHead c1) q ls tr)).
    { destruct X as [c more|c m1 A|c A B|c a A B D|c k m1 A B]; try (apply CA.SHead; [constructor; assumption|reflexivity]).
      cbn [SC.h_fs] in E1. rewrite <- (app_nil_r (SC.h_fs c)) in E1 at 2. apply app_inv_head in E1. exact (CA.SSkip _ _ _ _ _ _ c k m1 q ls tr A B E1). }
    exact (CA.CS1 _ _ _ _ _ _ _ _ _ S1 (IH ltac:(congruence) q ls tr)).
  Qed.

  (** The state after a stored line, for the next iteration. *)
  Lemma store_rel S2 c k m1 lv E : HRel S2 c -> cfp (s_cf S2) -> parse_of S2 = ODone k m1 -> skip S2 m1 = false ->
    exists m1', CA.head_call c = ODone k m1' /\ SC.Fields m1' /\ SC.field (SC.hbuf c) m1' = line_fs S2 /\
      HRel (stored_state (done_state S2 k m1) m1 lv E) (CA.next_line c k m1').
  Proof.
    intros R [Hau Hig] Dn Hs. destruct (rel_done _ _ _ _ R Hau Dn) as (m1' & E1 & E2 & K & Fi).
    exists m1'. split; [exact E1|]. split; [exact (SC.FieldsIn_Fields _ _ _ Fi)|]. split.
    - apply (field_line S2 c k m1 m1' R Dn E2 Fi). destruct Fi as (a0 & e0 & v0 & t0 & z0 & _ & _ & _ & _ & Fz & _).
      destruct (obsD_eq _ _ E2) as (Ei & _). rewrite <- Ei, Fz. f_equal. apply (proj2 (skip_inv S2 m1 Hig) Hs). congruence.
    - destruct Fi as (a0 & e0 & v0 & t0 & z0 & Fa & Fe & Fv & Ft & Fz & Ba & Be & Bv & Bt). destruct (obsD_eq _ _ E2) as (_ & _ & Ee & _ & Et).
      apply (rel_line S2 c k m1'); try assumption; cbn; try reflexivity.
      + unfold nul_bufs. cbn. rewrite <- Ee, <- Et, Fe, Ft. cbn [optz]. rewrite skipn_upd by lia. rewrite skipn_upd by lia. reflexivity.
      + unfold nul_bufs. cbn. rewrite !Zlength_upd. reflexivity.
      + unfold nul_bufs. cbn. rewrite !Zlength_upd. exact (hr_tl _ _ R).
  Qed.

  (** An iteration that ended before the parser ran: every byte of the
      buffer was taken, so the parser was waiting. *)
  Lemma phase_a_waits S h e : pa G S e (inl RGone) -> HRel S h -> CA.head_call h = OAgain (SC.h_m h).
  Proof.
    intros P R. assert (Pl : b_pos (s_buf S) = b_last (s_buf S)).
    { pose proof (hr_tl _ _ R) as T. pose proof (proj2 (hr_p _ _ R)) as Pp. rewrite <- (hr_len _ _ R), <- (hr_pos _ _ R) in Pp. fold (b_last (s_buf S)) in Pp.
      assert (F : full S -> b_pos (s_buf S) = b_last (s_buf S)) by (unfold full; intros F; pose proof (Zlength_nonneg (b_tl (s_buf S))); lia).
      remember (inl RGone) as x eqn:Ex. destruct P as [S0 F0|S0 a F0 H1 H2|S0 S1 e0 n nb S2 A Rd]; [exact (F F0)|exact (F F0)|].
      destruct A as [(_ & _ & ->)|(F0 & _)]; [|exact (F F0)].
      unfold read_ok in Rd. do 14 (destruct Rd as [_ Rd]). destruct (Z.ltb_spec (b_pos (s_buf S0)) (b_last (s_buf S0))) as [Lt|Ge]; [|lia].
      destruct Rd as [Nn _]. exfalso. revert Ex. destruct (Z.eqb_spec n NGX_AGAIN) as [N1|N1]; [discriminate|]. destruct (Z.eqb_spec n NGX_ERROR) as [N2|N2]; [unfold NGX_ERROR in N2; lia|discriminate]. }
    unfold CA.head_call, parse. rewrite skipn_all2; [reflexivity|].
    pose proof (hr_len _ _ R) as Ln. unfold SC.blen in Ln. pose proof (hr_pos _ _ R). unfold b_last in Pl. lia.
  Qed.

  Lemma phase_a_cut S e : pa G S e (inl RGone) -> forall it, i_mid it = None -> i_e1 it = e -> i_e2 it = [] ->
    exists y, (y = CA.CutRead \/ y = CA.CutMem \/ y = CA.CutCap) /\ HCut it y.
  Proof.
    intros P it M E1 E2. remember (inl RGone) as x eqn:Ex. assert (Ev : it_evs it = e) by (unfold it_evs; rewrite E1, E2; apply app_nil_r).
    destruct P as [S0 F0|S0 a F0 H1 H2|S0 S1 e0 n nb S2 A Rd].
    - exists CA.CutMem. split; [auto|]. eexists [_]. exact Ev.
    - exists CA.CutCap. split; [auto|]. exists (EvAlloc NGX_DECLINED (b_ptr (s_buf S0)) :: decl_logs G S0 a). exact Ev.
    - exists CA.CutRead. split; [auto|]. split; [exact M|]. exists e0, nb. rewrite E1. revert Ex. destruct (n =? NGX_AGAIN); [discriminate|]. destruct (Z.eqb_spec n NGX_ERROR) as [->|N]; [reflexivity|discriminate].
  Qed.

  (** IV85, at the program: a call of [ngx_http_process_request_headers]
      ([chain], what its contract gives) is a run of the caller: each
      stored line is given to its handler before the parser runs again; a
      refusal ends the loop; at the empty line, and only there,
      [ngx_http_process_request_header] is called, and
      [ngx_http_process_request] right after it if and only if it returned
      NGX_OK. *)
  Lemma head_ends_cons it its fin p : HeadEnds its fin p -> HeadEnds (it :: its) fin p.
  Proof.
    destruct p as [| | | | | | |[]]; try exact (fun H => H).
    - intros (A1 & it' & i0 & rl & rc & -> & A2). split; [exact A1|]. exists it', (it :: i0), rl, rc. split; [reflexivity|exact A2].
    - intros (A1 & it' & i0 & e & -> & A2). split; [exact A1|]. exists it', (it :: i0), e. split; [reflexivity|exact A2].
    - intros (A1 & it' & i0 & e & -> & A2). split; [exact A1|]. exists it', (it :: i0), e. split; [reflexivity|exact A2].
    - intros (A1 & it' & i0 & -> & A2). split; [exact A1|]. exists it', (it :: i0). split; [reflexivity|exact A2].
  Qed.

  Theorem head_steps : forall its S a fin h q ls tr hin, chain G S a its fin -> HRel S h ->
    (forall it, In it its -> cfp (s_cf (i_S it))) -> Handled its (Q.rq_hin q) hin ->
    exists p q' m, Star (CA.St (CA.PHead h) q ls tr) (CA.St p q' (ls ++ m) (tr ++ map CA.CaHand m)) /\
      m = fs_of its /\ Q.rq_hin q' = hin /\ Q.rq_line q' = Q.rq_line q /\ Q.rq_p q' = Q.rq_p q /\ Q.rq_ver q' = Q.rq_ver q /\ HeadEnds its fin p.
  Proof.
    induction its as [|it its IH]; intros S a fin h q ls tr hin Ch R Cf An; cbn [chain] in Ch.
    { subst fin. inversion An; subst. exists (CA.PHead h), q, []. cbn [map]. rewrite !app_nil_r. split; [constructor|]. do 5 (split; [reflexivity|]). exists S. eauto. }
    destruct Ch as (E1 & E2 & Ok & Rest). subst S. pose proof (Cf it (or_introl eq_refl)) as Cf1.
    pose proof (rel_iter G it h R Cf1 Ok) as RI.
    assert (C2 : forall S2, i_mid it = Some S2 -> exists c2, SC.HStar h c2 /\ SC.h_fs c2 = SC.h_fs h /\ HRel S2 c2 /\ s_cf S2 = s_cf (i_S it)).
    { intros S2 Mid. unfold iter_ok in Ok. rewrite Mid in Ok. destruct Ok as [Pa _]. destruct (i_a it); [exact (rel_pa _ _ _ _ _ R Pa)|]. destruct Pa as (_ & ->). exists h. split; [constructor|]. auto. }
    inversion An as [|it0 its0 h0 h1 N0 A0|it0 its0 E h0 o h1 N0 H0 L0 A0 A1]; subst.
    2: { (* a stored line *)
      destruct (stored_inv it E Ok N0) as ((l & Fl) & _ & Rr). specialize (H0 l Fl).
      pose proof Ok as Ok1. unfold iter_ok in Ok1. destruct (i_mid it) as [S2|] eqn:Mid; [|destruct Ok1 as (_ & _ & _ & X); congruence]. destruct Ok1 as [_ Pb].
      destruct (C2 S2 eq_refl) as (c2 & St2 & F2 & R2 & Cf2). pose proof (star_head h c2 St2 F2 q ls tr) as St. rewrite N0 in Pb.
      assert (Fs : line_fs S2 = [l]) by (rewrite <- Fl; unfold it_fs; rewrite Mid, N0; reflexivity).
      assert (Ef : fs_of (it :: its) = l :: fs_of its) by (unfold fs_of; cbn [map concat]; rewrite Fl; reflexivity).
      remember (Some E) as oe eqn:Eo. remember (i_r it) as rr eqn:Er0. remember (i_e2 it) as ee eqn:Ee0. destruct Pb as [| | | |S2 k m1 p0 q0 lv E' hev r Dn Hs Hc Hp Hq HE Hev Hh| | |]; try discriminate Eo. injection Eo as ->.
      destruct (store_rel S2 c2 k m1 lv E R2 ltac:(rewrite Cf2; exact Cf1) Dn Hs) as (m1' & D1 & Fm & Ff & Rn). rewrite Fs in Ff.
      destruct o as [x|]; [specialize (A0 x eq_refl)|specialize (A1 eq_refl); subst hin].
      - (* the handler answered *)
        pose proof (CA.SStore C V Call Disp PCall KR c2 k m1' l x (Q.rq_srv q) q ls tr D1 Fm Ff H0) as S3.
        assert (Nr : r <> RGone) by (intros X; destruct Rr as [[L _]|[S' X']]; [rewrite L in L0; discriminate (proj2 L0 X)|congruence]).
        assert (Nx : exists S', r = RNext false S' /\ HRel S' (CA.next_line c2 k m1')).
        { destruct (find_val G _ _); try (eexists; split; [exact Hh|exact Rn]).
          destruct Hh as (off & f & _ & [X|(S' & Hst & X)]); [contradiction|]. exists S'. split; [exact X|].
          destruct Hst as (els0' & nx & H' & C' & -> & _). apply (hrel_same _ _ _ Rn); [reflexivity|reflexivity|exact (hr_tl _ _ Rn)|reflexivity]. }
        destruct Nx as (S' & Er & Rn'). rewrite Er in Rest.
        destruct (IH S' false fin (CA.next_line c2 k m1') (Q.with_srv (Q.with_hin q x) (Q.rq_srv q)) (ls ++ [l]) (tr ++ [CA.CaHand l]) hin Rest Rn' (fun it' I => Cf it' (or_intror I)) A0)
          as (p & q' & m & St' & Em & K1 & K2 & K3 & K4 & He).
        exists p, q', (l :: m). split.
        + apply (CA.cstar_trans _ _ _ _ _ _ _ _ _ St). apply (CA.CS1 _ _ _ _ _ _ _ _ _ S3). cbn [map]. rewrite <- !app_assoc in St'. exact St'.
        + split; [rewrite Ef, Em; reflexivity|]. split; [exact K1|]. split; [exact K2|]. split; [exact K3|]. split; [exact K4|]. exact (head_ends_cons it its fin p He).
      - (* the handler refused *)
        assert (Er : r = RGone) by (destruct (listed E); [exact (proj1 L0 eq_refl)|destruct (L0 eq_refl)]). rewrite Er in Rest. destruct Rest as [-> ->].
        pose proof (CA.SRefuse C V Call Disp PCall KR c2 k m1' l q ls tr D1 Fm Ff H0) as S3.
        eexists. exists q, [l]. split; [exact (CA.cstar_trans _ _ _ _ _ _ _ _ _ St (CA.cstar_one _ _ _ _ _ _ _ _ S3))|].
        split; [rewrite Ef; reflexivity|]. do 4 (split; [reflexivity|]). split; [reflexivity|]. eexists it, [], _. split; [reflexivity|exact N0]. }
    (* no line stored *)
    assert (Fs : it_fs it = []) by (unfold it_fs; rewrite N0; destruct (i_mid it); reflexivity).
    assert (Ef : fs_of (it :: its) = fs_of its) by (unfold fs_of; cbn [map concat]; rewrite Fs; reflexivity). rewrite Ef.
    destruct RI as (c' & St' & F' & H'). rewrite Fs, app_nil_r in F'. pose proof (star_head h c' St' F' q ls tr) as St.
    destruct (i_r it) as [a' S'|S'|] eqn:Er.
    - destruct (IH S' a' fin c' q ls tr hin Rest H' (fun it' I => Cf it' (or_intror I)) A0) as (p & q' & m & St1 & Em & K1 & K2 & K3 & K4 & He).
      exists p, q', m. split; [exact (CA.cstar_trans _ _ _ _ _ _ _ _ _ St St1)|]. split; [exact Em|].
      split; [exact K1|]. split; [exact K2|]. split; [exact K3|]. split; [exact K4|]. exact (head_ends_cons it its fin p He).
    - destruct Rest as [-> ->]. inversion A0; subst. exists (CA.PHead c'), q, []. cbn [map]. rewrite !app_nil_r. split; [exact St|].
      split; [reflexivity|]. do 4 (split; [reflexivity|]). exists S'. auto.
    - assert (EA : its = [] /\ fin = RGone) by exact Rest. destruct EA as [-> ->]. inversion A0; subst.
      assert (Early : forall c y, SC.HStar h c -> SC.h_fs c = SC.h_fs h -> CA.may_cut (CA.PHead c) y -> HCut it y ->
        exists p q' m, Star (CA.St (CA.PHead h) q ls tr) (CA.St p q' (ls ++ m) (tr ++ map CA.CaHand m)) /\
          m = fs_of [] /\ Q.rq_hin q' = Q.rq_hin q /\ Q.rq_line q' = Q.rq_line q /\ Q.rq_p q' = Q.rq_p q /\ Q.rq_ver q' = Q.rq_ver q /\ HeadEnds [it] RGone p).
      { intros c y Sc Fc Mc Hc. exists (CA.PEnd (CA.EEarly (SC.h_w c) y)), q, []. cbn [map]. rewrite !app_nil_r.
        split; [exact (CA.cstar_trans _ _ _ _ _ _ _ _ _ (star_head h c Sc Fc q ls tr) (CA.cstar_one _ _ _ _ _ _ _ _ (CA.SEarly _ _ _ _ _ _ (CA.PHead c) y q ls tr Mc)))|].
        split; [reflexivity|]. do 4 (split; [reflexivity|]). split; [reflexivity|]. exists it, []. auto. }
      pose proof Ok as Ok1. unfold iter_ok in Ok1. unfold Ends in H'. destruct (i_mid it) as [S2|] eqn:Mid.
      2: { destruct Ok1 as (_ & Pa & Ee & _). rewrite Er in Pa. destruct (phase_a_cut _ _ Pa it Mid eq_refl Ee) as (y & Yk & Hc).
        apply (Early h y (SC.HS0 h) eq_refl); [|exact Hc]. left. split; [eexists; exact (phase_a_waits _ _ _ Pa R)|exact Yk]. }
      destruct Ok1 as [_ Pb]. rewrite Er, N0 in Pb. destruct (C2 S2 eq_refl) as (c2 & St2 & F2 & R2 & Cf2).
      assert (Line : forall k m1 y, parse_of S2 = ODone k m1 -> skip S2 m1 = false -> y = CA.CutMem \/ y = CA.CutCap -> CA.may_cut (CA.PHead c2) y).
      { intros k m1 y Dn Hs Y. destruct (store_rel S2 c2 k m1 (s_lv S2) el_inh R2 ltac:(rewrite Cf2; exact Cf1) Dn Hs) as (m1' & D1 & _ & Ff & _).
        right. split; [|exact Y]. unfold line_fs in Ff. rewrite Dn in Ff. eauto. }
      assert (Evs : forall e x, i_e2 it = e ++ [x] -> exists e', it_evs it = e' ++ [x]) by (intros e x Ee; exists (i_e1 it ++ e); unfold it_evs; rewrite Ee; apply app_assoc).
      remember RGone as rg eqn:Eg. remember (@None el) as oe eqn:Eo. remember (i_e2 it) as ee eqn:Ee0.
      destruct Pb as [|S2 k m1 Dn Hs Hc|S2 k m1 Dn Hs Hc|S2 k m1 p0 Dn Hs Hc Hp|S2 k m1 p0 q0 lv E' hev r Dn Hs Hc Hp Hq HE Hev Hh|S2 k m1 rc Dn| |S2 m1 a0 d0 Dn Z1 Z2]; try discriminate Eg; try discriminate Eo; clear Eg Eo.
      + apply (Early c2 CA.CutCap St2 F2 (Line k m1 _ Dn Hs (or_intror eq_refl))). exact (Evs [_] _ eq_refl).
      + apply (Early c2 CA.CutMem St2 F2 (Line k m1 _ Dn Hs (or_introl eq_refl))). exact (Evs [_] _ eq_refl).
      + apply (Early c2 CA.CutMem St2 F2 (Line k m1 _ Dn Hs (or_introl eq_refl))). exact (Evs [_; _] _ eq_refl).
      + destruct H' as [k' m2 m1' D1 D2 _ _|m2 m1' D1 D2 _|k' m2 D1]; try congruence.
        pose proof (CA.SEmpty C V Call Disp PCall KR c' k' m1' q ls tr D2) as S3.
        exists (CA.PPrh c' k'), q, []. cbn [map]. rewrite !app_nil_r. split; [exact (CA.cstar_trans _ _ _ _ _ _ _ _ _ St (CA.cstar_one _ _ _ _ _ _ _ _ S3))|].
        split; [reflexivity|]. do 4 (split; [reflexivity|]). split; [reflexivity|]. eexists it, [], _, rc. split; [reflexivity|]. split; [exact N0|]. symmetry. exact Ee0.
      + destruct H' as [k' m2 m1' D1 D2 _ _|m2 m1' D1 D2 _|k' m2 D1]; try congruence.
        pose proof (CA.SInval C V Call Disp PCall KR c' m1' q ls tr D2) as S3.
        eexists. exists q, []. cbn [map]. rewrite !app_nil_r. split; [exact (CA.cstar_trans _ _ _ _ _ _ _ _ _ St (CA.cstar_one _ _ _ _ _ _ _ _ S3))|].
        split; [reflexivity|]. do 4 (split; [reflexivity|]). split; [reflexivity|]. eexists it, [], _. split; [reflexivity|]. symmetry. exact Ee0.
  Qed.

  (** IV-F20: the endings that the loop's contract identifies are not given
      as one with no result: at the empty line the caller calls the header
      processing; and where none of the reasons of [HCut] is recorded in
      the last iteration, the caller waits, calls it, or has refused. *)
  Theorem head_sure its fin p : HeadEnds its fin p -> fin = RGone ->
    (forall i0 it, its = i0 ++ [it] -> forall y, ~ HCut it y) ->
    (exists h k, p = CA.PPrh h k) \/ (exists w, p = CA.PEnd (CA.EHeader w)) \/ (exists w, p = CA.PEnd (CA.EHand w)).
  Proof.
    intros H -> N. destruct p as [| |h|h k| | | |[]]; try contradiction; eauto.
    - destruct H as (S' & [X|[a X]] & _); discriminate X.
    - destruct H as (_ & it & i0 & E & _ & Hc). destruct (N i0 it E _ Hc).
  Qed.

  (** At the empty line none of them is recorded. *)
  Theorem empty_not_cut S2 it k m1 y : iter_ok G it -> i_mid it = Some S2 -> parse_of S2 = OHDone k m1 -> ~ HCut it y.
  Proof.
    intros Ok Mid D H. unfold iter_ok in Ok. unfold HCut, it_evs in H. rewrite Mid in *. destruct Ok as [_ Pb].
    remember (i_e2 it) as ee eqn:Ee. destruct Pb as [| | | | |S2 k' m' rc D'| |]; try congruence.
    assert (L : forall e x, i_e1 it ++ [EvProcHeader (s_rl S2 + (k' + 1 - line_start m')) rc] ++ (if rc =? 0 then [EvProcRequest] else []) = e ++ [x] ->
      x = EvProcRequest \/ exists rl, x = EvProcHeader rl rc).
    { intros e x X. destruct (rc =? 0); rewrite app_assoc in X; [apply app_inj_tail in X as [_ X]; left; congruence|].
      rewrite app_nil_r in X. apply app_inj_tail in X as [_ X]. right. eexists. symmetry. exact X. }
    destruct y; [destruct H as [H _]; discriminate H| | |destruct H|destruct H|destruct H]; destruct H as [e X]; destruct (L _ _ X) as [Y|[rl Y]]; discriminate Y.
  Qed.

  (** Between two calls of handlers, an iteration that reads nothing keeps
      the handlers' fields of [*r] ([s_h]) as they were. *)
  Theorem fields_kept it S' b : iter_ok G it -> i_a it = false -> i_el it = None -> i_r it = RNext b S' -> s_h S' = s_h (i_S it).
  Proof.
    intros Ok A El Er. unfold iter_ok in Ok. rewrite A in Ok. destruct (i_mid it) as [S2|]; [|destruct Ok as [X _]; discriminate X].
    destruct Ok as [[_ ->] Pb]. rewrite El, Er in Pb. inversion Pb; subst; reflexivity.
  Qed.
End Head.

(** ** IV89 at the program's relations *)

Section Whole.
  Variable on : CA.S.guard -> bool.
  Variable T : NginxFV.SpecHash.table CA.S.target.
  Hypothesis HT : CA.S.RunTable on T.
  Variable ge : genv.
  Variable C : Q.conf.

  (** The caller with nginx's functions as its callees. *)
  Definition CallerRun_c := CA.CallerRun C HO.CheckC FvNgxE2E.SemPrh.CallR_c (FvNgxBridge.IVNgxSemCall.gDisp T) FvNgxE2E.SemPrh.PrhCall (NginxFV.Hnd.KaDefs.KaRun ge).

  Theorem caller_refines_c w s : CallerRun_c w s -> CR.Done s -> LK.StreamOk w ->
    exists r, LK.WRun_c T ge C Q.any_srv w r /\ CR.Agrees w s r.
  Proof.
    intros R D [B L]. pose proof (LK.calls_c on T HT ge) as CS.
    exact (CR.caller_refines C HO.CheckC FvNgxE2E.SemPrh.CallR_c (FvNgxBridge.IVNgxSemCall.gDisp T) FvNgxE2E.SemPrh.PrhCall FvNgxE2E.SemTarget.CTarget
      (NginxFV.Hnd.KaDefs.KaRun ge) w s R D B (FvNgxBridge.IVNgxSemCall.cs_target _ _ _ _ _ _ _ CS) (LK.target_all w (conj B L))).
  Qed.

  (** What the header processing and the close decision read, as functions
      of the stream and the lines stored. *)
  Theorem close_source_c w s W pos out : CallerRun_c w s -> CA.c_ph s = CA.PEnd (CA.EAcc W pos out) ->
    exists ver hin, RL.r_version (RL.parse w 0 RL.fresh) = Some ver /\ FvNgxBridge.IVNgxSemRun.lines_fun on (CA.c_ls s) CA.S.hst0 = Some hin /\
      Q.rq_keep (CA.c_rq s) = CA.K.handler_keepalive (CA.K.mkKaIn (RL.s_method (RL.r_st (RL.parse w 0 RL.fresh))) (CA.S.ctype hin) ver 0).
  Proof.
    exact (CR.close_source on C HO.CheckC _ _ _ _ (LK.handlers_c on T HT) w s W pos out (FvNgxE2E.SemKeep.keepalive_of ge)).
  Qed.

  (** IV-F22: from the two contracts to a run from bytes.  Every run of the
      contract of ngx_http_process_request_line on a new request is a run
      of the caller; if it hands the request to the header loop, every call
      of ngx_http_process_request_headers from there continues it.  Where
      the caller is then done, there is a run [WRun] on every stream that
      begins with the bytes read, and its result is the caller's.

      The premises that no contract gives are those after [HRel S h]: the
      header loop starts on the buffer and the parser state the line left
      ([HRel]: the two contracts name the request by two copies of its
      struct); its configuration; and the handlers' answers ([Handled]). *)
  Definition Refined (s : CA.cst) : Prop :=
    forall z, LK.StreamOk (CA.got (CA.c_ph s) ++ z) ->
      exists r, LK.WRun_c T ge C Q.any_srv (CA.got (CA.c_ph s) ++ z) r /\ CR.Agrees (CA.got (CA.c_ph s) ++ z) s r.

  Lemma star_refined w1 q0 s : Q.Fresh q0 ->
    CA.CStar C HO.CheckC FvNgxE2E.SemPrh.CallR_c (FvNgxBridge.IVNgxSemCall.gDisp T) FvNgxE2E.SemPrh.PrhCall (NginxFV.Hnd.KaDefs.KaRun ge) (CA.start w1 q0) s ->
    CR.Done s -> Refined s.
  Proof.
    intros Fr St D z Ok. apply caller_refines_c; [|exact D|exact Ok]. exists w1, q0. split; [exact Fr|]. split; [exact St|]. exists z. reflexivity.
  Qed.

  Theorem contracts_refine t rm ra F gv G S0 s0 o E fin q0 :
    PL.line_inv S0 s0 0 RL.PNull RL.fresh o -> PL.q_pos (PL.x_q S0) = 0 -> Q.Fresh q0 -> PL.Run t rm ra F gv S0 RL.fresh E fin ->
    exists s, CA.CStar C HO.CheckC FvNgxE2E.SemPrh.CallR_c (FvNgxBridge.IVNgxSemCall.gDisp T) FvNgxE2E.SemPrh.PrhCall (NginxFV.Hnd.KaDefs.KaRun ge) (CA.start (ub s0) q0) s /\
      LineEnds t rm ra F E fin s /\ (CR.Done s -> Refined s) /\
      forall h S its fin' hin, CA.c_ph s = CA.PHead h ->
        PM.chain G S true its fin' -> PP.HRel S h -> (forall it, In it its -> PP.cfp (PM.s_cf (PM.i_S it))) ->
        Handled G FvNgxE2E.SemPrh.CallR_c (FvNgxBridge.IVNgxSemCall.gDisp T) its (Q.rq_hin (CA.c_rq s)) hin ->
        exists s', CA.CStar C HO.CheckC FvNgxE2E.SemPrh.CallR_c (FvNgxBridge.IVNgxSemCall.gDisp T) FvNgxE2E.SemPrh.PrhCall (NginxFV.Hnd.KaDefs.KaRun ge) (CA.start (ub s0) q0) s' /\
          HeadEnds its fin' (CA.c_ph s') /\ CA.c_ls s' = CA.c_ls s ++ PP.fs_of its /\ Q.rq_hin (CA.c_rq s') = hin /\
          Q.rq_line (CA.c_rq s') = Q.rq_line (CA.c_rq s) /\ Q.rq_p (CA.c_rq s') = Q.rq_p (CA.c_rq s) /\ (CR.Done s' -> Refined s').
  Proof.
    intros LI P0 Fr HR.
    destruct (line_steps t rm ra F gv C FvNgxE2E.SemPrh.CallR_c (FvNgxBridge.IVNgxSemCall.gDisp T) FvNgxE2E.SemPrh.PrhCall (NginxFV.Hnd.KaDefs.KaRun ge) S0 s0 o E fin q0 LI P0 Fr HR) as (s & St & Le).
    exists s. split; [exact St|]. split; [exact Le|]. split; [exact (star_refined _ _ _ Fr St)|].
    intros h S its fin' hin Ph Ch R Cf Hd. destruct s as [p q ls tr]. cbn [CA.c_ph CA.c_rq CA.c_ls] in *. subst p.
    destruct (head_steps G C HO.CheckC FvNgxE2E.SemPrh.CallR_c (FvNgxBridge.IVNgxSemCall.gDisp T) FvNgxE2E.SemPrh.PrhCall (NginxFV.Hnd.KaDefs.KaRun ge) its S true fin' h q ls tr hin Ch R Cf Hd)
      as (p & q' & m & St' & -> & K1 & K2 & K3 & _ & He).
    pose proof (CA.cstar_trans _ _ _ _ _ _ _ _ _ St St') as St2. eexists. split; [exact St2|]. cbn [CA.c_ph CA.c_rq CA.c_ls].
    split; [exact He|]. split; [reflexivity|]. split; [exact K1|]. split; [exact K2|]. split; [exact K3|]. exact (star_refined _ _ _ Fr St2).
  Qed.
End Whole.
