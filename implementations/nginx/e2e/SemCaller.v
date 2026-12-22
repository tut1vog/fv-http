(** * IV82-IV89 on the program: the caller's steps from the contracts

    [IVNgxCaller] is nginx's caller of one request as a machine.  This
    file derives its steps for the two loops whose C functions have a
    contract:

    - [line_steps]: every run of the contract of
      [ngx_http_process_request_line] ([Verif_process_line_defs.Run]) on a
      new request, with any reads, NGX_AGAIN returns and buffer changes, is
      a run of the caller, and [LineEnds] says which: it waits; the parser
      refused; the Host check refused; HTTP/0.9; or the request is handed
      to the header loop, the memory holds the request of the caller's
      state ([StateLine.HeldLine]), and [r->header_in] is its buffer at its
      position;
    - [head_steps]: every call of [ngx_http_process_request_headers], as
      its contract gives it ([PrhModel.chain]), is a run of the caller:
      each stored line is handled before the parser runs again, a refusal
      ends the loop, and at the empty line, and only there,
      [ngx_http_process_request_header] is called, then
      [ngx_http_process_request] if and only if it returned NGX_OK.  What a
      handler answered is a premise ([Answers]): the loop's contract says
      which one is called, on which element, and when;
    - [fields_kept]: an iteration that stores nothing and reads nothing
      leaves the handlers' fields as they were.  For an iteration with a
      read the contract does not say it;
    - [caller_refines_c]: IV89 with nginx's functions as the callees.

    By reading: that the state in which the first contract ends is the one
    in which the second begins (they name the request by two copies of its
    struct); and the calls after the header loop: [ngx_http_process_request],
    [ngx_http_handler], and the body filters (docs/iv-v9.md).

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

Local Notation ub := (map Byte.unsigned).

(** ** The request line *)

Section Line.
  Import NginxFV.RL.Verif_process_line_defs.
  Import NginxFV.RL.Verif_process_line_proj.

  Variables (t : Z) (rm ra : val) (F : fx) (gv : globals).

  (** The handover: the run of the contract as [LStep]s, and the state at
      the call that ended the line; [server] is as it was. *)
  Lemma run_line S m E fin : Run t rm ra F gv S m E fin ->
    forall c, LRep c S -> CL.c_m c = m ->
    exists c', CL.LStar c c' /\
      ((exists S', fin = Some S' /\ LRep c' S' /\ nohdr E) \/
       (exists S1 s o Ep E2, LRepS c' S1 s /\ parse_pre S1 s (CL.c_m c') o /\ x_L S1 = x_L S /\ E = Ep ++ E2 /\ nohdr Ep /\
          RL.r_rc (CA.line_call c') = RL.NGX_OK /\
          Ok F gv (parse_upd S1 s (CL.c_m c') o) (RL.r_st (CA.line_call c')) (match RL.r_version (CA.line_call c') with Some v => v | None => 0 end) E2 fin) \/
       (RL.r_rc (CA.line_call c') <> RL.NGX_OK /\ RL.r_rc (CA.line_call c') <> RL.NGX_AGAIN /\ fin = None /\ nohdr E) \/
       (fin = None /\ nohdr E)).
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
         exists c. split; [apply CL.LS0|]. destruct Hres as [-> | ->]; [|right; right; right; split; [reflexivity|exact Nh]].
         left. exists S'. split; [reflexivity|]. split; [exists s0; exact (rd_again t rm ra F c S s0 E S' HRD Rp)|exact Nh]. }
    all: destruct (rd_proj t rm ra F c S s0 n E1 S1 s m o HRD Hn Rp PP) as (NH & c1 & L1 & R1 & M1); rewrite Hm in M1.
    all: pose proof (res_eq _ _ _ _ R1 M1) as Er; change (RL.parse (CL.cbuf c1) (CL.c_pos c1) (CL.c_m c1)) with (CA.line_call c1) in Er.
    all: assert (KL : x_L S1 = x_L S) by (destruct HRD as (q' & -> & _); reflexivity).
    - exists c1. split; [exact L1|]. right. left. exists S1, s, o, E1, E2. rewrite Er in Eok, HOk. rewrite <- M1 in PP, HOk. auto 10.
    - exists c1. split; [exact L1|]. right. right. left. rewrite Er in Erc. subst rc. split; [exact Nok|]. split; [exact Na|]. split; [reflexivity|].
      apply nohdr_app; [exact NH|]. apply nohdr_app; [apply nohdr_logif; discriminate|apply nohdr_one; discriminate].
    - destruct (again_proj c1 S1 s m o R1 M1 PP Ea) as (St & R2 & M2 & _).
      destruct (IH _ (ex_intro _ s R2) M2) as (c' & L' & X). exists c'. split; [exact (CL.lstar_trans _ _ _ L1 (CL.LS1 _ _ _ St L'))|].
      destruct X as [(S' & A1 & A2 & A3)|[(S2 & s2 & o2 & Ep & E3 & A1 & A2 & A3 & -> & A5 & A6)|[(A1 & A2 & A3 & A4)|(A1 & A2)]]].
      + left. exists S'. split; [exact A1|]. split; [exact A2|]. exact (nohdr_app _ _ NH A3).
      + right. left. exists S2, s2, o2, (E1 ++ Ep), E3. split; [exact A1|]. split; [exact A2|]. split; [rewrite A3; exact KL|]. split; [apply app_assoc|]. split; [exact (nohdr_app _ _ NH A5)|exact A6].
      + right. right. left. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. exact (nohdr_app _ _ NH A4).
      + right. right. right. split; [exact A1|]. exact (nohdr_app _ _ NH A2).
    - exists c1. split; [exact L1|]. right. right. right. split; [reflexivity|]. apply nohdr_app; [exact NH|apply nohdr_one; discriminate].
    - exists c1. split; [exact L1|]. right. right. right. split; [reflexivity|]. apply nohdr_app; [exact NH|].
      apply nohdr_app; [apply nohdr_logif; discriminate|apply nohdr_one; discriminate].
    - destruct (again_proj c1 S1 s m o R1 M1 PP Ea) as (St & R2 & M2 & Pf & _ & Pst). rewrite M2 in Pst.
      destruct (al_proj _ _ _ _ _ R2 M2 Pf Pst HAL Hal) as (c3 & St3 & R3 & M3).
      assert (KL3 : x_L S3 = x_L S).
      { rewrite <- KL. destruct HAL as [Z0 Z1]. destruct (eq_dec (p_state (x_P (parse_upd S1 s m o))) (Vlong (Int64.repr 0))) as [Q0|Q0].
        - destruct (Z0 Q0) as [_ ->]. reflexivity.
        - destruct (Z1 Q0) as [[X _]|[[X _]|(_ & a & hb & st' & cap & cts & P' & _ & _ & _ & _ & _ & _ & ->)]]; [discriminate X|discriminate X|reflexivity]. }
      destruct (IH c3 R3 M3) as (c' & L' & X). exists c'. split; [exact (CL.lstar_trans _ _ _ L1 (CL.LS1 _ _ _ St (CL.LS1 _ _ _ St3 L')))|].
      destruct X as [(S' & A1 & A2 & A3)|[(S2 & s2 & o2 & Ep & E3 & A1 & A2 & A3 & -> & A5 & A6)|[(A1 & A2 & A3 & A4)|(A1 & A2)]]].
      + left. exists S'. split; [exact A1|]. split; [exact A2|]. exact (nohdr_app _ _ NH A3).
      + right. left. exists S2, s2, o2, (E1 ++ Ep), E3. split; [exact A1|]. split; [exact A2|]. split; [rewrite A3; exact KL3|]. split; [apply app_assoc|]. split; [exact (nohdr_app _ _ NH A5)|exact A6].
      + right. right. left. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. exact (nohdr_app _ _ NH A4).
      + right. right. right. split; [exact A1|]. exact (nohdr_app _ _ NH A2).
  Qed.

  (** What the events and the state left by the C function say of the
      caller's state. *)
  Definition LineEnds (E : list ev) (fin : option xs) (s : CA.cst) : Prop :=
    match CA.c_ph s with
    | CA.PLine c => exists S', fin = Some S' /\ LRep c S' /\ nohdr E
    | CA.PHead h => exists X, In (EvHeaders X) E /\ SL.HeldLine X (CA.c_rq s) /\
        q_pos (x_q X) = CA.HSC.h_pos h /\ exists b, CA.HSC.hbuf h = ub b /\ q_last (x_q X) = Zlength b /\ sublist 0 (Zlength b) (q_cts (x_q X)) = map Vubyte b
    | CA.PEnd (CA.ELine _ _) => fin = None /\ nohdr E
    | CA.PEnd (CA.EHost _) => fin = None /\ HO.refused E
    | CA.PEnd (CA.E09 _) => fin = None /\ exists X, In (EvProcess X) E
    | CA.PEnd (CA.EEarly _) => fin = None /\ nohdr E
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
    ((ver < 1000 /\ exists X, In (EvProcess X) E) \/ (1000 <= ver /\ exists X, In (EvHeaders X) E) \/ nohdr E).
  Proof.
    intros N. destruct N; (split; [reflexivity|]).
    - left. split; [assumption|]. eexists. left. reflexivity.
    - left. split; [assumption|]. eexists. right. left. reflexivity.
    - right. right. apply nohdr_one. discriminate.
    - right. right. apply nohdr_one. discriminate.
    - right. left. split; [assumption|]. eexists. left. reflexivity.
  Qed.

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
    assert (Early : forall p q, CA.is_end p = false -> Star (CA.start (ub s0) q0) (CA.St p q [] []) -> fin = None -> nohdr E ->
      exists s, Star (CA.start (ub s0) q0) s /\ LineEnds E fin s).
    { intros p q Ne Sp Ef Nh. eexists. split; [exact (CA.cstar_trans _ _ _ _ _ _ _ _ _ Sp (CA.cstar_one _ _ _ _ _ _ _ _ (CA.SEarly _ _ _ _ _ _ p q [] [] Ne)))|]. split; assumption. }
    destruct X as [(S' & A1 & A2 & A3)|[(S1 & s & o1 & Ep & E2 & R1 & PP & KL & -> & Np & Rc & HOk)|[(A1 & A2 & A3 & A4)|(A1 & A2)]]].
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
      { apply (Early (CA.PHost c k) q1 eq_refl St1 eq_refl). apply nohdr_app; [exact Np|apply nohdr_one; discriminate]. }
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
      assert (Cases : fin' = None /\ ((ver < 1000 /\ exists X, In (EvProcess X) E') \/ (1000 <= ver /\ exists X, In (EvHeaders X) E') \/ HO.refused E' \/ nohdr E')).
      { destruct Hs as [E' fin' He HN|hs he sh q H1 H2 H3 H4|hs he sh q H1 H2 H3 H4|hs he sh q H1 H2 H3 H4|hs he sh q rcv E' fin' H1 H2 H3 H4 H5 HN].
        - destruct (next_cases _ _ _ _ HN) as [A [B|[B|B]]]; auto.
        - split; [reflexivity|]. right. right. left. exists Sh. apply in_or_app. right. left. reflexivity.
        - split; [reflexivity|]. right. right. right. apply nohdr_one. discriminate.
        - split; [reflexivity|]. right. right. right. apply nohdr_one. discriminate.
        - destruct (next_cases _ _ _ _ HN) as [A [(W & X & I)|[(W & X & I)|B]]]; (split; [exact A|]).
          + left. split; [exact W|]. exists X. right. exact I.
          + right. left. split; [exact W|]. exists X. right. exact I.
          + right. right. right. intros X [I|I]; [discriminate I|exact (B X I)]. }
      assert (In2 : forall e, In e E' -> In e (Ep ++ EvUri (line_set (parse_upd S1 s (CL.c_m c) o1) (RL.r_st (CA.line_call c))) RL.NGX_OK :: E')) by (intros e I; apply in_or_app; right; right; exact I).
      destruct Cases as [Ef [(W & X & I)|[(W & X & I)|[Rf|B]]]].
      + apply (Go _ (CA.SHost09 _ _ _ _ _ _ c k q1 0 [] [] (HL true (or_introl (conj eq_refl (ex_intro _ X (or_intror I))))) W)).
        split; [exact Ef|]. exists X. exact (In2 _ I).
      + rewrite Eb in HOk. rewrite Eb in Rc, Vr.
        assert (SvX : exists n, fst (l_srv (x_L X)) = Vlong (Int64.repr n)).
        { apply (SL.ok_srv _ _ _ _ _ _ _ _ HOk (or_intror I)). change (exists n, fst (l_srv (x_L S1)) = Vlong (Int64.repr n)). rewrite KL. exact Sv. }
        destruct (SL.line_to_state_at F gv S1 s (CL.c_m c) o1 ver _ _ X q0 Er PP Ls SvX Rc Vr HOk (or_intror I)) as (n & _ & Hc & Hd).
        apply (Go _ (CA.SHostOk _ _ _ _ _ _ c k q1 n [] [] (HL true (or_introl (conj eq_refl (ex_intro _ X (or_introl I))))) W)).
        exists X. split; [exact (In2 _ I)|]. split; [unfold q1; cbn [CA.c_rq]; rewrite <- Q0, Eb; exact Hd|].
        destruct (host_hdr _ _ _ _ _ _ _ _ Hs I) as (_ & Q1 & Q2 & Q3).
        assert (Kq : q_pos (x_q Sh) = RL.pos_after (q_pos (x_q S1)) (res_of s (q_pos (x_q S1)) (CL.c_m c)) /\ q_last (x_q Sh) = q_last (x_q S1))
          by (unfold Sh, schema_set; destruct (RL.s_se _); split; reflexivity).
        destruct Kq as [K1 K2]. split; [rewrite Q1, K1, Er, <- Eb; unfold RL.pos_after; change (RL.r_pos (CA.line_call c)) with (CA.RL.r_pos (CA.line_call c)); rewrite Ps; reflexivity|].
        exists s. split; [exact Hb|]. split; [rewrite Q2, K2; symmetry; exact Hsl|]. rewrite Q3. exact Cts.
      + apply (Go _ (CA.SHostNo _ _ _ _ _ _ c k q1 [] [] (HL false (or_intror (conj eq_refl Rf))))). split; [exact Ef|]. destruct Rf as [X I]. exists X. exact (In2 _ I).
      + exact (Early (CA.PHost c k) q1 eq_refl St1 Ef (Nh B)).
    - eexists. split; [exact (CA.cstar_trans _ _ _ _ _ _ _ _ _ St (CA.cstar_one _ _ _ _ _ _ _ _ (CA.SLineErr _ _ _ _ _ _ c q0 [] [] A2 A1)))|]. split; assumption.
    - exact (Early (CA.PLine c) q0 eq_refl St A1 A2).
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

  (** What the handlers answered, in the order of the iterations: a line
      that was stored was looked up and given to its handler, on the state
      [h] that the calls before left.  The contract of the loop says which
      handler is called on which element and when ([PB_stored]), not what
      it does to the fields: that is the handler's own contract. *)
  Inductive Answers : list itr -> CA.S.hst -> CA.S.hst -> Prop :=
  | AnsNil h : Answers [] h h
  | AnsNone it its h h' : i_el it = None -> Answers its h h' -> Answers (it :: its) h h'
  | AnsStore it its l h x h' : i_el it <> None -> it_fs it = [l] -> CA.S.Handle1 Call Disp l h (Some x) -> i_r it <> RGone ->
      Answers its x h' -> Answers (it :: its) h h'
  | AnsStop it l h : i_el it <> None -> it_fs it = [l] -> CA.S.Handle1 Call Disp l h None -> i_r it = RGone -> Answers [it] h h.

  (** How the loop stands after the iterations [its]. *)
  Definition HeadEnds (its : list itr) (fin : result) (p : CA.phase) : Prop :=
    match p with
    | CA.PHead h => exists S', (fin = RAlive S' \/ exists a, fin = RNext a S') /\ HRel S' h
    | CA.PPrh h k => fin = RGone /\ exists it its0 rl rc, its = its0 ++ [it] /\ i_el it = None /\
        i_e2 it = EvProcHeader rl rc :: (if rc =? 0 then [EvProcRequest] else [])
    | CA.PEnd (CA.EHeader _) => fin = RGone /\ exists it its0 e, its = its0 ++ [it] /\ i_e2 it = [e; EvFinalize 400]
    | CA.PEnd (CA.EHand _) => fin = RGone /\ exists it its0 E, its = its0 ++ [it] /\ i_el it = Some E
    | CA.PEnd (CA.EEarly _) => fin = RGone /\ forall it rl rc, In it its -> ~ In (EvProcHeader rl rc) (i_e2 it)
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

  Lemma no_prh_a S e x : pa G S e x -> forall rl rc, ~ In (EvProcHeader rl rc) e.
  Proof.
    intros P rl rc I. destruct P as [S0 F|S0 a F H1 H2|S0 S1 e0 n nb S2 A Rd].
    - cbn [In] in I. intuition discriminate.
    - destruct I as [I|I]; [discriminate I|]. apply in_app_or in I. destruct I as [I|[I|[]]]; [|discriminate I].
      unfold decl_logs in I. repeat (match type of I with context [if ?b then _ else _] => destruct b end); cbn [In] in I; intuition discriminate.
    - apply in_app_or in I. destruct I as [I|[I|[]]]; [|discriminate I]. destruct A as [(_ & -> & _)|(_ & _ & ->)]; cbn [In] in I; intuition discriminate.
  Qed.

  (** IV85, at the program: a call of [ngx_http_process_request_headers]
      ([chain], what its contract gives) is a run of the caller: each
      stored line is given to its handler before the parser runs again; a
      refusal ends the loop; at the empty line, and only there,
      [ngx_http_process_request_header] is called, and
      [ngx_http_process_request] right after it if and only if it returned
      NGX_OK. *)
  Theorem head_steps : forall its S a fin h q ls tr hin, chain G S a its fin -> HRel S h ->
    (forall it, In it its -> cfp (s_cf (i_S it))) -> Answers its (Q.rq_hin q) hin ->
    exists p q' m, Star (CA.St (CA.PHead h) q ls tr) (CA.St p q' (ls ++ m) (tr ++ map CA.CaHand m)) /\
      m = fs_of its /\ Q.rq_hin q' = hin /\ Q.rq_line q' = Q.rq_line q /\ Q.rq_p q' = Q.rq_p q /\ Q.rq_ver q' = Q.rq_ver q /\ HeadEnds its fin p.
  Proof.
    induction its as [|it its IH]; intros S a fin h q ls tr hin Ch R Cf An; cbn [chain] in Ch.
    { subst fin. inversion An; subst. exists (CA.PHead h), q, []. cbn [map]. rewrite !app_nil_r. split; [constructor|]. do 5 (split; [reflexivity|]). exists S. eauto. }
    destruct Ch as (E1 & E2 & Ok & Rest). subst S. pose proof (Cf it (or_introl eq_refl)) as Cf1.
    pose proof (rel_iter G it h R Cf1 Ok) as RI.
    destruct (i_el it) as [E|] eqn:El.
    - (* a stored line *)
      unfold iter_ok in Ok. destruct (i_mid it) as [S2|] eqn:Mid; [|destruct Ok as (_ & _ & _ & Ok); congruence]. destruct Ok as [Pa Pb].
      assert (C2 : exists c2, SC.HStar h c2 /\ SC.h_fs c2 = SC.h_fs h /\ HRel S2 c2 /\ s_cf S2 = s_cf (i_S it)).
      { destruct (i_a it); [exact (rel_pa _ _ _ _ _ R Pa)|]. destruct Pa as (_ & ->). exists h. split; [constructor|]. auto. }
      destruct C2 as (c2 & St2 & F2 & R2 & Cf2). pose proof (star_head h c2 St2 F2 q ls tr) as St. rewrite El in Pb.
      assert (Fs : it_fs it = line_fs S2) by (unfold it_fs; rewrite Mid, El; reflexivity).
      remember (Some E) as oe eqn:Eo. remember (i_r it) as rr eqn:Er0. remember (i_e2 it) as ee eqn:Ee0. destruct Pb as [| | | |S2 k m1 p0 q0 lv E' hev r Dn Hs Hc Hp Hq HE Hev Hh| | |]; try discriminate Eo. injection Eo as ->.
      destruct (store_rel S2 c2 k m1 lv E R2 ltac:(rewrite Cf2; exact Cf1) Dn Hs) as (m1' & D1 & Fm & Ff & Rn).
      inversion An as [|it0 its0 h0 h1 N0 A0|it0 its0 l h0 x h1 N0 L0 H0 G0 A0|it0 l h0 N0 L0 H0 G0]; subst; [congruence| |].
      + (* the handler answered *)
        rewrite Fs in L0. rewrite L0 in Ff.
        pose proof (CA.SStore C V Call Disp PCall KR c2 k m1' l x (Q.rq_srv q) q ls tr D1 Fm Ff H0) as S3.
        assert (Nx : exists S', i_r it = RNext false S' /\ HRel S' (CA.next_line c2 k m1')).
        { destruct (find_val G _ _); try (eexists; split; [exact Hh|exact Rn]).
          destruct Hh as (off & f & _ & [X|(S' & Hst & X)]); [contradiction|]. exists S'. split; [exact X|].
          destruct Hst as (els0' & nx & H' & C' & -> & _). apply (hrel_same _ _ _ Rn); [reflexivity|reflexivity|exact (hr_tl _ _ Rn)|reflexivity]. }
        destruct Nx as (S' & Er & Rn'). rewrite Er in Rest.
        destruct (IH S' false fin (CA.next_line c2 k m1') (Q.with_srv (Q.with_hin q x) (Q.rq_srv q)) (ls ++ [l]) (tr ++ [CA.CaHand l]) hin Rest Rn' (fun it' I => Cf it' (or_intror I)) A0)
          as (p & q' & m & St' & Em & K1 & K2 & K3 & K4 & He).
        exists p, q', (l :: m). split.
        * apply (CA.cstar_trans _ _ _ _ _ _ _ _ _ St). apply (CA.CS1 _ _ _ _ _ _ _ _ _ S3). cbn [map]. rewrite <- !app_assoc in St'. exact St'.
        * split; [unfold fs_of in *; cbn [map concat]; rewrite Fs, L0, Em; reflexivity|]. split; [exact K1|]. split; [exact K2|]. split; [exact K3|]. split; [exact K4|].
          destruct p as [| | | | | | |[]]; try exact He.
          -- destruct He as (A1 & it' & i0 & rl & rc & -> & A2). split; [exact A1|]. exists it', (it :: i0), rl, rc. split; [reflexivity|exact A2].
          -- destruct He as (A1 & it' & i0 & e & -> & A2). split; [exact A1|]. exists it', (it :: i0), e. split; [reflexivity|exact A2].
          -- destruct He as (A1 & it' & i0 & e & -> & A2). split; [exact A1|]. exists it', (it :: i0), e. split; [reflexivity|exact A2].
          -- destruct He as (A1 & A2). split; [exact A1|]. intros it' rl rc [<-|I]; [|exact (A2 it' rl rc I)].
             intros I. rewrite <- Ee0 in I. cbn [app In] in I. intuition discriminate.
      + (* the handler refused *)
        rewrite Fs in L0. rewrite L0 in Ff. rewrite G0 in Rest. destruct Rest as [_ ->].
        pose proof (CA.SRefuse C V Call Disp PCall KR c2 k m1' l q ls tr D1 Fm Ff H0) as S3.
        eexists. exists q, [l]. split; [exact (CA.cstar_trans _ _ _ _ _ _ _ _ _ St (CA.cstar_one _ _ _ _ _ _ _ _ S3))|].
        split; [unfold fs_of; cbn [map concat]; rewrite Fs, L0; reflexivity|]. do 4 (split; [reflexivity|]). split; [reflexivity|]. eexists it, [], _. split; [reflexivity|exact El].
    - (* no line stored *)
      assert (Fs : it_fs it = []) by (unfold it_fs; rewrite El; destruct (i_mid it); reflexivity).
      destruct RI as (c' & St' & F' & H'). rewrite Fs, app_nil_r in F'. pose proof (star_head h c' St' F' q ls tr) as St.
      inversion An as [|it0 its0 h0 h1 N0 A0|it0 its0 l h0 x h1 N0 L0 H0 G0 A0|it0 l h0 N0 L0 H0 G0]; subst; [|congruence|congruence].
      assert (Early : i_r it = RGone -> (forall rl rc, ~ In (EvProcHeader rl rc) (i_e2 it)) -> exists p q' m, Star (CA.St (CA.PHead h) q ls tr) (CA.St p q' (ls ++ m) (tr ++ map CA.CaHand m)) /\
        m = fs_of (it :: its) /\ Q.rq_hin q' = hin /\ Q.rq_line q' = Q.rq_line q /\ Q.rq_p q' = Q.rq_p q /\ Q.rq_ver q' = Q.rq_ver q /\ HeadEnds (it :: its) fin p).
      { intros Er Np. rewrite Er in Rest. destruct Rest as [-> ->]. inversion A0; subst. exists (CA.PEnd (CA.EEarly (SC.h_w c'))), q, []. cbn [map]. rewrite !app_nil_r.
        split; [exact (CA.cstar_trans _ _ _ _ _ _ _ _ _ St (CA.cstar_one _ _ _ _ _ _ _ _ (CA.SEarly _ _ _ _ _ _ (CA.PHead c') q ls tr eq_refl)))|].
        split; [unfold fs_of; cbn [map concat]; rewrite Fs; reflexivity|]. do 4 (split; [reflexivity|]). split; [reflexivity|]. intros it' rl rc [<-|[]]. exact (Np rl rc). }
      destruct (i_r it) as [a' S'|S'|] eqn:Er.
      + destruct (IH S' a' fin c' q ls tr hin Rest H' (fun it' I => Cf it' (or_intror I)) A0) as (p & q' & m & St1 & Em & K1 & K2 & K3 & K4 & He).
        exists p, q', m. split; [exact (CA.cstar_trans _ _ _ _ _ _ _ _ _ St St1)|]. split; [unfold fs_of in *; cbn [map concat]; rewrite Fs; exact Em|].
        split; [exact K1|]. split; [exact K2|]. split; [exact K3|]. split; [exact K4|].
        destruct p as [| | | | | | |[]]; try exact He.
        * destruct He as (A1 & it' & i0 & rl & rc & -> & A2). split; [exact A1|]. exists it', (it :: i0), rl, rc. split; [reflexivity|exact A2].
        * destruct He as (A1 & it' & i0 & e & -> & A2). split; [exact A1|]. exists it', (it :: i0), e. split; [reflexivity|exact A2].
        * destruct He as (A1 & it' & i0 & e & -> & A2). split; [exact A1|]. exists it', (it :: i0), e. split; [reflexivity|exact A2].
        * destruct He as (A1 & A2). split; [exact A1|]. intros it' rl rc [<-|I]; [|exact (A2 it' rl rc I)]. intros I. clear - Ok Er I.
          unfold iter_ok in Ok. destruct (i_mid it) as [S2|]; [|destruct Ok as (_ & _ & X0 & _); rewrite X0 in I; destruct I]. destruct Ok as [_ Pb]. rewrite Er in Pb.
          inversion Pb as [S3 k m1 D Hs X1 X2 X3 X4| | | |S3 k m1 p0 q0 lv E hev r D Hs Hc Hp Hq HE Hev Hh X1 X2 X3 X4| |S3 m1 D X1 X2 X3 X4|].
          -- rewrite <- X2 in I. cbn [In] in I. intuition discriminate.
          -- subst hev. rewrite <- X2 in I. cbn [app In] in I. intuition discriminate.
          -- rewrite <- X2 in I. destruct I.
      + destruct Rest as [-> ->]. inversion A0; subst. exists (CA.PHead c'), q, []. cbn [map]. rewrite !app_nil_r. split; [exact St|].
        split; [unfold fs_of; cbn [map concat]; rewrite Fs; reflexivity|]. do 4 (split; [reflexivity|]). exists S'. auto.
      + unfold iter_ok in Ok. unfold Ends in H'. destruct (i_mid it) as [S2|]; [|destruct Ok as (_ & _ & E2 & _); apply Early; [reflexivity|]; intros rl rc; rewrite E2; intros []].
        destruct Ok as [_ Pb]. rewrite Er, El in Pb.
        assert (EA : its = [] /\ fin = RGone) by exact Rest. destruct EA as [-> ->]. inversion A0; subst.
        destruct H' as [k m1 m1' D1 D2 _ _|m1 m1' D1 D2 _|k m1 D1].
        * pose proof (CA.SEmpty C V Call Disp PCall KR c' k m1' q ls tr D2) as S3.
          exists (CA.PPrh c' k), q, []. cbn [map]. rewrite !app_nil_r. split; [exact (CA.cstar_trans _ _ _ _ _ _ _ _ _ St (CA.cstar_one _ _ _ _ _ _ _ _ S3))|].
          split; [unfold fs_of; cbn [map concat]; rewrite Fs; reflexivity|]. do 4 (split; [reflexivity|]). split; [reflexivity|].
          inversion Pb as [| | | | |S3' k' m2 rc D Y1 Y2 Y3 Y4| |]; try congruence. eexists it, [], _, rc. split; [reflexivity|]. split; [exact El|]. symmetry. exact Y2.
        * pose proof (CA.SInval C V Call Disp PCall KR c' m1' q ls tr D2) as S3.
          eexists. exists q, []. cbn [map]. rewrite !app_nil_r. split; [exact (CA.cstar_trans _ _ _ _ _ _ _ _ _ St (CA.cstar_one _ _ _ _ _ _ _ _ S3))|].
          split; [unfold fs_of; cbn [map concat]; rewrite Fs; reflexivity|]. do 4 (split; [reflexivity|]). split; [reflexivity|].
          inversion Pb as [| | | | | | |S3' m2 a0 d0 D Z1 Z2 Y1 Y2 Y3 Y4]; try congruence. eexists it, [], _. split; [reflexivity|]. symmetry. exact Y2.
        * apply Early; [reflexivity|]. intros rl rc I. inversion Pb as [|S3 k0 m2 D Hs Hc X1 X2 X3 X4|S3 k0 m2 D Hs Hc X1 X2 X3 X4|S3 k0 m2 p0 D Hs Hc Hp X1 X2 X3 X4| |S3 k0 m2 rc0 D X1 X2 X3 X4| |S3 m2 a0 d0 D Z1 Z2 X1 X2 X3 X4]; try congruence;
            rewrite <- X2 in I; cbn [In] in I; intuition discriminate.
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
End Whole.
