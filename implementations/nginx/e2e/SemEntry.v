(** * IV253-IV257 on the program: from a place in the buffer to the empty line

    [SemCaller.line_steps] is about a request at the start of the buffer.  A
    later request on a connection begins behind the octets of the ones
    before it.  Here the contracts of the two loops are followed from there.

    - [line_to_state_from] (IV255): [StateLine.line_to_state_at] for a line
      that begins anywhere in the buffer;
    - [line_exit_at] (IV253-IV255): a run of the contract of
      [ngx_http_process_request_line] from [line_inv] at any [p0] that hands
      the request to the header loop is a run of the caller from
      [SpecJoin.start_cfg] at [p0]; the memory holds the caller's request
      ([StateLine.HeldLine]), and the buffer is the caller's ([BufRep]).
      implementations/lifecycle/NgxExit.start_in_at: that start is
      [NgxEntry.start_in], so [NgxEntry.entry_refines] is about this run;
    - [SameReq], [buf_hrel] (IV251): the two contracts name the request by
      two copies of its struct.  Where the copies agree on the buffer and the
      parser is at the start of a line, the premise [HRel] of the header
      loop follows; it was assumed in [SemCaller.contracts_refine];
    - [head_exit] (IV257): the header loop's contract at the empty line: the
      buffer in memory, with the NULs that nginx stored, and its [pos] are
      where the caller stands ([SpecJoin.ExitRep]).  That is what
      implementations/lifecycle/NgxExit.v asks of the entry of the body;
    - [entry_to_exit]: the three together; [entry_to_close]: and the call of
      [ngx_http_process_request_header] behind them (IV-F76).

    No candidate is loaded.  This file is not in the baseline of the
    implementation semantics 1.0 (iv-baseline.tsv): it adds to it and
    changes none of its files. *)

Require Import VST.floyd.proofauto.
From Stdlib Require Import List.
From NginxFV Require SpecHeader SpecHostCheck SpecRequestLine SpecLineCaller SpecProcessLineMove SpecJoin.
From NginxFV.RL Require VerifLib Verif_process_line_defs Verif_process_line_proj.
From NginxFV.Hdr Require PrhModel PrhProj.
From FvNgxBridge Require IVNgxReqState IVNgxCaller IVNgxCallerRun.
From FvNgxBridge Require IVNgxSemCall IVNgxSemRun.
From FvNgxE2E Require SemHost StateLine SemCaller.
Import ListNotations.
Import FvNgxE2E.SemCaller.

Module SJ := NginxFV.SpecJoin.
Local Notation ub := (map Byte.unsigned).

(** ** The request line *)

Section Line.
  Import NginxFV.RL.Verif_process_line_defs.
  Import NginxFV.RL.Verif_process_line_proj.

  (** [S1]: the state at the parser's call that ended the line, on a buffer
      whose bytes are [s], in state [m0]; [R]: what it returned, with the
      host, if the line has one, inside the buffer.  Where in the buffer the
      request begins is not asked (IV255): the line may stand behind the
      octets of the requests before it.  After NGX_OK the function goes on
      to [EvHeaders X], with [server.len] a number. *)
  Theorem line_to_state_from F gv S1 s m0 o R ver E fin X q0 :
    res_of s (q_pos (x_q S1)) m0 = R -> FvNgxE2E.SemHost.in_line (RL.r_st R) (Zlength s) -> parse_pre S1 s m0 o -> Zlength s < Int64.max_unsigned ->
    (exists n, fst (l_srv (x_L X)) = Vlong (Int64.repr n)) ->
    RL.r_version R = Some ver ->
    PL.Ok F gv (parse_upd S1 s m0 o) (RL.r_st R) ver E fin -> In (EvHeaders X) E ->
    exists n, let q1 := Q.with_line q0 (ub s) (RL.r_st R) ver in
      1000 <= ver /\ HK.HostP FvNgxE2E.SemHost.CheckC (ub s) (RL.r_st R) true /\ SL.HeldLine X (Q.with_srv q1 n).
  Proof.
    intros Er Il0 Pre Ls Sv Vr Ok I. destruct Pre as (_ & Zl & _ & _ & _ & Cts & _).
    set (m := RL.r_st R) in *. set (Su := parse_upd S1 s m0 o) in *.
    assert (Eu : x_P Su = pf_rep o (x_st S1) (opt_l (RL.r_state R) (Vlong (Int64.repr (RL.sst_code (RL.s_q m0))))) (Vlong (Int64.repr ver)) m).
    { unfold Su, parse_upd, res_of. unfold res_of in Er. rewrite Er, Vr. reflexivity. }
    assert (Ec : sublist 0 (Zlength s) (q_cts (x_q Su)) = map Vubyte s).
    { unfold Su, parse_upd. cbn [x_q q_cts]. rewrite <- Zl.
      assert (Lc : Zlength s <= Zlength (q_cts (x_q S1))).
      { pose proof (f_equal (@Zlength _) Cts) as Q1. rewrite Zlength_map in Q1. pose proof (Zlength_nonneg s).
        destruct (Z_le_gt_dec (Zlength s) (Zlength (q_cts (x_q S1)))) as [|G]; [assumption|].
        rewrite sublist_same_gen in Q1 by lia. lia. }
      rewrite sublist_app1 by (rewrite ?Zlength_sublist by (pose proof (Zlength_nonneg s); lia); pose proof (Zlength_nonneg s); lia).
      rewrite sublist_same by (rewrite ?Zlength_sublist by (pose proof (Zlength_nonneg s); lia); lia). exact Cts. }
    inversion Ok as [rc Nz|qu pl ux ars E' fin' Hs]; subst; [cbn [In] in I; intuition discriminate|].
    destruct I as [I|I]; [discriminate I|].
    set (S0 := schema_set (with_uri (line_set Su m) qu pl ux ars) m) in *.
    assert (K0 : p_method (x_P S0) = p_method (x_P Su) /\ p_ver (x_P S0) = p_ver (x_P Su) /\ p_ss (x_P S0) = p_ss (x_P Su) /\ p_hs (x_P S0) = p_hs (x_P Su) /\
      p_he (x_P S0) = p_he (x_P Su) /\ p_us (x_P S0) = p_us (x_P Su) /\ p_ue (x_P S0) = p_ue (x_P Su) /\ q_cts (x_q S0) = q_cts (x_q Su) /\ x_st S0 = x_st S1 /\
      l_srv (x_L S0) = l_srv (x_L S1)).
    { unfold S0, schema_set. destruct (RL.s_se m); repeat split. }
    destruct K0 as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10).
    destruct Sv as [n G4]. destruct (SL.host_headers_keeps _ _ _ _ _ _ _ _ Hs I) as (W & G1 & G2 & G3 & _).
    assert (Il : FvNgxE2E.SemHost.in_line m (Zlength s)) by exact Il0.
    assert (Hl : FvNgxE2E.SemHost.HostLine (ub s) m true).
    { exists F, gv, S0, ver, E', fin, s. split; [reflexivity|]. split; [exact Ls|]. split; [rewrite K8; exact Ec|]. split; [exact Il|]. split; [exact Hs|].
      left. split; [reflexivity|]. exists X. left. exact I. }
    set (q1 := Q.with_line q0 (ub s) m ver).
    exists n. split; [exact W|]. split; [exact (FvNgxE2E.SemHost.host_line _ _ _ Hl)|].
    split; cbn [Q.with_srv q1 Q.with_line Q.rq_line Q.rq_p Q.rq_ver Q.rq_srv Q.rq_method].
    - exists s. split; [reflexivity|]. rewrite G2, K8. exact Ec.
    - rewrite G1, K1, Eu. reflexivity.
    - rewrite G1, K2, Eu. reflexivity.
    - rewrite G1, G3, K3, K4, K5, K6, K7, K9, Eu. cbn [In pf_rep p_ss p_hs p_he p_us p_ue].
      intros p v Hi z ->. repeat (destruct Hi as [Hi|Hi]; [injection Hi as Hp <-; rewrite Hp; reflexivity|]). destruct Hi.
    - exact G4.
  Qed.

  (** The buffer of the request [X] is the caller's, at the caller's
      position. *)
  Definition BufRep (X : xs) (h : CA.HSC.hcfg) : Prop :=
    q_pos (x_q X) = CA.HSC.h_pos h /\ exists b, CA.HSC.hbuf h = ub b /\ q_last (x_q X) = Zlength b /\ sublist 0 (Zlength b) (q_cts (x_q X)) = map Vubyte b.

  Variables (t : Z) (rm ra : val) (F : fx) (gv : globals).
  Variable C : Q.conf.
  Variable Call : CA.S.CallR.
  Variable Disp : CA.S.DispR.
  Variable PCall : CA.P.prh_in -> CA.P.prh_out -> Prop.
  Variable KR : CA.K.ka_in -> Z -> Prop.
  Local Notation Star := (CA.CStar C HO.CheckC Call Disp PCall KR).

  Theorem line_exit_at S0 s0 p0 o E fin q0 X :
    line_inv S0 s0 p0 RL.PNull RL.fresh o -> q_pos (x_q S0) = p0 -> Run t rm ra F gv S0 RL.fresh E fin -> In (EvHeaders X) E ->
    exists c k ver n, SJ.LineFrom (ub s0) p0 c /\ 0 <= k <= CA.HSC.blen (CL.cbuf c) /\ 1000 <= ver /\
      let q := Q.with_srv (Q.with_line q0 (CL.cbuf c) (RL.r_st (CA.line_call c)) ver) n in
      Star (CA.St (CA.PLine (SJ.start_cfg (ub s0) p0)) q0 [] []) (CA.St (CA.PHead (CA.head_of c k)) q [] [CA.CaHost true]) /\
      SL.HeldLine X q /\ BufRep X (CA.head_of c k).
  Proof.
    intros LI P0 HR IX.
    assert (Sv : exists n, fst (l_srv (x_L S0)) = Vlong (Int64.repr n)).
    { destruct LI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & sl & sd & ->). exists sl. reflexivity. }
    assert (B0 : 0 <= p0 <= SpecProcessLine.blen (ub s0)).
    { destruct LI as (_ & _ & _ & _ & (B1 & B2 & _) & _). rewrite P0 in B1, B2. split; [lia|exact B2]. }
    pose proof (line_inv_rep S0 s0 p0 RL.PNull RL.fresh o (ub s0) 0 LI ltac:(unfold SpecProcessLine.blen; lia) eq_refl) as Rp. rewrite P0 in Rp.
    destruct (run_line t rm ra F gv _ _ _ _ HR _ (ex_intro _ s0 Rp) eq_refl) as (c & L & Y).
    destruct Y as [(S' & _ & _ & N)|[(S1 & s & o1 & Ep & E2 & R1 & PP & KL & -> & Np & Rc & HOk)|[(_ & _ & _ & N & _)|(_ & N & _)]]]; try (destruct (N X IX)).
    assert (I : In (EvHeaders X) E2) by (apply in_app_or in IX as [IX|IX]; [destruct (Np X IX)|exact IX]).
    destruct (CR.line_cases c) as [Rb|[(_ & k & ver & Ps & Vr)|[_ Rb]]]; [change CA.RL.r_rc with RL.r_rc in Rb; rewrite Rc in Rb; discriminate Rb| |contradiction].
    change CA.RL.r_pos with RL.r_pos in Ps. change CA.RL.r_version with RL.r_version in Vr. rewrite Vr in HOk.
    assert (Ln : SJ.LineFrom (ub s0) p0 c) by (split; [exact B0|exact L]).
    assert (Na : RL.r_rc (CA.line_call c) <> RL.NGX_AGAIN) by (rewrite Rc; discriminate).
    pose proof (SJ.line_from_host _ _ _ Ln Na Rc) as Hh. cbv zeta in Hh. pose proof (SJ.line_from_end _ _ _ Ln Na _ Ps) as Kb.
    pose proof R1 as (Hcp & Hpl & Hcap & _ & _ & Hb & Hsl & Hsub).
    assert (Ls : Zlength s < Int64.max_unsigned) by rep_lia.
    pose proof (res_eq _ _ _ _ R1 eq_refl) as Er. change (res_of s (q_pos (x_q S1)) (CL.c_m c) = CA.line_call c) in Er.
    assert (Il : HO.in_line (RL.r_st (CA.line_call c)) (Zlength s)).
    { rewrite Hb in Hh. rewrite HO.blen_ub in Hh. exact Hh. }
    assert (SvX : exists n, fst (l_srv (x_L X)) = Vlong (Int64.repr n)).
    { apply (SL.ok_srv _ _ _ _ _ _ _ _ HOk I). change (exists n, fst (l_srv (x_L S1)) = Vlong (Int64.repr n)). rewrite KL. exact Sv. }
    destruct (line_to_state_from F gv S1 s (CL.c_m c) o1 _ ver _ _ X q0 Er Il PP Ls SvX Vr HOk I) as (n & W & Hc & Hd). cbv zeta in Hd.
    exists c, k, ver, n. split; [exact Ln|]. split; [exact Kb|]. split; [exact W|]. cbv zeta. rewrite <- (Hb : CL.cbuf c = ub s) in Hc, Hd.
    split.
    { apply (CA.cstar_trans _ _ _ _ _ _ _ _ _ (star_line C Call Disp PCall KR _ _ q0 [] [] L)).
      apply (CA.CS1 _ _ _ _ _ _ _ _ _ (CA.SLineOk _ _ _ _ _ _ c k ver q0 [] [] Rc Ps Vr)).
      apply CA.cstar_one. eapply CA.SHostOk; [exact Hc|exact W]. }
    split; [exact Hd|].
    inversion HOk as [rc Nz|qu pl ux ars E' fin' Hs]; subst; [cbn [In] in I; intuition discriminate|]. destruct I as [I|I]; [discriminate I|].
    destruct (SL.host_headers_keeps _ _ _ _ _ _ _ _ Hs I) as (_ & _ & G2 & _). destruct (host_hdr _ _ _ _ _ _ _ _ Hs I) as (_ & Q1 & Q2 & _).
    set (Sh := schema_set (with_uri (line_set (parse_upd S1 s (CL.c_m c) o1) (RL.r_st (CA.line_call c))) qu pl ux ars) (RL.r_st (CA.line_call c))) in *.
    assert (Kq : q_pos (x_q Sh) = RL.pos_after (q_pos (x_q S1)) (res_of s (q_pos (x_q S1)) (CL.c_m c)) /\ q_last (x_q Sh) = q_last (x_q S1))
      by (unfold Sh, schema_set; destruct (RL.s_se _); split; reflexivity).
    destruct Kq as [K1 K2]. split; [rewrite Q1, K1, Er; unfold RL.pos_after; rewrite Ps; reflexivity|].
    exists s. split; [exact Hb|]. split; [rewrite Q2, K2; symmetry; exact Hsl|]. rewrite G2.
    replace (q_cts (x_q Sh)) with (q_cts (x_q (parse_upd S1 s (CL.c_m c) o1))) by (unfold Sh, schema_set; destruct (RL.s_se _); reflexivity).
    rewrite parse_upd_q. cbn [q_cts]. pose proof (LP.ubyte_len _ _ Hsub) as Lc.
    rewrite sublist0_app1 by (rewrite Zlength_sublist by rep_lia; rep_lia). rewrite sublist_sublist00 by rep_lia. exact Hsub.
  Qed.
End Line.

(** ** From one copy of the request's struct to the other *)

Import NginxFV.SpecHeader.
Import NginxFV.Hdr.PrhModel.
Import NginxFV.Hdr.PrhProj.

(** The buffer of [X], which the first contract hands over, and that of [S],
    on which the header loop's contract starts: the same bytes, [pos] and
    room; and [r->state] is 0
    ([Verif_process_line_hand.run_headers_state] has it of [X]). *)
Record SameReq (X : PL.xs) (S : rs) : Prop := mkSame {
  sm_pos : b_pos (s_buf S) = PL.q_pos (PL.x_q X);
  sm_last : Zlength (b_bs (s_buf S)) = PL.q_last (PL.x_q X);
  sm_bytes : map Vubyte (b_bs (s_buf S)) = sublist 0 (PL.q_last (PL.x_q X)) (PL.q_cts (PL.x_q X));
  sm_room : Zlength (b_tl (s_buf S)) = b_cap (s_buf S) - b_last (s_buf S);
  sm_state : st (s_m S) = SStart }.

Lemma vubyte_inj a b : map Vubyte a = map Vubyte b -> a = b.
Proof.
  revert b. induction a as [|x a IH]; intros [|y b] H; try discriminate H; [reflexivity|]. cbn [map] in H.
  f_equal; [|exact (IH _ (f_equal (@tl val) H))].
  pose proof (f_equal (fun l => match l with Vint i :: _ => Int.unsigned i | _ => 0 end) H) as Hx. unfold Vubyte in Hx. cbv beta iota in Hx.
  rewrite !Int.unsigned_repr in Hx by rep_lia. rewrite <- (Byte.repr_unsigned x), Hx. apply Byte.repr_unsigned.
Qed.

Theorem buf_hrel X S c k : SameReq X S -> BufRep X (CA.head_of c k) -> 0 <= CL.c_d c <= SC.blen (CL.c_w c) -> 0 <= k <= SC.blen (CL.cbuf c) -> HRel S (CA.head_of c k).
Proof.
  intros [Sp Sl Sb Sr Ss] (Bp & b & Eb & El & Ec) D K. change (CL.cbuf c = ub b) in Eb. rewrite El, Ec in Sb. apply vubyte_inj in Sb.
  constructor; unfold CA.head_of; cbn [SC.h_w SC.h_d SC.h_p0 SC.h_pos SC.h_m]; change (SC.hbuf _) with (CL.cbuf c).
  - exact D.
  - rewrite Sb, Eb. unfold SC.blen. rewrite length_map, Zlength_correct. reflexivity.
  - rewrite Sb, Eb. reflexivity.
  - rewrite Sp. exact Bp.
  - exact Sr.
  - split; [lia|exact (proj2 K)].
  - rewrite (SC.obs_start (s_m S)) by exact Ss. symmetry. apply SC.obs_start. reflexivity.
  - exact Logic.I.
  - left. split; reflexivity.
Qed.

(** ** The empty line *)

Section Head.
  Variable G : gl.
  Variable C : Q.conf.
  Variable V : list Z -> bool -> Prop.
  Variable Call : CA.S.CallR.
  Variable Disp : CA.S.DispR.
  Variable PCall : CA.P.prh_in -> CA.P.prh_out -> Prop.
  Variable KR : CA.K.ka_in -> Z -> Prop.
  Local Notation Star := (CA.CStar C V Call Disp PCall KR).

  (** The buffer in memory at the call of [ngx_http_process_request_header]:
      the parser, on [S2], returned at [k]. *)
  Definition exit_bytes (S2 : rs) (k : Z) (m1 : pm) : list Z := ub (b_bs (s_buf (parsedH S2 k m1))).
  Definition exit_pos (S2 : rs) (k : Z) (m1 : pm) : nat := Z.to_nat (b_pos (s_buf (parsedH S2 k m1))).

  Lemma exit_rep S2 h k m1 m2 : HRel S2 h -> CA.head_call h = OHDone k m2 -> SJ.ExitRep h k (exit_bytes S2 k m1) (exit_pos S2 k m1).
  Proof.
    intros R E. destruct R as [D Ln By Ps _ P0 _ T Li].
    assert (I : CR.HI h) by (split; [exact D|]; split; [exact (proj1 P0)|]; split; [exact (proj2 P0)|]; split; [exact T|exact Li]).
    pose proof (CR.head_call_run h I) as Rn. rewrite E in Rn. unfold exit_bytes, exit_pos.
    change (b_bs (s_buf (parsedH S2 k m1))) with (b_bs (s_buf S2)). change (b_pos (s_buf (parsedH S2 k m1))) with (k + 1).
    constructor.
    - exact D.
    - unfold SC.blen in Ln. rewrite length_map. rewrite Zlength_correct in Ln. lia.
    - rewrite Z2Nat.id; lia.
    - lia.
    - exact By.
  Qed.

  Lemma chain_last it fin : forall its0 S a, chain G S a (its0 ++ [it]) fin -> exists a1 S1, chain G S a its0 (RNext a1 S1) /\ chain G S1 a1 [it] fin.
  Proof.
    induction its0 as [|x its0 IH]; intros S a Ch; [exists a, S; split; [reflexivity|exact Ch]|].
    cbn [app chain] in Ch. destruct Ch as (E1 & E2 & Ok & Rest). destruct (i_r x) as [a' S'|S'|] eqn:Er.
    - destruct (IH _ _ Rest) as (a1 & S1 & C1 & C2). exists a1, S1. split; [|exact C2]. cbn [chain]. rewrite Er. auto.
    - destruct Rest as [X _]. destruct its0; discriminate X.
    - destruct Rest as [X _]. destruct its0; discriminate X.
  Qed.
  Lemma handled_snoc it : forall its0 h h', Handled G Call Disp (its0 ++ [it]) h h' -> i_el it = None -> Handled G Call Disp its0 h h'.
  Proof.
    induction its0 as [|x its0 IH]; intros h h' H N; cbn [app] in H.
    - inversion H as [|it0 its1 h0 h1 N0 A0|it0 its1 E h0 o h1 N0 H0 L0 A0 A1]; subst; [|congruence]. inversion A0; subst. constructor.
    - inversion H as [|it0 its1 h0 h1 N0 A0|it0 its1 E h0 o h1 N0 H0 L0 A0 A1]; subst; [constructor; [exact N0|exact (IH _ _ A0 N)]|].
      eapply HdCall; [exact N0|exact H0|exact L0| |exact A1]. intros x0 E0. exact (IH _ _ (A0 x0 E0) N).
  Qed.

  Theorem head_exit its0 it S a fin h q ls tr hin S2 k m1 : chain G S a (its0 ++ [it]) fin -> HRel S h ->
    (forall i, In i (its0 ++ [it]) -> cfp (s_cf (i_S i))) -> Handled G Call Disp (its0 ++ [it]) (Q.rq_hin q) hin ->
    i_mid it = Some S2 -> parse_of S2 = OHDone k m1 ->
    exists h' q' m, Star (CA.St (CA.PHead h) q ls tr) (CA.St (CA.PPrh h' k) q' (ls ++ m) (tr ++ map CA.CaHand m)) /\
      m = fs_of its0 /\ Q.rq_hin q' = hin /\ Q.rq_line q' = Q.rq_line q /\ Q.rq_p q' = Q.rq_p q /\ Q.rq_ver q' = Q.rq_ver q /\
      SJ.ExitRep h' k (exit_bytes S2 k m1) (exit_pos S2 k m1).
  Proof.
    intros Ch R Cf Hd Mid Dn. destruct (chain_last _ _ _ _ _ Ch) as (a1 & S1 & C1 & C2). cbn [chain] in C2. destruct C2 as (E1 & E2 & Ok & Rest).
    assert (Nr : i_el it = None /\ i_r it = RGone).
    { pose proof Ok as Ok1. unfold iter_ok in Ok1. rewrite Mid in Ok1. destruct Ok1 as [_ Pb]. remember (i_el it) as e. remember (i_r it) as r. destruct Pb; try congruence. auto. }
    destruct Nr as [Ne Er].
    destruct (head_steps G C V Call Disp PCall KR its0 S a (RNext a1 S1) h q ls tr hin C1 R (fun i I => Cf i (in_or_app _ _ _ (or_introl I))) (handled_snoc _ _ _ _ Hd Ne))
      as (p & q' & m & St & Em & K1 & K2 & K3 & K4 & He).
    unfold HeadEnds in He. destruct p as [| |h1| | | | |e]; try contradiction; [|destruct He as [X _]; discriminate X|destruct e; try contradiction; destruct He as [X _]; discriminate X].
    destruct He as (S' & [X|[a' X]] & R1); [discriminate X|]. injection X as <- <-. subst S1.
    assert (Cfi : cfp (s_cf (i_S it))) by (apply Cf, in_or_app; right; left; reflexivity).
    destruct (rel_iter G it h1 R1 Cfi Ok) as (h' & St' & F' & H'). rewrite Er in H'. unfold Ends in H'. rewrite Mid in H'.
    assert (Fs : it_fs it = []) by (unfold it_fs; rewrite Ne, Mid; reflexivity). rewrite Fs, app_nil_r in F'.
    destruct H' as [k' m2 m1' D1 D2 _ R2|m2 m1' D1|k' m2 D1]; try congruence. rewrite Dn in D1. injection D1 as <- <-.
    exists h', q', m. split; [|repeat (split; [assumption|]); exact (exit_rep _ _ _ _ _ R2 D2)].
    apply (CA.cstar_trans _ _ _ _ _ _ _ _ _ St). apply (CA.cstar_trans _ _ _ _ _ _ _ _ _ (star_head C V Call Disp PCall KR h1 h' St' F' _ _ _)).
    apply CA.cstar_one. exact (CA.SEmpty _ _ _ _ _ _ h' k m1' _ _ _ D2).
  Qed.
End Head.

(** ** From [p0] in the buffer to the empty line *)

Section Both.
  Variables (t : Z) (rm ra : val) (F : PL.fx) (gv : globals) (G : gl).
  Variable C : Q.conf.
  Variable Call : CA.S.CallR.
  Variable Disp : CA.S.DispR.
  Variable PCall : CA.P.prh_in -> CA.P.prh_out -> Prop.
  Variable KR : CA.K.ka_in -> Z -> Prop.
  Local Notation Star := (CA.CStar C HO.CheckC Call Disp PCall KR).

  Theorem entry_to_exit S0 s0 p0 o E fin q0 X S its0 it fin' hin S2 k m1 :
    PL.line_inv S0 s0 p0 RL.PNull RL.fresh o -> PL.q_pos (PL.x_q S0) = p0 -> Q.Fresh q0 -> PL.Run t rm ra F gv S0 RL.fresh E fin -> In (PL.EvHeaders X) E ->
    SameReq X S -> chain G S true (its0 ++ [it]) fin' -> (forall i, In i (its0 ++ [it]) -> cfp (s_cf (i_S i))) -> Handled G Call Disp (its0 ++ [it]) CA.S.hst0 hin ->
    i_mid it = Some S2 -> parse_of S2 = OHDone k m1 ->
    exists h q n, Star (CA.St (CA.PLine (SJ.start_cfg (ub s0) p0)) q0 [] []) (CA.St (CA.PPrh h k) q (fs_of its0) (CA.CaHost true :: map CA.CaHand (fs_of its0))) /\
      Q.rq_hin q = hin /\ SL.HeldLine X (Q.with_srv q n) /\ SJ.ExitRep h k (exit_bytes S2 k m1) (exit_pos S2 k m1).
  Proof.
    intros LI P0 Fr HR IX Sm Ch Cf Hd Mid Dn.
    destruct (line_exit_at t rm ra F gv C Call Disp PCall KR S0 s0 p0 o E fin q0 X LI P0 HR IX) as (c & k0 & ver & n & Ln & Kb & W & St & Hl & Br). cbv zeta in St, Hl.
    destruct Ln as [B0 L]. pose proof (proj1 (CL.inv_star p0 _ _ (CL.inv_init p0 (ub s0) B0) L)) as D.
    pose proof (buf_hrel X S c k0 Sm Br D Kb) as R.
    set (q1 := Q.with_srv (Q.with_line q0 (CL.cbuf c) (RL.r_st (CA.line_call c)) ver) n) in *.
    assert (Eh : Q.rq_hin q1 = CA.S.hst0) by exact (Q.fr_hin _ Fr). rewrite <- Eh in Hd.
    destruct (head_exit G C HO.CheckC Call Disp PCall KR its0 it S true fin' _ q1 [] [CA.CaHost true] hin S2 k m1 Ch R Cf Hd Mid Dn) as (h & q' & m & St' & -> & K1 & K2 & K3 & K4 & X1).
    exists h, q', n. split; [exact (CA.cstar_trans _ _ _ _ _ _ _ _ _ St St')|]. split; [exact K1|]. split; [|exact X1].
    destruct Hl as [H1 H2 H3 H4 H5]. unfold q1 in K2, K3, K4.
    constructor; cbn [Q.with_srv Q.with_line Q.rq_line Q.rq_p Q.rq_ver Q.rq_srv Q.rq_method] in *; unfold Q.rq_method in *; cbn [Q.with_srv Q.with_line Q.rq_line Q.rq_p Q.rq_ver Q.rq_srv] in *; rewrite ?K2, ?K3, ?K4; assumption.
  Qed.

  (** IV-F76: and over the call of [ngx_http_process_request_header], when
      it answers NGX_OK on a record [i] of the request.  Nothing here says
      that the call leaves the buffer in memory: [ExitRep] is still about
      the bytes before it. *)
  Theorem entry_to_close S0 s0 p0 o E fin q0 X S its0 it fin' hin S2 k m1 :
    PL.line_inv S0 s0 p0 RL.PNull RL.fresh o -> PL.q_pos (PL.x_q S0) = p0 -> Q.Fresh q0 -> PL.Run t rm ra F gv S0 RL.fresh E fin -> In (PL.EvHeaders X) E ->
    SameReq X S -> chain G S true (its0 ++ [it]) fin' -> (forall i, In i (its0 ++ [it]) -> cfp (s_cf (i_S i))) -> Handled G Call Disp (its0 ++ [it]) CA.S.hst0 hin ->
    i_mid it = Some S2 -> parse_of S2 = OHDone k m1 ->
    exists h q, SJ.ExitRep h k (exit_bytes S2 k m1) (exit_pos S2 k m1) /\ Q.rq_hin q = hin /\
      forall i a, Q.Rec q i -> Q.Env C i -> PCall i a -> CA.P.out_ret a = CA.P.NGX_OK ->
        Star (CA.St (CA.PLine (SJ.start_cfg (ub s0) p0)) q0 [] [])
          (CA.St (CA.PClose h k) (Q.with_prh q a) (fs_of its0) ((CA.CaHost true :: map CA.CaHand (fs_of its0)) ++ [CA.CaPrh])).
  Proof.
    intros LI P0 Fr HR IX Sm Ch Cf Hd Mid Dn.
    destruct (entry_to_exit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LI P0 Fr HR IX Sm Ch Cf Hd Mid Dn) as (h & q & n & St & K1 & _ & X1).
    exists h, q. split; [exact X1|]. split; [exact K1|]. intros i a R1 R2 R3 R4.
    apply (CA.cstar_trans _ _ _ _ _ _ _ _ _ St). apply CA.cstar_one. exact (CA.SPrhOk _ _ _ _ _ _ h k q i a _ _ R1 R2 R3 R4).
  Qed.
End Both.
