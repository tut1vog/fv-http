(** * IV63: from the request line to the header reader, on one request

    The contract of [ngx_http_process_request_line]
    ([Verif_process_line_defs.Run]) names the whole request that it hands
    to the header reader ([EvHeaders X]).  [SemHost] reads the Host
    check's answer off its events; [SemTarget] reads the target off the
    parser's contract.  Here the two and the handover are about one
    request: [line_to_state]: if the function goes on to the header
    reader, the request it hands over holds the line's bytes, the method,
    the version and the pointers of [parse] on that line, and the Host
    check accepted on those pointers and bytes.  In the stages of
    [IVNgxReqState]: there are states [q1], [q2] with [LineStep] and
    [HostStep], and the memory holds [q2] ([HeldLine]).

    [line_to_state] is for a line that one call of the parser reads from
    the buffer's start, [line_to_state_at] for a line that any call ended;
    [SemCaller.line_steps] has it for every run of the function's
    contract, after any reads and moves. *)

Require Import VST.floyd.proofauto.
From Stdlib Require Import List.
From NginxFV Require SpecHostCheck SpecRequestLine.
From NginxFV.RL Require VerifLib Verif_process_line_defs.
From FvNgxBridge Require IVNgxReqState.
From FvNgxE2E Require SemHost.
Import ListNotations.

Module Q := FvNgxBridge.IVNgxReqState.
Module HK := NginxFV.SpecHostCheck.
Module RL := NginxFV.SpecRequestLine.
Module PL := NginxFV.RL.Verif_process_line_defs.

Local Notation ub := (map Byte.unsigned).

Section Line.
  Import NginxFV.RL.Verif_process_line_defs.

  (** The request [X], as the header reader gets it, holds [q]: the line's
      bytes in the buffer, the parser's fields and [http_version] in [*r],
      [headers_in.server.len]. *)
  Record HeldLine (X : xs) (q : Q.req) : Prop := mkHeld {
    hl_bytes : exists s, Q.rq_line q = ub s /\ sublist 0 (Zlength s) (q_cts (x_q X)) = map Vubyte s;
    hl_method : p_method (x_P X) = Vlong (Int64.repr (Q.rq_method q));
    hl_version : p_ver (x_P X) = Vlong (Int64.repr (Q.rq_ver q));
    hl_ptrs : forall p v, In (p, v) [(RL.s_ss (Q.rq_p q), p_ss (x_P X)); (RL.s_hs (Q.rq_p q), p_hs (x_P X)); (RL.s_he (Q.rq_p q), p_he (x_P X));
      (RL.s_us (Q.rq_p q), p_us (x_P X)); (RL.s_ue (Q.rq_p q), p_ue (x_P X))] -> forall z, p = RL.PAt z -> v = offset_val z (x_st X);
    hl_server : fst (l_srv (x_L X)) = Vlong (Int64.repr (Q.rq_srv q)) }.

  Lemma next_headers_keeps F gv S0 ver E fin X : Next F gv S0 ver E fin -> In (EvHeaders X) E ->
    1000 <= ver /\ x_P X = x_P S0 /\ q_cts (x_q X) = q_cts (x_q S0) /\ x_st X = x_st S0 /\ l_srv (x_L X) = l_srv (x_L S0).
  Proof.
    intros N I. destruct N; cbn [In] in I; repeat (destruct I as [I|I]; [try discriminate I|]); try contradiction.
    apply (f_equal (fun e => match e with EvHeaders Y => Y | _ => S0 end)) in I. cbv beta iota in I. subst X. repeat split; assumption.
  Qed.

  Lemma host_len m n d q : exists z, fst (vh_host m n d 0 q) = Vlong (Int64.repr z).
  Proof. unfold vh_host. destruct m as [[[h p] u]|]; [destruct (does_alloc 0 u); [destruct (eq_dec q nullval)|]|]; eexists; reflexivity. Qed.

  (** Whatever the Host check does, the request it hands on is the one it
      got, with [server] and [port] set or not. *)
  Lemma host_headers_keeps F gv S0 m ver E fin X : PL.Host F gv S0 m ver E fin -> In (EvHeaders X) E ->
    1000 <= ver /\ x_P X = x_P S0 /\ q_cts (x_q X) = q_cts (x_q S0) /\ x_st X = x_st S0 /\
    ((exists n, fst (l_srv (x_L S0)) = Vlong (Int64.repr n)) -> exists n, fst (l_srv (x_L X)) = Vlong (Int64.repr n)).
  Proof.
    intros H I. destruct H as [E fin He HN|hs he sh q H1 H2 H3 H4|hs he sh q H1 H2 H3 H4|hs he sh q H1 H2 H3 H4|hs he sh q rcv E fin H1 H2 H3 H4 H5 HN].
    - destruct (next_headers_keeps _ _ _ _ _ _ _ HN I) as (A & B & C & D & L). repeat split; try assumption. intros [n0 N0]. exists n0. congruence.
    - exfalso. unfold logif in I. destruct (7 <=? _); cbn [app In] in I; repeat (destruct I as [I|I]; [discriminate I|]); destruct I.
    - exfalso. cbn [In] in I. intuition discriminate.
    - exfalso. cbn [In] in I. intuition discriminate.
    - destruct I as [I|I]; [discriminate I|]. destruct (next_headers_keeps _ _ _ _ _ _ _ HN I) as (A & B & C & D & L).
      repeat split; try assumption. intros _. rewrite L. unfold srv_set, with_L. cbn [x_L l_srv]. apply host_len.
  Qed.

  Lemma ok_srv F gv S1 m ver E fin X : PL.Ok F gv S1 m ver E fin -> In (EvHeaders X) E ->
    (exists n, fst (l_srv (x_L S1)) = Vlong (Int64.repr n)) -> exists n, fst (l_srv (x_L X)) = Vlong (Int64.repr n).
  Proof.
    intros Ok I Sv. destruct Ok as [rc Nz|qu pl ux ars E' fin' Hs]; [cbn [In] in I; intuition discriminate|].
    destruct I as [I|I]; [discriminate I|]. apply (host_headers_keeps _ _ _ _ _ _ _ _ Hs I).
    unfold schema_set. destruct (RL.s_se m); exact Sv.
  Qed.

  (** [S1]: the state at the parser's call that ended the line, on a buffer
      whose bytes are [s], in state [m0]: the first call of the request or a
      later one, after reads and moves.  What it returned is one call on
      the buffer from its start ([IVNgxCallerRun.line_continuity] has it
      for every run of the loop).  After NGX_OK the function goes on to
      [EvHeaders X], with [server.len] a number. *)
  Theorem line_to_state_at F gv S1 s m0 o ver E fin X q0 :
    let R := RL.parse (ub s) 0 RL.fresh in
    res_of s (q_pos (x_q S1)) m0 = R -> parse_pre S1 s m0 o -> Zlength s < Int64.max_unsigned ->
    (exists n, fst (l_srv (x_L X)) = Vlong (Int64.repr n)) ->
    RL.r_rc R = RL.NGX_OK -> RL.r_version R = Some ver ->
    PL.Ok F gv (parse_upd S1 s m0 o) (RL.r_st R) ver E fin -> In (EvHeaders X) E ->
    exists n, let q1 := Q.with_line q0 (ub s) (RL.r_st R) ver in
      1000 <= ver /\ HK.HostP FvNgxE2E.SemHost.CheckC (ub s) (RL.r_st R) true /\ HeldLine X (Q.with_srv q1 n).
  Proof.
    intros R Er Pre Ls Sv Rc Vr Ok I. destruct Pre as (_ & Zl & _ & _ & _ & Cts & _).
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
    destruct Sv as [n G4]. destruct (host_headers_keeps _ _ _ _ _ _ _ _ Hs I) as (W & G1 & G2 & G3 & _).
    assert (Il : FvNgxE2E.SemHost.in_line m (Zlength s)).
    { pose proof (HK.host_seg (ub s) Rc) as G. cbv zeta in G. rewrite FvNgxE2E.SemHost.blen_ub in G. fold R m in G. exact G. }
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

  (** [S1]: the state at the parser's call, on a buffer whose bytes are
      [s], from its start; the request is new ([server] is empty).  After
      NGX_OK the function goes on to [EvHeaders X]. *)
  Theorem line_to_state F gv S1 s o ver E fin X q0 :
    let R := RL.parse (ub s) 0 RL.fresh in
    q_pos (x_q S1) = 0 -> parse_pre S1 s RL.fresh o -> Zlength s < Int64.max_unsigned ->
    (exists n, fst (l_srv (x_L S1)) = Vlong (Int64.repr n)) ->
    RL.r_rc R = RL.NGX_OK -> RL.r_version R = Some ver ->
    PL.Ok F gv (parse_upd S1 s RL.fresh o) (RL.r_st R) ver E fin -> In (EvHeaders X) E ->
    exists q1 q2, Q.LineStep (ub s) q0 q1 /\ 1000 <= Q.rq_ver q1 /\ Q.HostStep Q.any_srv FvNgxE2E.SemHost.CheckC q1 (Some q2) /\ HeldLine X q2.
  Proof.
    intros R P0 Pre Ls Sv Rc Vr Ok I.
    destruct (line_to_state_at F gv S1 s RL.fresh o ver E fin X q0) as (n & W & Hc & Hd); try assumption.
    - rewrite P0. reflexivity.
    - exact (ok_srv _ _ _ _ _ _ _ _ Ok I Sv).
    - eexists. eexists. split; [exists ver; split; [exact Rc|]; split; [exact Vr|reflexivity]|]. split; [exact W|]. split; [|exact Hd].
      exists true, n. split; [exact Hc|]. split; [intros _; exact Logic.I|reflexivity].
  Qed.
End Line.
