(** * PC09: the nginx connection state machine conforms to the nginx profile

    [ImplConn.csim] relates each step of the implementation-level state
    machine [CStep] to a model step [JStep], and [creach_jreach] gives
    inclusion of reachable states.  A state relation does not fix the
    order of events ([INVEvent.state_sim_not_trace]).  This file states
    the same correspondence as a finite trace refinement in the sense of
    [PCCore]:

        Traces_fin(obs CStep) ⊆ Traces_fin(P_nginx ∥ P_backend)

    on the runs whose committed requests are [Fwdable].

    - [CStepL]: [CStep] with observations ([PCChain.obs]).  The only
      unobserved step is [CNet], the kernel's receive queue, which the
      model does not have; every client, nginx and back-end step is
      observed with what it committed and whether it closed.
      [cstepl_cstep], [cstep_cstepl]: the labelling neither adds nor
      removes transitions ([cstepl_iff]).
    - [csiml]: [csim] with events: each observed concrete step is one
      [PCChain.JStepL] with the same observation; [CNet] leaves the
      abstraction unchanged.
    - [nginx_obs_sim]: an [INVEvent.ObsFwdSim] on the concrete steps that
      keep every committed request [Fwdable].
    - [nginx_conforms]: [PCCore.ConformsOn]: the observed trace of every
      run of [CStep] whose committed requests are [Fwdable] is an
      observed trace of the profile.
    - [nginx_keeps]: every step other than [CNet] is observed
      ([PCCore.Keeps]), so the conformance is not obtained by hiding.
    - [nginx_frozen]: a property of the order of events transfers
      ([PCCore.conforms_on_safe], [PCChain.model_frozen]): once nginx has
      closed the client connection, no later event of the run is an
      nginx read.  [ImplConn.cstar_closed_frozen] states the state-level
      counterpart.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec CompStream CompRefine CompTrace ReqFwd Pair ReqFwdSp ChainTrace
  INVCore INVEvent PCCore PCChain.
From FvNgxBridge Require ReqLineStep ImplDecide ImplTarget HeaderLowcase ImplConn.
Import ListNotations.

Module D := FvNgxBridge.ImplDecide.
Module T := FvNgxBridge.ImplTarget.
Module I := FvNgxBridge.ImplConn.

Section PCNginx.
  Variable early : bytes -> bytes -> bool.
  Variable hostv : bytes.
  Variable part : bytes -> list bytes.
  Variable mr2 : mreader request byte.
  Hypothesis Hh : hostv <> [].
  Hypothesis Hp : forall b, concat (part b) = b.

  Import I.

  (** ** The labelled implementation step *)
  Inductive CStepL : cst -> option obs -> cst -> Prop :=
  | LWrite fw0 tl net n u w : qw_ok w ->
      CStepL (C (K fw0 tl false net) n u) (Some (OWrite w)) (C (K (fw0 ++ [w]) tl false net) n u)
  | LAbort fw0 tl net n u w j : qw_ok w -> j < length (qw_bytes w) ->
      CStepL (C (K fw0 tl false net) n u) (Some (OAbort w j)) (C (K fw0 (firstn j (qw_bytes w)) true net) n u)
  | LNet k n u d : k_net k <= d -> d <= length (cwire k) ->
      CStepL (C k n u) None (C (K (k_fwd k) (k_tail k) (k_fclosed k) d) n u)
  | LRecv k n u d : n_closed n = false -> length (n_in n) <= d -> d <= k_net k ->
      CStepL (C k n u) (Some (ODlv1 d))
        (C k (Nn (n_in n ++ ReqLineStep.zs (firstn (d - length (n_in n)) (skipn (length (n_in n)) (cwire k))))
                 (n_pos n) (n_reqs n) false (n_fq n) (n_out n)) u)
  | LAccept k n u q r c : n_closed n = false -> D.c_req early (cbuf n) = D.CAcc q r c ->
      CStepL (C k n u) (Some (OFwd (D.areq q) c))
        (C k (Nn (n_in n) (n_pos n + (length (cbuf n) - length r)) (n_reqs n ++ [q]) c
                 (n_fq n ++ [q]) (n_out n ++ cwrite_k hostv (T.set_t q (T.c_uri (cbuf n))) (HeaderLowcase.c_keys (cbuf n)))) u)
  | LReject k n u : n_closed n = false -> D.c_req early (cbuf n) = D.CRej ->
      CStepL (C k n u) (Some (OMid1 true)) (C k (Nn (n_in n) (n_pos n) (n_reqs n) true (n_fq n) (n_out n)) u)
  | LClose k n u :
      CStepL (C k n u) (Some OClose1) (C k (Nn (n_in n) (n_pos n) (n_reqs n) true (n_fq n) (n_out n)) u)
  | LUDeliver k n u d : u_dlv u <= d -> d <= length (n_out n) ->
      CStepL (C k n u) (Some (ODlv2 d)) (C k n (U d (u_got u) (u_pos u) (u_bclosed u)))
  | LURead k n u q r c : u_bclosed u = false -> mr2 (cavail2 n u) = MAcc q r c ->
      CStepL (C k n u) (Some (ORead2 (u_got u ++ [q]) c))
        (C k n (U (u_dlv u) (u_got u ++ [q]) (u_pos u + (length (cavail2 n u) - length r)) c))
  | LURej k n u : u_bclosed u = false -> mr2 (cavail2 n u) = MRej ->
      CStepL (C k n u) (Some (ORead2 (u_got u) true)) (C k n (U (u_dlv u) (u_got u) (u_pos u) true))
  | LUClose k n u :
      CStepL (C k n u) (Some OClose2) (C k n (U (u_dlv u) (u_got u) (u_pos u) true)).

  Abbreviation CStepM := (CStep early hostv mr2).

  Theorem cstepl_cstep c o c' : CStepL c o c' -> CStepM c c'.
  Proof. destruct 1; econstructor; eassumption. Qed.

  Theorem cstep_cstepl c c' : CStepM c c' -> exists o, CStepL c o c'.
  Proof. destruct 1; eexists; econstructor; eassumption. Qed.

  Theorem cstepl_iff c c' : CStepM c c' <-> exists o, CStepL c o c'.
  Proof. split; [apply cstep_cstepl|intros (o & H); exact (cstepl_cstep c o c' H)]. Qed.

  (** ** Every step but the kernel's is observed *)
  Definition kernel (c : cst) (c' : cst) : Prop :=
    ck c' = K (k_fwd (ck c)) (k_tail (ck c)) (k_fclosed (ck c)) (k_net (ck c')) /\ cn c' = cn c /\ cu c' = cu c.

  Theorem cstepl_none c c' : CStepL c None c' -> kernel c c'.
  Proof. intros H. inversion H; subst. cbn. repeat split. Qed.

  (** ** IR03 with events *)
  Abbreviation JStepLM := (JStepL D.lim early hostv true part mr2).
  Abbreviation alphaM := (alpha hostv part).

  Ltac st_eq := cbn [alpha j1 j2 ck cn cu k_fwd k_tail k_fclosed k_net n_in n_pos n_reqs n_closed n_fq n_out
                     u_dlv u_got u_pos u_bclosed s_fwd s_tail s_fclosed s_dlv s_got s_pos s_bclosed].

  Theorem csiml c o c' : CStepL c o c' -> CInv hostv part c ->
    (forall q, In q (n_reqs (cn c')) -> Fwdable hostv q) ->
    CInv hostv part c' /\
    match o with None => alphaM c' = alphaM c | Some v => JStepLM (alphaM c) v (alphaM c') end.
  Proof.
    intros St Ic Fa. split; [exact (proj1 (csim early hostv part mr2 Hh Hp c c' (cstepl_cstep c o c' St) Ic Fa))|].
    pose proof Ic as (Hin & Hnet1 & Hnet2 & Htl & Hout).
    destruct St as [fw0 tl net n u w Pw|fw0 tl net n u w j Pw Lj|k n u d L1 L2|k n u d Cl L1 L2
                   |k n u q r cl Cl E|k n u Cl E|k n u|k n u d L1 L2|k n u q r cl B E|k n u B E|k n u];
      cbn [ck cn cu k_fwd k_tail k_fclosed k_net n_in n_pos n_reqs n_closed n_fq n_out u_dlv u_got u_pos u_bclosed] in *.
    - apply JLWrite. apply SWrite; [exact Pw|reflexivity].
    - apply JLAbort. apply SAbort; [exact Pw|reflexivity|exact Lj].
    - reflexivity.
    - destruct (recv_any_split (n_in n) (cwire k) d Hin L1 ltac:(lia)) as [E1 E2].
      destruct n as [inb pos reqs cl0 fq out]. cbn in Cl. subst cl0. cbn [n_in n_pos n_reqs n_closed n_fq n_out] in *.
      unfold alpha. st_eq. rewrite E2.
      apply JLDlv1. apply SDeliver; cbn [s_dlv]; [lia|]. unfold wire. cbn [s_fwd s_tail carrier]. unfold cwire in *. unfold carrier. lia.
    - assert (Fq : Fwdable hostv q) by (apply Fa; cbn; apply in_or_app; right; left; reflexivity).
      destruct Fq as (Ok & Bd & Ho).
      pose proof (cbuf_avail hostv part (C k n u) Ic) as Eb. cbn [cn] in Eb.
      assert (M1 := mr1_cbuf early hostv part (C k n u) Ic). cbn [cn] in M1. rewrite E in M1. cbn [D.aout] in M1.
      rewrite Eb in E. destruct (c_req_enc_shape early _ _ _ _ E) as [Enq Er].
      destruct n as [inb pos reqs cl0 fq out]. cbn in Cl. subst cl0. cbn [n_in n_pos n_reqs n_closed n_fq n_out] in *.
      rewrite (length_zs_eq _ _ Eb), <- (length_bs r).
      unfold alpha. st_eq. rewrite !map_app. cbn [map].
      change cl with (s_bclosed byte qwrite request
        (St byte qwrite request (k_fwd k) (k_tail k) (k_fclosed k) (length inb) (map D.areq reqs ++ [D.areq q])
            (pos + (length (avail byte qwrite request qw_bytes (j1 (alpha hostv part (C k (Nn inb pos reqs false fq out) u)))) - length (D.bs r))) cl)).
      eapply JLFwd with (q := D.areq q).
      + apply SReadAcc; [reflexivity|exact M1].
      + reflexivity.
      + exact Ok.
      + apply SWrite; [exact (fwd_of_ok hostv true part (D.areq q) Hp Ok)|reflexivity].
    - pose proof (mr1_cbuf early hostv part (C k n u) Ic) as M1. cbn [cn] in M1. rewrite E in M1. cbn [D.aout] in M1.
      destruct n as [inb pos reqs cl0 fq out]. cbn in Cl. subst cl0. cbn [n_in n_pos n_reqs n_closed n_fq n_out] in *.
      replace (OMid1 true) with (OMid1 (s_bclosed _ _ _ (j1 (alphaM (C k (Nn inb pos reqs true fq out) u))))) by reflexivity.
      unfold alpha. cbn [j1 j2 ck cn cu k_fwd k_tail k_fclosed k_net n_in n_pos n_reqs n_closed n_fq n_out u_dlv u_got u_pos u_bclosed].
      apply JLMid; [|reflexivity].
      apply SReadRej; [reflexivity|exact M1].
    - unfold alpha. st_eq. apply JLClose1. apply SBClose.
    - unfold alpha. st_eq. apply JLDlv2.
      apply SDeliver; cbn [s_dlv]; [exact L1|].
      unfold wire. cbn [s_fwd s_tail carrier]. rewrite app_nil_r. unfold carrier.
      rewrite <- (length_zs (flat_map _ _)), <- Hout. exact L2.
    - pose proof (cavail2_avail hostv part (C k n u) Ic) as Ea. cbn [cn cu] in Ea.
      unfold alpha. st_eq.
      change (ORead2 (u_got u ++ [q]) cl) with (ORead2
        (s_got byte qwrite request (St byte qwrite request (map (fw hostv part) (n_fq n)) [] false (u_dlv u) (u_got u ++ [q])
          (u_pos u + (length (cavail2 n u) - length r)) cl))
        (s_bclosed byte qwrite request (St byte qwrite request (map (fw hostv part) (n_fq n)) [] false (u_dlv u) (u_got u ++ [q])
          (u_pos u + (length (cavail2 n u) - length r)) cl))).
      apply JLRead2. rewrite Ea in E |- *. cbn [alpha j2] in Ea, E |- *.
      apply SReadAcc; [exact B|exact E].
    - pose proof (cavail2_avail hostv part (C k n u) Ic) as Ea. cbn [cn cu] in Ea.
      unfold alpha. st_eq.
      change (ORead2 (u_got u) true) with (ORead2
        (s_got byte qwrite request (St byte qwrite request (map (fw hostv part) (n_fq n)) [] false (u_dlv u) (u_got u) (u_pos u) true))
        (s_bclosed byte qwrite request (St byte qwrite request (map (fw hostv part) (n_fq n)) [] false (u_dlv u) (u_got u) (u_pos u) true))).
      apply JLRead2. rewrite Ea in E. cbn [alpha j2] in E.
      apply SReadRej; [exact B|exact E].
    - unfold alpha. st_eq. apply JLClose2. apply SBClose.
  Qed.

  (** ** The simulation and the conformance *)
  Definition AllFwdable (c : cst) : Prop := forall q, In q (n_reqs (cn c)) -> Fwdable hostv q.

  Lemma allfwdable_back c o c' : CStepL c o c' -> AllFwdable c' -> AllFwdable c.
  Proof.
    intros St Fa q Hq. apply Fa. destruct (cstep_reqs early hostv mr2 c c' (cstepl_cstep c o c' St)) as [l El].
    rewrite El. apply in_or_app. left. exact Hq.
  Qed.

  Definition CInit (c : cst) : Prop := c = cinit.
  Definition Rel (c : cst) (S : jst) : Prop := CInv hostv part c /\ S = alphaM c.

  Theorem nginx_obs_sim :
    ObsFwdSim jst obs cst (option obs) obs (JInit) JStepLM CInit (fun c o c' => CStepL c o c' /\ AllFwdable c')
      (@Some obs) (fun o => o) Rel.
  Proof.
    split.
    - intros c Ic. unfold CInit in Ic. subst c. exists jinit. split; [reflexivity|split; [exact (cinv_init hostv part)|reflexivity]].
    - intros c S o c' _ (Ic & ->) (St & Fa). destruct (csiml c o c' St Ic Fa) as [Ic' M].
      destruct o as [v|].
      + exists [v], (alphaM c'). split; [eapply STStep; [exact M|apply STRefl]|]. split; [split; [exact Ic'|reflexivity]|reflexivity].
      + exists [], (alphaM c). split; [apply STRefl|]. split; [split; [exact Ic'|symmetry; exact M]|reflexivity].
  Qed.

  Theorem nginx_conforms :
    ConformsOn cst (option obs) jst obs obs CInit CStepL (fun o => o) JInit JStepLM (@Some obs)
      (fun _ c => AllFwdable c).
  Proof.
    apply (conforms_on_sim cst (option obs) jst obs obs CInit CStepL (fun o => o) JInit JStepLM (@Some obs) AllFwdable Rel).
    - intros c o c' St Fa. exact (allfwdable_back c o c' St Fa).
    - exact nginx_obs_sim.
  Qed.

  (** Nothing but the kernel's queue is hidden. *)
  Theorem nginx_keeps : Keeps (option obs) obs (fun o => o) (fun o => o <> None).
  Proof. intros o H. exact H. Qed.

  (** ** An event-order property transfers *)
  Theorem nginx_frozen h c : HReach cst (option obs) CInit CStepL h c -> AllFwdable c ->
    FrozenAfterClose (proj obs (fun o => o) (evs h)).
  Proof.
    intros H Fa.
    exact (conforms_on_safe cst (option obs) jst obs obs CInit CStepL (fun o => o) JInit JStepLM (@Some obs)
      (fun _ c => AllFwdable c) FrozenAfterClose nginx_conforms (model_frozen D.lim early hostv true part mr2) h c H Fa).
  Qed.
End PCNginx.
