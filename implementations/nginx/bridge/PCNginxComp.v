(** * PC19, PC20: the nginx component, and any back end behind it

    [PCNginx.nginx_conforms] checks the whole connection machine
    [ImplConn.CStep] (client, nginx, back end) against the joint profile.
    Here nginx is checked alone, against its own component profile
    [PCComp.NStep], and the back end is a parameter.

    - PC19 [CNStep]: the nginx part of [CStep]: the client's write and
      abort, the kernel's queue ([CNet], unobserved), [recv], accept
      (commit and forward), reject and close.  Its state is the client
      wire and nginx's own state ([kst * nst]); the back end's reader
      does not occur in it.  [cn_embed]: each of its steps is a [CStepL]
      step next to any back-end state and any reader, so [PCNginx.csiml]
      applies.  [nginx_comp_obs_sim], [nginx_comp_conforms]: on the runs
      whose committed requests are [Fwdable], the nginx component
      conforms to the nginx component profile ([PCCore.ConformsOn]),
      for every [early], [hostv] with [hostv <> []], and [part] with
      [concat (part b) = b].  [nginx_comp_keeps]: only the kernel's
      queue is hidden.
    - PC20 [nginx_any_backend]: for any back-end implementation that
      simulates the back-end profile [PCComp.BStep mr2], nginx composed
      with it conforms to the joint profile [PCChain.JStepL] on the same
      domain ([PCComp.subst_both_on], then [PCComp.par_chain_conforms]).
      [nginx_any_backend_frozen]: [PCChain.FrozenAfterClose] transfers
      to every such composition.  [nginx_profile_backend] and
      [nginx_hap_backend] instantiate the back end with the profile
      itself and with HAProxy's reader ([HapFull.hap_full_mr]); a new
      back end needs only its own simulation of [BStep mr2].

    What does not go away by splitting: the domain [AllFwdableN] reads
    nginx's committed requests, which the client chooses, so it is an
    assumption on the client (input domain), not on the back end; [Hh]
    and [Hp] are nginx's configuration.  The back-end profile includes
    the channel (hop 2 as a reliable ordered byte stream); a back end
    whose transport loses or reorders bytes does not simulate it.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec CompStream CompRefine CompTrace ReqFwd Pair ReqFwdSp ChainTrace
  INVCore INVEvent PCCore PCChain PCComp HapFull.
From FvNgxBridge Require ReqLineStep ImplDecide ImplTarget HeaderLowcase ImplConn PCNginx.
Import ListNotations.

Module D := FvNgxBridge.ImplDecide.
Module T := FvNgxBridge.ImplTarget.
Module I := FvNgxBridge.ImplConn.
Module PN := FvNgxBridge.PCNginx.

Section NginxComp.
  Variable early : bytes -> bytes -> bool.
  Variable hostv : bytes.
  Variable part : bytes -> list bytes.
  Hypothesis Hh : hostv <> [].
  Hypothesis Hp : forall b, concat (part b) = b.

  Import I.

  Abbreviation xn := (kst * nst)%type.

  (** ** PC19: nginx's part of the connection machine *)
  Inductive CNStep : xn -> option nev -> xn -> Prop :=
  | NLWrite fw0 tl net n w : qw_ok w ->
      CNStep (K fw0 tl false net, n) (Some (NWrite w)) (K (fw0 ++ [w]) tl false net, n)
  | NLAbort fw0 tl net n w j : qw_ok w -> j < length (qw_bytes w) ->
      CNStep (K fw0 tl false net, n) (Some (NAbort w j)) (K fw0 (firstn j (qw_bytes w)) true net, n)
  | NLNet k n d : k_net k <= d -> d <= length (cwire k) ->
      CNStep (k, n) None (K (k_fwd k) (k_tail k) (k_fclosed k) d, n)
  | NLRecv k n d : n_closed n = false -> length (n_in n) <= d -> d <= k_net k ->
      CNStep (k, n) (Some (NDlv d))
        (k, Nn (n_in n ++ ReqLineStep.zs (firstn (d - length (n_in n)) (skipn (length (n_in n)) (cwire k))))
               (n_pos n) (n_reqs n) false (n_fq n) (n_out n))
  | NLAccept k n q r c : n_closed n = false -> D.c_req early (cbuf n) = D.CAcc q r c ->
      CNStep (k, n) (Some (NFwd (D.areq q) c))
        (k, Nn (n_in n) (n_pos n + (length (cbuf n) - length r)) (n_reqs n ++ [q]) c
               (n_fq n ++ [q]) (n_out n ++ cwrite_k hostv (T.set_t q (T.c_uri (cbuf n))) (HeaderLowcase.c_keys (cbuf n))))
  | NLReject k n : n_closed n = false -> D.c_req early (cbuf n) = D.CRej ->
      CNStep (k, n) (Some (NMid true)) (k, Nn (n_in n) (n_pos n) (n_reqs n) true (n_fq n) (n_out n))
  | NLClose k n :
      CNStep (k, n) (Some NClose) (k, Nn (n_in n) (n_pos n) (n_reqs n) true (n_fq n) (n_out n)).

  Definition olift (l : option nev) : option obs := match l with Some e => Some (nobs e) | None => None end.

  (** Next to any back end. *)
  Theorem cn_embed mr2 x l x' u : CNStep x l x' ->
    PN.CStepL early hostv mr2 (C (fst x) (snd x) u) (olift l) (C (fst x') (snd x') u).
  Proof. destruct 1; cbn; econstructor; eassumption. Qed.

  Definition u0 : ust := cu cinit.
  Definition a1 (x : xn) : st := j1 (alpha hostv part (C (fst x) (snd x) u0)).
  Definition CNInv (x : xn) : Prop := CInv hostv part (C (fst x) (snd x) u0).

  Lemma a1_any x u : j1 (alpha hostv part (C (fst x) (snd x) u)) = a1 x.
  Proof. reflexivity. Qed.

  Lemma cninv_any x u : CNInv x <-> CInv hostv part (C (fst x) (snd x) u).
  Proof. reflexivity. Qed.

  Definition AllFwdableN (x : xn) : Prop := forall q, In q (n_reqs (snd x)) -> Fwdable hostv q.

  Lemma allfwdablen_back x l x' : CNStep x l x' -> AllFwdableN x' -> AllFwdableN x.
  Proof.
    intros St Fa q Hq. apply Fa. destruct St; cbn in *; try exact Hq. apply in_or_app. left. exact Hq.
  Qed.

  Definition CNInit (x : xn) : Prop := x = (ck cinit, cn cinit).
  Definition RelN (x : xn) (s : st) : Prop := CNInv x /\ s = a1 x.

  (** The reader used to call [csiml] does not matter: [CNStep] has no
      back-end step. *)
  Definition mr_any : mreader request byte := fun _ => MRej.

  Theorem nginx_comp_obs_sim :
    ObsFwdSim st nev xn (option nev) nev SInit (NStep D.lim early hostv)
      CNInit (fun x l x' => CNStep x l x' /\ AllFwdableN x') (@Some nev) (fun l => l) RelN.
  Proof.
    split.
    - intros x Ix. unfold CNInit in Ix. subst x. exists (init _ _ _). split; [reflexivity|].
      split; [exact (cinv_init hostv part)|reflexivity].
    - intros x s l x' _ (Ix & ->) (St & Fa).
      pose proof (cn_embed mr_any x l x' u0 St) as Sc.
      destruct (PN.csiml early hostv part mr_any Hh Hp _ _ _ Sc Ix Fa) as [Ix' M].
      destruct l as [e|]; cbn [olift] in M.
      + exists [e], (a1 x'). split; [eapply STStep; [exact (jstepl_nstep _ _ _ _ _ _ _ _ _ M)|apply STRefl]|].
        split; [split; [exact Ix'|reflexivity]|reflexivity].
      + exists [], (a1 x). split; [apply STRefl|]. split; [split; [exact Ix'|]|reflexivity].
        unfold a1. rewrite M. reflexivity.
  Qed.

  Theorem nginx_comp_conforms :
    ConformsOn xn (option nev) st nev nev CNInit CNStep (fun l => l) SInit (NStep D.lim early hostv) (@Some nev)
      (fun _ x => AllFwdableN x).
  Proof.
    apply (conforms_on_sim xn (option nev) st nev nev CNInit CNStep (fun l => l) SInit (NStep D.lim early hostv) (@Some nev)
      AllFwdableN RelN).
    - exact allfwdablen_back.
    - exact nginx_comp_obs_sim.
  Qed.

  Theorem nginx_comp_keeps : Keeps (option nev) nev (fun l => l) (fun l => l <> None).
  Proof. intros l H. exact H. Qed.

  (** ** PC20: any back end *)
  Abbreviation noutN := (nout hostv true part).

  Section AnyBackend.
    Variable mr2 : mreader request byte.
    Variables (SB EB : Type) (InitB : SB -> Prop) (StepB : SB -> EB -> SB -> Prop) (oB : EB -> option bev).
    Variable RelB : SB -> st -> Prop.
    Hypothesis HB : ObsFwdSim st bev SB EB bev SInit (BStep mr2) InitB StepB (@Some bev) oB RelB.

    (** nginx and the back end meet at the port: nginx's forward with the
        back end's receive of the same bytes. *)
    Definition ParNB : xn * SB -> pev (option nev) EB -> xn * SB -> Prop :=
      Par xn (option nev) SB EB CNStep StepB
        (AloneC (option nev) nev (fun l => l) (PAlone1 nev qwrite noutN))
        (AloneCB EB bev oB (PAlone2 bev qwrite bin))
        (SyncC (option nev) nev EB (fun l => l) (SyncACB nev EB bev oB (PSync nev bev qwrite noutN bin))).

    Definition ParNBInit : xn * SB -> Prop := ParInit xn SB CNInit InitB.

    Definition nb_obs (p : pev (option nev) EB) : option obs :=
      obind (pev (option nev) EB) (pev nev bev) obs (both_o (option nev) nev EB bev (fun l => l) oB) chain_lab p.

    Theorem nginx_any_backend :
      ConformsOn (xn * SB) (pev (option nev) EB) jst obs obs ParNBInit ParNB nb_obs
        JInit (JStepL D.lim early hostv true part mr2) (@Some obs) (fun _ x => AllFwdableN (fst x)).
    Proof.
      eapply conforms_on_then.
      - exact (subst_both_on xn (option nev) st nev SB EB st bev CNInit CNStep (fun l => l) SInit (NStep D.lim early hostv)
          InitB StepB oB SInit (BStep mr2) (PAlone1 nev qwrite noutN) (PAlone2 bev qwrite bin) (PSync nev bev qwrite noutN bin)
          AllFwdableN RelN RelB allfwdablen_back nginx_comp_obs_sim HB).
      - exact (par_chain_conforms D.lim early hostv true part mr2).
    Qed.

    Theorem nginx_any_backend_frozen h x :
      HReach (xn * SB) (pev (option nev) EB) ParNBInit ParNB h x -> AllFwdableN (fst x) ->
      FrozenAfterClose (proj obs nb_obs (evs h)).
    Proof.
      intros H Fa.
      exact (conforms_on_safe (xn * SB) (pev (option nev) EB) jst obs obs ParNBInit ParNB nb_obs JInit
        (JStepL D.lim early hostv true part mr2) (@Some obs) (fun _ x => AllFwdableN (fst x)) FrozenAfterClose
        nginx_any_backend (model_frozen D.lim early hostv true part mr2) h x H Fa).
    Qed.
  End AnyBackend.

  (** The back-end profile simulates itself. *)
  Lemma bstep_self mr2 : ObsFwdSim st bev st bev bev SInit (BStep mr2) SInit (BStep mr2) (@Some bev) (@Some bev) eq.
  Proof.
    split; [intros c Ic; exists c; split; [exact Ic|reflexivity]|].
    intros c a e c' _ <- St. exists [e], c'. split; [eapply STStep; [exact St|apply STRefl]|split; reflexivity].
  Qed.

  Theorem nginx_profile_backend mr2 :
    ConformsOn (xn * st) (pev (option nev) bev) jst obs obs
      (ParNBInit st SInit) (ParNB st bev (BStep mr2) (@Some bev)) (nb_obs bev (@Some bev))
      JInit (JStepL D.lim early hostv true part mr2) (@Some obs) (fun _ x => AllFwdableN (fst x)).
  Proof. exact (nginx_any_backend mr2 st bev SInit (BStep mr2) (@Some bev) eq (bstep_self mr2)). Qed.

  (** ** The whole machine is a run of the composition

      [ImplConn.CStep] with its back end is nginx's component next to the
      back-end profile: the back end of [CStep] reads [n_out], the
      profile's reads hop 2's wire, and [CInv] says they are the same
      bytes.  So [nginx_profile_backend] covers [PCNginx.nginx_conforms]
      (the composite's conformance gives the monolithic one,
      [nginx_conforms_via_comp]). *)
  Section Whole.
    Variable mr2 : mreader request byte.

    Definition RelW (c : cst) (x : xn * st) : Prop := CInv hostv part c /\ x = ((ck c, cn c), j2 (alpha hostv part c)).

    Theorem cstepl_comp_sim :
      ObsFwdSim (xn * st) (pev (option nev) bev) cst (option obs) obs
        (ParNBInit st SInit) (ParNB st bev (BStep mr2) (@Some bev)) PN.CInit
        (fun c o c' => PN.CStepL early hostv mr2 c o c' /\ PN.AllFwdable hostv c')
        (nb_obs bev (@Some bev)) (fun o => o) RelW.
    Proof.
      split.
      - intros c Ic. unfold PN.CInit in Ic. subst c. exists ((ck cinit, cn cinit), init _ _ _).
        split; [split; reflexivity|split; [exact (cinv_init hostv part)|reflexivity]].
      - intros c x o c' _ (Ic & ->) (St & Fa).
        destruct (PN.csiml early hostv part mr2 Hh Hp _ _ _ St Ic Fa) as [Ic' M].
        destruct St as [fw0 tl net n u w Pw|fw0 tl net n u w j Pw Lj|k n u d L1 L2|k n u d Cl L1 L2
                       |k n u q r cl Cl E|k n u Cl E|k n u|k n u d L1 L2|k n u q r cl B E|k n u B E|k n u].
        + eexists [PL (Some (NWrite w))], (_, _). split; [eapply STStep; [apply ParL; [reflexivity|apply NLWrite; exact Pw]|apply STRefl]|].
          split; [split; [exact Ic'|reflexivity]|reflexivity].
        + eexists [PL (Some (NAbort w j))], (_, _). split; [eapply STStep; [apply ParL; [reflexivity|apply NLAbort; [exact Pw|exact Lj]]|apply STRefl]|].
          split; [split; [exact Ic'|reflexivity]|reflexivity].
        + eexists [PL None], (_, _). split; [eapply STStep; [apply ParL; [exact I|apply NLNet; [exact L1|exact L2]]|apply STRefl]|].
          split; [split; [exact Ic'|reflexivity]|reflexivity].
        + eexists [PL (Some (NDlv d))], (_, _). split; [eapply STStep; [apply ParL; [reflexivity|apply NLRecv; [exact Cl|exact L1|exact L2]]|apply STRefl]|].
          split; [split; [exact Ic'|reflexivity]|reflexivity].
        + exists [PS (Some (NFwd (D.areq q) cl)) (BRecv (fwd_of hostv true part (D.areq q)))],
            ((k, Nn (n_in n) (n_pos n + (length (cbuf n) - length r)) (n_reqs n ++ [q]) cl
               (n_fq n ++ [q]) (n_out n ++ cwrite_k hostv (T.set_t q (T.c_uri (cbuf n))) (HeaderLowcase.c_keys (cbuf n)))),
             j2 (alpha hostv part (C k (Nn (n_in n) (n_pos n + (length (cbuf n) - length r)) (n_reqs n ++ [q]) cl
               (n_fq n ++ [q]) (n_out n ++ cwrite_k hostv (T.set_t q (T.c_uri (cbuf n))) (HeaderLowcase.c_keys (cbuf n)))) u))).
          split; [eapply STStep; [apply ParS|apply STRefl]|].
          * exists (fwd_of hostv true part (D.areq q)). split; reflexivity.
          * apply NLAccept; [exact Cl|exact E].
          * exact (jstepl_fwd_b D.lim early hostv true part mr2 _ _ _ _ M).
          * split; [split; [exact Ic'|reflexivity]|reflexivity].
        + eexists [PL (Some (NMid true))], (_, _). split; [eapply STStep; [apply ParL; [reflexivity|apply NLReject; [exact Cl|exact E]]|apply STRefl]|].
          split; [split; [exact Ic'|reflexivity]|reflexivity].
        + eexists [PL (Some NClose)], (_, _). split; [eapply STStep; [apply ParL; [reflexivity|apply NLClose]|apply STRefl]|].
          split; [split; [exact Ic'|reflexivity]|reflexivity].
        + exists [PR (BDlv d)], ((k, n), j2 (alpha hostv part (C k n (U d (u_got u) (u_pos u) (u_bclosed u))))).
          split; [eapply STStep; [apply ParR; [reflexivity|exact (jstepl_bstep D.lim early hostv true part mr2 _ (BDlv d) _ _ eq_refl M)]|apply STRefl]|].
          split; [split; [exact Ic'|reflexivity]|reflexivity].
        + exists [PR (BRead (u_got u ++ [q]) cl)],
            ((k, n), j2 (alpha hostv part (C k n (U (u_dlv u) (u_got u ++ [q]) (u_pos u + (length (cavail2 n u) - length r)) cl)))).
          split; [eapply STStep; [apply ParR; [reflexivity|exact (jstepl_bstep D.lim early hostv true part mr2 _ (BRead _ _) _ _ eq_refl M)]|apply STRefl]|].
          split; [split; [exact Ic'|reflexivity]|reflexivity].
        + exists [PR (BRead (u_got u) true)], ((k, n), j2 (alpha hostv part (C k n (U (u_dlv u) (u_got u) (u_pos u) true)))).
          split; [eapply STStep; [apply ParR; [reflexivity|exact (jstepl_bstep D.lim early hostv true part mr2 _ (BRead _ _) _ _ eq_refl M)]|apply STRefl]|].
          split; [split; [exact Ic'|reflexivity]|reflexivity].
        + exists [PR BClose], ((k, n), j2 (alpha hostv part (C k n (U (u_dlv u) (u_got u) (u_pos u) true)))).
          split; [eapply STStep; [apply ParR; [reflexivity|exact (jstepl_bstep D.lim early hostv true part mr2 _ BClose _ _ eq_refl M)]|apply STRefl]|].
          split; [split; [exact Ic'|reflexivity]|reflexivity].
    Qed.

    Theorem cstepl_in_comp :
      ConformsOn cst (option obs) (xn * st) (pev (option nev) bev) obs PN.CInit (PN.CStepL early hostv mr2) (fun o => o)
        (ParNBInit st SInit) (ParNB st bev (BStep mr2) (@Some bev)) (nb_obs bev (@Some bev)) (fun _ c => PN.AllFwdable hostv c).
    Proof.
      apply (conforms_on_sim _ _ _ _ _ _ _ _ _ _ _ (PN.AllFwdable hostv) RelW).
      - intros c o c' St Fa. exact (PN.allfwdable_back early hostv mr2 c o c' St Fa).
      - exact cstepl_comp_sim.
    Qed.

    (** The monolithic conformance, through the components. *)
    Theorem nginx_conforms_via_comp :
      ConformsOn cst (option obs) jst obs obs PN.CInit (PN.CStepL early hostv mr2) (fun o => o)
        JInit (JStepL D.lim early hostv true part mr2) (@Some obs) (fun _ c => PN.AllFwdable hostv c).
    Proof.
      intros h c Hc Fa.
      assert (Hh' : HReach cst (option obs) PN.CInit
                      (fun c o c' => PN.CStepL early hostv mr2 c o c' /\ PN.AllFwdable hostv c') h c).
      { clear -Hc Fa. induction Hc as [c Ic|h c o c' Hc IH St]; [apply HInit; exact Ic|].
        apply HNext; [exact (IH (PN.allfwdable_back early hostv mr2 c o c' St Fa))|split; [exact St|exact Fa]]. }
      destruct (obs_trace_sim _ _ _ _ _ _ _ _ _ _ _ _ cstepl_comp_sim h c Hh') as (h' & x & Hx & (_ & ->) & Ex).
      destruct (nginx_profile_backend mr2 h' _ Hx Fa) as (h'' & S & HS & ES).
      exists h'', S. split; [exact HS|]. rewrite ES, Ex. reflexivity.
    Qed.
  End Whole.

  (** HAProxy's reader behind nginx. *)
  Theorem nginx_hap_backend :
    ConformsOn (xn * st) (pev (option nev) bev) jst obs obs
      (ParNBInit st SInit) (ParNB st bev (BStep hap_full_mr) (@Some bev)) (nb_obs bev (@Some bev))
      JInit (JStepL D.lim early hostv true part hap_full_mr) (@Some obs) (fun _ x => AllFwdableN (fst x)).
  Proof. exact (nginx_profile_backend hap_full_mr). Qed.
End NginxComp.
