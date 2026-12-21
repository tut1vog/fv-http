(** * PC29, PC30: nginx's connection model next to HAProxy's

    [PCNginxComp.CNStep] (nginx's part of [ImplConn.CStep]) and
    [PCHap.HBStep] (HAProxy's request side), each checked against its
    own component profile, composed at the port, conform to the joint
    profile [PCChain.JStepL] with HAProxy's reader.

    HAProxy's simulation holds on a domain of its own states
    ([PCHap.DomH]), so the left-only rule [PCComp.subst_both_on] does not
    apply; [PCComp.subst_both_on2] keeps both domains.  Then:

    - [nh_writes]: in every run of the composition, what HAProxy
      received is, write by write, nginx's forward of the requests nginx
      committed;
    - [nh_domh]: so the first half of [DomH] (every write received is
      [qw_ok]) follows from nginx's domain [AllFwdableN] and [Hp]
      ([ChainTrace.fwd_of_ok]); it is discharged, not assumed;
    - the second half ([h_gave = false]: HAProxy never gave up on a full
      buffer) stays in the statement: nothing on nginx's side bounds the
      size of a request head.

    [nginx_hap_conforms]: on the runs where nginx's committed requests
    are [Fwdable] and HAProxy never gave up, the composition's observed
    trace is a trace of the joint profile.  [nginx_hap_frozen]:
    [PCChain.FrozenAfterClose] transfers.

    Both sides are hand-written connection models whose decision steps
    are the code-level models ([ImplDecide.c_req] for nginx,
    [HapReq.hap_req] for HAProxy); neither is the C program.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec CompStream CompRefine CompTrace ReqFwd Pair ReqFwdSp ChainTrace
  INVCore INVEvent PCCore PCChain PCComp HapFull PCHap.
From FvNgxBridge Require ImplDecide ImplConn PCNginx PCNginxComp.
Import ListNotations.

Module D := FvNgxBridge.ImplDecide.
Module I := FvNgxBridge.ImplConn.
Module NC := FvNgxBridge.PCNginxComp.

Section NginxHap.
  Variable early : bytes -> bytes -> bool.
  Variable hostv : bytes.
  Variable part : bytes -> list bytes.
  Hypothesis Hh : hostv <> [].
  Hypothesis Hp : forall b, concat (part b) = b.
  Variable hfull : bytes -> bool.

  Abbreviation xn := (I.kst * I.nst)%type.
  Abbreviation noutN := (nout hostv true part).
  Abbreviation CN := (NC.CNStep early hostv).
  Abbreviation HB := (HBStep hfull).

  Definition ParNH : xn * hst -> pev (option nev) (option bev) -> xn * hst -> Prop :=
    Par xn (option nev) hst (option bev) CN HB
      (AloneC (option nev) nev (fun l => l) (PAlone1 nev qwrite noutN))
      (AloneCB (option bev) bev (fun l => l) (PAlone2 bev qwrite bin))
      (SyncC (option nev) nev (option bev) (fun l => l) (SyncACB nev (option bev) bev (fun l => l) (PSync nev bev qwrite noutN bin))).

  Definition ParNHInit : xn * hst -> Prop := ParInit xn hst NC.CNInit HInitP.

  Definition nh_obs (p : pev (option nev) (option bev)) : option obs :=
    obind (pev (option nev) (option bev)) (pev nev bev) obs
      (both_o (option nev) nev (option bev) bev (fun l => l) (fun l => l)) chain_lab p.

  (** ** What HAProxy received is what nginx forwarded *)
  Theorem nh_writes h x : HReach (xn * hst) (pev (option nev) (option bev)) ParNHInit ParNH h x ->
    h_ws (snd x) = map (fun q => fwd_of hostv true part (D.areq q)) (I.n_reqs (snd (fst x))).
  Proof.
    induction 1 as [x Ix|h x p x' _ IH St].
    - destruct x as [xc xh]. destruct Ix as [Ic Ih]. cbn in Ic, Ih. unfold NC.CNInit in Ic. unfold HInitP in Ih. subst. reflexivity.
    - inversion St as [xc xc' xh e Al Sc|xc xh xh' e Al Sb|xc xc' xh xh' e1 e2 Sy Sc Sb]; subst; cbn [fst snd] in *.
      + destruct Sc; cbn in *; try exact IH. unfold PAlone1 in Al. discriminate Al.
      + destruct Sb; cbn in *; try exact IH. unfold AloneCR, PAlone2 in Al. discriminate Al.
      + unfold SyncC, SyncACB, SyncCR, PSync in Sy.
        destruct Sc; destruct Sb; cbn in Sy; try contradiction; destruct Sy as (mm & E1 & E2);
          try discriminate E1; try discriminate E2.
        injection E1 as <-. injection E2 as ->. cbn [h_ws I.n_reqs fst snd] in *.
        rewrite IH, map_app. reflexivity.
  Qed.

  Theorem nh_domh h x : HReach (xn * hst) (pev (option nev) (option bev)) ParNHInit ParNH h x ->
    NC.AllFwdableN hostv (fst x) -> h_gave (snd x) = false -> DomH (snd x).
  Proof.
    intros H Fa Gv. split; [|exact Gv]. rewrite (nh_writes h x H). apply Forall_forall.
    intros w Hw. apply in_map_iff in Hw as (q & <- & Hq). destruct (Fa q Hq) as (Ok & _).
    exact (fwd_of_ok hostv true part (D.areq q) Hp Ok).
  Qed.

  (** ** PC29 *)
  Theorem nginx_hap_conforms_dom :
    ConformsOn (xn * hst) (pev (option nev) (option bev)) jst obs obs ParNHInit ParNH nh_obs
      JInit (JStepL D.lim early hostv true part hap_full_mr) (@Some obs)
      (fun _ x => NC.AllFwdableN hostv (fst x) /\ DomH (snd x)).
  Proof.
    eapply conforms_on_then.
    - exact (subst_both_on2 xn (option nev) st nev hst (option bev) st bev NC.CNInit CN (fun l => l) SInit (NStep D.lim early hostv)
        HInitP HB (fun l => l) SInit (BStep hap_full_mr) (PAlone1 nev qwrite noutN) (PAlone2 bev qwrite bin)
        (PSync nev bev qwrite noutN bin) (NC.AllFwdableN hostv) DomH (NC.RelN hostv part) RelH
        (NC.allfwdablen_back early hostv) (domh_back hfull)
        (NC.nginx_comp_obs_sim early hostv part Hh Hp) (hap_backend_obs_sim hfull)).
    - exact (par_chain_conforms D.lim early hostv true part hap_full_mr).
  Qed.

  Theorem nginx_hap_conforms :
    ConformsOn (xn * hst) (pev (option nev) (option bev)) jst obs obs ParNHInit ParNH nh_obs
      JInit (JStepL D.lim early hostv true part hap_full_mr) (@Some obs)
      (fun _ x => NC.AllFwdableN hostv (fst x) /\ h_gave (snd x) = false).
  Proof.
    intros h x H (Fa & Gv). exact (nginx_hap_conforms_dom h x H (conj Fa (nh_domh h x H Fa Gv))).
  Qed.

  (** ** PC30 *)
  Theorem nginx_hap_frozen h x : HReach (xn * hst) (pev (option nev) (option bev)) ParNHInit ParNH h x ->
    NC.AllFwdableN hostv (fst x) -> h_gave (snd x) = false -> FrozenAfterClose (proj obs nh_obs (evs h)).
  Proof.
    intros H Fa Gv.
    exact (conforms_on_safe (xn * hst) (pev (option nev) (option bev)) jst obs obs ParNHInit ParNH nh_obs JInit
      (JStepL D.lim early hostv true part hap_full_mr) (@Some obs) (fun _ x => NC.AllFwdableN hostv (fst x) /\ h_gave (snd x) = false)
      FrozenAfterClose nginx_hap_conforms (model_frozen D.lim early hostv true part hap_full_mr) h x H (conj Fa Gv)).
  Qed.
End NginxHap.
