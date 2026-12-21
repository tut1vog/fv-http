(** * PES-IV-B-FINAL (PES141 to PES143): nginx's connection model and an
    RFC back end, with the PES guarantees on hop 2

    [PESChain.pes140_impl] takes as premise that an implementation
    conforms to the PC chain [PCChain.JStepL] on its domain.  This file
    does not assume it: for nginx's connection-level implementation model
    [PCNgxConn.IStep] composed with any back-end implementation that has
    PC [Evidence] against the RFC back end [BStep (spec_full_mr q)], the
    premise is [P3NgxChain.conn_backend_conforms] (P3-IV-B), and the
    remaining premises are the RFC results of [PESChainInst].

    - PES141 [conn_rfc_conforms]: the [ConformsOn] premise for the RFC
      back end, from [conn_backend_conforms], on the domain
      [PCNgxConn.Env hostv] (nginx) and [Env2] (the back end), unchanged.
    - PES142, PES143 [pes143]: every finite run of the composition, in
      that domain, whose forwarded requests meet [KA_s], has a PES
      observation ([PESChain.pesh] of its observed trace) satisfying
      [GuarE] for the writer [Wc] (nginx's forwards) and [CausalE].
      Premises: the five local relations [L] of nginx's caller contracts
      ([PCNgxDecide.LocalContracts], as in the main line), the
      configuration conditions [hostv <> []] and [part] concatenating
      back, and the back end's [Evidence].
    - [pes143_any]: the same with the back end's [Evidence] for any
      reader [mr2] that meets [ChainTrace]'s reader contracts and
      [ViewAgree], and any PES reference reader with [RAcc], [SysC].

    [KA_s] is a condition on the reference parser [spec strict]
    (PES-F13, [PESChainInst.ka_model]), checked on the forwarded
    requests; it is not a fact about a real back end.  [GuarE] and
    [CausalE] are statements about hop 2's forwards and commits, not
    SD safety.  The edge from nginx's C code to [IStep] is the main
    line's source audit, not a machine proof.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec SpRun CompStream CompRefine CompTrace ReqFwd Pair ReqFwdSp InstH1 SpFull ChainTrace
  INVCore INVEvent PCCore PCChain PCComp PCEvid P3Core P3Compose P3ADec P3Ord P3PC P3Chain.
From FvHttp Require ClosePolicy ChainRun NgxReq PESH1 PESObs PESSys PESCorr PESChain PESChainInst.
From NginxFV Require SpecRequestLine SpecPrhHeader.
From FvNgxBridge Require ImplDecide ImplConn PCNginxComp PCEvidNginx PCNgxDecide PCNgxConn PCNgxConnRun P3PCNgx P3NgxChain.
Import ListNotations.

Local Abbreviation Vw := (bytes * bytes * bytes)%type.

Section Conn.
  Variable early : bytes -> bytes -> bool.
  Variable HostR : list Z -> SpecRequestLine.st -> bool -> Prop.
  Variable HandR : list field -> option NgxReq.nix -> Prop.
  Variable PrhR : SpecPrhHeader.prh_in -> SpecPrhHeader.prh_out -> Prop.
  Variable TgtR : list Z -> list Z -> Prop.
  Variable CloseR : nat * nat -> NgxReq.nix -> bool -> Prop.
  Variable full : list Z -> bool.
  Variable hostv : bytes.
  Variable part : bytes -> list bytes.
  Hypothesis Hh : hostv <> [].
  Hypothesis Hp : forall b, concat (part b) = b.
  Hypothesis L : PCNgxDecide.LocalContracts HostR HandR PrhR TgtR CloseR.

  Local Abbreviation IStepM := (PCNgxConn.IStep early HostR HandR PrhR TgtR CloseR full hostv).
  Local Abbreviation noutN := (nout hostv true part).
  Local Abbreviation AN := (AloneC (option nev) nev (fun l => l) (PAlone1 nev qwrite noutN)).
  Local Abbreviation SN := (SyncC (option nev) nev bev (fun l => l) (SyncACB nev bev bev (@Some bev) (PSync nev bev qwrite noutN bin))).
  Local Abbreviation AB := (AloneCB bev bev (@Some bev) (PAlone2 bev qwrite bin)).

  Section Backend.
    Variable mr2 : mreader request byte.
    Variables (SI2 EI2 : Type) (InitI2 : SI2 -> Prop) (StepI2 : SI2 -> EI2 -> SI2 -> Prop) (lab2 : EI2 -> option bev).
    Variables (pi2 : SI2 -> st) (Inv2 Env2 : SI2 -> Prop).

    Local Abbreviation ParIB := (Par PCNgxConn.ist PCNgxConn.iev SI2 EI2 IStepM StepI2
      (AloneI1 PCNgxConn.iev (option nev) PCNgxConn.lab AN) (AloneI2 EI2 bev lab2 AB) (SyncI PCNgxConn.iev (option nev) EI2 bev PCNgxConn.lab lab2 SN)).
    Local Abbreviation ibobs := (obind (pev PCNgxConn.iev EI2) (pev (option nev) bev) obs
      (lab_par PCNgxConn.iev (option nev) EI2 bev PCNgxConn.lab lab2) (PCNginxComp.nb_obs bev (@Some bev))).
    Local Abbreviation IInitP := (ParInit PCNgxConn.ist SI2 PCNgxConn.IInit InitI2).
    Local Abbreviation DomP := (fun (_ : list (tr (PCNgxConn.ist * SI2) (pev PCNgxConn.iev EI2))) (x : PCNgxConn.ist * SI2) =>
                                  PCNgxConn.Env hostv (fst x) /\ Env2 (snd x)).
    Local Abbreviation tobs := (fun hh : list (tr (PCNgxConn.ist * SI2) (pev PCNgxConn.iev EI2)) => INVEvent.proj obs ibobs (evs hh)).

    (** ** PES143, general back end *)
    Theorem pes143_any KA Rb (B : P3Embed.HP3) Rr Lw prof b :
      faithful_tr qw_bytes_sp qw_full Rb qw_ok mr2 -> accept_stable mr2 -> PESChain.ViewAgree Rb ->
      PESCorr.RAcc B (PESChain.P2c hostv true part KA) (PESChain.mu hostv true part) Rr ->
      PESObs.SysC (PESChain.Wc hostv true part) B Lw prof b ->
      Evidence SI2 EI2 st bev InitI2 StepI2 lab2 SInit (BStep mr2) pi2 Inv2 Env2 ->
      forall hh c, HReach (PCNgxConn.ist * SI2) (pev PCNgxConn.iev EI2) IInitP ParIB hh c ->
        PCNgxConn.Env hostv (fst c) -> Env2 (snd c) ->
        Forall (fun q => KA (PESChain.fwdf hostv true part q)) (ins (PESChain.pesh (tobs hh))) ->
        PESSys.GuarE (PESChain.Wc hostv true part) (PESChain.pesh (tobs hh)) /\ PESSys.CausalE (PESChain.pesh (tobs hh)).
    Proof.
      intros Hf2 Hs2 HV Ra Sc E2 hh c H E1 Ec Kt.
      exact (PESChain.pes140_impl ImplDecide.lim early hostv true part mr2 KA Rb Hf2 Hs2 HV IInitP ParIB ibobs DomP B Rr Lw prof b
               (P3NgxChain.conn_backend_conforms early HostR HandR PrhR TgtR CloseR full hostv part Hh Hp L mr2 SI2 EI2 InitI2 StepI2 lab2 pi2 Inv2 Env2 E2)
               Ra Sc hh c H (conj E1 Ec) Kt).
    Qed.
  End Backend.

  Section RFC.
    Variable q : Profile.
    Variables (SI2 EI2 : Type) (InitI2 : SI2 -> Prop) (StepI2 : SI2 -> EI2 -> SI2 -> Prop) (lab2 : EI2 -> option bev).
    Variables (pi2 : SI2 -> st) (Inv2 Env2 : SI2 -> Prop).

    Local Abbreviation ParIB := (Par PCNgxConn.ist PCNgxConn.iev SI2 EI2 IStepM StepI2
      (AloneI1 PCNgxConn.iev (option nev) PCNgxConn.lab AN) (AloneI2 EI2 bev lab2 AB) (SyncI PCNgxConn.iev (option nev) EI2 bev PCNgxConn.lab lab2 SN)).
    Local Abbreviation ibobs := (obind (pev PCNgxConn.iev EI2) (pev (option nev) bev) obs
      (lab_par PCNgxConn.iev (option nev) EI2 bev PCNgxConn.lab lab2) (PCNginxComp.nb_obs bev (@Some bev))).
    Local Abbreviation IInitP := (ParInit PCNgxConn.ist SI2 PCNgxConn.IInit InitI2).
    Local Abbreviation tobs := (fun hh : list (tr (PCNgxConn.ist * SI2) (pev PCNgxConn.iev EI2)) => INVEvent.proj obs ibobs (evs hh)).

    (** ** PES141 *)
    Theorem conn_rfc_conforms :
      Evidence SI2 EI2 st bev InitI2 StepI2 lab2 SInit (BStep (spec_full_mr q)) pi2 Inv2 Env2 ->
      ConformsOn (PCNgxConn.ist * SI2) (pev PCNgxConn.iev EI2) jst obs obs IInitP ParIB ibobs
        JInit (JStepL ImplDecide.lim early hostv true part (spec_full_mr q)) (@Some obs)
        (fun _ x => PCNgxConn.Env hostv (fst x) /\ Env2 (snd x)).
    Proof.
      exact (P3NgxChain.conn_backend_conforms early HostR HandR PrhR TgtR CloseR full hostv part Hh Hp L (spec_full_mr q)
               SI2 EI2 InitI2 StepI2 lab2 pi2 Inv2 Env2).
    Qed.

    (** ** PES142, PES143: nginx's connection model with an RFC back end *)
    Theorem pes143 :
      Evidence SI2 EI2 st bev InitI2 StepI2 lab2 SInit (BStep (spec_full_mr q)) pi2 Inv2 Env2 ->
      forall hh c, HReach (PCNgxConn.ist * SI2) (pev PCNgxConn.iev EI2) IInitP ParIB hh c ->
        PCNgxConn.Env hostv (fst c) -> Env2 (snd c) ->
        Forall (fun r => PESChainInst.KA_s (PESChain.fwdf hostv true part r)) (ins (PESChain.pesh (tobs hh))) ->
        PESSys.GuarE (PESChain.Wc hostv true part) (PESChain.pesh (tobs hh)) /\ PESSys.CausalE (PESChain.pesh (tobs hh)).
    Proof.
      intros E2.
      exact (pes143_any (spec_full_mr q) SI2 EI2 InitI2 StepI2 lab2 pi2 Inv2 Env2 PESChainInst.KA_s req_sim PESChainInst.B_s
               (fun _ _ => True) ReqFwdSp.qw_ok_sp (fun _ => strict) strict
               (spec_full_tr_sp q) (spec_full_stable q) PESChainInst.view_rfc
               (PESChainInst.racc_rfc hostv true part) (PESChainInst.sysc_rfc hostv true part Hp) E2).
    Qed.
  End RFC.
End Conn.
