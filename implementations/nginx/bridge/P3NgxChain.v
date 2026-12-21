(** * P3-IV-B (P3-132 to P3-134, P3-138): nginx's connection and chain in Profile 3.0

    The generic parts are [FvHttp.P3PC] (one component) and
    [FvHttp.P3Chain] (the chain).  This file instantiates them with the
    main line's merged nginx results; it re-proves no PC obligation.

    Layer 1, the nginx component:
    - P3-132 [ngx_conn_p3]: the connection-level implementation
      [PCNgxConn.IStep], through its evidence [PCNgxConn.ngx_conn_evidence]
      and [P3PCNgx.ngx_impl_p3]: its ordered observations on its
      environment [PCNgxConn.Env] are among those of the front-end
      profile [NStep].  The five local relations are the hypothesis [L]
      of the main line (closed there by the caller contracts).
    - P3-133 [ngx_conn_p3_b], [ngx_conn_p3_iff]: the same statement from
      [PCNgxConn.ngx_conn_profile] by [P3PC.conforms_oobs]; on that
      environment PC conformance and P3 ordered inclusion are
      equivalent.  The two paths have the same conclusion and the same
      premises: path B is path A with the PC step taken first.
    - P3-134 [ngx_conn_p3_witness]: the run of [PCNgxConnRun.conn_witness]
      (two client writes, two deliveries, two forwards) as an ordered
      observation of [IStep] on [Env], and so of [NStep]: inputs [1; 1],
      then outputs [4; 4; 6; 6] ([otag]).
    - [n16_close]: a buffer-limit close and an ordinary close have the
      same label ([NClose]); Profile 3.0 does not tell them apart (N16).

    Layer 2, the chain:
    - P3-138 [ngx_any_backend_p3]: nginx's connection model with any back
      end that simulates [BStep mr2], ordered inclusion in the joint
      profile [P3Chain.JProf] on [AllFwdableN]
      ([PCNginxComp.nginx_any_backend]).
    - [conn_backend_p3]: [IStep] with any back-end implementation that
      has [Evidence] against [BStep mr2]: ordered inclusion in [JProf]
      on [Env ∧ Env2] ([P3Chain.evid_sys_oobs]).  The back end's evidence
      is a premise.
    - [conn_hap_p3]: [IStep] with a HAProxy implementation that has
      [Evidence] against [PCHap.HBStep] ([PCEvidNginx.nh_impl_profile]);
      the HAProxy evidence is a premise (PC-III-C).
    - [conn_backend_front]: back from the chain to the front end on the
      same domain ([P3Chain.sys_front]).

    The edge from nginx's C code to [IStep] is the main line's source
    audit (PC81 to PC90: review, not machine proof).  Nothing here
    changes its grade.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec CompStream CompRefine CompTrace ReqFwd Pair ReqFwdSp ChainTrace
  INVCore INVEvent PCCore PCChain PCComp HapFull PCHap PCEvid P3Core P3Compose P3ADec P3Ord P3PC P3Chain.
From FvHttp Require ClosePolicy ChainRun NgxReq.
From NginxFV Require SpecRequestLine SpecPrhHeader.
From FvNgxBridge Require ImplDecide ImplConn PCNginxComp PCEvidNginx PCNgxDecide PCNgxConn PCNgxConnRun P3PCNgx.
Import ListNotations.


Abbreviation xn := (ImplConn.kst * ImplConn.nst)%type.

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

  Abbreviation IStepM := (PCNgxConn.IStep early HostR HandR PrhR TgtR CloseR full hostv).
  Abbreviation olab := (obind PCNgxConn.iev (option nev) nev PCNgxConn.lab (fun l => l)).
  Abbreviation NImpl := (lsp PCNgxConn.IInit IStepM olab P3PCNgx.nio).
  Abbreviation NProf := (lsp SInit (NStep ImplDecide.lim early hostv) (@Some nev) P3PCNgx.nio).

  Lemma conn_ev : Evidence PCNgxConn.ist PCNgxConn.iev xn (option nev) PCNgxConn.IInit IStepM PCNgxConn.lab PCNginxComp.CNInit (PCNginxComp.CNStep early hostv)
    PCNgxConn.pi (PCNgxConn.Inv HandR PrhR) (PCNgxConn.Env hostv).
  Proof. exact (PCNgxConn.ngx_conn_evidence early HostR HandR PrhR TgtR CloseR full hostv L). Qed.

  Lemma conn_dom i : PCNgxConn.Env hostv i -> PCNginxComp.AllFwdableN hostv (PCNgxConn.pi i).
  Proof. intros (Fa & _). exact Fa. Qed.

  (** ** P3-132: path A *)
  Theorem ngx_conn_p3 : OObsLeOn NImpl NProf (PCNgxConn.Env hostv).
  Proof.
    exact (P3PCNgx.ngx_impl_p3 early hostv part Hh Hp PCNgxConn.ist PCNgxConn.iev PCNgxConn.IInit IStepM PCNgxConn.lab PCNgxConn.pi (PCNgxConn.Inv HandR PrhR) (PCNgxConn.Env hostv)
      conn_ev conn_dom).
  Qed.

  (** ** P3-133: path B, and the equivalence *)
  Theorem ngx_conn_p3_b : OObsLeOn NImpl NProf (PCNgxConn.Env hostv).
  Proof. apply conforms_oobs. exact (PCNgxConn.ngx_conn_profile early HostR HandR PrhR TgtR CloseR full hostv L part Hh Hp). Qed.

  Theorem ngx_conn_p3_iff :
    ConformsOn PCNgxConn.ist PCNgxConn.iev st nev nev PCNgxConn.IInit IStepM olab SInit (NStep ImplDecide.lim early hostv) (@Some nev) (fun _ i => PCNgxConn.Env hostv i) <->
    OObsLeOn NImpl NProf (PCNgxConn.Env hostv).
  Proof. exact (P3PCNgx.ngx_impl_p3_iff early hostv PCNgxConn.ist PCNgxConn.iev PCNgxConn.IInit IStepM PCNgxConn.lab (PCNgxConn.Env hostv)). Qed.

  Theorem ngx_conn_safe (Sf : list (nev + nev) -> Prop) : SafeO Sf NProf -> forall h, OObsOn NImpl (PCNgxConn.Env hostv) h -> Sf h.
  Proof. intros Sa h O1. exact (Sa h (ngx_conn_p3 h O1)). Qed.

  (** ** P3-138: the chain *)
  Abbreviation noutN := (nout hostv true part).
  Abbreviation AN := (AloneC (option nev) nev (fun l => l) (PAlone1 nev qwrite noutN)).
  Abbreviation SN := (SyncC (option nev) nev bev (fun l => l) (SyncACB nev bev bev (@Some bev) (PSync nev bev qwrite noutN bin))).
  Abbreviation AB := (AloneCB bev bev (@Some bev) (PAlone2 bev qwrite bin)).

  Section Backend.
    Variable mr2 : mreader request byte.
    Abbreviation JP := (JProf ImplDecide.lim early hostv true part mr2).

    Theorem ngx_any_backend_p3 (SB EB : Type) (InitB : SB -> Prop) (StepB : SB -> EB -> SB -> Prop) (oB : EB -> option bev) RelB :
      ObsFwdSim st bev SB EB bev SInit (BStep mr2) InitB StepB (@Some bev) oB RelB ->
      OObsLeOn (lsp (PCNginxComp.ParNBInit SB InitB) (PCNginxComp.ParNB early hostv part SB EB StepB oB) (PCNginxComp.nb_obs EB oB) jio) JP
        (fun x => PCNginxComp.AllFwdableN hostv (fst x)).
    Proof.
      intros HB. apply conforms_oobs.
      exact (PCNginxComp.nginx_any_backend early hostv part Hh Hp mr2 SB EB InitB StepB oB RelB HB).
    Qed.

    Variables (SI2 EI2 : Type) (InitI2 : SI2 -> Prop) (StepI2 : SI2 -> EI2 -> SI2 -> Prop) (lab2 : EI2 -> option bev).
    Variables (pi2 : SI2 -> st) (Inv2 Env2 : SI2 -> Prop).

    Abbreviation ParIB := (Par PCNgxConn.ist PCNgxConn.iev SI2 EI2 IStepM StepI2
      (AloneI1 PCNgxConn.iev (option nev) PCNgxConn.lab AN) (AloneI2 EI2 bev lab2 AB) (SyncI PCNgxConn.iev (option nev) EI2 bev PCNgxConn.lab lab2 SN)).
    Abbreviation ibobs := (obind (pev PCNgxConn.iev EI2) (pev (option nev) bev) obs
      (lab_par PCNgxConn.iev (option nev) EI2 bev PCNgxConn.lab lab2) (PCNginxComp.nb_obs bev (@Some bev))).

    Theorem conn_backend_p3 :
      Evidence SI2 EI2 st bev InitI2 StepI2 lab2 SInit (BStep mr2) pi2 Inv2 Env2 ->
      OObsLeOn (lsp (ParInit PCNgxConn.ist SI2 PCNgxConn.IInit InitI2) ParIB ibobs jio) JP (fun x => PCNgxConn.Env hostv (fst x) /\ Env2 (snd x)).
    Proof.
      intros E2.
      apply (evid_sys_oobs PCNgxConn.ist PCNgxConn.iev xn (option nev) SI2 EI2 st bev PCNgxConn.IInit IStepM PCNgxConn.lab PCNginxComp.CNInit (PCNginxComp.CNStep early hostv)
        PCNgxConn.pi (PCNgxConn.Inv HandR PrhR) (PCNgxConn.Env hostv) InitI2 StepI2 lab2 SInit (BStep mr2) pi2 Inv2 Env2 AN AB SN
        jst obs obs obs obs JInit (JStepL ImplDecide.lim early hostv true part mr2) (@Some obs) (PCNginxComp.nb_obs bev (@Some bev)) jio
        (fun x => PCNginxComp.AllFwdableN hostv (fst x)) conn_ev E2).
      - intros x (E1 & _). exact (conn_dom _ E1).
      - exact (PCNginxComp.nginx_profile_backend early hostv part Hh Hp mr2).
    Qed.

    (** The same, as PC conformance to the joint profile (for PES). *)
    Theorem conn_backend_conforms :
      Evidence SI2 EI2 st bev InitI2 StepI2 lab2 SInit (BStep mr2) pi2 Inv2 Env2 ->
      ConformsOn (PCNgxConn.ist * SI2) (pev PCNgxConn.iev EI2) jst obs obs (ParInit PCNgxConn.ist SI2 PCNgxConn.IInit InitI2) ParIB ibobs
        JInit (JStepL ImplDecide.lim early hostv true part mr2) (@Some obs) (fun _ x => PCNgxConn.Env hostv (fst x) /\ Env2 (snd x)).
    Proof. intros E2. eapply oobs_conforms; [exact jio_inj|exact (conn_backend_p3 E2)]. Qed.

    Theorem conn_backend_front :
      Evidence SI2 EI2 st bev InitI2 StepI2 lab2 SInit (BStep mr2) pi2 Inv2 Env2 ->
      OObsLeOn (lsp (ParInit PCNgxConn.ist SI2 PCNgxConn.IInit InitI2) ParIB (obind _ obs nev ibobs front) fio)
        (NProfF ImplDecide.lim early hostv) (fun x => PCNgxConn.Env hostv (fst x) /\ Env2 (snd x)).
    Proof. intros E2. exact (sys_front ImplDecide.lim early hostv true part mr2 _ _ _ _ (conn_backend_p3 E2)). Qed.
  End Backend.

  (** HAProxy as the back end; its evidence is the premise PC-III-C works on. *)
  Theorem conn_hap_p3 (hfull : bytes -> bool) (SI2 EI2 : Type) (InitI2 : SI2 -> Prop) (StepI2 : SI2 -> EI2 -> SI2 -> Prop)
      (lab2 : EI2 -> option (option bev)) (pi2 : SI2 -> hst) (Inv2 Env2 : SI2 -> Prop) :
    Evidence SI2 EI2 hst (option bev) InitI2 StepI2 lab2 HInitP (HBStep hfull) pi2 Inv2 Env2 ->
    (forall i, Env2 i -> h_gave (pi2 i) = false) ->
    OObsLeOn (lsp (ParInit PCNgxConn.ist SI2 PCNgxConn.IInit InitI2)
                (PCEvidNginx.ParImpl hostv part PCNgxConn.ist PCNgxConn.iev IStepM PCNgxConn.lab SI2 EI2 StepI2 lab2)
                (PCEvidNginx.nh_impl_obs PCNgxConn.iev PCNgxConn.lab EI2 lab2) jio)
      (JProf ImplDecide.lim early hostv true part hap_full_mr) (fun x => PCNgxConn.Env hostv (fst x) /\ Env2 (snd x)).
  Proof.
    intros E2 D2. apply conforms_oobs.
    exact (PCEvidNginx.nh_impl_profile early hostv part Hh Hp hfull PCNgxConn.ist PCNgxConn.iev PCNgxConn.IInit IStepM PCNgxConn.lab PCNgxConn.pi (PCNgxConn.Inv HandR PrhR)
      (PCNgxConn.Env hostv) SI2 EI2 InitI2 StepI2 lab2 pi2 Inv2 Env2 conn_ev E2 conn_dom D2).
  Qed.
End Conn.

(** ** N16: the two closes carry one label *)
Theorem n16_close : PCNgxConn.lab PCNgxConn.ELimit = PCNgxConn.lab PCNgxConn.EClose.
Proof. reflexivity. Qed.

(** ** P3-134: a non-empty ordered observation *)
Definition otag (x : nev + nev) : nat :=
  match x with
  | inl (NWrite _) => 1 | inl (NAbort _ _) => 2 | inr (NDlv _) => 4 | inr (NFwd _ _) => 6 | inr (NMid _) => 7
  | inr NClose => 8 | inr (NStop _) => 10 | _ => 0
  end.

Definition tobs (t : nat) : list nat :=
  match t with 1 => [1] | 2 => [2] | 4 => [4] | 6 => [6] | 7 => [7] | 8 | 9 => [8] | _ => [] end%nat.

Lemma tag_obs l :
  map otag (map P3PCNgx.nio (proj nev (obind PCNgxConn.iev (option nev) nev PCNgxConn.lab (fun l => l)) l)) = flat_map tobs (map PCNgxConnRun.tag l).
Proof.
  induction l as [|e l IH]; [reflexivity|].
  transitivity (tobs (PCNgxConnRun.tag e) ++ flat_map tobs (map PCNgxConnRun.tag l)); [|reflexivity].
  rewrite <- IH. destruct e; reflexivity.
Qed.

Abbreviation StepW := (PCNgxConn.IStep ClosePolicy.never PCNgxDecide.gHost PCNgxDecide.gHand PCNgxDecide.gPrh PCNgxDecide.gTgt PCNgxDecide.gClose (fun _ => false) ChainRun.hostv_ex).

Theorem ngx_conn_p3_witness : exists h,
  OObsOn (lsp PCNgxConn.IInit StepW (obind PCNgxConn.iev (option nev) nev PCNgxConn.lab (fun l => l)) P3PCNgx.nio) (PCNgxConn.Env ChainRun.hostv_ex) h /\
  OObs (lsp SInit (NStep ImplDecide.lim ClosePolicy.never ChainRun.hostv_ex) (@Some nev) P3PCNgx.nio) h /\
  map otag h = [1; 1; 4; 4; 6; 6]%nat.
Proof.
  destruct PCNgxConnRun.conn_witness as (hh & x & H & Ev & _ & _ & Tg).
  set (h := map P3PCNgx.nio (proj nev (obind PCNgxConn.iev (option nev) nev PCNgxConn.lab (fun l => l)) (evs hh))).
  assert (O1 : OObsOn (lsp PCNgxConn.IInit StepW (obind PCNgxConn.iev (option nev) nev PCNgxConn.lab (fun l => l)) P3PCNgx.nio) (PCNgxConn.Env ChainRun.hostv_ex) h).
  { apply (proj2 (oobson_fintrace _ _ _ _ _ _ _ _ _ _ _)). exists hh, x. split; [exact H|split; [exact Ev|reflexivity]]. }
  exists h. split; [exact O1|split].
  - refine (ngx_conn_p3 ClosePolicy.never PCNgxDecide.gHost PCNgxDecide.gHand PCNgxDecide.gPrh PCNgxDecide.gTgt PCNgxDecide.gClose (fun _ => false) ChainRun.hostv_ex
      ChainRun.part_ex _ _ PCNgxDecide.lc_graph h O1).
    + unfold ChainRun.hostv_ex. cbn. discriminate.
    + intros b. apply app_nil_r.
  - unfold h. rewrite tag_obs, Tg. reflexivity.
Qed.
