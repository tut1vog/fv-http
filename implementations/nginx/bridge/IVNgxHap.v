(** * IV-I (IV04, IV08, IV09): nginx's and HAProxy's implementation
    models composed, with the PES guarantees on hop 2 (PES-O50-4)

    [PCNgxHapStage.nh_stage_profile_dis] says that nginx's staged
    connection [PCNgxConn.IStep] beside HAProxy's [PCHapImpl.IStepH]
    conforms to the chain [JStepL ... hap_full_mr] on
    [PCNgxConn.Env /\ IGave].  That is, term for term, the [ConformsOn]
    premise of [PESChain.pes140_impl] at

      SI := PCNgxConn.ist * PCHapImpl.ist
      EI := pev PCNgxConn.iev PCHapImpl.iev
      InitI, StepI := ParInit ..., PCEvidNginx.ParImpl ...
      lab := PCEvidNginx.nh_impl_obs ...
      Dom := fun _ x => Env hostv (fst x) /\ IGave (snd x)
      lim, buffering, mr2, Rb := ImplDecide.lim, true, hap_full_mr, R_hap

    (IV04; the instantiation below is checked by Rocq's typing, with no
    conversion lemma).

    - [nh_pes_cond]: the instance with [pes140_impl]'s own remaining
      premises kept: any [KA], any reference reader [B] with [RAcc] and
      [SysC].  Only the three premises on HAProxy's reader are supplied.
    - [nh_pes]: the same with those premises discharged by
      [IVHapPES] ([KA_s] on every forward, [B_s]).  What is left is what
      [nh_stage_profile_dis] itself needs: nginx's local contracts [L],
      [hostv <> []], [part] concatenating back, nginx's [Env] and
      HAProxy's [IGave].  It also gives that the observation is one of
      the reference two-sided system [JSys Wc B_s].
    - [nh_pes_witness]: on the run of
      [PCNgxHapStageRun.nh_stage_witness_dis] all premises hold together
      and the observation has two forwards and two back-end commits, so
      [nh_pes] is not vacuous there.
    - [nh_pes_excludes]: the conclusion is not true of every
      observation: a commit with no forward violates it.

    Three levels, kept apart: this is about the implementation *models*
    [IStep], [IStepH].  That nginx's and HAProxy's C code runs as them is
    a source audit (docs/pc-nginx-audit.md, docs/pc-haproxy-audit.md),
    not a machine proof; nothing here runs a real server.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec CompStream CompTrace ReqFwd Pair ReqFwdSp ChainTrace
  INVCore INVEvent PCCore PCChain PCComp PCEvid PCHap HapFull PCHapImpl P3Core P3Ord.
From FvHttp Require RelayClose ChainRun P3Embed PESObs PESSys PESCorr PESChain PESChainInst IVHapPES.
From FvNgxBridge Require ImplDecide PCNgxDecide PCNgxConn PCEvidNginx PCNgxConnRun PCNgxHapStage PCNgxHapStageRun.
Import ListNotations.

Section NH.
  Variable early : bytes -> bytes -> bool.
  Variable HostR : list Z -> PCNgxConn.RL.st -> bool -> Prop.
  Variable HandR : list field -> option PCNgxConn.R.nix -> Prop.
  Variable PrhR : PCNgxConn.P.prh_in -> PCNgxConn.P.prh_out -> Prop.
  Variable TgtR : list Z -> list Z -> Prop.
  Variable CloseR : nat * nat -> PCNgxConn.R.nix -> bool -> Prop.
  Variable full : list Z -> bool.
  Variable hostv : bytes.
  Variable part : bytes -> list bytes.
  Variable hfull : bytes -> bool.
  Hypothesis L : PCNgxConn.ND.LocalContracts HostR HandR PrhR TgtR CloseR.
  Hypothesis Hh : hostv <> [].
  Hypothesis Hpart : forall b, concat (part b) = b.

  Local Abbreviation StepN := (PCNgxConn.IStep early HostR HandR PrhR TgtR CloseR full hostv).
  Local Abbreviation InitJ := (ParInit PCNgxConn.ist PCHapImpl.ist PCNgxConn.IInit IInitH).
  Local Abbreviation StepJ := (PCEvidNginx.ParImpl hostv part PCNgxConn.ist PCNgxConn.iev StepN PCNgxConn.lab
                                 PCHapImpl.ist PCHapImpl.iev (IStepH hfull) ilab).
  Local Abbreviation obsJ := (PCEvidNginx.nh_impl_obs PCNgxConn.iev PCNgxConn.lab PCHapImpl.iev ilab).
  Local Abbreviation peso := (fun hh : list (tr (PCNgxConn.ist * PCHapImpl.ist) (pev PCNgxConn.iev PCHapImpl.iev)) =>
                                PESChain.pesh (INVEvent.proj obs obsJ (evs hh))).
  Local Abbreviation WcM := (PESChain.Wc hostv true part).

  (** ** IV08: the conditional instance *)
  Theorem nh_pes_cond KA (B : P3Embed.HP3) Rr Lw prof b :
    PESCorr.RAcc B (PESChain.P2c hostv true part KA) (PESChain.mu hostv true part) Rr ->
    PESObs.SysC WcM B Lw prof b ->
    forall hh c, HReach _ _ InitJ StepJ hh c -> PCNgxConn.Env hostv (fst c) -> IGave (snd c) ->
      Forall (fun q => KA (PESChain.fwdf hostv true part q)) (ins (peso hh)) ->
      PESSys.GuarE WcM (peso hh) /\ PESSys.CausalE (peso hh).
  Proof.
    intros Ra Sc hh c H En G Kt.
    exact (PESChain.pes140_impl ImplDecide.lim early hostv true part hap_full_mr KA R_hap
             (IVHapPES.br_faithful _ _ IVHapPES.hap_reader) (IVHapPES.br_stable _ _ IVHapPES.hap_reader)
             (IVHapPES.br_view _ _ IVHapPES.hap_reader)
             InitJ StepJ obsJ (fun _ x => PCNgxConn.Env hostv (fst x) /\ IGave (snd x)) B Rr Lw prof b
             (PCNgxHapStage.nh_stage_profile_dis early HostR HandR PrhR TgtR CloseR full hostv part hfull L Hh Hpart)
             Ra Sc hh c H (conj En G) Kt).
  Qed.

  (** ** IV08: with [KA], [RAcc] and [SysC] discharged *)
  Theorem nh_pes hh c : HReach _ _ InitJ StepJ hh c -> PCNgxConn.Env hostv (fst c) -> IGave (snd c) ->
    OObs (PESSys.JSys WcM PESChainInst.B_s) (peso hh) /\ PESSys.GuarE WcM (peso hh) /\ PESSys.CausalE (peso hh).
  Proof.
    intros H En G.
    exact (IVHapPES.chain_impl_pes ImplDecide.lim early hostv true part Hpart hap_full_mr R_hap IVHapPES.hap_reader
             InitJ StepJ obsJ (fun _ x => PCNgxConn.Env hostv (fst x) /\ IGave (snd x))
             (PCNgxHapStage.nh_stage_profile_dis early HostR HandR PrhR TgtR CloseR full hostv part hfull L Hh Hpart)
             hh c H (conj En G)).
  Qed.
End NH.

(** ** IV09: the premises hold together on a run with commits *)
Local Abbreviation hv := ChainRun.hostv_ex.
Local Abbreviation pt := ChainRun.part_ex.
Local Abbreviation obsW := (PCEvidNginx.nh_impl_obs PCNgxConn.iev PCNgxConn.lab PCHapImpl.iev ilab).
Local Abbreviation pesw := (fun hh : list (tr (PCNgxConn.ist * PCHapImpl.ist) (pev PCNgxConn.iev PCHapImpl.iev)) =>
                              PESChain.pesh (INVEvent.proj obs obsW (evs hh))).

Definition io_count : option (nat * nat) :=
  match PCNgxHapStageRun.jrun_ex with
  | Some (h, _) => Some (length (ins (pesw h)), length (outs (pesw h)))
  | None => None
  end.

Lemma io_count_ex : io_count = Some (2, 2).
Proof. vm_compute. reflexivity. Qed.

Theorem nh_pes_witness hfull : exists h x,
  HReach _ _ (ParInit PCNgxConn.ist PCHapImpl.ist PCNgxConn.IInit IInitH)
    (PCEvidNginx.ParImpl hv pt PCNgxConn.ist PCNgxConn.iev
       (PCNgxConn.IStep RelayClose.never PCNgxDecide.gHost PCNgxDecide.gHand PCNgxDecide.gPrh PCNgxDecide.gTgt PCNgxDecide.gClose
          (fun _ => false) hv) PCNgxConn.lab PCHapImpl.ist PCHapImpl.iev (IStepH hfull) ilab) h x /\
  (PCNgxConn.Env hv (fst x) /\ IGave (snd x)) /\
  PCNgxDecide.LocalContracts PCNgxDecide.gHost PCNgxDecide.gHand PCNgxDecide.gPrh PCNgxDecide.gTgt PCNgxDecide.gClose /\
  length (ins (pesw h)) = 2 /\ length (outs (pesw h)) = 2 /\
  OObs (PESSys.JSys (PESChain.Wc hv true pt) PESChainInst.B_s) (pesw h) /\
  PESSys.GuarE (PESChain.Wc hv true pt) (pesw h) /\ PESSys.CausalE (pesw h).
Proof.
  destruct PCNgxHapStageRun.jrun_ex_some as (h & x & E). exists h, x.
  pose proof (PCNgxHapStageRun.run_reach hfull h x E) as H.
  pose proof io_count_ex as C. unfold io_count in C. rewrite E in C. injection C as Ci Co.
  pose proof PCNgxHapStageRun.summ_j_ex as K. rewrite E in K. unfold PCNgxHapStageRun.summ_j in K.
  injection K as Fa Hm _ _ _ G _ _. rewrite forallb_forall in Fa. apply Z.leb_le in Hm.
  assert (En : PCNgxConn.Env hv (fst x))
    by (split; [intros q Hq; exact (PCNgxConnRun.fwdable_b_ok q (Fa q Hq))|exact Hm]).
  split; [exact H|]. split; [exact (conj En G)|]. split; [exact PCNgxDecide.lc_graph|].
  split; [exact Ci|]. split; [exact Co|].
  refine (nh_pes RelayClose.never PCNgxDecide.gHost PCNgxDecide.gHand PCNgxDecide.gPrh PCNgxDecide.gTgt PCNgxDecide.gClose
            (fun _ => false) hv pt hfull PCNgxDecide.lc_graph _ (fun b => app_nil_r b) h x H En G).
  discriminate.
Qed.

(** The guarantees exclude something: a back-end commit with no forward
    satisfies neither. *)
Theorem nh_pes_excludes hostv part v :
  ~ PESSys.GuarE (PESChain.Wc hostv true part) [inr v] /\ ~ PESSys.CausalE (X := request) [inr v].
Proof.
  split.
  - intros (os & (s & _ & R) & P). inversion R; subst. destruct P as (k & Lk & F). cbn in Lk.
    destruct k; [|lia]. inversion F.
  - intros C. specialize (C 1). cbn in C. lia.
Qed.
