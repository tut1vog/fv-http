(** * PC114, PC119: nginx and HAProxy through one case interface

    [PCEvidKit.Case] packs an implementation-side model with its
    projection, observation, invariant, environment and evidence.  The two
    implementations so far are instances:

    - [ngx_case]: nginx's staged connection [PCNgxConn.IStep] against
      [PCNginxComp.CNStep], under the five local contracts;
    - [hap_case], [hap_case_gave]: HAProxy's staged connection
      [PCHapImpl.IStepH] against [PCHap.HBStep], on [IEnv] and on
      [IGave].

    [hap_case_profile]: the generic [PCEvidKit.case_profile] gives back
    [PCHapImpl.hap_stage_profile]; [ngx_case_conn]: the generic
    [PCEvidKit.case_conforms] gives nginx's conformance to [CNStep].  The
    interface loses nothing on the cases it was abstracted from.

    No axiom. *)
From Stdlib Require Import List ZArith.
From FvHttp Require Import Bytes Spec CompStream CompTrace ReqFwd Pair ReqFwdSp ChainTrace
  INVCore INVEvent PCCore PCChain PCComp PCEvid PCEvidKit PCHap PCEvidHap HapFull PCHapImpl.
From FvNgxBridge Require PCNginxComp PCNgxDecide PCNgxConn PCEvidNginx.
Import ListNotations.

Definition hap_case (hfull : bytes -> bool) : Case hst (option bev) HInitP (HBStep hfull) :=
  {| c_SI := PCHapImpl.ist; c_EI := PCHapImpl.iev; c_init := IInitH; c_step := IStepH hfull; c_lab := ilab;
     c_pi := ipi; c_inv := IInv; c_env := IEnv; c_ev := hap_stage_evidence hfull |}.

Definition hap_case_gave (hfull : bytes -> bool) : Case hst (option bev) HInitP (HBStep hfull) :=
  {| c_SI := PCHapImpl.ist; c_EI := PCHapImpl.iev; c_init := IInitH; c_step := IStepH hfull; c_lab := ilab;
     c_pi := ipi; c_inv := IInv; c_env := IGave; c_ev := hap_stage_evidence_gave hfull |}.

Theorem hap_case_profile hfull :
  ConformsOn PCHapImpl.ist PCHapImpl.iev st bev bev IInitH (IStepH hfull) (obind PCHapImpl.iev (option bev) bev ilab (fun l => l))
    SInit (BStep hap_full_mr) (@Some bev) (fun _ i => IEnv i).
Proof.
  exact (case_profile hst (option bev) HInitP (HBStep hfull) st bev bev SInit (BStep hap_full_mr) (fun l => l) (@Some bev)
           DomH (hap_case hfull) ienv_domh (hap_backend_conforms hfull)).
Qed.

Section Ngx.
  Variable early : bytes -> bytes -> bool.
  Variable HostR : list Z -> PCNgxConn.RL.st -> bool -> Prop.
  Variable HandR : list field -> option PCNgxConn.R.nix -> Prop.
  Variable PrhR : PCNgxConn.P.prh_in -> PCNgxConn.P.prh_out -> Prop.
  Variable TgtR : list Z -> list Z -> Prop.
  Variable CloseR : nat * nat -> PCNgxConn.R.nix -> bool -> Prop.
  Variable full : list Z -> bool.
  Variable hostv : bytes.
  Hypothesis L : PCNgxConn.ND.LocalContracts HostR HandR PrhR TgtR CloseR.

  Definition ngx_case : Case (PCNgxConn.I.kst * PCNgxConn.I.nst) (option nev) PCNgxConn.NC.CNInit
                              (PCNgxConn.NC.CNStep early hostv) :=
    {| c_SI := PCNgxConn.ist; c_EI := PCNgxConn.iev; c_init := PCNgxConn.IInit;
       c_step := PCNgxConn.IStep early HostR HandR PrhR TgtR CloseR full hostv; c_lab := PCNgxConn.lab;
       c_pi := PCNgxConn.pi; c_inv := PCNgxConn.Inv HandR PrhR; c_env := PCNgxConn.Env hostv;
       c_ev := PCNgxConn.ngx_conn_evidence early HostR HandR PrhR TgtR CloseR full hostv L |}.

  Theorem ngx_case_conn :
    ConformsOn PCNgxConn.ist PCNgxConn.iev (PCNgxConn.I.kst * PCNgxConn.I.nst) (option nev) (option nev)
      PCNgxConn.IInit (PCNgxConn.IStep early HostR HandR PrhR TgtR CloseR full hostv) PCNgxConn.lab
      PCNgxConn.NC.CNInit (PCNgxConn.NC.CNStep early hostv) (@Some (option nev)) (fun _ i => PCNgxConn.Env hostv i).
  Proof. exact (case_conforms _ _ _ _ ngx_case). Qed.
End Ngx.
