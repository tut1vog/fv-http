(** * PC109: nginx's staged connection in front of HAProxy's staged
    connection

    [PCEvidNginx.nh_impl_profile] takes two implementations, each with
    [PCEvid.Evidence] against its connection model ([CNStep] for nginx,
    [HBStep] for HAProxy), and gives conformance of their parallel
    composition to the two-hop profile [JStepL].  Here both are the
    staged implementation-side models:

    - nginx: [PCNgxConn.IStep] with [PCNgxConn.ngx_conn_evidence] (PC72–
      PC79), conditional on the local contracts of nginx's own calls
      ([PCNgxDecide.LocalContracts]);
    - HAProxy: [PCHapImpl.IStepH] with [PCHapImpl.hap_stage_evidence]
      (PC107), whose stage calls are [PCHapStage.scall]; that HAProxy's C
      stage functions are [scall] is H8a–H8g, not proved here.

    [nh_stage_profile]: the pair conforms to [JStepL] on the runs where
    nginx's environment ([PCNgxConn.Env]: committed requests forwardable,
    connection total within the chunked parser's bound) and HAProxy's
    ([PCHapImpl.IEnv]: what HAProxy received is [qw_ok], it never gave
    up) hold.  [nh_stage_profile_dis] (PC-F22): the [qw_ok] half of
    [IEnv] is discharged, as [PCNginxHap.nh_domh] does for the models:
    the HAProxy side needs only [IGave] (it never gave up), which stays a
    restriction, not a discharged premise (H10, H14b, H15 in
    docs/pc-evidence.tsv).

    No axiom. *)
From Stdlib Require Import List ZArith.
From FvHttp Require Import Bytes Spec CompStream CompTrace ReqFwd Pair ReqFwdSp ChainTrace
  INVCore INVEvent PCCore PCChain PCComp PCEvid PCHap HapFull PCHapImpl.
From FvNgxBridge Require PCNgxConn PCEvidNginx.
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

  Abbreviation StepN := (PCNgxConn.IStep early HostR HandR PrhR TgtR CloseR full hostv).
  Abbreviation StepH := (IStepH hfull).

  Theorem nh_stage_profile :
    ConformsOn (PCNgxConn.ist * PCHapImpl.ist) (pev PCNgxConn.iev PCHapImpl.iev) jst obs obs
      (ParInit PCNgxConn.ist PCHapImpl.ist PCNgxConn.IInit IInitH)
      (PCEvidNginx.ParImpl hostv part PCNgxConn.ist PCNgxConn.iev StepN PCNgxConn.lab PCHapImpl.ist PCHapImpl.iev StepH ilab)
      (PCEvidNginx.nh_impl_obs PCNgxConn.iev PCNgxConn.lab PCHapImpl.iev ilab) JInit
      (JStepL PCEvidNginx.I.D.lim early hostv true part hap_full_mr) (@Some obs)
      (fun _ x => PCNgxConn.Env hostv (fst x) /\ IEnv (snd x)).
  Proof.
    exact (PCEvidNginx.nh_impl_profile early hostv part Hh Hpart hfull
             PCNgxConn.ist PCNgxConn.iev PCNgxConn.IInit StepN PCNgxConn.lab PCNgxConn.pi (PCNgxConn.Inv HandR PrhR) (PCNgxConn.Env hostv)
             PCHapImpl.ist PCHapImpl.iev IInitH StepH ilab ipi IInv IEnv
             (PCNgxConn.ngx_conn_evidence early HostR HandR PrhR TgtR CloseR full hostv L)
             (hap_stage_evidence hfull)
             (fun i Ei => proj1 Ei) (fun i Ei => proj2 Ei)).
  Qed.

  (** PC-F22: the [qw_ok] half of [IEnv] is discharged in the
      composition: [nh_impl_profile] needs only [h_gave = false] of the
      HAProxy side, so [IGave] is enough. *)
  Theorem nh_stage_profile_dis :
    ConformsOn (PCNgxConn.ist * PCHapImpl.ist) (pev PCNgxConn.iev PCHapImpl.iev) jst obs obs
      (ParInit PCNgxConn.ist PCHapImpl.ist PCNgxConn.IInit IInitH)
      (PCEvidNginx.ParImpl hostv part PCNgxConn.ist PCNgxConn.iev StepN PCNgxConn.lab PCHapImpl.ist PCHapImpl.iev StepH ilab)
      (PCEvidNginx.nh_impl_obs PCNgxConn.iev PCNgxConn.lab PCHapImpl.iev ilab) JInit
      (JStepL PCEvidNginx.I.D.lim early hostv true part hap_full_mr) (@Some obs)
      (fun _ x => PCNgxConn.Env hostv (fst x) /\ IGave (snd x)).
  Proof.
    exact (PCEvidNginx.nh_impl_profile early hostv part Hh Hpart hfull
             PCNgxConn.ist PCNgxConn.iev PCNgxConn.IInit StepN PCNgxConn.lab PCNgxConn.pi (PCNgxConn.Inv HandR PrhR) (PCNgxConn.Env hostv)
             PCHapImpl.ist PCHapImpl.iev IInitH StepH ilab ipi IInv IGave
             (PCNgxConn.ngx_conn_evidence early HostR HandR PrhR TgtR CloseR full hostv L)
             (hap_stage_evidence_gave hfull)
             (fun i Ei => proj1 Ei) (fun i G => G)).
  Qed.
End NH.
