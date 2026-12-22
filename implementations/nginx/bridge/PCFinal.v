(** * PC137: the final PC conformance statements read in Profile 3.0

    PC states conformance as finite observation-trace inclusion on a
    domain ([PCCore.ConformsOn]).  Profile 3.0 reads a labelled system as
    an ordered-observation profile ([P3PC.lsp]) and inclusion on a
    domain as [P3PC.OObsLeOn].  [P3PC.conforms_oobs] carries the first to
    the second.  This file applies it to the two implementation-model
    conclusions PC closes with, so that the mapping PC to Profile 3.0 is
    proved for them, not only a candidate:

    - [pcf_ngx_p3]: nginx's staged connection [PCNgxConn.IStep] against
      the nginx component profile read by [P3Chain.fio] (N14);
    - [pcf_nh_p3]: nginx's [IStep] beside HAProxy's [IStepH] against the
      joint profile read by [P3Chain.jio] (P4, the discharged version on
      Env and IGave).
    - [pcf_p3o45]: P3's instance [P3NgxChain.conn_hap_p3], whose HAProxy
      [Evidence] was a premise, with that premise supplied by
      [PCHapImpl.hap_stage_evidence_gave] (P3-O45 in docs/p3-final.md).
    HAProxy alone is [MTHttpHap.hap_p3].

    Nothing new is proved about the implementations: the premises are
    those of the PC theorems (LocalContracts, Hh, Hpart, the
    environments).  The reading is one-way (inclusion); the converse,
    and any equivalence, is not claimed (docs/pc-final.md PC137, PC138).
    No axiom. *)
From Stdlib Require Import List ZArith.
From FvHttp Require Import Bytes Spec CompStream CompTrace ReqFwd Pair ReqFwdSp ChainTrace
  INVCore INVEvent PCCore PCChain PCComp PCEvid PCHap HapFull PCHapImpl P3PC.
From FvHttp Require P3Chain.
From FvNgxBridge Require ImplDecide PCNgxConn PCEvidNginx PCNgxHapStage P3NgxChain.
Import ListNotations.

Section Final.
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

  Theorem pcf_ngx_p3 :
    OObsLeOn
      (lsp PCNgxConn.IInit
         (PCNgxConn.IStep early HostR HandR PrhR TgtR CloseR full hostv)
         (obind PCNgxConn.iev (option nev) nev PCNgxConn.lab (fun l => l)) P3Chain.fio)
      (lsp SInit (NStep PCEvidNginx.I.D.lim early hostv) (@Some nev) P3Chain.fio)
      (PCNgxConn.Env hostv).
  Proof.
    apply conforms_oobs.
    exact (PCNgxConn.ngx_conn_profile early HostR HandR PrhR TgtR CloseR full hostv L part Hh Hpart).
  Qed.

  Theorem pcf_nh_p3 :
    OObsLeOn
      (lsp (ParInit PCNgxConn.ist PCHapImpl.ist PCNgxConn.IInit IInitH)
         (PCEvidNginx.ParImpl hostv part PCNgxConn.ist PCNgxConn.iev
            (PCNgxConn.IStep early HostR HandR PrhR TgtR CloseR full hostv) PCNgxConn.lab
            PCHapImpl.ist PCHapImpl.iev (IStepH hfull) ilab)
         (PCEvidNginx.nh_impl_obs PCNgxConn.iev PCNgxConn.lab PCHapImpl.iev ilab) P3Chain.jio)
      (lsp JInit (JStepL PCEvidNginx.I.D.lim early hostv true part hap_full_mr) (@Some obs) P3Chain.jio)
      (fun x => PCNgxConn.Env hostv (fst x) /\ IGave (snd x)).
  Proof.
    apply conforms_oobs.
    exact (PCNgxHapStage.nh_stage_profile_dis early HostR HandR PrhR TgtR CloseR full hostv part hfull L Hh Hpart).
  Qed.

  (** P3-O45: substitute the HAProxy staged evidence on [IGave] into
      P3's chain instance, so its [Evidence] premise is discharged. *)
  Theorem pcf_p3o45 :
    OObsLeOn
      (lsp (ParInit PCNgxConn.ist PCHapImpl.ist PCNgxConn.IInit IInitH)
         (PCEvidNginx.ParImpl hostv part PCNgxConn.ist PCNgxConn.iev
            (PCNgxConn.IStep early HostR HandR PrhR TgtR CloseR full hostv) PCNgxConn.lab
            PCHapImpl.ist PCHapImpl.iev (IStepH hfull) ilab)
         (PCEvidNginx.nh_impl_obs PCNgxConn.iev PCNgxConn.lab PCHapImpl.iev ilab) P3Chain.jio)
      (P3Chain.JProf ImplDecide.lim early hostv true part hap_full_mr)
      (fun x => PCNgxConn.Env hostv (fst x) /\ IGave (snd x)).
  Proof.
    exact (P3NgxChain.conn_hap_p3 early HostR HandR PrhR TgtR CloseR full hostv part Hh Hpart L hfull
      _ _ _ _ _ _ _ _ (hap_stage_evidence_gave hfull) (fun i G => G)).
  Qed.
End Final.
