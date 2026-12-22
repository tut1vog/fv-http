(** * IV39, IV40: the request target from the VST contract, with [HandR] and [CloseR]

    [IVNgxTarget.target_contract] (bridge/) is about the model
    [SpecRequestLine.parse].  [SemTarget] reads the target off the
    postcondition of [ngx_http_parse_request_line]'s proof (unit [RL]):
    [CTarget], with no reference reader.  Here:

    - [c_target_of]: [CTarget] is [TargetP], so [t_target];
    - [local_contracts_ct], [conn_evidence_ct], [conn_profile_ct]: with
      [HandLink] and [KeepLink], what is left to assume of nginx's local
      code: the Host check and the header processing result as relations,
      the three header handlers without a proof, and the hash table.

    As in HandLink.v, a contract read as a relation on calls is a reading
    of partial correctness (row N8h), not a run of the Clight code. *)

Require Import VST.floyd.proofauto.
From Stdlib Require Import List.
From NginxFV Require SpecRequestLine SpecProcessLine SpecTarget.
From FvHttp Require Bytes Spec NgxReq.
From FvNgxBridge Require ImplDecide PCNgxDecide IVNgxHand IVNgxTarget.
From FvNgxE2E Require SemHand SemTarget KeepLink HandLink.
Import ListNotations.

Module RL := NginxFV.SpecRequestLine.
Module TG := FvNgxBridge.IVNgxTarget.
Module D := FvNgxBridge.ImplDecide.
Module HL := FvNgxE2E.HandLink.
Module SH := FvNgxE2E.SemHand.
Module CT := FvNgxE2E.SemTarget.
Module H := FvNgxBridge.IVNgxHand.

(** ProgramTarget(s, t) gives t = t_target(s). *)
Theorem c_target_of : TG.TargetOf CT.CTarget.
Proof. intros sz t H. exact (TG.target_contract sz t (CT.c_target sz t H)). Qed.

(** ** IV39: with the header handlers and the close decision *)

Section Whole.
  Variable ge : genv.
  Variable on : HL.S.guard -> bool.
  Variable Rest : HL.S.CallR.
  Variable T : NginxFV.SpecHash.table HL.S.target.
  Hypothesis HRest : SH.RestC Rest.
  Hypothesis HT : HL.S.RunTable on T.
  Variable HostR : list Z -> RL.st -> bool -> Prop.
  Variable PrhR : FvNgxBridge.IVNgxClose.P.prh_in -> FvNgxBridge.IVNgxClose.P.prh_out -> Prop.
  Hypothesis Lhost : forall s st b, HostR s st b -> b = D.c_host_ok s st.
  Hypothesis Lprh : forall i o, PrhR i o -> o = FvNgxBridge.IVNgxClose.P.spec_process_request_header i.

  (** Three of the five relations are read off VST contracts or Clight
      executions; the premises left are the two above and those of
      [HandLink] ([RestC], [RunTable]). *)
  Theorem local_contracts_ct :
    FvNgxBridge.PCNgxDecide.LocalContracts HostR (HL.HandC Rest T) PrhR CT.CTarget
      (FvNgxBridge.IVNgxClose.CloseK (NginxFV.Hnd.KaDefs.KaRun ge)).
  Proof. exact (HL.local_contracts_c ge on Rest T HRest HT HostR PrhR CT.CTarget Lhost Lprh c_target_of). Qed.

  Definition conn_evidence_ct early full hostv :=
    HL.conn_evidence_c ge on Rest T HRest HT early HostR PrhR CT.CTarget full hostv Lhost Lprh c_target_of.
  Definition conn_profile_ct early full hostv :=
    HL.conn_profile_c ge on Rest T HRest HT early HostR PrhR CT.CTarget full hostv Lhost Lprh c_target_of.
End Whole.
