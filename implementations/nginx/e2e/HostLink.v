(** * IV43-IV49: the Host check and the Host handler from their VST contracts

    [IVNgxHost.host_contract] (bridge/) is about a relation [V] of the
    answers of [ngx_http_validate_host], and [HandLink] leaves the calls of
    [ngx_http_process_host] to a premise.  [SemHost] reads both off the VST
    contracts (units [Host], [RL] and [PHost]): [CheckC], [HostLine] and
    [HostCall].  Here they meet the connection model:

    - [host_line_of]: [HostLine] satisfies [HostR]'s contract;
    - [hand_contract_ch]: [HandLink]'s theorem with the Host handler;
    - [local_contracts_ch], [conn_evidence_ch], [conn_profile_ch] (IV49):
      with [KeepLink], [HandLink] and [TargetLink].  Premises left about
      nginx's local code: the header processing result ([PrhR]), the
      User-Agent and Proxy-Connection handlers, the hash table.

    Premises about the environment, stated in the relations and not about
    names: no answer is read off a call that found no memory
    ([NGX_ERROR] of [ngx_http_validate_host]) or no virtual server
    ([ngx_http_set_virtual_server]); there nginx closes the request, and
    the step model has no such step (rows N8d3, N8i7; docs/iv-v5.md).

    As in HandLink.v, a contract read as a relation on calls is a reading
    of partial correctness (row N8h), not a run of the Clight code. *)

Require Import VST.floyd.proofauto.
From Stdlib Require Import List.
From NginxFV Require SpecHost SpecRequestLine SpecProcessLine SpecHostCheck SpecProcessHost SpecHeadersIn.
From FvHttp Require Bytes Spec NgxReq.
From FvNgxBridge Require ImplDecide PCNgxDecide IVNgxHand IVNgxTarget IVNgxHost.
From FvNgxE2E Require SemHand SemTarget SemHost KeepLink HandLink TargetLink.
Import ListNotations.

Module HB := FvNgxBridge.IVNgxHost.
Module HL := FvNgxE2E.HandLink.
Module SH := FvNgxE2E.SemHand.
Module CH := FvNgxE2E.SemHost.
Module S := NginxFV.SpecHeadersIn.

(** IV48: the contract of [HostR]. *)
Theorem host_line_of : HB.HostOf CH.HostLine.
Proof. intros sz m b H. exact (HB.host_contract CH.CheckC CH.check_contract sz m b (CH.host_line sz m b H)). Qed.

(** ** With the other handlers, the target and the close decision (IV49) *)

Theorem hand_contract_ch on Rest T : CH.RestC2 Rest -> S.RunTable on T ->
  forall fs o, HL.H.HandP (SH.CCall (CH.HCall Rest)) (HL.H.gDisp T) fs o -> o = FvNgxBridge.ImplDecide.t_handle fs.
Proof. intros A R. exact (HL.hand_contract_c on (CH.HCall Rest) T (CH.hcall_rest Rest A) R). Qed.

Section Whole.
  Variable ge : genv.
  Variable on : S.guard -> bool.
  Variable Rest : S.CallR.
  Variable T : NginxFV.SpecHash.table S.target.
  Hypothesis HRest : CH.RestC2 Rest.
  Hypothesis HT : S.RunTable on T.
  Variable PrhR : FvNgxBridge.IVNgxClose.P.prh_in -> FvNgxBridge.IVNgxClose.P.prh_out -> Prop.
  Hypothesis Lprh : forall i o, PrhR i o -> o = FvNgxBridge.IVNgxClose.P.spec_process_request_header i.

  (** Four of the five relations are read off VST contracts or Clight
      executions. *)
  Theorem local_contracts_ch :
    FvNgxBridge.PCNgxDecide.LocalContracts CH.HostLine (HL.HandC (CH.HCall Rest) T) PrhR FvNgxE2E.SemTarget.CTarget
      (FvNgxBridge.IVNgxClose.CloseK (NginxFV.Hnd.KaDefs.KaRun ge)).
  Proof.
    exact (FvNgxE2E.TargetLink.local_contracts_ct ge on (CH.HCall Rest) T (CH.hcall_rest Rest HRest) HT CH.HostLine PrhR host_line_of Lprh).
  Qed.

  Definition conn_evidence_ch early full hostv :=
    FvNgxE2E.TargetLink.conn_evidence_ct ge on (CH.HCall Rest) T (CH.hcall_rest Rest HRest) HT CH.HostLine PrhR host_line_of Lprh early full hostv.
  Definition conn_profile_ch early full hostv :=
    FvNgxE2E.TargetLink.conn_profile_ct ge on (CH.HCall Rest) T (CH.hcall_rest Rest HRest) HT CH.HostLine PrhR host_line_of Lprh early full hostv.
End Whole.
