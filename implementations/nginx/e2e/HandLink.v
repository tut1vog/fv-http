(** * IV24, IV25, IV28: nginx's header handlers, VST contracts and connection model in one kernel

    [IVNgxHand] (bridge/) proves [HandP Call Disp fs o -> o = t_handle fs]
    from one contract per handler call.  [SemHand] reads three of the six
    calls off the VST proofs of the handlers (units [Uniq] and [Conn]):
    [UniqueCall], [ConnCall], [LineCall], and [c_contracts].  Here the two
    meet:

    - [hand_contract_c]: with those calls, the static table's contents in
      the hash table ([RunTable]) and the contracts of the three handlers
      without a proof here (host, User-Agent, Proxy-Connection), [HandP]
      is in the graph of [t_handle]; [hand_total_c]: it answers on every
      list of lines when those three do;
    - [local_contracts_c]: the five local contracts with this [HandR] and
      with [KeepLink]'s close decision.

    As in e2e/Link.v, a contract read as a relation on calls is a reading
    of partial correctness (row N8h), not a run of the Clight code. *)

Require Import VST.floyd.proofauto.
From Stdlib Require Import List.
From NginxFV Require SpecHeadersIn SpecConnType SpecHash.
From NginxFV.Hnd Require KaDefs.
From FvHttp Require Bytes Spec.
From FvHttp Require NgxReq.
From FvNgxBridge Require ImplDecide PCNgxDecide IVNgxClose IVNgxHand.
From FvNgxE2E Require SemKeep SemHand KeepLink.
Import ListNotations.

Module S := NginxFV.SpecHeadersIn.
Module H := FvNgxBridge.IVNgxHand.
Module SH := FvNgxE2E.SemHand.

(** ProgramHandleAll(fs, o) gives o = t_handle(fs). *)
Theorem hand_contract_c on Rest T : SH.RestC Rest -> S.RunTable on T ->
  forall fs o, H.HandP (SH.CCall Rest) (H.gDisp T) fs o -> o = FvNgxBridge.ImplDecide.t_handle fs.
Proof. intros A R. exact (H.hand_contract on _ _ (SH.c_contracts on Rest T A R)). Qed.

(** Non-vacuity: with the function models for [Rest] there is an answer
    on every list of lines. *)
Theorem hand_total_c ver T fs : exists o, H.HandP (SH.CCall (H.gCall ver)) (H.gDisp T) fs o.
Proof.
  apply (H.handp_total _ _ SH.ct_ok); [| |cbv; split; discriminate].
  - intros h f l s J. exists (S.call_fun ver h f (H.zline l) s).
    assert (B : Forall SH.is_byte (snd (H.zline l))).
    { apply Forall_forall. intros z Hz. cbn [H.zline snd] in Hz. apply in_map_iff in Hz as (b & <- & _).
      destruct b; vm_compute; split; congruence. }
    split.
    + destruct h; cbn [SH.CCall S.call_fun]; try reflexivity.
      * exact (SH.conn_call_total f _ s B J).
      * exact (SH.unique_call_total f _ s).
      * exact (SH.line_call_total f _ s).
    + destruct h; cbn [S.call_fun].
      * unfold S.call_host. destruct (S.slots s _); [|exact I]. destruct (NginxFV.SpecHost.host_model _); [exact J|exact I].
      * unfold S.call_connection, SH.ct_ok. cbn [S.ctype].
        destruct (NginxFV.SpecConnType.conn_type _) eqn:E; [exact (SH.conn_type_range _ _ E)|exact J].
      * unfold S.call_proxy_connection. destruct (2000 <=? ver); [exact I|exact J].
      * unfold S.call_unique. destruct (S.slots s f); [exact J|exact I].
      * exact J.
      * exact J.
  - intros k. eexists. reflexivity.
Qed.

(** ** IV29: with the close decision of [KeepLink] *)

Section Whole.
  Variable ge : genv.
  Variable on : S.guard -> bool.
  Variable Rest : S.CallR.
  Variable T : NginxFV.SpecHash.table S.target.
  Hypothesis HRest : SH.RestC Rest.
  Hypothesis HT : S.RunTable on T.

  Definition HandC : list FvHttp.Spec.field -> option FvHttp.NgxReq.nix -> Prop := H.HandP (SH.CCall Rest) (H.gDisp T).

  Definition local_contracts_c HostR PrhR TgtR :=
    H.local_contracts_h on (SH.CCall Rest) (H.gDisp T) (NginxFV.Hnd.KaDefs.KaRun ge) HostR PrhR TgtR
      (SH.c_contracts on Rest T HRest HT) (FvNgxE2E.SemKeep.keepalive_of ge).

  (** The evidence and the profile of the connection model, with [HandR]
      and [CloseR] both from the program side. *)
  Definition conn_evidence_c early HostR PrhR TgtR full hostv Lhost :=
    FvNgxE2E.KeepLink.conn_evidence ge early HostR HandC PrhR TgtR full hostv Lhost (hand_contract_c on Rest T HRest HT).
  Definition conn_profile_c early HostR PrhR TgtR full hostv Lhost :=
    FvNgxE2E.KeepLink.conn_profile ge early HostR HandC PrhR TgtR full hostv Lhost (hand_contract_c on Rest T HRest HT).
End Whole.
