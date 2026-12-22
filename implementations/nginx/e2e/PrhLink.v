(** * IV52-IV59: the header processing result and the last two handlers, from their VST contracts

    [HostLink] left two premises about nginx's local code: the contract of
    the relation [PrhR], and the contracts of the User-Agent and
    Proxy-Connection handlers ([SemHost.RestC2]).  [SemPrh] reads the three
    functions off their VST contracts (units [Prh], [Conn], [Uniq]):
    [PrhC], [UaCall], [ProxyCall], and [CallR_c], all six handlers with no
    parameter left.  Here they meet the connection model:

    - [prh_contract_c]: [PrhC] satisfies the contract [lc_prh];
      [prh_total_m]: it answers on the connection model's records;
    - [hand_contract_all], [hand_total_all]: all handlers.  The second is
      for lines whose value does not end in a space ([SemPrh.Trim]), which
      is every line that nginx's header caller stores
      ([IVNgxAgent.value_clean]);
    - [local_contracts_all] (IV58): the five relations of
      [LocalContracts], each read off a VST contract or a Clight
      execution.  Its only premise is about the contents of nginx's hash
      table of headers ([RunTable]).  The premises about single calls are
      in the relations: the environment's part ([SpecPrhCall.Env],
      [HostCall], [CheckC]) and the representation of the memory
      ([SpecPrhCall.Rep], [L] in the handlers' relations);
    - [conn_evidence_all], [conn_profile_all] (IV59): the connection
      model with these five relations.

    As in HandLink.v, a contract read as a relation on calls is a reading
    of partial correctness (row N8h), not a run of the Clight code. *)

Require Import VST.floyd.proofauto.
From Stdlib Require Import List.
From NginxFV Require SpecPrhHeader SpecPrhCall SpecHeadersIn SpecHash SpecRequestLine.
From NginxFV.Prh Require PrhDefs.
From FvHttp Require Bytes Spec NgxReq.
From FvNgxBridge Require ImplDecide PCNgxDecide IVNgxSemCall IVNgxClose IVNgxHand IVNgxPrh.
From FvNgxE2E Require SemHand SemTarget SemHost SemPrh KeepLink HandLink TargetLink HostLink.
Import ListNotations.

Module P := NginxFV.SpecPrhHeader.
Module PC := NginxFV.SpecPrhCall.
Module BP := FvNgxBridge.IVNgxPrh.
Module HL := FvNgxE2E.HandLink.
Module SH := FvNgxE2E.SemHand.
Module CP := FvNgxE2E.SemPrh.
Module HO := FvNgxE2E.HostLink.
Module S := NginxFV.SpecHeadersIn.

(** ** The header processing on the records of the connection model (IV54) *)

Section Prh.
  Import NginxFV.SpecPrhHeader.

  Theorem prh_contract_c : BP.PrhOf CP.PrhC.
  Proof. exact (BP.prh_contract_m CP.PrhCall CP.prh_call). Qed.

  (** On the records of the connection model. *)
  Theorem prh_total_m m ver st : 0 <= m <= Int64.max_unsigned -> 0 <= ver <= Int64.max_unsigned ->
    Z.of_nat (FvHttp.NgxReq.n_ctype st) <= 2 ->
    CP.PrhC (FvNgxBridge.ImplDecide.c_prh_in m ver st) (spec_process_request_header (FvNgxBridge.ImplDecide.c_prh_in m ver st)).
  Proof.
    intros M W C. apply CP.prh_total_c; [split; reflexivity|]. unfold NginxFV.Prh.PrhDefs.prh_in_valid, FvNgxBridge.ImplDecide.c_prh_in.
    cbn [in_server_len in_http_version in_content_length_n in_chunked in_connection_type in_keep_alive_n in_method].
    change Int64.max_unsigned with 18446744073709551615 in *. change Int64.min_signed with (-9223372036854775808).
    change Int64.max_signed with 9223372036854775807. change Int.max_unsigned with 4294967295. lia.
  Qed.
End Prh.

(** The version of an accepted request line is below 2000, and for the
    header lines to be read it is 1000 or more. *)
Definition version_http1 := FvNgxBridge.IVNgxSemCall.version_range.

(** ** The five local relations (IV58, IV59) *)

Section Whole.
  Variable ge : genv.
  Variable on : S.guard -> bool.
  Variable T : NginxFV.SpecHash.table S.target.
  Hypothesis HT : S.RunTable on T.

  Definition HandR_c := HL.HandC (FvNgxE2E.SemHost.HCall CP.Last2) T.

  Theorem hand_contract_all fs o : HandR_c fs o -> o = FvNgxBridge.ImplDecide.t_handle fs.
  Proof. exact (HO.hand_contract_ch on CP.Last2 T CP.last_two HT fs o). Qed.

  Theorem local_contracts_all :
    FvNgxBridge.PCNgxDecide.LocalContracts FvNgxE2E.SemHost.HostLine HandR_c CP.PrhC FvNgxE2E.SemTarget.CTarget
      (FvNgxBridge.IVNgxClose.CloseK (NginxFV.Hnd.KaDefs.KaRun ge)).
  Proof. exact (HO.local_contracts_ch ge on CP.Last2 T CP.last_two HT CP.PrhC prh_contract_c). Qed.

  Definition conn_evidence_all early full hostv := HO.conn_evidence_ch ge on CP.Last2 T CP.last_two HT CP.PrhC prh_contract_c early full hostv.
  Definition conn_profile_all early full hostv := HO.conn_profile_ch ge on CP.Last2 T CP.last_two HT CP.PrhC prh_contract_c early full hostv.
End Whole.

(** The handlers' relation answers on every list of lines whose values do
    not end in a space.  The header caller stores no others
    ([IVNgxAgent.value_clean]). *)
Theorem hand_total_all T fs : Forall (fun f => CP.Trim (HL.H.zline f)) fs -> exists o, HandR_c T fs o.
Proof.
  intros Tr. destruct (S.lines_total CP.CallR_c (HL.H.gDisp T) (fun l => exists f, l = HL.H.zline f /\ CP.Trim l) SH.ct_ok) with
    (ls := map HL.H.zline fs) (s := S.hst0) as [o H].
  - intros h f l s [l' [-> Tl]] J.
    assert (B : Forall SH.is_byte (snd (HL.H.zline l'))).
    { apply Forall_forall. intros z Hz. cbn [HL.H.zline snd] in Hz. apply in_map_iff in Hz as (b & <- & _).
      destruct b; vm_compute; split; congruence. }
    exists (S.call_fun 1001 h f (HL.H.zline l') s). split; [exact (CP.call_total_c h f _ s B Tl J)|].
    destruct h; cbn [S.call_fun].
    + unfold S.call_host. destruct (S.slots s _); [|exact I]. destruct (NginxFV.SpecHost.host_model _); [exact J|exact I].
    + unfold S.call_connection, SH.ct_ok. cbn [S.ctype].
      destruct (NginxFV.SpecConnType.conn_type _) eqn:E; [exact (SH.conn_type_range _ _ E)|exact J].
    + exact J.
    + unfold S.call_unique. destruct (S.slots s f); [exact J|exact I].
    + exact J.
    + exact J.
  - intros k. eexists. reflexivity.
  - apply Forall_forall. intros l Hl. apply in_map_iff in Hl as (f & <- & Hf). exists f. split; [reflexivity|]. exact (proj1 (Forall_forall _ _) Tr f Hf).
  - cbv; split; discriminate.
  - exists (option_map HL.H.nix_of o), o. split; [exact H|reflexivity].
Qed.
