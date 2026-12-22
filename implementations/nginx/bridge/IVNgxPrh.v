(** * IV52-IV54, IV58: the header processing result between the handlers and the decision

    [SpecPrhCall] (model/) relates the record of a call of
    [ngx_http_process_request_header] to the record the connection model
    asks for.  Here:

    - [AtHeaders s m ver x]: the record [x] of the call is what the
      handlers left in [headers_in] ([s], the state of [SpecHeadersIn]),
      with the method code [m], the version [ver], and the values of
      [ngx_http_alloc_request] in the two fields that no handler writes
      ([content_length_n] = -1, [chunked] = 0);
    - [handed_over]: then [x] represents [c_prh_in m ver st], for the [st]
      that the handlers' relation [HandP] answers.  So the premise [Rep]
      of [PrhP] is about the memory between the two functions, not about
      the decision;
    - [PrhOf]: the contract [lc_prh] as an interface, for the results that
      take the relation as a parameter; [prh_contract_m]: [PrhP PCall]
      satisfies it;
    - [local_contracts_p]: the five local contracts, each from a contract
      of single calls.

    No axiom. *)
From Stdlib Require Import String.
From Stdlib Require Import List ZArith Lia Bool.
From compcert.lib Require Import Integers.
From FvHttp Require Import Bytes Spec NgxReq.
From NginxFV Require SpecPrhHeader SpecPrhCall SpecHeadersIn SpecHostCheck.
From FvNgxBridge Require ImplDecide BridgePrh PCNgxDecide IVNgxClose IVNgxHand IVNgxTarget IVNgxHost.
Import ListNotations.
Local Open Scope Z_scope.

Module P := NginxFV.SpecPrhHeader.
Module PC := NginxFV.SpecPrhCall.
Module S := NginxFV.SpecHeadersIn.
Module D := FvNgxBridge.ImplDecide.
Module HA := FvNgxBridge.IVNgxHand.

Definition mem_bytes (b : list Integers.Byte.int) : list Z := map Integers.Byte.unsigned b.

Record AtHeaders (s : S.hst) (m ver : Z) (x : P.prh_in) : Prop := mkAt {
  at_host : P.in_has_host x = match S.slots s "host"%string with [] => false | _ => true end;
  at_cl : option_map mem_bytes (P.in_content_length x) = option_map snd (hd_error (S.slots s "content_length"%string));
  at_te : option_map mem_bytes (P.in_transfer_encoding x) = option_map snd (hd_error (S.slots s "transfer_encoding"%string));
  at_ctype : P.in_connection_type x = S.ctype s /\ 0 <= S.ctype s;
  at_method : P.in_method x = m;
  at_version : P.in_http_version x = ver;
  at_cl_n : P.in_content_length_n x = -1;
  at_chunked : P.in_chunked x = 0 }.

Lemma cbyte_zb b : BridgePrh.cbyte (D.zb (Integers.Byte.unsigned b)) = b.
Proof.
  unfold BridgePrh.cbyte, D.zb. pose proof (Integers.Byte.unsigned_range b) as R. change Integers.Byte.modulus with 256 in R.
  destruct (Byte.of_nat (Z.to_nat (Integers.Byte.unsigned b))) as [c|] eqn:E.
  - apply Byte.to_of_nat in E. rewrite E, Z2Nat.id by lia. apply Integers.Byte.repr_unsigned.
  - exfalso. apply Byte.of_nat_None_iff in E. lia.
Qed.

Lemma cbs_mem b : BridgePrh.cbs (D.bs (mem_bytes b)) = b.
Proof.
  unfold BridgePrh.cbs, D.bs, mem_bytes. rewrite !map_map. rewrite <- (map_id b) at 2. apply map_ext. exact cbyte_zb.
Qed.

Lemma value_of (o : option (list Integers.Byte.int)) (h : option S.line) :
  option_map mem_bytes o = option_map snd h ->
  o = option_map BridgePrh.cbs (option_map (fun l : S.line => D.bs (snd l)) h).
Proof.
  destruct o as [b|], h as [l|]; try discriminate; [|reflexivity]. cbn [option_map]. injection 1 as E.
  rewrite <- E, cbs_mem. reflexivity.
Qed.

Theorem at_rep s m ver x : AtHeaders s m ver x -> PC.Rep x (D.c_prh_in m ver (HA.nix_of s)).
Proof.
  intros [A1 A2 A3 [A4 A4'] A5 A6 A7 A8]. split; cbn [D.c_prh_in P.in_has_host P.in_http_version P.in_content_length
    P.in_content_length_n P.in_transfer_encoding P.in_chunked P.in_connection_type P.in_method HA.nix_of n_host n_cl n_te n_ctype]; auto.
  - rewrite A1. unfold HA.first_val. destruct (S.slots s "host"%string); reflexivity.
  - exact (value_of _ _ A2).
  - exact (value_of _ _ A3).
  - rewrite Z2Nat.id by exact A4'. exact A4.
Qed.

(** The handlers' answer and the record of the call that follows. *)
Theorem handed_over Call Disp fs st : HA.HandP Call Disp fs (Some st) ->
  exists s, S.Lines Call Disp (map HA.zline fs) S.hst0 (Some s) /\ st = HA.nix_of s /\
    forall m ver x, AtHeaders s m ver x -> PC.Rep x (D.c_prh_in m ver st).
Proof.
  intros (o & H & E). destruct o as [s|]; [|discriminate E]. injection E as ->. exists s.
  split; [exact H|]. split; [reflexivity|]. intros m ver x. exact (at_rep s m ver x).
Qed.

Lemma asked m ver st : PC.Asked (D.c_prh_in m ver st).
Proof. split; reflexivity. Qed.

(** A record for every state of the handlers. *)
Definition record_of (s : S.hst) (m ver : Z) : P.prh_in :=
  let v f := option_map (fun l : S.line => map Integers.Byte.repr (snd l)) (hd_error (S.slots s f)) in
  P.mkPrhIn 0 true (match S.slots s "host"%string with [] => false | _ => true end) ver (v "content_length"%string) (-1)
    (v "transfer_encoding"%string) 0 (S.ctype s) None (-1) m 0.
Definition bytes_line (l : S.line) : Prop := Forall (fun z => 0 <= z < 256) (snd l).
Theorem record_at s m ver : 0 <= S.ctype s -> (forall f, Forall bytes_line (S.slots s f)) -> AtHeaders s m ver (record_of s m ver).
Proof.
  intros C B.
  assert (V : forall f, option_map mem_bytes (option_map (fun l : S.line => map Integers.Byte.repr (snd l)) (hd_error (S.slots s f))) =
    option_map snd (hd_error (S.slots s f))).
  { intros f. specialize (B f). destruct (S.slots s f) as [|l ls]; [reflexivity|]. inversion B as [|? ? Bl _]; subst.
    cbn [hd_error option_map]. f_equal. unfold mem_bytes. rewrite map_map. rewrite <- (map_id (snd l)) at 2.
    apply map_ext_in. intros z Hz. apply Integers.Byte.unsigned_repr. pose proof (proj1 (Forall_forall _ _) Bl z Hz) as Q.
    change Integers.Byte.max_unsigned with 255. cbv beta in Q. lia. }
  split; cbn; auto.
Qed.

(** IV54, IV58. *)
Definition PrhOf (PrhR : P.prh_in -> P.prh_out -> Prop) : Prop := forall i o, PrhR i o -> o = P.spec_process_request_header i.
Theorem prh_contract_m PCall : PC.PrhCallC PCall -> PrhOf (PC.PrhP PCall).
Proof. exact (PC.prh_contract PCall). Qed.

Theorem local_contracts_p on Call Disp KR V PCall TgtR :
  HA.HandlerContracts on Call Disp -> IVNgxClose.KeepaliveOf KR -> NginxFV.SpecHostCheck.HostCheck V -> IVNgxTarget.TargetOf TgtR ->
  PC.PrhCallC PCall ->
  PCNgxDecide.LocalContracts (NginxFV.SpecHostCheck.HostP V) (HA.HandP Call Disp) (PC.PrhP PCall) TgtR (IVNgxClose.CloseK KR).
Proof.
  intros HC HK CV HT CP.
  exact (IVNgxHost.local_contracts_s on Call Disp KR V (PC.PrhP PCall) TgtR HC HK CV HT (prh_contract_m PCall CP)).
Qed.
