(** * IV52-IV54: the header processing result, as read from calls

    [SpecPrhHeader.spec_process_request_header] answers for one input
    record.  The connection model asks it for the record [c_prh_in], in
    which some fields are fixed: no server name yet, the default virtual
    server found, no [Keep-Alive] value, [allow_connect] off.  A call of
    the C function has a record of its own.  This file relates the two:

    - [Rep x i]: the record [x] of a call represents [i].  The fields that
      decide the framing are equal.  The server name, the [Keep-Alive]
      header and the keep-alive time of [x] are free;
    - [Env x i]: the environment's part of the call.  A virtual server
      asked for is found, and [allow_connect] (a setting) is as in [i]
      when the method is CONNECT.  Where it fails, [PrhP] has no answer
      and nothing is concluded ([env_server], [env_connect]);
    - [seen i o']: the answer [o'] of the call as the connection model
      sees it.  [out_ret], [out_content_length_n], [out_chunked] and the
      finalizations are those of [o'].  The keep-alive time and the event
      of the virtual server are not read by the connection model; they are
      filled in from [i];
    - [PrhP Call i o] (IV52): [o] is seen in a call whose record
      represents [i].  [Call] is a parameter: nothing here says what the
      function computes;
    - [prh_contract] (IV54): when the calls answer
      [spec_process_request_header] of their own record, [PrhP Call] is
      inside its graph on [i].

    No axiom. *)
From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Integers.
From NginxFV Require Import SpecPrhHeader.
Import ListNotations.
Open Scope Z_scope.

Definition is_fin (e : prh_event) : bool := match e with EvFinalize _ => true | _ => false end.

(** The records in which the connection model asks. *)
Record Asked (i : prh_in) : Prop := mkAsked {
  as_server : in_server_len i = 0;
  as_vs : in_vs_ok i = true;
  as_keep_alive : in_keep_alive i = None }.

Record Rep (x i : prh_in) : Prop := mkRep {
  rp_host : in_has_host x = in_has_host i;
  rp_version : in_http_version x = in_http_version i;
  rp_cl : in_content_length x = in_content_length i;
  rp_cl_n : in_content_length_n x = in_content_length_n i;
  rp_te : in_transfer_encoding x = in_transfer_encoding i;
  rp_chunked : in_chunked x = in_chunked i;
  rp_ctype : in_connection_type x = in_connection_type i;
  rp_method : in_method x = in_method i }.

Record Env (x i : prh_in) : Prop := mkEnv {
  en_server : in_server_len x = 0 -> in_vs_ok x = true;
  en_connect : in_method x = NGX_HTTP_CONNECT -> in_allow_connect x = in_allow_connect i }.

Definition seen (i : prh_in) (o' : prh_out) : prh_out :=
  mkPrhOut (out_ret o') (out_content_length_n o') (out_chunked o') (in_keep_alive_n i)
    (EvSetVirtualServer true :: filter is_fin (out_events o')).

Definition PrhP (Call : prh_in -> prh_out -> Prop) (i : prh_in) (o : prh_out) : Prop :=
  Asked i /\ exists x o', Rep x i /\ Env x i /\ Call x o' /\ o = seen i o'.

(** The contract of the calls, each about its own record. *)
Definition PrhCallC (Call : prh_in -> prh_out -> Prop) : Prop :=
  forall x o', Call x o' -> o' = spec_process_request_header x.

Lemma rep_refl i : Rep i i.
Proof. split; reflexivity. Qed.
Lemma env_refl i : Asked i -> Env i i.
Proof. intros [A B C]. split; auto. Qed.

(** What the connection model reads of the answer does not depend on the
    fields that [Rep] leaves free. *)
Theorem seen_spec x i : Asked i -> Rep x i -> Env x i -> spec_process_request_header i = seen i (spec_process_request_header x).
Proof.
  intros [A1 A2 A3] [R1 R2 R3 R4 R5 R6 R7 R8] [R9 R10]. unfold spec_process_request_header.
  rewrite A1, A2, A3, R1, R2, R3, R4, R5, R6, R7, R8. cbn [Z.eqb negb andb app].
  assert (V : ((in_server_len x =? 0) && negb (in_vs_ok x))%bool = false).
  { destruct (Z.eqb_spec (in_server_len x) 0) as [E|E]; [rewrite (R9 E)|]; reflexivity. }
  rewrite V.
  assert (F : forall l, filter is_fin ((if in_server_len x =? 0 then [EvSetVirtualServer (in_vs_ok x)] else []) ++ l) = filter is_fin l).
  { intros l. destruct (in_server_len x =? 0); reflexivity. }
  assert (F0 : filter is_fin (if in_server_len x =? 0 then [EvSetVirtualServer (in_vs_ok x)] else []) = []).
  { destruct (in_server_len x =? 0); reflexivity. }
  assert (K : (if in_connection_type i =? NGX_HTTP_CONNECTION_KEEP_ALIVE then in_keep_alive_n i else in_keep_alive_n i) = in_keep_alive_n i).
  { destruct (in_connection_type i =? NGX_HTTP_CONNECTION_KEEP_ALIVE); reflexivity. }
  destruct (Z.eqb_spec (in_method i) NGX_HTTP_CONNECT) as [C|C]; [rewrite (R10 (eq_trans R8 C))|];
  repeat match goal with |- context [match ?b with _ => _ end] =>
    lazymatch b with
    | context [match _ with _ => _ end] => fail
    | in_server_len x =? 0 => fail
    | in_connection_type i =? _ => fail
    | _ => destruct b
    end end;
  unfold seen; cbn [out_ret out_content_length_n out_chunked out_events]; rewrite ?F, ?F0, ?K; reflexivity.
Qed.

(** IV54. *)
Theorem prh_contract Call : PrhCallC Call -> forall i o, PrhP Call i o -> o = spec_process_request_header i.
Proof. intros C i o (A & x & o' & R & N & H & ->). rewrite (C x o' H). symmetry. exact (seen_spec x i A R N). Qed.

(** It answers wherever a call on the record itself does. *)
Theorem prh_total Call i : Asked i -> Call i (spec_process_request_header i) -> PrhP Call i (spec_process_request_header i).
Proof.
  intros A H. split; [exact A|]. exists i, (spec_process_request_header i).
  split; [exact (rep_refl i)|]. split; [exact (env_refl i A)|]. split; [exact H|]. exact (seen_spec i i A (rep_refl i) (env_refl i A)).
Qed.

(** ** Outside the environment's part (IV-F10)

    The conditions of [Env] are needed: without them a call may answer
    otherwise than the connection model, in both directions. *)

(** No virtual server: the call fails, whatever the headers say. *)
Theorem env_server x : in_server_len x = 0 -> in_vs_ok x = false -> out_ret (spec_process_request_header x) = NGX_ERROR.
Proof. intros A B. unfold spec_process_request_header. rewrite A, B. reflexivity. Qed.

(** [allow_connect on]: a CONNECT request that the model refuses. *)
Definition w_connect (allow : Z) : prh_in :=
  mkPrhIn 0 true true NGX_HTTP_VERSION_11 None (-1) None 0 0 None 0 NGX_HTTP_CONNECT allow.
Theorem env_connect : Asked (w_connect 0) /\ Rep (w_connect 1) (w_connect 0) /\
  out_ret (spec_process_request_header (w_connect 1)) = NGX_OK /\
  out_ret (spec_process_request_header (w_connect 0)) = NGX_ERROR.
Proof. repeat split. Qed.

(** ** The parts of an answer *)

(** The events are the virtual server's, when it was asked for, and then
    finalizations. *)
Lemma spec_events x : exists fs, out_events (spec_process_request_header x) =
  (if in_server_len x =? 0 then [EvSetVirtualServer (in_vs_ok x)] else []) ++ map EvFinalize fs.
Proof.
  unfold spec_process_request_header.
  repeat match goal with |- context [out_events (match ?b with _ => _ end)] => destruct b end; cbn [out_events];
  first [exists []; symmetry; apply app_nil_r | eexists [_]; reflexivity].
Qed.

Lemma spec_ret x : out_ret (spec_process_request_header x) = NGX_OK \/ out_ret (spec_process_request_header x) = NGX_ERROR.
Proof.
  unfold spec_process_request_header.
  repeat match goal with |- context [out_ret (match ?b with _ => _ end)] => destruct b end; cbn [out_ret]; auto.
Qed.

Lemma spec_cl_range x : Int64.min_signed <= in_content_length_n x <= Int64.max_signed ->
  Int64.min_signed <= out_content_length_n (spec_process_request_header x) <= Int64.max_signed.
Proof.
  intros R. pose proof spec_atoof_repable as A. unfold spec_process_request_header.
  repeat match goal with |- context [out_content_length_n (match ?b with _ => _ end)] => destruct b end;
    cbn [out_content_length_n]; auto;
  destruct (in_content_length x); auto.
Qed.

Lemma spec_ka_range x : Int64.min_signed <= in_keep_alive_n x <= Int64.max_signed ->
  Int64.min_signed <= out_keep_alive_n (spec_process_request_header x) <= Int64.max_signed.
Proof.
  intros R. pose proof spec_atotm_repable as A. unfold spec_process_request_header.
  repeat match goal with |- context [out_keep_alive_n (match ?b with _ => _ end)] => destruct b end;
    cbn [out_keep_alive_n]; auto;
  repeat match goal with |- context [match ?b with _ => _ end] => destruct b end; auto.
Qed.

Lemma spec_chunked_range x : 0 <= in_chunked x <= Int.max_unsigned ->
  0 <= out_chunked (spec_process_request_header x) <= Int.max_unsigned.
Proof.
  intros R. assert (O : 0 <= 1 <= Int.max_unsigned) by (vm_compute; split; discriminate).
  unfold spec_process_request_header.
  repeat match goal with |- context [out_chunked (match ?b with _ => _ end)] => destruct b end; cbn [out_chunked]; auto.
Qed.
