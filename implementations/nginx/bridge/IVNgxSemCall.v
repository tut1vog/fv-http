(** * IV71, IV72: what the semantics asks of nginx's functions

    The contracts of single calls that a run of the stages
    ([IVNgxReqState.JRun]) is built from, and their function models.  Each
    speaks of the C function's own arguments and results, in the terms of
    the models in model/ (Spec files).  None names the reference parser of fv-http,
    a profile or a connection model: with [IVNgxReqState], [IVNgxAgent]
    and the IVNgxSem files this file is the implementation layer of
    docs/iv-v8.md, and depends on model/ only
    (scripts/check-iv-layers.py; tools/build-semantics.sh builds it with
    nothing else present).

    - [HandlerContracts]: the six header handlers and the table lookup
      (moved here from [IVNgxHand], unchanged);
    - [Calls]: the contracts of all the callees of one request;
    - [version_range]: the versions that the request-line parser writes
      (moved here from [IVNgxClose]).

    No axiom. *)
From Stdlib Require Import ZArith List Bool Lia.
From NginxFV Require SpecRequestLine SpecHash SpecHeadersIn SpecHostCheck SpecPrhHeader SpecPrhCall SpecKeepalive SpecTarget SpecHost.
Import ListNotations.
Local Open Scope Z_scope.

Module RL := NginxFV.SpecRequestLine.
Module S := NginxFV.SpecHeadersIn.
Module P := NginxFV.SpecPrhHeader.
Module K := NginxFV.SpecKeepalive.
Module HK := NginxFV.SpecHostCheck.
Module ST := NginxFV.SpecTarget.

(** ** The header handlers *)

(** What is assumed of the calls and of the lookup, at a build [on].
    Proxy-Connection: at versions below 2000, all the request-line parser
    writes ([version_range]). *)
Record HandlerContracts (on : S.guard -> bool) (Call : S.CallR) (Disp : S.DispR) : Prop := mkHC {
  hc_unique : S.UniqueC Call;
  hc_connection : S.ConnectionC Call;
  hc_line : S.LineC Call;
  hc_host : S.HostC Call;
  hc_user_agent : S.UserAgentC Call;
  hc_proxy_connection : S.ProxyConnectionC Call;
  hc_dispatch : S.DispatchC on Disp }.

Definition gCall (ver : Z) : S.CallR := fun h f l s o => o = S.call_fun ver h f l s.
Definition gDisp (T : SpecHash.table S.target) : S.DispR :=
  fun k x => x = SpecHash.hash_find S.target T (SpecHash.ngx_hash_val k) k.

(** IV26: the lookup in a running table that holds the static rows. *)
Theorem dispatch_refines on T : S.RunTable on T -> S.DispatchC on (gDisp T).
Proof. intros R k x ->. exact (S.dispatch_static on T k R). Qed.

(** The function models meet the contracts, with any table
    [ngx_hash_init] could build. *)
Theorem g_contracts on ver T : ver < 2000 -> S.RunTable on T -> HandlerContracts on (gCall ver) (gDisp T).
Proof.
  intros V R. split; try (intros f l s o H; exact H). { intros f l s o H. exists ver. split; [exact V|exact H]. }
  exact (dispatch_refines on T R).
Qed.

(** ** The other callees *)

Definition KeepaliveOf (KR : K.ka_in -> Z -> Prop) : Prop := forall i k, KR i k -> k = K.handler_keepalive i.
(** The target's bytes are those between the pointers that the parser
    left. *)
Definition TargetMarks (TgtR : list Z -> list Z -> Prop) : Prop := forall s t, TgtR s t -> ST.TargetP s t.

(** The contracts of all the callees of one request. *)
Record Calls (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
    (PCall : P.prh_in -> P.prh_out -> Prop) (TgtR : list Z -> list Z -> Prop) (KR : K.ka_in -> Z -> Prop) : Prop := mkCalls {
  cs_host : HK.HostCheck V;
  cs_hand : HandlerContracts on Call Disp;
  cs_prh : SpecPrhCall.PrhCallC PCall;
  cs_target : TargetMarks TgtR;
  cs_keep : KeepaliveOf KR }.

(** The function models themselves. *)
Definition gHost (h : list Z) (b : bool) : Prop := b = match SpecHost.host_model h with Some _ => true | None => false end.
Definition gPrh (x : P.prh_in) (o : P.prh_out) : Prop := o = P.spec_process_request_header x.
Definition gKeep (i : K.ka_in) (k : Z) : Prop := k = K.handler_keepalive i.

Theorem g_calls on T : S.RunTable on T -> Calls on gHost (gCall 1001) (gDisp T) gPrh ST.TargetP gKeep.
Proof.
  intros R. split; [intros h b H; exact H|exact (g_contracts on 1001 T eq_refl R)|intros x o H; exact H|intros s t H; exact H|intros i k H; exact H].
Qed.

(** ** The version *)

(** The parser's version is at most 1.999. *)
Definition vok (s : RL.st) : Prop := 0 <= RL.s_major s <= 1 /\ 0 <= RL.s_minor s <= 999.

Lemma step_vok s k c st :
  vok st -> match RL.step s k st c with RL.RCont st' | RL.RDone st' => vok st' | RL.RErr _ _ => True end.
Proof.
  intros V. unfold vok in *.
  destruct (RL.step s k st c) as [st'|st'|rc st'] eqn:S; [| |exact I];
    revert S; unfold RL.step, RL.port_start, RL.port, RL.uri_end, RL.host_start, RL.host, RL.host_end, RL.after_host;
    destruct (RL.s_q st); intro S; RL.step_cases S; try discriminate S; injection S as <-;
    first [exact V | RL.st_simpl; RL.zb; unfold RL.is_digit in *; RL.zb; first [lia |
      pose proof (Z.mod_pos_bound (RL.s_major st * 10 + (c - 48)) 65536 ltac:(lia)); lia]].
Qed.

Lemma run_vok s l : forall k st, vok st ->
  match RL.run s k l st with RL.OAgain _ st' | RL.ODone _ st' => vok st' | RL.OErr _ _ => True end.
Proof.
  induction l as [|c l IH]; intros k st V; [exact V|]. cbn [RL.run].
  pose proof (step_vok s k c st V) as S. destruct (RL.step s k st c); [exact (IH _ _ S)|exact S|exact I].
Qed.

Theorem version_range s v : RL.r_version (RL.parse s 0 RL.fresh) = Some v -> 0 <= v < 2000.
Proof.
  unfold RL.parse. intros H. pose proof (run_vok s (skipn (Z.to_nat 0) s) 0 RL.fresh) as V.
  assert (V0 : vok RL.fresh) by (unfold vok; cbn; lia). specialize (V V0).
  destruct (RL.run s 0 _ RL.fresh) as [k st|k st|rc st]; try discriminate H.
  cbn [RL.finish RL.r_version] in H. injection H as <-. unfold vok in V. lia.
Qed.

(** ** The method code *)

Lemma step_meth s k c m : 0 <= RL.s_method m < RL.M64 ->
  match RL.step s k m c with RL.RCont m' | RL.RDone m' => 0 <= RL.s_method m' < RL.M64 | RL.RErr _ _ => True end.
Proof.
  intros M. destruct (RL.step s k m c) as [m'|m'|rc m'] eqn:E; [| |exact I];
    revert E; unfold RL.step, RL.port_start, RL.port, RL.uri_end, RL.host_start, RL.host, RL.host_end, RL.after_host;
    destruct (RL.s_q m); intro E; RL.step_cases E; try discriminate E; injection E as <-; first [exact M|
      cbn; match goal with X : RL.method_of _ = Some _ |- _ => exact (RL.method_of_range _ _ X) end].
Qed.

Theorem method_range s : 0 <= RL.s_method (RL.r_st (RL.parse s 0 RL.fresh)) < RL.M64.
Proof.
  assert (G : forall l k m, 0 <= RL.s_method m < RL.M64 ->
    0 <= RL.s_method (RL.r_st (RL.finish (RL.run s k l m))) < RL.M64).
  { induction l as [|c l IH]; intros k m M; [exact M|]. cbn [RL.run]. pose proof (step_meth s k c m M) as E.
    destruct (RL.step s k m c) as [m'|m'|rc m'] eqn:Es; [exact (IH _ _ E)|cbn [RL.finish RL.r_st]; destruct (RL.s_re m'); exact E|].
    revert Es; unfold RL.step, RL.port_start, RL.port, RL.uri_end, RL.host_start, RL.host, RL.host_end, RL.after_host;
    destruct (RL.s_q m); intro Es; RL.step_cases Es; try discriminate Es; injection Es as <- <-; first [exact M|
      cbn; match goal with X : RL.method_of _ = Some _ |- _ => exact (RL.method_of_range _ _ X) end]. }
  apply G. vm_compute. split; congruence.
Qed.
