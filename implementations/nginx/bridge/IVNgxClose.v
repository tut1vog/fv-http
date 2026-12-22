(** * IV13–IV18: nginx's keep-alive decision, from the fields of [r] to [CloseR]

    [PCNgxDecide.LocalContracts] asks that the connection model's relation
    [CloseR] is inside the graph of [ImplDecide.t_close] (evidence row N8k,
    a trusted reading of the source until IV-II-A).  The code behind it is
    the switch of [ngx_http_handler] on [r->headers_in.connection_type]
    and [r->http_version].  This file splits the contract in two:

    - the program side, a relation [KR] between the fields of [r] and the
      [r->keepalive] the function leaves.  It is a parameter here; the
      instance is [KaRun.KaRun] (proofs/ngx_http_handler-proof), the Clight
      executions of nginx's function, and [KeepaliveOf KR] (every answer is
      [SpecKeepalive.handler_keepalive]'s) is the theorem
      [KaRun.ka_run_model] there.  e2e/KeepLink.v puts the two together in
      one kernel;
    - the state representation [StateRep]: which field values stand for a
      version pair and a handler state [R.nix].

    [CloseK KR]: the decision relation this gives.  Its definition does not
    mention [t_close] or [keep_of].

    - IV17 [closek_contract]: [KeepaliveOf KR] and [CloseK KR v st b] give
      [b = t_close v st];
    - IV18 [local_contracts_k]: [LocalContracts] with [CloseR := CloseK KR]
      needs only the other four contracts (the connection-level evidence
      with it is IVNgxCloseConn.v);
    - IV14, IV15 [accepted_rep]: on every request the decision accepts
      ([IDec]'s case [DAcc]), the representation holds of the fields the
      callees leave: the connection type is a fold of
      [SpecConnType.conn_type] over the Connection lines ([ctype_fold]),
      at most 2 ([handled_ctype]); the version is the request-line
      parser's, below 2000 ([version_range]); the method is not CONNECT,
      because [ngx_http_process_request_header] accepted
      ([prh_ok_not_connect]).  So [CloseK] has an answer for every accepted
      request on which [KR] has one ([closek_total]);
    - IV18, the early closes: [final_close]: the connection is kept after
      the response only if the handler set [r->keepalive] and nothing
      cleared it later; what clears it is [early], a parameter, and stays
      a separate obligation.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From Stdlib Require String.
From NginxFV Require SpecRequestLine SpecPrhHeader SpecConnType SpecKeepalive.
From FvHttp Require Import Bytes Spec.
From FvHttp Require NgxReq.
From FvNgxBridge Require ReqLineStep BridgeConn BridgePrh ImplDecide PCNgxDecide.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Module K := NginxFV.SpecKeepalive.
Module RL := NginxFV.SpecRequestLine.
Module P := NginxFV.SpecPrhHeader.
Module R := FvHttp.NgxReq.
Module D := FvNgxBridge.ImplDecide.
Module BC := FvNgxBridge.BridgeConn.

(** ** IV14: the state representation *)

(** The fields [i] of [r] when [ngx_http_handler] is entered for a client's
    request, against the request's version pair [v] and handler state [st]. *)
Record StateRep (v : nat * nat) (st : R.nix) (i : K.ka_in) : Prop := {
  sr_method : K.ka_method i <> K.NGX_HTTP_CONNECT;
  sr_ctype : K.ka_ctype i = Z.of_nat (R.n_ctype st);
  sr_ctype_le : (R.n_ctype st <= 2)%nat;               (* 0, CLOSE or KEEP_ALIVE *)
  sr_version : v = D.vdec (K.ka_version i);
  sr_version_range : 0 <= K.ka_version i < 2000 }.

(** ** IV17: the contract *)

Definition KeepaliveOf (KR : K.ka_in -> Z -> Prop) : Prop := forall i k, KR i k -> k = K.handler_keepalive i.

(** The answer [b] (close) of the program on [v] and [st]. *)
Definition CloseK (KR : K.ka_in -> Z -> Prop) (v : nat * nat) (st : R.nix) (b : bool) : Prop :=
  exists i k, StateRep v st i /\ KR i k /\ b = (k =? 0).

Lemma ver11_vdec z : 0 <= z < 2000 -> R.ver11 (D.vdec z) = (1000 <? z).
Proof.
  intros H. unfold R.ver11, D.vdec. cbn [fst snd].
  assert (E : Z.to_nat z = (1000 * (Z.to_nat z / 1000) + Z.to_nat z mod 1000)%nat) by (apply Nat.div_mod; lia).
  assert (B : (Z.to_nat z mod 1000 < 1000)%nat) by (apply Nat.mod_upper_bound; lia).
  apply eq_true_iff_eq. rewrite andb_true_iff, !Nat.leb_le, Z.ltb_lt.
  split; [intros [A C]|intros A]; nia.
Qed.

Lemma keepalive_close v st i : StateRep v st i -> (K.handler_keepalive i =? 0) = D.t_close v st.
Proof.
  intros [C T L V Rg]. unfold K.handler_keepalive, D.t_close, BridgePrh.keep_of.
  apply Z.eqb_neq in C. rewrite C, T, V, ver11_vdec by exact Rg.
  destruct (R.n_ctype st) as [|[|[|n]]]; [|reflexivity|reflexivity|lia].
  cbn. unfold K.NGX_HTTP_VERSION_10. destruct (1000 <? K.ka_version i); reflexivity.
Qed.

Theorem closek_contract KR : KeepaliveOf KR -> forall v st b, CloseK KR v st b -> b = D.t_close v st.
Proof. intros H v st b (i & k & S & Kr & ->). rewrite (H i k Kr). exact (keepalive_close v st i S). Qed.

(** ** IV15: the fields the callees leave *)

(** The connection type after the header lines [fs], from the type [n]
    before them: [ngx_http_process_connection] runs on each Connection
    line, on its value and the NUL the caller writes after it, and its VST
    contract ([Verif_conn], [ConnTypePure.conn_type_pure]) gives the type
    it leaves. *)
Fixpoint ctype_fold (n : nat) (fs : list field) : nat :=
  match fs with
  | [] => n
  | f :: fs' =>
      ctype_fold (if bytes_eqb (lower (fst f)) (R.s2b "connection")
                  then match BC.C.conn_type (ReqLineStep.zs (snd f) ++ [0]) with Some k => Z.to_nat k | None => n end
                  else n) fs'
  end.

Lemma handle_ctype s f s' : bytes_eqb (lower (fst f)) (R.s2b "connection") = false ->
  R.handle s f = Some s' -> R.n_ctype s' = R.n_ctype s.
Proof.
  intros N H. unfold R.handle in H. rewrite N in H.
  repeat match type of H with
         | (if ?b then _ else _) = _ => destruct b
         | match ?o with Some _ => _ | None => _ end = _ => destruct o
         end; try discriminate H; injection H as <-; reflexivity.
Qed.

Theorem ctype_is_fold fs : forall s st, BC.c_handle_all s fs = Some st -> R.n_ctype st = ctype_fold (R.n_ctype s) fs.
Proof.
  induction fs as [|f fs IH]; intros s st H; cbn [BC.c_handle_all ctype_fold] in *.
  - injection H as <-. reflexivity.
  - destruct (BC.c_handle s f) as [s'|] eqn:E; [|discriminate H]. rewrite (IH s' st H). f_equal.
    unfold BC.c_handle in E. destruct (bytes_eqb (lower (fst f)) (R.s2b "connection")) eqn:N.
    + injection E as <-. reflexivity.
    + exact (handle_ctype s f s' N E).
Qed.

Lemma ctype_fold_le fs : forall n, (n <= 2)%nat -> (ctype_fold n fs <= 2)%nat.
Proof.
  induction fs as [|f fs IH]; intros n H; [exact H|]. cbn [ctype_fold]. apply IH.
  destruct (bytes_eqb _ _); [|exact H]. unfold BC.C.conn_type.
  destruct (BC.C.has_ci BC.C.s_close _); [apply Nat.leb_le; reflexivity|].
  destruct (BC.C.has_ci BC.C.s_keep_alive _); [apply Nat.leb_le; reflexivity|exact H].
Qed.

Theorem handled_ctype fs st : D.t_handle fs = Some st ->
  R.n_ctype st = ctype_fold 0 fs /\ (R.n_ctype st <= 2)%nat.
Proof.
  intros H. pose proof (ctype_is_fold fs R.nix0 st H) as E. split; [exact E|].
  rewrite E. apply ctype_fold_le. apply Nat.leb_le. reflexivity.
Qed.

(** The version the request-line parser writes. *)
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

(** [ngx_http_process_request_header] refuses CONNECT with [allow_connect]
    off, whatever the other fields. *)
Theorem prh_ok_not_connect i : P.in_allow_connect i = 0 ->
  P.out_ret (P.spec_process_request_header i) = P.NGX_OK -> P.in_method i <> P.NGX_HTTP_CONNECT.
Proof.
  intros A H E. revert H. unfold P.spec_process_request_header. rewrite E, A, Z.eqb_refl.
  cbn [Z.eqb]. rewrite !orb_true_r.
  repeat match goal with
         | |- context [if ?b then _ else _] => destruct b
         | |- context [match ?o with Some _ => _ | None => _ end] => destruct o
         end; cbn; discriminate.
Qed.

(** The fields when the handler is entered for an accepted request: the
    parser's method code [mcode] and version [ver], the connection type of
    [st], and [keepalive] 0 (ngx_http_create_request takes [r] zeroed from
    the pool). *)
Definition entry_fields (mcode ver : Z) (st : R.nix) : K.ka_in := K.mkKaIn mcode (Z.of_nat (R.n_ctype st)) ver 0.

Theorem accepted_rep s ver mcode fs st :
  RL.r_version (RL.parse s 0 RL.fresh) = Some ver ->
  D.t_handle fs = Some st ->
  P.out_ret (P.spec_process_request_header (D.c_prh_in mcode ver st)) = P.NGX_OK ->
  StateRep (D.vdec ver) st (entry_fields mcode ver st).
Proof.
  intros V H O. destruct (handled_ctype fs st H) as [_ L]. constructor; cbn; try reflexivity.
  - apply (prh_ok_not_connect (D.c_prh_in mcode ver st)); [reflexivity|exact O].
  - exact L.
  - exact (version_range s ver V).
Qed.

(** [CloseK] answers on every accepted request on which the program does. *)
Theorem closek_total KR s ver mcode fs st k :
  RL.r_version (RL.parse s 0 RL.fresh) = Some ver ->
  D.t_handle fs = Some st ->
  P.out_ret (P.spec_process_request_header (D.c_prh_in mcode ver st)) = P.NGX_OK ->
  KR (entry_fields mcode ver st) k -> CloseK KR (D.vdec ver) st (k =? 0).
Proof.
  intros V H O Kr. exists (entry_fields mcode ver st), k.
  split; [exact (accepted_rep s ver mcode fs st V H O)|]. split; [exact Kr|reflexivity].
Qed.

(** An HTTP/0.9 request carries no header: the same code closes, as
    [PCNgxDecide.DAcc09] says. *)
Theorem http09_closes mcode ver old : mcode <> K.NGX_HTTP_CONNECT -> 0 <= ver < 1000 ->
  K.handler_keepalive (K.mkKaIn mcode 0 ver old) = 0.
Proof.
  intros M V. unfold K.handler_keepalive. cbn. apply Z.eqb_neq in M. rewrite M.
  unfold K.NGX_HTTP_VERSION_10. replace (1000 <? ver) with false; [reflexivity|]. symmetry. apply Z.ltb_ge. lia.
Qed.

(** ** The early closes *)

(** After the handler, nginx only ever clears [r->keepalive] (the writes
    are listed in pc-source/keepalive-writes.tsv).  [cleared]: some write
    ran.  The close flag the connection model commits,
    [cl0 || early m t], is then the local decision or a clear; that
    [early] says when a clear happens is E6, not a fact proved here. *)
Theorem final_close KR v st b (cleared : bool) : KeepaliveOf KR -> CloseK KR v st b ->
  negb (negb b && negb cleared) = D.t_close v st || cleared.
Proof. intros H C. rewrite <- (closek_contract KR H v st b C). destruct b, cleared; reflexivity. Qed.

(** ** IV18: the local contracts *)
Section Inst.
  Variable KR : K.ka_in -> Z -> Prop.
  Hypothesis HK : KeepaliveOf KR.
  Variable HostR : list Z -> RL.st -> bool -> Prop.
  Variable HandR : list field -> option R.nix -> Prop.
  Variable PrhR : P.prh_in -> P.prh_out -> Prop.
  Variable TgtR : list Z -> list Z -> Prop.
  Hypothesis Lhost : forall s st b, HostR s st b -> b = D.c_host_ok s st.
  Hypothesis Lhand : forall fs o, HandR fs o -> o = D.t_handle fs.
  Hypothesis Lprh : forall i o, PrhR i o -> o = P.spec_process_request_header i.
  Hypothesis Ltgt : forall s t, TgtR s t -> t = D.t_target s.

  Theorem local_contracts_k : PCNgxDecide.LocalContracts HostR HandR PrhR TgtR (CloseK KR).
  Proof. split; [exact Lhost|exact Lhand|exact Lprh|exact Ltgt|exact (closek_contract KR HK)]. Qed.
End Inst.

(** ** Non-vacuity at the function model *)

(** The relation at its own function model, and both answers, on an
    HTTP/1.1 request, an HTTP/1.0 one, and the two Connection values. *)
Definition gKa (i : K.ka_in) (k : Z) : Prop := k = K.handler_keepalive i.

Definition nix_ct (n : nat) : R.nix := R.mkNix None None None n [].

Theorem closek_answers :
  CloseK gKa (1, 1)%nat (nix_ct 0) false /\ CloseK gKa (1, 0)%nat (nix_ct 0) true /\
  CloseK gKa (1, 1)%nat (nix_ct 1) true /\ CloseK gKa (1, 0)%nat (nix_ct 2) false.
Proof.
  repeat split.
  - exists (K.mkKaIn 2 0 1001 0), 1. split; [constructor; cbn; (reflexivity || lia || discriminate)|]. split; reflexivity.
  - exists (K.mkKaIn 2 0 1000 0), 0. split; [constructor; cbn; (reflexivity || lia || discriminate)|]. split; reflexivity.
  - exists (K.mkKaIn 2 1 1001 0), 0. split; [constructor; cbn; (reflexivity || lia || discriminate)|]. split; reflexivity.
  - exists (K.mkKaIn 2 2 1000 0), 1. split; [constructor; cbn; (reflexivity || lia || discriminate)|]. split; reflexivity.
Qed.
