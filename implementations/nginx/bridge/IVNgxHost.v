(** * IV42-IV44, IV47: nginx's Host check, from the parser's pointers to [HostR]

    Row N8d of docs/pc-evidence.tsv assumed [HostR s st b -> b = c_host_ok s st]
    of the relation [HostR].  Here [HostR] is [SpecHostCheck.HostP V]: the
    segment between [host_start] and [host_end] is handed to
    [ngx_http_validate_host], whose answers are the parameter [V]:

    - [HostOf]: the contract as an interface;
    - [host_contract] (IV48): with the callee's contract [HostCheck V],
      [HostP V] satisfies it; [host_graph]: on the lines the parser
      accepts it is the graph of [c_host_ok] when the callee answers;
    - [host_reference] (IV44): the answer is [NgxReq.validate_host] of the
      host that the reference reader takes from method and target;
    - [handler_refines] (IV46): the Host handler's answer is [NgxReq.handle]'s;
    - [accepted_hosts] (IV47): an accepted request has a valid host in the
      request line (if any), and at most one Host line, with a valid value;
    - [server_name] (IV47): the effective server name, from the target and
      the Host line: the request line's host goes first, the other is
      checked and not compared.  [two_hosts] is an accepted request with
      two different names.

    What this file does not say: which virtual server the name selects,
    and that memory for a copy is found (docs/iv-v5.md).  No axiom. *)
From Stdlib Require Import List ZArith Lia Bool.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec NgxReq.
From NginxFV Require SpecHost SpecHostCheck SpecProcessHost SpecRequestLine SpecProcessLine.
From FvNgxBridge Require Import ReqLineStep.
From FvNgxBridge Require BridgeHost BridgeReqLine ImplDecide PCNgxDecide IVNgxClose IVNgxHand IVNgxTarget.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Module D := ImplDecide.
Module RL := NginxFV.SpecRequestLine.
Module HK := NginxFV.SpecHostCheck.
Module PH := NginxFV.SpecProcessHost.
Module TG := IVNgxTarget.

Definition HostOf (HostR : list Z -> RL.st -> bool -> Prop) : Prop :=
  forall s st b, HostR s st b -> b = D.c_host_ok s st.

(** ** The contract *)

Theorem host_contract V : HK.HostCheck V -> HostOf (HK.HostP V).
Proof.
  intros C s m b H. unfold D.c_host_ok, D.c_hostz. destruct H as [[N|N]|hs he b H1 H2 R1 R2 H3].
  - change D.RL.s_hs with RL.s_hs. rewrite N. reflexivity.
  - change D.RL.s_he with RL.s_he. rewrite N. destruct (RL.s_hs m); reflexivity.
  - change D.RL.s_hs with RL.s_hs. change D.RL.s_he with RL.s_he. rewrite H1, H2. rewrite (C _ _ H3).
    replace (SpecProcessLine.seg s hs he) with (D.zsl s hs he); [reflexivity|].
    unfold D.zsl, SpecProcessLine.seg. f_equal. lia.
Qed.

Theorem host_graph V s b : HK.HostCheck V -> HK.HostTotal V s -> RL.r_rc (RL.parse s 0 RL.fresh) = RL.NGX_OK ->
  (HK.HostP V s (RL.r_st (RL.parse s 0 RL.fresh)) b <-> b = D.c_host_ok s (RL.r_st (RL.parse s 0 RL.fresh))).
Proof.
  intros C T Hr. split; [apply (host_contract V C)|]. intros ->.
  destruct (HK.hostp_total V s T Hr) as [b' H]. rewrite <- (host_contract V C _ _ _ H). exact H.
Qed.

(** The answers of the function model, for the examples. *)
Definition ModelV (h : list Z) (b : bool) : Prop :=
  b = match SpecHost.host_model h with Some _ => true | None => false end.
Lemma model_check : HK.HostCheck ModelV.
Proof. intros h b H. exact H. Qed.
Lemma model_total s : HK.HostTotal ModelV s.
Proof. intros i j. eexists. reflexivity. Qed.

(** ** IV44: the reference reader's host *)

Theorem host_reference V x m t v x' b : HK.HostCheck V -> NgxReqLine.ngx_reqline x = NgxReqLine.LDone (m, t, v) x' ->
  HK.HostP V (zs x) (RL.r_st (RL.parse (zs x) 0 RL.fresh)) b ->
  b = match rl_host m t with Some h => validate_host h | None => true end.
Proof.
  intros C E H. rewrite (host_contract V C _ _ _ H). destruct v as [maj mi].
  pose proof (BridgeReqLine.reqline_bridge x) as B. rewrite E in B. destruct B as (_ & _ & _ & _ & B).
  rewrite (D.host_ok_corr x _ m t); [|tauto]. destruct (rl_host m t); [apply negb_involutive|reflexivity].
Qed.

(** ** IV47: the two hosts of an accepted request *)

Definition is_host (f : field) : bool := bytes_eqb (lower (fst f)) (s2b "host").

Lemma handle_host s f s' : handle s f = Some s' ->
  if is_host f then seen (s2b "host") s = false /\ validate_host (snd f) = true /\ n_host s' = Some (snd f) /\ seen (s2b "host") s' = true
  else n_host s' = n_host s /\ seen (s2b "host") s' = seen (s2b "host") s.
Proof.
  unfold handle, is_host. cbv zeta. destruct (bytes_eqb (lower (fst f)) (s2b "host")) eqn:E.
  - apply IVNgxHand.eqb_iff in E. rewrite E. destruct (seen (s2b "host") s) eqn:S; [discriminate|].
    destruct (validate_host (snd f)); [|cbn [negb orb]; discriminate]. cbn [negb orb]. intros H. injection H as <-. repeat split.
  - assert (Sn : forall h c t k, seen (s2b "host") (mkNix h c t k (lower (fst f) :: n_seen s)) = seen (s2b "host") s).
    { intros. unfold seen. cbn [n_seen existsb]. replace (bytes_eqb (s2b "host") (lower (fst f))) with false; [reflexivity|].
      symmetry. apply not_true_is_false. intros Q. apply IVNgxHand.eqb_iff in Q. rewrite <- Q, IVNgxHand.eqb_refl in E. discriminate. }
    destruct (existsb _ _); [destruct (seen (lower (fst f)) s); [discriminate|]; intros H; injection H as <-; split; [reflexivity|apply Sn]|].
    destruct (bytes_eqb (lower (fst f)) (s2b "connection")); intros H; injection H as <-; split; reflexivity.
Qed.

(** IV46 against the reference: when the environment does not end it, the
    Host handler ([SpecProcessHost.process_host], closure row M21) accepts
    exactly the line that [handle] does. *)
Theorem handler_refines s (f : field) srv mem vs : is_host f = true ->
  PH.ho_env (PH.process_host (seen (s2b "host") s) (zs (snd f)) srv mem vs) = false ->
  PH.ho_ok (PH.process_host (seen (s2b "host") s) (zs (snd f)) srv mem vs) =
  match handle s f with Some _ => true | None => false end.
Proof.
  intros F Env. rewrite (PH.process_host_ok _ _ _ _ _ Env). unfold handle, is_host in *. cbv zeta. rewrite F.
  apply IVNgxHand.eqb_iff in F. rewrite F, BridgeHost.validate_host_bridge.
  destruct (seen (s2b "host") s); [reflexivity|]. change BridgeHost.C.host_model with SpecHost.host_model.
  destruct (SpecHost.host_model (zs (snd f))); reflexivity.
Qed.

(** What [ngx_req]'s field handling leaves of the Host lines: none, or one
    with a valid value. *)
Definition HostLines (fs : list field) (h : option bytes) : Prop :=
  match h with
  | None => filter is_host fs = []
  | Some v => exists f, filter is_host fs = [f] /\ snd f = v /\ validate_host v = true
  end.

Lemma handle_all_seen fs : forall s s', seen (s2b "host") s = true -> handle_all s fs = Some s' ->
  filter is_host fs = [] /\ n_host s' = n_host s.
Proof.
  induction fs as [|f fs IH]; intros s s' S H; cbn [handle_all] in H; [injection H as <-; split; reflexivity|].
  destruct (handle s f) as [s1|] eqn:E; [|discriminate]. apply handle_host in E. cbn [filter].
  destruct (is_host f); [destruct E as (E & _); congruence|]. destruct E as (E1 & E2).
  destruct (IH s1 s' ltac:(congruence) H) as (A & B). split; [exact A|congruence].
Qed.

Theorem host_lines fs s' : handle_all nix0 fs = Some s' -> HostLines fs (n_host s').
Proof.
  assert (G : forall fs s, seen (s2b "host") s = false -> n_host s = None -> handle_all s fs = Some s' -> HostLines fs (n_host s')).
  2:{ apply G; reflexivity. }
  clear fs. induction fs as [|f fs IH]; intros s S N H; cbn [handle_all] in H.
  - injection H as <-. rewrite N. reflexivity.
  - destruct (handle s f) as [s1|] eqn:E; [|discriminate]. apply handle_host in E. destruct (is_host f) eqn:F.
    + destruct E as (_ & V & N1 & S1). destruct (handle_all_seen fs s1 s' S1 H) as (A & B).
      rewrite B, N1. exists f. cbn [filter]. rewrite F, A. repeat split. exact V.
    + destruct E as (E1 & E2). specialize (IH s1 ltac:(congruence) ltac:(congruence) H).
      unfold HostLines in *. cbn [filter]. rewrite F. exact IH.
Qed.

(** An accepted request: the host of the request line is valid, and there
    is at most one Host line, with a valid value. *)
Theorem accepted_hosts lim x m t v fs b r c : ngx_req lim x = NAccept m t v fs b r c ->
  (forall h, rl_host m t = Some h -> validate_host h = true) /\ exists h, HostLines fs h.
Proof.
  unfold ngx_req. destruct (NgxReqLine.ngx_reqline x) as [[[m0 t0] v0] x1| |]; try discriminate.
  destruct (match rl_host m0 t0 with Some h => negb (validate_host h) | None => false end) eqn:Hh; [discriminate|].
  assert (V : forall h, rl_host m0 t0 = Some h -> validate_host h = true).
  { intros h E. rewrite E in Hh. apply negb_false_iff in Hh. exact Hh. }
  destruct (fst v0 =? 0).
  { intros H. injection H as <- <- <- <- <- <- <-. split; [exact V|]. exists None. reflexivity. }
  destruct (NgxHeaders.ngx_headers x1) as [fs1 x2| |]; try discriminate.
  destruct (handle_all nix0 fs1) as [s|] eqn:E; [|discriminate]. apply host_lines in E. cbv zeta. intros H.
  assert (K : m0 = m /\ t0 = t /\ fs1 = fs).
  { repeat match type of H with
    | (if ?b then _ else _) = _ => destruct b; try discriminate
    | match ?o with _ => _ end = _ => destruct o; try discriminate
    end; injection H; intros; subst; auto. }
  destruct K as (<- & <- & <-). split; [exact V|]. exists (n_host s). exact E.
Qed.

(** ** The effective server name *)

(** [r->headers_in.server] at the end of the headers: the name of the
    request line's host, or else the Host line's
    ([SpecProcessHost.line_server], [host_server]). *)
Definition server_name (m t : bytes) (h : option bytes) : option (list Z) :=
  let srv := PH.line_server (option_map zs (rl_host m t)) in
  match h with Some v => PH.host_server srv (zs v) | None => srv end.

Lemma name_of_valid h : validate_host h = true -> exists n, PH.name_of (zs h) = Some n /\ n <> [].
Proof.
  intros V. rewrite BridgeHost.validate_host_bridge in V. unfold PH.name_of. change BridgeHost.C.host_model with SpecHost.host_model in V.
  destruct (SpecHost.host_model (zs h)) as [[[k p] u]|] eqn:E; [|discriminate]. eexists. split; [reflexivity|].
  apply (PH.name_nonempty (zs h)). unfold PH.name_of. rewrite E. reflexivity.
Qed.

(** The request line's host decides the name, whatever the Host line says. *)
Theorem line_host_wins m t h u : rl_host m t = Some u -> validate_host u = true ->
  exists n, n <> [] /\ PH.name_of (zs u) = Some n /\ server_name m t h = Some n.
Proof.
  intros E V. destruct (name_of_valid u V) as (n & N & P). exists n. split; [exact P|]. split; [exact N|].
  unfold server_name. rewrite E. cbn [option_map PH.line_server]. rewrite N. destruct h; reflexivity.
Qed.

Theorem header_host_else m t v : rl_host m t = None -> server_name m t (Some v) = PH.name_of (zs v).
Proof. intros E. unfold server_name. rewrite E. reflexivity. Qed.

(** ** Not empty *)

Definition CRLF2 : String.string := String.String (Ascii.ascii_of_nat 13) (String.String (Ascii.ascii_of_nat 10) String.EmptyString).
Definition two_line : bytes :=
  s2b (String.append "GET http://a.example:81/p HTTP/1.1" (String.append CRLF2 (String.append "Host: b.example" (String.append CRLF2 CRLF2)))).

(** Two different names: accepted, and the request line's is the server's. *)
Theorem two_hosts : exists fs r c,
  ngx_req 100 two_line = NAccept (s2b "GET") (s2b "http://a.example:81/p") (1, 1) fs [] r c /\
  HostLines fs (Some (s2b "b.example")) /\
  server_name (s2b "GET") (s2b "http://a.example:81/p") (Some (s2b "b.example")) = Some (zs (s2b "a.example")).
Proof.
  do 3 eexists. split; [vm_compute; reflexivity|]. split; [|vm_compute; reflexivity].
  eexists. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity.
Qed.

(** [HostP] answers both ways. *)
Example host_yes : HK.HostP ModelV (zs two_line) (RL.r_st (RL.parse (zs two_line) 0 RL.fresh)) true.
Proof. apply (host_graph ModelV _ true model_check (model_total _)); vm_compute; reflexivity. Qed.
Definition bad_line : bytes := s2b (String.append "GET http://a..b/p HTTP/1.1" CRLF2).
Example host_no : HK.HostP ModelV (zs bad_line) (RL.r_st (RL.parse (zs bad_line) 0 RL.fresh)) false.
Proof. apply (host_graph ModelV _ false model_check (model_total _)); vm_compute; reflexivity. Qed.

(** ** IV49: the five local contracts *)

Theorem local_contracts_s on Call Disp KR V PrhR TgtR :
  IVNgxHand.HandlerContracts on Call Disp -> IVNgxClose.KeepaliveOf KR -> HK.HostCheck V -> TG.TargetOf TgtR ->
  (forall i o, PrhR i o -> o = IVNgxClose.P.spec_process_request_header i) ->
  PCNgxDecide.LocalContracts (HK.HostP V) (IVNgxHand.HandP Call Disp) PrhR TgtR (IVNgxClose.CloseK KR).
Proof.
  intros HC HK CV HT Lp.
  exact (IVNgxHand.local_contracts_h on Call Disp KR (HK.HostP V) PrhR TgtR HC HK (host_contract V CV) Lp HT).
Qed.
