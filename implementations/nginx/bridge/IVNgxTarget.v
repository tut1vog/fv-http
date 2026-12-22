(** * IV32-IV39: the request target, from the parser's pointers to the profile

    [ImplDecide.t_target] is the target of fv-http's reference reader
    ([NgxReqLine.ngx_reqline]).  Until IV-II-B2 the local contract
    [TgtR ⊆ graph t_target] was an assumption (row N8j).  Here [TgtR] is
    [SpecTarget.TargetP]: the interval that the pointers of
    [ngx_http_parse_request_line] mark, a relation that does not know the
    reference reader.

    - [reach_hist]: the parser's input history ([SpecTarget.thist]) is the
      target the reference reader accumulates, state by state.  The states
      correspond by [ReqLineStep.step_ok], for every line; that the
      request is accepted is not a premise.
    - [target_contract] (IV38): [TargetP s t -> t = t_target s]; the only
      facts used about [s] are the function's NGX_OK and that a buffer
      holds bytes, both part of [TargetP].  [target_graph]: the converse,
      on every line that the function accepts.
    - [origin_uri] (IV35), [absolute_uri] (IV36): [r->unparsed_uri] is the
      target of an origin-form request, and is shorter than the target of
      an absolute-form one; [target_uri_of]: in both it is
      [ReqLineUri.uri_of] of the target, now without the premise
      [c_req = CAcc _ _ _] of [ImplTarget.c_uri_bridge].
    - [caller_contract] (IV33): the same from the caller's pointers into
      its own buffer, however the line was read (M13).
    - [local_contracts_t] (IV39): the five local contracts with [HandR],
      [TgtR] and [CloseR] from the program's side; the connection model and
      PES are in [IVNgxTargetConn] and [IVNgxTargetPES]. *)

From Stdlib Require Import String List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes.
From FvHttp Require NgxReqLine NgxReq NgxPolicy.
From NginxFV Require SpecRequestLine SpecProcessLine SpecLineCaller SpecTarget.
From FvNgxBridge Require ReqLineStep BridgeReqLine ReqLineUri ImplDecide ImplTarget.
From FvNgxBridge Require PCNgxDecide IVNgxClose IVNgxHand.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Module RL := NginxFV.SpecRequestLine.
Module CL := NginxFV.SpecLineCaller.
Module ST := NginxFV.SpecTarget.
Module N := FvHttp.NgxReqLine.
Module D := FvNgxBridge.ImplDecide.
Module T := FvNgxBridge.ImplTarget.
Module U := FvNgxBridge.ReqLineUri.
Module RS := FvNgxBridge.ReqLineStep.

Local Abbreviation bz := RS.bz.
Local Abbreviation zs := RS.zs.

(** ** The history is what the reference reader accumulates *)

(** The target in a state of the reference reader, reversed as there. *)
Definition rtgt (r : N.rst) : bytes :=
  match r with
  | N.RStart | N.RMethod _ | N.RSpBeforeUri _ | N.RSpBeforeHost _ => []
  | N.RSchema _ t | N.RSchemaSlash _ t | N.RSchemaSlash2 _ t | N.RHostStart _ t | N.RHost _ t | N.RHostEnd _ t
  | N.RHostIp _ t | N.RPortStart _ t | N.RPort _ t | N.RAfterSlash _ t | N.RCheckUri _ t | N.RUri _ t
  | N.RHttp09 _ t | N.RH _ t | N.RHT _ t | N.RHTT _ t | N.RHTTP _ t | N.RFirstMajor _ t
  | N.RMajor _ t _ | N.RFirstMinor _ t _ | N.RMinor _ t _ _ | N.RSpAfterDigit _ t _ _ | N.RAlmost _ t _ _ => t
  end.

Definition rin (r : N.rst) : bool :=
  match r with
  | N.RSchema _ _ | N.RSchemaSlash _ _ | N.RSchemaSlash2 _ _ | N.RHostStart _ _ | N.RHost _ _ | N.RHostEnd _ _
  | N.RHostIp _ _ | N.RPortStart _ _ | N.RPort _ _ | N.RAfterSlash _ _ | N.RCheckUri _ _ | N.RUri _ _ => true
  | _ => false
  end.

Lemma rstep_tgt r c :
  match N.rstep r c with
  | N.RNext r' => rtgt r' = if rin r' then c :: rtgt r else rtgt r
  | N.RDone _ t _ _ => t = rtgt r
  | N.RInvalid => True
  end.
Proof.
  destruct r; cbn [N.rstep rtgt];
    unfold N.host_start_step, N.host_step, N.host_end_step, N.port_step, N.port_rest;
    repeat match goal with |- context [if ?b then _ else _] =>
      match b with rin _ => fail 1 | _ => destruct b end end;
    try exact I; try reflexivity.
Qed.

Lemma r_state x k r s : RS.R x k r s -> ST.in_tgt (RL.s_q s) = rin r.
Proof. destruct r; cbn [RS.R rin]; intros H; destruct H as [-> _]; reflexivity. Qed.

(** [ReqLineStep.step_ok] gives the states; the bytes recorded follow. *)
Lemma hist_sim x : forall fuel k r s, length x - k < fuel -> k <= length x -> RS.R x k r s ->
  match N.rrun fuel r (skipn k x) with
  | N.LDone (_, t, _) _ => ST.thist (zs x) (Z.of_nat k) (zs (skipn k x)) s (zs (rev (rtgt r))) = zs t
  | _ => True
  end.
Proof.
  induction fuel as [|f IH]; intros k r s Hf Hk HR; [lia|].
  destruct (Nat.eq_dec k (length x)) as [->|Hlt]; [rewrite skipn_all; exact I|].
  assert (Hk' : k < length x) by lia. rewrite (RS.skipn_cons_nth x k Hk').
  change (zs (nth k x x00 :: skipn (S k) x)) with (bz (nth k x x00) :: zs (skipn (S k) x)). cbn [ST.thist].
  rewrite N.rrun_cons.
  pose proof (RS.step_ok x k r s Hk' HR) as Hs. unfold RS.step_rel in Hs.
  pose proof (rstep_tgt r (nth k x x00)) as Ht.
  destruct (N.rstep r (nth k x x00)) as [r'|m t maj mi|];
    destruct (RL.step (zs x) (Z.of_nat k) s (bz (nth k x x00))) as [s'|s'|rc s']; try contradiction; try exact I.
  - replace (Z.of_nat k + 1)%Z with (Z.of_nat (S k)) by lia.
    rewrite (r_state _ _ _ _ Hs).
    replace (if rin r' then zs (rev (rtgt r)) ++ [bz (nth k x x00)] else zs (rev (rtgt r))) with (zs (rev (rtgt r'))).
    + apply IH; [lia|lia|exact Hs].
    + rewrite Ht. destruct (rin r'); [|reflexivity]. cbn [rev]. unfold RS.zs. rewrite map_app. reflexivity.
  - unfold N.rfin. destruct (_ && _); [exact I|]. rewrite Ht. reflexivity.
Qed.

Theorem reach_hist x m t v x' : N.ngx_reqline x = N.LDone (m, t, v) x' -> ST.target_history (zs x) = zs t.
Proof.
  intros E. unfold N.ngx_reqline in E.
  assert (HR : RS.R x 0 N.RStart RL.fresh) by (cbn [RS.R]; unfold RS.Pre, RS.Maj0, RL.fresh; RL.st_simpl; repeat split; reflexivity).
  pose proof (hist_sim x (S (length x)) 0 N.RStart RL.fresh ltac:(lia) ltac:(lia) HR) as H.
  rewrite skipn_O in H. rewrite E in H. exact H.
Qed.

(** ** IV38: the contract *)

Lemma isb_zs x : Forall ST.isb (zs x).
Proof. apply Forall_forall. intros z H. apply in_map_iff in H as (b & <- & _). destruct b; vm_compute; split; congruence. Qed.

Lemma zs_bs s : Forall ST.isb s -> zs (D.bs s) = s.
Proof.
  intros H. unfold D.bs, RS.zs. rewrite map_map. rewrite <- (map_id s) at 2. apply map_ext_in. intros z Hz.
  rewrite Forall_forall in H. specialize (H z Hz). unfold ST.isb in H. unfold D.zb, RS.bz.
  destruct (Byte.of_nat (Z.to_nat z)) as [b|] eqn:E.
  - apply Byte.to_of_nat in E. rewrite E. lia.
  - exfalso. apply Byte.of_nat_None_iff in E. lia.
Qed.

(** What NGX_OK is for the reference reader. *)
Lemma ok_done x : RL.r_rc (RL.parse (zs x) 0 RL.fresh) = RL.NGX_OK ->
  exists m t v x', N.ngx_reqline x = N.LDone (m, t, v) x' /\ RL.s_method (RL.r_st (RL.parse (zs x) 0 RL.fresh)) = RS.mval m.
Proof.
  intros H. pose proof (BridgeReqLine.reqline_bridge x) as B. cbv zeta in B.
  destruct (N.ngx_reqline x) as [[[m t] [maj mi]] x'| |].
  - destruct B as (_ & _ & _ & M & _). exists m, t, (maj, mi), x'. split; [reflexivity|exact M].
  - exfalso. rewrite H in B. vm_compute in B. intuition discriminate.
  - exfalso. rewrite H in B. vm_compute in B. discriminate.
Qed.

Theorem target_contract s t : ST.TargetP s t -> t = D.t_target s.
Proof.
  intros H. rewrite (ST.target_hist s t H). destruct H as (f & Hb & Hr & _).
  rewrite <- (zs_bs s Hb) in Hr |- * at 1. destruct (ok_done _ Hr) as (m & t0 & v & x' & E & _).
  rewrite (reach_hist _ _ _ _ _ E). unfold D.t_target. rewrite E. reflexivity.
Qed.

(** The contract as an interface: what is left to show of any other
    program-side relation, such as e2e/TargetLink.v's on the values in
    memory (docs/pc-cross-build.tsv, X3). *)
Definition TargetOf (TgtR : list Z -> list Z -> Prop) : Prop := forall s t, TgtR s t -> t = D.t_target s.

Theorem target_of : TargetOf ST.TargetP.
Proof. exact target_contract. Qed.

(** On the lines the function accepts, [TargetP] is the graph. *)
Theorem target_graph x t : RL.r_rc (RL.parse (zs x) 0 RL.fresh) = RL.NGX_OK ->
  (ST.TargetP (zs x) t <-> t = D.t_target (zs x)).
Proof.
  intros H. split; [apply target_contract|]. intros ->.
  pose proof (ST.target_total _ (isb_zs x) H) as T. rewrite <- (target_contract _ _ T). exact T.
Qed.

(** ** IV33: from the caller's own pointers *)

Theorem caller_contract w c t : CL.LStar (CL.Cfg w 0 0 RL.PNull 0 RL.fresh) c ->
  ST.TargetC c t -> t = D.t_target (CL.c_w c).
Proof. intros S H. exact (target_contract _ _ (ST.target_caller w c t S H)). Qed.

(** ** IV35, IV36: the URI *)

(** [ImplTarget.c_uri] and [SpecTarget.uri_bytes] cut the same bytes. *)
Lemma c_uri_bytes f s t : ST.TargetF f s t -> f <> ST.FAuthority ->
  T.c_uri s = ST.uri_bytes s (RL.r_st (RL.parse s 0 RL.fresh)).
Proof.
  intros (Hb & Hr & a & e & Sp & _) Nf.
  destruct (ST.target_end s Hb Hr) as (f' & a' & e' & Sp' & ((A & _) & _) & _ & _ & F).
  destruct (ST.span_det _ _ _ _ _ _ _ Sp Sp') as (<- & <- & <-).
  assert (P : forall u, RL.s_us (RL.r_st (RL.parse s 0 RL.fresh)) = RL.PAt u -> (0 <= u)%Z).
  { intros u Hu. destruct f; cbn [ST.FormI] in F.
    - inversion Sp; subst. assert (u = a) by congruence. lia.
    - destruct F as (z & E & _ & R & _). assert (u = z) by congruence. lia.
    - destruct F as (z & E & _ & R & _). assert (u = z) by congruence. lia.
    - contradiction. }
  unfold T.c_uri, ST.uri_bytes, D.zsl, SpecProcessLine.seg.
  change T.RL.parse with RL.parse. change T.RL.fresh with RL.fresh. change T.RL.r_st with RL.r_st.
  destruct (RL.s_us (RL.r_st (RL.parse s 0 RL.fresh))) as [| |u]; try reflexivity.
  destruct (RL.s_ue (RL.r_st (RL.parse s 0 RL.fresh))) as [| |v]; try reflexivity.
  rewrite Z2Nat.inj_sub by (apply P; reflexivity). reflexivity.
Qed.

(** Origin-form: what nginx stores as the URI is the target. *)
Theorem origin_uri s t : ST.TargetF ST.FOrigin s t -> T.c_uri s = t /\ T.c_uri s = D.t_target s.
Proof.
  intros H. rewrite (c_uri_bytes _ _ _ H ltac:(discriminate)). destruct (ST.target_uri _ _ _ H) as [E _]. rewrite E.
  split; [reflexivity|]. apply target_contract. exists ST.FOrigin. exact H.
Qed.

(** Absolute-form: the URI is a proper part of the target, never all of
    it, so a theorem about the URI is not one about the target. *)
Theorem absolute_uri f s t : ST.TargetF f s t -> f = ST.FAbsPath \/ f = ST.FAbsBare ->
  (exists p q, t = p ++ T.c_uri s ++ q /\ p <> []) /\ length (T.c_uri s) < length t /\ T.c_uri s <> D.t_target s.
Proof.
  intros H Hf.
  assert (E : exists p q, t = p ++ T.c_uri s ++ q /\ p <> []).
  { rewrite (c_uri_bytes _ _ _ H ltac:(destruct Hf as [-> | ->]; discriminate)).
    pose proof (ST.target_uri _ _ _ H) as U. cbv zeta in U. destruct Hf as [-> | ->].
    - destruct U as (p & b & r & E & Np & _). exists p, []. rewrite app_nil_r. split; assumption.
    - destruct U as (_ & p & q & E & Np & _). exists p, q. split; assumption. }
  assert (L : length (T.c_uri s) < length t).
  { destruct E as (p & q & -> & Np). rewrite !length_app. destruct p; [contradiction|]. cbn. lia. }
  split; [exact E|]. split; [exact L|]. rewrite <- (target_contract s t (ex_intro _ f H)). intros X. rewrite X in L. lia.
Qed.

(** Both forms, exactly: the URI is [uri_of] of the target.  Unlike
    [ImplTarget.c_uri_bridge] this does not ask that the reference
    decision [c_req] accept the request. *)
Theorem target_uri_of f s t : ST.TargetF f s t -> f <> ST.FAuthority -> T.c_uri s = zs (U.uri_of (D.bs t)).
Proof.
  intros H Nf. pose proof (target_contract s t (ex_intro _ f H)) as Et. destruct H as (Hb & Hr & a & e & Sp & _).
  rewrite <- (zs_bs s Hb) in Hr, Sp, Et |- *. set (x := D.bs s) in *. clearbody x.
  destruct (ok_done _ Hr) as (m & t0 & v & x' & E & M).
  assert (Et' : t = zs t0) by (rewrite Et; unfold D.t_target; rewrite D.bs_zs, E; reflexivity).
  assert (Nc : N.is_connect (rev m) = false).
  { destruct (N.is_connect (rev m)) eqn:C; [|reflexivity]. exfalso.
    rewrite RS.is_connect_mval, rev_involutive, <- M in C. apply Z.eqb_eq in C.
    inversion Sp; subst; congruence. }
  destruct (U.reqline_uri x m t0 v x' E Nc) as (u & w & H1 & H2 & H3 & H4 & H5 & _).
  unfold T.c_uri. change T.RL.parse with RL.parse. change T.RL.fresh with RL.fresh. change T.RL.r_st with RL.r_st.
  rewrite H1, H2, D.zsl_zs, !Nat2Z.id, H5, Et', D.bs_zs. reflexivity.
Qed.

(** ** IV37: where the forms apply *)

(** CONNECT is a form of the request line, not of an accepted request:
    [ngx_http_process_request_header] refuses it ([allow_connect] off), so
    an accepted request has one of the three other forms. *)
Theorem accepted_form early s q r c f t : D.c_req early s = D.CAcc q r c -> ST.TargetF f s t ->
  f <> ST.FAuthority /\ t = D.c_t q.
Proof.
  intros A H. pose proof (target_contract s t (ex_intro _ f H)) as Et. destruct H as (Hb & Hr & a & e & Sp & _).
  rewrite <- (zs_bs s Hb) in Hr, Sp, Et, A. set (x := D.bs s) in *. clearbody x.
  rewrite D.c_req_enc in A. unfold NgxPolicy.ngx_full_mr_close in A.
  destruct (NgxReq.ngx_req D.lim x) as [m t1 v fs b r0 c0| |] eqn:E; try discriminate.
  cbn [D.cenc] in A. injection A as <- _ _. cbn [D.c_t].
  destruct (D.ngx_req_line _ _ _ _ _ _ _ _ _ E) as [x1 E1].
  destruct (T.ngx_req_method _ _ _ _ _ _ _ _ _ E) as [_ Hc].
  split; [|rewrite Et; unfold D.t_target; rewrite D.bs_zs, E1; reflexivity].
  intros ->. destruct (ok_done _ Hr) as (m' & t' & v' & x' & E' & M). rewrite E1 in E'. injection E' as <- <- <- <-.
  assert (C : N.is_connect (rev m) = false) by (rewrite BridgeReqLine.is_connect_s2b, rev_involutive, <- T.s_connect_eq; exact Hc).
  rewrite RS.is_connect_mval, rev_involutive, <- M in C. apply Z.eqb_neq in C. inversion Sp; subst; contradiction.
Qed.

(** ** IV39: with the header handlers and the close decision *)

Theorem local_contracts_t on Call Disp KR HostR PrhR :
  IVNgxHand.HandlerContracts on Call Disp -> IVNgxClose.KeepaliveOf KR ->
  (forall s st b, HostR s st b -> b = D.c_host_ok s st) ->
  (forall i o, PrhR i o -> o = IVNgxClose.P.spec_process_request_header i) ->
  PCNgxDecide.LocalContracts HostR (IVNgxHand.HandP Call Disp) PrhR ST.TargetP (IVNgxClose.CloseK KR).
Proof.
  intros HC HK Lh Lp. exact (IVNgxHand.local_contracts_h on Call Disp KR HostR PrhR ST.TargetP HC HK Lh Lp target_contract).
Qed.

(** ** IV40: not empty *)

(** Every request the reference decision accepts has a target in the
    program's sense, the one the reference reader reports. *)
Theorem accepted_target early x q r c : D.c_req early (zs x) = D.CAcc q r c -> ST.TargetP (zs x) (D.c_t q).
Proof.
  intros A. assert (Hr : RL.r_rc (RL.parse (zs x) 0 RL.fresh) = RL.NGX_OK).
  { unfold D.c_req in A. cbv zeta in A. change D.RL.parse with RL.parse in A. change D.RL.fresh with RL.fresh in A.
    destruct (_ =? D.RL.NGX_AGAIN)%Z; [discriminate|]. destruct (negb _) eqn:E in A; [discriminate|].
    apply negb_false_iff, Z.eqb_eq in E. exact E. }
  pose proof (ST.target_total _ (isb_zs x) Hr) as H. pose proof H as (f & F).
  destruct (accepted_form early _ _ _ _ f _ A F) as (_ & <-). exact H.
Qed.

(** The absolute-form request of [ImplTarget.c_req_abs_target]: accepted,
    with target [http://a/p] and URI [/p]. *)
Example ex_abs_accepted : ST.TargetP (zs T.ex_abs) (zs (NgxReq.s2b "http://a/p"%string)) /\
  T.c_uri (zs T.ex_abs) = zs (NgxReq.s2b "/p"%string).
Proof.
  destruct T.c_req_abs_target as (q & r & c & A & Q & Ur & _). split; [|exact Ur].
  pose proof (accepted_target _ _ _ _ _ A) as H. pose proof (ST.target_hist _ _ H) as Eh.
  assert (V : ST.target_history (zs T.ex_abs) = zs (NgxReq.s2b "http://a/p"%string)) by (vm_compute; reflexivity).
  rewrite <- V, <- Eh. exact H.
Qed.
