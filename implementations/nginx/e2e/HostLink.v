(** * IV43-IV49: the Host check and the Host handler from their VST contracts

    [IVNgxHost.host_contract] (bridge/) is about a relation [V] of the
    answers of [ngx_http_validate_host], and [HandLink] leaves the calls of
    [ngx_http_process_host] to a premise.  This file is compiled where the
    VST contracts are (units [Host], [RL] and [PHost]) and reads both off:

    - [CheckC] (IV43): the answers of [ngx_http_validate_host], from the
      returned value in the postcondition of its proof [check_body];
      [check_contract]: it satisfies [SpecHostCheck.HostCheck];
    - [HostLine] (IV44): the Host check of [ngx_http_process_request_line],
      from the events of its contract ([Verif_process_line_defs.Host]): the
      request goes on (the header reader or [ngx_http_process_request] is
      reached) or is finalized with 400.  [host_line]: it is
      [HostP CheckC]; [host_line_of]: so it satisfies [HostR]'s contract;
      [host_line_total]: it answers on every accepted line;
    - [HostCall] (IV46, IV48): the answers of [ngx_http_process_host], from
      the postcondition of its proof [host_body]; [host_call]: they are
      [SpecHeadersIn.call_host]'s; [host_fields]: the field after the call;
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
From NginxFV.Host Require VerifLib Verif_host.
From NginxFV.RL Require VerifLib Verif_process_line_defs.
From NginxFV.PHost Require HostDefs Verif_process_host ngx_http_process_host.
From FvHttp Require Bytes Spec NgxReq.
From FvNgxBridge Require ImplDecide PCNgxDecide IVNgxHand IVNgxTarget IVNgxHost.
From FvNgxE2E Require KeepLink HandLink TargetLink.
Import ListNotations.

Module RL := NginxFV.SpecRequestLine.
Module HK := NginxFV.SpecHostCheck.
Module PM := NginxFV.SpecProcessHost.
Module HS := NginxFV.SpecHost.
Module M2 := NginxFV.Host.Verif_host.
Module PL := NginxFV.RL.Verif_process_line_defs.
Module PD := NginxFV.PHost.HostDefs.
Module HB := FvNgxBridge.IVNgxHost.
Module HL := FvNgxE2E.HandLink.
Module S := NginxFV.SpecHeadersIn.

(** The proofs the relations below are read from. *)
Definition check_body := @M2.body_ngx_http_validate_host.
Definition host_body := @NginxFV.PHost.Verif_process_host.body_ngx_http_process_host.

(** The returned value and the SEP list of a postcondition under its
    existentials, at the witnesses given. *)
Ltac open1 p a := lazymatch p with exp ?F => eval cbv beta in (F a) end.

(** ** The answers of ngx_http_validate_host (IV43) *)

Definition check_ret shh shs shp host d s portp pv pool alloc q : val :=
  ltac:(let sp := constr:(M2.ngx_http_validate_host_spec) in
        let sp := eval hnf in sp in
        lazymatch sp with
        | (_, NDmk_funspec _ _ _ _ ?Post) =>
            let p := eval cbv beta iota in (Post (shh, shs, shp, host, d, s, portp, pv, pool, alloc)) in
            let p := open1 p q in
            lazymatch p with context [temp ret_temp ?v] => exact v end
        end).

Local Abbreviation ub := (map Byte.unsigned).

(** The caller asks for no copy ([alloc = 0]).  An answer is a return
    value other than NGX_ERROR (-1: [ngx_pnalloc] gave no memory for the
    lower-case copy): NGX_OK (0), or not. *)
Definition CheckC (h : list Z) (b : bool) : Prop :=
  exists shh shs shp host d s portp pv pool q rc,
    h = ub s /\ Zlength s < Int64.max_unsigned /\ -5 <= rc <= 0 /\
    check_ret shh shs shp host d s portp pv pool 0 q = Vlong (Int64.repr rc) /\ rc <> -1 /\ b = (rc =? 0).

Lemma vl_small a b : -5 <= a <= 0 -> -5 <= b <= 0 -> Vlong (Int64.repr a) = Vlong (Int64.repr b) -> a = b.
Proof.
  intros A B E. assert (Q : Int64.signed (Int64.repr a) = Int64.signed (Int64.repr b)) by congruence.
  rewrite !Int64.signed_repr in Q by (change Int64.min_signed with (-9223372036854775808);
    change Int64.max_signed with 9223372036854775807; lia). exact Q.
Qed.

Lemma vh_ret_cases m q :
  M2.vh_ret m 0 q = match m with None => -5 | Some _ => if eq_dec (M2.vh_ret m 0 q) (-1) then -1 else 0 end.
Proof.
  unfold M2.vh_ret. destruct m as [[[h p] u]|]; [|reflexivity]. destruct (M2.does_alloc 0 u); [|reflexivity].
  destruct (eq_dec q nullval); reflexivity.
Qed.

Theorem check_contract : HK.HostCheck CheckC.
Proof.
  intros h b (shh & shs & shp & host & d & s & portp & pv & pool & q & rc & -> & _ & R & E & N & ->).
  unfold check_ret in E. change (NginxFV.Host.VerifLib.bytes s) with (ub s) in E.
  pose proof (vh_ret_cases (HS.host_model (ub s)) q) as C.
  destruct (HS.host_model (ub s)) as [m|] eqn:Hm.
  - destruct (eq_dec (M2.vh_ret (Some m) 0 q) (-1)) as [D|D].
    + rewrite D in E. apply vl_small in E; [congruence|lia|lia].
    + rewrite C in E. apply vl_small in E; [subst rc; reflexivity|lia|lia].
  - rewrite C in E. apply vl_small in E; [subst rc; reflexivity|lia|lia].
Qed.

Definition some_ptr : val := Vptr 1%positive Ptrofs.zero.
Lemma some_ptr_ok : some_ptr <> nullval.
Proof. discriminate. Qed.

Theorem check_total s : Zlength s < Int64.max_unsigned ->
  CheckC (ub s) (match HS.host_model (ub s) with Some _ => true | None => false end).
Proof.
  intros L. exists Tsh, Tsh, Tsh, nullval, nullval, s, nullval, Vundef, nullval, some_ptr,
    (match HS.host_model (ub s) with Some _ => 0 | None => -5 end).
  split; [reflexivity|]. split; [exact L|]. split; [destruct (HS.host_model _); lia|]. split.
  - unfold check_ret. change (NginxFV.Host.VerifLib.bytes s) with (ub s). unfold M2.vh_ret.
    destruct (HS.host_model (ub s)) as [[[h p] u]|]; [|reflexivity]. destruct (M2.does_alloc 0 u); [|reflexivity].
    rewrite if_false by exact some_ptr_ok. reflexivity.
  - destruct (HS.host_model _); split; (lia || reflexivity).
Qed.

(** *** The two callers use the same functions *)

Theorem same_ret_line m alloc q : PL.vh_ret m alloc q = M2.vh_ret m alloc q.
Proof. reflexivity. Qed.
Theorem same_ret_handler m alloc q : PD.vh_ret m alloc q = M2.vh_ret m alloc q.
Proof. reflexivity. Qed.
Theorem same_host_line m n d alloc q : PL.vh_host m n d alloc q = M2.vh_host m n d alloc q.
Proof. reflexivity. Qed.
Theorem same_host_handler m n d alloc q : PD.vh_host m n d alloc q = M2.vh_host m n d alloc q.
Proof. reflexivity. Qed.
Theorem same_port_line m alloc q pv : PL.vh_port m alloc q pv = M2.vh_port m alloc q pv.
Proof. reflexivity. Qed.
Theorem same_port_handler m alloc q pv : PD.vh_port m alloc q pv = M2.vh_port m alloc q pv.
Proof. reflexivity. Qed.

(** ** The Host check of the request line (IV44) *)

Definition refused (E : list PL.ev) : Prop := exists X, In (PL.EvFinalize 400 X) E.
Definition passed (E : list PL.ev) : Prop := exists X, In (PL.EvHeaders X) E \/ In (PL.EvProcess X) E.

(** [host_start] and [host_end] lie in the line. *)
Definition in_line (m : RL.st) (n : Z) : Prop :=
  RL.s_he m = RL.PNull \/ exists hs he, RL.s_hs m = RL.PAt hs /\ RL.s_he m = RL.PAt he /\ 0 <= hs <= he /\ he <= n.

(** [S0]: the caller's state after the scheme; its header buffer holds
    the line [s].  Neither [refused] nor [passed]: the environment ended
    the request (memory, virtual server). *)
Definition HostLine (sz : list Z) (m : RL.st) (b : bool) : Prop :=
  exists F gv S0 ver E fin s,
    sz = ub s /\ Zlength s < Int64.max_unsigned /\
    sublist 0 (Zlength s) (PL.q_cts (PL.x_q S0)) = map Vubyte s /\ in_line m (Zlength s) /\
    PL.Host F gv S0 m ver E fin /\ ((b = true /\ passed E) \/ (b = false /\ refused E)).

Lemma next_not_refused F gv S0 ver E fin : PL.Next F gv S0 ver E fin -> ~ refused E.
Proof. intros H [X I]. destruct H; cbn [In] in I; intuition discriminate. Qed.

Lemma log_events (P : PL.ev -> Prop) lvl e x l : In x (PL.logif lvl e ++ l) -> x = e \/ In x l.
Proof. unfold PL.logif. destruct (7 <=? lvl); cbn [app In]; intuition. Qed.

Lemma vubyte_inj a b : map Vubyte a = map Vubyte b -> a = b.
Proof.
  revert b. induction a as [|x a IH]; intros [|y b] H; try discriminate; [reflexivity|].
  pose proof (f_equal (hd Vundef) H) as H1. pose proof (f_equal (@tl val) H) as H2. cbn [map hd tl] in H1, H2.
  f_equal; [|exact (IH b H2)].
  pose proof (f_equal (fun v => match v with Vint i => Int.unsigned i | _ => 0 end) H1) as Q. unfold Vubyte in Q. cbv beta iota in Q.
  pose proof (Byte.unsigned_range x). pose proof (Byte.unsigned_range y). change Byte.modulus with 256 in *.
  rewrite !Int.unsigned_repr in Q by (change Int.max_unsigned with 4294967295; lia).
  rewrite <- (Byte.repr_unsigned x), <- (Byte.repr_unsigned y), Q. reflexivity.
Qed.

(** The bytes that the caller hands to the check are the segment. *)
Lemma seg_bytes cts s hs he sh : sublist 0 (Zlength s) cts = map Vubyte s -> 0 <= hs <= he -> he <= Zlength s ->
  sublist hs he cts = map Vubyte sh -> ub sh = SpecProcessLine.seg (ub s) hs he /\ Zlength sh <= Zlength s.
Proof.
  intros C R L H.
  assert (E : sublist hs he (sublist 0 (Zlength s) cts) = sublist hs he cts).
  { rewrite sublist_sublist by lia. f_equal; lia. }
  rewrite <- E, C, sublist_map in H. apply vubyte_inj in H. subst sh. split.
  - rewrite <- sublist_map. unfold sublist, SpecProcessLine.seg. rewrite skipn_firstn_comm. f_equal. lia.
  - rewrite Zlength_sublist by lia. lia.
Qed.

Lemma blen_ub s : SpecProcessLine.blen (ub s) = Zlength s.
Proof. unfold SpecProcessLine.blen. rewrite length_map, Zlength_correct. reflexivity. Qed.

Lemma check_at s q rc : Zlength s < Int64.max_unsigned -> PL.vh_ret (HS.host_model (ub s)) 0 q = rc -> -5 <= rc <= 0 -> rc <> -1 ->
  CheckC (ub s) (rc =? 0).
Proof.
  intros L E R N. exists Tsh, Tsh, Tsh, nullval, nullval, s, nullval, Vundef, nullval, q, rc.
  split; [reflexivity|]. split; [exact L|]. split; [exact R|]. split; [|split; [exact N|reflexivity]].
  unfold check_ret. change (NginxFV.Host.VerifLib.bytes s) with (ub s). rewrite <- same_ret_line, E. reflexivity.
Qed.

(** The caller's events are the check's answer on the segment. *)
Theorem host_line sz m b : HostLine sz m b -> HK.HostP CheckC sz m b.
Proof.
  intros (F & gv & S0 & ver & E & fin & s & -> & Ls & Cts & Il & H & B).
  assert (Seg : forall hs he sh, RL.s_hs m = RL.PAt hs -> RL.s_he m = RL.PAt he ->
    sublist hs he (PL.q_cts (PL.x_q S0)) = map Vubyte sh ->
    0 <= hs <= he /\ he <= SpecProcessLine.blen (ub s) /\ ub sh = SpecProcessLine.seg (ub s) hs he /\ Zlength sh < Int64.max_unsigned).
  { intros hs he sh H1 H2 H3. destruct Il as [Il|(hs' & he' & I1 & I2 & I3 & I4)]; [congruence|].
    assert (hs' = hs) by congruence. assert (he' = he) by congruence. subst hs' he'.
    destruct (seg_bytes _ _ _ _ _ Cts I3 I4 H3) as [G1 G2]. rewrite blen_ub. repeat split; try lia; exact G1. }
  destruct H as [E fin He HN|hs he sh q H1 H2 H3 H4|hs he sh q H1 H2 H3 H4|hs he sh q H1 H2 H3 H4|hs he sh q rcv E fin H1 H2 H3 H4 H5 HN].
  - destruct B as [[-> _]|[_ Rf]]; [|destruct (next_not_refused _ _ _ _ _ _ HN Rf)]. apply HK.HpNone. right. exact He.
  - destruct (Seg _ _ _ H1 H2 H3) as (G1 & G2 & G3 & G4).
    assert (b = false) as ->.
    { destruct B as [[_ [X [P|P]]]|[-> _]]; [| |reflexivity]; apply (log_events (fun _ => True)) in P as [P|[P|[]]]; discriminate. }
    refine (HK.HpSome _ _ _ hs he _ H1 H2 G1 G2 _). rewrite <- G3.
    exact (check_at sh q (-5) G4 H4 ltac:(lia) ltac:(lia)).
  - exfalso. destruct B as [[_ [X P]]|[_ [X P]]]; cbn [In] in P; intuition discriminate.
  - exfalso. destruct B as [[_ [X P]]|[_ [X P]]]; cbn [In] in P; intuition discriminate.
  - destruct (Seg _ _ _ H1 H2 H3) as (G1 & G2 & G3 & G4).
    assert (b = true) as ->.
    { destruct B as [[-> _]|[_ [X [P|P]]]]; [reflexivity|discriminate|].
      exfalso. exact (next_not_refused _ _ _ _ _ _ HN (ex_intro _ X P)). }
    refine (HK.HpSome _ _ _ hs he _ H1 H2 G1 G2 _). rewrite <- G3.
    exact (check_at sh q 0 G4 H4 ltac:(lia) ltac:(lia)).
Qed.

(** IV48: the contract of [HostR]. *)
Theorem host_line_of : HB.HostOf HostLine.
Proof. intros sz m b H. exact (HB.host_contract CheckC check_contract sz m b (host_line sz m b H)). Qed.

(** On every line that the parser accepts there is a run of the caller's
    contract that answers. *)
Theorem host_line_total s : Zlength s < Int64.max_unsigned -> RL.r_rc (RL.parse (ub s) 0 RL.fresh) = RL.NGX_OK ->
  exists b, HostLine (ub s) (RL.r_st (RL.parse (ub s) 0 RL.fresh)) b.
Proof.
  intros Ls Hr. pose proof (HK.host_seg _ Hr) as G. cbv zeta in G. rewrite blen_ub in G.
  set (m := RL.r_st (RL.parse (ub s) 0 RL.fresh)) in *. clearbody m. clear Hr.
  set (F := PL.FX nullval nullval nullval nullval nullval nullval 0 0 nullval).
  set (gv := (fun _ => nullval) : globals).
  set (S0 := PL.XS (PL.RQ 0 0 0 nullval 0 (Zlength s) (map Vubyte s)) nullval nullval (Zlength s) 0 nullval
               (PL.LF (default_val PL.t_list) (nullval, nullval) (nullval, nullval) (nullval, nullval) nullval (nullval, nullval) nullval nullval)
               (PL.PF nullval nullval nullval nullval nullval nullval nullval nullval nullval nullval nullval nullval nullval nullval
                  nullval nullval nullval nullval nullval nullval nullval)).
  assert (C : sublist 0 (Zlength s) (PL.q_cts (PL.x_q S0)) = map Vubyte s).
  { change (sublist 0 (Zlength s) (map Vubyte s) = map Vubyte s). apply sublist_same; [reflexivity|]. rewrite Zlength_map. reflexivity. }
  pose proof (fun X => PL.next_headers F gv X 1001 some_ptr ltac:(lia) I) as Nx.
  destruct G as [N|(hs & he & H1 & H2 & R & L)].
  - exists true, F, gv, S0, 1001. do 2 eexists. exists s. split; [reflexivity|]. split; [exact Ls|]. split; [exact C|].
    split; [left; exact N|]. split; [exact (PL.host_none F gv S0 m 1001 _ _ N (Nx S0))|]. left. split; [reflexivity|].
    eexists. left. left. reflexivity.
  - set (sh := sublist hs he s).
    assert (Sh : sublist hs he (PL.q_cts (PL.x_q S0)) = map Vubyte sh) by (change (sublist hs he (map Vubyte s) = map Vubyte sh); unfold sh; apply sublist_map).
    assert (Il : in_line m (Zlength s)) by (right; exists hs, he; auto).
    destruct (HS.host_model (ub sh)) as [k|] eqn:Hm.
    + assert (V : PL.vh_ret (HS.host_model (ub sh)) 0 some_ptr = HS.NGX_OK).
      { rewrite Hm. destruct k as [[h p] u]. unfold PL.vh_ret. destruct (PL.does_alloc 0 u); [|reflexivity].
        rewrite if_false by exact some_ptr_ok. reflexivity. }
      exists true, F, gv, S0, 1001. do 2 eexists. exists s. split; [reflexivity|]. split; [exact Ls|]. split; [exact C|].
      split; [exact Il|]. split; [exact (PL.host_ok F gv S0 m 1001 hs he sh some_ptr 0 _ _ H1 H2 Sh V ltac:(discriminate) (Nx _))|].
      left. split; [reflexivity|]. eexists. left. right. left. reflexivity.
    + assert (V : PL.vh_ret (HS.host_model (ub sh)) 0 some_ptr = PL.NGX_DECLINED) by (rewrite Hm; reflexivity).
      exists false, F, gv, S0, 1001. do 2 eexists. exists s. split; [reflexivity|]. split; [exact Ls|]. split; [exact C|].
      split; [exact Il|]. split; [exact (PL.host_declined F gv S0 m 1001 hs he sh some_ptr H1 H2 Sh V)|].
      right. split; [reflexivity|]. exists S0. apply in_or_app. right. left. reflexivity.
Qed.

(** ** The Host handler (IV46, IV48) *)

Section Handler.
  Import NginxFV.PHost.HostDefs.
  Import NginxFV.PHost.ngx_http_process_host.

  (** The arguments of the contract's precondition, and the witnesses of
      its postcondition: the pointer [ngx_pnalloc] gave, the answer of
      [ngx_http_set_virtual_server]. *)
  Definition host_ret (y : hargs) (off : Z) (nv : val) (x : unit) (l : list Z) (g : nat) (gv : globals)
      (q : val) (rv : bool) (x' : unit) (code : Z) : val :=
    ltac:(let sp := constr:(ngx_http_process_host_spec HL.no_rest) in
          let sp := eval hnf in sp in
          lazymatch sp with
          | (_, NDmk_funspec _ _ _ _ ?Post) =>
              let p := eval cbv beta iota in (Post (y, off, nv, x, l, g, gv)) in
              let p := open1 p q in let p := open1 p rv in let p := open1 p x' in let p := open1 p code in
              lazymatch p with context [temp ret_temp ?v] => exact v end
          end).
  Definition host_sep (y : hargs) (off : Z) (nv : val) (x : unit) (l : list Z) (g : nat) (gv : globals)
      (q : val) (rv : bool) (x' : unit) (code : Z) : list mpred :=
    ltac:(let sp := constr:(ngx_http_process_host_spec HL.no_rest) in
          let sp := eval hnf in sp in
          lazymatch sp with
          | (_, NDmk_funspec _ _ _ _ ?Post) =>
              let p := eval cbv beta iota in (Post (y, off, nv, x, l, g, gv)) in
              let p := open1 p q in let p := open1 p rv in let p := open1 p x' in let p := open1 p code in
              lazymatch p with context [SEPx ?S] => exact S end
          end).
  Definition host_pre (y : hargs) (off : Z) (nv : val) (x : unit) (l : list Z) (g : nat) (gv : globals) : list mpred :=
    ltac:(HL.pre_sep (ngx_http_process_host_spec HL.no_rest) (y, off, nv, x, l, g, gv)).

  (** Before the call [headers_in.host] is [a_q y]; after NGX_OK it is the
      element, whose [next] is NULL. *)
  Theorem host_fields y off nv x l g gv q rv x' code :
    In (host_mem y (a_q y) nv (vl (a_sl y), a_sd y) (a_pv y)) (host_pre y off nv x l g gv) /\
    (PM.ho_ok (outcome y q rv) = true ->
     fold_right_sepcon (host_sep y off nv x l g gv q rv x' code) |--
       field_at Tsh treq (DOT _headers_in DOT _host) (a_h y) (a_r y) * field_at Tsh telt (DOT _next) nullval (a_h y) * TT).
  Proof.
    split; [left; reflexivity|]. unfold host_sep. cbn [fold_right_sepcon].
    destruct (outcome y q rv); intros O; try discriminate O; cbn [host_post]; unfold host_mem; cancel.
  Qed.

  (** The answer of a call.  [a_q y] is NULL exactly when no Host line is
      stored; the checked bytes are the line's value.  The environment's
      part: a copy that was asked for got memory, and a virtual server
      that was asked for was selected ([ho_env ... = false]). *)
  Definition HostCall (l : S.line) (s : S.hst) (o : option S.hst) : Prop :=
    exists (L : val -> S.line) y off nv x l0 g gv q rv x' code rc,
      (a_q y = nullval <-> S.slots s "host"%string = []) /\ L (a_h y) = l /\ ub (a_hvb y) = snd l /\ -1 <= rc <= 0 /\
      host_ret y off nv x l0 g gv q rv x' code = Vlong (Int64.repr rc) /\ PM.ho_env (outcome y q rv) = false /\
      o = if rc =? 0 then Some (S.mkHst (S.set_slot s "host"%string (map L [a_h y])) (S.ctype s) (S.key l :: S.hist s)) else None.

  (** What the environment's part says. *)
  Theorem env_means y q rv : a_q y = nullval ->
    (PM.ho_env (outcome y q rv) = false <->
     forall h p up, HS.host_model (ub (a_hvb y)) = Some (h, p, up) ->
       (up = true -> q <> nullval) /\ (a_sl y = 0 -> rv = true)).
  Proof.
    intros Eq. unfold outcome, isnull. rewrite Eq, (if_true (nullval = nullval)) by reflexivity.
    unfold PM.process_host. cbn [negb]. change (bytes (a_hvb y)) with (ub (a_hvb y)).
    destruct (HS.host_model (ub (a_hvb y))) as [[[h p] up]|]; [|cbn; split; [discriminate|reflexivity]].
    split.
    - intros O h' p' up' E. injection E as <- <- <-. split.
      + intros -> ->. rewrite if_true in O by reflexivity. discriminate O.
      + intros Z. rewrite Z in O. destruct (up && _)%bool; [discriminate|]. cbn in O. destruct rv; [reflexivity|discriminate].
    - intros H. destruct (H h p up eq_refl) as [A B]. destruct up; cbn [andb].
      + rewrite if_false by exact (A eq_refl). cbn [negb]. destruct (Z.eqb_spec (a_sl y) 0) as [Z|Z]; [rewrite (B Z); reflexivity|reflexivity].
      + destruct (Z.eqb_spec (a_sl y) 0) as [Z|Z]; [rewrite (B Z); reflexivity|reflexivity].
  Qed.

  (** IV48: the calls satisfy the contract that row N8i2 assumed. *)
  Theorem host_call l s o : HostCall l s o -> o = S.call_host l s.
  Proof.
    intros (L & y & off & nv & x & l0 & g & gv & q & rv & x' & code & rc & Hq & HL & Hb & Rc & E & Env & ->).
    unfold host_ret in E.
    assert (O : rc = PM.ho_ret (outcome y q rv)).
    { apply vl_small in E; [congruence| |lia]. unfold PM.ho_ret. destruct (PM.ho_ok _); unfold HS.NGX_OK, HS.NGX_ERR; lia. }
    assert (K : PM.ho_ok (outcome y q rv) =
      match S.slots s "host"%string with [] => match HS.host_model (snd l) with Some _ => true | None => false end | _ => false end).
    { unfold outcome in *. rewrite (PM.process_host_ok _ _ _ _ _ Env). change (bytes (a_hvb y)) with (ub (a_hvb y)). rewrite Hb.
      unfold isnull. destruct (eq_dec (a_q y) nullval) as [Q|Q].
      - rewrite (proj1 Hq Q). cbn [negb andb]. destruct (HS.host_model (snd l)); reflexivity.
      - destruct (S.slots s "host"%string); [destruct (Q (proj2 Hq eq_refl))|reflexivity]. }
    subst rc. unfold PM.ho_ret. rewrite K. unfold S.call_host.
    destruct (S.slots s "host"%string); [|reflexivity]. destruct (HS.host_model (snd l)); [|reflexivity].
    cbn [Z.eqb HS.NGX_OK map]. rewrite HL. reflexivity.
  Qed.

  Theorem host_call_total l s : Forall HL.is_byte (snd l) -> HostCall l s (S.call_host l s).
  Proof.
    intros Hb.
    set (y := HA nullval nullval Tsh nullval nullval nullval Tsh nullval [] Tsh nullval (map Byte.repr (snd l))
      (match S.slots s "host"%string with [] => nullval | _ => some_ptr end) Tsh nullval nullval [] Tsh nullval [] 0 nullval nullval).
    assert (B : ub (a_hvb y) = snd l).
    { cbn. rewrite map_map. induction Hb as [|z v Hz _ IH]; [reflexivity|]. cbn [map]. rewrite IH. f_equal. apply Byte.unsigned_repr. exact Hz. }
    assert (Q : a_q y = nullval <-> S.slots s "host"%string = []) by (cbn; destruct (S.slots s "host"%string); split; (reflexivity || discriminate)).
    assert (Env : PM.ho_env (outcome y some_ptr true) = false).
    { unfold outcome, PM.process_host. destruct (negb (isnull (a_q y))); [reflexivity|].
      destruct (HS.host_model _) as [[[h p] up]|]; [|reflexivity]. unfold isnull. rewrite if_false by exact some_ptr_ok.
      rewrite andb_false_r. reflexivity. }
    exists (fun _ => l), y, 0, nullval, tt, [], 0%nat, (fun _ => nullval), some_ptr, true, tt, 0, (PM.ho_ret (outcome y some_ptr true)).
    split; [exact Q|]. split; [reflexivity|]. split; [exact B|].
    split; [unfold PM.ho_ret; destruct (PM.ho_ok _); unfold HS.NGX_OK, HS.NGX_ERR; lia|]. split; [reflexivity|]. split; [exact Env|].
    assert (K : PM.ho_ok (outcome y some_ptr true) =
      match S.slots s "host"%string with [] => match HS.host_model (snd l) with Some _ => true | None => false end | _ => false end).
    { unfold outcome in *. rewrite (PM.process_host_ok _ _ _ _ _ Env). change (bytes (a_hvb y)) with (ub (a_hvb y)). rewrite B.
      unfold isnull. destruct (eq_dec (a_q y) nullval) as [Q'|Q'].
      - rewrite (proj1 Q Q'). cbn [negb andb]. destruct (HS.host_model (snd l)); reflexivity.
      - destruct (S.slots s "host"%string); [destruct (Q' (proj2 Q eq_refl))|reflexivity]. }
    unfold PM.ho_ret. rewrite K. unfold S.call_host.
    destruct (S.slots s "host"%string); [|reflexivity]. destruct (HS.host_model (snd l)); reflexivity.
  Qed.

  (** IV47: [headers_in.server] after a call that sets it: the length and
      the bytes at the pointer are the name [SpecProcessHost.name_of] of
      the line's value, in the copy or in place. *)
  Theorem server_bytes y q h p up : HS.host_model (ub (a_hvb y)) = Some (h, p, up) -> (up = true -> q <> nullval) ->
    fst (vh_host (HS.host_model (ub (a_hvb y))) (Zlength (a_hvb y)) (a_hvd y) 0 q) = Vlong (Int64.repr h) /\
    snd (vh_host (HS.host_model (ub (a_hvb y))) (Zlength (a_hvb y)) (a_hvd y) 0 q) = (if up then q else a_hvd y) /\
    PM.name_of (ub (a_hvb y)) = Some (if up then map NginxFV.SpecHost.tolower (ub (sublist 0 h (a_hvb y))) else ub (sublist 0 h (a_hvb y))).
  Proof.
    intros E Q. pose proof (PM.host_model_pos _ _ _ _ E) as P.
    assert (T : firstn (Z.to_nat h) (ub (a_hvb y)) = ub (sublist 0 h (a_hvb y))).
    { rewrite sublist_firstn, firstn_map. reflexivity. }
    unfold PM.name_of. rewrite E. unfold vh_host, does_alloc. destruct up; cbn [negb orb Z.eqb].
    - rewrite if_false by exact (Q eq_refl). cbn [fst snd]. unfold PM.lowered_name. rewrite T. auto.
    - cbn [fst snd]. rewrite (PM.name_in_place _ _ _ E), T. auto.
  Qed.
End Handler.

(** ** With the other handlers, the target and the close decision (IV49) *)

(** What stays assumed of the handlers: two of the six. *)
Record RestC2 (Rest : S.CallR) : Prop := mkRestC2 {
  rc2_user_agent : S.UserAgentC Rest;
  rc2_proxy_connection : S.ProxyConnectionC Rest }.

Definition HCall (Rest : S.CallR) : S.CallR := fun h f l s o =>
  match h with S.PHost => HostCall l s o | _ => Rest h f l s o end.

Theorem hcall_rest Rest : RestC2 Rest -> HL.RestC (HCall Rest).
Proof. intros [A B]. split; [intros f l s o; exact (host_call l s o)|exact A|exact B]. Qed.

Theorem hand_contract_ch on Rest T : RestC2 Rest -> S.RunTable on T ->
  forall fs o, HL.H.HandP (HL.CCall (HCall Rest)) (HL.H.gDisp T) fs o -> o = FvNgxBridge.ImplDecide.t_handle fs.
Proof. intros A R. exact (HL.hand_contract_c on (HCall Rest) T (hcall_rest Rest A) R). Qed.

Section Whole.
  Variable ge : genv.
  Variable on : S.guard -> bool.
  Variable Rest : S.CallR.
  Variable T : NginxFV.SpecHash.table S.target.
  Hypothesis HRest : RestC2 Rest.
  Hypothesis HT : S.RunTable on T.
  Variable PrhR : FvNgxBridge.IVNgxClose.P.prh_in -> FvNgxBridge.IVNgxClose.P.prh_out -> Prop.
  Hypothesis Lprh : forall i o, PrhR i o -> o = FvNgxBridge.IVNgxClose.P.spec_process_request_header i.

  (** Four of the five relations are read off VST contracts or Clight
      executions. *)
  Theorem local_contracts_ch :
    FvNgxBridge.PCNgxDecide.LocalContracts HostLine (HL.HandC (HCall Rest) T) PrhR FvNgxE2E.TargetLink.CTarget
      (FvNgxBridge.IVNgxClose.CloseK (NginxFV.Hnd.KaDefs.KaRun ge)).
  Proof.
    exact (FvNgxE2E.TargetLink.local_contracts_ct ge on (HCall Rest) T (hcall_rest Rest HRest) HT HostLine PrhR host_line_of Lprh).
  Qed.

  Definition conn_evidence_ch early full hostv :=
    FvNgxE2E.TargetLink.conn_evidence_ct ge on (HCall Rest) T (hcall_rest Rest HRest) HT HostLine PrhR host_line_of Lprh early full hostv.
  Definition conn_profile_ch early full hostv :=
    FvNgxE2E.TargetLink.conn_profile_ct ge on (HCall Rest) T (hcall_rest Rest HRest) HT HostLine PrhR host_line_of Lprh early full hostv.
End Whole.
