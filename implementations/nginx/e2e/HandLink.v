(** * IV24, IV25, IV28: nginx's header handlers, VST contracts and connection model in one kernel

    [IVNgxHand] (bridge/) proves [HandP Call Disp fs o -> o = t_handle fs]
    from one contract per handler call.  This file is compiled where the
    VST proofs of the handlers exist (tools/build-e2e.sh, units [Uniq] and
    [Conn]) and gives three of the six calls their meaning from those
    proofs:

    - [UniqueCall]: the answers of [ngx_http_process_unique_header_line];
    - [ConnCall]: those of [ngx_http_process_connection];
    - [LineCall]: those of [ngx_http_process_header_line];

    What of a call's answer comes from where (IV-F06):

    - from the postcondition: the returned value ([unique_ret],
      [conn_ret], [line_ret]); the addresses of the elements that the
      field's list has after the call ([unique_ptrs], [conn_ptrs],
      [line_ptrs]; that these are the lists of the SEP clauses is
      [unique_first], [conn_fields], [line_cells]); [connection_type]
      after [ngx_http_process_connection] ([conn_after]);
    - from the representation: [L], the line that the element at an
      address holds.  The lines stored for the field are [map L] of the
      list's addresses, before the call and after it.  So "the line goes
      to the end" and "the line is the field" are not written into the
      relations; [unique_call], [conn_call], [line_call] prove them;
    - put in by the relations (row N8i6): [L] is the same before and
      after the call; the other fields, and [connection_type] for the two
      handlers that do not own it, are unchanged (the frame of the VST
      triple, which a relation on answers does not show); the ghost
      [hist] gets the name of a line stored by the unique-line handler;

    - [hand_contract_c]: with these calls, the static table's contents in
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
From NginxFV.Uniq Require HdrDefs Verif_unique ngx_http_header_handlers.
From NginxFV.Conn Require HdrModel HdrDefs ConnTypePure Verif_conn Verif_hl ngx_http_header_handlers.
From NginxFV.Hnd Require KaDefs.
From FvHttp Require Bytes Spec.
From FvHttp Require NgxReq.
From FvNgxBridge Require ImplDecide PCNgxDecide IVNgxClose IVNgxHand.
From FvNgxE2E Require KeepLink.
Import ListNotations.

Module S := NginxFV.SpecHeadersIn.
Module H := FvNgxBridge.IVNgxHand.
Module UD := NginxFV.Uniq.HdrDefs.
Module CD := NginxFV.Conn.HdrDefs.

(** ** The proofs the relations below are read from *)

Definition unique_body := @NginxFV.Uniq.Verif_unique.body_ngx_http_process_unique_header_line.
Definition conn_body := @NginxFV.Conn.Verif_conn.body_ngx_http_process_connection.
Definition line_body := @NginxFV.Conn.Verif_hl.body_ngx_http_process_header_line.

Ltac post_ret sp args :=
  let sp := eval hnf in sp in
  lazymatch sp with
  | (_, NDmk_funspec _ _ _ _ ?Post) =>
      let p := eval cbv beta iota in (Post args) in
      lazymatch p with context [temp ret_temp ?v] => exact v end
  end.
Ltac pre_sep sp args :=
  let sp := eval hnf in sp in
  lazymatch sp with
  | (_, NDmk_funspec _ _ _ ?Pre _) =>
      let p := eval cbv beta iota in (Pre args) in
      lazymatch p with context [SEPx ?S] => exact S end
  end.
Ltac post_sep sp args :=
  let sp := eval hnf in sp in
  lazymatch sp with
  | (_, NDmk_funspec _ _ _ _ ?Post) =>
      let p := eval cbv beta iota in (Post args) in
      lazymatch p with context [SEPx ?S] => exact S end
  end.

(** ** ngx_http_process_unique_header_line *)

Section Unique.
  Import NginxFV.Uniq.HdrDefs.
  Import NginxFV.Uniq.ngx_http_header_handlers.
  (** The caller's rest of the request is nothing: [Rq] is generic in the proof. *)
  Definition no_rest (_ : unit) : mpred := emp.

  Definition unique_ret r h off q shc c lg shh hkd hkb hvd hvb shqq qh qkd qkb qvd qvb x l g gv : val :=
    ltac:(post_ret (ngx_http_process_unique_header_line_spec no_rest)
            (r, h, off, q, shc, c, lg, shh, hkd, hkb, hvd, hvb, shqq, qh, qkd, qkb, qvd, qvb, x, l, g, gv)).
  Definition unique_pre r h off q shc c lg shh hkd hkb hvd hvb shqq qh qkd qkb qvd qvb x l g gv : list mpred :=
    ltac:(pre_sep (ngx_http_process_unique_header_line_spec no_rest)
            (r, h, off, q, shc, c, lg, shh, hkd, hkb, hvd, hvb, shqq, qh, qkd, qkb, qvd, qvb, x, l, g, gv)).
  Definition unique_post r h off q shc c lg shh hkd hkb hvd hvb shqq qh qkd qkb qvd qvb x l g gv : list mpred :=
    ltac:(post_sep (ngx_http_process_unique_header_line_spec no_rest)
            (r, h, off, q, shc, c, lg, shh, hkd, hkb, hvd, hvb, shqq, qh, qkd, qkb, qvd, qvb, x, l, g, gv)).

  (** The addresses in the field's list after NGX_OK, read off the
      postcondition: the value of the field. *)
  Definition unique_ptrs (r h : val) (off : Z) : list val :=
    ltac:(let sp := constr:(ngx_http_process_unique_header_line_spec no_rest) in
          let sp := eval hnf in sp in
          lazymatch sp with
          | (_, NDmk_funspec _ _ _ _ ?Post) =>
              let p := eval cbv beta iota in
                (fun q shc c lg shh hkd hkb hvd hvb shqq qh qkd qkb qvd qvb x l g gv =>
                   Post (r, h, off, q, shc, c, lg, shh, hkd, hkb, hvd, hvb, shqq, qh, qkd, qkb, qvd, qvb, x, l, g, gv)) in
              lazymatch p with context [data_at Tsh (tptr telt) ?v (slot r off)] => exact [v] end
          end).

  (** Before the call the field at [off] holds [q]; if [q] is NULL, after
      it the field's list is [unique_ptrs], ended by a NULL [next]. *)
  Theorem unique_first r h off q shc c lg shh hkd hkb hvd hvb shqq qh qkd qkb qvd qvb x l g gv :
    In (data_at Tsh (tptr telt) q (slot r off))
      (unique_pre r h off q shc c lg shh hkd hkb hvd hvb shqq qh qkd qkb qvd qvb x l g gv) /\
    (q = nullval ->
     fold_right_sepcon (unique_post r h off q shc c lg shh hkd hkb hvd hvb shqq qh qkd qkb qvd qvb x l g gv)
       |-- cells (slot r off) (unique_ptrs r h off) * TT).
  Proof.
    split; [left; reflexivity|]. intros ->. unfold unique_post, unique_ptrs. cbn [fold_right_sepcon cells].
    destruct (eq_dec nullval nullval) as [_|N]; [|contradiction]. cancel.
  Qed.

  (** The answer of a call on the field [f], for the element [h] that
      holds the line [l].  The field is NULL exactly when no line is
      stored.  The returned code is NGX_OK (0): the field's lines are
      those of the list after the call; or not: refused. *)
  Definition UniqueCall (f : String.string) (l : S.line) (s : S.hst) (o : option S.hst) : Prop :=
    exists (L : val -> S.line) r h off q rc,
      (q = nullval <-> S.slots s f = []) /\ L h = l /\ -1 <= rc <= 0 /\
      (exists shc c lg shh hkd hkb hvd hvb shqq qh qkd qkb qvd qvb x l0 g gv,
         unique_ret r h off q shc c lg shh hkd hkb hvd hvb shqq qh qkd qkb qvd qvb x l0 g gv = vl rc) /\
      o = if rc =? 0 then Some (S.mkHst (S.set_slot s f (map L (unique_ptrs r h off))) (S.ctype s) (S.key l :: S.hist s))
          else None.

  Lemma vl_code a b : -1 <= a <= 0 -> -1 <= b <= 0 -> vl a = vl b -> a = b.
  Proof.
    intros A B E. assert (Q : Int64.signed (Int64.repr a) = Int64.signed (Int64.repr b)).
    { change (vl a) with (Vlong (Int64.repr a)) in E. change (vl b) with (Vlong (Int64.repr b)) in E. congruence. }
    rewrite !Int64.signed_repr in Q by (change Int64.min_signed with (-9223372036854775808);
      change Int64.max_signed with 9223372036854775807; lia). exact Q.
  Qed.

  (** IV24, from the contract: [UniqueCall] is [SpecHeadersIn.call_unique]. *)
  Theorem unique_call f l s o : UniqueCall f l s o -> o = S.call_unique f l s.
  Proof.
    intros (L & r & h & off & q & rc & Hq & HL & Rrc & (shc & c & lg & shh & hkd & hkb & hvd & hvb & shqq & qh & qkd & qkb & qvd & qvb & x & l0 & g & gv & E) & ->).
    unfold unique_ret in E. unfold S.call_unique. destruct (eq_dec q nullval) as [Q|Q].
    - apply vl_code in E; [|lia|lia]. subst rc. rewrite (proj1 Hq Q).
      cbn [Z.eqb unique_ptrs map]. rewrite HL. reflexivity.
    - apply vl_code in E; [|lia|lia]. subst rc. destruct (S.slots s f) as [|a ls]; [|reflexivity].
      exfalso. exact (Q (proj2 Hq eq_refl)).
  Qed.

  Theorem unique_call_total f l s : UniqueCall f l s (S.call_unique f l s).
  Proof.
    unfold UniqueCall, S.call_unique. destruct (S.slots s f) as [|a ls] eqn:E.
    - exists (fun _ => l), nullval, nullval, 0, nullval, 0. split; [tauto|]. split; [reflexivity|]. split; [lia|]. split; [|reflexivity].
      exists Tsh, nullval, nullval, (Tsh, Tsh), nullval, [], nullval, [], (Tsh, Tsh),
        nullval, nullval, [], nullval, [], tt, [], 0%nat, (fun _ => nullval).
      unfold unique_ret. rewrite if_true by reflexivity. reflexivity.
    - exists (fun _ => l), nullval, nullval, 0, (Vptr 1%positive Ptrofs.zero), (-1).
      split; [split; discriminate|]. split; [reflexivity|]. split; [lia|]. split; [|reflexivity].
      exists Tsh, nullval, nullval, (Tsh, Tsh), nullval, [], nullval, [], (Tsh, Tsh),
        nullval, nullval, [], nullval, [], tt, [], 0%nat, (fun _ => nullval).
      unfold unique_ret. rewrite if_false by discriminate. reflexivity.
  Qed.
End Unique.

(** ** ngx_http_process_connection and ngx_http_process_header_line *)

Section Conn.
  Import NginxFV.Conn.HdrDefs.
  Import NginxFV.Conn.ngx_http_header_handlers.

  Definition conn_ret r h off es shv vd vb ct gv : val :=
    ltac:(post_ret ngx_http_process_connection_spec (r, h, off, es, shv, vd, vb, ct, gv)).
  Definition conn_post r h off es shv vd vb ct gv : list mpred :=
    ltac:(post_sep ngx_http_process_connection_spec (r, h, off, es, shv, vd, vb, ct, gv)).
  Definition conn_pre r h off es shv vd vb ct gv : list mpred :=
    ltac:(pre_sep ngx_http_process_connection_spec (r, h, off, es, shv, vd, vb, ct, gv)).

  (** [headers_in.connection_type] after the call, read off the postcondition. *)
  Definition conn_after (vb : list byte) (ct : val) : val :=
    ltac:(let sp := constr:(ngx_http_process_connection_spec) in
          let sp := eval hnf in sp in
          lazymatch sp with
          | (_, NDmk_funspec _ _ _ _ ?Post) =>
              let p := eval cbv beta iota in (fun r h off es shv vd gv => Post (r, h, off, es, shv, vd, vb, ct, gv)) in
              lazymatch p with context [field_at Tsh treq (DOT _headers_in DOT _connection_type) ?v _] => exact v end
          end).

  (** The addresses in the field's list, before and after the call. *)
  Definition ptrs_of (es : list (val * val)) : list val := map fst es.
  Definition conn_ptrs (r h : val) (off : Z) (es : list (val * val)) : list val :=
    ltac:(let sp := constr:(ngx_http_process_connection_spec) in
          let sp := eval hnf in sp in
          lazymatch sp with
          | (_, NDmk_funspec _ _ _ _ ?Post) =>
              let p := eval cbv beta iota in (fun shv vd vb ct gv => Post (r, h, off, es, shv, vd, vb, ct, gv)) in
              lazymatch p with context [cells (slot r off) ?ps] => exact ps end
          end).

  Theorem conn_fields r h off es shv vd vb ct gv :
    In (field_at Tsh treq (DOT _headers_in DOT _connection_type) ct r) (conn_pre r h off es shv vd vb ct gv) /\
    In (cells (slot r off) (ptrs_of es)) (conn_pre r h off es shv vd vb ct gv) /\
    In (field_at Tsh treq (DOT _headers_in DOT _connection_type) (conn_after vb ct) r) (conn_post r h off es shv vd vb ct gv) /\
    In (cells (slot r off) (conn_ptrs r h off es)) (conn_post r h off es shv vd vb ct gv).
  Proof. unfold conn_pre, conn_post, conn_after, conn_ptrs, ptrs_of. cbn [In]. tauto. Qed.

  Definition is_byte (z : Z) : Prop := 0 <= z <= Byte.max_unsigned.

  (** The value array of the element: the value's bytes and the NUL. *)
  Definition varr (l : S.line) : list byte := map Byte.repr (snd l) ++ [Byte.zero].

  Definition ConnCall (f : String.string) (l : S.line) (s : S.hst) (o : option S.hst) : Prop :=
    Forall is_byte (snd l) /\ 0 <= S.ctype s <= 2 /\
    exists (L : val -> S.line) r h off es k rc, 0 <= k <= 2 /\ -1 <= rc <= 0 /\
      S.slots s f = map L (ptrs_of es) /\ L h = l /\
      conn_after (varr l) (Vint (Int.repr (S.ctype s))) = Vint (Int.repr k) /\
      (exists shv vd gv, conn_ret r h off es shv vd (varr l) (Vint (Int.repr (S.ctype s))) gv = vl rc) /\
      o = if rc =? 0 then Some (S.mkHst (S.set_slot s f (map L (conn_ptrs r h off es))) k (S.hist s)) else None.

  Lemma varr_z l : Forall is_byte (snd l) -> map NginxFV.Conn.LibcGeneral.ub (varr l) = snd l ++ [0].
  Proof.
    intros H. unfold varr. rewrite map_app, map_map. f_equal. induction H as [|z v Hz _ IH]; [reflexivity|].
    cbn [map]. rewrite IH. f_equal. apply Byte.unsigned_repr. exact Hz.
  Qed.

  Lemma conn_after_eq l ct : Forall is_byte (snd l) -> conn_after (varr l) ct =
    match NginxFV.SpecConnType.conn_type (snd l ++ [0]) with Some k => Vint (Int.repr k) | None => ct end.
  Proof. intros H. unfold conn_after. rewrite NginxFV.Conn.ConnTypePure.conn_type_pure, varr_z by exact H. reflexivity. Qed.

  Lemma conn_type_range v k : NginxFV.SpecConnType.conn_type v = Some k -> 0 <= k <= 2.
  Proof.
    unfold NginxFV.SpecConnType.conn_type. destruct (NginxFV.SpecConnType.has_ci _ _); [injection 1 as <-; lia|].
    destruct (NginxFV.SpecConnType.has_ci _ _); [injection 1 as <-; lia|discriminate].
  Qed.

  Lemma vint_small a b : 0 <= a <= 2 -> 0 <= b <= 2 -> Vint (Int.repr a) = Vint (Int.repr b) -> a = b.
  Proof.
    intros A B E. assert (Q : Int.unsigned (Int.repr a) = Int.unsigned (Int.repr b)) by congruence.
    rewrite !Int.unsigned_repr in Q by (change Int.max_unsigned with 4294967295; lia). exact Q.
  Qed.

  (** The list after the call holds the lines from before, then [l]. *)
  Lemma grown (L : val -> S.line) r h off es (l : S.line) (ls : list S.line) : ls = map L (ptrs_of es) -> L h = l -> map L (conn_ptrs r h off es) = ls ++ [l].
  Proof. intros -> <-. unfold conn_ptrs, ptrs_of. rewrite map_app. reflexivity. Qed.

  (** Every list of lines is held by some elements. *)
  Lemma elements ls l : exists (L : val -> S.line) es h, ls = map L (ptrs_of es) /\ L h = l.
  Proof.
    set (at_ := fun n : nat => Vptr (Pos.of_succ_nat n) Ptrofs.zero).
    exists (fun v => match v with Vptr b _ => nth (Pos.to_nat b - 1) (ls ++ [l]) l | _ => l end),
      (map (fun n => (at_ n, nullval)) (seq 0 (length ls))), nullval.
    split; [|reflexivity]. unfold ptrs_of. rewrite !map_map. unfold at_. cbn [fst].
    symmetry. set (g := fun x : nat => nth (Pos.to_nat (Pos.of_succ_nat x) - 1) (ls ++ [l]) l).
    apply nth_ext with (d := g 0%nat) (d' := l); [rewrite length_map, length_seq; reflexivity|].
    intros n Hn. rewrite length_map, length_seq in Hn. rewrite map_nth, seq_nth by exact Hn.
    unfold g. rewrite SuccNat2Pos.id_succ, app_nth1 by lia. f_equal. lia.
  Qed.

  (** IV25, from the contract: [ConnCall] is [SpecHeadersIn.call_connection]. *)
  Theorem conn_call f l s o : ConnCall f l s o -> o = S.call_connection f l s.
  Proof.
    intros (Hb & Hc & L & r & h & off & es & k & rc & Hk & Hrc & Es & HL & Ek & (shv & vd & gv & Er) & ->).
    unfold conn_ret in Er. apply vl_code in Er; [|lia|lia]. subst rc.
    rewrite (conn_after_eq l _ Hb) in Ek. unfold S.call_connection. cbn [Z.eqb].
    rewrite (grown L r h off es l (S.slots s f) Es HL). unfold S.push. cbn [S.slots]. f_equal. f_equal.
    destruct (NginxFV.SpecConnType.conn_type (snd l ++ [0])) as [j|] eqn:J; symmetry; apply vint_small; auto.
    exact (conn_type_range _ _ J).
  Qed.

  Definition ct_ok (s : S.hst) : Prop := 0 <= S.ctype s <= 2.

  Theorem conn_call_total f l s : Forall is_byte (snd l) -> ct_ok s -> ConnCall f l s (S.call_connection f l s).
  Proof.
    intros Hb Hc. split; [exact Hb|]. split; [exact Hc|].
    destruct (elements (S.slots s f) l) as (L & es & h & Es & HL).
    exists L, nullval, h, 0, es,
      (match NginxFV.SpecConnType.conn_type (snd l ++ [0]) with Some k => k | None => S.ctype s end), 0.
    split; [destruct (NginxFV.SpecConnType.conn_type (snd l ++ [0])) eqn:J; [exact (conn_type_range _ _ J)|exact Hc]|].
    split; [lia|]. split; [exact Es|]. split; [exact HL|]. split.
    { rewrite (conn_after_eq l _ Hb). destruct (NginxFV.SpecConnType.conn_type (snd l ++ [0])); reflexivity. }
    split; [exists Tsh, nullval, (fun _ => nullval); reflexivity|].
    cbn [Z.eqb]. rewrite (grown L nullval h 0 es l (S.slots s f) Es HL). reflexivity.
  Qed.

  Definition line_ret r h off es : val := ltac:(post_ret ngx_http_process_header_line_spec (r, h, off, es)).
  Definition line_post r h off es : list mpred := ltac:(post_sep ngx_http_process_header_line_spec (r, h, off, es)).

  Definition line_pre r h off es : list mpred := ltac:(pre_sep ngx_http_process_header_line_spec (r, h, off, es)).
  Definition line_ptrs (r h : val) (off : Z) (es : list (val * val)) : list val :=
    ltac:(let sp := constr:(ngx_http_process_header_line_spec) in
          let sp := eval hnf in sp in
          lazymatch sp with
          | (_, NDmk_funspec _ _ _ _ ?Post) =>
              let p := eval cbv beta iota in (Post (r, h, off, es)) in
              lazymatch p with context [cells (slot r off) ?ps] => exact ps end
          end).

  Theorem line_cells r h off es :
    In (cells (slot r off) (ptrs_of es)) (line_pre r h off es) /\
    In (cells (slot r off) (line_ptrs r h off es)) (line_post r h off es).
  Proof. split; left; reflexivity. Qed.

  Definition LineCall (f : String.string) (l : S.line) (s : S.hst) (o : option S.hst) : Prop :=
    exists (L : val -> S.line) r h off es rc, -1 <= rc <= 0 /\
      S.slots s f = map L (ptrs_of es) /\ L h = l /\ line_ret r h off es = vl rc /\
      o = if rc =? 0 then Some (S.mkHst (S.set_slot s f (map L (line_ptrs r h off es))) (S.ctype s) (S.hist s)) else None.

  Theorem line_call f l s o : LineCall f l s o -> o = S.call_line f l s.
  Proof.
    intros (L & r & h & off & es & rc & R & Es & HL & E & ->). unfold line_ret in E. apply vl_code in E; [|lia|lia]. subst rc.
    cbn [Z.eqb]. change (line_ptrs r h off es) with (conn_ptrs r h off es). rewrite (grown L r h off es l (S.slots s f) Es HL). reflexivity.
  Qed.

  Theorem line_call_total f l s : LineCall f l s (S.call_line f l s).
  Proof.
    destruct (elements (S.slots s f) l) as (L & es & h & Es & HL). exists L, nullval, h, 0, es, 0.
    split; [lia|]. split; [exact Es|]. split; [exact HL|]. split; [reflexivity|].
    cbn [Z.eqb]. change (line_ptrs nullval h 0 es) with (conn_ptrs nullval h 0 es).
    rewrite (grown L nullval h 0 es l (S.slots s f) Es HL). reflexivity.
  Qed.
End Conn.

(** ** The chain *)

(** Three calls from the contracts above; [Rest] for the handlers with no
    proof here. *)
Definition CCall (Rest : S.CallR) : S.CallR := fun h f l s o =>
  match h with
  | S.PUnique => UniqueCall f l s o
  | S.PConnection => ConnCall f l s o
  | S.PLine => LineCall f l s o
  | _ => Rest h f l s o
  end.

(** What stays assumed of the calls. *)
Record RestC (Rest : S.CallR) : Prop := mkRestC {
  rc_host : S.HostC Rest;
  rc_user_agent : S.UserAgentC Rest;
  rc_proxy_connection : S.ProxyConnectionC Rest }.

Theorem c_contracts on Rest T : RestC Rest -> S.RunTable on T ->
  H.HandlerContracts on (CCall Rest) (H.gDisp T).
Proof.
  intros [A B C] R. split.
  - exact unique_call.
  - exact conn_call.
  - exact line_call.
  - exact A.
  - exact B.
  - exact C.
  - intros k x ->. exact (S.dispatch_static on T k R).
Qed.

(** ProgramHandleAll(fs, o) gives o = t_handle(fs). *)
Theorem hand_contract_c on Rest T : RestC Rest -> S.RunTable on T ->
  forall fs o, H.HandP (CCall Rest) (H.gDisp T) fs o -> o = FvNgxBridge.ImplDecide.t_handle fs.
Proof. intros A R. exact (H.hand_contract on _ _ (c_contracts on Rest T A R)). Qed.

(** Non-vacuity: with the function models for [Rest] there is an answer
    on every list of lines. *)
Theorem hand_total_c ver T fs : exists o, H.HandP (CCall (H.gCall ver)) (H.gDisp T) fs o.
Proof.
  apply (H.handp_total _ _ ct_ok); [| |cbv; split; discriminate].
  - intros h f l s J. exists (S.call_fun ver h f (H.zline l) s).
    assert (B : Forall is_byte (snd (H.zline l))).
    { apply Forall_forall. intros z Hz. cbn [H.zline snd] in Hz. apply in_map_iff in Hz as (b & <- & _).
      destruct b; vm_compute; split; congruence. }
    split.
    + destruct h; cbn [CCall S.call_fun]; try reflexivity.
      * exact (conn_call_total f _ s B J).
      * exact (unique_call_total f _ s).
      * exact (line_call_total f _ s).
    + destruct h; cbn [S.call_fun].
      * unfold S.call_host. destruct (S.slots s _); [|exact I]. destruct (NginxFV.SpecHost.host_model _); [exact J|exact I].
      * unfold S.call_connection, ct_ok. cbn [S.ctype].
        destruct (NginxFV.SpecConnType.conn_type _) eqn:E; [exact (conn_type_range _ _ E)|exact J].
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
  Hypothesis HRest : RestC Rest.
  Hypothesis HT : S.RunTable on T.

  Definition HandC : list FvHttp.Spec.field -> option FvHttp.NgxReq.nix -> Prop := H.HandP (CCall Rest) (H.gDisp T).

  Definition local_contracts_c HostR PrhR TgtR :=
    H.local_contracts_h on (CCall Rest) (H.gDisp T) (NginxFV.Hnd.KaDefs.KaRun ge) HostR PrhR TgtR
      (c_contracts on Rest T HRest HT) (FvNgxE2E.KeepLink.keepalive_of ge).

  (** The evidence and the profile of the connection model, with [HandR]
      and [CloseR] both from the program side. *)
  Definition conn_evidence_c early HostR PrhR TgtR full hostv Lhost :=
    FvNgxE2E.KeepLink.conn_evidence ge early HostR HandC PrhR TgtR full hostv Lhost (hand_contract_c on Rest T HRest HT).
  Definition conn_profile_c early HostR PrhR TgtR full hostv Lhost :=
    FvNgxE2E.KeepLink.conn_profile ge early HostR HandC PrhR TgtR full hostv Lhost (hand_contract_c on Rest T HRest HT).
End Whole.
