(** * CL08a: the alloc_large_header_buffer call edge from
    process_request_line, linked (CL2-05)

    ngx_http_process_request_line's proof assumes
    [Verif_process_line_defs.alloc_spec]: the contract of
    ngx_http_alloc_large_header_buffer(r, 1) restated over that unit's
    [REQ].  The callee's proved contract is
    [Verif_alloc_large_defs.alloc_large_spec] (unit
    ngx_http_alloc_large_header_buffer-proof); both units' C include the
    shared shim (UL07), so the structs have one definition.

    Before CL2-04 the caller's [REQ] did not hold what the callee reads and
    writes besides the request line ([docs/impl-closure.md], "CL08 的证明义务"):
    [r->http_connection] and [*hc], the free and busy links, the header
    parser's four pointers, the other 17 fields of the buffer, [c->pool].
    [REQ] now holds them ([D.brest_at], [D.aux_at]); this file closes the
    edge:

    - [ACONF]: the caller's [CONF sc gv] for this edge: [r->srv_conf]'s
      array, the core module's index, [large_client_header_buffers], the
      allocation record ([ghost_var gsh1 l g], for some [l]); [K] is the
      rest of the configuration.  [num < PTRDIFF_MAX] is a condition on
      the configuration (nginx parses it into an [ngx_int_t]): with it a
      new buffer keeps [aux_at]'s bound on [nbusy + |free|];
    - [alloc_link] (L1): [funspec_sub] from the proved contract to the
      restated one with [CONF := ACONF], for every [rec], [shc] and [K];
    - [body_alloc_as_caller] (L1), [body_alloc_shared_env] (L2, in the
      shim's whole composite environment [ShimEnv], as CL07a).

    The caller's [AL] is met case by case: post-crlf; post-too-long,
    post-limit and the failed allocations (the request as it was; a buffer
    taken from [hc->free] that could not hold the line is moved to
    [hc->busy] as the C does, and a buffer allocated before the chain
    link failed is left to the request's [old_blocks]); post-copy and
    post-relocate (the new buffer, the old one and its bytes to
    [old_blocks], the link to [hc->busy]).

    Left (L3): the two programs are not linked into one; the callee's own
    callees (ngx_create_temp_buf, ngx_alloc_chain_link, memcpy) stay
    assumptions; one [CONF] for all of the caller's edges (CL07a's
    [RCONF] and [ACONF] each own [r->srv_conf]'s array and the module's
    index; with read shares the two can be split from one, not done here). *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import VerifLib.
From NginxFV Require Verif_alloc_large_defs Verif_alloc_large Verif_process_line_defs ShimEnv
  ngx_http_alloc_large_header_buffer ngx_http_process_request_line.
Module A := Verif_alloc_large_defs.
Module D := Verif_process_line_defs.
Module AC := ngx_http_alloc_large_header_buffer.
Module C := ngx_http_process_request_line.
Local Open Scope logic.

Notation t_req := (Tstruct C._ngx_http_request_s noattr).
Notation t_buf := (Tstruct C._ngx_buf_s noattr).
Notation t_conn := (Tstruct C._ngx_connection_s noattr).
Notation fat := (@field_at D.CompSpecs).
Notation dat := (@data_at D.CompSpecs).

#[local] Instance CCE : change_composite_env A.CompSpecs D.CompSpecs.
Proof. make_cs_preserve A.CompSpecs D.CompSpecs. Defined.

Ltac to_caller :=
  repeat match goal with
  | |- context [@field_at A.CompSpecs ?sh ?t ?gfs ?v ?p] =>
      erewrite (@field_at_change_composite A.CompSpecs D.CompSpecs CCE sh t gfs v);
        [| apply JMeq_refl | reflexivity]
  | |- context [@data_at A.CompSpecs ?sh ?t ?v ?p] =>
      erewrite (@data_at_change_composite A.CompSpecs D.CompSpecs CCE sh t v);
        [| apply JMeq_refl | reflexivity]
  end.

(** ** The configuration of this edge *)

Section Link.
Variable rec : list D.ev -> mpred.
Variable shc : share.
Variable K : val -> globals -> mpred.

Definition ACONF (sc : val) (gv : globals) : mpred :=
  EX confs : list val, EX idx : Z, EX cscf : val, EX num : Z, EX size : Z,
  EX g : own.gname, EX l : list bool,
  !!(readable_share shc /\ 0 <= idx < Zlength confs /\ Znth idx confs = cscf /\
     Int64.min_signed <= num < Int64.max_signed /\ 0 <= size <= Int64.max_signed) &&
  (@data_at A.CompSpecs shc (tarray (tptr tvoid) (Zlength confs)) confs sc *
   @data_at A.CompSpecs shc A.tmodule (A.vl idx) (gv AC._ngx_http_core_module) *
   @field_at A.CompSpecs shc A.tcscf (DOT AC._large_client_header_buffers)
     (A.vl num, A.vl size) cscf *
   ghost_var gsh1 l g * K sc gv).

End Link.

(** ** The buffer *)

Definition rest15 (R : list val) : A.brest :=
  (Znth 2 R, (Znth 3 R, (Znth 4 R, (Znth 5 R, (Znth 6 R, (Znth 7 R, (Znth 8 R, (Znth 9 R,
   (Znth 10 R, (Znth 11 R, (Znth 12 R, (Znth 13 R, (Znth 14 R, (Znth 15 R, Znth 16 R)))))))))))))).

Definition bo_of (p l : val) (R : list val) : A.bufo := A.Bo p l (Znth 0 R) (Znth 1 R) (rest15 R).

Lemma bufat_bo_of p l R s e : A.bufat (bo_of p l R) s e = D.bufv p l R s e.
Proof. reflexivity. Qed.

(** The 17 values of a [bufo] other than [pos] and [last]. *)
Definition R_of (o : A.bufo) : list val :=
  let '(r2, (r3, (r4, (r5, (r6, (r7, (r8, (r9, (r10, (r11, (r12, (r13, (r14, (r15, r16))))))))))))))
    := A.o_R o in
  [A.o_fp o; A.o_fl o; r2; r3; r4; r5; r6; r7; r8; r9; r10; r11; r12; r13; r14; r15; r16].

Lemma R_of_len o : Zlength (R_of o) = 17.
Proof.
  destruct o as [p l fp fl (r2&r3&r4&r5&r6&r7&r8&r9&r10&r11&r12&r13&r14&r15&r16)].
  reflexivity.
Qed.

Lemma bufat_R_of o s e : A.bufat o s e = D.bufv (A.o_pos o) (A.o_last o) (R_of o) s e.
Proof.
  destruct o as [p l fp fl (r2&r3&r4&r5&r6&r7&r8&r9&r10&r11&r12&r13&r14&r15&r16)].
  reflexivity.
Qed.

Section DS.
#[local] Existing Instance D.CompSpecs.

Lemma buf_whole (hb p l s e : val) (R : list val) :
  dat Tsh t_buf (D.bufv p l R s e) hb =
  fat Tsh t_buf (DOT C._pos) p hb * fat Tsh t_buf (DOT C._last) l hb *
  fat Tsh t_buf (DOT C._start) s hb * fat Tsh t_buf (DOT C._end) e hb *
  D.brest_fields R hb.
Proof.
  unfold D.bufv, D.brest_fields, D.t_buf. unfold_data_at (data_at _ _ _ _).
  apply pred_ext; cancel.
Qed.

Lemma hp_split (a b r : val) :
  fat Tsh t_req (DOT C._http_protocol) (a, b) r =
  fat Tsh t_req (DOT C._http_protocol DOT C._len) a r *
  fat Tsh t_req (DOT C._http_protocol DOT C._data) b r.
Proof.
  unfold_field_at 1%nat. reflexivity.
Qed.
End DS.

(** ** [REQ] opened: what the callee owns and what it does not *)

Section DS2.
#[local] Existing Instance D.CompSpecs.

(** The fields of [*r] the callee does not own, [*c] but [c->pool],
    [*rev] and [*c->log]. *)
Definition REST (F : D.fx) (S : D.xs) : mpred :=
  let r := D.f_r F in let L := D.x_L S in let P := D.x_P S in
  fold_right_sepcon
  [ fat Tsh t_req (DOT C._pool) (D.f_pool F) r;
    fat Tsh t_req (DOT C._headers_in DOT C._headers) (D.l_list L) r;
    fat Tsh t_req (DOT C._headers_in DOT C._server) (D.l_srv L) r;
    fat Tsh t_req (DOT C._method) (D.p_method P) r;
    fat Tsh t_req (DOT C._http_version) (D.p_ver P) r;
    fat Tsh t_req (DOT C._request_line) (D.l_line L) r;
    fat Tsh t_req (DOT C._method_name) (D.l_mname L) r;
    fat Tsh t_req (DOT C._schema) (D.l_schema L) r;
    fat Tsh t_req (DOT C._request_length) (D.l_len L) r;
    fat Tsh t_req (DOT C._port) (D.l_port L) r;
    fat Tsh t_req (DOT C._complex_uri) (D.p_cx P) r;
    fat Tsh t_req (DOT C._quoted_uri) (D.p_qu P) r;
    fat Tsh t_req (DOT C._plus_in_uri) (D.p_pl P) r;
    fat Tsh t_req (DOT C._empty_path_in_uri) (D.p_em P) r;
    fat Tsh t_req (DOT C._http_minor) (D.p_minor P) r;
    fat Tsh t_req (DOT C._http_major) (D.p_major P) r;
    D.conn_at F S; D.ev_at F S; D.log_at F (D.q_act (D.x_q S)) ].

(** The fields of [*r] the callee owns ([A.req_rep]), in the caller's
    terms. *)
Definition CORE (F : D.fx) (L : D.lf) (P : D.pf) (hb hcp : val) (hn : list val) : mpred :=
  let r := D.f_r F in
  fold_right_sepcon
  [ fat Tsh t_req (DOT C._connection) (D.f_c F) r;
    fat Tsh t_req (DOT C._srv_conf) (D.f_sc F) r;
    fat Tsh t_req (DOT C._header_in) hb r;
    fat Tsh t_req (DOT C._http_protocol) (D.l_hplen L, D.p_hp P) r;
    fat Tsh t_req (DOT C._http_connection) hcp r;
    fat Tsh t_req (DOT C._state) (D.p_state P) r;
    fat Tsh t_req (DOT C._header_name_start) (Znth 0 hn) r;
    fat Tsh t_req (DOT C._header_name_end) (Znth 1 hn) r;
    fat Tsh t_req (DOT C._header_start) (Znth 2 hn) r;
    fat Tsh t_req (DOT C._header_end) (Znth 3 hn) r;
    fat Tsh t_req (DOT C._uri_start) (D.p_us P) r;
    fat Tsh t_req (DOT C._uri_end) (D.p_ue P) r;
    fat Tsh t_req (DOT C._uri_ext) (D.p_ux P) r;
    fat Tsh t_req (DOT C._args_start) (D.p_as P) r;
    fat Tsh t_req (DOT C._request_start) (D.p_rs P) r;
    fat Tsh t_req (DOT C._request_end) (D.p_re P) r;
    fat Tsh t_req (DOT C._method_end) (D.p_me P) r;
    fat Tsh t_req (DOT C._schema_start) (D.p_ss P) r;
    fat Tsh t_req (DOT C._schema_end) (D.p_se P) r;
    fat Tsh t_req (DOT C._host_start) (D.p_hs P) r;
    fat Tsh t_req (DOT C._host_end) (D.p_he P) r ].

Definition HCX (hcp busy : val) (nbusy : Z) (fl : list D.fe) : mpred :=
  dat Tsh D.t_hc (busy, (D.vl nbusy, D.fhead fl)) hcp.

Definition aux_ok (cp : val) (hn : list val) (busy : val) (nbusy : Z) (fl : list D.fe) : Prop :=
  isptr cp /\ Zlength hn = 4 /\ is_pointer_or_null busy /\ 0 <= nbusy /\
  nbusy + Zlength fl < Int64.max_signed.

Definition OPEN (F : D.fx) (S : D.xs) (R : list val) (cp hcp : val) (hn : list val)
    (busy : val) (nbusy : Z) (bl : list val) (fl : list D.fe) (J : list (val * Z)) : mpred :=
  REST F S * CORE F (D.x_L S) (D.x_P S) (D.x_hb S) hcp hn * D.buf_at S * D.cts_at S *
  D.brest_fields R (D.x_hb S) * fat Tsh t_conn (DOT C._pool) cp (D.f_c F) *
  HCX hcp busy nbusy fl * D.links bl busy * D.free_list fl (D.fhead fl) * D.old_blocks J.

Lemma req_open F S :
  D.REQ F S =
  EX R : list val, EX cp : val, EX hcp : val, EX hn : list val, EX busy : val, EX nbusy : Z,
  EX bl : list val, EX fl : list D.fe, EX J : list (val * Z),
  !!(Zlength R = 17 /\ aux_ok cp hn busy nbusy fl) &&
  OPEN F S R cp hcp hn busy nbusy bl fl J.
Proof.
  unfold D.REQ, D.REQL, OPEN, REST, CORE, HCX, aux_ok, D.brest_at, D.aux_at.
  cbn [fold_right_sepcon]. rewrite hp_split. apply pred_ext.
  - Intros R cp hcp hn busy nbusy bl fl J. Exists R cp hcp hn busy nbusy bl fl J.
    rewrite hp_split. entailer!.
  - Intros R cp hcp hn busy nbusy bl fl J. Exists R cp hcp hn busy nbusy bl fl J.
    rewrite hp_split. entailer!.
Qed.
End DS2.

(** ** The callee's view *)

Definition ov_of (P : D.pf) (L : D.lf) (hn : list val) : list val :=
  [D.p_hp P; Znth 0 hn; Znth 1 hn; Znth 2 hn; Znth 3 hn; D.p_us P; D.p_ue P; D.p_ux P; D.p_as P;
   D.p_rs P; D.p_re P; D.p_me P; D.p_ss P; D.p_se P; D.p_hs P; D.p_he P; D.l_hplen L].

Lemma core_rep F L P hb hcp hn c stz :
  A.c_conn c = D.f_c F -> A.c_srv c = D.f_sc F -> D.p_state P = Vlong (Int64.repr stz) ->
  A.req_rep c (Znth 16 (ov_of P L hn)) hcp hb stz (A.orig (ov_of P L hn)) (D.f_r F) =
  CORE F L P hb hcp hn.
Proof.
  intros H1 H2 H3. unfold A.req_rep, A.req_ptrs, A.orig, CORE. rewrite H1, H2, H3.
  to_caller. cbn [fold_right_sepcon]. rewrite hp_split.
  unfold ov_of. cbn [Znth Z.ltb Z.compare Z.to_nat Pos.to_nat nth Pos.iter_op Nat.add].
  apply pred_ext; cancel.
Qed.

Lemma req_rep_ext c hplen hcp hb st (Fn Gn : Z -> val) r :
  (forall i, 0 <= i < 16 -> Fn i = Gn i) ->
  A.req_rep c hplen hcp hb st Fn r = A.req_rep c hplen hcp hb st Gn r.
Proof.
  intros H. unfold A.req_rep, A.req_ptrs. rewrite !H by lia. reflexivity.
Qed.

Section DS3.
#[local] Existing Instance D.CompSpecs.

Lemma cts_split (st : val) (cap P : Z) (cts : list val) :
  0 <= P <= cap -> Zlength cts = cap -> field_compatible (tarray tuchar cap) nil st ->
  dat Tsh (tarray tuchar cap) cts st =
  dat Tsh (tarray tuchar P) (sublist 0 P cts) st *
  dat Tsh (tarray tuchar (cap - P)) (sublist P cap cts) (offset_val P st).
Proof.
  intros HP Hl FC.
  rewrite (split2_data_at_Tarray_tuchar Tsh cap P) by lia.
  rewrite field_address0_offset by auto with field_compatible.
  simpl nested_field_offset. rewrite Z.mul_1_l, Z.add_0_l. reflexivity.
Qed.

Lemma pool_split (cp c : val) (sh : share) :
  fat Tsh t_conn (DOT C._pool) cp c =
  @field_at A.CompSpecs sh A.tconn (DOT AC._pool) cp c *
  fat (Share.comp sh) t_conn (DOT C._pool) cp c.
Proof.
  to_caller. rewrite (field_at_share_join sh (Share.comp sh) Tsh) by apply comp_join_top.
  reflexivity.
Qed.
End DS3.

(** The head of [hc->free] as the callee's [fre], and the rest of the
    list. *)
Definition fr_of (fl : list D.fe) : A.fre :=
  match fl with
  | [] => A.Fr nullval nullval nullval (bo_of nullval nullval []) nullval 0 []
  | x :: _ => A.Fr (D.e_cl x) (D.e_b x) (D.e_next x) (bo_of (D.e_pos x) (D.e_last x) (D.e_R x))
                   (D.e_s x) (D.e_len x) (D.e_bytes x)
  end.

Definition ftail (fl : list D.fe) : mpred :=
  match fl with [] => emp | x :: t => D.free_list t (D.e_next x) end.

Lemma free_open fl :
  D.free_list fl (D.fhead fl) |--
  !!(A.fre_ok (fr_of fl) /\ A.fr_cl (fr_of fl) = D.fhead fl) && (A.free_at (fr_of fl) * ftail fl).
Proof.
  destruct fl as [|x t]; simpl.
  - Intros. unfold A.free_at; simpl. try rewrite if_true by reflexivity.
    apply andp_right; [apply prop_right; split; [intros []; reflexivity | reflexivity] | cancel].
  - Intros. match goal with H : D.fe_ok x |- _ => destruct H as (Hc & Hn & Hlen & Hb & HR) end.
    unfold A.free_at, A.free_buf; simpl. try rewrite if_false by exact Hc.
    apply andp_right; [apply prop_right; split; [intros _; split; [exact Hlen | split; assumption] | reflexivity]|].
    unfold D.fe_at. rewrite bufat_bo_of. to_caller. cancel.
Qed.

Lemma free_close fl :
  (fl <> [] -> D.fe_ok (hd (D.FE nullval nullval nullval nullval nullval [] nullval 0 []) fl)) ->
  A.free_at (fr_of fl) * ftail fl |-- D.free_list fl (D.fhead fl).
Proof.
  destruct fl as [|x t]; simpl; intros H.
  - unfold A.free_at; simpl. try rewrite if_true by reflexivity. entailer!.
  - specialize (H ltac:(discriminate)). pose proof H as (Hc & _).
    unfold A.free_at, A.free_buf; simpl. try rewrite if_false by exact Hc.
    unfold D.fe_at. rewrite bufat_bo_of. to_caller. entailer!.
Qed.

(** ** The pointer fields as the callee's [f] *)

Lemma pins_opt b pos v :
  D.pins b pos v -> exists o, v = A.pval b o /\ match o with Some z => 0 <= z <= pos | None => True end.
Proof. intros [->|(k & Hk & ->)]; [exists None | exists (Some k)]; auto. Qed.

Definition f_of (ohp ous oue oux oas ors ore ome oss ose ohs ohe : option Z) : list (option Z) :=
  [ohp; None; None; None; None; ous; oue; oux; oas; ors; ore; ome; oss; ose; ohs; ohe].

Lemma reloc_rel b nb O o v : v = A.pval b o -> D.reloc b nb O v (A.reloc O nb o).
Proof.
  intros ->. destruct o as [z|]; simpl; [right; exists z; split; reflexivity | left; split; reflexivity].
Qed.

Lemma pval_nonnull b o : isptr b -> A.pval b o <> nullval -> o <> None.
Proof. intros _ H E. subst o. apply H. reflexivity. Qed.

Lemma pval_some b z : isptr b -> A.pval b (Some z) <> nullval.
Proof. intros Hb E. destruct b; try contradiction. discriminate E. Qed.

Lemma Znth_ov_mine (P : D.pf) L hn b f :
  Znth 0 f = None \/ True ->
  (forall i, In i [0;5;6;7;8;9;10;11;12;13;14;15] -> Znth i (ov_of P L hn) = A.pval b (Znth i f)) ->
  A.fields_at 1 b f (ov_of P L hn).
Proof.
  intros _ H i Hi. unfold A.mine in Hi. simpl in Hi.
  apply H. apply Bool.orb_true_iff in Hi as [Hi | Hi].
  - apply Z.eqb_eq in Hi. subst. simpl; auto.
  - apply andb_true_iff in Hi as [H1 H2]. apply Z.leb_le in H1, H2.
    assert (i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9 \/ i = 10 \/ i = 11 \/ i = 12 \/ i = 13 \/
            i = 14 \/ i = 15) as HH by lia.
    simpl. intuition.
Qed.

(** ** Putting [REQ] back together *)

Lemma free_head_ok fl p :
  D.free_list fl p |--
  !!((fl <> [] -> D.fe_ok (hd (D.FE nullval nullval nullval nullval nullval [] nullval 0 []) fl)) /\
     D.fhead fl = p).
Proof.
  destruct fl as [|x t]; simpl; entailer!; intros []; reflexivity.
Qed.

Lemma free_list_fhead fl p : D.free_list fl p |-- !!(D.fhead fl = p).
Proof. sep_apply (free_head_ok fl p). entailer!. Qed.

Lemma ob_cons p n J : D.old_blocks ((p, n) :: J) = memory_block Tsh n p * D.old_blocks J.
Proof. reflexivity. Qed.

Lemma rebuild F S R cp hcp hn busy nbusy bl fl J c stz :
  Zlength R = 17 -> aux_ok cp hn busy nbusy fl ->
  A.c_conn c = D.f_c F -> A.c_srv c = D.f_sc F ->
  D.p_state (D.x_P S) = Vlong (Int64.repr stz) ->
  REST F S *
  A.req_rep c (Znth 16 (ov_of (D.x_P S) (D.x_L S) hn)) hcp (D.x_hb S) stz
    (A.orig (ov_of (D.x_P S) (D.x_L S) hn)) (D.f_r F) *
  dat Tsh t_buf (D.bufv (offset_val (D.q_pos (D.x_q S)) (D.x_st S))
                        (offset_val (D.q_last (D.x_q S)) (D.x_st S)) R (D.x_st S)
                        (offset_val (D.x_cap S) (D.x_st S))) (D.x_hb S) *
  D.cts_at S * fat Tsh t_conn (DOT C._pool) cp (D.f_c F) *
  HCX hcp busy nbusy fl * D.links bl busy * D.free_list fl (D.fhead fl) * D.old_blocks J
  |-- D.REQ F S.
Proof.
  intros HR Ha H1 H2 H3. rewrite req_open.
  Exists R cp hcp hn busy nbusy bl fl J. rewrite core_rep by assumption.
  rewrite buf_whole. unfold OPEN, D.buf_at. entailer!.
Qed.

(** The configuration given back. *)
Lemma conf_back (shc : share) (K : val -> globals -> mpred) F gv (c : A.cfg) (gg : own.gname) (l' : list bool) :
  readable_share shc -> 0 <= A.c_idx c < Zlength (A.c_confs c) ->
  Znth (A.c_idx c) (A.c_confs c) = A.c_cscf c ->
  Int64.min_signed <= A.c_num c < Int64.max_signed -> 0 <= A.c_size c <= Int64.max_signed ->
  A.c_conn c = D.f_c F -> A.c_srv c = D.f_sc F ->
  A.cfg_at shc gv c * fat (Share.comp shc) t_conn (DOT C._pool) (A.c_pool c) (D.f_c F) *
  ghost_var gsh1 l' gg * K (D.f_sc F) gv
  |-- fat Tsh t_conn (DOT C._pool) (A.c_pool c) (D.f_c F) * ACONF shc K (D.f_sc F) gv.
Proof.
  intros Hs Hi Hz Hn Hz2 H1 H2. unfold ACONF, A.cfg_at.
  Exists (A.c_confs c) (A.c_idx c) (A.c_cscf c) (A.c_num c) (A.c_size c) gg l'.
  rewrite (pool_split (A.c_pool c) (D.f_c F) shc). rewrite H1, H2. entailer!.
Qed.

(** The pointer fields relocated to [nb]. *)
Definition P_rel (P : D.pf) (O : Z) (nb : val)
    (ohp ous oue oux oas ors ore ome oss ose ohs ohe : option Z) : D.pf :=
  D.PF (D.p_method P) (D.p_ver P) (A.reloc O nb ohp) (D.p_cx P) (D.p_qu P) (D.p_pl P)
       (D.p_em P) (D.p_state P) (A.reloc O nb ous) (A.reloc O nb oue) (A.reloc O nb oux)
       (A.reloc O nb oas) (A.reloc O nb ors) (A.reloc O nb ore) (A.reloc O nb ome)
       (A.reloc O nb oss) (A.reloc O nb ose) (A.reloc O nb ohs) (A.reloc O nb ohe)
       (D.p_minor P) (D.p_major P).

Lemma relocP_of P b nb O ohp ous oue oux oas ors ore ome oss ose ohs ohe :
  D.p_hp P = A.pval b ohp -> D.p_us P = A.pval b ous -> D.p_ue P = A.pval b oue ->
  D.p_ux P = A.pval b oux -> D.p_as P = A.pval b oas -> D.p_rs P = A.pval b ors ->
  D.p_re P = A.pval b ore -> D.p_me P = A.pval b ome -> D.p_ss P = A.pval b oss ->
  D.p_se P = A.pval b ose -> D.p_hs P = A.pval b ohs -> D.p_he P = A.pval b ohe ->
  D.relocP b nb O P (P_rel P O nb ohp ous oue oux oas ors ore ome oss ose ohs ohe).
Proof.
  intros. unfold D.relocP, D.ptr_fields, P_rel; cbn [D.p_method D.p_ver D.p_hp D.p_cx D.p_qu D.p_pl
    D.p_em D.p_state D.p_us D.p_ue D.p_ux D.p_as D.p_rs D.p_re D.p_me D.p_ss D.p_se D.p_hs D.p_he
    D.p_minor D.p_major].
  split; [|repeat split].
  repeat (apply Forall2_cons; [apply reloc_rel; assumption|]); apply Forall2_nil.
Qed.

Lemma reloc_rep c hplen hcp hb st r O nb b P L hn
    ohp ous oue oux oas ors ore ome oss ose ohs ohe :
  A.req_rep c hplen hcp hb st
    (A.reloc_fields 1 O nb b (f_of ohp ous oue oux oas ors ore ome oss ose ohs ohe) (ov_of P L hn)) r =
  A.req_rep c hplen hcp hb st
    (A.orig (ov_of (P_rel P O nb ohp ous oue oux oas ors ore ome oss ose ohs ohe) L hn)) r.
Proof.
  apply req_rep_ext. intros i Hi.
  assert (i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9 \/
          i = 10 \/ i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15) as HH by lia.
  repeat (destruct HH as [-> | HH]; [reflexivity |]); subst; reflexivity.
Qed.

Lemma setpl_bo_of p l R p' l' : A.setpl (bo_of p l R) p' l' = bo_of p' l' R.
Proof. reflexivity. Qed.

Lemma links_cons (b nx p : val) bl :
  dat Tsh D.t_chain (b, nx) p * D.links bl nx |-- D.links (b :: bl) p.
Proof. cbn [D.links]. apply (exp_right nx). cancel. Qed.

Lemma free_nil_intro : emp |-- D.free_list [] nullval.
Proof. simpl. entailer!. Qed.

Lemma sub_cts (cts : list val) (O pos : Z) (tl : list val) :
  0 <= O <= pos -> pos <= Zlength cts ->
  sublist 0 (pos - O) (sublist O pos (sublist 0 pos cts) ++ tl) = sublist O pos cts.
Proof.
  intros H1 H2.
  assert (E : sublist O pos (sublist 0 pos cts) = sublist O pos cts).
  { rewrite sublist_sublist by lia. f_equal; lia. }
  rewrite E. assert (Hl : Zlength (sublist O pos cts) = pos - O) by (rewrite Zlength_sublist; lia).
  rewrite sublist_app1 by lia. rewrite sublist_same by lia. reflexivity.
Qed.

(** ** The link *)

Theorem alloc_link rec shc K :
  funspec_sub (snd A.alloc_large_spec) (snd (D.alloc_spec rec (ACONF shc K))).
Proof.
  apply NDsubsume_subsume. { split; reflexivity. }
  split; [split; reflexivity|].
  intros (((F, Sx), tr), gv) [g args].
  simpl. normalize. unfold_for_go_lower. simpl. normalize.
  rewrite req_open. unfold ACONF.
  Intros R cp hcp hn busy nbusy bl fl J. Intros confs idx cscf num size gg l.
  match goal with H : D.alloc_pre _ |- _ =>
    destruct H as ((Hp0 & Hpc) & Hcap & Hlen & (st0 & Hst) & Pins & Hrs & Hse & Hhe) end.
  match goal with H : aux_ok _ _ _ _ _ |- _ => destruct H as (Hcp & Hhn & Hbusy & Hnb0 & Hnb) end.
  unfold D.ptr_fields in Pins. rewrite !Forall_cons_iff in Pins.
  destruct Pins as (Prs & Pre & Pme & Pus & Pue & Pss & Pse & Phs & Phe & Pux & Pas & Php & _).
  apply pins_opt in Prs as (ors & Ers & Brs). apply pins_opt in Pre as (ore & Ere & Bre).
  apply pins_opt in Pme as (ome & Eme & Bme). apply pins_opt in Pus as (ous & Eus & Bus).
  apply pins_opt in Pue as (oue & Eue & Bue). apply pins_opt in Pss as (oss & Ess & Bss).
  apply pins_opt in Pse as (ose & Ese & Bse). apply pins_opt in Phs as (ohs & Ehs & Bhs).
  apply pins_opt in Phe as (ohe & Ehe & Bhe). apply pins_opt in Pux as (oux & Eux & Bux).
  apply pins_opt in Pas as (oas & Eas & Bas). apply pins_opt in Php as (ohp & Ehp & Bhp).
  assert_PROP (isptr (D.x_st Sx) /\
               @field_compatible D.CompSpecs (tarray tuchar (D.x_cap Sx)) nil (D.x_st Sx)) as HF.
  { unfold OPEN, D.cts_at. entailer!; match goal with H : field_compatible _ _ _ |- _ => destruct H as [? _]; auto end. }
  destruct HF as [Hst_ptr FC].
  set (S := D.x_st Sx) in *. set (pos := D.q_pos (D.x_q Sx)) in *. set (cap := D.x_cap Sx) in *.
  set (stz := Int64.unsigned (Int64.repr st0)).
  set (O := match ors with Some a => a | None => 0 end).
  set (c := A.Cf (D.f_c F) cp (D.f_sc F) confs idx cscf num size).
  set (ff := f_of ohp ous oue oux oas ors ore ome oss ose ohs ohe).
  set (ov := ov_of (D.x_P Sx) (D.x_L Sx) hn).
  set (hbytes := sublist 0 pos (D.q_cts (D.x_q Sx))).
  set (ho := bo_of (offset_val pos S) (offset_val (D.q_last (D.x_q Sx)) S) R).
  Exists (Tsh, shc, gv, D.f_r F, 1, stz, c, hcp, D.x_hb Sx, ho, S, offset_val cap S, pos, O,
          hbytes, ff, ov, busy, nbusy, fr_of fl, gg, l)
         (rec tr * K (D.f_sc F) gv * REST F Sx *
          dat Tsh (tarray tuchar (cap - pos)) (sublist pos cap (D.q_cts (D.x_q Sx))) (offset_val pos S) *
          fat (Share.comp shc) t_conn (DOT C._pool) cp (D.f_c F) *
          D.links bl busy * ftail fl * D.old_blocks J).
  simpl. unfold_for_go_lower. simpl. normalize.
  assert (Hstz : Vlong (Int64.repr stz) = D.p_state (D.x_P Sx)).
  { rewrite Hst. unfold stz, D.vl. rewrite Int64.repr_unsigned. reflexivity. }
  assert (Hz : stz <> 0 -> D.p_state (D.x_P Sx) <> D.vl 0).
  { intros Hn E. apply Hn. rewrite <- Hstz in E. unfold D.vl in E.
    assert (E2 : Int64.repr stz = Int64.repr 0) by congruence.
    unfold stz in E2 |- *. rewrite Int64.repr_unsigned in E2. rewrite E2. reflexivity. }
  assert_PROP (A.fre_ok (fr_of fl) /\ A.fr_cl (fr_of fl) = D.fhead fl) as HFR.
  { unfold OPEN. sep_apply (free_open fl). entailer!. }
  assert_PROP (fl <> [] -> D.fe_ok (hd (D.FE nullval nullval nullval nullval nullval [] nullval 0 []) fl))
    as HFH.
  { unfold OPEN. sep_apply (free_head_ok fl (D.fhead fl)). entailer!. }
  apply andp_right.
  2:{ unfold OPEN. rewrite (pool_split cp (D.f_c F) shc).
      unfold D.cts_at. fold S cap. rewrite (cts_split S cap pos) by (try assumption; lia).
      rewrite <- (core_rep F (D.x_L Sx) (D.x_P Sx) (D.x_hb Sx) hcp hn c stz) by
        (try reflexivity; symmetry; exact Hstz).
      sep_apply (free_open fl). Intros.
      unfold ho. rewrite bufat_bo_of. unfold HCX, A.cfg_at, D.buf_at. to_caller.
      rewrite buf_whole. fold S cap pos.
      match goal with H : A.fr_cl (fr_of fl) = D.fhead fl |- _ => rewrite H end.
      unfold c; cbn [A.c_conn A.c_pool A.c_srv A.c_confs A.c_idx A.c_cscf A.c_num A.c_size].
      unfold A.vl, D.vl. cancel. unfold ov. apply derives_refl. }
  apply prop_right.
  split; [| split; [| split; [reflexivity | split; [assumption | exact I]]]].
  2:{
  split; [apply readable_share_top|]. split; [assumption|]. split; [rep_lia|].
  split; [unfold stz; apply Int64.unsigned_range_2|]. split; [lia|].
  split; [unfold hbytes; rewrite Zlength_sublist by lia; lia|]. split; [reflexivity|].
  split; [unfold O; destruct ors; [exact Brs | lia]|].
  split.
  { intros Hn. unfold A.old_ix, ov, ov_of; simpl. rewrite Ers.
    pose proof (Hrs (Hz Hn)) as Hr. rewrite Ers in Hr.
    unfold O. destruct ors as [a|]; [reflexivity | contradiction]. }
  split; [discriminate|].
  split.
  { intros _ _ _ _. split; [|split].
    - split; [reflexivity|]. unfold ff, f_of.
      repeat (apply Forall_cons; [first [exact I | assumption] |]); apply Forall_nil.
    - apply Znth_ov_mine; [right; exact I|]. intros i Hi. simpl in Hi.
      unfold ov, ff, f_of.
      repeat (destruct Hi as [<- | Hi]; [simpl; assumption |]); contradiction.
    - intros _. unfold A.nest_ok, ff, f_of; simpl. split; intros Hn.
      + apply (pval_nonnull S oss Hst_ptr). rewrite <- Ess. apply Hse. rewrite Ese.
        destruct ose; [apply pval_some; exact Hst_ptr | contradiction].
      + apply (pval_nonnull S ohs Hst_ptr). rewrite <- Ehs. apply Hhe. rewrite Ehe.
        destruct ohe; [apply pval_some; exact Hst_ptr | contradiction]. }
  split.
  { unfold c, A.cfg_ok; simpl. split; [assumption|]. split; [assumption|].
    split; [rep_lia|]. split; [assumption|]. exact Hcp. }
  split; [assumption|]. split; [pose proof (Zlength_nonneg fl); rep_lia|].
  split; [apply HFR | exact I]. }
  (* the postcondition *)
  intros rho'. Intros ret la.
  destruct HFR as [HFR1 HFR2].
  assert (Hc1 : A.c_conn c = D.f_c F) by reflexivity.
  assert (Hc2 : A.c_srv c = D.f_sc F) by reflexivity.
  assert (Hcp' : A.c_pool c = cp) by reflexivity.
  sep_apply (conf_back shc K F gv c gg (l ++ la)); try (unfold c; simpl; first [assumption | rep_lia]).
  rewrite Hcp'.
  unfold A.final. change (negb (1 =? 0)) with true. cbn [andb]. cbv zeta.
  destruct (Z.eqb_spec stz 0) as [E0 | E0].
  - (* post-crlf *)
    Intros. subst ret la.
    assert (Hs0 : D.p_state (D.x_P Sx) = D.vl 0) by (rewrite <- Hstz, E0; reflexivity).
    set (q := D.x_q Sx) in *.
    set (S' := D.with_q Sx (D.RQ (D.q_err q) (D.q_rdy q) (D.q_ts q) (D.q_act q) 0 0 (D.q_cts q))).
    Exists 0 S'.
    apply andp_right.
    { apply prop_right. split; [|exact I]. split.
      - intros _. split; reflexivity.
      - intros Hn. contradiction. }
    apply andp_right; [apply prop_right; split; [split; assumption | exact I]|].
    eapply derives_trans; [| apply sepcon_derives; [apply derives_refl |
      apply sepcon_derives; [apply (rebuild F S' R cp hcp hn busy nbusy bl fl J c stz) | apply derives_refl]]];
      [| assumption | unfold aux_ok; repeat split; assumption | reflexivity | reflexivity | symmetry; exact Hstz].
    change (REST F S') with (REST F Sx).
    sep_apply (free_close fl HFH).
    unfold S', D.with_q, D.cts_at, HCX; cbn [D.x_q D.x_hb D.x_st D.x_cap D.x_L D.x_P D.q_pos D.q_last D.q_cts].
    fold q S cap.
    rewrite (cts_split S cap pos) by (try assumption; lia).
    rewrite !isptr_offset_val_zero by assumption.
    unfold ho. rewrite setpl_bo_of, bufat_bo_of. rewrite <- HFR2. to_caller.
    unfold ov. cancel. unfold ACONF, A.vl. apply derives_refl.
  - (* r->state != 0 *)
    assert (Hs1 := Hz E0).
    (* the request as it was: post-too-long, post-limit, a failed allocation *)
    Ltac orig_tail Sx F R cp hcp hn busy nbusy bl fl J J' c stz Hstz HFH HFR2 S cap pos ho ov shc K gv :=
      eapply derives_trans; [| apply sepcon_derives; [apply derives_refl |
        apply sepcon_derives; [apply (rebuild F Sx R cp hcp hn busy nbusy bl fl J' c stz) | apply derives_refl]]];
        [| assumption | unfold aux_ok; repeat split; assumption | reflexivity | reflexivity | symmetry; exact Hstz];
      sep_apply (free_close fl HFH);
      unfold D.cts_at, HCX; fold S cap;
      rewrite (cts_split S cap pos) by (try assumption; lia);
      unfold ho; rewrite bufat_bo_of; rewrite <- HFR2; to_caller;
      unfold ov; rewrite ?ob_cons; cancel; unfold ACONF, A.vl; apply derives_refl.
    destruct (Z.leb_spec (A.c_size c) (pos - O)) as [Hlong | Hlong]; cbn [negb andb].
    + (* post-too-long *)
      Intros. subst ret la. Exists (-5) Sx.
      apply andp_right.
      { apply prop_right. split; [|exact I]. split; [intros Hs; contradiction|].
        intros _. left. split; reflexivity. }
      apply andp_right; [apply prop_right; split; [split; assumption | exact I]|].
      orig_tail Sx F R cp hcp hn busy nbusy bl fl J J c stz Hstz HFH HFR2 S cap pos ho ov shc K gv.
    + destruct (eq_dec (A.fr_cl (fr_of fl)) nullval) as [Efr | Efr]; cbn [negb proj_sumbool].
      * (* hc->free is empty *)
        assert (Efl : fl = []) by (destruct fl; [reflexivity | simpl in Efr; destruct (HFH ltac:(discriminate)) as (Hx & _); contradiction]).
        subst fl.
        destruct (Z.leb_spec (A.c_num c) nbusy) as [Hlim | Hlim].
        -- (* post-limit *)
           Intros. subst ret la. Exists (-5) Sx.
           apply andp_right.
           { apply prop_right. split; [|exact I]. split; [intros Hs; contradiction|].
             intros _. left. split; reflexivity. }
           apply andp_right; [apply prop_right; split; [split; assumption | exact I]|].
           orig_tail Sx F R cp hcp hn busy nbusy bl (@nil D.fe) J J c stz Hstz HFH HFR2 S cap pos ho ov shc K gv.
        -- destruct la as [|b1 [|b2 [|b3 la]]].
           { assert_PROP False by entailer!. contradiction. }
           { destruct b1.
             { assert_PROP False by entailer!. contradiction. }
             (* the buffer could not be allocated *)
             Intros. subst ret. Exists (-1) Sx.
             apply andp_right.
             { apply prop_right. split; [|exact I]. split; [intros Hs; contradiction|].
               intros _. right; left. split; reflexivity. }
             apply andp_right; [apply prop_right; split; [split; assumption | exact I]|].
             orig_tail Sx F R cp hcp hn busy nbusy bl (@nil D.fe) J J c stz Hstz HFH HFR2 S cap pos ho ov shc K gv. }
           2:{ assert_PROP False by (destruct b1, b2; entailer!). contradiction. }
           destruct b1; [|assert_PROP False by (destruct b2; entailer!); contradiction].
           destruct b2.
           2:{ (* the buffer was allocated, the chain link was not: the buffer
                  is left to the request *)
             Intros. subst ret. Intros b s. Exists (-1) Sx.
             apply andp_right.
             { apply prop_right. split; [|exact I]. split; [intros Hs; contradiction|].
               intros _. right; left. split; reflexivity. }
             apply andp_right; [apply prop_right; split; [split; assumption | exact I]|].
             rewrite (A.buf_v_bufat s s s (offset_val (A.c_size c) s)).
             sep_apply (@data_at_memory_block A.CompSpecs Tsh A.tbuf
                          (A.bufat (A.Bo s s (A.vl 0) (A.vl 0) A.R0) s (offset_val (A.c_size c) s)) b).
             sep_apply (@data_at_memory_block A.CompSpecs Tsh (tarray tuchar (A.c_size c))
                          (Zrepeat Vundef (A.c_size c)) s).
             orig_tail Sx F R cp hcp hn busy nbusy bl (@nil D.fe) J
               ((b, @sizeof A.CompSpecs A.tbuf) :: (s, @sizeof A.CompSpecs (tarray tuchar (A.c_size c))) :: J)
               c stz Hstz HFH HFR2 S cap pos ho ov shc K gv. }
           (* post-copy, post-relocate into a new buffer *)
           Intros. subst ret. Intros cl b s. cbv beta iota.
           assert_PROP (isptr cl) as Hcl by entailer!.
           assert (Ors : ors = Some O).
           { pose proof (Hrs Hs1) as Hr. rewrite Ers in Hr. unfold O.
             destruct ors; [reflexivity | contradiction]. }
           set (Lz := pos - O).
           set (q := D.x_q Sx) in *.
           set (cts' := sublist O pos hbytes ++ Zrepeat Vundef (A.c_size c - Lz)).
           set (P' := P_rel (D.x_P Sx) O s ohp ous oue oux oas ors ore ome oss ose ohs ohe).
           set (o' := A.Bo (offset_val Lz s) (offset_val Lz s) (A.vl 0) (A.vl 0) A.R0).
           set (S' := D.XS (D.RQ (D.q_err q) (D.q_rdy q) (D.q_ts q) (D.q_act q) Lz Lz cts')
                           b s (A.c_size c) (D.x_ctmo Sx) (D.x_hdl Sx) (D.x_L Sx) P').
           assert (Hsz : 0 <= A.c_size c <= Int64.max_signed) by (unfold c; simpl; assumption).
           assert (Hnum : A.c_num c < Int64.max_signed) by (unfold c; simpl; lia).
           assert (HO : 0 <= O <= pos) by (unfold O; rewrite Ors in Brs |- *; exact Brs).
           Exists 0 S'.
           apply andp_right.
           { apply prop_right. split; [|exact I]. split; [intros Hs; contradiction|].
             intros _. right; right. split; [reflexivity|].
             exists O, b, s, (A.c_size c), cts', P'.
             split; [rewrite Ers, Ors; reflexivity|].
             split; [unfold Lz, pos, q in *; lia|]. split; [lia|].
             split; [unfold cts';
                     assert (Hhb : Zlength hbytes = pos)
                       by (unfold hbytes; rewrite Zlength_sublist; unfold pos, q in *; lia);
                     rewrite Zlength_app, Zlength_Zrepeat, Zlength_sublist
                       by (unfold Lz, pos, q in *; lia);
                     unfold Lz, pos, q in *; lia|].
             split; [unfold cts', hbytes, Lz; apply sub_cts; unfold pos, q in *; [lia | rewrite Hlen; lia]|].
             split; [apply relocP_of; assumption | reflexivity]. }
           apply andp_right; [apply prop_right; split; [split; assumption | exact I]|].
           sep_apply (@data_at_memory_block A.CompSpecs Tsh A.tbuf (A.bufat ho S (offset_val cap S)) (D.x_hb Sx)).
           sep_apply (@data_at_memory_block A.CompSpecs Tsh (tarray tuchar pos) hbytes S).
           sep_apply (@data_at_memory_block D.CompSpecs Tsh (tarray tuchar (cap - pos))
                        (sublist pos cap (D.q_cts q)) (offset_val pos S)).
           sep_apply (links_cons b busy cl bl).
           sep_apply free_nil_intro.
           eapply derives_trans; [| apply sepcon_derives; [apply derives_refl |
             apply sepcon_derives; [apply (rebuild F S' (R_of o') cp hcp hn cl (nbusy + 1) (b :: bl) [] 
               ((D.x_hb Sx, @sizeof A.CompSpecs A.tbuf) :: (S, @sizeof A.CompSpecs (tarray tuchar pos)) ::
                (offset_val pos S, @sizeof D.CompSpecs (tarray tuchar (cap - pos))) :: J) c stz)
              | apply derives_refl]]];
             [| apply R_of_len | unfold aux_ok; simpl; repeat split; try assumption;
                  try (rewrite ?Zlength_nil; unfold c in *; simpl in *; lia); auto
              | reflexivity | reflexivity | symmetry; exact Hstz].
           change (REST F S') with (REST F Sx).
           replace (D.bufv (offset_val (D.q_pos (D.x_q S')) (D.x_st S'))
                     (offset_val (D.q_last (D.x_q S')) (D.x_st S')) (R_of o') (D.x_st S')
                     (offset_val (D.x_cap S') (D.x_st S')))
             with (A.bufat o' s (offset_val (A.c_size c) s)) by (rewrite bufat_R_of; reflexivity).
           unfold ff, ov, S', P'. cbn [D.x_q D.x_hb D.x_st D.x_cap D.x_L D.x_P].
           rewrite reloc_rep.
           unfold D.cts_at, HCX; cbn [D.x_q D.x_hb D.x_st D.x_cap D.q_cts D.fhead].
           rewrite !ob_cons. to_caller.
           unfold o', A.bufat, A.vl, D.vl; cbn [A.o_pos A.o_last A.o_fp A.o_fl A.o_R].
           cancel. unfold ACONF, A.vl. rewrite sepcon_comm.
           apply sepcon_derives; [apply derives_refl | apply derives_refl'; reflexivity].
      * (* a buffer is taken from hc->free *)
        destruct fl as [|x t]; [simpl in Efr; contradiction|].
        assert (Hx : D.fe_ok x) by (apply HFH; discriminate).
        destruct Hx as (Hxcl & Hxn & Hxlen & Hxb & HxR).
        cbn [fr_of A.fr_cl A.fr_b A.fr_next A.fr_o A.fr_s A.fr_len A.fr_bytes ftail] in *.
        Intros. subst la. unfold A.free_buf.
        cbn [fr_of A.fr_cl A.fr_b A.fr_next A.fr_o A.fr_s A.fr_len A.fr_bytes].
        assert_PROP (D.fhead t = D.e_next x) as Hft.
        { sep_apply (free_list_fhead t (D.e_next x)). entailer!. }
        assert_PROP (isptr (D.e_cl x)) as Hxp by entailer!.
        assert (Ors : ors = Some O).
        { pose proof (Hrs Hs1) as Hr. rewrite Ers in Hr. unfold O.
          destruct ors; [reflexivity | contradiction]. }
        assert (HO : 0 <= O <= pos) by (unfold O; rewrite Ors in Brs |- *; exact Brs).
        assert (Hnb' : nbusy + 1 + Zlength t < Int64.max_signed)
          by (rewrite Zlength_cons in Hnb; lia).
        set (q := D.x_q Sx) in *.
        destruct (Z.ltb_spec (D.e_len x) (pos - O)) as [Hmem | Hcopy].
        -- (* post-memory: the line does not fit; the link is moved to hc->busy *)
           Intros. subst ret. Exists (-1) Sx.
           apply andp_right.
           { apply prop_right. split; [|exact I]. split; [intros Hs; contradiction|].
             intros _. right; left. split; reflexivity. }
           apply andp_right; [apply prop_right; split; [split; assumption | exact I]|].
           sep_apply (@data_at_memory_block A.CompSpecs Tsh A.tbuf
             (A.bufat (bo_of (D.e_pos x) (D.e_last x) (D.e_R x)) (D.e_s x)
                      (offset_val (D.e_len x) (D.e_s x))) (D.e_b x)).
           sep_apply (@data_at_memory_block A.CompSpecs Tsh (tarray tuchar (D.e_len x))
                        (D.e_bytes x) (D.e_s x)).
           sep_apply (links_cons (D.e_b x) busy (D.e_cl x) bl).
           eapply derives_trans; [| apply sepcon_derives; [apply derives_refl |
             apply sepcon_derives; [apply (rebuild F Sx R cp hcp hn (D.e_cl x) (nbusy + 1) (D.e_b x :: bl) t
               ((D.e_b x, @sizeof A.CompSpecs A.tbuf) ::
                (D.e_s x, @sizeof A.CompSpecs (tarray tuchar (D.e_len x))) :: J) c stz)
              | apply derives_refl]]];
             [| assumption | unfold aux_ok; repeat split; try assumption; try lia; auto
              | reflexivity | reflexivity | symmetry; exact Hstz].
           unfold D.cts_at, HCX. rewrite Hft. fold S cap.
           rewrite (cts_split S cap pos) by (try assumption; unfold pos, q in *; lia).
           unfold ho; rewrite bufat_bo_of. rewrite !ob_cons. to_caller.
           unfold ov, A.vl, D.vl. cancel. unfold ACONF, A.vl. apply derives_refl.
        -- (* post-copy, post-relocate into the free buffer *)
           Intros. subst ret.
           set (Lz := pos - O).
           set (bytes' := sublist O pos hbytes ++ sublist Lz (D.e_len x) (D.e_bytes x)).
           set (P' := P_rel (D.x_P Sx) O (D.e_s x) ohp ous oue oux oas ors ore ome oss ose ohs ohe).
           set (S' := D.XS (D.RQ (D.q_err q) (D.q_rdy q) (D.q_ts q) (D.q_act q) Lz Lz bytes')
                           (D.e_b x) (D.e_s x) (D.e_len x) (D.x_ctmo Sx) (D.x_hdl Sx) (D.x_L Sx) P').
           Exists 0 S'.
           apply andp_right.
           { apply prop_right. split; [|exact I]. split; [intros Hs; contradiction|].
             intros _. right; right. split; [reflexivity|].
             exists O, (D.e_b x), (D.e_s x), (D.e_len x), bytes', P'.
             split; [rewrite Ers, Ors; reflexivity|].
             split; [unfold Lz, pos, q in *; lia|]. split; [lia|].
             split; [unfold bytes';
                     assert (Hhb : Zlength hbytes = pos)
                       by (unfold hbytes; rewrite Zlength_sublist; unfold pos, q in *; lia);
                     rewrite Zlength_app, !Zlength_sublist by (unfold Lz, pos, q in *; lia);
                     unfold Lz, pos, q in *; lia|].
             split; [unfold bytes', hbytes, Lz; apply sub_cts; unfold pos, q in *; [lia | rewrite Hlen; lia]|].
             split; [apply relocP_of; assumption | reflexivity]. }
           apply andp_right; [apply prop_right; split; [split; assumption | exact I]|].
           sep_apply (@data_at_memory_block A.CompSpecs Tsh A.tbuf (A.bufat ho S (offset_val cap S)) (D.x_hb Sx)).
           sep_apply (@data_at_memory_block A.CompSpecs Tsh (tarray tuchar pos) hbytes S).
           sep_apply (@data_at_memory_block D.CompSpecs Tsh (tarray tuchar (cap - pos))
                        (sublist pos cap (D.q_cts q)) (offset_val pos S)).
           sep_apply (links_cons (D.e_b x) busy (D.e_cl x) bl).
           eapply derives_trans; [| apply sepcon_derives; [apply derives_refl |
             apply sepcon_derives; [apply (rebuild F S' (D.e_R x) cp hcp hn (D.e_cl x) (nbusy + 1) (D.e_b x :: bl) t
               ((D.x_hb Sx, @sizeof A.CompSpecs A.tbuf) :: (S, @sizeof A.CompSpecs (tarray tuchar pos)) ::
                (offset_val pos S, @sizeof D.CompSpecs (tarray tuchar (cap - pos))) :: J) c stz)
              | apply derives_refl]]];
             [| assumption | unfold aux_ok; repeat split; try assumption; try lia; auto
              | reflexivity | reflexivity | symmetry; exact Hstz].
           change (REST F S') with (REST F Sx).
           unfold ff, ov, S', P'. cbn [D.x_q D.x_hb D.x_st D.x_cap D.x_L D.x_P D.q_pos D.q_last D.q_cts].
           rewrite reloc_rep.
           unfold D.cts_at, HCX. rewrite Hft.
           rewrite setpl_bo_of, bufat_bo_of.
           rewrite !ob_cons. to_caller.
           unfold A.vl, D.vl. cancel. unfold ACONF, A.vl. rewrite sepcon_comm.
           apply sepcon_derives; [apply derives_refl | apply derives_refl'; reflexivity].
Qed.

(** L1: the C body verified in the callee's unit satisfies the contract
    the caller assumed, with [CONF := ACONF shc K]. *)
Corollary body_alloc_as_caller rec shc K :
  @semax_body A.Vprog A.Gprog A.CompSpecs AC.f_ngx_http_alloc_large_header_buffer
    (D.alloc_spec rec (ACONF shc K)).
Proof.
  destruct (D.alloc_spec rec (ACONF shc K)) as [i phi] eqn:E.
  assert (Ei : i = AC._ngx_http_alloc_large_header_buffer)
    by (unfold D.alloc_spec in E; inversion E; reflexivity).
  subst i.
  eapply semax_body_funspec_sub; [exact Verif_alloc_large.body_alloc_large | |].
  - replace phi with (snd (D.alloc_spec rec (ACONF shc K))) by (rewrite E; reflexivity).
    apply alloc_link.
  - compute. repeat constructor; simpl; intuition discriminate.
Qed.

(** L2: one struct definition (UL07).  The two units' composite
    environments are different subsets of the shim's, so, as for CL07a, the
    common environment is the shim's whole one ([ShimEnv], UL09): both are
    contained in it and the callee's body satisfies the caller's contract
    in it.  (The caller's body in [ShimEnv]:
    [LinkReadHeader.body_process_line_shared_env], by the same lifting.) *)
Lemma cs_sub_callee : cspecs_sub A.CompSpecs ShimEnv.CompSpecs.
Proof. ShimEnv.shim_sub. Qed.
Lemma cs_sub_caller : cspecs_sub D.CompSpecs ShimEnv.CompSpecs.
Proof. ShimEnv.shim_sub. Qed.

Corollary body_alloc_shared_env rec shc K :
  @semax_body A.Vprog A.Gprog ShimEnv.CompSpecs AC.f_ngx_http_alloc_large_header_buffer
    (D.alloc_spec rec (ACONF shc K)).
Proof.
  eapply semax_body_cenv_sub; [exact cs_sub_callee | | exact (body_alloc_as_caller rec shc K)].
  simpl. repeat constructor.
Qed.
