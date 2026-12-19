(** * The handlers of this unit against [ngx_http_header_handler_pt]: shared lemmas

    The type's contract ([PrhDefs.handler_spec], nginx/ngx_http_header_handler_pt-ideal)
    is stated in the caller's unit (c/ngx_http_process_request_headers.c);
    the handlers' contracts in this unit (c/ngx_http_header_handlers.c).
    The two units declare the same structs (the block shared by the
    handlers and their caller), so memory converts between them
    ([change_composite_env]).  Here: that conversion, the parts of the
    caller's memory a handler takes, and the facts on the lists of
    [r->headers_in]. *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs.
From NginxFV Require HdrModel HdrDefs ngx_http_header_handlers HdlList.
Module HD := HdrDefs.
Module HU := ngx_http_header_handlers.
Local Open Scope logic.

#[export] Instance CCE : change_composite_env CompSpecs HD.CompSpecs.
Proof. make_cs_preserve CompSpecs HD.CompSpecs. Defined.

(** [xc]: a field or a struct in the caller's unit is the same memory
    in this one. *)
Ltac xc :=
  match goal with
  | |- @field_at ?c1 ?sh ?t ?gfs ?v ?p = @field_at ?c2 ?sh ?t' ?gfs' ?v' ?p =>
      change t' with t; change gfs' with gfs;
      apply (f_equal (fun F => F p)); apply field_at_change_composite;
      [apply JMeq_refl | reflexivity]
  | |- @data_at ?c1 ?sh ?t ?v ?p = @data_at ?c2 ?sh ?t' ?v' ?p =>
      change t' with t;
      apply (f_equal (fun F => F p)); apply data_at_change_composite;
      [apply JMeq_refl | reflexivity]
  | |- @data_at_ ?c1 ?sh ?t ?p = @data_at_ ?c2 ?sh ?t' ?p =>
      change t' with t;
      apply (f_equal (fun F => F p)); apply data_at__change_composite; reflexivity
  end.

Lemma fa_conn sh v r :
  @field_at CompSpecs sh treq (DOT _connection) v r =
  @field_at HD.CompSpecs sh HD.treq (DOT HU._connection) v r.
Proof. xc. Qed.
Lemma da_conn sh (v : reptype tconn) c :
  @data_at CompSpecs sh tconn v c = @data_at HD.CompSpecs sh HD.tconn v c.
Proof. xc. Qed.

Lemma fc_x t gfs p :
  cs_preserve_type CompSpecs HD.CompSpecs (@coeq _ _ CCE) t = true ->
  @field_compatible CompSpecs t gfs p -> @field_compatible HD.CompSpecs t gfs p.
Proof. intros H. apply (field_compatible_change_composite t H). Qed.

Lemma fc_telt p : @field_compatible CompSpecs telt [] p -> @field_compatible HD.CompSpecs HD.telt [] p.
Proof. apply fc_x. reflexivity. Qed.

Lemma fc_treq p : @field_compatible CompSpecs treq [] p -> @field_compatible HD.CompSpecs HD.treq [] p.
Proof. apply fc_x. reflexivity. Qed.

(** The address of a field is the same in both units. *)
Lemma fad_next p : @field_address CompSpecs telt (DOT _next) p = HD.nx p.
Proof.
  unfold HD.nx, field_address.
  destruct (@field_compatible_dec CompSpecs telt (DOT _next) p) as [F|F];
  destruct (@field_compatible_dec HD.CompSpecs HD.telt (DOT HU._next) p) as [F'|F']; auto.
  - exfalso. apply F'. change HD.telt with telt. change (DOT HU._next)%gfield with (DOT _next)%gfield.
    apply fc_x; [reflexivity | exact F].
  - exfalso. apply F. change HD.telt with telt in F'. change (DOT HU._next)%gfield with (DOT _next)%gfield in F'.
    apply (@field_compatible_change_composite CompSpecs HD.CompSpecs CCE telt (eq_refl _)). exact F'.
Qed.

Lemma fad_hin r :
  @field_address CompSpecs treq (DOT _headers_in) r =
  @field_address HD.CompSpecs HD.treq (DOT HU._headers_in) r.
Proof.
  unfold field_address.
  destruct (@field_compatible_dec CompSpecs treq (DOT _headers_in) r) as [F|F];
  destruct (@field_compatible_dec HD.CompSpecs HD.treq (DOT HU._headers_in) r) as [F'|F']; auto.
  - exfalso. apply F'. change HD.treq with treq. change (DOT HU._headers_in)%gfield with (DOT _headers_in)%gfield.
    apply fc_x; [reflexivity | exact F].
  - exfalso. apply F. change HD.treq with treq in F'. change (DOT HU._headers_in)%gfield with (DOT _headers_in)%gfield in F'.
    apply (@field_compatible_change_composite CompSpecs HD.CompSpecs CCE treq (eq_refl _)). exact F'.
Qed.

Lemma hslot_slot r i : hslot r i = HD.slot r (slot_off i).
Proof. unfold hslot, HD.slot. rewrite fad_hin. reflexivity. Qed.

(** ** An element in three parts: [hash], [next], the rest *)

Definition hashf (E : el) : mpred := field_at Tsh telt (DOT _hash) (vl (e_hash E)) (e_p E).
Definition nextf (E : el) : mpred := field_at Tsh telt (DOT _next) (e_next E) (e_p E).
Definition el_core (E : el) : mpred :=
  field_at Tsh telt (DOT _key) (vl (e_klen E), e_kp E) (e_p E) *
  field_at Tsh telt (DOT _value) (vl (e_vlen E), e_vp E) (e_p E) *
  field_at Tsh telt (DOT _lowcase_key) (e_lk E) (e_p E) *
  data_at Tsh (tarray tuchar (e_klen E)) (map Vubyte (e_lkb E)) (e_lk E).

Lemma el_rep_split E : el_rep E = el_core E * hashf E * nextf E.
Proof.
  unfold el_rep, el_core, hashf, nextf, el_val.
  unfold_data_at (data_at _ telt _ _). apply pred_ext; cancel.
Qed.

Lemma el_core_next x E : el_core (set_next x E) = el_core E.
Proof. destruct E; reflexivity. Qed.
Lemma hashf_next x E : hashf (set_next x E) = hashf E.
Proof. destruct E; reflexivity. Qed.

Lemma nextf_cell E :
  nextf E = @data_at HD.CompSpecs Tsh (tptr HD.telt) (e_next E) (HD.nx (e_p E)).
Proof.
  unfold nextf. rewrite field_at_data_at, fad_next. xc.
Qed.

Lemma hashf_x E :
  hashf E = @field_at HD.CompSpecs Tsh HD.telt (DOT HU._hash) (vl (e_hash E)) (e_p E).
Proof. unfold hashf. xc. Qed.

(** ** The elements by index *)

Lemma iter_idx (f : el -> mpred) L :
  iter_sepcon f L = iter_sepcon (fun j => f (Znth j L)) (HdlList.idx L).
Proof.
  rewrite (iter_sepcon_map (HdlList.idx L) f (fun j => Znth j L)).
  rewrite HdlList.map_Znth_idx. reflexivity.
Qed.

Lemma els_split L js :
  NoDup js -> (forall j, In j js -> 0 <= j < Zlength L) ->
  iter_sepcon el_rep L =
  iter_sepcon (fun j => el_rep (Znth j L)) js *
  iter_sepcon (fun j => el_rep (Znth j L)) (HdlList.rest js L).
Proof.
  intros N R. rewrite iter_idx, <- iter_sepcon_app.
  apply iter_sepcon_permutation. apply HdlList.perm_rest; auto.
Qed.

Lemma iter_el_split3 (L : list el) js :
  iter_sepcon (fun j => el_rep (Znth j L)) js =
  iter_sepcon (fun j => el_core (Znth j L)) js * iter_sepcon (fun j => hashf (Znth j L)) js *
  iter_sepcon (fun j => nextf (Znth j L)) js.
Proof.
  rewrite <- !iter_sepcon_sepcon'. apply iter_sepcon_func_strong. intros. apply el_rep_split.
Qed.

(** The field [c] holding [v] and the [next] fields of the list [js] at
    [v] are the handlers' [cells]. *)
Lemma chain_cells L : forall js v c, chain_at L v js ->
  @data_at HD.CompSpecs Tsh (tptr HD.telt) v c * iter_sepcon (fun j => nextf (Znth j L)) js =
  HD.cells c (map (fun j => e_p (Znth j L)) js).
Proof.
  induction js as [|j js IH]; intros v c H; simpl in H |- *.
  - subst v. rewrite sepcon_emp. reflexivity.
  - destruct H as (_ & P & H). rewrite <- (IH _ _ H), nextf_cell, P, <- sepcon_assoc. reflexivity.
Qed.

Lemma ptr_x sh (v : val) p :
  @data_at CompSpecs sh (tptr telt) v p = @data_at HD.CompSpecs sh (tptr HD.telt) v p.
Proof. xc. Qed.

Lemma hashes_iter L js :
  HD.hashes (map (fun j => (e_p (Znth j L), vl (e_hash (Znth j L)))) js) =
  iter_sepcon (fun j => hashf (Znth j L)) js.
Proof.
  induction js as [|j js IH]; [reflexivity|].
  simpl iter_sepcon. rewrite <- IH, hashf_x. reflexivity.
Qed.

(** ** The header pointer fields of [r->headers_in] *)

Definition slots (r : val) (sl : list val) : mpred :=
  iter_sepcon (fun i => data_at Tsh (tptr telt) (Znth i sl) (hslot r i)) (upto 31).
Definition slots_ex (r : val) (sl : list val) (i : Z) : mpred :=
  iter_sepcon (fun j => data_at Tsh (tptr telt) (Znth j sl) (hslot r j))
    (filter (fun j => negb (j =? i)) (upto 31)).

Definition hin_other (G : gl) (H : hs) : mpred :=
  let r := g_r G in
  field_at Tsh treq (DOT _headers_in DOT _server) (vl (h_sn H), h_sd H) r *
  field_at Tsh treq (DOT _headers_in DOT _connection_type) (h_ct H) r *
  field_at Tsh treq (DOT _headers_in DOT _msie) (Vint (Znth 0 (h_fl H))) r *
  field_at Tsh treq (DOT _headers_in DOT _msie6) (Vint (Znth 1 (h_fl H))) r *
  field_at Tsh treq (DOT _headers_in DOT _opera) (Vint (Znth 2 (h_fl H))) r *
  field_at Tsh treq (DOT _headers_in DOT _gecko) (Vint (Znth 3 (h_fl H))) r *
  field_at Tsh treq (DOT _headers_in DOT _chrome) (Vint (Znth 4 (h_fl H))) r *
  field_at Tsh treq (DOT _headers_in DOT _safari) (Vint (Znth 5 (h_fl H))) r *
  field_at Tsh treq (DOT _headers_in DOT _konqueror) (Vint (Znth 6 (h_fl H))) r *
  field_at Tsh treq (DOT _connection) (g_c G) r *
  field_at Tsh treq (DOT _http_version) (vl (h_hv H)) r *
  field_at Tsh treq (DOT _port) (h_port H) r *
  iter_sepcon (fun '(p, bs) => data_at Tsh (tarray tuchar (Zlength bs)) bs p) (h_px H).

Lemma hin_split G H : hin_rep G H = slots (g_r G) (h_sl H) * hin_other G H.
Proof. unfold hin_rep, slots, hin_other. apply pred_ext; cancel. Qed.

Lemma perm_pick i : 0 <= i < 31 ->
  Permutation (upto 31) (i :: filter (fun j => negb (j =? i)) (upto 31)).
Proof.
  intro Hi. apply NoDup_Permutation.
  - apply NoDup_upto.
  - constructor.
    + rewrite filter_In. intros [_ C]. rewrite Z.eqb_refl in C. discriminate.
    + apply NoDup_filter, NoDup_upto.
  - intro x. change (In x (i :: filter (fun j => negb (j =? i)) (upto 31)))
      with (i = x \/ In x (filter (fun j => negb (j =? i)) (upto 31))).
    rewrite filter_In, In_upto. change (Z.of_nat 31) with 31.
    destruct (Z.eqb_spec x i) as [->|Ne]; cbn [negb]; split.
    + intros; left; reflexivity.
    + intros _. lia.
    + intro; right; split; [lia | reflexivity].
    + intros [C | [C _]]; [congruence | lia].
Qed.

Lemma slots_pick r sl i : 0 <= i < 31 ->
  slots r sl = data_at Tsh (tptr telt) (Znth i sl) (hslot r i) * slots_ex r sl i.
Proof.
  intro Hi. unfold slots, slots_ex. rewrite (iter_sepcon_permutation _ (perm_pick i Hi)).
  reflexivity.
Qed.

Lemma slots_ex_upd r sl i v : 0 <= i < 31 -> Zlength sl = 31 ->
  slots_ex r (upd_Znth i sl v) i = slots_ex r sl i.
Proof.
  intros Hi Hl. unfold slots_ex. apply iter_sepcon_func_strong. intros j Hj.
  rewrite filter_In, In_upto in Hj. destruct Hj as [Hj Hn]. change (Z.of_nat 31) with 31 in Hj.
  rewrite upd_Znth_diff' by (try lia; intro; subst; rewrite Z.eqb_refl in Hn; discriminate).
  reflexivity.
Qed.

Lemma slots_upd r sl i v : 0 <= i < 31 -> Zlength sl = 31 ->
  slots r (upd_Znth i sl v) = data_at Tsh (tptr telt) v (hslot r i) * slots_ex r sl i.
Proof.
  intros Hi Hl. rewrite (slots_pick _ _ i Hi), slots_ex_upd by auto.
  rewrite upd_Znth_same by lia. reflexivity.
Qed.

(** ** Facts from memory *)

Lemma fc_dot t i p :
  @field_compatible CompSpecs t (DOT i) p -> @field_compatible CompSpecs t [] p.
Proof. intro H. apply field_compatible_cons in H. destruct (nested_field_type t []); try contradiction; tauto. Qed.

Lemma el_rep_fc E : el_rep E |-- !! field_compatible telt [] (e_p E).
Proof. unfold el_rep. entailer!. Qed.

Lemma els_fc L : iter_sepcon el_rep L |-- !! Forall (fun E => field_compatible telt [] (e_p E)) L.
Proof.
  induction L as [|E L IH]; simpl; [apply prop_right; constructor|].
  eapply derives_trans; [apply sepcon_derives; [apply el_rep_fc | exact IH]|].
  rewrite sepcon_prop_prop. apply prop_left. intros [A B]. apply prop_right. constructor; auto.
Qed.

Lemma req_fields_fc G S : req_fields G S |-- !! field_compatible treq [] (g_r G).
Proof.
  unfold req_fields. eapply derives_trans with (!! field_compatible treq (DOT _main_conf) (g_r G)).
  - entailer!.
  - apply prop_left. intro X. apply prop_right. exact (fc_dot _ _ _ X).
Qed.

(** Take a fact out of the memory on the left of an entailment. *)
Tactic Notation "getprop" constr(P) ident(H) tactic3(tac) :=
  match goal with |- ?A |-- _ =>
    apply derives_trans with (!! P && A);
    [apply andp_right; [tac | apply derives_refl] | apply derives_extract_prop; intro H]
  end.

(** The literals of this unit ([RL] of the caller's parameters holds them). *)
Definition hh_lits (gv : globals) : mpred :=
  HD.lit gv HU.___stringlit_2 HdrModel.s_close * HD.lit gv HU.___stringlit_3 HdrModel.s_keep_alive *
  HD.ua_lits gv.

(** [r->connection] apart from its [log]. *)
Definition conn_nolog (G : gl) : mpred :=
  field_at Tsh tconn (DOT _data) (g_r G) (g_c G) * field_at Tsh tconn (DOT _timedout) (g_ct G) (g_c G) *
  spacer Tsh 20 24 (g_c G).

Lemma conn_split G : conn_rep G = conn_nolog G * field_at Tsh tconn (DOT _log) (g_lg G) (g_c G).
Proof.
  unfold conn_rep, conn_nolog. unfold_data_at (data_at _ tconn _ _). apply pred_ext; cancel.
Qed.

(** [hin_other] but [r->connection] and [r->http_version]. *)
Definition hin_nocv (G : gl) (H : hs) : mpred :=
  let r := g_r G in
  field_at Tsh treq (DOT _headers_in DOT _server) (vl (h_sn H), h_sd H) r *
  field_at Tsh treq (DOT _headers_in DOT _connection_type) (h_ct H) r *
  field_at Tsh treq (DOT _headers_in DOT _msie) (Vint (Znth 0 (h_fl H))) r *
  field_at Tsh treq (DOT _headers_in DOT _msie6) (Vint (Znth 1 (h_fl H))) r *
  field_at Tsh treq (DOT _headers_in DOT _opera) (Vint (Znth 2 (h_fl H))) r *
  field_at Tsh treq (DOT _headers_in DOT _gecko) (Vint (Znth 3 (h_fl H))) r *
  field_at Tsh treq (DOT _headers_in DOT _chrome) (Vint (Znth 4 (h_fl H))) r *
  field_at Tsh treq (DOT _headers_in DOT _safari) (Vint (Znth 5 (h_fl H))) r *
  field_at Tsh treq (DOT _headers_in DOT _konqueror) (Vint (Znth 6 (h_fl H))) r *
  field_at Tsh treq (DOT _port) (h_port H) r *
  iter_sepcon (fun '(p, bs) => data_at Tsh (tarray tuchar (Zlength bs)) bs p) (h_px H).

Lemma hin_other_cv G H :
  hin_other G H = hin_nocv G H * field_at Tsh treq (DOT _connection) (g_c G) (g_r G) *
                  field_at Tsh treq (DOT _http_version) (vl (h_hv H)) (g_r G).
Proof. unfold hin_other, hin_nocv. apply pred_ext; cancel. Qed.

Lemma hv_x sh (v : val) r :
  field_at sh treq (DOT _http_version) v r =
  @field_at HD.CompSpecs sh HD.treq (DOT HU._http_version) v r.
Proof. xc. Qed.

Lemma log_x sh (v : val) c :
  field_at sh tconn (DOT _log) v c = @field_at HD.CompSpecs sh HD.tconn (DOT HU._log) v c.
Proof. xc. Qed.

Lemma drop_rec {A : Type} sh (v : A) g : ghost_var sh v g |-- emp.
Proof. apply own_dealloc. Qed.
