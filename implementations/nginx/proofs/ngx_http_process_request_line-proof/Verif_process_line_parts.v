(** * ngx_http_process_request_line: the parts of the body, and the
    assertions shared by the files of the proof *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import VerifLib SpecHost SpecRequestLine SpecProcessLine
  SpecProcessLineMove SpecProcessLineOk.
From NginxFV Require Import ngx_http_process_request_line Verif_process_line_defs
  Verif_process_line_lemmas.

Inductive dir : Set := Lft | Rgt | Bdy | Thn | Els.

Fixpoint sub (d : list dir) (s : statement) : statement :=
  match d, s with
  | [], _ => s
  | Lft :: d, Ssequence a _ => sub d a
  | Rgt :: d, Ssequence _ b => sub d b
  | Bdy :: d, Sloop a _ => sub d a
  | Thn :: d, Sifthenelse _ a _ => sub d a
  | Els :: d, Sifthenelse _ _ b => sub d b
  | _, _ => Sskip
  end.

Definition body := Eval cbv beta iota delta [sub fn_body f_ngx_http_process_request_line] in
  fn_body f_ngx_http_process_request_line.

Definition s_loop := Eval cbv beta iota delta [sub body] in sub [Rgt; Rgt; Rgt; Rgt; Lft] body.
Definition s_iter := Eval cbv beta iota delta [sub s_loop] in sub [Bdy] s_loop.
Definition s_read := Eval cbv beta iota delta [sub s_iter] in sub [Rgt; Lft] s_iter.
Definition s_parse := Eval cbv beta iota delta [sub s_iter] in sub [Rgt; Rgt; Lft] s_iter.
Definition s_okif := Eval cbv beta iota delta [sub s_iter] in sub [Rgt; Rgt; Rgt; Lft] s_iter.
Definition s_okb := Eval cbv beta iota delta [sub s_okif] in sub [Thn] s_okif.
Definition s_errif := Eval cbv beta iota delta [sub s_iter] in sub [Rgt; Rgt; Rgt; Rgt; Lft] s_iter.
Definition s_allocif := Eval cbv beta iota delta [sub s_iter] in sub [Rgt; Rgt; Rgt; Rgt; Rgt] s_iter.
Definition s_lines := Eval cbv beta iota delta [sub s_okb] in sub [Lft] s_okb.
Definition s_uri := Eval cbv beta iota delta [sub s_okb] in
  sub [Rgt; Rgt; Rgt; Rgt; Rgt; Rgt; Lft] s_okb.
Definition s_schema := Eval cbv beta iota delta [sub s_okb] in
  sub [Rgt; Rgt; Rgt; Rgt; Rgt; Rgt; Rgt; Lft] s_okb.
Definition s_host := Eval cbv beta iota delta [sub s_okb] in
  sub [Rgt; Rgt; Rgt; Rgt; Rgt; Rgt; Rgt; Rgt; Lft] s_okb.
Definition s_next := Eval cbv beta iota delta [sub s_okb] in
  sub [Rgt; Rgt; Rgt; Rgt; Rgt; Rgt; Rgt; Rgt; Rgt] s_okb.

(** A postcondition for a part that leaves the loop by [break] with [B]
    and otherwise goes on with [Q]. *)
Definition BR (Q B : environ -> mpred) : ret_assert :=
  {| RA_normal := Q; RA_break := B; RA_continue := FF; RA_return := fun _ => FF |}.

Section Asserts.
Variable rec : list ev -> mpred.
Variable CONF : val -> globals -> mpred.
Variables (t : Z) (rd_msg rd_act : val) (F : fx) (S0 : xs) (mi : st) (o : pf) (gv : globals)
          (tr : list ev) (hp pp : val).

Definition FR : list mpred :=
  [func_ptr' (recv_spec rec) (f_fp F); CONF (f_sc F) gv] ++ GLOB gv.

Definition LOCS : list localdef :=
  [temp _r (f_r F); temp _c (f_c F); temp _rev (f_rev F);
   lvar _port tushort pp; lvar _host t_str hp; gvars gv].

Definition RUN := Run t rd_msg rd_act F gv S0 mi.

(** What the events [E1] recorded so far leave to do from [S], whose
    parser fields stand for the model state [m]. *)
Definition Cont (S : xs) (m : st) (E1 : list ev) : Prop :=
  forall E2 fin, Run t rd_msg rd_act F gv S m E2 fin -> RUN (E1 ++ E2) fin.

(** The loop invariant ([rc = NGX_AGAIN]). *)
Definition INV : environ -> mpred :=
  EX S : xs, EX E1 : list ev, EX s : list byte, EX p0 : Z, EX x : pv, EX m : st,
  PROPx [line_inv S s p0 x m o; Cont S m E1]
  (LOCALx (temp _rc (vl NGX_AGAIN) :: LOCS)
  (SEPx (rec (tr ++ E1) :: REQ F S :: data_at_ Tsh t_str hp :: data_at_ Tsh tushort pp :: FR))).

(** After the loop. *)
Definition BRK : environ -> mpred :=
  EX E : list ev, EX fin : option xs, EX hv : reptype t_str, EX pw : val,
  PROPx [RUN E fin; fin_ok fin]
  (LOCALx LOCS
  (SEPx (rec (tr ++ E) :: fin_at F fin :: data_at Tsh t_str hv hp :: data_at Tsh tushort pw pp
         :: FR))).

End Asserts.

Ltac open_req :=
  unfold REQ, REQL, conn_at, ev_at, log_at, buf_at, cts_at; simpl fold_right_sepcon.

Ltac req_unf :=
  unfold REQ, REQL, conn_at, ev_at, log_at, buf_at, cts_at, with_q, with_L, with_P, with_ctmo,
    act_set, list_set, srv_set, line_set, schema_set, with_uri, vi;
  simpl fold_right_sepcon; cbn [x_q x_hb x_st x_cap x_ctmo x_hdl x_L x_P q_err q_rdy q_ts q_act
    q_pos q_last q_cts l_list l_srv l_line l_mname l_hplen l_schema l_len l_port p_method p_ver
    p_hp p_cx p_qu p_pl p_em p_state p_us p_ue p_ux p_as p_rs p_re p_me p_ss p_se p_hs p_he
    p_minor p_major].

Ltac req_cancel := req_unf; cancel.

Lemma junk_snoc X p n : junk (X ++ [(p, n)]) = (junk X * memory_block Tsh n p)%logic.
Proof.
  unfold junk. rewrite map_app, fold_right_sepcon_app. simpl. rewrite sepcon_emp. reflexivity.
Qed.

Definition s_hn := Eval cbv beta iota delta [sub s_okb] in
  sub [Rgt; Rgt; Rgt; Rgt; Rgt; Rgt; Rgt; Rgt] s_okb.

(** The buffer ngx_http_validate_host may allocate, as blocks for [junk]. *)
Definition vh_junk (m : option (Z * Z * bool)) (q : val) : list (val * Z) :=
  match m with
  | Some (h, _, up) =>
      if does_alloc 0 up then (if eq_dec q nullval then [] else [(q, Z.max 0 h)]) else []
  | None => []
  end.

Lemma vh_buf_junk m sh q : vh_buf m sh 0 q |-- junk (vh_junk m q).
Proof.
  unfold vh_buf, vh_junk, junk. destruct m as [[[h p] up]|]; [|simpl; auto].
  destruct (does_alloc 0 up); [|simpl; auto].
  destruct (eq_dec q nullval); [simpl; auto|].
  simpl. rewrite sepcon_emp. sep_apply data_at_memory_block. simpl sizeof.
  replace (1 * Z.max 0 h) with (Z.max 0 h) by lia. auto.
Qed.

Lemma junk_app X Y : junk (X ++ Y) = (junk X * junk Y)%logic.
Proof. unfold junk. rewrite map_app, fold_right_sepcon_app. reflexivity. Qed.

Lemma vh_ret_cases m q : vh_ret m 0 q = NGX_OK \/ vh_ret m 0 q = NGX_ERROR \/
                         vh_ret m 0 q = NGX_DECLINED.
Proof.
  unfold vh_ret. destruct m as [[[h p] up]|]; [|auto].
  destruct (does_alloc 0 up); [destruct (eq_dec q nullval)|]; auto.
Qed.

Lemma vh_host_vl m n d q : exists a b, vh_host m n d 0 q = (vl a, b).
Proof.
  unfold vh_host. destruct m as [[[h p] up]|]; [|eauto].
  destruct (does_alloc 0 up); [destruct (eq_dec q nullval)|]; eauto.
Qed.

Lemma cts_weak S i : 0 <= i <= x_cap S -> 0 < x_cap S ->
  cts_at S |-- weak_valid_pointer (offset_val i (x_st S)).
Proof.
  intros. unfold cts_at. sep_apply data_at_memory_block. simpl sizeof.
  replace (1 * Z.max 0 (x_cap S)) with (x_cap S) by lia.
  apply memory_block_weak_valid_pointer; auto.
Qed.

(** [p == NULL] for a pointer into the buffer. *)
Ltac cts_test S i :=
  match goal with |- ?L |-- denote_tc_test_eq _ _ =>
    let W := fresh "W" in
    assert (W : cts_at S |-- weak_valid_pointer (offset_val i (x_st S))) by (apply cts_weak; lia);
    simpl denote_tc_test_eq; apply andp_right; [apply prop_right; reflexivity|];
    match goal with E : x_st S = _ |- _ => rewrite E in W end; simpl offset_val in W;
    repeat (first [apply sepcon_weak_valid_pointer2; exact W | apply sepcon_weak_valid_pointer1])
  end.
