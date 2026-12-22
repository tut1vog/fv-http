(** * IV65: the unique-line, Proxy-Connection and Host handlers on the request memory

    [StateMem] for the three handlers whose VST proofs are in other
    units.  Each unit has its own copy of nginx's structs.  The three
    copies agree (StateCs.same_structs), so a memory predicate of one is the
    predicate of another , and the three contracts
    are about the same [St].

    [host_state] has one more answer than the model: where the
    environment fails (no memory for the lowercase copy, or
    [ngx_http_set_virtual_server] ends the request), the handler returns
    NGX_ERROR on a line that the model accepts.  The contract says so; the
    premise that it does not happen is the environment's (rows N8d3,
    N8f3). *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
Require Import VST.concurrency.ghosts.
From Stdlib Require Import List String.
From NginxFV Require SpecHeadersIn SpecHost SpecProcessHost.
From NginxFV.Conn Require Import LibcGeneral HdrModel HdrDefs ngx_http_header_handlers.
From NginxFV.Uniq Require HdrDefs Verif_unique Verif_proxy ngx_http_header_handlers.
From NginxFV.PHost Require HostDefs Verif_process_host ngx_http_process_host.
From FvNgxE2E Require Import StateMem StateCs.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope logic.


(** ** The value and the NUL after it *)

Definition nul_after (e : elt) : mpred :=
  data_at Tsh (tarray tuchar 1) [Vubyte Byte.zero] (field_address0 (tarray tuchar (Zlength (vb e) + 1)) (SUB Zlength (vb e)) (e_vd e)).

Lemma valm_split e : valm e = vrep (val_vs Tsh (e_p e) (e_vd e) (vb e)) * nul_after e.
Proof.
  unfold valm, vrep, val_vs, nul_after. cbn [v_sh v_p v_d v_b]. rewrite field_at_data_at.
  change (nested_field_type telt (DOT _value)) with tstr. rewrite sepcon_assoc. f_equal.
  pose proof (Zlength_nonneg (vb e)) as L. set (n := Zlength (vb e)) in *.
  rewrite map_app. cbn [map].
  rewrite (split2_data_at_Tarray_app n (n + 1) Tsh tuchar (map Vubyte (vb e)) [Vubyte Byte.zero] (e_vd e))
    by (rewrite ?Zlength_map, ?Zlength_cons, ?Zlength_nil; unfold n; lia).
  replace (n + 1 - n) with 1 by lia. reflexivity.
Qed.

(** ** The first element of a field *)

Definition first_p (es : list elt) : val := match es with [] => nullval | a :: _ => e_p a end.
(** The first element, or one that is not used. *)
Definition dummy : elt := EE nullval nullval nullval nullval ([], []).
Definition first_e (es : list elt) : elt := hd dummy es.

Definition first_mem (es : list elt) : mpred :=
  if eq_dec (first_p es) nullval then emp
  else field_at Tsh telt (DOT _hash) (e_h (first_e es)) (first_p es) * vrep (key_vs Tsh (first_p es) (e_kd (first_e es)) (kb (first_e es))) *
       vrep (val_vs Tsh (first_p es) (e_vd (first_e es)) (vb (first_e es))).
Definition others_of (es : list elt) : mpred :=
  match es with [] => emp | a :: t => nul_after a * cells (nx (e_p a)) (map e_p t) * hashes (hpairs t) * bodies t end.

Lemma fc_nn t p : field_compatible t [] p -> p <> nullval.
Proof. intros [H _] ->. exact H. Qed.

Lemma first_null es : Forall eok es -> (first_p es = nullval <-> es = []).
Proof.
  intros H. destruct es as [|a t]; [split; reflexivity|]. split; [|discriminate]. intros E. inversion H as [|? ? A _]; subst.
  destruct (fc_nn _ _ (proj1 A) E).
Qed.

Lemma field_first r n es : Forall eok es -> field_mem r n es = data_at Tsh (tptr telt) (first_p es) (slot r (slot_at n)) * first_mem es * others_of es.
Proof.
  intros H. unfold first_mem, field_mem. destruct es as [|a t].
  - cbn [first_p map cells others_of hashes hpairs fold_right bodies iter_sepcon]. rewrite if_true by reflexivity. apply pred_ext; cancel.
  - inversion H as [|? ? A _]; subst. cbn [first_p first_e hd]. rewrite if_false by exact (fc_nn _ _ (proj1 A)).
    cbn [map cells others_of]. unfold hashes, hpairs, bodies. cbn [map fold_right iter_sepcon fst snd].
    unfold body at 1, keym. rewrite valm_split. apply pred_ext; cancel.
Qed.

(** ** ngx_http_process_unique_header_line *)

Definition uniq_lits (gv : globals) : mpred := UD.lit gv UH.___stringlit_1 UD.s_dup_fmt.
Definition no_rest (_ : unit) : mpred := emp.

Theorem unique_state : funspec_sub (snd (UD.ngx_http_process_unique_header_line_spec no_rest))
  (snd (state_spec UH._ngx_http_process_unique_header_line S.PUnique (fun _ => True) uniq_lits)).
Proof.
  state_intro r c lg ver h e n f l g' gv' off w m F sl sd pv Hn He Ho Hv Hl Ln Rn Hm Fr Rs.
  pose proof (proj1 (proj2 Hm) n) as Hes. set (a := first_e (m n)). set (q := first_p (m n)).
  Exists (r, e_p e, slot_at n, q, Tsh, c, lg, (Tsh, Tsh), e_kd e, kb e, e_vd e, vb e, (Tsh, Tsh), e_h a, e_kd a, kb a, e_vd a, vb a, tt, l, g', gv')
    (nul_after e * field_at Tsh telt (DOT _hash) (e_h e) (e_p e) * others_of (m n) * other_fields r n m *
     field_at Tsh treq (DOT _headers_in DOT _connection_type) (vi (S.ctype h)) r *
     (field_at Tsh treq (DOT _http_version) (vl ver) r * field_at Tsh treq (DOT _headers_in DOT _server) (vl sl, sd) r *
      field_at Tsh treq (DOT _port) pv r * pool_mem r * flags_rep r F)).
  cbn [fst snd].
  rewrite (key_u Tsh (e_p e)).
  rewrite (val_u Tsh (e_p e)).
  rewrite (key_u Tsh q).
  rewrite (val_u Tsh q).
  rewrite (nx_u (e_p e)), (slot_u r (slot_at n)).
  rewrite (ptr__u (nx (e_p e))).
  rewrite (ptr_u q (slot r (slot_at n))).
  rewrite (ptr_u (e_p e) (slot r (slot_at n))).
  rewrite (ptr_u nullval (nx (e_p e))).
  rewrite (connf_u c r).
  rewrite (logf_u lg c).
  rewrite (hashf_u (e_h a) q).
  assert (Sl : S.slots h f = map e_l (m n)) by exact (proj1 Hm n f Hn).
  apply andp_right; [|apply prop_right; intros rho; apply andp_left2; rewrite !TT_andp].
  - rewrite prop_true_andp.
    2:{ split; [exact Fr|]. split; [apply He|]. split; [exact Rn|]. split; [auto|]. split; [exact Hl|]. do 4 (split; [auto|]). split; [|exact I].
        unfold q. destruct (m n) as [|b t]; [left; reflexivity|right]. inversion Hes as [|? ? A _]; subst. exact (proj1 A). }
    rewrite prop_true_andp by assumption. rewrite prop_true_andp by (split; [assumption|exact I]).
    rewrite (field_first r n _ Hes). unfold first_mem, new_elt, body, keym, rest, uniq_lits, no_rest. rewrite valm_split. fold a q. cancel. apply derives_refl.
  - unfold S.call_unique. rewrite Sl. destruct (EqDec_val q nullval) as [Q|Q].
    + apply (first_null _ Hes) in Q. rewrite Q. cbn [map]. apply (ret_frame _ _ _ emp). intros _. unfold St. Exists (upd m n [e]) F sl sd pv.
      rewrite prop_true_andp by (split; [apply (holds_upd m h n f [e]); [exact Hm|exact Hn|repeat constructor; apply He|reflexivity|apply Hm]|split; assumption]).
      rewrite (refocus r m n _ Ln). unfold field_mem, others_of. cbn [map cells S.push_once S.ctype]. unfold hashes, hpairs, bodies. cbn [map fold_right iter_sepcon fst snd].
      unfold body, keym, rest, uniq_lits, no_rest. rewrite valm_split. cancel.
    + destruct (m n) as [|b t]; [destruct (Q eq_refl)|]. cbn [map]. apply (ret_frame _ _ _ emp). intros _. unfold uniq_lits. cancel.
Qed.

(** ** ngx_http_process_proxy_connection *)

Definition proxy_lits (gv : globals) : mpred := UD.lit gv UH.___stringlit_4 UD.s_px_fmt.

Theorem proxy_state : funspec_sub (snd (UD.ngx_http_process_proxy_connection_spec no_rest))
  (snd (state_spec UH._ngx_http_process_proxy_connection S.PProxyConnection (fun _ => True) proxy_lits)).
Proof.
  do_funspec_sub. destruct w as [[[[[[[[[r c] lg] ver] h] e] [f off]] l] g'] gv']. cbn [fst snd S.call_fun left_over] in *.
  apply derives_extract_prop. intros (Hn & He & _ & Hv & Hl & _).
  assert (Rn : 0 <= off <= Int64.max_unsigned).
  { destruct Hn as (w & _ & _ & _ & ->). unfold off_of. destruct (index f slots31) as [n|] eqn:E; [|rep_lia].
    exact (slot_range n (slot_lt n f (index_nth _ _ _ E))). }
  unfold St at 1. Intros m F sl sd pv.
  match goal with X : Holds m h |- _ => rename X into Hm end.
  match goal with X : field_compatible treq [] r |- _ => rename X into Fr end.
  match goal with X : 0 <= sl <= _ |- _ => rename X into Rs end.
  Exists (r, e_p e, off, ver, Tsh, c, lg, tt, l, g', gv')
    (new_elt e * all_fields r m * field_at Tsh treq (DOT _headers_in DOT _connection_type) (vi (S.ctype h)) r *
     (field_at Tsh treq (DOT _headers_in DOT _server) (vl sl, sd) r * field_at Tsh treq (DOT _port) pv r * pool_mem r * flags_rep r F)).
  rewrite (verf_u (vl ver) r).
  rewrite (connf_u c r).
  rewrite (logf_u lg c).
  apply andp_right; [|apply prop_right; intros rho; apply andp_left2; rewrite !TT_andp].
  - rewrite prop_true_andp by (split; [auto|]; split; [exact Hl|]; split; [exact Hv|]; split; [exact Rn|exact I]).
    rewrite prop_true_andp by assumption. rewrite prop_true_andp by (split; [assumption|exact I]).
    unfold rest, proxy_lits, no_rest. cancel.
  - unfold S.call_proxy_connection. destruct (2000 <=? ver).
    + apply (ret_frame _ _ _ emp). intros _. unfold proxy_lits. cancel.
    + apply (ret_frame _ _ _ emp). intros _. unfold St. Exists m F sl sd pv.
      rewrite prop_true_andp by auto. unfold rest, proxy_lits, no_rest. cancel.
Qed.

(** ** ngx_http_process_host *)

Definition host_lits (gv : globals) : mpred := PD.lit gv PH.___stringlit_1 PD.s_dup_fmt * PD.lit gv PH.___stringlit_2 PD.s_bad_fmt.

(** As [state_spec], with the environment's part: [ok] is false when no
    memory was found for the copy or no virtual server was selected.
    Then the handler returns NGX_ERROR whatever the line is.  The [TT]
    beside the new state is the copy, in the pool. *)
Definition host_state_spec : ident * funspec :=
 DECLARE PH._ngx_http_process_host
  WITH r : val, c : val, lg : val, ver : Z, h : S.hst, e : elt, fo : string * Z, l : list Z, g : gname, gv : globals
  PRE [ tptr treq, tptr telt, tulong ]
    PROP (Row_at S.PHost (fst fo) (snd fo); eok e; Zlength (snd (e_l e)) < Int64.max_unsigned; 0 <= ver <= Int64.max_unsigned; is_pointer_or_null lg)
    PARAMS (r; e_p e; vl (snd fo)) GLOBALS (gv)
    SEP (St r c lg ver h; new_elt e; ghost_var gsh1 l g; host_lits gv)
  POST [ tlong ]
    EX ok : bool,
    PROP () RETURN (vl (if ok then match S.call_host (e_l e) h with Some _ => 0 | None => -1 end else -1))
    SEP (if ok then match S.call_host (e_l e) h with
         | Some h' => St r c lg ver h' * ghost_var gsh1 l g * TT
         | None => TT
         end else TT; host_lits gv).

Lemma next_field v p : field_at Tsh telt (DOT _next) v p = data_at Tsh (tptr telt) v (nx p).
Proof. rewrite field_at_data_at. reflexivity. Qed.

Lemma host_slot r : field_compatible treq [] r -> field_address treq (DOT _headers_in DOT _host) r = slot r (slot_at 0).
Proof.
  intros H. unfold slot. rewrite !field_compatible_field_address by auto with field_compatible.
  rewrite offset_offset_val. reflexivity.
Qed.
Lemma host_field v r : field_compatible treq [] r -> field_at Tsh treq (DOT _headers_in DOT _host) v r = data_at Tsh (tptr telt) v (slot r (slot_at 0)).
Proof. intros H. rewrite field_at_data_at, (host_slot r H). reflexivity. Qed.

(** What a call that checks the name leaves in [server]: a length and a
    pointer. *)
Lemma server_form m n d q : exists z d', PD.vh_host m n d 0 q = (vl z, d') /\ 0 <= z <= Int64.max_unsigned.
Proof.
  assert (A : forall z, exists z', vl z = vl z' /\ 0 <= z' <= Int64.max_unsigned).
  { intros z. exists (Int64.unsigned (Int64.repr z)). split; [rewrite Int64.repr_unsigned; reflexivity|apply Int64.unsigned_range_2]. }
  unfold PD.vh_host. destruct m as [[[a p] u]|].
  - destruct (A n) as (z1 & E1 & R1). destruct (A a) as (z2 & E2 & R2).
    destruct (PD.does_alloc 0 u); [destruct (eq_dec q nullval)|]; [exists z1, nullval|exists z2, q|exists z2, d]; rewrite <- ?E1, <- ?E2; auto.
  - destruct (A n) as (z1 & E1 & R1). exists z1, d. rewrite <- E1. auto.
Qed.

(** The answer, when the environment does its part. *)
Lemma host_answer (y : PD.hargs) (l : S.line) h q rv : NginxFV.SpecProcessHost.ho_env (PD.outcome y q rv) = false ->
  PD.bytes (PD.a_hvb y) = snd l -> (PD.a_q y = nullval <-> S.slots h "host"%string = []) ->
  NginxFV.SpecProcessHost.ho_ok (PD.outcome y q rv) = match S.call_host l h with Some _ => true | None => false end.
Proof.
  intros E B Q. unfold PD.outcome in *. rewrite (NginxFV.SpecProcessHost.process_host_ok _ _ _ _ _ E), B. unfold PD.isnull, S.call_host.
  destruct (eq_dec (PD.a_q y) nullval) as [N|N].
  - rewrite (proj1 Q N). cbn [negb andb]. destruct (NginxFV.SpecHost.host_model (snd l)); reflexivity.
  - destruct (S.slots h "host"%string); [destruct (N (proj2 Q eq_refl))|reflexivity].
Qed.

Theorem host_state : funspec_sub (snd (PD.ngx_http_process_host_spec no_rest)) (snd host_state_spec).
Proof.
  do_funspec_sub. destruct w as [[[[[[[[[r c] lg] ver] h] e] [f off]] l] g'] gv']. cbn [fst snd] in *.
  apply derives_extract_prop. intros (Hn & He & Ho & Hv & Hl & _). apply row_host in Hn. subst f.
  assert (Hn : nth_error slots31 0 = Some "host"%string) by reflexivity. pose proof (slot_lt _ _ Hn) as Ln.
  unfold St at 1. Intros m F sl sd pv.
  match goal with X : Holds m h |- _ => rename X into Hm end.
  match goal with X : field_compatible treq [] r |- _ => rename X into Fr end.
  match goal with X : 0 <= sl <= _ |- _ => rename X into Rs end.
  rewrite (focus r m 0 Ln).
  pose proof (proj1 (proj2 Hm) 0%nat) as Hes. set (a := first_e (m 0%nat)). set (q := first_p (m 0%nat)).
  assert (Sl : S.slots h "host"%string = map e_l (m 0%nat)) by exact (proj1 Hm 0%nat _ Hn).
  unfold rest, pool_mem. Intros pl.
  set (y := PD.HA r (e_p e) Tsh c lg pl Tsh (e_kd e) (kb e) Tsh (e_vd e) (vb e) q Tsh (e_h a) (e_kd a) (kb a) Tsh (e_vd a) (vb a) sl sd pv).
  Exists (y, off, Vundef, tt, l, g', gv')
    (nul_after e * field_at Tsh telt (DOT _hash) (e_h e) (e_p e) * others_of (m 0%nat) * other_fields r 0 m *
     field_at Tsh treq (DOT _headers_in DOT _connection_type) (vi (S.ctype h)) r *
     (field_at Tsh treq (DOT _http_version) (vl ver) r * flags_rep r F)).
  assert (HM : forall hf nv sv pv', PD.host_mem y hf nv sv pv' =
    host_mem_c r (e_p e) c lg pl (e_kd e) (kb e) (e_vd e) (vb e) q (e_h a) (e_kd a) (kb a) (e_vd a) (vb a) hf nv sv pv') by (intros; apply host_mem_p).
  assert (B : PD.bytes (PD.a_hvb y) = snd (e_l e)) by exact (vb_ub e He).
  assert (Lv : Zlength (vb e) = Zlength (snd (e_l e))) by (unfold vb; apply Zlength_map).
  assert (Q : PD.a_q y = nullval <-> S.slots h "host"%string = []).
  { change (PD.a_q y) with q. rewrite Sl. unfold q. rewrite (first_null _ Hes). destruct (m 0%nat); cbn [map]; split; (reflexivity || discriminate). }
  apply andp_right; [|apply prop_right; intros rho; apply andp_left2].
  - rewrite HM.
    rewrite prop_true_andp.
    2:{ split; [|exact I]. unfold PD.hargs_ok, y. cbn [PD.a_r PD.a_h PD.a_shc PD.a_shk PD.a_shv PD.a_shq PD.a_shqv PD.a_lg PD.a_pool PD.a_q PD.a_hvb PD.a_sl].
        split; [exact Fr|]. split; [apply He|]. do 5 (split; [auto|]). split; [exact Hl|]. split; [assumption|]. split; [|split; [lia|exact Rs]].
        unfold q. destruct (m 0%nat) as [|b t]; [left; reflexivity|right]. inversion Hes as [|? ? A _]; subst. exact (proj1 A). }
    rewrite prop_true_andp by assumption. rewrite prop_true_andp by (split; [assumption|exact I]).
    rewrite (field_first r 0 _ Hes). unfold host_mem_c, first_mem, new_elt, body, keym, host_lits, no_rest. rewrite valm_split, next_field, (host_field _ r Fr). fold a q.
    cbn [PD.a_q PD.a_sl PD.a_sd PD.a_pv y]. cancel. all: apply derives_refl.
  - assert (Fin : S.slots h "host"%string = [] -> forall sl' sd' pv' X, 0 <= sl' <= Int64.max_unsigned ->
      nul_after e * field_at Tsh telt (DOT _hash) (e_h e) (e_p e) * others_of (m 0%nat) * other_fields r 0 m *
      field_at Tsh treq (DOT _headers_in DOT _connection_type) (vi (S.ctype h)) r *
      (field_at Tsh treq (DOT _http_version) (vl ver) r * flags_rep r F) *
      (PD.host_mem y (e_p e) nullval (vl sl', sd') pv' * X) |--
      St r c lg ver (S.push_once h "host"%string (e_l e)) * TT).
    { intros E sl' sd' pv' X R'. rewrite HM. rewrite Sl in E. apply map_eq_nil in E.
      assert (Q0 : q = nullval) by (unfold q; rewrite E; reflexivity). rewrite Q0, E.
      unfold St. Exists (upd m 0 [e]) F sl' sd' pv'.
      rewrite prop_true_andp by (split; [apply (holds_upd m h 0 "host"%string [e]); [exact Hm|exact Hn|repeat constructor; apply He|reflexivity|apply Hm]|split; assumption]).
      rewrite (refocus r m 0 _ Ln). unfold rest, pool_mem. Exists pl. rewrite prop_true_andp by assumption.
      unfold host_mem_c, field_mem, others_of. rewrite if_true by reflexivity. rewrite next_field, (host_field _ r Fr).
      cbn [map cells S.push_once S.ctype]. unfold hashes, hpairs, bodies. cbn [map fold_right iter_sepcon fst snd].
      unfold body, keym. rewrite valm_split. cancel. }
    Intros qp rv x' code. rewrite ?TT_andp. pose proof (host_answer y (e_l e) h qp rv) as A.
    destruct (server_form (NginxFV.SpecHost.host_model (PD.bytes (PD.a_hvb y))) (Zlength (PD.a_hvb y)) (PD.a_hvd y) qp) as (sl2 & sd2 & Es & R2).
    match goal with X : vl _ = eval_id _ _, Y : vl _ <> Vundef |- _ => revert X Y end.
    unfold NginxFV.SpecProcessHost.ho_ret, host_lits.
    set (Lits := PD.lit gv' PH.___stringlit_1 PD.s_dup_fmt * PD.lit gv' PH.___stringlit_2 PD.s_bad_fmt).
    destruct (NginxFV.SpecProcessHost.ho_env (PD.outcome y qp rv)) eqn:Ev.
    + destruct (PD.outcome y qp rv); try discriminate Ev; cbn [NginxFV.SpecProcessHost.ho_ok];
        (intros X Y; Exists false; rewrite ?TT_andp; rewrite prop_true_andp by (split; [split; [exact X|exact Y]|exact I]); unfold Lits; cancel).
    + specialize (A eq_refl B Q). unfold S.call_host in *. pose proof A as Ok. rewrite A. clear A.
      destruct (S.slots h "host"%string) as [|z t] eqn:Ez.
      * specialize (Fin eq_refl). destruct (NginxFV.SpecHost.host_model (snd (e_l e))) eqn:Hmd.
        -- intros X Y. Exists true. rewrite ?TT_andp. rewrite prop_true_andp by (split; [split; [exact X|exact Y]|exact I]). destruct (PD.outcome y qp rv); try discriminate Ok; cbn [PD.host_post].
           ++ rewrite Es. change (PD.a_h y) with (e_p e).
              set (P2 := PD.vh_port _ _ _ _). set (B2 := PD.vh_buf _ _ _ _).
              eapply derives_trans; [|eapply derives_trans; [apply sepcon_derives; [exact (Fin sl2 sd2 P2 emp R2)|exact (derives_refl (ghost_var gsh1 l g' * (B2 * no_rest x') * Lits))]|]].
              { unfold Lits. cancel. }
              unfold Lits. cancel.
           ++ set (B2 := PD.vh_buf _ _ _ _). change (PD.a_h y) with (e_p e). change (PD.a_sl y) with sl. change (PD.a_sd y) with sd. change (PD.a_pv y) with pv.
              eapply derives_trans; [|eapply derives_trans; [apply sepcon_derives; [exact (Fin sl sd pv emp Rs)|exact (derives_refl (ghost_var gsh1 l g' * (B2 * no_rest tt) * Lits))]|]].
              { unfold Lits. cancel. }
              unfold Lits. cancel.
        -- intros X Y. Exists true. rewrite ?TT_andp. rewrite prop_true_andp by (split; [split; [exact X|exact Y]|exact I]). unfold Lits. cancel.
      * intros X Y. Exists true. rewrite ?TT_andp. rewrite prop_true_andp by (split; [split; [exact X|exact Y]|exact I]). unfold Lits. cancel.
Qed.

(** ** The verified functions meet these contracts *)

Theorem unique_state_body : semax_body UD.Vprog (UD.Gprog no_rest) UH.f_ngx_http_process_unique_header_line
  (state_spec UH._ngx_http_process_unique_header_line S.PUnique (fun _ => True) uniq_lits).
Proof. eapply semax_body_funspec_sub; [apply NginxFV.Uniq.Verif_unique.body_ngx_http_process_unique_header_line|exact unique_state|]. apply compute_list_norepet_e; reflexivity. Qed.
Theorem proxy_state_body : semax_body UD.Vprog (UD.Gprog no_rest) UH.f_ngx_http_process_proxy_connection
  (state_spec UH._ngx_http_process_proxy_connection S.PProxyConnection (fun _ => True) proxy_lits).
Proof. eapply semax_body_funspec_sub; [apply NginxFV.Uniq.Verif_proxy.body_ngx_http_process_proxy_connection|exact proxy_state|]. apply compute_list_norepet_e; reflexivity. Qed.
Theorem host_state_body : semax_body PD.Vprog (PD.Gprog no_rest) PH.f_ngx_http_process_host host_state_spec.
Proof. eapply semax_body_funspec_sub; [apply NginxFV.PHost.Verif_process_host.body_ngx_http_process_host|exact host_state|]. apply compute_list_norepet_e; reflexivity. Qed.
