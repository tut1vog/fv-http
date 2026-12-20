(** * CL07b: the read_request_header call edge of the header path, linked

    ngx_http_process_request_headers's proof (this unit) assumes
    [PrhDefs.ngx_http_read_request_header_spec P]: the contract of
    ngx_http_read_request_header restated over this unit's request
    ([req_mem]), connection ([conn_rep]), frame ([frame_rep]) and record
    ([ghost_var gsh1 l g], with the write capability [RW P g]).  The body
    is verified in its own unit ([Verif_read_header.body_ngx_http_read_request_header])
    against its own contract, for every [rec] over its own events.
    Linking (as CL07a, [LinkReadHeader] of the request-line unit):

    - [Pc]: the contract parameters for this edge: [RW] the other half of
      the record (as the logger's adapter has it), [RF] a [recv] handler
      that meets the ideal of [ngx_recv_pt] with no record of its own
      ([RFc]: the callee's [recv_spec] at the empty record; with any record
      that it does not touch it follows by the frame rule, [recv_link]),
      [RX] what the callee reads besides ([RXr]: the read event's [ready]
      and [timer_set], the log, the format string and every configured
      server's [client_header_timeout]) and any rest [XA]; [RR], [RT],
      [RL], [RS] stay arbitrary;
    - [R w]: the callee's [rec] for one call of the caller ([w]): the
      facts recv's contract gives of each call ([wf_ev]), and the part of
      the request that the callee's [req_at] does not own ([REST]) until
      finalize or close takes the request; then the connection's other
      fields, the read event's flags and the log ([TERM]), which
      finalize and close give back (the connection's memory stays,
      cycle->connections, as this unit's own finalize and close contracts
      say);
    - [RdRes.rd_res]: the callee's five postconditions are [read_ok] and
      the trace ends in finalize or close exactly on NGX_ERROR;
    - the record: the callee's events are not this caller's; the call is
      one [EvRead n nb], written with both halves of the record
      ([ghost_upd], the [|==>] of the caller's contract);
    - [Gl]: the callee's callee contracts, each the intersection over the
      caller's calls ([general_intersection]); [semax_body_witnesswise]
      (LinkGen) takes the body proof at [R w] for each call to the
      caller's contract under [Gl];
    - [body_read_as_header_caller] (L1) and [body_read_header_shared_env]
      (L2, in the shim's whole composite environment [ShimEnv]).

    Left (L3): [Gl] (in particular finalize and close giving back the
    connection, the event flags and the log, [TERM]) and this unit's
    other callee contracts stay assumptions; [RFc] for the connection's
    recv handler and [RXr] must be established when the connection is set
    up. *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs LinkGen RdRes.
From NginxFV Require SpecReadHeader Verif_read_header ShimEnv ngx_http_read_request_header Verif_prh.
Module V := SpecReadHeader.
Module RC := ngx_http_read_request_header.
Local Open Scope logic.
Notation gsh2 := VST.veric.slice.gsh2.

#[local] Instance CCE : change_composite_env V.CompSpecs PrhCross.CompSpecs.
Proof. make_cs_preserve V.CompSpecs PrhCross.CompSpecs. Defined.

Ltac to_caller :=
  repeat match goal with
  | |- context [@field_at V.CompSpecs ?sh ?t ?gfs ?v ?p] =>
      erewrite (@field_at_change_composite V.CompSpecs PrhCross.CompSpecs CCE sh t gfs v);
        [| apply JMeq_refl | reflexivity]
  | |- context [@data_at V.CompSpecs ?sh ?t ?v ?p] =>
      erewrite (@data_at_change_composite V.CompSpecs PrhCross.CompSpecs CCE sh t v);
        [| apply JMeq_refl | reflexivity]
  end.

Lemma func_ptr'_dup f v : func_ptr' f v |-- func_ptr' f v * func_ptr' f v.
Proof.
  unfold func_ptr'. rewrite corable_andp_sepcon1 by apply corable_func_ptr.
  rewrite emp_sepcon. apply andp_right; [apply andp_left1; auto | auto].
Qed.

Lemma func_ptr'_drop f v : func_ptr' f v |-- emp.
Proof. unfold func_ptr'. apply andp_left2. auto. Qed.

(** ** The parameters for this edge *)

(** The other half of the record. *)
Definition RWc (g : gname) : mpred := EX l : list ev, ghost_var gsh2 l g.

Lemma ghost_upd (l l' : list ev) (g : gname) :
  ghost_var gsh1 l g * RWc g |-- |==> (ghost_var gsh1 l' g * RWc g).
Proof.
  unfold RWc. Intros l2.
  eapply derives_trans; [apply ghost_var_update' with (v := l')|].
  apply bupd_mono. Intros. Exists l'. cancel.
Qed.

(** The connection's recv handler: the ideal of [ngx_recv_pt] with no
    record of its own. *)
Definition RFc (v : val) : mpred := func_ptr' (V.recv_spec (fun _ => emp)) v.

(** The read event's flags and the log, any values the callee admits. *)
Definition evf (G : gl) : mpred :=
  EX rdy : Z, EX ts : Z, !!(V.flag rdy /\ V.flag ts) && V.ev_at Tsh (g_rev G) rdy ts.
Definition logf (G : gl) : mpred :=
  EX lvl : Z, EX act : val, !!(0 <= lvl <= Int64.max_unsigned) && V.log_at Tsh (g_lg G) lvl act.

(** A configured server's [client_header_timeout]. *)
Definition tmo1 (G : gl) (C : cf) : mpred :=
  EX t : Z, !!(0 <= t <= Int64.max_unsigned) && V.cscf_at (g_sh G) t (c_cscf C).

Definition RXr (G : gl) : mpred :=
  evf G * logf G * @cstring V.CompSpecs (g_sh G) V.msg_closed (g_gv G RC._ngx_rrh_fmt_closed) *
  iter_sepcon (tmo1 G) (g_cfs G).

Lemma iter_rem {A} (f : cf -> A) (h : A -> mpred) C Cs :
  In C Cs -> iter_sepcon (fun D => h (f D)) Cs = h (f C) * iter_sepcon (fun D => h (f D)) (rem_cf C Cs).
Proof.
  induction Cs as [|D Ds IH]; intros Hin; [destruct Hin|].
  simpl. destruct (cf_eq_dec D C) as [<- | Hne]; [reflexivity|].
  destruct Hin as [-> | Hin]; [contradiction|]. simpl. rewrite (IH Hin).
  apply pred_ext; cancel.
Qed.

Lemma tmo_split G C :
  In C (g_cfs G) -> iter_sepcon (tmo1 G) (g_cfs G) = tmo1 G C * iter_sepcon (tmo1 G) (rem_cf C (g_cfs G)).
Proof. intros H. exact (iter_rem (fun D => D) (tmo1 G) C (g_cfs G) H). Qed.

Section Link.
Variables (RR0 : gl -> val -> Z -> mpred) (RT0 RL0 RS0 : mpred) (XA : gl -> mpred).

Definition Pc : rp := RP RR0 RT0 RL0 RS0 RWc (fun G => RXr G * XA G) RFc.

(** ** The caller's resources apart *)

(** [*r] without [srv_conf], [header_in] and [connection], which the
    callee's [req_at] holds. *)
Definition req_fields_x (G : gl) (S : rs) : mpred :=
  let m := s_m S in let p := s_pf S in let r := g_r G in
  pfx_fields Tsh nullval (p_inv p) (vl (pst_code (st m))) (vl (hsh m)) (vl (idx m))
    (map vb (lc m)) (p_hns p) (p_hne p) (p_hvs p) (p_hve p) r *
  field_at Tsh treq (DOT _main_conf) (g_mc G) r *
  field_at Tsh treq (DOT _pool) (g_pool G) r *
  field_at Tsh treq (DOT _headers_in DOT _headers) (s_lv S) r *
  field_at Tsh treq (DOT _headers_in DOT _count) (vl (s_cnt S)) r *
  field_at Tsh treq (DOT _request_length) (vl (s_rl S)) r *
  field_at Tsh treq (DOT _http_state) (s_hst S) r *
  field_at Tsh treq (DOT _lingering_close) (s_ling S) r.

Definition hin_rep_x (G : gl) (H : hs) : mpred :=
  let r := g_r G in
  iter_sepcon (fun i => data_at Tsh (tptr telt) (Znth i (h_sl H)) (hslot r i)) (upto 31) *
  field_at Tsh treq (DOT _headers_in DOT _server) (vl (h_sn H), h_sd H) r *
  field_at Tsh treq (DOT _headers_in DOT _connection_type) (h_ct H) r *
  field_at Tsh treq (DOT _headers_in DOT _msie) (Vint (Znth 0 (h_fl H))) r *
  field_at Tsh treq (DOT _headers_in DOT _msie6) (Vint (Znth 1 (h_fl H))) r *
  field_at Tsh treq (DOT _headers_in DOT _opera) (Vint (Znth 2 (h_fl H))) r *
  field_at Tsh treq (DOT _headers_in DOT _gecko) (Vint (Znth 3 (h_fl H))) r *
  field_at Tsh treq (DOT _headers_in DOT _chrome) (Vint (Znth 4 (h_fl H))) r *
  field_at Tsh treq (DOT _headers_in DOT _safari) (Vint (Znth 5 (h_fl H))) r *
  field_at Tsh treq (DOT _headers_in DOT _konqueror) (Vint (Znth 6 (h_fl H))) r *
  field_at Tsh treq (DOT _http_version) (vl (h_hv H)) r *
  field_at Tsh treq (DOT _port) (h_port H) r *
  iter_sepcon (fun '(p, bs) => data_at Tsh (tarray tuchar (Zlength bs)) bs p) (h_px H).

(** What of the caller's request the callee's [req_at] does not own. *)
Definition REST (G : gl) (S : rs) (k : Z) : mpred :=
  req_fields_x G S * iter_sepcon el_rep (s_els S) * hin_rep_x G (s_h S) * ob_rep (s_ob S) *
  RR0 G (b_ptr (s_buf S)) k.

Lemma req_split G S k :
  req_mem Pc G S k =
  REST G S k *
  field_at Tsh treq (DOT _srv_conf) (c_sc (s_cf S)) (g_r G) *
  field_at Tsh treq (DOT _header_in) (b_ptr (s_buf S)) (g_r G) *
  field_at Tsh treq (DOT _connection) (g_c G) (g_r G) *
  buf_rep (s_buf S).
Proof.
  unfold req_mem, REST, req_fields, req_fields_x, hin_rep, hin_rep_x, Pc. cbn [RR].
  apply pred_ext; cancel.
Qed.

Lemma conn_split G rd rv pl er :
  data_at Tsh tconn (conn_val G rd rv pl er) (g_c G) =
  field_at Tsh tconn (DOT _data) (g_r G) (g_c G) *
  field_at Tsh tconn (DOT _read) rd (g_c G) *
  field_at Tsh tconn (DOT _recv) rv (g_c G) *
  field_at Tsh tconn (DOT _log) (g_lg G) (g_c G) *
  field_at Tsh tconn (DOT _pool) pl (g_c G) *
  field_at Tsh tconn (DOT _timedout) (g_ct G) (g_c G) *
  field_at Tsh tconn (DOT _error) er (g_c G).
Proof.
  unfold conn_val. unfold_data_at (data_at _ tconn _ _). apply pred_ext; cancel.
Qed.

(** [frame_rep] without the module index and [RX]. *)
Definition frame_x (G : gl) : mpred :=
  data_at (g_sh G) (tarray (tptr tvoid) (Zlength (g_mconfs G))) (g_mconfs G) (g_mc G) *
  RT0 * RL0 * RS0 * hh_rep Pc G *
  PH.dat (g_sh G) (tarray tuchar 256) (map vb lowcase_table)
    (g_gv G ngx_http_parse_header_line._lowcase) *
  PH.dat Ers (tarray tschar 5) (map Vbyte PH.http_lit)
    (g_gv G ngx_http_parse_header_line.___stringlit_1) *
  fmts_rep (g_gv G) * valid_pointer nullval.

Lemma frame_split G :
  frame_rep Pc G =
  data_at (g_sh G) tmod (vl (g_ci G)) (g_gv G _ngx_http_core_module) * RXr G * XA G * frame_x G.
Proof. unfold frame_rep, frame_x, Pc. cbn [RT RL RS RX]. apply pred_ext; cancel. Qed.

(** After finalize or close: the connection's other fields, the read
    event's flags and the log. *)
Definition TERM (G : gl) : mpred :=
  (EX rd : val, EX rv : val, EX er : val,
   field_at Tsh tconn (DOT _read) rd (g_c G) * field_at Tsh tconn (DOT _recv) rv (g_c G) *
   field_at Tsh tconn (DOT _log) (g_lg G) (g_c G) * field_at Tsh tconn (DOT _error) er (g_c G)) *
  evf G * logf G.

(** ** The callee's record for one call of the caller *)

Definition W : Type := (gl * rs * Z * list ev * gname)%type.

Definition R (w : W) (tr : list V.ev) : mpred :=
  match w with (G, Sx, k, _, _) =>
    !!(Forall wf_ev tr) && (if existsb term_ev tr then TERM G else REST G Sx k) end.

Lemma R_nil w : R w [] = match w with (G, Sx, k, _, _) => REST G Sx k end.
Proof.
  destruct w as [[[[G Sx] k] l] g]. unfold R. simpl.
  rewrite prop_true_andp by constructor. reflexivity.
Qed.

(** The caller's recv handler meets the callee's [recv_spec] at [R w]:
    recv is not finalize or close, so [R w] does not change but for the
    facts its contract gives ([wf_ev]). *)
Lemma recv_link w :
  funspec_sub (V.recv_spec (fun _ => emp)) (V.recv_spec (R w)).
Proof.
  apply NDsubsume_subsume. { split; reflexivity. }
  split; [split; reflexivity|].
  intros (((((((((((((sh, c), rev), fp), lg), err), rdy), ts), lvl), act), buf), size), cts), tr) [g args].
  simpl. normalize. unfold_for_go_lower. simpl. normalize.
  Exists (sh, c, rev, fp, lg, err, rdy, ts, lvl, act, buf, Zlength cts, cts, @nil V.ev)
         (R w tr).
  simpl. unfold_for_go_lower. simpl. normalize.
  apply andp_right.
  2:{ cancel. }
  apply prop_right. split; [|split; [split; [assumption|]; repeat split; auto | reflexivity]].
  intros rho'. Intros n out rdy' ts'. Exists n out rdy' ts'.
  destruct w as [[[[G Sx] k] l] g0]. unfold R.
  rewrite existsb_app. simpl existsb. rewrite Bool.orb_false_r.
  entailer!.
  apply Forall_app. split; [assumption|]. constructor; [|constructor].
  simpl. split; [|split; [|split]]; auto.
  destruct H4 as [E|[E|[E|E]]]; subst; unfold V.NGX_AGAIN, V.NGX_ERROR; lia.
Qed.

(** ** The link *)

Definition GI (s : (list V.ev -> mpred) -> ident * funspec)
  (H1 : forall w, typesig_of_funspec (snd (s (R w))) = typesig_of_funspec (snd (s (fun _ => emp))))
  (H2 : forall w, callingconvention_of_funspec (snd (s (R w))) =
                  callingconvention_of_funspec (snd (s (fun _ => emp)))) : ident * funspec :=
  (fst (s (fun _ => emp)), general_intersection (fun w => snd (s (R w))) H1 H2).

Definition Gl : funspecs :=
  [GI V.add_timer_spec (fun _ => eq_refl) (fun _ => eq_refl);
   GI V.handle_read_spec (fun _ => eq_refl) (fun _ => eq_refl);
   GI V.finalize_spec (fun _ => eq_refl) (fun _ => eq_refl);
   GI V.close_spec (fun _ => eq_refl) (fun _ => eq_refl);
   GI V.log_spec (fun _ => eq_refl) (fun _ => eq_refl);
   GI V.ngx_http_read_request_header_spec (fun _ => eq_refl) (fun _ => eq_refl)].

Lemma Gl_sub w : tycontext_subVG V.Vprog (V.Gprog (R w)) V.Vprog Gl.
Proof.
  apply subVG_pw; [reflexivity|]. unfold V.Gprog, Gl.
  repeat (apply Forall2_cons;
    [unfold GI; cbn [snd]; apply funspec_sub_iff;
     match goal with |- seplog.funspec_sub (general_intersection ?phi ?H1 ?H2) _ =>
       exact (generalintersection_sub phi H1 H2 _ eq_refl w) end|]).
  apply Forall2_nil.
Qed.

(** The callee's state at the call. *)
Definition fx_of (G : gl) (S : rs) (fp : val) (lvl : Z) : V.fx :=
  V.FX (g_r G) (g_c G) (g_rev G) (g_lg G) (b_ptr (s_buf S)) (b_base (s_buf S)) (b_cap (s_buf S))
       fp (c_sc (s_cf S)) lvl.
Definition q_of (S : rs) (e rdy ts : Z) (act : val) : V.rq :=
  V.RQ e rdy ts act (b_pos (s_buf S)) (b_last (s_buf S)) (map Vubyte (b_bs (s_buf S)) ++ b_tl (s_buf S)).

(** The buffer after the call: the bytes [nb] appended, the rest of
    [[start, end)] as the callee left it. *)
Definition buf_after (B : bf) (nb : list byte) (cts' : list val) : bf :=
  BF (b_ptr B) (b_base B) (b_cap B) (b_bs B ++ nb)
     (sublist (Zlength (b_bs B ++ nb)) (b_cap B) cts') (b_pos B).

Lemma alive_buf G S fp lvl e rdy ts act res q' :
  Zlength (b_tl (s_buf S)) = b_cap (s_buf S) - b_last (s_buf S) ->
  0 <= b_pos (s_buf S) <= b_last (s_buf S) -> b_last (s_buf S) <= b_cap (s_buf S) ->
  rd_alive (fx_of G S fp lvl) (q_of S e rdy ts act) res q' ->
  exists nb,
    read_ok S res nb (set_buf (buf_after (s_buf S) nb (V.q_cts q')) S) /\
    V.q_last q' = Zlength (b_bs (s_buf S) ++ nb) /\
    map Vubyte (b_bs (s_buf S) ++ nb) ++ sublist (Zlength (b_bs (s_buf S) ++ nb)) (b_cap (s_buf S)) (V.q_cts q') =
      V.q_cts q'.
Proof.
  intros Htl Hp Hl [Eerr Frdy Fts Epos Hlen Hpre Hcase].
  unfold q_of, fx_of in *. cbn [V.q_err V.q_rdy V.q_ts V.q_act V.q_pos V.q_last V.q_cts V.f_cap] in *.
  set (B := s_buf S) in *.
  assert (Hbs : Zlength (map Vubyte (b_bs B)) = b_last B) by (rewrite Zlength_map; reflexivity).
  assert (Hpre0 : sublist 0 (b_last B) (map Vubyte (b_bs B) ++ b_tl B) = map Vubyte (b_bs B)).
  { rewrite sublist_app1 by (rewrite ?Hbs; lia). apply sublist_same; [lia | rewrite Hbs; reflexivity]. }
  rewrite Hpre0 in Hpre.
  assert (Hsplit : forall n, 0 <= n -> b_last B + n <= b_cap B ->
            forall nb, Zlength nb = n ->
            sublist (b_last B) (b_last B + n) (V.q_cts q') = map Vubyte nb ->
            map Vubyte (b_bs B ++ nb) ++ sublist (b_last B + n) (b_cap B) (V.q_cts q') = V.q_cts q').
  { intros n Hn Hc nb Hnb Hs.
    assert (E : V.q_cts q' = sublist 0 (b_last B) (V.q_cts q') ++
                  sublist (b_last B) (b_last B + n) (V.q_cts q') ++ sublist (b_last B + n) (b_cap B) (V.q_cts q')).
    { rewrite sublist_rejoin by lia. rewrite sublist_rejoin by lia. rewrite sublist_same by lia. reflexivity. }
    rewrite map_app, <- app_assoc. rewrite <- Hpre, <- Hs. symmetry; exact E. }
  unfold b_last in *.
  destruct Hcase as [(Hlt & Er & Eq') | [(Heq & Er & El) | (Heq & Hr & El & bs & Hb)]].
  - (* bytes pending: nothing changed *)
    exists []. subst q'. cbn [V.q_last V.q_cts].
    rewrite app_nil_r.
    assert (Etl : sublist (Zlength (b_bs B)) (b_cap B) (map Vubyte (b_bs B) ++ b_tl B) = b_tl B).
    { rewrite sublist_app2 by (rewrite Zlength_map; lia). rewrite Zlength_map, Z.sub_diag.
      replace (b_cap B - Zlength (b_bs B)) with (Zlength (b_tl B)) by lia. apply sublist_same; lia. }
    assert (EB : buf_after B [] (map Vubyte (b_bs B) ++ b_tl B) = B).
    { unfold buf_after. rewrite app_nil_r, Etl. destruct B; reflexivity. }
    split; [|split; [reflexivity | rewrite Etl; reflexivity]].
    rewrite EB. replace (set_buf B S) with S by (destruct S; reflexivity).
    unfold read_ok. fold B. unfold b_last. rewrite (proj2 (Z.ltb_lt _ _) Hlt).
    repeat split; auto; try lia.
  - (* NGX_AGAIN *)
    exists []. rewrite app_nil_r. split; [|split; [lia|]].
    + unfold read_ok, buf_after, set_buf. fold B. cbn [s_buf b_ptr b_base b_cap b_bs b_tl b_pos s_m s_pf s_rl s_cnt s_ling s_hst s_lv s_cf s_els].
      unfold b_last. cbn [b_bs].
      rewrite (proj2 (Z.ltb_ge _ _)) by lia.
      rewrite !app_nil_r.
      pose proof (Zlength_nonneg (b_bs B)).
      repeat split; auto;
        try (rewrite Zlength_sublist by lia; lia);
        try (left; split; [|split]; auto; unfold NGX_AGAIN, V.NGX_AGAIN in *; lia).
    + specialize (Hsplit 0 ltac:(lia) ltac:(lia) [] eq_refl).
      rewrite app_nil_r, Z.add_0_r, sublist_nil in Hsplit.
      exact (Hsplit eq_refl).
  - (* res bytes read *)
    assert (Hbl : Zlength bs = res).
    { assert (Zlength (sublist (Zlength (b_bs B)) (Zlength (b_bs B) + res) (V.q_cts q')) = res)
        by (rewrite Zlength_sublist; lia).
      rewrite Hb, Zlength_map in H. exact H. }
    exists bs. rewrite Zlength_app, Hbl.
    split; [|split; [lia | exact (Hsplit res ltac:(lia) ltac:(lia) bs Hbl Hb)]].
    unfold read_ok, buf_after, set_buf. fold B. cbn [s_buf b_ptr b_base b_cap b_bs b_tl b_pos s_m s_pf s_rl s_cnt s_ling s_hst s_lv s_cf s_els].
    unfold b_last. cbn [b_bs].
    rewrite (proj2 (Z.ltb_ge _ _)) by lia.
    rewrite Zlength_app, Hbl.
    pose proof (Zlength_nonneg (b_bs B)).
    repeat split; auto;
      try (rewrite Zlength_sublist by lia; lia);
      try (right; right; repeat split; auto; lia).
Qed.

Lemma evf_fold G rdy ts : V.flag rdy -> V.flag ts -> V.ev_at Tsh (g_rev G) rdy ts |-- evf G.
Proof. intros. unfold evf. Exists rdy ts. entailer!. Qed.

Lemma logf_fold G lvl act : 0 <= lvl <= Int64.max_unsigned -> V.log_at Tsh (g_lg G) lvl act |-- logf G.
Proof. intros. unfold logf. Exists lvl act. entailer!. Qed.

Lemma tmo_fold G C t : 0 <= t <= Int64.max_unsigned -> V.cscf_at (g_sh G) t (c_cscf C) |-- tmo1 G C.
Proof. intros. unfold tmo1. Exists t. entailer!. Qed.

Lemma conn_join G rd rv pl er :
  field_at Tsh tconn (DOT _data) (g_r G) (g_c G) *
  field_at Tsh tconn (DOT _read) rd (g_c G) *
  field_at Tsh tconn (DOT _recv) rv (g_c G) *
  field_at Tsh tconn (DOT _log) (g_lg G) (g_c G) *
  field_at Tsh tconn (DOT _pool) pl (g_c G) *
  field_at Tsh tconn (DOT _timedout) (g_ct G) (g_c G) *
  field_at Tsh tconn (DOT _error) er (g_c G) |--
  data_at Tsh tconn (conn_val G rd rv pl er) (g_c G).
Proof. rewrite conn_split. auto. Qed.

Lemma conn_fold_c G rd rv pl er :
  conn_ok G rd pl er ->
  data_at Tsh tconn (conn_val G rd rv pl er) (g_c G) * func_ptr' (V.recv_spec (fun _ => emp)) rv |--
  conn_rep Pc G.
Proof. intros H. exact (conn_fold Pc G rd rv pl er H). Qed.

Lemma RXr_open G :
  RXr G |-- EX rdy : Z, EX ts : Z, EX lvl : Z, EX act : val,
    !!(V.flag rdy /\ V.flag ts /\ 0 <= lvl <= Int64.max_unsigned) &&
    (V.ev_at Tsh (g_rev G) rdy ts * V.log_at Tsh (g_lg G) lvl act *
     @cstring V.CompSpecs (g_sh G) V.msg_closed (g_gv G RC._ngx_rrh_fmt_closed) *
     iter_sepcon (tmo1 G) (g_cfs G)).
Proof. unfold RXr, evf, logf. Intros rdy ts lvl act. Exists rdy ts lvl act. entailer!. Qed.

Lemma tmo_open G C :
  In C (g_cfs G) ->
  iter_sepcon (tmo1 G) (g_cfs G) |-- EX t : Z, !!(0 <= t <= Int64.max_unsigned) &&
    (V.cscf_at (g_sh G) t (c_cscf C) * iter_sepcon (tmo1 G) (rem_cf C (g_cfs G))).
Proof. intros H. rewrite (tmo_split G C H). unfold tmo1 at 1. Intros t. Exists t. entailer!. Qed.

Lemma conn_ex c v : data_at Tsh tconn v c |-- EX cv : reptype tconn, data_at Tsh tconn cv c.
Proof. Exists v. auto. Qed.

Lemma conn_open G :
  conn_rep Pc G |-- EX rd : val, EX rv : val, EX pl : val, EX er : val,
    !! conn_ok G rd pl er && (data_at Tsh tconn (conn_val G rd rv pl er) (g_c G) * RFc rv).
Proof. unfold conn_rep, Pc. cbn [RF]. auto. Qed.

(** [c->error] is 0 or 1. *)
Lemma err_flag (er : val) : er = vi 0 \/ er = vi 1 -> exists e, er = Vint (Int.repr e) /\ V.flag e.
Proof. intros [-> | ->]; [exists 0 | exists 1]; split; auto; unfold V.flag; auto. Qed.

(** L1: the body of ngx_http_read_request_header, verified against its own
    contract in its own unit, satisfies the contract this unit assumes
    ([ngx_http_read_request_header_spec Pc]), for any [RR], [RT], [RL],
    [RS] and rest [XA] of [RX], under [Gl]. *)
Theorem body_read_as_header_caller :
  @semax_body V.Vprog Gl V.CompSpecs RC.f_ngx_http_read_request_header
    (ngx_http_read_request_header_spec Pc).
Proof.
  unfold ngx_http_read_request_header_spec.
  match goal with |- semax_body _ _ _ (?i, NDmk_funspec ?sig ?cc ?Wt ?P ?Q) =>
    apply (semax_body_witnesswise V.Vprog Gl _ i sig cc Wt P Q
             (fun w => V.Gprog (R w)) (fun w => snd (V.ngx_http_read_request_header_spec (R w)))) end.
  6:{ compute. repeat constructor; simpl; intuition discriminate. }
  1,2: reflexivity.
  1: intros w; exact (Verif_read_header.body_ngx_http_read_request_header (R w)).
  1: exact Gl_sub.
  intros ((((G, S), k), l), g).
  apply NDsubsume_subsume. { split; reflexivity. }
  split; [split; reflexivity|].
  intros [] [ge args].
  simpl. normalize. unfold_for_go_lower. simpl. normalize.
  rename H0 into Hp, H1 into Hl, H2 into Hc, H3 into Hmx, H4 into Htl, H5 into Hcf, H6 into Hg.
  set (B := s_buf S) in *. set (C := s_cf S) in *.
  pose proof Hcf as (Hci & Hcz & _ & _ & _ & _ & _ & HinC).
  pose proof Hg as (Rsh & _).
  sep_apply (conn_open G). Intros rd rv pl er.
  match goal with Hx : conn_ok _ _ _ _ |- _ => destruct Hx as (Erd & Hpl & Her) end. subst rd.
  destruct (err_flag er Her) as (e & -> & Fe).
  rewrite req_split, conn_split, frame_split. fold B C.
  sep_apply (RXr_open G). Intros rdy ts lvl act.
  match goal with Hx : V.flag rdy /\ V.flag ts |- _ => destruct Hx as (Frdy & Fts) | _ => idtac end.
  match goal with Hx : V.flag rdy |- _ => rename Hx into Frdy end.
  match goal with Hx : V.flag ts |- _ => rename Hx into Fts end.
  match goal with Hx : 0 <= lvl <= _ |- _ => rename Hx into Hlvl end.
  sep_apply (tmo_open G C HinC). Intros t.
  match goal with Hx : 0 <= t <= _ |- _ => rename Hx into Ht end.
  unfold srv_rep at 1, srv1 at 1. fold C.
  Exists (Tsh, g_sh G, fx_of G S rv lvl, q_of S e rdy ts act, g_ci G, c_confs C, c_cscf C, t, g_gv G, @nil V.ev)
    (ghost_var gsh1 l g * RWc g * RFc rv *
     field_at Tsh tconn (DOT _data) (g_r G) (g_c G) *
     field_at Tsh tconn (DOT _pool) pl (g_c G) *
     field_at Tsh tconn (DOT _timedout) (g_ct G) (g_c G) *
     field_at (g_sh G) tcscf (DOT _max_headers) (vl (c_mx C)) (c_cscf C) *
     field_at (g_sh G) tcscf (DOT _ignore_invalid_headers) (vl (c_ig C)) (c_cscf C) *
     field_at (g_sh G) tcscf (DOT _underscores_in_headers) (vl (c_au C)) (c_cscf C) *
     srv_oth G C * frame_x G * XA G * iter_sepcon (tmo1 G) (rem_cf C (g_cfs G))).
  simpl. unfold_for_go_lower. simpl. normalize.
  apply andp_right.
  2:{ unfold RFc.
      sep_apply (func_ptr'_dup (V.recv_spec (fun _ => emp)) rv).
      sep_apply (func_ptr'_mono (v := rv) (recv_link (G, S, k, l, g))).
      unfold V.req_at, V.conn_at, buf_rep, fx_of, q_of.
      cbn [V.f_r V.f_c V.f_rev V.f_lg V.f_hb V.f_st V.f_cap V.f_fp V.f_sc V.f_lvl
           V.q_err V.q_rdy V.q_ts V.q_act V.q_pos V.q_last V.q_cts].
      fold B C. to_caller. cancel. }
  apply prop_right.
  split; [|split; [|split; [reflexivity | split; [split; [assumption | exact I] | constructor]]]].
  2:{ unfold V.pre_buffer, fx_of, q_of.
      cbn [V.f_r V.f_c V.f_rev V.f_lg V.f_hb V.f_st V.f_cap V.f_fp V.f_sc V.f_lvl
           V.q_err V.q_rdy V.q_ts V.q_act V.q_pos V.q_last V.q_cts].
      fold B C.
      assert (Hz : Zlength (map Vubyte (b_bs B) ++ b_tl B) = b_cap B)
        by (rewrite Zlength_app, Zlength_map, Htl; unfold b_last; lia).
      repeat split; auto; try lia; apply writable_share_top. }
  intros rho'.
  Intros res tr' q'.
  match goal with Hx : V.post_pending _ _ _ _ _ |- _ => rename Hx into Ppend end.
  match goal with Hx : V.post_read _ _ _ _ _ |- _ => rename Hx into Pread end.
  match goal with Hx : V.post_again _ _ _ _ _ _ |- _ => rename Hx into Pagain end.
  match goal with Hx : V.post_closed _ _ _ _ _ |- _ => rename Hx into Pclosed end.
  match goal with Hx : V.post_result _ _ |- _ => rename Hx into Pres end.
  Intros.
  match goal with Hx : Forall wf_ev _ |- _ => rename Hx into Wf end.
  destruct (rd_res (fx_of G S rv lvl) (q_of S e rdy ts act) t (g_gv G) res tr' q')
    as [Hterm Halive]; auto.
  { unfold V.pre_buffer, fx_of, q_of; cbn [V.f_cap V.q_pos V.q_last V.q_cts]. fold B.
    split; [lia|]. split; [lia|]. split; [lia|].
    rewrite Zlength_app, Zlength_map, Htl. unfold b_last. lia. }
  rewrite Hterm. change V.NGX_ERROR with NGX_ERROR in *.
  unfold RXr, srv_rep, srv1. fold C.
  rewrite (tmo_split G C HinC).
  sep_apply (tmo_fold G C t Ht).
  destruct (Z.eqb_spec res NGX_ERROR) as [Eres | Eres].
  - (* NGX_ERROR: finalize or close took the request; TERM is back *)
    subst res.
    assert (Hpq : b_pos B = b_last B).
    { destruct (Z_lt_le_dec (b_pos B) (b_last B)) as [Hlt|]; [|lia].
      unfold V.post_pending, q_of in Ppend; cbn [V.q_pos V.q_last] in Ppend. fold B in Ppend.
      destruct (Ppend Hlt) as (E & _). unfold NGX_ERROR in E. lia. }
    Exists NGX_ERROR (@nil byte) S k.
    unfold TERM. Intros rd' rv' er'.
    sep_apply (ghost_upd l (l ++ [EvRead NGX_ERROR []]) g).
    unfold RFc. sep_apply (func_ptr'_drop (V.recv_spec (fun _ => emp)) rv).
    sep_apply (conn_join G rd' rv' pl er').
    sep_apply (conn_ex (g_c G) (conn_val G rd' rv' pl er')).
    rewrite Z.eqb_refl.
    to_caller.
    entailer!.
    unfold read_ok. fold B. rewrite (proj2 (Z.ltb_ge _ _)) by lia.
    repeat split; auto.
  - (* the request is alive *)
    destruct (alive_buf G S rv lvl e rdy ts act res q' Htl (conj Hp Hl) Hc (Halive Eres))
      as (nb & Hrd & Elast & Ects).
    destruct (Halive Eres) as [Eerr Frdy' Fts' Epos Hlen Hpre Hcase].
    Exists res nb (set_buf (buf_after B nb (V.q_cts q')) S) k.
    sep_apply (ghost_upd l (l ++ [EvRead res nb]) g).
    unfold V.req_at, V.conn_at, fx_of.
    cbn [V.f_r V.f_c V.f_rev V.f_lg V.f_hb V.f_st V.f_cap V.f_fp V.f_sc V.f_lvl].
    sep_apply (evf_fold G (V.q_rdy q') (V.q_ts q') Frdy' Fts').
    sep_apply (logf_fold G lvl (V.q_act q') Hlvl).
    rewrite Eerr. to_caller. unfold RFc.
    sep_apply (conn_join G (g_rev G) rv pl (Vint (Int.repr e))).
    sep_apply (conn_fold_c G (g_rev G) rv pl (vi e) ltac:(split; [reflexivity | split; [exact Hpl | exact Her]])).
    rewrite (req_split G (set_buf (buf_after B nb (V.q_cts q')) S) k).
    unfold REST, req_fields_x, hin_rep_x, buf_rep, buf_after, set_buf, b_last.
    cbn [s_buf s_m s_pf s_rl s_cnt s_ling s_hst s_lv s_cf s_els s_h s_ob b_ptr b_base b_cap b_bs b_tl b_pos].
    fold B C.
    fold B in Elast, Ects, Hrd. unfold q_of in Epos. cbn [V.q_pos] in Epos. fold B in Epos.
    rewrite Ects. rewrite <- Elast, Epos.
    rewrite (proj2 (Z.eqb_neq _ _) Eres).
    to_caller.
    entailer!.
    rewrite Elast. exact Hrd.
Qed.

(** L2: one struct definition (UL02).  The callee's composite environment
    and this unit's are different subsets of the shim's, so the common
    environment is the shim's whole one ([ShimEnv], UL09): both are
    contained in it, the callee's body satisfies this unit's contract in
    it, and so does this unit's body ([Verif_prh.body_ngx_http_process_request_headers],
    lifted). *)
Lemma cs_sub_callee : cspecs_sub V.CompSpecs ShimEnv.CompSpecs.
Proof. ShimEnv.shim_sub. Qed.

Corollary body_read_header_shared_env :
  @semax_body V.Vprog Gl ShimEnv.CompSpecs RC.f_ngx_http_read_request_header
    (ngx_http_read_request_header_spec Pc).
Proof.
  apply (@semax_body_cenv_sub V.CompSpecs ShimEnv.CompSpecs cs_sub_callee);
    [| exact body_read_as_header_caller].
  simpl. repeat constructor.
Qed.

Lemma cs_sub_caller : cspecs_sub PrhCross.CompSpecs ShimEnv.CompSpecs.
Proof. ShimEnv.shim_sub. Qed.

Corollary body_process_headers_shared_env :
  @semax_body PrhCross.Vprog (Gprog Pc) ShimEnv.CompSpecs f_ngx_http_process_request_headers
    (ngx_http_process_request_headers_spec Pc).
Proof.
  apply (@semax_body_cenv_sub PrhCross.CompSpecs ShimEnv.CompSpecs cs_sub_caller);
    [| exact (Verif_prh.body_ngx_http_process_request_headers Pc)].
  simpl. repeat constructor.
Qed.

End Link.
