(** * VST proof: ngx_http_process_host (nginx-1.31.10 src/http/ngx_http_request.c:1866) (IV45, IV46) *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts.
From NginxFV Require Import SpecHost SpecProcessHost LogFmt HostDefs ngx_http_process_host.
Local Open Scope Z.
Local Open Scope logic.

Lemma hash_valid sh v p : readable_share sh -> field_at sh telt (DOT _hash) v p |-- valid_pointer p.
Proof. intro. apply field_at_valid_ptr0; [apply readable_nonidentity; auto | simpl; lia | reflexivity]. Qed.

Lemma val_vs_field sh p vd (vb : list byte) :
  data_at sh tstr (vl (Zlength vb), vd) (field_address telt (DOT _value) p) = field_at sh telt (DOT _value) (vl (Zlength vb), vd) p.
Proof. rewrite field_at_data_at. reflexivity. Qed.

Ltac fold_mem := unfold host_mem; rewrite (if_true (a_q _ = nullval)) by auto;
  unfold vrep, val_vs, key_vs; cbn [v_sh v_p v_d v_b]; rewrite val_vs_field; cancel.

(** The accepted name: where it is, and the port. *)
Definition name_ptr (up : bool) (q d : val) : val := if up then q else d.

Lemma vh_accepted hn p up n d q : (up = true -> q <> nullval) ->
  vh_ret (Some (hn, p, up)) 0 q = 0 /\
  vh_host (Some (hn, p, up)) n d 0 q = (vl hn, name_ptr up q d) /\
  (forall pv, vh_port (Some (hn, p, up)) 0 q pv = vi p).
Proof.
  intros H. unfold vh_ret, vh_host, vh_port, does_alloc, name_ptr. destruct up; cbn [negb orb Z.eqb].
  - rewrite !(if_false (q = nullval)) by auto. split; [reflexivity|]. split; [reflexivity|]. intros. rewrite if_false by auto. reflexivity.
  - auto.
Qed.

Lemma vh_buf_ptr hn p (vb : list byte) q : q <> nullval ->
  vh_buf (Some (hn, p, true)) vb 0 q |-- !! isptr q.
Proof. intros H. unfold vh_buf, does_alloc. cbn [negb orb Z.eqb]. rewrite if_false by auto. entailer!. Qed.

Lemma outcome_ok y hn p up q rv : a_q y = nullval -> host_model (bytes (a_hvb y)) = Some (hn, p, up) ->
  (up = true -> q <> nullval) ->
  outcome y q rv = if negb (a_sl y =? 0) then HoKeep else if rv then HoSet else HoVs.
Proof.
  intros A B C. unfold outcome, process_host, isnull. rewrite (if_true (a_q y = nullval)) by auto. cbn [negb]. rewrite B.
  replace (up && _)%bool with false; [reflexivity|]. destruct up; [|reflexivity]. rewrite if_false by auto. reflexivity.
Qed.

Lemma body_ngx_http_process_host {XR : Type} (Rq : XR -> mpred) :
  semax_body Vprog (Gprog Rq) f_ngx_http_process_host (ngx_http_process_host_spec Rq).
Proof.
  start_function.
  destruct H as (FCr & FCh & SHc & SHk & SHv & SHq & SHqv & PNlg & PNpool & Hq & Hvn & Hsl).
  rewrite (lit_cstring gv _ _ s_dup_fmt_nz), (lit_cstring gv _ _ s_bad_fmt_nz).
  unfold host_mem at 1. Intros.
  forward.
  { entailer!. destruct Hq as [-> | F]; [simpl; auto | apply isptr_is_pointer_or_null; auto with field_compatible]. }
  forward_if (a_q y = nullval).
  { (* the test of the field *)
    destruct (eq_dec (a_q y) nullval) as [E|N]; [rewrite E; entailer!|].
    destruct Hq as [Hq | FCq]; [contradiction|]. entailer!.
    apply denote_tc_test_eq_split; [| apply valid_pointer_zero64; auto].
    pose proof (hash_valid (a_shq y) (a_qh y) (a_q y) SHq). auto 50 with valid_pointer. }
  { (* a second Host line *)
    assert (N : a_q y <> nullval) by (change (isptr (a_q y)) in H; intros E; rewrite E in H; exact H).
    destruct Hq as [Hq | FCq]; [contradiction|].
    rewrite (if_false (a_q y = nullval)) by auto. Intros.
    forward. forward. forward. forward.
    forward_call (7, a_lg y, 0, gv ___stringlit_1, Ers, s_dup_fmt, key_vs (a_shk y) (a_h y) (a_hkd y) (a_hkb y),
      val_vs (a_shv y) (a_h y) (a_hvd y) (a_hvb y), key_vs (a_shq y) (a_q y) (a_qkd y) (a_qkb y),
      val_vs (a_shqv y) (a_q y) (a_qvd y) (a_qvb y)).
    forward_call (y, 400, a_q y, nv, (vl (a_sl y), a_sd y), a_pv y, x, l, g).
    { unfold host_mem. rewrite (if_false (a_q y = nullval)) by auto. cancel. }
    Intros cv. forward.
    Exists nullval true x 0. unfold outcome, isnull. rewrite (if_false (a_q y = nullval)) by auto.
    cbn [process_host negb host_post ho_ret ho_ok]. rewrite <- (lit_cstring gv _ _ s_dup_fmt_nz), <- (lit_cstring gv _ _ s_bad_fmt_nz).
    Exists cv. entailer!. }
  { forward. entailer!. }
  Intros. rename H into Eq. rewrite (if_true (a_q y = nullval)) by auto.
  unfold vrep at 2. unfold val_vs at 1 2 3 4 5 6. cbn [v_sh v_p v_d v_b]. rewrite val_vs_field. Intros.
  forward. forward. forward. forward. forward. forward. forward.
  change (vl (Int.signed (Int.repr 0))) with nullval.
  assert_PROP (isptr v_port) as Pp by entailer!.
  assert_PROP (is_pointer_or_null (a_hvd y)) as Pd by entailer!.
  forward_call (Tsh, a_shv y, Tsh, v_host, a_hvd y, a_hvb y, v_port, Vundef, a_pool y, 0).
  { unfold port_at. rewrite if_false by (intros E; rewrite E in Pp; exact Pp). cancel. }
  Intros q. forward.
  set (m := host_model (bytes (a_hvb y))) in *.
  destruct m as [[[hn p] up]|] eqn:Em; subst m.
  2:{ (* declined *)
    cbn [vh_ret vh_host vh_buf vh_port]. forward_if; [|contradiction]. 
    forward. forward.
    forward_call (7, a_lg y, 0, gv ___stringlit_2, Ers, s_bad_fmt).
    forward_call (y, 400, a_h y, nullval, (vl (a_sl y), a_sd y), a_pv y, x, l, g).
    { fold_mem. }
    Intros cv. forward.
    Exists q true x 0. unfold outcome, process_host, isnull. rewrite (if_true (a_q y = nullval)) by auto. cbn [negb]. rewrite Em.
    cbn [host_post ho_ret ho_ok]. rewrite <- (lit_cstring gv _ _ s_dup_fmt_nz), <- (lit_cstring gv _ _ s_bad_fmt_nz).
    Exists cv. unfold port_at. rewrite if_false by (intros E; rewrite E in Pp; exact Pp). entailer!. }
  destruct (host_model_port _ _ _ _ Em) as [Hp0 Hp1]. pose proof (host_model_pos _ _ _ _ Em) as Hn.
  destruct (up && isnull q)%bool eqn:NM.
  { (* no memory for the lowercased copy *)
    apply andb_true_iff in NM as [-> Nq]. unfold isnull in Nq. destruct (eq_dec q nullval) as [Q|]; [|discriminate]. subst q. clear Nq.
    assert (R1 : vh_ret (Some (hn, p, true)) 0 nullval = -1) by (unfold vh_ret, does_alloc; cbn [negb orb Z.eqb]; rewrite ?if_true by auto; reflexivity).
    rewrite R1.
    forward_if; [discriminate|]. forward_if; [|contradiction].
    forward_call (y, 500, a_h y, nullval, (vl (a_sl y), a_sd y), a_pv y, x, l, g).
    { fold_mem. }
    Intros cv. forward.
    Exists nullval true x 0. unfold outcome, process_host, isnull. rewrite (if_true (a_q y = nullval)) by auto. rewrite ?(if_true (nullval = nullval)) by auto.
    cbn [negb]. rewrite Em. cbn [host_post ho_ret ho_ok andb negb].
    rewrite <- (lit_cstring gv _ _ s_dup_fmt_nz), <- (lit_cstring gv _ _ s_bad_fmt_nz).
    Exists cv. unfold port_at, vh_buf, does_alloc. cbn [negb orb Z.eqb]. rewrite ?(if_true (nullval = nullval)) by auto.
    rewrite if_false by (intros E; rewrite E in Pp; exact Pp). entailer!. }
  assert (Hq' : up = true -> q <> nullval).
  { intros ->. cbn [andb] in NM. unfold isnull in NM. destruct (eq_dec q nullval); [discriminate|auto]. }
  destruct (vh_accepted hn p up (Zlength (a_hvb y)) (a_hvd y) q Hq') as (R1 & R2 & R3).
  assert_PROP (is_pointer_or_null (name_ptr up q (a_hvd y))) as Pn.
  { destruct up; cbn [name_ptr]; [|entailer!].
    sep_apply (vh_buf_ptr hn p (a_hvb y) q (Hq' eq_refl)). entailer!. }
  pose proof (fun rv => outcome_ok y hn p up q rv Eq Em Hq') as Oc.
  rewrite R1, R2, R3.
  forward_if; [discriminate|]. forward_if; [discriminate|].
  forward.
  forward_if (a_sl y = 0).
  { (* the server name is set already *)
    forward. Exists q true x 0. rewrite Oc.
    destruct (a_sl y =? 0) eqn:Z0; [apply Z.eqb_eq in Z0; exfalso; rewrite Z0 in *; auto|]. cbn [negb].
    cbn [host_post ho_ret ho_ok]. rewrite Em. rewrite <- (lit_cstring gv _ _ s_dup_fmt_nz), <- (lit_cstring gv _ _ s_bad_fmt_nz).
    unfold port_at. rewrite if_false by (intros E; rewrite E in Pp; exact Pp). entailer!. fold_mem. }
  { forward. entailer!. match goal with J : Int64.repr (a_sl y) = _ |- _ => apply repr_inj_unsigned64; [lia|rep_lia|exact J] end. }
  Intros. match goal with J : a_sl y = 0 |- _ => rename J into Sl end. rewrite <- R2.
  forward_call (y, v_host, Some (hn, p, up), q, a_h y, nullval, (vl (a_sl y), a_sd y), a_pv y, x, l, g).
  { fold_mem. }
  Intros vret. destruct vret as [[rv x'] code]. cbn [fst snd].
  rewrite R2.
  destruct rv;
    repeat match goal with
    | |- context [if true then ?A else ?E] => change (if true then A else E) with A
    | |- context [if false then ?A else ?E] => change (if false then A else E) with E
    end.
  2:{ (* no virtual server *)
    Intros cv. forward_if; [|contradiction].
    forward. Exists q false x' code. rewrite Oc, Sl. cbn [Z.eqb negb host_post ho_ret ho_ok].
    rewrite <- (lit_cstring gv _ _ s_dup_fmt_nz), <- (lit_cstring gv _ _ s_bad_fmt_nz).
    Exists cv. unfold port_at. rewrite if_false by (intros E; rewrite E in Pp; exact Pp). entailer!. }
  forward_if; [discriminate|]. Intros.
  unfold host_mem at 1. rewrite (if_true (a_q y = nullval)) by auto.
  unfold port_at. rewrite (if_false (v_port = nullval)) by (intros E; rewrite E in Pp; exact Pp). Intros.
  forward. forward. forward. forward. forward. forward. forward.
  Exists q true x' code. rewrite Oc, Sl. cbn [Z.eqb negb host_post ho_ret ho_ok]. rewrite Em, R2, R3.
  rewrite <- (lit_cstring gv _ _ s_dup_fmt_nz), <- (lit_cstring gv _ _ s_bad_fmt_nz).
  entailer!.
  all: unfold host_mem; rewrite (if_true (a_q y = nullval)) by auto; cancel.
Qed.
