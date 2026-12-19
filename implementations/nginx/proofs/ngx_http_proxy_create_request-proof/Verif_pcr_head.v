(** * The request line and the Host line

    From [cl->buf = b] to [le.ip = headers->lengths->elts] (C statements
    33 to 47 of the body): the request line, the Host line, and the two
    script engines set up for the header values. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import ngx_http_proxy_create_request Verif_pcr_defs Verif_pcr_spec
  Verif_pcr_lemmas Verif_pcr_buf Verif_pcr_seq.

(** The engine [e] when the value pass starts. *)
Definition g_e (ip pos en r : val) : engv :=
  {| g_ip := ip; g_pos := pos; g_end := en; g_sp := nullval;
     g_buf := (vl 0, nullval); g_line := (vl 0, nullval); g_args := nullval;
     g_flushed := true; g_skip := false; g_quote := false; g_isargs := false;
     g_log := Vint (Int.repr 0); g_status := 0; g_req := r |}.

(** The bytes up to the header lines. *)
Definition head_bytes (m t hv : list Z) : list Z := m ++ [32] ++ t ++ S.s_http11 ++ S.host_line hv.

Lemma host_line_len hv : Zlength (S.host_line hv) = S.host_len hv.
Proof.
  destruct hv; [reflexivity|]. unfold S.host_line, S.host_len. rewrite !Zlength_app.
  unfold S.s_host, S.crlf. rewrite !Zlength_correct. simpl length. lia.
Qed.

Lemma head_len m t hv :
  Zlength (head_bytes m t hv) = Zlength m + 1 + Zlength t + 11 + S.host_len hv.
Proof.
  unfold head_bytes. rewrite !Zlength_app, host_line_len. unfold S.s_http11.
  rewrite (Zlength_correct [32]), (Zlength_correct (_ :: _ :: _)). simpl length. lia.
Qed.

Lemma host_line_ne hv : hv <> [] -> S.host_line hv = S.s_host ++ hv ++ S.crlf.
Proof. destruct hv; [congruence|reflexivity]. Qed.

Ltac blen := unfold S.s_http11, S.s_host, S.crlf; rewrite ?Zlength_app, ?Zlength_cons, ?Zlength_nil; lia.

Ltac setbuf d L K :=
  match goal with |- context [data_at Tsh tbuf ?v ?bb] =>
    replace v with (bufat d L K false)
      by (unfold bufat; rewrite ?to64_repr; rewrite ?(Int.signed_repr 1) by rep_lia;
          rewrite ?sub64_repr; rewrite ?ptr_step, ?ptr_step1 by (auto; rep_lia);
          repeat f_equal; blen)
  end.

Ltac put1 d L Fd W z :=
  change (Vint (Int.zero_ext 8 (Int.repr z))) with (vz z);
  try fold (bytes_at Tsh W d);
  sep_apply (obuf_put1 L d W z Fd ltac:(blen));
  setbuf d L (Zlength (W ++ [z])).

Ltac copyU d L Fd W l shs src :=
  sep_apply (obuf_room' L d W (Zlength l) Fd ltac:(apply Zlength_nonneg) ltac:(blen)); Intros;
  unfold bufat; forward; forward; forward;
  forward_call (Tsh, offset_val (Zlength W) d, shs, src,
                (inl (l, Unsigned) : (list Z * signedness) + reptype tbuf));
  [ change (mc_src (inl (l, Unsigned)) shs src) with (bytes_at shs l src); cancel | ];
  change (mc_dst (inl (l, Unsigned)) Tsh _) with (bytes_at Tsh l (offset_val (Zlength W) d));
  change (mc_src (inl (l, Unsigned)) shs src) with (bytes_at shs l src);
  forward; forward;
  sep_apply (obuf_put' L d W l Fd ltac:(blen));
  setbuf d L (Zlength (W ++ l)).

Ltac copyS d L Fd W l shs src :=
  sep_apply (obuf_room' L d W (Zlength l) Fd ltac:(apply Zlength_nonneg) ltac:(blen)); Intros;
  unfold bufat; forward;
  forward_call (Tsh, offset_val (Zlength W) d, shs, src,
                (inl (l, Signed) : (list Z * signedness) + reptype tbuf));
  [ first [ change (mc_src (inl (l, Signed)) shs src) with
              (data_at shs (tarray tschar (Zlength l)) (map vz l) src); cancel
          | unfold mc_ok, S.s_http11, S.s_host; repeat (apply Forall_cons; [lia|]); apply Forall_nil
          | idtac ] .. ];
  change (mc_dst (inl (l, Signed)) Tsh _) with (bytes_at Tsh l (offset_val (Zlength W) d));
  change (mc_src (inl (l, Signed)) shs src) with (data_at shs (tarray tschar (Zlength l)) (map vz l) src);
  forward;
  sep_apply (obuf_put' L d W l Fd ltac:(blen));
  setbuf d L (Zlength (W ++ l)).

Section Head.
Variable Rv : mpred.
Variable Rh : val -> mpred.
Variable hkey : list Z -> Z.
Variable hidden : list (list Z).

Lemma head_write Espec gvs sh shg r u plcf hp c v_method v_host v_e v_le b cl d L
    m mp t tp hv hvp hl (va vcp la lcp lcp0 : val) Fr :
  readable_share sh -> readable_share shg ->
  bytes_ok m -> bytes_ok t -> bytes_ok hv -> isptr mp -> isptr tp -> isptr hvp ->
  isptr va -> isptr la -> isptr vcp -> isptr lcp ->
  Zlength (head_bytes m t hv) + hl <= L -> 0 <= hl -> L <= Int.max_signed ->
  forall cont R,
  @semax CompSpecs Espec
    (func_tycontext f_ngx_http_proxy_create_request Vprog (Gprog Rv Rh hkey hidden) nil)
    (PROP ()
     LOCAL (temp _cl cl; temp _b b; temp _r r; temp _u u; temp _plcf plcf; temp _headers hp;
            temp _ctx c; temp _unparsed_uri (vl 1); temp _escape (vl 0);
            temp _headers_len (vl hl);
            lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
            lvar _le teng v_le; gvars gvs)
     SEP (Fr;
          data_at Tsh tbuf (bufat d L (Zlength (head_bytes m t hv)) false) b;
          obuf d L (head_bytes m t hv);
          data_at Tsh tchain (b, Vundef) cl;
          data_at Tsh tstr (vl (Zlength m), mp) v_method; bytes_at sh m mp;
          field_at Tsh tups (DOT _uri) (vl (Zlength t), offset_val (Zlength m + 1) d) u;
          field_at sh tplcf (DOT _proxy_lengths) nullval plcf;
          field_at sh treq (DOT _unparsed_uri) (vl (Zlength t), tp) r; bytes_at sh t tp;
          field_at sh tplcf (DOT _http_version) (vl 1001) plcf;
          data_at shg (tarray tschar 12) (map vz (S.s_http11 ++ [0]))
                  (gvs _ngx_http_proxy_version_11);
          data_at Tsh tstr (vl (Zlength hv), hvp) v_host; bytes_at sh hv hvp;
          data_at shg (tarray tschar 7) (map vz (S.s_host ++ [0])) (gvs ___stringlit_3);
          data_at Tsh teng (eng_val (g_e vcp (offset_val (Zlength (head_bytes m t hv)) d)
                                     (offset_val (Zlength (head_bytes m t hv) + hl) d) r)) v_e;
          field_at sh thdrs (DOT _values) va hp; field_at sh tarr (DOT _elts) vcp va;
          field_at sh thdrs (DOT _lengths) la hp; field_at sh tarr (DOT _elts) lcp la;
          data_at Tsh teng (eng_val (g_len lcp r)) v_le))
    cont R ->
  @semax CompSpecs Espec
    (func_tycontext f_ngx_http_proxy_create_request Vprog (Gprog Rv Rh hkey hidden) nil)
    (PROP ()
     LOCAL (temp _cl cl; temp _b b; temp _r r; temp _u u; temp _plcf plcf; temp _headers hp;
            temp _ctx c; temp _unparsed_uri (vl 1); temp _escape (vl 0);
            temp _headers_len (vl hl);
            lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
            lvar _le teng v_le; gvars gvs)
     SEP (Fr;
          data_at Tsh tbuf (tmpbuf d L) b; data_at_ Tsh (tarray tuchar L) d;
          data_at_ Tsh tchain cl;
          data_at Tsh tstr (vl (Zlength m), mp) v_method; bytes_at sh m mp;
          field_at_ Tsh tups (DOT _uri) u;
          field_at sh tplcf (DOT _proxy_lengths) nullval plcf;
          field_at sh treq (DOT _unparsed_uri) (vl (Zlength t), tp) r; bytes_at sh t tp;
          field_at sh tplcf (DOT _http_version) (vl 1001) plcf;
          data_at shg (tarray tschar 12) (map vz (S.s_http11 ++ [0]))
                  (gvs _ngx_http_proxy_version_11);
          data_at Tsh tstr (vl (Zlength hv), hvp) v_host; bytes_at sh hv hvp;
          data_at shg (tarray tschar 7) (map vz (S.s_host ++ [0])) (gvs ___stringlit_3);
          data_at_ Tsh teng v_e;
          field_at sh thdrs (DOT _values) va hp; field_at sh tarr (DOT _elts) vcp va;
          field_at sh thdrs (DOT _lengths) la hp; field_at sh tarr (DOT _elts) lcp la;
          data_at Tsh teng (eng_val (g_len lcp0 r)) v_le))
    (rk (piece 33 48) cont) R.
Proof.
  intros SH SHg Bm Bt Bh Pmp Ptp Phvp Pva Pla Pvcp Plcp HL Hhl HLm cont R Hc.
  pose proof (Zlength_nonneg (head_bytes m t hv)) as Hz.
  rewrite head_len in HL. pose proof (host_len_nonneg hv).
  pose proof (Zlength_nonneg m). pose proof (Zlength_nonneg t).
  cbv [piece items rk spine firstn skipn Nat.sub fn_body f_ngx_http_proxy_create_request].
  abbreviate_semax.
  assert_PROP (field_compatible (tarray tuchar L) [] d) as Fd by entailer!.
  assert (Pd : isptr d) by (destruct Fd; auto).
  rewrite tmpbuf_bufat by auto.
  rewrite (obuf_init L d) by (auto; lia).
  forward. (* cl->buf = b *)
  (* the method *)
  sep_apply (obuf_room' L d [] (Zlength m) Fd ltac:(lia) ltac:(blen)). Intros. unfold bufat.
  assert (Pk : forall k, is_pointer_or_null (offset_val k d)) by (intro; destruct d; try contradiction; simpl; auto).
  pose proof (Pk 0). forward. forward. forward.
  forward_call (Tsh, offset_val (Zlength (@nil Z)) d, sh, mp,
                (inl (m, Unsigned) : (list Z * signedness) + reptype tbuf)).
  { change (mc_src (inl (m, Unsigned)) sh mp) with (bytes_at sh m mp). cancel. }
  change (mc_dst (inl (m, Unsigned)) Tsh _) with (bytes_at Tsh m (offset_val (Zlength (@nil Z)) d)).
  change (mc_src (inl (m, Unsigned)) sh mp) with (bytes_at sh m mp).
  forward. forward.
  sep_apply (obuf_put' L d [] m Fd ltac:(blen)).
  rewrite app_nil_l. setbuf d L (Zlength m).
  (* ' ' *)
  sep_apply (obuf_room1 L d m Fd ltac:(blen)). Intros.
  unfold bufat. forward. forward. forward.
  put1 d L Fd m 32.
  (* u->uri.data = b->last *)
  unfold bufat. forward. forward.
  (* the URI: plcf->proxy_lengths is NULL, unparsed_uri is 1 *)
  forward.
  if_seq; forward_if; [dead|].
  forward.
  if_seq; forward_if; [dead|].
  if_seq; forward_if; [|dead].
  copyU d L Fd (m ++ [32]) t sh tp.
  (* u->uri.len = b->last - u->uri.data *)
  unfold bufat. forward. forward. forward.
  { entailer!. destruct d; try contradiction. apply prop_right.
    unfold sameblock; simpl. destruct (peq _ _); [reflexivity | congruence]. }
  rewrite ptr_sub by auto.
  replace (Zlength ((m ++ [32]) ++ t) - Zlength (m ++ [32])) with (Zlength t) by blen.
  (* the version *)
  forward.
  if_seq; forward_if; [|dead].
  assert_PROP (field_compatible (tarray tschar 12) [] (gvs _ngx_http_proxy_version_11)) as Fv
    by entailer!.
  change (tarray tschar 12) with (tarray tschar (Zlength S.s_http11 + 1)) in Fv |- *.
  rewrite (lit_split shg S.s_http11) by exact Fv.
  Intros.
  copyS d L Fd ((m ++ [32]) ++ t) S.s_http11 shg (gvs _ngx_http_proxy_version_11).
  gather_SEP (data_at shg (tarray tschar (Zlength S.s_http11)) _ _)
             (data_at shg (tarray tschar 1) _ (offset_val _ (gvs _ngx_http_proxy_version_11))).
  rewrite <- (lit_split shg S.s_http11) by exact Fv.
  change (tarray tschar (Zlength S.s_http11 + 1)) with (tarray tschar 12).
  (* the Host line *)
  set (W1 := ((m ++ [32]) ++ t) ++ S.s_http11).
  forward.
  destruct (Z.eq_dec (Zlength hv) 0) as [Hh0|Hh0].
  { apply Zlength_nil_inv in Hh0. subst hv.
    if_seq; forward_if; [exfalso; match goal with H : Int64.repr _ <> _ |- _ => apply H; reflexivity end|].
    forward_call (v_e).
    unfold bufat. repeat forward.
    eapply semax_pre; [|exact Hc].
    assert (Ew : head_bytes m t [] = W1)
      by (unfold head_bytes, W1, S.host_line; rewrite app_nil_r, <- !app_assoc; reflexivity).
    rewrite Ew. replace (Zlength (m ++ [32])) with (Zlength m + 1) by blen.
    unfold bufat. cbn [eng_val g_e g_zero g_ip g_pos g_end g_sp g_buf g_line g_args g_flushed g_skip g_quote g_isargs g_log g_status g_req].
    change (Vint (Int.repr 1)) with (bv true).
    entailer!.
    unfold eng_val, g_e, g_zero; simpl. apply derives_refl. }
  assert (Hne : hv <> []) by (intro; subst hv; apply Hh0; reflexivity).
  assert (Hhl2 : S.host_len hv = 8 + Zlength hv)
    by (rewrite <- host_line_len, host_line_ne by auto; blen).
  assert (HW1 : Zlength W1 = Zlength m + 1 + Zlength t + 11) by (unfold W1; blen).
  assert (EW1 : W1 = ((m ++ [32]) ++ t) ++ S.s_http11) by reflexivity.
  clearbody W1. pose proof (Zlength_nonneg hv).
  if_seq; forward_if;
    [| exfalso; match goal with H : Int64.repr _ = _ |- _ =>
         apply (f_equal Int64.unsigned) in H; rewrite !Int64.unsigned_repr in H by rep_lia;
         try rewrite Int64.unsigned_zero in H; lia end].
  assert_PROP (field_compatible (tarray tschar 7) [] (gvs ___stringlit_3)) as Fh by entailer!.
  change (tarray tschar 7) with (tarray tschar (Zlength S.s_host + 1)) in Fh |- *.
  rewrite (lit_split shg S.s_host) by exact Fh.
  Intros.
  copyS d L Fd W1 S.s_host shg (gvs ___stringlit_3).
  gather_SEP (data_at shg (tarray tschar (Zlength S.s_host)) _ _)
             (data_at shg (tarray tschar 1) _ (offset_val _ (gvs ___stringlit_3))).
  rewrite <- (lit_split shg S.s_host) by exact Fh.
  change (tarray tschar (Zlength S.s_host + 1)) with (tarray tschar 7).
  copyU d L Fd (W1 ++ S.s_host) hv sh hvp.
  sep_apply (obuf_room1 L d ((W1 ++ S.s_host) ++ hv) Fd ltac:(blen)). Intros.
  unfold bufat. forward. forward. forward.
  put1 d L Fd ((W1 ++ S.s_host) ++ hv) 13.
  sep_apply (obuf_room1 L d (((W1 ++ S.s_host) ++ hv) ++ [13]) Fd ltac:(blen)). Intros.
  unfold bufat. forward. forward. forward.
  put1 d L Fd (((W1 ++ S.s_host) ++ hv) ++ [13]) 10.
  forward_call (v_e).
  unfold bufat. repeat forward.
  eapply semax_pre; [|exact Hc].
  assert (Ew : head_bytes m t hv = (((W1 ++ S.s_host) ++ hv) ++ [13]) ++ [10]).
  { unfold head_bytes. rewrite host_line_ne by auto. rewrite EW1. unfold S.crlf.
    rewrite <- !app_assoc. reflexivity. }
  rewrite Ew. replace (Zlength (m ++ [32])) with (Zlength m + 1) by blen.
  unfold bufat. cbn [eng_val g_e g_zero g_ip g_pos g_end g_sp g_buf g_line g_args g_flushed g_skip g_quote g_isargs g_log g_status g_req].
  change (Vint (Int.repr 1)) with (bv true).
  entailer!.
  unfold eng_val, g_e, g_zero; simpl. apply derives_refl.
Qed.

End Head.
