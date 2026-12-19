(** * The contract of ngx_http_proxy_create_request (nginx-1.31.10)

    The path the default configuration takes: [proxy_pass] without a URI
    and without variables, no [proxy_method], no [proxy_set_body], no
    [proxy_set_header] beyond the defaults (the script is any list of
    "Name: $variable" entries, [es]), [proxy_pass_request_headers on],
    [proxy_pass_request_body on], [proxy_http_version 1.1],
    [proxy_request_buffering on] (the body has been read: [reading_body]
    is 0, [request_body_no_buffering] is 0), the response not cached
    ([u->cacheable] 0), the request line's target kept as received
    ([r->valid_unparsed_uri]).

    On [NGX_OK] the header buffer holds exactly [S.request] (no byte
    unwritten, none past the end), [u->request_bufs] is the header buffer
    followed by copies of the client's body buffers in order, the last one
    with [flush] set, and [ctx->internal_body_length] is
    [r->headers_in.content_length_n].  [NGX_ERROR] comes only from an
    allocation that failed. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import ngx_http_proxy_create_request Verif_pcr_defs.

(** ** Client header list *)

Definition hc_ok (hk : list Z -> Z) (c : hc) : Prop :=
  bytes_ok (S.hkey (hc_h c)) /\ bytes_ok (S.hval (hc_h c)) /\ bytes_ok (S.hlow (hc_h c)) /\
  Zlength (S.hlow (hc_h c)) = Zlength (S.hkey (hc_h c)) /\
  hc_hash c = hk (S.hlow (hc_h c)) /\ 0 <= hc_hash c <= Int64.max_unsigned.

(** Every line, the first part's first. *)
Definition all_lines (cs0 : list hc) (ps : list (val * val * list hc)) : list hc :=
  cs0 ++ concat (map (fun p => snd p) ps).

Definition part_ok (p : val * val * list hc) : Prop := 0 < Zlength (snd p) <= Int.max_signed.

(** ** Body chain *)

(** The client's body: (link, buffer, buffer contents) in order. *)
Definition chain_next (bs : list (val * val * reptype tbuf)) : val :=
  match bs with [] => nullval | (l, _, _) :: _ => l end.

Fixpoint chain_rep (sh : share) (bs : list (val * val * reptype tbuf)) : mpred :=
  match bs with
  | [] => emp
  | (l, bp, v) :: bs' =>
      (data_at sh tchain (bp, chain_next bs') l * data_at sh tbuf v bp * chain_rep sh bs')%logic
  end.

Definition buf_fields : Type :=
  val * (val * (val * (val * (val * (val * (val * (val * (val * (val * (val * (val *
  (val * (val * (val * (val * (val * (val * (val * (val * val))))))))))))))))))).

(** [b->flush = 1]. *)
Definition set_flush_f (x : buf_fields) : buf_fields :=
  let '(a1, (a2, (a3, (a4, (a5, (a6, (a7, (a8, (a9, (a10, (a11, (a12, (a13, (a14,
       (_, (a16, (a17, (a18, (a19, (a20, a21)))))))))))))))))))) := x in
  (a1, (a2, (a3, (a4, (a5, (a6, (a7, (a8, (a9, (a10, (a11, (a12, (a13, (a14,
   (vz 1, (a16, (a17, (a18, (a19, (a20, a21)))))))))))))))))))).

Definition set_flush (v : reptype tbuf) : reptype tbuf := set_flush_f v.

Definition next_of (outs : list (val * val)) : val :=
  match outs with [] => nullval | (l, _) :: _ => l end.

(** The links and buffers the function allocates for the body: one per
    client buffer, a copy of it, the last one flushed. *)
Fixpoint out_rep (bs : list (val * val * reptype tbuf)) (outs : list (val * val)) : mpred :=
  match bs, outs with
  | (_, _, v) :: bs', (l, b) :: outs' =>
      (data_at Tsh tchain (b, next_of outs') l *
       data_at Tsh tbuf (match bs' with [] => set_flush v | _ => v end) b *
       out_rep bs' outs')%logic
  | _, _ => emp
  end.

(** The header buffer at the end: [last] at the end of the block, [flush]
    set when no body buffer follows. *)
Definition hdrbuf (d : val) (n : Z) (fl : bool) : reptype tbuf :=
  (d, (offset_val n d, (vl 0, (vl 0, (d, (offset_val n d, (nullval, (nullval, (nullval,
   (vz 1, (vz 0, (vz 0, (vz 0, (vz 0, (bv fl, (vz 0, (vz 0, (vz 0, (vz 0, (vz 0,
   vz 0)))))))))))))))))))).

(** [method.len == 4 && ngx_strncasecmp(method.data, "HEAD", 4) == 0] *)
Definition is_head (m : list Z) : bool :=
  (Zlength m =? 4) && S.zl_eqb (map lower m) (map lower s_HEAD).

(** ** What the function reads of the request and of the configuration *)

Record rqv : Type := RQ {
  q_ctxa : val; q_lca : val; q_pool : val; q_m : list Z; q_mp : val; q_t : list Z; q_tp : val;
  q_cln : Z; q_ch : bool; q_es0 : val; q_cs0 : list hc; q_ps : list (val * val * list hc) }.

Record cfg : Type := CF {
  k_bfl : val; k_hfl : val; k_la : val; k_va : val; k_lcp : val; k_vcp : val; k_f : fps;
  k_es : list S.hent }.

Section Main.

Variable Rv : mpred.
Variable gv : Z -> bool -> Z -> option (list Z).
Variable Rh : val -> mpred.
Variable hkey : list Z -> Z.
Variable hidden : list (list Z).

(** The bytes written, the request [r] carries. *)
Definition out_bytes (cln : Z) (ich : bool) (m t hv : list Z) (es : list S.hent)
    (cs : list hc) : list Z :=
  S.request (gv cln ich) hidden m t hv es (map hc_h cs).

Definition ok_state (gvs : globals) (sh : share) (r c u plcf : val) (m t hv : list Z)
    (cln : Z) (ich hd : bool) (es : list S.hent) (cs0 : list hc) (ps : list (val * val * list hc))
    (bs : list (val * val * reptype tbuf)) : mpred :=
  EX cl0 : val, EX hb : val, EX d : val, EX outs : list (val * val),
  !! (Zlength outs = Zlength bs) &&
  (field_at Tsh tups (DOT _request_bufs) cl0 u *
   field_at Tsh tups (DOT _uri) (vl (Zlength t), offset_val (Zlength m + 1) d) u *
   data_at Tsh tchain (hb, next_of outs) cl0 *
   data_at Tsh tbuf (hdrbuf d (Zlength (out_bytes cln ich m t hv es (all_lines cs0 ps)))
                       (match bs with [] => true | _ => false end)) hb *
   bytes_at Tsh (out_bytes cln ich m t hv es (all_lines cs0 ps)) d *
   out_rep bs outs *
   field_at Tsh tctx (DOT _head) (bv (hd || is_head m)) c *
   ctx_vars Tsh c cln ich)%logic.

Definition ngx_http_proxy_create_request_spec :=
 DECLARE _ngx_http_proxy_create_request
  WITH gvs : globals, sh : share, shg : share, r : val, c : val, plcf : val, u : val,
       nmod : Z, mi : Z, ctxs : list val, lcs : list val, q : rqv, k : cfg,
       hv : list Z, hvp : val, ibl0 : Z, ich : bool, hd : bool,
       bs : list (val * val * reptype tbuf)
  PRE [ tptr treq ]
    PROP (readable_share sh; readable_share shg;
          0 <= mi < nmod; Znth mi ctxs = c; Znth mi lcs = plcf;
          bytes_ok (q_m q); bytes_ok (q_t q); bytes_ok hv; 0 < Zlength (q_t q);
          Forall ent_ok (k_es k); Forall (fun e => vok (gv (q_cln q) ich (S.eidx e))) (k_es k);
          Forall (hc_ok hkey) (all_lines (q_cs0 q) (q_ps q)); Zlength (q_cs0 q) <= Int.max_signed;
          Forall part_ok (q_ps q);
          Zlength (out_bytes (q_cln q) ich (q_m q) (q_t q) hv (k_es k) (all_lines (q_cs0 q) (q_ps q))) <= Int.max_signed;
          is_pointer_or_null (q_pool q); is_pointer_or_null (k_bfl k); is_pointer_or_null (k_hfl k);
          isptr (q_mp q); isptr (q_tp q); isptr hvp; isptr (k_lcp k); isptr (k_vcp k); isptr (q_es0 q);
          Int64.min_signed <= (q_cln q) <= Int64.max_signed)
    PARAMS (r) GLOBALS (gvs)
    SEP (field_at sh treq (DOT _ctx) (q_ctxa q) r;
         field_at sh treq (DOT _loc_conf) (q_lca q) r;
         field_at sh treq (DOT _upstream) u r;
         field_at sh treq (DOT _pool) (q_pool q) r;
         data_at sh tpart ((q_es0 q), (vl (Zlength (q_cs0 q)), next_part (q_ps q)))
                 (field_address treq (DOT _headers_in DOT _headers DOT _part) r);
         field_at sh treq (DOT _headers_in DOT _content_length_n) (vl (q_cln q)) r;
         field_at sh treq (DOT _headers_in DOT _chunked) (bv (q_ch q)) r;
         field_at sh treq (DOT _unparsed_uri) (vl (Zlength (q_t q)), (q_tp q)) r;
         field_at sh treq (DOT _method_name) (vl (Zlength (q_m q)), (q_mp q)) r;
         field_at sh treq (DOT _valid_unparsed_uri) (bv true) r;
         field_at sh treq (DOT _reading_body) (bv false) r;
         field_at sh treq (DOT _discard_body) (bv false) r;
         field_at sh treq (DOT _request_body_no_buffering) (bv false) r;
         elts_rep sh (q_cs0 q) (q_es0 q); parts_rep sh (q_ps q);
         bytes_at sh (q_m q) (q_mp q); bytes_at sh (q_t q) (q_tp q);
         data_at sh (tarray (tptr tvoid) nmod) ctxs (q_ctxa q);
         data_at sh (tarray (tptr tvoid) nmod) lcs (q_lca q);
         data_at shg tmod (vl mi) (gvs _ngx_http_proxy_module);
         field_at sh tctx (DOT _vars DOT _host_header) (vl (Zlength hv), hvp) c;
         bytes_at sh hv hvp;
         field_at sh tctx (DOT _vars DOT _uri DOT _len) (vl 0) c;
         field_at Tsh tctx (DOT _head) (bv hd) c;
         ctx_vars Tsh c ibl0 ich;
         field_at Tsh tups (DOT _request_bufs) (chain_next bs) u;
         field_at sh tups (DOT _method DOT _len) (vl 0) u;
         field_at_ Tsh tups (DOT _uri) u;
         field_at sh tups (DOT _cacheable) (bv false) u;
         chain_rep sh bs;
         field_at sh tplcf (DOT _upstream DOT _pass_request_headers) (vl 1) plcf;
         field_at sh tplcf (DOT _upstream DOT _pass_request_body) (vl 1) plcf;
         field_at sh tplcf (DOT _body_flushes) (k_bfl k) plcf;
         field_at sh tplcf (DOT _body_lengths) nullval plcf;
         field_at sh tplcf (DOT _body_values) nullval plcf;
         field_at sh thdrs (DOT _flushes) (k_hfl k) (field_address tplcf (DOT _headers) plcf);
         field_at sh thdrs (DOT _lengths) (k_la k) (field_address tplcf (DOT _headers) plcf);
         field_at sh thdrs (DOT _values) (k_va k) (field_address tplcf (DOT _headers) plcf);
         Rh (field_address thdrs (DOT _hash) (field_address tplcf (DOT _headers) plcf));
         field_at sh tplcf (DOT _host_value) nullval plcf;
         field_at sh tplcf (DOT _proxy_lengths) nullval plcf;
         field_at sh tplcf (DOT _method) nullval plcf;
         field_at sh tplcf (DOT _http_version) (vl 1001) plcf;
         field_at sh tarr (DOT _elts) (k_lcp k) (k_la k); field_at sh tarr (DOT _elts) (k_vcp k) (k_va k);
         lents_rep sh (k_f k) (k_es k) (k_lcp k); vents_rep sh (k_f k) (k_es k) (k_vcp k); fps_rep Rv gv (k_f k); Rv;
         data_at shg (tarray tschar 5) (map vz (s_HEAD ++ [0])) (gvs ___stringlit_1);
         data_at shg (tarray tschar 7) (map vz (S.s_host ++ [0])) (gvs ___stringlit_3);
         data_at shg (tarray tschar 12) (map vz (S.s_http11 ++ [0]))
                 (gvs _ngx_http_proxy_version_11))
  POST [ tlong ]
    EX z : Z,
    PROP (z = 0 \/ z = -1)
    RETURN (vl z)
    SEP (if Z.eq_dec z 0
         then (ok_state gvs sh r c u plcf (q_m q) (q_t q) hv (q_cln q) ich hd (k_es k) (q_cs0 q) (q_ps q) bs *
               (* what is read and given back *)
               field_at sh treq (DOT _ctx) (q_ctxa q) r *
               field_at sh treq (DOT _loc_conf) (q_lca q) r *
               field_at sh treq (DOT _upstream) u r *
               field_at sh treq (DOT _pool) (q_pool q) r *
               data_at sh tpart ((q_es0 q), (vl (Zlength (q_cs0 q)), next_part (q_ps q)))
                       (field_address treq (DOT _headers_in DOT _headers DOT _part) r) *
               field_at sh treq (DOT _headers_in DOT _content_length_n) (vl (q_cln q)) r *
               field_at sh treq (DOT _headers_in DOT _chunked) (bv (q_ch q)) r *
               field_at sh treq (DOT _unparsed_uri) (vl (Zlength (q_t q)), (q_tp q)) r *
               field_at sh treq (DOT _method_name) (vl (Zlength (q_m q)), (q_mp q)) r *
               field_at sh treq (DOT _valid_unparsed_uri) (bv true) r *
               field_at sh treq (DOT _reading_body) (bv false) r *
               field_at sh treq (DOT _discard_body) (bv false) r *
               field_at sh treq (DOT _request_body_no_buffering) (bv false) r *
               elts_rep sh (q_cs0 q) (q_es0 q) * parts_rep sh (q_ps q) *
               bytes_at sh (q_m q) (q_mp q) * bytes_at sh (q_t q) (q_tp q) *
               data_at sh (tarray (tptr tvoid) nmod) ctxs (q_ctxa q) *
               data_at sh (tarray (tptr tvoid) nmod) lcs (q_lca q) *
               data_at shg tmod (vl mi) (gvs _ngx_http_proxy_module) *
               field_at sh tctx (DOT _vars DOT _host_header) (vl (Zlength hv), hvp) c *
               bytes_at sh hv hvp *
               field_at sh tctx (DOT _vars DOT _uri DOT _len) (vl 0) c *
               field_at sh tups (DOT _method DOT _len) (vl 0) u *
               field_at sh tups (DOT _cacheable) (bv false) u *
               chain_rep sh bs *
               field_at sh tplcf (DOT _upstream DOT _pass_request_headers) (vl 1) plcf *
               field_at sh tplcf (DOT _upstream DOT _pass_request_body) (vl 1) plcf *
               field_at sh tplcf (DOT _body_flushes) (k_bfl k) plcf *
               field_at sh tplcf (DOT _body_lengths) nullval plcf *
               field_at sh tplcf (DOT _body_values) nullval plcf *
               field_at sh thdrs (DOT _flushes) (k_hfl k) (field_address tplcf (DOT _headers) plcf) *
               field_at sh thdrs (DOT _lengths) (k_la k) (field_address tplcf (DOT _headers) plcf) *
               field_at sh thdrs (DOT _values) (k_va k) (field_address tplcf (DOT _headers) plcf) *
               Rh (field_address thdrs (DOT _hash) (field_address tplcf (DOT _headers) plcf)) *
               field_at sh tplcf (DOT _host_value) nullval plcf *
               field_at sh tplcf (DOT _proxy_lengths) nullval plcf *
               field_at sh tplcf (DOT _method) nullval plcf *
               field_at sh tplcf (DOT _http_version) (vl 1001) plcf *
               field_at sh tarr (DOT _elts) (k_lcp k) (k_la k) * field_at sh tarr (DOT _elts) (k_vcp k) (k_va k) *
               lents_rep sh (k_f k) (k_es k) (k_lcp k) * vents_rep sh (k_f k) (k_es k) (k_vcp k) * fps_rep Rv gv (k_f k) * Rv *
               data_at shg (tarray tschar 5) (map vz (s_HEAD ++ [0])) (gvs ___stringlit_1) *
               data_at shg (tarray tschar 7) (map vz (S.s_host ++ [0])) (gvs ___stringlit_3) *
               data_at shg (tarray tschar 12) (map vz (S.s_http11 ++ [0]))
                       (gvs _ngx_http_proxy_version_11))%logic
         else TT).

Definition Gprog : funspecs :=
  [memset_spec; memcpy_spec; ngx_palloc_spec; ngx_create_temp_buf_spec;
   ngx_alloc_chain_link_spec; ngx_strncasecmp_spec; ngx_hash_find_spec Rh hkey hidden;
   ngx_http_script_flush_no_cacheable_variables_spec Rv;
   ngx_http_script_check_length_spec].

End Main.

(** ** The loops of the function, in the order of the code *)

Fixpoint loops (s : statement) : list statement :=
  match s with
  | Ssequence a b => loops a ++ loops b
  | Sifthenelse _ a b => loops a ++ loops b
  | Sloop _ _ => [s]
  | _ => []
  end.

Definition pcr_loop (k : nat) : statement :=
  nth k (loops (fn_body f_ngx_http_proxy_create_request)) Sskip.

Goal length (loops (fn_body f_ngx_http_proxy_create_request)) = 7%nat.
Proof. reflexivity. Qed.
