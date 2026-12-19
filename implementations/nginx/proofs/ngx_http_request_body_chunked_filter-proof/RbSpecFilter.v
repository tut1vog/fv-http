(** * ngx_http_request_body_filter: the contract

    The dispatch on [r->headers_in.chunked]: with the flag set, the
    contract of ngx_http_request_body_chunked_filter ([filter_ck_spec]);
    with it clear, the contract of ngx_http_request_body_length_filter
    ([filter_len_spec]).  The precondition and postcondition are the
    callee's, with the flag added. *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import RbLib SpecChunked VerifLib RbModel RbModelChunked ngx_http_request_body_filters
  RbDefs RbChainLib RbSpecChunked RbSpecLength.
Local Open Scope logic.

Section Spec.
Variable ST : val -> val -> mpred.
Variable PASSED : val -> mpred.

Definition filter_ck_spec :=
 DECLARE _ngx_http_request_body_filter
  WITH gv : globals, r : val, rv : rq, x : rbs, c : cfg, cx : ctx3,
       hasin : bool, inl : val, shl : share, bufp : val, cb : cbuf,
       base : val, s : list byte, pos : Z, en : Z,
       fp : val, h : list ev, g : gname
  PRE [ tptr treq, tptr tchain ]
    PROP (q_chk rv <> 0;
          rq_ok rv; cfg_ok c; q_rb rv <> nullval; isptr (q_rb rv);
          rb_rest x = -1 \/ 0 <= rb_rest x <= MAXOFF;
          rb_rest x <> -1 -> cwf (cst_of (fst (fst cx))) (snd (fst cx)) /\
                             fst (fst cx) = cst_code (cst_of (fst (fst cx))) /\
                             0 <= q_cln rv;
          0 <= rb_recv x;
          hasin = true -> rb_rest x <> 0;
          inl = (if hasin then inl else nullval);
          hasin = true -> readable_share shl /\ isptr base /\
            0 <= pos <= Zlength s /\ 0 < Zlength s /\ Zlength s <= en /\
            b_pos cb = offset_val pos base /\ b_last cb = offset_val (Zlength s) base /\
            b_end cb = offset_val en base /\ en <= Ptrofs.max_unsigned /\
            rb_recv x + Zlength s <= MAXOFF /\
            (if rb_rest x =? -1 then 0 else q_cln rv) + Zlength s + 1048576 <= MAXOFF;
          lbs h <= 1; rb_rest x <> 0 -> lbs h = 0)
    PARAMS (r; inl) GLOBALS (gv)
    SEP (data_at Tsh treq (rq_val rv) r; data_at Tsh trb (rb_val x) (q_rb rv);
         if rb_rest x =? -1 then emp else data_at Tsh tctx (ctx_val (fst (fst cx)) (snd (fst cx)) (snd cx)) (rb_ch x);
         ST (rb_free x) (rb_busy x);
         inrep hasin inl shl bufp cb pos base (Zlength s) (Some s);
         CFG gv rv c; ghost_var gsh1 h g;
         data_at Ers (tptr tfilter) fp (gv _ngx_http_top_request_body_filter);
         func_ptr' (filter_pt_spec ST PASSED) fp)
  POST [ tlong ]
    EX rc : Z, EX cln' : Z, EX lc' : Z, EX rest' : Z, EX recv' : Z, EX ch' : val,
    EX c' : option ctx3, EX pos' : Z, EX s' : option (list byte), EX h' : list ev,
    EX f' : val, EX bz' : val,
    PROP (cpost (c_cmbs c) (c_lchb c) (q_nb rv) base (b_end cb) (gv _ngx_http_rb_tag) hasin
                s pos (rb_rest x) (rb_recv x) (q_cln rv) (q_lc rv) (rb_ch x) cx h
                rc cln' lc' rest' recv' ch' c' pos' s' h')
    RETURN (vl rc)
    SEP (data_at Tsh treq (rq_val (set_lc (set_cln rv cln') lc')) r;
         data_at Tsh trb (rb_val (mkrb rest' recv' f' bz' ch')) (q_rb rv);
         ctxrep ch' c'; ST f' bz';
         inrep hasin inl shl bufp cb pos' base (Zlength s) s';
         CFG gv rv c; ghost_var gsh1 h' g;
         data_at Ers (tptr tfilter) fp (gv _ngx_http_top_request_body_filter);
         TT).

Definition filter_len_spec :=
 DECLARE _ngx_http_request_body_filter
  WITH gv : globals, r : val, shl : share, shm : share, L : list ib, rv : rq, rbv : rbs,
       fp : val, h : list ev, g : gname
  PRE [ tptr treq, tptr tchain ]
    PROP (q_chk rv = 0;
          readable_share shl; readable_share shm; rq_ok rv; isptr (q_rb rv);
          (rb_rest rbv = -1 /\ 0 <= q_cln rv) \/ 0 <= rb_rest rbv;
          rb_rest rbv <= Int64.max_signed; Int64.min_signed <= rb_recv rbv <= Int64.max_signed;
          Forall ib_ok L;
          rb_rest rbv <> 0 -> lbs h = 0; lbs h <= 1)
    PARAMS (r; inext L) GLOBALS (gv)
    SEP (data_at Tsh treq (rq_val rv) r; data_at Tsh trb (rb_val rbv) (q_rb rv);
         ST (rb_free rbv) (rb_busy rbv);
         ilseg shl L nullval; ibufs (ipos0 L); mems shm (imem L);
         data_at Ers (tptr tfilter) fp (gv _ngx_http_top_request_body_filter);
         func_ptr' (filter_pt_spec ST PASSED) fp; ghost_var gsh1 h g)
  POST [ tlong ]
    EX rc : Z, EX k : Z, EX f' : val, EX bz' : val, EX m' : list (list byte), EX J : list olink,
    PROP (0 <= k <= Zlength (louts rv rbv L gv);
          k < Zlength (louts rv rbv L gv) -> rc = NGX_HTTP_INTERNAL_SERVER_ERROR;
          k = Zlength (louts rv rbv L gv) -> J = [] /\ (rc = NGX_OK \/ 300 <= rc <= Int64.max_signed) /\
            map (@Zlength byte) m' = map (fun x => Zlength (snd x)) (imem L))
    RETURN (vl rc)
    SEP (data_at Tsh treq (rq_val rv) r;
         data_at Tsh trb (rb_val (mkrb (lrestk rv rbv L gv k) (rb_recv rbv) f' bz' (rb_ch rbv))) (q_rb rv);
         ST f' bz';
         ilseg shl L nullval; ibufs (lposk rv rbv L gv k);
         mems shm (if k =? Zlength (louts rv rbv L gv) then combine (map fst (imem L)) m' else imem L);
         ochain J (onext J);
         data_at Ers (tptr tfilter) fp (gv _ngx_http_top_request_body_filter);
         func_ptr' (filter_pt_spec ST PASSED) fp;
         ghost_var gsh1 (h ++ ltrace (louts rv rbv L gv) (imem L) k rc) g).

End Spec.
