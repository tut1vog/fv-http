(** * ngx_http_request_body_chunked_filter: the contract

    The input chain is NULL or one link ([hasin]) whose buffer covers the
    writable byte array [base .. base + |s|), [b->pos] at offset [pos],
    [b->last] at [|s|], [b->end] at [en >= |s|].  A chain of more links is
    outside this contract: after the last chunk of the first buffer the loop
    goes on parsing the next buffer as a new body (see NOTES.md); for the
    same reason the body must not have ended ([rb->rest = 0 -> in = NULL]).

    The bytes received and the data decoded are counted in [off_t]:
    [received + |s|] and [content_length_n + |s| + 1048576] fit
    ([post-no-overflow] holds under this precondition only). *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import SpecChunked VerifLib RbModel RbModelChunked ngx_http_request_body_filters RbDefs.
Local Open Scope logic.

(** An output data buffer [(st, l)] over the array at [base]. *)
Definition dbuf (base endv tag : val) (nb : Z) (o : Z * Z) : cbuf :=
  mkbuf (offset_val (fst o) base) (offset_val (snd o) base) (vl 0) (vl 0) (offset_val (fst o) base) endv tag nullval nullval (vi 1) (vi 0) (vi 0) (vi 0) (vi 0) (vi nb) (vi 0) (vi 0) (vi 0) (vi 0) (vi 0) (vi 0).

(** The state the filter starts the walk with. *)
Definition kstart (s : list byte) (pos : Z) (q : cst) (sz : Z) (len : val) (cln : Z)
    (orc : list bool) : ck :=
  mkck s pos q sz len cln None [] orc [] false.

Definition kst (o : kout) : ck :=
  match o with
  | KDone st | KAgain st | K413 st | K400 st | K500 st => st
  | KFuel => kstart [] 0 CStart 0 (vl 0) 0 []
  end.

(** The parser state and request body after the call: [(state, size, length)]. *)
Definition ctx3 := (Z * Z * val)%type.

(** What one call does, after the parser state is there ([q0, sz0, len0],
    [cln0], [rest0]: as left by an earlier call or just initialised):
    [rc], the request's [content_length_n] and [lingering_close], the
    body's [rest] and [received], the parser state (its [state] code is
    given only where the filter goes on), [b->pos], the bytes of the
    array (unless the next filter got them), the allocation outcomes, and
    whether the next filter was called with which buffers. *)
Definition kpost (cmbs lchb nb : Z) (base endv tag : val) (hasin : bool)
    (s : list byte) (pos : Z) (q0 : cst) (sz0 : Z) (len0 : val) (cln0 rest0 recv0 lc0 : Z)
    (rc cln' lc' rest' recv' : Z) (c' : option ctx3) (pos' : Z) (s' : option (list byte))
    (evs : list bool) (call : option (list cbuf * list (val * list byte))) : Prop :=
  if hasin then
    exists orc,
    let o := kfinal cmbs (kstart s pos q0 sz0 len0 cln0 orc) in
    let st := kst o in
    o <> KFuel /\ evs = k_ev st /\ pos' = k_pos st /\ cln' = k_cln st /\
    match o with
    | K413 _ => rc = NGX_HTTP_REQUEST_ENTITY_TOO_LARGE /\ lc' = 1 /\ rest' = rest0 /\
                recv' = recv0 /\ c' = Some (cst_code (k_q st), k_sz st, k_len st) /\
                s' = Some (k_s st) /\ call = None
    | K400 _ => rc = NGX_HTTP_BAD_REQUEST /\ lc' = lc0 /\ rest' = rest0 /\ recv' = recv0 /\
                c' = None /\ s' = Some (k_s st) /\ call = None
    | K500 _ => rc = NGX_HTTP_INTERNAL_SERVER_ERROR /\ lc' = lc0 /\
                rest' = (if k_done st then 0 else rest0) /\ recv' = recv0 /\
                c' = None /\ s' = Some (k_s st) /\ call = None
    | _ =>
        lc' = lc0 /\ recv' = recv0 + (k_pos st - pos) /\
        (match o with
         | KDone _ => rest' = 0 /\ c' = Some (0, k_sz st, k_len st)
         | _ => (exists l, k_len st = vl l /\ rest' = Z.max l lchb) /\
                c' = Some (cst_code (k_q st), k_sz st, k_len st)
         end) /\
        let bufs := map (dbuf base endv tag nb) (k_outs st) ++
                    (match o with KDone _ => [lastbuf] | _ => [] end) in
        if recv' / 8 >? cln' + 1048576 then
          rc = NGX_HTTP_BAD_REQUEST /\ s' = Some (k_s st) /\ call = None
        else s' = None /\ call = Some (bufs, [(base, k_s st)])
    end
  else
    evs = [] /\ pos' = pos /\ cln' = cln0 /\ lc' = lc0 /\ rest' = rest0 /\ recv' = recv0 /\
    c' = Some (cst_code q0, sz0, len0) /\ s' = None /\ call = Some ([], []).

(** The whole call, from the entry state: on the first call ([rest = -1])
    the parser state is allocated first. *)
Definition cpost (cmbs lchb nb : Z) (base endv tag : val) (hasin : bool)
    (s : list byte) (pos : Z) (rest recv cln lc : Z) (ch : val) (c : ctx3) (h : list ev)
    (rc cln' lc' rest' recv' : Z) (ch' : val) (c' : option ctx3) (pos' : Z)
    (s' : option (list byte)) (h' : list ev) : Prop :=
  (rest = -1 /\ h' = h ++ [EAlloc false] /\ rc = NGX_HTTP_INTERNAL_SERVER_ERROR /\
   ch' = nullval /\ c' = None /\ cln' = cln /\ lc' = lc /\ rest' = rest /\ recv' = recv /\
   pos' = pos /\ s' = Some s) \/
  exists evs call,
  (if rest =? -1 then ch' <> nullval else ch' = ch) /\
  let '(st, sz, len) := c in
  let '(q0, sz0, len0, cln0, rest0, ev0) :=
     if rest =? -1 then (CStart, 0, vl 0, 0, lchb, [EAlloc true])
     else (cst_of st, sz, len, cln, rest, []) in
  kpost cmbs lchb nb base endv tag hasin s pos q0 sz0 len0 cln0 rest0 recv lc
        rc cln' lc' rest' recv' c' pos' s' evs call /\
  match call with
  | None => h' = h ++ ev0 ++ map EAlloc evs
  | Some (bs, m) =>
      (rc = NGX_OK \/ 300 <= rc <= Int64.max_signed) /\
      h' = h ++ ev0 ++ map EAlloc evs ++ [ECall bs m rc; EUpd]
  end.

Definition ctxrep (ch : val) (c : option ctx3) : mpred :=
  match c with
  | None => EX st : Z, EX sz : Z, EX len : val,
            if eq_dec ch nullval then emp else data_at Tsh tctx (ctx_val st sz len) ch
  | Some (st, sz, len) => data_at Tsh tctx (ctx_val st sz len) ch
  end.

(** The input link, if any; the array's bytes [s'] ([None]: any bytes of
    the same length, as the next filter left them). *)
Definition inrep (hasin : bool) (inl : val) (shl : share) (bufp : val) (cb : cbuf) (pos : Z)
    (base : val) (n : Z) (s' : option (list byte)) : mpred :=
  if hasin then
    data_at shl tchain (bufp, nullval) inl *
    data_at Tsh tbuf (buf_val (set_pos cb (offset_val pos base))) bufp *
    match s' with
    | Some s => data_at Tsh (tarray tuchar n) (map Vubyte s) base
    | None => EX s : list byte, !! (Zlength s = n) && data_at Tsh (tarray tuchar n) (map Vubyte s) base
    end
  else emp.

Section Spec.
Variable ST : val -> val -> mpred.
Variable PASSED : val -> mpred.

Definition chunked_filter_spec :=
 DECLARE _ngx_http_request_body_chunked_filter
  WITH gv : globals, r : val, rv : rq, x : rbs, c : cfg, cx : ctx3,
       hasin : bool, inl : val, shl : share, bufp : val, cb : cbuf,
       base : val, s : list byte, pos : Z, en : Z,
       fp : val, h : list ev, g : gname
  PRE [ tptr treq, tptr tchain ]
    PROP (rq_ok rv; cfg_ok c; q_rb rv <> nullval; isptr (q_rb rv);
          rb_rest x = -1 \/ 0 <= rb_rest x <= MAXOFF;
          rb_rest x <> -1 -> cwf (cst_of (fst (fst cx))) (snd (fst cx)) /\
                             fst (fst cx) = cst_code (cst_of (fst (fst cx))) /\
                             0 <= q_cln rv;
          0 <= rb_recv x;
          (* one link at most, and none once the body has ended *)
          hasin = true -> rb_rest x <> 0;
          inl = (if hasin then inl else nullval);
          hasin = true -> readable_share shl /\ isptr base /\
            0 <= pos <= Zlength s /\ 0 < Zlength s /\ Zlength s <= en /\
            b_pos cb = offset_val pos base /\ b_last cb = offset_val (Zlength s) base /\
            b_end cb = offset_val en base /\ en <= Ptrofs.max_unsigned /\
            rb_recv x + Zlength s <= MAXOFF /\
            (if rb_rest x =? -1 then 0 else q_cln rv) + Zlength s + 1048576 <= MAXOFF;
          (* at most one last_buf over the request *)
          lbs h <= 1; rb_rest x <> 0 -> lbs h = 0)
    PARAMS (r; inl) GLOBALS (gv)
    SEP (rq_at rv r; data_at Tsh trb (rb_val x) (q_rb rv);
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
    SEP (rq_at (set_lc (set_cln rv cln') lc') r;
         data_at Tsh trb (rb_val (mkrb rest' recv' f' bz' ch')) (q_rb rv);
         ctxrep ch' c'; ST f' bz';
         inrep hasin inl shl bufp cb pos' base (Zlength s) s';
         CFG gv rv c; ghost_var gsh1 h' g;
         data_at Ers (tptr tfilter) fp (gv _ngx_http_top_request_body_filter);
         TT).

End Spec.
