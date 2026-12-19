(** * ngx_http_request_body_chunked_filter: the parts of the proof

    The function's arguments, its postcondition, the statements of the
    loops, their invariants, and lemmas on the chain being built. *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import RbLib SpecChunked VerifLib RbModel RbModelChunked ngx_http_request_body_filters
  RbDefs RbSpecChunked.
Local Open Scope logic.

Record cka : Type := mkcka {
  a_gv : globals; a_r : val; a_rv : rq; a_x : rbs; a_c : cfg; a_cx : ctx3;
  a_hasin : bool; a_in : val; a_shl : share; a_bufp : val; a_cb : cbuf;
  a_base : val; a_s : list byte; a_pos : Z; a_en : Z; a_fp : val; a_h : list ev; a_g : gname }.

Definition a_tag (a : cka) : val := a_gv a _ngx_http_rb_tag.
Definition a_cmbs (a : cka) : Z := c_cmbs (a_c a).
Definition a_lchb (a : cka) : Z := c_lchb (a_c a).

(** The data buffers of the chain being built: links and buffers [ps],
    contents [outs]. *)
Definition olinks (a : cka) (ps : list (val * val)) (outs : list (Z * Z)) : list olink :=
  map (fun x => mkol (fst (fst x)) (snd (fst x))
                     (dbuf (a_base a) (b_end (a_cb a)) (a_tag a) (q_nb (a_rv a)) (snd x)))
      (combine ps outs).

Fixpoint rgts (n : nat) (s : statement) : statement :=
  match n, s with
  | O, _ => s
  | S n, Ssequence _ b => rgts n b
  | _, _ => Sskip
  end.
Definition hd (s : statement) : statement := match s with Ssequence a _ => a | _ => s end.

Definition sfx4 : statement :=
  Eval cbv beta iota delta [rgts fn_body f_ngx_http_request_body_chunked_filter] in
  rgts 4 (fn_body f_ngx_http_request_body_chunked_filter).
Definition oloop : statement :=
  Eval cbv beta iota delta [sfx4] in match sfx4 with Ssequence (Ssequence _ l) _ => l | _ => Sskip end.
Definition otail : statement :=
  Eval cbv beta iota delta [sfx4] in match sfx4 with Ssequence _ t => t | _ => Sskip end.
Definition obody : statement :=
  Eval cbv beta iota delta [oloop] in match oloop with Sloop b _ => b | _ => Sskip end.
Definition iloop : statement := Eval cbv beta iota delta [obody rgts hd] in hd (rgts 3 obody).
Definition ibody : statement := Eval cbv beta iota delta [iloop] in match iloop with Sloop b _ => b | _ => Sskip end.

Lemma iloop_eq : iloop = Sloop ibody Sskip.
Proof. reflexivity. Qed.

Section Defs.
Variable ST : val -> val -> mpred.
Variable PASSED : val -> mpred.

Definition Gprog : funspecs := [parse_chunked_spec; pcalloc_spec; memset_spec; memmove_spec;
  get_free_buf_spec ST; update_chains_spec ST PASSED].

Definition Delta_ck : tycontext :=
  func_tycontext f_ngx_http_request_body_chunked_filter Vprog Gprog nil.

Definition POSTck (a : cka) : environ -> mpred :=
  (EX rc : Z, EX cln' : Z, EX lc' : Z, EX rest' : Z, EX recv' : Z, EX ch' : val,
   EX c' : option ctx3, EX pos' : Z, EX s' : option (list byte), EX h' : list ev,
   EX f' : val, EX bz' : val,
   PROP (cpost (a_cmbs a) (a_lchb a) (q_nb (a_rv a)) (a_base a) (b_end (a_cb a)) (a_tag a) (a_hasin a)
               (a_s a) (a_pos a) (rb_rest (a_x a)) (rb_recv (a_x a)) (q_cln (a_rv a)) (q_lc (a_rv a))
               (rb_ch (a_x a)) (a_cx a) (a_h a)
               rc cln' lc' rest' recv' ch' c' pos' s' h')
   RETURN (vl rc)
   SEP (data_at Tsh treq (rq_val (set_lc (set_cln (a_rv a) cln') lc')) (a_r a);
        data_at Tsh trb (rb_val (mkrb rest' recv' f' bz' ch')) (q_rb (a_rv a));
        ctxrep ch' c'; ST f' bz';
        inrep (a_hasin a) (a_in a) (a_shl a) (a_bufp a) (a_cb a) pos' (a_base a) (Zlength (a_s a)) s';
        CFG (a_gv a) (a_rv a) (a_c a); ghost_var gsh1 h' (a_g a);
        data_at Ers (tptr tfilter) (a_fp a) (a_gv a _ngx_http_top_request_body_filter);
        TT))%argsassert.

Definition RETck (a : cka) : ret_assert :=
  frame_ret_assert (function_body_ret_assert tlong (POSTck a))
                   (stackframe_of f_ngx_http_request_body_chunked_filter).

(** The state once the parser state is there: [ch], the walk's start
    ([q0, sz0, len0, cln0]), [rb->rest] and the record so far [h1]. *)
Record ini : Type := mkini {
  i_ch : val; i_q0 : cst; i_sz0 : Z; i_len0 : val; i_cln0 : Z; i_rest0 : Z; i_ev0 : list ev }.

Definition i_start (a : cka) (i : ini) (o : list bool) : ck :=
  kstart (a_s a) (a_pos a) (i_q0 i) (i_sz0 i) (i_len0 i) (i_cln0 i) o.

(** The facts of the walk's state the loop keeps. *)
Definition kfacts (a : cka) (i : ini) (st : ck) (ps : list (val * val)) (bv : val) : Prop :=
  (forall o, kfinal (a_cmbs a) (i_start a i (k_ev st ++ o)) = kfinal (a_cmbs a) (with_or st o)) /\
  kok st /\ kbok st /\ Zlength (k_s st) = Zlength (a_s a) /\ Zlength ps = Zlength (k_outs st) /\
  (k_b st = None -> bv = nullval) /\
  (forall bl, k_b st = Some bl -> exists pinit lp oinit st0,
     ps = pinit ++ [(lp, bv)] /\ k_outs st = oinit ++ [(st0, bl)]) /\
  outs_ok (a_pos a) (Zlength (a_s a)) (k_outs st) /\
  a_pos a <= k_pos st /\ 0 <= k_cln st <= i_cln0 i + (k_pos st - a_pos a) /\
  k_done st = false.

(** The inner loop's invariant. *)
Definition IINV (a : cka) (i : ini) (vout : val) : environ -> mpred :=
  (EX st : ck, EX f : val, EX ps : list (val * val), EX ll : val, EX bv : val,
   PROP (kfacts a i st ps bv)
   LOCAL (temp _b bv; temp _p (offset_val (a_pos a) (a_base a)); temp _cl (a_in a); temp _ll ll;
          temp _rb (q_rb (a_rv a)); lvar _out (tptr tchain) vout; gvars (a_gv a);
          temp _r (a_r a); temp _in (a_in a))
   SEP (oseg (olinks a ps (k_outs st)) vout ll; data_at Tsh (tptr tchain) nullval ll;
        data_at Tsh treq (rq_val (set_cln (a_rv a) (k_cln st))) (a_r a);
        data_at Tsh trb (rb_val (mkrb (i_rest0 i) (rb_recv (a_x a)) f (rb_busy (a_x a)) (i_ch i)))
          (q_rb (a_rv a));
        data_at Tsh tctx (ctx_val (cst_code (k_q st)) (k_sz st) (k_len st)) (i_ch i);
        ST f (rb_busy (a_x a));
        data_at (a_shl a) tchain (a_bufp a, nullval) (a_in a);
        data_at Tsh tbuf (buf_val (set_pos (a_cb a) (offset_val (k_pos st) (a_base a)))) (a_bufp a);
        data_at Tsh (tarray tuchar (Zlength (a_s a))) (map Vubyte (k_s st)) (a_base a);
        CFG (a_gv a) (a_rv a) (a_c a); ghost_var gsh1 (a_h a ++ i_ev0 i ++ map EAlloc (k_ev st)) (a_g a);
        data_at Ers (tptr tfilter) (a_fp a) (a_gv a _ngx_http_top_request_body_filter);
        func_ptr' (filter_pt_spec ST PASSED) (a_fp a)))%assert.

(** After the inner loop: [NGX_DONE] (with the end-of-body link) or
    [NGX_AGAIN]. *)
Definition IBRK (a : cka) (i : ini) (vout : val) : environ -> mpred :=
  (EX st : ck, EX f : val, EX ps : list (val * val), EX ll : val, EX dn : option (val * val),
   EX rest' : Z, EX stc : Z,
   PROP (kfinal (a_cmbs a) (i_start a i (k_ev st)) =
           (match dn with Some _ => KDone st | None => KAgain st end);
         0 <= k_pos st <= Zlength (k_s st); Zlength (k_s st) = Zlength (a_s a); Zlength ps = Zlength (k_outs st);
         outs_ok (a_pos a) (Zlength (a_s a)) (k_outs st);
         a_pos a <= k_pos st; 0 <= k_cln st <= i_cln0 i + (k_pos st - a_pos a);
         match dn with
         | Some _ => rest' = 0 /\ stc = 0
         | None => (exists l, k_len st = vl l /\ rest' = Z.max l (a_lchb a)) /\ stc = cst_code (k_q st)
         end)
   LOCAL (temp _p (offset_val (a_pos a) (a_base a)); temp _cl (a_in a);
          temp _rb (q_rb (a_rv a)); lvar _out (tptr tchain) vout; gvars (a_gv a);
          temp _r (a_r a); temp _in (a_in a))
   SEP (oseg (olinks a ps (k_outs st) ++
              match dn with Some (l, bp) => [mkol l bp lastbuf] | None => [] end) vout ll;
        data_at Tsh (tptr tchain) nullval ll;
        data_at Tsh treq (rq_val (set_cln (a_rv a) (k_cln st))) (a_r a);
        data_at Tsh trb (rb_val (mkrb rest' (rb_recv (a_x a)) f (rb_busy (a_x a)) (i_ch i)))
          (q_rb (a_rv a));
        data_at Tsh tctx (ctx_val stc (k_sz st) (k_len st)) (i_ch i);
        ST f (rb_busy (a_x a));
        data_at (a_shl a) tchain (a_bufp a, nullval) (a_in a);
        data_at Tsh tbuf (buf_val (set_pos (a_cb a) (offset_val (k_pos st) (a_base a)))) (a_bufp a);
        data_at Tsh (tarray tuchar (Zlength (a_s a))) (map Vubyte (k_s st)) (a_base a);
        CFG (a_gv a) (a_rv a) (a_c a); ghost_var gsh1 (a_h a ++ i_ev0 i ++ map EAlloc (k_ev st)) (a_g a);
        data_at Ers (tptr tfilter) (a_fp a) (a_gv a _ngx_http_top_request_body_filter);
        func_ptr' (filter_pt_spec ST PASSED) (a_fp a)))%assert.

(** The inner loop body's exits. *)
Definition IRET (a : cka) (i : ini) (vout : val) : ret_assert :=
  loop1_ret_assert (IINV a i vout) (overridePost (IBRK a i vout) (RETck a)).

End Defs.

(** ** The chain being built *)

Lemma oseg_snoc l x pa ll :
  oseg (l ++ [x]) pa ll =
  EX mid : val, !! (ll = field_address tchain (DOT _next) (o_link x)) &&
    (oseg l pa mid * data_at Tsh (tptr tchain) (o_link x) mid *
     field_at Tsh tchain (DOT _buf) (o_bufp x) (o_link x) *
     data_at Tsh tbuf (buf_val (o_buf x)) (o_bufp x)).
Proof.
  revert pa. induction l as [|y l IH]; intros pa; simpl.
  - apply pred_ext.
    + Exists pa. entailer!.
    + Intros mid. subst. entailer!.
  - rewrite IH. apply pred_ext.
    + Intros mid. Exists mid. entailer!.
    + Intros mid. Exists mid. entailer!.
Qed.

Lemma oseg_push l x pa ll :
  oseg l pa ll * data_at Tsh (tptr tchain) (o_link x) ll *
  field_at Tsh tchain (DOT _buf) (o_bufp x) (o_link x) *
  data_at Tsh tbuf (buf_val (o_buf x)) (o_bufp x)
  |-- oseg (l ++ [x]) pa (field_address tchain (DOT _next) (o_link x)).
Proof. rewrite oseg_snoc. Exists ll. entailer!. Qed.

(** The chain closed by the [NULL] in its last cell. *)
Lemma oseg_close l pa ll :
  oseg l pa ll * data_at Tsh (tptr tchain) nullval ll |--
  EX hv : val, data_at Tsh (tptr tchain) hv pa * ochain l hv.
Proof.
  revert pa. induction l as [|x l IH]; intros pa; simpl.
  - Intros. subst. Exists nullval. entailer!.
  - sep_apply (IH (field_address tchain (DOT _next) (o_link x))). Intros hv.
    Exists (o_link x). entailer!.
    unfold_data_at (data_at _ tchain _ (o_link x)).
    rewrite (field_at_data_at _ tchain (DOT _next)).
    destruct l as [|y l]; simpl ochain at 1.
    + Intros. subst. simpl. entailer!.
    + Intros. subst hv. simpl. entailer!.
Qed.

(** The first cell, for the end of the function. *)
Lemma oseg_cell l pa ll v :
  oseg l pa ll * data_at Tsh (tptr tchain) v ll |-- data_at_ Tsh (tptr tchain) pa * TT.
Proof.
  destruct l as [|x l]; simpl.
  - Intros. subst. cancel.
  - cancel.
Qed.

(** What the proof of the loops uses of the arguments. *)
Definition aok (a : cka) (i : ini) : Prop :=
  rq_ok (a_rv a) /\ cfg_ok (a_c a) /\ isptr (q_rb (a_rv a)) /\ isptr (i_ch i) /\
  readable_share (a_shl a) /\ isptr (a_base a) /\ isptr (a_in a) /\
  0 <= a_pos a <= Zlength (a_s a) /\ 0 < Zlength (a_s a) /\ Zlength (a_s a) <= a_en a /\
  b_last (a_cb a) = offset_val (Zlength (a_s a)) (a_base a) /\
  b_end (a_cb a) = offset_val (a_en a) (a_base a) /\ a_en a <= Ptrofs.max_unsigned /\
  0 <= rb_recv (a_x a) /\ rb_recv (a_x a) + Zlength (a_s a) <= MAXOFF /\
  0 <= i_cln0 i /\ i_cln0 i + Zlength (a_s a) + 1048576 <= MAXOFF /\
  cwf (i_q0 i) (i_sz0 i).

(** [&rb->free] for [ngx_chain_get_free_buf] and [ngx_chain_update_chains]. *)
Definition rbrest (vr vc bz ch p : val) : mpred :=
  field_at Tsh trb (DOT _rest) vr p * field_at Tsh trb (DOT _received) vc p *
  field_at Tsh trb (DOT _busy) bz p * field_at Tsh trb (DOT _chunked) ch p.

Lemma rb_split vr vc f bz ch p :
  data_at Tsh trb (vr, (vc, (f, (bz, ch)))) p =
  data_at Tsh (tptr tchain) f (field_address trb (DOT _free) p) * rbrest vr vc bz ch p.
Proof.
  unfold rbrest. unfold_data_at (data_at _ trb _ _).
  rewrite (field_at_data_at _ trb (DOT _free)).
  apply pred_ext; cancel.
Qed.

Lemma chain_split bp n tl :
  data_at Tsh tchain (bp, n) tl =
  field_at Tsh tchain (DOT _buf) bp tl * data_at Tsh (tptr tchain) n (field_address tchain (DOT _next) tl).
Proof.
  unfold_data_at (data_at _ tchain _ _).
  rewrite (field_at_data_at _ tchain (DOT _next)). reflexivity.
Qed.

(** How the walk's start comes from the arguments. *)
Definition ini_ok (a : cka) (i : ini) : Prop :=
  (rb_rest (a_x a) = -1 /\ i_ch i <> nullval /\ i_q0 i = CStart /\ i_sz0 i = 0 /\
   i_len0 i = vl 0 /\ i_cln0 i = 0 /\ i_rest0 i = a_lchb a /\ i_ev0 i = [EAlloc true]) \/
  (rb_rest (a_x a) <> -1 /\ i_ch i = rb_ch (a_x a) /\ i_q0 i = cst_of (fst (fst (a_cx a))) /\
   i_sz0 i = snd (fst (a_cx a)) /\ i_len0 i = snd (a_cx a) /\ i_cln0 i = q_cln (a_rv a) /\
   i_rest0 i = rb_rest (a_x a) /\ i_ev0 i = []).

(** [cpost] from what [kpost] says once the walk's start is known. *)
Lemma cpost_ini a i rc cln' lc' rest' recv' c' pos' s' evs call h' :
  ini_ok a i ->
  kpost (a_cmbs a) (a_lchb a) (q_nb (a_rv a)) (a_base a) (b_end (a_cb a)) (a_tag a) (a_hasin a)
        (a_s a) (a_pos a) (i_q0 i) (i_sz0 i) (i_len0 i) (i_cln0 i) (i_rest0 i)
        (rb_recv (a_x a)) (q_lc (a_rv a))
        rc cln' lc' rest' recv' c' pos' s' evs call ->
  match call with
  | None => h' = a_h a ++ i_ev0 i ++ map EAlloc evs
  | Some (bs, m) =>
      (rc = NGX_OK \/ 300 <= rc <= Int64.max_signed) /\
      h' = a_h a ++ i_ev0 i ++ map EAlloc evs ++ [ECall bs m rc; EUpd]
  end ->
  cpost (a_cmbs a) (a_lchb a) (q_nb (a_rv a)) (a_base a) (b_end (a_cb a)) (a_tag a) (a_hasin a)
        (a_s a) (a_pos a) (rb_rest (a_x a)) (rb_recv (a_x a)) (q_cln (a_rv a)) (q_lc (a_rv a))
        (rb_ch (a_x a)) (a_cx a) (a_h a)
        rc cln' lc' rest' recv' (i_ch i) c' pos' s' h'.
Proof.
  intros Hi Hk Hc. unfold cpost. right. exists evs, call.
  destruct (a_cx a) as [[st sz] len] eqn:Ecx.
  destruct Hi as [(E & Hch & Eq & Esz & El & Ec & Er & Ee)|(E & Hch & Eq & Esz & El & Ec & Er & Ee)];
    rewrite Eq, Esz, El, Ec, Er in Hk; rewrite Ee in Hc.
  - rewrite E. simpl. simpl in Hc. split; [auto|]. split; [exact Hk|].
    destruct call as [[bs m]|]; exact Hc.
  - rewrite (proj2 (Z.eqb_neq _ _) E). rewrite Ecx in Hk. simpl in Hk, Hc |- *.
    split; [auto|]. split; [exact Hk|]. destruct call as [[bs m]|]; exact Hc.
Qed.

(** The walk's outcome as [kpost] states it, for an exit inside the loop. *)
Lemma kpost_early a i st rc lc' rest' c' :
  a_hasin a = true ->
  kfinal (a_cmbs a) (i_start a i (k_ev st)) = K413 st /\ rc = NGX_HTTP_REQUEST_ENTITY_TOO_LARGE /\
    lc' = 1 /\ rest' = i_rest0 i /\ c' = Some (cst_code (k_q st), k_sz st, k_len st) \/
  kfinal (a_cmbs a) (i_start a i (k_ev st)) = K400 st /\ rc = NGX_HTTP_BAD_REQUEST /\
    lc' = q_lc (a_rv a) /\ rest' = i_rest0 i /\ c' = None \/
  kfinal (a_cmbs a) (i_start a i (k_ev st)) = K500 st /\ rc = NGX_HTTP_INTERNAL_SERVER_ERROR /\
    lc' = q_lc (a_rv a) /\ rest' = (if k_done st then 0 else i_rest0 i) /\ c' = None ->
  kpost (a_cmbs a) (a_lchb a) (q_nb (a_rv a)) (a_base a) (b_end (a_cb a)) (a_tag a) (a_hasin a)
        (a_s a) (a_pos a) (i_q0 i) (i_sz0 i) (i_len0 i) (i_cln0 i) (i_rest0 i)
        (rb_recv (a_x a)) (q_lc (a_rv a))
        rc (k_cln st) lc' rest' (rb_recv (a_x a)) c' (k_pos st) (Some (k_s st)) (k_ev st) None.
Proof.
  intros Hh H. unfold kpost. rewrite Hh. exists (k_ev st). unfold i_start in H.
  destruct H as [(E & -> & -> & -> & ->)|[(E & -> & -> & -> & ->)|(E & -> & -> & -> & ->)]];
    rewrite E; simpl; repeat split; auto; discriminate.
Qed.

(** ** After an [NGX_OK] *)

Definition okstmt : statement :=
  Eval cbv beta iota delta [ibody rgts hd] in
  match hd (rgts 2 ibody) with Sifthenelse _ t _ => t | _ => Sskip end.

Definition kfinal_ok (cmbs : Z) (st : ck) : kout :=
  match k_ok cmbs st with
  | None => K413 st
  | Some (inl (inl st2)) => kfinal cmbs st2
  | Some (inl (inr st2)) => kfinal cmbs st2
  | Some (inr st2) => K500 st2
  end.

Definition okfacts (a : cka) (i : ini) (st : ck) (ps : list (val * val)) (bv : val) : Prop :=
  (forall o, kfinal (a_cmbs a) (i_start a i (k_ev st ++ o)) = kfinal_ok (a_cmbs a) (with_or st o)) /\
  a_pos a <= k_pos st < Zlength (a_s a) /\ k_q st = CData /\ 0 < k_sz st <= MAXOFF /\
  (exists l, k_len st = vl l /\ 1 <= l <= MAXOFF) /\
  kbok st /\ Zlength (k_s st) = Zlength (a_s a) /\ Zlength ps = Zlength (k_outs st) /\
  (k_b st = None -> bv = nullval) /\
  (forall bl, k_b st = Some bl -> exists pinit lp oinit st0,
     ps = pinit ++ [(lp, bv)] /\ k_outs st = oinit ++ [(st0, bl)]) /\
  outs_ok (a_pos a) (Zlength (a_s a)) (k_outs st) /\
  0 <= k_cln st <= i_cln0 i + (k_pos st - a_pos a) /\ k_done st = false.

Section OK.
Variable ST : val -> val -> mpred.
Variable PASSED : val -> mpred.

Definition OKPRE (a : cka) (i : ini) (vout : val) (st : ck) (f : val) (ps : list (val * val))
    (ll bv : val) : environ -> mpred :=
  (PROP ()
   LOCAL (temp _b bv; temp _p (offset_val (a_pos a) (a_base a)); temp _cl (a_in a); temp _ll ll;
          temp _rb (q_rb (a_rv a)); lvar _out (tptr tchain) vout; gvars (a_gv a);
          temp _r (a_r a); temp _in (a_in a))
   SEP (oseg (olinks a ps (k_outs st)) vout ll; data_at Tsh (tptr tchain) nullval ll;
        data_at Tsh treq (rq_val (set_cln (a_rv a) (k_cln st))) (a_r a);
        data_at Tsh trb (rb_val (mkrb (i_rest0 i) (rb_recv (a_x a)) f (rb_busy (a_x a)) (i_ch i)))
          (q_rb (a_rv a));
        data_at Tsh tctx (ctx_val (cst_code (k_q st)) (k_sz st) (k_len st)) (i_ch i);
        ST f (rb_busy (a_x a));
        data_at (a_shl a) tchain (a_bufp a, nullval) (a_in a);
        data_at Tsh tbuf (buf_val (set_pos (a_cb a) (offset_val (k_pos st) (a_base a)))) (a_bufp a);
        data_at Tsh (tarray tuchar (Zlength (a_s a))) (map Vubyte (k_s st)) (a_base a);
        CFG (a_gv a) (a_rv a) (a_c a); ghost_var gsh1 (a_h a ++ i_ev0 i ++ map EAlloc (k_ev st)) (a_g a);
        data_at Ers (tptr tfilter) (a_fp a) (a_gv a _ngx_http_top_request_body_filter);
        func_ptr' (filter_pt_spec ST PASSED) (a_fp a)))%assert.
End OK.

(** ** Integer helpers *)

Lemma lt_sub_bool x y z :
  Int64.min_signed <= x <= Int64.max_signed -> Int64.min_signed <= y <= Int64.max_signed ->
  Int64.min_signed <= z <= Int64.max_signed -> Int64.min_signed <= x - y <= Int64.max_signed ->
  Int64.cmp Clt (Int64.sub (Int64.repr x) (Int64.repr y)) (Int64.repr z) = (x - y <? z).
Proof.
  intros. unfold Int64.cmp, Int64.lt. rewrite Int64.sub_signed.
  rewrite (Int64.signed_repr x), (Int64.signed_repr y) by lia. rewrite !Int64.signed_repr by lia. destruct (zlt (x - y) z); symmetry; [apply Z.ltb_lt | apply Z.ltb_ge]; lia.
Qed.

Lemma lt_bool x z :
  Int64.min_signed <= x <= Int64.max_signed -> Int64.min_signed <= z <= Int64.max_signed ->
  Int64.lt (Int64.repr x) (Int64.repr z) = (x <? z).
Proof.
  intros. unfold Int64.lt. rewrite !Int64.signed_repr by lia.
  destruct (zlt x z); symmetry; [apply Z.ltb_lt | apply Z.ltb_ge]; lia.
Qed.

Lemma eq_bool x z :
  Int64.min_signed <= x <= Int64.max_signed -> Int64.min_signed <= z <= Int64.max_signed ->
  Int64.eq (Int64.repr x) (Int64.repr z) = (x =? z).
Proof.
  intros. destruct (Z.eqb_spec x z).
  - subst. apply Int64.eq_true.
  - apply Int64.eq_false. intro E. apply (f_equal Int64.signed) in E.
    rewrite !Int64.signed_repr in E by lia. contradiction.
Qed.

Lemma repr64_inj x y :
  Int64.min_signed <= x <= Int64.max_signed -> Int64.min_signed <= y <= Int64.max_signed ->
  Int64.repr x = Int64.repr y -> x = y.
Proof. intros. apply (f_equal Int64.signed) in H1. rewrite !Int64.signed_repr in H1 by lia. auto. Qed.

Ltac zero64 H := change Int64.zero with (Int64.repr 0) in H; apply repr64_inj in H; [|rep_lia|rep_lia].

Lemma olinks_app a p1 p2 o1 o2 :
  Zlength p1 = Zlength o1 -> olinks a (p1 ++ p2) (o1 ++ o2) = olinks a p1 o1 ++ olinks a p2 o2.
Proof.
  intros E. unfold olinks. rewrite combine_app.
  - apply map_app.
  - rewrite !Zlength_correct in E. lia.
Qed.

Definition ipstmt : statement :=
  Eval cbv beta iota delta [okstmt rgts hd] in
  match hd (rgts 1 (hd (rgts 2 okstmt))) with Sifthenelse _ t _ => t | _ => Sskip end.
Definition takestmt : statement := Eval cbv beta iota delta [okstmt rgts] in rgts 3 okstmt.

Lemma k_take_with_or st o1 o2 o' : k_take (with_or st o1) o' = k_take (with_or st o2) o'.
Proof. reflexivity. Qed.

(** The facts both ways on (in place, a new buffer) keep. *)
Definition okcommon (a : cka) (i : ini) (st : ck) (ps : list (val * val)) : Prop :=
  a_pos a <= k_pos st < Zlength (a_s a) /\ k_q st = CData /\ 0 < k_sz st <= MAXOFF /\
  (exists l, k_len st = vl l /\ 1 <= l <= MAXOFF) /\
  kbok st /\ Zlength (k_s st) = Zlength (a_s a) /\ Zlength ps = Zlength (k_outs st) /\
  outs_ok (a_pos a) (Zlength (a_s a)) (k_outs st) /\
  0 <= k_cln st <= i_cln0 i + (k_pos st - a_pos a) /\ k_done st = false.

Definition takefacts (a : cka) (i : ini) (st : ck) (ps : list (val * val)) : Prop :=
  (forall o, kfinal (a_cmbs a) (i_start a i (k_ev st ++ o)) =
     let (al, o') := alloc o in
     if al then kfinal (a_cmbs a) (k_take (with_or st o) o') else K500 (k_fail (with_or st o) o')) /\
  okcommon a i st ps.

Definition ipfacts (a : cka) (i : ini) (st : ck) (ps : list (val * val)) (bl : Z) : Prop :=
  (forall o, kfinal (a_cmbs a) (i_start a i (k_ev st ++ o)) = kfinal (a_cmbs a) (with_or (k_inplace st bl) o)) /\
  okcommon a i st ps /\ k_b st = Some bl /\ k_sz st <= 128 /\ k_sz st <= Zlength (a_s a) - k_pos st.

Section TP.
Variable ST : val -> val -> mpred.
Variable PASSED : val -> mpred.

(** Before [ngx_chain_get_free_buf] for a new data buffer. *)
Definition TAKEPRE (a : cka) (i : ini) (vout : val) (st : ck) (f : val) (ps : list (val * val))
    (ll : val) : environ -> mpred :=
  (PROP ()
   LOCAL (temp _p (offset_val (a_pos a) (a_base a)); temp _cl (a_in a); temp _ll ll;
          temp _rb (q_rb (a_rv a)); lvar _out (tptr tchain) vout; gvars (a_gv a);
          temp _r (a_r a); temp _in (a_in a))
   SEP (oseg (olinks a ps (k_outs st)) vout ll; data_at Tsh (tptr tchain) nullval ll;
        data_at Tsh treq (rq_val (set_cln (a_rv a) (k_cln st))) (a_r a);
        data_at Tsh trb (rb_val (mkrb (i_rest0 i) (rb_recv (a_x a)) f (rb_busy (a_x a)) (i_ch i)))
          (q_rb (a_rv a));
        data_at Tsh tctx (ctx_val (cst_code (k_q st)) (k_sz st) (k_len st)) (i_ch i);
        ST f (rb_busy (a_x a));
        data_at (a_shl a) tchain (a_bufp a, nullval) (a_in a);
        data_at Tsh tbuf (buf_val (set_pos (a_cb a) (offset_val (k_pos st) (a_base a)))) (a_bufp a);
        data_at Tsh (tarray tuchar (Zlength (a_s a))) (map Vubyte (k_s st)) (a_base a);
        CFG (a_gv a) (a_rv a) (a_c a); ghost_var gsh1 (a_h a ++ i_ev0 i ++ map EAlloc (k_ev st)) (a_g a);
        data_at Ers (tptr tfilter) (a_fp a) (a_gv a _ngx_http_top_request_body_filter);
        func_ptr' (filter_pt_spec ST PASSED) (a_fp a)))%assert.

(** Before moving a small chunk down: the last data buffer [bv] apart. *)
Definition IPPRE (a : cka) (i : ini) (vout : val) (st : ck) (f : val) (pinit : list (val * val))
    (oinit : list (Z * Z)) (lp bv mid : val) (st0 bl : Z) : environ -> mpred :=
  (PROP ()
   LOCAL (temp _b bv; temp _p (offset_val (a_pos a) (a_base a)); temp _cl (a_in a);
          temp _ll (field_address tchain (DOT _next) lp);
          temp _rb (q_rb (a_rv a)); lvar _out (tptr tchain) vout; gvars (a_gv a);
          temp _r (a_r a); temp _in (a_in a))
   SEP (oseg (olinks a pinit oinit) vout mid; data_at Tsh (tptr tchain) lp mid;
        field_at Tsh tchain (DOT _buf) bv lp;
        data_at Tsh tbuf (buf_val (dbuf (a_base a) (b_end (a_cb a)) (a_tag a) (q_nb (a_rv a)) (st0, bl))) bv;
        data_at Tsh (tptr tchain) nullval (field_address tchain (DOT _next) lp);
        data_at Tsh treq (rq_val (set_cln (a_rv a) (k_cln st))) (a_r a);
        data_at Tsh trb (rb_val (mkrb (i_rest0 i) (rb_recv (a_x a)) f (rb_busy (a_x a)) (i_ch i)))
          (q_rb (a_rv a));
        data_at Tsh tctx (ctx_val (cst_code (k_q st)) (k_sz st) (k_len st)) (i_ch i);
        ST f (rb_busy (a_x a));
        data_at (a_shl a) tchain (a_bufp a, nullval) (a_in a);
        data_at Tsh tbuf (buf_val (set_pos (a_cb a) (offset_val (k_pos st) (a_base a)))) (a_bufp a);
        data_at Tsh (tarray tuchar (Zlength (a_s a))) (map Vubyte (k_s st)) (a_base a);
        CFG (a_gv a) (a_rv a) (a_c a); ghost_var gsh1 (a_h a ++ i_ev0 i ++ map EAlloc (k_ev st)) (a_g a);
        data_at Ers (tptr tfilter) (a_fp a) (a_gv a _ngx_http_top_request_body_filter);
        func_ptr' (filter_pt_spec ST PASSED) (a_fp a)))%assert.
End TP.

Lemma eval_sub_offsets bb bo x y :
  eval_binop Osub (tptr tuchar) (tptr tuchar)
    (Vptr bb (Ptrofs.add bo (Ptrofs.repr x))) (Vptr bb (Ptrofs.add bo (Ptrofs.repr y)))
  = Vlong (Int64.repr (x - y)).
Proof. unfold eval_binop, force_val2. apply sub_offsets. Qed.

Lemma eval_sub_offval p x y : isptr p ->
  eval_binop Osub (tptr tuchar) (tptr tuchar) (offset_val x p) (offset_val y p) = Vlong (Int64.repr (x - y)).
Proof. destruct p; try contradiction. intros _. simpl offset_val. apply eval_sub_offsets. Qed.

Lemma sameblock_offval p x y : isptr p -> is_true (sameblock (offset_val x p) (offset_val y p)).
Proof.
  destruct p; try contradiction. intros _. simpl. unfold is_true, sameblock.
  destruct (peq b b); [reflexivity|congruence].
Qed.

Lemma kfinal_ok_ip cmbs st o bl :
  andb (negb (cmbs =? 0)) (cmbs - k_cln st <? k_sz st) = false -> k_b st = Some bl ->
  andb (k_sz st <=? 128) (k_sz st <=? Zlength (k_s st) - k_pos st) = true ->
  kfinal_ok cmbs (with_or st o) = kfinal cmbs (with_or (k_inplace st bl) o).
Proof.
  intros H1 H2 H3. unfold kfinal_ok, k_ok. cbn [with_or k_cln k_sz k_b k_s k_pos].
  rewrite H1, H2, H3. reflexivity.
Qed.

Lemma kfinal_ok_take cmbs st o :
  andb (negb (cmbs =? 0)) (cmbs - k_cln st <? k_sz st) = false ->
  (k_b st = None \/ andb (k_sz st <=? 128) (k_sz st <=? Zlength (k_s st) - k_pos st) = false) ->
  kfinal_ok cmbs (with_or st o) =
    let (al, o') := alloc o in
    if al then kfinal cmbs (k_take (with_or st o) o') else K500 (k_fail (with_or st o) o').
Proof.
  intros H1 H2. unfold kfinal_ok, k_ok. cbn [with_or k_cln k_sz k_b k_s k_pos k_or].
  rewrite H1. destruct H2 as [H2|H2].
  - rewrite H2. destruct (alloc o) as [[|] o']; reflexivity.
  - destruct (k_b st); [rewrite H2|]; destruct (alloc o) as [[|] o']; reflexivity.
Qed.

Lemma take_kfacts a i st ps tl bp :
  0 <= a_pos a -> takefacts a i st ps -> kfacts a i (k_take st []) (ps ++ [(tl, bp)]) bp.
Proof.
  intros H0 [KI (Kp & Kq & Ksz & (l & Kl & Hl) & Kb & Ks & Kps & Kouts & Kcln & Kd)].
  set (k := if Zlength (k_s st) - k_pos st >? k_sz st then k_sz st else Zlength (k_s st) - k_pos st).
  assert (Hk : 1 <= k <= Zlength (k_s st) - k_pos st /\ k <= k_sz st).
  { subst k. destruct (Z.gtb_spec (Zlength (k_s st) - k_pos st) (k_sz st)); lia. }
  unfold kfacts, k_take. cbv zeta. fold k. cbn [k_s k_pos k_q k_sz k_len k_cln k_b k_outs k_or k_ev k_done].
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]].
  - intro o. rewrite <- app_assoc. rewrite KI. reflexivity.
  - unfold kok; cbn. split; [lia|]. apply cwf_data_taken. lia.
  - unfold kbok; cbn. intros bl E. injection E as <-. lia.
  - exact Ks.
  - rewrite !Zlength_app, Kps. reflexivity.
  - discriminate.
  - intros bl E. injection E as <-. exists ps, tl, (k_outs st), (k_pos st). auto.
  - unfold outs_ok in *. apply Forall_app. split; auto. constructor; [|constructor]. cbn. lia.
  - lia.
  - lia.
  - auto.
Qed.

Lemma sub_offval p x y : isptr p ->
  force_val (sem_binary_operation' Osub (tptr tuchar) (tptr tuchar) (offset_val x p) (offset_val y p))
  = Vlong (Int64.repr (x - y)).
Proof. destruct p; try contradiction. intros _. simpl offset_val. apply sub_offsets. Qed.

Lemma add_ptr_long p x n : isptr p ->
  force_val (sem_add_ptr_long tuchar (offset_val x p) (Vlong (Int64.repr n))) = offset_val (x + n) p.
Proof.
  destruct p; try contradiction. intros _. unfold sem_add_ptr_long. simpl.
  unfold sizeof; simpl. f_equal. apply ptrofs_add_long.
Qed.

Lemma add_ptr_vl p x n : isptr p ->
  force_val (sem_add_ptr_long tuchar (offset_val x p) (vl n)) = offset_val (x + n) p.
Proof. apply add_ptr_long. Qed.

Lemma k_take_gt st o :
  Zlength (k_s st) - k_pos st > k_sz st ->
  k_take st o = mkck (k_s st) (k_pos st + k_sz st) CData 0 (k_len st) (k_cln st + k_sz st)
    (Some (k_pos st + k_sz st)) (k_outs st ++ [(k_pos st, k_pos st + k_sz st)]) o
    (k_ev st ++ [true]) (k_done st).
Proof.
  intros H. unfold k_take. cbv zeta. rewrite (proj2 (Z.gtb_lt _ _)) by lia. f_equal. lia.
Qed.

Lemma k_take_le st o :
  Zlength (k_s st) - k_pos st <= k_sz st ->
  k_take st o = mkck (k_s st) (Zlength (k_s st)) CData (k_sz st - (Zlength (k_s st) - k_pos st)) (k_len st)
    (k_cln st + (Zlength (k_s st) - k_pos st))
    (Some (Zlength (k_s st))) (k_outs st ++ [(k_pos st, Zlength (k_s st))]) o
    (k_ev st ++ [true]) (k_done st).
Proof.
  intros H. unfold k_take. cbv zeta.
  destruct (Z.gtb_spec (Zlength (k_s st) - k_pos st) (k_sz st)); [lia|].
  replace (k_pos st + (Zlength (k_s st) - k_pos st)) with (Zlength (k_s st)) by lia. reflexivity.
Qed.

(** ** Moving a chunk down *)

Lemma move_0 {A} {d : Inhabitant A} (s : list A) k j :
  0 <= k <= Zlength s -> 0 <= j <= Zlength s -> move s k j 0 = s.
Proof. intros. unfold move. rewrite Z.add_0_r, Z.add_0_r. list_solve. Qed.

Lemma move_step {A} {d : Inhabitant A} (s : list A) k j n :
  0 <= k <= j -> 0 <= n -> j + n + 1 <= Zlength s ->
  upd_Znth (k + n) (move s k j n) (Znth (j + n) s) = move s k j (n + 1).
Proof. intros. unfold move. list_solve. Qed.

Lemma Znth_move_src {A} {d : Inhabitant A} (s : list A) k j n :
  0 <= k <= j -> 0 <= n -> j + n < Zlength s ->
  Znth (j + n) (move s k j n) = Znth (j + n) s.
Proof. intros. unfold move. list_solve. Qed.

Lemma map_move {A B} (f : A -> B) (s : list A) k j n :
  0 <= k -> 0 <= j -> 0 <= n -> k + n <= Zlength s -> j + n <= Zlength s ->
  map f (move s k j n) = move (map f s) k j n.
Proof. intros. unfold move. rewrite !map_app, !sublist_map. rewrite Zlength_map. reflexivity. Qed.

Lemma set_last_snoc init (x : Z * Z) l : set_last (init ++ [x]) l = init ++ [(fst x, l)].
Proof.
  unfold set_last. rewrite rev_app_distr. simpl. destruct x. rewrite rev_involutive. reflexivity.
Qed.

Lemma ip_kfacts a i st pinit lp bv oinit st0 bl :
  0 <= a_pos a -> ipfacts a i st (pinit ++ [(lp, bv)]) bl -> k_outs st = oinit ++ [(st0, bl)] ->
  kfacts a i (k_inplace st bl) (pinit ++ [(lp, bv)]) bv.
Proof.
  intros H0 [KI ((Kp & Kq & Ksz & (l & Kl & Hl) & Kb & Ks & Kps & Kouts & Kcln & Kd) & Eb & H128 & Hav)] Eo.
  pose proof (Kb bl Eb) as Hbl.
  assert (Hst0 : a_pos a <= st0 <= bl /\ bl <= Zlength (a_s a)).
  { unfold outs_ok in Kouts. rewrite Eo in Kouts. apply Forall_app in Kouts as [_ K].
    inversion K; subst. cbn in *. lia. }
  unfold kfacts, k_inplace. cbn [k_s k_pos k_q k_sz k_len k_cln k_b k_outs k_or k_ev k_done].
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]].
  - intro o. rewrite KI. reflexivity.
  - unfold kok; cbn [k_s k_pos k_q k_sz]. rewrite Zlength_move by lia. split; [lia|]. apply cwf_data_taken. unfold MAXOFF; lia.
  - unfold kbok; cbn. intros bl' E. injection E as <-. lia.
  - rewrite Zlength_move by lia. exact Ks.
  - rewrite Eo, set_last_snoc. rewrite Kps, Eo, !Zlength_app. reflexivity.
  - discriminate.
  - intros bl' E. injection E as <-. exists pinit, lp, oinit, st0. rewrite Eo, set_last_snoc. auto.
  - rewrite Eo, set_last_snoc. unfold outs_ok in *. rewrite Eo in Kouts. apply Forall_app in Kouts as [K1 _].
    apply Forall_app. split; auto. constructor; [|constructor]. cbn. lia.
  - lia.
  - lia.
  - auto.
Qed.

Lemma add_ptr_int1 p x : isptr p ->
  force_val (sem_add_ptr_int tuchar Signed (offset_val x p) (Vint (Int.repr 1))) = offset_val (x + 1) p.
Proof.
  destruct p; try contradiction. intros _. unfold sem_add_ptr_int. simpl.
  f_equal. rewrite Ptrofs.add_assoc. f_equal.
  replace (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.of_ints (Int.repr 1))) with (Ptrofs.repr 1) by reflexivity.
  apply ptrofs_add_repr.
Qed.

Lemma zext_ubyte (b : byte) : Vint (Int.zero_ext 8 (Int.repr (Byte.unsigned b))) = Vubyte b.
Proof.
  unfold Vubyte. f_equal. apply zero_ext_inrange.
  pose proof (Byte.unsigned_range_2 b). rewrite Int.unsigned_repr by rep_lia. simpl. rep_lia.
Qed.

(** ** One turn of the inner loop, by the parser's result *)

Lemma kfinal_pc cmbs st : kok st -> kbok st ->
  let R := pc (k_s st) (k_pos st) (k_q st) (k_sz st) in
  kfinal cmbs st =
   if r_rc R =? NGX_OK then kfinal_ok cmbs (k_parsed st R)
   else if r_rc R =? NGX_DONE then
     (let (al, o') := alloc (k_or st) in
      if al then KDone (k_end (k_parsed st R) o') else K500 (k_setdone (k_fail (k_parsed st R) o')))
   else if r_rc R =? NGX_AGAIN then KAgain (k_parsed st R) else K400 (k_parsed st R).
Proof.
  intros Hk Hb R. destruct (kfinal_step cmbs st Hk Hb) as [_ H]. unfold kstep in H. cbv zeta in H. fold R in H.
  destruct (r_rc R =? NGX_OK).
  - unfold kfinal_ok. destruct (k_ok cmbs (k_parsed st R)) as [[[?|?]|?]|]; exact H.
  - destruct (r_rc R =? NGX_DONE); [|destruct (r_rc R =? NGX_AGAIN); exact H].
    cbn [k_parsed k_or] in H. destruct (alloc (k_or st)) as [[|] o']; exact H.
Qed.

Definition donestmt : statement :=
  Eval cbv beta iota delta [ibody rgts hd] in
  match hd (rgts 3 ibody) with Sifthenelse _ t _ => t | _ => Sskip end.

Definition donefacts (a : cka) (i : ini) (st : ck) (ps : list (val * val)) : Prop :=
  (forall o, kfinal (a_cmbs a) (i_start a i (k_ev st ++ o)) =
     let (al, o') := alloc o in
     if al then KDone (k_end (with_or st o) o') else K500 (k_setdone (k_fail (with_or st o) o'))) /\
  0 <= k_pos st <= Zlength (k_s st) /\ Zlength (k_s st) = Zlength (a_s a) /\
  Zlength ps = Zlength (k_outs st) /\ outs_ok (a_pos a) (Zlength (a_s a)) (k_outs st) /\
  a_pos a <= k_pos st /\ 0 <= k_cln st <= i_cln0 i + (k_pos st - a_pos a) /\ k_done st = false.

Section DN.
Variable ST : val -> val -> mpred.
Variable PASSED : val -> mpred.

Definition DONEPRE (a : cka) (i : ini) (vout : val) (st : ck) (f : val) (ps : list (val * val))
    (ll : val) : environ -> mpred :=
  (PROP ()
   LOCAL (temp _p (offset_val (a_pos a) (a_base a)); temp _cl (a_in a); temp _ll ll;
          temp _rb (q_rb (a_rv a)); lvar _out (tptr tchain) vout; gvars (a_gv a);
          temp _r (a_r a); temp _in (a_in a))
   SEP (oseg (olinks a ps (k_outs st)) vout ll; data_at Tsh (tptr tchain) nullval ll;
        data_at Tsh treq (rq_val (set_cln (a_rv a) (k_cln st))) (a_r a);
        data_at Tsh trb (rb_val (mkrb (i_rest0 i) (rb_recv (a_x a)) f (rb_busy (a_x a)) (i_ch i)))
          (q_rb (a_rv a));
        data_at Tsh tctx (ctx_val 0 (k_sz st) (k_len st)) (i_ch i);
        ST f (rb_busy (a_x a));
        data_at (a_shl a) tchain (a_bufp a, nullval) (a_in a);
        data_at Tsh tbuf (buf_val (set_pos (a_cb a) (offset_val (k_pos st) (a_base a)))) (a_bufp a);
        data_at Tsh (tarray tuchar (Zlength (a_s a))) (map Vubyte (k_s st)) (a_base a);
        CFG (a_gv a) (a_rv a) (a_c a); ghost_var gsh1 (a_h a ++ i_ev0 i ++ map EAlloc (k_ev st)) (a_g a);
        data_at Ers (tptr tfilter) (a_fp a) (a_gv a _ngx_http_top_request_body_filter);
        func_ptr' (filter_pt_spec ST PASSED) (a_fp a)))%assert.
End DN.

(** ** After the inner loop, and the end of the function *)

Definition rcvstmt : statement := Eval cbv beta iota delta [obody rgts] in rgts 4 obody.

(** The memory passed to the next filter. *)
Definition tmem (a : cka) (sB : list byte) : list (val * list byte) :=
  if a_hasin a then [(a_base a, sB)] else [].

Lemma map_o_buf_olinks a ps outs :
  Zlength ps = Zlength outs ->
  map o_buf (olinks a ps outs) = map (dbuf (a_base a) (b_end (a_cb a)) (a_tag a) (q_nb (a_rv a))) outs.
Proof.
  revert outs. induction ps as [|p ps IH]; intros [|o outs] E; rewrite ?Zlength_correct in E; simpl in E |- *; auto; try lia.
  f_equal. apply IH. rewrite !Zlength_correct. lia.
Qed.

Section TL.
Variable ST : val -> val -> mpred.
Variable PASSED : val -> mpred.

(** After a turn of the outer loop: the received count updated and the
    framing overhead within its bound; [_cl] is [clv]. *)
Definition OAFT (a : cka) (i : ini) (vout clv : val) : environ -> mpred :=
  (EX st : ck, EX f : val, EX ps : list (val * val), EX ll : val, EX dn : option (val * val),
   EX rest' : Z, EX stc : Z,
   PROP (kfinal (a_cmbs a) (i_start a i (k_ev st)) =
           (match dn with Some _ => KDone st | None => KAgain st end);
         0 <= k_pos st <= Zlength (k_s st); Zlength (k_s st) = Zlength (a_s a);
         Zlength ps = Zlength (k_outs st);
         outs_ok (a_pos a) (Zlength (a_s a)) (k_outs st);
         a_pos a <= k_pos st; 0 <= k_cln st <= i_cln0 i + (k_pos st - a_pos a);
         match dn with
         | Some _ => rest' = 0 /\ stc = 0
         | None => (exists l, k_len st = vl l /\ rest' = Z.max l (a_lchb a)) /\ stc = cst_code (k_q st)
         end;
         (rb_recv (a_x a) + (k_pos st - a_pos a)) / 8 <= k_cln st + 1048576)
   LOCAL (temp _cl clv; temp _rb (q_rb (a_rv a)); lvar _out (tptr tchain) vout; gvars (a_gv a);
          temp _r (a_r a); temp _in (a_in a))
   SEP (oseg (olinks a ps (k_outs st) ++
              match dn with Some (l, bp) => [mkol l bp lastbuf] | None => [] end) vout ll;
        data_at Tsh (tptr tchain) nullval ll;
        data_at Tsh treq (rq_val (set_cln (a_rv a) (k_cln st))) (a_r a);
        data_at Tsh trb (rb_val (mkrb rest' (rb_recv (a_x a) + (k_pos st - a_pos a)) f (rb_busy (a_x a)) (i_ch i)))
          (q_rb (a_rv a));
        data_at Tsh tctx (ctx_val stc (k_sz st) (k_len st)) (i_ch i);
        ST f (rb_busy (a_x a));
        data_at (a_shl a) tchain (a_bufp a, nullval) (a_in a);
        data_at Tsh tbuf (buf_val (set_pos (a_cb a) (offset_val (k_pos st) (a_base a)))) (a_bufp a);
        data_at Tsh (tarray tuchar (Zlength (a_s a))) (map Vubyte (k_s st)) (a_base a);
        CFG (a_gv a) (a_rv a) (a_c a); ghost_var gsh1 (a_h a ++ i_ev0 i ++ map EAlloc (k_ev st)) (a_g a);
        data_at Ers (tptr tfilter) (a_fp a) (a_gv a _ngx_http_top_request_body_filter);
        func_ptr' (filter_pt_spec ST PASSED) (a_fp a)))%assert.

(** Before the call of the next filter. *)
Definition TAILPRE (a : cka) (vout : val) (L : list olink) (ll : val) (sB : list byte) (h1 : list ev)
    (rest' recv' cln' lc' : Z) (ch' : val) (cv' : ctx3) (pos' : Z) (f : val) : environ -> mpred :=
  (PROP ()
   LOCAL (temp _rb (q_rb (a_rv a)); lvar _out (tptr tchain) vout; gvars (a_gv a); temp _r (a_r a))
   SEP (oseg L vout ll; data_at Tsh (tptr tchain) nullval ll;
        data_at Tsh treq (rq_val (set_lc (set_cln (a_rv a) cln') lc')) (a_r a);
        data_at Tsh trb (rb_val (mkrb rest' recv' f (rb_busy (a_x a)) ch')) (q_rb (a_rv a));
        ctxrep ch' (Some cv'); ST f (rb_busy (a_x a));
        inrep (a_hasin a) (a_in a) (a_shl a) (a_bufp a) (a_cb a) pos' (a_base a) (Zlength (a_s a)) (Some sB);
        CFG (a_gv a) (a_rv a) (a_c a); ghost_var gsh1 h1 (a_g a);
        data_at Ers (tptr tfilter) (a_fp a) (a_gv a _ngx_http_top_request_body_filter);
        func_ptr' (filter_pt_spec ST PASSED) (a_fp a)))%assert.
End TL.
