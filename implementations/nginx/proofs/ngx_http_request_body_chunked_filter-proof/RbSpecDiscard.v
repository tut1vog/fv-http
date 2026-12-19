(** * ngx_http_discard_request_body_filter: the contract

    [b->pos .. b->last] is the readable byte array [buf .. buf + |s|) from
    offset [pos] ([0 < |s|], so that a pointer comparison on an empty
    buffer is defined: nginx passes r->header_in, whose request line lies
    before pos, or its own discard buffer with n > 0 bytes).
    For a chunked body, [r->request_body] is NULL or holds the parser state
    left by an earlier call ([cwf]); for a Content-Length body the count
    is not negative (the callers return before calling otherwise:
    src/http/ngx_http_request_body.c:670-672 (1.31.10), and the count only
    goes down to 0). *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import SpecChunked VerifLib RbModel ngx_http_request_body_filters RbDefs.
Local Open Scope logic.

(** The request body and its parser state, if any: [(rb, (state, size, length))]. *)
Definition rbrep (rbp : val) (o : option (rbs * (Z * Z * val))) : mpred :=
  match o with
  | None => emp
  | Some (x, (st, sz, len)) =>
      data_at Tsh trb (rb_val x) rbp * data_at Tsh tctx (ctx_val st sz len) (rb_ch x)
  end.

(** A request body allocated when the parser state's allocation failed:
    left to the pool. *)
Definition leakrep (lk : option val) : mpred :=
  match lk with
  | None => emp
  | Some p => data_at Tsh trb (rb_val (mkrb 0 0 nullval nullval nullval)) p
  end.

(** The chunked case once the parser state is there: the loop's outcome
    ([dfinal]) gives the result, [b->pos], [content_length_n] and the new
    parser state. *)
Definition dchunk (s : list byte) (pos : Z) (x : rbs) (q : cst) (sz : Z) (len : val)
    (cln lchb : Z) (rc pos' cln' : Z) (o' : option (rbs * (Z * Z * val))) : Prop :=
  match dfinal s pos q sz len with
  | DDone p sz1 len1 => rc = NGX_OK /\ pos' = p /\ cln' = 0 /\ o' = Some (x, (0, sz1, len1))
  | DAgain p q1 sz1 len1 =>
      rc = NGX_OK /\ pos' = p /\ (exists l, len1 = vl l /\ cln' = Z.max l lchb) /\
      o' = Some (x, (cst_code q1, sz1, len1))
  | DInval st p sz1 len1 =>
      rc = NGX_HTTP_BAD_REQUEST /\ pos' = p /\ cln' = cln /\ o' = Some (x, (st, sz1, len1))
  | DFuel => False
  end.

Definition dpost (chk cln : Z) (s : list byte) (pos : Z) (rbp : val)
    (o : option (rbs * (Z * Z * val))) (lchb : Z) (h : list ev)
    (rc pos' cln' : Z) (rbp' : val) (o' : option (rbs * (Z * Z * val)))
    (lk : option val) (h' : list ev) : Prop :=
  if chk =? 0 then
    rc = NGX_OK /\ pos' = pos + Z.min (Zlength s - pos) cln /\
    cln' = cln - Z.min (Zlength s - pos) cln /\ rbp' = rbp /\ o' = o /\ lk = None /\ h' = h
  else
    match o with
    | Some (x, (st, sz, len)) =>
        rbp' = rbp /\ lk = None /\ h' = h /\ dchunk s pos x (cst_of st) sz len cln lchb rc pos' cln' o'
    | None =>
        (h' = h ++ [EAlloc false] /\ rc = NGX_HTTP_INTERNAL_SERVER_ERROR /\ pos' = pos /\
         cln' = cln /\ rbp' = rbp /\ o' = None /\ lk = None) \/
        (h' = h ++ [EAlloc true; EAlloc false] /\ rc = NGX_HTTP_INTERNAL_SERVER_ERROR /\
         pos' = pos /\ cln' = cln /\ rbp' = rbp /\ o' = None /\ exists p, lk = Some p) \/
        (h' = h ++ [EAlloc true; EAlloc true] /\ lk = None /\ rbp' <> nullval /\
         exists chp, dchunk s pos (mkrb 0 0 nullval nullval chp) CStart 0 (vl 0) cln lchb rc pos' cln' o')
    end.

Definition discard_spec :=
 DECLARE _ngx_http_discard_request_body_filter
  WITH gv : globals, r : val, b : val, shb : share, shs : share, buf : val,
       s : list byte, pos : Z, cb : cbuf, rv : rq, c : cfg,
       o : option (rbs * (Z * Z * val)), h : list ev, g : gname
  PRE [ tptr treq, tptr tbuf ]
    PROP (writable_share shb; readable_share shs; rq_ok rv; cfg_ok c;
          0 <= pos <= Zlength s; 0 < Zlength s; Zlength s <= Int64.max_signed;
          b_pos cb = offset_val pos buf; b_last cb = offset_val (Zlength s) buf;
          q_chk rv = 0 -> 0 <= q_cln rv /\ o = None;
          q_chk rv <> 0 ->
            (q_rb rv = nullval /\ o = None) \/
            (exists x st sz len, o = Some (x, (st, sz, len)) /\ q_rb rv <> nullval /\
               cwf (cst_of st) sz /\ st = cst_code (cst_of st)))
    PARAMS (r; b) GLOBALS (gv)
    SEP (data_at Tsh treq (rq_val rv) r; data_at shb tbuf (buf_val cb) b;
         data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) buf;
         rbrep (q_rb rv) o; CFG gv rv c; ghost_var gsh1 h g)
  POST [ tlong ]
    EX rc : Z, EX pos' : Z, EX cln' : Z, EX rbp' : val,
    EX o' : option (rbs * (Z * Z * val)), EX lk : option val, EX h' : list ev,
    PROP (dpost (q_chk rv) (q_cln rv) s pos (q_rb rv) o (c_lchb c) h rc pos' cln' rbp' o' lk h')
    RETURN (vl rc)
    SEP (data_at Tsh treq (rq_val (set_rb (set_cln rv cln') rbp')) r;
         data_at shb tbuf (buf_val (set_pos cb (offset_val pos' buf))) b;
         data_at shs (tarray tuchar (Zlength s)) (map Vubyte s) buf;
         rbrep rbp' o'; leakrep lk; CFG gv rv c; ghost_var gsh1 h' g).

(** ** Rewriting helpers *)

Lemma opt_pos_eq (R : result) (pos : Z) (buf : val) :
  match r_pos R with Some k => offset_val k buf | None => offset_val pos buf end
  = offset_val (opos R pos) buf.
Proof. unfold opos. destruct (r_pos R); reflexivity. Qed.

Lemma opt_l_state (R : result) (q : cst) :
  opt_l (r_state R) (vl (cst_code q)) = vl (ost_code R q).
Proof. unfold ost_code. destruct (r_state R); reflexivity. Qed.

Lemma opt_l_len (R : result) (len : val) : opt_l (r_length R) len = olen R len.
Proof. unfold olen. destruct (r_length R); reflexivity. Qed.

Lemma res_of_pc s pos q sz : res_of s pos 0 q sz = pc s pos q sz.
Proof. reflexivity. Qed.

Lemma set_pos_same cb v : b_pos cb = v -> set_pos cb v = cb.
Proof. destruct cb; simpl; intros ->; reflexivity. Qed.

Lemma set_rb_cln_same rv : set_rb (set_cln rv (q_cln rv)) (q_rb rv) = rv.
Proof. destruct rv; reflexivity. Qed.

Lemma ost_code_ost (R : result) q c :
  r_state R = Some (cst_code c) -> ost_code R q = cst_code (ost R q).
Proof. unfold ost_code, ost. intros ->. rewrite cst_of_code. reflexivity. Qed.

Lemma set_rb_same rv : set_rb rv (q_rb rv) = rv.
Proof. destruct rv; reflexivity. Qed.

(** The chunked case of [dpost] from the loop's outcome. *)
Lemma dpost_chunk chk cln s pos rbp o lchb h x q0 sz0 len0 h1 rbp1 rc pos' cln' o' :
  chk <> 0 -> rbp1 <> nullval ->
  (o = None /\ h1 = h ++ [EAlloc true; EAlloc true] /\
   x = mkrb 0 0 nullval nullval (rb_ch x) /\ q0 = CStart /\ sz0 = 0 /\ len0 = vl 0) \/
  (o = Some (x, (cst_code q0, sz0, len0)) /\ rbp1 = rbp /\ h1 = h) ->
  dchunk s pos x q0 sz0 len0 cln lchb rc pos' cln' o' ->
  dpost chk cln s pos rbp o lchb h rc pos' cln' rbp1 o' None h1.
Proof.
  intros Hc Hn Hcase Hd. unfold dpost. rewrite (proj2 (Z.eqb_neq _ _) Hc).
  destruct Hcase as [(-> & -> & Ex & -> & -> & ->)|(-> & -> & ->)].
  - right; right. split; [auto|]. split; [auto|]. split; [auto|].
    exists (rb_ch x). rewrite <- Ex. exact Hd.
  - rewrite cst_of_code. auto.
Qed.

Lemma set_cln_same rv : set_cln rv (q_cln rv) = rv.
Proof. destruct rv; reflexivity. Qed.

Ltac int64_neq :=
  match goal with
  | H : Int64.eq _ _ = _ |- _ => vm_compute in H; discriminate H
  | H : Int64.repr _ = _ |- _ => apply (f_equal Int64.signed) in H; vm_compute in H; discriminate H
  | H : Int64.repr _ <> _ |- _ => apply H; vm_compute; reflexivity
  end.
