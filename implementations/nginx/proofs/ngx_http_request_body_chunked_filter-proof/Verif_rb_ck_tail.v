(** * ngx_http_request_body_chunked_filter: the next filter and the end *)
Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import RbLib SpecChunked VerifLib RbModel RbModelChunked ngx_http_request_body_filters
  RbDefs RbSpecDiscard RbSpecChunked Verif_rb_ck_defs.
Local Open Scope logic.

Section P.
Variable ST : val -> val -> mpred.
Variable PASSED : val -> mpred.
Context {Espec : OracleKind}.

Lemma ochain_ptr' L p : ochain L p |-- !! is_pointer_or_null p.
Proof. destruct L as [|x L]; simpl; entailer!. Qed.

Lemma tail_part a vout L ll sB h1 rest' recv' cln' lc' ch' cv' pos' f :
  Forall (fun x => buf_ok (o_buf x)) L -> lbs h1 + count_lb (map o_buf L) <= 1 ->
  Zlength sB = Zlength (a_s a) -> isptr (q_rb (a_rv a)) -> rq_ok (a_rv a) ->
  (forall rc, rc = NGX_OK \/ 300 <= rc <= Int64.max_signed ->
     cpost (a_cmbs a) (a_lchb a) (q_nb (a_rv a)) (a_base a) (b_end (a_cb a)) (a_tag a) (a_hasin a)
           (a_s a) (a_pos a) (rb_rest (a_x a)) (rb_recv (a_x a)) (q_cln (a_rv a)) (q_lc (a_rv a))
           (rb_ch (a_x a)) (a_cx a) (a_h a)
           rc cln' lc' rest' recv' ch' (Some cv') pos' None
           (h1 ++ [ECall (map o_buf L) (tmem a sB) rc; EUpd])) ->
  semax (Delta_ck ST PASSED) (TAILPRE ST PASSED a vout L ll sB h1 rest' recv' cln' lc' ch' cv' pos' f)
    otail (RETck ST a).
Proof.
  intros HL Hlb HsB Hrbp Hrq Hk. unfold TAILPRE, otail, Delta_ck, RETck, POSTck.
  abbreviate_semax.
  sep_apply (oseg_close L vout ll). Intros hv.
  assert (Em : inrep (a_hasin a) (a_in a) (a_shl a) (a_bufp a) (a_cb a) pos' (a_base a) (Zlength (a_s a)) (Some sB)
     = (if a_hasin a then data_at (a_shl a) tchain (a_bufp a, nullval) (a_in a) *
          data_at Tsh tbuf (buf_val (set_pos (a_cb a) (offset_val pos' (a_base a)))) (a_bufp a) else emp) *
       mems Tsh (tmem a sB)).
  { unfold inrep, tmem. destruct (a_hasin a); simpl; rewrite ?HsB; apply pred_ext; cancel. }
  rewrite Em. Intros.
  assert_PROP (is_pointer_or_null hv) by (sep_apply (ochain_ptr' L hv); entailer!).
  forward. forward.
  forward_call (a_r a, hv, set_lc (set_cln (a_rv a) cln') lc', mkrb rest' recv' f (rb_busy (a_x a)) ch',
                L, tmem a sB, Tsh, h1, a_g a).
  { cbn [rb_free rb_busy]. cancel. }
  Intros vret. destruct vret as [[rc f3] m']. cbn [fst snd] in *.
  match goal with H : rc = NGX_OK \/ _ |- _ => rename H into Hrc end.
  match goal with H : map (@Zlength byte) m' = _ |- _ => rename H into Hm' end.
  forward.
  unfold rb_val, set_free, rq_val, set_lc, set_cln. cbn [rb_rest rb_recv rb_free rb_busy rb_ch q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc].
  assert (Hpool : is_pointer_or_null (q_pool (a_rv a))) by apply Hrq.
  forward.
  assert_PROP (field_compatible trb [] (q_rb (a_rv a))) as Hfc by entailer!.
  rewrite rb_split. unfold rbrest. rewrite (field_at_data_at _ trb (DOT _busy)). Intros.
  forward_call (q_pool (a_rv a), field_address trb (DOT _free) (q_rb (a_rv a)),
                field_address trb (DOT _busy) (q_rb (a_rv a)), vout, a_gv a _ngx_http_rb_tag,
                f3, rb_busy (a_x a), hv, h1 ++ [ECall (map o_buf L) (tmem a sB) rc], a_g a).
  Intros vret. destruct vret as [f4 bz4]. cbn [fst snd].
  forward.
  Exists rc cln' lc' rest' recv' ch' (Some cv') pos' (@None (list byte))
    (h1 ++ [ECall (map o_buf L) (tmem a sB) rc; EUpd]) f4 bz4.
  unfold rq_val, set_lc, set_cln, rb_val. cbn [q_srv q_loc q_pool q_cln q_chk q_rb q_nb q_lc rb_rest rb_recv rb_free rb_busy rb_ch].
  rewrite rb_split. unfold rbrest. rewrite (field_at_data_at _ trb (DOT _busy)).
  rewrite <- app_assoc. simpl app.
  entailer!.
  unfold inrep, tmem in *. destruct (a_hasin a).
  - destruct m' as [|s' [|s'' m']]; simpl in Hm'; try discriminate.
    injection Hm' as Hs'. simpl. Exists s'. rewrite Hs', HsB. entailer!.
  - simpl. cancel.
Qed.
End P.
