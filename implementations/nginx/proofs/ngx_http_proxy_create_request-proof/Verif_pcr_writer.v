(** * IV178: the request nginx has assembled, as a chain of buffers

    [Verif_pcr_main.body_pcr] says what ngx_http_proxy_create_request
    leaves when it returns NGX_OK: a header buffer that holds
    [S.request], and links to copies of the client's body buffers.  It
    does not say what bytes those point to.  Here the caller also owns the
    data of the body buffers ([body_data]), and then the whole chain at
    [u->request_bufs] holds [SpecUpstream.bufs]: the header, and then the
    body's data, buffer by buffer ([req_chain]).

    - [reinit_data]: sending moves [b->pos]; ngx_http_upstream_reinit sets
      it to [b->start], and that is the same buffer because its data begin
      there.  Of the header buffer this is proved; of the client's buffers
      it is part of [body_data];
    - [ok_chain]: from the function's postcondition;
    - [body_pcr_writer]: so the function meets [writer_spec], its old
      contract with [body_data] in front and [req_chain] at the end.

    [req_chain] is what the first byte sent to the upstream and all that
    follow are read from.  That they are sent is not said
    ([SpecUpstream.Sends] is the premise about it), nor that nothing
    writes these buffers before. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import ngx_http_proxy_create_request Verif_pcr_defs Verif_pcr_spec Verif_pcr_main.
From NginxFV Require SpecUpstream.
Module U := SpecUpstream.

(** [b->pos], [b->last], [b->start]. *)
Definition b_pos (v : reptype tbuf) : val := let x : buf_fields := v in fst x.
Definition b_last (v : reptype tbuf) : val := let x : buf_fields := v in fst (snd x).
Definition b_start (v : reptype tbuf) : val := let x : buf_fields := v in fst (snd (snd (snd (snd x)))).

(** A buffer whose data [pos .. last) are the bytes [d], in memory, and
    start at [b->start]: the buffer has nothing in front of its data.
    A retry needs the last part ([reinit_data]). *)
Definition buf_data (sh : share) (v : reptype tbuf) (d : list Z) : mpred :=
  !! (b_last v = offset_val (Zlength d) (b_pos v) /\ b_start v = b_pos v) && bytes_at sh d (b_pos v).

(** [b->pos = p], as sending moves it, and [b->pos = b->start], as
    ngx_http_upstream_reinit puts it back before another attempt. *)
Definition set_pos (p : val) (v : reptype tbuf) : reptype tbuf := let x : buf_fields := v in ((p, snd x) : buf_fields).
Definition reinit (v : reptype tbuf) : reptype tbuf := set_pos (b_start v) v.

(** However far a buffer was sent, the reset makes it the buffer it was. *)
Lemma reinit_data v p : b_start v = b_pos v -> reinit (set_pos p v) = v.
Proof.
  unfold reinit, set_pos, b_start, b_pos. destruct v as (a1 & a2 & a3 & a4 & a5 & r). cbn [fst snd]. intros ->. reflexivity.
Qed.

Fixpoint body_data (sh : share) (bs : list (val * val * reptype tbuf)) (ds : list (list Z)) : mpred :=
  match bs, ds with
  | [], [] => emp
  | (_, _, v) :: bs', d :: ds' => (buf_data sh v d * body_data sh bs' ds')%logic
  | _, _ => FF
  end.

(** The chain at [p] holds the buffers [ds], and ends. *)
Fixpoint req_chain (p : val) (ds : list (list Z)) : mpred :=
  match ds with
  | [] => !! (p = nullval) && emp
  | d :: ds' => EX b : val, EX nx : val, EX v : reptype tbuf, EX sh : share,
      !! (readable_share sh) && (data_at Tsh tchain (b, nx) p * data_at Tsh tbuf v b * buf_data sh v d * req_chain nx ds')%logic
  end.

Lemma flush_data sh v d : buf_data sh (set_flush v) d = buf_data sh v d.
Proof.
  unfold buf_data, b_pos, b_last, b_start, set_flush, set_flush_f.
  destruct v as (a1 & a2 & a3 & a4 & a5 & a6 & a7 & a8 & a9 & a10 & a11 & a12 & a13 & a14 & a15 & a16 & a17 & a18 & a19 & a20 & a21). reflexivity.
Qed.

Lemma body_chain sh : readable_share sh -> forall bs outs ds, Zlength outs = Zlength bs ->
  out_rep bs outs * body_data sh bs ds |-- req_chain (next_of outs) ds.
Proof.
  intros R. induction bs as [|[[l0 bp] v] bs IH]; intros outs ds E.
  - assert (outs = []) as -> by (apply Zlength_nil_inv; exact E). destruct ds as [|d ds]; cbn [out_rep body_data req_chain next_of]; [entailer!|entailer!].
  - destruct outs as [|[l b] outs]; [rewrite Zlength_nil, Zlength_cons in E; pose proof (Zlength_nonneg bs); lia|]. rewrite !Zlength_cons in E.
    destruct ds as [|d ds]; cbn [out_rep body_data req_chain next_of]; [entailer!|].
    Exists b (next_of outs) (match bs with [] => set_flush v | _ => v end) sh.
    replace (buf_data sh (match bs with [] => set_flush v | _ => v end) d) with (buf_data sh v d) by (destruct bs; [symmetry; apply flush_data|reflexivity]).
    sep_apply (IH outs ds ltac:(lia)). entailer!.
Qed.

Section Writer.

Variable Rv : mpred.
Variable gv : Z -> bool -> Z -> option (list Z).
Variable Rh : val -> mpred.
Variable hkey : list Z -> Z.
Variable hidden : list (list Z).

(** What the call reads, for the writer's semantics. *)
Definition input_of (cln : Z) (ich : bool) (m t hv : list Z) (es : list S.hent) (cs : list hc) (ds : list (list Z)) : U.input :=
  U.Input (gv cln ich) hidden m t hv es (map hc_h cs) ds.

(** [u->request_bufs] is the chain of the assembled request. *)
Definition request_at (u : val) (i : U.input) : mpred :=
  EX cl0 : val, field_at Tsh tups (DOT _request_bufs) cl0 u * req_chain cl0 (U.bufs i).

Lemma ok_chain shb gvs sh r c u plcf m t hv cln ich hd es cs0 ps bs ds : readable_share shb ->
  ok_state gv hidden gvs sh r c u plcf m t hv cln ich hd es cs0 ps bs * body_data shb bs ds |--
  request_at u (input_of cln ich m t hv es (all_lines cs0 ps) ds) * TT.
Proof.
  intros R. unfold ok_state, request_at. Intros cl0 hb d outs. Exists cl0. unfold U.bufs. cbn [req_chain].
  Exists hb (next_of outs) (hdrbuf d (Zlength (out_bytes gv hidden cln ich m t hv es (all_lines cs0 ps))) (match bs with [] => true | _ => false end)) Tsh.
  sep_apply (body_chain shb R bs outs ds ltac:(assumption)). cbn [U.i_body input_of]. unfold buf_data, b_pos, b_last, b_start, hdrbuf. cbn [fst snd].
  change (U.head (input_of cln ich m t hv es (all_lines cs0 ps) ds)) with (out_bytes gv hidden cln ich m t hv es (all_lines cs0 ps)).
  entailer!.
Qed.

(** The old contract's precondition, and with it the data of the client's
    body buffers.  On NGX_OK the chain is the assembled request; what else
    the old contract gives back is in [TT]. *)
Definition writer_spec :=
  (fst (ngx_http_proxy_create_request_spec Rv gv Rh hkey hidden),
   ltac:(let sp := eval hnf in (ngx_http_proxy_create_request_spec Rv gv Rh hkey hidden) in
     lazymatch sp with
     | (_, NDmk_funspec ?sg ?cc ?A ?P ?Q) =>
         exact (NDmk_funspec sg cc (A * (share * list (list Z)))
           (fun x ae =>
              let '(gvs, sh, shg, r, c, plcf, u, nmod, mi, ctxs, lcs, q, k, hv, hvp, ibl0, ich, hd, bs) := fst x in
              (!! (readable_share (fst (snd x))) && (P (fst x) ae * body_data (fst (snd x)) bs (snd (snd x))))%logic)
           (fun x =>
              let '(gvs, sh, shg, r, c, plcf, u, nmod, mi, ctxs, lcs, q, k, hv, hvp, ibl0, ich, hd, bs) := fst x in
              EX z : Z,
              PROP (z = 0 \/ z = -1) RETURN (vl z)
              SEP (if Z.eq_dec z 0
                   then (request_at u (input_of (q_cln q) ich (q_m q) (q_t q) hv (k_es k) (all_lines (q_cs0 q) (q_ps q)) (snd (snd x))) * TT)%logic
                   else TT)))
     end)).

Lemma writer_sub : funspec_sub (snd (ngx_http_proxy_create_request_spec Rv gv Rh hkey hidden)) (snd writer_spec).
Proof.
  apply NDsubsume_subsume; [split; reflexivity|]. split; [split; reflexivity|].
  intros [w [shb ds]] gargs. destruct w as [[[[[[[[[[[[[[[[[[gvs sh] shg] r] c] plcf] u] nmod] mi] ctxs] lcs] q] k] hv] hvp] ibl0] ich] hd] bs].
  cbn [fst snd]. apply derives_extract_prop. intros _. apply derives_extract_prop. intros Rsh.
  Exists (gvs, sh, shg, r, c, plcf, u, nmod, mi, ctxs, lcs, q, k, hv, hvp, ibl0, ich, hd, bs) (body_data shb bs ds).
  apply andp_right; [rewrite sepcon_comm; apply derives_refl|]. apply prop_right. intros rho.
  apply derives_extract_prop. intros _. rewrite sepcon_comm.
  unfold_for_go_lower. simpl. Intros z. Exists z.
  destruct (Z.eq_dec z 0) as [Z0|Z0].
  - pose proof (ok_chain shb gvs sh r c u plcf (q_m q) (q_t q) hv (q_cln q) ich hd (k_es k) (q_cs0 q) (q_ps q) bs ds Rsh) as X.
    entailer!. sep_apply X. entailer!.
  - entailer!.
Qed.

(** The C function meets the writer's contract. *)
Theorem body_pcr_writer : semax_body Vprog (Gprog Rv Rh hkey hidden) f_ngx_http_proxy_create_request writer_spec.
Proof.
  eapply semax_body_funspec_sub; [exact (Verif_pcr_main.body_pcr Rv gv Rh hkey hidden)|exact writer_sub|]. apply compute_list_norepet_e. reflexivity.
Qed.
End Writer.
