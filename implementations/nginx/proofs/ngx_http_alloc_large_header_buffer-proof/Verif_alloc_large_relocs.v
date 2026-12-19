(** * ngx_http_alloc_large_header_buffer: the relocation block.

    [if (request_line) { r->request_start = new; <ten relocations> }
     else { r->header_name_start = new; <three relocations> }]
    on the sixteen pointer fields and the header bytes.  Field [i] ends as
    [reloc_code rl O nb hs f ov i]: what the code computes, with no
    assumption on which fields are set; the other parser's fields ([ov])
    are not read. *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts VST.veric.slice.
From NginxFV Require Import ngx_http_alloc_large_header_buffer Verif_alloc_large_defs
  Verif_alloc_large_lib Verif_alloc_large_steps Verif_alloc_large_reloc_a
  Verif_alloc_large_reloc_b Verif_alloc_large_reloc_c.

Notation FA0 v r :=
  (@field_at CompSpecs Tsh treq [StructField _data; StructField _http_protocol] v r).
Notation FA i v r := (@field_at CompSpecs Tsh treq [StructField i] v r).

(** The pointer fields, in the order the code visits them: the header-line
    fields, then the request-line fields. *)
Definition rfields (r : val) (G : Z -> val) : list mpred :=
  [FA _header_name_start (G 1) r; FA _header_name_end (G 2) r; FA _header_start (G 3) r;
   FA _header_end (G 4) r;
   FA _request_start (G 9) r; FA _request_end (G 10) r; FA _method_end (G 11) r;
   FA _uri_start (G 5) r; FA _uri_end (G 6) r;
   (FA _schema_start (G 12) r * FA _schema_end (G 13) r)%logic;
   (FA _host_start (G 14) r * FA _host_end (G 15) r)%logic;
   FA _uri_ext (G 7) r; FA _args_start (G 8) r; FA0 (G 0) r].

(** [if (request_line) { ... } else { ... }] *)
Definition s_reloc : statement := s_seq1 (tail 15 body).

Lemma reloc_code_rl rl O nb hs f ov i :
  rl <> 0 -> reloc_code rl O nb hs f ov i = reloc_code 1 O nb hs f ov i.
Proof.
  intros N. unfold reloc_code. rewrite (proj2 (Z.eqb_neq rl 0) N). reflexivity.
Qed.

Lemma inbuf_rl rl hs f ov i :
  rl <> 0 -> inbuf rl hs f ov i = inbuf 1 hs f ov i.
Proof.
  intros N. unfold inbuf, mine. rewrite (proj2 (Z.eqb_neq rl 0) N). reflexivity.
Qed.

Lemma reloc_if {Espec : OracleKind} (r nb hs : val) (O P rl : Z) (shb : share)
    (hbytes : list val) (f : list (option Z)) (ov : list val) :
  readable_share shb -> 0 < P -> isptr hs -> isptr nb ->
  (forall i z, Znth i f = Some z -> 0 <= z <= P) ->
  0 <= rl <= Int64.max_unsigned ->
  semax Delta_f
    (PROPx nil (LOCALx (reloc_locals r nb hs O rl)
       (SEPx (data_at shb (tarray tuchar P) hbytes hs ::
              rfields r (inbuf rl hs f ov)))))
    s_reloc
    (normal_ret_assert
       (PROPx nil (LOCALx (reloc_locals r nb hs O rl)
          (SEPx (data_at shb (tarray tuchar P) hbytes hs ::
                 rfields r (reloc_code rl O nb hs f ov)))))).
Proof.
  intros SH HP Phs Pnb Hf Hrl.
  assert (Hz : forall i z, Znth i f = Some z -> 0 <= z <= P) by exact Hf.
  unfold s_reloc, rfields.
  match goal with |- semax _ _ ?s _ =>
    let s' := eval cbv [tail s_seq1 body fn_body f_ngx_http_alloc_large_header_buffer] in s in
    change s with s'
  end.
  set (B := data_at shb (tarray tuchar P) hbytes hs).
  set (Q := reloc_locals r nb hs O rl).
  unfold reloc_locals in Q.
  simplify_func_tycontext; abbreviate_semax. subst Q.
  forward_if.
  - (* the request line *)
    assert (Nrl : rl <> 0).
    { intro E; subst rl. match goal with H : Int64.repr 0 <> _ |- _ => apply H; reflexivity end. }
    subst POSTCONDITION; unfold abbreviate.
    rewrite !(reloc_code_rl rl O nb hs f ov) by exact Nrl.
    rewrite !(inbuf_rl rl hs f ov) by exact Nrl.
    apply (semax_steps Delta_f (reloc_locals r nb hs O rl) B
      [ (reloc_stmt (e_fld _request_end) _t'32 _t'33,
         FA _request_end (pval hs (Znth 10 f)) r, FA _request_end (reloc O nb (Znth 10 f)) r);
        (reloc_stmt (e_fld _method_end) _t'30 _t'31,
         FA _method_end (pval hs (Znth 11 f)) r, FA _method_end (reloc O nb (Znth 11 f)) r);
        (reloc_stmt (e_fld _uri_start) _t'28 _t'29,
         FA _uri_start (pval hs (Znth 5 f)) r, FA _uri_start (reloc O nb (Znth 5 f)) r);
        (reloc_stmt (e_fld _uri_end) _t'26 _t'27,
         FA _uri_end (pval hs (Znth 6 f)) r, FA _uri_end (reloc O nb (Znth 6 f)) r);
        (nest_stmt (e_fld _schema_start) _t'22 _t'25 (reloc_stmt (e_fld _schema_end) _t'23 _t'24),
         (FA _schema_start (pval hs (Znth 12 f)) r * FA _schema_end (pval hs (Znth 13 f)) r)%logic,
         (FA _schema_start (reloc O nb (Znth 12 f)) r *
          FA _schema_end (match Znth 12 f with Some _ => reloc O nb (Znth 13 f)
                          | None => pval hs (Znth 13 f) end) r)%logic);
        (nest_stmt (e_fld _host_start) _t'18 _t'21 (reloc_stmt (e_fld _host_end) _t'19 _t'20),
         (FA _host_start (pval hs (Znth 14 f)) r * FA _host_end (pval hs (Znth 15 f)) r)%logic,
         (FA _host_start (reloc O nb (Znth 14 f)) r *
          FA _host_end (match Znth 14 f with Some _ => reloc O nb (Znth 15 f)
                        | None => pval hs (Znth 15 f) end) r)%logic);
        (reloc_stmt (e_fld _uri_ext) _t'16 _t'17,
         FA _uri_ext (pval hs (Znth 7 f)) r, FA _uri_ext (reloc O nb (Znth 7 f)) r);
        (reloc_stmt (e_fld _args_start) _t'14 _t'15,
         FA _args_start (pval hs (Znth 8 f)) r, FA _args_start (reloc O nb (Znth 8 f)) r);
        (reloc_stmt e_hp_data _t'12 _t'13,
         FA0 (pval hs (Znth 0 f)) r, FA0 (reloc O nb (Znth 0 f)) r) ]
      (Sassign (e_fld _request_start) (Etempvar _new (tptr tuchar)),
       FA _request_start (pval hs (Znth 9 f)) r, FA _request_start nb r)
      [FA _header_name_start (Znth 1 ov) r; FA _header_name_end (Znth 2 ov) r;
       FA _header_start (Znth 3 ov) r; FA _header_end (Znth 4 ov) r]
      nil).
    repeat (apply Forall_cons); [ .. | apply Forall_nil ].
    + apply set_request_start.
    + apply reloc_request_end; eauto.
    + apply reloc_method_end; eauto.
    + apply reloc_uri_start; eauto.
    + apply reloc_uri_end; eauto.
    + apply reloc_schema; eauto.
    + apply reloc_host; eauto.
    + apply reloc_uri_ext; eauto.
    + apply reloc_args_start; eauto.
    + apply reloc_http_protocol_data; eauto.
  - (* a header line *)
    repr0.
    subst POSTCONDITION; unfold abbreviate.
    apply (semax_steps Delta_f (reloc_locals r nb hs O 0) B
      [ (reloc_stmt (e_fld _header_name_end) _t'10 _t'11,
         FA _header_name_end (pval hs (Znth 2 f)) r, FA _header_name_end (reloc O nb (Znth 2 f)) r);
        (reloc_stmt (e_fld _header_start) _t'8 _t'9,
         FA _header_start (pval hs (Znth 3 f)) r, FA _header_start (reloc O nb (Znth 3 f)) r);
        (reloc_stmt (e_fld _header_end) _t'6 _t'7,
         FA _header_end (pval hs (Znth 4 f)) r, FA _header_end (reloc O nb (Znth 4 f)) r) ]
      (Sassign (e_fld _header_name_start) (Etempvar _new (tptr tuchar)),
       FA _header_name_start (pval hs (Znth 1 f)) r, FA _header_name_start nb r)
      nil
      [FA _request_start (Znth 9 ov) r; FA _request_end (Znth 10 ov) r;
       FA _method_end (Znth 11 ov) r; FA _uri_start (Znth 5 ov) r;
       FA _uri_end (Znth 6 ov) r;
       (FA _schema_start (Znth 12 ov) r * FA _schema_end (Znth 13 ov) r)%logic;
       (FA _host_start (Znth 14 ov) r * FA _host_end (Znth 15 ov) r)%logic;
       FA _uri_ext (Znth 7 ov) r; FA _args_start (Znth 8 ov) r;
       FA0 (Znth 0 ov) r]).
    repeat (apply Forall_cons); [ .. | apply Forall_nil ].
    + apply set_header_name_start.
    + apply reloc_header_name_end; eauto.
    + apply reloc_header_start; eauto.
    + apply reloc_header_end; eauto.
Qed.
