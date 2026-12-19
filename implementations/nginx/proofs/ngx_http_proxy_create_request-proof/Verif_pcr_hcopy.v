(** * The copy of the client's header lines

    The [for] over [r->headers_in.headers] after the value pass: every
    line whose lower-case name is not in [headers->hash] is written as
    [key ": " value CRLF] at [b->last]. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import ngx_http_proxy_create_request Verif_pcr_defs Verif_pcr_spec
  Verif_pcr_lemmas Verif_pcr_buf Verif_pcr_clen Verif_pcr_head Verif_pcr_vals.


Definition hcopy_stmt : statement :=
  Eval cbv beta iota delta [pcr_loop loops nth app fn_body f_ngx_http_proxy_create_request]
  in pcr_loop 4.

Section Hcopy.
Variable Rv : mpred.
Variable Rh : val -> mpred.
Variable hkey : list Z -> Z.
Variable hidden : list (list Z).

Definition hbytes (cs : list hc) : list Z := flat_map (S.hdr_line hidden) (map hc_h cs).

Lemma hbytes_len cs : Zlength (hbytes cs) = hsum hidden cs.
Proof. unfold hbytes, hsum. apply S.flat_map_len. apply S.hdr_line_len. Qed.

Lemma hbytes_app a b : hbytes (a ++ b) = hbytes a ++ hbytes b.
Proof. unfold hbytes. rewrite map_app, flat_map_app. reflexivity. Qed.

Lemma hbytes_step cs i :
  0 <= i < Zlength cs ->
  hbytes (sublist 0 (i + 1) cs) = hbytes (sublist 0 i cs) ++ S.hdr_line hidden (hc_h (Znth i cs)).
Proof.
  intro Hi. rewrite (sublist_split 0 i (i + 1)) by lia. rewrite sublist_len_1 by lia.
  rewrite hbytes_app. unfold hbytes at 2. simpl. rewrite app_nil_r. reflexivity.
Qed.

Lemma hcopy_loop Espec gvs sh r u plcf hp c v_method v_host v_e v_le hl cl b
    p0 es0 cs0 ps d L W Fr :
  readable_share sh ->
  Forall (hc_ok hkey) (lines_of ((p0, es0, cs0) :: ps)) -> Forall part_ok ps ->
  Zlength cs0 <= Int.max_signed -> field_compatible thdrs [] hp ->
  field_compatible (tarray tuchar L) [] d ->
  Zlength W + hsum hidden (lines_of ((p0, es0, cs0) :: ps)) <= L -> L <= Int.max_signed ->
  @semax CompSpecs Espec
    (func_tycontext f_ngx_http_proxy_create_request Vprog (Gprog Rv Rh hkey hidden) nil)
    (PROP ()
     LOCAL (temp _i (vl 0); temp _header es0; temp _part p0;
            temp _cl cl; temp _b b;
            temp _r r; temp _u u; temp _plcf plcf; temp _headers hp; temp _ctx c;
            temp _unparsed_uri (vl 1); temp _escape (vl 0); temp _headers_len (vl hl);
            lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
            lvar _le teng v_le; gvars gvs)
     SEP (Fr; Rh (field_address thdrs (DOT _hash) hp); parts_rep sh ((p0, es0, cs0) :: ps);
          data_at Tsh tbuf (bufat d L (Zlength W) false) b; obuf d L W))
    hcopy_stmt
    (normal_ret_assert
     (PROP ()
      LOCAL (temp _cl cl; temp _b b;
             temp _r r; temp _u u; temp _plcf plcf; temp _headers hp; temp _ctx c;
             temp _unparsed_uri (vl 1); temp _escape (vl 0); temp _headers_len (vl hl);
             lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
             lvar _le teng v_le; gvars gvs)
      SEP (Fr; Rh (field_address thdrs (DOT _hash) hp); parts_rep sh ((p0, es0, cs0) :: ps);
           data_at Tsh tbuf (bufat d L (Zlength (W ++ hbytes (lines_of ((p0, es0, cs0) :: ps)))) false) b;
           obuf d L (W ++ hbytes (lines_of ((p0, es0, cs0) :: ps)))))).
Proof.
  intros SH Hok Hpo Hcs0 Hfc Fd HL HLm.
  assert (Pd : isptr d) by (destruct Fd; auto).
  assert (Pk : forall k, is_pointer_or_null (offset_val k d))
    by (intro; destruct d; try contradiction; simpl; auto).
  set (allp := (p0, es0, cs0) :: ps) in *.
  pose proof (hsum_nonneg hidden (lines_of allp)) as Hs0.
  unfold hcopy_stmt. abbreviate_semax.
  forward_loop (EX ps1 : list (val * val * list hc), EX pp : val, EX es : val,
                EX cs : list hc, EX ps2 : list (val * val * list hc), EX i : Z,
    PROP (allp = ps1 ++ (pp, es, cs) :: ps2; 0 <= i <= Zlength cs; Zlength cs <= Int.max_signed)
    LOCAL (temp _i (vl i); temp _header es; temp _part pp;
           temp _cl cl; temp _b b;
           temp _r r; temp _u u; temp _plcf plcf; temp _headers hp; temp _ctx c;
           temp _unparsed_uri (vl 1); temp _escape (vl 0); temp _headers_len (vl hl);
           lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
           lvar _le teng v_le; gvars gvs)
    SEP (Fr; Rh (field_address thdrs (DOT _hash) hp); parts_seg sh ps1 pp;
         data_at sh tpart (es, (vl (Zlength cs), next_part ps2)) pp;
         elts_rep sh cs es;
         parts_rep sh ps2;
         data_at Tsh tbuf (bufat d L (Zlength (W ++ hbytes (lines_of ps1 ++ sublist 0 i cs))) false) b;
         obuf d L (W ++ hbytes (lines_of ps1 ++ sublist 0 i cs))))%assert
  continue: (EX ps1 : list (val * val * list hc), EX pp : val, EX es : val,
                EX cs : list hc, EX ps2 : list (val * val * list hc), EX i : Z,
    PROP (allp = ps1 ++ (pp, es, cs) :: ps2; 0 <= i < Zlength cs; Zlength cs <= Int.max_signed)
    LOCAL (temp _i (vl i); temp _header es; temp _part pp;
           temp _cl cl; temp _b b;
           temp _r r; temp _u u; temp _plcf plcf; temp _headers hp; temp _ctx c;
           temp _unparsed_uri (vl 1); temp _escape (vl 0); temp _headers_len (vl hl);
           lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
           lvar _le teng v_le; gvars gvs)
    SEP (Fr; Rh (field_address thdrs (DOT _hash) hp); parts_seg sh ps1 pp;
         data_at sh tpart (es, (vl (Zlength cs), next_part ps2)) pp;
         elts_rep sh cs es;
         parts_rep sh ps2;
         data_at Tsh tbuf (bufat d L (Zlength (W ++ hbytes (lines_of ps1 ++ sublist 0 (i + 1) cs))) false) b;
         obuf d L (W ++ hbytes (lines_of ps1 ++ sublist 0 (i + 1) cs))))%assert.
  - Exists (@nil (val * val * list hc)) p0 es0 cs0 ps 0.
    subst allp. cbn [parts_rep parts_seg].
    rewrite sublist_nil. cbn [lines_of concat map app]. unfold hbytes at 1 2; cbn [map flat_map]. rewrite app_nil_r.
    entailer!.
  - Intros ps1 pp es cs ps2 i.
    forward.
    forward_if (EX ps1 : list (val * val * list hc), EX pp : val, EX es : val,
                EX cs : list hc, EX ps2 : list (val * val * list hc), EX i : Z,
      PROP (allp = ps1 ++ (pp, es, cs) :: ps2; 0 <= i < Zlength cs; Zlength cs <= Int.max_signed)
      LOCAL (temp _i (vl i); temp _header es; temp _part pp;
             temp _cl cl; temp _b b;
             temp _r r; temp _u u; temp _plcf plcf; temp _headers hp; temp _ctx c;
             temp _unparsed_uri (vl 1); temp _escape (vl 0); temp _headers_len (vl hl);
             lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
             lvar _le teng v_le; gvars gvs)
      SEP (Fr; Rh (field_address thdrs (DOT _hash) hp); parts_seg sh ps1 pp;
           data_at sh tpart (es, (vl (Zlength cs), next_part ps2)) pp;
           elts_rep sh cs es; parts_rep sh ps2;
           data_at Tsh tbuf (bufat d L (Zlength (W ++ hbytes (lines_of ps1 ++ sublist 0 i cs))) false) b;
           obuf d L (W ++ hbytes (lines_of ps1 ++ sublist 0 i cs))))%assert.
    + rename H into Hsp. assert (i = Zlength cs) by lia. subst i.
      rewrite sublist_same by lia.
      destruct ps2 as [|[[pp' es'] cs'] ps2'].
      * cbn [next_part]. forward.
        forward_if (PROP (False) LOCAL () SEP ()).
        -- forward.
           assert (Hl : lines_of allp = lines_of ps1 ++ cs)
             by (rewrite Hsp, lines_of_app, lines_of_cons; simpl; rewrite app_nil_r; reflexivity).
           rewrite Hl.
           rewrite Hsp, parts_split. cbn [parts_rep next_part].
           entailer!.
        -- dead.
      * cbn [parts_rep next_part]. Intros.
        assert_PROP (isptr pp') as Ppp by entailer!.
        forward.
        if_seq; forward_if; [exfalso; subst; exact Ppp|].
        forward.
        assert_PROP (isptr es') as Pes by (unfold elts_rep; entailer!).
        forward.
        forward.
        assert (Hin : In (pp', es', cs') ps)
          by (apply (in_tail (p0, es0, cs0) (pp, es, cs) _ ps ps1 ps2'); unfold allp in Hsp; exact Hsp).
        rewrite Forall_forall in Hpo. specialize (Hpo _ Hin). unfold part_ok in Hpo; simpl in Hpo.
        Exists (ps1 ++ [(pp, es, cs)]) pp' es' cs' ps2' 0.
        rewrite parts_seg_snoc, lines_of_app, sublist_nil.
        assert (Hcs : lines_of [(pp, es, cs)] = cs) by (unfold lines_of; simpl; apply app_nil_r).
        rewrite Hcs, app_nil_r.
        entailer!.
        rewrite Hsp, app_ass. reflexivity.
    + forward. Exists ps1 pp es cs ps2 i. entailer!.
    + repeat match goal with Hh : context [ps1] |- _ => clear Hh | Hh : context [cs] |- _ => clear Hh
                           | Hh : context [i] |- _ => clear Hh end.
      clear ps1 pp es cs ps2 i.
      Intros ps1 pp es cs ps2 i. rename H into Hsp.
      unfold elts_rep. Intros.
      set (x := Znth i cs).
      assert (Hx : In x (lines_of allp))
        by (subst x; rewrite Hsp, lines_of_app, lines_of_cons; apply in_or_app; right;
            apply in_or_app; left; cbn [snd]; apply Znth_In; lia).
      pose proof Hok as Hok'. rewrite Forall_forall in Hok'. pose proof (Hok' _ Hx) as (Bk & Bv & Bl & Ell & Ehash & Rhash).
      rewrite (hcs_at sh cs i) by lia. fold x. unfold hc_bytes. Intros.
      assert_PROP (isptr (hc_lp x)) as Plp by (unfold bytes_at; entailer!).
      forward; [rewrite Znth_map by lia; fold x; unfold elt_val at 1; cbv iota beta; entailer! |
                rewrite Znth_map by lia; fold x; unfold elt_val at 1; cbv iota beta].
      forward; [rewrite Znth_map by lia; fold x; unfold elt_val at 1; cbv iota beta; entailer! |
                rewrite Znth_map by lia; fold x; unfold elt_val at 1; cbv iota beta].
      forward; [rewrite Znth_map by lia; fold x; unfold elt_val at 1; cbv iota beta; entailer! |
                rewrite Znth_map by lia; fold x; unfold elt_val at 1; cbv iota beta].
      rewrite <- Ell, Ehash.
      forward_call (field_address thdrs (DOT _hash) hp, hc_lp x, sh, S.hlow (hc_h x)).
      Intros tk.
      set (V := lines_of ps1 ++ sublist 0 i cs).
      assert (HV1 : lines_of ps1 ++ sublist 0 (i + 1) cs = V ++ [x])
        by (subst V x; rewrite (sublist_split 0 i (i + 1)) by lia; rewrite sublist_len_1 by lia; apply app_assoc).
      assert (Hall : lines_of allp = (V ++ [x]) ++ (sublist (i + 1) (Zlength cs) cs ++ lines_of ps2)).
      { rewrite <- HV1. rewrite Hsp, lines_of_app, lines_of_cons. cbn [snd].
        rewrite <- (sublist_same 0 (Zlength cs) cs) at 1 by lia.
        rewrite (sublist_split 0 (i + 1) (Zlength cs) cs) by lia. rewrite !app_assoc. reflexivity. }
      assert (Hx1 : hsum hidden [x] = S.hdr_len hidden (hc_h x)) by (unfold hsum; simpl; lia).
      assert (Hbd : hsum hidden V + S.hdr_len hidden (hc_h x) <= hsum hidden (lines_of allp)).
      { rewrite Hall, !hsum_app, Hx1.
        pose proof (hsum_nonneg hidden (sublist (i + 1) (Zlength cs) cs)).
        pose proof (hsum_nonneg hidden (lines_of ps2)). lia. }
      pose proof (hsum_nonneg hidden V).
      assert (HZV : Zlength (W ++ hbytes V) = Zlength W + hsum hidden V) by (rewrite Zlength_app, hbytes_len; reflexivity).
      destruct (S.is_hidden hidden (S.hlow (hc_h x))) eqn:Hh.
      * destruct tk; try contradiction.
        if_seq; forward_if.
        -- sep_apply (and_drop (Rh (field_address thdrs (DOT _hash) hp)) (valid_pointer (Vptr b0 i0))).
           forward.
           Exists ps1 pp es cs ps2 i.
           rewrite HV1, hbytes_app.
           replace (hbytes [x]) with (@nil Z) by (unfold hbytes; simpl; unfold S.hdr_line; rewrite Hh; reflexivity).
           rewrite !app_nil_r.
           unfold elts_rep. rewrite (hcs_at sh cs i) by lia. fold x. unfold hc_bytes.
           entailer!.
        -- discriminate.
      * subst tk. rewrite andp_TT.
        if_seq; forward_if; [dead|].
        set (W' := W ++ hbytes V).
        set (hk := S.hkey (hc_h x)). set (hvl := S.hval (hc_h x)).
        assert (Hlen : S.hdr_len hidden (hc_h x) = Zlength hk + 2 + Zlength hvl + 2)
          by (unfold S.hdr_len; rewrite Hh; reflexivity).
        pose proof (Zlength_nonneg hk). pose proof (Zlength_nonneg hvl).
        pose proof (Zlength_nonneg W) as HW0.
        assert_PROP (isptr (hc_kp x)) as Pkp by (unfold bytes_at; entailer!).
        assert_PROP (isptr (hc_vp x)) as Pvp by (unfold bytes_at; entailer!).
        assert (HW' : Zlength W' = Zlength W + hsum hidden V) by exact HZV.
        assert (Hhk : 0 <= Zlength (S.hkey (hc_h x)) <= L) by (fold hk; lia).
        assert (Hhv : 0 <= Zlength (S.hval (hc_h x)) <= L) by (fold hvl; lia).
        sep_apply (obuf_room' L d W' (Zlength hk) Fd ltac:(lia) ltac:(lia)). Intros.
        unfold bufat.
        forward.
        forward; [rewrite Znth_map by lia; fold x; unfold elt_val at 1; cbv iota beta; entailer! |
                  rewrite Znth_map by lia; fold x; unfold elt_val at 1; cbv iota beta].
        forward; [rewrite Znth_map by lia; fold x; unfold elt_val at 1; cbv iota beta; entailer! |
                  rewrite Znth_map by lia; fold x; unfold elt_val at 1; cbv iota beta].
        forward_call (Tsh, offset_val (Zlength W') d, sh, hc_kp x,
                      (inl (hk, Unsigned) : (list Z * signedness) + reptype tbuf)).
        { change (mc_src (inl (hk, Unsigned)) sh (hc_kp x)) with (bytes_at sh hk (hc_kp x)). cancel. }
        change (mc_dst (inl (hk, Unsigned)) Tsh _) with (bytes_at Tsh hk (offset_val (Zlength W') d)).
        change (mc_src (inl (hk, Unsigned)) sh (hc_kp x)) with (bytes_at sh hk (hc_kp x)).
        forward; [rewrite Znth_map by lia; fold x; unfold elt_val at 1; cbv iota beta; entailer! |
                  rewrite Znth_map by lia; fold x; unfold elt_val at 1; cbv iota beta].
        forward.
        sep_apply (obuf_put' L d W' hk Fd ltac:(lia)).
        match goal with |- context [data_at Tsh tbuf ?v ?bb] => replace v with (bufat d L (Zlength (W' ++ hk)) false) by (unfold bufat; rewrite ptr_step by (auto; rep_lia); unfold hk; repeat f_equal; rewrite Zlength_app; reflexivity) end.
        sep_apply (obuf_room1 L d (W' ++ hk) Fd ltac:(rewrite Zlength_app; lia)). Intros.
        unfold bufat. forward. forward. forward.
        put1 d L Fd (W' ++ hk) 58.
        sep_apply (obuf_room1 L d ((W' ++ hk) ++ [58]) Fd ltac:(rewrite !Zlength_app_1, Zlength_app; lia)). Intros.
        unfold bufat. forward. forward. forward.
        put1 d L Fd ((W' ++ hk) ++ [58]) 32.
        set (W2 := ((W' ++ hk) ++ [58]) ++ [32]).
        assert (HW2 : Zlength W2 = Zlength W' + Zlength hk + 2) by (subst W2; rewrite !Zlength_app_1, Zlength_app; lia).
        sep_apply (obuf_room' L d W2 (Zlength hvl) Fd ltac:(lia) ltac:(lia)). Intros.
        unfold bufat.
        forward.
        forward; [rewrite Znth_map by lia; fold x; unfold elt_val at 1; cbv iota beta; entailer! |
                  rewrite Znth_map by lia; fold x; unfold elt_val at 1; cbv iota beta].
        forward; [rewrite Znth_map by lia; fold x; unfold elt_val at 1; cbv iota beta; entailer! |
                  rewrite Znth_map by lia; fold x; unfold elt_val at 1; cbv iota beta].
        forward_call (Tsh, offset_val (Zlength W2) d, sh, hc_vp x,
                      (inl (hvl, Unsigned) : (list Z * signedness) + reptype tbuf)).
        { change (mc_src (inl (hvl, Unsigned)) sh (hc_vp x)) with (bytes_at sh hvl (hc_vp x)). cancel. }
        change (mc_dst (inl (hvl, Unsigned)) Tsh _) with (bytes_at Tsh hvl (offset_val (Zlength W2) d)).
        change (mc_src (inl (hvl, Unsigned)) sh (hc_vp x)) with (bytes_at sh hvl (hc_vp x)).
        forward; [rewrite Znth_map by lia; fold x; unfold elt_val at 1; cbv iota beta; entailer! |
                  rewrite Znth_map by lia; fold x; unfold elt_val at 1; cbv iota beta].
        forward.
        sep_apply (obuf_put' L d W2 hvl Fd ltac:(lia)).
        match goal with |- context [data_at Tsh tbuf ?v ?bb] => replace v with (bufat d L (Zlength (W2 ++ hvl)) false) by (unfold bufat; rewrite ptr_step by (auto; rep_lia); unfold hvl; repeat f_equal; rewrite Zlength_app; reflexivity) end.
        sep_apply (obuf_room1 L d (W2 ++ hvl) Fd ltac:(rewrite Zlength_app; lia)). Intros.
        unfold bufat. forward. forward. forward.
        put1 d L Fd (W2 ++ hvl) 13.
        sep_apply (obuf_room1 L d ((W2 ++ hvl) ++ [13]) Fd ltac:(rewrite !Zlength_app_1, Zlength_app; lia)). Intros.
        unfold bufat. forward. forward. forward.
        put1 d L Fd ((W2 ++ hvl) ++ [13]) 10.
        Exists ps1 pp es cs ps2 i.
        assert (Ex : hbytes [x] = hk ++ [58; 32] ++ hvl ++ [13; 10])
          by (unfold hbytes; simpl; unfold S.hdr_line; rewrite Hh; unfold S.line, S.colon_sp, S.crlf; rewrite app_nil_r; reflexivity).
        assert (Efin : W ++ hbytes (lines_of ps1 ++ sublist 0 (i + 1) cs) = ((W2 ++ hvl) ++ [13]) ++ [10]).
        { rewrite HV1, hbytes_app, Ex. subst W2 W'. rewrite <- !app_assoc. reflexivity. }
        rewrite Efin.
        unfold elts_rep. rewrite (hcs_at sh cs i) by lia. fold x. unfold hc_bytes.
        entailer!.
        unfold hk, hvl. cancel.
  - Intros ps1 pp es cs ps2 i.
    forward.
    Exists ps1 pp es cs ps2 (i + 1).
    entailer!.
Qed.

End Hcopy.
