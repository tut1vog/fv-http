(** * The length pass over the client's header lines

    The [for] over [r->headers_in.headers]: every line whose lower-case
    name is not in [headers->hash] adds [key.len + 2 + value.len + 2] to
    [len]. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import ngx_http_proxy_create_request Verif_pcr_defs Verif_pcr_spec
  Verif_pcr_lemmas.

Definition clen_stmt : statement :=
  Eval cbv beta iota delta [pcr_loop loops nth app fn_body f_ngx_http_proxy_create_request]
  in pcr_loop 2.

Section Clen.
Variable Rv : mpred.
Variable gv : Z -> bool -> Z -> option (list Z).
Variable Rh : val -> mpred.
Variable hkey : list Z -> Z.
Variable hidden : list (list Z).

Definition hsum (cs : list hc) : Z := S.sum (S.hdr_len hidden) (map hc_h cs).

Lemma hsum_app a b : hsum (a ++ b) = hsum a + hsum b.
Proof. unfold hsum. rewrite map_app, sum_app. reflexivity. Qed.

Lemma hsum_nonneg cs : 0 <= hsum cs.
Proof. apply sum_nonneg. intro. apply hdr_len_nonneg. Qed.

Lemma hsum_step cs i :
  0 <= i < Zlength cs ->
  hsum (sublist 0 (i + 1) cs) = hsum (sublist 0 i cs) + S.hdr_len hidden (hc_h (Znth i cs)).
Proof.
  intro Hi. rewrite (sublist_split 0 i (i + 1)) by lia. rewrite sublist_len_1 by lia.
  rewrite hsum_app. unfold hsum at 2. simpl. lia.
Qed.

Lemma clen_loop Espec gvs sh r u plcf hp c v_method v_host v_e v_le hl
    p0 es0 cs0 ps L0 Fr :
  readable_share sh ->
  Forall (hc_ok hkey) (lines_of ((p0, es0, cs0) :: ps)) -> Forall part_ok ps ->
  Zlength cs0 <= Int.max_signed -> 0 <= L0 -> field_compatible thdrs [] hp ->
  L0 + hsum (lines_of ((p0, es0, cs0) :: ps)) <= Int.max_signed ->
  @semax CompSpecs Espec
    (func_tycontext f_ngx_http_proxy_create_request Vprog (Gprog Rv Rh hkey hidden) nil)
    (PROP ()
     LOCAL (temp _i (vl 0); temp _header es0; temp _part p0; temp _len (vl L0);
            temp _r r; temp _u u; temp _plcf plcf; temp _headers hp; temp _ctx c;
            temp _unparsed_uri (vl 1); temp _escape (vl 0); temp _headers_len (vl hl);
            lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
            lvar _le teng v_le; gvars gvs)
     SEP (Fr; Rh (field_address thdrs (DOT _hash) hp); parts_rep sh ((p0, es0, cs0) :: ps)))
    clen_stmt
    (normal_ret_assert
     (PROP ()
      LOCAL (temp _len (vl (L0 + hsum (lines_of ((p0, es0, cs0) :: ps))));
             temp _r r; temp _u u; temp _plcf plcf; temp _headers hp; temp _ctx c;
             temp _unparsed_uri (vl 1); temp _escape (vl 0); temp _headers_len (vl hl);
             lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
             lvar _le teng v_le; gvars gvs)
      SEP (Fr; Rh (field_address thdrs (DOT _hash) hp); parts_rep sh ((p0, es0, cs0) :: ps)))).
Proof.
  intros SH Hok Hpo Hcs0 HL0 Hfc Htot.
  set (allp := (p0, es0, cs0) :: ps) in *.
  unfold clen_stmt. abbreviate_semax.
  Timeout 200 forward_loop (EX ps1 : list (val * val * list hc), EX pp : val, EX es : val,
                EX cs : list hc, EX ps2 : list (val * val * list hc), EX i : Z,
    PROP (allp = ps1 ++ (pp, es, cs) :: ps2; 0 <= i <= Zlength cs; Zlength cs <= Int.max_signed)
    LOCAL (temp _i (vl i); temp _header es; temp _part pp;
           temp _len (vl (L0 + hsum (lines_of ps1) + hsum (sublist 0 i cs)));
           temp _r r; temp _u u; temp _plcf plcf; temp _headers hp; temp _ctx c;
           temp _unparsed_uri (vl 1); temp _escape (vl 0); temp _headers_len (vl hl);
           lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
           lvar _le teng v_le; gvars gvs)
    SEP (Fr; Rh (field_address thdrs (DOT _hash) hp); parts_seg sh ps1 pp;
         data_at sh tpart (es, (vl (Zlength cs), next_part ps2)) pp;
         elts_rep sh cs es;
         parts_rep sh ps2))%assert
  continue: (EX ps1 : list (val * val * list hc), EX pp : val, EX es : val,
                EX cs : list hc, EX ps2 : list (val * val * list hc), EX i : Z,
    PROP (allp = ps1 ++ (pp, es, cs) :: ps2; 0 <= i < Zlength cs; Zlength cs <= Int.max_signed)
    LOCAL (temp _i (vl i); temp _header es; temp _part pp;
           temp _len (vl (L0 + hsum (lines_of ps1) + hsum (sublist 0 (i + 1) cs)));
           temp _r r; temp _u u; temp _plcf plcf; temp _headers hp; temp _ctx c;
           temp _unparsed_uri (vl 1); temp _escape (vl 0); temp _headers_len (vl hl);
           lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
           lvar _le teng v_le; gvars gvs)
    SEP (Fr; Rh (field_address thdrs (DOT _hash) hp); parts_seg sh ps1 pp;
         data_at sh tpart (es, (vl (Zlength cs), next_part ps2)) pp;
         elts_rep sh cs es;
         parts_rep sh ps2))%assert.
  - (* entry *)
    Exists (@nil (val * val * list hc)) p0 es0 cs0 ps 0.
    subst allp. cbn [parts_rep parts_seg].
    rewrite sublist_nil.
    replace (L0 + hsum (lines_of []) + hsum []) with L0 by (unfold hsum; simpl; lia).
    entailer!.
  - Intros ps1 pp es cs ps2 i.
    forward.
    forward_if (EX ps1 : list (val * val * list hc), EX pp : val, EX es : val,
                EX cs : list hc, EX ps2 : list (val * val * list hc), EX i : Z,
      PROP (allp = ps1 ++ (pp, es, cs) :: ps2; 0 <= i < Zlength cs; Zlength cs <= Int.max_signed)
      LOCAL (temp _i (vl i); temp _header es; temp _part pp;
             temp _len (vl (L0 + hsum (lines_of ps1) + hsum (sublist 0 i cs)));
             temp _r r; temp _u u; temp _plcf plcf; temp _headers hp; temp _ctx c;
             temp _unparsed_uri (vl 1); temp _escape (vl 0); temp _headers_len (vl hl);
             lvar _method tstr v_method; lvar _host tstr v_host; lvar _e teng v_e;
             lvar _le teng v_le; gvars gvs)
      SEP (Fr; Rh (field_address thdrs (DOT _hash) hp); parts_seg sh ps1 pp;
           data_at sh tpart (es, (vl (Zlength cs), next_part ps2)) pp;
           elts_rep sh cs es; parts_rep sh ps2))%assert.
    + assert (i = Zlength cs) by lia. subst i.
      rewrite sublist_same by lia.
      destruct ps2 as [|[[pp' es'] cs'] ps2'].
      * cbn [next_part]. forward. (* t'166 = part->next *)
        forward_if (PROP (False) LOCAL () SEP ()).
        -- forward. (* break *)
           assert (Hl : lines_of allp = lines_of ps1 ++ cs)
             by (rewrite H, lines_of_app, lines_of_cons; simpl; rewrite app_nil_r; reflexivity).
           rewrite Hl, hsum_app, Z.add_assoc.
           rewrite H, parts_split. cbn [parts_rep next_part].
           entailer!.
        -- dead.
      * cbn [parts_rep next_part]. Intros.
        assert_PROP (isptr pp') as Ppp by entailer!.
        forward. (* t'166 = part->next *)
        if_seq; forward_if; [exfalso; subst; exact Ppp|].
        forward. (* part = part->next *)
        assert_PROP (isptr es') as Pes by (unfold elts_rep; entailer!).
        forward. (* header = part->elts *)
        forward. (* i = 0 *)
        assert (Hin : In (pp', es', cs') ps)
          by (apply (in_tail (p0, es0, cs0) (pp, es, cs) _ ps ps1 ps2'); unfold allp in H; exact H).
        rewrite Forall_forall in Hpo. specialize (Hpo _ Hin). unfold part_ok in Hpo; simpl in Hpo.
        Exists (ps1 ++ [(pp, es, cs)]) pp' es' cs' ps2' 0.
        rewrite parts_seg_snoc, lines_of_app, hsum_app, sublist_nil.
        assert (Hcs : lines_of [(pp, es, cs)] = cs) by (unfold lines_of; simpl; apply app_nil_r).
        rewrite Hcs.
        assert (Hz : hsum [] = 0) by reflexivity.
        rewrite Hz, Z.add_0_r, Z.add_assoc.
        entailer!.
        rewrite H, app_ass. reflexivity.
    + forward. Exists ps1 pp es cs ps2 i. entailer!.
    + repeat match goal with Hh : context [ps1] |- _ => clear Hh | Hh : context [cs] |- _ => clear Hh
                           | Hh : context [i] |- _ => clear Hh end.
      clear ps1 pp es cs ps2 i.
      Intros ps1 pp es cs ps2 i.
      unfold elts_rep. Intros.
      set (x := Znth i cs).
      assert (Hx : In x (lines_of allp))
        by (subst x; rewrite H, lines_of_app, lines_of_cons; apply in_or_app; right;
            apply in_or_app; left; cbn [snd]; apply Znth_In; lia).
      rewrite Forall_forall in Hok. pose proof (Hok _ Hx) as (Bk & Bv & Bl & Ell & Ehash & Rhash).
      rewrite (hcs_at sh cs i) by lia. fold x. unfold hc_bytes. Intros.
      assert (Em : Znth i (map elt_val cs) = elt_val x) by (subst x; apply Znth_map; lia).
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
      destruct (S.is_hidden hidden (S.hlow (hc_h x))) eqn:Hh.
      * destruct tk; try contradiction.
        if_seq; forward_if.
        -- sep_apply (and_drop (Rh (field_address thdrs (DOT _hash) hp)) (valid_pointer (Vptr b i0))).
           forward. (* continue *)
           Exists ps1 pp es cs ps2 i.
           rewrite (hsum_step cs i) by lia. fold x. unfold S.hdr_len. rewrite Hh, Z.add_0_r.
           unfold elts_rep. rewrite (hcs_at sh cs i) by lia. fold x. unfold hc_bytes.
           entailer!.
        -- discriminate.
      * subst tk. rewrite andp_TT.
        if_seq; forward_if; [dead|].
        forward; [rewrite Znth_map by lia; fold x; unfold elt_val at 1; cbv iota beta; entailer! |
                  rewrite Znth_map by lia; fold x; unfold elt_val at 1; cbv iota beta].
        forward; [rewrite Znth_map by lia; fold x; unfold elt_val at 1; cbv iota beta; entailer! |
                  rewrite Znth_map by lia; fold x; unfold elt_val at 1; cbv iota beta].
        forward. (* len += ... *)
        Exists ps1 pp es cs ps2 i.
        rewrite (hsum_step cs i) by lia. fold x. unfold S.hdr_len. rewrite Hh.
        unfold elts_rep. rewrite (hcs_at sh cs i) by lia. fold x. unfold hc_bytes.
        entailer!.
        change (sizeof (tarray tschar 3)) with 3. f_equal. f_equal. lia.
  - Intros ps1 pp es cs ps2 i.
    forward. (* i++ *)
    Exists ps1 pp es cs ps2 (i + 1).
    entailer!.
Qed.

End Clen.
