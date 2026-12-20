(** * ngx_http_process_request_headers: [if (rc == NGX_AGAIN) { ... }]

    The buffer is full: ngx_http_alloc_large_header_buffer, and on
    NGX_ERROR / NGX_DECLINED the 500 / 494 answers; then
    ngx_http_read_request_header. *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts.
Require Import VST.msl.iter_sepcon.
From NginxFV Require LogFmt.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs PrhInv PrhFmt
  PrhMem PrhLemmas PrhStale PrhHinv Verif_prh_a0.
Local Open Scope logic.

Section A.
Context {Espec : OracleKind}.
Variables (P : rp) (G : gl) (S0 : rs) (l : list ev) (g : gname).
Local Notation Delta0 := (func_tycontext f_ngx_http_process_request_headers Vprog (Gprog P) nil).
Hypothesis Gok : g_ok G.
Local Notation AFT := (AFT P G l g).

Lemma part_a its S a k R :
  chain G S0 true its (RNext a S) -> sinv S -> cf_ok G (s_cf S) ->
  (a = false -> 0 < b_last (s_buf S)) -> stale_ok G S -> free_ok G -> hinv S ->
  semax Delta0
    (PROPx [] (LOCALx (loc G a)
      (SEPx [ev_rep G (vi 0); frame_rep P G; conn_rep P G;
             req_mem P G S k; srv_rep G (s_cf S); ghost_var gsh1 (l ++ evs_of its) g; RW P g])))
    partA
    (overridePost (MIDA P G S0 l g 0)
       (loop1_ret_assert (INV P G S0 l g 0) (overridePost (BRK P G S0 l g 0) R))).
Proof.
  intros Hch Hs Hcf Ha Hst Hfr Hh.
  destruct Gok as (Rsh & Tne & WF & Tent & Hhh & Ci & Ci2 & Ci3 & FCm & Pr & Pc & Plg & Pmc & Ppool).
  destruct R as [Rn Rb Rc Rr]. unfold overridePost, loop1_ret_assert.
  unfold partA, loc. abbreviate_semax.
  forward_if.
  { destruct a; [| match goal with H : Int64.eq _ _ = true |- _ => vm_compute in H; discriminate end].
    match goal with H : Int64.eq _ _ = true |- _ => clear H end.
    unfold req_mem, buf_rep. Intros.
    pose proof Hs as (Pb & Pbp & Hpos & Hlast & Hcap & Htl & _).
    assert_PROP (field_compatible (tarray tuchar (b_cap (s_buf S))) [] (b_base (s_buf S))) as FCb by entailer!.
    unfold req_fields, pfx_fields. Intros.
    fw. fw. fw. fw.
    forward_if (AFT its S).
    { apply test_eq_offsets; auto; wvp. }
    { match goal with H : offset_val _ _ = offset_val _ _ |- _ =>
        apply offset_inj with (n := b_cap (s_buf S)) in H; auto; try lia;
        assert (Hfull : full S) by exact H; clear H end.
      pose proof Hs as (_ & _ & _ & _ & _ & _ & Hg & _ & _ & _ & Hpf & _).
      forward_call (G, S, k, l ++ evs_of its, g).
      { unfold req_mem, req_fields, pfx_fields, buf_rep; cancel. }
      { split.
        - (* between lines header_name_start is initialised *)
          intros _. destruct (full_hns S Hs Hfull) as [-> | (a0 & _ & -> & _)];
            [discriminate | apply offset_not_undef; exact Pb].
        - (* a line the callee may move: the header pointers are in the buffer *)
          exact (stale_pre G S Hs Hfull Hst). }
      Intros vret. destruct vret as [[rv S'] k']. simpl fst in *; simpl snd in *.
      viewshift_SEP 4 (ghost_var gsh1 ((l ++ evs_of its) ++ [EvAlloc rv (b_ptr (s_buf S'))]) g * RW P g).
      { go_lowerx. rewrite sepcon_emp. apply bupd_fupd. }
      rename H into Hrv, H0 into Hac, H1 into Hho.
      forward_if.
      { (* NGX_ERROR *)
        assert (rv = NGX_ERROR /\ S' = S) as [-> ->].
        { destruct Hrv as [[[E|E] ->] | [E _]]; subst rv; try discriminate; auto;
          match goal with H : Vlong _ = Vlong _ |- _ => inversion H end. }
        unfold conn_rep, conn_val. Intros rd rv pl er.
        forward_call (G, S, k', (g_r G, (rd, (rv, (g_lg G, (pl, (g_ct G, er)))))), 500,
                      (l ++ evs_of its) ++ [EvAlloc NGX_ERROR (b_ptr (s_buf S))], g, @nil val).
        { unfold pend_rep, cv_recv; simpl iter_sepcon; cbn [fst snd]. cancel. }
        Intros cv.
        forward.
        destruct (chain_a_end G S0 its S [EvAlloc NGX_ERROR (b_ptr (s_buf S)); EvClose 500] RGone)
          as [Hc He]; auto.
        { apply PA_alloc_err; auto. }
        { discriminate. }
        unfold BRK, FRAME, fin_rep, gone_rep. Exists (its ++ [IT S true [EvAlloc NGX_ERROR (b_ptr (s_buf S)); EvClose 500] None [] None RGone]) RGone.
        rewrite He. simpl app. rewrite <- !app_assoc. simpl app.
        Exists cv (s_cf S). entailer!. }
      forward_if.
      { (* NGX_DECLINED *)
        assert (rv = NGX_DECLINED /\ S' = S) as [-> ->].
        { destruct Hrv as [[[E|E] ->] | [E _]]; subst rv; try discriminate; auto;
          match goal with H : Vlong _ = Vlong _ |- _ => inversion H end. }
        clear Hrv H. unf. Intros.
        set (e0 := EvAlloc NGX_DECLINED (b_ptr (s_buf S))).
        destruct (full_hns S Hs Hfull) as [Hn | (a0 & Ha0 & Hp & Hline)].
        { rewrite Hn. fw. fw. forward_if; [| contradiction].
          unfold conn_rep, conn_val. Intros rd rv pl er. fw.
          sep_apply (frame_open P G _ngx_fmt_too_large fmt_too_large ltac:(fmt_in)).
          forward_call (LOG_INFO, g_lg G, 0, g_gv G _ngx_fmt_too_large, Ers, fmt_too_large, (l ++ evs_of its) ++ [e0], g); try (match goal with |- semax _ _ _ _ => fail 1 | _ => first [solve [cancel] | solve [repeat split; auto; try rep_lia; try apply readable_Ers; first [apply fmt_timed_out_convs | apply fmt_too_large_convs | apply fmt_too_many_convs]]] end).
          sep_apply (frame_close P G _ngx_fmt_too_large fmt_too_large ltac:(fmt_in)).
          forward_call (G, set_ling (vi 1) S, k', (g_r G, (rd, (rv, (g_lg G, (pl, (g_ct G, er)))))), 494,
                        ((l ++ evs_of its) ++ [e0]) ++ [EvLog LOG_INFO (g_gv G _ngx_fmt_too_large) LA0], g,
                        @nil val).
          { unf; rsimpl. rewrite Hn. unfold pend_rep, cv_recv; simpl iter_sepcon; cbn [fst snd]. cancel. }
          Intros cv.
          forward.
          destruct (chain_a_end G S0 its S (e0 :: decl_logs G S (line_start (s_m S)) ++ [EvFinalize 494]) RGone)
            as [Hc He]; auto.
          { apply PA_alloc_decl; auto. }
          { discriminate. }
          unfold BRK, FRAME, fin_rep, gone_rep.
          Exists (its ++ [IT S true (e0 :: decl_logs G S (line_start (s_m S)) ++ [EvFinalize 494]) None [] None RGone]) RGone.
          assert (Hd : decl_logs G S (line_start (s_m S)) = [EvLog LOG_INFO (g_gv G _ngx_fmt_too_large) LA0])
            by (unfold decl_logs; rewrite Hn; rewrite if_true; auto).
          rewrite Hd in *. rewrite He. simpl app. rewrite <- !app_assoc. simpl app.
          Exists cv (s_cf S). entailer!. }
        rewrite Hp. fw. fw.
        assert (Hfull' : b_last (s_buf S) = b_cap (s_buf S)) by (unfold full in Hfull; lia).
        assert (Hpc : b_pos (s_buf S) = b_cap (s_buf S)) by exact Hfull.
        forward_if.
        { apply test_eq_null; auto. wvp. }
        { exfalso. exact (offset_not_null _ _ Pb H). }
        fw. fw. forward.
        { entailer!. apply prop_right; apply sameblock_offsets; auto. }
        assert (Elen : force_val (sem_binary_operation' Osub (tptr tuchar) (tptr tuchar)
                   (offset_val (b_cap (s_buf S)) (b_base (s_buf S))) (offset_val a0 (b_base (s_buf S))))
                 = vl (b_cap (s_buf S) - a0)).
        { simpl. rewrite (sub_buf (b_cap (s_buf S))) by (auto; lia). reflexivity. }
        rewrite Elen. clear Elen.
        match goal with |- semax _ (PROPx ?P (LOCALx (temp _len _ :: ?Q) (SEPx ?R))) _ _ =>
          forward_if (PROPx P (LOCALx (temp _len (vl (Z.min (b_cap (s_buf S) - a0) MAX_ERR_LEN)) :: Q)
                       (SEPx R))) end.
        { forward. entailer!.
          match goal with H : context [Int64.unsigned] |- _ => rewrite !Int64.unsigned_repr in H by rep_lia end.
          unfold MAX_ERR_LEN. rewrite Z.min_r by lia. reflexivity. }
        { forward. entailer!.
          match goal with H : context [Int64.unsigned] |- _ => rewrite !Int64.unsigned_repr in H by rep_lia end.
          unfold MAX_ERR_LEN. rewrite Z.min_l by lia. reflexivity. }
        assert (Htl0 : b_tl (s_buf S) = []) by (apply Zlength_nil_inv; lia).
        set (len := Z.min (b_cap (s_buf S) - a0) MAX_ERR_LEN).
        assert (Hlen : 0 <= len <= b_cap (s_buf S) - a0) by (subst len; unfold MAX_ERR_LEN; lia).
        unfold conn_rep, conn_val. Intros rd rv pl er. fw. fw.
        sep_apply (frame_open P G _ngx_fmt_too_long fmt_too_long ltac:(fmt_in)).
        forward_call (LOG_INFO, g_lg G, 0, g_gv G _ngx_fmt_too_long, Ers, fmt_too_long, Tsh, b_base (s_buf S),
                      b_cap (s_buf S), map Vubyte (b_bs (s_buf S)) ++ b_tl (s_buf S), a0, len,
                      sublist a0 (a0 + len) (b_bs (s_buf S)), (l ++ evs_of its) ++ [e0], g).
        { cancel. }
        { rewrite Htl0, app_nil_r, Zlength_map. repeat split; try apply readable_Ers; try (left; reflexivity);
          try exact Hfull'; try (rewrite sublist_map; auto). }
        sep_apply (frame_close P G _ngx_fmt_too_long fmt_too_long ltac:(fmt_in)).
        set (lg1 := EvLog LOG_INFO (g_gv G _ngx_fmt_too_long) (LAS (sublist a0 (a0 + len) (b_bs (s_buf S))))).
        forward_call (G, set_ling (vi 1) S, k', (g_r G, (rd, (rv, (g_lg G, (pl, (g_ct G, er)))))), 494,
                      ((l ++ evs_of its) ++ [e0]) ++ [lg1], g, @nil val).
        { unf; rsimpl. rewrite Hp. unfold pend_rep, cv_recv; simpl iter_sepcon; cbn [fst snd]. cancel. }
        Intros cv.
        forward.
        assert (Hd : decl_logs G S a0 = [lg1]).
        { unfold decl_logs. rewrite Hp. rewrite if_false by (apply offset_not_null; auto).
          subst lg1 len. reflexivity. }
        destruct (chain_a_end G S0 its S (e0 :: decl_logs G S a0 ++ [EvFinalize 494]) RGone)
          as [Hc He]; auto.
        { apply PA_alloc_decl; auto. }
        { discriminate. }
        rewrite Hd in *.
        unfold BRK, FRAME, fin_rep, gone_rep.
        Exists (its ++ [IT S true (e0 :: [lg1] ++ [EvFinalize 494]) None [] None RGone]) RGone.
        rewrite He. simpl app. rewrite <- !app_assoc. simpl app.
        Exists cv (s_cf S). entailer!. }
      { (* NGX_OK *)
        forward.
        assert (rv = NGX_OK /\ alloc_ok S S') as [-> HA].
        { destruct Hrv as [[[E|E] ->] | [E HA]]; subst rv; auto; exfalso;
          match goal with H : Int64.repr _ <> _ |- _ => apply H; reflexivity end. }
        pose proof (sinv_alloc S S' Hs Hfull HA) as Hs'.
        pose proof (stale_alloc G S S' Hs HA (Hac eq_refl) Hfr) as Hst'.
        assert (Ecf : s_cf S' = s_cf S) by apply HA.
        assert (Hh' : hinv S').
        { destruct (Hho eq_refl) as [Eh Eob]. apply (hinv_alloc S S'); auto. apply HA. }
        unfold AFT. Exists S' [EvAlloc NGX_OK (b_ptr (s_buf S'))] k'.
        rewrite app_assoc. entailer!. }
    }
    { (* not full *)
      forward.
      assert (Hnf : ~ full S).
      { intro F. unfold full in F. match goal with H : offset_val _ _ <> offset_val _ _ |- _ => apply H end.
        rewrite F. reflexivity. }
      unfold AFT. Exists S (@nil ev) k. rewrite app_nil_r.
      unf. entailer!. }
    unfold MORE_COMMANDS, POSTCONDITION, abbreviate. apply (a_read_ok P G S0 l g Gok its S {| RA_normal := Rn; RA_break := Rb; RA_continue := Rc; RA_return := Rr |}); auto. }
  { forward. destruct a; [match goal with H : Int64.repr _ <> _ |- _ => contradiction H; reflexivity end|].
    unfold MIDA. Exists its S false (@nil ev) S k. rewrite app_nil_r.
    unfold FRAME, loc. simpl app. entailer!. }
Qed.

End A.
