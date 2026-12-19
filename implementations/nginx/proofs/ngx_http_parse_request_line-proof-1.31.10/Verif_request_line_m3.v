(** * VST proof of ngx_http_parse_request_line, part 9: [sw_method]. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecRequestLine VerifLib ngx_http_parse_request_line
  Verif_request_line_defs Verif_request_line_m Verif_request_line_m1 Verif_request_line_m2.

Section Method.
Context {Espec : OracleKind}.
Variables (shr shb shs shu : share) (r b buf : val) (s : list byte) (cap pos : Z)
          (m0 : st) (fx : fixed) (gv : globals).
Local Notation n := (Zlength s).
Local Notation bs := (bytes s).
Local Notation Delta0 := (func_tycontext f_ngx_http_parse_request_line Vprog Gprog nil).
Local Notation fnret := (FNRET shr shb shs shu r b buf s cap pos m0 fx gv).
Local Notation preg := (PREG shr shb shs shu r b buf s cap pos m0 fx gv).
Local Notation brka := (BRKA shr shb shs shu r b buf s cap pos m0 fx gv).
Local Notation premp := (fun P F => PREMP P shr shs r b buf m0 fx gv F).
Local Notation brkm := (fun F => BRKM shr shs r b buf m0 fx gv F).

Hypothesis Wshr : writable_share shr.
Hypothesis Wshb : writable_share shb.
Hypothesis Rshs : readable_share shs.
Hypothesis Rshu : readable_share shu.
Hypothesis FCb : field_compatible (tarray tuchar n) [] buf.
Hypothesis Hcap : n <= cap.
Hypothesis Hcap0 : 0 < cap.

Lemma premp_intro (P : Prop) F k m1 a xs stv c R :
  (P -> semax Delta0 (premp True F k m1 a xs stv) c R) ->
  semax Delta0 (premp P F k m1 a xs stv) c R.
Proof.
  intro H. unfold PREMP in *. Intros. eapply semax_pre; [ | apply H; assumption]. entailer!!.
Qed.

(** [xs] has exactly the given number of elements. *)
Ltac kill_len HL :=
  exfalso; revert HL; rewrite ?Zlength_cons, ?Zlength_nil; intro HL;
  try match goal with l : list Z |- _ => pose proof (Zlength_nonneg l) end; lia.
Ltac ranges HR :=
  repeat (apply Forall_cons_iff in HR; let R := fresh "R" in destruct HR as [R HR]).

(** The whole [if (p - m == 3) .. else if (p - m == 9) ..] chain. *)
Lemma chain_all F k m1 a xs :
  0 <= a <= k -> k <= n -> Zlength xs = k - a -> Forall (fun x => 0 <= x <= 255) xs ->
  semax Delta0 (premp True F k m1 a xs 2) m_chain
    (SWP (premp (method_of xs = None) F k m1 a xs 2) (brkm F k (mres m1 xs) a xs) fnret).
Proof.
  intros Ha Hk HL HR.
  unfold m_chain.
  apply if_len with (s := s) (L := 3); try assumption; try lia.
  { apply premp_intro; intro E.
    destruct xs as [|x0 [|x1 [|x2 [|x3 xs']]]]; try solve [kill_len HL].
    ranges HR. apply m_len3; auto. }
  apply premp_intro; intro N3.
  apply if_len with (s := s) (L := 4); try assumption; try lia.
  { apply premp_intro; intro E.
    destruct xs as [|x0 [|x1 [|x2 [|x3 [|x4 xs']]]]]; try solve [kill_len HL].
    ranges HR. apply m_len4; auto. }
  apply premp_intro; intro N4.
  apply if_len with (s := s) (L := 5); try assumption; try lia.
  { apply premp_intro; intro E.
    destruct xs as [|x0 [|x1 [|x2 [|x3 [|x4 [|x5 xs']]]]]]; try solve [kill_len HL].
    ranges HR. apply m_len5; auto. }
  apply premp_intro; intro N5.
  apply if_len with (s := s) (L := 6); try assumption; try lia.
  { apply premp_intro; intro E.
    destruct xs as [|x0 [|x1 [|x2 [|x3 [|x4 [|x5 [|x6 xs']]]]]]]; try solve [kill_len HL].
    ranges HR. apply m_len6; auto. }
  apply premp_intro; intro N6.
  apply if_len with (s := s) (L := 7); try assumption; try lia.
  { apply premp_intro; intro E.
    destruct xs as [|x0 [|x1 [|x2 [|x3 [|x4 [|x5 [|x6 [|x7 xs']]]]]]]];
      try solve [kill_len HL].
    ranges HR. apply m_len7; auto. }
  apply premp_intro; intro N7.
  apply if_len with (s := s) (L := 8); try assumption; try lia.
  { apply premp_intro; intro E.
    destruct xs as [|x0 [|x1 [|x2 [|x3 [|x4 [|x5 [|x6 [|x7 [|x8 xs']]]]]]]]];
      try solve [kill_len HL].
    ranges HR. apply m_len8; auto. }
  apply premp_intro; intro N8.
  apply if_len with (s := s) (L := 9); try assumption; try lia.
  { apply premp_intro; intro E.
    destruct xs as [|x0 [|x1 [|x2 [|x3 [|x4 [|x5 [|x6 [|x7 [|x8 [|x9 xs']]]]]]]]]];
      try solve [kill_len HL].
    ranges HR. apply m_len9; auto. }
  apply premp_intro; intro N9.
  assert (Hn : method_of xs = None).
  { apply method_of_len. pose proof (Zlength_nonneg xs). lia. }
  unfold PREMP, SWP. forward. entailer!!.
Qed.

(** Everything but [*r] and the method bytes [buf + a .. buf + k). *)
Definition MFRAME (a k : Z) : mpred :=
  (field_at shb tbuf (DOT _pos) (offset_val pos buf) b *
   (field_at shb tbuf (DOT _last) (offset_val n buf) b *
   (dat shs (tarray tuchar a) (map Vubyte (sublist 0 a s)) buf *
    (dat shs (tarray tuchar (n - k)) (map Vubyte (sublist k n s)) (offset_val k buf) *
     (memory_block shs (cap - n) (offset_val n buf) *
      dat shu (tarray tuint 8) usual_vals (gv _usual))))))%logic.

Lemma msplit a k :
  0 <= a <= k -> k <= n ->
  fold_right_sepcon (rest_at shb shs shu b buf s cap pos gv) =
  fold_right_sepcon
    [dat shs (tarray tuchar (Zlength (sublist a k bs))) (map vs (sublist a k bs))
         (offset_val a buf); MFRAME a k].
Proof.
  intros Ha Hk. unfold rest_at, MFRAME, fold_right_sepcon.
  rewrite (buf_split3 shs n s buf a k) by auto.
  assert (E1 : Zlength (sublist a k bs) = k - a)
    by (unfold bytes; rewrite Zlength_sublist; rewrite ?Zlength_map; lia).
  assert (E2 : map vs (sublist a k bs) = map Vubyte (sublist a k s))
    by (unfold bytes; rewrite sublist_map, map_map; reflexivity).
  rewrite E1, E2. rewrite !sepcon_emp. apply pred_ext; cancel.
Qed.

(** The two forms of the [break] assertion are the same predicate. *)
Lemma brkm_brka a k rr :
  0 <= a <= k -> k <= n ->
  brkm (MFRAME a k) k rr a (sublist a k bs) = brka k rr.
Proof.
  intros Ha Hk. unfold BRKM, BRKA. f_equal. extensionality m'.
  unfold MSEP. symmetry. apply sep_swap. apply msplit; auto.
Qed.

Lemma premp_preg (P : Prop) a k m1 stv :
  0 <= a <= k -> k <= n ->
  premp P (MFRAME a k) k m1 a (sublist a k bs) stv =
  PROPx [P]
    (LOCALx [temp _m (offset_val a buf); temp _p (offset_val k buf); temp _state (vs stv);
             gvars gv; temp _r r; temp _b b]
    (SEPx (req_at shr fx buf (vl (sst_code (s_q m0))) (f_ver fx) m1 r
           ++ rest_at shb shs shu b buf s cap pos gv))).
Proof.
  intros Ha Hk. unfold PREMP, MSEP. symmetry. apply sep_swap. apply msplit; auto.
Qed.

Lemma bytes_range (l : list byte) : Forall (fun x => 0 <= x <= 255) (bytes l).
Proof.
  unfold bytes. apply Forall_forall. intros x Hx. apply in_map_iff in Hx.
  destruct Hx as (y & <- & _). rep_lia.
Qed.

Lemma sublist_range (l : list Z) a k :
  Forall (fun x => 0 <= x <= 255) l -> Forall (fun x => 0 <= x <= 255) (sublist a k l).
Proof.
  intro H. rewrite Forall_forall in *. intros x Hx. apply H.
  apply sublist_In in Hx. exact Hx.
Qed.

Ltac start_case :=
  intros Hk Hkn Hc Hsafe Hq Hstop;
  assert (Pbuf : isptr buf) by (destruct FCb; auto);
  use_safe Hsafe;
  unfold SWP, PREG, FNRET, rl_post_f; rl_simpl.

Lemma case_method k m c :
  0 <= pos <= k -> k < n -> 0 <= c <= 255 -> safe n k m -> s_q m = QMethod ->
  STOP s pos m0 k (step bs k m c) ->
  semax Delta0 (preg k m c 1) cs_method (SWP FF (brka k (step bs k m c)) fnret).
Proof.
  start_case. unfold cs_method. abbreviate_semax.
  destruct (Hrs Hq) as (a & Ea & Ha).
  forward_if.
  { (* the space after the method *)
    zhyps. subst c.
    rewrite Ea. cbn [pval].
    forward. rewrite sub_pi_buf by (auto; rep_lia).
    forward.
    forward.
    apply -> seq_assoc.
    apply semax_seq with
      (premp (method_of (sublist a k bs) = None) (MFRAME a k) k (set_me m (PAt (k - 1))) a
             (sublist a k bs) 2).
    - eapply semax_post;
        [ .. | eapply semax_pre;
               [ | apply (chain_all (MFRAME a k) k (set_me m (PAt (k - 1))) a (sublist a k bs)) ] ].
      + unfold_abbrev_ret. unfold SWP, FNRET. simpl_ret_assert. apply ENTAIL_refl.
      + unfold_abbrev_ret. unfold SWP, FNRET. simpl_ret_assert.
        rewrite brkm_brka by lia. rewrite (step_method_sp bs k m a Hq Ea) by lia.
        apply ENTAIL_refl.
      + unfold_abbrev_ret. unfold SWP, FNRET. simpl_ret_assert. apply ENTAIL_refl.
      + intro vl0. unfold_abbrev_ret. unfold SWP, FNRET. simpl_ret_assert. apply ENTAIL_refl.
      + rewrite premp_preg by lia. rl_simpl. rw_p. rl_simpl. entailer!!.
      + lia.
      + lia.
      + unfold bytes. rewrite Zlength_sublist; rewrite ?Zlength_map; lia.
      + apply sublist_range, bytes_range.
    - rewrite premp_preg by lia. Intros. rl_simpl. rw_p. rl_simpl.
      assert (Hs : step bs k m 32 = RCont (set_q (set_me m (PAt (k - 1))) QSpUri))
        by (rewrite (step_method_sp bs k m a Hq Ea) by lia; apply mres_none; assumption).
      forward.
      unfold BRKA. Exists (set_q (set_me m (PAt (k - 1))) QSpUri). rl_simpl. rw_p. rl_simpl.
      entailer!!. }
  fb ((c <? 65) || (90 <? c))%bool.
  fb (((c <? 65) || (90 <? c)) && negb (c =? 95))%bool.
  fb (((c <? 65) || (90 <? c)) && negb (c =? 95) && negb (c =? 45))%bool.
  forward_if.
  { bool_branch. stop (RErr INVALID_METHOD m). }
  bool_branch. cont m.
Qed.

End Method.
