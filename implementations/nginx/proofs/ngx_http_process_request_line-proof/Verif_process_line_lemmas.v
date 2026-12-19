(** * ngx_http_process_request_line: the loop invariant across the callees

    No C here: how [line_inv] (the bytes read, the parser's state [m] as
    [Reach] gives it, and [*r] as the model of [m]) survives a read, a parse
    that returns NGX_AGAIN, and the two moves of
    ngx_http_alloc_large_header_buffer; and what the precondition of that
    callee needs. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import VerifLib SpecHost SpecRequestLine SpecProcessLine
  SpecProcessLineMove SpecProcessLineOk.
From NginxFV Require SpecRequestLineProps.
From NginxFV Require Import ngx_http_process_request_line Verif_process_line_defs.

(** ** Lists and bytes *)

Lemma bytes_ok_bytes s : bytes_ok (bytes s).
Proof.
  unfold bytes_ok, bytes. rewrite Forall_map. apply Forall_forall.
  intros b _. simpl. pose proof (Byte.unsigned_range_2 b) as Hb. change Byte.max_unsigned with 255 in Hb. lia.
Qed.

Lemma blen_bytes s : blen (bytes s) = Zlength s.
Proof. unfold blen, bytes. rewrite length_map, Zlength_correct. reflexivity. Qed.

Lemma bytes_app s1 s2 : bytes (s1 ++ s2) = bytes s1 ++ bytes s2.
Proof. apply map_app. Qed.

Lemma seg_bytes s a b : 0 <= a <= b -> seg (bytes s) a b = bytes (sublist a b s).
Proof.
  intros H. unfold seg, sublist, bytes. rewrite skipn_map, firstn_map, firstn_skipn_comm.
  do 3 f_equal. lia.
Qed.

Lemma with_q_id S : with_q S (x_q S) = S.
Proof. destruct S; reflexivity. Qed.

Lemma sublist_cts_ext cts n k (s bs : list byte) :
  0 <= n -> 0 <= k -> n + k <= Zlength cts -> Zlength s = n ->
  sublist 0 n cts = map Vubyte s -> sublist n (n + k) cts = map Vubyte bs ->
  sublist 0 (n + k) cts = map Vubyte (s ++ bs).
Proof.
  intros. rewrite (sublist_split 0 n (n + k)) by lia.
  rewrite map_app. congruence.
Qed.

(** ** The parser's state *)

Lemma safe_fresh_rs n k x : safe n k (fresh_rs x).
Proof.
  unfold safe, fresh_rs, fresh, M64, M_UNKNOWN. st_simpl.
  repeat split; try lia; intro; discriminate.
Qed.

Lemma reach_safe bs p0 x pos m : bytes_ok bs -> Reach bs p0 x pos m -> safe (blen bs) pos m.
Proof.
  intros Hb R. pose proof R as (H1 & H2 & N & E).
  apply (run_safe bs (blen bs) (seg bs p0 pos) p0 (fresh_rs x) pos m); auto; try lia.
  - unfold seg. apply Forall_firstn, bytes_ok_skipn, Hb.
  - rewrite length_seg by lia. lia.
  - apply safe_fresh_rs.
Qed.

Lemma reach_ptrs bs p0 x pos m :
  bytes_ok bs -> Reach bs p0 x pos m -> ptrs_ok pos (fresh_rs x) m.
Proof.
  intros Hb (H1 & H2 & N & E).
  pose proof (run_ptrs bs pos (seg bs p0 pos) p0 (fresh_rs x) (fresh_rs x)) as P.
  rewrite E in P. apply P; try lia.
  - unfold seg. apply Forall_firstn, bytes_ok_skipn, Hb.
  - rewrite length_seg by lia. lia.
  - apply safe_fresh_rs.
  - apply ptrs_ok_refl.
Qed.

(** ** A read that returns bytes *)

Lemma line_parse_pre S s p0 x m o : line_inv S s p0 x m o -> parse_pre S s m o.
Proof.
  intros ((Hp & Hl & Hc & Hz) & Hcap & Hs & Hpre & HR & HP & _).
  unfold parse_pre. pose proof HR as (R1 & R2 & _).
  rewrite blen_bytes in R2.
  assert (SF : safe (Zlength s) (q_pos (x_q S)) m).
  { rewrite <- (blen_bytes s). eapply reach_safe; [apply bytes_ok_bytes | exact HR]. }
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. auto.
Qed.

Lemma read_inv t rm ra F S res E S1 s p0 x m o :
  RD t rm ra F S res E S1 -> 0 < res -> line_inv S s p0 x m o ->
  Zlength (q_cts (x_q S1)) = x_cap S1 ->
  exists s1, line_inv S1 s1 p0 x m o /\ q_pos (x_q S1) < q_last (x_q S1) /\
             S1 = with_q S (x_q S1).
Proof.
  intros (q' & -> & PP & PR & PA & PC & PRes & FL & RNG) Hres LI Hlen.
  pose proof LI as ((Hp & Hl & Hc & Hz) & Hcap & Hs & Hpre & HR & HP & Hcx & Hqu & Hpl & Hem
                    & Fe & Fr & Ft & Hsrv).
  cbn [x_q x_cap with_q] in *.
  destruct (Z.lt_ge_cases (q_pos (x_q S)) (q_last (x_q S))) as [Hlt | Hge].
  - destruct (PP Hlt) as (-> & -> & ->). exists s. rewrite with_q_id. auto.
  - assert (Heq : q_pos (x_q S) = q_last (x_q S)) by lia.
    destruct Fr as [R0 | R1].
    + destruct (PA Heq [] (x_q S) E (or_introl (conj R0 (conj eq_refl eq_refl))) eq_refl)
        as (rc & _ & Hr & _).
      exfalso. destruct (rc =? NGX_OK); unfold NGX_AGAIN, NGX_ERROR in Hr; lia.
    + destruct (PR Heq R1) as (n & out & rdy & ts & rest & HE & Hn).
      destruct (RNG Heq R1 n out rdy ts rest HE) as [Na | [Ne | Nz]].
      * subst n. exfalso.
        destruct (PA Heq [EvRecv (rbuf S) (rsize S) NGX_AGAIN out rdy ts]
                    (after_recv (x_q S) out rdy ts) rest) as (rc & _ & Hr & _).
        { right. split; auto. exists out, rdy, ts. auto. }
        { exact HE. }
        destruct (rc =? NGX_OK); unfold NGX_AGAIN, NGX_ERROR in Hr; lia.
      * exfalso. destruct (PC Heq R1 n out rdy ts rest HE (or_intror Ne)) as (Hr & _).
        unfold NGX_ERROR in Hr. lia.
      * destruct (Z.eq_dec n 0) as [N0 | N0].
        { exfalso. destruct (PC Heq R1 n out rdy ts rest HE (or_introl N0)) as (Hr & _).
          unfold NGX_ERROR in Hr. lia. }
        destruct (Hn ltac:(lia)) as (Hr & Hrest & Hfit & Hq' & Hpref & bs & Hbs).
        subst q'. cbn [q_cts q_last q_pos q_err q_rdy q_ts q_act x_q] in *.
        destruct (FL ltac:(unfold NGX_ERROR; lia)) as (Fe' & Fr' & Ft').
        cbn [q_err q_rdy q_ts] in *.
        assert (Hlb : Zlength bs = n).
        { apply (f_equal (@Zlength val)) in Hbs.
          rewrite Zlength_map, Zlength_sublist in Hbs by lia. lia. }
        exists (s ++ bs). split; [| split; [lia | reflexivity]].
        assert (C1 : sublist 0 (Zlength (s ++ bs))
                       (sublist 0 (q_last (x_q S)) (q_cts (x_q S)) ++ out) = map Vubyte (s ++ bs)).
        { rewrite Zlength_app. apply sublist_cts_ext; try lia.
          rewrite Hs, Hpref. rewrite Hs in Hpre. exact Hpre. rewrite Hs, Hlb. exact Hbs. }
        assert (C2 : Reach (bytes (s ++ bs)) p0 x (q_pos (x_q S)) m).
        { apply (reach_extend (bytes s)); auto.
          - rewrite blen_bytes, Zlength_app. lia.
          - rewrite bytes_app, firstn_app_le; auto.
            unfold bytes. rewrite length_map. rewrite Zlength_correct in Hs. lia. }
        unfold line_inv, pre_buffer; cbn [x_q x_cap x_st x_P x_L q_cts q_last q_pos q_err q_rdy q_ts with_q].
        cbn [x_cap with_q] in Hlen.
        split; [split; [lia|split; [lia|split; [lia|exact Hlen]]]|].
        split; [lia|]. split; [rewrite Zlength_app; lia|]. split; [exact C1|].
        split; [exact C2|]. split; [exact HP|]. repeat (split; [assumption|]). assumption.
Qed.

(** ** A parse that returns NGX_AGAIN *)

Lemma parse_again S1 s1 p0 x m :
  Reach (bytes s1) p0 x (q_pos (x_q S1)) m ->
  r_rc (res_of s1 (q_pos (x_q S1)) m) = NGX_AGAIN ->
  exists m', res_of s1 (q_pos (x_q S1)) m =
             Result NGX_AGAIN (Some (Zlength s1)) (Some (sst_code (s_q m'))) m' None /\
             Reach (bytes s1) p0 x (Zlength s1) m'.
Proof.
  intros R A. pose proof (reach_again _ _ _ _ _ R A) as R'.
  unfold res_of, parse in *.
  pose proof R as (R1 & R2 & _).
  destruct (rc_again _ _ _ _ A) as (k' & m' & E). rewrite E in R'. cbn [finish r_st] in R'.
  exists m'. rewrite E.
  pose proof (run_pos (bytes s1) (q_pos (x_q S1)) (skipn (Z.to_nat (q_pos (x_q S1))) (bytes s1)) m) as P.
  rewrite E, length_skipn in P. rewrite blen_bytes in R2, R'.
  unfold bytes in P. rewrite length_map in P. rewrite Zlength_correct in *.
  assert (Hk : k' = Z.of_nat (length s1)) by lia. rewrite Hk. split; [reflexivity | exact R'].
Qed.

Lemma parse_again_inv S1 s1 p0 x m o :
  line_inv S1 s1 p0 x m o ->
  r_rc (res_of s1 (q_pos (x_q S1)) m) = NGX_AGAIN ->
  exists m', line_inv (parse_upd S1 s1 m o) s1 p0 x m' o /\
             q_pos (x_q (parse_upd S1 s1 m o)) = Zlength s1 /\
             Reach (bytes s1) p0 x (Zlength s1) m' /\
             x_P (parse_upd S1 s1 m o) = pf_rep o (x_st S1) (vl (sst_code (s_q m'))) (p_ver o) m' /\
             m' = r_st (res_of s1 (q_pos (x_q S1)) m).
Proof.
  intros LI A.
  pose proof LI as ((Hp & Hl & Hc & Hz) & Hcap & Hs & Hpre & HR & HP & Hcx & Hqu & Hpl & Hem
                    & Fe & Fr & Ft & Hsrv).
  destruct (parse_again S1 s1 p0 x m HR A) as (m' & Er & R').
  exists m'. unfold line_inv, pre_buffer, parse_upd. rewrite Er.
  cbn [x_q x_cap x_st x_P x_L x_hb q_cts q_last q_pos q_err q_rdy q_ts q_act
       r_pos r_state r_version r_st pos_after opt_l].
  assert (Hc' : Zlength (sublist 0 (q_last (x_q S1)) (q_cts (x_q S1)) ++
                         Zrepeat Vundef (x_cap S1 - q_last (x_q S1))) = x_cap S1).
  { rewrite Zlength_app, Zlength_sublist, Zlength_Zrepeat; lia. }
  assert (Hs' : sublist 0 (Zlength s1) (sublist 0 (q_last (x_q S1)) (q_cts (x_q S1)) ++
                         Zrepeat Vundef (x_cap S1 - q_last (x_q S1))) = map Vubyte s1).
  { rewrite sublist0_app1 by (rewrite Zlength_sublist; lia).
    rewrite sublist_sublist00 by lia. exact Hpre. }
  split; [|split; [reflexivity | split; [exact R' | split; reflexivity]]].
  split; [split; [lia | split; [lia | split; [lia | exact Hc']]]|].
  split; [lia|]. split; [exact Hs|]. split; [exact Hs'|]. split; [exact R'|].
  split; [reflexivity|]. repeat (split; [assumption|]); assumption.
Qed.

(** ** ngx_http_alloc_large_header_buffer *)

Lemma pval_nk p v0 b : p <> PKeep -> pval p v0 b = pval p nullval b.
Proof. destruct p; auto; contradiction. Qed.

Lemma pin_pins (n : Z) p0 p v0 b :
  isptr b -> (p0 = PNull) -> pin n p0 p -> pins b n (pval p v0 b).
Proof.
  intros Hb -> [-> | [-> | (z & -> & Hz)]]; unfold pins; simpl; auto.
  right. exists z. auto.
Qed.

Lemma vl_inj a b : 0 <= a <= Int64.max_unsigned -> 0 <= b <= Int64.max_unsigned -> vl a = vl b -> a = b.
Proof.
  intros Ha Hb E. unfold vl in E.
  apply (f_equal (fun v => match v with Vlong i => Int64.unsigned i | _ => 0 end)) in E.
  cbv beta iota in E. rewrite !Int64.unsigned_repr in E; auto.
Qed.

Lemma sst_code_range q : 0 <= sst_code q <= 26.
Proof. destruct q; simpl; lia. Qed.

Lemma sst_code_0 q : sst_code q = 0 -> q = QStart.
Proof. destruct q; simpl; intro; try lia; reflexivity. Qed.

Lemma state0 q : vl (sst_code q) = vl 0 -> q = QStart.
Proof.
  intro E. apply sst_code_0. apply vl_inj; auto; try rep_lia.
  pose proof (sst_code_range q). rep_lia.
Qed.

Lemma alloc_pre_of S1 s1 p0 x m o :
  line_inv S1 s1 p0 x m o -> q_pos (x_q S1) < q_last (x_q S1) ->
  r_rc (res_of s1 (q_pos (x_q S1)) m) = NGX_AGAIN -> isptr (x_st S1) ->
  alloc_pre (parse_upd S1 s1 m o).
Proof.
  intros LI Hlt A Hb.
  pose proof LI as ((Hp & Hl & Hc & Hz) & Hcap & Hs & Hpre & HR & HP & _).
  destruct (parse_again_inv S1 s1 p0 x m o LI A) as (m' & LI' & Hpos & R' & HP' & Em').
  pose proof LI' as ((Hp' & Hl' & Hc' & Hz') & _).
  unfold alloc_pre. rewrite HP'. rewrite Hpos in *.
  pose proof (reach_ptrs _ _ _ _ _ (bytes_ok_bytes s1) R') as PO.
  destruct PO as (Prs & Pme & Pss & Pse & Phs & Phe & Pus & Pue & Pux & Pas & Pre & Php).
  cbn [fresh_rs fresh set_rs s_rs s_me s_ss s_se s_hs s_he s_us s_ue s_ux s_as s_re s_hp] in *.
  pose proof R' as (R1 & R2 & N & E).
  assert (Hne : seg (bytes s1) p0 (Zlength s1) <> []).
  { intro E0. pose proof HR as (_ & H2' & _). rewrite blen_bytes in H2'.
    pose proof (length_seg (bytes s1) p0 (Zlength s1)) as L0.
    pose proof HR as (H1' & _). rewrite blen_bytes in L0.
    specialize (L0 ltac:(lia) ltac:(lia)). rewrite E0 in L0. simpl in L0. lia. }
  destruct (run_rs_set _ _ _ _ _ _ Hne E) as (a & Ha & Ha').
  pose proof (reach_nest _ _ _ _ _ R') as (N1 & N2 & _ & _ & N5 & N6).
  unfold pf_rep; cbn [p_rs p_re p_me p_us p_ue p_ss p_se p_hs p_he p_ux p_as p_hp p_state].
  cbn [x_st x_cap x_q parse_upd q_cts] in *.
  split; [lia|]. split; [lia|]. split; [exact Hz'|].
  split; [eexists; reflexivity|].
  split.
  { rewrite Ha. unfold ptr_fields; cbn [p_rs p_re p_me p_us p_ue p_ss p_se p_hs p_he p_ux p_as p_hp].
    constructor; [right; exists a; split; [lia | reflexivity]|].
    repeat (constructor; [eapply pin_pins; [exact Hb | reflexivity | eassumption]|]). constructor. }
  split; [intros _; rewrite Ha; destruct (x_st S1); try contradiction; simpl; discriminate|].
  split.
  - intro Hse. destruct (s_ss m') as [| |a2] eqn:Ess; [contradiction N5; auto | |].
    + exfalso. apply Hse. destruct (s_se m'); simpl; auto; [destruct Pse as [?|[?|(?&?&?)]]; discriminate|].
      exfalso. apply N1; [discriminate | auto].
    + destruct (x_st S1); try contradiction; simpl; discriminate.
  - intro Hhe. destruct (s_hs m') as [| |a2] eqn:Ehs; [contradiction N6; auto | |].
    + exfalso. apply Hhe. destruct (s_he m'); simpl; auto; [destruct Phe as [?|[?|(?&?&?)]]; discriminate|].
      exfalso. apply N2; [discriminate | auto].
    + destruct (x_st S1); try contradiction; simpl; discriminate.
Qed.

(** [request_start] in [*r] is the model's (for [Run]'s [al_ok]). *)
Lemma al_ok_of S1 s1 p0 x m o :
  line_inv S1 s1 p0 x m o -> q_pos (x_q S1) < q_last (x_q S1) ->
  r_rc (res_of s1 (q_pos (x_q S1)) m) = NGX_AGAIN -> isptr (x_st S1) ->
  al_ok (parse_upd S1 s1 m o) (r_st (res_of s1 (q_pos (x_q S1)) m)).
Proof.
  intros LI Hlt A Hb.
  pose proof LI as ((Hp & Hl & Hc & Hz) & Hcap & Hs & Hpre & HR & HP & _).
  destruct (parse_again_inv S1 s1 p0 x m o LI A) as (m' & LI' & Hpos & R' & HP' & Em').
  rewrite <- Em'.
  pose proof R' as (R1 & R2 & N & E).
  assert (Hne : seg (bytes s1) p0 (Zlength s1) <> []).
  { intro E0. pose proof HR as (_ & H2' & _). rewrite blen_bytes in H2'.
    pose proof (length_seg (bytes s1) p0 (Zlength s1)) as L0.
    pose proof HR as (H1' & _). rewrite blen_bytes in L0.
    specialize (L0 ltac:(lia) ltac:(lia)). rewrite E0 in L0. simpl in L0. lia. }
  destruct (run_rs_set _ _ _ _ _ _ Hne E) as (a & Ha & Ha').
  split; [exact Hb|]. right. exists a. split; [exact Ha|].
  rewrite HP', Hpos. unfold pf_rep; cbn [p_rs x_st parse_upd]. rewrite Ha.
  split; [reflexivity | lia].
Qed.

(** The buffer emptied of CR and LF (post-crlf). *)
Lemma alloc_crlf_inv S1 s1 p0 x m o :
  line_inv S1 s1 p0 x m o -> r_rc (res_of s1 (q_pos (x_q S1)) m) = NGX_AGAIN ->
  p_state (x_P (parse_upd S1 s1 m o)) = vl 0 ->
  let S2 := parse_upd S1 s1 m o in
  exists x', line_inv (with_q S2 (RQ (q_err (x_q S2)) (q_rdy (x_q S2)) (q_ts (x_q S2))
                                   (q_act (x_q S2)) 0 0 (q_cts (x_q S2)))) [] 0 x'
                      (al_st (r_st (res_of s1 (q_pos (x_q S1)) m))) o.
Proof.
  intros LI A Hs0 S2.
  destruct (parse_again_inv S1 s1 p0 x m o LI A) as (m' & LI' & Hpos & R' & HP' & Em').
  rewrite HP' in Hs0. cbn [pf_rep p_state] in Hs0. apply state0 in Hs0.
  pose proof (reach_crlf _ _ _ _ _ (bytes []) R' Hs0) as Rc.
  rewrite <- Em'. replace (al_st m') with m' by (unfold al_st; rewrite Hs0; reflexivity).
  exists (s_rs m'). subst S2.
  destruct LI' as ((Hp & Hl & Hc & Hz) & Hcap & _ & _ & _ & _ & Rest).
  unfold line_inv, pre_buffer, with_q; cbn [x_q x_cap x_st x_P x_L q_cts q_last q_pos q_err q_rdy q_ts].
  split; [split; [lia | split; [lia | split; [lia | exact Hz]]]|].
  split; [exact Hcap|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact Rc|]. split; [exact HP'|]. exact Rest.
Qed.

Lemma offset_inj b i j :
  isptr b -> Z.abs (i - j) < Ptrofs.modulus -> offset_val i b = offset_val j b -> i = j.
Proof.
  intros Hb Hd E0. destruct b; try contradiction. simpl in E0.
  assert (E : Ptrofs.add i0 (Ptrofs.repr i) = Ptrofs.add i0 (Ptrofs.repr j)) by congruence.
  assert (E' : Ptrofs.repr i = Ptrofs.repr j).
  { apply (f_equal (fun z => Ptrofs.sub z i0)) in E.
    rewrite !Ptrofs.sub_add_l, Ptrofs.sub_idem, !Ptrofs.add_zero_l in E. exact E. }
  apply (f_equal Ptrofs.unsigned) in E'. rewrite !Ptrofs.unsigned_repr_eq in E'.
  change Ptrofs.modulus with 18446744073709551616 in *.
  pose proof (Z.div_mod i 18446744073709551616 ltac:(lia)).
  pose proof (Z.div_mod j 18446744073709551616 ltac:(lia)). lia.
Qed.

Lemma offset_congr b b' k z a :
  isptr b -> offset_val k b = offset_val z b -> offset_val (k - a) b' = offset_val (z - a) b'.
Proof.
  intros Hb E0. destruct b; try contradiction. simpl in E0.
  assert (E : Ptrofs.add i (Ptrofs.repr k) = Ptrofs.add i (Ptrofs.repr z)) by congruence.
  assert (E' : Ptrofs.repr k = Ptrofs.repr z).
  { apply (f_equal (fun w => Ptrofs.sub w i)) in E.
    rewrite !Ptrofs.sub_add_l, Ptrofs.sub_idem, !Ptrofs.add_zero_l in E. exact E. }
  destruct b'; simpl; auto. f_equal. f_equal. apply Ptrofs.eqm_samerepr.
  apply Ptrofs.eqm_sub; [|apply Ptrofs.eqm_refl].
  eapply Ptrofs.eqm_trans; [apply Ptrofs.eqm_unsigned_repr|]. rewrite E'.
  apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr.
Qed.

Lemma reloc_pval b b' a p v0 v' :
  isptr b -> p <> PKeep -> reloc b b' a (pval p v0 b) v' -> v' = pval (pshift a p) v0 b'.
Proof.
  intros Hb Hp [(E & ->) | (k & E & ->)]; destruct p; try contradiction; simpl in *; auto.
  - destruct b; try contradiction; discriminate.
  - destruct b; try contradiction; discriminate.
  - apply (offset_congr b b' k z a Hb). auto.
Qed.

Lemma pin_nk n p : pin n PNull p -> p <> PKeep.
Proof. intros [-> | [-> | (z & -> & _)]]; discriminate. Qed.

Lemma F2c {A B} (R : A -> B -> Prop) a b l l' : Forall2 R (a :: l) (b :: l') -> R a b /\ Forall2 R l l'.
Proof. intro H. inversion H; auto. Qed.

(** The unfinished line moved to a new buffer (post-copy, post-relocate). *)
Lemma alloc_move_inv S1 s1 p0 x m o a hb' st' cap' cts' P' :
  line_inv S1 s1 p0 x m o -> q_pos (x_q S1) < q_last (x_q S1) ->
  r_rc (res_of s1 (q_pos (x_q S1)) m) = NGX_AGAIN ->
  let S2 := parse_upd S1 s1 m o in
  q_pos (x_q S2) = x_cap S2 -> isptr (x_st S1) -> cap' <= Int64.max_signed ->
  p_state (x_P S2) <> vl 0 ->
  p_rs (x_P S2) = offset_val a (x_st S2) ->
  0 <= q_pos (x_q S2) - a <= cap' -> Zlength cts' = cap' ->
  sublist 0 (q_pos (x_q S2) - a) cts' = sublist a (q_pos (x_q S2)) (q_cts (x_q S2)) ->
  relocP (x_st S2) st' a (x_P S2) P' ->
  let q := x_q S2 in
  exists s3 x',
    line_inv (XS (RQ (q_err q) (q_rdy q) (q_ts q) (q_act q) (q_pos q - a) (q_pos q - a) cts')
                 hb' st' cap' (x_ctmo S2) (x_hdl S2) (x_L S2) P') s3 0 x'
             (al_st (r_st (res_of s1 (q_pos (x_q S1)) m))) o.
Proof.
  intros LI Hlt A S2 Hfull Hb Hcap' Hst Hrs Ha Hl' Hc' (RL & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9) q.
  destruct (parse_again_inv S1 s1 p0 x m o LI A) as (m' & LI' & Hpos & R' & HP' & Em').
  rewrite <- Em'. clear Em'.
  pose proof LI as ((_ & Hl0 & _ & Hz0) & _ & Hs & Hpre & HR & _).
  pose proof LI' as ((Hp & Hl & Hc & Hz) & Hcap & _ & Hpre' & _ & _ & Hcx & Hqu & Hpl & Hem
                     & Fe & Fr & Ft & Hsrv).
  subst S2 q. rewrite Hpos in *. rewrite HP' in *.
  cbn [pf_rep p_state p_rs p_method p_ver p_cx p_qu p_pl p_em p_minor p_major] in *.
  cbn [parse_upd x_st x_cap x_q q_cts q_last q_pos q_err q_rdy q_ts q_act x_L x_ctmo x_hdl] in *.
  assert (Q : s_q m' <> QStart) by (intro Q; apply Hst; rewrite Q; reflexivity).
  pose proof (reach_ptrs _ _ _ _ _ (bytes_ok_bytes s1) R') as PO.
  destruct PO as (Prs & Pme & Pss & Pse & Phs & Phe & Pus & Pue & Pux & Pas & Pre & Php).
  cbn [fresh_rs fresh set_rs s_rs s_me s_ss s_se s_hs s_he s_us s_ue s_ux s_as s_re s_hp] in *.
  pose proof R' as (R1 & R2 & N & E).
  assert (Hne : seg (bytes s1) p0 (Zlength s1) <> []).
  { intro E0. pose proof HR as (H1' & _).
    pose proof (length_seg (bytes s1) p0 (Zlength s1)) as L0. rewrite blen_bytes in L0, R2.
    specialize (L0 ltac:(lia) ltac:(lia)). rewrite E0 in L0. simpl in L0. lia. }
  destruct (run_rs_set _ _ _ _ _ _ Hne E) as (a' & Ha' & Ha'').
  rewrite Ha' in Hrs. simpl in Hrs.
  assert (a' = a).
  { apply (offset_inj (x_st S1)); auto.
    change Ptrofs.modulus with 18446744073709551616. unfold Int64.max_signed in *. simpl in *. lia. }
  subst a'.
  destruct (reach_move _ _ _ _ _ _ R' Q Ha') as (Ha3 & Rm).
  replace (al_st m') with (shift a m')
    by (unfold al_st; rewrite Ha'; destruct (s_q m'); try reflexivity; exfalso; apply Q; reflexivity).
  exists (sublist a (Zlength s1) s1), PNull.
  rewrite blen_bytes in R2.
  unfold line_inv, pre_buffer; cbn [x_q x_cap x_st x_P x_L q_cts q_last q_pos q_err q_rdy q_ts].
  split; [split; [lia | split; [lia | split; [lia | exact Hl']]]|].
  split; [lia|]. split; [rewrite Zlength_sublist; lia|].
  split.
  { rewrite Zlength_sublist by lia. rewrite Hc'. rewrite <- Hs.
    rewrite sublist_app1 by (rewrite ?Zlength_sublist; lia).
    rewrite Hpre, sublist_map. reflexivity. }
  split; [rewrite <- seg_bytes by lia; exact Rm|].
  split.
  { destruct P' as [m1 v1 h1 c1 q1 l1 e1 st1 us1 ue1 ux1 as1 rs1 re1 me1 ss1 se1 hs1 he1 mi1 ma1].
    cbn [p_method p_ver p_hp p_cx p_qu p_pl p_em p_state p_us p_ue p_ux p_as p_rs p_re p_me
         p_ss p_se p_hs p_he p_minor p_major] in *.
    subst. unfold ptr_fields in RL.
    cbn [pf_rep p_rs p_re p_me p_us p_ue p_ss p_se p_hs p_he p_ux p_as p_hp] in RL.
    repeat (apply F2c in RL; destruct RL as [Hr RL];
            apply reloc_pval in Hr;
            [|exact Hb|first [apply (pin_nk (Zlength s1)); assumption | rewrite Ha'; discriminate]]; subst).
    reflexivity. }
  repeat (split; [assumption|]). assumption.
Qed.

(** ** After the parse *)

Lemma parse_err_rc s pos m :
  r_rc (res_of s pos m) <> NGX_OK -> r_rc (res_of s pos m) <> NGX_AGAIN ->
  10 <= r_rc (res_of s pos m) <= 13.
Proof.
  unfold res_of, parse.
  destruct (run (bytes s) pos (skipn (Z.to_nat pos) (bytes s)) m) as [k s'|k s'|rc s'] eqn:E;
    cbn [finish r_rc].
  - intros _ H. contradiction.
  - destruct (andb _ _); unfold INVALID_09_METHOD; intros H1 H2; [lia | contradiction].
  - apply run_err_rc in E. intros. lia.
Qed.

Lemma client_msg_znth gv rc :
  10 <= rc <= 13 ->
  Znth (rc - 10) [gv ___stringlit_4; gv ___stringlit_3; gv ___stringlit_2; gv ___stringlit_1] =
  client_msg gv rc.
Proof.
  intros H. unfold client_msg.
  assert (rc = 10 \/ rc = 11 \/ rc = 12 \/ rc = 13) as [E | [E | [E | E]]] by lia; subst rc; reflexivity.
Qed.
