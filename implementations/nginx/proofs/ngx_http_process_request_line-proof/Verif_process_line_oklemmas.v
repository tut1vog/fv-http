(** * ngx_http_process_request_line: from the parser's NGX_OK to what the
    rest of the loop body is given

    No C here.  [ok_pre]: when the parser returns NGX_OK on a state that
    [line_inv] describes, the request it leaves meets [line_in], [uri_in]
    (the precondition of ngx_http_process_request_uri), [schema_in],
    [host_in] and [hdr_buf].  From the properties of the parser's model
    (SpecRequestLineProps.ok_line, ok_normal; SpecProcessLineOk.uri_ok,
    ord_ok, hp_ok; SpecRequestLine.parse_ptrs).  [read_again_inv]: the
    request left when the read returns NGX_AGAIN meets [line_inv]. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import VerifLib SpecHost SpecRequestLine SpecProcessLine
  SpecProcessLineMove SpecProcessLineOk.
From NginxFV Require SpecRequestLineProps.
From NginxFV Require Import ngx_http_process_request_line Verif_process_line_defs
  Verif_process_line_lemmas Verif_process_line_okdefs.

(** ** Bytes *)

Lemma B_bytes s i : 0 <= i < Zlength s -> P.B (bytes s) i = Byte.unsigned (Znth i s).
Proof.
  intro H. unfold P.B, bytes, Znth. destruct (Z_lt_dec i 0); [lia|].
  rewrite (nth_indep _ 0 (Byte.unsigned Inhabitant_byte)).
  - apply map_nth.
  - rewrite length_map. rewrite Zlength_correct in H. lia.
Qed.

Lemma bytes_sublist s a b : bytes (sublist a b s) = sublist a b (bytes s).
Proof. unfold bytes. rewrite sublist_map. reflexivity. Qed.

Lemma Zlength_bytes s : Zlength (bytes s) = Zlength s.
Proof. unfold bytes. apply Zlength_map. Qed.

Lemma Znth_bytes_sub s u v i :
  0 <= u <= v -> v <= Zlength s -> 0 <= i < v - u ->
  Znth i (bytes (sublist u v s)) = P.B (bytes s) (i + u).
Proof.
  intros Hu Hv Hi. rewrite B_bytes by lia. unfold bytes.
  rewrite Znth_map by (rewrite Zlength_sublist; lia).
  rewrite Znth_sublist by lia. reflexivity.
Qed.

Lemma sub_sublist (bs : list Z) i j : 0 <= i <= j -> P.sub bs i j = sublist i j bs.
Proof. intros H. unfold P.sub, sublist. rewrite firstn_skipn_comm. do 2 f_equal. lia. Qed.

Lemma bytes_sub_pre s u v pe :
  0 <= u <= pe -> pe <= v -> v <= Zlength s ->
  sublist 0 (pe - u) (bytes (sublist u v s)) = P.sub (bytes s) u pe.
Proof.
  intros Hu Hp Hv. rewrite bytes_sublist.
  rewrite sublist_sublist by lia. rewrite sub_sublist by lia.
  f_equal; lia.
Qed.

(** ** uri_ext, relative to uri_start *)

Lemma estep_shift u l : forall p i,
  fold_left P.estep l (padd p u, i + u) =
  (padd (fst (fold_left P.estep l (p, i))) u, snd (fold_left P.estep l (p, i)) + u).
Proof.
  induction l as [|c l IH]; intros p i; simpl; [reflexivity|].
  replace (P.estep (padd p u, i + u) c)
    with (padd (fst (P.estep (p, i) c)) u, snd (P.estep (p, i) c) + u).
  - destruct (P.estep (p, i) c) as [p' i']. apply IH.
  - unfold P.estep. simpl. replace (i + u + 1) with (i + 1 + u) by lia.
    destruct (c =? 47); [|destruct (c =? 46)]; reflexivity.
Qed.

Lemma ext_scan_shift u l :
  pv_opt (P.ext_scan 0 l) = match P.ext_scan u l with PAt z => Some (z - u) | _ => None end.
Proof.
  unfold P.ext_scan. pose proof (estep_shift u l PNull 0) as H.
  change (padd PNull u) with PNull in H. change (0 + u) with u in H.
  rewrite H. cbn [fst]. destruct (fst (fold_left P.estep l (PNull, 0))); simpl; auto.
  f_equal. lia.
Qed.

Lemma pin_at_inv n z : pin n PNull (PAt z) -> 0 <= z <= n.
Proof. intros [H | [H | (z' & H & Hz)]]; try discriminate. injection H as ->. exact Hz. Qed.

Definition rel_of (u : Z) (p : pv) : option Z :=
  match p with PAt z => Some (z - u) | _ => None end.

Lemma pval_optp p v0 b u : p <> PKeep -> pval p v0 b = optp (rel_of u p) (offset_val u b).
Proof.
  intro H. destruct p; try contradiction; simpl; auto.
  rewrite offset_offset_val. f_equal. lia.
Qed.

(** ** After NGX_OK *)

Lemma ok_pre S1 s1 p0 x m o :
  line_inv S1 s1 p0 x m o -> q_pos (x_q S1) < q_last (x_q S1) ->
  r_rc (res_of s1 (q_pos (x_q S1)) m) = NGX_OK ->
  let R := res_of s1 (q_pos (x_q S1)) m in
  let S2 := parse_upd S1 s1 m o in
  exists ver, r_version R = Some ver /\ 9 <= ver <= 1999 /\
    p_ver (x_P S2) = vl ver /\ p_state (x_P S2) = vl 0 /\
    line_in S2 (r_st R) /\ uri_in S2 (r_st R) /\ schema_in S2 (r_st R) /\
    host_in S2 (r_st R) /\ hdr_buf S2 s1 /\
    0 < x_cap S2 <= Int64.max_signed /\ x_st S2 = x_st S1 /\
    (exists sl sd, l_srv (x_L S2) = (vl sl, sd)).
Proof.
  intros LI Hlt Hok R S2.
  pose proof LI as ((Hp & Hl & Hc & Hz) & Hcap & Hs & Hpre & HR & HP & Hcx & Hqu & Hpl & Hem
                    & Fe & Fr & Ft & Hsrv).
  pose proof HR as (R1 & R2 & _). rewrite blen_bytes in R2.
  pose proof (bytes_ok_bytes s1) as Hbs.
  assert (HB : P.blen (bytes s1) = Zlength s1) by (exact (blen_bytes s1)).
  assert (HB' : Z.of_nat (length (bytes s1)) = Zlength s1) by (exact (blen_bytes s1)).
  assert (ER : res_of s1 (q_pos (x_q S1)) m = parse (bytes s1) p0 fresh).
  { unfold res_of. rewrite (reach_parse _ _ _ _ _ HR). apply parse_fresh_rs.
    rewrite blen_bytes. lia. }
  subst R S2. unfold parse_upd. cbv zeta. rewrite ER in *. clear ER.
  assert (Hp0 : 0 <= p0 <= P.blen (bytes s1)) by lia.
  destruct (P.ok_line (bytes s1) Hbs p0 Hp0 Hok) as (k & a & e & u & v & ver & H). cbv zeta in H.
  destruct H as (Kpos & Kst & Kk & Klf & Kre & Krs & Kme & Kae & Keu & _ & _ & _ & _ & Kus & Kue
                 & Kuv & _ & Kver & Kv & _).
  pose proof (uri_ok (bytes s1) Hbs p0 Hp0 Hok) as (UA & UB).
  pose proof (ord_ok (bytes s1) p0 Hok) as (OH & OS).
  pose proof (P.ok_normal (bytes s1) Hbs p0 Hp0 Hok) as ON. cbv zeta in ON.
  pose proof (parse_ptrs (bytes s1) p0 fresh Hbs ltac:(lia) (safe_fresh _ _)) as PO.
  rewrite HB' in PO.
  destruct PO as (Prs & Pme & Pss & Pse & Phs & Phe & Pus & Pue & Pux & Pas & Pre & Php).
  cbn [fresh s_rs s_me s_ss s_se s_hs s_he s_us s_ue s_ux s_as s_re s_hp] in *.
  pose proof (hp_ok (bytes s1) p0 Hok) as HPK.
  rewrite HB in Kk.
  set (mf := r_st (parse (bytes s1) p0 fresh)) in *.
  unfold pos_after. rewrite Kpos, Kst, Kver. cbn [opt_l].
  assert (Ecs : sublist 0 (q_last (x_q S1)) (q_cts (x_q S1)) = map Vubyte s1)
    by (rewrite <- Hs; exact Hpre).
  rewrite Ecs.
  set (n := Zlength s1) in *.
  set (cts2 := map Vubyte s1 ++ Zrepeat Vundef (x_cap S1 - q_last (x_q S1))).
  assert (Hc2 : forall i j, 0 <= i <= j -> j <= n ->
            sublist i j cts2 = map Vubyte (sublist i j s1)).
  { intros i j Hi Hj. unfold cts2. rewrite sublist_app1 by (rewrite ?Zlength_map; lia).
    apply sublist_map. }
  assert (Hrng : 0 <= a /\ a <= e /\ e + 1 < u /\ u < v /\ v <= k /\ k < n /\ n <= x_cap S1 /\
                 x_cap S1 <= Int64.max_signed) by lia.
  assert (Kre' : exists re, s_re mf = PAt re /\ k - 1 <= re <= k).
  { destruct Kre as [Kre | Kre]; [exists k | exists (k - 1)]; split; auto; lia. }
  destruct Kre' as (re & Kre' & Hre).
  exists ver. split; [reflexivity|]. split; [destruct Kv as [(-> & _) | (? & _)]; lia|].
  split; [reflexivity|]. split; [reflexivity|].
  (* line_in *)
  split.
  { exists a, e, re.
    cbn [x_P x_st x_q x_cap q_pos pf_rep p_rs p_me p_re p_hp].
    rewrite Krs, Kme, Kre'. cbn [pval].
    repeat (split; [first [reflexivity | lia]|]).
    destruct (s_hp mf) as [| |h] eqn:Ehp.
    - exfalso. exact (pin_nk _ _ Php eq_refl).
    - left. split; reflexivity.
    - right. exists h. split; [reflexivity|]. split; [reflexivity|].
      apply pin_at_inv in Php. specialize (HPK h k eq_refl Kpos). lia. }
  (* uri_in *)
  split.
  { exists u, (sublist u v s1), (Znth v s1), (rel_of u (s_as mf)), (rel_of u (s_ux mf)).
    assert (Hls : Zlength (sublist u v s1) = v - u) by (rewrite Zlength_sublist; lia).
    rewrite Hls. replace (u + (v - u)) with v by lia.
    cbn [x_P x_st x_q x_cap q_cts pf_rep p_us p_ue p_cx p_qu p_em p_ux p_as].
    rewrite Kus, Kue. cbn [pval].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
    split.
    { fold cts2. rewrite Hc2 by lia. f_equal. apply sublist_last_1; lia. }
    split; [rewrite Hcx; destruct (s_cx mf); reflexivity|].
    split; [rewrite Hqu; destruct (s_qu mf); reflexivity|].
    split; [rewrite Hem; destruct (s_em mf); reflexivity|].
    split; [apply pval_optp; exact (pin_nk _ _ Pux)|].
    split; [apply pval_optp; exact (pin_nk _ _ Pas)|].
    split.
    { destruct (s_as mf) as [| |z] eqn:Eas; cbn [rel_of args_pre]; auto.
      destruct (UA z eq_refl) as (u' & v' & Hu' & Hv' & Hzz & Hq).
      rewrite Kus in Hu'. injection Hu' as <-. rewrite Kue in Hv'. injection Hv' as <-.
      rewrite Zlength_bytes, Hls. split; [lia|].
      rewrite Znth_bytes_sub by lia. replace (z - u - 1 + u) with (z - 1) by lia. exact Hq. }
    split.
    { rewrite Znth_bytes_sub by lia. exact (UB u Kus). }
    intro Hfl. unfold uflags in Hfl. apply orb_false_iff in Hfl. destruct Hfl as [Hfl Hf3].
    apply orb_false_iff in Hfl. destruct Hfl as [Hf1 Hf2].
    destruct (ON Hf1 Hf2 Hf3) as (u' & v' & pe & Hu' & Hv' & Hpe & Hnp & Hext & _ & Hargs).
    rewrite Kus in Hu'. injection Hu' as <-. rewrite Kue in Hv'. injection Hv' as <-.
    exists (pe - u). rewrite Zlength_bytes, Hls.
    rewrite bytes_sub_pre by lia.
    split; [lia|]. split; [exact Hnp|].
    split; [rewrite (ext_scan_shift u), <- Hext; reflexivity|].
    destruct Hargs as [(Has & Hpe') | (Has & Hq & Hnh)].
    - left. rewrite Has. split; [reflexivity | lia].
    - right. destruct (UA (pe + 1) Has) as (u' & v' & Hu' & Hv' & Hzz & _).
      rewrite Kus in Hu'. injection Hu' as <-. rewrite Kue in Hv'. injection Hv' as <-.
      rewrite Has. cbn [rel_of].
      split; [f_equal; lia|].
      split; [rewrite Znth_bytes_sub by lia; replace (pe - u + u) with pe by lia; exact Hq|].
      apply Forall_Znth. intros i Hi.
      rewrite Zlength_sublist in Hi by (rewrite ?Zlength_bytes, ?Hls; lia).
      rewrite Znth_sublist by lia.
      rewrite Znth_bytes_sub by lia.
      specialize (Hnh (i + (pe - u + 1) + u) ltac:(lia)). unfold P.nohash in Hnh.
      apply negb_true_iff, Z.eqb_neq in Hnh. exact Hnh. }
  (* schema_in *)
  split.
  { unfold schema_in. cbn [x_P x_st x_q x_cap pf_rep p_ss p_se].
    destruct (s_se mf) as [| |se] eqn:Ese.
    - exfalso. exact (pin_nk _ _ Pse eq_refl).
    - left. split; reflexivity.
    - right. destruct (OS se eq_refl) as (ss & Hss & Hle). exists ss, se.
      rewrite Hss. rewrite Hss in Pss. apply pin_at_inv in Pss. apply pin_at_inv in Pse.
      repeat (split; [first [reflexivity | lia]|]). lia. }
  (* host_in *)
  split.
  { unfold host_in. cbn [x_P x_st x_q x_cap q_cts pf_rep p_hs p_he].
    destruct (s_he mf) as [| |he] eqn:Ehe.
    - exfalso. exact (pin_nk _ _ Phe eq_refl).
    - left. split; reflexivity.
    - right. destruct (OH he eq_refl) as (hs & Hhs & Hle). exists hs, he, (sublist hs he s1).
      rewrite Hhs. rewrite Hhs in Phs. apply pin_at_inv in Phs. apply pin_at_inv in Phe.
      repeat (split; [first [reflexivity | lia]|]).
      split; [rewrite Zlength_sublist; lia|].
      fold cts2. apply Hc2; lia. }
  (* hdr_buf *)
  split.
  { unfold hdr_buf, pre_buffer.
    cbn [x_q x_cap q_pos q_last q_cts q_err q_rdy q_ts].
    fold cts2.
    assert (Zlength cts2 = x_cap S1).
    { unfold cts2. rewrite Zlength_app, Zlength_map, Zlength_Zrepeat by lia. lia. }
    split; [split; [lia | split; [lia | split; [lia | assumption]]]|].
    split; [exact Hs|].
    split; [rewrite Hc2 by lia; rewrite sublist_same by lia; reflexivity|].
    split; [lia|].
    split.
    { replace (k + 1 - 1) with k by lia. rewrite B_bytes in Klf by lia.
      rewrite <- (Byte.repr_unsigned (Znth k s1)). f_equal. exact Klf. }
    auto. }
  cbn [x_cap x_st x_L]. split; [lia|]. split; [reflexivity | exact Hsrv].
Qed.

(** ** The read that returns NGX_AGAIN *)

Lemma read_again_inv t rm ra F S res E S1 s p0 x m o :
  RD t rm ra F S res E S1 -> res = NGX_AGAIN -> line_inv S s p0 x m o ->
  Zlength (q_cts (x_q S1)) = x_cap S1 ->
  line_inv S1 s p0 x m o.
Proof.
  intros (q' & -> & PP & PR & PA & PC & PRes & FL & RNG) Hres LI Hlen.
  pose proof LI as ((Hp & Hl & Hc & Hz) & Hcap & Hs & Hpre & HR & HP & Hcx & Hqu & Hpl & Hem
                    & Fe & Fr & Ft & Hsrv).
  cbn [x_q x_cap with_q] in *.
  destruct (FL ltac:(unfold NGX_AGAIN, NGX_ERROR in *; lia)) as (Fe' & Fr' & Ft').
  assert (Hq' : q_pos q' = q_pos (x_q S) /\ q_last q' = q_last (x_q S) /\
                sublist 0 (q_last (x_q S)) (q_cts q') = sublist 0 (q_last (x_q S)) (q_cts (x_q S))).
  { destruct (Z.lt_ge_cases (q_pos (x_q S)) (q_last (x_q S))) as [Hlt | Hge].
    { destruct (PP Hlt) as (Hr & _ & _). unfold NGX_AGAIN in Hres. lia. }
    assert (Heq : q_pos (x_q S) = q_last (x_q S)) by lia.
    assert (Hok : forall rc, res = (if rc =? NGX_OK then NGX_AGAIN else NGX_ERROR) -> rc = NGX_OK).
    { intros rc Hr. destruct (Z.eqb_spec rc NGX_OK); auto. unfold NGX_AGAIN, NGX_ERROR in *. lia. }
    destruct Fr as [R0 | R1].
    - destruct (PA Heq [] (x_q S) E (or_introl (conj R0 (conj eq_refl eq_refl))) eq_refl)
        as (rc & _ & Hr & Hq).
      rewrite (Hq (Hok rc Hr)). unfold set_ts; cbn [q_pos q_last q_cts]. auto.
    - destruct (PR Heq R1) as (n & out & rdy & ts & rest & HE & Hn).
      destruct (RNG Heq R1 n out rdy ts rest HE) as [Na | [Ne | Nz]].
      + subst n.
        destruct (PA Heq [EvRecv (rbuf S) (rsize S) NGX_AGAIN out rdy ts]
                    (after_recv (x_q S) out rdy ts) rest) as (rc & _ & Hr & Hq).
        { right. split; auto. exists out, rdy, ts. auto. }
        { exact HE. }
        rewrite (Hq (Hok rc Hr)). unfold set_ts, after_recv; cbn [q_pos q_last q_cts].
        split; [reflexivity|]. split; [reflexivity|].
        rewrite sublist0_app1 by (rewrite Zlength_sublist; lia).
        rewrite sublist_sublist00 by lia. reflexivity.
      + exfalso. destruct (PC Heq R1 n out rdy ts rest HE (or_intror Ne)) as (Hr & _).
        unfold NGX_AGAIN, NGX_ERROR in *. lia.
      + destruct (Z.eq_dec n 0) as [N0 | N0].
        { exfalso. destruct (PC Heq R1 n out rdy ts rest HE (or_introl N0)) as (Hr & _).
          unfold NGX_AGAIN, NGX_ERROR in *. lia. }
        exfalso. destruct (Hn ltac:(lia)) as (Hr & _). unfold NGX_AGAIN in *. lia. }
  destruct Hq' as (Q1 & Q2 & Q3).
  unfold line_inv, pre_buffer; cbn [x_q x_cap x_st x_P x_L with_q].
  rewrite Q1, Q2.
  split; [split; [lia | split; [lia | split; [lia | exact Hlen]]]|].
  split; [lia|]. split; [exact Hs|].
  split; [rewrite Hs, Q3, <- Hs; exact Hpre|].
  split; [exact HR|]. split; [exact HP|].
  repeat (split; [assumption|]). assumption.
Qed.
