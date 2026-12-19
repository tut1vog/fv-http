(** * CPJ07: the contract's iterations as runs of the header caller

    [prh_post] (tmo = 0) gives the iterations [its] of one call:
    [chain G S0 true its fin].  This file projects them onto the pure
    header caller of [SpecHeaderCaller] ([HStep], which fv-http proves
    equal to its whole-stream header parser): every iteration is a finite
    run of [HStep] steps, and the names and values of the lines nginx
    stored are the ones [HStep] keeps.

    The representation [HRel S c] is read off the contract's own state
    ([rs]): the buffer's bytes from the line's start on are the stream's
    there (bytes before it may differ: nginx wrote NULs at the end of the
    names and values it stored), [b->pos] is [h_pos], the parser state
    has the [obs] of the caller's state (CPJ06: nginx keeps the fields of
    the last line, the caller starts each line from [C.fresh]).  Nothing
    is assumed of how C memory relates to it: [chain] and the states in
    it are what the VST proof of [ngx_http_process_request_headers]
    establishes ([Verif_prh.body_ngx_http_process_request_headers]).

    What stays a premise ([cfp]): every configuration the request has at
    an iteration has [underscores_in_headers off] and
    [ignore_invalid_headers on] (fv-http's parser runs with
    [allow_underscores] off and drops invalid lines).  [chain] does not
    record [cf_ok] for the configurations a Host handler switches to, so
    the premise is stated on the iterations. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel.
From NginxFV Require SpecHeaderCaller PrhDefs.
Module SC := NginxFV.SpecHeaderCaller.
Module C := NginxFV.SpecHeader.
Local Open Scope Z_scope.

(** ** Lists *)

Lemma blen_bytes l : SC.blen (bytes l) = Zlength l.
Proof. unfold SC.blen, bytes. rewrite Zlength_correct, length_map. reflexivity. Qed.

Lemma blen_skipn n l : 0 <= n <= SC.blen l -> SC.blen (skipn (Z.to_nat n) l) = SC.blen l - n.
Proof. unfold SC.blen. intros H. rewrite length_skipn. lia. Qed.

Lemma blen_app (l l' : list Z) : SC.blen (l ++ l') = SC.blen l + SC.blen l'.
Proof. unfold SC.blen. rewrite length_app. lia. Qed.

Lemma blen_nonneg (l : list Z) : 0 <= SC.blen l.
Proof. unfold SC.blen. lia. Qed.

Lemma blen_nil (l : list Z) : SC.blen l = 0 -> l = [].
Proof. unfold SC.blen. intros H. apply length_zero_iff_nil. lia. Qed.

Lemma skipn_mono p q (l l' : list Z) : 0 <= p <= q ->
  skipn (Z.to_nat p) l = skipn (Z.to_nat p) l' -> skipn (Z.to_nat q) l = skipn (Z.to_nat q) l'.
Proof.
  intros H E. replace (Z.to_nat q) with (Z.to_nat p + Z.to_nat (q - p))%nat by lia.
  rewrite <- !skipn_skipn. rewrite E. reflexivity.
Qed.

Lemma skipn_app_le' {A} n (l x : list A) : (n <= length l)%nat -> skipn n (l ++ x) = skipn n l ++ x.
Proof. intros H. rewrite skipn_app. replace (n - length l)%nat with 0%nat by lia. reflexivity. Qed.

Lemma bytes_app l l' : bytes (l ++ l') = bytes l ++ bytes l'.
Proof. unfold bytes. apply map_app. Qed.

Lemma bytes_sublist a e l : 0 <= a ->
  bytes (sublist a e l) = firstn (Z.to_nat (e - a)) (skipn (Z.to_nat a) (bytes l)).
Proof.
  intros Ha. unfold sublist, bytes. rewrite skipn_firstn_comm, skipn_map, firstn_map.
  f_equal. f_equal. lia.
Qed.

Lemma bytes_sublist_end a l : 0 <= a <= Zlength l ->
  bytes (sublist a (Zlength l) l) = skipn (Z.to_nat a) (bytes l).
Proof.
  intros H. rewrite bytes_sublist by lia. apply firstn_all2.
  rewrite length_skipn. unfold bytes. rewrite length_map. rewrite Zlength_correct in *. lia.
Qed.

Lemma skipn_mid {A B} (f : A -> B) k (pre post : list A) y y' : (length pre < k)%nat ->
  skipn k (map f (pre ++ y :: post)) = skipn k (map f (pre ++ y' :: post)).
Proof.
  intros H. rewrite !map_app, !skipn_app. rewrite !length_map.
  replace (k - length pre)%nat with (Datatypes.S (k - length pre - 1)) by lia. reflexivity.
Qed.

(** A write before [n] leaves the bytes from [n] on. *)
Lemma skipn_upd i n l x : i < n ->
  skipn (Z.to_nat n) (bytes (upd_Znth i l x)) = skipn (Z.to_nat n) (bytes l).
Proof.
  intros H. unfold upd_Znth. destruct (Sumbool.sumbool_and _ _ _ _ _ _) as [[H1 H2]|]; [|reflexivity].
  assert (El : l = sublist 0 i l ++ Znth i l :: sublist (i + 1) (Zlength l) l).
  { rewrite <- sublist_next by lia. rewrite sublist_rejoin by lia. rewrite sublist_same by lia. reflexivity. }
  unfold bytes. rewrite (skipn_mid _ _ _ _ x (Znth i l)); [rewrite <- El; reflexivity|].
  rewrite <- ZtoNat_Zlength, Zlength_sublist by lia. lia.
Qed.

Lemma Zlength_upd {A} i (l : list A) x : Zlength (upd_Znth i l x) = Zlength l.
Proof.
  unfold upd_Znth. destruct (Sumbool.sumbool_and _ _ _ _ _ _) as [[H1 H2]|]; [|reflexivity].
  rewrite Zlength_app, Zlength_cons, !Zlength_sublist by lia. lia.
Qed.

(** ** The model's parser state and the caller's *)

Lemma shift_eq a m : shift a m = SC.shiftm a m.
Proof. destruct m as [q h i l iv x1 x2 x3 x4]. unfold shift, SC.shiftm, SC.oshift. cbn. destruct x1, x2, x3, x4; reflexivity. Qed.

Lemma obs_trim m : SC.obs (trim m) = SC.obs m.
Proof. destruct m as [q h i l iv x1 x2 x3 x4]. destruct q; reflexivity. Qed.

Lemma obsD_eq m m' : SC.obsD m = SC.obsD m' ->
  inv m = inv m' /\ hns m = hns m' /\ hne m = hne m' /\ hvs m = hvs m' /\ hve m = hve m'.
Proof. unfold SC.obsD. intros E. injection E. intros. repeat split; assumption. Qed.

(** [underscores_in_headers off], [ignore_invalid_headers on]. *)
Definition cfp (C : cf) : Prop := c_au C = 0 /\ c_ig C <> 0.

Lemma parse_of_eq S : c_au (s_cf S) = 0 ->
  parse_of S = parse false false (bytes (b_bs (s_buf S))) (b_pos (s_buf S)) (s_m S).
Proof. intros H. unfold parse_of, prun. rewrite H. reflexivity. Qed.

(** ** The representation *)

Record HRel (S : rs) (c : SC.hcfg) : Prop := {
  hr_d : 0 <= SC.h_d c <= SC.blen (SC.h_w c);
  hr_len : Zlength (b_bs (s_buf S)) = SC.blen (SC.hbuf c);
  hr_bytes : skipn (Z.to_nat (SC.h_p0 c)) (bytes (b_bs (s_buf S))) = skipn (Z.to_nat (SC.h_p0 c)) (SC.hbuf c);
  hr_pos : b_pos (s_buf S) = SC.h_pos c;
  hr_tl : Zlength (b_tl (s_buf S)) = b_cap (s_buf S) - b_last (s_buf S);
  hr_p : 0 <= SC.h_p0 c <= SC.h_pos c /\ SC.h_pos c <= SC.blen (SC.hbuf c);
  hr_obs : SC.obs (s_m S) = SC.obs (SC.h_m c);
  hr_trk : SC.trk (SC.h_p0 c) (SC.h_pos c) (SC.h_m c);
  hr_line : (st (SC.h_m c) = SStart /\ SC.h_pos c = SC.h_p0 c) \/
            (SC.NS (SC.h_m c) /\ hns (SC.h_m c) = Some (SC.h_p0 c)) }.

Lemma hrel_same S S' c : HRel S c ->
  b_bs (s_buf S') = b_bs (s_buf S) -> b_pos (s_buf S') = b_pos (s_buf S) ->
  Zlength (b_tl (s_buf S')) = b_cap (s_buf S') - b_last (s_buf S') -> s_m S' = s_m S -> HRel S' c.
Proof.
  intros [Hd Hl Hb Hp Ht Hpp Ho Htk Hln] E1 E2 E3 E4.
  constructor; try rewrite E1; try rewrite E2; try rewrite E4; assumption.
Qed.

Lemma hrel_hbuf S c : HRel S c -> SC.blen (SC.hbuf c) = SC.blen (SC.h_w c) - SC.h_d c.
Proof. intros R. unfold SC.hbuf. apply blen_skipn. exact (hr_d _ _ R). Qed.

(** The call on the model's buffer and state is observed as the call on
    the caller's (CPJ06). *)
Lemma hrel_parse S c : HRel S c -> c_au (s_cf S) = 0 ->
  SC.oobs (parse_of S) = SC.oobs (parse false false (SC.hbuf c) (SC.h_pos c) (SC.h_m c)).
Proof.
  intros R Hau. rewrite parse_of_eq by exact Hau. rewrite (hr_pos _ _ R). apply SC.parse_obs.
  - apply (skipn_mono (SC.h_p0 c)); [pose proof (hr_p _ _ R); lia|exact (hr_bytes _ _ R)].
  - exact (hr_obs _ _ R).
Qed.

(** The start of the first call: [r->state] at sw_start, the stream is
    the buffer's bytes, its header section starts at [b->pos]. *)
Theorem hrel_init S : st (s_m S) = SStart -> 0 <= b_pos (s_buf S) <= b_last (s_buf S) ->
  Zlength (b_tl (s_buf S)) = b_cap (s_buf S) - b_last (s_buf S) ->
  HRel S (SC.HC (bytes (b_bs (s_buf S))) 0 (b_pos (s_buf S)) (b_pos (s_buf S)) C.fresh 0 []).
Proof.
  intros Q P T. unfold b_last in *.
  assert (Hb : SC.hbuf (SC.HC (bytes (b_bs (s_buf S))) 0 (b_pos (s_buf S)) (b_pos (s_buf S)) C.fresh 0 []) =
               bytes (b_bs (s_buf S))) by reflexivity.
  constructor; cbn [SC.h_w SC.h_d SC.h_p0 SC.h_pos SC.h_m]; rewrite ?Hb, ?blen_bytes.
  - lia.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact T.
  - lia.
  - rewrite (SC.obs_start _ Q). reflexivity.
  - apply SC.trk_start. reflexivity.
  - left. split; reflexivity.
Qed.

(** ** Phase A *)

Lemma rel_read S c n nb S2 : HRel S c -> read_ok S n nb S2 -> n <> NGX_ERROR ->
  exists c2, SC.HStar c c2 /\ SC.h_fs c2 = SC.h_fs c /\ HRel S2 c2 /\ s_cf S2 = s_cf S.
Proof.
  intros R Rd Ne. pose proof R as [Hd Hl Hb Hp Ht Hpp Ho Htk Hln].
  destruct Rd as (P1 & P2 & P3 & P4 & P5 & M1 & M2 & M3 & M4 & M5 & M6 & M7 & Cf & M9 & M).
  destruct (b_pos (s_buf S) <? b_last (s_buf S)).
  - destruct M as (_ & _ & ->). exists c. split; [constructor|]. auto.
  - destruct M as [(_ & _ & Eb)|[E|(Hn & Ln & Eb)]]; [|contradiction|].
    + exists c. split; [constructor|]. split; [reflexivity|]. split; [|exact Cf].
      apply (hrel_same S); try assumption.
    + exists (SC.HC (SC.h_w c ++ bytes nb) (SC.h_d c) (SC.h_p0 c) (SC.h_pos c) (SC.h_m c) (SC.h_n c) (SC.h_fs c)).
      split; [apply SC.hstar_one; apply SC.HRead|]. split; [reflexivity|]. split; [|exact Cf].
      assert (Hb2 : SC.hbuf (SC.HC (SC.h_w c ++ bytes nb) (SC.h_d c) (SC.h_p0 c) (SC.h_pos c) (SC.h_m c) (SC.h_n c) (SC.h_fs c))
                    = SC.hbuf c ++ bytes nb).
      { unfold SC.hbuf. cbn [SC.h_w SC.h_d]. apply skipn_app_le'. unfold SC.blen in Hd. lia. }
      assert (Lnb : SC.blen (bytes nb) = Zlength nb) by apply blen_bytes.
      constructor; cbn [SC.h_w SC.h_d SC.h_p0 SC.h_pos SC.h_m]; rewrite ?Hb2.
      * rewrite blen_app. pose proof (blen_nonneg (bytes nb)). lia.
      * rewrite Eb, Zlength_app, blen_app. lia.
      * rewrite Eb, bytes_app. rewrite !skipn_app_le'; [rewrite Hb; reflexivity| |].
        -- unfold SC.blen in *. lia.
        -- assert (L : Z.of_nat (length (bytes (b_bs (s_buf S)))) = Zlength (b_bs (s_buf S)))
             by (rewrite <- blen_bytes; reflexivity). lia.
      * rewrite P4. exact Hp.
      * exact P5.
      * rewrite blen_app. pose proof (blen_nonneg (bytes nb)). lia.
      * rewrite M1. exact Ho.
      * exact Htk.
      * exact Hln.
Qed.

Lemma rel_alloc S c S1 : HRel S c -> full S -> alloc_ok S S1 ->
  exists c1, SC.HStar c c1 /\ SC.h_fs c1 = SC.h_fs c /\ HRel S1 c1 /\ s_cf S1 = s_cf S.
Proof.
  intros R F A. pose proof R as [Hd Hl Hb Hp Ht Hpp Ho Htk Hln].
  pose proof (hrel_hbuf _ _ R) as Lb. unfold full in F. unfold b_last in *.
  pose proof (Zlength_nonneg (b_tl (s_buf S))) as T0.
  assert (Pb : SC.h_pos c = SC.blen (SC.hbuf c)) by lia.
  unfold alloc_ok in A. cbv zeta in A.
  destruct A as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & Cf & A11 & A12 & M).
  assert (Qs : st (SC.h_m c) = st (s_m S)) by (rewrite <- (SC.obs_st (SC.h_m c)), <- Ho; apply SC.obs_st).
  assert (Dq : st (s_m S) = SStart \/ st (s_m S) <> SStart)
    by (destruct (st (s_m S)); [left; reflexivity|right; discriminate ..]).
  destruct Dq as [Q|Q].
  - rewrite Q in M. destruct M as (E1 & E2 & E3 & E4).
    exists (SC.HC (SC.h_w c) (SC.h_d c + SC.h_pos c) 0 0 (SC.h_m c) (SC.h_n c) (SC.h_fs c)).
    split; [apply SC.hstar_one; apply SC.HClear; [exact Pb|congruence]|]. split; [reflexivity|]. split; [|exact Cf].
    assert (Hb1 : SC.hbuf (SC.HC (SC.h_w c) (SC.h_d c + SC.h_pos c) 0 0 (SC.h_m c) (SC.h_n c) (SC.h_fs c)) = []).
    { apply blen_nil. unfold SC.hbuf. cbn [SC.h_w SC.h_d]. rewrite blen_skipn; lia. }
    constructor; cbn [SC.h_w SC.h_d SC.h_p0 SC.h_pos SC.h_m]; rewrite ?Hb1, ?E1, ?E2, ?E3.
    + lia.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + exact A4.
    + cbn. lia.
    + rewrite obs_trim. exact Ho.
    + apply SC.trk_start. congruence.
    + left. split; [congruence|reflexivity].
  - assert (M' : b_bs (s_buf S1) = sublist (line_start (s_m S)) (b_pos (s_buf S)) (b_bs (s_buf S)) /\
                 b_pos (s_buf S1) = b_pos (s_buf S) - line_start (s_m S) /\
                 s_m S1 = shift (line_start (s_m S)) (trim (s_m S))).
    { destruct (st (s_m S)); [congruence|..]; destruct M as (E1 & E2 & E3 & _); auto. }
    clear M. destruct M' as (E1 & E2 & E3).
    destruct Hln as [(Q' & _)|(N & Hn)]; [congruence|].
    assert (Nm : SC.NS (s_m S)) by (unfold SC.NS in *; rewrite <- Qs; exact N).
    assert (La : line_start (s_m S) = SC.h_p0 c).
    { unfold line_start. rewrite <- (SC.obs_hns _ Nm), Ho, (SC.obs_hns _ N), Hn. reflexivity. }
    rewrite La in E1, E2, E3.
    exists (SC.HC (SC.h_w c) (SC.h_d c + SC.h_p0 c) 0 (SC.h_pos c - SC.h_p0 c) (SC.shiftm (SC.h_p0 c) (SC.h_m c)) (SC.h_n c) (SC.h_fs c)).
    split; [apply SC.hstar_one; apply SC.HMove; [exact Pb|congruence|exact Hn]|]. split; [reflexivity|]. split; [|exact Cf].
    assert (Hb1 : SC.hbuf (SC.HC (SC.h_w c) (SC.h_d c + SC.h_p0 c) 0 (SC.h_pos c - SC.h_p0 c)
                    (SC.shiftm (SC.h_p0 c) (SC.h_m c)) (SC.h_n c) (SC.h_fs c)) = skipn (Z.to_nat (SC.h_p0 c)) (SC.hbuf c)).
    { unfold SC.hbuf. cbn [SC.h_w SC.h_d]. rewrite skipn_skipn. f_equal. lia. }
    assert (Bs : bytes (b_bs (s_buf S1)) = skipn (Z.to_nat (SC.h_p0 c)) (SC.hbuf c)).
    { rewrite E1, Hp, Pb, <- Hl. rewrite bytes_sublist_end by lia. exact Hb. }
    constructor; cbn [SC.h_w SC.h_d SC.h_p0 SC.h_pos SC.h_m]; rewrite ?Hb1.
    + lia.
    + rewrite <- blen_bytes, Bs. reflexivity.
    + cbn [Z.to_nat skipn]. exact Bs.
    + rewrite E2, Hp. reflexivity.
    + exact A4.
    + rewrite blen_skipn by lia. lia.
    + rewrite E3, shift_eq, SC.obs_shift, obs_trim, Ho, <- SC.obs_shift. reflexivity.
    + replace 0 with (SC.h_p0 c - SC.h_p0 c) at 1 by lia. apply SC.trk_shift. exact Htk.
    + right. split; [apply SC.ns_shift; exact N|]. unfold SC.shiftm. cbn [hns]. rewrite Hn. cbn. f_equal. lia.
Qed.

Lemma rel_pa G S e x c : HRel S c -> pa G S e x ->
  match x with
  | inr S2 | inl (RAlive S2) => exists c2, SC.HStar c c2 /\ SC.h_fs c2 = SC.h_fs c /\ HRel S2 c2 /\ s_cf S2 = s_cf S
  | _ => True
  end.
Proof.
  intros R P. destruct P as [S0 F|S0 a F H1 H2|S0 S1 e0 n nb S2 A Rd]; [exact I|exact I|].
  assert (C1 : exists c1, SC.HStar c c1 /\ SC.h_fs c1 = SC.h_fs c /\ HRel S1 c1 /\ s_cf S1 = s_cf S0).
  { destruct A as [(_ & _ & ->)|(F & Al & _)]; [exists c; split; [constructor|]; auto|].
    exact (rel_alloc _ _ _ R F Al). }
  destruct C1 as (c1 & St1 & F1 & R1 & Cf1).
  destruct (Z.eqb_spec n NGX_AGAIN) as [Ea|Ea]; [|destruct (Z.eqb_spec n NGX_ERROR) as [Ee|Ee]; [exact I|]].
  all: assert (Ne : n <> NGX_ERROR) by (try exact Ee; subst n; unfold NGX_ERROR; cbv; discriminate).
  all: destruct (rel_read _ _ _ _ _ R1 Rd Ne) as (c2 & St2 & F2 & R2 & Cf2).
  all: exists c2; split; [exact (SC.hstar_trans _ _ _ St1 St2)|]; split; [congruence|]; split; [exact R2|congruence].
Qed.

Lemma pa_next G S e a S' : ~ pa G S e (inl (RNext a S')).
Proof.
  intros P. remember (inl (RNext a S')) as x eqn:Ex. destruct P; try discriminate Ex.
  destruct (n =? NGX_AGAIN); [discriminate Ex|]. destruct (n =? NGX_ERROR); discriminate Ex.
Qed.

(** ** Phase B *)

(** How a call that ended the request ended it: the end of the header
    section (the caller's call returns it at the same LF), an invalid
    line (also for the caller), or a line nginx did not keep going after
    (too many headers, no memory, or a header handler that finalized the
    request). *)
Inductive hend (S2 : rs) (c : SC.hcfg) : Prop :=
  | HE_hdone k m1 m1' : parse_of S2 = OHDone k m1 ->
      parse false false (SC.hbuf c) (SC.h_pos c) (SC.h_m c) = OHDone k m1' -> SC.obsH m1 = SC.obsH m1' ->
      HRel S2 c -> hend S2 c
  | HE_inval m1 m1' : parse_of S2 = OInval m1 ->
      parse false false (SC.hbuf c) (SC.h_pos c) (SC.h_m c) = OInval m1' -> SC.obsI m1 = SC.obsI m1' ->
      hend S2 c
  | HE_line k m1 : parse_of S2 = ODone k m1 -> hend S2 c.

(** The name and value of the line the call on [S2] stored. *)
Definition line_fs (S2 : rs) : list (list Z * list Z) :=
  match parse_of S2 with
  | ODone _ m1 => [(bytes (sublist (optz (hns m1)) (optz (hne m1)) (b_bs (s_buf S2))),
                    bytes (sublist (optz (hvs m1)) (optz (hve m1)) (b_bs (s_buf S2))))]
  | _ => []
  end.

Lemma rel_done S c k m1 : HRel S c -> c_au (s_cf S) = 0 -> parse_of S = ODone k m1 ->
  exists m1', parse false false (SC.hbuf c) (SC.h_pos c) (SC.h_m c) = ODone k m1' /\
    SC.obsD m1' = SC.obsD m1 /\ SC.h_pos c <= k < SC.blen (SC.hbuf c) /\ SC.FieldsIn (SC.h_p0 c) k m1'.
Proof.
  intros R Hau Dn. pose proof (hrel_parse _ _ R Hau) as E. rewrite Dn in E. cbn [SC.oobs] in E.
  symmetry in E. destruct (SC.oobs_done _ _ _ E) as (m1' & E1 & E2).
  exists m1'. split; [exact E1|]. split; [exact E2|].
  pose proof (hr_p _ _ R). pose proof (SC.run_trk (SC.hbuf c) (skipn (Z.to_nat (SC.h_pos c)) (SC.hbuf c))
               (SC.h_p0 c) (SC.h_pos c) (SC.h_m c) ltac:(lia) (hr_trk _ _ R)) as T.
  unfold parse in E1. rewrite E1 in T. destruct T as (T1 & T2). split; [|exact T2].
  rewrite length_skipn in T1. unfold SC.blen. lia.
Qed.

(** The state after a done line: the buffer from [k + 1] on unchanged,
    [b->pos = k + 1], [r->state] at sw_start. *)
Lemma rel_line S c k m1' S' : HRel S c -> SC.h_pos c <= k < SC.blen (SC.hbuf c) ->
  skipn (Z.to_nat (k + 1)) (bytes (b_bs (s_buf S'))) = skipn (Z.to_nat (k + 1)) (bytes (b_bs (s_buf S))) ->
  Zlength (b_bs (s_buf S')) = Zlength (b_bs (s_buf S)) -> b_pos (s_buf S') = k + 1 ->
  Zlength (b_tl (s_buf S')) = b_cap (s_buf S') - b_last (s_buf S') -> st (s_m S') = SStart ->
  HRel S' (SC.HC (SC.h_w c) (SC.h_d c) (k + 1) (k + 1) C.fresh (Datatypes.S (SC.h_n c))
                 (SC.h_fs c ++ SC.field (SC.hbuf c) m1')).
Proof.
  intros [Hd Hl Hb Hp Ht Hpp Ho Htk Hln] K E1 E2 E3 E4 Q.
  assert (Hb1 : SC.hbuf (SC.HC (SC.h_w c) (SC.h_d c) (k + 1) (k + 1) C.fresh (Datatypes.S (SC.h_n c))
                  (SC.h_fs c ++ SC.field (SC.hbuf c) m1')) = SC.hbuf c) by reflexivity.
  constructor; cbn [SC.h_w SC.h_d SC.h_p0 SC.h_pos SC.h_m]; rewrite ?Hb1.
  - exact Hd.
  - rewrite E2. exact Hl.
  - rewrite E1. apply (skipn_mono (SC.h_p0 c)); [lia|exact Hb].
  - exact E3.
  - exact E4.
  - lia.
  - rewrite (SC.obs_start _ Q). reflexivity.
  - apply SC.trk_start. reflexivity.
  - left. split; reflexivity.
Qed.

Lemma field_line S c k m1 m1' : HRel S c -> parse_of S = ODone k m1 -> SC.obsD m1' = SC.obsD m1 ->
  SC.FieldsIn (SC.h_p0 c) k m1' -> inv m1 = Some 0 -> SC.field (SC.hbuf c) m1' = line_fs S.
Proof.
  intros R Dn Eo (a & e & v & t & z & Fa & Fe & Fv & Ft & Fz & Ba & Be & Bv & Bt) Hi.
  destruct (obsD_eq _ _ Eo) as (Ei & Ea & Ee & Ev & Et).
  unfold line_fs. rewrite Dn. unfold SC.field. rewrite Fa, Fe, Fv, Ft, Fz.
  rewrite <- Ea, <- Ee, <- Ev, <- Et. rewrite Fa, Fe, Fv, Ft. cbn [optz].
  assert (z = 0) by congruence. subst z. cbn [Z.eqb].
  pose proof (hr_p _ _ R). pose proof (hr_bytes _ _ R) as Hb.
  rewrite !bytes_sublist by lia. unfold C.slice.
  rewrite (skipn_mono (SC.h_p0 c) a _ _ ltac:(lia) Hb), (skipn_mono (SC.h_p0 c) v _ _ ltac:(lia) Hb).
  reflexivity.
Qed.

Lemma field_skip c m1 m1' lo k : SC.obsD m1' = SC.obsD m1 -> (exists z, inv m1 = Some z /\ z <> 0) ->
  SC.FieldsIn lo k m1' -> SC.field (SC.hbuf c) m1' = [].
Proof.
  intros Eo (z & Hz & Nz) (a & e & v & t & z' & Fa & Fe & Fv & Ft & Fz & _).
  destruct (obsD_eq _ _ Eo) as (Ei & _). unfold SC.field. rewrite Fa, Fe, Fv, Ft, Fz.
  assert (z' = z) by congruence. subst z'. destruct (Z.eqb_spec z 0); [contradiction|reflexivity].
Qed.

Lemma skip_inv S m1 : c_ig (s_cf S) <> 0 ->
  (skip S m1 = true -> exists z, inv m1 = Some z /\ z <> 0) /\
  (skip S m1 = false -> forall z, inv m1 = Some z -> z = 0).
Proof.
  intros Ig. unfold skip. destruct (inv m1) as [z|]; [|split; [discriminate|intros _ z' E; discriminate E]].
  assert (Hg : negb (c_ig (s_cf S) =? 0) = true) by (destruct (Z.eqb_spec (c_ig (s_cf S)) 0); [contradiction|reflexivity]).
  rewrite Hg, andb_true_r. split.
  - intros H. exists z. split; [reflexivity|]. destruct (Z.eqb_spec z 0); [discriminate|assumption].
  - intros H z' E. injection E as <-. destruct (Z.eqb_spec z 0); [assumption|discriminate].
Qed.

Lemma rel_pb G S e el r c : HRel S c -> cfp (s_cf S) -> pb G S e el r ->
  exists c', SC.HStar c c' /\
    SC.h_fs c' = SC.h_fs c ++ (match el with Some _ => line_fs S | None => [] end) /\
    match r with
    | RNext _ S' | RAlive S' => HRel S' c'
    | RGone => hend S c'
    end.
Proof.
  intros R [Hau Hig] P. pose proof (skip_inv S) as Sk.
  destruct P as [S0 k m1 Dn Hs|S0 k m1 Dn Hs Hc|S0 k m1 Dn Hs Hc|S0 k m1 p Dn Hs Hc Hp
                 |S0 k m1 p q lv E hev r Dn Hs Hc Hp Hq HE Hev Hh|S0 k m1 rc Dn|S0 m1 Dn|S0 m1 a d Dn Ha Hd].
  - (* skipped line *)
    destruct (rel_done _ _ _ _ R Hau Dn) as (m1' & E1 & E2 & K & Fi).
    eexists. split; [apply SC.hstar_one; apply (SC.HLine c k m1' E1 (SC.FieldsIn_Fields _ _ _ Fi))|].
    split.
    + cbn [SC.h_fs]. rewrite (field_skip c m1 m1' _ _ E2 (proj1 (Sk m1 Hig) Hs) Fi). rewrite !app_nil_r. reflexivity.
    + apply (rel_line S0 c k m1'); [exact R|exact K|reflexivity|reflexivity|reflexivity|exact (hr_tl _ _ R)|reflexivity].
  - exists c. split; [constructor|]. split; [rewrite app_nil_r; reflexivity|]. exact (HE_line _ _ _ _ Dn).
  - exists c. split; [constructor|]. split; [rewrite app_nil_r; reflexivity|]. exact (HE_line _ _ _ _ Dn).
  - exists c. split; [constructor|]. split; [rewrite app_nil_r; reflexivity|]. exact (HE_line _ _ _ _ Dn).
  - (* stored line *)
    destruct (rel_done _ _ _ _ R Hau Dn) as (m1' & E1 & E2 & K & Fi).
    assert (Hfl : SC.field (SC.hbuf c) m1' = line_fs S0).
    { apply (field_line S0 c k m1 m1' R Dn E2 Fi).
      destruct Fi as (a0 & e0 & v0 & t0 & z0 & _ & _ & _ & _ & Fz & _).
      destruct (obsD_eq _ _ E2) as (Ei & _). rewrite <- Ei, Fz. f_equal.
      apply (proj2 (Sk m1 Hig) Hs). congruence. }
    set (c' := SC.HC (SC.h_w c) (SC.h_d c) (k + 1) (k + 1) C.fresh (Datatypes.S (SC.h_n c))
                     (SC.h_fs c ++ SC.field (SC.hbuf c) m1')).
    assert (Rs : HRel (stored_state (done_state S0 k m1) m1 lv E) c').
    { destruct Fi as (a0 & e0 & v0 & t0 & z0 & Fa & Fe & Fv & Ft & Fz & Ba & Be & Bv & Bt).
      destruct (obsD_eq _ _ E2) as (_ & _ & Ee & _ & Et).
      apply (rel_line S0 c k m1'); try assumption; cbn; try reflexivity.
      - unfold nul_bufs. cbn. rewrite <- Ee, <- Et, Fe, Ft. cbn [optz].
        rewrite skipn_upd by lia. rewrite skipn_upd by lia. reflexivity.
      - unfold nul_bufs. cbn. rewrite !Zlength_upd. reflexivity.
      - unfold nul_bufs. cbn. rewrite !Zlength_upd. exact (hr_tl _ _ R). }
    exists c'. split; [apply SC.hstar_one; apply (SC.HLine c k m1' E1 (SC.FieldsIn_Fields _ _ _ Fi))|].
    split; [cbn [SC.h_fs c']; rewrite Hfl; reflexivity|].
    destruct (find_val G (e_hash E) (e_lkb E)); try (subst r; exact Rs).
    destruct Hh as (off & f & _ & [->|(S' & Hst & ->)]); [exact (HE_line _ _ _ _ Dn)|].
    destruct Hst as (els0' & nx & H' & C' & -> & _).
    apply (hrel_same _ _ _ Rs); [reflexivity|reflexivity|exact (hr_tl _ _ Rs)|reflexivity].
  - (* end of the header section *)
    pose proof (hrel_parse _ _ R Hau) as Ex. rewrite Dn in Ex. cbn [SC.oobs] in Ex. symmetry in Ex.
    destruct (SC.oobs_hdone _ _ _ Ex) as (m1' & E1 & E2).
    exists c. split; [constructor|]. split; [rewrite app_nil_r; reflexivity|].
    exact (HE_hdone _ _ _ _ _ Dn E1 (eq_sym E2) R).
  - (* NGX_AGAIN *)
    pose proof (hrel_parse _ _ R Hau) as Ex. rewrite Dn in Ex. cbn [SC.oobs] in Ex. symmetry in Ex.
    destruct (SC.oobs_again _ _ Ex) as (m1' & E1 & E2).
    exists (SC.HC (SC.h_w c) (SC.h_d c) (SC.h_p0 c) (SC.blen (SC.hbuf c)) m1' (SC.h_n c) (SC.h_fs c)).
    split; [apply SC.hstar_one; apply (SC.HAgain c m1' E1)|]. split; [rewrite app_nil_r; reflexivity|].
    pose proof R as [Hd Hl Hb Hp Ht Hpp Ho Htk Hln].
    assert (Ho0 : SC.obs m1 = SC.obs m1) by reflexivity.
    assert (Ls : Z.of_nat (length (skipn (Z.to_nat (SC.h_pos c)) (SC.hbuf c))) = SC.blen (SC.hbuf c) - SC.h_pos c)
      by (rewrite length_skipn; unfold SC.blen in *; lia).
    assert (Hb2 : SC.hbuf (SC.HC (SC.h_w c) (SC.h_d c) (SC.h_p0 c) (SC.blen (SC.hbuf c)) m1' (SC.h_n c) (SC.h_fs c))
                  = SC.hbuf c) by reflexivity.
    constructor; cbn [SC.h_w SC.h_d SC.h_p0 SC.h_pos SC.h_m]; rewrite ?Hb2.
    + exact Hd.
    + exact Hl.
    + exact Hb.
    + exact Hl.
    + exact Ht.
    + lia.
    + rewrite E2. exact Ho0.
    + pose proof (SC.run_trk (SC.hbuf c) (skipn (Z.to_nat (SC.h_pos c)) (SC.hbuf c)) (SC.h_p0 c) (SC.h_pos c)
                    (SC.h_m c) ltac:(lia) Htk) as T.
      unfold parse in E1. rewrite E1 in T. replace (SC.blen (SC.hbuf c)) with (SC.h_pos c + Z.of_nat (length (skipn (Z.to_nat (SC.h_pos c)) (SC.hbuf c)))) by lia.
      exact T.
    + unfold parse in E1. destruct Hln as [(Q & Pe)|(N & Hn)].
      * destruct (SC.run_start _ _ _ _ _ Q E1) as [(El & ->)|(N1 & H1)].
        -- left. split; [exact Q|]. rewrite El in Ls. cbn in Ls. lia.
        -- right. split; [exact N1|]. rewrite H1, Pe. reflexivity.
      * destruct (SC.run_ns _ _ _ _ _ N E1) as (N1 & H1). right. split; [exact N1|]. congruence.
  - (* invalid line *)
    pose proof (hrel_parse _ _ R Hau) as Ex. rewrite Dn in Ex. cbn [SC.oobs] in Ex. symmetry in Ex.
    destruct (SC.oobs_inval _ _ Ex) as (m1' & E1 & E2).
    exists c. split; [constructor|]. split; [rewrite app_nil_r; reflexivity|].
    exact (HE_inval _ _ _ _ Dn E1 (eq_sym E2)).
Qed.

(** ** Iterations and calls *)

Definition it_fs (it : itr) : list (list Z * list Z) :=
  match i_mid it, i_el it with Some S2, Some _ => line_fs S2 | _, _ => [] end.

Definition fs_of (its : list itr) : list (list Z * list Z) := concat (map it_fs its).

(** How an iteration that ended the request ended it: in phase A
    (the large buffer could not be had, or the read failed), or as
    [hend] says. *)
Definition Ends (it : itr) (c : SC.hcfg) : Prop :=
  match i_mid it with None => True | Some S2 => hend S2 c end.

Lemma rel_iter G it c : HRel (i_S it) c -> cfp (s_cf (i_S it)) -> iter_ok G it ->
  exists c', SC.HStar c c' /\ SC.h_fs c' = SC.h_fs c ++ it_fs it /\
    match i_r it with
    | RNext _ S' | RAlive S' => HRel S' c'
    | RGone => Ends it c'
    end.
Proof.
  intros R Cf Ok. unfold iter_ok, it_fs, Ends in *. destruct (i_mid it) as [S2|].
  - destruct Ok as (A & B).
    assert (C2 : exists c2, SC.HStar c c2 /\ SC.h_fs c2 = SC.h_fs c /\ HRel S2 c2 /\ s_cf S2 = s_cf (i_S it)).
    { destruct (i_a it).
      - exact (rel_pa _ _ _ _ _ R A).
      - destruct A as (_ & ->). exists c. split; [constructor|]. auto. }
    destruct C2 as (c2 & St2 & F2 & R2 & Cf2).
    assert (Cf' : cfp (s_cf S2)) by (rewrite Cf2; exact Cf).
    destruct (rel_pb _ _ _ _ _ _ R2 Cf' B) as (c' & St' & F' & H').
    exists c'. split; [exact (SC.hstar_trans _ _ _ St2 St')|]. split; [rewrite F', F2; destruct (i_el it); reflexivity|].
    exact H'.
  - destruct Ok as (_ & A & _ & Hel). try rewrite Hel. pose proof (rel_pa _ _ _ _ _ R A) as H.
    destruct (i_r it) as [a' S'|S'|].
    + exfalso. exact (pa_next _ _ _ _ _ A).
    + destruct H as (c2 & St2 & F2 & R2 & _). exists c2. split; [exact St2|]. split; [rewrite F2, app_nil_r; reflexivity|exact R2].
    + exists c. split; [constructor|]. split; [rewrite app_nil_r; reflexivity|exact I].
Qed.

(** One call: its iterations are a run of the caller from any state the
    call's start is represented by. *)
Theorem chain_proj G : forall its S a fin c, chain G S a its fin -> HRel S c ->
  (forall it, In it its -> cfp (s_cf (i_S it))) ->
  exists c', SC.HStar c c' /\ SC.h_fs c' = SC.h_fs c ++ fs_of its /\
    match fin with
    | RNext _ S' | RAlive S' => HRel S' c'
    | RGone => exists it, In it its /\ i_r it = RGone /\ Ends it c'
    end.
Proof.
  induction its as [|it its IH]; intros S a fin c Ch R Cf; cbn [chain fs_of] in *.
  - subst fin. exists c. split; [constructor|]. split; [rewrite app_nil_r; reflexivity|exact R].
  - destruct Ch as (E1 & E2 & Ok & Rest). subst S.
    destruct (rel_iter G it c R (Cf it (or_introl eq_refl)) Ok) as (c1 & St1 & F1 & H1).
    destruct (i_r it) as [a' S'|S'|] eqn:Er.
    + destruct (IH S' a' fin c1 Rest H1 (fun it' I => Cf it' (or_intror I))) as (c' & St' & F' & H').
      exists c'. split; [exact (SC.hstar_trans _ _ _ St1 St')|]. split.
      * unfold fs_of in *. cbn [map concat]. rewrite F', F1, app_assoc. reflexivity.
      * destruct fin; try exact H'. destruct H' as (it' & I' & R' & E'). exists it'. split; [right; exact I'|]. auto.
    + destruct Rest as (-> & ->). exists c1. split; [exact St1|]. split; [unfold fs_of; cbn; rewrite app_nil_r; exact F1|exact H1].
    + destruct Rest as (-> & ->). exists c1. split; [exact St1|]. split; [unfold fs_of; cbn; rewrite app_nil_r; exact F1|].
      exists it. split; [left; reflexivity|]. split; [exact Er|exact H1].
Qed.

(** Calls of the handler, each from the state the last one left the
    request alive in, the last one ending the loop. *)
Inductive Calls (G : gl) : rs -> list (list itr) -> result -> Prop :=
  | calls_one S its fin : chain G S true its fin -> (forall a S', fin <> RNext a S') -> Calls G S [its] fin
  | calls_more S its Sx rest fin : chain G S true its (RAlive Sx) -> Calls G Sx rest fin ->
      Calls G S (its :: rest) fin.

Theorem calls_proj G S calls fin c : Calls G S calls fin -> HRel S c ->
  (forall it, In it (concat calls) -> cfp (s_cf (i_S it))) ->
  exists c', SC.HStar c c' /\ SC.h_fs c' = SC.h_fs c ++ fs_of (concat calls) /\
    match fin with
    | RNext _ S' | RAlive S' => HRel S' c'
    | RGone => exists it, In it (concat calls) /\ i_r it = RGone /\ Ends it c'
    end.
Proof.
  intros Hc. revert c. induction Hc as [S its fin Ch _|S its Sx rest fin Ch _ IH]; intros c R Cf.
  - cbn [concat] in *. rewrite app_nil_r in *. exact (chain_proj G its S true fin c Ch R Cf).
  - cbn [concat] in *.
    destruct (chain_proj G its S true (RAlive Sx) c Ch R (fun it I => Cf it (in_or_app _ _ _ (or_introl I))))
      as (c1 & St1 & F1 & R1).
    destruct (IH c1 R1 (fun it I => Cf it (in_or_app _ _ _ (or_intror I)))) as (c' & St' & F' & H').
    exists c'. split; [exact (SC.hstar_trans _ _ _ St1 St')|]. split.
    + rewrite F', F1, <- app_assoc. unfold fs_of. rewrite map_app, concat_app. reflexivity.
    + destruct fin; try exact H'. destruct H' as (it & I & Ri & E). exists it. split; [apply in_or_app; right; exact I|]. auto.
Qed.

(** ** From the first call *)

(** The header section, from the first call (at sw_start, the section
    starting at [b->pos]) to the call that ended the request: one run of
    the caller from [HC w 0 o o C.fresh 0 []] (the start fv-http's
    [CallerHeader.header_caller] takes), the lines nginx stored are the
    caller's names and values, and the run ended at the end of the header
    section (the caller's call returns it at the same LF), at an invalid
    line, at a line nginx stopped at, or in phase A. *)
Definition headers_outcome (S0 : rs) (calls : list (list itr)) : Prop :=
  exists c it, SC.HStar (SC.HC (bytes (b_bs (s_buf S0))) 0 (b_pos (s_buf S0)) (b_pos (s_buf S0)) C.fresh 0 []) c /\
    SC.h_fs c = fs_of (concat calls) /\ In it (concat calls) /\ i_r it = RGone /\
    match i_mid it with
    | None => True
    | Some S2 =>
        (exists k m1 m1', parse_of S2 = OHDone k m1 /\
           parse false false (SC.hbuf c) (SC.h_pos c) (SC.h_m c) = OHDone k m1' /\ SC.obsH m1 = SC.obsH m1' /\
           HRel S2 c) \/
        (exists m1 m1', parse_of S2 = OInval m1 /\
           parse false false (SC.hbuf c) (SC.h_pos c) (SC.h_m c) = OInval m1' /\ SC.obsI m1 = SC.obsI m1') \/
        (exists k m1, parse_of S2 = ODone k m1)
    end.

Theorem run_headers_caller G S0 calls :
  Calls G S0 calls RGone -> st (s_m S0) = SStart -> 0 <= b_pos (s_buf S0) <= b_last (s_buf S0) ->
  Zlength (b_tl (s_buf S0)) = b_cap (s_buf S0) - b_last (s_buf S0) ->
  (forall it, In it (concat calls) -> cfp (s_cf (i_S it))) ->
  headers_outcome S0 calls.
Proof.
  intros Hc Q P T Cf.
  destruct (calls_proj G S0 calls RGone _ Hc (hrel_init S0 Q P T) Cf) as (c & St & F & it & Hi & Ri & E).
  unfold headers_outcome. exists c, it. split; [exact St|]. split; [exact F|]. split; [exact Hi|]. split; [exact Ri|].
  unfold Ends in E. destruct (i_mid it) as [S2|]; [|exact I].
  destruct E as [k m1 m1' D1 D2 D3 D4|m1 m1' D1 D2 D3|k m1 D1].
  - left. exists k, m1, m1'. auto.
  - right; left. exists m1, m1'. auto.
  - right; right. exists k, m1. exact D1.
Qed.

(** The first call's precondition ([sinv]) gives the buffer facts. *)
Corollary run_headers_sinv G S0 calls :
  Calls G S0 calls RGone -> PrhDefs.sinv S0 -> st (s_m S0) = SStart ->
  (forall it, In it (concat calls) -> cfp (s_cf (i_S it))) ->
  headers_outcome S0 calls.
Proof.
  intros Hc (_ & _ & P & _ & _ & T & _) Q Cf. exact (run_headers_caller G S0 calls Hc Q P T Cf).
Qed.
