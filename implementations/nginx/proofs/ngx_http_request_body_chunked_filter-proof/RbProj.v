(** * CPJ08: the body filters' contracts as runs of the pure body callers

    [ngx_http_request_body_chunked_filter]'s contract
    ([RbSpecChunked.kpost]) gives, for the buffer of one call, the walk
    [kfinal cmbs (kstart s pos q sz len cln orc)] of [RbModelChunked].
    [kloop_proj] shows that walk is a finite run of [SpecBodyCaller.KStep]
    on the buffer: every parser call that returns NGX_OK is [KData], the
    chunk data taken (in a new buffer, or moved down behind the previous
    data by [memmove] when the chunk is small) is [KTake], NGX_AGAIN is
    [KAgain], and the data in the output buffers the filter passes on,
    read in the array as it is at the end, is the data [KStep] took.

    [ngx_http_request_body_length_filter]'s contract
    ([RbSpecLength.lplan]) gives, per input link, the bytes passed on and
    the new [rb->rest]; [lplan_proj] shows each is one [LTake] (or no
    step for an empty link).

    The representation is read off the models: the buffer's bytes from
    [b->pos] on are the stream's there, [b->pos] is [k_p], the parser
    state is [k_q], [k_sz]. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecChunked VerifLib RbModel RbModelChunked.
From NginxFV Require SpecBodyCaller.
Module SB := NginxFV.SpecBodyCaller.
Local Open Scope Z_scope.

(** ** Lists *)

Lemma bytes_sublist a e l : 0 <= a ->
  bytes (sublist a e l) = firstn (Z.to_nat (e - a)) (skipn (Z.to_nat a) (bytes l)).
Proof.
  intros Ha. unfold sublist, bytes. rewrite skipn_firstn_comm, skipn_map, firstn_map.
  f_equal. f_equal. lia.
Qed.

Lemma skipn_mono p q (l l' : list Z) : 0 <= p <= q ->
  skipn (Z.to_nat p) l = skipn (Z.to_nat p) l' -> skipn (Z.to_nat q) l = skipn (Z.to_nat q) l'.
Proof.
  intros H E. replace (Z.to_nat q) with (Z.to_nat p + Z.to_nat (q - p))%nat by lia.
  rewrite <- !skipn_skipn. rewrite E. reflexivity.
Qed.

Lemma seg_bytes s c k t : 0 <= k -> skipn (Z.to_nat k) (bytes s) = skipn (Z.to_nat k) c ->
  SB.seg c k (k + t) = bytes (sublist k (k + t) s).
Proof.
  intros Hk E. unfold SB.seg. rewrite bytes_sublist by lia. rewrite E. reflexivity.
Qed.

(** The bytes of the data buffers [outs] in the array [s]. *)
Definition flat (s : list byte) (outs : list (Z * Z)) : list Z :=
  concat (map (fun o => bytes (sublist (fst o) (snd o) s)) outs).

Lemma flat_app s o1 o2 : flat s (o1 ++ o2) = flat s o1 ++ flat s o2.
Proof. unfold flat. rewrite map_app, concat_app. reflexivity. Qed.

Lemma flat_one s a b : flat s [(a, b)] = bytes (sublist a b s).
Proof. unfold flat. cbn. rewrite app_nil_r. reflexivity. Qed.

Lemma move_low (s : list byte) bl j n x y : 0 <= x <= y -> y <= bl -> 0 <= n -> bl <= j -> j + n <= Zlength s ->
  sublist x y (move s bl j n) = sublist x y s.
Proof. intros. unfold move. list_solve. Qed.

Lemma move_last (s : list byte) bl j n a : 0 <= a <= bl -> 0 <= n -> bl <= j -> j + n <= Zlength s ->
  sublist a (bl + n) (move s bl j n) = sublist a bl s ++ sublist j (j + n) s.
Proof. intros. unfold move. list_solve. Qed.

Lemma skipn_bytes_sub p l : 0 <= p <= Zlength l -> skipn (Z.to_nat p) (bytes l) = bytes (sublist p (Zlength l) l).
Proof.
  intros H. rewrite bytes_sublist by lia. symmetry. apply firstn_all2.
  rewrite length_skipn. unfold bytes. rewrite length_map. rewrite Zlength_correct in *. lia.
Qed.

Lemma move_high (s : list byte) bl j n p : 0 <= bl <= j -> 0 <= n -> j + n <= Zlength s -> bl + n <= p ->
  skipn (Z.to_nat p) (bytes (move s bl j n)) = skipn (Z.to_nat p) (bytes s).
Proof.
  intros. assert (Lm : Zlength (move s bl j n) = Zlength s) by (apply Zlength_move; lia).
  destruct (Z_le_gt_dec p (Zlength s)).
  - rewrite !skipn_bytes_sub by lia. rewrite Lm. f_equal. unfold move. list_solve.
  - rewrite !skipn_all2; [reflexivity| |]; unfold bytes; rewrite length_map, <- ZtoNat_Zlength; rewrite ?Lm; lia.
Qed.

(** ** The chunked filter's walk over one buffer *)

(** The data buffers: none before the first, else all end by [k_b] and
    the last ends there. *)
Definition OI (st : ck) : Prop :=
  match k_b st with
  | None => k_outs st = []
  | Some bl => 0 <= bl <= k_pos st /\
      Forall (fun o => 0 <= fst o <= snd o /\ snd o <= bl) (k_outs st) /\
      exists init a, k_outs st = init ++ [(a, bl)]
  end.

(** The representation: [b->pos], the parser state, the buffer's bytes
    from [b->pos] on; the data taken is [out0] and then the output
    buffers' bytes. *)
Definition KRel (out0 : list Z) (st : ck) (c : SB.kcfg) : Prop :=
  SB.k_p c = k_pos st /\ SB.k_q c = k_q st /\ SB.k_sz c = k_sz st /\
  SB.blen (SB.kbuf c) = Zlength (k_s st) /\
  skipn (Z.to_nat (k_pos st)) (bytes (k_s st)) = skipn (Z.to_nat (k_pos st)) (SB.kbuf c) /\
  SB.k_out c = out0 ++ flat (k_s st) (k_outs st) /\ OI st.

Lemma pc_kcall out0 st c : KRel out0 st c ->
  pc (k_s st) (k_pos st) (k_q st) (k_sz st) = finish (SB.kcall c).
Proof.
  intros (E1 & E2 & E3 & _ & E5 & _). unfold pc, chunked, SB.kcall. rewrite E1, E2, E3, E5. reflexivity.
Qed.

Definition kst' (o : kout) : ck :=
  match o with
  | KDone st | KAgain st | K413 st | K400 st | K500 st => st
  | KFuel => mkck [] 0 CStart 0 Vundef 0 None [] [] [] false
  end.

(** How the walk ended, for the caller. *)
Definition KOut (out0 : list Z) (o : kout) (c : SB.kcfg) : Prop :=
  SB.k_out c = out0 ++ flat (k_s (kst' o)) (k_outs (kst' o)) /\
  match o with
  | KAgain st => KRel out0 st c /\ SB.k_p c = SB.blen (SB.kbuf c)
  | KDone st => exists kb sz1, SB.kcall c = ODone kb sz1 /\ k_pos st = kb + 1
  | _ => True
  end.

Lemma set_last_snoc (init : list (Z * Z)) a b l : set_last (init ++ [(a, b)]) l = init ++ [(a, l)].
Proof. unfold set_last. rewrite rev_app_distr. cbn. rewrite rev_involutive. reflexivity. Qed.

Lemma flat_low s s' outs bl : Forall (fun o => 0 <= fst o <= snd o /\ snd o <= bl) outs ->
  (forall x y, 0 <= x <= y -> y <= bl -> sublist x y s' = sublist x y s) -> flat s' outs = flat s outs.
Proof.
  intros F H. unfold flat. f_equal. apply map_ext_in. intros [x y] I. rewrite Forall_forall in F.
  destruct (F _ I) as [? ?]. cbn in *. rewrite H by lia. reflexivity.
Qed.

Section Walk.
Variable cmbs : Z.
Variable out0 : list Z.

(** The parser returned NGX_OK: [KData]. *)
Lemma krel_data st c r : KRel out0 st c -> r = pc (k_s st) (k_pos st) (k_q st) (k_sz st) ->
  r_rc r = NGX_OK -> kok st ->
  exists c1, SB.KStar c c1 /\ KRel out0 (k_parsed st r) c1 /\ k_pos st <= k_pos (k_parsed st r) < Zlength (k_s st) /\
    k_q (k_parsed st r) = CData /\ 0 < k_sz (k_parsed st r).
Proof.
  intros R Er Ok [Hp Hw]. subst r.
  pose proof (pc_facts (k_s st) (k_pos st) (k_q st) (k_sz st) Hp Hw) as (F1 & F2 & _ & FOK & _).
  destruct (FOK Ok) as (O1 & O2 & _ & O4 & _).
  pose proof (pc_kcall _ _ _ R) as Pk. rewrite Pk in Ok.
  destruct (SB.finish_ok _ Ok) as (k & q1 & sz1 & Ek & Pp & Ps & Sz). rewrite <- Pk in Pp, Ps, Sz.
  assert (Eq1 : q1 = CData) by (unfold ost in O2; rewrite Ps, cst_of_code in O2; exact O2).
  assert (Ep : opos (pc (k_s st) (k_pos st) (k_q st) (k_sz st)) (k_pos st) = k) by (unfold opos; rewrite Pp; reflexivity).
  subst q1.
  exists (SB.KC (SB.k_w c) (SB.k_d c) k CData sz1 (SB.k_out c)).
  split; [apply SB.kstar_one; apply SB.KData; exact Ek|].
  destruct R as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
  unfold k_parsed; cbn [k_s k_pos k_q k_sz k_len k_cln k_b k_outs k_or k_ev k_done].
  rewrite Ep, O2, Sz. rewrite Ep in O1, F1. rewrite Sz in O4.
  split; [|split; [lia|split; [reflexivity|exact O4]]].
  unfold KRel; cbn [SB.k_p SB.k_q SB.k_sz SB.k_out SB.kbuf SB.k_w SB.k_d k_s k_pos k_q k_sz k_outs k_b].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact E4|]. split; [apply (skipn_mono (k_pos st)); [lia|exact E5]|]. split; [exact E6|].
  unfold OI in *. cbn [k_b k_outs k_pos]. destruct (k_b st); [|exact E7].
  destruct E7 as (B1 & B2 & B3). split; [lia|]. split; assumption.
Qed.

(** A new output buffer over what the buffer holds of the chunk: [KTake]. *)
Lemma krel_take st c o' : KRel out0 st c -> k_pos st < Zlength (k_s st) -> k_q st = CData -> 0 < k_sz st ->
  0 <= k_pos st ->
  exists c1, SB.KStep c c1 /\ KRel out0 (k_take st o') c1.
Proof.
  intros R Lt Q Sz P0. pose proof R as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
  set (t := if Zlength (k_s st) - k_pos st >? k_sz st then k_sz st else Zlength (k_s st) - k_pos st).
  assert (Ht : 0 < t <= k_sz st /\ k_pos st + t <= Zlength (k_s st))
    by (unfold t; destruct (Z.gtb_spec (Zlength (k_s st) - k_pos st) (k_sz st)); lia).
  exists (SB.KC (SB.k_w c) (SB.k_d c) (SB.k_p c + t) CData (SB.k_sz c - t)
                (SB.k_out c ++ SB.seg (SB.kbuf c) (SB.k_p c) (SB.k_p c + t))).
  split; [apply SB.KTake; [congruence|lia|lia]|].
  assert (Et : k_take st o' = mkck (k_s st) (k_pos st + t) CData (k_sz st - t) (k_len st) (k_cln st + t)
                 (Some (k_pos st + t)) (k_outs st ++ [(k_pos st, k_pos st + t)]) o' (k_ev st ++ [true]) (k_done st))
    by reflexivity.
  rewrite Et. clearbody t. unfold KRel; cbn [SB.k_p SB.k_q SB.k_sz SB.k_out SB.kbuf SB.k_w SB.k_d k_s k_pos k_q k_sz k_outs k_b].
  rewrite E1, E3. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact E4|].
  split; [apply (skipn_mono (k_pos st)); [lia|exact E5]|].
  split.
  - rewrite E6, flat_app, flat_one, <- app_assoc. f_equal. f_equal. apply seg_bytes; [lia|]. exact E5.
  - unfold OI in E7 |- *. cbn [k_b k_outs k_pos]. split; [lia|]. split.
    + apply Forall_app. split; [|constructor; [cbn; lia|constructor]].
      destruct (k_b st) as [bl|].
      * destruct E7 as (B1 & B2 & _). eapply Forall_impl; [|exact B2]. intros [x y]; cbn. lia.
      * rewrite E7. constructor.
    + exists (k_outs st), (k_pos st). reflexivity.
Qed.

(** A small chunk moved down behind the previous data: [KTake] too. *)
Lemma krel_inplace st c bl : KRel out0 st c -> k_b st = Some bl -> k_q st = CData -> 0 < k_sz st ->
  k_sz st <= Zlength (k_s st) - k_pos st ->
  exists c1, SB.KStep c c1 /\ KRel out0 (k_inplace st bl) c1.
Proof.
  intros R Eb Q Sz Av. pose proof R as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
  unfold OI in E7. rewrite Eb in E7. destruct E7 as (B1 & B2 & init & a & Eo).
  assert (Ha : 0 <= a <= bl).
  { rewrite Forall_forall in B2. specialize (B2 (a, bl)). rewrite Eo in B2. cbn in B2.
    destruct B2 as [? ?]; [apply in_or_app; right; left; reflexivity|]. lia. }
  exists (SB.KC (SB.k_w c) (SB.k_d c) (SB.k_p c + k_sz st) CData (SB.k_sz c - k_sz st)
                (SB.k_out c ++ SB.seg (SB.kbuf c) (SB.k_p c) (SB.k_p c + k_sz st))).
  split; [apply SB.KTake; [congruence|lia|lia]|].
  unfold k_inplace. unfold KRel; cbn [SB.k_p SB.k_q SB.k_sz SB.k_out SB.kbuf SB.k_w SB.k_d k_s k_pos k_q k_sz k_outs k_b].
  rewrite E1, E3. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
  split; [rewrite Zlength_move by lia; exact E4|].
  split; [rewrite move_high by lia; apply (skipn_mono (k_pos st)); [lia|exact E5]|].
  split.
  - rewrite E6, Eo, set_last_snoc, !flat_app, !flat_one, <- !app_assoc. f_equal.
    rewrite (flat_low (k_s st) (move (k_s st) bl (k_pos st) (k_sz st)) init bl).
    + f_equal. rewrite move_last by lia. unfold bytes. rewrite map_app. fold (bytes (sublist a bl (k_s st))). f_equal.
      fold (bytes (sublist (k_pos st) (k_pos st + k_sz st) (k_s st))). apply seg_bytes; [lia|exact E5].
    + rewrite Eo in B2. apply Forall_app in B2. exact (proj1 B2).
    + intros x y H1 H2. apply move_low; lia.
  - unfold OI. cbn [k_b k_outs k_pos]. split; [lia|]. split.
    + rewrite Eo, set_last_snoc. rewrite Eo in B2. apply Forall_app in B2 as [B2 _].
      apply Forall_app. split; [eapply Forall_impl; [|exact B2]; intros [x y]; cbn; lia|].
      constructor; [cbn; lia|constructor].
    + exists init, a. rewrite Eo. apply set_last_snoc.
Qed.

Theorem kloop_proj : forall n st c, kok st -> kbok st -> KRel out0 st c -> kloop n cmbs st <> KFuel ->
  exists c', SB.KStar c c' /\ KOut out0 (kloop n cmbs st) c'.
Proof.
  induction n as [|n IH]; intros st c Hk Hb R Nf; [contradiction Nf; reflexivity|].
  cbn [kloop] in *. destruct (kstep cmbs st) as [o|st'] eqn:E.
  2:{ pose proof (kstep_progress cmbs st st' Hk Hb E) as (Hk' & _ & _).
      pose proof (kstep_kbok cmbs st st' Hk Hb E) as Hb'.
      (* the step to st' is KData then KTake *)
      unfold kstep in E. set (r := pc (k_s st) (k_pos st) (k_q st) (k_sz st)) in E.
      destruct (Z.eqb_spec (r_rc r) NGX_OK) as [Ok|Ok].
      2:{ destruct (r_rc r =? NGX_DONE); [destruct (alloc _) as [[|] ?]; discriminate|].
          destruct (r_rc r =? NGX_AGAIN); discriminate. }
      destruct (krel_data st c r R eq_refl Ok Hk) as (c1 & S1 & R1 & L1 & Q1 & Z1).
      assert (Ex : exists c2, SB.KStar c1 c2 /\ KRel out0 st' c2).
      { unfold k_ok in E. destruct (andb _ _); [discriminate|].
        assert (P0 : 0 <= k_pos (k_parsed st r)) by (destruct Hk; lia).
        destruct (k_b (k_parsed st r)) as [bl|] eqn:Eb.
        - destruct (andb (k_sz (k_parsed st r) <=? 128) _) eqn:Ec.
          + injection E as <-. apply andb_prop in Ec as [_ Ec]. apply Z.leb_le in Ec.
            destruct (krel_inplace _ _ bl R1 Eb Q1 Z1 Ec) as (c2 & S2 & R2).
            exists c2. split; [apply SB.kstar_one; exact S2|exact R2].
          + destruct (alloc (k_or (k_parsed st r))) as [[|] o']; [|discriminate].
            injection E as <-. destruct (krel_take _ _ o' R1 (proj2 L1) Q1 Z1 P0) as (c2 & S2 & R2).
            exists c2. split; [apply SB.kstar_one; exact S2|exact R2].
        - destruct (alloc (k_or (k_parsed st r))) as [[|] o']; [|discriminate].
          injection E as <-. destruct (krel_take _ _ o' R1 (proj2 L1) Q1 Z1 P0) as (c2 & S2 & R2).
          exists c2. split; [apply SB.kstar_one; exact S2|exact R2]. }
      destruct Ex as (c2 & S2 & R2).
      destruct (IH st' c2 Hk' Hb' R2 Nf) as (c' & S' & O').
      exists c'. split; [exact (SB.kstar_trans _ _ _ S1 (SB.kstar_trans _ _ _ S2 S'))|exact O']. }
  (* the walk ends here *)
  clear Nf.
  unfold kstep in E. set (r := pc (k_s st) (k_pos st) (k_q st) (k_sz st)) in E.
  pose proof R as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
  pose proof (pc_kcall _ _ _ R) as Pk. fold r in Pk.
  destruct (Z.eqb_spec (r_rc r) NGX_OK) as [Ok|Ok].
  - destruct (krel_data st c r R eq_refl Ok Hk) as (c1 & S1 & R1 & _).
    pose proof R1 as (_ & _ & _ & _ & _ & F1 & _).
    unfold k_ok in E. destruct (andb _ _).
    + injection E as <-. exists c1. split; [exact S1|]. split; [exact F1|exact I].
    + destruct (k_b (k_parsed st r)); [destruct (andb _ _)|];
        try (destruct (alloc (k_or (k_parsed st r))) as [[|] o']); try discriminate E;
        injection E as <-; exists c1; (split; [exact S1|split; [exact F1|exact I]]).
  - destruct (Z.eqb_spec (r_rc r) NGX_DONE) as [Dn|Dn].
    + rewrite Pk in Dn. unfold SB.kcall in Dn.
      destruct (SB.finish_done _ _ _ _ _ Dn) as (kb & sz1 & Ek & Pp).
      assert (Pos : k_pos (k_parsed st r) = kb + 1)
        by (unfold k_parsed, opos; cbn [k_pos]; rewrite Pk; unfold SB.kcall; rewrite Pp; reflexivity).
      destruct (alloc (k_or (k_parsed st r))) as [[|] o']; injection E as <-; exists c; (split; [constructor|]).
      * split; [exact E6|]. exists kb, sz1. split; [exact Ek|exact Pos].
      * split; [exact E6|exact I].
    + destruct (Z.eqb_spec (r_rc r) NGX_AGAIN) as [Ag|Ag].
      * injection E as <-. pose proof Hk as [Hp Hw].
        pose proof (pc_facts (k_s st) (k_pos st) (k_q st) (k_sz st) Hp Hw) as (F1 & F2 & _ & _ & FAG & _).
        fold r in F1, F2, FAG. destruct (FAG Ag) as (A1 & A2 & _).
        rewrite Pk in Ag. destruct (SB.finish_again _ Ag) as (k & q1 & sz1 & Ek & Pp & Ps & Sz).
        exists (SB.KC (SB.k_w c) (SB.k_d c) k q1 sz1 (SB.k_out c)).
        split; [apply SB.kstar_one; apply SB.KAgain; exact Ek|].
        assert (Ep : opos r (k_pos st) = k) by (unfold opos; rewrite Pk, Pp; reflexivity).
        assert (Kb : forall p q z o, SB.kbuf (SB.KC (SB.k_w c) (SB.k_d c) p q z o) = SB.kbuf c) by reflexivity.
        unfold KOut, KRel, k_parsed; cbn [kst' k_s k_pos k_q k_sz k_outs k_b SB.k_p SB.k_q SB.k_sz SB.k_out].
        rewrite ?Kb. rewrite Ep in A1. rewrite Ep. unfold ost. rewrite Pk, Ps, cst_of_code, <- Pk.
        assert (Szr : r_size r = sz1) by (rewrite Pk; exact Sz).
        split; [exact E6|]. split; [|rewrite E4; lia].
        split; [reflexivity|]. split; [reflexivity|]. split; [symmetry; exact Szr|]. split; [exact E4|].
        split; [apply (skipn_mono (k_pos st)); [lia|exact E5]|]. split; [exact E6|].
        unfold OI in *. cbn [k_b k_outs k_pos]. destruct (k_b st); [|exact E7].
        destruct E7 as (B1 & B2 & B3). split; [lia|]. split; assumption.
      * injection E as <-. exists c. split; [constructor|]. split; [exact E6|exact I].
Qed.

End Walk.

(** The walk of one call ([RbSpecChunked.kpost]: [kfinal] from
    [kstart]), from a caller state whose position, parser state and bytes
    from [b->pos] on are the buffer's. *)
Theorem kfinal_proj cmbs s pos q sz len cln orc c :
  0 <= pos <= Zlength s -> cwf q sz ->
  SB.k_p c = pos -> SB.k_q c = q -> SB.k_sz c = sz -> SB.blen (SB.kbuf c) = Zlength s ->
  skipn (Z.to_nat pos) (bytes s) = skipn (Z.to_nat pos) (SB.kbuf c) ->
  exists c', SB.KStar c c' /\
    KOut (SB.k_out c) (kfinal cmbs (mkck s pos q sz len cln None [] orc [] false)) c'.
Proof.
  intros Hp Hw E1 E2 E3 E4 E5.
  set (st := mkck s pos q sz len cln None [] orc [] false).
  assert (Hk : kok st) by (split; assumption).
  assert (Hb : kbok st) by (intros bl E; discriminate E).
  assert (R : KRel (SB.k_out c) st c).
  { unfold KRel, OI; cbn. repeat split; auto. unfold flat. cbn. rewrite app_nil_r. reflexivity. }
  destruct (kfinal_step cmbs st Hk Hb) as [Nf _].
  exact (kloop_proj cmbs (SB.k_out c) (kfuel st) st c Hk Hb R Nf).
Qed.

(** ** The Content-Length filter, one input link *)

From NginxFV Require Import RbChainLib RbSpecLength.

(** The link's buffer from [b->pos] on is the stream's, [b->pos] is
    [l_p], [rb->rest] is [l_rest]. *)
Definition LRel (x : ib) (rest : Z) (c : SB.lcfg) : Prop :=
  SB.l_p c = i_pos x /\ SB.l_rest c = rest /\ SB.blen (SB.lbuf c) = Zlength (i_s x) /\
  0 <= i_pos x <= Zlength (i_s x) /\
  skipn (Z.to_nat (i_pos x)) (bytes (i_s x)) = skipn (Z.to_nat (i_pos x)) (SB.lbuf c).

(** One link ([ostep]): the bytes passed on are taken by [LTake] (none if
    the link is empty), and [b->pos], [rb->rest] after it are the
    caller's. *)
Theorem ostep_proj x rest nb tag c : LRel x rest c -> 0 < rest ->
  let e := ostep x rest nb tag in
  exists c', SB.LStarB c c' /\
    SB.l_out c' = SB.l_out c ++ bytes (sublist (i_pos x) (ppos e) (i_s x)) /\
    SB.l_p c' = ppos e /\ SB.l_rest c' = prest e /\ SB.lbuf c' = SB.lbuf c.
Proof.
  intros (E1 & E2 & E3 & E4 & E5) Hr e.
  set (t := if Zlength (i_s x) - i_pos x <? rest then Zlength (i_s x) - i_pos x else rest).
  assert (Ep : ppos e = i_pos x + t /\ prest e = rest - t).
  { unfold e, t, ostep, ppos, prest. destruct (Zlength (i_s x) - i_pos x <? rest); cbn; lia. }
  assert (Ht : 0 <= t <= rest /\ i_pos x + t <= Zlength (i_s x))
    by (unfold t; destruct (Z.ltb_spec (Zlength (i_s x) - i_pos x) rest); lia).
  destruct Ep as [Ep1 Ep2]. rewrite Ep1, Ep2. clearbody t.
  destruct (Z.eq_dec t 0) as [T0|T0].
  - subst t. exists c. split; [constructor|]. rewrite Z.add_0_r, sublist_nil. cbn. rewrite app_nil_r.
    split; [reflexivity|]. split; [lia|]. split; [lia|reflexivity].
  - exists (SB.LC (SB.l_w c) (SB.l_d c) (SB.l_p c + t) (SB.l_rest c - t)
                  (SB.l_out c ++ SB.seg (SB.lbuf c) (SB.l_p c) (SB.l_p c + t))).
    split; [apply SB.lstarb_one; apply SB.LTake; lia|].
    cbn [SB.l_out SB.l_p SB.l_rest]. rewrite E1, E2.
    split; [f_equal; apply seg_bytes; [lia|exact E5]|]. split; [reflexivity|]. split; reflexivity.
Qed.

Lemma lplan_one rest x nb tag : rest <> 0 -> lplan rest [x] nb tag = [ostep x rest nb tag].
Proof.
  intros H. cbn [lplan]. destruct (Z.eqb_spec rest 0); [contradiction|]. reflexivity.
Qed.
