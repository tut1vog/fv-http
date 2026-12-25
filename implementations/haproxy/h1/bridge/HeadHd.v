(** * The header lines: the label machine against [HapHeaders] *)
From Stdlib Require Import List ZArith NArith Lia Bool.
From FvHttp Require Import Bytes Abnf Grammar Spec HapReqLine HapHeaders.
From compcert Require Import Coqlib Integers.
From FvH1 Require Import Ist Glob Callee Mach MachH MachC HdRunM HdRun MachExt MachStage.
From FvH1B Require Import HeadBase.
Import ListNotations.
Local Open Scope Z_scope.

(** ** Single bits *)
Lemma iand_bit x b : 0 <= b < 32 -> iand x (2 ^ b) = Int.testbit x b.
Proof.
  intros H. assert (W : 0 <= b < Int.zwordsize) by (change Int.zwordsize with 32; lia).
  assert (K : forall i, 0 <= i < Int.zwordsize -> Int.testbit (Int.repr (2 ^ b)) i = (b =? i)) by (intros i Hi; rewrite Int.testbit_repr by exact Hi; apply Z.pow2_bits_eqb; lia).
  unfold iand. destruct (Int.testbit x b) eqn:E.
  - apply negb_true_iff, Int.eq_false. intros Q. apply (f_equal (fun z => Int.testbit z b)) in Q.
    rewrite Int.bits_and, Int.bits_zero, K, E, Z.eqb_refl in Q by exact W. discriminate.
  - apply negb_false_iff. replace (Int.and x (Int.repr (2 ^ b))) with Int.zero; [reflexivity|]. apply Int.same_bits_eq. intros i Hi.
    rewrite Int.bits_and, Int.bits_zero, K by exact Hi. destruct (b =? i) eqn:Eb; [apply Z.eqb_eq in Eb; subst i; rewrite E; reflexivity|rewrite andb_false_r; reflexivity].
Qed.

Lemma harden_rej b fo fx : 0 <= b < 32 -> Int.testbit RULES b = true -> let '(_, _, r) := harden RULES fo fx (Int.repr (2 ^ b)) in Int.eq r Int.zero = false.
Proof.
  intros H T. assert (W : 0 <= b < Int.zwordsize) by (change Int.zwordsize with 32; lia). unfold harden.
  pose proof (iand_bit (Int.or RULES (Int.not fo)) b H) as E1. rewrite Int.bits_or, T in E1 by exact W. unfold iand in E1. apply negb_true_iff in E1. rewrite E1.
  pose proof (iand_bit RULES b H) as E2. rewrite T in E2. unfold iand in E2. apply negb_true_iff in E2. rewrite E2. reflexivity.
Qed.
Lemma harden_fo b fo fx : 0 <= b < 32 -> let '(fo', _, _) := harden RULES fo fx (Int.repr (2 ^ b)) in
  iand fo' (2 ^ b) = true /\ (iand fo 4 = true -> iand fo' 4 = true).
Proof.
  intros H. assert (W : 0 <= b < Int.zwordsize) by (change Int.zwordsize with 32; lia).
  assert (O : iand (Int.or fo (Int.repr (2 ^ b))) (2 ^ b) = true /\ (iand fo 4 = true -> iand (Int.or fo (Int.repr (2 ^ b))) 4 = true)).
  { split.
    - rewrite iand_bit, Int.bits_or, Int.testbit_repr, Z.pow2_bits_true by (exact W || exact H || lia). apply orb_true_r.
    - change 4 with (2 ^ 2). rewrite !iand_bit by lia. intros E. rewrite Int.bits_or, E by (change Int.zwordsize with 32; lia). reflexivity. }
  unfold harden. destruct (Int.eq (Int.and (Int.or RULES (Int.not fo)) _) Int.zero) eqn:E1; [|destruct (Int.eq (Int.and RULES _) Int.zero); exact O].
  split; [|auto]. pose proof (iand_bit (Int.or RULES (Int.not fo)) b H) as E. unfold iand in E. rewrite E1 in E. cbn [negb] in E.
  rewrite Int.bits_or, Int.bits_not in E by exact W. rewrite iand_bit by exact H. destruct (Int.testbit fo b); [reflexivity|]. rewrite orb_true_r in E. discriminate.
Qed.

(** ** Names, without case *)
Lemma lcb_low a : lcb (o2b a) = Byte.unsigned (o2b (lower_byte a)). Proof. destruct a; vm_compute; reflexivity. Qed.
Lemma o2b_inj a b : Byte.unsigned (o2b a) = Byte.unsigned (o2b b) -> a = b.
Proof. intros E. rewrite <- (b2o_o2b a), <- (b2o_o2b b). f_equal. rewrite <- (Byte.repr_unsigned (o2b a)), E. apply Byte.repr_unsigned. Qed.
Lemma ieqb1 a b : (Byte.signed (o2b a) =? Byte.signed (o2b b)) || (lcb (o2b a) =? lcb (o2b b)) = byte_eqb (lower_byte a) (lower_byte b).
Proof.
  rewrite !lcb_low. destruct (byte_eqb (lower_byte a) (lower_byte b)) eqn:E.
  - apply byte_eqb_eq in E. rewrite E, Z.eqb_refl. apply orb_true_r.
  - apply orb_false_iff. assert (N : lower_byte a <> lower_byte b) by (intros Q; rewrite Q in E; rewrite (proj2 (byte_eqb_eq _ _) eq_refl) in E; discriminate).
    split; apply Z.eqb_neq; intros Q; apply N; [|exact (o2b_inj _ _ Q)]. f_equal. apply o2b_inj. unfold Byte.signed in Q.
    pose proof (Byte.unsigned_range (o2b a)). pose proof (Byte.unsigned_range (o2b b)). change Byte.modulus with 256 in *. change Byte.half_modulus with 128 in *.
    destruct (zlt _ _), (zlt _ _); lia.
Qed.
Lemma ieqb_o2bs u : forall v, ieqb (o2bs u) (o2bs v) = ieq2 u v.
Proof.
  unfold ieq2, lower. induction u as [|a u IH]; intros [|b v]; try reflexivity. cbn [o2bs map ieqb bytes_eqb]. fold (o2bs u) (o2bs v). rewrite ieqb1, IH. reflexivity.
Qed.
Lemma ieqb_lit u (s : bytes) b : b = o2bs s -> lower s = s -> ieqb (o2bs u) b = ieq u s.
Proof. intros -> E. rewrite ieqb_o2bs. unfold ieq2, ieq. rewrite E. reflexivity. Qed.
Lemma has_us_o2bs n : has_us_b (o2bs n) = has_us n.
Proof.
  unfold has_us_b, has_us. induction n as [|a n IH]; [reflexivity|]. cbn [o2bs map existsb]. fold (o2bs n). rewrite IH. f_equal. destruct a; vm_compute; reflexivity.
Qed.

(** ** The flags word and the reference's flags

    [cb]: H1_MF_CONN_CLO and H1_MF_CONN_KAL as the call found them.  A call
    on a new request finds neither; one that starts the section again keeps
    what the lines before it had set ([MachStage.CARRY]). *)
Record FX (cb : bool * bool) (fl : int) (l : int64) (s : ix) : Prop := mkFX {
  fx_resp : iand fl 4 = false /\ ix_resp s = false;
  fx_clean : iand fl 4096 = true;
  fx_te : iand fl 512 = ix_te s;
  fx_chnk : iand fl 2 = ix_chnk s;
  fx_tec : iand fl 65536 = ix_tec s;
  fx_teo : iand fl 131072 = ix_teo s;
  fx_cl : iand fl 1 = match ix_clen s with Some _ => true | None => false end;
  fx_len : forall n, ix_clen s = Some n -> n_len l = n;
  fx_upg : iand fl 128 = ix_upg s;
  fx_uph : iand fl 262144 = ix_upghdr s;
  fx_ws : iand fl 32768 = ix_ws s;
  fx_clo : iand fl 32 = fst cb || ix_clo s;
  fx_kal : iand fl 64 = snd cb || ix_kal s
}.

Definition okr (r : Z) : Prop := Int.lt (Int.repr r) (Int.repr 0) = false.
Definition short (v : bytes) : Prop := Z.of_nat (length v) <= Int.max_signed.

(** What is asked of the parsers of field values (H8k1): on success, the
    reference's result. *)
Record CcRead (cc : ccs) : Prop := {
  rd_te : forall cb v f l s, short v -> FX cb f l s -> okr (fst (te_c cc (o2bs v) f)) ->
    Int.eq (Int.repr (fst (te_c cc (o2bs v) f))) (Int.repr 0) = false /\ exists s', te_parse s v = Some s' /\ FX cb (snd (te_c cc (o2bs v) f)) l s';
  rd_cl : forall cb v f l bl s fo fx, short v -> FX cb f l s ->
    let '(r, bl', off, len, _, _) := cl_c cc (o2bs v) bl (if iand f 1 then 1 else 0) RULES fo fx in
    okr r -> cl_parse (ix_clen s) v = Some (n_len bl', firstn (Z.to_nat len) (skipn (Z.to_nat off) v), negb (Int.eq (Int.repr r) (Int.repr 0)));
  rd_conn : forall cb v f l s, short v -> FX cb f l s ->
    let '(f', len, ys) := conn_c cc (o2bs v) f in
    FX cb f' l (fst (conn_parse true s v)) /\ firstn (Z.to_nat len) ys = o2bs (snd (conn_parse true s v)) /\ Int64.eq (Int64.repr len) Int64.zero = is_nil (snd (conn_parse true s v));
  rd_upg : forall cb v f l s fo fx, short v -> FX cb f l s ->
    let '(f', len, ys, _, _) := upg_c cc (o2bs v) f RULES fo fx in
    FX cb f' l (fst (upg_parse true s v)) /\ firstn (Z.to_nat len) ys = o2bs (snd (upg_parse true s v)) /\ Int64.eq (Int64.repr len) Int64.zero = is_nil (snd (upg_parse true s v));
  rd_v11 : forall v f, iand (snd (te_c cc v f)) 16 = iand f 16 /\ (let '(f', _, _) := conn_c cc v f in iand f' 16 = iand f 16) /\
    (forall fo fx, let '(f', _, _, _, _) := upg_c cc v f RULES fo fx in iand f' 16 = iand f 16);
  rd_auth : forall v, short v -> auth_c cc (o2bs v) = false -> auth_forbidden v = false
}.

(** ** The buffer, with the values already passed rewritten *)
Lemma o2bs_app a b : o2bs (a ++ b) = o2bs a ++ o2bs b. Proof. apply map_app. Qed.
Lemma o2bs_len a : length (o2bs a) = length a. Proof. apply length_map. Qed.
Lemma o2bs_b2o l : o2bs (map b2o l) = l. Proof. exact (o2b_b2o_map l). Qed.

(** Octets [p .. p + |z|) replaced. *)
Definition rpl (Y : bytes) (p : Z) (z : bytes) : bytes := firstn (Z.to_nat p) Y ++ z ++ skipn (Z.to_nat p + length z) Y.
Lemma rplc_rpl Y p ys : rplc (o2bs Y) p ys = o2bs (rpl Y p (map b2o ys)).
Proof. unfold rplc, rpl. rewrite !o2bs_app, o2bs_b2o, length_map. unfold o2bs. rewrite firstn_map, skipn_map. reflexivity. Qed.
Section RPL.
Variables (Y : bytes) (p : Z) (z : bytes).
Hypothesis Hp : 0 <= p.
Hypothesis Hz : p + Z.of_nat (length z) <= Z.of_nat (length Y).
Lemma rpl_len : length (rpl Y p z) = length Y.
Proof. unfold rpl. rewrite !length_app, length_firstn, length_skipn. lia. Qed.
Lemma rpl_before a b : 0 <= a -> b <= p -> seg (rpl Y p z) a b = seg Y a b.
Proof.
  intros Ha Hb. unfold seg, rpl. destruct (Z_le_gt_dec a b) as [L|G]; [|replace (Z.to_nat (b - a)) with O by lia; reflexivity].
  rewrite skipn_app, firstn_app, length_skipn, length_firstn. replace (Z.to_nat (b - a) - _)%nat with O by lia. rewrite firstn_O, app_nil_r.
  rewrite <- (firstn_skipn (Z.to_nat p) Y) at 2. rewrite skipn_app, firstn_app, length_skipn, length_firstn. replace (Z.to_nat (b - a) - _)%nat with O by lia. rewrite firstn_O, app_nil_r. reflexivity.
Qed.
Lemma rpl_after i : p + Z.of_nat (length z) <= i -> at_ (rpl Y p z) i = at_ Y i.
Proof.
  intros Hi. unfold at_, rpl. rewrite !skipn_app, length_firstn, skipn_skipn. rewrite !skipn_all2 by (rewrite ?length_firstn; lia). cbn [app]. f_equal. lia.
Qed.
Lemma rpl_at n : seg (rpl Y p z) p (p + Z.of_nat n) = firstn n (z ++ skipn (Z.to_nat p + length z) Y).
Proof.
  unfold seg, rpl. rewrite skipn_app, skipn_all2, length_firstn by (rewrite length_firstn; lia). replace (Z.to_nat p - Nat.min (Z.to_nat p) (length Y))%nat with O by lia. cbn [app skipn]. f_equal. lia.
Qed.
Lemma rpl_firstn n : Z.of_nat n <= p -> firstn n (rpl Y p z) = firstn n Y.
Proof. intros H. unfold rpl. rewrite firstn_app, length_firstn, firstn_firstn. replace (n - _)%nat with O by lia. rewrite firstn_O, app_nil_r. f_equal. lia. Qed.
End RPL.
Lemma cur_at Y Y' i c y : at_ Y' i = at_ Y i -> Cur Y i c y -> Cur Y' i c y.
Proof. unfold Cur. intros ->. auto. Qed.

(** ** Trimming *)
Section TRIM.
Variables (Y : bytes) (sk : Z).
Lemma seg_split a b e : 0 <= a <= b -> b <= e -> seg Y a e = seg Y a b ++ seg Y b e.
Proof.
  intros H1 H2. unfold seg. rewrite <- (firstn_skipn (Z.to_nat (b - a)) (firstn (Z.to_nat (e - a)) (skipn (Z.to_nat a) Y))).
  rewrite firstn_firstn, skipn_firstn_comm, skipn_skipn. f_equal; [f_equal; lia|]. f_equal; [lia|]. f_equal. lia.
Qed.
Lemma seg_one i c y : Cur Y i c y -> seg Y i (i + 1) = [c].
Proof. intros C. rewrite (seg_snoc Y i i c y ltac:(destruct C; lia) C), seg_nil. reflexivity. Qed.
Lemma trim1_seg e : 0 <= sk -> sk + e <= nb (o2bs Y) -> forall f i, 0 <= i <= e -> e - i <= Z.of_nat f ->
  let j := trim1 sk (o2bs Y) f i e in i <= j <= e /\ seg Y (sk + j) (sk + e) = lskip (seg Y (sk + i) (sk + e)).
Proof.
  intros Hk He. induction f as [|f IH]; intros i Hi Hf; cbn [trim1]; cbv zeta.
  - assert (i = e) as -> by lia. rewrite seg_nil. split; [lia|reflexivity].
  - destruct (i <? e) eqn:E1; cbn [andb]; [|apply Z.ltb_ge in E1; assert (i = e) as -> by lia; rewrite seg_nil; split; [lia|reflexivity]].
    apply Z.ltb_lt in E1. destruct (cur_ex Y (sk + i) ltac:(lia)) as (c & y & C). rewrite (cur_cls _ _ _ _ _ C), cl_lws.
    rewrite (seg_split (sk + i) (sk + i + 1) (sk + e)), (seg_one _ _ _ C) by lia. cbn [app lskip].
    destruct (hap_lws c); [|split; [lia|]; rewrite (seg_split (sk + i) (sk + i + 1) (sk + e)), (seg_one _ _ _ C) by lia; reflexivity].
    destruct (IH (i + 1) ltac:(lia) ltac:(lia)) as (B & S). split; [lia|]. rewrite S. do 2 f_equal. lia.
Qed.
Lemma trim2_seg i : 0 <= sk -> 0 <= i -> forall f e, i <= e -> sk + e <= nb (o2bs Y) -> e - i <= Z.of_nat f ->
  let j := trim2 sk (o2bs Y) f e i in i <= j <= e /\ rev (seg Y (sk + i) (sk + j)) = rskip1 (rev (seg Y (sk + i) (sk + e))).
Proof.
  intros Hk Hi. induction f as [|f IH]; intros e He Hn Hf; cbn [trim2]; cbv zeta.
  - assert (e = i) as -> by lia. rewrite seg_nil. split; [lia|reflexivity].
  - destruct (i <? e - 1) eqn:E1; cbn [andb].
    + apply Z.ltb_lt in E1. destruct (cur_ex Y (sk + (e - 1)) ltac:(lia)) as (c & y & C). replace (sk + e - 1) with (sk + (e - 1)) by lia. rewrite (cur_cls _ _ _ _ _ C), cl_lws.
      assert (Ev : rev (seg Y (sk + i) (sk + e)) = c :: rev (seg Y (sk + i) (sk + (e - 1)))) by (replace (sk + e) with (sk + (e - 1) + 1) by lia; erewrite seg_rev; [reflexivity|lia|exact C]). rewrite Ev.
      assert (Ne : rev (seg Y (sk + i) (sk + (e - 1))) <> []).
      { intros Q. apply (f_equal (@length _)) in Q. rewrite length_rev in Q. pose proof (seg_len Y (sk + i) (sk + (e - 1)) ltac:(lia) ltac:(lia)). cbn in Q. lia. }
      destruct (rev (seg Y (sk + i) (sk + (e - 1)))) as [|a v] eqn:Er; [contradiction|]. cbn [rskip1].
      destruct (hap_lws c); [|split; [lia|exact Ev]]. destruct (IH (e - 1) ltac:(lia) ltac:(lia) ltac:(lia)) as (B & S). split; [lia|]. rewrite S, Er. reflexivity.
    + apply Z.ltb_ge in E1. split; [lia|]. destruct (Z.eq_dec e i) as [-> |N]; [rewrite seg_nil; reflexivity|].
      assert (e = i + 1) as -> by lia. destruct (cur_ex Y (sk + i) ltac:(lia)) as (c & y & C). replace (sk + (i + 1)) with (sk + i + 1) by lia. rewrite (seg_one _ _ _ C). reflexivity.
Qed.
Lemma trim_seg s e : 0 <= sk -> 0 <= s <= e -> sk + e <= nb (o2bs Y) ->
  let i := trim1 sk (o2bs Y) (Z.to_nat (e - s)) s e in let j := trim2 sk (o2bs Y) (Z.to_nat (e - i)) e i in
  s <= i <= j /\ j <= e /\ seg Y (sk + i) (sk + j) = ctrim (seg Y (sk + s) (sk + e)).
Proof.
  intros Hk Hs Hn. cbv zeta. destruct (trim1_seg e Hk Hn (Z.to_nat (e - s)) s Hs ltac:(lia)) as (B1 & S1). cbv zeta in *. set (i := trim1 _ _ _ _ _) in *.
  destruct (trim2_seg i Hk ltac:(lia) (Z.to_nat (e - i)) e ltac:(lia) Hn ltac:(lia)) as (B2 & S2). split; [lia|]. split; [lia|].
  unfold ctrim. rewrite <- S1, <- S2, rev_involutive. reflexivity.
Qed.
End TRIM.

(** ** The lines *)
Section HD.
Variables (cb : bool * bool) (X1 : bytes) (hnum : int) (cc : ccs) (sk : Z).
Hypothesis Hsk : 0 <= sk.
Hypothesis Hwf : ccs_wf cc.
Hypothesis Hln : ccs_len cc.
Hypothesis RD : CcRead cc.
Local Notation RES := (hap_headers false ix0 X1).

Definition HAt (Y : bytes) (st : HapHeaders.hst) (s : ix) (acc : list field) (i : Z) : Prop :=
  RES = HapHeaders.hrun false (S (length Y - Z.to_nat i)) st s acc (at_ Y i).
Lemma hat_step Y st s acc i c y : HAt Y st s acc i -> Cur Y i c y -> RES = hgo false (length Y - Z.to_nat i) y (HapHeaders.hstep st c) s acc.
Proof. intros A [_ E]. unfold HAt in A. rewrite E, hrun_cons in A. exact A. Qed.
Lemma go_hat Y st s acc i c y : Cur Y i c y -> RES = hgo false (length Y - Z.to_nat i) y (HNx st) s acc -> HAt Y st s acc (i + 1).
Proof.
  intros C E. unfold HAt. rewrite (cur_next _ _ _ _ C), E. pose proof (cur_lt _ _ _ _ C) as [L _]. rewrite nb_x in L. destruct C as [H _]. cbn [hgo]. do 2 f_equal. lia.
Qed.
Lemma hat_next Y st st' s acc i c y : HAt Y st s acc i -> Cur Y i c y -> HapHeaders.hstep st c = HNx st' -> HAt Y st' s acc (i + 1).
Proof. intros A C E. apply (go_hat _ _ _ _ _ c y C). rewrite <- E. exact (hat_step _ _ _ _ _ _ _ A C). Qed.
Lemma go_at Y st s acc i c y : Cur Y i c y -> RES = hgo false (length Y - Z.to_nat i) y (HapHeaders.hstep st c) s acc -> HAt Y st s acc i.
Proof. intros [_ E] A. unfold HAt. rewrite E, hrun_cons. exact A. Qed.
Lemma hat_swap Y st st' s acc i c y : HAt Y st s acc i -> Cur Y i c y -> HapHeaders.hstep st c = HapHeaders.hstep st' c -> HAt Y st' s acc i.
Proof. intros A C E. apply (go_at _ _ _ _ _ c y C). rewrite <- E. exact (hat_step _ _ _ _ _ _ _ A C). Qed.

Definition inb (m a l : Z) : Prop := 0 <= a /\ 0 <= l /\ a + l <= m.
Definition entf (Y : bytes) (h : hdrent) : field := let '(np, nl, vp, vl) := h in (seg Y np (np + nl), seg Y vp (vp + vl)).
Definition entin (m : Z) (h : hdrent) : Prop := let '(np, nl, vp, vl) := h in inb m np nl /\ inb m vp vl.
Definition hostr (Y : bytes) (s : hs) (o : option bytes) : Prop :=
  match o with
  | None => hidx s = -1
  | Some h => 0 <= hidx s /\ exists np nl vp vl, nth_error (hl s) (Z.to_nat (hidx s)) = Some (np, nl, vp, vl) /\ seg Y vp (vp + vl) = h
  end.
Record Cm (Y : bytes) (m : Z) (s : hs) (e : ix) (acc : list field) : Prop := mkCm {
  cm_hc : Z.of_nat (length (hl s)) = hhc s;
  cm_in : Forall (entin m) (hl s);
  cm_ac : map (entf Y) (hl s) = rev acc;
  cm_fx : FX cb (hflags s) (hcl s) e;
  cm_h : hostr Y s (ix_host e)
}.
Lemma entin_mono m m' h : entin m h -> m <= m' -> entin m' h.
Proof. clear cb. destruct h as [[[? ?] ?] ?]. unfold entin, inb. intuition lia. Qed.
Lemma cm_mono Y m m' s s' e acc : Cm Y m s e acc -> m <= m' -> hhc s' = hhc s -> hl s' = hl s -> hflags s' = hflags s -> hcl s' = hcl s -> hidx s' = hidx s -> Cm Y m' s' e acc.
Proof.
  intros [A B C D E] L E1 E2 E3 E4 E5. constructor; rewrite ?E1, ?E2, ?E3, ?E4; auto.
  - eapply Forall_impl; [|exact B]. intros h H. exact (entin_mono _ _ _ H L).
  - unfold hostr in *. rewrite E5, E2. exact E.
Qed.

Local Notation NN Y s := (seg Y (sk + hsol s) (sk + hcol s)).
Local Notation VL Y s := (seg Y (sk + hsov s) (sk + heol s)).
Definition US (n : bytes) (s : hs) : Prop := has_us n = true -> iand (hfound s) 4 = true.
Definition LFto (Y : bytes) (st : HapHeaders.hst) (e : ix) (acc : list field) (i : Z) : Prop := forall y, Cur Y i LF y -> HAt Y st e acc (i + 1).

Definition HB (L : hlbl) (Y : bytes) (s : hs) (e : ix) (acc : list field) : Prop :=
  let i := hpi s in
  match L with
  | HdrFirst' => HAt Y HFirst e acc i
  | HdrName => 0 <= hsol s /\ sk + hsol s <= i /\ HAt Y (HName (rev (seg Y (sk + hsol s) i))) e acc i /\ US (seg Y (sk + hsol s) i) s
  | HdrL1Sp => 0 <= hsol s < hcol s /\ sk + hcol s < i /\ HAt Y (HL1Sp (rev (NN Y s))) e acc i /\ US (NN Y s) s
  | HdrL1Lf => 0 <= hsol s < hcol s /\ hcol s < hsov s /\ sk + hsov s <= i /\ LFto Y (HL1Lws (rev (NN Y s))) e acc i /\ US (NN Y s) s
  | HdrL1Lws => 0 <= hsol s < hcol s /\ hcol s < hsov s /\ sk + hsov s <= i /\ HAt Y (HL1Lws (rev (NN Y s))) e acc i /\ US (NN Y s) s
  | HdrVal | HdrVal2 => 0 <= hsol s < hcol s /\ hcol s < hsov s /\ sk + hsov s <= i /\ HAt Y (HVal (rev (NN Y s)) (rev (seg Y (sk + hsov s) i))) e acc i /\ US (NN Y s) s
  | HdrL2Lf => 0 <= hsol s < hcol s /\ hcol s < hsov s <= heol s /\ sk + heol s <= i /\ LFto Y (HL2Lws (rev (NN Y s)) (rev (VL Y s))) e acc i /\ US (NN Y s) s
  | HdrL2Lws => 0 <= hsol s < hcol s /\ hcol s < hsov s <= heol s /\ sk + heol s <= i /\ HAt Y (HL2Lws (rev (NN Y s)) (rev (VL Y s))) e acc i /\ US (NN Y s) s
  | Complete => 0 <= hsol s < hcol s /\ hcol s < hsov s <= heol s /\ sk + heol s <= i /\ US (NN Y s) s /\
      (forall c y, Cur Y i c y -> RES = hgo false (length Y - Z.to_nat i) y (HEmit (NN Y s, ctrim (VL Y s)) (first_step c)) e acc)
  | LastLf' => 0 <= hsol s /\ sk + hsol s <= i /\ forall y, Cur Y i LF y -> RES = HDone e (rev acc) y
  | _ => True
  end.
Definition HI (L : hlbl) (Y : bytes) (s : hs) : Prop :=
  match L with
  | HOod | HInvalid | HFull | HUnsup => True
  | _ => 0 <= hpi s < nb (o2bs Y) /\ exists e acc, Cm Y (sk + hsol s) s e acc /\ (L = HdrFirst' -> hl s = [] /\ sk <= hpi s) /\ HB L Y s e acc
  end.

Ltac hcbn := cbn [hpi hsol hcol hsov heol hhc hst hflags hfound hfixed hidx hl hcl hbl hset_pi hset_sol hset_col hset_sov hset_eol hset_st hset_hd] in *.
Ltac chars C := rewrite ?(cur_cls _ _ _ _ _ C), ?(cur_sgn _ _ _ _ C), ?(cur_bat _ _ _ _ C).
Ltac cmt M := refine (cm_mono _ _ _ _ _ _ _ M _ _ _ _ _ _); hcbn; first [reflexivity|lia].

Lemma heat_hi L w s Y : (hpi s + 1 < nb (o2bs Y) -> HI L Y (hset_pi s (hpi s + 1))) ->
  HI (fst (heat (o2bs Y) L w s)) Y (snd (heat (o2bs Y) L w s)).
Proof. intros H. unfold heat. destruct (hpi s + 1 <? _) eqn:E; [apply Z.ltb_lt in E; exact (H E)|exact I]. Qed.

(** One octet; decided. *)
Lemma h_first c : cl1 (o2b c) 16 = false -> HapHeaders.hstep HFirst c = HapHeaders.hstep (HName []) c.
Proof. destruct c; vm_compute; intros A; first [reflexivity|discriminate]. Qed.
Lemma h_tok c n : cl1 (o2b c) 32 = true -> HapHeaders.hstep (HName n) c = HNx (HName (c :: n)).
Proof. destruct c; vm_compute; intros A; first [reflexivity|discriminate]. Qed.
Lemma h_us c : (Byte.signed (o2b c) =? 95) = byte_eqb c Init.Byte.x5f. Proof. destruct c; vm_compute; reflexivity. Qed.
Lemma h_sp c n : cl1 (o2b c) 8 = true -> HapHeaders.hstep (HL1Sp n) c = HNx (HL1Sp n).
Proof. destruct c; vm_compute; intros A; first [reflexivity|discriminate]. Qed.
Lemma h_sp_val c n : cl1 (o2b c) 8 = false -> cl1 (o2b c) 16 = false -> HapHeaders.hstep (HL1Sp n) c = HapHeaders.hstep (HVal n []) c.
Proof. destruct c; vm_compute; intros A B; first [reflexivity|discriminate]. Qed.
Lemma h_val c n v : (Byte.unsigned (o2b c) <? 32) || (Byte.signed (o2b c) =? 127) = false -> HapHeaders.hstep (HVal n v) c = HNx (HVal n (c :: v)).
Proof. destruct c; vm_compute; intros A; first [reflexivity|discriminate]. Qed.
Lemma h_tab c n v : (Byte.signed (o2b c) =? 9) = true -> HapHeaders.hstep (HVal n v) c = HNx (HVal n (c :: v)).
Proof. destruct c; vm_compute; intros A; first [reflexivity|discriminate]. Qed.
Lemma h_crlf c : cl1 (o2b c) 16 = true -> c = CR \/ c = LF.
Proof. destruct c; vm_compute; intros A; first [discriminate|auto]. Qed.
Lemma h_eq c k : (Byte.signed (o2b c) =? Byte.signed (o2b k)) = true -> c = k.
Proof. intros E. apply Z.eqb_eq in E. rewrite <- (b2o_o2b c), <- (b2o_o2b k). f_equal. rewrite <- (Byte.repr_signed (o2b c)), E. apply Byte.repr_signed. Qed.
Lemma h_lws1 c n : cl1 (o2b c) 8 = false -> HapHeaders.hstep (HL1Lws n) c = HEmit (rev n, []) (first_step c).
Proof. destruct c; vm_compute; intros A; first [reflexivity|discriminate]. Qed.
Lemma h_lws2 c n v : cl1 (o2b c) 8 = false -> HapHeaders.hstep (HL2Lws n v) c = HEmit (rev n, ctrim (rev v)) (first_step c).
Proof. intros A. cbn [HapHeaders.hstep]. rewrite <- cl_spht, A. reflexivity. Qed.
Lemma us_snoc n c : has_us (n ++ [c]) = has_us n || byte_eqb c Init.Byte.x5f.
Proof. unfold has_us. rewrite existsb_app. cbn. rewrite orb_false_r. reflexivity. Qed.

Lemma hval2_hi s Y : HI HdrVal2 Y s -> HI (fst (hval2 (o2bs Y) sk RULES s)) Y (snd (hval2 (o2bs Y) sk RULES s)).
Proof.
  intros (Hi & e & acc & M & _ & B1 & B2 & B3 & A & Us). destruct (cur_ex Y _ Hi) as (c & y & C). unfold hval2. cbv zeta. chars C.
  assert (Go : forall fo fx, (iand (hfound s) 4 = true -> iand fo 4 = true) -> HapHeaders.hstep (HVal (rev (NN Y s)) (rev (seg Y (sk + hsov s) (hpi s)))) c = HNx (HVal (rev (NN Y s)) (c :: rev (seg Y (sk + hsov s) (hpi s)))) ->
    HI (fst (heat (o2bs Y) HdrVal2 22 (hset_hd s fo fx))) Y (snd (heat (o2bs Y) HdrVal2 22 (hset_hd s fo fx)))).
  { intros fo fx Hfo St. apply heat_hi. hcbn. intros L. split; [hcbn; lia|]. exists e, acc. split; [cmt M|]. split; [discriminate|]. cbn [HB]. hcbn.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [|intros U; exact (Hfo (Us U))]. erewrite seg_rev; [|lia|exact C]. exact (hat_next _ _ _ _ _ _ _ _ A C St). }
  destruct (_ || _) eqn:E1; [|exact (Go (hfound s) (hfixed s) (fun U => U) (h_val c _ _ E1))].
  destruct (_ =? 0); [exact I|]. destruct (cl1 (o2b c) 16) eqn:E2.
  - assert (Lf : forall i', i' = hpi s \/ True -> 0 <= hsol s < hcol s /\ hcol s < hsov s <= hpi s - sk) by (intros; lia). specialize (Lf 0 (or_intror I)).
    assert (Ev : seg Y (sk + hsov s) (sk + (hpi s - sk)) = seg Y (sk + hsov s) (hpi s)) by (f_equal; lia).
    destruct (_ =? 13) eqn:E3.
    + apply (h_eq c CR) in E3. subst c. apply heat_hi. hcbn. intros L. split; [hcbn; lia|]. exists e, acc. split; [cmt M|]. split; [discriminate|]. cbn [HB]. hcbn. rewrite Ev.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [|exact Us]. intros y' C'. refine (hat_next _ _ _ _ _ _ _ _ (hat_next _ _ _ _ _ _ _ _ A C _) C' _); reflexivity.
    + destruct (h_crlf c E2) as [-> | ->]; [discriminate E3|]. cbn [fst snd]. split; [hcbn; lia|]. exists e, acc. split; [cmt M|]. split; [discriminate|]. cbn [HB]. hcbn. rewrite Ev.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [|exact Us]. intros y' C'. refine (hat_next _ _ _ _ _ _ _ _ A C' _); reflexivity.
  - destruct (_ =? 9) eqn:E3; cbn [negb]; [exact (Go (hfound s) (hfixed s) (fun U => U) (h_tab c _ _ E3))|].
    unfold hharden. pose proof (harden_rej 10 (hfound s) (hfixed s) ltac:(lia) eq_refl) as R. change (2 ^ 10) with 1024 in R. destruct (harden _ _ _ _) as [[fo fx] r]. rewrite R. exact I.
Qed.

Ltac hs H := split; [hcbn; lia|]; exists H.
Lemma hstep_hi L s Y : hlab L = true -> HI L Y s -> let r := MachH.hstep (o2bs Y) sk RULES Int.zero L s in HI (fst r) Y (snd r).
Proof.
  intros HL H. cbv zeta. destruct L; try discriminate HL; destruct H as (Hi & e & acc & M & F & B); cbn [HB] in B; destruct (cur_ex Y _ Hi) as (c & y & C); cbn [MachH.hstep]; cbv zeta.
  - (* HdrFirst' *) chars C. destruct (F eq_refl) as (E0 & Hk). clear F.
    assert (M' : forall m s', hhc s' = hhc s -> hl s' = hl s -> hflags s' = hflags s -> hcl s' = hcl s -> hidx s' = hidx s -> Cm Y m s' e acc).
    { intros m s' P1 P2 P3 P4 P5. destruct M as [A1 A2 A3 A4 A5]. constructor; rewrite ?P1, ?P2, ?P3, ?P4; auto; [rewrite E0; constructor|]. unfold hostr in *. rewrite P5, P2. exact A5. }
    destruct (cl1 (o2b c) 16) eqn:E1; cbn [negb].
    + destruct (_ =? 13) eqn:E2.
      * apply (h_eq c CR) in E2. subst c. apply heat_hi. hcbn. intros L. split; [hcbn; lia|]. exists e, acc. split; [apply M'; reflexivity|]. split; [discriminate|]. cbn [HB]. hcbn. split; [lia|]. split; [lia|].
        intros y' C'. exact (hat_step _ _ _ _ _ _ _ (hat_next _ _ _ _ _ _ _ _ B C eq_refl) C').
      * destruct (h_crlf c E1) as [-> | ->]; [discriminate E2|]. cbn [fst snd]. split; [hcbn; lia|]. exists e, acc. split; [apply M'; reflexivity|]. split; [discriminate|]. cbn [HB]. hcbn. split; [lia|]. split; [lia|].
        intros y' C'. exact (hat_step _ _ _ _ _ _ _ B C').
    + cbn [fst snd]. split; [hcbn; lia|]. exists e, acc. split; [apply M'; reflexivity|]. split; [discriminate|]. cbn [HB]. hcbn. replace (sk + (hpi s - sk)) with (hpi s) by lia. rewrite seg_nil.
      split; [lia|]. split; [lia|]. split; [exact (hat_swap _ _ _ _ _ _ _ _ B C (h_first c E1))|]. intros U. discriminate U.
  - (* HdrName *) chars C. destruct B as (B1 & B2 & A & Us).
    destruct (cl1 (o2b c) 32) eqn:E1.
    + destruct (_ && _); [exact I|].
      assert (Go : forall fo fx, (has_us (seg Y (sk + hsol s) (hpi s + 1)) = true -> iand fo 4 = true) ->
        HI (fst (heat (o2bs Y) HdrName 17 (hset_hd s fo fx))) Y (snd (heat (o2bs Y) HdrName 17 (hset_hd s fo fx)))).
      { intros fo fx Hfo. apply heat_hi. hcbn. intros L. split; [hcbn; lia|]. exists e, acc. split; [cmt M|]. split; [discriminate|]. cbn [HB]. hcbn. split; [lia|]. split; [lia|].
        split; [|exact Hfo]. erewrite seg_rev; [|lia|exact C]. exact (hat_next _ _ _ _ _ _ _ _ A C (h_tok c _ E1)). }
      rewrite h_us. destruct (byte_eqb c _) eqn:E2.
      * change (Int.eq Int.zero (Int.repr 29)) with false. cbv iota. unfold hharden. pose proof (harden_fo 2 (hfound s) (hfixed s) ltac:(lia)) as R. change (2 ^ 2) with 4 in R. destruct (harden _ _ _ _) as [[fo fx] r].
        destruct (negb _); [exact I|]. apply Go. intros _. exact (proj1 R).
      * apply (Go (hfound s) (hfixed s)). erewrite seg_snoc; [|lia|exact C]. rewrite us_snoc, E2, orb_false_r. exact Us.
    + destruct (_ =? 58) eqn:E2; [|exact I]. apply (h_eq c COLON) in E2. subst c. destruct (_ <=? _) eqn:E3; [exact I|]. apply Z.leb_gt in E3.
      apply heat_hi. hcbn. intros L. split; [hcbn; lia|]. exists e, acc. split; [cmt M|]. split; [discriminate|]. cbn [HB]. hcbn. replace (sk + (hpi s - sk)) with (hpi s) by lia.
      split; [lia|]. split; [lia|]. split; [|exact Us]. apply (hat_next _ _ _ _ _ _ _ _ A C). cbn [HapHeaders.hstep]. unfold name_step. change (hap_tok COLON) with false. change (byte_eqb COLON COLON) with true. cbv iota.
      destruct (rev _) eqn:Er; [|reflexivity]. exfalso. apply (f_equal (@length _)) in Er. rewrite length_rev in Er. pose proof (seg_len Y (sk + hsol s) (hpi s) ltac:(lia) ltac:(lia)). cbn in Er. lia.
  - (* HdrL1Sp *) chars C. destruct B as (B1 & B2 & A & Us). destruct (cl1 (o2b c) 8) eqn:E1.
    + apply heat_hi. hcbn. intros L. split; [hcbn; lia|]. exists e, acc. split; [cmt M|]. split; [discriminate|]. cbn [HB]. hcbn. split; [lia|]. split; [lia|]. split; [|exact Us]. exact (hat_next _ _ _ _ _ _ _ _ A C (h_sp c _ E1)).
    + destruct (cl1 (o2b c) 16) eqn:E2; cbn [negb].
      * destruct (_ =? 13) eqn:E3.
        -- apply (h_eq c CR) in E3. subst c. apply heat_hi. hcbn. intros L. split; [hcbn; lia|]. exists e, acc. split; [cmt M|]. split; [discriminate|]. cbn [HB]. hcbn. split; [lia|]. split; [lia|]. split; [lia|]. split; [|exact Us].
           intros y' C'. refine (hat_next _ _ _ _ _ _ _ _ (hat_next _ _ _ _ _ _ _ _ A C _) C' _); reflexivity.
        -- destruct (h_crlf c E2) as [-> | ->]; [discriminate E3|]. cbn [fst snd]. split; [hcbn; lia|]. exists e, acc. split; [cmt M|]. split; [discriminate|]. cbn [HB]. hcbn. split; [lia|]. split; [lia|]. split; [lia|]. split; [|exact Us].
           intros y' C'. refine (hat_next _ _ _ _ _ _ _ _ A C' _); reflexivity.
      * cbn [fst snd]. split; [hcbn; lia|]. exists e, acc. split; [cmt M|]. split; [discriminate|]. cbn [HB]. hcbn. replace (sk + (hpi s - sk)) with (hpi s) by lia. rewrite seg_nil.
        split; [lia|]. split; [lia|]. split; [lia|]. split; [|exact Us]. exact (hat_swap _ _ _ _ _ _ _ _ A C (h_sp_val c _ E1 E2)).
  - (* HdrL1Lf *) chars C. destruct B as (B1 & B2 & B3 & A & Us). destruct (_ =? 10) eqn:E1; cbn [negb]; [|exact I]. apply (h_eq c LF) in E1. subst c.
    apply heat_hi. hcbn. intros L. split; [hcbn; lia|]. exists e, acc. split; [cmt M|]. split; [discriminate|]. cbn [HB]. hcbn. split; [lia|]. split; [lia|]. split; [lia|]. split; [|exact Us]. exact (A _ C).
  - (* HdrL1Lws *) chars C. destruct B as (B1 & B2 & B3 & A & Us). destruct (cl1 (o2b c) 8) eqn:E1; [destruct (hharden _ _ _) as [? []]; exact I|].
    cbn [fst snd]. split; [hcbn; lia|]. exists e, acc. split; [cmt M|]. split; [discriminate|]. cbn [HB]. hcbn. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Us|].
    intros c' y' C'. assert (c' = c /\ y' = y) as (-> & ->) by (destruct C as [_ C], C' as [_ C']; rewrite C in C'; injection C' as -> ->; auto).
    rewrite seg_nil. change (ctrim []) with (@nil Init.Byte.byte). rewrite <- (rev_involutive (NN Y s)) at 1. rewrite <- (h_lws1 c _ E1). exact (hat_step _ _ _ _ _ _ _ A C).
  - (* HdrVal *) destruct (_ <=? hpi s); [exact I|]. apply hval2_hi. split; [exact Hi|]. exists e, acc. split; [exact M|]. split; [discriminate|]. exact B.
  - (* HdrVal2 *) apply hval2_hi. split; [exact Hi|]. exists e, acc. split; [exact M|]. split; [discriminate|]. exact B.
  - (* HdrL2Lf *) chars C. destruct B as (B1 & B2 & B3 & A & Us). destruct (_ =? 10) eqn:E1; cbn [negb]; [|exact I]. apply (h_eq c LF) in E1. subst c.
    apply heat_hi. hcbn. intros L. split; [hcbn; lia|]. exists e, acc. split; [cmt M|]. split; [discriminate|]. cbn [HB]. hcbn. split; [lia|]. split; [lia|]. split; [lia|]. split; [|exact Us]. exact (A _ C).
  - (* HdrL2Lws *) chars C. destruct B as (B1 & B2 & B3 & A & Us). destruct (cl1 (o2b c) 8) eqn:E1; [destruct (hharden _ _ _) as [? []]; exact I|].
    cbn [fst snd]. split; [hcbn; lia|]. exists e, acc. split; [cmt M|]. split; [discriminate|]. cbn [HB]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Us|].
    intros c' y' C'. assert (c' = c /\ y' = y) as (-> & ->) by (destruct C as [_ C], C' as [_ C']; rewrite C in C'; injection C' as -> ->; auto).
    rewrite <- (rev_involutive (NN Y s)) at 1. rewrite <- (rev_involutive (VL Y s)). rewrite <- (h_lws2 c _ _ E1). exact (hat_step _ _ _ _ _ _ _ A C).
Qed.

(** The Transfer-Encoding parser leaves the recorded Host alone (as in
    [HapFull], which this file does not load). *)
Lemma te_word_hr s w s' : te_word s w = Some s' -> ix_host s' = ix_host s /\ ix_resp s' = ix_resp s.
Proof.
  unfold te_word, set_te. cbv zeta.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    intros H; try discriminate; injection H as <-; auto.
Qed.

Lemma te_loop_hr f : forall s x s', te_loop f s x = Some s' -> ix_host s' = ix_host s /\ ix_resp s' = ix_resp s.
Proof.
  induction f as [|f IH]; intros s x s' H; cbn [te_loop] in H; [injection H as <-; auto|].
  destruct x as [|c x']; [injection H as <-; auto|].
  destruct (hap_lws c); [exact (IH _ _ _ H)|].
  destruct (fve false false (c :: x')) as [w r0].
  destruct r0 as [|b0 [|b1 r1]]; [| discriminate |];
    (destruct (te_word s (rtrim_lws w)) as [s1|] eqn:Ew; [|discriminate]);
    destruct (te_word_hr _ _ _ Ew) as [A B]; destruct (IH _ _ _ H) as [C D]; split; congruence.
Qed.

Lemma te_parse_hr s v s' : te_parse s v = Some s' -> ix_host s' = ix_host s /\ ix_resp s' = ix_resp s.
Proof.
  unfold te_parse. destruct (is_nil v); [discriminate|]. intros H. apply te_loop_hr in H. exact H.
Qed.

(** ** The end of a line *)
Lemma csub_seg Y p l : 0 <= l -> MachC.sub (o2bs Y) p l = o2bs (seg Y p (p + l)). Proof. exact (sub_seg Y p l). Qed.
Lemma firstn_map' (f : byte -> Init.Byte.byte) n l : map f (firstn n l) = firstn n (map f l). Proof. symmetry. apply firstn_map. Qed.
Lemma cm_fl Y m m' s s' e e' acc : Cm Y m s e acc -> m <= m' -> hhc s' = hhc s -> hl s' = hl s -> hidx s' = hidx s ->
  FX cb (hflags s') (hcl s') e' -> ix_host e' = ix_host e -> Cm Y m' s' e' acc.
Proof.
  intros [A B C D E] L E1 E2 E5 F Eh. constructor; rewrite ?E1, ?E2; auto.
  - eapply Forall_impl; [|exact B]. intros h H. exact (entin_mono _ _ _ H L).
  - rewrite Eh. unfold hostr in *. rewrite E5, E2. exact E.
Qed.
Lemma entf_rpl Y m p z h : entin m h -> m <= p -> 0 <= p -> p + Z.of_nat (length z) <= Z.of_nat (length Y) -> entf (rpl Y p z) h = entf Y h.
Proof. destruct h as [[[np nl] vp] vl]. unfold entin, inb, entf. intros H M P Z. rewrite !rpl_before by lia. reflexivity. Qed.
Lemma cm_rpl Y m p z s e acc : Cm Y m s e acc -> m <= p -> 0 <= p -> p + Z.of_nat (length z) <= Z.of_nat (length Y) -> Cm (rpl Y p z) m s e acc.
Proof.
  intros [A B C D E] M P Z. constructor; auto.
  - rewrite <- C. apply map_ext_in. intros h Hh. rewrite Forall_forall in B. exact (entf_rpl _ _ _ _ _ (B h Hh) M P Z).
  - unfold hostr in *. destruct (ix_host e); [|exact E]. destruct E as (E0 & np & nl & vp & vl & N & S). split; [exact E0|]. exists np, nl, vp, vl. split; [exact N|].
    rewrite Forall_forall in B. pose proof (B _ (nth_error_In _ _ N)) as I. unfold entin, inb in I. rewrite rpl_before by lia. exact S.
Qed.
Lemma cm_add Y m s e acc h : Cm Y m s e acc -> entin m h -> Cm Y m (hadd s h) e (entf Y h :: acc).
Proof.
  intros [A B C D E] I. constructor; cbn [hadd hhc hl hflags hcl hidx]; auto.
  - rewrite length_app. cbn [length]. lia.
  - apply Forall_app. auto.
  - rewrite map_app, C. reflexivity.
  - unfold hostr in *. cbn [hadd hidx hl]. destruct (ix_host e); [|exact E]. destruct E as (E0 & np & nl & vp & vl & N & S). split; [exact E0|]. exists np, nl, vp, vl. split; [|exact S].
    rewrite nth_error_app1; [exact N|]. apply nth_error_Some. rewrite N. discriminate.
Qed.
Lemma cm_host Y m s e acc np nl vp vl : Cm Y m s e acc -> entin m (np, nl, vp, vl) ->
  Cm Y m (hadd (hset_idx s (hhc s)) (np, nl, vp, vl)) (set_host e (seg Y vp (vp + vl))) (entf Y (np, nl, vp, vl) :: acc).
Proof.
  intros [A B C D E] I. constructor; cbn [hadd hset_idx hhc hl hflags hcl hidx]; auto.
  - rewrite length_app. cbn [length]. lia.
  - apply Forall_app. auto.
  - rewrite map_app, C. reflexivity.
  - destruct D. constructor; cbn; auto.
  - cbn [set_host ix_host]. unfold hostr. cbn [hadd hset_idx hidx hl]. split; [lia|]. exists np, nl, vp, vl. split; [|reflexivity]. rewrite nth_error_app2 by lia. replace (_ - _)%nat with O by lia. reflexivity.
Qed.

(** What the block for one field leaves. *)
Definition Pos (s s' : hs) : Prop := hpi s' = hpi s /\ hsol s' = hsol s.
Definition Ag (Y' Y : bytes) (np m : Z) : Prop := at_ Y' m = at_ Y m /\ firstn (Z.to_nat np) Y' = firstn (Z.to_nat np) Y.
Definition DR (Y : bytes) (m : Z) (s : hs) (n v : bytes) (np nl : Z) (e : ix) (acc : list field) (r : dres) : Prop :=
  match r with
  | DOut L _ x' => (L = HInvalid \/ L = HUnsup) /\ x' = o2bs Y
  | DSkip s' x' => exists Y' e', x' = o2bs Y' /\ length Y' = length Y /\ Ag Y' Y np m /\ Pos s s' /\ HapHeaders.index false e (n, v) = Some (e', []) /\ Cm Y' m s' e' acc
  | DAdd s' x' (vp, vl) => exists Y' e' v', x' = o2bs Y' /\ length Y' = length Y /\ Ag Y' Y np m /\ Pos s s' /\ HapHeaders.index false e (n, v) = Some (e', [(n, v')]) /\
      Cm Y' m (hadd s' (np, nl, vp, vl)) e' ((n, v') :: acc)
  end.
Lemma okr_lt r : Int.lt (Int.repr r) (Int.repr 0) = false -> okr r. Proof. auto. Qed.
Lemma nm_te : MachC.s_te = o2bs s_transfer_encoding. Proof. vm_compute; reflexivity. Qed.
Lemma nm_cl : MachC.s_cl = o2bs s_content_length. Proof. vm_compute; reflexivity. Qed.
Lemma nm_cn : MachC.s_conn = o2bs s_connection. Proof. vm_compute; reflexivity. Qed.
Lemma nm_up : MachC.s_upg = o2bs HapHeaders.s_upgrade. Proof. vm_compute; reflexivity. Qed.
Lemma nm_ho : MachC.s_host = o2bs FvHttp.Grammar.s_host. Proof. vm_compute; reflexivity. Qed.
Lemma or_bit f b : 0 < b < 32 -> iand (Int.or f Int.one) (2 ^ b) = iand f (2 ^ b).
Proof.
  intros H. rewrite !iand_bit by lia. rewrite Int.bits_or by (change Int.zwordsize with 32; lia). change Int.one with (Int.repr (2 ^ 0)).
  rewrite Int.testbit_repr by (change Int.zwordsize with 32; lia). rewrite Z.pow2_bits_false by lia. apply orb_false_r.
Qed.
Lemma or_one f : iand (Int.or f Int.one) 1 = true.
Proof. change 1 with (2 ^ 0). rewrite iand_bit by lia. rewrite Int.bits_or by (change Int.zwordsize with 32; lia). change Int.one with (Int.repr (2 ^ 0)). rewrite Int.testbit_repr by (change Int.zwordsize with 32; lia). apply orb_true_r. Qed.
Lemma fx_setcl f l bl e : FX cb f l e -> FX cb (Int.or f Int.one) bl (set_clen e (n_len bl)).
Proof.
  intros [[A A'] B C D E F G H I J K Oc Ok]. constructor; cbn [set_clen ix_te ix_chnk ix_tec ix_teo ix_clen ix_upg ix_upghdr ix_ws ix_resp ix_clo ix_kal].
  - split; [rewrite <- A; exact (or_bit f 2 ltac:(lia))|exact A'].
  - rewrite <- B. exact (or_bit f 12 ltac:(lia)).
  - rewrite <- C. exact (or_bit f 9 ltac:(lia)).
  - rewrite <- D. exact (or_bit f 1 ltac:(lia)).
  - rewrite <- E. exact (or_bit f 16 ltac:(lia)).
  - rewrite <- F. exact (or_bit f 17 ltac:(lia)).
  - apply or_one.
  - intros n E'. injection E' as <-. reflexivity.
  - rewrite <- I. exact (or_bit f 7 ltac:(lia)).
  - rewrite <- J. exact (or_bit f 18 ltac:(lia)).
  - rewrite <- K. exact (or_bit f 15 ltac:(lia)).
  - rewrite <- Oc. exact (or_bit f 5 ltac:(lia)).
  - rewrite <- Ok. exact (or_bit f 6 ltac:(lia)).
Qed.
Lemma seg_seg Y vp vl off len : 0 <= vp -> 0 <= off -> 0 <= len -> off + len <= vl ->
  firstn (Z.to_nat len) (skipn (Z.to_nat off) (seg Y vp (vp + vl))) = seg Y (vp + off) (vp + off + len).
Proof.
  intros. unfold seg. rewrite skipn_firstn_comm, firstn_firstn, skipn_skipn. f_equal; [lia|]. f_equal. lia.
Qed.

Ltac hcb := cbn [hpi hsol hcol hsov heol hhc hst hflags hfound hfixed hidx hl hcl hbl hset_pi hset_sol hset_col hset_sov hset_eol hset_st hset_hd hset_fl hset_len hset_idx] in *.
Lemma hchain_dr Y m s e acc np nl vp vl : Z.of_nat (length Y) <= Int.max_signed -> Cm Y np s e acc ->
  0 <= np -> 0 <= nl -> np + nl <= vp -> 0 <= vl -> vp + vl <= m -> m <= Z.of_nat (length Y) ->
  has_us (seg Y np (np + nl)) = false ->
  DR Y m s (seg Y np (np + nl)) (seg Y vp (vp + vl)) np nl e acc (hchain cc RULES Int.zero (o2bs Y) s np nl vp vl).
Proof.
  intros Hm M N1 N2 Hnv V2 V3 Hy Hus. pose proof (cm_fx _ _ _ _ _ M) as F.
  assert (Hv : short (seg Y vp (vp + vl))) by (unfold short; rewrite (seg_len Y) by (rewrite ?nb_x; lia); lia).
  assert (Lv : Z.of_nat (length (seg Y vp (vp + vl))) = vl) by (rewrite (seg_len Y) by (rewrite ?nb_x; lia); lia).
  set (n := seg Y np (np + nl)) in *. set (v := seg Y vp (vp + vl)) in *.
  assert (En : entin m (np, nl, vp, vl)) by (unfold entin, inb; lia).
  assert (Mm : Cm Y m s e acc) by (refine (cm_mono _ _ _ _ _ _ _ M _ _ _ _ _ _); auto; lia).
  destruct RD as [Rt Rc Rn Ru _ Ra]. destruct Hwf as (Wc & Wn & Wu). destruct Hln as (Ln & Lu).
  unfold hchain. cbv zeta. change (negb (Int.eq Int.zero (Int.repr 29)) && iand RULES 64) with false. change (Int.eq Int.zero (Int.repr 29) && iand RULES 128) with false. cbv iota.
  rewrite (csub_seg Y np nl N2), (csub_seg Y vp vl V2). fold n v.
  rewrite !(ieqb_lit n _ _ nm_te eq_refl), !(ieqb_lit n _ _ nm_cl eq_refl), !(ieqb_lit n _ _ nm_cn eq_refl), !(ieqb_lit n _ _ nm_up eq_refl), !(ieqb_lit n _ _ nm_ho eq_refl).
  assert (Ix : forall o, HapHeaders.index false e (n, v) = o -> HapHeaders.index false e (n, v) = o) by auto. unfold HapHeaders.index in Ix at 1. rewrite Hus in Ix.
  destruct (ieq n s_transfer_encoding).
  { specialize (Rt cb v (hflags s) (hcl s) e Hv F). destruct (te_c cc (o2bs v) (hflags s)) as [r f]. cbn [fst snd] in *.
    destruct (Int.lt _ _) eqn:El; [split; [left; reflexivity|reflexivity]|]. destruct (Rt El) as (E0 & e' & Ep & F'). rewrite E0. cbn [DR]. rewrite Ep in Ix.
    exists Y, e', v. do 4 (split; [auto; split; reflexivity|]). split; [exact (Ix _ eq_refl)|]. change ((n, v) :: acc) with (entf Y (np, nl, vp, vl) :: acc). apply cm_add; [|exact En].
    refine (cm_fl _ _ _ _ _ _ _ _ Mm _ _ _ _ _ _); auto; [lia|]. exact (proj1 (te_parse_hr _ _ _ Ep)). }
  destruct (ieq n s_content_length).
  { specialize (Rc cb v (hflags s) (hcl s) (hbl s) e (hfound s) (hfixed s) Hv F). specialize (Wc (o2bs v) (hbl s) (if iand (hflags s) 1 then 1 else 0) RULES (hfound s) (hfixed s)).
    destruct (cl_c cc (o2bs v) _ _ _ _ _) as [[[[[r bl] off] len] fo] fx]. destruct (Int.lt _ _) eqn:El; [split; [left; reflexivity|reflexivity]|].
    specialize (Rc El). rewrite Rc in Ix. destruct Wc as [Wc _]. specialize (Wc eq_refl). destruct (Int.eq (Int.repr r) (Int.repr 0)); cbn [negb DR] in *.
    - exists Y, e. do 4 (split; [auto; split; reflexivity|]). split; [exact (Ix _ eq_refl)|]. refine (cm_mono _ _ _ _ _ _ _ Mm _ _ _ _ _ _); auto; lia.
    - specialize (Wc eq_refl). rewrite o2bs_len, Lv in Wc. unfold v in Ix at 1. rewrite seg_seg in Ix by lia. exists Y, (set_clen e (n_len bl)), (seg Y (vp + off) (vp + off + len)). do 4 (split; [auto; split; reflexivity|]). split; [exact (Ix _ eq_refl)|].
      change ((n, seg Y (vp + off) (vp + off + len)) :: acc) with (entf Y (np, nl, vp + off, len) :: acc). apply cm_add; [|unfold entin, inb; lia].
      refine (cm_fl _ _ _ _ _ _ _ _ Mm _ _ _ _ _ _); auto; [lia|]. exact (fx_setcl _ _ bl _ F). }
  assert (Rw : forall z s' e' len, length z = length v -> Pos s s' -> hhc s' = hhc s -> hl s' = hl s -> hidx s' = hidx s -> FX cb (hflags s') (hcl s') e' -> ix_host e' = ix_host e ->
    0 <= len <= vl -> let Y' := rpl Y vp z in length Y' = length Y /\ Ag Y' Y np m /\ Cm Y' m s' e' acc /\ entf Y' (np, nl, vp, len) = (n, firstn (Z.to_nat len) z)).
  { intros z s' e' len Lz P Q1 Q2 Q3 Q4 Q5 Hl Y'. assert (Zl : vp + Z.of_nat (length z) <= Z.of_nat (length Y)) by lia. split; [apply rpl_len; lia|]. split; [split; [apply rpl_after; lia|apply rpl_firstn; lia]|].
    split; [refine (cm_fl _ _ _ _ _ _ _ _ (cm_rpl _ _ _ z _ _ _ M _ _ Zl) _ _ _ _ _ _); auto; lia|]. unfold entf, Y'. f_equal; [unfold n; apply rpl_before; lia|].
    replace (vp + len) with (vp + Z.of_nat (Z.to_nat len)) by lia. rewrite rpl_at by lia. rewrite firstn_app. replace (Z.to_nat len - length z)%nat with O by lia. rewrite firstn_O. apply app_nil_r. }
  destruct (ieq n s_connection).
  { specialize (Rn cb v (hflags s) (hcl s) e Hv F). specialize (Wn (o2bs v) (hflags s)). specialize (Ln (o2bs v) (hflags s)). destruct (conn_c cc (o2bs v) (hflags s)) as [[f' len] ys].
    destruct Rn as (F' & Ev & Ez). rewrite o2bs_len in Wn, Ln. rewrite Lv in Wn. rewrite rplc_rpl.
    assert (Eh : ix_host (fst (conn_parse true e v)) = ix_host e) by reflexivity. change (negb false) with true in Ix. destruct (conn_parse true e v) as [e' v']. cbn [fst snd] in *.
    destruct (Rw (map b2o ys) (hset_fl s f') e' len ltac:(rewrite length_map; exact Ln) ltac:(split; reflexivity) eq_refl eq_refl eq_refl F' Eh Wn) as (R1 & R2 & R3 & R4).
    assert (Ev' : firstn (Z.to_nat len) (map b2o ys) = v') by (rewrite <- firstn_map', Ev; unfold o2bs; rewrite map_map; erewrite map_ext; [apply map_id|exact b2o_o2b]). rewrite Ev' in R4.
    rewrite Ez. destruct (is_nil v'); cbn [DR].
    - exists (rpl Y vp (map b2o ys)), e'. do 4 (split; [auto; split; reflexivity|]). split; [exact (Ix _ eq_refl)|exact R3].
    - exists (rpl Y vp (map b2o ys)), e', v'. do 4 (split; [auto; split; reflexivity|]). split; [exact (Ix _ eq_refl)|]. refine (eq_ind _ (fun q : field => Cm _ m _ _ (q :: acc)) _ _ R4). apply cm_add; [exact R3|unfold entin, inb; lia]. }
  destruct (ieq n HapHeaders.s_upgrade).
  { specialize (Ru cb v (hflags s) (hcl s) e (hfound s) (hfixed s) Hv F). specialize (Wu (o2bs v) (hflags s) RULES (hfound s) (hfixed s)). specialize (Lu (o2bs v) (hflags s) RULES (hfound s) (hfixed s)).
    destruct (upg_c cc (o2bs v) (hflags s) RULES (hfound s) (hfixed s)) as [[[[f' len] ys] fo] fx].
    destruct Ru as (F' & Ev & Ez). rewrite o2bs_len in Wu, Lu. rewrite Lv in Wu. rewrite rplc_rpl.
    assert (Eh : ix_host (fst (upg_parse true e v)) = ix_host e) by reflexivity. change (negb false) with true in Ix. destruct (upg_parse true e v) as [e' v']. cbn [fst snd] in *.
    destruct (Rw (map b2o ys) (hset_hd (hset_fl s f') fo fx) e' len ltac:(rewrite length_map; exact Lu) ltac:(split; reflexivity) eq_refl eq_refl eq_refl F' Eh Wu) as (R1 & R2 & R3 & R4).
    assert (Ev' : firstn (Z.to_nat len) (map b2o ys) = v') by (rewrite <- firstn_map', Ev; unfold o2bs; rewrite map_map; erewrite map_ext; [apply map_id|exact b2o_o2b]). rewrite Ev' in R4.
    rewrite Ez. destruct (is_nil v'); cbn [DR].
    - exists (rpl Y vp (map b2o ys)), e'. do 4 (split; [auto; split; reflexivity|]). split; [exact (Ix _ eq_refl)|exact R3].
    - exists (rpl Y vp (map b2o ys)), e', v'. do 4 (split; [auto; split; reflexivity|]). split; [exact (Ix _ eq_refl)|]. refine (eq_ind _ (fun q : field => Cm _ m _ _ (q :: acc)) _ _ R4). apply cm_add; [exact R3|unfold entin, inb; lia]. }
  destruct (fx_resp _ _ _ _ F) as (P1 & P2). rewrite P1. rewrite P2 in Ix. cbn [negb andb] in *.
  destruct (ieq n FvHttp.Grammar.s_host).
  - pose proof (cm_h _ _ _ _ _ M) as H. unfold hostr in H. destruct (ix_host e) as [h|].
    + destruct H as (H0 & np' & nl' & vp' & vl' & N & S). destruct (hidx s =? -1) eqn:Ei; [apply Z.eqb_eq in Ei; lia|].
      match goal with |- context [nth ?a ?l ?d] => replace (nth a l d) with (np', nl', vp', vl') by (symmetry; exact (nth_error_nth _ _ d N)) end. pose proof (cm_in _ _ _ _ _ M) as Fi. rewrite Forall_forall in Fi. pose proof (Fi _ (nth_error_In _ _ N)) as I. unfold entin, inb in I.
      rewrite (csub_seg Y vp' vl') by lia. rewrite S, ieqb_o2bs. destruct (ieq2 v h); cbn [negb]; [|split; [left; reflexivity|reflexivity]].
      unfold hharden. destruct (harden _ _ _ _) as [[fo fx] r]. destruct (negb _); [split; [left; reflexivity|reflexivity]|]. cbn [DR]. exists Y, e. do 4 (split; [auto; split; reflexivity|]). split; [exact (Ix _ eq_refl)|].
      refine (cm_mono _ _ _ _ _ _ _ Mm _ _ _ _ _ _); auto; lia.
    + rewrite H. change (-1 =? -1) with true. cbv iota. destruct (auth_c cc (o2bs v)) eqn:Ea; [split; [left; reflexivity|reflexivity]|]. rewrite (Ra _ Hv Ea) in Ix. cbn [DR].
      exists Y, (set_host e v), v. do 4 (split; [auto; split; reflexivity|]). split; [exact (Ix _ eq_refl)|]. exact (cm_host _ _ _ _ _ np nl vp vl Mm En).
  - cbn [DR]. exists Y, e, v. do 4 (split; [auto; split; reflexivity|]). split; [exact (Ix _ eq_refl)|]. exact (cm_add _ _ _ _ _ (np, nl, vp, vl) Mm En).
Qed.

Lemma hbody_dr Y m s e acc np nl vp vl : Z.of_nat (length Y) <= Int.max_signed -> Cm Y np s e acc ->
  0 <= np -> 0 <= nl -> np + nl <= vp -> 0 <= vl -> vp + vl <= m -> m <= Z.of_nat (length Y) ->
  US (seg Y np (np + nl)) s ->
  DR Y m s (seg Y np (np + nl)) (seg Y vp (vp + vl)) np nl e acc (hbody cc RULES Int.zero (o2bs Y) s np nl vp vl).
Proof.
  intros Hm M N1 N2 Hnv V2 V3 Hy U. unfold hbody. cbv zeta. rewrite (csub_seg Y np nl N2), has_us_o2bs. change (negb (Int.eq Int.zero (Int.repr 29))) with true. cbv iota.
  destruct (has_us _) eqn:Eu.
  - rewrite (U Eu). unfold hharden. pose proof (harden_rej 4 (hfound s) (hfixed s) ltac:(lia) eq_refl) as R. change (2 ^ 4) with 16 in R. destruct (harden _ _ _ _) as [[fo fx] r]. rewrite R. cbn [negb DR].
    exists Y, e. do 4 (split; [auto; split; reflexivity|]). split; [unfold HapHeaders.index; rewrite Eu; reflexivity|]. refine (cm_mono _ _ _ _ _ _ _ M _ _ _ _ _ _); auto; lia.
  - replace (if iand (hfound s) 4 then (s, false) else (s, false)) with (s, false) by (destruct (iand _ _); reflexivity). apply hchain_dr; assumption.
Qed.

Lemma htail_hi Y s e acc : sk <= hpi s < nb (o2bs Y) -> Cm Y (hpi s) s e acc ->
  (forall c y, Cur Y (hpi s) c y -> RES = hgo false (length Y - Z.to_nat (hpi s)) y (first_step c) e acc) ->
  HI (fst (htail sk (o2bs Y) s)) Y (snd (htail sk (o2bs Y) s)).
Proof.
  intros Hi M A. destruct (cur_ex Y (hpi s) ltac:(lia)) as (c & y & C). specialize (A c y C). unfold htail. cbv zeta. hcb. chars C.
  destruct (cl1 (o2b c) 16) eqn:E1; cbn [negb].
  - destruct (_ =? 13) eqn:E2.
    + apply (h_eq c CR) in E2. subst c. destruct (_ <? _) eqn:E3; [|exact I]. apply Z.ltb_lt in E3. cbn [fst snd]. split; [hcb; lia|]. exists e, acc. split; [refine (cm_mono _ _ _ _ _ _ _ M _ _ _ _ _ _); hcb; first [reflexivity|lia]|].
      split; [discriminate|]. cbn [HB]. hcb. split; [lia|]. split; [lia|]. intros y' C'. exact (hat_step Y HLastLf e acc _ _ _ (go_hat Y HLastLf e acc _ _ _ C A) C').
    + destruct (h_crlf c E1) as [-> | ->]; [discriminate E2|]. cbn [fst snd]. split; [hcb; lia|]. exists e, acc. split; [refine (cm_mono _ _ _ _ _ _ _ M _ _ _ _ _ _); hcb; first [reflexivity|lia]|].
      split; [discriminate|]. cbn [HB]. hcb. split; [lia|]. split; [lia|]. intros y' C'. assert (y' = y) as -> by (destruct C as [_ C], C' as [_ C']; rewrite C in C'; injection C' as ->; reflexivity). exact A.
  - cbn [fst snd]. split; [hcb; lia|]. exists e, acc. split; [refine (cm_mono _ _ _ _ _ _ _ M _ _ _ _ _ _); hcb; first [reflexivity|lia]|].
    split; [discriminate|]. cbn [HB]. hcb. replace (sk + (hpi s - sk)) with (hpi s) by lia. rewrite seg_nil. split; [lia|]. split; [lia|].
    split; [|intros U; discriminate U]. apply (hat_swap Y HFirst _ _ _ _ c y); [|exact C|exact (h_first c E1)]. exact (go_at Y HFirst e acc _ _ _ C A).
Qed.

Definition hterm (L : hlbl) : bool := match L with HOod | HInvalid | HFull | HUnsup => true | _ => false end.
Lemma htail_sol x s : fst (htail sk x s) <> HdrFirst' /\ hsol (snd (htail sk x s)) = hpi s - sk.
Proof. unfold htail. cbv zeta. destruct (negb _); [split; [discriminate|reflexivity]|]. destruct (_ =? 13); [|split; [discriminate|reflexivity]]. destruct (_ <? _); (split; [discriminate|reflexivity]). Qed.
Lemma hcomplete_hi Y s : Z.of_nat (length Y) <= Int.max_signed -> HI Complete Y s ->
  let '(L, s', x') := hcomplete cc sk RULES Int.zero hnum (o2bs Y) s in exists Y', x' = o2bs Y' /\ length Y' = length Y /\ HI L Y' s' /\
    firstn (Z.to_nat (sk + hsol s)) Y' = firstn (Z.to_nat (sk + hsol s)) Y /\ (hterm L = true \/ L <> HdrFirst' /\ hsol s <= hsol s').
Proof.
  intros Hm (Hi & e & acc & M & _ & B1 & B2 & B3 & Us & A). unfold hcomplete. cbv zeta.
  destruct (trim_seg Y sk (hsov s) (heol s) Hsk ltac:(lia) ltac:(lia)) as (T1 & T2 & T3). cbv zeta in T1, T2, T3.
  set (sov := trim1 _ _ _ _ _) in *. set (eol := trim2 _ _ _ _ _) in *.
  destruct (_ <=? _); [exists Y; repeat (split; [first [reflexivity|exact I]|]); left; reflexivity|].
  rewrite nb_x in Hi. set (s1 := hset_sov (hset_eol s eol) sov).
  assert (M1 : Cm Y (sk + hsol s) s1 e acc) by (refine (cm_mono _ _ _ _ _ _ _ M _ _ _ _ _ _); auto; lia).
  assert (Ns : sk + hsol s + (hcol s - hsol s) = sk + hcol s) by lia.
  pose proof (hbody_dr Y (hpi s) s1 e acc (sk + hsol s) (hcol s - hsol s) (sk + sov) (eol - sov) Hm M1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as D.
  rewrite Ns in D. specialize (D Us). replace (sk + sov + (eol - sov)) with (sk + eol) in D by lia. rewrite T3 in D.
  destruct (hbody _ _ _ _ _ _ _ _ _) as [s' x'|s' x' [vp vl]|L s' x']; cbn [DR] in D.
  - destruct D as (Y' & e' & -> & Ly & Ay & (P1 & P2) & Ix & M'). pose proof (htail_hi Y' s' e' acc) as H. rewrite P1 in H. unfold s1 in *. hcb.
    pose proof (htail_sol (o2bs Y') s') as [HF HS]. rewrite P1 in HS. destruct (htail sk (o2bs Y') s') as [L s'']. cbn [fst snd] in HF, HS. exists Y'. split; [reflexivity|]. split; [exact Ly|]. split; [|split; [exact (proj2 Ay)|right; split; [exact HF|rewrite HS; lia]]]. apply H; [rewrite nb_x; lia|exact M'|].
    intros c y C. rewrite (A c y (cur_at _ _ _ _ _ (eq_sym (proj1 Ay)) C)). cbn [hgo]. rewrite Ix, Ly. reflexivity.
  - destruct D as (Y' & e' & v' & -> & Ly & Ay & (P1 & P2) & Ix & M'). pose proof (htail_hi Y' (hadd s' (sk + hsol s, hcol s - hsol s, vp, vl)) e' ((NN Y s, v') :: acc)) as H. cbn [hadd hpi] in H. rewrite P1 in H. unfold s1 in *. hcb.
    match goal with |- context [htail sk (o2bs Y') ?z] => pose proof (htail_sol (o2bs Y') z) as [HF HS] end. cbn [hadd hpi] in HS. rewrite P1 in HS. destruct (htail sk (o2bs Y') _) as [L s'']. cbn [fst snd] in HF, HS. exists Y'. split; [reflexivity|]. split; [exact Ly|]. split; [|split; [exact (proj2 Ay)|right; split; [exact HF|rewrite HS; lia]]]. apply H; [rewrite nb_x; lia|exact M'|].
    intros c y C. rewrite (A c y (cur_at _ _ _ _ _ (eq_sym (proj1 Ay)) C)). cbn [hgo]. rewrite Ix, Ly. reflexivity.
  - destruct D as ([-> | ->] & ->); exists Y; repeat (split; [first [reflexivity|exact I]|]); left; reflexivity.
Qed.
End HD.
