(** * [h1_parse_msg_data]: the body of a request, counted or chunked

    A counted body is one [SData] step for what was copied, or [SDataEnd]
    when nothing was owed ([data_clen]); a chunked one is the run of
    [h1_parse_msg_chunks] ([Verif_chunks]) and the check for a size line
    that fills the buffer. *)
Require Import VST.floyd.proofauto.
Require Import FvHap.Clight.hap_chunk_nogoto.
Require Import FvHap.Verif.Specs FvHap.Verif.ExtLemmas FvHap.Verif.Ring FvHap.Verif.BufSpecs FvHap.Verif.BodySpecs FvHap.Verif.Verif_buf FvHap.Verif.BodyLib.
Require HapFV.HapOct HapFV.HapChunk.
Require Import HapFV.HapState HapFV.HapBody.
Local Open Scope logic.

Lemma flag_and fl m : (fl < 2 ^ 32)%N -> (m < 2 ^ 32)%N ->
  Int.and (Int.repr (Z.of_N fl)) (Int.repr (Z.of_N m)) = Int.zero <-> hflag m fl = false.
Proof.
  intros Hf Hm. assert (P : Z.of_N (2 ^ 32) = Int.modulus) by reflexivity.
  assert (Rf : 0 <= Z.of_N fl <= Int.max_unsigned) by (change Int.max_unsigned with (Int.modulus - 1); lia).
  assert (Rm : 0 <= Z.of_N m <= Int.max_unsigned) by (change Int.max_unsigned with (Int.modulus - 1); lia).
  unfold Int.and. rewrite !Int.unsigned_repr by assumption. rewrite <- N2Z.inj_land. unfold hflag. rewrite negb_false_iff, N.eqb_eq.
  split; [intros E|intros ->; reflexivity].
  assert (B : (N.land fl m <= fl)%N).
  { apply N.ldiff_le. apply N.bits_inj. intros i. rewrite N.ldiff_spec, N.land_spec, N.bits_0. destruct (N.testbit fl i), (N.testbit m i); reflexivity. }
  apply (f_equal Int.unsigned) in E. rewrite Int.unsigned_repr in E by lia. change (Int.unsigned Int.zero) with 0 in E. lia.
Qed.

(** An error is recorded with the state it leaves. *)
Lemma run_err_state C q h q' : HapRun C q h q' -> q_err q = None -> forall s p, q_err q' = Some (s, p) -> q_state q' = s.
Proof.
  intros R E. destruct R as [q|q h q1 e q2 R St]; intros s p X; [congruence|].
  destruct St; cbn in *; unfold q_eat, q_fail in *; cbn in *; try congruence.
Qed.

Lemma wait_msize C q : BStop C q -> q_state q = MSize -> BWait C q.
Proof. intros [B|[(B & _)|[B|B]]] S; [exact B|rewrite S in B; discriminate B..]. Qed.

(** IV117: what the copy of [k] octets of a counted body is in the model. *)
Lemma clen_step C l l2 ofs q k : 0 <= ofs -> 0 <= k <= Zlength l - ofs -> k <= Z.of_N (q_curr q) ->
  W l ofs = q_buf q -> q_err q = None -> BInv q -> q_state q = MData -> hflag F_CHNK (q_flags q) = false ->
  Zlength l2 = Zlength l -> W l2 (ofs + k) = W l (ofs + k) ->
  exists ev q2, BodyRun C q ev q2 /\ zlen (b_used ev) = k /\ BRep l l2 ofs k q2 /\ q_err q2 = None /\ q_flags q2 = q_flags q /\
    Z.of_N (q_curr q2) = Z.of_N (q_curr q) - k /\ q_body q2 = q_body q /\ tobs (sublist ofs (ofs + k) l) = b_pay ev /\
    q_state q2 = (if Z.eq_dec (Z.of_N (q_curr q) - k) 0 then MDone else MData) /\ BStop C q2.
Proof.
  intros Ho Hk Hc Hw He Hi Sq Fk L2 W2.
  assert (B0 : BRep l l ofs 0 q) by (split; [reflexivity|]; rewrite Z.add_0_r; split; [lia|exact Hw]).
  destruct (Z.eq_dec k 0) as [K0|K0].
  - subst k. rewrite Z.add_0_r, sublist_nil in *. destruct (N.eq_dec (q_curr q) 0) as [C0|C0].
    + pose proof (br_end C q He Sq C0 Fk) as R. exists [EvEnd]. eexists. split; [exact R|]. split; [reflexivity|].
      split; [split; [lia|]; rewrite Z.add_0_r; split; [lia|rewrite W2; exact Hw]|]. cbn [q_set q_err q_flags q_curr q_body q_state].
      rewrite C0. repeat (split; [reflexivity|]). right; right; right. reflexivity.
    + exists [], q. split; [exact (br_nil C q Hi)|]. split; [reflexivity|].
      split; [split; [lia|]; rewrite Z.add_0_r; split; [lia|rewrite W2; exact Hw]|]. split; [exact He|]. split; [reflexivity|]. split; [lia|].
      split; [reflexivity|]. split; [reflexivity|]. split; [destruct (Z.eq_dec _ 0); [lia|exact Sq]|exact (wait_data C q He Sq C0)].
  - assert (Lx : Z.of_nat (length (q_buf q)) = Zlength l - ofs) by (rewrite <- Hw, <- Zlength_correct, Zlength_W by lia; reflexivity).
    pose proof (br_data C q (Z.to_nat k) He Sq ltac:(lia) ltac:(lia) ltac:(lia)) as R.
    assert (U : zlen (b_used [EvData (firstn (Z.to_nat k) (q_buf q))]) = k) by (apply zlen_first; rewrite Zlength_correct; lia).
    pose proof (brep_app C l l l2 ofs 0 q _ _ Ho ltac:(lia) B0 R L2) as B. rewrite U, Z.add_0_l, Z.add_0_r in B. specialize (B W2).
    eexists. eexists. split; [exact R|]. split; [exact U|]. split; [exact B|]. cbn [q_set q_err q_flags q_curr q_body q_state]. rewrite Fk.
    split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [reflexivity|].
    split; [rewrite tobs_first, Hw by lia; cbn; rewrite app_nil_r; reflexivity|].
    destruct (N.eqb_spec (q_curr q - N.of_nat (Z.to_nat k)) 0) as [E|E], (Z.eq_dec (Z.of_N (q_curr q) - k) 0) as [E'|E']; try lia; (split; [reflexivity|]).
    + right; right; right. reflexivity.
    + apply wait_data; [reflexivity..|exact E].
Qed.

Lemma h1mv_foldS h q s nx ec ep es : q_state q = s -> data_at Ews t_h1m (Vint (Int.repr (zst s)), (Vint (Int.repr (Z.of_N (q_flags q))),
    (Vlong (Int64.repr (Z.of_N (q_curr q))), (Vlong (Int64.repr (Z.of_N (q_body q))), (nx, (ec, (ep, es))))))) h |-- h1m h q nx ec ep es.
Proof. intros <-. apply derives_refl. Qed.

Section Data.
Variable HB : val -> val -> HapFV.HapOct.octs -> mpred.
Variable C : hstages.

Definition Gdata : funspecs := [b_data_spec; h1_copy_msg_data_spec HB; htx_set_eom_spec HB; buf_room_spec; h1_parse_msg_chunks_spec HB C;
  h1_parse_msg_data_spec HB C].

Lemma body_parse_msg_data : semax_body Vprog Gdata f_h1_parse_msg_data (h1_parse_msg_data_spec HB C).
Proof.
  start_function. destruct H as (Ho & Hw & He & Hi & Hf & Hc). rename H0 into Hfl, H1 into Hm.
  assert_PROP (Zlength l <= size /\ 2 * size <= Int.max_signed) as Hz by (sep_apply ring_len; entailer!).
  destruct Hz as (Hz1 & Hz2).
  pose proof (br_nil C q Hi) as R0.
  assert (B0 : BRep l l ofs (zlen (b_used [])) q) by (split; [reflexivity|]; change (zlen (b_used [])) with 0; rewrite Z.add_0_r; split; [lia|exact Hw]).
  forward. unfold ring at 1. Intros area head cv. unfold ringat. Intros. forward_call (b, size, area, Zlength l, head). sep_apply ring_fold.
  forward_if.
  { assert (Eo : ofs = Zlength l) by (match goal with X : Int64.eq _ _ = true |- _ => apply Int64.same_if_eq in X; apply (f_equal Int64.unsigned) in X; rewrite !Int64.unsigned_repr in X by rep_lia; lia end).
    assert (Bn : q_buf q = nil) by (rewrite <- Hw, Eo; apply W_end).
    assert (Dp : data_post C BOk ofs [] q f ep es ep es 0 d d).
    { unfold data_post. split; [exact He|]. split; [reflexivity|]. split; [exact Hf|]. split; [reflexivity|]. split; [reflexivity|].
      split; [cbn; rewrite app_nil_r; reflexivity|]. destruct Hm as [(_ & _ & S)|(_ & K & B)].
      - destruct (N.eq_dec (q_curr q) 0) as [Z0|Z0]; [right; auto|left; exact (wait_data C q He S Z0)].
      - left. exact (empty_stop C l ofs q Eo Hw He Hi K (or_introl B)). }
    forward. Exists 0 BOk (@nil hapev) q l d f ep es. entailer!. }
  match goal with X : at_ring _ _ _ _ |- _ => clear X end. clear area head cv.
  unfold h1m at 1. forward.
  forward_if (EX ret : Z, EX e : bend, EX ev : list hapev, EX q' : hapreq, EX l' : list byte, EX d' : HapFV.HapOct.octs, EX f' : int, EX ep' : val, EX es' : val,
    PROP (0 <= ret <= Zlength l; BodyRun C q ev q'; BRep l l' ofs (zlen (b_used ev)) q'; (q_curr q' < 2 ^ 64)%N;
          data_post C e ofs ev q' f' ep es ep' es' ret d d')
    LOCAL (temp _total (Vlong (Int64.repr ret)))
    SEP (h1m h q' nx ec ep' es'; htxp HB hb dst d' f'; ring b size l'; classes Ers gv; trashb gv size)).
  { assert (Fc : hflag F_CLEN (q_flags q) = true).
    { destruct (hflag F_CLEN (q_flags q)) eqn:X; [reflexivity|]. exfalso. apply (proj2 (flag_and _ F_CLEN Hfl eq_refl)) in X. auto. }
    destruct Hm as [(_ & Fk & Sq)|(X & _)]; [|congruence]. rewrite Sq.
    sep_apply (h1mv_foldS h q MData nx ec ep es Sq).
    unfold ring at 1. Intros area head cv. unfold ringat. Intros. forward_call (b, size, area, Zlength l, head). sep_apply ring_fold.
    forward. unfold h1m at 1. rewrite Sq. forward.
    assert (Zc : 0 <= Z.of_N (q_curr q) <= Int64.max_unsigned) by (split; [lia|change Int64.max_unsigned with (Z.of_N (2 ^ 64) - 1); lia]).
    set (cnt := Z.min (Zlength l - ofs) (Z.of_N (q_curr q))).
    assert (Hcnt : 0 <= cnt <= Zlength l - ofs /\ cnt <= Z.of_N (q_curr q)) by (subst cnt; lia).
    forward_if (PROP () LOCAL (temp _sz (Vlong (Int64.repr cnt)); temp _total (Vlong (Int64.repr 0)); temp _ofs (Vlong (Int64.repr ofs)); temp _max (Vlong mx); gvars gv;
         temp _h1m__1 h; temp _dsthtx dst; temp _srcbuf b; temp _htxbuf hb)
        SEP (data_at Ews t_h1m (Vint (Int.repr (zst MData)), (Vint (Int.repr (Z.of_N (q_flags q))), (Vlong (Int64.repr (Z.of_N (q_curr q))),
               (Vlong (Int64.repr (Z.of_N (q_body q))), (nx, (ec, (ep, es))))))) h; htxp HB hb dst d f; ring b size l; classes Ers gv; trashb gv size)).
    { forward. entailer!. unfold cnt. rewrite Z.min_r; [reflexivity|].
      match goal with X : Int64.ltu _ _ = _ |- _ => first [apply ltu_inv64 in X|apply ltu_false_inv64 in X]; rewrite !Int64.unsigned_repr in X by rep_lia; lia end. }
    { forward. entailer!. unfold cnt. rewrite Z.min_l; [reflexivity|].
      match goal with X : Int64.ltu _ _ = _ |- _ => first [apply ltu_inv64 in X|apply ltu_false_inv64 in X]; rewrite !Int64.unsigned_repr in X by rep_lia; lia end. }
    clearbody cnt.
    forward_call (dst, b, hb, size, l, ofs, cnt, mx, Int.repr 4, d, f).
    Intros vret. destruct vret as ((k, l2), f2). cbn [fst snd] in *.
    match goal with X : 0 <= k <= cnt |- _ => rename X into Kc end. match goal with X : clean f2 |- _ => rename X into Hf2 end.
    match goal with X : W l2 _ = _ |- _ => rename X into W2 end. match goal with X : Zlength l2 = _ |- _ => rename X into L2 end.
    forward. forward. forward. forward.
    rewrite sub64_repr, add64_repr, Z.add_0_l.
    destruct (clen_step C l l2 ofs q k ltac:(lia) ltac:(lia) ltac:(lia) Hw He Hi Sq Fk L2 W2) as (ev & q2 & R2 & U2 & B2 & E2 & F2 & C2 & D2 & P2 & S2 & T2).
    rewrite P2, <- F2, <- C2, <- D2. rewrite <- C2 in S2. rewrite <- U2 in B2.
    assert (Dp : forall f3, clean f3 -> data_post C BOk ofs ev q2 f3 ep es ep es k d (d ++ b_pay ev)) by (intros f3 F3; unfold data_post; auto 10).
    forward_if.
    - match goal with X : Int64.repr _ = _ |- _ => apply repr0_64 in X; [|lia]; rename X into Ec end.
      destruct (Z.eq_dec (Z.of_N (q_curr q2)) 0) as [_|N]; [|lia].
      forward. unfold htxp at 1. Intros p. forward. forward_call (p, f2, hb, d ++ b_pay ev). Intros vr. destruct vr as (r, f3). cbn [fst snd] in *.
      Exists k BOk ev q2 l2 (d ++ b_pay ev) f3 ep es. unfold htxp. Exists p. specialize (Dp f3 ltac:(auto)).
      sep_apply (h1mv_foldS h q2 MDone nx ec ep es S2). entailer!.
    - match goal with X : Int64.repr _ <> _ |- _ => assert (Ec : Z.of_N (q_curr q2) <> 0) by (intro Y; apply X; rewrite Y; reflexivity) end.
      destruct (Z.eq_dec (Z.of_N (q_curr q2)) 0) as [N|_]; [lia|].
      forward. Exists k BOk ev q2 l2 (d ++ b_pay ev) f2 ep es. specialize (Dp f2 Hf2).
      sep_apply (h1mv_foldS h q2 MData nx ec ep es S2). entailer!. }
  { assert (Fc : hflag F_CLEN (q_flags q) = false) by (apply (proj1 (flag_and _ F_CLEN Hfl eq_refl)); assumption).
    destruct Hm as [(X & _)|(_ & Fk & Bd)]; [congruence|].
    forward. forward_if; [|exfalso; match goal with X : Int.and _ (Int.repr 2) = _ |- _ => apply (proj1 (flag_and _ F_CHNK Hfl eq_refl)) in X; congruence end].
    sep_apply (h1mv_fold h q nx ec ep es).
    forward_call (h, dst, b, ofs, mx, hb, size, l, q, nx, ec, ep, es, d, f, gv).
    { split; [repeat split; auto; lia|auto]. }
    Intros vret. destruct vret as (((((((ret, ev), q'), l'), d'), f'), ep'), es'). cbn [fst snd] in *.
    match goal with X : 0 <= ret <= _ |- _ => rename X into Hret end.
    match goal with X : BodyRun C q ev q' |- _ => rename X into R1 end. match goal with X : BRep _ _ _ _ q' |- _ => rename X into B1 end.
    match goal with X : err_rep _ _ _ _ _ _ _ _ _ |- _ => rename X into E1 end. match goal with X : pay_rep _ _ _ _ |- _ => rename X into P1 end.
    match goal with X : (q_curr q' < _)%N |- _ => rename X into Hc1 end. match goal with X : _ -> BStop C q' |- _ => rename X into S1 end.
    pose proof (past_uchar C q ev q' R1 Bd) as Tc.
    assert (N1 : forall kk, q_state q' <> MHdr kk) by (apply (run_past C q ev q' (proj1 R1)); intros kk; destruct Bd as [E|[E|E]]; rewrite E; discriminate).
    forward_if (EX bb : bool, PROP (bb = true -> ret = 0 /\ ofs = 0)
       LOCAL (temp _t'5 (Val.of_bool bb); temp _sz (Vlong (Int64.repr ret)); temp _total (Vlong (Int64.repr 0)); gvars gv; temp _h1m__1 h; temp _dsthtx dst; temp _srcbuf b;
         temp _ofs (Vlong (Int64.repr ofs)); temp _htxbuf hb)
       SEP (h1m h q' nx ec ep' es'; htxp HB hb dst d' f'; ring b size l'; classes Ers gv; trashb gv size)).
    { forward. match goal with X : Int64.repr ret = _ |- _ => apply repr0_64 in X; [|rep_lia]; rename X into Er end.
      Exists (Int64.eq (Int64.repr ofs) Int64.zero). entailer!.
      split; [intros X; apply Int64.same_if_eq in X; apply repr0_64 in X; [auto|rep_lia]|destruct (Int64.eq _ _); reflexivity]. }
    { forward. Exists false. entailer!. }
    Intros b5. rename H2 into T5.
    forward_if (EX bb : bool, PROP (bb = true -> ret = 0 /\ ofs = 0 /\ q_state q' = MSize)
       LOCAL (temp _t'6 (Val.of_bool bb); temp _sz (Vlong (Int64.repr ret)); temp _total (Vlong (Int64.repr 0)); gvars gv; temp _h1m__1 h; temp _dsthtx dst; temp _srcbuf b;
         temp _ofs (Vlong (Int64.repr ofs)); temp _htxbuf hb)
       SEP (h1m h q' nx ec ep' es'; htxp HB hb dst d' f'; ring b size l'; classes Ers gv; trashb gv size)).
    { destruct b5; [|exfalso; match goal with X : _ <> Int.zero |- _ => apply X; reflexivity | X : _ = Int.one |- _ => discriminate X | X : typed_true _ _ |- _ => discriminate X end].
      destruct (T5 eq_refl) as (Er & Eo).
      replace (h1m h q' nx ec ep' es') with (data_at Ews t_h1m (h1mv q' nx ec ep' es') h) by reflexivity. unfold h1mv at 1.
      forward. sep_apply (h1mv_fold h q' nx ec ep' es').
      forward. Exists (match q_state q' with MSize => true | _ => false end). entailer!.
      destruct (q_state q') as [kk| | | | |]; [exfalso; exact (N1 kk eq_refl)|..]; (split; [intros X; first [discriminate X|auto]|reflexivity]). }
    { forward. Exists false. entailer!. }
    Intros b6. rename H2 into T6. clear b5 T5.
    forward_if (EX bb : bool, PROP (bb = true -> ret = 0 /\ ofs = 0 /\ q_state q' = MSize)
       LOCAL (temp _t'7 (Val.of_bool bb); temp _sz (Vlong (Int64.repr ret)); temp _total (Vlong (Int64.repr 0)); gvars gv; temp _h1m__1 h; temp _dsthtx dst; temp _srcbuf b;
         temp _ofs (Vlong (Int64.repr ofs)); temp _htxbuf hb)
       SEP (h1m h q' nx ec ep' es'; htxp HB hb dst d' f'; ring b size l'; classes Ers gv; trashb gv size)).
    { destruct b6; [|exfalso; match goal with X : _ <> Int.zero |- _ => apply X; reflexivity | X : _ = Int.one |- _ => discriminate X | X : typed_true _ _ |- _ => discriminate X end].
      forward_call (b, size, l'). Intros rm. forward. Exists (Int64.eq rm Int64.zero). entailer!. destruct (Int64.eq rm Int64.zero); reflexivity. }
    { forward. Exists false. entailer!. }
    Intros b7. rename H2 into T7. clear b6 T6.
    forward_if (PROP (True) LOCAL (temp _sz (Vlong (Int64.repr ret)); temp _total (Vlong (Int64.repr 0)))
       SEP (h1m h q' nx ec ep' es'; htxp HB hb dst d' f'; ring b size l'; classes Ers gv; trashb gv size)).
    { destruct b7; [|exfalso; match goal with X : _ <> Int.zero |- _ => apply X; reflexivity | X : _ = Int.one |- _ => discriminate X | X : typed_true _ _ |- _ => discriminate X end].
      destruct (T7 eq_refl) as (Er & Eo & Sz). subst ofs ret.
      unfold htxp at 1. Intros p. forward. forward. forward. forward.
      replace (h1m h q' nx ec ep' es') with (data_at Ews t_h1m (h1mv q' nx ec ep' es') h) by reflexivity. unfold h1mv at 1.
      forward. forward. forward.
      assert (Fg : flagged (Int.or f' (Int.repr 1))).
      { unfold flagged. change (Int.repr 1) with Int.one. rewrite Int.and_commut, Int.and_or_distrib, (Int.and_idem Int.one).
        destruct (q_err q') as [(s, p0)|]; destruct E1 as (_ & Fl & _); unfold flagged, clean in Fl; rewrite (Int.and_commut Int.one f'), Fl; reflexivity. }
      forward.
      assert (Dp : exists e, data_post C e 0 ev q' (Int.or f' (Int.repr 1)) ep es (Vint (Int.repr 0)) (Vint (Int.repr (zst (q_state q')))) 0 d d').
      { rewrite Sz. destruct (q_err q') as [(s, p0)|] eqn:Eq'.
        - exists BErr. exists s, p0. pose proof (run_err_state C q ev q' (proj1 R1) He s p0 Eq') as Es. rewrite Sz in Es. subst s.
          rewrite Eq'. auto 10.
        - exists BLimit. destruct E1 as (Eu & _). specialize (S1 eq_refl). pose proof (wait_msize C q' S1 Sz) as Wz. unfold data_post. rewrite <- Eu.
          repeat split; auto. }
      destruct Dp as (e & Dp).
      Exists 0 e ev q' l' d' (Int.or f' (Int.repr 1)) (Vint (Int.repr 0)) (Vint (Int.repr (zst (q_state q')))).
      unfold htxp. Exists p. unfold h1m. entailer!. }
    { forward. entailer!. }
    forward. 
    assert (Dp : exists e, data_post C e ofs ev q' f' ep es ep' es' ret d d').
    { destruct (q_err q') as [(s, p0)|] eqn:Eq'.
      - exists BErr. exists s, p0. destruct E1 as (A1 & A2 & A3 & A4). rewrite Eq'. auto 10.
      - exists BOk. destruct E1 as (A1 & A2 & A3 & A4). unfold data_post. rewrite Eq'. auto 12. }
    destruct Dp as (e & Dp). Exists ret e ev q' l' d' f' ep' es'. entailer!. }
  Intros ret e ev q' l' d' f' ep' es'. forward. Exists ret e ev q' l' d' f' ep' es'. entailer!.
Qed.
End Data.
