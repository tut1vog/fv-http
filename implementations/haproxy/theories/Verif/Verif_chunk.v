(** * [h1_parse_chunk]: size line, data and CRLF of one chunk

    One call is a finite run of [HStage] ([BodyRun]).  The three parts of
    the function are joined by one assertion, [J]. *)
Require Import VST.floyd.proofauto.
Require Import FvHap.Clight.hap_chunk_nogoto.
Require Import FvHap.Verif.Specs FvHap.Verif.ExtLemmas FvHap.Verif.Ring FvHap.Verif.BufSpecs FvHap.Verif.BodySpecs FvHap.Verif.Verif_buf FvHap.Verif.BodyLib.
Require HapFV.HapOct HapFV.HapChunk.
Require Import HapFV.HapState HapFV.HapBody.
Local Open Scope logic.

(** What is known when a part of the function ends: which part comes next
    ([st]), and the last return value [r]. *)
Definition jcase (C : hstages) (st r used : Z) (q : hapreq) : Prop :=
  (st = 2 /\ 0 <= r /\ q_state q = MData) \/
  (st = 1 /\ 0 <= r /\ q_state q = MCrlf) \/
  (st = 0 /\ r < 0 /\ exists s, (s = MSize \/ s = MCrlf) /\ q_state q = s /\
     BodyRun C q [EvErr s 0] (q_set q s (q_curr q) (q_body q) (Some (s, 0%nat)) (q_buf q) (q_data q))) \/
  (st = 0 /\ 0 <= r /\ (BStop C q \/ q_state q = MSize /\ 0 < used)).

Section Chunk.
Variable HB : val -> val -> HapFV.HapOct.octs -> mpred.

Variable C : hstages.

Definition Gchunk : funspecs := [b_data_spec; h1_parse_chunk_size_spec; h1_skip_chunk_crlf_spec;
  htx_used_space_spec HB; h1_copy_msg_data_spec HB; h1_parse_chunk_spec HB C].

Lemma body_parse_chunk : semax_body Vprog Gchunk f_h1_parse_chunk (h1_parse_chunk_spec HB C).
Proof.
  start_function. destruct H as (Ho & Hw & He & Hi & Hf & Hc). rename H0 into Hb, H1 into Hk.
  assert_PROP (Zlength l <= size /\ 2 * size <= Int.max_signed) as Hz by (sep_apply ring_len; entailer!).
  destruct Hz as (Hz1 & Hz2).
  forward. forward. forward.
  set (J := fun P : Z -> Prop =>
    (EX ev : list hapev, EX q1 : hapreq, EX l1 : list byte, EX d1 : HapFV.HapOct.octs, EX f1 : int, EX r : Z, EX st : Z, EX m1 : int64, EX vz : val,
     PROP (P st; BodyRun C q ev q1; BRep l l1 ofs (zlen (b_used ev)) q1; q_err q1 = None; (q_curr q1 < 2 ^ 64)%N; clean f1;
           d1 = d ++ b_pay ev; Int.min_signed <= r <= Int.max_signed; jcase C st r (zlen (b_used ev)) q1)
     LOCAL (temp _step (Vint (Int.repr st)); temp _ret (Vint (Int.repr r)); temp _ofs (Vlong (Int64.repr (ofs + zlen (b_used ev))));
            temp _total (Vlong (Int64.repr (zlen (b_used ev)))); temp _lmax (Vlong m1); lvar _chksz tulong v_chksz; gvars gv;
            temp _h1m__1 h; temp _dsthtx dst; temp _srcbuf b; temp _max mxp; temp _htxbuf hb)
     SEP (h1m h q1 nx ec ep es; htxp HB hb dst d1 f1; ring b size l1; data_at shm tulong (Vlong mx) mxp; classes Ers gv; trashb gv size;
          data_at Tsh tulong vz v_chksz))%assert).
  set (J3 := 
    (EX ev : list hapev, EX q1 : hapreq, EX l1 : list byte, EX d1 : HapFV.HapOct.octs, EX f1 : int, EX r : Z, EX m1 : int64, EX vz : val,
     PROP (BodyRun C q ev q1; BRep l l1 ofs (zlen (b_used ev)) q1; q_err q1 = None; (q_curr q1 < 2 ^ 64)%N; clean f1;
           d1 = d ++ b_pay ev; Int.min_signed <= r <= Int.max_signed; jcase C 0 r (zlen (b_used ev)) q1)
     LOCAL (temp _ret (Vint (Int.repr r)); temp _ofs (Vlong (Int64.repr (ofs + zlen (b_used ev))));
            temp _total (Vlong (Int64.repr (zlen (b_used ev)))); temp _lmax (Vlong m1); lvar _chksz tulong v_chksz; gvars gv;
            temp _h1m__1 h; temp _dsthtx dst; temp _srcbuf b; temp _max mxp; temp _htxbuf hb)
     SEP (h1m h q1 nx ec ep es; htxp HB hb dst d1 f1; ring b size l1; data_at shm tulong (Vlong mx) mxp; classes Ers gv; trashb gv size;
          data_at Tsh tulong vz v_chksz))%assert).
  pose proof (br_nil C q Hi) as R0.
  assert (B0 : BRep l l ofs (zlen (b_used [])) q) by (split; [reflexivity|]; change (zlen (b_used [])) with 0; rewrite Z.add_0_r; split; [lia|exact Hw]).
  assert (Tc : tc_val tuchar (Vint (Int.repr (zst (q_state q))))) by (destruct Hb as [E|[E|E]]; rewrite E; simpl; rewrite Int.unsigned_repr; rep_lia).
  unfold h1m at 1. forward.
  forward_if (J (fun st => 0 <= st <= 2)).
  { assert (Sq : q_state q = MData) by (destruct Hb as [E|[E|E]]; rewrite E in *; auto; match goal with X : _ = _ |- _ => discriminate X end).
    forward. unfold J. Exists (@nil hapev) q l d f 0 2 mx (default_val tulong). unfold h1m. entailer!.
    split; [cbn; rewrite app_nil_r; reflexivity|]. left. split; [reflexivity|split; [lia|exact Sq]]. }
  { forward. forward_if.
    { assert (Sq : q_state q = MCrlf) by (destruct Hb as [E|[E|E]]; rewrite E in *; auto; match goal with X : _ = _ |- _ => discriminate X end).
      forward. unfold J. Exists (@nil hapev) q l d f 0 1 mx (default_val tulong). unfold h1m. entailer!.
      split; [cbn; rewrite app_nil_r; reflexivity|]. right; left. split; [reflexivity|split; [lia|exact Sq]]. }
    assert (Sq : q_state q = MSize) by (destruct Hb as [E|[E|E]]; rewrite E in *; auto; exfalso; match goal with X : _ <> _ |- _ => apply X; reflexivity end).
    forward. forward_if; [|exfalso; rewrite Sq in *; match goal with X : _ <> _ |- _ => apply X; reflexivity end].
    forward. unfold ring. Intros area head cv. unfold ringat. Intros.
    forward_call (b, size, area, Zlength l, head). sep_apply ring_fold.
    forward_call (b, size, l, ofs, v_chksz, gv, Tsh).
    { entailer!. simpl. rewrite !repr_zmod. reflexivity. }
    Intros vret. destruct vret as ((r, n), v). cbn [fst snd] in *.
    match goal with X : HapFV.HapChunk.SizeRet _ _ _ |- _ => rename X into Sr end.
    fold (W l ofs) in Sr. rewrite Hw in Sr.
    match goal with X : 0 < r -> _ |- _ => rename X into Sv end.
    forward.
    forward_if.
    - destruct (HapFV.HapChunk.size_ret_ok _ _ _ Sr ltac:(lia)) as (Hr3 & Hn52 & _). rewrite (Sv ltac:(lia)). clear Sv v.
      pose proof (br_size C q r n He Sq Sr ltac:(lia)) as R1.
      set (q1 := q_set q _ _ _ _ _ _) in R1.
      assert (U1 : zlen (b_used [EvSize (firstn (Z.to_nat r) (q_buf q)) n]) = r) by (apply zlen_first; rewrite Zlength_correct; lia).
      pose proof (brep_app C l l l ofs 0 q _ q1 ltac:(lia) ltac:(lia) B0 R1 eq_refl eq_refl) as B1. rewrite U1, Z.add_0_l in B1.
      assert (Hn64 : (n < 2 ^ 64)%N) by (eapply N.lt_trans; [exact Hn52|reflexivity]).
      forward. rewrite Sq.
      destruct (N.eqb_spec n 0) as [En|En].
      + subst n. forward_if (temp _t'3 (Vint (Int.repr 29))); [forward; entailer!|exfalso; match goal with X : _ <> _ |- _ => apply X; reflexivity end|].
        forward. forward. forward. forward. forward. forward. forward. forward. forward.
        forward_if; [exfalso; match goal with X : _ <> _ |- _ => apply X; reflexivity end|].
        forward. unfold J. Exists [EvSize (firstn (Z.to_nat r) (q_buf q)) 0%N] q1 l d f r 0 mx (Vlong (Int64.repr 0)). rewrite U1.
        unfold h1m. entailer!.
        { split; [cbn; rewrite app_nil_r; reflexivity|]. right; right; right. split; [reflexivity|split; [lia|left; right; right; left; reflexivity]]. }
        subst q1. cbn [q_set q_state q_flags q_curr q_body zst]. rewrite N.add_0_r. apply derives_refl.
      + forward_if (temp _t'3 (Vint (Int.repr 27))).
        { exfalso. match goal with X : Int64.repr _ = Int64.zero |- _ => apply (f_equal Int64.unsigned) in X; rewrite Int64.unsigned_repr in X by rep_lia; change (Int64.unsigned Int64.zero) with 0 in X; lia end. }
        { forward. entailer!. }
        forward. forward. forward. forward. forward. forward. forward. forward. forward.
        forward_if.
        2: { exfalso. match goal with X : Int64.repr _ = Int64.zero |- _ => apply (f_equal Int64.unsigned) in X; rewrite Int64.unsigned_repr in X by rep_lia; change (Int64.unsigned Int64.zero) with 0 in X; lia end. }
        forward. forward. unfold J. Exists [EvSize (firstn (Z.to_nat r) (q_buf q)) n] q1 l d f r 2 mx (Vlong (Int64.repr (Z.of_N n))). rewrite U1.
        unfold h1m. entailer!.
        { split; [cbn; rewrite app_nil_r; reflexivity|]. left. split; [reflexivity|split; [lia|reflexivity]]. }
        subst q1. cbn [q_set q_state q_flags q_curr q_body zst]. rewrite N2Z.inj_add. apply derives_refl.
    - forward. unfold J. Exists (@nil hapev) q l d f r 0 mx v. unfold h1m. entailer!.
      split; [cbn; rewrite app_nil_r; reflexivity|]. destruct (Z.eq_dec r 0) as [->|Nr].
      + right; right; right. split; [reflexivity|split; [lia|left; exact (wait_size C q 0 n He Sq Sr eq_refl)]].
      + right; right; left. split; [reflexivity|split; [lia|exists MSize; split; [left; reflexivity|split; [exact Sq|exact (br_size_err0 C q r n Hi He Sq Sr ltac:(lia))]]]]. }
  unfold J at 1. clear R0 B0.  Intros ev q1 l1 d1 f1 r st m1 vz.
  forward_if (J (fun st => 0 <= st <= 1)).
  { subst st. destruct H7 as [(_ & Hr & Sq)|[(X & _)|[(X & _)|(X & _)]]]; [|discriminate X..].
    rename H0 into R1, H1 into B1, H2 into He1, H3 into Hc1, H4 into Hf1. clear H.
    pose proof B1 as (L1 & O1 & W1). pose proof (zlen_nn (b_used ev)) as Nu.
    assert (Hk1 : hflag F_CHNK (q_flags q1) = true) by (destruct R1 as (_ & _ & _ & _ & _ & F & _); rewrite F; exact Hk).
    assert (Cu : q_curr q1 <> 0%N) by (destruct R1 as (_ & _ & I1 & _); unfold BInv in I1; rewrite Sq in I1; exact (I1 Hk1)).
    remember (zlen (b_used ev)) as u eqn:Eu.
    forward. unfold htxp at 1. Intros p. forward. forward_call (p, f1, hb, d1). Intros us. forward.
    sep_apply (htxp_fold HB hb dst p d1 f1).
    unfold ring. Intros area head cv. unfold ringat. Intros. forward_call (b, size, area, Zlength l1, head). sep_apply ring_fold.
    forward_if (EX bb : bool, PROP (bb = false -> Zlength l1 <> (ofs + u)%Z)
      LOCAL (temp _t'9 (Val.of_bool bb); temp _used (Vlong (Int64.repr (Int.unsigned us))); temp _step (Vint (Int.repr 0)); temp _ret (Vint (Int.repr r));
         temp _ofs (Vlong (Int64.repr (ofs + u))); temp _total (Vlong (Int64.repr u)); temp _lmax (Vlong m1); lvar _chksz tulong v_chksz; gvars gv;
         temp _h1m__1 h; temp _dsthtx dst; temp _srcbuf b; temp _max mxp; temp _htxbuf hb)
      SEP (h1m h q1 nx ec ep es; htxp HB hb dst d1 f1; ring b size l1; data_at shm tulong (Vlong mx) mxp; classes Ers gv; trashb gv size;
          data_at Tsh tulong vz v_chksz)).
    { forward. Exists true. entailer!. }
    { forward. Exists (negb (Int64.ltu (Int64.repr 8) m1)). entailer!. change (sizeof (Tstruct _htx_blk noattr)) with 8. unfold Int64.cmpu. destruct (Int64.ltu _ _); reflexivity. }
    clear H. clear area head cv. Intros bb. rename H into Hbb.
    forward_if.
    - destruct bb; [exfalso; match goal with X : _ |- _ => discriminate X end|]. specialize (Hbb eq_refl).
      unfold ring. Intros area head cv. unfold ringat. Intros. forward_call (b, size, area, Zlength l1, head). sep_apply ring_fold. forward.
      match goal with X : at_ring _ _ _ _ |- _ => clear X end. clear area head cv.
      unfold h1m at 1. forward.
      assert (Zc : 0 <= Z.of_N (q_curr q1) <= Int64.max_unsigned) by (split; [lia|change Int64.max_unsigned with (Z.of_N (2 ^ 64) - 1); lia]).
      set (cnt := Z.min (Zlength l1 - (ofs + u)) (Z.of_N (q_curr q1))).
      assert (Hcnt : 0 <= cnt <= Zlength l1 - (ofs + u) /\ cnt <= Z.of_N (q_curr q1)) by (subst cnt; lia).
      forward_if (PROP () LOCAL (temp _sz (Vlong (Int64.repr cnt)); temp _used (Vlong (Int64.repr (Int.unsigned us))); temp _step (Vint (Int.repr 0)); temp _ret (Vint (Int.repr r));
         temp _ofs (Vlong (Int64.repr (ofs + u))); temp _total (Vlong (Int64.repr u)); temp _lmax (Vlong m1); lvar _chksz tulong v_chksz; gvars gv;
         temp _h1m__1 h; temp _dsthtx dst; temp _srcbuf b; temp _max mxp; temp _htxbuf hb)
        SEP (h1m h q1 nx ec ep es; htxp HB hb dst d1 f1; ring b size l1; data_at shm tulong (Vlong mx) mxp; classes Ers gv; trashb gv size;
          data_at Tsh tulong vz v_chksz)).
      { forward. unfold h1m. entailer!. unfold cnt. rewrite Z.min_r; [reflexivity|]. match goal with X : Int64.ltu _ _ = _ |- _ => first [apply ltu_inv64 in X|apply ltu_false_inv64 in X]; rewrite !Int64.unsigned_repr in X by rep_lia; lia end. }
      { forward. unfold h1m. entailer!. unfold cnt. rewrite Z.min_l; [reflexivity|]. match goal with X : Int64.ltu _ _ = _ |- _ => first [apply ltu_inv64 in X|apply ltu_false_inv64 in X]; rewrite !Int64.unsigned_repr in X by rep_lia; lia end. }
      clearbody cnt.
      forward_call (dst, b, hb, size, l1, ofs + u, cnt, m1, Int.repr 4, d1, f1).
      Intros vret. destruct vret as ((k, l2), f2). cbn [fst snd] in *.
      match goal with X : 0 <= k <= cnt |- _ => rename X into Kc end. match goal with X : clean f2 |- _ => rename X into Hf2 end.
      match goal with X : W l2 _ = _ |- _ => rename X into W2 end. match goal with X : Zlength l2 = _ |- _ => rename X into L2 end.
      unfold htxp at 1. Intros p2. forward. forward_call (p2, f2, hb, d1 ++ tobs (sublist (ofs + u) (ofs + u + k) l1)). Intros us2. forward.
      sep_apply (htxp_fold HB hb dst p2 (d1 ++ tobs (sublist (ofs + u) (ofs + u + k) l1)) f2).
      forward. forward. unfold h1m at 1. forward. forward. forward.
      rewrite sub64_repr, !add64_repr.
      destruct (Z.eq_dec k 0) as [K0|K0].
      + subst k. rewrite !Z.add_0_r, sublist_nil, Z.sub_0_r in *.
        forward_if; [exfalso; match goal with X : Int64.repr _ = _ |- _ => apply repr0_64 in X; [lia|exact Zc] end|].
        forward. unfold J. Exists ev q1 l2 (d1 ++ tobs []) f2 r 0 (Int64.sub m1 (Int64.sub (Int64.repr (Int.unsigned us2)) (Int64.repr (Int.unsigned us)))) vz.
        rewrite <- Eu. unfold h1m. entailer!.
        split; [split; [lia|split; [lia|congruence]]|]. split; [cbn; rewrite app_nil_r; reflexivity|].
        right; right; right. split; [reflexivity|split; [lia|left; exact (wait_data C q1 He1 Sq Cu)]].
      + assert (Lx : Z.of_nat (length (q_buf q1)) = Zlength l1 - (ofs + u)) by (rewrite <- W1, <- Zlength_correct, Zlength_W by lia; reflexivity).
        pose proof (br_data C q1 (Z.to_nat k) He1 Sq ltac:(lia) ltac:(lia) ltac:(lia)) as R2.
        rewrite tobs_first, W1 by lia.
        assert (U2 : zlen (b_used [EvData (firstn (Z.to_nat k) (q_buf q1))]) = k) by (apply zlen_first; rewrite Zlength_correct; lia).
        set (q2 := q_set q1 _ _ _ _ _ _) in R2.
        pose proof (brep_app C l l1 l2 ofs u q1 _ q2 ltac:(lia) Nu B1 R2 L2) as B2. rewrite U2 in B2. specialize (B2 W2).
        pose proof (br_app C _ _ _ _ _ R1 R2) as R12.
        assert (U12 : zlen (b_used (ev ++ [EvData (firstn (Z.to_nat k) (q_buf q1))])) = u + k) by (rewrite zlen_app, U2, <- Eu; reflexivity).
        assert (P12 : d1 ++ firstn (Z.to_nat k) (q_buf q1) = d ++ b_pay (ev ++ [EvData (firstn (Z.to_nat k) (q_buf q1))])).
        { rewrite pay_app, H5, <- app_assoc. cbn. rewrite app_nil_r. reflexivity. }
        assert (Fl : h1m h q2 nx ec ep es = data_at Ews t_h1m (Vint (Int.repr (if Z.eq_dec (Z.of_N (q_curr q1) - k) 0 then 28 else 27)),
          (Vint (Int.repr (Z.of_N (q_flags q1))), (Vlong (Int64.repr (Z.of_N (q_curr q1) - k)), (Vlong (Int64.repr (Z.of_N (q_body q1))), (nx, (ec, (ep, es))))))) h).
        { unfold h1m. subst q2. cbn [q_set q_state q_flags q_curr q_body]. rewrite Hk1.
          replace (Z.of_N (q_curr q1 - N.of_nat (Z.to_nat k))) with (Z.of_N (q_curr q1) - k) by lia.
          destruct (N.eqb_spec (q_curr q1 - N.of_nat (Z.to_nat k)) 0), (Z.eq_dec (Z.of_N (q_curr q1) - k) 0); try lia; reflexivity. }
        assert (S2 : q_state q2 = if Z.eq_dec (Z.of_N (q_curr q1) - k) 0 then MCrlf else MData).
        { subst q2. cbn [q_set q_state]. rewrite Hk1. destruct (N.eqb_spec (q_curr q1 - N.of_nat (Z.to_nat k)) 0), (Z.eq_dec (Z.of_N (q_curr q1) - k) 0); try lia; reflexivity. }
        assert (E2 : q_err q2 = None) by reflexivity.
        assert (C2 : q_curr q2 = (q_curr q1 - N.of_nat (Z.to_nat k))%N) by reflexivity.
        rewrite Sq. clearbody q2. rewrite <- Z.add_assoc.
        forward_if.
        * match goal with X : Int64.repr _ = _ |- _ => apply repr0_64 in X; [|lia]; rename X into Ec end.
          destruct (Z.eq_dec (Z.of_N (q_curr q1) - k) 0) as [_|N]; [|lia].
          forward. forward. unfold J. Exists (ev ++ [EvData (firstn (Z.to_nat k) (q_buf q1))]) q2 l2 (d1 ++ firstn (Z.to_nat k) (q_buf q1)) f2 r 1
            (Int64.sub m1 (Int64.sub (Int64.repr (Int.unsigned us2)) (Int64.repr (Int.unsigned us)))) vz.
          rewrite U12, Fl. entailer!.
          { right; left. split; [reflexivity|split; [lia|exact S2]]. }
        * match goal with X : Int64.repr _ <> _ |- _ => assert (Ec : Z.of_N (q_curr q1) - k <> 0) by (intro Y; apply X; rewrite Y; reflexivity) end.
          destruct (Z.eq_dec (Z.of_N (q_curr q1) - k) 0) as [N|_]; [lia|].
          forward. unfold J. Exists (ev ++ [EvData (firstn (Z.to_nat k) (q_buf q1))]) q2 l2 (d1 ++ firstn (Z.to_nat k) (q_buf q1)) f2 r 0
            (Int64.sub m1 (Int64.sub (Int64.repr (Int.unsigned us2)) (Int64.repr (Int.unsigned us)))) vz.
          rewrite U12, Fl. entailer!.
          { right; right; right. split; [reflexivity|split; [lia|left; apply (wait_data C q2 E2 S2); lia]]. }
    - forward. unfold J. Exists ev q1 l1 d1 f1 r 0 m1 vz. rewrite <- Eu. entailer!.
      right; right; right. split; [reflexivity|split; [lia|left; exact (wait_data C q1 He1 Sq Cu)]]. }
  { forward. unfold J. Exists ev q1 l1 d1 f1 r st m1 vz. entailer!. }
  unfold J at 1. clear ev q1 l1 d1 f1 r st m1 vz H H0 H1 H2 H3 H4 H5 H6 H7. Intros ev q1 l1 d1 f1 r st m1 vz.
  forward_if J3.
  { subst st. destruct H7 as [(X & _)|[(_ & Hr & Sq)|[(X & _)|(X & _)]]]; [discriminate X| |discriminate X..].
    rename H0 into R1, H1 into B1, H2 into He1, H3 into Hc1, H4 into Hf1. clear H.
    pose proof B1 as (L1 & O1 & W1). pose proof (zlen_nn (b_used ev)) as Nu. pose proof R1 as (_ & _ & I1 & _).
    remember (zlen (b_used ev)) as u eqn:Eu.
    unfold ring. Intros area head cv. unfold ringat. Intros. forward_call (b, size, area, Zlength l1, head).
    forward_call (b, size, area, head, cv, l1, ofs + u).
    { entailer!. simpl. rewrite !repr_zmod. reflexivity. }
    { unfold ringat. entailer!. }
    Intros r2. match goal with X : HapFV.HapChunk.CrlfRet _ _ |- _ => rename X into Cr end.
    fold (W l1 (ofs + u)) in Cr. rewrite W1 in Cr. sep_apply ringat_fold. 

    forward. forward_if.
    - assert (r2 = 2) as -> by (unfold HapFV.HapChunk.CrlfRet in Cr; destruct (HapFV.HapChunk.crlf_scan (q_buf q1)); lia).
      assert (Lx : Zlength (q_buf q1) = Zlength l1 - (ofs + u)) by (rewrite <- W1, Zlength_W by lia; reflexivity).
      pose proof (br_crlf C q1 2 I1 He1 Sq Cr ltac:(lia)) as R2.
      assert (U2 : zlen (b_used [EvCrlf (firstn (Z.to_nat 2) (q_buf q1))]) = 2) by (apply zlen_first; lia).
      set (q2 := q_set q1 _ _ _ _ _ _) in R2.
      pose proof (brep_app C l l1 l1 ofs u q1 _ q2 ltac:(lia) Nu B1 R2 eq_refl eq_refl) as B2. rewrite U2 in B2.
      pose proof (br_app C _ _ _ _ _ R1 R2) as R12.
      assert (U12 : zlen (b_used (ev ++ [EvCrlf (firstn (Z.to_nat 2) (q_buf q1))])) = u + 2) by (rewrite zlen_app, U2, <- Eu; reflexivity).
      forward. forward. unfold h1m at 1. forward.
      unfold J3. Exists (ev ++ [EvCrlf (firstn (Z.to_nat 2) (q_buf q1))]) q2 l1 d1 f1 2 m1 vz. rewrite U12, Z.add_assoc. unfold h1m. entailer!.
      { split; [rewrite pay_app; cbn; rewrite !app_nil_r; reflexivity|].
        right; right; right. split; [reflexivity|split; [lia|right; split; [reflexivity|lia]]]. }
      fix_trash.
    - forward. unfold J3. Exists ev q1 l1 d1 f1 r2 m1 vz. rewrite <- Eu. entailer!; [|fix_trash].
      destruct (Z.eq_dec r2 0) as [->|Nr].
      + right; right; right. split; [reflexivity|split; [lia|left; exact (wait_crlf C q1 0 He1 Sq Cr eq_refl)]].
      + right; right; left. split; [reflexivity|split; [lia|exists MCrlf; split; [right; reflexivity|split; [exact Sq|exact (br_crlf_err0 C q1 r2 I1 He1 Sq Cr ltac:(lia))]]]]. }
  { forward. unfold J3. Exists ev q1 l1 d1 f1 r m1 vz. replace st with 0 in * by lia. entailer!. }
  unfold J3 at 1. clear ev q1 l1 d1 f1 r st m1 vz H H0 H1 H2 H3 H4 H5 H6 H7. Intros ev q1 l1 d1 f1 r m1 vz.
  rename H into R1, H0 into B1, H1 into He1, H2 into Hc1, H3 into Hf1, H4 into Hd1, H5 into Hr, H6 into Hj.
  pose proof B1 as (L1 & O1 & W1). pose proof (zlen_nn (b_used ev)) as Nu.
  set (Q := fun ret q' => q_err q' = None -> BStop C q' \/ q_state q' = MSize /\ 0 < ret).
  forward_if (EX ev' : list hapev, EX q' : hapreq, EX d' : HapFV.HapOct.octs, EX f' : int, EX ep' : val, EX es' : val, EX ret : Z,
    PROP (0 <= ret <= Zlength l; BodyRun C q ev' q'; BRep l l1 ofs (zlen (b_used ev')) q'; (q_curr q' < 2 ^ 64)%N;
          err_rep (q_err q') ofs (zlen (b_used ev')) f' ep es ep' es' ret; pay_rep (q_err q') d d' ev'; Q ret q')
    LOCAL (temp _total (Vlong (Int64.repr ret)); temp _lmax (Vlong m1); lvar _chksz tulong v_chksz; gvars gv; temp _max mxp)
    SEP (h1m h q' nx ec ep' es'; htxp HB hb dst d' f'; ring b size l1; data_at shm tulong (Vlong mx) mxp; classes Ers gv; trashb gv size; data_at Tsh tulong vz v_chksz)).
  { destruct Hj as [(X & _)|[(X & _)|[(_ & _ & s & Sb & Ss & R2)|(_ & X & _)]]]; [discriminate X..| |exfalso; lia].
    set (q2 := q_set q1 _ _ _ _ _ _) in R2.
    pose proof (br_app C _ _ _ _ _ R1 R2) as R12.
    pose proof (brep_app C l l1 l1 ofs _ q1 _ q2 ltac:(lia) Nu B1 R2 eq_refl eq_refl) as B2.
    assert (U12 : zlen (b_used (ev ++ [EvErr s 0])) = zlen (b_used ev)) by (rewrite zlen_app; cbn; lia).
    change (zlen (b_used [EvErr s 0])) with 0 in B2. rewrite Z.add_0_r in B2.
    unfold htxp at 1. Intros p. forward. forward. forward. forward.
    replace (h1m h q1 nx ec ep es) with (data_at Ews t_h1m (Vint (Int.repr (zst s)), (Vint (Int.repr (Z.of_N (q_flags q1))),
      (Vlong (Int64.repr (Z.of_N (q_curr q1))), (Vlong (Int64.repr (Z.of_N (q_body q1))), (nx, (ec, (ep, es))))))) h) by (unfold h1m; rewrite Ss; reflexivity).
    forward. { entailer!. destruct Sb as [-> | ->]; simpl; rewrite Int.unsigned_repr; rep_lia. }
    forward. forward. forward.
    assert (Cq : (q_curr q2 < 2 ^ 64)%N) by exact Hc1.
    assert (Er : err_rep (q_err q2) ofs (zlen (b_used ev)) (Int.or f1 (Int.repr 1)) ep es (Vint (Int.repr (ofs + zlen (b_used ev)))) (Vint (Int.repr (zst s))) 0).
    { split; [reflexivity|]. split; [|split; [reflexivity|]].
      - unfold flagged, clean in *. rewrite Int.and_commut, Int.and_or_distrib, (Int.and_commut Int.one f1), Hf1. reflexivity.
      - change (Z.of_nat 0) with 0. rewrite Z.add_0_r. reflexivity. }
    assert (Pr : pay_rep (q_err q2) d d1 (ev ++ [EvErr s 0%nat])) by (intros X; discriminate X).
    assert (Qr : Q 0 q2) by (intros X; discriminate X).
    rewrite repr_zmod.
    assert (Fl : h1m h q2 nx ec (Vint (Int.repr (ofs + zlen (b_used ev)))) (Vint (Int.repr (zst s))) =
      data_at Ews t_h1m (Vint (Int.repr (zst s)), (Vint (Int.repr (Z.of_N (q_flags q1))), (Vlong (Int64.repr (Z.of_N (q_curr q1))),
        (Vlong (Int64.repr (Z.of_N (q_body q1))), (nx, (ec, (Vint (Int.repr (ofs + zlen (b_used ev))), Vint (Int.repr (zst s))))))))) h) by reflexivity.
    clearbody q2 Q.
    Exists (ev ++ [EvErr s 0%nat]) q2 d1 (Int.or f1 (Int.repr 1)) (Vint (Int.repr (ofs + zlen (b_used ev)))) (Vint (Int.repr (zst s))) 0.
    rewrite U12, Fl. unfold htxp. Exists p. entailer!. }
  { forward. destruct Hj as [(X & _)|[(X & _)|[(_ & X & _)|(_ & _ & Hs)]]]; [discriminate X..|exfalso; lia|].
    Exists ev q1 d1 f1 ep es (zlen (b_used ev)). entailer!.
    unfold err_rep, pay_rep, Q. rewrite He1. auto 10. }
  Intros ev' q' d' f' ep' es' ret. forward. forward.
  Exists ret. unfold chunk_post. Exists ev' q' l1 d' f' ep' es' m1. entailer!.
Qed.
End Chunk.
