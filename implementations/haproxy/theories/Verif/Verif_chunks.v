(** * [h1_parse_msg_chunks]: the loop over the chunks of the buffer

    Each round calls the loop for contiguous chunks (assumed,
    [full_contig_spec]) and then [h1_parse_chunk] ([Verif_chunk]). *)
Require Import VST.floyd.proofauto.
Require Import FvHap.Clight.hap_chunk_nogoto.
Require Import FvHap.Verif.Specs FvHap.Verif.ExtLemmas FvHap.Verif.Ring FvHap.Verif.BufSpecs FvHap.Verif.BodySpecs FvHap.Verif.Verif_buf FvHap.Verif.BodyLib.
Require HapFV.HapOct HapFV.HapChunk.
Require Import HapFV.HapState HapFV.HapBody.
Local Open Scope logic.

Section Chunks.
Variable HB : val -> val -> HapFV.HapOct.octs -> mpred.
Variable C : hstages.

Definition Gchunks : funspecs := [b_data_spec; full_contig_spec HB C; h1_parse_chunk_spec HB C; h1_parse_msg_chunks_spec HB C].

Lemma body_parse_msg_chunks : semax_body Vprog Gchunks f_h1_parse_msg_chunks (h1_parse_msg_chunks_spec HB C).
Proof.
  start_function. destruct H as (Ho & Hw & He & Hi & Hf & Hc). rename H0 into Hb, H1 into Hk.
  assert_PROP (Zlength l <= size /\ 2 * size <= Int.max_signed) as Hz by (sep_apply ring_len; entailer!).
  destruct Hz as (Hz1 & Hz2).
  pose proof (br_nil C q Hi) as R0.
  assert (B0 : BRep l l ofs (zlen (b_used [])) q) by (split; [reflexivity|]; change (zlen (b_used [])) with 0; rewrite Z.add_0_r; split; [lia|exact Hw]).
  forward. forward.
  set (Inv := fun (P : hapreq -> Prop) =>
    (EX ev : list hapev, EX q1 : hapreq, EX l1 : list byte, EX d1 : HapFV.HapOct.octs, EX f1 : int, EX m1 : int64,
     PROP (P q1; BodyRun C q ev q1; BRep l l1 ofs (zlen (b_used ev)) q1; q_err q1 = None; (q_curr q1 < 2 ^ 64)%N; clean f1; d1 = d ++ b_pay ev)
     LOCAL (temp _ofs (Vlong (Int64.repr (ofs + zlen (b_used ev)))); temp _total (Vlong (Int64.repr (zlen (b_used ev))));
            lvar _max tulong v_max; gvars gv; temp _h1m__1 h; temp _dsthtx dst; temp _srcbuf b; temp _htxbuf hb)
     SEP (h1m h q1 nx ec ep es; htxp HB hb dst d1 f1; ring b size l1; data_at Tsh tulong (Vlong m1) v_max; classes Ers gv; trashb gv size))%assert).
  set (Brk := (EX ev : list hapev, EX q' : hapreq, EX l' : list byte, EX d' : HapFV.HapOct.octs, EX f' : int, EX ep' : val, EX es' : val, EX ret : Z, EX m1 : int64,
    PROP (0 <= ret <= Zlength l; BodyRun C q ev q'; BRep l l' ofs (zlen (b_used ev)) q'; (q_curr q' < 2 ^ 64)%N;
          err_rep (q_err q') ofs (zlen (b_used ev)) f' ep es ep' es' ret; pay_rep (q_err q') d d' ev; q_err q' = None -> BStop C q')
    LOCAL (temp _total (Vlong (Int64.repr ret)); lvar _max tulong v_max; gvars gv)
    SEP (h1m h q' nx ec ep' es'; htxp HB hb dst d' f'; ring b size l'; data_at Tsh tulong (Vlong m1) v_max; classes Ers gv; trashb gv size))%assert).
  forward_loop (Inv is_body) break: Brk.
  { unfold Inv. Exists (@nil hapev) q l d f mx. change (zlen (b_used [])) with 0. rewrite Z.add_0_r. entailer!. 
    cbn. rewrite app_nil_r. reflexivity. }
  2: { unfold Brk. Intros ev q' l' d' f' ep' es' ret m1. forward. Exists ret ev q' l' d' f' ep' es'. entailer!. }
  unfold Inv at 1. Intros ev q1 l1 d1 f1 m1.
  rename H into Hb1, H0 into R1, H1 into B1, H2 into He1, H3 into Hc1, H4 into Hf1, H5 into Hd1.
  pose proof B1 as (L1 & O1 & W1). pose proof (zlen_nn (b_used ev)) as Nu. pose proof R1 as (_ & _ & I1 & _ & _ & (F1 & _)).
  assert (Hk1 : hflag F_CHNK (q_flags q1) = true) by (rewrite F1; exact Hk).
  unfold ring at 1. Intros area head cv. unfold ringat. Intros. forward_call (b, size, area, Zlength l1, head). sep_apply ring_fold.
  forward_if.
  2: { forward. unfold Brk. Exists ev q1 l1 d1 f1 ep es (zlen (b_used ev)) m1. entailer!.
       unfold err_rep. rewrite He1. split; [auto|]. intros _. apply (empty_stop C l1 (ofs + zlen (b_used ev)) q1 ltac:(lia) W1 He1 I1 Hk1 (or_introl Hb1)). }
  match goal with X : at_ring _ _ _ _ |- _ => clear X end. clear area head cv.
  set (Inv0 := (EX ev : list hapev, EX q1 : hapreq, EX l1 : list byte, EX d1 : HapFV.HapOct.octs, EX f1 : int, EX m1 : int64,
     PROP (is_part q1; BodyRun C q ev q1; BRep l l1 ofs (zlen (b_used ev)) q1; q_err q1 = None; (q_curr q1 < 2 ^ 64)%N; clean f1; d1 = d ++ b_pay ev)
     LOCAL (temp _ret (Vlong (Int64.repr 0)); temp _ofs (Vlong (Int64.repr (ofs + zlen (b_used ev)))); temp _total (Vlong (Int64.repr (zlen (b_used ev))));
            lvar _max tulong v_max; gvars gv; temp _h1m__1 h; temp _dsthtx dst; temp _srcbuf b; temp _htxbuf hb)
     SEP (h1m h q1 nx ec ep es; htxp HB hb dst d1 f1; ring b size l1; data_at Tsh tulong (Vlong m1) v_max; classes Ers gv; trashb gv size))%assert).
  forward.
  replace (h1m h q1 nx ec ep es) with (data_at Ews t_h1m (h1mv q1 nx ec ep es) h) by reflexivity. unfold h1mv at 1.
  forward. { entailer!. apply part_uchar. left; exact Hb1. }
  forward_if Inv0.
  { assert (Sq : q_state q1 = MSize) by (destruct Hb1 as [E|[E|E]]; rewrite E in *; auto; match goal with X : _ = _ |- _ => discriminate X end).
    sep_apply (h1mv_fold h q1 nx ec ep es).
    assert (Pre : BPre l1 (ofs + zlen (b_used ev)) q1 f1) by (repeat split; auto; lia).
    forward_call (h, dst, b, ofs + zlen (b_used ev), v_max, hb, size, l1, q1, nx, ec, ep, es, d1, f1, m1, Tsh, gv).
    Intros ret. unfold chunk_post. Intros ev2 q2 l2 d2 f2 ep2 es2 m2.
    match goal with X : BodyRun C q1 ev2 q2 |- _ => rename X into R2 end. match goal with X : BRep _ _ _ _ q2 |- _ => rename X into B2 end.
    match goal with X : err_rep _ _ _ _ _ _ _ _ _ |- _ => rename X into E2 end. match goal with X : pay_rep _ _ _ _ |- _ => rename X into P2 end.
    match goal with X : (q_curr q2 < _)%N |- _ => rename X into Hc2 end. match goal with X : _ -> _ \/ _ |- _ => rename X into S2 end.
    pose proof (br_app C _ _ _ _ _ R1 R2) as R12. pose proof (brep_trans _ _ _ _ _ _ _ _ B1 B2) as B12. rewrite <- zlen_app in B12.
    pose proof (pay_rep_trans _ _ _ _ _ _ Hd1 P2) as P12.
    pose proof (err_rep_trans _ _ _ _ _ _ _ _ _ _ E2) as E12. rewrite <- zlen_app in E12.
    destruct (q_err q2) as [(s, p)|] eqn:Eq2.
    - destruct E2 as (-> & Fl & Ees & Eep). unfold htxp at 1. Intros p2.
      forward_if (temp _t'3 (Vint (Int.repr 1))); [forward; forward; forward; entailer!; unfold flagged in Fl; change (Int.repr 1) with Int.one; rewrite Fl; reflexivity|exfalso; match goal with X : _ <> _ |- _ => apply X; reflexivity end|].
      forward_if; [|exfalso; match goal with X : _ = Int.zero |- _ => discriminate X end].
      sep_apply (htxp_fold HB hb dst p2 d2 f2).
      forward. forward. unfold Brk. Exists (ev ++ ev2) q2 l2 d2 f2 ep2 es2 0 m2. rewrite Eq2. entailer!.
    - destruct E2 as (-> & Fl & -> & ->). specialize (S2 eq_refl).
      unfold htxp at 1. Intros p2.
      forward_if (temp _t'3 (Vint (Int.repr 0))); [forward; forward; forward; entailer!; unfold clean in Fl; change (Int.repr 1) with Int.one; rewrite Fl; reflexivity|forward; entailer!|].
      forward_if; [exfalso; match goal with X : _ <> Int.zero |- _ => apply X; reflexivity end|].
      sep_apply (htxp_fold HB hb dst p2 d2 f2).
      forward. forward. forward. unfold Inv0. Exists (ev ++ ev2) q2 l2 d2 f2 m2. rewrite !zlen_app. entailer!.
      { split; [unfold is_part, is_body; tauto|]. split; [rewrite <- zlen_app; exact B12|rewrite Z.add_assoc; reflexivity]. } }
  { sep_apply (h1mv_fold h q1 nx ec ep es). forward. unfold Inv0. Exists ev q1 l1 d1 f1 m1. entailer!. left; exact Hb1. }
  unfold Inv0 at 1. clear Inv0 ev q1 l1 d1 f1 m1 Hb1 R1 B1 He1 Hc1 Hf1 Hd1 L1 O1 W1 Nu I1 F1 Hk1 H0. Intros ev q1 l1 d1 f1 m1.
  rename H into Hb1, H0 into R1, H1 into B1, H2 into He1, H3 into Hc1, H4 into Hf1, H5 into Hd1.
  pose proof B1 as (L1 & O1 & W1). pose proof (zlen_nn (b_used ev)) as Nu. pose proof R1 as (_ & _ & I1 & _ & _ & (F1 & _)).
  assert (Hk1 : hflag F_CHNK (q_flags q1) = true) by (rewrite F1; exact Hk).
  replace (h1m h q1 nx ec ep es) with (data_at Ews t_h1m (h1mv q1 nx ec ep es) h) by reflexivity. unfold h1mv at 1.
  forward. { entailer!. apply part_uchar. exact Hb1. }
  forward_if (EX bb : bool, PROP (if bb then is_body q1 else BStop C q1)
     LOCAL (temp _t'5 (Val.of_bool bb); temp _ret (Vlong (Int64.repr 0)); temp _ofs (Vlong (Int64.repr (ofs + zlen (b_used ev)))); temp _total (Vlong (Int64.repr (zlen (b_used ev))));
            lvar _max tulong v_max; gvars gv; temp _h1m__1 h; temp _dsthtx dst; temp _srcbuf b; temp _htxbuf hb)
     SEP (h1m h q1 nx ec ep es; htxp HB hb dst d1 f1; ring b size l1; data_at Tsh tulong (Vlong m1) v_max; classes Ers gv; trashb gv size)).
  { sep_apply (h1mv_fold h q1 nx ec ep es).
    assert (Bd : is_body q1).
    { destruct Hb1 as [X|X]; [exact X|]. exfalso. rewrite X in *. match goal with Y : Int.signed _ < _ |- _ => change (zst MTlr) with 29 in Y; rewrite Int.signed_repr in Y by rep_lia; lia | Y : zst MTlr < _ |- _ => cbn in Y; lia end. }
    unfold ring at 1. Intros area head cv. unfold ringat. Intros. forward_call (b, size, area, Zlength l1, head). sep_apply ring_fold.
    forward. Exists (if zlt (ofs + zlen (b_used ev)) (Zlength l1) then true else false). entailer!.
    { split.
      - destruct (zlt _ _); [exact Bd|]. apply (empty_stop C l1 (ofs + zlen (b_used ev)) q1 ltac:(lia) W1 He1 I1 Hk1 Hb1).
      - unfold Int64.cmpu, Int64.ltu. rewrite ?Int64.unsigned_repr by rep_lia. destruct (zlt (ofs + zlen (b_used ev)) (Zlength l1)); reflexivity. }
    }
  { sep_apply (h1mv_fold h q1 nx ec ep es). forward. Exists false. entailer!.
    destruct Hb1 as [[X|[X|X]]|X]; [exfalso..|right; right; left; exact X]; rewrite X in *;
      match goal with Y : _ >= _ |- _ => cbn in Y; try rewrite Int.signed_repr in Y by rep_lia; lia end. }
  Intros bb. rename H into Hbb.
  (* after the second call *)
  forward_if (EX ev : list hapev, EX q' : hapreq, EX l' : list byte, EX d' : HapFV.HapOct.octs, EX f' : int, EX ep' : val, EX es' : val, EX r : Z, EX tot : Z, EX ret : Z, EX m1 : int64,
    PROP (0 <= r <= Zlength l; BodyRun C q ev q'; BRep l l' ofs (zlen (b_used ev)) q'; (q_curr q' < 2 ^ 64)%N;
          err_rep (q_err q') ofs (zlen (b_used ev)) f' ep es ep' es' ret; pay_rep (q_err q') d d' ev;
          match q_err q' with None => tot = zlen (b_used ev) /\ (BStop C q' \/ q_state q' = MSize /\ 0 < r) | Some _ => r = 0 end)
    LOCAL (temp _ret (Vlong (Int64.repr r)); temp _ofs (Vlong (Int64.repr (ofs + tot))); temp _total (Vlong (Int64.repr tot));
           lvar _max tulong v_max; gvars gv; temp _h1m__1 h; temp _dsthtx dst; temp _srcbuf b; temp _htxbuf hb)
    SEP (h1m h q' nx ec ep' es'; htxp HB hb dst d' f'; ring b size l'; data_at Tsh tulong (Vlong m1) v_max; classes Ers gv; trashb gv size)).
  { destruct bb; [|exfalso; match goal with X : _ <> Int.zero |- _ => apply X; reflexivity | X : _ = Int.one |- _ => discriminate X | X : typed_true _ _ |- _ => discriminate X end].
    assert (Pre : BPre l1 (ofs + zlen (b_used ev)) q1 f1) by (repeat split; auto; lia).
    forward_call (h, dst, b, ofs + zlen (b_used ev), v_max, hb, size, l1, q1, nx, ec, ep, es, d1, f1, m1, Tsh, gv).
    Intros ret. unfold chunk_post. Intros ev2 q2 l2 d2 f2 ep2 es2 m2.
    match goal with X : BodyRun C q1 ev2 q2 |- _ => rename X into R2 end. match goal with X : BRep _ _ _ _ q2 |- _ => rename X into B2 end.
    match goal with X : err_rep _ _ _ _ _ _ _ _ _ |- _ => rename X into E2 end. match goal with X : pay_rep _ _ _ _ |- _ => rename X into P2 end.
    match goal with X : (q_curr q2 < _)%N |- _ => rename X into Hc2 end. match goal with X : _ -> _ \/ _ |- _ => rename X into S2 end.
    match goal with X : 0 <= ret <= _ |- _ => rename X into Hret end.
    pose proof (br_app C _ _ _ _ _ R1 R2) as R12. pose proof (brep_trans _ _ _ _ _ _ _ _ B1 B2) as B12. rewrite <- zlen_app in B12.
    pose proof (pay_rep_trans _ _ _ _ _ _ Hd1 P2) as P12.
    pose proof (err_rep_trans _ _ _ _ _ _ _ _ _ _ E2) as E12. rewrite <- zlen_app in E12.
    forward. forward.
    Exists (ev ++ ev2) q2 l2 d2 f2 ep2 es2 ret (zlen (b_used ev) + ret) (match q_err q2 with None => zlen (b_used ev) + ret | Some _ => 0 end) m2.
    assert (Last : match q_err q2 with None => zlen (b_used ev) + ret = zlen (b_used (ev ++ ev2)) /\ (BStop C q2 \/ q_state q2 = MSize /\ 0 < ret) | Some _ => ret = 0 end).
    { destruct (q_err q2) as [(s, p)|] eqn:Eq2; destruct E2 as (Er & _); [exact Er|]. rewrite zlen_app, Er. split; [reflexivity|rewrite <- Er; exact (S2 eq_refl)]. }
    entailer!. rewrite Z.add_assoc. reflexivity. }
  { destruct bb; [exfalso; match goal with X : _ = Int.zero |- _ => discriminate X | X : typed_false _ _ |- _ => discriminate X end|].
    forward. Exists ev q1 l1 d1 f1 ep es 0 (zlen (b_used ev)) (zlen (b_used ev)) m1. rewrite He1. entailer!.
    unfold err_rep, pay_rep. auto 10. }
  clear ev q1 l1 d1 f1 m1 Hb1 R1 B1 He1 Hc1 Hf1 Hd1 L1 O1 W1 Nu I1 F1 Hk1 bb Hbb. Intros ev q1 l1 d1 f1 ep1 es1 r tot ret m1.
  match goal with X : 0 <= r <= _ |- _ => rename X into Hr end.
  match goal with X : BodyRun C q ev q1 |- _ => rename X into R1 end. match goal with X : BRep _ _ _ _ q1 |- _ => rename X into B1 end.
  match goal with X : err_rep _ _ _ _ _ _ _ _ _ |- _ => rename X into E1 end. match goal with X : pay_rep _ _ _ _ |- _ => rename X into P1 end.
  match goal with X : (q_curr q1 < _)%N |- _ => rename X into Hc1 end. match goal with X : match _ with None => _ | _ => _ end |- _ => rename X into S1 end.
  pose proof (past_uchar C q ev q1 R1 Hb) as Tc. pose proof (zlen_nn (b_used ev)) as Nu. pose proof B1 as (L1 & O1 & W1).
  forward_if (EX bb : bool, PROP (if bb then q_err q1 = None -> BStop C q1 else 0 < r /\ q_state q1 = MSize)
     LOCAL (temp _t'7 (Val.of_bool bb); temp _ofs (Vlong (Int64.repr (ofs + tot))); temp _total (Vlong (Int64.repr tot));
           lvar _max tulong v_max; gvars gv; temp _h1m__1 h; temp _dsthtx dst; temp _srcbuf b; temp _htxbuf hb)
     SEP (h1m h q1 nx ec ep1 es1; htxp HB hb dst d1 f1; ring b size l1; data_at Tsh tulong (Vlong m1) v_max; classes Ers gv; trashb gv size)).
  { match goal with X : Int64.repr r = _ |- _ => apply repr0_64 in X; [|rep_lia]; rename X into Rz end.
    assert (Bs : q_err q1 = None -> BStop C q1) by (intros En; rewrite En in S1; destruct S1 as (_ & [S1|(_ & X)]); [exact S1|exfalso; lia]).
    forward. Exists true. entailer!. }
  { replace (h1m h q1 nx ec ep1 es1) with (data_at Ews t_h1m (h1mv q1 nx ec ep1 es1) h) by reflexivity. unfold h1mv at 1.
    forward.
    sep_apply (h1mv_fold h q1 nx ec ep1 es1).
    assert (Rp : 0 < r) by (destruct (Z.eq_dec r 0) as [->|]; [exfalso; match goal with X : Int64.repr 0 <> _ |- _ => apply X; reflexivity end|lia]).
    forward. destruct (q_err q1) as [(s, p)|] eqn:Eq1; [exfalso; lia|]. destruct S1 as (St & S1).
    destruct S1 as [S1|(S1 & _)].
    - destruct (q_state q1) eqn:Sq; [exfalso; exact (run_past C q ev q1 (proj1 R1) ltac:(intros kk; destruct Hb as [E|[E|E]]; rewrite E; discriminate) _ Sq)|..].
      1: { Exists false. entailer!. }
      all: Exists true; entailer!; auto.
    - rewrite S1. Exists false. entailer!. }
  Intros bb. rename H into Hbb.
  forward_if.
  { destruct bb; [|exfalso; match goal with X : _ <> Int.zero |- _ => apply X; reflexivity | X : _ = Int.one |- _ => discriminate X | X : typed_true _ _ |- _ => discriminate X end].
    unfold htxp at 1. Intros p2. forward. forward.
    forward_if (temp _total (Vlong (Int64.repr ret))).
    { destruct (q_err q1) as [(s, p)|]; destruct E1 as (Er & Fl & _).
      - forward. entailer!.
      - exfalso. unfold clean in Fl. match goal with X : Int.and f1 _ <> _ |- _ => apply X; exact Fl end. }
    { destruct (q_err q1) as [(s, p)|]; destruct E1 as (Er & Fl & _).
      - exfalso. unfold flagged in Fl. match goal with X : Int.and f1 _ = _ |- _ => change (Int.repr 1) with Int.one in X; rewrite Fl in X; discriminate X end.
      - forward. destruct S1 as (-> & _). entailer!. }
    sep_apply (htxp_fold HB hb dst p2 d1 f1).
    forward. unfold Brk. Exists ev q1 l1 d1 f1 ep1 es1 ret m1. entailer!.
    destruct (q_err q1) as [(s, p)|]; destruct E1 as (Er & _); lia. }
  { destruct bb; [exfalso; match goal with X : _ = Int.zero |- _ => discriminate X | X : typed_false _ _ |- _ => discriminate X end|].
    forward. destruct Hbb as (Rp & Sq). destruct (q_err q1) as [(s, p)|] eqn:Eq1; [exfalso; lia|]. destruct S1 as (-> & _).
    destruct E1 as (_ & Fl & -> & ->).
    unfold Inv. Exists ev q1 l1 d1 f1 m1. entailer!. left; exact Sq. }
Qed.
End Chunks.
