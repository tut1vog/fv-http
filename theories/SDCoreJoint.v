(** * SD174 (file SDCoreJoint): the unified joint theorem

    [h2_joint_full], [h3_joint_full]: every H2 and H3 joint run (SD138,
    SD139) has [SDCore.ChainIntegrityFull] with the policy
    [EConf Dec (chain_spec ...)], hence no [ChainSmuggling] on its three
    hops.  This puts [SDChainInt.h2_joint_chain_integrity] and the
    lifecycle conjuncts of [SDTransJointH.h2_joint_e2e] into one
    statement over the same run.  [h2_joint_full_nonvacuous],
    [h3_joint_full_nonvacuous]: on the two runs of SD140. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstH1 SpFull
  NgxPolicy NgxH2Pair ChainTrace H2Chain H3Chain SDMsg SDH1 SDGeneric SDGenericH1 SDGenericH2 SDGenericH2T
  SDGenericH3 SDObsJoint SDObsInst SDObsH23 SDTrans SDTransChain SDTransH23 SDTransRun SDTransMulti SDTransStrong
  SDTransJoint SDTransJointH SDSemPolicy SDSemJoint SDAudit SDConsolidate SDChainInt SDCore H2Run H3Run.
From FvHttp Require ReqFwdSp H2State Hpack H3Msg Qpack QpackH3 H2Msg SDSpec.
Import ListNotations.

Section H2F.
  Variables (p : H2State.sprofile) (r : H2State.role) (limit : nat) (early : bool).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes) (hp : Hpack.hprofile) (ch : nat -> bool).
  Hypothesis Hhost : H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true.
  Hypothesis Hpart : forall b, concat (part b) = b.
  Variables (wb : qwrite -> bytes) (mr2 : mreader request byte).
  Hypotheses (Hf2 : faithful_tr wb qw_full_ws req_sim qw_ok_ws_rt mr2) (Hs2 : accept_stable mr2).
  Variable me : list byte -> nat.
  Hypothesis Hmf : MsgFaithful byte qwrite request wb qw_ok_ws_rt mr2 me.
  Hypothesis Hne : forall w, qw_ok_ws_rt w -> wb w <> [].
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop).
  Variable mr3 : mreader request byte.
  Hypotheses (Hf3 : faithful_tr wb3 view3 R3 P3 mr3) (Hs3 : accept_stable mr3).
  Variable me3 : list byte -> nat.
  Hypothesis Hmf3 : MsgFaithful byte qwrite request wb3 P3 mr3 me3.
  Hypothesis Hne3 : forall w, P3 w -> wb3 w <> [].
  Variable cv3 : qwrite -> request.

  Variables (P2 P3s : HopSpec).
  Hypothesis HF : forall q, Conforms P2 q (cv3 (fwd q)).
  Hypothesis HR3 : forall c w, P3 w -> R3 c (view3 w) -> Conforms P3s (cv3 w) c.

  Local Abbreviation Stp := (HStep p r limit early hostv buffering part hp ch wb mr2).
  Local Abbreviation KS := (KStep hj Stp h_s2 fwd wb3 P3 mr3).

  Theorem h2_joint_full K h : ReachH _ (k0 hj (hinit hp)) KS K h -> rt_ok (h_ws (fst K)) ->
    exists hx t1 t3, ReachH _ (hinit hp) Stp (fst K) hx /\
      Exec byte qwrite request wb qw_ok_ws_rt mr2 (h_s2 (fst K) :: t1) /\ Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let S := fst K in
      let A := h2A hp S (ghost _ (hinit hp) hl _ hk hx S) in let B1 := h2B wb me S t1 in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s0 := srcw (h_ws S) in let s1 := srcw (s_fwd _ _ _ (snd K)) in let own := idown (length (s_got _ _ _ (h_s2 S))) in
      let tr := ktrace hj h_s2 ncm2 (fun c => nth c (h_cm S) 0) h K in
      ChainIntegrityFull A B1 B2 s0 s1 own (ca2 S) (nth_error (s_got _ _ _ (snd K))) (EConf Dec2 (chain_spec hostv P2 P3s)) tr /\
      ~ ChainSmuggling (H3f A B1 B2) 2.
  Proof.
    intros H Rt.
    destruct (h2_joint_e2e p r limit early hostv buffering part hp ch Hhost Hpart wb mr2 Hf2 Hs2 me Hmf Hne fwd wb3 view3 R3 P3 mr3
                Hf3 Hs3 me3 Hmf3 Hne3 cv3 K h H Rt) as (hx & t1 & t3 & Hx & X1 & X3 & BS & _ & _ & GC & O & CC & L0 & L1 & E).
    exists hx, t1, t3. split; [exact Hx|]. split; [exact X1|]. split; [exact X3|].
    intros S A B1 B2 s0 s1 own tr. set (s := srcN (src3 s0 s1) (fun _ => own) 1). unfold E2E3 in E. cbv zeta in E. destruct E as (EO & EX & SF & CM & FC).
    destruct (h1_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3) as ((SI2 & XB2 & WA) & _).
    destruct (h2_h1_translation p r limit early hostv buffering part hp ch Hhost Hpart wb mr2 Hf2 Hs2 me Hmf Hne S hx t1 Hx Rt X1)
      as (SA & _).
    destruct (h2_writer_exclusive p r limit early hostv buffering part hp ch Hhost Hpart wb mr2 Hf2 Hs2 me Hmf Hne S hx t1 Hx Rt X1)
      as (XA & _).
    destruct BS as (SI1 & XB1 & _).
    assert (CI : ChainIntegrity3 A B1 B2 s (ca2 S) (nth_error (s_got _ _ _ (snd K))) (EConf Dec2 (chain_spec hostv P2 P3s)) tr).
    2:{ split; [split; [exact CI|]|exact (proj2 (ci3_no_smuggling _ _ _ _ _ _ _ _ CI))].
        split; [exact GC|]. split; [exact L0|]. split; [exact L1|]. split; [exact CM|exact FC]. }
    split; [|split; [|split; [exact O|exact CC]]].
    - intros k Lk. destruct k as [|[|[|k]]]; [| | |lia]; cbn [H3f]; split; assumption.
    - split; [exact SI2|]. split; [exact XB2|]. split; [exact EX|].
      apply (commit_integrity _ _ _ _ A B2 s (ca2 S) (cw2 cv3 (snd K)) _ _ (fun c b => exists w, b = cv3 w /\ P3 w /\ R3 c (view3 w))
               _ EO WA SF).
      + intros p0 j b Ow Eb. unfold cw2 in Eb. destruct (nth_error (s_fwd _ _ _ (snd K)) j) as [w|] eqn:Ew; [|discriminate Eb].
        injection Eb as <-. destruct (h1_read_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3 p0 j w Ow Ew) as (c & Ec & Rc & Pw).
        exists c. split; [exact Ec|]. exists w. auto.
      + exact (chain_conforms Dec2 hostv fwd cv3 view3 R3 P3 P2 P3s HF HR3).
  Qed.
End H2F.

Section H3F.
  Variables (lim : nat) (early : bool) (reject : nat -> bool) (mp : H2Msg.mprofile).
  Variables (qpf : Qpack.qprofile) (sget : nat -> option field) (promised : nat).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Hypothesis Hhost : H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true.
  Hypothesis Hpart : forall b, concat (part b) = b.
  Variables (wb : qwrite -> bytes) (mr2 : mreader request byte) (t0 : Qpack.dqtable).
  Hypotheses (Hf2 : faithful_tr wb qw_full_ws req_sim qw_ok_ws_rt mr2) (Hs2 : accept_stable mr2).
  Variable me : list byte -> nat.
  Hypothesis Hmf : MsgFaithful byte qwrite request wb qw_ok_ws_rt mr2 me.
  Hypothesis Hne : forall w, qw_ok_ws_rt w -> wb w <> [].
  Variable fwd : request -> qwrite.
  Variables (wb3 : qwrite -> bytes) (view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop).
  Variable mr3 : mreader request byte.
  Hypotheses (Hf3 : faithful_tr wb3 view3 R3 P3 mr3) (Hs3 : accept_stable mr3).
  Variable me3 : list byte -> nat.
  Hypothesis Hmf3 : MsgFaithful byte qwrite request wb3 P3 mr3 me3.
  Hypothesis Hne3 : forall w, P3 w -> wb3 w <> [].
  Variable cv3 : qwrite -> request.

  Variables (P2 P3s : HopSpec).
  Hypothesis HF : forall q, Conforms P2 q (cv3 (fwd q)).
  Hypothesis HR3 : forall c w, P3 w -> R3 c (view3 w) -> Conforms P3s (cv3 w) c.

  Local Abbreviation Stp3 := (J3TS lim early reject mp qpf sget promised hostv buffering part wb mr2).
  Local Abbreviation KS := (KStep g3 Stp3 gs2 fwd wb3 P3 mr3).

  Theorem h3_joint_full K h : ReachH _ (k0 g3 (g3init t0)) KS K h -> rt_ok (gw (fst K)) ->
    exists hx t1 t3, ReachH _ (g3init t0) Stp3 (fst K) hx /\
      Exec byte qwrite request wb qw_ok_ws_rt mr2 (gs2 (fst K) :: t1) /\ Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let X := fst K in
      let A := h3A X in let B1 := h3B wb me X t1 in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s0 := srcw (gw X) in let s1 := srcw (s_fwd _ _ _ (snd K)) in let own := idown (length (s_got _ _ _ (gs2 X))) in
      let tr := ktrace g3 gs2 ncm3 (fun c => nth c (t_cm (j_h3 (g_s X))) 0) h K in
      ChainIntegrityFull A B1 B2 s0 s1 own (ca3 X) (nth_error (s_got _ _ _ (snd K))) (EConf (Dec3 reject) (chain_spec hostv P2 P3s)) tr /\
      ~ ChainSmuggling (H3f A B1 B2) 2.
  Proof.
    intros H Rt.
    destruct (h3_joint_e2e lim early reject mp qpf sget promised hostv buffering part Hhost Hpart wb mr2 t0 Hf2 Hs2 me Hmf Hne fwd
                wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 cv3 K h H Rt)
      as (hx & t1 & t3 & Hx & X1 & X3 & BS & _ & _ & GC & O & CC & L0 & L1 & E).
    exists hx, t1, t3. split; [exact Hx|]. split; [exact X1|]. split; [exact X3|].
    intros X A B1 B2 s0 s1 own tr. set (s := srcN (src3 s0 s1) (fun _ => own) 1). unfold E2E3 in E. cbv zeta in E. destruct E as (EO & EX & SF & CM & FC).
    destruct (h1_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3) as ((SI2 & XB2 & WA) & _).
    destruct (h3_h1_translation lim early reject mp qpf sget promised hostv buffering part Hhost Hpart wb mr2 t0 Hf2 Hs2 me Hmf Hne
                X hx t1 Hx Rt X1) as (SA & _).
    destruct (h3_writer_exclusive lim early reject mp qpf sget promised hostv buffering part Hhost Hpart wb mr2 t0 Hf2 Hs2 me Hmf Hne
                X hx t1 Hx Rt X1) as (XA & _).
    destruct BS as (SI1 & XB1 & _).
    assert (CI : ChainIntegrity3 A B1 B2 s (ca3 X) (nth_error (s_got _ _ _ (snd K))) (EConf (Dec3 reject) (chain_spec hostv P2 P3s)) tr).
    2:{ split; [split; [exact CI|]|exact (proj2 (ci3_no_smuggling _ _ _ _ _ _ _ _ CI))].
        split; [exact GC|]. split; [exact L0|]. split; [exact L1|]. split; [exact CM|exact FC]. }
    split; [|split; [|split; [exact O|exact CC]]].
    - intros k Lk. destruct k as [|[|[|k]]]; [| | |lia]; cbn [H3f]; split; assumption.
    - split; [exact SI2|]. split; [exact XB2|]. split; [exact EX|].
      apply (commit_integrity _ _ _ _ A B2 s (ca3 X) (cw2 cv3 (snd K)) _ _ (fun c b => exists w, b = cv3 w /\ P3 w /\ R3 c (view3 w))
               _ EO WA SF).
      + intros p0 j b Ow Eb. unfold cw2 in Eb. destruct (nth_error (s_fwd _ _ _ (snd K)) j) as [w|] eqn:Ew; [|discriminate Eb].
        injection Eb as <-. destruct (h1_read_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3 p0 j w Ow Ew) as (c & Ec & Rc & Pw).
        exists c. split; [exact Ec|]. exists w. auto.
      + exact (chain_conforms (Dec3 reject) hostv fwd cv3 view3 R3 P3 P2 P3s HF HR3).
  Qed.
End H3F.

Theorem h2_joint_full_nonvacuous :
  let fw := fwd_of hostv_h2 true part_h2 in
  let Stp := HStep H2State.p_lenient H2State.RServer 100 false hostv_h2 true part_h2 Hpack.p_std ch_ex
               ReqFwdSp.qw_bytes_sp (spec_full_mr strict) in
  exists K h, ReachH _ (k0 hj (hinit Hpack.p_std)) (KStep hj Stp h_s2 fw ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)) K h /\
    rt_ok (h_ws (fst K)) /\
    exists hx t1 t3, ReachH _ (hinit Hpack.p_std) Stp (fst K) hx /\
      Exec byte qwrite request ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) (snd K :: t3) /\
      let S := fst K in
      let A := h2A Hpack.p_std S (ghost _ (hinit Hpack.p_std) hl _ hk hx S) in
      let B1 := h2B ReqFwdSp.qw_bytes_sp me_sp S t1 in let B2 := hop2 ReqFwdSp.qw_bytes_sp me_sp (snd K) t3 in
      let s0 := srcw (h_ws S) in let s1 := srcw (s_fwd _ _ _ (snd K)) in let own := idown (length (s_got _ _ _ (h_s2 S))) in
      let tr := ktrace hj h_s2 ncm2 (fun c => nth c (h_cm S) 0) h K in
      length (hr B2) = 2 /\
      ChainIntegrityFull A B1 B2 s0 s1 own (ca2 S) (nth_error (s_got _ _ _ (snd K)))
        (EConf Dec2 (chain_spec hostv_h2 (ngx_spec hostv_h2) sim_spec)) tr /\ ~ ChainSmuggling (H3f A B1 B2) 2.
Proof.
  intros fw Stp. pose proof h2_joint_nonvacuous as N. cbv zeta in N. destruct N as (K & h & HK & Rt & _ & _ & L3 & _).
  pose proof (part_ok part_h2 (fun _ => eq_refl)) as Hp.
  exists K, h. split; [exact HK|]. split; [exact Rt|].
  destruct (h2_joint_full _ _ _ _ _ _ _ _ _ hostv_h2_ok Hp _ _ (spec_full_tr_ws_sp strict) (spec_full_stable strict) me_sp
              me_sp_faithful qw_bytes_sp_ne fw _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) me_sp me_sp_faithful_ok
              qw_bytes_sp_ne_ok qw_full (ngx_spec hostv_h2) sim_spec (hf_ngx_spec _ _ _) hr3_sim_spec K h HK Rt)
    as (hx & t1 & t3 & Hx & _ & X3 & CI).
  exists hx, t1, t3. split; [exact Hx|]. split; [exact X3|]. intros S A B1 B2 s0 s1 own tr.
  destruct (h1_bridge _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) me_sp me_sp_faithful_ok qw_bytes_sp_ne_ok _ _ X3)
    as (_ & _ & LR3 & _).
  split; [unfold B2, hop2; rewrite LR3; exact L3|]. exact CI.
Qed.

Theorem h3_joint_full_nonvacuous :
  let fw := fwd_of hostv3 true part3 in
  let Stp3 := J3TS 100 false reject3 H3Msg.p_h3 Qpack.q_impatient sget3 1 hostv3 true part3 ReqFwdSp.qw_bytes_sp
                (spec_full_mr strict) in
  exists K h, ReachH _ (k0 g3 (g3init QpackH3.ex_t0)) (KStep g3 Stp3 gs2 fw ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)) K h /\
    rt_ok (gw (fst K)) /\
    exists hx t1 t3, ReachH _ (g3init QpackH3.ex_t0) Stp3 (fst K) hx /\
      Exec byte qwrite request ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) (snd K :: t3) /\
      let X := fst K in
      let A := h3A X in let B1 := h3B ReqFwdSp.qw_bytes_sp me_sp X t1 in let B2 := hop2 ReqFwdSp.qw_bytes_sp me_sp (snd K) t3 in
      let s0 := srcw (gw X) in let s1 := srcw (s_fwd _ _ _ (snd K)) in let own := idown (length (s_got _ _ _ (gs2 X))) in
      let tr := ktrace g3 gs2 ncm3 (fun c => nth c (t_cm (j_h3 (g_s X))) 0) h K in
      length (hr B2) = 2 /\
      ChainIntegrityFull A B1 B2 s0 s1 own (ca3 X) (nth_error (s_got _ _ _ (snd K)))
        (EConf (Dec3 reject3) (chain_spec hostv3 (ngx_spec hostv3) sim_spec)) tr /\ ~ ChainSmuggling (H3f A B1 B2) 2.
Proof.
  intros fw Stp3. pose proof h3_joint_nonvacuous as N. cbv zeta in N. destruct N as (K & h & HK & Rt & _ & _ & L3 & _).
  pose proof (part_ok part3 (fun _ => eq_refl)) as Hp.
  exists K, h. split; [exact HK|]. split; [exact Rt|].
  destruct (h3_joint_full _ _ _ _ _ _ _ _ _ _ hostv3_ok Hp _ _ _ (spec_full_tr_ws_sp strict) (spec_full_stable strict) me_sp
              me_sp_faithful qw_bytes_sp_ne fw _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) me_sp me_sp_faithful_ok
              qw_bytes_sp_ne_ok qw_full (ngx_spec hostv3) sim_spec (hf_ngx_spec _ _ _) hr3_sim_spec K h HK Rt)
    as (hx & t1 & t3 & Hx & _ & X3 & CI).
  exists hx, t1, t3. split; [exact Hx|]. split; [exact X3|]. intros X A B1 B2 s0 s1 own tr.
  destruct (h1_bridge _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) me_sp me_sp_faithful_ok qw_bytes_sp_ne_ok _ _ X3)
    as (_ & _ & LR3 & _).
  split; [unfold B2, hop2; rewrite LR3; exact L3|]. exact CI.
Qed.
