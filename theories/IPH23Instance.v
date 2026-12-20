(** * IP99-IP100 (file IPH23Instance): non-empty instances and the hypotheses of the generic bridge

    Intent Preservation (IP), phase V-A.  A bridge (it reuses the
    mainline runs of SDChainInt.h2_joint_chain_nonvacuous and
    h3_joint_chain_nonvacuous, SDAudit's [Hna], SDConsolidate's [s2] and
    IPInstance9's [ip9_nonvacuous]); no SD or mainline definition is
    changed.

    IP99.
    - [h2lin_nonempty]: on the SD140 HTTP/2 joint run (nginx as
      intermediary, the RFC back end, [ngx_spec] and [sim_spec] as the
      two downstream specs), the back end commits two requests, and the
      matching IPH23Bridge.h2lin_sound gives on the model's own
      attribution is injective on them: two distinct source log entries
      ([f 0 <> f 1], [2 <= length (h_log S)]).
    - [h3lin_nonempty]: the same on the SD140 HTTP/3 run with [glog].

    IP100, the hypotheses of IPH23Bridge.ri_lsound.
    - [lsound_needs_ly]: without [length Y <= length (hr Hn)]:
      [RequestIntegrity] holds on the empty hop, a final content list
      [[tt]] has no source, [LinearSound] fails.
    - [lsound_needs_rep]: without the representation condition (the
      source contents are entries of [X]): [RequestIntegrity] holds on
      [Hna] with contents [[true; false]], [LinearSound] into [X = []]
      fails.
    [WellAnchored] and the length of [X] are not hypotheses of
    [ri_lsound]; they are needed for the converse
    (IPInstance9.ri_linear_needs_wa, ri_linear_needs_lx). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstH1 SpFull
  NgxPolicy NgxH2Pair ChainTrace H2Chain H3Chain SDMsg SDH1 SDGeneric SDGenericH1 SDGenericH2 SDGenericH2T
  SDGenericH3 SDObsJoint SDObsInst SDObsH23 SDTrans SDTransChain SDTransH23 SDTransRun SDTransMulti SDTransStrong
  SDTransJoint SDTransJointH SDSemPolicy SDSemJoint SDAudit SDConsolidate H2Run H3Run SDChainInt.
From FvHttp Require ReqFwdSp H2State Hpack H3Msg Qpack QpackH3 H2Msg.
From FvHttp Require Import IPSeq IPSDBridge IPLinear IPLinearBridge IPInstance9 IPH23Bridge.
Import ListNotations.

(** ** IP99 *)
Theorem h2lin_nonempty :
  let fw := fwd_of hostv_h2 true part_h2 in
  let Stp := HStep H2State.p_lenient H2State.RServer 100 false hostv_h2 true part_h2 Hpack.p_std ch_ex
               ReqFwdSp.qw_bytes_sp (spec_full_mr strict) in
  exists K h, ReachH _ (k0 hj (hinit Hpack.p_std)) (KStep hj Stp h_s2 fw ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)) K h /\
    rt_ok (h_ws (fst K)) /\ length (s_got _ _ _ (snd K)) = 2 /\ 2 <= length (h_log (fst K)) /\
    exists t3, Exec byte qwrite request ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) (snd K :: t3) /\
      let S := fst K in let B2 := hop2 ReqFwdSp.qw_bytes_sp me_sp (snd K) t3 in
      let s := srcN (src3 (srcw (h_ws S)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (h_s2 S)))) 1 in
      exists f, LMatch (EConf Dec2 (chain_spec hostv_h2 (ngx_spec hostv_h2) sim_spec)) (h_log S) (s_got _ _ _ (snd K)) (OriginP B2 s) f /\
        f 0 <> f 1.
Proof.
  intros fw Stp. pose proof h2_joint_chain_nonvacuous as N. cbv zeta in N.
  destruct N as (K & h & HK & Rt & hx & t1 & t3 & Hx & X3 & L2 & CI).
  pose proof (hop2_len ReqFwdSp.qw_bytes_sp _ _ qw_ok (spec_full_mr strict) (spec_full_tr_sp strict) (spec_full_stable strict) me_sp
                me_sp_faithful_ok qw_bytes_sp_ne_ok _ _ X3) as LB.
  assert (LY : length (s_got _ _ _ (snd K)) = 2) by (rewrite <- LB; exact L2).
  pose proof (fun LY => cilin_sound _ _ _ _ _ _ (h_log (fst K)) (s_got _ _ _ (snd K)) _ (fun _ _ E => E) LY CI) as LS.
  destruct (LS ltac:(rewrite LB; lia)) as (f & Mf).
  exists K, h. split; [exact HK|]. split; [exact Rt|]. split; [exact LY|].
  split; [rewrite <- LY; exact (linear_le _ _ _ _ (ex_intro _ f Mf))|].
  exists t3. split; [exact X3|]. intros S B2 s. exists f. split; [exact Mf|].
  intros E. destruct Mf as (I & _). rewrite LY in I. pose proof (I 0 1 ltac:(lia) ltac:(lia) E). discriminate.
Qed.

Theorem h3lin_nonempty :
  let fw := fwd_of hostv3 true part3 in
  let Stp3 := J3TS 100 false reject3 H3Msg.p_h3 Qpack.q_impatient sget3 1 hostv3 true part3 ReqFwdSp.qw_bytes_sp
                (spec_full_mr strict) in
  exists K h, ReachH _ (k0 g3 (g3init QpackH3.ex_t0)) (KStep g3 Stp3 gs2 fw ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)) K h /\
    rt_ok (gw (fst K)) /\ length (s_got _ _ _ (snd K)) = 2 /\ 2 <= length (glog (fst K)) /\
    exists t3, Exec byte qwrite request ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) (snd K :: t3) /\
      let X := fst K in let B2 := hop2 ReqFwdSp.qw_bytes_sp me_sp (snd K) t3 in
      let s := srcN (src3 (srcw (gw X)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (gs2 X)))) 1 in
      exists f, LMatch (EConf (Dec3 reject3) (chain_spec hostv3 (ngx_spec hostv3) sim_spec)) (glog X) (s_got _ _ _ (snd K))
                  (OriginP B2 s) f /\ f 0 <> f 1.
Proof.
  intros fw Stp3. pose proof h3_joint_chain_nonvacuous as N. cbv zeta in N.
  destruct N as (K & h & HK & Rt & hx & t1 & t3 & Hx & X3 & L2 & CI).
  pose proof (hop2_len ReqFwdSp.qw_bytes_sp _ _ qw_ok (spec_full_mr strict) (spec_full_tr_sp strict) (spec_full_stable strict) me_sp
                me_sp_faithful_ok qw_bytes_sp_ne_ok _ _ X3) as LB.
  assert (LY : length (s_got _ _ _ (snd K)) = 2) by (rewrite <- LB; exact L2).
  pose proof (fun LY => cilin_sound _ _ _ _ _ _ (glog (fst K)) (s_got _ _ _ (snd K)) _ (fun _ _ E => E) LY CI) as LS.
  destruct (LS ltac:(rewrite LB; lia)) as (f & Mf).
  exists K, h. split; [exact HK|]. split; [exact Rt|]. split; [exact LY|].
  split; [rewrite <- LY; exact (linear_le _ _ _ _ (ex_intro _ f Mf))|].
  exists t3. split; [exact X3|]. intros X B2 s. exists f. split; [exact Mf|].
  intros E. destruct Mf as (I & _). rewrite LY in I. pose proof (I 0 1 ltac:(lia) ltac:(lia) E). discriminate.
Qed.

(** ** IP100: the hypotheses of [ri_lsound] *)
Definition Hemp : hop nat := Hop [] [].

Theorem lsound_needs_ly :
  RequestIntegrity Hemp Hemp (fun _ => None) (fun _ => @None unit) (nth_error [tt]) (fun _ _ => True) /\
  length (hr Hemp) < length [tt] /\
  ~ LinearSound (fun _ _ : unit => True) (@nil unit) [tt] (OriginP Hemp (fun _ => None)).
Proof.
  split; [|split; [cbn; lia|]].
  - split; [intros m []|]. split; [intros j k a b E; destruct j; discriminate E|].
    split; [intros k k' m m' i E; destruct k; discriminate E|]. intros p L. cbn in L. lia.
  - intros (f & _ & Hf). destruct (Hf 0 tt eq_refl) as (x & _ & (j & (m & w & E & _) & _) & _). discriminate E.
Qed.

Theorem lsound_needs_rep :
  RequestIntegrity Hna Hna s2 (nth_error [true; false]) (nth_error [true; false]) eq /\
  nth_error [true; false] 0 = Some true /\ nth_error (@nil bool) 0 = None /\
  ~ LinearSound eq (@nil bool) [true; false] (OriginP Hna s2).
Proof.
  destruct ip9_nonvacuous as (R & _). split; [exact R|]. split; [reflexivity|]. split; [reflexivity|].
  intros (f & _ & Hf). destruct (Hf 0 true eq_refl) as (x & E & _). destruct (f 0); discriminate E.
Qed.
