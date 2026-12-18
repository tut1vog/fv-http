(** * SD148-SD150 (file SDSemJoint): policy integrity of the final commits, H2/H3 -> HTTP/1.1 -> HTTP/1.1

    SD148 [h2_joint_integrity], SD149 [h3_joint_integrity]: on a joint run
    ([SDTransJointH.h2_joint_e2e], [h3_joint_e2e]), every request the back
    end of hop 2 commits has a unique source commit on the front
    ([CommitSemIntegrity]), different commits have different sources
    ([E2EExclusive]), and the source, as the front decodes it
    ([h2_req], [H3Req]), and the committed request are in the end-to-end
    policy [EPol] for the field names [ngx_kept], [k2] and [k3] select.
    The two policies stated apart from the behaviour, assumed:
    - [HF]: the intermediary's forwarding [Preserve]s on [k2] (a policy
      of [fwd], not its graph);
    - [HR3]: hop 2's reader relation [Preserve]s on [k3].
    Nginx's own hop is [NgxPolicy], already proved of its writes
    ([Rel2]/[Rel3]), the HTTP/1.1 reader of hop 1 is [req_sim] up to
    [trim_req] ([MidR]).

    SD150 [h2_joint_integrity_nonvacuous], [h3_joint_integrity_nonvacuous]:
    on the two joint runs of SD140, with nginx as the intermediary
    ([fwd_of_policy] gives [HF] on [ngx_kept]) and the RFC back end
    ([req_sim] gives [HR3] on every name), both final commits meet the
    policy on [ngx_kept]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstH1 SpFull
  NgxPolicy NgxH2Pair ChainTrace H2Chain H3Chain SDMsg SDH1 SDGeneric SDGenericH1 SDGenericH2 SDGenericH2T
  SDGenericH3 SDObsJoint SDObsInst SDObsH23 SDTrans SDTransChain SDTransH23 SDTransRun SDTransMulti SDTransStrong
  SDTransJoint SDTransJointH SDSemPolicy H2Run H3Run.
From FvHttp Require ReqFwdSp H2State Hpack H3Msg Qpack QpackH3 H2Msg.
Import ListNotations.

(** The policy chain through the three hops, shared by H2 and H3. *)
Lemma chain_policy {E} (Dec : E -> request -> Prop) (hostv : bytes) (fwd : request -> qwrite)
  (cv3 view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop) (k2 k3 : bytes -> bool) :
  (forall q, Preserve k2 q (cv3 (fwd q))) -> (forall c w, P3 w -> R3 c (view3 w) -> Preserve k3 (cv3 w) c) ->
  forall a b c, RelN (rel3 (fun e out => exists rin, Dec e rin /\ NgxPolicy hostv rin out) (RelF fwd cv3))
                    (@mid3 E (MidR qw_full_ws req_sim qw_ok_ws_rt qw_full)) 1 a b ->
    (exists w, b = cv3 w /\ P3 w /\ R3 c (view3 w)) ->
    EPol Dec (fun nm => ngx_kept nm && (k2 nm && k3 nm)) a c.
Proof.
  intros HF HR3 a b c (b1 & b1' & (rin & D & Np) & (w1 & _ & -> & Sm) & Ef) (w & -> & Pw & Rc).
  unfold RelF in Ef. exists rin. split; [exact D|].
  set (kall := fun nm => ngx_kept nm && (k2 nm && k3 nm)).
  assert (M1 : forall nm, kall nm = true -> ngx_kept nm = true) by (intros nm H; unfold kall in H; apply andb_true_iff in H; tauto).
  assert (M2 : forall nm, kall nm = true -> k2 nm = true)
    by (intros nm H; unfold kall in H; apply andb_true_iff in H as [_ H]; apply andb_true_iff in H; tauto).
  assert (M3 : forall nm, kall nm = true -> k3 nm = true)
    by (intros nm H; unfold kall in H; apply andb_true_iff in H as [_ H]; apply andb_true_iff in H; tauto).
  apply (preserve_trans _ rin (qw_full w1)); [exact (preserve_mono _ _ _ _ M1 (ngx_preserve _ _ _ Np))|].
  apply (preserve_trans _ (qw_full w1) b1'); [apply (preserve_trans _ (qw_full w1) (qw_full_ws w1));
    [apply trim_preserve|apply preserve_sym, sim_preserve, Sm]|].
  apply (preserve_trans _ b1' (cv3 w)); [rewrite Ef; exact (preserve_mono _ _ _ _ M2 (HF b1'))|].
  exact (preserve_mono _ _ _ _ M3 (HR3 c w Pw Rc)).
Qed.

Definition Dec2 (e : nat * sin) (rin : request) : Prop := h2_req (snd e) = Some rin.

(** ** SD148 *)
Section H2S.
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

  Variables (k2 k3 : bytes -> bool).
  Hypothesis HF : forall q, Preserve k2 q (cv3 (fwd q)).
  Hypothesis HR3 : forall c w, P3 w -> R3 c (view3 w) -> Preserve k3 (cv3 w) c.

  Local Abbreviation Stp := (HStep p r limit early hostv buffering part hp ch wb mr2).
  Local Abbreviation KS := (KStep hj Stp h_s2 fwd wb3 P3 mr3).

  Theorem h2_joint_integrity K h : ReachH _ (k0 hj (hinit hp)) KS K h -> rt_ok (h_ws (fst K)) ->
    exists hx t1 t3, ReachH _ (hinit hp) Stp (fst K) hx /\
      Exec byte qwrite request wb qw_ok_ws_rt mr2 (h_s2 (fst K) :: t1) /\ Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let S := fst K in
      let A := h2A hp S (ghost _ (hinit hp) hl _ hk hx S) in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s := srcN (src3 (srcw (h_ws S)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (h_s2 S)))) 1 in
      E2EExclusive B2 s /\
      CommitSemIntegrity _ _ _ A B2 s (ca2 S) (nth_error (s_got _ _ _ (snd K))) (EPol Dec2 (fun nm => ngx_kept nm && (k2 nm && k3 nm))).
  Proof.
    intros H Rt.
    destruct (h2_joint_e2e p r limit early hostv buffering part hp ch Hhost Hpart wb mr2 Hf2 Hs2 me Hmf Hne fwd wb3 view3 R3 P3 mr3
                Hf3 Hs3 me3 Hmf3 Hne3 cv3 K h H Rt) as (hx & t1 & t3 & Hx & X1 & X3 & _ & _ & _ & _ & _ & _ & _ & _ & E).
    exists hx, t1, t3. split; [exact Hx|]. split; [exact X1|]. split; [exact X3|].
    intros S A B2 s. unfold E2E3 in E. cbv zeta in E. destruct E as (EO & EX & SF & _).
    split; [exact EX|].
    destruct (h1_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3) as ((_ & _ & WA) & _).
    apply (commit_integrity _ _ _ _ A B2 s (ca2 S) (cw2 cv3 (snd K)) _ _ (fun c b => exists w, b = cv3 w /\ P3 w /\ R3 c (view3 w))
             _ EO WA SF).
    - intros p0 j b O Eb. unfold cw2 in Eb. destruct (nth_error (s_fwd _ _ _ (snd K)) j) as [w|] eqn:Ew; [|discriminate Eb].
      injection Eb as <-. destruct (h1_read_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3 p0 j w O Ew) as (c & Ec & Rc & Pw).
      exists c. split; [exact Ec|]. exists w. auto.
    - exact (chain_policy Dec2 hostv fwd cv3 view3 R3 P3 k2 k3 HF HR3).
  Qed.
End H2S.

Definition Dec3 (reject : nat -> bool) (e : nat * QpackH3.qconn * bytes) (rin : request) : Prop :=
  H3Req reject (snd (fst e)) (fst (fst e)) (snd e) rin.

(** ** SD149 *)
Section H3S.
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

  Variables (k2 k3 : bytes -> bool).
  Hypothesis HF : forall q, Preserve k2 q (cv3 (fwd q)).
  Hypothesis HR3 : forall c w, P3 w -> R3 c (view3 w) -> Preserve k3 (cv3 w) c.

  Local Abbreviation Stp3 := (J3TS lim early reject mp qpf sget promised hostv buffering part wb mr2).
  Local Abbreviation KS := (KStep g3 Stp3 gs2 fwd wb3 P3 mr3).

  Theorem h3_joint_integrity K h : ReachH _ (k0 g3 (g3init t0)) KS K h -> rt_ok (gw (fst K)) ->
    exists hx t1 t3, ReachH _ (g3init t0) Stp3 (fst K) hx /\
      Exec byte qwrite request wb qw_ok_ws_rt mr2 (gs2 (fst K) :: t1) /\ Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let X := fst K in
      let A := h3A X in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s := srcN (src3 (srcw (gw X)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (gs2 X)))) 1 in
      E2EExclusive B2 s /\
      CommitSemIntegrity _ _ _ A B2 s (ca3 X) (nth_error (s_got _ _ _ (snd K)))
        (EPol (Dec3 reject) (fun nm => ngx_kept nm && (k2 nm && k3 nm))).
  Proof.
    intros H Rt.
    destruct (h3_joint_e2e lim early reject mp qpf sget promised hostv buffering part Hhost Hpart wb mr2 t0 Hf2 Hs2 me Hmf Hne fwd
                wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 cv3 K h H Rt)
      as (hx & t1 & t3 & Hx & X1 & X3 & _ & _ & _ & _ & _ & _ & _ & _ & E).
    exists hx, t1, t3. split; [exact Hx|]. split; [exact X1|]. split; [exact X3|].
    intros X A B2 s. unfold E2E3 in E. cbv zeta in E. destruct E as (EO & EX & SF & _).
    split; [exact EX|].
    destruct (h1_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3) as ((_ & _ & WA) & _).
    apply (commit_integrity _ _ _ _ A B2 s (ca3 X) (cw2 cv3 (snd K)) _ _ (fun c b => exists w, b = cv3 w /\ P3 w /\ R3 c (view3 w))
             _ EO WA SF).
    - intros p0 j b O Eb. unfold cw2 in Eb. destruct (nth_error (s_fwd _ _ _ (snd K)) j) as [w|] eqn:Ew; [|discriminate Eb].
      injection Eb as <-. destruct (h1_read_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3 p0 j w O Ew) as (c & Ec & Rc & Pw).
      exists c. split; [exact Ec|]. exists w. auto.
    - exact (chain_policy (Dec3 reject) hostv fwd cv3 view3 R3 P3 k2 k3 HF HR3).
  Qed.
End H3S.

(** ** SD150 *)
Lemma kall_ngx nm : ngx_kept nm = true -> ngx_kept nm && (ngx_kept nm && true) = true.
Proof. intros H. rewrite H. reflexivity. Qed.

Lemma hf_ngx hostv buffering part : forall q, Preserve ngx_kept q (qw_full (fwd_of hostv buffering part q)).
Proof. intros q. exact (ngx_preserve _ _ _ (fwd_of_policy hostv buffering part q)). Qed.

Lemma hr3_sim : forall c w, qw_ok w -> req_sim c (qw_full w) -> Preserve (fun _ => true) (qw_full w) c.
Proof. intros c w _ S. exact (preserve_sym _ _ _ (sim_preserve _ _ _ S)). Qed.

Theorem h2_joint_integrity_nonvacuous :
  let fw := fwd_of hostv_h2 true part_h2 in
  let Stp := HStep H2State.p_lenient H2State.RServer 100 false hostv_h2 true part_h2 Hpack.p_std ch_ex
               ReqFwdSp.qw_bytes_sp (spec_full_mr strict) in
  exists K h, ReachH _ (k0 hj (hinit Hpack.p_std)) (KStep hj Stp h_s2 fw ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)) K h /\
    rt_ok (h_ws (fst K)) /\
    exists hx t3, ReachH _ (hinit Hpack.p_std) Stp (fst K) hx /\
      Exec byte qwrite request ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) (snd K :: t3) /\
      let S := fst K in
      let A := h2A Hpack.p_std S (ghost _ (hinit Hpack.p_std) hl _ hk hx S) in
      let B2 := hop2 ReqFwdSp.qw_bytes_sp me_sp (snd K) t3 in
      let s := srcN (src3 (srcw (h_ws S)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (h_s2 S)))) 1 in
      length (hr B2) = 2 /\ E2EExclusive B2 s /\
      CommitSemIntegrity _ _ _ A B2 s (ca2 S) (nth_error (s_got _ _ _ (snd K))) (EPol Dec2 ngx_kept).
Proof.
  intros fw Stp. pose proof h2_joint_nonvacuous as N. cbv zeta in N. destruct N as (K & h & HK & Rt & _ & _ & L3 & _).
  pose proof (part_ok part_h2 (fun _ => eq_refl)) as Hp.
  exists K, h. split; [exact HK|]. split; [exact Rt|].
  destruct (h2_joint_integrity _ _ _ _ _ _ _ _ _ hostv_h2_ok Hp _ _ (spec_full_tr_ws_sp strict) (spec_full_stable strict) me_sp
              me_sp_faithful qw_bytes_sp_ne fw _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) me_sp me_sp_faithful_ok
              qw_bytes_sp_ne_ok qw_full ngx_kept (fun _ => true) (hf_ngx _ _ _) hr3_sim K h HK Rt)
    as (hx & t1 & t3 & Hx & _ & X3 & EX & I).
  exists hx, t3. split; [exact Hx|]. split; [exact X3|]. intros S A B2 s.
  destruct (h1_bridge _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) me_sp me_sp_faithful_ok qw_bytes_sp_ne_ok _ _ X3)
    as (_ & _ & LR3 & _).
  split; [unfold B2, hop2; rewrite LR3; exact L3|]. split; [exact EX|].
  exact (integrity_mono _ _ _ _ _ _ _ _ _ _ (fun a c => epol_mono Dec2 _ ngx_kept a c kall_ngx) I).
Qed.

Theorem h3_joint_integrity_nonvacuous :
  let fw := fwd_of hostv3 true part3 in
  let Stp3 := J3TS 100 false reject3 H3Msg.p_h3 Qpack.q_impatient sget3 1 hostv3 true part3 ReqFwdSp.qw_bytes_sp
                (spec_full_mr strict) in
  exists K h, ReachH _ (k0 g3 (g3init QpackH3.ex_t0)) (KStep g3 Stp3 gs2 fw ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)) K h /\
    rt_ok (gw (fst K)) /\
    exists hx t3, ReachH _ (g3init QpackH3.ex_t0) Stp3 (fst K) hx /\
      Exec byte qwrite request ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) (snd K :: t3) /\
      let X := fst K in
      let A := h3A X in let B2 := hop2 ReqFwdSp.qw_bytes_sp me_sp (snd K) t3 in
      let s := srcN (src3 (srcw (gw X)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (gs2 X)))) 1 in
      length (hr B2) = 2 /\ E2EExclusive B2 s /\
      CommitSemIntegrity _ _ _ A B2 s (ca3 X) (nth_error (s_got _ _ _ (snd K))) (EPol (Dec3 reject3) ngx_kept).
Proof.
  intros fw Stp3. pose proof h3_joint_nonvacuous as N. cbv zeta in N. destruct N as (K & h & HK & Rt & _ & _ & L3 & _).
  pose proof (part_ok part3 (fun _ => eq_refl)) as Hp.
  exists K, h. split; [exact HK|]. split; [exact Rt|].
  destruct (h3_joint_integrity _ _ _ _ _ _ _ _ _ _ hostv3_ok Hp _ _ _ (spec_full_tr_ws_sp strict) (spec_full_stable strict) me_sp
              me_sp_faithful qw_bytes_sp_ne fw _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) me_sp me_sp_faithful_ok
              qw_bytes_sp_ne_ok qw_full ngx_kept (fun _ => true) (hf_ngx _ _ _) hr3_sim K h HK Rt)
    as (hx & t1 & t3 & Hx & _ & X3 & EX & I).
  exists hx, t3. split; [exact Hx|]. split; [exact X3|]. intros X A B2 s.
  destruct (h1_bridge _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) me_sp me_sp_faithful_ok qw_bytes_sp_ne_ok _ _ X3)
    as (_ & _ & LR3 & _).
  split; [unfold B2, hop2; rewrite LR3; exact L3|]. split; [exact EX|].
  exact (integrity_mono _ _ _ _ _ _ _ _ _ _ (fun a c => epol_mono (Dec3 reject3) _ ngx_kept a c kall_ngx) I).
Qed.
