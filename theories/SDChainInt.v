(** * SD168-SD169 (file SDChainInt): authorised rewrites and chain-level integrity

    SD168 (SD-R60), the joint theorems with [HopSpec]s in place of bare
    [Preserve] scopes.  [mid_spec]: the HTTP/1.1 reader of hop 1 (keeps
    every name, authorises [MidR]); [chain_spec hostv P2 P3]: nginx's
    [ngx_spec], [mid_spec], the intermediary's [P2], the back end's [P3]
    in sequence; [EConf Dec P e c]: the front decodes [e] to a request
    the final commit [c] [Conforms] to under [P].  [chain_conforms]: on
    the policy chain of [SDSemJoint.chain_policy], with the two hop specs
    assumed ([HF], [HR3]), every source and final commit are in [EConf];
    [econf_epol]: this refines [EPol] on [keep (chain_spec ...)].

    SD169 (SD-R61), [ChainIntegrity3]: no hop of the three has a
    [BoundaryViolation] (stated positively: [HopSI] and [Exclusive]), the last hop has [RequestIntegrity] against the
    first, every structural commit of the trace happens once
    ([CommitOnce]) and every reader message of every hop is committed
    ([CommitCover]).  [chain_local], [chain_e2e]: it gives the local and
    the end-to-end property; [chain_boundary]: a boundary violation at
    any hop is a chain integrity violation.  [e2e_not_local]: end-to-end
    [RequestIntegrity] alone does not see a violation on the middle hop;
    [local_not_e2e]: boundary integrity of every hop with a trace that
    commits everything once does not give [RequestIntegrity].
    [h2_joint_chain_integrity], [h3_joint_chain_integrity]: every joint
    run has [ChainIntegrity3] with policy [EConf Dec (chain_spec ...)];
    [h2_joint_chain_nonvacuous], [h3_joint_chain_nonvacuous]: on the two
    runs of SD140, with nginx as intermediary and the RFC back end. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstH1 SpFull
  NgxPolicy NgxH2Pair ChainTrace H2Chain H3Chain SDMsg SDH1 SDGeneric SDGenericH1 SDGenericH2 SDGenericH2T
  SDGenericH3 SDObsJoint SDObsInst SDObsH23 SDTrans SDTransChain SDTransH23 SDTransRun SDTransMulti SDTransStrong
  SDTransJoint SDTransJointH SDSemPolicy SDSemJoint SDAudit SDConsolidate H2Run H3Run.
From FvHttp Require ReqFwdSp H2State Hpack H3Msg Qpack QpackH3 H2Msg SDSpec.
Import ListNotations.

(** ** SD168 *)
Definition mid_spec : HopSpec := {| keep := fun _ => true; auth := MidR qw_full_ws req_sim qw_ok_ws_rt qw_full |}.

Definition chain_spec (hostv : bytes) (P2 P3 : HopSpec) : HopSpec := seq (seq (seq (ngx_spec hostv) mid_spec) P2) P3.

Definition EConf {E} (Dec : E -> request -> Prop) (P : HopSpec) (e : E) (c : request) : Prop :=
  exists rin, Dec e rin /\ Conforms P rin c.

Lemma econf_epol {E} (Dec : E -> request -> Prop) P e c : EConf Dec P e c -> EPol Dec (keep P) e c.
Proof. intros (rin & D & Pr & _). exists rin. auto. Qed.

Lemma chain_conforms {E} (Dec : E -> request -> Prop) (hostv : bytes) (fwd : request -> qwrite)
  (cv3 view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop) (P2 P3s : HopSpec) :
  (forall q, Conforms P2 q (cv3 (fwd q))) -> (forall c w, P3 w -> R3 c (view3 w) -> Conforms P3s (cv3 w) c) ->
  forall a b c, RelN (rel3 (fun e out => exists rin, Dec e rin /\ NgxPolicy hostv rin out) (RelF fwd cv3))
                    (@mid3 E (MidR qw_full_ws req_sim qw_ok_ws_rt qw_full)) 1 a b ->
    (exists w, b = cv3 w /\ P3 w /\ R3 c (view3 w)) ->
    EConf Dec (chain_spec hostv P2 P3s) a c.
Proof.
  intros HF HR3 a b c (b1 & b1' & (rin & D & Np) & M & Ef) (w & -> & Pw & Rc).
  pose proof M as (w1 & Pw1 & -> & Sm). unfold RelF in Ef. exists rin. split; [exact D|].
  apply (conforms_seq _ _ rin (cv3 w)); [|exact (HR3 c w Pw Rc)].
  apply (conforms_seq _ _ rin b1'); [|rewrite Ef; apply HF].
  apply (conforms_seq _ _ rin (qw_full w1)); [exact (ngx_conforms _ _ _ Np)|].
  split; [|exact M]. apply (preserve_trans _ (qw_full w1) (qw_full_ws w1)); [apply trim_preserve|apply preserve_sym, sim_preserve, Sm].
Qed.

(** ** SD169 *)
Definition ChainIntegrity3 {A CA CF} (H0 : hop A) (H1 H2 : hop nat) (s : nat -> option nat)
  (c0 : nat -> option CA) (cf : nat -> option CF) (Pol : CA -> CF -> Prop) (tr : list gev) : Prop :=
  (forall k, k <= 2 -> HopSI (H3f H0 H1 H2 k) /\ Exclusive (hr (H3f H0 H1 H2 k))) /\ RequestIntegrity H0 H2 s c0 cf Pol /\
  CommitOnce tr /\ CommitCover (H3f H0 H1 H2) tr 1.

Theorem chain_local {A CA CF} (H0 : hop A) (H1 H2 : hop nat) s (c0 : nat -> option CA) (cf : nat -> option CF) Pol tr :
  ChainIntegrity3 H0 H1 H2 s c0 cf Pol tr ->
  forall k, k <= 2 -> HopSI (H3f H0 H1 H2 k) /\ Exclusive (hr (H3f H0 H1 H2 k)).
Proof.
  intros (B & _). exact B.
Qed.

Theorem chain_e2e {A CA CF} (H0 : hop A) (H1 H2 : hop nat) s (c0 : nat -> option CA) (cf : nat -> option CF) Pol tr :
  ChainIntegrity3 H0 H1 H2 s c0 cf Pol tr -> RequestIntegrity H0 H2 s c0 cf Pol.
Proof. intros (_ & R & _). exact R. Qed.

Theorem chain_boundary {A CA CF} (H0 : hop A) (H1 H2 : hop nat) s (c0 : nat -> option CA) (cf : nat -> option CF) Pol tr :
  (exists k, k <= 2 /\ BoundaryViolation (H3f H0 H1 H2 k)) -> ~ ChainIntegrity3 H0 H1 H2 s c0 cf Pol tr.
Proof. intros (k & Lk & [V|V]) (B & _); apply V, (B k Lk). Qed.

Definition Hbad : hop nat := Hop [] [RM 0 (fu 0)].

Theorem e2e_not_local :
  RequestIntegrity Hna Hna s2 c0r cf_good (Preserve Kreq) /\ BoundaryViolation Hbad /\
  forall tr, ~ ChainIntegrity3 Hna Hbad Hna s2 c0r cf_good (Preserve Kreq) tr.
Proof.
  assert (V : BoundaryViolation Hbad).
  { left. intros S. destruct (S (RM 0 (fu 0)) (or_introl eq_refl)) as (w & [] & _). }
  pose proof corruption_strict as C. destruct C as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R & _).
  split; [exact R|]. split; [exact V|]. intros tr. apply chain_boundary. exists 1. split; [lia|exact V].
Qed.

Definition tr6 : list gev :=
  [GCommit 0 0 0; GCommit 0 1 1; GCommit 1 0 0; GCommit 1 1 1; GCommit 2 0 0; GCommit 2 1 1].

Theorem local_not_e2e :
  (forall k, k <= 2 -> ~ BoundaryViolation (H3f Hna Hna Hna k)) /\ CommitOnce tr6 /\ CommitCover (H3f Hna Hna Hna) tr6 1 /\
  ~ RequestIntegrity Hna Hna s2 c0r cf_bad (Preserve Kreq) /\
  ~ ChainIntegrity3 Hna Hna Hna s2 c0r cf_bad (Preserve Kreq) tr6.
Proof.
  pose proof corruption_strict as C. destruct C as (_ & _ & _ & NB & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & NR).
  split; [intros [|[|[|k]]] Lk; [exact NB|exact NB|exact NB|lia]|]. split.
  - intros t t' k p j j' E E'.
    destruct t as [|[|[|[|[|[|t]]]]]]; cbn in E; try (destruct t; discriminate E);
    destruct t' as [|[|[|[|[|[|t']]]]]]; cbn in E'; try (destruct t'; discriminate E'); congruence.
  - split; [|split; [exact NR|intros (_ & R & _); exact (NR R)]].
    intros k p Lk Lp. exists (2 * k + p), p. destruct k as [|[|[|k]]]; [| | |lia]; cbn in Lp;
      (destruct p as [|[|p]]; [| |lia]); reflexivity.
Qed.

Section H2C.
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

  Theorem h2_joint_chain_integrity K h : ReachH _ (k0 hj (hinit hp)) KS K h -> rt_ok (h_ws (fst K)) ->
    exists hx t1 t3, ReachH _ (hinit hp) Stp (fst K) hx /\
      Exec byte qwrite request wb qw_ok_ws_rt mr2 (h_s2 (fst K) :: t1) /\ Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let S := fst K in
      let A := h2A hp S (ghost _ (hinit hp) hl _ hk hx S) in let B1 := h2B wb me S t1 in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s := srcN (src3 (srcw (h_ws S)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (h_s2 S)))) 1 in
      let tr := ktrace hj h_s2 ncm2 (fun c => nth c (h_cm S) 0) h K in
      ChainIntegrity3 A B1 B2 s (ca2 S) (nth_error (s_got _ _ _ (snd K))) (EConf Dec2 (chain_spec hostv P2 P3s)) tr.
  Proof.
    intros H Rt.
    destruct (h2_joint_e2e p r limit early hostv buffering part hp ch Hhost Hpart wb mr2 Hf2 Hs2 me Hmf Hne fwd wb3 view3 R3 P3 mr3
                Hf3 Hs3 me3 Hmf3 Hne3 cv3 K h H Rt) as (hx & t1 & t3 & Hx & X1 & X3 & BS & _ & _ & _ & O & CC & _ & _ & E).
    exists hx, t1, t3. split; [exact Hx|]. split; [exact X1|]. split; [exact X3|].
    intros S A B1 B2 s tr. unfold E2E3 in E. cbv zeta in E. destruct E as (EO & EX & SF & _).
    destruct (h1_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3) as ((SI2 & XB2 & WA) & _).
    destruct (h2_h1_translation p r limit early hostv buffering part hp ch Hhost Hpart wb mr2 Hf2 Hs2 me Hmf Hne S hx t1 Hx Rt X1)
      as (SA & _).
    destruct (h2_writer_exclusive p r limit early hostv buffering part hp ch Hhost Hpart wb mr2 Hf2 Hs2 me Hmf Hne S hx t1 Hx Rt X1)
      as (XA & _).
    destruct BS as (SI1 & XB1 & _).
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
End H2C.

Section H3C.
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

  Theorem h3_joint_chain_integrity K h : ReachH _ (k0 g3 (g3init t0)) KS K h -> rt_ok (gw (fst K)) ->
    exists hx t1 t3, ReachH _ (g3init t0) Stp3 (fst K) hx /\
      Exec byte qwrite request wb qw_ok_ws_rt mr2 (gs2 (fst K) :: t1) /\ Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let X := fst K in
      let A := h3A X in let B1 := h3B wb me X t1 in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s := srcN (src3 (srcw (gw X)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (gs2 X)))) 1 in
      let tr := ktrace g3 gs2 ncm3 (fun c => nth c (t_cm (j_h3 (g_s X))) 0) h K in
      ChainIntegrity3 A B1 B2 s (ca3 X) (nth_error (s_got _ _ _ (snd K))) (EConf (Dec3 reject) (chain_spec hostv P2 P3s)) tr.
  Proof.
    intros H Rt.
    destruct (h3_joint_e2e lim early reject mp qpf sget promised hostv buffering part Hhost Hpart wb mr2 t0 Hf2 Hs2 me Hmf Hne fwd
                wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 cv3 K h H Rt)
      as (hx & t1 & t3 & Hx & X1 & X3 & BS & _ & _ & _ & O & CC & _ & _ & E).
    exists hx, t1, t3. split; [exact Hx|]. split; [exact X1|]. split; [exact X3|].
    intros X A B1 B2 s tr. unfold E2E3 in E. cbv zeta in E. destruct E as (EO & EX & SF & _).
    destruct (h1_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3) as ((SI2 & XB2 & WA) & _).
    destruct (h3_h1_translation lim early reject mp qpf sget promised hostv buffering part Hhost Hpart wb mr2 t0 Hf2 Hs2 me Hmf Hne
                X hx t1 Hx Rt X1) as (SA & _).
    destruct (h3_writer_exclusive lim early reject mp qpf sget promised hostv buffering part Hhost Hpart wb mr2 t0 Hf2 Hs2 me Hmf Hne
                X hx t1 Hx Rt X1) as (XA & _).
    destruct BS as (SI1 & XB1 & _).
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
End H3C.

(** SD168: what the authorised rewrites leave of the final request, nginx as intermediary and the RFC back end. *)
Theorem chain_final_auth {E} (Dec : E -> request -> Prop) hostv hostv' e c :
  EConf Dec (chain_spec hostv (ngx_spec hostv') sim_spec) e c ->
  req_version c = (1, 1) /\ fnorm (field_values s_host (req_fields c)) = fnorm [hostv'] /\
  (forall nm, In nm ngx_removed -> field_values nm (req_fields c) = []) /\ req_trailers c = [].
Proof.
  intros (rin & _ & _ & b3 & (b2 & _ & (V & Hh & _ & Rm & Tr)) & S). apply req_sim_sym in S.
  destruct S as (_ & _ & Vd & F & _ & Ft).
  split; [congruence|]. split; [rewrite !fnorm_sq, (field_values_sim _ _ _ F), Hh; reflexivity|]. split.
  - intros nm I. pose proof (field_values_sim nm _ _ F) as Q. rewrite (Rm nm I) in Q.
    destruct (field_values nm (req_fields c)); [reflexivity|discriminate Q].
  - rewrite Tr in Ft. inversion Ft. reflexivity.
Qed.

Lemma hf_ngx_spec hostv buffering part : forall q, Conforms (ngx_spec hostv) q (qw_full (fwd_of hostv buffering part q)).
Proof. intros q. exact (ngx_conforms _ _ _ (fwd_of_policy hostv buffering part q)). Qed.

Lemma hr3_sim_spec : forall c w, qw_ok w -> req_sim c (qw_full w) -> Conforms sim_spec (qw_full w) c.
Proof. intros c w _ S. exact (sim_conforms _ _ (req_sim_sym _ _ S)). Qed.

Theorem h2_joint_chain_nonvacuous :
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
      let s := srcN (src3 (srcw (h_ws S)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (h_s2 S)))) 1 in
      let tr := ktrace hj h_s2 ncm2 (fun c => nth c (h_cm S) 0) h K in
      length (hr B2) = 2 /\
      ChainIntegrity3 A B1 B2 s (ca2 S) (nth_error (s_got _ _ _ (snd K))) (EConf Dec2 (chain_spec hostv_h2 (ngx_spec hostv_h2) sim_spec)) tr.
Proof.
  intros fw Stp. pose proof h2_joint_nonvacuous as N. cbv zeta in N. destruct N as (K & h & HK & Rt & _ & _ & L3 & _).
  pose proof (part_ok part_h2 (fun _ => eq_refl)) as Hp.
  exists K, h. split; [exact HK|]. split; [exact Rt|].
  destruct (h2_joint_chain_integrity _ _ _ _ _ _ _ _ _ hostv_h2_ok Hp _ _ (spec_full_tr_ws_sp strict) (spec_full_stable strict) me_sp
              me_sp_faithful qw_bytes_sp_ne fw _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) me_sp me_sp_faithful_ok
              qw_bytes_sp_ne_ok qw_full (ngx_spec hostv_h2) sim_spec (hf_ngx_spec _ _ _) hr3_sim_spec K h HK Rt)
    as (hx & t1 & t3 & Hx & _ & X3 & CI).
  exists hx, t1, t3. split; [exact Hx|]. split; [exact X3|]. intros S A B1 B2 s tr.
  destruct (h1_bridge _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) me_sp me_sp_faithful_ok qw_bytes_sp_ne_ok _ _ X3)
    as (_ & _ & LR3 & _).
  split; [unfold B2, hop2; rewrite LR3; exact L3|]. exact CI.
Qed.

Theorem h3_joint_chain_nonvacuous :
  let fw := fwd_of hostv3 true part3 in
  let Stp3 := J3TS 100 false reject3 H3Msg.p_h3 Qpack.q_impatient sget3 1 hostv3 true part3 ReqFwdSp.qw_bytes_sp
                (spec_full_mr strict) in
  exists K h, ReachH _ (k0 g3 (g3init QpackH3.ex_t0)) (KStep g3 Stp3 gs2 fw ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)) K h /\
    rt_ok (gw (fst K)) /\
    exists hx t1 t3, ReachH _ (g3init QpackH3.ex_t0) Stp3 (fst K) hx /\
      Exec byte qwrite request ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) (snd K :: t3) /\
      let X := fst K in
      let A := h3A X in let B1 := h3B ReqFwdSp.qw_bytes_sp me_sp X t1 in let B2 := hop2 ReqFwdSp.qw_bytes_sp me_sp (snd K) t3 in
      let s := srcN (src3 (srcw (gw X)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (gs2 X)))) 1 in
      let tr := ktrace g3 gs2 ncm3 (fun c => nth c (t_cm (j_h3 (g_s X))) 0) h K in
      length (hr B2) = 2 /\
      ChainIntegrity3 A B1 B2 s (ca3 X) (nth_error (s_got _ _ _ (snd K))) (EConf (Dec3 reject3) (chain_spec hostv3 (ngx_spec hostv3) sim_spec)) tr.
Proof.
  intros fw Stp3. pose proof h3_joint_nonvacuous as N. cbv zeta in N. destruct N as (K & h & HK & Rt & _ & _ & L3 & _).
  pose proof (part_ok part3 (fun _ => eq_refl)) as Hp.
  exists K, h. split; [exact HK|]. split; [exact Rt|].
  destruct (h3_joint_chain_integrity _ _ _ _ _ _ _ _ _ _ hostv3_ok Hp _ _ _ (spec_full_tr_ws_sp strict) (spec_full_stable strict) me_sp
              me_sp_faithful qw_bytes_sp_ne fw _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) me_sp me_sp_faithful_ok
              qw_bytes_sp_ne_ok qw_full (ngx_spec hostv3) sim_spec (hf_ngx_spec _ _ _) hr3_sim_spec K h HK Rt)
    as (hx & t1 & t3 & Hx & _ & X3 & CI).
  exists hx, t1, t3. split; [exact Hx|]. split; [exact X3|]. intros X A B1 B2 s tr.
  destruct (h1_bridge _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) me_sp me_sp_faithful_ok qw_bytes_sp_ne_ok _ _ X3)
    as (_ & _ & LR3 & _).
  split; [unfold B2, hop2; rewrite LR3; exact L3|]. exact CI.
Qed.
