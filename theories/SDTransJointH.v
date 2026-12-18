(** * SD138-SD140 (file SDTransJointH): HTTP/2 or HTTP/3 -> HTTP/1.1 -> HTTP/1.1, on one joint run

    The front system is the nginx chain of [H2Chain] (for HTTP/3 the
    tag-carrying [SDObsH23.J3TS]); hop 1 is its HTTP/1.1 connection,
    read by an HTTP/1.1 intermediary ([mr2], with its message end
    [me]); the intermediary writes [fwd q] for every request [q] it
    commits on hop 2, read by a back end [mr3] ([SDTransJoint]).

    SD138 [h2_joint_e2e], SD139 [h3_joint_e2e]: for a joint run [h]
    reaching [K] (a [ReachH] of [KStep]) with [rt_ok] of nginx's writes
    (configuration), the three hops (front [h2A]/[h3A], hop 1, hop 2),
    the two sources ([srcw]), the owner function of hop 1 ([idown]), the
    contents and relations ([Rel2]/[Rel3], [MidR], [RelF]) and the trace
    [ktrace] of the run meet every premise of
    [SDTransStrong.chain_e2e_strong] for [n = 1], which therefore gives
    [E2EOrigin], [E2EExclusive], [SemFull] of the composite and the
    lifecycle chain with every commit event present once.  What is
    derived from the joint run and not assumed: [BridgeSafe],
    [OwnerFaithful] and [MidSafe] of hop 1, [GlobalCoherence],
    [CommitOnce], [CommitCover], both local [LifeSafe].  What is still
    assumed: the readers' contracts ([faithful_tr], [accept_stable],
    [MsgFaithful], no empty write) on hop 1 and hop 2, the chain's
    configuration ([Hhost], [Hpart], [rt_ok]).  A front history and the
    back-end records are derived (existentially) from the joint run.

    SD140 [h2_joint_nonvacuous], [h3_joint_nonvacuous]: the runs of
    [H2Run] and [H3Run], lifted to joint runs ([lift]) with nginx as the
    HTTP/1.1 intermediary ([ChainTrace.fwd_of]) and the RFC back end on
    hop 2, after which the back end reads both forwarded requests: every
    premise holds and hop 2's back end has committed 2 requests. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstH1 SpFull
  NgxPolicy NgxH2Pair ChainTrace H2Chain H3Chain DownOrder SDMsg SDH1 SDGeneric SDGenericH1 SDGenericH2 SDGenericH2T
  SDGenericH3 SDObsJoint SDObsInst SDObsH23 SDTrans SDTransChain SDTransH23 SDTransRun SDTransMulti SDTransStrong
  SDTransJoint H2Run H3Run JointRun.
From FvHttp Require ReqFwdSp H2State Hpack H3Msg Qpack QpackH3 H2Msg.
Import ListNotations.

(** ** Families for three hops *)
Definition U3 {A : Type} (k : nat) : Type := match k with 0 => A | _ => nat end.

Definition H3f {A} (H0 : hop A) (H1 H2 : hop nat) (k : nat) : hop (@U3 A k) :=
  match k as k return hop (@U3 A k) with 0 => H0 | 1 => H1 | _ => H2 end.

Definition src3 (s0 s1 : nat -> option nat) (k : nat) : nat -> option nat := match k with 0 => s0 | _ => s1 end.

Definition CR3 {E : Type} (k : nat) : Type := match k with 0 => E | _ => request end.
Definition CW3 (_ : nat) : Type := request.

Definition cr3 {E} (c0 : nat -> option E) (c1 : nat -> option request) (k : nat) : nat -> option (@CR3 E k) :=
  match k as k return nat -> option (@CR3 E k) with 0 => c0 | _ => c1 end.
Definition cw3 (w1 w2 : nat -> option request) (k : nat) : nat -> option (CW3 k) :=
  match k with 0 => fun _ => None | 1 => w1 | _ => w2 end.
Definition rel3 {E} (R0 : E -> request -> Prop) (R1 : request -> request -> Prop) (k : nat) : @CR3 E k -> CW3 (S k) -> Prop :=
  match k as k return @CR3 E k -> CW3 (S k) -> Prop with 0 => R0 | _ => R1 end.
Definition mid3 {E} (M : request -> request -> Prop) (k : nat) : CW3 k -> @CR3 E k -> Prop :=
  match k as k return CW3 k -> @CR3 E k -> Prop with 0 => fun _ _ => True | _ => M end.

(** The conclusion for three hops: [E2EOrigin], [E2EExclusive], [SemFull]
    of the composite, every structural commit of every hop has exactly one
    commit event (owned), and the lifecycle chain of every final commit. *)
Definition E2E3 {A E} (H0 : hop A) (H1 H2 : hop nat) (s0 s1 own : nat -> option nat)
  (c0 : nat -> option E) (w2 : nat -> option request) (R0 : E -> request -> Prop) (RF M : request -> request -> Prop)
  (tr : list gev) : Prop :=
  let H := H3f H0 H1 H2 in let s := srcN (src3 s0 s1) (fun _ => own) 1 in
  E2EOrigin H0 H2 s /\ E2EExclusive H2 s /\
  SemFull _ _ _ H2 s c0 w2 (RelN (rel3 R0 RF) (@mid3 E M) 1) /\
  (forall k p, k <= 2 -> p < length (hr (H k)) ->
     exists t j, nth_error tr t = Some (GCommit k p j) /\ Own (H k) p j /\
       forall t' j', nth_error tr t' = Some (GCommit k p j') -> t' = t /\ j' = j) /\
  forall p, p < length (hr H2) ->
    exists t j i t0 j0, nth_error tr t = Some (GCommit 2 p j) /\ s j = Some i /\
      t0 < t /\ nth_error tr t0 = Some (GCommit 0 i j0) /\ Back tr 1 j t i /\
      forall t1 j1, nth_error tr t1 = Some (GCommit 0 i j1) -> t1 = t0.

(** The premises of [chain_e2e_strong] for [n = 1], from the two segments and the bridge. *)
Theorem three_hop {A E} (H0 : hop A) (H1 H2 : hop nat) (s0 s1 : nat -> option nat) (own : nat -> option nat)
  (c0 : nat -> option E) (c1 w1 w2 : nat -> option request) (R0 : E -> request -> Prop) (RF M : request -> request -> Prop)
  (tr : list gev) :
  TransSource H0 H1 s0 -> TransInj H1 s0 -> TransSource H1 H2 s1 -> TransInj H2 s1 ->
  BridgeSafe H1 -> (forall p j, own p = Some j <-> Own H1 p j) ->
  HopSI H0 -> HopSI H2 -> Exclusive (hr H2) ->
  SemFull _ _ _ H1 s0 c0 w1 R0 -> SemFull _ _ _ H2 s1 c1 w2 RF ->
  (forall p j b, Own H1 p j -> w1 j = Some b -> exists b', c1 p = Some b' /\ M b b') ->
  LifeSafe (local 0 tr) -> LifeSafe (local 1 tr) ->
  GlobalCoherence (H3f H0 H1 H2) (src3 s0 s1) tr -> CommitOnce tr -> CommitCover (H3f H0 H1 H2) tr 1 ->
  E2E3 H0 H1 H2 s0 s1 own c0 w2 R0 RF M tr.
Proof.
  intros TS0 TI0 TS1 TI1 B OF S0 S2 X2 SF0 SF1 MS L0 L1 GC O C. unfold E2E3.
  apply (chain_e2e_strong (@U3 A) (H3f H0 H1 H2) (src3 s0 s1) (fun _ => own) (@CR3 E) CW3 (cr3 c0 c1) (cw3 w1 w2) (rel3 R0 RF) (@mid3 E M) 1 tr);
    try assumption; intros [|[|k]] Lk; try lia; cbv beta; first [assumption | split; assumption | exact MS].
Qed.

Lemma nth_error_combine_l {A B} (l : list A) (l' : list B) c d : length l' = length l -> c < length l ->
  exists y, nth_error (combine l l') c = Some (nth c l d, y).
Proof. revert l' c. induction l as [|a l IH]; intros [|b l'] [|c] E L; cbn in *; try lia; eauto. apply IH; lia. Qed.

(** ** SD138: HTTP/2 -> HTTP/1.1 -> HTTP/1.1 *)
Section H2J.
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

  Local Abbreviation Stp := (HStep p r limit early hostv buffering part hp ch wb mr2).
  Local Abbreviation KS := (KStep hj Stp h_s2 fwd wb3 P3 mr3).
  Local Abbreviation got s := (s_got byte qwrite request s).

  Lemma h2A_own S ks c s x : HopSI (h2A hp S ks) -> nth_error (combine (h_cm S) ks) c = Some (s, x) -> Own (h2A hp S ks) c s.
  Proof.
    intros SI E.
    assert (Em : exists f, nth_error (hr (h2A hp S ks)) c = Some (RM (HStream s) f))
      by (cbn [h2A hr]; unfold h2_r; rewrite nth_error_map, E; eexists; reflexivity).
    destruct Em as (f & Em). destruct (SI _ (nth_error_In _ _ Em)) as (w & Iw & Ow).
    exists (RM (HStream s) f), w. split; [exact Em|]. split; [exact Iw|]. split; [|exact Ow].
    cbn [h2A hw] in Iw. destruct (in_h2_w _ _ Iw) as (s' & _ & ->). destruct Ow as (Aw & _). cbn in Aw.
    injection Aw as ->. reflexivity.
  Qed.

  Lemma h2_x0 : got (h_s2 (hinit hp)) = [].
  Proof. reflexivity. Qed.
  Lemma h2_finit : ncm2 (hinit hp) = 0.
  Proof. reflexivity. Qed.
  Lemma h2_fstep x x' : Stp x x' ->
    (length (got (h_s2 x')) = length (got (h_s2 x)) /\ ncm2 x <= ncm2 x') \/
    (ncm2 x' = ncm2 x /\ length (got (h_s2 x)) <= length (got (h_s2 x'))).
  Proof.
    intros St. unfold ncm2. destruct St as [Y f res c' hst' I' nw _ _ _ _ _|Y e s2' _ S2]; cbn.
    - left. rewrite length_app. split; [reflexivity|lia].
    - right. split; [reflexivity|exact (step_got_mono _ _ _ _ _ _ S2)].
  Qed.

  Lemma h2_fgot y y' : Stp y y' -> got (h_s2 y') = got (h_s2 y) \/ exists q, got (h_s2 y') = got (h_s2 y) ++ [q].
  Proof. intros St. destruct St as [Y f res c' hst' I' nw _ _ _ _ _|Y e s2' _ S2]; [left; reflexivity|exact (step_got_one _ _ _ _ _ _ S2)]. Qed.

  Lemma h2_kws Y Y' : KS Y Y' -> exists d, h_ws (fst Y') = h_ws (fst Y) ++ d.
  Proof.
    intros St. destruct St as [x x' s Sx _|x x' s s' q Sx _ _|x s s' e _ _]; cbn; [| |exists []; rewrite app_nil_r; reflexivity];
      destruct Sx; cbn; eexists; first [reflexivity|rewrite app_nil_r; reflexivity].
  Qed.

  (** SD138: [JointReach] and [rt_ok] (configuration) give the three-hop conclusion,
      with every premise of [three_hop] derived from the joint run. *)
  Theorem h2_joint_e2e K h : ReachH _ (k0 hj (hinit hp)) KS K h -> rt_ok (h_ws (fst K)) ->
    exists hx t1 t3, ReachH _ (hinit hp) Stp (fst K) hx /\
      Exec byte qwrite request wb qw_ok_ws_rt mr2 (h_s2 (fst K) :: t1) /\ Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let S := fst K in
      let A := h2A hp S (ghost _ (hinit hp) hl _ hk hx S) in let B1 := h2B wb me S t1 in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s0 := srcw (h_ws S) in let s1 := srcw (s_fwd _ _ _ (snd K)) in let own := idown (length (got (h_s2 S))) in
      let tr := ktrace hj h_s2 ncm2 (fun c => nth c (h_cm S) 0) h K in
      BridgeSafe B1 /\ (forall p j, own p = Some j <-> Own B1 p j) /\
      (forall p j b, Own B1 p j -> cb2 S j = Some b -> exists b', cr1 hj h_s2 S p = Some b' /\ MidR qw_full_ws req_sim qw_ok_ws_rt qw_full b b') /\
      GlobalCoherence (H3f A B1 B2) (src3 s0 s1) tr /\ CommitOnce tr /\ CommitCover (H3f A B1 B2) tr 1 /\
      LifeSafe (local 0 tr) /\ LifeSafe (local 1 tr) /\
      E2E3 A B1 B2 s0 s1 own (ca2 S) (cw2 cv3 (snd K)) (Rel2 hostv) (RelF fwd cv3) (MidR qw_full_ws req_sim qw_ok_ws_rt qw_full) tr.
  Proof.
    intros H Rt.
    destruct (kfront hj (hinit hp) Stp h_s2 fwd wb3 P3 mr3 K h H) as (hx & Hx).
    assert (HR : HReach p r limit early hostv buffering part hp ch wb mr2 (fst K)) by (apply h2_joint_iff; eauto).
    destruct (h2_exec_of_run _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 _ hx Hx Rt) as (t1 & X1).
    destruct (kinv hj (hinit hp) Stp h_s2 fwd wb3 P3 mr3 h2_x0 K h H) as (R3r & Ef3 & _).
    destruct (reach_exec _ _ _ _ _ _ _ R3r) as (t3 & X3).
    exists hx, t1, t3. split; [exact Hx|]. split; [exact X1|]. split; [exact X3|].
    intros S A B1 B2 s0 s1 own tr.
    destruct (h2_h1_translation _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 Hf2 Hs2 me Hmf Hne S hx t1 Hx Rt X1)
      as (SA & _ & TS0 & TI0 & _ & _ & _ & _ & SF0 & _).
    fold A in SA, TS0, TI0. fold B1 in TS0, TI0, SF0.
    destruct (joint_seg hj (hinit hp) Stp h_s2 wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf Hne fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3
                h2_x0 ncm2 h2_finit qw_full cv3 K h t1 t3 H X1 X3) as (TS1 & TI1 & SI2 & XB2 & MS & SF1).
    destruct (h1_bridge wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf Hne _ _ X1) as (BS & OwnI & LR1 & _).
    pose proof (h1_owner wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf Hne _ _ X1) as OF.
    destruct (h1_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3) as (_ & OwnI3 & LR3 & _).
    destruct (hreach_h2f _ _ _ _ _ _ _ _ _ _ _ S HR) as (_ & Ef & _).
    destruct (h2_chain_safe _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 Hf2 Hs2 S HR Rt) as (_ & _ & Lwc).
    assert (MS' : forall p j b, Own B1 p j -> cb2 S j = Some b -> exists b', cr1 hj h_s2 S p = Some b' /\ MidR qw_full_ws req_sim qw_ok_ws_rt qw_full b b').
    { intros p0 j b O E. apply (MS p0 j b O). unfold cw1. fold S. rewrite Ef. exact E. }
    assert (Bd01 : forall Z, In Z (h ++ [K]) -> n1 hj h_s2 Z <= n0 hj ncm2 Z).
    { intros Z Hz. destruct (hist_prefix (k0 hj (hinit hp)) KS (fun Y => h_ws (fst Y)) h2_kws K h H Z Hz) as (RZ & d & Ed).
      apply reachh_iff in RZ as (hz & HZ). destruct (kfront hj (hinit hp) Stp h_s2 fwd wb3 P3 mr3 Z hz HZ) as (hzx & HZx).
      assert (HRZ : HReach p r limit early hostv buffering part hp ch wb mr2 (fst Z)) by (apply h2_joint_iff; eauto).
      assert (RtZ : rt_ok (h_ws (fst Z))) by (unfold rt_ok in *; rewrite Ed in Rt; apply Forall_app in Rt; tauto).
      destruct (h2_chain_safe _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 Hf2 Hs2 _ HRZ RtZ) as (_ & P & L).
      pose proof (prefix_by_length _ _ _ P) as Lg. rewrite length_map in Lg. unfold n0, n1, ncm2. lia. }
    destruct (joint_trace hj (hinit hp) Stp h_s2 fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 h2_x0 ncm2 h2_finit h2_fstep
                (fun c => nth c (h_cm S) 0) K h H Bd01) as (L0 & L1 & C0 & C1 & C2 & Ck & Sg & Cv0 & Cv1 & Cv2 & O).
    fold tr in L0, L1, C0, C1, C2, Ck, Sg, Cv0, Cv1, Cv2, O.
    set (ks := ghost _ (hinit hp) hl _ hk hx S) in A.
    destruct (h2_joint p r limit early hostv buffering part hp ch wb mr2 S hx Hx) as (KT & _). fold ks in KT.
    destruct (hreach_timed _ _ _ _ _ _ _ _ _ _ _ S ks KT) as (Lk & _).
    destruct (hreach_inputs _ _ _ _ _ _ _ _ _ _ _ S HR) as (_ & Em & _).
    assert (Lk' : length ks = length (h_cm S)) by (rewrite Lk, <- Em, length_map; reflexivity).
    assert (LA : length (hr A) = length (h_cm S)) by (unfold A, h2A, h2_r; cbn [hr]; rewrite length_map, length_combine; lia).
    unfold n0, n1, n2, ncm2 in *. fold S in C0, C1, C2, Sg, Cv0, Cv1, Cv2.
    assert (GC : GlobalCoherence (H3f A B1 B2) (src3 s0 s1) tr).
    { split.
      - intros t k p0 j E. pose proof (Ck t k p0 j E) as Lk2. destruct k as [|[|[|k]]]; [| | |lia]; cbn [H3f].
        + destruct (C0 t p0 j E) as (Lp & ->). destruct (nth_error_combine_l (h_cm S) ks p0 0 Lk' Lp) as (y & Ey).
          exact (h2A_own S ks p0 _ y SA Ey).
        + destruct (C1 t p0 j E) as (Lp & ->). apply OwnI. auto.
        + destruct (C2 t p0 j E) as (Lp & ->). apply OwnI3. auto.
      - intros t k j i E. destruct (Sg t k j i E) as (-> & [(-> & Lj)|(-> & Lj)]); cbn [src3]; unfold s0, s1, srcw.
        + destruct (Nat.ltb_spec j (length (h_ws S))); [reflexivity|lia].
        + rewrite Ef3, length_map. change (fst K) with S. destruct (Nat.ltb_spec j (length (got (h_s2 S)))); [reflexivity|lia]. }
    assert (CC : CommitCover (H3f A B1 B2) tr 1).
    { intros k p0 Lk2 Lp. destruct k as [|[|[|k]]]; [| | |lia].
      - change (p0 < length (hr A)) in Lp. rewrite LA in Lp. destruct (Cv0 p0 Lp) as (t & E). eauto.
      - change (p0 < length (hr (h1hop byte qwrite request wb me (h_s2 (fst K) :: t1) (h_s2 (fst K))))) in Lp. rewrite LR1 in Lp. destruct (Cv1 p0 Lp) as (t & E). eauto.
      - change (p0 < length (hr (h1hop byte qwrite request wb3 me3 (snd K :: t3) (snd K)))) in Lp. rewrite LR3 in Lp. destruct (Cv2 p0 Lp) as (t & E). eauto. }
    split; [exact BS|]. split; [exact OF|]. split; [exact MS'|]. split; [exact GC|]. split; [exact O|]. split; [exact CC|].
    split; [exact L0|]. split; [exact L1|].
    apply (three_hop A B1 B2 s0 s1 own (ca2 S) (cr1 hj h_s2 S) (cb2 S) (cw2 cv3 (snd K))); assumption.
  Qed.
End H2J.

(** ** SD139: HTTP/3 -> HTTP/1.1 -> HTTP/1.1 *)
Section H3J.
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

  Local Abbreviation Stp3 := (J3TS lim early reject mp qpf sget promised hostv buffering part wb mr2).
  Local Abbreviation KS := (KStep g3 Stp3 gs2 fwd wb3 P3 mr3).
  Local Abbreviation got s := (s_got byte qwrite request s).
  Local Abbreviation cm X := (t_cm (j_h3 (g_s X))).

  Lemma h3A_own X c s x : HopSI (h3A X) -> nth_error (combine (cm X) (g_lt X)) c = Some (s, x) -> Own (h3A X) c s.
  Proof.
    intros SI E.
    assert (Em : exists f, nth_error (hr (h3A X)) c = Some (RM (QStream s) f))
      by (cbn [h3A hr]; unfold h3_r; rewrite nth_error_map, E; eexists; reflexivity).
    destruct Em as (f & Em). destruct (SI _ (nth_error_In _ _ Em)) as (w & Iw & Ow).
    exists (RM (QStream s) f), w. split; [exact Em|]. split; [exact Iw|]. split; [|exact Ow].
    cbn [h3A hw] in Iw. destruct (in_h3_w _ _ Iw) as (s' & _ & ->). destruct Ow as (Aw & _). cbn in Aw.
    injection Aw as ->. reflexivity.
  Qed.

  Lemma h3_x0 : got (gs2 (g3init t0)) = [].
  Proof. reflexivity. Qed.
  Lemma h3_finit : ncm3 (g3init t0) = 0.
  Proof. reflexivity. Qed.
  Lemma h3_fstep x x' : Stp3 x x' ->
    (length (got (gs2 x')) = length (got (gs2 x)) /\ ncm3 x <= ncm3 x') \/
    (ncm3 x' = ncm3 x /\ length (got (gs2 x)) <= length (got (gs2 x'))).
  Proof.
    intros St. unfold ncm3, gs2. destruct St as [Y t' nw ev L _|Y e s2' _ S2]; cbn.
    - left. split; [reflexivity|]. destruct L as [|t1 t' nw Hs _]; cbn; [lia|].
      destruct Hs; cbn; rewrite ?length_app; lia.
    - right. split; [reflexivity|exact (step_got_mono _ _ _ _ _ _ S2)].
  Qed.

  Lemma h3_fgot y y' : Stp3 y y' -> got (gs2 y') = got (gs2 y) \/ exists q, got (gs2 y') = got (gs2 y) ++ [q].
  Proof. intros St. destruct St as [Y t' nw ev L _|Y e s2' _ S2]; [left; reflexivity|exact (step_got_one _ _ _ _ _ _ S2)]. Qed.

  Lemma h3_kws Y Y' : KS Y Y' -> exists d, gw (fst Y') = gw (fst Y) ++ d.
  Proof.
    assert (Ap : forall Y Y', Stp3 Y Y' -> exists d, gw Y' = gw Y ++ d).
    { intros Z Z' St. unfold gw. destruct St as [Z t' nw ev L _|Z e s2' _ _]; cbn; [|exists []; rewrite app_nil_r; reflexivity].
      destruct L as [|t1 t' nw Hs _]; cbn; [exists []; rewrite app_nil_r; reflexivity|].
      destruct Hs; cbn; first [exists []; rewrite app_nil_r; reflexivity|eexists; reflexivity]. }
    intros St. destruct St as [x x' s Sx _|x x' s s' q Sx _ _|x s s' e _ _]; cbn; [exact (Ap _ _ Sx)|exact (Ap _ _ Sx)|].
    exists []. rewrite app_nil_r. reflexivity.
  Qed.

  Lemma h3_front X h : ReachH _ (g3init t0) Stp3 X h -> J3Reach lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 (g_s X).
  Proof. intros H. destruct (h3_joint _ _ _ _ _ _ _ _ _ _ _ _ t0 X h H) as (K & _). apply j3t_iff. eauto. Qed.

  (** SD139: as [h2_joint_e2e], for the HTTP/3 front ([J3TS]). *)
  Theorem h3_joint_e2e K h : ReachH _ (k0 g3 (g3init t0)) KS K h -> rt_ok (gw (fst K)) ->
    exists hx t1 t3, ReachH _ (g3init t0) Stp3 (fst K) hx /\
      Exec byte qwrite request wb qw_ok_ws_rt mr2 (gs2 (fst K) :: t1) /\ Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let X := fst K in
      let A := h3A X in let B1 := h3B wb me X t1 in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s0 := srcw (gw X) in let s1 := srcw (s_fwd _ _ _ (snd K)) in let own := idown (length (got (gs2 X))) in
      let tr := ktrace g3 gs2 ncm3 (fun c => nth c (cm X) 0) h K in
      BridgeSafe B1 /\ (forall p j, own p = Some j <-> Own B1 p j) /\
      (forall p j b, Own B1 p j -> cb3 X j = Some b -> exists b', cr1 g3 gs2 X p = Some b' /\ MidR qw_full_ws req_sim qw_ok_ws_rt qw_full b b') /\
      GlobalCoherence (H3f A B1 B2) (src3 s0 s1) tr /\ CommitOnce tr /\ CommitCover (H3f A B1 B2) tr 1 /\
      LifeSafe (local 0 tr) /\ LifeSafe (local 1 tr) /\
      E2E3 A B1 B2 s0 s1 own (ca3 X) (cw2 cv3 (snd K)) (Rel3 reject hostv) (RelF fwd cv3) (MidR qw_full_ws req_sim qw_ok_ws_rt qw_full) tr.
  Proof.
    intros H Rt.
    destruct (kfront g3 (g3init t0) Stp3 gs2 fwd wb3 P3 mr3 K h H) as (hx & Hx).
    pose proof (h3_front _ _ Hx) as HR.
    destruct (h3_exec_of_run _ _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 t0 _ hx Hx Rt) as (t1 & X1).
    destruct (kinv g3 (g3init t0) Stp3 gs2 fwd wb3 P3 mr3 h3_x0 K h H) as (R3r & Ef3 & _).
    destruct (reach_exec _ _ _ _ _ _ _ R3r) as (t3 & X3).
    exists hx, t1, t3. split; [exact Hx|]. split; [exact X1|]. split; [exact X3|].
    intros X A B1 B2 s0 s1 own tr.
    destruct (h3_h1_translation _ _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 t0 Hf2 Hs2 me Hmf Hne X hx t1 Hx Rt X1)
      as (SA & _ & TS0 & TI0 & _ & _ & _ & _ & SF0 & _).
    destruct (joint_seg g3 (g3init t0) Stp3 gs2 wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf Hne fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3
                h3_x0 ncm3 h3_finit qw_full cv3 K h t1 t3 H X1 X3) as (TS1 & TI1 & SI2 & XB2 & MS & SF1).
    destruct (h1_bridge wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf Hne _ _ X1) as (BS & OwnI & LR1 & _).
    pose proof (h1_owner wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf Hne _ _ X1) as OF.
    destruct (h1_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3) as (_ & OwnI3 & LR3 & _).
    destruct (g3_front_facts _ _ _ _ _ _ _ _ _ _ _ _ _ X HR) as (Ef & Em & Fl).
    assert (Lwc : length (gw X) = length (cm X)).
    { pose proof (Forall2_length Fl) as L1. apply (f_equal (@length _)) in Em. rewrite length_map in Em. unfold glog in *. lia. }
    assert (MS' : forall p j b, Own B1 p j -> cb3 X j = Some b -> exists b', cr1 g3 gs2 X p = Some b' /\ MidR qw_full_ws req_sim qw_ok_ws_rt qw_full b b').
    { intros p0 j b O E. apply (MS p0 j b O). unfold cw1. fold X. rewrite Ef. exact E. }
    assert (Bd01 : forall Z, In Z (h ++ [K]) -> n1 g3 gs2 Z <= n0 g3 ncm3 Z).
    { intros Z Hz. destruct (hist_prefix (k0 g3 (g3init t0)) KS (fun Y => gw (fst Y)) h3_kws K h H Z Hz) as (RZ & d & Ed).
      apply reachh_iff in RZ as (hz & HZ). destruct (kfront g3 (g3init t0) Stp3 gs2 fwd wb3 P3 mr3 Z hz HZ) as (hzx & HZx).
      pose proof (h3_front _ _ HZx) as HRZ.
      assert (RtZ : rt_ok (gw (fst Z))) by (unfold rt_ok in *; rewrite Ed in Rt; apply Forall_app in Rt; tauto).
      destruct (h3_chain_safe _ _ _ _ _ _ _ _ _ _ _ _ t0 Hhost Hpart Hf2 Hs2 _ HRZ RtZ) as (_ & P).
      destruct (g3_front_facts _ _ _ _ _ _ _ _ _ _ _ _ _ (fst Z) HRZ) as (_ & EmZ & FlZ).
      pose proof (prefix_by_length _ _ _ P) as Lg. rewrite length_map in Lg.
      pose proof (Forall2_length FlZ) as L1. apply (f_equal (@length _)) in EmZ. rewrite length_map in EmZ.
      unfold n0, n1, ncm3, gs2. unfold gw, glog in *. lia. }
    destruct (joint_trace g3 (g3init t0) Stp3 gs2 fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 h3_x0 ncm3 h3_finit h3_fstep
                (fun c => nth c (cm X) 0) K h H Bd01) as (L0 & L1 & C0 & C1 & C2 & Ck & Sg & Cv0 & Cv1 & Cv2 & O).
    fold tr in L0, L1, C0, C1, C2, Ck, Sg, Cv0, Cv1, Cv2, O.
    destruct (h3_joint _ _ _ _ _ _ _ _ _ _ _ _ t0 X hx Hx) as (KT & _).
    destruct (j3t_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ KT) as (_ & _ & Ll & _).
    assert (Ll' : length (g_lt X) = length (cm X)).
    { rewrite Ll. apply (f_equal (@length _)) in Em. rewrite length_map in Em. unfold glog in Em. exact Em. }
    assert (LA : length (hr A) = length (cm X)) by (unfold A, h3A, h3_r; cbn [hr]; rewrite length_map, length_combine; lia).
    unfold n0, n1, n2, ncm3 in *. fold X in C0, C1, C2, Sg, Cv0, Cv1, Cv2.
    assert (GC : GlobalCoherence (H3f A B1 B2) (src3 s0 s1) tr).
    { split.
      - intros t k p0 j E. pose proof (Ck t k p0 j E) as Lk2. destruct k as [|[|[|k]]]; [| | |lia]; cbn [H3f].
        + destruct (C0 t p0 j E) as (Lp & ->). destruct (nth_error_combine_l (cm X) (g_lt X) p0 0 Ll' Lp) as (y & Ey).
          exact (h3A_own X p0 _ y SA Ey).
        + destruct (C1 t p0 j E) as (Lp & ->). apply OwnI. auto.
        + destruct (C2 t p0 j E) as (Lp & ->). apply OwnI3. auto.
      - intros t k j i E. destruct (Sg t k j i E) as (-> & [(-> & Lj)|(-> & Lj)]); cbn [src3]; unfold s0, s1, srcw.
        + destruct (Nat.ltb_spec j (length (gw X))); [reflexivity|lia].
        + rewrite Ef3, length_map. change (fst K) with X. destruct (Nat.ltb_spec j (length (got (gs2 X)))); [reflexivity|lia]. }
    assert (CC : CommitCover (H3f A B1 B2) tr 1).
    { intros k p0 Lk2 Lp. destruct k as [|[|[|k]]]; [| | |lia].
      - change (p0 < length (hr A)) in Lp. rewrite LA in Lp. destruct (Cv0 p0 Lp) as (t & E). eauto.
      - change (p0 < length (hr (h1hop byte qwrite request wb me (gs2 (fst K) :: t1) (gs2 (fst K))))) in Lp. rewrite LR1 in Lp.
        destruct (Cv1 p0 Lp) as (t & E). eauto.
      - change (p0 < length (hr (h1hop byte qwrite request wb3 me3 (snd K :: t3) (snd K)))) in Lp. rewrite LR3 in Lp.
        destruct (Cv2 p0 Lp) as (t & E). eauto. }
    split; [exact BS|]. split; [exact OF|]. split; [exact MS'|]. split; [exact GC|]. split; [exact O|]. split; [exact CC|].
    split; [exact L0|]. split; [exact L1|].
    apply (three_hop A B1 B2 s0 s1 own (ca3 X) (cr1 g3 gs2 X) (cb3 X) (cw2 cv3 (snd K))); assumption.
  Qed.
End H3J.

(** ** SD140: two nonempty joint runs *)
Lemma me_sp_faithful_ok : MsgFaithful byte qwrite request ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) me_sp.
Proof.
  intros w y q r c Pw E. destruct (spec_full_exact_sp strict) as [_ Hf].
  destruct (Hf w y q r c Pw E) as [_ ->]. unfold me_sp. rewrite E, length_app. lia.
Qed.

Lemma qw_bytes_sp_ne_ok w : qw_ok w -> ReqFwdSp.qw_bytes_sp w <> [].
Proof.
  intros _ E. apply (f_equal (@length _)) in E. unfold ReqFwdSp.qw_bytes_sp, ReqFwdSp.qser_sp in E.
  rewrite length_app in E. cbn [length] in E. lia.
Qed.

Local Abbreviation Step3x := (CompTrace.Step byte qwrite request ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)).

Lemma rd3_step s s' : rd3 s = Some s' -> Step3x s (ERead qwrite) s'.
Proof.
  unfold rd3. destruct (s_bclosed _ _ _ s) eqn:B; [discriminate|].
  destruct (spec_full_mr strict (avail byte qwrite request ReqFwdSp.qw_bytes_sp s)) as [q r c| |] eqn:E; intros Hs; try discriminate Hs.
  injection Hs as <-. apply SReadAcc; assumption.
Qed.

Lemma hop2_run {X} (x : X) (StpX : X -> X -> Prop) (s1 : X -> CompTrace.st byte qwrite request) fw x0 hk got s3 :
  ReachH _ (k0 X x0) (KStep X StpX s1 fw ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)) (x, hop2_s0 got fw) hk ->
  hop2_fin got fw = Some s3 ->
  ReachH _ (k0 X x0) (KStep X StpX s1 fw ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)) (x, s3)
    (hk ++ [(x, hop2_s0 got fw)] ++ [(x, hop2_s1 got fw)] ++
       match rd3 (hop2_s1 got fw) with Some s => [(x, s)] | None => [] end).
Proof.
  intros H F. unfold hop2_fin in F. destruct (rd3 (hop2_s1 got fw)) as [s2|] eqn:E1; [|discriminate F].
  rewrite !app_assoc. eapply RHS; [eapply RHS; [eapply RHS; [exact H|]|]|].
  - apply KB with (e := EDeliver qwrite (length (wire _ _ _ ReqFwdSp.qw_bytes_sp (hop2_s0 got fw)))); [exact I|]. apply SDeliver; cbn; lia.
  - apply KB with (e := ERead qwrite); [exact I|]. exact (rd3_step _ _ E1).
  - apply KB with (e := ERead qwrite); [exact I|]. exact (rd3_step _ _ F).
Qed.

Theorem h2_joint_nonvacuous :
  let fw := ChainTrace.fwd_of hostv_h2 true part_h2 in
  let Stp := HStep H2State.p_lenient H2State.RServer 100 false hostv_h2 true part_h2 Hpack.p_std ch_ex
               ReqFwdSp.qw_bytes_sp (spec_full_mr strict) in
  exists K h, ReachH _ (k0 hj (hinit Hpack.p_std)) (KStep hj Stp h_s2 fw ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)) K h /\
    rt_ok (h_ws (fst K)) /\
    length (h_cm (fst K)) = 2 /\ length (s_got _ _ _ (h_s2 (fst K))) = 2 /\ length (s_got _ _ _ (snd K)) = 2 /\
    exists hx t1 t3, ReachH _ (hinit Hpack.p_std) Stp (fst K) hx /\
      Exec byte qwrite request ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) (snd K :: t3) /\
      let S := fst K in
      let A := h2A Hpack.p_std S (ghost _ (hinit Hpack.p_std) hl _ hk hx S) in
      let B1 := h2B ReqFwdSp.qw_bytes_sp me_sp S t1 in let B2 := hop2 ReqFwdSp.qw_bytes_sp me_sp (snd K) t3 in
      let s0 := srcw (h_ws S) in let s1 := srcw (s_fwd _ _ _ (snd K)) in
      let own := idown (length (s_got _ _ _ (h_s2 S))) in
      let tr := ktrace hj h_s2 ncm2 (fun c => nth c (h_cm S) 0) h K in
      length (hr B2) = 2 /\ BridgeSafe B1 /\ GlobalCoherence (H3f A B1 B2) (src3 s0 s1) tr /\ CommitOnce tr /\
      CommitCover (H3f A B1 B2) tr 1 /\
      E2E3 A B1 B2 s0 s1 own (ca2 S) (cw2 qw_full (snd K)) (Rel2 hostv_h2) (RelF fw qw_full)
        (MidR qw_full_ws req_sim qw_ok_ws_rt qw_full) tr.
Proof.
  intros fw Stp. destruct h2_joint_run as (S & s3 & HS & Rt & Ok & L0 & L1 & F & L3).
  pose proof (part_ok part_h2 (fun _ => eq_refl)) as Hp.
  pose proof (run_d_reach S HS) as HR. apply h2_joint_iff in HR as (hx0 & Hx0).
  assert (Fo : Forall (fun q => qw_ok (fw q)) (s_got _ _ _ (h_s2 S))).
  { apply Forall_forall. intros q Iq. apply ChainTrace.fwd_of_ok; [exact Hp|]. rewrite forallb_forall in Ok. exact (Ok q Iq). }
  destruct (lift hj (hinit Hpack.p_std) Stp h_s2 fw ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) eq_refl S hx0 Hx0
              (h2_fgot _ _ _ _ _ _ _ _ _ ReqFwdSp.qw_bytes_sp (spec_full_mr strict)) Fo) as (hk & Hk).
  pose proof (hop2_run S Stp h_s2 fw (hinit Hpack.p_std) hk _ s3 Hk F) as HK.
  set (h := hk ++ _) in HK.
  exists (S, s3), h. split; [exact HK|]. split; [exact Rt|]. split; [exact L0|]. split; [exact L1|]. split; [exact L3|].
  destruct (h2_joint_e2e _ _ _ _ _ _ _ _ _ hostv_h2_ok Hp _ _ (spec_full_tr_ws_sp strict) (spec_full_stable strict) me_sp
              me_sp_faithful qw_bytes_sp_ne fw _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) me_sp me_sp_faithful_ok
              qw_bytes_sp_ne_ok qw_full (S, s3) h HK Rt)
    as (hx & t1 & t3 & Hx & X1 & X3 & BS & _ & _ & GC & O & CC & _ & _ & E).
  exists hx, t1, t3. split; [exact Hx|]. split; [exact X3|].
  destruct (h1_bridge _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) me_sp me_sp_faithful_ok qw_bytes_sp_ne_ok _ _ X3)
    as (_ & _ & LR3 & _).
  split; [cbn [snd] in LR3 |- *; unfold hop2; rewrite LR3; exact L3|]. auto.
Qed.

Theorem h3_joint_nonvacuous :
  let fw := ChainTrace.fwd_of hostv3 true part3 in
  let Stp3 := J3TS 100 false reject3 H3Msg.p_h3 Qpack.q_impatient sget3 1 hostv3 true part3 ReqFwdSp.qw_bytes_sp
                (spec_full_mr strict) in
  exists K h, ReachH _ (k0 g3 (g3init QpackH3.ex_t0)) (KStep g3 Stp3 gs2 fw ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict)) K h /\
    rt_ok (gw (fst K)) /\
    ncm3 (fst K) = 2 /\ length (s_got _ _ _ (gs2 (fst K))) = 2 /\ length (s_got _ _ _ (snd K)) = 2 /\
    exists hx t1 t3, ReachH _ (g3init QpackH3.ex_t0) Stp3 (fst K) hx /\
      Exec byte qwrite request ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) (snd K :: t3) /\
      let X := fst K in
      let A := h3A X in let B1 := h3B ReqFwdSp.qw_bytes_sp me_sp X t1 in let B2 := hop2 ReqFwdSp.qw_bytes_sp me_sp (snd K) t3 in
      let s0 := srcw (gw X) in let s1 := srcw (s_fwd _ _ _ (snd K)) in
      let own := idown (length (s_got _ _ _ (gs2 X))) in
      let tr := ktrace g3 gs2 ncm3 (fun c => nth c (t_cm (j_h3 (g_s X))) 0) h K in
      length (hr B2) = 2 /\ BridgeSafe B1 /\ GlobalCoherence (H3f A B1 B2) (src3 s0 s1) tr /\ CommitOnce tr /\
      CommitCover (H3f A B1 B2) tr 1 /\
      E2E3 A B1 B2 s0 s1 own (ca3 X) (cw2 qw_full (snd K)) (Rel3 reject3 hostv3) (RelF fw qw_full)
        (MidR qw_full_ws req_sim qw_ok_ws_rt qw_full) tr.
Proof.
  intros fw Stp3. destruct h3_joint_run as (S & s3 & HS & Rt & Ok & L0 & L1 & F & L3).
  pose proof (part_ok part3 (fun _ => eq_refl)) as Hp.
  pose proof (run3_reach S HS) as HR. apply h3_joint_iff in HR as (Y & hx0 & <- & Hx0).
  assert (Fo : Forall (fun q => qw_ok (fw q)) (s_got _ _ _ (gs2 Y))).
  { apply Forall_forall. intros q Iq. apply ChainTrace.fwd_of_ok; [exact Hp|]. rewrite forallb_forall in Ok. exact (Ok q Iq). }
  destruct (lift g3 (g3init QpackH3.ex_t0) Stp3 gs2 fw ReqFwdSp.qw_bytes_sp qw_ok (spec_full_mr strict) eq_refl Y hx0 Hx0
              (h3_fgot _ _ _ _ _ _ _ _ _ _ ReqFwdSp.qw_bytes_sp (spec_full_mr strict)) Fo) as (hk & Hk).
  pose proof (hop2_run Y Stp3 gs2 fw (g3init QpackH3.ex_t0) hk _ s3 Hk F) as HK.
  set (h := hk ++ _) in HK.
  exists (Y, s3), h. split; [exact HK|]. split; [exact Rt|]. split; [exact L0|]. split; [exact L1|]. split; [exact L3|].
  destruct (h3_joint_e2e _ _ _ _ _ _ _ _ _ _ hostv3_ok Hp _ _ _ (spec_full_tr_ws_sp strict) (spec_full_stable strict) me_sp
              me_sp_faithful qw_bytes_sp_ne fw _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) me_sp me_sp_faithful_ok
              qw_bytes_sp_ne_ok qw_full (Y, s3) h HK Rt)
    as (hx & t1 & t3 & Hx & X1 & X3 & BS & _ & _ & GC & O & CC & _ & _ & E).
  exists hx, t1, t3. split; [exact Hx|]. split; [exact X3|].
  destruct (h1_bridge _ _ _ _ _ (spec_full_tr_sp strict) (spec_full_stable strict) me_sp me_sp_faithful_ok qw_bytes_sp_ne_ok _ _ X3)
    as (_ & _ & LR3 & _).
  split; [cbn [snd] in LR3 |- *; unfold hop2; rewrite LR3; exact L3|]. auto.
Qed.
