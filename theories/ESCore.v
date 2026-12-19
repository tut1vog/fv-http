(** * ES08 (file ESCore): the SD v1.0 chain theorems on asynchronous runs

    The H2 -> H1 -> H1 and H3 -> H1 -> H1 chains of [SDCoreJoint], with
    the intermediary's forwarding made asynchronous ([ESAsync]).

    [es_h2_boundary], [es_h3_boundary]: at every state of every
    asynchronous run, drained or not, the three hops (front at the
    asynchronous front [ax a], hop 1 at the same front, hop 2 at [ab a])
    satisfy [ChainBoundary] (each hop [HopSI] and [Exclusive]) and so
    [~ ChainSmuggling] -- the SD v1.0 chain-level definition.  Hops 0 and
    1 are properties of the front run alone ([ESAsync.es_front]); hop 2
    is a property of hop 2's state, which is that of a synchronous run
    ([ESSeg.es_hop2_reach]).  The premise is the same configuration
    premise [rt_ok] as [h2_joint_full], at the asynchronous front.

    [es_h2_drained_full], [es_h3_drained_full]: at a drained state the
    whole of [h2_joint_full] / [h3_joint_full] holds for the state
    itself ([ESSim.es_drained_reach]): [ChainIntegrityFull], with its
    lifecycle part over the trace [ktrace] of a synchronous run reaching
    it.  While the queue is not empty this second statement is not
    claimed: [ktrace] puts a commit on hop 1 and its write on hop 2 in
    the same step, which the asynchronous run does not do. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstH1 SpFull
  NgxPolicy NgxH2Pair ChainTrace H2Chain H3Chain SDMsg SDH1 SDGeneric SDGenericH1 SDGenericH2 SDGenericH2T
  SDGenericH3 SDObsJoint SDObsInst SDObsH23 SDTrans SDTransChain SDTransH23 SDTransRun SDTransMulti SDTransStrong
  SDTransJoint SDTransJointH SDSemPolicy SDSemJoint SDAudit SDConsolidate SDChainInt SDCore SDCoreJoint H2Run H3Run
  ESAsync ESSim ESSeg.
From FvHttp Require ReqFwdSp H2State Hpack H3Msg Qpack QpackH3 H2Msg SDSpec.
Import ListNotations.

Section H2E.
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
  Local Abbreviation ARun := (ARun hj (hinit hp) Stp h_s2 fwd wb3 P3 mr3).

  Theorem es_h2_boundary a t : ARun a t -> rt_ok (h_ws (ax hj a)) ->
    exists hx t1 t3, ReachH _ (hinit hp) Stp (ax hj a) hx /\
      Exec byte qwrite request wb qw_ok_ws_rt mr2 (h_s2 (ax hj a) :: t1) /\ Exec byte qwrite request wb3 P3 mr3 (ab hj a :: t3) /\
      let S := ax hj a in
      let A := h2A hp S (ghost _ (hinit hp) hl _ hk hx S) in let B1 := h2B wb me S t1 in let B2 := hop2 wb3 me3 (ab hj a) t3 in
      ChainBoundary (H3f A B1 B2) 2 /\ ~ ChainSmuggling (H3f A B1 B2) 2.
  Proof.
    intros H Rt. destruct (es_front _ _ _ _ _ _ _ _ _ _ H) as (hx & Hx).
    destruct (h2_exec_of_run _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 _ hx Hx Rt) as (t1 & X1).
    pose proof (es_hop2_reach hj (hinit hp) Stp h_s2 (h2_x0 hp)
                  fwd wb3 P3 mr3 a t H) as R3r.
    destruct (reach_exec _ _ _ _ _ _ _ R3r) as (t3 & X3).
    exists hx, t1, t3. split; [exact Hx|]. split; [exact X1|]. split; [exact X3|].
    intros S A B1 B2.
    destruct (h2_h1_translation _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 Hf2 Hs2 me Hmf Hne S hx t1 Hx Rt X1) as (SA & _).
    destruct (h2_writer_exclusive _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 Hf2 Hs2 me Hmf Hne S hx t1 Hx Rt X1) as (XA & _).
    destruct (h1_bridge wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf Hne _ _ X1) as ((SI1 & XB1 & _) & _).
    destruct (h1_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3) as ((SI2 & XB2 & _) & _).
    assert (CB : ChainBoundary (H3f A B1 B2) 2).
    { intros k Lk. destruct k as [|[|[|k]]]; [| | |lia]; cbn [H3f]; split; assumption. }
    split; [exact CB|exact (boundary_no_smuggling _ _ 2 CB)].
  Qed.

  Theorem es_h2_drained_full a t : ARun a t -> Drained hj h_s2 a -> rt_ok (h_ws (ax hj a)) ->
    exists h hx t1 t3, ReachH _ (k0 hj (hinit hp)) (KStep hj Stp h_s2 fwd wb3 P3 mr3) (ax hj a, ab hj a) h /\
      ReachH _ (hinit hp) Stp (ax hj a) hx /\
      Exec byte qwrite request wb qw_ok_ws_rt mr2 (h_s2 (ax hj a) :: t1) /\ Exec byte qwrite request wb3 P3 mr3 (ab hj a :: t3) /\
      let S := ax hj a in let K := (ax hj a, ab hj a) in
      let A := h2A hp S (ghost _ (hinit hp) hl _ hk hx S) in let B1 := h2B wb me S t1 in let B2 := hop2 wb3 me3 (ab hj a) t3 in
      let s0 := srcw (h_ws S) in let s1 := srcw (s_fwd _ _ _ (ab hj a)) in let own := idown (length (s_got _ _ _ (h_s2 S))) in
      let tr := ktrace hj h_s2 ncm2 (fun c => nth c (h_cm S) 0) h K in
      ChainIntegrityFull A B1 B2 s0 s1 own (ca2 S) (nth_error (s_got _ _ _ (ab hj a))) (EConf Dec2 (chain_spec hostv P2 P3s)) tr /\
      ~ ChainSmuggling (H3f A B1 B2) 2.
  Proof.
    intros H D Rt.
    destruct (es_drained_reach hj (hinit hp) Stp h_s2 fwd wb3 P3 mr3 (h2_x0 hp)
                a t H D) as (h & Hh).
    destruct (h2_joint_full p r limit early hostv buffering part hp ch Hhost Hpart wb mr2 Hf2 Hs2 me Hmf Hne fwd wb3 view3 R3 P3
                mr3 Hf3 Hs3 me3 Hmf3 Hne3 cv3 P2 P3s HF HR3 _ h Hh Rt) as (hx & t1 & t3 & Hx & X1 & X3 & F).
    exists h, hx, t1, t3. auto.
  Qed.
End H2E.

Section H3E.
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
  Local Abbreviation ARun := (ARun g3 (g3init t0) Stp3 gs2 fwd wb3 P3 mr3).

  Lemma g3_x0 : s_got _ _ _ (gs2 (g3init t0)) = [].
  Proof. reflexivity. Qed.

  Theorem es_h3_boundary a t : ARun a t -> rt_ok (gw (ax g3 a)) ->
    exists hx t1 t3, ReachH _ (g3init t0) Stp3 (ax g3 a) hx /\
      Exec byte qwrite request wb qw_ok_ws_rt mr2 (gs2 (ax g3 a) :: t1) /\ Exec byte qwrite request wb3 P3 mr3 (ab g3 a :: t3) /\
      let X := ax g3 a in
      let A := h3A X in let B1 := h3B wb me X t1 in let B2 := hop2 wb3 me3 (ab g3 a) t3 in
      ChainBoundary (H3f A B1 B2) 2 /\ ~ ChainSmuggling (H3f A B1 B2) 2.
  Proof.
    intros H Rt. destruct (es_front _ _ _ _ _ _ _ _ _ _ H) as (hx & Hx).
    destruct (h3_exec_of_run _ _ _ _ _ _ _ _ _ _ Hhost Hpart wb mr2 t0 _ hx Hx Rt) as (t1 & X1).
    pose proof (es_hop2_reach g3 (g3init t0) Stp3 gs2 g3_x0 fwd wb3 P3 mr3 a t H) as R3r.
    destruct (reach_exec _ _ _ _ _ _ _ R3r) as (t3 & X3).
    exists hx, t1, t3. split; [exact Hx|]. split; [exact X1|]. split; [exact X3|].
    intros X A B1 B2.
    destruct (h3_h1_translation lim early reject mp qpf sget promised hostv buffering part Hhost Hpart wb mr2 t0 Hf2 Hs2 me Hmf Hne
                X hx t1 Hx Rt X1) as (SA & _).
    destruct (h3_writer_exclusive lim early reject mp qpf sget promised hostv buffering part Hhost Hpart wb mr2 t0 Hf2 Hs2 me Hmf Hne
                X hx t1 Hx Rt X1) as (XA & _).
    destruct (h1_bridge wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf Hne _ _ X1) as ((SI1 & XB1 & _) & _).
    destruct (h1_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3) as ((SI2 & XB2 & _) & _).
    assert (CB : ChainBoundary (H3f A B1 B2) 2).
    { intros k Lk. destruct k as [|[|[|k]]]; [| | |lia]; cbn [H3f]; split; assumption. }
    split; [exact CB|exact (boundary_no_smuggling _ _ 2 CB)].
  Qed.

  Theorem es_h3_drained_full a t : ARun a t -> Drained g3 gs2 a -> rt_ok (gw (ax g3 a)) ->
    exists h hx t1 t3, ReachH _ (k0 g3 (g3init t0)) (KStep g3 Stp3 gs2 fwd wb3 P3 mr3) (ax g3 a, ab g3 a) h /\
      ReachH _ (g3init t0) Stp3 (ax g3 a) hx /\
      Exec byte qwrite request wb qw_ok_ws_rt mr2 (gs2 (ax g3 a) :: t1) /\ Exec byte qwrite request wb3 P3 mr3 (ab g3 a :: t3) /\
      let X := ax g3 a in let K := (ax g3 a, ab g3 a) in
      let A := h3A X in let B1 := h3B wb me X t1 in let B2 := hop2 wb3 me3 (ab g3 a) t3 in
      let s0 := srcw (gw X) in let s1 := srcw (s_fwd _ _ _ (ab g3 a)) in let own := idown (length (s_got _ _ _ (gs2 X))) in
      let tr := ktrace g3 gs2 ncm3 (fun c => nth c (t_cm (j_h3 (g_s X))) 0) h K in
      ChainIntegrityFull A B1 B2 s0 s1 own (ca3 X) (nth_error (s_got _ _ _ (ab g3 a))) (EConf (Dec3 reject) (chain_spec hostv P2 P3s)) tr /\
      ~ ChainSmuggling (H3f A B1 B2) 2.
  Proof.
    intros H D Rt.
    destruct (es_drained_reach g3 (g3init t0) Stp3 gs2 fwd wb3 P3 mr3 g3_x0 a t H D) as (h & Hh).
    destruct (h3_joint_full lim early reject mp qpf sget promised hostv buffering part Hhost Hpart wb mr2 t0 Hf2 Hs2 me Hmf Hne fwd
                wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 cv3 P2 P3s HF HR3 _ h Hh Rt) as (hx & t1 & t3 & Hx & X1 & X3 & F).
    exists h, hx, t1, t3. auto.
  Qed.
End H3E.
