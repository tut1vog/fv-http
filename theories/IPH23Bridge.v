(** * IP92-IP98 (file IPH23Bridge): resource-sensitive intent preservation on the H2/H3 -> H1 joint runs

    Intent Preservation (IP), phase V-A.  A bridge: it imports the
    frozen SD and mainline definitions (SDChainInt's [ChainIntegrity3],
    [EConf], [chain_spec], [h2_joint_chain_integrity],
    [h3_joint_chain_integrity]; SDTransH23's [h2A], [h3A], [ca2], [ca3];
    SDTransJoint's [hop2], [h1_bridge], [h1_owner]; SDSemJoint's [Dec2],
    [Dec3]) and changes nothing in them.  No new semantics: the content
    lists, the attribution and the policy are the ones the mainline
    theorems already state.

    IP92, the generic bridge.
    - [ri_lsound]: SD's [RequestIntegrity H0 Hn s c0 (nth_error Y) Pol]
      gives IPLinear.LinearSound [Pol X Y] on the actual attribution
      [OriginP Hn s], with two conditions only: [X] represents the source
      contents where they exist ([c0 i = Some a -> nth_error X i = Some
      a]) and [length Y <= length (hr Hn)].  No [WellAnchored], no
      length of [X].  The matching is built by finite choice from the
      commit integrity clause; its injectivity is [E2EExclusive]
      (IPSDBridge.e2e_exclusive_iff).  [cilin_sound]: the same from
      [ChainIntegrity3].
    - [cilin_iff]: under [WellAnchored] on the last hop and the two
      length equalities, [ChainIntegrity3] is exactly: boundary integrity
      of each of the three hops, [LinearSound] of the end-to-end policy
      on [OriginP], [CommitOnce] and [CommitCover] (IPLinearBridge.ri_linear
      in place of the [RequestIntegrity] conjunct).
    - [originp_chain2]: when the owner map of the middle hop is
      faithful ([OwnerFaithful] for one middle hop), [OriginP] of the
      composite source map [srcN (src3 s0 s1) own 1] is the relational
      composite [acomp (OriginP H1 s0) (OriginP H2 s1)] of the two
      segments' own attributions (IPMultiBridge.e2e3_srcN,
      IPMultiBridge.e2ep_acompN).  This is what [R] is in the instances.

    IP97, IP98, generic.
    - [ri_ounique], [ri_oexcl]: [RequestIntegrity] gives [OUnique] and
      [OExcl] of [OriginP] (no [WellAnchored]: uniqueness comes from the
      last clause of [CommitSemIntegrity]).
    - [lmatch_forced]: under [OUnique] every matching inside [R] is the
      source function of [R]: no matching is chosen.
    - [ri_witness]: for [Pol = EConf Dec P], each final commit [j] has
      one source position [i] that is at once its only attributed
      source, the matched position of every matching, the position of
      the source entry [e], whose decoding [rin] ([Dec e rin]) the final
      content [Conforms] to; and no other final commit is attributed to
      [i].  [dec2_fun], [dec3_fun]: both decoders are functional, so
      [rin] is determined by [e].

    IP93, IP95, the mainline facts (local [assert]s in
    SDTransH23.h2_h1_translation / h3_h1_translation, re-proved here
    with the same lemmas): [h2a_len], [h3a_len] (front commits = source
    log entries), [hop2_len] (back-end commits = [s_got]), [hop2_wa]
    (back-end writers are well anchored, SDTransJoint.h1_bridge).

    IP94, IP96, the instances.  [h2lin_sound], [h3lin_sound]: on every
    reachable joint run ([KStep] of the front and the HTTP/1.1 back end,
    [rt_ok] of the writes), with every hypothesis of
    SDChainInt.h2_joint_chain_integrity / h3_joint_chain_integrity:
    the mainline [ChainIntegrity3]; the source list [h_log S] / [glog X]
    has the length of hop A's commits and [s_got (snd K)] of hop B2's;
    [R = OriginP B2 s] for the mainline's [s] is the composite of the two
    HTTP/1.1 segments' attributions; [LinearSound (EConf Dec P) log
    s_got R]; and [ChainIntegrity3] is equivalent to boundary integrity,
    [LinearSound] and the trace properties.
    IP97: [h2lin_count], [h3lin_count] ([length s_got <= length log]),
    [h2lin_excl], [h3lin_excl] ([OExcl], [OUnique], forced matching).
    IP98: [h2lin_witness], [h3lin_witness]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstH1 SpFull
  NgxPolicy NgxH2Pair ChainTrace H2Chain H3Chain SDMsg SDH1 SDGeneric SDGenericH1 SDGenericH2 SDGenericH2T
  SDGenericH3 SDObsJoint SDObsInst SDObsH23 SDTrans SDTransChain SDTransH23 SDTransRun SDTransMulti SDTransStrong
  SDTransJoint SDTransJointH SDSemPolicy SDSemJoint SDAudit SDConsolidate H2Run H3Run SDChainInt.
From FvHttp Require H2State Hpack H3Msg Qpack QpackH3 H2Msg.
From FvHttp Require Import IPSeq IPOrigin3 IPAttrComp IPPathN IPSDBridge IPMultiBridge IPLinear IPLinearBridge.
Import ListNotations.

(** ** IP92: the generic bridge *)
Section Generic.
  Context {UA CA CF : Type} (H0 : hop UA) (Hn : hop nat) (s : nat -> option nat).

  Theorem ri_lsound (c0 : nat -> option CA) (Pol : CA -> CF -> Prop) (X : list CA) (Y : list CF) :
    (forall i a, c0 i = Some a -> nth_error X i = Some a) -> length Y <= length (hr Hn) ->
    RequestIntegrity H0 Hn s c0 (nth_error Y) Pol -> LinearSound Pol X Y (OriginP Hn s).
  Proof.
    intros Rep LY (_ & _ & EX & CSI).
    destruct (fin_choice (fun i j => OriginP Hn s i j /\ exists a c, nth_error X i = Some a /\ nth_error Y j = Some c /\ Pol a c)
                (length Y)) as (f & Hf).
    { intros j L. destruct (CSI j ltac:(lia)) as (j0 & i & a & c & O & Si & _ & Ea & Ec & P & _).
      exists i. split; [exists j0; split; assumption|]. exists a, c. split; [exact (Rep i a Ea)|]. auto. }
    exists f. split.
    - intros j j' L L' E. destruct (Hf j L) as (O & _). destruct (Hf j' L') as (O' & _). rewrite E in O.
      exact (proj1 (e2e_exclusive_iff Hn s) EX _ _ _ O O').
    - intros j y E. destruct (Hf j (nth_lt _ _ _ E)) as (O & a & c & Ea & Ec & P). rewrite E in Ec. injection Ec as <-.
      exists a. auto.
  Qed.

  Theorem ri_ounique (c0 : nat -> option CA) (cf : nat -> option CF) Pol :
    RequestIntegrity H0 Hn s c0 cf Pol -> OUnique (OriginP Hn s).
  Proof.
    intros (_ & _ & _ & CSI) i i' p (j & O & Si) (j' & O' & Si').
    destruct (CSI p (own_pos Hn p j O)) as (j1 & i1 & _ & _ & _ & _ & _ & _ & _ & _ & U).
    destruct (U j i O Si) as (_ & ->). destruct (U j' i' O' Si') as (_ & ->). reflexivity.
  Qed.

  Theorem ri_oexcl (c0 : nat -> option CA) (cf : nat -> option CF) Pol :
    RequestIntegrity H0 Hn s c0 cf Pol -> OExcl (OriginP Hn s).
  Proof. intros (_ & _ & EX & _). exact (proj1 (e2e_exclusive_iff Hn s) EX). Qed.
End Generic.

Theorem cilin_sound {A CA CF} (H0 : hop A) (H1 H2 : hop nat) s (c0 : nat -> option CA) (Pol : CA -> CF -> Prop)
  (X : list CA) (Y : list CF) tr :
  (forall i a, c0 i = Some a -> nth_error X i = Some a) -> length Y <= length (hr H2) ->
  ChainIntegrity3 H0 H1 H2 s c0 (nth_error Y) Pol tr -> LinearSound Pol X Y (OriginP H2 s).
Proof. intros Rep LY CI. exact (ri_lsound H0 H2 s c0 Pol X Y Rep LY (chain_e2e _ _ _ _ _ _ _ _ CI)). Qed.

Theorem cilin_iff {A CA CF} (H0 : hop A) (H1 H2 : hop nat) s (Pol : CA -> CF -> Prop) (X : list CA) (Y : list CF) tr :
  WellAnchored _ (hw H2) -> length X = length (hr H0) -> length Y = length (hr H2) ->
  (ChainIntegrity3 H0 H1 H2 s (nth_error X) (nth_error Y) Pol tr <->
   (forall k, k <= 2 -> HopSI (H3f H0 H1 H2 k) /\ Exclusive (hr (H3f H0 H1 H2 k))) /\
   LinearSound Pol X Y (OriginP H2 s) /\ CommitOnce tr /\ CommitCover (H3f H0 H1 H2) tr 1).
Proof. intros WA LX LY. unfold ChainIntegrity3. rewrite (ri_linear H0 H2 s Pol X Y WA LX LY). reflexivity. Qed.

Theorem originp_chain2 {A} (H0 : hop A) (H1 H2 : hop nat) (s0 s1 : nat -> option nat) (own : nat -> nat -> option nat) :
  OwnerFaithful (H3f H0 H1 H2) own 1 ->
  forall i p, OriginP H2 (srcN (src3 s0 s1) own 1) i p <-> acomp (OriginP H1 s0) (OriginP H2 s1) i p.
Proof.
  intros OF i p. etransitivity; [|exact (e2ep_acompN _ (H3f H0 H1 H2) (src3 s0 s1) 1 i p)].
  split; intros (j & Hj); exists j; [exact (proj2 (e2e3_srcN _ _ _ _ 1 OF i j p) Hj)|exact (proj1 (e2e3_srcN _ _ _ _ 1 OF i j p) Hj)].
Qed.

(** ** IP97, IP98: generic *)
Theorem lmatch_forced {M1 M2} (Q : M1 -> M2 -> Prop) X Y R f :
  LMatch Q X Y R f -> OUnique R -> forall j i, j < length Y -> R i j -> f j = i.
Proof.
  intros (_ & Hf) U j i L Ri. destruct (lt_nth Y j L) as (y & E). destruct (Hf j y E) as (x & _ & Rf & _). exact (U _ _ _ Rf Ri).
Qed.

Theorem ri_witness {UA E} (H0 : hop UA) (Hn : hop nat) s (Dec : E -> request -> Prop) (P : HopSpec) (X : list E) (Y : list request) :
  length Y <= length (hr Hn) -> RequestIntegrity H0 Hn s (nth_error X) (nth_error Y) (EConf Dec P) ->
  forall j c, nth_error Y j = Some c ->
    exists i e rin, OriginP Hn s i j /\ nth_error X i = Some e /\ Dec e rin /\ Conforms P rin c /\
      (forall i', OriginP Hn s i' j -> i' = i) /\
      (forall j' c', nth_error Y j' = Some c' -> OriginP Hn s i j' -> j' = j) /\
      (forall f, LMatch (EConf Dec P) X Y (OriginP Hn s) f -> f j = i).
Proof.
  intros LY RI j c Ec.
  pose proof (ri_ounique H0 Hn s _ _ _ RI) as U. pose proof (ri_oexcl H0 Hn s _ _ _ RI) as XO.
  destruct (ri_lsound H0 Hn s (nth_error X) (EConf Dec P) X Y (fun _ _ E => E) LY RI) as (f & Mf).
  pose proof Mf as (_ & Hf). destruct (Hf j c Ec) as (e & Ee & O & rin & D & Cf).
  exists (f j), e, rin. split; [exact O|]. split; [exact Ee|]. split; [exact D|]. split; [exact Cf|].
  split; [intros i' O'; exact (U _ _ _ O' O)|]. split; [intros j' c' _ O'; exact (XO _ _ _ O' O)|].
  intros g Mg. exact (lmatch_forced _ _ _ _ g Mg U j (f j) (nth_lt _ _ _ Ec) O).
Qed.

Theorem dec2_fun e rin rin' : Dec2 e rin -> Dec2 e rin' -> rin = rin'.
Proof. unfold Dec2. congruence. Qed.

Theorem dec3_fun reject e rin rin' : Dec3 reject e rin -> Dec3 reject e rin' -> rin = rin'.
Proof.
  intros (m & hs & ps & kept & mm & t & E1 & E2 & E3 & E4 & E5 & ->) (m' & hs' & ps' & kept' & mm' & t' & E1' & E2' & E3' & E4' & E5' & ->).
  rewrite E1 in E1'. injection E1' as <-. rewrite E2 in E2'. injection E2' as <-. rewrite E3 in E3'. injection E3' as <- <-.
  rewrite E4 in E4'. injection E4' as <-. rewrite E5 in E5'. injection E5' as <-. reflexivity.
Qed.

(** ** IP93, IP95: the mainline length and anchoring facts *)
Section H1L.
  Variables (wb3 : qwrite -> bytes) (view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop).
  Variable mr3 : mreader request byte.
  Hypotheses (Hf3 : faithful_tr wb3 view3 R3 P3 mr3) (Hs3 : accept_stable mr3).
  Variable me3 : list byte -> nat.
  Hypothesis Hmf3 : MsgFaithful byte qwrite request wb3 P3 mr3 me3.
  Hypothesis Hne3 : forall w, P3 w -> wb3 w <> [].

  Theorem hop2_len s t : Exec byte qwrite request wb3 P3 mr3 (s :: t) -> length (hr (hop2 wb3 me3 s t)) = length (s_got _ _ _ s).
  Proof. intros X. exact (proj1 (proj2 (proj2 (h1_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 s t X)))). Qed.

  Theorem hop2_wa s t : Exec byte qwrite request wb3 P3 mr3 (s :: t) -> WellAnchored _ (hw (hop2 wb3 me3 s t)).
  Proof. intros X. exact (proj2 (proj2 (proj1 (h1_bridge wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 s t X)))). Qed.
End H1L.

Theorem h2a_len p r limit early hostv buffering part hp ch wb mr2 S hx :
  ReachH _ (hinit hp) (HStep p r limit early hostv buffering part hp ch wb mr2) S hx ->
  length (hr (h2A hp S (ghost _ (hinit hp) hl _ hk hx S))) = length (h_log S).
Proof.
  intros H.
  assert (HR : HReach p r limit early hostv buffering part hp ch wb mr2 S) by (apply h2_joint_iff; eauto).
  destruct (h2_joint p r limit early hostv buffering part hp ch wb mr2 S hx H) as (K & _).
  destruct (hreach_inputs _ _ _ _ _ _ _ _ _ _ _ S HR) as (_ & Em & _).
  destruct (hreach_timed _ _ _ _ _ _ _ _ _ _ _ S _ K) as (Lk & _).
  cbn [h2A hr]. unfold h2_r. rewrite length_map, length_combine, Lk, <- Em, length_map. lia.
Qed.

Theorem h3a_len lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 X h :
  ReachH _ (g3init t0) (J3TS lim early reject mp qpf sget promised hostv buffering part wb mr2) X h ->
  length (hr (h3A X)) = length (glog X).
Proof.
  intros H.
  destruct (h3_joint _ _ _ _ _ _ _ _ _ _ _ _ t0 X h H) as (K & _).
  assert (HR : J3Reach lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 (g_s X)) by (apply j3t_iff; eauto).
  destruct (g3_front_facts _ _ _ _ _ _ _ _ _ _ _ _ t0 X HR) as (_ & Em & _).
  destruct (j3t_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K) as (_ & _ & Ll & _).
  cbn [h3A hr]. unfold h3_r. rewrite length_map, length_combine, Ll, <- Em, length_map. unfold glog. lia.
Qed.

(** ** IP94, IP97, IP98: HTTP/2 -> HTTP/1.1 *)
Section H2L.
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

  Theorem h2lin_sound K h : ReachH _ (k0 hj (hinit hp)) KS K h -> rt_ok (h_ws (fst K)) ->
    exists hx t1 t3, ReachH _ (hinit hp) Stp (fst K) hx /\
      Exec byte qwrite request wb qw_ok_ws_rt mr2 (h_s2 (fst K) :: t1) /\ Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let S := fst K in
      let A := h2A hp S (ghost _ (hinit hp) hl _ hk hx S) in let B1 := h2B wb me S t1 in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s0 := srcw (h_ws S) in let s1 := srcw (s_fwd _ _ _ (snd K)) in
      let s := srcN (src3 s0 s1) (fun _ => idown (length (s_got _ _ _ (h_s2 S)))) 1 in
      let tr := ktrace hj h_s2 ncm2 (fun c => nth c (h_cm S) 0) h K in
      let Pol := EConf Dec2 (chain_spec hostv P2 P3s) in
      let Y := s_got _ _ _ (snd K) in
      ChainIntegrity3 A B1 B2 s (ca2 S) (nth_error Y) Pol tr /\
      length (h_log S) = length (hr A) /\ length Y = length (hr B2) /\ WellAnchored _ (hw B2) /\
      (forall i j, OriginP B2 s i j <-> acomp (OriginP B1 s0) (OriginP B2 s1) i j) /\
      LinearSound Pol (h_log S) Y (OriginP B2 s) /\
      (ChainIntegrity3 A B1 B2 s (ca2 S) (nth_error Y) Pol tr <->
       (forall k, k <= 2 -> HopSI (H3f A B1 B2 k) /\ Exclusive (hr (H3f A B1 B2 k))) /\
       LinearSound Pol (h_log S) Y (OriginP B2 s) /\ CommitOnce tr /\ CommitCover (H3f A B1 B2) tr 1).
  Proof.
    intros H Rt.
    destruct (h2_joint_chain_integrity p r limit early hostv buffering part hp ch Hhost Hpart wb mr2 Hf2 Hs2 me Hmf Hne fwd
                wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 cv3 P2 P3s HF HR3 K h H Rt) as (hx & t1 & t3 & Hx & X1 & X3 & CI).
    exists hx, t1, t3. split; [exact Hx|]. split; [exact X1|]. split; [exact X3|].
    intros S A B1 B2 s0 s1 s tr Pol Y. cbv zeta in CI.
    assert (LA : length (h_log S) = length (hr A)) by (symmetry; exact (h2a_len _ _ _ _ _ _ _ _ _ _ _ S hx Hx)).
    assert (LB : length Y = length (hr B2)) by (symmetry; exact (hop2_len wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3)).
    assert (WA : WellAnchored _ (hw B2)) by exact (hop2_wa wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3).
    assert (OF : OwnerFaithful (H3f A B1 B2) (fun _ => idown (length (s_got _ _ _ (h_s2 S)))) 1).
    { intros k Lk p0 j. replace k with 1 by lia. exact (h1_owner wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf Hne _ t1 X1 p0 j). }
    pose proof (cilin_iff A B1 B2 s Pol (h_log S) Y tr WA LA LB) as D.
    split; [exact CI|]. split; [exact LA|]. split; [exact LB|]. split; [exact WA|].
    split; [exact (originp_chain2 A B1 B2 s0 s1 _ OF)|]. split; [exact (proj1 (proj2 (proj1 D CI)))|exact D].
  Qed.

  Corollary h2lin_count K h : ReachH _ (k0 hj (hinit hp)) KS K h -> rt_ok (h_ws (fst K)) ->
    length (s_got _ _ _ (snd K)) <= length (h_log (fst K)).
  Proof.
    intros H Rt. destruct (h2lin_sound K h H Rt) as (hx & t1 & t3 & _ & _ & _ & HS). cbv zeta in HS.
    destruct HS as (_ & _ & _ & _ & _ & L & _). exact (linear_le _ _ _ _ L).
  Qed.

  Corollary h2lin_excl K h : ReachH _ (k0 hj (hinit hp)) KS K h -> rt_ok (h_ws (fst K)) ->
    exists t3, Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let S := fst K in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s := srcN (src3 (srcw (h_ws S)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (h_s2 S)))) 1 in
      let Pol := EConf Dec2 (chain_spec hostv P2 P3s) in let Y := s_got _ _ _ (snd K) in
      OExcl (OriginP B2 s) /\ OUnique (OriginP B2 s) /\ LinearSound Pol (h_log S) Y (OriginP B2 s) /\
      forall f, LMatch Pol (h_log S) Y (OriginP B2 s) f -> forall j i, j < length Y -> OriginP B2 s i j -> f j = i.
  Proof.
    intros H Rt. destruct (h2lin_sound K h H Rt) as (hx & t1 & t3 & _ & _ & X3 & HS). cbv zeta in HS.
    destruct HS as (CI & _ & _ & _ & _ & L & _). pose proof (chain_e2e _ _ _ _ _ _ _ _ CI) as RI.
    exists t3. split; [exact X3|]. intros S B2 s Pol Y.
    pose proof (ri_ounique _ _ _ _ _ _ RI) as U.
    split; [exact (ri_oexcl _ _ _ _ _ _ RI)|]. split; [exact U|]. split; [exact L|].
    intros f M. exact (lmatch_forced _ _ _ _ f M U).
  Qed.

  Corollary h2lin_witness K h : ReachH _ (k0 hj (hinit hp)) KS K h -> rt_ok (h_ws (fst K)) ->
    exists t3, Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let S := fst K in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s := srcN (src3 (srcw (h_ws S)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (h_s2 S)))) 1 in
      let Pol := EConf Dec2 (chain_spec hostv P2 P3s) in let Y := s_got _ _ _ (snd K) in
      forall j c, nth_error Y j = Some c ->
        exists i e rin, OriginP B2 s i j /\ ca2 S i = Some e /\ Dec2 e rin /\ Conforms (chain_spec hostv P2 P3s) rin c /\
          (forall i', OriginP B2 s i' j -> i' = i) /\
          (forall j' c', nth_error Y j' = Some c' -> OriginP B2 s i j' -> j' = j) /\
          (forall rin', Dec2 e rin' -> rin' = rin) /\
          (forall f, LMatch Pol (h_log S) Y (OriginP B2 s) f -> f j = i).
  Proof.
    intros H Rt. destruct (h2lin_sound K h H Rt) as (hx & t1 & t3 & _ & _ & X3 & HS). cbv zeta in HS.
    destruct HS as (CI & _ & LB & _). pose proof (chain_e2e _ _ _ _ _ _ _ _ CI) as RI.
    exists t3. split; [exact X3|]. intros S B2 s Pol Y j c Ec.
    destruct (ri_witness _ _ _ Dec2 (chain_spec hostv P2 P3s) (h_log S) Y (Nat.eq_le_incl _ _ LB) RI j c Ec)
      as (i & e & rin & O & Ee & D & Cf & U & XO & F).
    exists i, e, rin. split; [exact O|]. split; [exact Ee|]. split; [exact D|]. split; [exact Cf|]. split; [exact U|].
    split; [exact XO|]. split; [intros rin' D'; exact (dec2_fun e rin' rin D' D)|exact F].
  Qed.
End H2L.

(** ** IP96, IP97, IP98: HTTP/3 -> HTTP/1.1 *)
Section H3L.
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

  Theorem h3lin_sound K h : ReachH _ (k0 g3 (g3init t0)) KS K h -> rt_ok (gw (fst K)) ->
    exists hx t1 t3, ReachH _ (g3init t0) Stp3 (fst K) hx /\
      Exec byte qwrite request wb qw_ok_ws_rt mr2 (gs2 (fst K) :: t1) /\ Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let X := fst K in
      let A := h3A X in let B1 := h3B wb me X t1 in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s0 := srcw (gw X) in let s1 := srcw (s_fwd _ _ _ (snd K)) in
      let s := srcN (src3 s0 s1) (fun _ => idown (length (s_got _ _ _ (gs2 X)))) 1 in
      let tr := ktrace g3 gs2 ncm3 (fun c => nth c (t_cm (j_h3 (g_s X))) 0) h K in
      let Pol := EConf (Dec3 reject) (chain_spec hostv P2 P3s) in
      let Y := s_got _ _ _ (snd K) in
      ChainIntegrity3 A B1 B2 s (ca3 X) (nth_error Y) Pol tr /\
      length (glog X) = length (hr A) /\ length Y = length (hr B2) /\ WellAnchored _ (hw B2) /\
      (forall i j, OriginP B2 s i j <-> acomp (OriginP B1 s0) (OriginP B2 s1) i j) /\
      LinearSound Pol (glog X) Y (OriginP B2 s) /\
      (ChainIntegrity3 A B1 B2 s (ca3 X) (nth_error Y) Pol tr <->
       (forall k, k <= 2 -> HopSI (H3f A B1 B2 k) /\ Exclusive (hr (H3f A B1 B2 k))) /\
       LinearSound Pol (glog X) Y (OriginP B2 s) /\ CommitOnce tr /\ CommitCover (H3f A B1 B2) tr 1).
  Proof.
    intros H Rt.
    destruct (h3_joint_chain_integrity lim early reject mp qpf sget promised hostv buffering part Hhost Hpart wb mr2 t0 Hf2 Hs2
                me Hmf Hne fwd wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 cv3 P2 P3s HF HR3 K h H Rt)
      as (hx & t1 & t3 & Hx & X1 & X3 & CI).
    exists hx, t1, t3. split; [exact Hx|]. split; [exact X1|]. split; [exact X3|].
    intros X A B1 B2 s0 s1 s tr Pol Y. cbv zeta in CI.
    assert (LA : length (glog X) = length (hr A)) by (symmetry; exact (h3a_len _ _ _ _ _ _ _ _ _ _ _ _ t0 X hx Hx)).
    assert (LB : length Y = length (hr B2)) by (symmetry; exact (hop2_len wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3)).
    assert (WA : WellAnchored _ (hw B2)) by exact (hop2_wa wb3 view3 R3 P3 mr3 Hf3 Hs3 me3 Hmf3 Hne3 _ _ X3).
    assert (OF : OwnerFaithful (H3f A B1 B2) (fun _ => idown (length (s_got _ _ _ (gs2 X)))) 1).
    { intros k Lk p0 j. replace k with 1 by lia. exact (h1_owner wb qw_full_ws req_sim qw_ok_ws_rt mr2 Hf2 Hs2 me Hmf Hne _ t1 X1 p0 j). }
    pose proof (cilin_iff A B1 B2 s Pol (glog X) Y tr WA LA LB) as D.
    split; [exact CI|]. split; [exact LA|]. split; [exact LB|]. split; [exact WA|].
    split; [exact (originp_chain2 A B1 B2 s0 s1 _ OF)|]. split; [exact (proj1 (proj2 (proj1 D CI)))|exact D].
  Qed.

  Corollary h3lin_count K h : ReachH _ (k0 g3 (g3init t0)) KS K h -> rt_ok (gw (fst K)) ->
    length (s_got _ _ _ (snd K)) <= length (glog (fst K)).
  Proof.
    intros H Rt. destruct (h3lin_sound K h H Rt) as (hx & t1 & t3 & _ & _ & _ & HS). cbv zeta in HS.
    destruct HS as (_ & _ & _ & _ & _ & L & _). exact (linear_le _ _ _ _ L).
  Qed.

  Corollary h3lin_excl K h : ReachH _ (k0 g3 (g3init t0)) KS K h -> rt_ok (gw (fst K)) ->
    exists t3, Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let X := fst K in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s := srcN (src3 (srcw (gw X)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (gs2 X)))) 1 in
      let Pol := EConf (Dec3 reject) (chain_spec hostv P2 P3s) in let Y := s_got _ _ _ (snd K) in
      OExcl (OriginP B2 s) /\ OUnique (OriginP B2 s) /\ LinearSound Pol (glog X) Y (OriginP B2 s) /\
      forall f, LMatch Pol (glog X) Y (OriginP B2 s) f -> forall j i, j < length Y -> OriginP B2 s i j -> f j = i.
  Proof.
    intros H Rt. destruct (h3lin_sound K h H Rt) as (hx & t1 & t3 & _ & _ & X3 & HS). cbv zeta in HS.
    destruct HS as (CI & _ & _ & _ & _ & L & _). pose proof (chain_e2e _ _ _ _ _ _ _ _ CI) as RI.
    exists t3. split; [exact X3|]. intros X B2 s Pol Y.
    pose proof (ri_ounique _ _ _ _ _ _ RI) as U.
    split; [exact (ri_oexcl _ _ _ _ _ _ RI)|]. split; [exact U|]. split; [exact L|].
    intros f M. exact (lmatch_forced _ _ _ _ f M U).
  Qed.

  Corollary h3lin_witness K h : ReachH _ (k0 g3 (g3init t0)) KS K h -> rt_ok (gw (fst K)) ->
    exists t3, Exec byte qwrite request wb3 P3 mr3 (snd K :: t3) /\
      let X := fst K in let B2 := hop2 wb3 me3 (snd K) t3 in
      let s := srcN (src3 (srcw (gw X)) (srcw (s_fwd _ _ _ (snd K)))) (fun _ => idown (length (s_got _ _ _ (gs2 X)))) 1 in
      let Pol := EConf (Dec3 reject) (chain_spec hostv P2 P3s) in let Y := s_got _ _ _ (snd K) in
      forall j c, nth_error Y j = Some c ->
        exists i e rin, OriginP B2 s i j /\ ca3 X i = Some e /\ Dec3 reject e rin /\ Conforms (chain_spec hostv P2 P3s) rin c /\
          (forall i', OriginP B2 s i' j -> i' = i) /\
          (forall j' c', nth_error Y j' = Some c' -> OriginP B2 s i j' -> j' = j) /\
          (forall rin', Dec3 reject e rin' -> rin' = rin) /\
          (forall f, LMatch Pol (glog X) Y (OriginP B2 s) f -> f j = i).
  Proof.
    intros H Rt. destruct (h3lin_sound K h H Rt) as (hx & t1 & t3 & _ & _ & X3 & HS). cbv zeta in HS.
    destruct HS as (CI & _ & LB & _). pose proof (chain_e2e _ _ _ _ _ _ _ _ CI) as RI.
    exists t3. split; [exact X3|]. intros X B2 s Pol Y j c Ec.
    destruct (ri_witness _ _ _ (Dec3 reject) (chain_spec hostv P2 P3s) (glog X) Y (Nat.eq_le_incl _ _ LB) RI j c Ec)
      as (i & e & rin & O & Ee & D & Cf & U & XO & F).
    exists i, e, rin. split; [exact O|]. split; [exact Ee|]. split; [exact D|]. split; [exact Cf|]. split; [exact U|].
    split; [exact XO|]. split; [intros rin' D'; exact (dec3_fun reject e rin' rin D' D)|exact F].
  Qed.
End H3L.
