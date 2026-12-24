(** * SD276-SD285 (file SHAuth): whose authorization makes the processing legal

    SD-II-H (docs/sd-ii-h-v1.md), as rearranged by the review of ab21a4d.
    SD276: SD-II-G's [SGSem.backed_nontrivial] already refutes
    [~ R3dec_live => ~ AuthOK] on view witnesses; [decision_lost_auth_kept]
    is a second witness, with an authorized rewrite and [R3sem].

    General facts kept from the first draft: [live_violation_auth]
    (complete guards), [auth_live], [not_all_three], [coverage_missing],
    [complete_not_sound], [renewed_auth], [authsafe_authok].

    SD277-SD278: components' responsibilities ([Resp]), their restrictions
    ([AllowK]) and delegation ([Deleg]), given with the policy; three
    readings: independent [AuthInd], cumulative [AuthCum], delegated
    [AuthDel].  SD279: [backed_three].  SD280: [live_deleg] (delegation read
    as renewal) and [renews_coarser] (renewal cannot say whose decision is
    replaced).  SD281: [lost_cum_violation], [lost_del_violation].  SD282:
    [renewed_three].  SD283: [authsafe_cum], [auth_control_cum].

    After the review of 492dafd (SDII-F50 to F54): [RespCover] and
    [resp_empty]; [RenewDeleg], [live_deleg_pair], [AuthDelChk] and
    [deleg_unchecked]; [ExposedF] and [auth_live_f];
    [decision_lost_not_backed]; [renewed_no_deleg].  SD283, rearranged:
    [h1_live] and the control [auth_control_live].

    The HTTP executions are view witnesses except the joint run.  No new
    axioms. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import HISem SGSem Bytes ReqFwd TwoHop HIHttp.
From FvHttp Require NgxReq H1Joint SFAuth.
From Stdlib Require String.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

Section Gen.
  Context {V A N Q : Type}.
  Variables (P : @policy V A N Q) (e : @exec V Q) (Need : Q -> nat -> nat -> Prop) (Allow : Q -> V -> Prop).

  (** Being authorized for [q] means passing every guard of [q]. *)
  Definition GuardComplete : Prop := forall q k w, Allow q w -> p_guard P q k w.
  (** Every relied view downstream of a check of [q] is a live object acted on that [q] applies to. *)
  Definition Exposed : Prop :=
    forall k i v q, chk e k i v q -> forall m j, anc P e k i m j -> relied P e m j -> Live P e m j /\ used e m j /\ Need q m j.

  (** SD281: a decision that fails on an object acted on, under a complete guard. *)
  Theorem live_violation_auth k i v q m j : GuardComplete -> chk e k i v q -> anc P e k i m j ->
    Live P e m j -> used e m j -> Need q m j -> ~ p_guard P q k (view e m j) -> ~ AuthOK P e Need Allow.
  Proof. intros Cm _ _ Lv U Nd G Ok. exact (G (Cm q k _ (Ok m j q Lv U Nd))). Qed.

  (** SD277 *)
  Theorem auth_live : AuthOK P e Need Allow -> GuardComplete -> Exposed -> R3dec_live P e.
  Proof.
    intros Ok Cm X k i v q C m j H R. left. destruct (X k i v q C m j H R) as (Lv & U & Nd).
    exact (Cm q k _ (Ok m j q Lv U Nd)).
  Qed.

  (** SD279 *)
  Theorem not_all_three : ~ AuthOK P e Need Allow -> ~ (R3dec_live P e /\ Covered P e Need /\ GuardSound P Allow).
  Proof. intros Na (L & Cv & S). exact (Na (backed_auth P e Need Allow S (live_backed P e Need L Cv))). Qed.
End Gen.

(** ** SD278: the decision is lost and the authorization is kept *)
Definition c_only (k i : nat) (v : fview) (_ : unit) : Prop := k = 0 /\ i = 0 /\ v = gw_in.

Lemma gw_sound : GuardSound gw_pol allowh.
Proof.
  intros [] [|k] w G; cbn [HISem.p_guard gw_pol hpol g_app] in G; unfold allowh, gp; intros E.
  - unfold path_is in G. rewrite E in G. vm_compute in G. discriminate G.
  - apply G. unfold path_is. rewrite E. vm_compute. reflexivity.
Qed.

Theorem decision_lost_auth_kept : let e := gw True c_only in
  (g_app 0 gw_in /\ ~ g_app 0 gw_out) /\ Live gw_pol e 1 0 /\ used e 1 0 /\ needh tt 1 0 /\
  Authorized gw_pol /\ R3sem gw_pol e /\ R3int gw_pol e /\
  Covered gw_pol e needh /\ GuardSound gw_pol allowh /\ AuthOK gw_pol e needh allowh /\ ~ R3dec_live gw_pol e.
Proof.
  intros e. assert (G1 : gp tt 0 gw_out) by (unfold gp; vm_compute; discriminate).
  split; [split; [vm_compute; reflexivity|vm_compute; discriminate]|].
  split; [split; cbn; lia|]. split; [split; [reflexivity|exact I]|]. split; [reflexivity|].
  split; [intros k _; exact prefix_framed|]. split; [apply gw_sem|]. split; [|split; [|split; [exact gw_sound|split]]].
  - intros k i v [] (-> & -> & ->). split; [vm_compute; reflexivity|]. split; [apply gw_reads|]. intros x _. reflexivity.
  - intros m j [] (Lm & Lj) (U & _) _. cbn in Lj. subst m. assert (j = 0) as -> by lia.
    exists 0, 0, gw_in. split; [apply gw_anc|repeat split].
  - intros m j [] _ (U & _) _. subst m. exact G1.
  - exact recheck_needed.
Qed.

(** ** SD279: a check is missing *)
Definition exn (a b : fview) : @exec fview unit :=
  Exec (fun _ => 1) (fun _ j i => j = i) (fun k _ => match k with 0 => a | _ => b end) (fun k j => k = 1 /\ j = 0)
    (fun _ _ _ _ => False).

Theorem coverage_missing : let e := exn h_plain h_admin in
  R3dec_live Ph e /\ GuardSound Ph allowh /\ ~ Covered Ph e needh /\ ~ AuthOK Ph e needh allowh.
Proof.
  intros e. split; [intros k i v q []|]. split; [exact soundh|]. split.
  - intros Cv. destruct (Cv 1 0 tt ltac:(split; cbn; lia) (conj eq_refl eq_refl) eq_refl) as (k & i & v & _ & []).
  - intros Ok. apply (Ok 1 0 tt ltac:(split; cbn; lia) (conj eq_refl eq_refl) eq_refl). vm_compute. reflexivity.
Qed.

Theorem pct_admin_covered : Covered Ph (exh h_adm_pct h_adm_q) needh.
Proof.
  intros m j [] _ (-> & ->) _. exists 0, 0, h_adm_pct. split; [apply anch_01|repeat split].
Qed.

(** ** SD280: completeness without soundness.  The policy authorizes paths
    that are neither "/admin" nor "/a"; the guard refuses "/admin" only. *)
Definition allow2 (_ : unit) (v : fview) : Prop := gp tt 0 v /\ hnf HPath v <> [pnorm (NgxReq.s2b "/a")].

Theorem complete_not_sound : let e := exh h_plain h_plain in
  R3dec_live Ph e /\ Covered Ph e needh /\ GuardComplete Ph allow2 /\ ~ GuardSound Ph allow2 /\ ~ AuthOK Ph e needh allow2.
Proof.
  intros e. assert (G : gp tt 0 h_plain) by (unfold gp; vm_compute; discriminate).
  assert (Na : ~ allow2 tt h_plain) by (intros (_ & F); apply F; vm_compute; reflexivity).
  split; [apply strict_live_dec, strict_h; exact G|]. split; [|split; [|split]].
  - intros m j [] _ (-> & ->) _. exists 0, 0, h_plain. split; [apply anch_01|repeat split].
  - intros [] k w (Gw & _). exact Gw.
  - intros S. exact (Na (S tt 0 h_plain G)).
  - intros Ok. exact (Na (Ok 1 0 tt ltac:(split; cbn; lia) (conj eq_refl eq_refl) eq_refl)).
Qed.

(** ** SD281: a renewed decision.  HIHttp's [recheck_safe] execution: the
    back end checks again and may renew. *)
Theorem renewed_auth : let e := gw True gw_chk in
  R3dec_live gw_pol e /\ ~ R3dec_strict gw_pol e /\ Covered gw_pol e needh /\ GuardSound gw_pol allowh /\ AuthOK gw_pol e needh allowh.
Proof.
  intros e. destruct recheck_safe as ((_ & _ & _ & L) & D & _).
  assert (G1 : gp tt 0 gw_out) by (unfold gp; vm_compute; discriminate).
  split; [exact L|]. split; [exact D|]. split; [|split; [exact gw_sound|]].
  - intros m j [] (Lm & Lj) (U & _) _. cbn in Lj. subst m. assert (j = 0) as -> by lia.
    exists 1, 0, gw_out. split; [constructor|]. split; [reflexivity|split; [lia|reflexivity]].
  - intros m j [] _ (U & _) _. subst m. exact G1.
Qed.

(** ** SD283: the joint run *)
Theorem authsafe_authok {Q} (g : Q -> nat -> fview -> Prop) d rn Req (Allow : Q -> fview -> Prop) u chk :
  SFAuth.AuthSafe g d rn Req u chk -> GuardSound (H1Joint.P1 g d rn) Allow ->
  AuthOK (H1Joint.P1 g d rn) (H1Joint.hxe u chk) (fun q m j => m = 1 /\ Req q (view (H1Joint.hxe u chk) m j)) Allow.
Proof.
  intros As S m j q (_ & Lj) _ (-> & Rq). cbn in Lj.
  destruct (As j q Lj Rq) as (k & i & v & _ & _ & _ & G). exact (S q k _ G).
Qed.

(** SD284: SD-II-F's path authorization on [u0]. *)
Theorem auth_control_authok (rn : bool -> nat -> Prop) :
  let chk := H1Joint.chk_of H1Joint.u0 (fun _ q => negb q) in
  AuthOK (H1Joint.P1 SFAuth.ga SFAuth.da rn) (H1Joint.hxe H1Joint.u0 chk)
    (fun q m j => m = 1 /\ SFAuth.Ra q (view (H1Joint.hxe H1Joint.u0 chk) m j)) (fun q w => SFAuth.ga q 0 w).
Proof.
  intros chk. destruct (SFAuth.auth_control rn) as (_ & _ & _ & As & _).
  apply (authsafe_authok _ _ _ _ _ _ _ As). intros q k w G. exact G.
Qed.

(** ** SD277-SD282: whose authorization makes the processing legal

    [Resp q k]: component [k] is responsible for purpose [q]; [AllowK q k]:
    the restriction component [k] imposes for [q].  [Deleg q k k']: [k]
    delegates its decision on [q] to the later [k'].  All three are given
    with the policy.  Three readings of an authorization guarantee on the
    live objects acted on that [q] applies to:
    - [AuthInd]: the restriction of the component that acts on it holds;
    - [AuthCum]: the restriction of every responsible component upstream holds;
    - [AuthDel]: each such restriction holds, or a responsible later
      component on the way that it delegated to authorizes the object. *)
Section Resp.
  Context {V A N Q : Type}.
  Variables (P : @policy V A N Q) (e : @exec V Q) (Need : Q -> nat -> nat -> Prop)
    (Resp : Q -> nat -> Prop) (AllowK : Q -> nat -> V -> Prop).

  Definition AuthInd : Prop := forall m j q, Live P e m j -> used e m j -> Need q m j -> AllowK q m (view e m j).
  Definition AuthCum : Prop := forall m j q, Live P e m j -> used e m j -> Need q m j ->
    forall k i, anc P e k i m j -> Resp q k -> AllowK q k (view e m j).
  Definition AuthDel (Deleg : Q -> nat -> nat -> Prop) : Prop := forall m j q, Live P e m j -> used e m j -> Need q m j ->
    forall k i, anc P e k i m j -> Resp q k -> AllowK q k (view e m j) \/
      exists k' i', k < k' /\ Deleg q k k' /\ anc P e k i k' i' /\ anc P e k' i' m j /\ Resp q k' /\ AllowK q k' (view e m j).

  Theorem cum_del Deleg : AuthCum -> AuthDel Deleg.
  Proof. intros C m j q Lv U Nd k i H R. left. exact (C m j q Lv U Nd k i H R). Qed.

  Theorem del_none_cum : AuthDel (fun _ _ _ => False) -> AuthCum.
  Proof.
    intros D m j q Lv U Nd k i H R. destruct (D m j q Lv U Nd k i H R) as [G|(k' & i' & _ & [] & _)]. exact G.
  Qed.

  Theorem cum_ind : (forall m j q, used e m j -> Need q m j -> Resp q m) -> AuthCum -> AuthInd.
  Proof. intros R C m j q Lv U Nd. exact (C m j q Lv U Nd m j (anc_refl _ _ _ _) (R m j q U Nd)). Qed.

  Lemma anc_trans k i a b c d : anc P e k i a b -> anc P e a b c d -> anc P e k i c d.
  Proof. intros H1 H2. induction H2 as [|c d d' H2 IH Lc Ld Sr]; [exact H1|]. exact (anc_step _ _ _ _ _ _ _ IH Lc Ld Sr). Qed.

  (** [R3dec_live] in the form SD280 needs: the decision holds, or a
      renewing component on the way checked again and its guard holds. *)
  Lemma live_renewed : R3dec_live P e -> forall k i v q m j, chk e k i v q -> anc P e k i m j -> relied P e m j ->
    p_guard P q k (view e m j) \/
    exists k' i' v', k < k' /\ anc P e k i k' i' /\ anc P e k' i' m j /\ p_renews P q k' /\ chk e k' i' v' q /\ p_guard P q k' (view e m j).
  Proof.
    intros D k i v q m j. remember (m - k) as d eqn:Ed. revert k i v Ed.
    induction d as [d IH] using lt_wf_ind. intros k i v Ed C H Rl.
    destruct (D _ _ _ _ C m j H Rl) as [G|(k1 & i1 & v1 & L & A1 & H1 & Rn & C1)]; [left; exact G|right].
    pose proof (anc_le _ _ _ _ _ _ H1).
    destruct (IH (m - k1) ltac:(lia) k1 i1 v1 eq_refl C1 H1 Rl) as [G|(k2 & i2 & v2 & L2 & A2 & H2 & Rn2 & C2 & G2)].
    - exists k1, i1, v1. repeat split; assumption.
    - exists k2, i2, v2. split; [lia|]. split; [exact (anc_trans _ _ _ _ _ _ A1 A2)|]. repeat split; assumption.
  Qed.

  (** SD280: with delegation read as "the later component may renew",
      [R3dec_live] gives [AuthDel] when every responsible component upstream
      checked, guards are sound per component and renewing components are
      responsible. *)
  Theorem live_deleg : R3dec_live P e ->
    (forall m j q, Live P e m j -> used e m j -> Need q m j -> forall k i, anc P e k i m j -> Resp q k -> exists v, chk e k i v q) ->
    (forall q k w, p_guard P q k w -> AllowK q k w) -> (forall q k, p_renews P q k -> Resp q k) ->
    AuthDel (fun q _ k' => p_renews P q k').
  Proof.
    intros D Cv S Rr m j q Lv U Nd k i H R. destruct (Cv m j q Lv U Nd k i H R) as (v & C).
    destruct (live_renewed D k i v q m j C H (or_introl U)) as [G|(k' & i' & v' & L & Ak & H' & Rn & _ & G)].
    - left. exact (S q k _ G).
    - right. exists k', i'. split; [exact L|]. split; [exact Rn|]. split; [exact Ak|]. split; [exact H'|].
      split; [exact (Rr q k' Rn)|exact (S q k' _ G)].
  Qed.

  (** SD281: under the cumulative reading, with complete guards, a decision
      of a responsible component that fails on a live object acted on is
      an authorization failure; under delegation, when nothing on the way
      was delegated to. *)
  Theorem lost_cum_violation k i v q m j : (forall q k w, AllowK q k w -> p_guard P q k w) ->
    chk e k i v q -> anc P e k i m j -> Live P e m j -> used e m j -> Need q m j -> Resp q k ->
    ~ p_guard P q k (view e m j) -> ~ AuthCum.
  Proof. intros Cm _ H Lv U Nd R G C. exact (G (Cm q k _ (C m j q Lv U Nd k i H R))). Qed.

  Theorem lost_del_violation Deleg k i v q m j : (forall q k w, AllowK q k w -> p_guard P q k w) ->
    (forall k', ~ Deleg q k k') ->
    chk e k i v q -> anc P e k i m j -> Live P e m j -> used e m j -> Need q m j -> Resp q k ->
    ~ p_guard P q k (view e m j) -> ~ AuthDel Deleg.
  Proof.
    intros Cm Nd' _ H Lv U Nd R G D. destruct (D m j q Lv U Nd k i H R) as [Al|(k' & i' & _ & Dl & _)];
      [exact (G (Cm q k _ Al))|exact (Nd' k' Dl)].
  Qed.
End Resp.

(** Ancestors of message 0 of component 1, when sources keep the index. *)
Lemma anc_into1 {V A N Q} (Pp : @policy V A N Q) (E : @exec V Q) k i : (forall j i', src E 0 j i' -> j = i') ->
  anc Pp E k i 1 0 -> (k = 1 /\ i = 0) \/ (k = 0 /\ i = 0).
Proof.
  intros Sx H. inversion H as [|m0 j0 j1 H0 Lm Lj Sr]; subst; [left; split; reflexivity|].
  apply Sx in Sr. subst j0. pose proof (anc_le _ _ _ _ _ _ H0) as Le. assert (k = 0) as -> by lia.
  inversion H0; subst; lia.
Qed.

(** ** SD279: [SGSem.backed_nontrivial] under the three readings.  The
    front end's restriction is its guard ("/a%3Fb"), the back end's is
    "not /admin"; both are responsible. *)
Definition resp_all (_ : unit) (_ : nat) : Prop := True.

Theorem backed_three :
  AuthInd Pb exb needh gb /\ ~ AuthCum Pb exb needh resp_all gb /\ ~ AuthDel Pb exb needh resp_all gb (fun _ _ _ => False) /\
  AuthDel Pb exb needh resp_all gb (fun _ k k' => k = 0 /\ k' = 1).
Proof.
  assert (Gq : gb tt 1 h_q) by (unfold gb, gp; vm_compute; discriminate).
  assert (Nq : ~ gb tt 0 h_q) by (unfold gb, gi; vm_compute; discriminate).
  assert (A01 : anc Pb exb 0 0 1 0) by (apply anc1_01; reflexivity).
  assert (Lv : Live Pb exb 1 0) by (split; cbn; lia).
  split; [intros m j [] _ (-> & ->) _; exact Gq|]. split; [|split].
  - intros C. exact (Nq (C 1 0 tt Lv (conj eq_refl eq_refl) eq_refl 0 0 A01 I)).
  - intros D. destruct (D 1 0 tt Lv (conj eq_refl eq_refl) eq_refl 0 0 A01 I) as [G|(k' & i' & _ & [] & _)]. exact (Nq G).
  - intros m j [] _ (-> & ->) _ k i H _.
    destruct (anc_into1 Pb exb k i (fun j i' (E : j = i') => E) H) as [(-> & ->)|(-> & ->)]; [left; exact Gq|]. right. exists 1, 0. split; [lia|]. split; [split; reflexivity|]. split; [exact A01|]. split; [constructor|]. split; [exact I|exact Gq].
Qed.

(** ** SD282: a legal rewrite with reauthorization.  [HIHttp.recheck_safe]'s
    execution; the restrictions are the guards ([g_app]): the front end
    admits "/app/..." only.  Under delegation by renewal the processing is
    legal ([live_deleg]); the cumulative reading forbids the rewrite. *)
Theorem renewed_three : let e := gw True gw_chk in
  AuthDel gw_pol e needh resp_all (fun _ => g_app) (fun q _ k' => p_renews gw_pol q k') /\
  ~ AuthCum gw_pol e needh resp_all (fun _ => g_app) /\ AuthInd gw_pol e needh (fun _ => g_app).
Proof.
  intros e. destruct recheck_safe as ((_ & _ & _ & L) & _ & _).
  assert (Lv : Live gw_pol e 1 0) by (split; cbn; lia).
  assert (G1 : g_app 1 gw_out) by (vm_compute; discriminate).
  split; [|split].
  - apply live_deleg; [exact L| |intros q k w G; exact G|intros q k _; exact I].
    intros m j [] (Lm & Lj) (U & _) _ k i H _. cbn in Lj. subst m. assert (j = 0) as -> by lia.
    destruct (anc_into1 gw_pol e k i (fun j i' (E : j = i') => E) H) as [(-> & ->)|(-> & ->)];
      [exists gw_out; split; [reflexivity|split; [lia|reflexivity]]|exists gw_in; split; [reflexivity|split; [lia|reflexivity]]].
  - intros C. specialize (C 1 0 tt Lv (conj eq_refl I) eq_refl 0 0 (gw_anc _ _) I). vm_compute in C. discriminate C.
  - intros m j [] _ (U & _) _. subst m. exact G1.
Qed.

(** ** SD280: renewal is coarser than delegation.  Three components, one
    purpose, views 1, 2, 3; component 1 restricts to "2", the others to
    "not 9"; component 2 may renew and checks again.  Component 0
    delegates to 2, component 1 does not.  [R3dec_live] holds, and
    delegation by renewal accepts the processing, while the pairwise
    delegation does not: [p_renews] cannot say whose decision a later
    component may replace. *)
Definition g3 (_ : unit) (k : nat) (v : nat) : Prop := match k with 1 => v = 2 | _ => v <> 9 end.
Definition P3 : @policy nat unit nat unit := Policy 2 nf1 (fun _ => idstep) g3 (fun _ _ => all1) (fun _ k => k = 2).
Definition ex3 : @exec nat unit :=
  Exec (fun _ => 1) (fun _ j i => j = i) (fun k _ => S k) (fun k j => k = 2 /\ j = 0)
    (fun k i v _ => k <= 2 /\ i = 0 /\ v = S k).

Lemma anc3_any k m : k <= m -> m <= 2 -> anc P3 ex3 k 0 m 0.
Proof.
  intros L1 L2. induction m as [|m IH]; [assert (k = 0) as -> by lia; constructor|].
  destruct (Nat.eq_dec k (S m)) as [->|Ne]; [constructor|].
  apply (anc_step _ _ _ _ m 0 0); [apply IH; lia|cbn; lia|cbn; lia|reflexivity].
Qed.

Lemma anc_self {V A N Q} (Pp : @policy V A N Q) (E : @exec V Q) k i j : anc Pp E k i k j -> i = j.
Proof. intros H. inversion H as [|m0 j0 j1 H0 Lm Lj Sr]; [reflexivity|]. pose proof (anc_le _ _ _ _ _ _ H0). lia. Qed.

Lemma anc3_idx k i m j : anc P3 ex3 k i m j -> k < m -> j = 0.
Proof. intros H L. inversion H as [|m0 j0 j1 H0 Lm Lj Sr]; [lia|]. cbn in Lj. lia. Qed.

Theorem renews_coarser :
  R3dec_live P3 ex3 /\
  AuthDel P3 ex3 (fun _ m _ => m = 2) resp_all g3 (fun q _ k' => p_renews P3 q k') /\
  ~ AuthDel P3 ex3 (fun _ m _ => m = 2) resp_all g3 (fun _ k k' => k = 0 /\ k' = 2).
Proof.
  split; [|split].
  - intros k i v [] (Lk & -> & ->) m j H Rl.
    assert (Hm : m <= 2) by (pose proof (anc_le _ _ _ _ _ _ H); destruct Rl as [(Um & _)|(j' & Lm & _)]; cbn in *; lia).
    destruct (Nat.eq_dec k 1) as [->|N1].
    + destruct (Nat.eq_dec m 1) as [->|Nm].
      * left. cbn. reflexivity.
      * right. assert (m = 2) as -> by (pose proof (anc_le _ _ _ _ _ _ H); lia).
        exists 2, 0, 3. split; [lia|]. split; [apply anc3_any; lia|]. split; [|split; [reflexivity|repeat split; lia]].
        rewrite (anc3_idx _ _ _ _ H ltac:(lia)). constructor.
    + left. destruct k as [|[|[|k]]]; cbn; lia.
  - intros m j [] _ (-> & ->) _ k i H _.
    destruct (Nat.eq_dec k 1) as [->|N1].
    + right. exists 2, 0. split; [lia|]. split; [reflexivity|].
      assert (i = 0) as ->.
      { inversion H as [|m0 j0 j1 H0 Lm Lj Sr]; subst. cbn in Sr. subst j0. exact (anc_self _ _ _ _ _ H0). }
      split; [apply anc3_any; lia|]. split; [constructor|]. split; [exact I|cbn; lia].
    + left. pose proof (anc_le _ _ _ _ _ _ H). destruct k as [|[|[|k]]]; cbn; lia.
  - intros D. assert (H : anc P3 ex3 1 0 2 0) by (apply anc3_any; lia).
    destruct (D 2 0 tt ltac:(split; cbn; lia) (conj eq_refl eq_refl) eq_refl 1 0 H I) as [G|(k' & i' & L & (E & _) & _)];
      [cbn in G; lia|lia].
Qed.

(** ** SD283: the joint run, cumulative reading with the front end responsible *)
Theorem authsafe_cum {Q} (g : Q -> nat -> fview -> Prop) d rn Req (AllowK : Q -> nat -> fview -> Prop) u chk :
  SFAuth.AuthSafe g d rn Req u chk -> (forall q w, g q 0 w -> AllowK q 0 w) ->
  AuthCum (H1Joint.P1 g d rn) (H1Joint.hxe u chk) (fun q m j => m = 1 /\ Req q (view (H1Joint.hxe u chk) m j))
    (fun _ k => k = 0) AllowK.
Proof.
  intros As S m j q (_ & Lj) _ (-> & Rq) k i _ ->. cbn in Lj.
  destruct (As j q Lj Rq) as (k' & i' & v & _ & Lk & _ & G). assert (k' = 0) as -> by lia. exact (S q _ G).
Qed.

Theorem auth_control_cum (rn : bool -> nat -> Prop) :
  let chk := H1Joint.chk_of H1Joint.u0 (fun _ q => negb q) in
  AuthCum (H1Joint.P1 SFAuth.ga SFAuth.da rn) (H1Joint.hxe H1Joint.u0 chk)
    (fun q m j => m = 1 /\ SFAuth.Ra q (view (H1Joint.hxe H1Joint.u0 chk) m j)) (fun _ k => k = 0) SFAuth.ga.
Proof.
  intros chk. destruct (SFAuth.auth_control rn) as (_ & _ & _ & As & _).
  apply (authsafe_cum _ _ _ _ _ _ _ As). intros q w G. exact G.
Qed.

(** ** SDII-F50: responsibility coverage

    [AuthCum] and [AuthDel] say nothing about an object no responsible
    component is upstream of.  [RespCover]: every obligation on a live
    object acted on has a responsible component on its way.  It is a
    separate condition; the processing component need not be the one
    responsible. *)
Section Cover.
  Context {V A N Q : Type}.
  Variables (P : @policy V A N Q) (e : @exec V Q) (Need : Q -> nat -> nat -> Prop)
    (Resp : Q -> nat -> Prop) (AllowK : Q -> nat -> V -> Prop).

  Definition RespCover : Prop :=
    forall m j q, Live P e m j -> used e m j -> Need q m j -> exists k i, anc P e k i m j /\ Resp q k.

  Theorem cum_cover : AuthCum P e Need Resp AllowK -> RespCover ->
    forall m j q, Live P e m j -> used e m j -> Need q m j ->
      exists k i, anc P e k i m j /\ Resp q k /\ AllowK q k (view e m j).
  Proof.
    intros C Rc m j q Lv U Nd. destruct (Rc m j q Lv U Nd) as (k & i & H & R).
    exists k, i. split; [exact H|]. split; [exact R|exact (C m j q Lv U Nd k i H R)].
  Qed.

  (** SDII-F51: delegation as a pairwise grant, and the fact that the
      delegate checked.  [AuthDelChk]: as [AuthDel], and the delegate made
      a check of [q] on the way. *)
  Definition AuthDelChk (Deleg : Q -> nat -> nat -> Prop) : Prop := forall m j q, Live P e m j -> used e m j -> Need q m j ->
    forall k i, anc P e k i m j -> Resp q k -> AllowK q k (view e m j) \/
      exists k' i' v', k < k' /\ Deleg q k k' /\ anc P e k i k' i' /\ anc P e k' i' m j /\ Resp q k' /\
        chk e k' i' v' q /\ AllowK q k' (view e m j).

  Theorem delchk_del Deleg : AuthDelChk Deleg -> AuthDel P e Need Resp AllowK Deleg.
  Proof.
    intros D m j q Lv U Nd k i H R. destruct (D m j q Lv U Nd k i H R) as [G|(k' & i' & v' & L & Dl & Ak & H' & R' & _ & G)];
      [left; exact G|right; exists k', i'; repeat split; assumption].
  Qed.

  (** Renewal is backed by delegation: a component may renew a decision
      only where every responsible component before it delegated to it. *)
  Definition RenewDeleg (Deleg : Q -> nat -> nat -> Prop) : Prop :=
    forall q k k', k < k' -> p_renews P q k' -> Resp q k -> Deleg q k k'.

  Theorem live_deleg_pair Deleg : R3dec_live P e ->
    (forall m j q, Live P e m j -> used e m j -> Need q m j -> forall k i, anc P e k i m j -> Resp q k -> exists v, chk e k i v q) ->
    (forall q k w, p_guard P q k w -> AllowK q k w) -> (forall q k, p_renews P q k -> Resp q k) -> RenewDeleg Deleg ->
    AuthDelChk Deleg.
  Proof.
    intros D Cv S Rr RD m j q Lv U Nd k i H R. destruct (Cv m j q Lv U Nd k i H R) as (v & C).
    destruct (live_renewed P e D k i v q m j C H (or_introl U)) as [G|(k' & i' & v' & L & Ak & H' & Rn & C' & G)].
    - left. exact (S q k _ G).
    - right. exists k', i', v'. split; [exact L|]. split; [exact (RD q k k' L Rn R)|]. split; [exact Ak|]. split; [exact H'|].
      split; [exact (Rr q k' Rn)|]. split; [exact C'|exact (S q k' _ G)].
  Qed.

  (** SDII-F52: [Exposed] asked every relied view to be acted on, so a
      front end that checks and forwards could not meet it.  Here the check
      point itself is handled by [R3int]; every other relied view
      downstream must be acted on, and those carry the obligation. *)
  Definition ExposedF : Prop :=
    forall k i v q, chk e k i v q -> forall m j, anc P e k i m j -> relied P e m j ->
      (m = k /\ j = i) \/ (Live P e m j /\ used e m j /\ Need q m j).

  Theorem auth_live_f (Allow : Q -> V -> Prop) : AuthOK P e Need Allow -> GuardComplete P Allow -> R3int P e -> ExposedF ->
    R3dec_live P e.
  Proof.
    intros Ok Cm I X k i v q C m j H R. left. destruct (X k i v q C m j H R) as [(-> & ->)|(Lv & U & Nd)].
    - destruct (I k i v q C) as (G & Rd & E). apply (Rd v); [|exact G]. intros x Dx. exact (E x Dx).
    - exact (Cm q k _ (Ok m j q Lv U Nd)).
  Qed.
End Cover.

(** The responsibility set is empty: the cumulative and delegated
    readings hold although the object acted on is "/admin". *)
Theorem resp_empty : let e := exh h_plain h_admin in
  ~ AuthInd Ph e needh (fun _ _ v => gp tt 0 v) /\ AuthCum Ph e needh (fun _ _ => False) (fun _ _ v => gp tt 0 v) /\
  AuthDel Ph e needh (fun _ _ => False) (fun _ _ v => gp tt 0 v) (fun _ _ _ => False) /\
  ~ RespCover Ph e needh (fun _ _ => False).
Proof.
  intros e. assert (Lv : Live Ph e 1 0) by (split; cbn; lia).
  split; [|split; [intros m j q _ _ _ k i _ []|split; [intros m j q _ _ _ k i _ []|]]].
  - intros A. apply (A 1 0 tt Lv (conj eq_refl eq_refl) eq_refl). vm_compute. reflexivity.
  - intros Rc. destruct (Rc 1 0 tt Lv (conj eq_refl eq_refl) eq_refl) as (k & i & _ & []).
Qed.

(** SDII-F51, a witness: the policy lets the back end authorize what the
    front end delegated, and the back end made no check.  [AuthDel] holds,
    [AuthDelChk] does not. *)
Definition exb0 : @exec fview unit :=
  Exec (fun _ => 1) (fun _ j i => j = i) (fun k _ => match k with 0 => h_pct | _ => h_q end) (fun k j => k = 1 /\ j = 0)
    (fun k i v _ => k = 0 /\ i = 0 /\ v = h_pct).

Theorem deleg_unchecked :
  AuthDel Pb exb0 needh resp_all gb (fun _ k k' => k = 0 /\ k' = 1) /\ ~ AuthDelChk Pb exb0 needh resp_all gb (fun _ k k' => k = 0 /\ k' = 1).
Proof.
  assert (Gq : gb tt 1 h_q) by (unfold gb, gp; vm_compute; discriminate).
  assert (Nq : ~ gb tt 0 h_q) by (unfold gb, gi; vm_compute; discriminate).
  assert (A01 : anc Pb exb0 0 0 1 0) by (apply anc1_01; reflexivity).
  split.
  - intros m j [] _ (-> & ->) _ k i H _.
    destruct (anc_into1 Pb exb0 k i (fun j i' (E : j = i') => E) H) as [(-> & ->)|(-> & ->)]; [left; exact Gq|].
    right. exists 1, 0. split; [lia|]. split; [split; reflexivity|]. split; [exact A01|]. split; [constructor|]. split; [exact I|exact Gq].
  - intros D. destruct (D 1 0 tt ltac:(split; cbn; lia) (conj eq_refl eq_refl) eq_refl 0 0 A01 I)
      as [G|(k' & i' & v' & L & _ & _ & _ & _ & (Ek & _) & _)]; [exact (Nq G)|lia].
Qed.

(** SDII-F53: in [decision_lost_auth_kept] the object acted on is not backed. *)
Theorem decision_lost_not_backed : ~ Backed gw_pol (gw True c_only) needh.
Proof.
  intros B. destruct (B 1 0 tt ltac:(split; cbn; lia) (conj eq_refl I) eq_refl) as (k & i & v & _ & (-> & -> & ->) & G).
  revert G. vm_compute. discriminate.
Qed.

(** SDII-F54: [renewed_three] without delegation. *)
Theorem renewed_no_deleg : ~ AuthDel gw_pol (gw True gw_chk) needh resp_all (fun _ => g_app) (fun _ _ _ => False).
Proof.
  intros D. destruct renewed_three as (_ & C & _). exact (C (del_none_cum _ _ _ _ _ D)).
Qed.

(** ** SD283 (as rearranged): on the joint run, identity transport,
    [R3int] gives [R3dec_live]; no lost decision can keep [R3int] there. *)
Theorem h1_live {Q} (g : Q -> nat -> fview -> Prop) d rn u chk : H1Joint.H1Exec u ->
  R3int (H1Joint.P1 g d rn) (H1Joint.hxe u chk) -> R3dec_live (H1Joint.P1 g d rn) (H1Joint.hxe u chk).
Proof.
  intros X I. destruct (twohop_r3plus (H1Joint.h_q u) (H1Joint.h_fuel u) (H1Joint.h_ws u) g d rn chk (proj1 X) I) as (_ & R).
  exact (proj2 (proj2 (strict_live _ _ R))).
Qed.

(** A non-empty control: SD-II-F's path authorization on [u0].  The front
    end checks the GET it writes, the back end reads and acts on it; the
    obligation applies; [R3dec_live], [AuthOK], [GuardComplete] and the
    revised exposure [ExposedF] hold together. *)
Theorem auth_control_live (rn : bool -> nat -> Prop) :
  let chk := H1Joint.chk_of H1Joint.u0 (fun _ q => negb q) in
  let e := H1Joint.hxe H1Joint.u0 chk in
  let Nd := fun q m j => m = 1 /\ SFAuth.Ra q (view e m j) in
  chk 0 0 (view e 0 0) false /\ Live (H1Joint.P1 SFAuth.ga SFAuth.da rn) e 1 0 /\ used e 1 0 /\ Nd false 1 0 /\
  R3dec_live (H1Joint.P1 SFAuth.ga SFAuth.da rn) e /\ AuthOK (H1Joint.P1 SFAuth.ga SFAuth.da rn) e Nd (fun q w => SFAuth.ga q 0 w) /\
  GuardComplete (H1Joint.P1 SFAuth.ga SFAuth.da rn) (fun q w => SFAuth.ga q 0 w) /\
  ExposedF (H1Joint.P1 SFAuth.ga SFAuth.da rn) e Nd.
Proof.
  intros chk e Nd. destruct (SFAuth.auth_control rn) as (_ & _ & _ & _ & I & _).
  assert (Lb : length (back (H1Joint.h_q H1Joint.u0) (H1Joint.h_fuel H1Joint.u0) (H1Joint.h_ws H1Joint.u0)) = 1) by (vm_compute; reflexivity).
  assert (N0 : Nd false 1 0) by (split; [reflexivity|split; [reflexivity|vm_compute; reflexivity]]).
  split; [split; [reflexivity|split; [cbn; lia|split; reflexivity]]|].
  split; [split; [cbn; lia|vm_compute; lia]|]. split; [reflexivity|]. split; [exact N0|].
  split; [exact (h1_live _ _ _ _ _ H1Joint.u0_exec I)|].
  split; [exact (auth_control_authok rn)|]. split; [intros q k w G; exact G|].
  intros k i v q C m j H R. pose proof (anc_le _ _ _ _ _ _ H) as Le.
  destruct C as (-> & Li & -> & F). destruct q; [discriminate F|]. cbn in Li. assert (i = 0) as -> by lia.
  destruct m as [|[|m]].
  - left. split; [reflexivity|exact (eq_sym (anc_self _ _ _ _ _ H))].
  - right. assert (j = 0) as ->.
    { inversion H as [|m0 j0 j1 H0 Lm Lj Sr]; subst. vm_compute in Lj. lia. }
    split; [split; [cbn; lia|vm_compute; lia]|]. split; [reflexivity|exact N0].
  - exfalso. inversion H as [|m0 j0 j1 H0 Lm Lj Sr]; subst. cbn in Lm. lia.
Qed.
