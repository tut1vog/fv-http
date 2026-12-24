(** * SD276-SD285 (file SHAuth): is a lost decision a lost authorization?

    SD-II-H (docs/sd-ii-h-v1.md).  SD-II-G showed the sufficient direction
    [R3dec_live /\ Covered /\ GuardSound => AuthOK] ([SGSem.live_backed],
    [SGSem.backed_auth]).  This round: does [~ R3dec_live] imply
    [~ AuthOK]?

    [Need] and [Allow] are given with the policy ([SGSem.AuthOK]); only live
    objects ([SGSem.Live]) carry obligations (SD276).

    SD278, [decision_lost_auth_kept]: no.  HIHttp's gateway rewrites
    "/app/x" to "/x" (an authorized step); the front end's guard accepts
    "/app/..." only, so its decision does not hold behind the rewrite and
    nothing renews it; the policy authorizes every path but "/admin".
    [Covered], [GuardSound], [AuthOK] hold; [R3dec_live] fails.  The guard
    accepts and rejects views, and the back end's object carries an
    obligation.

    SD280 and SD281: [GuardSound] (passing implies authorized) is what the
    sufficient direction uses; its converse [GuardComplete] (authorized
    implies passing) is what the violation direction uses
    ([live_violation_auth]); with both, a decision that fails on an
    object acted on is a failed authorization.  [complete_not_sound]: the
    converse alone does not give [AuthOK].  [auth_live] (SD277): [AuthOK],
    [GuardComplete] and [Exposed] (every relied descendant of a check is a
    live object acted on with that obligation) give [R3dec_live].

    SD279: three failures kept apart: [coverage_missing] ([R3dec_live] and
    [GuardSound] hold, [Covered] and [AuthOK] fail), [decision_lost_auth_kept]
    (decision lost, authorization kept), [pct_admin_covered] with
    [SGSem.http_pct_admin] (covered, decision and authorization lost).
    [not_all_three]: a failed [AuthOK] rules out the three premises
    together.  [renewed_auth] (SD281): a renewed decision keeps both.

    SD283: on SD-II-D's joint run, [SFAuth.AuthSafe] and [GuardSound] give
    [AuthOK] ([authsafe_authok]); [auth_control_authok] is SD-II-F's
    path-authorization run (SD284).

    The HTTP executions are view witnesses ([HIHttp.gw], [exn], [SGSem.exh]),
    except the joint run.  No new axioms. *)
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
