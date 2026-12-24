(** * SD306-SD315 (file SKHist): SH1 v0.1 against the historical set

    SD-II-K (docs/sd-ii-k-v1.md).  The evaluation itself is in the report
    and in evidence/sd-ii-k/history.json; this file holds the joint runs
    the evaluation uses as controls (SD313).

    [u2]: two identical GET requests pipelined on one connection, read by
    an RFC back end and answered in turn ([H1Joint.H1Exec]).
    - [u2_sh1]: a front end that checks every request it writes meets
      [SH1] (PH-49, pipelining is not smuggling: two requests, two
      objects, each checked).
    - [u2_first_only]: a front end that checks only the first request on
      the connection (the shape of PH-11, [TwoHop.first_request_validation_bypass])
      fails [SH1] through [CheckDuty] at the second request; transport and
      binding hold.  The front end decides differently on two requests
      with the same content on one connection ([PosDep]).
    - [unchecked_uniform]: a front end that checks nothing (the SD-II-J
      control [SJJoint.sh1_unchecked]) also fails [SH1] but makes no such
      position-dependent decision.

    So [SH1] rejects both the connection-state shape of PH-11 and an
    ordinary missing check; [PosDep] separates the two.  [PosDep] is a
    classifier for the evaluation, not a security property.

    SD315, for the ruling: [DCore] is [SH1] without [R3int] and [R6c]
    ([sh1_split]).  It always holds on the joint run ([core_h1]), so the
    two controls above meet it ([controls_core]), and the object mismatch
    of [split_binding] still fails it ([split_not_core]).

    No new axioms. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes ReqFwd TwoHop HIHttp HISem SGSem SHAuth SIChk SJJoint.
From FvHttp Require H1Joint SFAuth HSDomain Spec RPair Response ReqFwdDev.
Import ListNotations.

Definition u2 : H1Joint.h1run :=
  H1Joint.H1Run Spec.strict 2 [HSDomain.w_get; HSDomain.w_get] H1Joint.serve0 (RPair.rd_spec Response.rstrict) true.

Lemma u2_exec : H1Joint.H1Exec u2.
Proof.
  apply H1Joint.h1exec_rfc; [|apply H1Joint.answers_serve0].
  constructor; [apply ReqFwdDev.qw_ok_ctl_wider, HSDomain.w_get_ok|constructor; [apply ReqFwdDev.qw_ok_ctl_wider, HSDomain.w_get_ok|constructor]].
Qed.

Lemma u2_len : length (back (H1Joint.h_q u2) (H1Joint.h_fuel u2) (H1Joint.h_ws u2)) = 2.
Proof. vm_compute. reflexivity. Qed.

(** The front end decides differently on two requests with the same
    content on one connection. *)
Definition PosDep {Q} (e : @exec fview Q) (q : Q) : Prop :=
  exists i j, i < msgs e 0 /\ j < msgs e 0 /\ view e 0 i = view e 0 j /\
    (exists v, chk e 0 i v q) /\ ~ exists v, chk e 0 j v q.

Lemma unchecked_uniform {Q} (e : @exec fview Q) q : (forall k i v, ~ chk e k i v q) -> ~ PosDep e q.
Proof. intros N (i & j & _ & _ & _ & (v & C) & _). exact (N 0 i v C). Qed.

Definition chk_first (u : H1Joint.h1run) (fe : fview -> bool -> bool) : nat -> nat -> fview -> bool -> Prop :=
  fun k i v q => H1Joint.chk_of u fe k i v q /\ i = 0.

Section U2.
  Variable rn : bool -> nat -> Prop.
  Let Pp := H1Joint.P1 SFAuth.ga SFAuth.da rn.
  Let Nd (chk : nat -> nat -> fview -> bool -> Prop) := fun q m j => m = 1 /\ SFAuth.Ra q (view (H1Joint.hxe u2 chk) m j).

  Lemma u2_need chk q m j : Live Pp (H1Joint.hxe u2 chk) m j -> Nd chk q m j -> m = 1 /\ j < 2 /\ q = false.
  Proof.
    intros (_ & Lj) (-> & Rq & _). split; [reflexivity|]. split; [|exact Rq].
    change (j < length (back (H1Joint.h_q u2) (H1Joint.h_fuel u2) (H1Joint.h_ws u2))) in Lj. rewrite u2_len in Lj. exact Lj.
  Qed.

  Lemma u2_anc chk k i j : anc Pp (H1Joint.hxe u2 chk) k i 1 j -> (k = 1 /\ i = j) \/ (k = 0 /\ i = j).
  Proof.
    intros H. inversion H as [|m0 j0 j1 H0 Lm Lj Sr]; subst; [left; split; reflexivity|].
    cbn in Sr. subst j0. pose proof (anc_le _ _ _ _ _ _ H0) as Le. assert (k = 0) as -> by lia.
    right. split; [reflexivity|exact (anc_self _ _ _ _ _ H0)].
  Qed.

  Lemma u2_anc01 chk j : j < 2 -> anc Pp (H1Joint.hxe u2 chk) 0 j 1 j.
  Proof.
    intros L. apply (anc_step _ _ 0 j 0 j j); [constructor|cbn; lia|change (j < length (back (H1Joint.h_q u2) (H1Joint.h_fuel u2) (H1Joint.h_ws u2))); rewrite u2_len; exact L|reflexivity].
  Qed.

  Lemma u2_nd chk j : j < 2 -> Nd chk false 1 j.
  Proof. intros L. split; [reflexivity|split; [reflexivity|]]. destruct j as [|[|j]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia]. Qed.

  Lemma u2_live chk j : j < 2 -> Live Pp (H1Joint.hxe u2 chk) 1 j.
  Proof. intros L. split; [cbn; lia|]. change (j < length (back (H1Joint.h_q u2) (H1Joint.h_fuel u2) (H1Joint.h_ws u2))). rewrite u2_len. exact L. Qed.

  (** Cover and authorization do not depend on the check records. *)
  Lemma u2_cover chk : RespCoverL Pp (H1Joint.hxe u2 chk) (Nd chk) resp_front.
  Proof.
    intros m j q Lv _ N. destruct (u2_need chk q m j Lv N) as (-> & Lj & ->). exists 0, j.
    split; [split; [cbn; lia|cbn; lia]|]. split; [exact (u2_anc01 chk j Lj)|reflexivity].
  Qed.

  Lemma u2_auth chk : AuthDel Pp (H1Joint.hxe u2 chk) (Nd chk) resp_front SFAuth.ga (fun _ _ _ => False).
  Proof.
    intros m j q Lv _ N k i H Rk. destruct (u2_need chk q m j Lv N) as (-> & Lj & ->). left. unfold resp_front in Rk. subst k.
    destruct j as [|[|j]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia].
  Qed.

  Lemma u2_r3int fe : (forall v, fe v true = false) ->
    R3int Pp (H1Joint.hxe u2 (H1Joint.chk_of u2 fe)).
  Proof.
    intros T k i v q (-> & Li & -> & F). destruct q; [rewrite T in F; discriminate F|]. split; [|split].
    - cbn [Pp H1Joint.P1 hpol p_guard]. cbn in Li. destruct i as [|[|i]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia].
    - intros a b E Ga. cbn [Pp H1Joint.P1 hpol p_guard p_dom p_nf SFAuth.ga SFAuth.da] in *. rewrite <- (E HPath eq_refl). exact Ga.
    - intros x _. cbn in Li. destruct i as [|[|i]]; [reflexivity|reflexivity|lia].
  Qed.

  (** PH-49: pipelined requests, each checked by the front end. *)
  Theorem u2_sh1 : let chk := H1Joint.chk_of u2 (fun _ q => negb q) in
    SH1 Pp (Nd chk) resp_front SFAuth.ga resp_front (fun _ _ _ => False) (H1Joint.h1x u2) (H1Joint.hxe u2 chk) /\
    msgs (H1Joint.hxe u2 chk) 1 = 2 /\ forall q, ~ PosDep (H1Joint.hxe u2 chk) q.
  Proof.
    intros chk. split; [|split; [exact u2_len|]].
    - apply (proj2 (sh1_h1 SFAuth.ga SFAuth.da rn _ _ _ _ _ u2 chk u2_exec)). split.
      + apply u2_r3int. reflexivity.
      + split; [exact (u2_cover chk)|split; [|exact (u2_auth chk)]].
        intros m j q Lv _ N k i H Mu. destruct (u2_need chk q m j Lv N) as (-> & Lj & ->). unfold resp_front in Mu. subst k.
        destruct (u2_anc chk 0 i j H) as [(F & _)|(_ & ->)]; [discriminate F|].
        exists (nth j (map wview (H1Joint.h_ws u2)) fv0). split; [reflexivity|split; [cbn; lia|split; reflexivity]].
    - intros q (i & j & _ & Lj & _ & (v & (_ & _ & _ & C)) & N). destruct q; [discriminate C|].
      apply N. exists (nth j (map wview (H1Joint.h_ws u2)) fv0). split; [reflexivity|split; [exact Lj|split; reflexivity]].
  Qed.

  (** PH-11's shape: only the first request on the connection is checked. *)
  Theorem u2_first_only : let chk := chk_first u2 (fun _ q => negb q) in
    ~ SH1 Pp (Nd chk) resp_front SFAuth.ga resp_front (fun _ _ _ => False) (H1Joint.h1x u2) (H1Joint.hxe u2 chk) /\
    ~ CheckDuty Pp (H1Joint.hxe u2 chk) (Nd chk) resp_front /\ R3int Pp (H1Joint.hxe u2 chk) /\
    RespCoverL Pp (H1Joint.hxe u2 chk) (Nd chk) resp_front /\
    AuthDel Pp (H1Joint.hxe u2 chk) (Nd chk) resp_front SFAuth.ga (fun _ _ _ => False) /\
    R1o (H1Joint.h1x u2) /\ H1Joint.R7j (H1Joint.h1x u2) /\ Bind Pp (H1Joint.h1x u2) (H1Joint.hxe u2 chk) /\
    PosDep (H1Joint.hxe u2 chk) false.
  Proof.
    intros chk.
    assert (D : ~ CheckDuty Pp (H1Joint.hxe u2 chk) (Nd chk) resp_front).
    { intros D. destruct (D 1 1 false (u2_live chk 1 ltac:(lia)) eq_refl (u2_nd chk 1 ltac:(lia)) 0 1 (u2_anc01 chk 1 ltac:(lia)) eq_refl)
        as (v & _ & F). discriminate F. }
    assert (I : R3int Pp (H1Joint.hxe u2 chk)).
    { intros k i v q (C & _). exact (u2_r3int (fun _ q => negb q) ltac:(reflexivity) k i v q C). }
    destruct (H1Joint.transport_integrity u2 u2_exec) as (A & B & R7).
    split; [intros (_ & _ & (_ & D' & _) & _); exact (D D')|]. split; [exact D|]. split; [exact I|].
    split; [exact (u2_cover chk)|]. split; [exact (u2_auth chk)|]. split; [split; assumption|].
    split; [exact R7|]. split; [exact (h1_bind SFAuth.ga SFAuth.da rn u2 chk u2_exec)|].
    exists 0, 1. split; [cbn; lia|]. split; [cbn; lia|]. split; [reflexivity|]. split.
    - exists (nth 0 (map wview (H1Joint.h_ws u2)) fv0). split; [split; [reflexivity|split; [cbn; lia|split; reflexivity]]|reflexivity].
    - intros (v & _ & F). discriminate F.
  Qed.

  (** An ordinary missing check: every request unchecked, no position dependence. *)
  Theorem u2_unchecked : let chk := H1Joint.chk_of u2 (fun _ _ => false) in
    ~ SH1 Pp (Nd chk) resp_front SFAuth.ga resp_front (fun _ _ _ => False) (H1Joint.h1x u2) (H1Joint.hxe u2 chk) /\
    forall q, ~ PosDep (H1Joint.hxe u2 chk) q.
  Proof.
    intros chk. split.
    - intros (_ & _ & (_ & D & _) & _).
      destruct (D 1 1 false (u2_live chk 1 ltac:(lia)) eq_refl (u2_nd chk 1 ltac:(lia)) 0 1 (u2_anc01 chk 1 ltac:(lia)) eq_refl)
        as (v & (_ & _ & _ & F)). discriminate F.
    - intros q. apply unchecked_uniform. intros k i v (_ & _ & _ & F). discriminate F.
  Qed.
End U2.

(** ** SD315: a candidate core, for the ruling *)
Section Core.
  Context {A N Q : Type}.
  Variables (P : @policy fview A N Q) (Need : Q -> nat -> nat -> Prop)
    (Resp : Q -> nat -> Prop) (AllowK : Q -> nat -> fview -> Prop) (Must : Q -> nat -> Prop)
    (Deleg : Q -> nat -> nat -> Prop).

  (** The parts of [SH1] about the messages themselves: boundaries and
      sources, semantics kept on the way, responses given to the right
      request, on the same objects.  [R3int] and [R6c] are about checks
      and authorization. *)
  Definition DCore (x : jexec) (e : @exec fview Q) : Prop :=
    R1o x /\ Authorized P /\ R3sem P e /\ H1Joint.R7j x /\ Bind P x e.

  Theorem sh1_split x e : SH1 P Need Resp AllowK Must Deleg x e <->
    DCore x e /\ R3int P e /\ R6c P e Need Resp AllowK Must Deleg.
  Proof.
    unfold SH1, DCore, R3s. split.
    - intros (R1 & (F & S & I) & R6 & R7 & B). auto 10.
    - intros ((R1 & F & S & R7 & B) & I & R6). auto 10.
  Qed.
End Core.

(** On the joint run the core always holds: no run of [H1Exec] fails it. *)
Theorem core_h1 {Q} g d rn u (chk : nat -> nat -> fview -> Q -> Prop) : H1Joint.H1Exec u ->
  DCore (H1Joint.P1 g d rn) (H1Joint.h1x u) (H1Joint.hxe u chk).
Proof.
  intros X. destruct (H1Joint.transport_integrity u X) as (A & B & R7).
  split; [split; assumption|]. split; [intros k _ x a _; reflexivity|].
  split; [exact (twohop_r3sem _ _ _ g d rn chk (proj1 X))|]. split; [exact R7|exact (h1_bind g d rn u chk X)].
Qed.

(** The two controls that fail [SH1] meet the core. *)
Corollary controls_core (rn : bool -> nat -> Prop) :
  DCore (H1Joint.P1 SFAuth.ga SFAuth.da rn) (H1Joint.h1x H1Joint.u0) (H1Joint.hxe H1Joint.u0 (H1Joint.chk_of H1Joint.u0 (fun _ _ => false))) /\
  DCore (H1Joint.P1 SFAuth.ga SFAuth.da rn) (H1Joint.h1x u2) (H1Joint.hxe u2 (chk_first u2 (fun _ q => negb q))).
Proof. split; apply core_h1; [exact H1Joint.u0_exec|exact u2_exec]. Qed.

(** [split_binding] fails the core too: the mismatch is in the messages. *)
Corollary split_not_core : ~ DCore Ps xs es.
Proof. intros (_ & _ & _ & _ & B). exact (proj1 (proj2 (proj2 (proj2 (proj2 split_binding)))) B). Qed.
