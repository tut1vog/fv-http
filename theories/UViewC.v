(** * SD-II-V-4, V-C8 (F256 to F259): the connection's own 408 compared by its octets

    The user's ruling on V-C8: accepted as a definition gap of v0.1 (an
    over-strict constraint), candidate approved, v0.1 stays frozen.  A
    terminating connection-level response is compared by the octets both
    sides took, not by how each side found its end.  The relaxation is
    narrow: only the 408 of [XOneH1B.Res408], with every other condition of
    [Res408] kept; [hok] is not changed anywhere else, and a response of an
    exchange is judged as by v0.1.

    - F256: [hok_conn] is [hok] without the equality of the boundary
      reading [h1bd]; [Res408C] is [Res408] with [hok_conn] in place of
      [hok]; [HConflictC] and [HCompleteC] are v0.1's [HConflict] and
      [HComplete] with [Res408C] in place of [Res408].  The intervals are
      still compared ([bsp y = bsp z]), and a reading allowed to differ is
      not allowed to be missing ([hfull] still asks for [h1bd]).
    - F257, F262: [head_viol_safe]: a well-formed observation whose client
      wrote the HEAD request it reads the response for ([MethCons]), v0.1
      Viol and candidate Safe; [head_only_bd]: the two views agree in every
      component but the boundary reading.  A constructed observation; HS's
      HF execution of the same shape is [HSXHead.head_run] (PR #859).
    - F263: [MethCons], the method a response is read with is that of its
      exchange's request; v0.1's [HWF] does not ask it ([head_meth]: the
      earlier witness, a GET written and HEAD read, is well formed).
    - F258: [violC_viol] (candidate Viol implies v0.1 Viol), [safe_safeC]
      (v0.1 Safe implies candidate Safe), and the removed conflicts:
      [kept_unless_res] (a v0.1 conflict stays unless some exchange is
      resolved by the candidate and not by v0.1) and [res_only_bd] (such a
      resolution differs from v0.1's only in the boundary reading, both
      readings known and unequal).
    - F259: the regressions ([bd_only_safe] to [witness_kept]). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes RResp5 RHop4 RField5 XOne XOneDec XOneView XOneH1B.
From FvHttp Require XOneH1Ex HFUri H1Ser SFinal.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.
Local Notation B := HFUri.B.

(** ** F256 *)
Definition hok_conn (a b : hv) : Prop :=
  agree eq (h1k a) (h1k b) /\ agree eq (h1m a) (h1m b) /\ agree SFinal.tok_u (h1t a) (h1t b) /\
  agree fsame (h1f a) (h1f b) /\ agree eq (h1c a) (h1c b) /\ agree fsame (h1tr a) (h1tr b) /\
  agree eq (h1st a) (h1st b) /\ agree eq (h1me a) (h1me b) /\ agree eq (h1cl a) (h1cl b).

Lemma hok_hok_conn a b : hok a b -> hok_conn a b.
Proof. intros (K & M & T & F & C & Tr & S & Me & _ & L). repeat split; assumption. Qed.

Lemma hok_conn_bd a b : hok_conn a b -> agree eq (h1bd a) (h1bd b) -> hok a b.
Proof. intros (K & M & T & F & C & Tr & S & Me & L) Bd. repeat split; assumption. Qed.

Definition Res408C (o : hobs) (k : nat) : Prop :=
  exists pre z prew y,
    br (hr o) = pre ++ [z] /\ bp (hr o) = None /\ bkey z = Some k /\
    bw (hr o) = prew ++ [y] /\ bkey y = None /\ bsp y = bsp z /\
    h1m (bval y) = Some s408 /\ (h1m (bval z) = None \/ h1m (bval z) = Some s408) /\ h1cl (bval y) = Some true /\
    hok_conn (bval y) (bval z) /\ (forall x, In x pre -> bsp x <> bsp z) /\ (exists x, In x (bw (hq o)) /\ bkey x = Some k) /\
    brc (hq o) = true /\ bp (hq o) = None /\ length (br (hq o)) = k /\ k < length (bw (hq o)) /\
    (forall x, In x pre -> bkey x <> Some k) /\
    (forall j, j < k -> exists x, In x pre /\ bkey x = Some j /\ hfinal (bval x) = true).

Lemma res408_C o k : Res408 o k -> Res408C o k.
Proof.
  intros (pre & z & prew & y & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & O & R).
  exists pre, z, prew, y. repeat (split; [assumption|]). split; [exact (hok_hok_conn _ _ O)|exact R].
Qed.

Definition HConflictC (o : hobs) : Prop := HConflict0 o /\ forall k, Res408C o k -> HConflict0 (strip o).

Definition TakenQC (o : hobs) : Prop :=
  let d := xdir (hq o) in
  forall y, In y (w d) -> (exists x, In x (r d) /\ rs x = Some (wi y)) \/
    (exists k, wk y = Some k /\ (lookup (hcq o) k = Some Aborted \/ lookup (hsq o) k = Some Aborted \/ Res408C o k)).

Definition HFinishedC (o : hobs) : Prop :=
  let e := xone o in let ks := wkeys (rqs e) in let rd := rkeys (rqs e) in
  Closed (cq e) ks /\ Closed (cr e) ks /\
  (forall k, In k ks -> (In k rd /\ Closed (sq e) [k] /\ Closed (sr e) [k]) \/ (~ In k rd /\ (lookup (cq e) k = Some Aborted \/ Res408C o k))) /\
  TakenQC o /\ TakenR o /\
  (forall k, lookup (cr e) k = Some Ended -> exists x, In x (r (rsp e)) /\ rk x = Some k /\ hfinal (rv x) = true) /\
  bp (hq o) = None /\ bp (hr o) = None.

Definition HCompleteC (o : hobs) : Prop := Evidence hfull (xone o) /\ MethFull o /\ HFinishedC o.
Definition HSafeC (o : hobs) : Prop := HWF o /\ ~ HConflictC o /\ HCompleteC o.
Definition HViolC (o : hobs) : Prop := HWF o /\ HConflictC o.
Definition HGapC (o : hobs) : Prop := HWF o /\ ~ HConflictC o /\ ~ HCompleteC o.

(** ** F258 *)
Theorem conflictC_conflict o : HConflictC o -> HConflict o.
Proof. intros (C & S). split; [exact C|intros k R; exact (S k (res408_C o k R))]. Qed.

Theorem violC_viol o : HViolC o -> HViol o.
Proof. intros (W & C). exact (conj W (conflictC_conflict o C)). Qed.

Lemma complete_C o : HComplete o -> HCompleteC o.
Proof.
  intros (E & M & (A & Bc & C & D & T & F & P & Q)). split; [exact E|split; [exact M|]].
  refine (conj A (conj Bc (conj _ (conj _ (conj T (conj F (conj P Q))))))).
  - intros k K. destruct (C k K) as [X|(X & [Y|Y])]; [left; exact X|right; split; [exact X|left; exact Y]|right; split; [exact X|right; exact (res408_C o k Y)]].
  - intros y Y. destruct (D y Y) as [X|(k & K & [Z|[Z|Z]])]; [left; exact X|right; exists k; auto|right; exists k; auto|right; exists k; split; [exact K|right; right; exact (res408_C o k Z)]].
Qed.

Theorem safe_safeC o : HSafe o -> HSafeC o.
Proof.
  intros (W & N & C). split; [exact W|split; [intros X; exact (N (conflictC_conflict o X))|exact (complete_C o C)]].
Qed.

Theorem kept_unless_res o : (forall k, Res408C o k -> Res408 o k) -> HConflict o -> HConflictC o.
Proof. intros R (C & S). split; [exact C|intros k X; exact (S k (R k X))]. Qed.

Theorem res_only_bd o k : Res408C o k -> ~ Res408 o k ->
  exists pre z prew y u v, br (hr o) = pre ++ [z] /\ bw (hr o) = prew ++ [y] /\ hok_conn (bval y) (bval z) /\
    h1bd (bval y) = Some u /\ h1bd (bval z) = Some v /\ u <> v.
Proof.
  intros (pre & z & prew & y & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & O & R) N.
  exists pre, z, prew, y. destruct (h1bd (bval y)) as [u|] eqn:Ey; [destruct (h1bd (bval z)) as [v|] eqn:Ez|].
  - exists u, v. repeat (split; [assumption|]). split; [reflexivity|split; [reflexivity|]]. intros <-. apply N.
    exists pre, z, prew, y. repeat (split; [assumption|]). split; [|exact R]. apply (hok_conn_bd _ _ O). intros a b Ea Eb. congruence.
  - exfalso. apply N. exists pre, z, prew, y. repeat (split; [assumption|]). split; [|exact R]. apply (hok_conn_bd _ _ O). intros a b Ea Eb. congruence.
  - exfalso. apply N. exists pre, z, prew, y. repeat (split; [assumption|]). split; [|exact R]. apply (hok_conn_bd _ _ O). intros a b Ea Eb. congruence.
Qed.

(** ** Facts for the regressions *)
Lemma boundary_stripC o k : Res408C o k -> Boundary (hr o) -> Boundary (hr (strip o)).
Proof.
  intros (pre & z & prew & y & Er & _ & _ & Ew & _ & Sy & _) (T & [(x & X & N)|(p & P & N)]).
  - split; [exact T|left]. cbn. rewrite Er in X |- *. rewrite removelast_last. apply in_app_or in X as [X|[<-|[]]]; [exists x; auto|].
    exfalso. apply N. rewrite Ew, map_app. apply in_or_app. right. left. exact Sy.
  - split; [exact T|right]. exists p. split; [exact P|exact N].
Qed.

Lemma res408C_consistent o k : Res408C o k -> ~ HConflict0 (strip o) -> ~ HConflictC o.
Proof. intros R N (_ & S). exact (N (S k R)). Qed.

Lemma no_res_keyed o : (forall x, In x (bw (hr o)) -> bkey x <> None) -> forall k, ~ Res408C o k /\ ~ Res408 o k.
Proof.
  intros K k. assert (F : forall prew y, bw (hr o) = prew ++ [y] -> bkey y = None -> False).
  { intros prew y E N. apply (K y); [rewrite E; apply in_or_app; right; left; reflexivity|exact N]. }
  split; intros (pre & z & prew & y & _ & _ & _ & Ew & Ny & _); exact (F prew y Ew Ny).
Qed.

(** The responses of exchanges only: the candidate is v0.1. *)
Theorem keyed_same o : (forall x, In x (bw (hr o)) -> bkey x <> None) ->
  (HViolC o <-> HViol o) /\ (HSafeC o <-> HSafe o) /\ (HGapC o <-> HGap o).
Proof.
  intros K. pose proof (no_res_keyed o K) as NR.
  assert (Cf : HConflictC o <-> HConflict o).
  { split; [apply conflictC_conflict|apply kept_unless_res; intros k X; destruct (proj1 (NR k) X)]. }
  assert (Cm : HCompleteC o <-> HComplete o).
  { split; [|apply complete_C]. intros (E & M & (A & Bc & C & D & T & F & P & Q)). split; [exact E|split; [exact M|]].
    refine (conj A (conj Bc (conj _ (conj _ (conj T (conj F (conj P Q))))))).
    - intros k Kk. destruct (C k Kk) as [X|(X & [Y|Y])]; [left; exact X|right; split; [exact X|left; exact Y]|destruct (proj1 (NR k) Y)].
    - intros y Y. destruct (D y Y) as [X|(k & Kk & [Z|[Z|Z]])]; [left; exact X|right; exists k; auto|right; exists k; auto|destruct (proj1 (NR k) Z)]. }
  unfold HViolC, HSafeC, HGapC, HViol, HSafe, HGap. rewrite Cf, Cm. tauto.
Qed.

(** ** F257: the same octets read two ways *)
Definition cv_head : hv :=
  HV (Some QFinal) (Some (H1Ser.dec 408)) None (Some XOneH1Ex.rf) (Some []) (Some []) None (Some (B "HEAD")) (Some NoBody) (Some true).
(** F262: the client's written request is the HEAD request it reads the
    response for (v0.1's [XOneH1Ex.qa], a GET, with its method changed). *)
Definition qa_head : hv :=
  let q := XOneH1Ex.qa in HV (h1k q) (Some (B "HEAD")) (h1t q) (h1f q) (h1c q) (h1tr q) (h1st q) (h1me q) (h1bd q) (h1cl q).
Definition o_head : hobs :=
  HObs (BDir [((0, 10), Some 0, qa_head)] [] None true true)
       (BDir [((0, 5), None, XOneH1Ex.resp 408 [] None true)] [((0, 5), Some 0, cv_head)] None true true)
       [] XOneH1Ex.fin1 XOneH1Ex.fin1 [] [] External External true.

(** F263: the method a response is read with is the method of the request
    of its exchange.  v0.1's [HWF] does not ask this. *)
Definition MethCons (o : hobs) : Prop :=
  forall x y k m, In x (br (hr o)) -> bkey x = Some k -> h1me (bval x) = Some m ->
    In y (bw (hq o)) -> bkey y = Some k -> h1m (bval y) = Some m.

Theorem head_meth : MethCons o_head /\ HWF (XOneH1Ex.idlev cv_head) /\ ~ MethCons (XOneH1Ex.idlev cv_head).
Proof.
  split; [|split; [XOneH1Ex.hwf|]].
  - intros x y k m X K M Y Ky. vm_compute in X, Y. destruct X as [<-|[]]. destruct Y as [<-|[]].
    vm_compute in M. injection M as <-. reflexivity.
  - intros C. specialize (C ((0, 5), Some 0, cv_head) ((0, 10), Some 0, XOneH1Ex.qa) 0 (B "HEAD")
      (or_introl eq_refl) eq_refl eq_refl (or_introl eq_refl) eq_refl). vm_compute in C. discriminate C.
Qed.

Theorem head_only_bd : hok_conn (XOneH1Ex.resp 408 [] None true) cv_head /\ ~ hok (XOneH1Ex.resp 408 [] None true) cv_head /\
  h1bd (XOneH1Ex.resp 408 [] None true) = Some (Len 0) /\ h1bd cv_head = Some NoBody.
Proof.
  split; [|split; [intros (_ & _ & _ & _ & _ & _ & _ & _ & Bd & _); specialize (Bd _ _ eq_refl eq_refl); discriminate Bd|split; reflexivity]].
  repeat split; intros u v E F; vm_compute in E, F; try discriminate E; try discriminate F;
    injection E as <-; injection F as <-; first [reflexivity|apply XOneH1B.fsame_refl'].
Qed.

Lemma head_res : Res408C o_head 0.
Proof.
  exists [], ((0, 5), Some 0, cv_head), [], ((0, 5), None, XOneH1Ex.resp 408 [] None true).
  repeat match goal with |- _ /\ _ => split end; try reflexivity; try (right; reflexivity); try (cbn; lia); try (intros x []); try (intros j L; lia);
    try exact (proj1 head_only_bd); try (eexists; split; [cbn; left; reflexivity|reflexivity]).
Qed.

Ltac closed_t := intros k K; vm_compute in K; repeat match goal with H : _ \/ _ |- _ => destruct H as [<-|H] | H : False |- _ => destruct H end; eexists; split; reflexivity.

Theorem head_viol_safe : HWF o_head /\ MethCons o_head /\ HViol o_head /\ HSafeC o_head.
Proof.
  assert (W : HWF o_head) by XOneH1Ex.hwf. split; [exact W|split; [exact (proj1 head_meth)|split]].
  - apply conn_misattr_viol; [exact W| |].
    + exists (Rd 0 (Some 0) (Some (0, 0)) cv_head), (Wr (0, 0) None (XOneH1Ex.resp 408 [] None true)).
      split; [vm_compute; left; reflexivity|split; [vm_compute; left; reflexivity|split; [reflexivity|discriminate]]].
    + intros k R. destruct (res408_view _ _ R) as (pre & z & prew & y & Er & Ew & O).
      destruct prew as [|a t]; [|destruct t; discriminate Ew]. destruct pre as [|b u]; [|destruct u; discriminate Er].
      cbn in Ew, Er. injection Ew as <-. injection Er as <-. exact (proj1 (proj2 head_only_bd) O).
  - split; [exact W|split; [apply (res408C_consistent _ 0 head_res); XOneH1Ex.noconf0|]].
    split; [apply (evb_ok hfull hfullb hfullb_ok); vm_compute; reflexivity|split; [XOneH1Ex.meth|]].
    split; [closed_t|]. split; [closed_t|].
    split; [intros k K; vm_compute in K; destruct K as [<-|[]]; right; split; [vm_compute; tauto|right; exact head_res]|].
    split; [intros y Y; vm_compute in Y; destruct Y as [<-|[]]; right; exists 0; split; [reflexivity|right; right; exact head_res]|].
    split; [intros y Y; vm_compute in Y; destruct Y as [<-|[]];
            left; exists (Rd 0 (Some 0) (Some (0, 0)) cv_head); split; [vm_compute; left; reflexivity|reflexivity]|].
    split; [|split; reflexivity].
    intros k K. destruct k as [|k]; [|discriminate K].
    exists (Rd 0 (Some 0) (Some (0, 0)) cv_head). split; [vm_compute; left; reflexivity|split; reflexivity].
Qed.

(** ** F259: regressions *)
Theorem bd_only_safe : HViol o_head /\ HSafeC o_head.
Proof. exact (proj2 (proj2 head_viol_safe)). Qed.

Theorem interval_kept : HViolC (XOneH1Ex.idle 408 true (2, 5)).
Proof.
  destruct XOneH1Ex.h1b_hs274 as (W & _). split; [exact W|].
  assert (Bd : Boundary (hr (XOneH1Ex.idle 408 true (2, 5)))).
  { split; [reflexivity|left]. eexists; split; [left; reflexivity|]. vm_compute. intros [E|[]]. discriminate E. }
  split; [right; right; left; exact Bd|intros k R; right; right; left; exact (boundary_stripC _ k R Bd)].
Qed.

Lemma idlev_conflictC cv : HWF (XOneH1Ex.idlev cv) -> ~ hok_conn (XOneH1Ex.resp 408 [] None true) cv -> HViolC (XOneH1Ex.idlev cv).
Proof.
  intros W N. split; [exact W|split].
  - left. right. left. left. exists (Rd 0 (Some 0) (Some (0, 0)) cv), (Wr (0, 0) None (XOneH1Ex.resp 408 [] None true)).
    split; [vm_compute; left; reflexivity|split; [vm_compute; left; reflexivity|split; [reflexivity|discriminate]]].
  - intros k (pre & z & prew & y & Er & _ & _ & Ew & _ & _ & _ & _ & _ & O & _). exfalso.
    destruct prew as [|a t]; [|destruct t; discriminate Ew]. destruct pre as [|b u]; [|destruct u; discriminate Er].
    cbn in Ew, Er. injection Ew as <-. injection Er as <-. exact (N O).
Qed.

Theorem content_kept : HViolC (XOneH1Ex.idlev XOneH1Ex.cv_close) /\ HViolC (XOneH1Ex.idlev XOneH1Ex.cv_body) /\ HViolC (XOneH1Ex.idlev XOneH1Ex.cv_field).
Proof.
  split; [|split]; apply idlev_conflictC; try XOneH1Ex.hwf.
  - intros (_ & _ & _ & _ & _ & _ & _ & _ & L). specialize (L _ _ eq_refl eq_refl). discriminate L.
  - intros (_ & _ & _ & _ & C & _). specialize (C _ _ eq_refl eq_refl). discriminate C.
  - intros (_ & _ & _ & F & _). specialize (F _ _ eq_refl eq_refl (B "retry-after")). vm_compute in F. discriminate F.
Qed.

(** The connection-level 200 and the 408 without the close stay
    misattributions: [Res408C] keeps the status and the close. *)
Theorem misattr_kept : HViolC (XOneH1Ex.idle 200 true (0, 5)) /\ HViolC (XOneH1Ex.idle 408 false (0, 5)).
Proof.
  split; (split; [XOneH1Ex.hwf|split; [left; right; left; left; apply XOneH1Ex.idle_misattr|]]);
    intros k (pre & z & prew & y & _ & _ & _ & Ew & _ & _ & M & _ & C & _); exfalso;
    destruct prew as [|a t]; try (destruct t; discriminate Ew); cbn in Ew; injection Ew as <-; vm_compute in M, C; discriminate.
Qed.

(** Evidence unknown, no other conflict: Gap, as in v0.1. *)
Lemma unknown_res : Res408C (XOneH1Ex.idlev XOneH1Ex.cv_unknown) 0.
Proof. apply res408_C. exact XOneH1Ex.idlev_res. Qed.

Theorem unknown_gap : HGap (XOneH1Ex.idlev XOneH1Ex.cv_unknown) /\ HGapC (XOneH1Ex.idlev XOneH1Ex.cv_unknown).
Proof.
  split; [exact XOneH1Ex.h1b_idle_unknown|]. destruct XOneH1Ex.h1b_idle_unknown as (W & _ & G).
  split; [exact W|split; [apply (res408C_consistent _ 0 unknown_res); XOneH1Ex.noconf0|]].
  intros ((_ & _ & _ & _ & _ & _ & _ & _ & (_ & F)) & _).
  destruct (F (Rd 0 (Some 0) (Some (0, 0)) XOneH1Ex.cv_unknown) ltac:(vm_compute; left; reflexivity)) as (_ & _ & Fl & _). apply Fl. reflexivity.
Qed.

(** Responses of exchanges, and the historical witnesses on them, judged as
    by v0.1: PH-19's shape and the changed content stay Viol. *)
Theorem witness_kept : HViolC (XOneH1Ex.early 5 10) /\ HViolC XOneH1Ex.body.
Proof.
  assert (K1 : forall x, In x (bw (hr (XOneH1Ex.early 5 10))) -> bkey x <> None) by (intros x X; vm_compute in X; destruct X as [<-|[]]; discriminate).
  assert (K2 : forall x, In x (bw (hr XOneH1Ex.body)) -> bkey x <> None) by (intros x X; vm_compute in X; destruct X as [<-|[]]; discriminate).
  split; [apply (proj2 (proj1 (keyed_same _ K1))); exact XOneH1Ex.h1b_early_inside|apply (proj2 (proj1 (keyed_same _ K2))); exact XOneH1Ex.h1b_body].
Qed.

(** v0.1's idle 408 control (the 408 with [Content-Length], both readings
    [Len 0]) stays Safe. *)
Theorem idle_kept : HSafeC (XOneH1Ex.idle 408 true (0, 5)).
Proof. exact (safe_safeC _ XOneH1Ex.h1b_idle). Qed.
