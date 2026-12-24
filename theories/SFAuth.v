(** * SD257-SD259 (file SFAuth): a valid authorization basis, and [Gated]

    SD-II-F (docs/sd-ii-f-v1.md), on SD-II-D's joint run ([H1Joint]).

    SD257, [AuthSafe Req]: every request the back end reads that the
    policy requires check [q] for ([Req q v], a function of the request the
    back end executes, not of the front end's list of checks) has a check
    of [q] made on an ancestor of it ([HISem.anc]: the event relation of
    the run), and the guard of [q] holds on what the back end executes.
    It does not mention [Gated] or [GatedSel].

    SD258: [gated_auth]: when every check is required for every request
    and every passed check guards what is executed ([R3dec_strict]), the
    R6 of [H1Integrity] gives [AuthSafe].

    SD259, Proposition E ([~ Gated => ~ AuthSafe]?): false.
    [auth_not_gated]: SD-II-D's [sel_control] run, with a policy whose
    check [true] is required of no request: [AuthSafe], [R3int] and
    [TransportIntegrity] hold, R6 fails and so does [H1Integrity].  A
    front end that makes every required check is judged a violation by the
    R6 of [H1Integrity].  [AuthSafe] is a candidate written here; that it
    is the right authorization standard is not shown.

    No new axioms. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes ReqFwdDev TwoHop HIHttp HIAdmit H1Joint.
From FvHttp Require HISem.
Import ListNotations.

Section Auth.
  Context {Q : Type}.
  Variables (g : Q -> nat -> fview -> Prop) (d : Q -> nat -> ha -> Prop) (rn : Q -> nat -> Prop).

  Definition AuthSafe (Req : Q -> fview -> Prop) (u : h1run) (chk : nat -> nat -> fview -> Q -> Prop) : Prop :=
    forall i q, i < length (back (h_q u) (h_fuel u) (h_ws u)) -> Req q (nth i (back (h_q u) (h_fuel u) (h_ws u)) fv0) ->
      exists k i' v, HISem.anc (P1 g d rn) (hxe u chk) k i' 1 i /\ k < 1 /\ chk k i' v q /\
        g q k (nth i (back (h_q u) (h_fuel u) (h_ws u)) fv0).

  Lemma anc_read u chk i : i < length (back (h_q u) (h_fuel u) (h_ws u)) -> HISem.anc (P1 g d rn) (hxe u chk) 0 i 1 i.
  Proof. intros L. apply (HISem.anc_step _ _ 0 i 0 i i); [constructor|cbn; lia|exact L|reflexivity]. Qed.

  (** SD258 *)
  Theorem gated_auth Req u chk : HISem.R3dec_strict (P1 g d rn) (hxe u chk) ->
    (forall q, HISem.Gated (P1 g d rn) (hxe u chk) q 0) -> AuthSafe Req u chk.
  Proof.
    intros D G i q L _. destruct (G q i 1 i ltac:(lia) (anc_read u chk i L)) as (v & C).
    exists 0, i, v. split; [exact (anc_read u chk i L)|]. split; [lia|]. split; [exact C|].
    exact (D 0 i v q C 1 i (anc_read u chk i L)).
  Qed.
End Auth.

(** ** SD259: a run that meets [AuthSafe] and fails R6 *)
Theorem auth_not_gated (rn : bool -> nat -> Prop) :
  let g (_ : bool) (_ : nat) (_ : fview) := True in
  let d (_ : bool) (_ : nat) (_ : ha) := False in
  let Req (q : bool) (_ : fview) := q = false in
  let chk := chk_of u0 (fun _ q => negb q) in
  AuthSafe g d rn Req u0 chk /\ HISem.R3int (P1 g d rn) (hxe u0 chk) /\ TransportIntegrity u0 /\
  ~ (forall q, HISem.Gated (P1 g d rn) (hxe u0 chk) q 0) /\ ~ H1Integrity g d rn u0 chk.
Proof.
  intros g d Req chk. split; [|split; [|split; [|split]]].
  - intros i q L Rq. unfold Req in Rq. subst q. exists 0, i, (nth i (map wview (h_ws u0)) fv0).
    split; [apply anc_read, L|]. split; [lia|]. split; [|exact I].
    pose proof (back_le u0 (proj1 u0_exec)) as Lb. split; [reflexivity|split; [lia|split; reflexivity]].
  - intros k i v q _. split; [exact I|]. split; [intros a b _ _; exact I|]. intros x [].
  - exact (transport_integrity u0 u0_exec).
  - intros G. apply (ungated_read g d rn u0 chk true 0 u0_reads); [|exact (G true)].
    intros v (_ & _ & _ & F). discriminate F.
  - apply (h1_integrity_fails g d rn u0 chk true 0 u0_exec u0_reads). intros v (_ & _ & _ & F). discriminate F.
Qed.

(** ** SDII-F34: a guard that reads the request

    Check [false] is a path authorization: its guard holds when the
    normalised path is the one of [w_get] ("/"), and it reads the path only
    ([HPath]).  The policy requires it of GET requests and of nothing else;
    check [true] is required of nothing.  [auth_control]: the guard accepts
    [w_get]'s view and rejects a view that differs from it in the path
    only; the policy requires the check of a GET and not of a POST; the
    guard reads the path ([HISem.Reads]); on SD-II-D's [u0], with a front
    end that makes the required check only, [AuthSafe], [R3int] and
    [TransportIntegrity] hold, the global R6 fails, and so does
    [H1Integrity]. *)
Definition v_pub : fview := wview HSDomain.w_get.
Definition v_adm : fview := ([x47; x45; x54], [x2f; x61], [], []).
Definition v_post : fview := ([x50; x4f; x53; x54], [x2f], [], []).

Definition ga (q : bool) (_ : nat) (v : fview) : Prop := if q then True else hnf HPath v = hnf HPath v_pub.
Definition da (q : bool) (_ : nat) (x : ha) : Prop := if q then False else x = HPath.
Definition Ra (q : bool) (v : fview) : Prop := q = false /\ hnf HMethod v = [[x47; x45; x54]].

Theorem auth_control (rn : bool -> nat -> Prop) :
  let chk := chk_of u0 (fun _ q => negb q) in
  (ga false 0 v_pub /\ ~ ga false 0 v_adm) /\ (Ra false v_pub /\ ~ Ra false v_post) /\
  HISem.Reads hnf (ga false 0) (da false 0) /\
  AuthSafe ga da rn Ra u0 chk /\ HISem.R3int (P1 ga da rn) (hxe u0 chk) /\ TransportIntegrity u0 /\
  ~ (forall q, HISem.Gated (P1 ga da rn) (hxe u0 chk) q 0) /\ ~ H1Integrity ga da rn u0 chk.
Proof.
  intros chk. split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
  - split; [reflexivity|]. vm_compute. discriminate.
  - split; [split; reflexivity|]. intros [_ M]. vm_compute in M. discriminate M.
  - intros a b E G. cbn [ga] in *. rewrite <- (E HPath eq_refl). exact G.
  - intros i q L Rq. destruct Rq as [-> _]. exists 0, i, (nth i (map wview (h_ws u0)) fv0).
    split; [apply anc_read, L|]. split; [lia|]. pose proof (back_le u0 (proj1 u0_exec)) as Lb. split.
    + split; [reflexivity|split; [lia|split; reflexivity]].
    + cbn [ga]. assert (i = 0) by (pose proof L as L'; revert L'; vm_compute; lia). subst i. vm_compute. reflexivity.
  - intros k i v q (-> & Li & -> & F). destruct q; [discriminate F|]. split; [|split].
    + cbn [P1 hpol HISem.p_guard ga]. cbn in Li. assert (i = 0) by lia. subst i. reflexivity.
    + intros a b E G. cbn [P1 hpol HISem.p_guard HISem.p_dom HISem.p_nf ga da] in *. rewrite <- (E HPath eq_refl). exact G.
    + intros x _. reflexivity.
  - exact (transport_integrity u0 u0_exec).
  - intros G. apply (ungated_read ga da rn u0 chk true 0 u0_reads); [|exact (G true)].
    intros v (_ & _ & _ & F). discriminate F.
  - apply (h1_integrity_fails ga da rn u0 chk true 0 u0_exec u0_reads). intros v (_ & _ & _ & F). discriminate F.
Qed.
