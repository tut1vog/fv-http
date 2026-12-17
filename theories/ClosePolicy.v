(** * V07: conditional refinement between implementation close policies

    An implementation may close a connection after a request for its own
    reasons (nginx's [early] policy: a request it answers early and
    closes after), on top of what the parser says.  [TraceRefine]
    relates the RFC profiles, which close only as the parser says; there
    is no unconditional refinement between arbitrary close policies.
    This file states when there is one.

    - [with_close mr pol]: the reader [mr] with an extra close policy
      [pol] on the accepted request.
    - [close_policy_refines]: [with_close mr pol1] refines
      [with_close mr pol2] ([TraceRefine.RefinesClose], requests equal)
      if and only if, on every request [mr] accepts without closing,
      [pol2] closing implies [pol1] closing: the concrete implementation
      closes at least whenever the abstract one does.  The condition is
      exact.
    - [with_close_faithful], [with_close_stable]: the policy does not
      change what is read, so faithfulness and prefix stability carry
      over; [close_policy_safe]: the trace safety of the abstract system
      carries over to the concrete one (as in [TraceRefine], the trace
      inclusion is after relabelling the back end's read events).
    - nginx: [ngx_close_mr lim early] is [NgxPolicy.ngx_full_mr_close]
      ([ngx_close_mr_eq]); [ngx_close_refines]: a policy that closes on
      more requests refines one that closes on fewer;
      [ngx_close_trace_safe]: for every early-close policy, the trace
      system reading with it commits, at every reachable state, a prefix
      of the front end's full requests up to [NgxFull.R_ngx] (observation
      scope [W_ngx] / [N_ngx]); [ngx_close_policy_matters]: the
      condition cannot be dropped -- a policy that never closes does not
      refine one that always closes. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec FwdSer ReqFwd CompSpec CompStream CompTrace TraceRefine InstH1 NgxReq NgxFull NgxPolicy.
From FvHttp Require NgxNgx RelayClose.
Import ListNotations.

(** ** Generic *)

Section Gen.
  Variables (A Q : Type).
  Variable mr : mreader Q A.

  Definition with_close (pol : Q -> bool) : mreader Q A := fun x =>
    match mr x with
    | MAcc q r c => MAcc q r (c || pol q)
    | o => o
    end.

  Theorem close_policy_refines pol1 pol2 :
    (forall x q r, mr x = MAcc q r false -> pol2 q = true -> pol1 q = true) <->
    RefinesClose A Q Q eq (with_close pol1) (with_close pol2).
  Proof.
    split.
    - intros H x q r c1 E. unfold with_close in E |- *.
      destruct (mr x) as [q0 r0 c0| |] eqn:Ex; try discriminate E. injection E as <- <- <-.
      exists q0, (c0 || pol2 q0). split; [reflexivity|]. split; [reflexivity|].
      intros C. destruct c0; [reflexivity|]. cbn in C |- *. exact (H _ _ _ Ex C).
    - intros H x q r E Hp. destruct (H x q r (false || pol1 q)) as (q2 & c2 & E2 & Hq & Hc).
      + unfold with_close. rewrite E. reflexivity.
      + unfold with_close in E2. rewrite E in E2. injection E2 as <- <-. cbn in Hc. exact (Hc Hp).
  Qed.

  Lemma with_close_faithful {W Q'} (wbytes : W -> list A) (view : W -> Q') (R : Q -> Q' -> Prop) (P : W -> Prop) pol :
    faithful_tr wbytes view R P mr -> faithful_tr wbytes view R P (with_close pol).
  Proof.
    intros [Hn Hf]. split.
    - intros q r c E. unfold with_close in E. destruct (mr []) as [q0 r0 c0| |] eqn:E0; try discriminate E.
      exact (Hn q0 r0 c0 eq_refl).
    - intros w y q r c Hw E. unfold with_close in E.
      destruct (mr (wbytes w ++ y)) as [q0 r0 c0| |] eqn:E0; try discriminate E. injection E as <- <- <-.
      destruct (Hf w y q0 r0 c0 Hw E0) as [HR [Hr|[Hc Hy]]]; split; auto.
      right. split; [rewrite Hc; reflexivity|exact Hy].
  Qed.

  Lemma with_close_stable pol : accept_stable mr -> accept_stable (with_close pol).
  Proof.
    intros H x z q r c E. unfold with_close in E |- *.
    destruct (mr x) as [q0 r0 c0| |] eqn:E0; try discriminate E. injection E as <- <- <-.
    rewrite (H x z q0 r0 c0 E0). reflexivity.
  Qed.

  Corollary close_policy_safe {W Q'} (wbytes : W -> list A) (view : W -> Q') (R : Q -> Q' -> Prop) (P : W -> Prop) pol1 pol2 :
    (forall x q r, mr x = MAcc q r false -> pol2 q = true -> pol1 q = true) ->
    faithful_tr wbytes view R P mr -> accept_stable mr ->
    forall s, Reach A W Q wbytes P (with_close pol1) s ->
      Inv A W Q' Q wbytes view (fun a y => exists b, a = b /\ R b y) P s.
  Proof.
    intros Hpol Hf Hs. apply (trace_safety_preservation A W Q Q wbytes P eq (with_close pol1) (with_close pol2)).
    - apply close_policy_refines, Hpol.
    - apply with_close_faithful, Hf.
    - apply with_close_stable, Hs.
  Qed.
End Gen.

Arguments with_close {A Q}.

(** ** nginx *)

Definition ngx_close_mr (lim : nat) (early : bytes -> bytes -> bool) : mreader request byte :=
  with_close (ngx_full_mr lim) (fun rq => early (req_method rq) (req_target rq)).

Lemma ngx_close_mr_eq lim early x : ngx_close_mr lim early x = ngx_full_mr_close lim early x.
Proof.
  unfold ngx_close_mr, with_close, ngx_full_mr, ngx_full_mr_close.
  destruct (ngx_req lim x); reflexivity.
Qed.

Theorem ngx_close_refines lim early1 early2 :
  (forall m t, early2 m t = true -> early1 m t = true) ->
  RefinesClose byte request request eq (ngx_close_mr lim early1) (ngx_close_mr lim early2).
Proof.
  intros H. apply close_policy_refines. intros x q r _ Hp. apply H, Hp.
Qed.

Lemma ngx_full_tr lim : faithful_tr qw_bytes qw_full R_ngx qw_ok (ngx_full_mr lim).
Proof.
  destruct (ngx_full_exact lim) as [Hn Hf]. split; [exact Hn|].
  intros w y v r c Hw E. destruct (Hf w y v r c Hw E) as [H1 H2]. auto.
Qed.

Lemma ngx_full_stable lim : accept_stable (ngx_full_mr lim).
Proof.
  intros x z v r c E. unfold ngx_full_mr in *.
  destruct (ngx_req lim x) as [m t vv fs b rest c0| |] eqn:S; try discriminate E.
  rewrite (NgxNgx.ngx_req_ext _ _ _ _ _ _ _ _ _ z S). injection E as <- <- <-. reflexivity.
Qed.

Definition never (_ _ : bytes) : bool := false.
Definition always (_ _ : bytes) : bool := true.

(** Every early-close policy is safe against the parser's own close. *)
Theorem ngx_close_trace_safe lim early s :
  Reach byte qwrite request qw_bytes qw_ok (ngx_close_mr lim early) s ->
  Inv byte qwrite request request qw_bytes qw_full (fun a y => exists b, a = b /\ R_ngx b y) qw_ok s.
Proof.
  apply (close_policy_safe byte request (ngx_full_mr lim) qw_bytes qw_full R_ngx qw_ok _ (fun rq => never (req_method rq) (req_target rq))).
  - intros x q r _ Hp. discriminate Hp.
  - apply ngx_full_tr.
  - apply ngx_full_stable.
Qed.

(** The condition is needed: a GET that does not close, nginx accepts
    it; the policy that never closes does not refine the one that always
    closes. *)
Theorem ngx_close_policy_matters :
  ~ RefinesClose byte request request eq (ngx_close_mr 1000 never) (ngx_close_mr 1000 always).
Proof.
  intros H. unfold ngx_close_mr in H. pose proof (proj2 (close_policy_refines _ _ _ _ _) H) as H0. clear H. rename H0 into H.
  destruct (ngx_full_mr 1000 (qw_bytes RelayClose.w_next)) as [q r c| |] eqn:E; [|vm_compute in E; discriminate E..].
  assert (Hc : c = false) by (vm_compute in E; injection E as _ _ <-; reflexivity). subst c.
  discriminate (H _ _ _ E eq_refl).
Qed.
