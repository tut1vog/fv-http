(** A direct attempt. QUIC reset codes and transport notifications are
    attached to their carrier step, since XReset alone erases the code. *)
From Stdlib Require Import List Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFUri HFH2Control HFXH2Unit HFXH2Wire HFXH2Ex
 HFH3Transport HFH3Control HFH3ControlWire HFH3Shutdown HFH3CancelWire HFH3SignalPolicy
 HFXH3Free HYDirect3 HYRetry.
Import ListNotations String.StringSyntax.
Definition req2 i := pass_ Client magic_len (head_ i 4 (post_ ++ auth (B "a"))).
Definition control := [XSay AtServer 3 [x00] (UType 0) None;
  XSay AtServer 3 [x04;x00] (UFrame (FSettings [])) None].
Definition bye n := XSay AtServer 3 [x07;x01;o n] (UFrame (FGoaway n)) None.
Definition lower3 a e := match e with
 | Work Buffered => events (ready (stream a))
 | Issue (Reset _) => [XReset AtServer (stream a)]
 | Issue (Stop _) => [XStop AtServer (stream a)]
 | Issue (Shutdown n) => control ++ [bye n]
 | Receive (Shutdown n) => [XArrive AtServer 3 6;
     XRead AtClient 3 [x00] (UType 0);XRead AtClient 3 [x04;x00] (UFrame (FSettings []));
     XRead AtClient 3 [x07;x01;o n] (UFrame (FGoaway n))]
 | _ => [] end.
Definition lower2 a e := match e with
 | Work Buffered => req2 (stream a)
 | Issue (Reset n) => out_ Server 0 (reset_ (stream a) n)
 | Issue (Shutdown n) => out_ Server 0 (bye_ n)
 | Receive _ => [Take_ Client]
 | _ => [] end.
Definition physical a t := match protocol a with
 | H2 => let l := flat_map (lower2 a) t in goes l = true /\ WRun lim top (told l) (ends_in l)
 | H3 => exists s, XRun (flat_map (lower3 a) t) s end.
Definition report a t :=
  legal a t /\ physical a t /\ (forall l p u, t = l ++ Work (Passed p) :: u -> In (Work Buffered) l) /\
  (forall l b u, t = l ++ Retry b :: u -> physical b [Work Buffered]).
Theorem prefix a t e u :
  flat_map (lower3 a) (t ++ e :: u) = flat_map (lower3 a) t ++ lower3 a e ++ flat_map (lower3 a) u /\
  flat_map (lower2 a) (t ++ e :: u) = flat_map (lower2 a) t ++ lower2 a e ++ flat_map (lower2 a) u.
Proof. now rewrite !flat_map_app. Qed.
Theorem safe_retry a t l b u :
  report a t -> t = l ++ Retry b :: u ->
  evidence a l /\ next a b /\ ~processed (progress t) /\ physical b [Work Buffered].
Proof.
  intros (L & _ & _ & A) E. destruct (retry_identity _ _ _ _ _ L E) as (N & _ & H).
  split; [exact (proj1 (proj2 (proj2 L) _ _ _ E))|]. split; [exact N|split; [exact H|exact (A _ _ _ E)]].
Qed.
Lemma fresh_run : physical fresh [Work Buffered].
Proof. eexists;apply xgo_ok;vm_compute;reflexivity. Qed.
Theorem rejected_both :
  report a2 (attempt_log (Reset 7)) /\ report a3 (attempt_log (Reset 267)).
Proof.
  destruct rejected as [A B]. split; split;try assumption.
  all: split.
  - split;[vm_compute;reflexivity|apply told_runs;vm_compute;reflexivity].
  - split;unfold attempt_log; positions;exact fresh_run.
  - eexists;apply xgo_ok;vm_compute;reflexivity.
  - split;unfold attempt_log;positions;exact fresh_run.
Qed.
Theorem single p : report a3 (cancel p) /\ ~evidence a3 (cancel p) /\
  (exists s, XRun (flat_map (lower3 a3) (cancel p)) s /\
    x_stop s AtClient 4 = true /\ x_reset s AtServer 4 = false).
Proof.
  destruct unresolved as (A & B & _ & _ & _ & _).
  assert (X : exists s, xgo ist0 (flat_map (lower3 a3) (cancel p)) = Some s)
    by (eexists;vm_compute;reflexivity).
  destruct X as [s S]. pose proof (xgo_ok _ _ S) as R. split.
  - split; [destruct p;assumption|]. split;[exists s;exact R|]. split;unfold cancel;positions;now left.
  - split.
    + intros (r & [H|[H|[H|[H|[]]]]] & G);try discriminate. injection H as <-. discriminate.
    + exists s. split;[exact R|]. vm_compute in S;injection S as <-. auto.
Qed.
Theorem in_transit3 :
  physical a3 in_flight /\ ~evidence a3 in_flight /\
  physical a3 (in_flight ++ [Receive (Shutdown 4)]) /\ evidence a3 (in_flight ++ [Receive (Shutdown 4)]).
Proof.
  destruct in_transit as (_ & N & Y & _).
  split; [eexists;apply xgo_ok;vm_compute;reflexivity|].
  split;[exact N|]. split; [eexists;apply xgo_ok;vm_compute;reflexivity|exact Y].
Qed.

Definition cancelled2 p := [Work Buffered;Work (Passed p);Issue (Reset 8);Receive (Reset 8)].
Theorem indistinguishable :
  report a2 (cancelled2 false) /\ report a2 (cancelled2 true) /\
  flat_map (lower2 a2) (cancelled2 false) = flat_map (lower2 a2) (cancelled2 true) /\
  ~processed (progress (cancelled2 false)) /\ processed (progress (cancelled2 true)) /\
  ~evidence a2 (cancelled2 true).
Proof.
  assert (R : forall p, report a2 (cancelled2 p)).
  { intros p. split.
    - unfold cancelled2. check_log;intuition discriminate.
    - split.
      + split; [vm_compute;reflexivity|apply told_runs;vm_compute;reflexivity].
      + split;unfold cancelled2;positions;now left. }
  split;[apply R|]. split;[apply R|]. split;[reflexivity|].
  split;[unfold processed;cbn;intuition discriminate|].
  split;[left;right;now left|].
  intros (r & [H|[H|[H|[H|[]]]]] & G);try discriminate. injection H as <-. discriminate.
Qed.

Definition busy := [Work Buffered; Work (Passed true); Work Acted; Issue (Reset 8);
  Receive (Reset 8)].
Theorem processed_reset :
  report a2 busy /\ processed (progress busy) /\
  ~legal a2 [Work Buffered;Work Acted;Issue (Reset 7)].
Proof.
  split.
  - split.
    + unfold legal,busy. split; [|split];positions;try (destruct l;discriminate E);cbn [honest excludes a2 protocol]; try solve [split;intros H;discriminate|right;right;right;now left].
    + split;[split;[vm_compute;reflexivity|apply told_runs;vm_compute;reflexivity]|].
      split;unfold busy;positions; first [now left|destruct l;discriminate E].
  - split;[right;right;right;now left|].
    intros [K _]. destruct (K [Work Buffered;Work Acted] (Reset 7) [] eq_refl) as [H _].
    apply (at_issue _ _ _ H eq_refl). right;right;now left.
Qed.
Definition go2 := [Work Buffered;Issue (Shutdown 1)].
Theorem notice2 :
  physical a2 go2 /\ ~evidence a2 go2 /\
  physical a2 (go2 ++ [Receive (Shutdown 1)]) /\
  evidence a2 (go2 ++ [Receive (Shutdown 1)]).
Proof.
  split;[split;[vm_compute;reflexivity|apply told_runs;vm_compute;reflexivity]|].
  split; [intros (r & [E|[E|[]]] & _);discriminate|].
  split;[split;[vm_compute;reflexivity|apply told_runs;vm_compute;reflexivity]|].
  exists (Shutdown 1). split; [right;right;now left|].
  unfold excludes,a2,HFH2Push.guarantees;cbn;lia.
Qed.
