(** * ES99-ES100 witnesses (file ESPoolWitness)

    On the length-prefixed carrier of [CompTrace] (a request is a list
    of numbers, written as its length and its symbols, read back by
    [lp_read]; the reader's request must equal the written one):

    - [w_assign]: every connection has the boundary property, the
      streams are isolated, the commit log is exact, but one request is
      assigned to two connections; it is committed twice
      ([~ GlobalAMO]).  Per-connection boundary integrity does not give
      pool safety;
    - [w_isolation]: a connection's stream carries bytes of a request
      not assigned to it (as after a slot is reused with stale bytes);
      its boundary property holds, the commit has no correct global
      source ([~ GlobalProvenance]);
    - [w_local]: the streams are isolated and the assignment is
      injective, but one connection's back end takes a request that is
      not the one written ([~ LocalBoundary], [~ GlobalProvenance]);
    - [w_lifecycle]: two held connections share a slot
      ([~ LifecycleIntegrity]); provenance and at-most-once still hold:
      lifecycle integrity is not what they rest on;
    - [two_conns] (ES100): a reachable run with two connections on two
      slots, interleaved, whose commits come back in the other order
      from the requests.

    The four snapshots are not reachable in [ESPool]: there every
    premise is a theorem ([ESPool.es_pool_safe]).  Model witnesses only;
    nothing is run against an implementation. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDMsg ESRetry ESPool.
Import ListNotations.

Local Abbreviation T := (list nat).
Local Abbreviation StT := (st nat T T).
Local Abbreviation PCn := (PC nat T T).
Local Abbreviation PSn := (PS nat T T T).
Local Abbreviation PST := (pst nat T T T).
Local Abbreviation PRn := (PReach nat T T T lp_bytes (fun _ => True) lp_read (fun w => w) 2).

Definition cst (f g : list T) : StT := St nat T T f [] false 0 g 0 false.

Local Abbreviation LB := (LocalBoundary nat T T T T (fun w => w) eq).
Local Abbreviation ISO := (Isolation nat T T T (fun w => w)).
Local Abbreviation ASG := (AssignIntegrity nat T T T).
Local Abbreviation LIFE := (LifecycleIntegrity nat T T T 2).
Local Abbreviation LOG := (LogOK nat T T T).
Local Abbreviation GP := (GlobalProvenance nat T T T T (fun w => w) eq (fun w => w)).
Local Abbreviation AMO := (GlobalAMO nat T T T).

Ltac idx i := destruct i as [|[|[|i]]]; cbn in *; try discriminate.

Ltac own_ok := unfold Owns; cbn; repeat (apply Forall2_cons || apply Forall2_nil);
  try (split; [lia|eexists; split; reflexivity]).

Ltac log_ok :=
  unfold LogOK; cbn [p_log p_conns]; split; [|split].
Ltac nodup_ok := repeat constructor; cbn; intuition discriminate.

(** ** Each premise of the composition is needed *)
Definition z_assign : PST :=
  PSn [[7]] 1 [PCn 0 true true false [0] (cst [[7]] [[7]]) []; PCn 1 true true false [0] (cst [[7]] [[7]]) []]
      [(0, 0, [7]); (1, 0, [7])].

Theorem w_assign : LB z_assign /\ ISO z_assign /\ LOG z_assign /\ LIFE z_assign /\ GP z_assign /\
  ~ ASG z_assign /\ ~ AMO z_assign.
Proof.
  assert (Lb : LB z_assign) by (intros i c E; idx i; injection E as <-; exists 1; cbn; repeat constructor).
  assert (Is : ISO z_assign) by (intros i c E; idx i; injection E as <-; own_ok).
  assert (Lg : LOG z_assign).
  { log_ok.
    - intros m i k q E. idx m; injection E as <- <- <-; eexists; split; reflexivity.
    - intros i c k q E Eq. idx i; injection E as <-; idx k; injection Eq as <-; auto.
    - nodup_ok. }
  split; [exact Lb|]. split; [exact Is|]. split; [exact Lg|]. split.
  - split.
    + intros i c E. idx i; injection E as <-; cbn; repeat split; intros; lia.
    + intros i j ci cj Nij Ei Ej _ _. idx i; idx j; try lia; injection Ei as <-; injection Ej as <-; cbn; lia.
  - split; [exact (compose_provenance _ _ _ _ _ _ _ _ z_assign Lb Is Lg)|]. split.
    + intros N. cbn in N. inversion N as [|? ? N1 _]. apply N1. left. reflexivity.
    + intros A. specialize (A 0 1 0 1 0 0 [7] [7] _ _ 0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). discriminate A.
Qed.

Definition z_iso : PST := PSn [[7]; [8]] 2 [PCn 0 true true false [0] (cst [[8]] [[8]]) []] [(0, 0, [8])].

Theorem w_isolation : LB z_iso /\ ASG z_iso /\ LOG z_iso /\ LIFE z_iso /\ ~ ISO z_iso /\ ~ GP z_iso.
Proof.
  split; [intros i c E; idx i; injection E as <-; exists 1; cbn; repeat constructor|].
  split; [cbn; repeat constructor; intros []|]. split.
  { log_ok.
    - intros m i k q E. idx m; injection E as <- <- <-; eexists; split; reflexivity.
    - intros i c k q E Eq. idx i; injection E as <-; idx k; injection Eq as <-; auto.
    - nodup_ok. }
  split; [split; [intros i c E; idx i; injection E as <-; cbn; repeat split; intros; lia|
                  intros i j ci cj Nij Ei Ej _ _; idx i; idx j; lia]|].
  split.
  - intros Hi. pose proof (Hi 0 _ eq_refl) as O. unfold Owns in O. cbn in O.
    inversion O as [|? ? ? ? (_ & r & Er & Ew) _]. cbn in Er. injection Er as Er. rewrite <- Er in Ew. discriminate Ew.
  - intros G. destruct (G 0 0 0 [8] eq_refl) as (c & g & r & Ec & Eg & Er & Rq). cbn in Ec. injection Ec as <-.
    cbn in Eg. injection Eg as <-. cbn in Er. injection Er as <-. discriminate Rq.
Qed.

Definition z_local : PST := PSn [[7]] 1 [PCn 0 true true false [0] (cst [[7]] [[8]]) []] [(0, 0, [8])].

Theorem w_local : ISO z_local /\ ASG z_local /\ LOG z_local /\ LIFE z_local /\ ~ LB z_local /\ ~ GP z_local.
Proof.
  split; [intros i c E; idx i; injection E as <-; own_ok|].
  split; [cbn; repeat constructor; intros []|]. split.
  { log_ok.
    - intros m i k q E. idx m; injection E as <- <- <-; eexists; split; reflexivity.
    - intros i c k q E Eq. idx i; injection E as <-; idx k; injection Eq as <-; auto.
    - nodup_ok. }
  split; [split; [intros i c E; idx i; injection E as <-; cbn; repeat split; intros; lia|
                  intros i j ci cj Nij Ei Ej _ _; idx i; idx j; lia]|].
  split.
  - intros Lb. destruct (Lb 0 _ eq_refl) as (k & Lk & F). cbn in Lk, F. destruct k as [|[|k]]; [inversion F|inversion F; subst; discriminate|lia].
  - intros G. destruct (G 0 0 0 [8] eq_refl) as (c & g & r & Ec & Eg & Er & Rq). cbn in Ec. injection Ec as <-.
    cbn in Eg. injection Eg as <-. cbn in Er. injection Er as <-. discriminate Rq.
Qed.

Definition z_life : PST :=
  PSn [[7]; [8]] 2 [PCn 0 true true false [0] (cst [[7]] [[7]]) []; PCn 0 true true false [1] (cst [[8]] [[8]]) []]
      [(0, 0, [7]); (1, 0, [8])].

Theorem w_lifecycle : LB z_life /\ ISO z_life /\ ASG z_life /\ LOG z_life /\ ~ LIFE z_life /\ GP z_life /\ AMO z_life.
Proof.
  assert (Lb : LB z_life) by (intros i c E; idx i; injection E as <-; exists 1; cbn; repeat constructor).
  assert (Is : ISO z_life) by (intros i c E; idx i; injection E as <-; own_ok).
  assert (As : ASG z_life) by (cbn; nodup_ok).
  assert (Lg : LOG z_life).
  { log_ok.
    - intros m i k q E. idx m; injection E as <- <- <-; eexists; split; reflexivity.
    - intros i c k q E Eq. idx i; injection E as <-; idx k; injection Eq as <-; auto.
    - nodup_ok. }
  split; [exact Lb|]. split; [exact Is|]. split; [exact As|]. split; [exact Lg|]. split.
  - intros (_ & S2). exact (S2 0 1 _ _ ltac:(lia) eq_refl eq_refl eq_refl eq_refl eq_refl).
  - split; [exact (compose_provenance _ _ _ _ _ _ _ _ z_life Lb Is Lg)|exact (compose_amo _ _ _ _ z_life As Lg)].
Qed.

(** ** ES100: two interleaved connections *)
Local Abbreviation i0 := (init nat T T).
Definition sw (r : T) : StT := St nat T T [r] [] false 0 [] 0 false.
Definition sd (r : T) : StT := St nat T T [r] [] false 2 [] 0 false.
Definition sc (r : T) : StT := St nat T T [r] [] false 2 [r] 2 false.

Theorem two_conns : exists z, PRn z /\ p_reqs _ _ _ _ z = [[5]; [6]] /\ length (p_conns _ _ _ _ z) = 2 /\
  p_log _ _ _ _ z = [(1, 0, [6]); (0, 0, [5])] /\
  map (c_slot _ _ _) (p_conns _ _ _ _ z) = [0; 1] /\ map (c_reqs _ _ _) (p_conns _ _ _ _ z) = [[0]; [1]].
Proof.
  assert (R1 : PRn (PSn [] 0 [cfresh nat T T 0] [])).
  { eapply PRS; [apply PR0|]. apply (POpen nat T T T lp_bytes (fun _ => True) lp_read (fun w => w) 2 [] 0 [] [] 0); [lia|intros c []]. }
  assert (R2 : PRn (PSn [] 0 [cfresh nat T T 0; cfresh nat T T 1] [])).
  { eapply PRS; [exact R1|]. apply (POpen nat T T T lp_bytes (fun _ => True) lp_read (fun w => w) 2 [] 0 [cfresh nat T T 0] [] 1);
      [lia|intros c [<-|[]] _; cbn; lia]. }
  assert (R3 : PRn (PSn [[5]; [6]] 0 [cfresh nat T T 0; cfresh nat T T 1] [])).
  { eapply PRS; [eapply PRS; [exact R2|apply (PFront _ _ _ _ _ _ _ _ _ [] 0 _ [] [5])]|apply (PFront _ _ _ _ _ _ _ _ _ [[5]] 0 _ [] [6])]. }
  assert (R4 : PRn (PSn [[5]; [6]] 1 [PCn 0 true true true [0] (sw [5]) [i0]; cfresh nat T T 1] [])).
  { eapply PRS; [exact R3|]. apply (PAssign _ _ _ _ _ _ _ _ _ [[5]; [6]] 0 [cfresh nat T T 0; cfresh nat T T 1] [] 0 (cfresh nat T T 0) [5] (sw [5]));
      try reflexivity. exact (SWrite _ _ _ lp_bytes (fun _ => True) lp_read i0 [5] Logic.I eq_refl). }
  assert (R5 : PRn (PSn [[5]; [6]] 2 [PCn 0 true true true [0] (sw [5]) [i0]; PCn 1 true true true [1] (sw [6]) [i0]] [])).
  { eapply PRS; [exact R4|]. apply (PAssign _ _ _ _ _ _ _ _ _ [[5]; [6]] 1 [PCn 0 true true true [0] (sw [5]) [i0]; cfresh nat T T 1] [] 1
      (cfresh nat T T 1) [6] (sw [6])); try reflexivity. exact (SWrite _ _ _ lp_bytes (fun _ => True) lp_read i0 [6] Logic.I eq_refl). }
  assert (R6 : PRn (PSn [[5]; [6]] 2 [PCn 0 true true true [0] (sw [5]) [i0]; PCn 1 true true true [1] (sd [6]) [sw [6]; i0]] [])).
  { eapply PRS; [exact R5|]. apply (PBack _ _ _ _ _ _ _ _ _ [[5]; [6]] 2 [PCn 0 true true true [0] (sw [5]) [i0]; PCn 1 true true true [1] (sw [6]) [i0]] [] 1 (PCn 1 true true true [1] (sw [6]) [i0]) (EDeliver _ 2) (sd [6]));
      try reflexivity; try exact Logic.I. exact (SDeliver _ _ _ lp_bytes (fun _ => True) lp_read (sw [6]) 2 (Nat.le_0_l _) (le_n _)). }
  assert (R7 : PRn (PSn [[5]; [6]] 2 [PCn 0 true true true [0] (sw [5]) [i0]; PCn 1 true true true [1] (sc [6]) [sd [6]; sw [6]; i0]]
                    [(1, 0, [6])])).
  { eapply PRS; [exact R6|]. apply (PCommit _ _ _ _ _ _ _ _ _ [[5]; [6]] 2 [PCn 0 true true true [0] (sw [5]) [i0]; PCn 1 true true true [1] (sd [6]) [sw [6]; i0]] [] 1 (PCn 1 true true true [1] (sd [6]) [sw [6]; i0]) [6] (sc [6]));
      try reflexivity. exact (SReadAcc _ _ _ lp_bytes (fun _ => True) lp_read (sd [6]) [6] [] false eq_refl eq_refl). }
  assert (R8 : PRn (PSn [[5]; [6]] 2 [PCn 0 true true true [0] (sd [5]) [sw [5]; i0]; PCn 1 true true true [1] (sc [6]) [sd [6]; sw [6]; i0]]
                    [(1, 0, [6])])).
  { eapply PRS; [exact R7|]. apply (PBack _ _ _ _ _ _ _ _ _ [[5]; [6]] 2 [PCn 0 true true true [0] (sw [5]) [i0]; PCn 1 true true true [1] (sc [6]) [sd [6]; sw [6]; i0]] [(1, 0, [6])] 0 (PCn 0 true true true [0] (sw [5]) [i0]) (EDeliver _ 2) (sd [5]));
      try reflexivity; try exact Logic.I. exact (SDeliver _ _ _ lp_bytes (fun _ => True) lp_read (sw [5]) 2 (Nat.le_0_l _) (le_n _)). }
  eexists. split; [eapply PRS; [exact R8|]|].
  - apply (PCommit _ _ _ _ _ _ _ _ _ [[5]; [6]] 2 [PCn 0 true true true [0] (sd [5]) [sw [5]; i0]; PCn 1 true true true [1] (sc [6]) [sd [6]; sw [6]; i0]] [(1, 0, [6])] 0 (PCn 0 true true true [0] (sd [5]) [sw [5]; i0]) [5] (sc [5]));
      try reflexivity. exact (SReadAcc _ _ _ lp_bytes (fun _ => True) lp_read (sd [5]) [5] [] false eq_refl eq_refl).
  - cbn. repeat split.
Qed.
