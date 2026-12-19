(** * ES109-ES110 witnesses (file ESResWitness)

    On the length-prefixed carrier of [CompTrace] ([lp_bytes], [lp_read]).

    ES109, the parts of [LogOK] (pool snapshots, not reachable states):
    - [w_sound]: everything but [LogSound] holds; [~ GlobalProvenance];
    - [w_unique]: everything but [LogUnique] holds; [~ GlobalAMO];
    - [w_complete]: everything but [LogComplete] holds; provenance and
      at-most-once still hold: completeness is used by neither.

    ES109, the SD carrier does not give provenance.  [w_sd_not_prov] is
    a reachable state of [ESPool] with the reader [blind], which splits
    messages exactly as [lp_read] does ([blind_msg]: [MsgFaithful]) but
    returns another request.  The one connection is
    [SDSpec.SmugglingFree], the stream is isolated, the assignment is
    injective, the log is exact, and still [~ GlobalProvenance]:
    boundaries are positions, provenance is content.

    ES110, resource runs ([ESRes.QReach], under the [lp] contract):
    - [cap1_generations]: one slot, two generations one after the other
      (open, assign, commit, close, reclaim, wipe, open again); the log
      names slot 0 generation 0 and slot 0 generation 1;
    - [two_slots]: two slots, interleaved, commits in the other order;
    - [w_stale]: a resource manager that reopens a reclaimed slot keeping
      its connection state ([SStale], not in [ESRes.QStep]) reaches a
      state without [ESRes.RProv]: the new generation commits the old
      generation's request.  The reader contract holds throughout.

    Model witnesses only; nothing is run against an implementation. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDH1 SDMsg SDSyntax SDSpec ESRetry ESPool ESRes.
Import ListNotations.

Local Abbreviation T := (list nat).
Local Abbreviation StT := (st nat T T).
Local Abbreviation PCn := (PC nat T T).
Local Abbreviation PSn := (PS nat T T T).
Local Abbreviation PST := (pst nat T T T).
Local Abbreviation i0 := (init nat T T).

Definition cst (f g : list T) : StT := St nat T T f [] false 0 g 0 false.

Local Abbreviation LB := (LocalBoundary nat T T T T (fun w => w) eq).
Local Abbreviation ISO := (Isolation nat T T T (fun w => w)).
Local Abbreviation ASG := (AssignIntegrity nat T T T).
Local Abbreviation GP := (GlobalProvenance nat T T T T (fun w => w) eq (fun w => w)).
Local Abbreviation AMO := (GlobalAMO nat T T T).
Local Abbreviation LSd := (LogSound nat T T T).
Local Abbreviation LCp := (LogComplete nat T T T).
Local Abbreviation LUq := (LogUnique nat T T T).

Ltac own_ok := unfold Owns; cbn; repeat (apply Forall2_cons || apply Forall2_nil);
  try (split; [lia|eexists; split; reflexivity]).

Ltac idx i := destruct i as [|[|[|i]]]; cbn in *; try discriminate.

(** ** ES109: the parts of [LogOK] *)
Definition z_sound : PST := PSn [[7]] 1 [PCn 0 true true false [0] (cst [[7]] []) []] [(0, 0, [8])].

Theorem w_sound : LB z_sound /\ ISO z_sound /\ ASG z_sound /\ LCp z_sound /\ LUq z_sound /\ ~ LSd z_sound /\ ~ GP z_sound.
Proof.
  split; [intros i c E; idx i; injection E as <-; exists 0; cbn; repeat constructor|].
  split; [intros i c E; idx i; injection E as <-; own_ok|].
  split; [cbn; repeat constructor; intros []|].
  split; [intros i c k q E Eq; idx i; injection E as <-; idx k|].
  split; [cbn; repeat constructor; intros []|]. split.
  - intros H. destruct (H 0 0 0 [8] eq_refl) as (c & Ec & Eq). cbn in Ec. injection Ec as <-. discriminate Eq.
  - intros G. destruct (G 0 0 0 [8] eq_refl) as (c & g & r & Ec & Eg & Er & Rq). cbn in Ec. injection Ec as <-.
    cbn in Eg. injection Eg as <-. cbn in Er. injection Er as <-. discriminate Rq.
Qed.

Definition z_unique : PST := PSn [[7]] 1 [PCn 0 true true false [0] (cst [[7]] [[7]]) []] [(0, 0, [7]); (0, 0, [7])].

Theorem w_unique : LB z_unique /\ ISO z_unique /\ ASG z_unique /\ LSd z_unique /\ LCp z_unique /\ ~ LUq z_unique /\
  GP z_unique /\ ~ AMO z_unique.
Proof.
  assert (Lb : LB z_unique) by (intros i c E; idx i; injection E as <-; exists 1; cbn; repeat constructor).
  assert (Is : ISO z_unique) by (intros i c E; idx i; injection E as <-; own_ok).
  assert (Sd : LSd z_unique) by (intros m i k q E; idx m; injection E as <- <- <-; eexists; split; reflexivity).
  split; [exact Lb|]. split; [exact Is|]. split; [cbn; repeat constructor; intros []|]. split; [exact Sd|].
  split; [intros i c k q E Eq; idx i; injection E as <-; idx k; injection Eq as <-; left; reflexivity|].
  split; [intros H; inversion H as [|? ? N1 _]; apply N1; left; reflexivity|].
  split; [exact (compose_provenance_sound nat T T T T (fun w => w) eq (fun w => w) z_unique Lb Is Sd)|].
  intros A. specialize (A 0 1 0 0 0 0 [7] [7] _ _ 0 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). discriminate A.
Qed.

Definition z_complete : PST := PSn [[7]] 1 [PCn 0 true true false [0] (cst [[7]] [[7]]) []] [].

Theorem w_complete : LB z_complete /\ ISO z_complete /\ ASG z_complete /\ LSd z_complete /\ LUq z_complete /\
  ~ LCp z_complete /\ GP z_complete /\ AMO z_complete.
Proof.
  split; [intros i c E; idx i; injection E as <-; exists 1; cbn; repeat constructor|].
  split; [intros i c E; idx i; injection E as <-; own_ok|].
  split; [cbn; repeat constructor; intros []|]. split; [intros m i k q E; destruct m; discriminate E|].
  split; [constructor|]. split; [intros H; exact (H 0 _ 0 [7] eq_refl eq_refl)|].
  split; [intros m i k q E; destruct m; discriminate E|intros m m' i i' k k' q q' c c' g E; destruct m; discriminate E].
Qed.

(** ** ES109: an SD-safe connection without provenance *)
Definition blind : mreader T nat := fun x =>
  match lp_read x with MAcc q r c => MAcc (map S q) r c | o => o end.
Definition lp_me (x : list nat) : nat := match x with n :: _ => S n | [] => 0 end.

Theorem blind_msg : MsgFaithful nat T T lp_bytes (fun _ => True) blind lp_me.
Proof. intros w y q r c _ _. reflexivity. Qed.

Local Abbreviation PRb := (PReach nat T T T lp_bytes (fun _ => True) blind (fun w => w) 1).
Definition sw (r : T) : StT := St nat T T [r] [] false 0 [] 0 false.
Definition sd (r : T) : StT := St nat T T [r] [] false 2 [] 0 false.
Definition sb : StT := St nat T T [[7]] [] false 2 [[8]] 2 false.

Theorem w_sd_not_prov : exists z, PRb z /\
  (forall i c, nth_error (p_conns _ _ _ _ z) i = Some c ->
     SmugglingFree (SDH1.ends nat T lp_bytes (s_fwd _ _ _ (c_s _ _ _ c)))
                   (recf nat T T (c_s _ _ _ c :: c_t _ _ _ c)) (recm nat T T lp_bytes lp_me (c_s _ _ _ c :: c_t _ _ _ c))) /\
  ISO z /\ ASG z /\ LogOK nat T T T z /\ ~ LB z /\ ~ GP z.
Proof.
  assert (H1 : PRb (PSn [] 0 [cfresh nat T T 0] [])).
  { eapply PRS; [apply PR0|]. apply (POpen nat T T T lp_bytes (fun _ => True) blind (fun w => w) 1 [] 0 [] [] 0); [lia|intros c []]. }
  assert (H2 : PRb (PSn [[7]] 0 [cfresh nat T T 0] [])) by (eapply PRS; [exact H1|apply (PFront _ _ _ _ _ _ _ _ _ [] 0 _ [] [7])]).
  assert (H3 : PRb (PSn [[7]] 1 [PCn 0 true true true [0] (sw [7]) [i0]] [])).
  { eapply PRS; [exact H2|]. apply (PAssign _ _ _ _ _ _ _ _ _ [[7]] 0 [cfresh nat T T 0] [] 0 (cfresh nat T T 0) [7] (sw [7]));
      try reflexivity. exact (SWrite _ _ _ lp_bytes (fun _ => True) blind i0 [7] Logic.I eq_refl). }
  assert (H4 : PRb (PSn [[7]] 1 [PCn 0 true true true [0] (sd [7]) [sw [7]; i0]] [])).
  { eapply PRS; [exact H3|]. apply (PBack _ _ _ _ _ _ _ _ _ [[7]] 1 [PCn 0 true true true [0] (sw [7]) [i0]] [] 0
      (PCn 0 true true true [0] (sw [7]) [i0]) (EDeliver _ 2) (sd [7])); try reflexivity; try exact Logic.I.
    exact (SDeliver _ _ _ lp_bytes (fun _ => True) blind (sw [7]) 2 (Nat.le_0_l _) (le_n _)). }
  assert (H5 : PRb (PSn [[7]] 1 [PCn 0 true true true [0] sb [sd [7]; sw [7]; i0]] [(0, 0, [8])])).
  { eapply PRS; [exact H4|]. apply (PCommit _ _ _ _ _ _ _ _ _ [[7]] 1 [PCn 0 true true true [0] (sd [7]) [sw [7]; i0]] [] 0
      (PCn 0 true true true [0] (sd [7]) [sw [7]; i0]) [8] sb); try reflexivity.
    exact (SReadAcc _ _ _ lp_bytes (fun _ => True) blind (sd [7]) [8] [] false eq_refl eq_refl). }
  destruct (es_pinv _ _ _ _ _ _ _ _ _ _ H5) as (_ & Is & _ & As & _ & Lg).
  exists (PSn [[7]] 1 [PCn 0 true true true [0] sb [sd [7]; sw [7]; i0]] [(0, 0, [8])]). split; [exact H5|].
  split; [|split; [exact Is|split; [exact As|split; [exact Lg|split]]]].
  - intros i c E. idx i. injection E as <-. cbn. intros j Lj. assert (j = 0) by (cbn in Lj; lia). subst j.
    apply (aligned_clean [2] [2] [2] 0 0); cbn; try lia. intros j1 Lj1. assert (j1 = 0) by (cbn in Lj1; lia). subst j1. cbn. lia.
  - intros Lb. destruct (Lb 0 _ eq_refl) as (k & Lk & F). cbn in Lk, F. destruct k as [|[|k]]; [inversion F|inversion F; subst; discriminate|lia].
  - intros G. destruct (G 0 0 0 [8] eq_refl) as (c & g & r & Ec & Eg & Er & Rq). cbn in Ec. injection Ec as <-.
    cbn in Eg. injection Eg as <-. cbn in Er. injection Er as <-. discriminate Rq.
Qed.

(** ** ES110: resource runs *)
Local Abbreviation QR1 := (QReach nat T T T lp_bytes (fun _ => True) lp_read (fun w => w) 1).
Local Abbreviation QR2 := (QReach nat T T T lp_bytes (fun _ => True) lp_read (fun w => w) 2).
Local Abbreviation LEn := (LE T).

Ltac qsolve := repeat first [reflexivity | exact Logic.I | eapply SWrite | eapply SDeliver | eapply SReadAcc | (cbn; lia)].
Tactic Notation "fw" hyp(H) uconstr(c) := eapply QRS in H; [|eapply c; solve [qsolve]]; cbn in H.

Theorem cap1_generations : exists r, QR1 r /\
  q_log _ _ _ _ r = [LEn 0 0 0 (Some 0) [5]; LEn 0 1 0 (Some 1) [6]] /\ map (s_gen _ _ _) (q_slots _ _ _ _ r) = [2].
Proof.
  pose proof (QR0 nat T T T lp_bytes (fun _ => True) lp_read (fun w => w) 1) as H.
  fw H (QOpen _ _ _ _ _ _ _ _ _ _ _ _ 0 0).
  fw H (QFront _ _ _ _ _ _ _ _ _ _ _ _ [5]).
  fw H (QAssign _ _ _ _ _ _ _ _ _ _ _ _ 0 1 _ [5]).
  fw H (QRelease _ _ _ _ _ _ _ _ _ _ _ _ 0 1).
  fw H (QBack _ _ _ _ _ _ _ _ _ _ _ _ 0 1 _ (EDeliver _ 2)).
  fw H (QCommit _ _ _ _ _ _ _ _ _ _ _ _ 0 1 _ [5]).
  fw H (QClose _ _ _ _ _ _ _ _ _ _ _ _ 0 1).
  fw H (QReclaim _ _ _ _ _ _ _ _ _ _ _ _ 0 1).
  fw H (QWipe _ _ _ _ _ _ _ _ _ _ _ _ 0 1).
  fw H (QOpen _ _ _ _ _ _ _ _ _ _ _ _ 0 1).
  fw H (QFront _ _ _ _ _ _ _ _ _ _ _ _ [6]).
  fw H (QAssign _ _ _ _ _ _ _ _ _ _ _ _ 0 2 _ [6]).
  fw H (QBack _ _ _ _ _ _ _ _ _ _ _ _ 0 2 _ (EDeliver _ 2)).
  fw H (QCommit _ _ _ _ _ _ _ _ _ _ _ _ 0 2 _ [6]).
  eexists. split; [exact H|]. split; reflexivity.
Qed.

Theorem two_slots : exists r, QR2 r /\
  q_log _ _ _ _ r = [LEn 1 0 0 (Some 1) [6]; LEn 0 0 0 (Some 0) [5]] /\ map (s_gen _ _ _) (q_slots _ _ _ _ r) = [1; 1].
Proof.
  pose proof (QR0 nat T T T lp_bytes (fun _ => True) lp_read (fun w => w) 2) as H.
  fw H (QOpen _ _ _ _ _ _ _ _ _ _ _ _ 0 0).
  fw H (QOpen _ _ _ _ _ _ _ _ _ _ _ _ 1 0).
  fw H (QFront _ _ _ _ _ _ _ _ _ _ _ _ [5]).
  fw H (QFront _ _ _ _ _ _ _ _ _ _ _ _ [6]).
  fw H (QAssign _ _ _ _ _ _ _ _ _ _ _ _ 0 1 _ [5]).
  fw H (QAssign _ _ _ _ _ _ _ _ _ _ _ _ 1 1 _ [6]).
  fw H (QBack _ _ _ _ _ _ _ _ _ _ _ _ 1 1 _ (EDeliver _ 2)).
  fw H (QCommit _ _ _ _ _ _ _ _ _ _ _ _ 1 1 _ [6]).
  fw H (QBack _ _ _ _ _ _ _ _ _ _ _ _ 0 1 _ (EDeliver _ 2)).
  fw H (QCommit _ _ _ _ _ _ _ _ _ _ _ _ 0 1 _ [5]).
  eexists. split; [exact H|]. split; reflexivity.
Qed.

(** Every reachable resource state of the [lp] instance is safe ([ESRes.res_safe]). *)
Theorem lp_res_safe n r : QReach nat T T T lp_bytes (fun _ => True) lp_read (fun w => w) n r ->
  RProv nat T T T T (fun w => w) eq (fun w => w) r /\ RAMO nat T T T r /\ RIds nat T T T r.
Proof. exact (res_safe nat T T T T lp_bytes (fun w => w) eq (fun _ => True) lp_read (fun w => w) n lp_faithful lp_stable r). Qed.

(** ** ES110: reusing a slot without discarding its state *)
Local Abbreviation RSt := (rst nat T T T).

Inductive SStep : RSt -> rev T T -> RSt -> Prop :=
| SOk r e r' : QStep nat T T T lp_bytes (fun _ => True) lp_read (fun w => w) r e r' -> SStep r e r'
| SStale rs n sl lg k g c : nth_error sl k = Some (SL nat T T g (Some c)) -> r_held _ _ _ c = false ->
    SStep (QS nat T T T rs n sl lg) (REOpen T T k)
          (QS nat T T T rs n (upd sl k (SL nat T T (S g) (Some (RC nat T T g true true false [] (r_s _ _ _ c))))) lg).

Inductive SReach : RSt -> Prop :=
| SR0 : SReach (rinit nat T T T 1)
| SRS r e r' : SReach r -> SStep r e r' -> SReach r'.

Tactic Notation "sw" hyp(H) uconstr(c) := eapply SRS in H; [|apply SOk; eapply c; solve [qsolve]]; cbn in H.

Theorem w_stale : exists r, SReach r /\ q_log _ _ _ _ r = [LEn 0 1 0 (Some 1) [7]] /\
  ~ RProv nat T T T T (fun w => w) eq (fun w => w) r.
Proof.
  pose proof SR0 as H.
  sw H (QOpen _ _ _ _ _ _ _ _ _ _ _ _ 0 0).
  sw H (QFront _ _ _ _ _ _ _ _ _ _ _ _ [7]).
  sw H (QAssign _ _ _ _ _ _ _ _ _ _ _ _ 0 1 _ [7]).
  sw H (QRelease _ _ _ _ _ _ _ _ _ _ _ _ 0 1).
  sw H (QClose _ _ _ _ _ _ _ _ _ _ _ _ 0 1).
  sw H (QReclaim _ _ _ _ _ _ _ _ _ _ _ _ 0 1).
  eapply SRS in H; [|eapply (SStale _ _ _ _ 0 1); reflexivity]. cbn in H.
  sw H (QFront _ _ _ _ _ _ _ _ _ _ _ _ [9]).
  sw H (QAssign _ _ _ _ _ _ _ _ _ _ _ _ 0 2 _ [9]).
  sw H (QBack _ _ _ _ _ _ _ _ _ _ _ _ 0 2 _ (EDeliver _ 2)).
  sw H (QCommit _ _ _ _ _ _ _ _ _ _ _ _ 0 2 _ [7]).
  eexists. split; [exact H|]. split; [reflexivity|].
  intros Pv. destruct (Pv 0 _ eq_refl) as (g & x & Eg & Lg & Ex & Rq). cbn in Eg. injection Eg as <-.
  cbn in Ex. injection Ex as <-. cbn in Rq. discriminate Rq.
Qed.
