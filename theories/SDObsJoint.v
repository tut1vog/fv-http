(** * SD92-SD93, SD98 (file SDObsJoint): one execution, one record; log contents; transfer

    SD92 (SD-R38).  [HReachT]/[J3T] (input positions, tags) and
    [SDObsPos.ReachP] (execution positions) are separate existentials
    over a reachable state: two records need not come from the same
    run.  Here the run itself is the object: [ReachH X h] says that [h]
    (oldest first) are the states before [X] of one run.  Every record
    is then a function of [h]: the execution positions [posof h X]
    ([reachh_reachp]), any per-entry ghost [ghost g h X], which is [g]
    of the state the entry's own step produced ([ghost_nth]), and
    [ReachH] constrains nothing ([reachh_iff]).  A record that a system
    keeps in its state and extends by [g] of the new state on each step
    is that function ([ghost_eq]).

    SD93.  [SDObsPos.reachp_pos] uses only that the log does not
    shrink: positions are as many as entries and distinct.  That says
    nothing about an entry's contents.  [mono_not_append]: with a log
    that keeps its length and rewrites an entry, positions exist and
    the entry the position names was another value when its step ran.
    [fixed_at]: if every step only appends, the entry a position names
    first appears at that step (absent in the state before, present
    after) and keeps its value from then on.

    SD98.  Two levels of a safety claim.  Observation-defined: the
    property is stated on the observation ([ObsDefined]: some
    observation of [e] satisfies [P]).  Observation-preserved: an
    independently stated execution property [Q] follows from it
    ([ObsPreserved]).  [transfer] composes; [defined_not_preserved]:
    without an adequacy premise the first does not give the second. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import SDObsPos.
Import ListNotations.

Section Hist.
  Variables (A : Type) (init : A) (step : A -> A -> Prop) (loglen : A -> nat).

  Inductive ReachH : A -> list A -> Prop :=
  | RH0 : ReachH init []
  | RHS (X X' : A) h : ReachH X h -> step X X' -> ReachH X' (h ++ [X]).

  Theorem reachh_iff X : Reach0 A init step X <-> exists h, ReachH X h.
  Proof.
    split.
    - induction 1 as [|X X' _ (h & H) St]; [exists []; constructor|]. eexists. eapply RHS; eassumption.
    - intros (h & H). induction H as [|X X' h _ IH St]; [constructor|]. eapply RS; eassumption.
  Qed.

  (** The state after step [j] (state [0] is [init]). *)
  Definition stateat (h : list A) (X : A) (j : nat) : A := nth j (h ++ [X]) init.

  Lemma stateat_snoc h X X' j : j <= length h -> stateat (h ++ [X]) X' j = stateat h X j.
  Proof.
    intros L. unfold stateat. rewrite <- app_assoc. cbn [app].
    destruct (Nat.eq_dec j (length h)) as [->|N].
    - rewrite !app_nth2, Nat.sub_diag by lia. reflexivity.
    - rewrite !app_nth1 by lia. reflexivity.
  Qed.

  Lemma stateat_last h X : stateat h X (length h) = X.
  Proof. unfold stateat. rewrite app_nth2, Nat.sub_diag by lia. reflexivity. Qed.

  Lemma stateat_new h X X' : stateat (h ++ [X]) X' (S (length h)) = X'.
  Proof. replace (S (length h)) with (length (h ++ [X])) by (rewrite length_app; cbn; lia). apply stateat_last. Qed.

  Fixpoint posl (n : nat) (l : list A) : list (nat * nat) :=
    match l with
    | Y :: r => match r with
                | Z :: _ => map (fun j => (S n, j)) (seq 0 (loglen Z - loglen Y)) ++ posl (S n) r
                | [] => []
                end
    | [] => []
    end.

  Definition posof (h : list A) (X : A) : list (nat * nat) := posl 0 (h ++ [X]).

  Lemma posl_cc n a b r :
    posl n (a :: b :: r) = map (fun j => (S n, j)) (seq 0 (loglen b - loglen a)) ++ posl (S n) (b :: r).
  Proof. reflexivity. Qed.

  Lemma posl_snoc n l Y Z :
    posl n (l ++ [Y; Z]) = posl n (l ++ [Y]) ++ map (fun j => (S (n + length l), j)) (seq 0 (loglen Z - loglen Y)).
  Proof.
    revert n. induction l as [|a l IH]; intros n.
    - cbn. rewrite Nat.add_0_r, app_nil_r. reflexivity.
    - destruct l as [|b l].
      + cbn. rewrite !app_nil_r. f_equal. apply map_ext. intros; f_equal; lia.
      + change ((a :: b :: l) ++ [Y; Z]) with (a :: b :: (l ++ [Y; Z])).
        change ((a :: b :: l) ++ [Y]) with (a :: b :: (l ++ [Y])).
        rewrite !posl_cc. change (b :: l ++ [Y; Z]) with ((b :: l) ++ [Y; Z]).
        change (b :: l ++ [Y]) with ((b :: l) ++ [Y]).
        rewrite (IH (S n)), app_assoc. f_equal. apply map_ext. intros; f_equal. cbn. lia.
  Qed.

  Lemma posof_snoc h X X' :
    posof (h ++ [X]) X' = posof h X ++ map (fun j => (S (length h), j)) (seq 0 (loglen X' - loglen X)).
  Proof. unfold posof. rewrite <- app_assoc. cbn [app]. exact (posl_snoc 0 h X X'). Qed.

  Theorem reachh_reachp X h : ReachH X h -> ReachP A init step loglen X (length h) (posof h X).
  Proof.
    induction 1 as [|X X' h H IH St]; [constructor|].
    rewrite posof_snoc, length_app, Nat.add_1_r. eapply RPS; eassumption.
  Qed.

  Hypothesis L0 : loglen init = 0.
  Hypothesis Mono : forall X X', step X X' -> loglen X <= loglen X'.

  Lemma posof_props X h : ReachH X h ->
    length (posof h X) = loglen X /\ forall q, In q (posof h X) -> 1 <= fst q <= length h.
  Proof.
    intros H. destruct (reachp_pos A init step loglen L0 Mono X _ _ (reachh_reachp X h H)) as (L & _ & R). auto.
  Qed.

  (** ** SD92: a ghost as a function of the run *)
  Variable G : Type.
  Definition ghost (g : A -> G) (h : list A) (X : A) : list G := map (fun q => g (stateat h X (fst q))) (posof h X).

  Lemma map_const' {B C} (c : C) (l : list B) : map (fun _ => c) l = repeat c (length l).
  Proof. induction l as [|a l IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.

  Theorem ghost_snoc g X X' h : ReachH X h -> step X X' ->
    ghost g (h ++ [X]) X' = ghost g h X ++ repeat (g X') (loglen X' - loglen X).
  Proof.
    intros H St. unfold ghost. rewrite posof_snoc, map_app. f_equal.
    - apply map_ext_in. intros q Hq. destruct (posof_props X h H) as (_ & R). specialize (R q Hq).
      rewrite stateat_snoc by lia. reflexivity.
    - rewrite map_map. cbn. rewrite stateat_new, map_const', length_seq. reflexivity.
  Qed.

  Theorem ghost_nth g X h i q : nth_error (posof h X) i = Some q ->
    nth_error (ghost g h X) i = Some (g (stateat h X (fst q))).
  Proof. intros E. unfold ghost. rewrite nth_error_map, E. reflexivity. Qed.

  Theorem ghost_eq (kc : A -> list G) (g : A -> G) : kc init = [] ->
    (forall X X', step X X' -> kc X' = kc X ++ repeat (g X') (loglen X' - loglen X)) ->
    forall X h, ReachH X h -> kc X = ghost g h X.
  Proof.
    intros K0 Ks. induction 1 as [|X X' h H IH St]; [exact K0|].
    rewrite (ghost_snoc g X X' h H St), (Ks X X' St), IH. reflexivity.
  Qed.

  (** ** SD93: contents *)
  Variable Ent : Type.
  Variable lg : A -> list Ent.
  Hypothesis Lg0 : lg init = [].
  Hypothesis Append : forall X X', step X X' -> exists d, lg X' = lg X ++ d /\ length d = loglen X' - loglen X.

  Lemma lg_len X h : ReachH X h -> length (lg X) = loglen X.
  Proof.
    induction 1 as [|X X' h H IH St]; [rewrite Lg0, L0; reflexivity|].
    destruct (Append X X' St) as (d & -> & Ld). pose proof (Mono X X' St). rewrite length_app. lia.
  Qed.

  Theorem fixed_at X h : ReachH X h -> forall i q, nth_error (posof h X) i = Some q ->
    loglen (stateat h X (pred (fst q))) <= i /\ i = loglen (stateat h X (pred (fst q))) + snd q /\
    i < loglen (stateat h X (fst q)) /\
    nth_error (lg X) i = nth_error (lg (stateat h X (fst q))) i.
  Proof.
    induction 1 as [|X X' h H IH St]; [intros i q E; destruct i; discriminate E|].
    intros i q Eq. pose proof (posof_props X h H) as (Lp & R). pose proof (Mono X X' St) as M.
    destruct (Append X X' St) as (d & Ed & Ld).
    rewrite posof_snoc in Eq. destruct (Nat.lt_ge_cases i (length (posof h X))) as [Li|Li].
    - rewrite nth_error_app1 in Eq by exact Li. pose proof (R q (nth_error_In _ _ Eq)) as Rq.
      destruct (IH i q Eq) as (A1 & A2 & A3 & A4).
      rewrite !stateat_snoc by lia. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
      rewrite Ed, nth_error_app1 by (rewrite (lg_len X h H); lia). exact A4.
    - rewrite nth_error_app2 in Eq by exact Li. rewrite nth_error_map, Lp in Eq.
      destruct (nth_error (seq 0 (loglen X' - loglen X)) (i - loglen X)) as [o|] eqn:Eo; [|discriminate Eq].
      injection Eq as <-. cbn [fst snd pred]. apply nth_error_In in Eo as Io. apply in_seq in Io.
      rewrite nth_error_seq in Eo. destruct (Nat.ltb_spec (i - loglen X) (loglen X' - loglen X)); [|discriminate Eo].
      injection Eo as <-. rewrite stateat_new, stateat_snoc, stateat_last by lia. rewrite Lp in Li. repeat split; try reflexivity; lia.
  Qed.

  (** The value an entry has from its step on. *)
  Corollary fixed_from X h : ReachH X h -> forall i q, nth_error (posof h X) i = Some q ->
    forall j, fst q <= j <= length h -> nth_error (lg (stateat h X j)) i = nth_error (lg X) i.
  Proof.
    induction 1 as [|X X' h H IH St]; [intros i q E; destruct i; discriminate E|].
    intros i q Eq j Lj. pose proof (posof_props X h H) as (Lp & R). pose proof (posof_props X' (h ++ [X]) (RHS X X' h H St)) as (_ & R').
    destruct (Append X X' St) as (d & Ed & Ld). rewrite length_app in Lj. cbn in Lj.
    destruct (Nat.eq_dec j (S (length h))) as [->|Nj]; [rewrite stateat_new; reflexivity|].
    rewrite stateat_snoc by lia. rewrite posof_snoc in Eq.
    destruct (Nat.lt_ge_cases i (length (posof h X))) as [Li|Li].
    - rewrite nth_error_app1 in Eq by exact Li. rewrite (IH i q Eq j) by lia.
      rewrite Ed, nth_error_app1 by (rewrite (lg_len X h H); lia). reflexivity.
    - rewrite nth_error_app2 in Eq by exact Li. apply nth_error_In, in_map_iff in Eq as (o & <- & _). cbn in Lj. lia.
  Qed.
End Hist.

(** SD93: a log that only keeps its length says nothing about contents. *)
Inductive rw : list nat -> list nat -> Prop :=
| rw1 : rw [] [0]
| rw2 : rw [0] [1].

Theorem mono_not_append :
  (forall X X', rw X X' -> length X <= length X') /\
  exists h X i q, ReachH _ [] rw X h /\ nth_error (posof _ (@length nat) h X) i = Some q /\
    nth_error X i <> nth_error (stateat _ [] h X (fst q)) i.
Proof.
  split; [intros X X' []; cbn; lia|].
  exists [[]; [0]], [1], 0, (1, 0). split; [|split; [reflexivity|cbn; discriminate]].
  change [[]; [0]] with ([[]] ++ [[0]]). eapply RHS; [|constructor].
  change [[]] with ([] ++ [@nil nat]). eapply RHS; constructor.
Qed.

(** ** SD98 *)
Section Transfer.
  Variables (Ex Ob : Type) (obs : Ex -> Ob -> Prop) (P : Ob -> Prop) (Q : Ex -> Prop).

  Definition ObsDefined (e : Ex) : Prop := exists o, obs e o /\ P o.
  Definition ObsPreserved : Prop := forall e o, obs e o -> P o -> Q e.

  Theorem transfer : ObsPreserved -> forall e, ObsDefined e -> Q e.
  Proof. intros T e (o & O & Po). exact (T e o O Po). Qed.
End Transfer.

Theorem defined_not_preserved :
  ObsDefined bool unit (fun _ _ => True) (fun _ => True) false /\ ~ (false = true).
Proof. split; [exists tt; auto|discriminate]. Qed.
