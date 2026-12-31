(** Standalone experiment. Addresses are byte addresses, not chain nodes.
    A root is a logical receive occurrence, independent of byte value.
    No statement here assumes or proves a particular nginx C execution. *)
From Stdlib Require Import List Arith Bool.
Import ListNotations.

Section Loans.
Context {Byte Root : Type}.
Definition Cell := (Byte * Root)%type.
Definition Heap := nat -> Cell.
Definition read (h : Heap) (q : list nat) := map h q.
Inductive Event :=
| Enqueue (a : list nat)
| Send (n : nat)
| Store (a : nat) (v : Cell).
Definition put (h : Heap) a v : Heap :=
  fun b => if Nat.eq_dec a b then v else h b.

(** Concrete queue contains addresses. Logical stream records enqueue snapshots.
    Send n denotes an actual accepted count, with firstn clipping at the end. *)
Record State := St { mem : Heap; pending : list nat;
                     logical : list Cell; sent : list Cell }.
Definition step s e :=
  let h := mem s in let q := pending s in
  match e with
  | Enqueue a => St h (q ++ a) (logical s ++ read h a) (sent s)
  | Send n => St h (skipn n q) (logical s) (sent s ++ read h (firstn n q))
  | Store a v => St (put h a v) q (logical s) (sent s)
  end.
Definition legal s e := match e with
  | Store a _ => ~ In a (pending s)
  | _ => True end.
Definition agrees s := logical s = sent s ++ read (mem s) (pending s).
Lemma stable h a v q : ~ In a q -> read (put h a v) q = read h q.
Proof.
  intro H. apply map_ext_in. intros b I. unfold put.
  destruct (Nat.eq_dec a b); congruence || subst; auto.
Qed.
Lemma preserve s e : agrees s -> legal s e -> agrees (step s e).
Proof.
  destruct s as [h q l w], e as [a|n|a v]; unfold agrees, legal; cbn; intros -> L.
  - unfold read. now rewrite map_app, app_assoc.
  - rewrite <- app_assoc. unfold read. now rewrite <- map_app, firstn_skipn.
  - now rewrite stable.
Qed.
Inductive trace : State -> list Event -> State -> Prop :=
| Done s : trace s [] s
| More s e es t : legal s e -> trace (step s e) es t -> trace s (e::es) t.
Theorem all_prefixes s es t : trace s es t -> agrees s -> agrees t.
Proof. induction 1; auto using preserve. Qed.
Theorem delivered h es t i x :
  trace (St h [] [] []) es t -> nth_error (sent t) i = Some x ->
  nth_error (logical t) i = Some x.
Proof.
  intros T E. rewrite (all_prefixes _ _ _ T eq_refl), nth_error_app1; auto.
  apply nth_error_Some. congruence.
Qed.

(** Independent unlabelled machine. No guards inspect the shadow state. *)
Definition erase s := (fun a => fst (mem s a), pending s, map fst (sent s)).
Definition plain (h : nat -> Byte) q w e :=
  match e with
  | Enqueue a => (h, q ++ a, w)
  | Send n => (h, skipn n q, w ++ map h (firstn n q))
  | Store a v => ((fun b => if Nat.eq_dec a b then fst v else h b), q, w)
  end.
Definition same (x y : (nat -> Byte) * list nat * list Byte) :=
  (forall a, fst (fst x) a = fst (fst y) a) /\ snd (fst x) = snd (fst y) /\ snd x = snd y.
Theorem erasure s e :
  same (erase (step s e)) (plain (fun a => fst (mem s a)) (pending s) (map fst (sent s)) e).
Proof.
  destruct s as [h q l w], e as [a|n|a v]; unfold same, erase, plain; cbn; repeat split.
  - unfold read. now rewrite map_app, map_map.
  - intro b. unfold put. destruct (Nat.eq_dec a b); reflexivity.
Qed.
End Loans.

Definition demo (r : nat) :=
  step (step (step (St (fun _ => (65,0)) [] [] []) (Enqueue [7]))
             (Store 7 (65,r))) (Send 1).
Example identical_wire_different_root :
  map fst (sent (demo 0)) = map fst (sent (demo 1)) /\
  logical (demo 0) = logical (demo 1) /\ sent (demo 0) <> sent (demo 1) /\
  ~ agrees (demo 1).
Proof. repeat split; discriminate. Qed.
Print Assumptions delivered.
Print Assumptions erasure.
Print Assumptions identical_wire_different_root.

(** The memory-only path. Abstract ngx_chain_update_chains on busy ++ out.
    Only matching-tag loans are protected. Reclamation stops at the first
    matching, nonempty view, retaining the entire suffix. *)
Module Busy.
Record View := V { ours : bool; pos : nat; stop : nat }.
Definition covers v a := ours v = true /\ pos v <= a < stop v.
Fixpoint retain (vs : list View) :=
  match vs with
  | [] => []
  | v :: tl => if ours v && negb (Nat.eqb (pos v) (stop v))
               then vs else retain tl
  end.
Lemma retained vs v a : In v vs -> covers v a -> In v (retain vs).
Proof.
  induction vs as [|x tl IH]; cbn; [tauto|].
  intros I C. destruct (ours x && negb (pos x =? stop x))%bool eqn:E; auto.
  destruct I as [->|I]; [|auto].
  destruct C as [T [L R]]. rewrite T in E. cbn in E.
  apply Bool.negb_false_iff in E. apply Nat.eqb_eq in E.
  rewrite <- E in R. exact (False_rect _ (Nat.lt_irrefl _ (Nat.le_lt_trans _ _ _ L R))).
Qed.

(** When retain is empty the writer may reset to start. Otherwise recv
    appends at old last. Pending addresses may have multiple aliases. *)
Theorem recv_legal {Byte Root} (s : @State Byte Root) vs last a val :
  (forall b, In b (pending s) -> exists v, In v vs /\ covers v b /\ stop v <= last) ->
  (retain vs = [] \/ last <= a) ->
  legal s (Store a val).
Proof.
  intros H W I. destruct (H a I) as [v [E [C L]]].
  destruct W as [W|W].
  - pose proof (retained _ _ _ E C) as R. rewrite W in R. exact R.
  - exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ (proj2 (proj2 C)) (Nat.le_trans _ _ _ L W))).
Qed.
Example foreign_tag : retain [V false 2 4] = [].
Proof. reflexivity. Qed.
End Busy.
Print Assumptions Busy.recv_legal.

Section Runs.
Context {Byte Root : Type}.
Definition PlainState := ((nat -> Byte) * list nat * list Byte)%type.
Definition plain_step (s : PlainState) (e : @Event Byte Root) :=
  plain (fst (fst s)) (snd (fst s)) (snd s) e.
Fixpoint run (s : @State Byte Root) es :=
  match es with [] => s | e :: tl => run (step s e) tl end.
Fixpoint plain_run (s : PlainState) es :=
  match es with [] => s | e :: tl => plain_run (plain_step s e) tl end.
Lemma same_refl (s : PlainState) : same s s.
Proof. repeat split. Qed.
Lemma same_trans (x y z : PlainState) : same x y -> same y z -> same x z.
Proof. unfold same. intros [H [Q W]] [H' [Q' W']]. split; [intro a; rewrite H, H'; reflexivity|]. split; congruence. Qed.
Lemma plain_respects (x y : PlainState) e : same x y -> same (plain_step x e) (plain_step y e).
Proof.
  destruct x as [[h q] w], y as [[h' q'] w']; intros [H [Q W]]. cbn in *. subst q' w'.
  destruct e as [as_|count|addr value]; unfold plain_step, same; cbn; repeat split; auto.
  - f_equal. apply map_ext. exact H.
  - intro b. destruct (Nat.eq_dec addr b); auto.
Qed.
Lemma plain_run_respects es (x y : PlainState) : same x y -> same (plain_run x es) (plain_run y es).
Proof. revert x y. induction es; cbn; auto using plain_respects. Qed.
(** Every event list is executable on both sides. Erasure does not restrict
    executions to those satisfying the separate ownership invariant. *)
Theorem run_erasure es s : same (erase (run s es)) (plain_run (erase s) es).
Proof.
  revert s. induction es as [|e es IH]; intro s; cbn; [apply same_refl|].
  eapply same_trans; [apply IH|]. apply plain_run_respects. apply erasure.
Qed.
Lemma trace_run s es t : trace s es t -> run s es = t.
Proof. induction 1; cbn; auto. Qed.
(** A caller may establish this per logical offset from independent request
    and upstream facts. The transport result then preserves that assignment. *)
Theorem roots_delivered (h : @Heap Byte Root) es t (allowed : nat -> Root -> Prop) :
  trace (St h [] [] []) es t ->
  (forall i v root, nth_error (logical t) i = Some (v,root) -> allowed i root) ->
  forall i v root, nth_error (sent t) i = Some (v,root) -> allowed i root.
Proof. intros T A i v root H. apply (A i v root). exact (delivered _ _ _ _ _ T H). Qed.
End Runs.
Print Assumptions run_erasure.
Print Assumptions roots_delivered.
