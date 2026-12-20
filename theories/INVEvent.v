(** * INV22-INV27 (file INVEvent): event correspondence, obligations, and history transfer

    INV-III.  On top of [INVCore]; only [Stdlib] and [INVCore] are used.

    INV22 [Owned]: an event [y] corresponds to exactly one event of a list
    [xs]; [AllOwned]: every event of [ys] does; [AtMostOnce]: no [x]
    corresponds to two events of [ys].
    INV23 [Before]: order in a history; [Matched], [Pending]; partial
    matching [PartialMatch]; [prefix_vacuous]: the empty answer list
    matches any request list (a finite prefix need not answer anything).
    INV24 [Open], [Terminated]: an obligation is matched, terminated, or
    open; [obligation_cases].
    INV25 [matched_mono], [owned_mono], [partial_snoc]: correspondences
    already made survive extension when new events do not relate to old
    ones; [owned_unstable]: without that condition uniqueness is lost.
    INV26 [ObsFwdSim]: a forward simulation that maps each concrete step
    to a run of abstract steps with the same observations (hidden steps
    observe nothing); [obs_trace_sim]: every concrete history has an
    abstract history with the same observation trace.
    INV27 [trace_transfer]: a property of observation traces proved on the
    abstract system holds on the concrete one; [state_sim_not_trace]: a
    state simulation that does not preserve observations does not
    transfer it.  [inv_map]: an invariant transfers along a map of
    reachable states. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import INVCore.
Import ListNotations.

(** ** INV22-INV25: correspondence between two kinds of events *)
Section Corr.
  Variables (X Y : Type) (rel : X -> Y -> Prop).

  Definition Owned (xs : list X) (y : Y) : Prop := exists x, In x xs /\ rel x y /\ forall x', In x' xs -> rel x' y -> x' = x.
  Definition AllOwned (xs : list X) (ys : list Y) : Prop := Forall (Owned xs) ys.
  Definition AtMostOnce (ys : list Y) : Prop :=
    forall i j x y y', nth_error ys i = Some y -> nth_error ys j = Some y' -> rel x y -> rel x y' -> i = j.

  Definition Matched (ys : list Y) (x : X) : Prop := exists y, In y ys /\ rel x y.
  Definition Pending (xs : list X) (ys : list Y) (x : X) : Prop := In x xs /\ ~ Matched ys x.
  Definition PartialMatch (xs : list X) (ys : list Y) : Prop := AllOwned xs ys /\ AtMostOnce ys.

  Theorem prefix_vacuous xs : PartialMatch xs [].
  Proof. split; [constructor|intros i j x y y' E; destruct i; discriminate E]. Qed.

  (** Obligations with an explicit termination. *)
  Variables (T : Type) (ends : X -> T -> Prop).
  Definition Terminated (ts : list T) (x : X) : Prop := exists t, In t ts /\ ends x t.
  Definition Open (ys : list Y) (ts : list T) (x : X) : Prop := ~ Matched ys x /\ ~ Terminated ts x.

  Theorem obligation_cases ys ts x : (Matched ys x \/ ~ Matched ys x) -> (Terminated ts x \/ ~ Terminated ts x) ->
    Matched ys x \/ Terminated ts x \/ Open ys ts x.
  Proof. intros [M|M] [T0|T0]; auto. right. right. split; assumption. Qed.

  (** ** INV25: stability under extension *)
  Theorem matched_mono ys ys' x : Matched ys x -> Matched (ys ++ ys') x.
  Proof. intros (y & I & R). exists y. split; [apply in_or_app; left; exact I|exact R]. Qed.

  Theorem owned_mono xs xs' y : Owned xs y -> (forall x, In x xs' -> ~ rel x y) -> Owned (xs ++ xs') y.
  Proof.
    intros (x & I & R & U) N. exists x. split; [apply in_or_app; left; exact I|]. split; [exact R|].
    intros x' I' R'. apply in_app_or in I' as [I'|I']; [exact (U x' I' R')|exfalso; exact (N x' I' R')].
  Qed.

  Theorem partial_snoc xs ys y : PartialMatch xs ys -> Owned xs y ->
    (forall x y0, In y0 ys -> rel x y0 -> rel x y -> False) -> PartialMatch xs (ys ++ [y]).
  Proof.
    intros (Ao & Am) Oy N. split; [apply Forall_app; split; [exact Ao|constructor; [exact Oy|constructor]]|].
    intros i j x y1 y2 E1 E2 R1 R2.
    destruct (Nat.lt_ge_cases i (length ys)) as [Li|Li], (Nat.lt_ge_cases j (length ys)) as [Lj|Lj].
    - rewrite nth_error_app1 in E1, E2 by assumption. exact (Am i j x y1 y2 E1 E2 R1 R2).
    - rewrite nth_error_app1 in E1 by assumption. rewrite nth_error_app2 in E2 by assumption.
      destruct (j - length ys) as [|n]; [|destruct n; discriminate E2]. injection E2 as <-.
      exfalso. exact (N x y1 (nth_error_In _ _ E1) R1 R2).
    - rewrite nth_error_app1 in E2 by assumption. rewrite nth_error_app2 in E1 by assumption.
      destruct (i - length ys) as [|n]; [|destruct n; discriminate E1]. injection E1 as <-.
      exfalso. exact (N x y2 (nth_error_In _ _ E2) R2 R1).
    - rewrite nth_error_app2 in E1, E2 by assumption.
      assert (A1 : i - length ys < 1) by (change 1 with (length [y]); apply nth_error_Some; rewrite E1; discriminate).
      assert (A2 : j - length ys < 1) by (change 1 with (length [y]); apply nth_error_Some; rewrite E2; discriminate). lia.
  Qed.
End Corr.

Section Unstable.
  (** Every request relates to every answer: a later request takes over. *)
  Theorem owned_unstable : Owned nat nat (fun _ _ => True) [0] 0 /\ ~ Owned nat nat (fun _ _ => True) ([0] ++ [1]) 0.
  Proof.
    split; [exists 0; split; [left; reflexivity|split; [exact Logic.I|intros x' [<-|[]] _; reflexivity]]|].
    intros (x & _ & _ & U). pose proof (U 0 (or_introl eq_refl) Logic.I). pose proof (U 1 (or_intror (or_introl eq_refl)) Logic.I). lia.
  Qed.
End Unstable.

(** ** INV26-INV27: simulations that keep observations *)
Section ObsSim.
  Variables (SA EA SC EC O : Type).
  Variables (InitA : SA -> Prop) (StepA : SA -> EA -> SA -> Prop).
  Variables (InitC : SC -> Prop) (StepC : SC -> EC -> SC -> Prop).
  Variables (oA : EA -> option O) (oC : EC -> option O).
  Variable Rel : SC -> SA -> Prop.

  (** A run of abstract steps with its events. *)
  Inductive StarT : SA -> list EA -> SA -> Prop :=
  | STRefl a : StarT a [] a
  | STStep a e a' es a'' : StepA a e a' -> StarT a' es a'' -> StarT a (e :: es) a''.

  Definition proj {E} (o : E -> option O) (es : list E) : list O :=
    flat_map (fun e => match o e with Some v => [v] | None => [] end) es.
  Definition evs {S E} (h : list (tr S E)) : list E := map (fun t => match t with (_, e, _) => e end) h.

  Lemma proj_app {E} (o : E -> option O) l1 l2 : proj o (l1 ++ l2) = proj o l1 ++ proj o l2.
  Proof. unfold proj. rewrite flat_map_app. reflexivity. Qed.

  Lemma evs_app {S E} (h1 h2 : list (tr S E)) : evs (h1 ++ h2) = evs h1 ++ evs h2.
  Proof. unfold evs. rewrite map_app. reflexivity. Qed.

  (** Each concrete step is matched by abstract steps with the same
      observations; the abstract state may be assumed reachable. *)
  Definition ObsFwdSim : Prop :=
    (forall c, InitC c -> exists a, InitA a /\ Rel c a) /\
    (forall c a e c', Reach SA EA InitA StepA a -> Rel c a -> StepC c e c' ->
       exists es a', StarT a es a' /\ Rel c' a' /\ proj oA es = proj oC [e]).

  Lemma startr_hreach h a es a' : HReach SA EA InitA StepA h a -> StarT a es a' ->
    exists h2, HReach SA EA InitA StepA (h ++ h2) a' /\ evs h2 = es.
  Proof.
    intros H St. revert h H. induction St as [a|a e a1 es a'' S1 _ IH]; intros h H.
    - exists []. rewrite app_nil_r. split; [exact H|reflexivity].
    - destruct (IH (h ++ [(a, e, a1)]) (HNext _ _ _ _ h a e a1 H S1)) as (h2 & H2 & E2).
      exists ((a, e, a1) :: h2). rewrite <- app_assoc in H2. split; [exact H2|cbn; f_equal; exact E2].
  Qed.

  Theorem obs_trace_sim : ObsFwdSim -> forall h c, HReach SC EC InitC StepC h c ->
    exists h' a, HReach SA EA InitA StepA h' a /\ Rel c a /\ proj oA (evs h') = proj oC (evs h).
  Proof.
    intros (Hi & Hs) h c H. induction H as [c Ic|h c e c' Hc (h' & a & Ha & Ra & Ep) St].
    - destruct (Hi c Ic) as (a & Ia & Ra). exists [], a. split; [apply HInit; exact Ia|split; [exact Ra|reflexivity]].
    - destruct (Hs c a e c' (hreach_reach _ _ _ _ h' a Ha) Ra St) as (es & a' & Sa & Ra' & Eo).
      destruct (startr_hreach h' a es a' Ha Sa) as (h2 & H2 & E2).
      exists (h' ++ h2), a'. split; [exact H2|]. split; [exact Ra'|].
      rewrite evs_app, proj_app, E2, Eo, Ep, evs_app, proj_app. reflexivity.
  Qed.

  (** ** INV27 *)
  Theorem trace_transfer (Phi : list O -> Prop) : ObsFwdSim ->
    (forall h a, HReach SA EA InitA StepA h a -> Phi (proj oA (evs h))) ->
    forall h c, HReach SC EC InitC StepC h c -> Phi (proj oC (evs h)).
  Proof.
    intros Hs Pa h c H. destruct (obs_trace_sim Hs h c H) as (h' & a & Ha & _ & E). rewrite <- E. exact (Pa h' a Ha).
  Qed.

  (** The bridge may also read the related abstract state. *)
  Theorem trace_transfer_rel (PhiA : list O -> SA -> Prop) (PhiC : list O -> SC -> Prop) : ObsFwdSim ->
    (forall h a, HReach SA EA InitA StepA h a -> PhiA (proj oA (evs h)) a) ->
    (forall t c a, Rel c a -> PhiA t a -> PhiC t c) ->
    forall h c, HReach SC EC InitC StepC h c -> PhiC (proj oC (evs h)) c.
  Proof.
    intros Hs Pa Br h c H. destruct (obs_trace_sim Hs h c H) as (h' & a & Ha & Ra & E). rewrite <- E.
    exact (Br _ c a Ra (Pa h' a Ha)).
  Qed.

  (** An observation-keeping simulation is a state simulation. *)
  Theorem obsfwdsim_star : ObsFwdSim -> FwdSimStar SA EA SC EC InitA StepA InitC StepC Rel.
  Proof.
    intros (Hi & Hs). split; [exact Hi|]. intros c a e c' Ha Ra St. destruct (Hs c a e c' Ha Ra St) as (es & a' & Sa & Ra' & _).
    exists a'. split; [|exact Ra']. clear -Sa. induction Sa as [a|a e a1 es a'' S1 _ IH]; [apply StarRefl|exact (StarStep _ _ _ a e a1 a'' S1 IH)].
  Qed.
End ObsSim.

(** An invariant transfers along a map of reachable states. *)
Theorem inv_map (SA EA SC EC : Type) (InitA : SA -> Prop) (StepA : SA -> EA -> SA -> Prop)
  (InitC : SC -> Prop) (StepC : SC -> EC -> SC -> Prop) (f : SC -> SA) (I : SA -> Prop) :
  (forall c, Reach SC EC InitC StepC c -> Reach SA EA InitA StepA (f c)) -> Invariant SA EA InitA StepA I ->
  Invariant SC EC InitC StepC (fun c => I (f c)).
Proof. intros Hm Hi c H. exact (Hi _ (Hm c H)). Qed.

(** ** INV27: the observation condition is needed *)
Section Counter.
  (** Two counters from 0 to 2 with the same states; one labels its steps
      2 then 1, the other 1 then 2. *)
  Definition lab21 (n : nat) (l : nat) (m : nat) : Prop := m = S n /\ n < 2 /\ l = (if Nat.eqb n 0 then 2 else 1).
  Definition lab12 (n : nat) (l : nat) (m : nat) : Prop := m = S n /\ n < 2 /\ l = (if Nat.eqb n 0 then 1 else 2).
  Definition zero (n : nat) : Prop := n = 0.

  Lemma lab21_first h n : HReach nat nat zero lab21 h n -> hd_error (evs h) = None \/ hd_error (evs h) = Some 2.
  Proof.
    induction 1 as [n Z|h n l m H IH (_ & _ & El)]; [left; reflexivity|].
    destruct h as [|t h].
    - assert (Z : n = 0) by (inversion H as [n0 Z0|h0 s0 e0 s0' H0 S0 Eh]; [exact Z0|exfalso; eapply app_cons_not_nil; symmetry; exact Eh]).
      right. cbn. rewrite El, Z. reflexivity.
    - right. destruct IH as [IH|IH]; [cbn in IH; discriminate IH|]. cbn in IH |- *. exact IH.
  Qed.

  Theorem state_sim_not_trace :
    FwdSim nat nat nat nat zero lab21 zero lab12 (fun c a => a = c) /\
    (forall h a, HReach nat nat zero lab21 h a -> hd_error (proj nat (fun l : nat => Some l) (evs h)) <> Some 1) /\
    ~ (forall h c, HReach nat nat zero lab12 h c -> hd_error (proj nat (fun l : nat => Some l) (evs h)) <> Some 1).
  Proof.
    split; [split; [intros c Ic; exists c; split; [exact Ic|reflexivity]|]|split].
    - intros c a e c' _ -> (Ec & Lc & _). exists c'. split; [|reflexivity]. right.
      exists (if Nat.eqb c 0 then 2 else 1). split; [exact Ec|split; [exact Lc|reflexivity]].
    - intros h a H. destruct (lab21_first h a H) as [E|E]; destruct h as [|[[s0 l0] s1] h]; cbn in E |- *;
        [discriminate|discriminate|discriminate|injection E as ->; discriminate].
    - intros N. apply (N [(0, 1, 1)] 1); [|reflexivity].
      apply (HNext _ _ _ _ [] 0 1 1); [apply HInit; reflexivity|split; [reflexivity|split; [lia|reflexivity]]].
  Qed.
End Counter.
