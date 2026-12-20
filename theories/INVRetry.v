(** * INV28 (file INVRetry): the retry models inside the invariant framework

    INV-III.  [RStep] (ES-III-A) and [ZStep] (ES-III-C) are written as
    labelled transition systems of [INVCore]; their existing proofs are
    reused, not repeated.

    [rrun_reach], [reach_rrun]: [RRun] is [Reach] from [rinit].
    [rinv_ind]: [RInv] (attempt and commit provenance, commit uniqueness
    [AttemptAMO]) is an inductive invariant.
    [RAuthStep]: an [RStep] whose retry is allowed by [SafeRetry] on the
    state it leaves; [rauth_reach]: a state is reachable this way iff it
    has an [RRun] history that is [Authorized].  History authorization is
    thus a property of single steps.
    [safe_ind], [safe_logical_amo_inv]: [RInv /\ SafeInv] is inductive on
    [RAuthStep], and [LogicalAMO] follows ([safe_bridge]);
    [safe_logical_amo_run] gives back [es_safe_logical_amo].
    [zrun_reach], [zinv_ind] (under the connection contract), [ZAuthStep],
    [zauth_reach], [z_abs_reach]: the abstraction [abs] maps reachable
    authorized concrete states to reachable authorized abstract states;
    [z_safe_inv]: [ZLogicalAMO] is an invariant of [ZAuthStep], by
    [inv_map] and [zlogical_iff]. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import CompStream CompTrace ESRetry ESRetryConc INVCore INVEvent.
Import ListNotations.

Section R.
  Variables (Q Q' : Type).
  Definition rI (s : rs Q Q') : Prop := s = @rinit Q Q'.

  Lemma rrun_reach s h : RRun Q Q' s h -> Reach (rs Q Q') (rev Q Q') rI (RStep Q Q') s.
  Proof. induction 1 as [|s s' h e _ IH St]; [apply RInit; reflexivity|exact (RNext _ _ _ _ s e s' IH St)]. Qed.

  Lemma reach_rrun s : Reach (rs Q Q') (rev Q Q') rI (RStep Q Q') s -> exists h, RRun Q Q' s h.
  Proof.
    induction 1 as [s Is|s e s' _ (h & IH) St]; [rewrite Is; exists []; constructor|].
    exists (h ++ [(s, e)]). exact (RRS _ _ s s' h e IH St).
  Qed.

  Theorem rinv_ind : IndInv (rs Q Q') (rev Q Q') rI (RStep Q Q') (RInv Q Q').
  Proof. split; [intros s ->; apply rinv_init|intros s e s' I St; exact (rinv_step _ _ s e s' I St)]. Qed.

  Definition RAuthStep (s : rs Q Q') (e : rev Q Q') (s' : rs Q Q') : Prop :=
    RStep Q Q' s e s' /\ forall l, e = RRetry Q Q' l -> rp_allow SafeRetry (ra Q Q' s) l.

  Theorem rauth_reach s : Reach (rs Q Q') (rev Q Q') rI RAuthStep s <-> exists h, RRun Q Q' s h /\ Authorized Q Q' SafeRetry h.
  Proof.
    split.
    - induction 1 as [s Is|s e s' _ (h & Hr & Ha) (St & Al)].
      + rewrite Is. exists []. split; [constructor|intros s0 l []].
      + exists (h ++ [(s, e)]). split; [exact (RRS _ _ s s' h e Hr St)|].
        intros s0 l I. apply in_app_or in I as [I|[E|[]]]; [exact (Ha s0 l I)|].
        injection E as E1 E2. subst. exact (Al l eq_refl).
    - intros (h & Hr & Ha). induction Hr as [|s s' h e Hr IH St]; [apply RInit; reflexivity|].
      destruct (authorized_snoc _ _ _ _ _ _ Ha) as (A0 & Al). exact (RNext _ _ _ _ s e s' (IH A0) (conj St Al)).
  Qed.

  (** The step from the two state invariants to logical at-most-once. *)
  Lemma safe_bridge s : RInv Q Q' s -> SafeInv Q Q' s -> LogicalAMO Q Q' s.
  Proof.
    intros (_ & _ & CS & _ & AM) SI c c' i i' q q' x x' E E' Ex Ex' El.
    destruct (CS c i q E) as (y & Ey & Sy). destruct (CS c' i' q' E') as (y' & Ey' & Sy').
    rewrite Ex in Ey. injection Ey as <-. rewrite Ex' in Ey'. injection Ey' as <-.
    destruct (Nat.lt_trichotomy i i') as [Lt|[<-|Lt]].
    - pose proof (SI i i' x x' Lt Ex Ex' El) as D. unfold deadb in D. rewrite Sy in D. discriminate D.
    - exact (attempt_amo_eq _ _ s c c' i q q' AM E E').
    - pose proof (SI i' i x' x Lt Ex' Ex (eq_sym El)) as D. unfold deadb in D. rewrite Sy' in D. discriminate D.
  Qed.

  Theorem safe_ind : IndInv (rs Q Q') (rev Q Q') rI RAuthStep (fun s => RInv Q Q' s /\ SafeInv Q Q' s).
  Proof.
    split.
    - intros s ->. split; [apply rinv_init|intros i i' x x' _ E; destruct i; discriminate E].
    - intros s e s' (I & SI) (St & Al). split; [exact (rinv_step _ _ _ _ _ I St)|exact (safeinv_step _ _ _ _ _ SI Al St)].
  Qed.

  Theorem safe_logical_amo_inv : Invariant (rs Q Q') (rev Q Q') rI RAuthStep (LogicalAMO Q Q').
  Proof.
    intros s H. destruct (ind_invariant _ _ _ _ _ safe_ind s H) as (I & SI). exact (safe_bridge s I SI).
  Qed.

  Corollary safe_logical_amo_run s h : RRun Q Q' s h -> Authorized Q Q' SafeRetry h -> LogicalAMO Q Q' s.
  Proof. intros Hr Ha. apply safe_logical_amo_inv. apply rauth_reach. exists h. split; assumption. Qed.

  (** Retries are a commit-free hidden step: the commit log [rk] is the
      observation, and only [RBack] adds to it. *)
  Definition robs (e : rev Q Q') : option (nat * Q') := match e with RBack _ _ i q => Some (i, q) | _ => None end.

  Theorem rk_trace h s : HReach (rs Q Q') (rev Q Q') rI (RStep Q Q') h s -> rk Q Q' s = proj (nat * Q') robs (evs h).
  Proof.
    induction 1 as [s Is|h s e s' _ IH St]; [rewrite Is; reflexivity|].
    rewrite evs_app, proj_app, <- IH. destruct St; cbn; [..|reflexivity]; rewrite app_nil_r; reflexivity.
  Qed.
End R.

Section Z.
  Variables (A W Q Q' L : Type).
  Variables (wb : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop) (mr : mreader Q' A).
  Variable fwd : L -> W.
  Hypotheses (Hf : faithful_tr wb view R P mr) (Hs : accept_stable mr).

  Local Abbreviation ZS0 := (zs A W Q' L).
  Local Abbreviation ZE := (zev W L).
  Local Abbreviation Stp := (ZStep A W Q' L wb P mr fwd).
  Definition zI (z : ZS0) : Prop := z = zinit A W Q' L.

  Lemma zrun_reach z h : ZRun A W Q' L wb P mr fwd z h -> Reach ZS0 ZE zI Stp z.
  Proof. induction 1 as [|z z' h e _ IH St]; [apply RInit; reflexivity|exact (RNext _ _ _ _ z e z' IH St)]. Qed.

  Theorem zinv_ind : IndInv ZS0 ZE zI Stp (ZInv A W Q' L wb P mr fwd).
  Proof. split; [intros z ->; apply zinv_init|intros z e z' I St; exact (zinv_step _ _ _ _ _ _ _ _ _ _ _ Hf Hs z e z' I St)]. Qed.

  Definition ZAuthStep (z : ZS0) (e : ZE) (z' : ZS0) : Prop :=
    Stp z e z' /\ forall l, e = ZERetry W L l -> rp_allow SafeRetry (ra L Q' (abs A W Q' L wb z)) l.

  Theorem zauth_reach z : Reach ZS0 ZE zI ZAuthStep z <-> exists h, ZRun A W Q' L wb P mr fwd z h /\ ZAuth A W Q' L wb SafeRetry h.
  Proof.
    split.
    - induction 1 as [z Iz|z e z' _ (h & Hr & Ha) (St & Al)].
      + rewrite Iz. exists []. split; [constructor|intros z0 l []].
      + exists (h ++ [(z, e)]). split; [exact (ZRS _ _ _ _ _ _ _ _ z z' h e Hr St)|].
        intros z0 l I. apply in_app_or in I as [I|[E|[]]]; [exact (Ha z0 l I)|].
        injection E as E1 E2. subst. exact (Al l eq_refl).
    - intros (h & Hr & Ha). induction Hr as [|z z' h e Hr IH St]; [apply RInit; reflexivity|].
      assert (A0 : ZAuth A W Q' L wb SafeRetry h) by (intros z0 l I; apply Ha; apply in_or_app; left; exact I).
      apply (RNext _ _ _ _ z e z' (IH A0)). split; [exact St|].
      intros l ->. apply Ha. apply in_or_app. right. left. reflexivity.
  Qed.

  (** Reachable authorized concrete states map to reachable authorized abstract states. *)
  Theorem z_abs_reach z : Reach ZS0 ZE zI ZAuthStep z -> Reach (rs L Q') (rev L Q') (rI L Q') (RAuthStep L Q') (abs A W Q' L wb z).
  Proof.
    intros H. apply zauth_reach in H as (h & Hr & Ha). apply rauth_reach.
    exact (es_z_auth _ _ _ _ _ _ _ _ _ _ _ Hf Hs z h SafeRetry Hr Ha).
  Qed.

  Theorem z_safe_inv : Invariant ZS0 ZE zI ZAuthStep (ZLogicalAMO A W Q' L).
  Proof.
    intros z H. apply (zlogical_iff _ _ _ _ wb).
    exact (inv_map _ _ _ _ _ _ _ _ (abs A W Q' L wb) _ z_abs_reach (safe_logical_amo_inv L Q') z H).
  Qed.
End Z.
