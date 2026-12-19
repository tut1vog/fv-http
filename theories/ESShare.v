(** * ES111-ES120 (file ESShare): persistent connections shared by several clients

    ES-V-C.  In [ESPool] a request is a global index; who sent it is not
    modelled, and requests are assigned in their global order.  Here
    clients submit requests, a scheduler dispatches any pending request
    whose client has no earlier pending request (per-client FIFO, any
    interleaving between clients), onto any open idle connection: one
    persistent connection carries requests of several clients, one after
    the other.

    ES112 identities: a submission is an index [g] into [x_sub] holding
    (client, request); its client-local index is [cidx] (the client's
    earlier submissions); its dispatch position is its index in
    [x_disp], which is what a connection's [c_reqs] lists.  A commit
    [(i, k, q)] goes to dispatch position [p] (the [k]-th on connection
    [i]), to submission [g], to (client, local index).
    ES113 lifecycle of a persistent connection, as predicates on
    [ESPool.pconn]: alive ([c_held]), allocated ([c_busy]: the front end
    is writing), requests in flight (assigned, not yet committed),
    waiting (not allocated, something in flight).
    ES114 the model [XStep].  ES119 [share_fwdsim]: it is an
    [INVCore.FwdSimStar] of [ESPool.PStep] through the function [alpha]
    (a dispatch is a front step and an assignment); [share_pool]:
    every reachable state maps to a reachable pool state, so all of
    ES-V-A holds on it.  [share_inv]: the share invariant [SInv] is
    proved with [INVCore.rel_invariant] relative to [PInv] transferred
    from the pool.
    ES115 [share_ids]; ES116 [share_proj]; ES117 [share_prov],
    [share_amo], [share_client_unique]; ES118 [share_client_order]:
    two requests of one client on one connection commit in the client's
    order; [ESShareWitness.cross_conn_inversion]: on two connections
    they need not.

    No response, retry, abort or HTTP/2 multiplexing.  Model only. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDH1 SDMsg SDSpec ESRetry ESPool ESRes INVCore INVPool.
Import ListNotations.

Lemma nodup_snoc {T} (l : list T) a : NoDup l -> ~ In a l -> NoDup (l ++ [a]).
Proof.
  induction l as [|x l IH]; intros Nd Ni; cbn; [constructor; [intros []|constructor]|].
  inversion Nd as [|? ? Nx Nl]; subst. constructor; [|apply IH; [exact Nl|intros H; apply Ni; right; exact H]].
  intros H. apply in_app_or in H. destruct H as [H|[<-|[]]]; [exact (Nx H)|apply Ni; left; reflexivity].
Qed.

Lemma nth_map_snd_inv {X Y} (l : list (X * Y)) p y : nth_error (map snd l) p = Some y -> exists x, nth_error l p = Some (x, y).
Proof.
  intros E. rewrite nth_error_map in E. destruct (nth_error l p) as [[x y']|]; [injection E as <-; exists x; reflexivity|discriminate E].
Qed.

Lemma nth_map_fst {X Y} (l : list (X * Y)) p x y : nth_error l p = Some (x, y) -> nth_error (map fst l) p = Some x.
Proof. intros E. rewrite nth_error_map, E. reflexivity. Qed.

Section Share.
  Variables (A W Q Q' L : Type).
  Variables (wb : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop) (mr : mreader Q' A).
  Variable fwd : L -> W.
  Variable N : nat.

  Local Abbreviation St := (CompTrace.st A W Q').
  Local Abbreviation Stp := (CompTrace.Step A W Q' wb P mr).
  Local Abbreviation got s := (s_got A W Q' s).
  Local Abbreviation pconn := (pconn A W Q').
  Local Abbreviation pst := (pst A W Q' L).
  Local Abbreviation creqs := (c_reqs A W Q').
  Local Abbreviation PSt := (PStep A W Q' L wb P mr fwd N).
  Local Abbreviation PInit := (fun z : pst => z = pinit A W Q' L).

  (** ** ES112, ES114: the model *)
  Record xst := XS { x_sub : list (nat * L); x_disp : list (nat * L); x_conns : list pconn; x_log : list (nat * nat * Q') }.
  Definition xinit : xst := XS [] [] [] [].

  Inductive xev := XESubmit (cl : nat) (r : L) | XEOpen (k : nat) | XEDispatch (i g : nat) | XERelease (i : nat)
                 | XEBack (i : nat) (e : CompTrace.ev W) | XEClose (i : nat) | XEReclaim (i : nat).

  Inductive XStep : xst -> xev -> xst -> Prop :=
  | XSubmit sb ds cs lg cl r : XStep (XS sb ds cs lg) (XESubmit cl r) (XS (sb ++ [(cl, r)]) ds cs lg)
  | XOpen sb ds cs lg k : k < N -> Free A W Q' cs k -> XStep (XS sb ds cs lg) (XEOpen k) (XS sb ds (cs ++ [cfresh A W Q' k]) lg)
  | XDispatch sb ds cs lg i c g cl r s' : nth_error cs i = Some c -> c_open A W Q' c = true -> c_busy A W Q' c = false ->
      nth_error sb g = Some (cl, r) -> ~ In g (map fst ds) ->
      (forall g' r', g' < g -> nth_error sb g' = Some (cl, r') -> In g' (map fst ds)) ->
      Stp (c_s A W Q' c) (EWrite W (fwd r)) s' ->
      XStep (XS sb ds cs lg) (XEDispatch i g) (XS sb (ds ++ [(g, r)]) (upd cs i (cassign A W Q' c (length ds) s')) lg)
  | XRelease sb ds cs lg i c : nth_error cs i = Some c -> c_busy A W Q' c = true ->
      XStep (XS sb ds cs lg) (XERelease i) (XS sb ds (upd cs i (crelease A W Q' c)) lg)
  | XBack sb ds cs lg i c e s' : nth_error cs i = Some c -> bev W e -> Stp (c_s A W Q' c) e s' -> got s' = got (c_s A W Q' c) ->
      XStep (XS sb ds cs lg) (XEBack i e) (XS sb ds (upd cs i (cmove A W Q' c s')) lg)
  | XCommit sb ds cs lg i c q s' : nth_error cs i = Some c -> Stp (c_s A W Q' c) (ERead W) s' -> got s' = got (c_s A W Q' c) ++ [q] ->
      XStep (XS sb ds cs lg) (XEBack i (ERead W))
            (XS sb ds (upd cs i (cmove A W Q' c s')) (lg ++ [(i, length (got (c_s A W Q' c)), q)]))
  | XClose sb ds cs lg i c : nth_error cs i = Some c -> c_open A W Q' c = true -> c_busy A W Q' c = false ->
      XStep (XS sb ds cs lg) (XEClose i) (XS sb ds (upd cs i (cclose A W Q' c)) lg)
  | XReclaim sb ds cs lg i c : nth_error cs i = Some c -> c_open A W Q' c = false -> c_held A W Q' c = true ->
      XStep (XS sb ds cs lg) (XEReclaim i) (XS sb ds (upd cs i (creclaim A W Q' c)) lg).

  Local Abbreviation XInit := (fun x : xst => x = xinit).
  Local Abbreviation XReach := (Reach xst xev XInit XStep).

  (** Client-local index of submission [g]. *)
  Definition cidx (sb : list (nat * L)) (g : nat) : nat :=
    match nth_error sb g with
    | Some (cl, _) => length (filter (fun e => Nat.eqb (fst e) cl) (firstn g sb))
    | None => 0
    end.

  (** The commit [m] answers submission [g]. *)
  Definition Origin (x : xst) (m g : nat) : Prop :=
    exists i k q c p r, nth_error (x_log x) m = Some (i, k, q) /\ nth_error (x_conns x) i = Some c /\
      nth_error (creqs c) k = Some p /\ nth_error (x_disp x) p = Some (g, r).

  (** ** ES119: the pool view *)
  Definition alpha (x : xst) : pst := PS A W Q' L (map snd (x_disp x)) (length (x_disp x)) (x_conns x) (x_log x).

  Theorem share_fwdsim : FwdSimStar pst (pev W L) xst xev PInit PSt XInit XStep (fun x z => z = alpha x).
  Proof.
    split; [intros x ->; exists (pinit A W Q' L); split; reflexivity|].
    intros x z e x' _ -> St. exists (alpha x'). split; [|reflexivity].
    destruct St as [sb ds cs lg cl r|sb ds cs lg k Lk Fr|sb ds cs lg i c g cl r s' Ei Ho Hb Eg Ng Hc Sw|sb ds cs lg i c Ei Hb
                   |sb ds cs lg i c e s' Ei Be Sb Gb|sb ds cs lg i c q s' Ei Sr Gr|sb ds cs lg i c Ei Ho Hb|sb ds cs lg i c Ei Ho Hh];
      unfold alpha; cbn [x_sub x_disp x_conns x_log].
    - apply StarRefl.
    - eapply StarStep; [apply POpen; [exact Lk|exact Fr]|apply StarRefl].
    - rewrite map_app, length_app. cbn [map length snd]. rewrite Nat.add_1_r.
      eapply StarStep; [apply PFront|]. eapply StarStep; [|apply StarRefl].
      eapply PAssign; [exact Ei|exact Ho|exact Hb| |exact Sw].
      rewrite nth_error_app2 by (rewrite length_map; lia). rewrite length_map, Nat.sub_diag. reflexivity.
    - eapply StarStep; [eapply PRelease; [exact Ei|exact Hb]|apply StarRefl].
    - eapply StarStep; [eapply PBack; [exact Ei|exact Be|exact Sb|exact Gb]|apply StarRefl].
    - eapply StarStep; [eapply PCommit; [exact Ei|exact Sr|exact Gr]|apply StarRefl].
    - eapply StarStep; [eapply PClose; [exact Ei|exact Ho|exact Hb]|apply StarRefl].
    - eapply StarStep; [eapply PReclaim; [exact Ei|exact Ho|exact Hh]|apply StarRefl].
  Qed.

  Theorem share_pool x : XReach x -> PReach A W Q' L wb P mr fwd N (alpha x).
  Proof.
    intros H. destruct (sim_reach_star _ _ _ _ _ _ _ _ _ share_fwdsim x H) as (z & Hz & ->).
    exact (proj2 (preach_iff A W Q' L wb P mr fwd N _) Hz).
  Qed.

  Theorem share_pinv : Invariant xst xev XInit XStep (fun x => PInv A W Q' L wb P mr fwd N (alpha x)).
  Proof. intros x H. exact (es_pinv A W Q' L wb P mr fwd N _ (share_pool x H)). Qed.

  (** ** ES115, ES118: the share invariant *)
  Definition DispSub (x : xst) : Prop := forall p g r, nth_error (x_disp x) p = Some (g, r) -> exists cl, nth_error (x_sub x) g = Some (cl, r).
  Definition DispUnique (x : xst) : Prop := NoDup (map fst (x_disp x)).
  (** Per-client FIFO dispatch: an earlier submission of the same client is dispatched before. *)
  Definition DownClosed (x : xst) : Prop :=
    forall p g' r' g cl r1 r2, nth_error (x_disp x) p = Some (g', r') -> nth_error (x_sub x) g' = Some (cl, r1) ->
      nth_error (x_sub x) g = Some (cl, r2) -> g < g' -> In g (map fst (x_disp x)).
  Definition ClientFIFO (x : xst) : Prop :=
    forall p p' g g' r r' cl r1 r2, nth_error (x_disp x) p = Some (g, r) -> nth_error (x_disp x) p' = Some (g', r') ->
      nth_error (x_sub x) g = Some (cl, r1) -> nth_error (x_sub x) g' = Some (cl, r2) -> g < g' -> p < p'.
  (** A connection's requests are in dispatch order. *)
  Definition ConnSorted (x : xst) : Prop :=
    forall i c k k' p p', nth_error (x_conns x) i = Some c -> nth_error (creqs c) k = Some p -> nth_error (creqs c) k' = Some p' ->
      k < k' -> p < p'.

  Definition SInv (x : xst) : Prop := DispSub x /\ DispUnique x /\ DownClosed x /\ ClientFIFO x /\ ConnSorted x.

  Lemma sorted_upd cs i c y : nth_error cs i = Some c -> creqs y = creqs c ->
    (forall i c k k' p p', nth_error cs i = Some c -> nth_error (creqs c) k = Some p -> nth_error (creqs c) k' = Some p' -> k < k' -> p < p') ->
    forall j c' k k' p p', nth_error (upd cs i y) j = Some c' -> nth_error (creqs c') k = Some p -> nth_error (creqs c') k' = Some p' -> k < k' -> p < p'.
  Proof.
    intros Ei Er H j c' k k' p p' Ej. destruct (nth_upd_inv cs i y j c' (nth_some_lt _ _ _ Ei) Ej) as [(-> & ->)|(_ & Ej')].
    - rewrite Er. exact (H i c k k' p p' Ei).
    - exact (H j c' k k' p p' Ej').
  Qed.

  Lemma sub_old (sb : list (nat * L)) e g v : nth_error sb g = Some v -> nth_error (sb ++ [e]) g = Some v.
  Proof. apply nth_app_old'. Qed.

  Lemma sub_back (sb : list (nat * L)) e g v (Ds : exists v0, nth_error sb g = Some v0) : nth_error (sb ++ [e]) g = Some v -> nth_error sb g = Some v.
  Proof. intros E. destruct Ds as (v0 & E0). rewrite (sub_old sb e g v0 E0) in E. rewrite E0. exact E. Qed.

  Theorem share_inv : Invariant xst xev XInit XStep SInv.
  Proof.
    apply (rel_invariant _ _ _ _ _ _ share_pinv).
    - intros x ->. split; [intros p g r E; destruct p; discriminate E|]. split; [constructor|].
      split; [intros p g' r' g cl r1 r2 E; destruct p; discriminate E|].
      split; [intros p p' g g' r r' cl r1 r2 E; destruct p; discriminate E|intros i c k k' p p' E; destruct i; discriminate E].
    - intros x e x' (_ & Is & _) (Dsub & Duq & Dcl & Cf & Cs) St.
      unfold SInv, DispSub, DispUnique, DownClosed, ClientFIFO, ConnSorted in *.
      destruct St as [sb ds cs lg cl r|sb ds cs lg k0 Lk Fr|sb ds cs lg i c g cl r s' Ei Ho Hb Eg Ng Hc Sw|sb ds cs lg i c Ei Hb
                     |sb ds cs lg i c e s' Ei Be Sb Gb|sb ds cs lg i c q s' Ei Sr Gr|sb ds cs lg i c Ei Ho Hb|sb ds cs lg i c Ei Ho Hh];
        cbn [x_sub x_disp x_conns x_log alpha p_reqs p_next p_conns] in *.
      + (* submit *)
        assert (Dsub' : forall p g r0, nth_error ds p = Some (g, r0) -> exists cl0, nth_error (sb ++ [(cl, r)]) g = Some (cl0, r0)).
        { intros p g r0 E. destruct (Dsub p g r0 E) as (cl0 & E0). exists cl0. exact (sub_old _ _ _ _ E0). }
        split; [exact Dsub'|]. split; [exact Duq|]. split; [|split; [|exact Cs]].
        * intros p g' r' g cl0 r1 r2 Ep E1 E2 Lt. cbn in E1, E2.
          destruct (Dsub p g' r' Ep) as (cl1 & E1').
          assert (E1o := sub_back sb _ g' _ (ex_intro _ _ E1') E1).
          assert (Lg : g < length sb) by (pose proof (nth_some_lt _ _ _ E1'); lia).
          destruct (nth_error sb g) as [v|] eqn:Eo; [|apply nth_error_None in Eo; lia].
          rewrite (sub_old sb _ g v Eo) in E2. injection E2 as ->. exact (Dcl p g' r' g cl0 r1 r2 Ep E1o Eo Lt).
        * intros p p' g g' r0 r' cl0 r1 r2 Ep Ep' E1 E2 Lt. cbn in E1, E2.
          destruct (Dsub p g r0 Ep) as (c1 & F1). destruct (Dsub p' g' r' Ep') as (c2 & F2).
          exact (Cf p p' g g' r0 r' cl0 r1 r2 Ep Ep' (sub_back sb _ g _ (ex_intro _ _ F1) E1) (sub_back sb _ g' _ (ex_intro _ _ F2) E2) Lt).
      + (* open *)
        split; [exact Dsub|]. split; [exact Duq|]. split; [exact Dcl|]. split; [exact Cf|].
        intros j c' k k' p p' Ej. destruct (nth_app_inv' cs _ j c' Ej) as [Ej'|(_ & ->)]; [exact (Cs j c' k k' p p' Ej')|].
        intros E; destruct k; discriminate E.
      + (* dispatch *)
        assert (Old : forall p v, nth_error (ds ++ [(g, r)]) p = Some v -> nth_error ds p = Some v \/ (p = length ds /\ v = (g, r)))
          by (intros p v E; exact (nth_app_inv' ds _ p v E)).
        assert (Inm : forall g0, In g0 (map fst ds) -> In g0 (map fst (ds ++ [(g, r)]))) by (intros g0 I; rewrite map_app; apply in_or_app; left; exact I).
        split; [|split; [|split; [|split]]].
        * intros p g0 r0 E. destruct (Old p _ E) as [E'|(_ & E')]; [exact (Dsub p g0 r0 E')|injection E' as <- <-; exists cl; exact Eg].
        * unfold DispUnique. cbn. rewrite map_app. exact (nodup_snoc _ _ Duq Ng).
        * intros p g' r' g0 cl0 r1 r2 Ep E1 E2 Lt. destruct (Old p _ Ep) as [Ep'|(_ & E')].
          -- exact (Inm _ (Dcl p g' r' g0 cl0 r1 r2 Ep' E1 E2 Lt)).
          -- injection E' as <- <-. rewrite Eg in E1. injection E1 as <- <-. exact (Inm _ (Hc g0 r2 Lt E2)).
        * intros p p' g0 g' r0 r' cl0 r1 r2 Ep Ep' E1 E2 Lt.
          destruct (Old p _ Ep) as [Ep1|(-> & E')], (Old p' _ Ep') as [Ep2|(-> & E'')].
          -- exact (Cf p p' g0 g' r0 r' cl0 r1 r2 Ep1 Ep2 E1 E2 Lt).
          -- exact (nth_some_lt _ _ _ Ep1).
          -- exfalso. injection E' as H1 H2. subst g0 r0. rewrite Eg in E1. injection E1 as H3 H4. subst cl0 r1.
             apply Ng. exact (Dcl p' g' r' g cl r2 r Ep2 E2 Eg Lt).
          -- injection E' as <- <-. injection E'' as <- <-. lia.
        * intros j c' k k' p p' Ej. assert (Li : i < length cs) by exact (nth_some_lt _ _ _ Ei).
          destruct (nth_upd_inv cs i _ j c' Li Ej) as [(-> & ->)|(_ & Ej')]; [|exact (Cs j c' k k' p p' Ej')].
          cbn. intros Ek Ek' Lt. destruct (nth_app_inv' _ _ k p Ek) as [Ek1|(-> & ->)], (nth_app_inv' _ _ k' p' Ek') as [Ek2|(-> & ->)].
          -- exact (Cs i c k k' p p' Ei Ek1 Ek2 Lt).
          -- exact (owns_lt A W Q' L fwd _ _ c p (Is i c Ei) (nth_error_In _ _ Ek1)).
          -- exfalso. pose proof (nth_some_lt _ _ _ Ek2). lia.
          -- lia.
      + repeat split; try assumption. exact (sorted_upd cs i c (crelease A W Q' c) Ei eq_refl Cs).
      + repeat split; try assumption. exact (sorted_upd cs i c (cmove A W Q' c s') Ei eq_refl Cs).
      + repeat split; try assumption. exact (sorted_upd cs i c (cmove A W Q' c s') Ei eq_refl Cs).
      + repeat split; try assumption. exact (sorted_upd cs i c (cclose A W Q' c) Ei eq_refl Cs).
      + repeat split; try assumption. exact (sorted_upd cs i c (creclaim A W Q' c) Ei eq_refl Cs).
  Qed.

  (** ** ES118: on the pool, commits of one connection are logged in local order *)
  Definition LogMono (z : pst) : Prop :=
    forall m m' i k k' q q', nth_error (p_log A W Q' L z) m = Some (i, k, q) -> nth_error (p_log A W Q' L z) m' = Some (i, k', q') ->
      m < m' -> k < k'.

  Theorem pool_logmono : Invariant pst (pev W L) PInit PSt LogMono.
  Proof.
    apply (rel_invariant _ _ _ _ _ _ (pinv_invariant A W Q' L wb P mr fwd N)).
    - intros z -> m m' i k k' q q' E. destruct m; discriminate E.
    - intros z e z' (_ & _ & _ & _ & _ & (G1 & _)) H St. unfold LogMono in *.
      destruct St as [rs n cs lg r0|rs n cs lg k0 Lk Fr|rs n cs lg i0 c r0 s' Ei Ho Hb Er Sw|rs n cs lg i0 c Ei Hb
                     |rs n cs lg i0 c e s' Ei Be Sb Gb|rs n cs lg i0 c q0 s' Ei Sr Gr|rs n cs lg i0 c Ei Ho Hb|rs n cs lg i0 c Ei Ho Hh];
        cbn [p_log p_conns] in *; try exact H.
      intros m m' i k k' q q' Em Em' Lt.
      destruct (nth_app_inv' lg _ m _ Em) as [Em1|(-> & E1)], (nth_app_inv' lg _ m' _ Em') as [Em2|(-> & E2)].
      + exact (H m m' i k k' q q' Em1 Em2 Lt).
      + injection E2 as <- -> <-. destruct (G1 m i k q Em1) as (c1 & E1 & Eq). cbn in E1. rewrite Ei in E1. injection E1 as <-.
        exact (nth_some_lt _ _ _ Eq).
      + exfalso. pose proof (nth_some_lt _ _ _ Em2). lia.
      + lia.
  Qed.

  (** ** ES115-ES117 *)
  Theorem share_ids x : XReach x ->
    NoDup (map fst (x_disp x)) /\
    (forall p g r, nth_error (x_disp x) p = Some (g, r) -> exists cl, nth_error (x_sub x) g = Some (cl, r)) /\
    (forall i i' c c' k k' p, nth_error (x_conns x) i = Some c -> nth_error (x_conns x) i' = Some c' ->
       nth_error (creqs c) k = Some p -> nth_error (creqs c') k' = Some p -> i = i' /\ k = k').
  Proof.
    intros H. destruct (share_inv x H) as (Ds & Du & _). split; [exact Du|]. split; [exact Ds|].
    exact (proj1 (es_ids A W Q' L wb P mr fwd N _ (share_pool x H))).
  Qed.

  Lemma cidx_lt sb g g' cl r r' : g < g' -> nth_error sb g = Some (cl, r) -> nth_error sb g' = Some (cl, r') -> cidx sb g < cidx sb g'.
  Proof.
    intros Lt Eg Eg'. unfold cidx. rewrite Eg, Eg'. destruct (firstn_lt_split sb g g' _ Lt Eg) as (u & ->).
    rewrite filter_app, length_app. cbn [filter fst]. rewrite Nat.eqb_refl. cbn [length]. lia.
  Qed.

  (** Client and client-local index identify a submission. *)
  Theorem cidx_inj sb g g' cl r r' : nth_error sb g = Some (cl, r) -> nth_error sb g' = Some (cl, r') -> cidx sb g = cidx sb g' -> g = g'.
  Proof.
    intros Eg Eg' Ec. destruct (Nat.lt_trichotomy g g') as [Lt|[->|Lt]]; [|reflexivity|].
    - pose proof (cidx_lt sb g g' cl r r' Lt Eg Eg'). lia.
    - pose proof (cidx_lt sb g' g cl r' r Lt Eg' Eg). lia.
  Qed.

  Theorem share_origin_fun x m g g' : Origin x m g -> Origin x m g' -> g = g'.
  Proof.
    intros (i & k & q & c & p & r & Em & Ec & Ep & Eg) (i' & k' & q' & c' & p' & r' & Em' & Ec' & Ep' & Eg').
    rewrite Em in Em'. injection Em' as <- <- <-. rewrite Ec in Ec'. injection Ec' as <-. rewrite Ep in Ep'. injection Ep' as <-.
    rewrite Eg in Eg'. injection Eg' as <- _. reflexivity.
  Qed.

  (** No submission answers two commits. *)
  Theorem share_amo x m m' g : XReach x -> Origin x m g -> Origin x m' g -> m = m'.
  Proof.
    intros H (i & k & q & c & p & r & Em & Ec & Ep & Eg) (i' & k' & q' & c' & p' & r' & Em' & Ec' & Ep' & Eg').
    destruct (share_inv x H) as (_ & Du & _). destruct (share_pinv x H) as (_ & _ & _ & As & _ & Lg).
    assert (p' = p) by exact (nth_error_in_nodup _ p' p g Du (nth_map_fst _ _ _ _ Eg') (nth_map_fst _ _ _ _ Eg)). subst p'.
    exact (compose_amo A W Q' L _ As Lg m m' i i' k k' q q' c c' p Em Em' Ec Ec' Ep Ep').
  Qed.

  Section Contract.
    Hypotheses (Hf : faithful_tr wb view R P mr) (Hs : accept_stable mr).

    (** Every commit has exactly one origin; it is a submission of some
        client, with a client-local index naming it, and the request read
        is related to that client's own request. *)
    Theorem share_prov x m i k q : XReach x -> nth_error (x_log x) m = Some (i, k, q) ->
      exists g cl r, Origin x m g /\ (forall g', Origin x m g' -> g' = g) /\ nth_error (x_sub x) g = Some (cl, r) /\
        (forall g' r', nth_error (x_sub x) g' = Some (cl, r') -> cidx (x_sub x) g' = cidx (x_sub x) g -> g' = g) /\
        R q (view (fwd r)).
    Proof.
      intros H Em. destruct (es_pool_safe A W Q Q' L wb view R P mr fwd N Hf Hs _ (share_pool x H)) as (_ & _ & _ & _ & _ & Gp & _).
      destruct (Gp m i k q Em) as (c & p & r & Ec & Ep & Er & Rq). cbn [alpha p_reqs] in Er.
      destruct (nth_map_snd_inv _ _ _ Er) as (g & Eg). destruct (share_inv x H) as (Ds & _).
      destruct (Ds p g r Eg) as (cl & Es). assert (O : Origin x m g) by (exists i, k, q, c, p, r; auto).
      exists g, cl, r. split; [exact O|]. split; [intros g' O'; exact (share_origin_fun x m g' g O' O)|].
      split; [exact Es|]. split; [intros g' r' Es' Ec'; exact (cidx_inj _ g' g cl r' r Es' Es Ec')|exact Rq].
    Qed.

    (** Commits of one connection never outnumber its assigned requests. *)
    Theorem share_committed_le x i c : XReach x -> nth_error (x_conns x) i = Some c ->
      length (got (c_s A W Q' c)) <= length (creqs c).
    Proof. intros H Ec. exact (got_le_reqs A W Q Q' L wb view R P mr fwd N Hf Hs _ i c (share_pool x H) Ec). Qed.
  End Contract.

  (** Clients of the origins of one commit agree. *)
  Theorem share_client_unique x m g g' cl cl' r r' : Origin x m g -> Origin x m g' ->
    nth_error (x_sub x) g = Some (cl, r) -> nth_error (x_sub x) g' = Some (cl', r') -> cl = cl'.
  Proof. intros O O' E E'. rewrite (share_origin_fun x m g g' O O') in E. rewrite E in E'. injection E' as <- _. reflexivity. Qed.

  (** ** ES116: projection *)
  Theorem share_proj x i c : XReach x -> nth_error (x_conns x) i = Some c -> SDMsg.Exec A W Q' wb P mr (c_s A W Q' c :: c_t A W Q' c).
  Proof. intros H Ec. exact (es_proj_exec A W Q' L wb P mr fwd N _ i c (share_pool x H) Ec). Qed.

  (** ** ES113: the lifecycle of a persistent connection *)
  Definition Alive (c : pconn) : Prop := c_held A W Q' c = true.
  Definition Allocated (c : pconn) : Prop := c_busy A W Q' c = true.
  Definition InFlight (c : pconn) (k : nat) : Prop := k < length (creqs c) /\ length (got (c_s A W Q' c)) <= k.
  Definition Waiting (c : pconn) : Prop := c_busy A W Q' c = false /\ length (got (c_s A W Q' c)) < length (creqs c).

  Theorem share_lifecycle x i c : XReach x -> nth_error (x_conns x) i = Some c ->
    (Allocated c -> c_open A W Q' c = true) /\ (c_open A W Q' c = true -> Alive c) /\
    forall k, k < length (creqs c) -> (exists m q, nth_error (x_log x) m = Some (i, k, q)) \/ InFlight c k.
  Proof.
    intros H Ec. destruct (share_pinv x H) as (_ & _ & _ & _ & (L1 & _) & (_ & G2 & _)).
    destruct (L1 i c Ec) as (B1 & B2 & _). split; [exact B1|]. split; [exact B2|].
    intros k Lk. destruct (nth_error (got (c_s A W Q' c)) k) as [q|] eqn:Eq.
    - left. destruct (In_nth_error _ _ (G2 i c k q Ec Eq)) as (m & Em). exists m, q. exact Em.
    - right. apply nth_error_None in Eq. split; [exact Lk|exact Eq].
  Qed.

  (** ** ES118: per-client order on one connection *)
  Theorem share_client_order x m m' i k k' q q' c p p' g g' r r' cl r1 r2 : XReach x ->
    nth_error (x_log x) m = Some (i, k, q) -> nth_error (x_log x) m' = Some (i, k', q') -> nth_error (x_conns x) i = Some c ->
    nth_error (creqs c) k = Some p -> nth_error (creqs c) k' = Some p' ->
    nth_error (x_disp x) p = Some (g, r) -> nth_error (x_disp x) p' = Some (g', r') ->
    nth_error (x_sub x) g = Some (cl, r1) -> nth_error (x_sub x) g' = Some (cl, r2) -> g < g' -> m < m'.
  Proof.
    intros H Em Em' Ec Ep Ep' Eg Eg' Es Es' Lt. destruct (share_inv x H) as (_ & _ & _ & Cf & Cs).
    pose proof (Cf p p' g g' r r' cl r1 r2 Eg Eg' Es Es' Lt) as Lp.
    assert (Lk : k < k').
    { destruct (Nat.lt_trichotomy k k') as [|[->|Gt]]; [assumption| |].
      - rewrite Ep in Ep'. injection Ep' as ->. lia.
      - pose proof (Cs i c k' k p' p Ec Ep' Ep Gt). lia. }
    pose proof (pool_logmono _ (proj1 (preach_iff A W Q' L wb P mr fwd N _) (share_pool x H))) as Mo.
    destruct (Nat.lt_trichotomy m m') as [|[->|Gt]]; [assumption| |].
    - rewrite Em in Em'. injection Em' as ->. lia.
    - pose proof (Mo m' m i k' k q' q Em' Em Gt). lia.
  Qed.

  (** ** ES119: one client is the pool's global order *)
  Definition SingleOK (cl0 : nat) (x : xst) : Prop :=
    (forall e, In e (x_sub x) -> fst e = cl0) -> map fst (x_disp x) = seq 0 (length (x_disp x)).

  Theorem share_single cl0 : Invariant xst xev XInit XStep (SingleOK cl0).
  Proof.
    apply ind_invariant. split; [intros x -> _; reflexivity|].
    intros x e x' H St. unfold SingleOK in *.
    destruct St as [sb ds cs lg cl r|sb ds cs lg k Lk Fr|sb ds cs lg i c g cl r s' Ei Ho Hb Eg Ng Hc Sw|sb ds cs lg i c Ei Hb
                   |sb ds cs lg i c e s' Ei Be Sb Gb|sb ds cs lg i c q s' Ei Sr Gr|sb ds cs lg i c Ei Ho Hb|sb ds cs lg i c Ei Ho Hh];
      cbn [x_sub x_disp] in *; intros Hs; try exact (H Hs).
    - apply H. intros e0 I. apply Hs. apply in_or_app. left. exact I.
    - pose proof (H Hs) as Eq. assert (Hcl : cl = cl0) by exact (Hs _ (nth_error_In _ _ Eg)). subst cl.
      assert (Ge : length ds <= g) by (destruct (Nat.le_gt_cases (length ds) g) as [|Lt]; [assumption|exfalso; apply Ng; rewrite Eq; apply in_seq; lia]).
      assert (Le : g <= length ds).
      { destruct (Nat.le_gt_cases g (length ds)) as [|Lt]; [assumption|exfalso].
        assert (Lg : length ds < length sb) by (pose proof (nth_some_lt _ _ _ Eg); lia).
        destruct (nth_error sb (length ds)) as [[cl1 r1]|] eqn:E1; [|apply nth_error_None in E1; lia].
        assert (Hc1 : cl1 = cl0) by exact (Hs _ (nth_error_In _ _ E1)). subst cl1.
        pose proof (Hc (length ds) r1 Lt E1) as I. rewrite Eq in I. apply in_seq in I. lia. }
      assert (g = length ds) by lia. subst g. rewrite map_app, Eq, length_app. cbn. rewrite Nat.add_1_r, seq_S. reflexivity.
  Qed.
End Share.
