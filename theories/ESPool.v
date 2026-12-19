(** * ES91-ES100 (file ESPool): a finite connection pool over single-connection executions

    ES-V-A.  Until now every connection was alone ([CompTrace]), or one
    fresh connection per attempt ([ESRetryConc]).  Here several
    connections exist at once, requests are assigned to them, a
    connection carries several requests in order (FIFO), and steps of
    different connections interleave.  Each connection is a [CompTrace]
    connection, unchanged.

    ES92 identities.
    - A logical connection is an index [i] into [p_conns]: it is never
      reused.  Its resource is a slot [c_slot] [< N]; a slot is reused
      after the connection holding it is reclaimed.  [gen] counts the
      earlier connections on the same slot: [(slot, gen)] identifies the
      logical connection ([gen_inj]); among held connections the slot
      alone does ([slot_determines]).
    - A global request is an index [g] into [p_reqs]; on connection [i]
      the [k]-th request is [nth k (c_reqs c)] (local index [k]).
    - A commit is an entry [(i, k, q)] of [p_log]: the back end of
      connection [i] took its [k]-th request, [q].

    ES93-ES94 the model [PStep]: the front end appends a request
    ([PFront]); a connection is opened on a free slot ([POpen]),
    assigned the next request, which is written on it ([PAssign]),
    released ([PRelease]), closed when idle ([PClose]), and its slot
    reclaimed once it is closed ([PReclaim]); the back end of any
    connection delivers, reads and closes ([PBack], [PCommit]), also
    after the front end has closed or reclaimed it.  No retry, no abort,
    no HTTP/2 multiplexing, no migration; no order between connections.

    ES95 [es_pinv]: identity uniqueness, assignment consistency and
    lifecycle legality on every reachable state, without any reader
    contract.  ES96 [es_proj_exec], [pstep_frame]: the projection on each
    connection is a [SDMsg.Exec], and a step changes only the connection
    it names.  ES97 [es_ids]: [(i, k) -> g] is injective and lands below
    [p_next].

    ES98 [es_pool_local]: under the reader contract, every connection of
    the pool has the single-connection boundary property (commit [k]
    comes from write [k], [CompTrace.trace_safe]); [es_pool_sd]: with
    message ends, every connection is [SDSpec.SmugglingFree].

    ES99 composition.  On any pool state:
    - [compose_provenance]: [LocalBoundary], [Isolation] and [LogOK]
      give [GlobalProvenance] (every commit has a global request, and the
      reader's request is related to it);
    - [compose_amo]: [AssignIntegrity] and [LogOK] give [GlobalAMO] (no
      global request is committed twice);
    - [LifecycleIntegrity] is needed for neither (witness in
      [ESPoolWitness]); it is what makes a slot name one live logical
      connection ([slot_determines]).
    [es_pool_safe]: every reachable state has [GlobalProvenance] and
    [GlobalAMO]; neither is assumed.  [ESPoolWitness] shows that each
    of the three premises is needed, and that per-connection boundary
    integrity alone does not give pool safety.

    ES100 [single_embed]: every single-connection execution without an
    abort is the one connection of a pool run; [ESPoolWitness.two_conns]
    is a run with two interleaved connections whose commits come back in
    the other order.

    Model only: no implementation is run. *)
From Stdlib Require Import List Bool Arith Lia Permutation.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDH1 SDMsg SDSpec ESRetry.
Import ListNotations.

(** ** List facts *)
Lemma nodup_app_disj {T} (l1 l2 : list T) a : NoDup (l1 ++ l2) -> In a l1 -> In a l2 -> False.
Proof.
  induction l1 as [|x l1 IH]; intros N I1 I2; [destruct I1|]. inversion N as [|? ? Nx N']; subst.
  destruct I1 as [<-|I1]; [apply Nx; apply in_or_app; right; exact I2|exact (IH N' I1 I2)].
Qed.

Lemma nth_error_in_nodup {T} (l : list T) i j x : NoDup l -> nth_error l i = Some x -> nth_error l j = Some x -> i = j.
Proof.
  intros N Ei Ej. apply (proj1 (NoDup_nth_error l) N); [exact (nth_some_lt _ _ _ Ei)|congruence].
Qed.

Lemma flat_map_nodup_inj {T U} (f : T -> list U) (l : list T) i i' a a' k k' g :
  NoDup (flat_map f l) -> nth_error l i = Some a -> nth_error l i' = Some a' ->
  nth_error (f a) k = Some g -> nth_error (f a') k' = Some g -> i = i' /\ k = k'.
Proof.
  revert i i'. induction l as [|x l IH]; intros i i' N Ei Ei' Ek Ek'; [destruct i; discriminate Ei|].
  cbn [flat_map] in N. pose proof (NoDup_app_remove_r _ _ N) as Nx. pose proof (NoDup_app_remove_l _ _ N) as Nl.
  destruct i as [|i], i' as [|i']; cbn in Ei, Ei'.
  - injection Ei as <-. injection Ei' as <-. split; [reflexivity|exact (nth_error_in_nodup _ _ _ _ Nx Ek Ek')].
  - injection Ei as <-. exfalso. apply (nodup_app_disj _ _ g N); [exact (nth_error_In _ _ Ek)|].
    apply in_flat_map. exists a'. split; [exact (nth_error_In _ _ Ei')|exact (nth_error_In _ _ Ek')].
  - injection Ei' as <-. exfalso. apply (nodup_app_disj _ _ g N); [exact (nth_error_In _ _ Ek')|].
    apply in_flat_map. exists a. split; [exact (nth_error_In _ _ Ei)|exact (nth_error_In _ _ Ek)].
  - destruct (IH i i' Nl Ei Ei' Ek Ek') as (-> & ->). split; reflexivity.
Qed.

Lemma nth_upd_inv {T} (l : list T) i x j y : i < length l -> nth_error (upd l i x) j = Some y ->
  (j = i /\ y = x) \/ (j <> i /\ nth_error l j = Some y).
Proof.
  intros L E. rewrite nth_upd in E by exact L. destruct (Nat.eqb_spec j i) as [->|N].
  - left. injection E as <-. split; reflexivity.
  - right. split; assumption.
Qed.

Lemma flat_map_upd {T U} (f : T -> list U) (l : list T) i x : i < length l ->
  flat_map f (upd l i x) = flat_map f (firstn i l) ++ f x ++ flat_map f (skipn (S i) l).
Proof. intros _. unfold upd. rewrite flat_map_app. reflexivity. Qed.

Lemma skipn_nth {T} (l : list T) i x : nth_error l i = Some x -> skipn i l = x :: skipn (S i) l.
Proof.
  revert i. induction l as [|y l IH]; intros i E; [destruct i; discriminate E|].
  destruct i as [|i]; cbn in E |- *; [injection E as <-; reflexivity|exact (IH i E)].
Qed.

Lemma flat_map_split {T U} (f : T -> list U) (l : list T) i x : nth_error l i = Some x ->
  flat_map f l = flat_map f (firstn i l) ++ f x ++ flat_map f (skipn (S i) l).
Proof.
  intros E. rewrite <- (firstn_skipn i l) at 1. rewrite flat_map_app, (skipn_nth l i x E). reflexivity.
Qed.

Section Pool.
  Variables (A W Q Q' L : Type).
  Variables (wb : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop) (mr : mreader Q' A).
  Variable fwd : L -> W.
  Variable N : nat.

  Local Abbreviation St := (CompTrace.st A W Q').
  Local Abbreviation Stp := (CompTrace.Step A W Q' wb P mr).
  Local Abbreviation Ex := (SDMsg.Exec A W Q' wb P mr).
  Local Abbreviation got s := (s_got A W Q' s).
  Local Abbreviation fwds s := (s_fwd A W Q' s).

  (** ** ES92-ES94: the model *)
  Record pconn := PC { c_slot : nat; c_open : bool; c_held : bool; c_busy : bool; c_reqs : list nat; c_s : St; c_t : list St }.
  Record pst := PS { p_reqs : list L; p_next : nat; p_conns : list pconn; p_log : list (nat * nat * Q') }.

  Definition pinit : pst := PS [] 0 [] [].
  Definition cfresh (k : nat) : pconn := PC k true true false [] (CompTrace.init A W Q') [].
  Definition cmove (c : pconn) (s' : St) : pconn := PC (c_slot c) (c_open c) (c_held c) (c_busy c) (c_reqs c) s' (c_s c :: c_t c).
  Definition cassign (c : pconn) (g : nat) (s' : St) : pconn := PC (c_slot c) true true true (c_reqs c ++ [g]) s' (c_s c :: c_t c).
  Definition crelease (c : pconn) : pconn := PC (c_slot c) (c_open c) (c_held c) false (c_reqs c) (c_s c) (c_t c).
  Definition cclose (c : pconn) : pconn := PC (c_slot c) false (c_held c) false (c_reqs c) (c_s c) (c_t c).
  Definition creclaim (c : pconn) : pconn := PC (c_slot c) false false false (c_reqs c) (c_s c) (c_t c).

  (** A slot is free when no held connection uses it. *)
  Definition Free (cs : list pconn) (k : nat) : Prop := forall c, In c cs -> c_held c = true -> c_slot c <> k.

  (** Back-end events other than a commit. *)
  Definition bev (e : CompTrace.ev W) : Prop := match e with EWrite _ _ | EAbort _ _ _ => False | _ => True end.

  Inductive pev := PEFront (r : L) | PEOpen (k : nat) | PEAssign (i : nat) | PERelease (i : nat)
                 | PEBack (i : nat) (e : CompTrace.ev W) | PEClose (i : nat) | PEReclaim (i : nat).

  Inductive PStep : pst -> pev -> pst -> Prop :=
  | PFront rs n cs lg r : PStep (PS rs n cs lg) (PEFront r) (PS (rs ++ [r]) n cs lg)
  | POpen rs n cs lg k : k < N -> Free cs k -> PStep (PS rs n cs lg) (PEOpen k) (PS rs n (cs ++ [cfresh k]) lg)
  | PAssign rs n cs lg i c r s' : nth_error cs i = Some c -> c_open c = true -> c_busy c = false ->
      nth_error rs n = Some r -> Stp (c_s c) (EWrite W (fwd r)) s' ->
      PStep (PS rs n cs lg) (PEAssign i) (PS rs (S n) (upd cs i (cassign c n s')) lg)
  | PRelease rs n cs lg i c : nth_error cs i = Some c -> c_busy c = true ->
      PStep (PS rs n cs lg) (PERelease i) (PS rs n (upd cs i (crelease c)) lg)
  | PBack rs n cs lg i c e s' : nth_error cs i = Some c -> bev e -> Stp (c_s c) e s' -> got s' = got (c_s c) ->
      PStep (PS rs n cs lg) (PEBack i e) (PS rs n (upd cs i (cmove c s')) lg)
  | PCommit rs n cs lg i c q s' : nth_error cs i = Some c -> Stp (c_s c) (ERead W) s' -> got s' = got (c_s c) ++ [q] ->
      PStep (PS rs n cs lg) (PEBack i (ERead W)) (PS rs n (upd cs i (cmove c s')) (lg ++ [(i, length (got (c_s c)), q)]))
  | PClose rs n cs lg i c : nth_error cs i = Some c -> c_open c = true -> c_busy c = false ->
      PStep (PS rs n cs lg) (PEClose i) (PS rs n (upd cs i (cclose c)) lg)
  | PReclaim rs n cs lg i c : nth_error cs i = Some c -> c_open c = false -> c_held c = true ->
      PStep (PS rs n cs lg) (PEReclaim i) (PS rs n (upd cs i (creclaim c)) lg).

  Inductive PReach : pst -> Prop :=
  | PR0 : PReach pinit
  | PRS z e z' : PReach z -> PStep z e z' -> PReach z'.

  (** ** ES95, ES99: properties of a pool state *)

  (** A connection's stream is exactly the writes of the requests
      assigned to it, in order (nothing else is on it). *)
  Definition Owns (rs : list L) (n : nat) (c : pconn) : Prop :=
    Forall2 (fun g w => g < n /\ exists r, nth_error rs g = Some r /\ w = fwd r) (c_reqs c) (fwds (c_s c)).

  Definition Isolation (z : pst) : Prop :=
    forall i c, nth_error (p_conns z) i = Some c -> Owns (p_reqs z) (p_next z) c.

  Definition LocalBoundary (z : pst) : Prop :=
    forall i c, nth_error (p_conns z) i = Some c -> prefix_by R (got (c_s c)) (map view (fwds (c_s c))).

  Definition AssignIntegrity (z : pst) : Prop := NoDup (flat_map c_reqs (p_conns z)).

  Definition LifecycleIntegrity (z : pst) : Prop :=
    (forall i c, nth_error (p_conns z) i = Some c ->
       (c_busy c = true -> c_open c = true) /\ (c_open c = true -> c_held c = true) /\ (c_held c = true -> c_slot c < N)) /\
    (forall i j ci cj, i <> j -> nth_error (p_conns z) i = Some ci -> nth_error (p_conns z) j = Some cj ->
       c_held ci = true -> c_held cj = true -> c_slot ci <> c_slot cj).

  (** The commit log records the back ends' commits, each once. *)
  Definition LogOK (z : pst) : Prop :=
    (forall m i k q, nth_error (p_log z) m = Some (i, k, q) ->
       exists c, nth_error (p_conns z) i = Some c /\ nth_error (got (c_s c)) k = Some q) /\
    (forall i c k q, nth_error (p_conns z) i = Some c -> nth_error (got (c_s c)) k = Some q -> In (i, k, q) (p_log z)) /\
    NoDup (map fst (p_log z)).

  Definition GlobalProvenance (z : pst) : Prop :=
    forall m i k q, nth_error (p_log z) m = Some (i, k, q) ->
      exists c g r, nth_error (p_conns z) i = Some c /\ nth_error (c_reqs c) k = Some g /\
        nth_error (p_reqs z) g = Some r /\ R q (view (fwd r)).

  Definition GlobalAMO (z : pst) : Prop :=
    forall m m' i i' k k' q q' c c' g, nth_error (p_log z) m = Some (i, k, q) -> nth_error (p_log z) m' = Some (i', k', q') ->
      nth_error (p_conns z) i = Some c -> nth_error (p_conns z) i' = Some c' ->
      nth_error (c_reqs c) k = Some g -> nth_error (c_reqs c') k' = Some g -> m = m'.

  (** ** ES99: composition on a state *)
  Lemma prefix_nth {X Y} (Rl : X -> Y -> Prop) l1 l2 k x : prefix_by Rl l1 l2 -> nth_error l1 k = Some x ->
    exists y, nth_error l2 k = Some y /\ Rl x y.
  Proof.
    intros (m & Lm & F) E. pose proof (Forall2_length' _ _ _ F) as LF.
    assert (Lk : k < length l1) by exact (nth_some_lt _ _ _ E).
    destruct (nth_error (firstn m l2) k) as [y|] eqn:Ey; [|apply nth_error_None in Ey; lia].
    exists y. split; [rewrite nth_error_firstn in Ey; destruct (Nat.ltb_spec k m); [exact Ey|discriminate Ey]|].
    clear -F E Ey. revert k E Ey. induction F as [|a b la lb Hab F IH]; intros k E Ey; [destruct k; discriminate E|].
    destruct k as [|k]; cbn in E, Ey; [injection E as <-; injection Ey as <-; exact Hab|exact (IH k E Ey)].
  Qed.

  Lemma forall2_nth {X Y} (Rl : X -> Y -> Prop) l1 l2 k y : Forall2 Rl l1 l2 -> nth_error l2 k = Some y ->
    exists x, nth_error l1 k = Some x /\ Rl x y.
  Proof.
    intros F. revert k. induction F as [|a b la lb Hab F IH]; intros k E; [destruct k; discriminate E|].
    destruct k as [|k]; cbn in E |- *; [injection E as <-; exists a; split; [reflexivity|exact Hab]|exact (IH k E)].
  Qed.

  Theorem compose_provenance z : LocalBoundary z -> Isolation z -> LogOK z -> GlobalProvenance z.
  Proof.
    intros Lb Is (L1 & _ & _) m i k q Em. destruct (L1 m i k q Em) as (c & Ec & Eq).
    destruct (prefix_nth _ _ _ _ _ (Lb i c Ec) Eq) as (v & Ev & Rv).
    rewrite nth_error_map in Ev. destruct (nth_error (fwds (c_s c)) k) as [w|] eqn:Ew; [|discriminate Ev].
    injection Ev as <-. destruct (forall2_nth _ _ _ _ _ (Is i c Ec) Ew) as (g & Eg & _ & r & Er & ->).
    exists c, g, r. auto.
  Qed.

  Theorem compose_amo z : AssignIntegrity z -> LogOK z -> GlobalAMO z.
  Proof.
    intros As (_ & _ & Nd) m m' i i' k k' q q' c c' g Em Em' Ec Ec' Eg Eg'.
    destruct (flat_map_nodup_inj c_reqs _ _ _ _ _ _ _ _ As Ec Ec' Eg Eg') as (Hi & Hk). subst i' k'.
    apply (nth_error_in_nodup _ _ _ (i, k) Nd); rewrite nth_error_map; [rewrite Em|rewrite Em']; reflexivity.
  Qed.
  (** ** ES95: the invariant *)
  Definition PInv (z : pst) : Prop :=
    p_next z <= length (p_reqs z) /\ Isolation z /\
    (forall i c, nth_error (p_conns z) i = Some c -> Ex (c_s c :: c_t c)) /\
    AssignIntegrity z /\ LifecycleIntegrity z /\ LogOK z.

  Lemma pinv_init : PInv pinit.
  Proof.
    split; [cbn; lia|]. split; [intros i c E; destruct i; discriminate E|].
    split; [intros i c E; destruct i; discriminate E|]. split; [constructor|].
    split; [split; [intros i c E; destruct i; discriminate E|intros i j ci cj _ E; destruct i; discriminate E]|].
    split; [intros m i k q E; destruct m; discriminate E|]. split; [intros i c k q E; destruct i; discriminate E|constructor].
  Qed.

  Lemma owns_mono rs rs' n n' c : Owns rs n c -> n <= n' ->
    (forall g r, nth_error rs g = Some r -> nth_error rs' g = Some r) -> Owns rs' n' c.
  Proof.
    intros O Ln H. unfold Owns in *. eapply Forall2_impl; [|exact O].
    intros g w (Lg & r & Er & Ew). split; [lia|]. exists r. split; [exact (H g r Er)|exact Ew].
  Qed.

  (** Updating one connection, with what each property needs of the new entry. *)
  Lemma upd_each (Pc : pconn -> Prop) cs i c x : nth_error cs i = Some c ->
    (forall j c, nth_error cs j = Some c -> Pc c) -> Pc x -> forall j c', nth_error (upd cs i x) j = Some c' -> Pc c'.
  Proof.
    intros Ei H Hx j c' E. destruct (nth_upd_inv cs i x j c' (nth_some_lt _ _ _ Ei) E) as [(_ & ->)|(_ & E')];
      [exact Hx|exact (H j c' E')].
  Qed.

  Lemma upd_slots cs i c x : nth_error cs i = Some c -> c_slot x = c_slot c -> (c_held x = true -> c_held c = true) ->
    (forall i j ci cj, i <> j -> nth_error cs i = Some ci -> nth_error cs j = Some cj ->
       c_held ci = true -> c_held cj = true -> c_slot ci <> c_slot cj) ->
    forall i' j ci cj, i' <> j -> nth_error (upd cs i x) i' = Some ci -> nth_error (upd cs i x) j = Some cj ->
       c_held ci = true -> c_held cj = true -> c_slot ci <> c_slot cj.
  Proof.
    intros Ei Es Eh H i' j ci cj Nij Ei' Ej Hi Hj. pose proof (nth_some_lt _ _ _ Ei) as Li.
    destruct (nth_upd_inv cs i x i' ci Li Ei') as [(-> & ->)|(N1 & E1)];
    destruct (nth_upd_inv cs i x j cj Li Ej) as [(-> & ->)|(N2 & E2)].
    - lia.
    - rewrite Es. exact (H i j c cj Nij Ei E2 (Eh Hi) Hj).
    - rewrite Es. exact (H i' i ci c Nij E1 Ei Hi (Eh Hj)).
    - exact (H i' j ci cj Nij E1 E2 Hi Hj).
  Qed.

  Lemma upd_log cs lg i c x : nth_error cs i = Some c -> got (c_s x) = got (c_s c) ->
    LogOK (PS [] 0 cs lg) -> LogOK (PS [] 0 (upd cs i x) lg).
  Proof.
    intros Ei Eg (L1 & L2 & L3). pose proof (nth_some_lt _ _ _ Ei) as Li. split; [|split; [|exact L3]]; cbn in *.
    - intros m j k q E. destruct (L1 m j k q E) as (c' & Ec' & Eq). rewrite nth_upd by exact Li.
      destruct (Nat.eqb_spec j i) as [->|_]; [|exists c'; auto].
      rewrite Ei in Ec'. injection Ec' as <-. exists x. rewrite Eg. auto.
    - intros j c' k q E Eq. destruct (nth_upd_inv cs i x j c' Li E) as [(-> & ->)|(_ & E')].
      + rewrite Eg in Eq. exact (L2 i c k q Ei Eq).
      + exact (L2 j c' k q E' Eq).
  Qed.

  Lemma logok_iff rs n cs lg rs' n' : LogOK (PS rs n cs lg) <-> LogOK (PS rs' n' cs lg).
  Proof. reflexivity. Qed.
  Lemma nth_app_inv' {T} (a : list T) y i x : nth_error (a ++ [y]) i = Some x ->
    nth_error a i = Some x \/ (i = length a /\ x = y).
  Proof.
    intros E. destruct (Nat.ltb_spec i (length a)) as [Lt|Ge].
    - left. rewrite nth_error_app1 in E by exact Lt. exact E.
    - right. rewrite nth_error_app2 in E by exact Ge. destruct (i - length a) as [|m] eqn:D.
      + cbn in E. injection E as <-. split; [lia|reflexivity].
      + destruct m; discriminate E.
  Qed.

  Lemma nth_app_old' {T} (a : list T) y i x : nth_error a i = Some x -> nth_error (a ++ [y]) i = Some x.
  Proof. intros E. rewrite nth_error_app1; [exact E|exact (nth_some_lt _ _ _ E)]. Qed.

  Lemma owns_lt rs n c g : Owns rs n c -> In g (c_reqs c) -> g < n.
  Proof.
    unfold Owns. generalize (fwds (c_s c)). induction (c_reqs c) as [|g0 l IH]; intros ws F I; [destruct I|].
    inversion F as [|? w ? ws' (Lg & _) F']; subst. destruct I as [<-|I]; [exact Lg|exact (IH _ F' I)].
  Qed.

  Lemma flat_map_same cs i c x : nth_error cs i = Some c -> c_reqs x = c_reqs c ->
    flat_map c_reqs (upd cs i x) = flat_map c_reqs cs.
  Proof.
    intros E Er. rewrite (flat_map_upd _ _ _ _ (nth_some_lt _ _ _ E)), (flat_map_split _ _ _ _ E), Er. reflexivity.
  Qed.

  Lemma stp_write' s w s' : Stp s (EWrite W w) s' -> fwds s' = fwds s ++ [w] /\ got s' = got s.
  Proof. intros St. inversion St; subst; cbn. split; reflexivity. Qed.

  Lemma stp_bev' s e s' : Stp s e s' -> bev e -> fwds s' = fwds s.
  Proof. intros St B. destruct St; cbn in B |- *; try contradiction B; reflexivity. Qed.

  Lemma stp_read' s s' : Stp s (ERead W) s' -> fwds s' = fwds s.
  Proof. intros St. inversion St; subst; reflexivity. Qed.

  (** Steps that change only flags, or only the connection state with the same commits. *)
  Lemma pinv_upd rs n cs lg i c x :
    PInv (PS rs n cs lg) -> nth_error cs i = Some c ->
    c_reqs x = c_reqs c -> fwds (c_s x) = fwds (c_s c) -> got (c_s x) = got (c_s c) ->
    Ex (c_s x :: c_t x) -> c_slot x = c_slot c -> (c_held x = true -> c_held c = true) ->
    (c_busy x = true -> c_open x = true) -> (c_open x = true -> c_held x = true) ->
    PInv (PS rs n (upd cs i x) lg).
  Proof.
    intros (Ln & Is & Xs & As & (Lc1 & Lc2) & Lg) Ei Er Ef Eg Xx Es Eh Hb Ho.
    split; [exact Ln|]. split.
    { intros j c' E. refine (upd_each (Owns rs n) cs i c x Ei (fun j c E => Is j c E) _ j c' E).
      unfold Owns. rewrite Er, Ef. exact (Is i c Ei). }
    split; [intros j c' E; exact (upd_each (fun c => Ex (c_s c :: c_t c)) cs i c x Ei (fun j c E => Xs j c E) Xx j c' E)|].
    split; [unfold AssignIntegrity; cbn; rewrite (flat_map_same cs i c x Ei Er); exact As|].
    split; [split|].
    - intros j c' E. refine (upd_each (fun c => (c_busy c = true -> c_open c = true) /\ (c_open c = true -> c_held c = true) /\
        (c_held c = true -> c_slot c < N)) cs i c x Ei (fun j c E => Lc1 j c E) _ j c' E).
      destruct (Lc1 i c Ei) as (_ & _ & H3). split; [exact Hb|]. split; [exact Ho|]. intros Hh. rewrite Es. exact (H3 (Eh Hh)).
    - exact (upd_slots cs i c x Ei Es Eh Lc2).
    - exact (upd_log cs lg i c x Ei Eg Lg).
  Qed.

  Theorem pinv_step z e z' : PInv z -> PStep z e z' -> PInv z'.
  Proof.
    intros I St. destruct St as [rs n cs lg r|rs n cs lg k Lk Fk|rs n cs lg i c r s' Ei Eo Eb Er St|rs n cs lg i c Ei Eb
                                |rs n cs lg i c e s' Ei Be St Eg|rs n cs lg i c q s' Ei St Eg|rs n cs lg i c Ei Eo Eb|rs n cs lg i c Ei Eo Eh].
    - (* front *)
      destruct I as (Ln & Is & Xs & As & Lc & Lg). split; [cbn [p_next p_reqs] in *; rewrite length_app; cbn [length]; lia|].
      split; [|exact (conj Xs (conj As (conj Lc Lg)))].
      intros j c E. apply (owns_mono rs _ n); [exact (Is j c E)|cbn; lia|]. intros g r0 Eg. exact (nth_app_old' _ _ _ _ Eg).
    - (* open *)
      destruct I as (Ln & Is & Xs & As & (Lc1 & Lc2) & (L1 & L2 & L3)). split; [exact Ln|]. split.
      { intros j c E. destruct (nth_app_inv' cs _ j c E) as [E'|(_ & ->)]; [exact (Is j c E')|constructor]. }
      split; [intros j c E; destruct (nth_app_inv' cs _ j c E) as [E'|(_ & ->)]; [exact (Xs j c E')|constructor]|].
      split; [unfold AssignIntegrity in *; cbn in *; rewrite flat_map_app; cbn; rewrite app_nil_r; exact As|].
      split; [split|split; [|split; [|exact L3]]].
      + intros j c E. destruct (nth_app_inv' cs _ j c E) as [E'|(_ & ->)]; [exact (Lc1 j c E')|].
        cbn. split; [discriminate|]. split; [reflexivity|intros _; exact Lk].
      + intros i j ci cj Nij Ei Ej Hi Hj. cbn in Ei, Ej.
        destruct (nth_app_inv' cs _ i ci Ei) as [Ei'|(-> & ->)]; destruct (nth_app_inv' cs _ j cj Ej) as [Ej'|(-> & ->)].
        * exact (Lc2 i j ci cj Nij Ei' Ej' Hi Hj).
        * cbn. exact (Fk ci (nth_error_In _ _ Ei') Hi).
        * cbn. intros Es. exact (Fk cj (nth_error_In _ _ Ej') Hj (eq_sym Es)).
        * lia.
      + intros m i k0 q E. destruct (L1 m i k0 q E) as (c & Ec & Eq). exists c. split; [exact (nth_app_old' _ _ _ _ Ec)|exact Eq].
      + intros i c k0 q E Eq. destruct (nth_app_inv' cs _ i c E) as [E'|(_ & ->)]; [exact (L2 i c k0 q E' Eq)|].
        destruct k0; discriminate Eq.
    - (* assign *)
      destruct (stp_write' _ _ _ St) as (Ef & Eg).
      destruct I as (Ln & Is & Xs & As & (Lc1 & Lc2) & Lg). pose proof (nth_some_lt _ _ _ Ei) as Li.
      pose proof (nth_some_lt _ _ _ Er) as Lr.
      destruct (Lc1 i c Ei) as (_ & Hoh & Hhs). split; [cbn; lia|]. split.
      { intros j c' E. refine (upd_each (Owns rs (S n)) cs i c _ Ei _ _ j c' E).
        - intros j0 c0 E0. apply (owns_mono rs rs n); [exact (Is j0 c0 E0)|lia|auto].
        - unfold Owns. cbn. rewrite Ef. apply Forall2_app; [|constructor; [split; [lia|exists r; auto]|constructor]].
          exact (owns_mono rs rs n (S n) c (Is i c Ei) ltac:(lia) (fun _ _ E => E)). }
      split; [intros j c' E; refine (upd_each (fun c => Ex (c_s c :: c_t c)) cs i c _ Ei (fun j c E => Xs j c E) _ j c' E);
              exact (XStep _ _ _ _ _ _ _ _ _ _ (Xs i c Ei) St)|].
      split.
      { unfold AssignIntegrity in *. cbn in *. rewrite (flat_map_upd _ _ _ _ Li). cbn [c_reqs cassign].
        rewrite (flat_map_split _ _ _ _ Ei) in As.
        assert (Nn : ~ In n (flat_map c_reqs cs)).
        { intros I. apply in_flat_map in I as (c0 & Ic0 & Ig). apply In_nth_error in Ic0 as (j & Ej).
          pose proof (owns_lt _ _ _ _ (Is j c0 Ej) Ig) as Hl. cbn in Hl. lia. }
        rewrite (flat_map_split _ _ _ _ Ei) in Nn.
        apply (Permutation_NoDup (l := n :: (flat_map c_reqs (firstn i cs) ++ c_reqs c) ++ flat_map c_reqs (skipn (S i) cs))).
        - rewrite <- !app_assoc. cbn [app]. rewrite app_assoc, app_assoc. apply Permutation_middle.
        - constructor; [rewrite <- app_assoc; exact Nn|rewrite <- app_assoc; exact As]. }
      split; [split|].
      + intros j c' E. refine (upd_each (fun c => (c_busy c = true -> c_open c = true) /\ (c_open c = true -> c_held c = true) /\
          (c_held c = true -> c_slot c < N)) cs i c _ Ei (fun j c E => Lc1 j c E) _ j c' E).
        cbn. split; [auto|]. split; [auto|intros _; exact (Hhs (Hoh Eo))].
      + cbn [p_conns]. apply (upd_slots cs i c (cassign c n s') Ei eq_refl); [intros _; exact (Hoh Eo)|exact Lc2].
      + exact (upd_log cs lg i c (cassign c n s') Ei Eg Lg).
    - (* release *)
      destruct (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 I))))) i c Ei) as (H1 & H2 & _).
      apply (pinv_upd rs n cs lg i c _ I Ei); try reflexivity; [exact (proj1 (proj2 (proj2 I)) i c Ei)|auto|discriminate|exact H2].
    - (* back *)
      destruct (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 I))))) i c Ei) as (H1 & H2 & _).
      apply (pinv_upd rs n cs lg i c _ I Ei); try reflexivity; [exact (stp_bev' _ _ _ St Be)|exact Eg|
        exact (XStep _ _ _ _ _ _ _ _ _ _ (proj1 (proj2 (proj2 I)) i c Ei) St)|auto|exact H1|exact H2].
    - (* commit *)
      destruct I as (Ln & Is & Xs & As & (Lc1 & Lc2) & (L1 & L2 & L3)). pose proof (nth_some_lt _ _ _ Ei) as Li.
      pose proof (stp_read' _ _ St) as Ef.
      split; [exact Ln|]. split.
      { intros j c' E. refine (upd_each (Owns rs n) cs i c _ Ei (fun j c E => Is j c E) _ j c' E).
        unfold Owns. cbn. rewrite Ef. exact (Is i c Ei). }
      split; [intros j c' E; refine (upd_each (fun c => Ex (c_s c :: c_t c)) cs i c _ Ei (fun j c E => Xs j c E) _ j c' E);
              exact (XStep _ _ _ _ _ _ _ _ _ _ (Xs i c Ei) St)|].
      split; [unfold AssignIntegrity; cbn; rewrite (flat_map_same cs i c (cmove c s') Ei eq_refl); exact As|].
      split; [split|].
      + intros j c' E. refine (upd_each (fun c => (c_busy c = true -> c_open c = true) /\ (c_open c = true -> c_held c = true) /\
          (c_held c = true -> c_slot c < N)) cs i c _ Ei (fun j c E => Lc1 j c E) _ j c' E). exact (Lc1 i c Ei).
      + cbn [p_conns]. exact (upd_slots cs i c (cmove c s') Ei eq_refl (fun H => H) Lc2).
      + unfold LogOK; cbn [p_conns p_log]. split; [|split].
        * intros m j k q0 E. destruct (nth_app_inv' lg _ m _ E) as [E'|(_ & Ee)].
          -- destruct (L1 m j k q0 E') as (c0 & Ec0 & Eq0). rewrite nth_upd by exact Li.
             destruct (Nat.eqb_spec j i) as [Hj|_]; [subst j|exists c0; auto]. cbn [p_conns] in Ec0. rewrite Ei in Ec0. injection Ec0 as <-.
             eexists; split; [reflexivity|]. cbn. rewrite Eg. rewrite nth_error_app1; [exact Eq0|exact (nth_some_lt _ _ _ Eq0)].
          -- injection Ee as -> -> ->. rewrite nth_upd by exact Li. rewrite Nat.eqb_refl. eexists; split; [reflexivity|].
             cbn. rewrite Eg. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
        * intros j c' k q0 E Eq. apply in_or_app. destruct (nth_upd_inv cs i _ j c' Li E) as [(-> & ->)|(_ & E')].
          -- cbn in Eq. rewrite Eg in Eq. destruct (Nat.ltb_spec k (length (got (c_s c)))) as [Lt|Ge].
             ++ left. rewrite nth_error_app1 in Eq by exact Lt. exact (L2 i c k q0 Ei Eq).
             ++ right. rewrite nth_error_app2 in Eq by exact Ge. destruct (k - length (got (c_s c))) as [|d] eqn:D;
                  [|destruct d; discriminate Eq]. cbn in Eq. injection Eq as <-. left. f_equal. f_equal. f_equal. lia.
          -- left. exact (L2 j c' k q0 E' Eq).
        * rewrite map_app. apply NoDup_app; [exact L3|constructor; [intros []|constructor]|].
          intros a Ia Ia'. destruct Ia' as [<-|[]]. apply in_map_iff in Ia as (((j & k) & q0) & Ej & Ij). cbn in Ej.
          injection Ej as -> ->. apply In_nth_error in Ij as (m & Em). destruct (L1 m i _ q0 Em) as (c0 & Ec0 & Eq0).
          cbn [p_conns] in Ec0. rewrite Ei in Ec0. injection Ec0 as <-. pose proof (nth_some_lt _ _ _ Eq0). lia.
    - (* close *)
      destruct (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 I))))) i c Ei) as (H1 & H2 & _).
      apply (pinv_upd rs n cs lg i c _ I Ei); try reflexivity; [exact (proj1 (proj2 (proj2 I)) i c Ei)|auto|discriminate|discriminate].
    - (* reclaim *)
      apply (pinv_upd rs n cs lg i c _ I Ei); try reflexivity; [exact (proj1 (proj2 (proj2 I)) i c Ei)|discriminate|discriminate|discriminate].
  Qed.

  Theorem es_pinv z : PReach z -> PInv z.
  Proof. induction 1 as [|z e z' _ IH St]; [exact pinv_init|exact (pinv_step z e z' IH St)]. Qed.

  (** ** ES96: projection on each connection, and the frame *)
  Theorem es_proj_exec z i c : PReach z -> nth_error (p_conns z) i = Some c -> Ex (c_s c :: c_t c).
  Proof. intros H E. exact (proj1 (proj2 (proj2 (es_pinv z H))) i c E). Qed.

  Definition pev_conn (e : pev) : option nat :=
    match e with
    | PEFront _ | PEOpen _ => None
    | PEAssign i | PERelease i | PEBack i _ | PEClose i | PEReclaim i => Some i
    end.

  Theorem pstep_frame z e z' j : PStep z e z' -> j < length (p_conns z) -> (forall i, pev_conn e = Some i -> j <> i) ->
    nth_error (p_conns z') j = nth_error (p_conns z) j.
  Proof.
    intros St Lj H. destruct St; cbn [p_conns pev_conn] in *;
      try (rewrite nth_upd by exact (nth_some_lt _ _ _ H0); destruct (Nat.eqb_spec j i) as [E|_];
           [exfalso; exact (H i eq_refl E)|reflexivity]).
    - reflexivity.
    - rewrite nth_error_app1 by exact Lj. reflexivity.
  Qed.

  (** ** ES97: global, connection and local identities *)
  Theorem es_ids z : PReach z ->
    (forall i i' c c' k k' g, nth_error (p_conns z) i = Some c -> nth_error (p_conns z) i' = Some c' ->
       nth_error (c_reqs c) k = Some g -> nth_error (c_reqs c') k' = Some g -> i = i' /\ k = k') /\
    (forall i c k g, nth_error (p_conns z) i = Some c -> nth_error (c_reqs c) k = Some g ->
       g < p_next z /\ exists r, nth_error (p_reqs z) g = Some r).
  Proof.
    intros H. destruct (es_pinv z H) as (Ln & Is & _ & As & _). split.
    - intros i i' c c' k k' g Ec Ec' Eg Eg'. exact (flat_map_nodup_inj c_reqs _ _ _ _ _ _ _ _ As Ec Ec' Eg Eg').
    - intros i c k g Ec Eg. pose proof (Is i c Ec) as O. unfold Owns in O.
      destruct (nth_error (fwds (c_s c)) k) as [w|] eqn:Ew.
      + clear Ew. revert k Eg. induction O as [|g0 w0 l1 l2 (Lg & r & Er & _) O IH]; intros k Eg; [destruct k; discriminate Eg|].
        destruct k as [|k]; cbn in Eg; [injection Eg as <-; split; [exact Lg|exists r; exact Er]|exact (IH k Eg)].
      + apply nth_error_None in Ew. pose proof (Forall2_length' _ _ _ O) as LO. pose proof (nth_some_lt _ _ _ Eg). lia.
  Qed.

  (** ** ES92: resources and logical connections *)
  Theorem slot_determines z i j ci cj : PReach z -> nth_error (p_conns z) i = Some ci -> nth_error (p_conns z) j = Some cj ->
    c_held ci = true -> c_held cj = true -> c_slot ci = c_slot cj -> i = j.
  Proof.
    intros H Ei Ej Hi Hj Es. destruct (Nat.eq_dec i j) as [->|Nij]; [reflexivity|exfalso].
    exact (proj2 (proj1 (proj2 (proj2 (proj2 (proj2 (es_pinv z H)))))) i j ci cj Nij Ei Ej Hi Hj Es).
  Qed.

  (** The generation of connection [i]: earlier connections on its slot. *)
  Definition gen (cs : list pconn) (i : nat) : nat :=
    match nth_error cs i with
    | Some c => length (filter (fun c' => Nat.eqb (c_slot c') (c_slot c)) (firstn i cs))
    | None => 0
    end.

  Lemma firstn_lt_split {T} (l : list T) i j x : i < j -> nth_error l i = Some x ->
    exists u, firstn j l = firstn i l ++ x :: u.
  Proof.
    revert i j. induction l as [|y l IH]; intros i j Lt E; [destruct i; discriminate E|].
    destruct j as [|j]; [lia|]. destruct i as [|i]; cbn in E |- *.
    - injection E as <-. exists (firstn j l). reflexivity.
    - destruct (IH i j ltac:(lia) E) as (u & Eu). exists u. rewrite Eu. reflexivity.
  Qed.

  Lemma gen_lt cs i j ci cj : i < j -> nth_error cs i = Some ci -> nth_error cs j = Some cj -> c_slot ci = c_slot cj ->
    gen cs i < gen cs j.
  Proof.
    intros Lt Ei Ej Es. unfold gen. rewrite Ei, Ej. destruct (firstn_lt_split cs i j ci Lt Ei) as (u & ->).
    rewrite filter_app, length_app. cbn [filter]. rewrite Es, Nat.eqb_refl. cbn [length]. lia.
  Qed.

  Theorem gen_inj cs i j ci cj : nth_error cs i = Some ci -> nth_error cs j = Some cj ->
    c_slot ci = c_slot cj -> gen cs i = gen cs j -> i = j.
  Proof.
    intros Ei Ej Es Eg. destruct (Nat.lt_trichotomy i j) as [Lt|[->|Lt]]; [|reflexivity|].
    - pose proof (gen_lt cs i j ci cj Lt Ei Ej Es). lia.
    - pose proof (gen_lt cs j i cj ci Lt Ej Ei (eq_sym Es)). lia.
  Qed.

  (** ** ES98, ES99: under the reader contract *)
  Section Contract.
    Hypotheses (Hf : faithful_tr wb view R P mr) (Hs : accept_stable mr).

    Theorem es_pool_local z : PReach z -> LocalBoundary z.
    Proof.
      intros H i c E. pose proof (es_proj_exec z i c H E) as X.
      exact (proj1 (proj2 (trace_safe _ _ _ _ wb view R P mr Hf Hs _ (exec_reach _ _ _ _ _ _ _ _ X)))).
    Qed.

    Theorem es_pool_safe z : PReach z ->
      LocalBoundary z /\ Isolation z /\ AssignIntegrity z /\ LifecycleIntegrity z /\ LogOK z /\
      GlobalProvenance z /\ GlobalAMO z.
    Proof.
      intros H. destruct (es_pinv z H) as (_ & Is & _ & As & Lc & Lg). pose proof (es_pool_local z H) as Lb.
      split; [exact Lb|]. split; [exact Is|]. split; [exact As|]. split; [exact Lc|]. split; [exact Lg|].
      split; [exact (compose_provenance z Lb Is Lg)|exact (compose_amo z As Lg)].
    Qed.

    (** The SD form of ES98: with message ends ([MsgFaithful]) and no
        empty write, every connection of the pool is [SDSpec.SmugglingFree]. *)
    Theorem es_pool_sd (me : list A -> nat) (Hmf : MsgFaithful A W Q' wb P mr me) (Hne : forall w, P w -> wb w <> [])
      z i c : PReach z -> nth_error (p_conns z) i = Some c ->
      SmugglingFree (SDH1.ends A W wb (fwds (c_s c))) (recf A W Q' (c_s c :: c_t c)) (recm A W Q' wb me (c_s c :: c_t c)).
    Proof. intros H E. exact (exec_smuggling_free _ _ _ _ wb view R P mr Hf Hs me Hmf _ _ Hne (es_proj_exec z i c H E)). Qed.
  End Contract.
End Pool.

(** ** ES100: the single connection is a pool with one connection *)
Section Single.
  Variables (A W Q' : Type) (wb : W -> list A) (P : W -> Prop) (mr : mreader Q' A).
  Local Abbreviation St := (CompTrace.st A W Q').
  Local Abbreviation Stp := (CompTrace.Step A W Q' wb P mr).
  Local Abbreviation PR := (PReach A W Q' W wb P mr (fun w => w) 1).
  Local Abbreviation PSx := (PS A W Q' W).
  Local Abbreviation PCx := (PC A W Q').

  Lemma stp_fclosed s e s' : Stp s e s' -> s_fclosed A W Q' s' = false -> s_fclosed A W Q' s = false.
  Proof. intros St F. destruct St; cbn in *; auto; discriminate F. Qed.

  Theorem single_embed h s t : SDMsg.Exec A W Q' wb P mr h -> h = s :: t -> s_fclosed A W Q' s = false ->
    exists lg, PR (PSx (s_fwd A W Q' s) (length (s_fwd A W Q' s))
                       [PCx 0 true true false (seq 0 (length (s_fwd A W Q' s))) s t] lg).
  Proof.
    intros X. revert s t. induction X as [|s h e s' X IH St]; intros s0 t0 E F; injection E as <- <-.
    - exists []. eapply PRS; [apply PR0|]. apply (POpen A W Q' W wb P mr (fun w => w) 1 [] 0 [] [] 0); [lia|intros c []].
    - destruct (IH s h eq_refl (stp_fclosed _ _ _ St F)) as (lg & Hz).
      set (n := length (s_fwd A W Q' s)) in *.
      set (c := PCx 0 true true false (seq 0 n) s h) in *.
      destruct St as [s w Pw Fc|s w k Pw Fc Lk|s d L1 L2|s q r cl Bc Er|s Bc Er|s|s Bc Er]; cbn [s_fwd s_fclosed] in *.
      + (* write *)
        exists lg. rewrite length_app. cbn [length]. rewrite Nat.add_1_r, seq_S. cbn [Nat.add].
        eapply PRS; [eapply PRS; [eapply PRS; [exact Hz|apply PFront]|]|].
        * apply (PAssign A W Q' W wb P mr (fun w => w) 1 (s_fwd A W Q' s ++ [w]) n [c] lg 0 c w); try reflexivity.
          -- unfold n. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
          -- exact (SWrite _ _ _ wb P mr s w Pw Fc).
        * cbn [upd firstn skipn app]. match goal with |- PStep _ _ _ _ _ _ _ _ _ (PS _ _ _ _ _ _ [?x] _) _ _ =>
            exact (PRelease A W Q' W wb P mr (fun w => w) 1 _ _ [x] lg 0 x eq_refl eq_refl) end.
      + discriminate F.
      + exists lg. eapply PRS; [exact Hz|].
        exact (PBack A W Q' W wb P mr (fun w => w) 1 _ _ [c] lg 0 c (EDeliver W d) _ eq_refl Logic.I (SDeliver _ _ _ wb P mr s d L1 L2) eq_refl).
      + exists (lg ++ [(0, length (s_got A W Q' s), q)]). eapply PRS; [exact Hz|].
        exact (PCommit A W Q' W wb P mr (fun w => w) 1 _ _ [c] lg 0 c q _ eq_refl (SReadAcc _ _ _ wb P mr s q r cl Bc Er) eq_refl).
      + exists lg. eapply PRS; [exact Hz|].
        exact (PBack A W Q' W wb P mr (fun w => w) 1 _ _ [c] lg 0 c (ERead W) _ eq_refl Logic.I (SReadRej _ _ _ wb P mr s Bc Er) eq_refl).
      + exists lg. eapply PRS; [exact Hz|].
        exact (PBack A W Q' W wb P mr (fun w => w) 1 _ _ [c] lg 0 c (EBClose W) _ eq_refl Logic.I (SBClose _ _ _ wb P mr s) eq_refl).
      + exists lg. eapply PRS; [exact Hz|].
        exact (PBack A W Q' W wb P mr (fun w => w) 1 _ _ [c] lg 0 c (ERead W) _ eq_refl Logic.I (SReadMore _ _ _ wb P mr s Bc Er) eq_refl).
  Qed.
End Single.
