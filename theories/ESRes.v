(** * ES101-ES110 (file ESRes): a finite resource pool refines the logical connection pool

    ES-V-B.  [ESPool] keeps one record per logical connection, forever:
    a reclaimed connection's state stays in [p_conns], its back end may
    still move, and a new logical connection always starts from a fresh
    record.  Here a resource pool keeps only [N] slots.

    ES101 audit: what [ESPool] stores that an implementation would not
    (see docs/execution-semantics-v11.md section 1): the list of all
    logical connections, the per-connection trace [c_t], the logical
    index in the commit log.  What it uses to schedule: only the fields
    of the connection named by the step.

    ES102 the resource model [QStep].  Runtime state [rst]: the request
    queue, the next request, [N] slots, and the commit log.  A slot has
    a generation counter [s_gen] and at most one connection [s_conn];
    a connection carries its generation, its flags, the requests
    assigned to it (the in-flight queue of an implementation), and its
    [CompTrace] state, and nothing about earlier generations.  A commit
    log entry names the slot, the generation, the local index, the
    request the connection attributes it to ([l_src]), and the request
    read.  [QStep] mentions no ghost: the history used in the proofs is
    the logical pool state [z] of [Sim], which no runtime guard reads.

    ES103-ES104: opening a slot starts generation [s_gen] and bumps the
    counter; reclaiming releases the slot while the back end may still
    move; wiping it ([QWipe], an internal step) discards the connection.
    A wipe needs only a reclaim, not that the back end has read what
    was delivered.  [res_owner]: every connection in a
    slot has exactly one logical owner, the one whose slot and
    generation it carries; [res_lifecycle]: busy implies open, open
    implies held, the generation is below the counter.

    ES105 [Sim]: the correspondence between a resource state and a
    logical state ([SlotRel], [LogRel]).  ES106 [res_sim_step]: every
    resource step is matched by one [ESPool.PStep] (or, for a wipe, by
    none), whatever ghost [z] is related to the runtime state;
    [res_refines]: every reachable resource state is related to a
    reachable logical state.

    ES107 [res_gen_isolation]: the state in a slot is an execution from
    [CompTrace.init] (nothing of an earlier generation); [res_gen_log]:
    the log entries of a live generation are exactly its own commits;
    [res_log_prefix]: the log only grows; [res_sim_step] also keeps the
    record of every logical connection not in a slot unchanged.

    ES108 [res_safe]: under the reader contract, every reachable
    resource state has [RProv] (each commit is related to the request
    the connection attributes it to), [RAMO] (no request is attributed
    two commits) and [RIds] (slot, generation and local index name one
    commit); [res_sd]: every connection in a slot is
    [SDSpec.SmugglingFree].  The three are stated on runtime data only.

    ES109 [logok_split], [compose_provenance_sound],
    [compose_amo_unique]: [LogOK] is three parts, provenance uses only
    [LogSound], at-most-once only [LogUnique]; [es_pool_system]: the
    per-connection SD carrier, [GlobalProvenance] and [GlobalAMO] hold
    together on every reachable logical state.  The witnesses are in
    [ESResWitness].

    Model only: no implementation is run. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDH1 SDMsg SDSpec ESRetry ESPool.
Import ListNotations.

Lemma forall2_nth_l {X Y} (Rl : X -> Y -> Prop) l1 l2 k x : Forall2 Rl l1 l2 -> nth_error l1 k = Some x ->
  exists y, nth_error l2 k = Some y /\ Rl x y.
Proof.
  intros F. revert k. induction F as [|a b la lb Hab F IH]; intros k E; [destruct k; discriminate E|].
  destruct k as [|k]; cbn in E |- *; [injection E as <-; exists b; split; [reflexivity|exact Hab]|exact (IH k E)].
Qed.

Lemma forall2_app1 {X Y} (Rl : X -> Y -> Prop) l1 l2 x y : Forall2 Rl l1 l2 -> Rl x y -> Forall2 Rl (l1 ++ [x]) (l2 ++ [y]).
Proof. intros F H. apply Forall2_app; [exact F|constructor; [exact H|constructor]]. Qed.

Section Res.
  Variables (A W Q Q' L : Type).
  Variables (wb : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop) (mr : mreader Q' A).
  Variable fwd : L -> W.
  Variable N : nat.

  Local Abbreviation St := (CompTrace.st A W Q').
  Local Abbreviation Stp := (CompTrace.Step A W Q' wb P mr).
  Local Abbreviation Ex := (SDMsg.Exec A W Q' wb P mr).
  Local Abbreviation got s := (s_got A W Q' s).
  Local Abbreviation fwds s := (s_fwd A W Q' s).
  Local Abbreviation pconn := (pconn A W Q').
  Local Abbreviation pst := (pst A W Q' L).
  Local Abbreviation PSt := (PStep A W Q' L wb P mr fwd N).
  Local Abbreviation PRe := (PReach A W Q' L wb P mr fwd N).
  Local Abbreviation cslot := (c_slot A W Q').
  Local Abbreviation creqs := (c_reqs A W Q').
  Local Abbreviation cs_of := (p_conns A W Q' L).
  Local Abbreviation gen := (gen A W Q').

  (** ** ES102: the runtime state *)
  Record rconn := RC { r_gen : nat; r_open : bool; r_held : bool; r_busy : bool; r_reqs : list nat; r_s : St }.
  Record slot := SL { s_gen : nat; s_conn : option rconn }.
  Record lent := LE { l_slot : nat; l_gen : nat; l_idx : nat; l_src : option nat; l_q : Q' }.
  Record rst := QS { q_reqs : list L; q_next : nat; q_slots : list slot; q_log : list lent }.

  Definition rinit : rst := QS [] 0 (repeat (SL 0 None) N) [].
  Definition rfresh (g : nat) : rconn := RC g true true false [] (CompTrace.init A W Q').
  Definition rmove (c : rconn) (s' : St) : rconn := RC (r_gen c) (r_open c) (r_held c) (r_busy c) (r_reqs c) s'.
  Definition rassign (c : rconn) (n : nat) (s' : St) : rconn := RC (r_gen c) true true true (r_reqs c ++ [n]) s'.
  Definition rrelease (c : rconn) : rconn := RC (r_gen c) (r_open c) (r_held c) false (r_reqs c) (r_s c).
  Definition rclose (c : rconn) : rconn := RC (r_gen c) false (r_held c) false (r_reqs c) (r_s c).
  Definition rreclaim (c : rconn) : rconn := RC (r_gen c) false false false (r_reqs c) (r_s c).

  Inductive rev := REFront (r : L) | REOpen (k : nat) | REAssign (k : nat) | RERelease (k : nat)
                 | REBack (k : nat) (e : CompTrace.ev W) | REClose (k : nat) | REReclaim (k : nat) | REWipe (k : nat).

  (** Every guard reads the runtime state only. *)
  Inductive QStep : rst -> rev -> rst -> Prop :=
  | QFront rs n sl lg r : QStep (QS rs n sl lg) (REFront r) (QS (rs ++ [r]) n sl lg)
  | QOpen rs n sl lg k g : nth_error sl k = Some (SL g None) ->
      QStep (QS rs n sl lg) (REOpen k) (QS rs n (upd sl k (SL (S g) (Some (rfresh g)))) lg)
  | QAssign rs n sl lg k g c r s' : nth_error sl k = Some (SL g (Some c)) -> r_open c = true -> r_busy c = false ->
      nth_error rs n = Some r -> Stp (r_s c) (EWrite W (fwd r)) s' ->
      QStep (QS rs n sl lg) (REAssign k) (QS rs (S n) (upd sl k (SL g (Some (rassign c n s')))) lg)
  | QRelease rs n sl lg k g c : nth_error sl k = Some (SL g (Some c)) -> r_busy c = true ->
      QStep (QS rs n sl lg) (RERelease k) (QS rs n (upd sl k (SL g (Some (rrelease c)))) lg)
  | QBack rs n sl lg k g c e s' : nth_error sl k = Some (SL g (Some c)) -> bev W e -> Stp (r_s c) e s' -> got s' = got (r_s c) ->
      QStep (QS rs n sl lg) (REBack k e) (QS rs n (upd sl k (SL g (Some (rmove c s')))) lg)
  | QCommit rs n sl lg k g c q s' : nth_error sl k = Some (SL g (Some c)) -> Stp (r_s c) (ERead W) s' -> got s' = got (r_s c) ++ [q] ->
      QStep (QS rs n sl lg) (REBack k (ERead W)) (QS rs n (upd sl k (SL g (Some (rmove c s'))))
        (lg ++ [LE k (r_gen c) (length (got (r_s c))) (nth_error (r_reqs c) (length (got (r_s c)))) q]))
  | QClose rs n sl lg k g c : nth_error sl k = Some (SL g (Some c)) -> r_open c = true -> r_busy c = false ->
      QStep (QS rs n sl lg) (REClose k) (QS rs n (upd sl k (SL g (Some (rclose c)))) lg)
  | QReclaim rs n sl lg k g c : nth_error sl k = Some (SL g (Some c)) -> r_open c = false -> r_held c = true ->
      QStep (QS rs n sl lg) (REReclaim k) (QS rs n (upd sl k (SL g (Some (rreclaim c)))) lg)
  | QWipe rs n sl lg k g c : nth_error sl k = Some (SL g (Some c)) -> r_held c = false ->
      QStep (QS rs n sl lg) (REWipe k) (QS rs n (upd sl k (SL g None)) lg).

  Inductive QReach : rst -> Prop :=
  | QR0 : QReach rinit
  | QRS r e r' : QReach r -> QStep r e r' -> QReach r'.

  (** ** ES105: the correspondence *)
  Definition cnt (cs : list pconn) (k : nat) : nat := length (filter (fun c => Nat.eqb (cslot c) k) cs).

  Definition Abs (c : pconn) (x : rconn) : Prop :=
    c_open A W Q' c = r_open x /\ c_held A W Q' c = r_held x /\ c_busy A W Q' c = r_busy x /\
    creqs c = r_reqs x /\ c_s A W Q' c = r_s x.

  Definition SlotRel (cs : list pconn) (k : nat) (s : slot) : Prop :=
    s_gen s = cnt cs k /\
    (forall j c, nth_error cs j = Some c -> cslot c = k -> c_held A W Q' c = true ->
       exists x, s_conn s = Some x /\ r_held x = true /\ r_gen x = gen cs j) /\
    (forall x, s_conn s = Some x -> exists i c, nth_error cs i = Some c /\ cslot c = k /\ gen cs i = r_gen x /\ Abs c x).

  Definition SlotsOK (cs : list pconn) (sl : list slot) : Prop := forall k s, nth_error sl k = Some s -> SlotRel cs k s.

  Definition LogRel (cs : list pconn) (e : lent) (a : nat * nat * Q') : Prop :=
    let '(i, j, q) := a in
    exists c, nth_error cs i = Some c /\ l_slot e = cslot c /\ l_gen e = gen cs i /\ l_idx e = j /\ l_q e = q /\
      (forall g, l_src e = Some g -> nth_error (creqs c) j = Some g).

  Definition Sim (r : rst) (z : pst) : Prop :=
    q_reqs r = p_reqs A W Q' L z /\ q_next r = p_next A W Q' L z /\ length (q_slots r) = N /\
    SlotsOK (cs_of z) (q_slots r) /\ Forall2 (LogRel (cs_of z)) (q_log r) (p_log A W Q' L z).

  (** ** Generations depend on the slots only *)
  Lemma cnt_slots cs cs' k : map cslot cs = map cslot cs' -> cnt cs k = cnt cs' k.
  Proof.
    revert cs'. unfold cnt. induction cs as [|c cs IH]; intros [|c' cs'] E; try discriminate E; [reflexivity|].
    injection E as E1 E2. cbn [filter]. rewrite E1. destruct (Nat.eqb (cslot c') k); cbn [length]; rewrite (IH cs' E2); reflexivity.
  Qed.

  Lemma gen_slots cs cs' j : map cslot cs = map cslot cs' -> gen cs j = gen cs' j.
  Proof.
    intros E. unfold ESPool.gen. destruct (nth_error cs j) as [c|] eqn:Ej, (nth_error cs' j) as [c'|] eqn:Ej'.
    - assert (Es : cslot c = cslot c').
      { assert (H := f_equal (fun l => nth_error l j) E). cbn in H. rewrite !nth_error_map, Ej, Ej' in H. injection H as H. exact H. }
      rewrite Es. apply cnt_slots. rewrite <- !firstn_map. rewrite E. reflexivity.
    - exfalso. assert (H := f_equal (fun l => nth_error l j) E). cbn in H. rewrite !nth_error_map, Ej, Ej' in H. discriminate H.
    - exfalso. assert (H := f_equal (fun l => nth_error l j) E). cbn in H. rewrite !nth_error_map, Ej, Ej' in H. discriminate H.
    - reflexivity.
  Qed.

  Lemma split_at {T} (l : list T) i x : nth_error l i = Some x -> l = firstn i l ++ x :: skipn (S i) l.
  Proof. intros E. rewrite <- (skipn_nth l i x E). symmetry. apply firstn_skipn. Qed.

  Lemma slots_upd_same cs i c x : nth_error cs i = Some c -> cslot x = cslot c -> map cslot (upd cs i x) = map cslot cs.
  Proof.
    intros E Es. unfold upd. rewrite (split_at cs i c E) at 3. rewrite !map_app. cbn [map]. rewrite Es. reflexivity.
  Qed.

  Lemma gen_app cs x j : j < length cs -> gen (cs ++ [x]) j = gen cs j.
  Proof.
    intros Lj. unfold ESPool.gen. rewrite nth_error_app1 by exact Lj. rewrite firstn_app.
    replace (j - length cs) with 0 by lia. rewrite firstn_O, app_nil_r. reflexivity.
  Qed.

  Lemma gen_last cs x : gen (cs ++ [x]) (length cs) = cnt cs (cslot x).
  Proof.
    unfold ESPool.gen. rewrite nth_error_app2, Nat.sub_diag by lia. cbn. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r.
    reflexivity.
  Qed.

  Lemma cnt_app cs x k : cnt (cs ++ [x]) k = cnt cs k + (if Nat.eqb (cslot x) k then 1 else 0).
  Proof. unfold cnt. rewrite filter_app, length_app. cbn. destruct (Nat.eqb (cslot x) k); reflexivity. Qed.

  Lemma gen_lt_cnt cs i c : nth_error cs i = Some c -> gen cs i < cnt cs (cslot c).
  Proof.
    intros E. unfold ESPool.gen. rewrite E. unfold cnt. rewrite (split_at cs i c E) at 2.
    rewrite filter_app, length_app. cbn [filter]. rewrite Nat.eqb_refl. cbn [length]. lia.
  Qed.

  Lemma gen_upd cs i c x j : nth_error cs i = Some c -> cslot x = cslot c -> gen (upd cs i x) j = gen cs j.
  Proof. intros E Es. apply gen_slots, (slots_upd_same cs i c x E Es). Qed.

  Lemma cnt_upd cs i c x k : nth_error cs i = Some c -> cslot x = cslot c -> cnt (upd cs i x) k = cnt cs k.
  Proof. intros E Es. apply cnt_slots, (slots_upd_same cs i c x E Es). Qed.

  (** ** ES105: the slot correspondence is kept by the three kinds of change *)
  Lemma slots_upd cs sl k gk x i c y y' :
    SlotsOK cs sl -> nth_error sl k = Some (SL gk (Some y)) -> nth_error cs i = Some c -> cslot c = k -> gen cs i = r_gen y ->
    cslot x = k -> r_gen y' = r_gen y -> Abs x y' -> SlotsOK (upd cs i x) (upd sl k (SL gk (Some y'))).
  Proof.
    intros Ok Ek Ei Ec Eg Ex Ey Ab k' s' E'.
    assert (Lk : k < length sl) by exact (nth_some_lt _ _ _ Ek). assert (Li : i < length cs) by exact (nth_some_lt _ _ _ Ei).
    assert (G : forall j, gen (upd cs i x) j = gen cs j) by (intros j; apply (gen_upd cs i c); congruence).
    assert (Cn : forall k, cnt (upd cs i x) k = cnt cs k) by (intros k0; apply (cnt_upd cs i c); congruence).
    destruct (nth_upd_inv sl k _ k' s' Lk E') as [(-> & ->)|(Nk & E'')].
    - destruct (Ok k _ Ek) as (Sg & S2 & S3). split; [cbn; rewrite Cn; exact Sg|]. split.
      + intros j c' Ej Es Eh. rewrite G. destruct (nth_upd_inv cs i x j c' Li Ej) as [(-> & ->)|(Nj & Ej')].
        * exists y'. destruct Ab as (_ & Ah & _). split; [reflexivity|]. split; [congruence|congruence].
        * exfalso. destruct (S2 j c' Ej' Es Eh) as (y0 & Ey0 & _ & Eg0). cbn in Ey0. injection Ey0 as <-.
          apply Nj. symmetry. exact (gen_inj A W Q' cs i j c c' Ei Ej' ltac:(congruence) ltac:(congruence)).
      + intros y0 E0. cbn in E0. injection E0 as <-. exists i, x. rewrite nth_upd by exact Li. rewrite Nat.eqb_refl, G.
        split; [reflexivity|]. split; [exact Ex|]. split; [congruence|exact Ab].
    - destruct (Ok k' s' E'') as (Sg & S2 & S3). split; [rewrite Cn; exact Sg|]. split.
      + intros j c' Ej Es Eh. rewrite G. destruct (nth_upd_inv cs i x j c' Li Ej) as [(-> & ->)|(Nj & Ej')];
          [exfalso; congruence|exact (S2 j c' Ej' Es Eh)].
      + intros y0 E0. destruct (S3 y0 E0) as (i0 & c0 & Ei0 & Es0 & Eg0 & Ab0). exists i0, c0.
        assert (Ni : i0 <> i) by (intros ->; rewrite Ei in Ei0; injection Ei0 as <-; congruence).
        rewrite nth_upd by exact Li. destruct (Nat.eqb_spec i0 i) as [|_]; [contradiction|]. rewrite G. auto.
  Qed.

  Lemma slots_open cs sl k g : SlotsOK cs sl -> nth_error sl k = Some (SL g None) ->
    SlotsOK (cs ++ [cfresh A W Q' k]) (upd sl k (SL (S g) (Some (rfresh g)))).
  Proof.
    intros Ok Ek k' s' E'. assert (Lk : k < length sl) by exact (nth_some_lt _ _ _ Ek).
    destruct (nth_upd_inv sl k _ k' s' Lk E') as [(-> & ->)|(Nk & E'')].
    - destruct (Ok k _ Ek) as (Sg & S2 & _). split; [cbn; rewrite cnt_app; cbn; rewrite Nat.eqb_refl; cbn in Sg; lia|]. split.
      + intros j c' Ej Es Eh. destruct (nth_app_inv' cs _ j c' Ej) as [Ej'|(-> & ->)].
        * destruct (S2 j c' Ej' Es Eh) as (y0 & Ey0 & _). discriminate Ey0.
        * exists (rfresh g). split; [reflexivity|]. split; [reflexivity|]. rewrite gen_last. cbn in Sg |- *. exact Sg.
      + intros y0 E0. cbn in E0. injection E0 as <-. exists (length cs), (cfresh A W Q' k).
        rewrite nth_error_app2, Nat.sub_diag by lia. split; [reflexivity|]. split; [reflexivity|].
        split; [rewrite gen_last; cbn in Sg |- *; exact (eq_sym Sg)|]. repeat split.
    - destruct (Ok k' s' E'') as (Sg & S2 & S3). split; [rewrite cnt_app; cbn; destruct (Nat.eqb_spec k k'); [congruence|]; lia|]. split.
      + intros j c' Ej Es Eh. destruct (nth_app_inv' cs _ j c' Ej) as [Ej'|(-> & ->)]; [|cbn in Es; congruence].
        rewrite gen_app by exact (nth_some_lt _ _ _ Ej'). exact (S2 j c' Ej' Es Eh).
      + intros y0 E0. destruct (S3 y0 E0) as (i0 & c0 & Ei0 & Es0 & Eg0 & Ab0). exists i0, c0.
        rewrite gen_app by exact (nth_some_lt _ _ _ Ei0). split; [exact (nth_app_old' _ _ _ _ Ei0)|auto].
  Qed.

  Lemma slots_wipe cs sl k g y : SlotsOK cs sl -> nth_error sl k = Some (SL g (Some y)) -> r_held y = false ->
    SlotsOK cs (upd sl k (SL g None)).
  Proof.
    intros Ok Ek Hy k' s' E'. assert (Lk : k < length sl) by exact (nth_some_lt _ _ _ Ek).
    destruct (nth_upd_inv sl k _ k' s' Lk E') as [(-> & ->)|(Nk & E'')]; [|exact (Ok k' s' E'')].
    destruct (Ok k _ Ek) as (Sg & S2 & _). split; [exact Sg|]. split.
    - intros j c' Ej Es Eh. destruct (S2 j c' Ej Es Eh) as (y0 & Ey0 & Hy0 & _). cbn in Ey0. injection Ey0 as <-. congruence.
    - intros y0 E0. discriminate E0.
  Qed.

  Lemma logrel_upd cs i c x lr la : nth_error cs i = Some c -> cslot x = cslot c ->
    (forall j g, nth_error (creqs c) j = Some g -> nth_error (creqs x) j = Some g) ->
    Forall2 (LogRel cs) lr la -> Forall2 (LogRel (upd cs i x)) lr la.
  Proof.
    intros Ei Es Hq F. assert (Li : i < length cs) by exact (nth_some_lt _ _ _ Ei).
    eapply Forall2_impl; [|exact F]. intros e [[i0 j] q] (c0 & E0 & H1 & H2 & H3 & H4 & H5). unfold LogRel.
    rewrite <- (gen_upd cs i c x i0 Ei Es) in H2. rewrite nth_upd by exact Li. destruct (Nat.eqb_spec i0 i) as [->|_].
    - rewrite Ei in E0. injection E0 as <-. exists x. split; [reflexivity|]. rewrite Es. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. intros g0 Eg0. exact (Hq _ _ (H5 g0 Eg0)).
    - exists c0. auto 7.
  Qed.

  Lemma logrel_app cs x lr la : Forall2 (LogRel cs) lr la -> Forall2 (LogRel (cs ++ [x])) lr la.
  Proof.
    intros F. eapply Forall2_impl; [|exact F]. intros e [[i0 j] q] (c0 & E0 & H1 & H2 & H3). unfold LogRel.
    exists c0. rewrite gen_app by exact (nth_some_lt _ _ _ E0). split; [exact (nth_app_old' _ _ _ _ E0)|auto].
  Qed.

  (** ** ES106: simulation *)
  Definition Owner (r : rst) (cs : list pconn) (k i : nat) : Prop :=
    exists s x c, nth_error (q_slots r) k = Some s /\ s_conn s = Some x /\ nth_error cs i = Some c /\ cslot c = k /\ gen cs i = r_gen x.

  Definition Match (r : rst) (z : pst) (e : rev) (e' : pev W L) : Prop :=
    match e, e' with
    | REFront a, PEFront _ _ b => a = b
    | REOpen k, PEOpen _ _ k' => k = k'
    | REAssign k, PEAssign _ _ i | RERelease k, PERelease _ _ i | REClose k, PEClose _ _ i | REReclaim k, PEReclaim _ _ i =>
        Owner r (cs_of z) k i
    | REBack k a, PEBack _ _ i b => Owner r (cs_of z) k i /\ a = b
    | _, _ => False
    end.

  (** No slot holds connection [j]. *)
  Definition Retired (r : rst) (z : pst) (j : nat) : Prop :=
    forall k s x c, nth_error (q_slots r) k = Some s -> s_conn s = Some x -> nth_error (cs_of z) j = Some c ->
      cslot c = k -> gen (cs_of z) j <> r_gen x.

  Lemma sim_init : Sim rinit (pinit A W Q' L).
  Proof.
    split; [reflexivity|]. split; [reflexivity|]. split; [cbn; apply repeat_length|]. split; [|constructor].
    intros k s E. cbn in E. assert (Hs : s = SL 0 None).
    { assert (Lk := nth_some_lt _ _ _ E). rewrite repeat_length in Lk.
      rewrite nth_error_repeat in E by exact Lk. injection E as <-. reflexivity. }
    subst s. split; [reflexivity|]. split; [intros j c Ej; destruct j; discriminate Ej|intros x Ex; discriminate Ex].
  Qed.

  Ltac owner_ok Ek Ei Es Eg := do 3 eexists; split; [exact Ek|]; split; [reflexivity|]; split; [exact Ei|]; split; [exact Es|exact Eg].

  Ltac retired_ok Ek Ei Es Eg Li i := intros j Lj Rt; cbn [p_conns];
    rewrite nth_upd by exact Li; destruct (Nat.eqb_spec j i) as [->|_];
    [exfalso; exact (Rt _ _ _ _ Ek eq_refl Ei Es Eg)|reflexivity].

  Theorem res_sim_step r z e r' : Sim r z -> QStep r e r' ->
    exists z', (((exists k, e = REWipe k) /\ z' = z) \/ exists e', PSt z e' z' /\ Match r z e e') /\ Sim r' z' /\
      forall j, j < length (cs_of z) -> Retired r z j -> nth_error (cs_of z') j = nth_error (cs_of z) j.
  Proof.
    intros (Eq & En & Ln & Ok & Lg) Stp0. destruct z as [zr zn cs lz]. cbn [p_reqs p_next p_conns p_log] in *.
    destruct Stp0 as [rs n sl lg r0|rs n sl lg k g Ek|rs n sl lg k g c r0 s' Ek Ho Hb Er0 Sw|rs n sl lg k g c Ek Hb
                     |rs n sl lg k g c e s' Ek Be Sb Gb|rs n sl lg k g c q s' Ek Sr Gr|rs n sl lg k g c Ek Ho Hb
                     |rs n sl lg k g c Ek Ho Hh|rs n sl lg k g c Ek Hh];
      cbn [q_reqs q_next q_slots q_log] in *; subst zr zn.
    - (* front *)
      exists (PS A W Q' L (rs ++ [r0]) n cs lz). split; [right; eexists; split; [apply PFront|reflexivity]|].
      split; [|intros; reflexivity]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Ln|]. split; [exact Ok|exact Lg].
    - (* open *)
      assert (Lk : k < N) by (rewrite <- Ln; exact (nth_some_lt _ _ _ Ek)).
      assert (Fr : Free A W Q' cs k).
      { intros c Hin Hh Hs. destruct (In_nth_error _ _ Hin) as (j & Ej).
        destruct (proj1 (proj2 (Ok k _ Ek)) j c Ej Hs Hh) as (x & Ex & _). discriminate Ex. }
      exists (PS A W Q' L rs n (cs ++ [cfresh A W Q' k]) lz).
      split; [right; eexists; split; [apply POpen; [exact Lk|exact Fr]|reflexivity]|].
      split; [|intros j Lj _; cbn [p_conns]; rewrite nth_error_app1 by exact Lj; reflexivity].
      split; [reflexivity|]. split; [reflexivity|]. split; [cbn; rewrite upd_length; [exact Ln|exact (nth_some_lt _ _ _ Ek)]|].
      split; [exact (slots_open cs sl k g Ok Ek)|exact (logrel_app cs _ _ _ Lg)].
    - (* assign *)
      destruct (proj2 (proj2 (Ok k _ Ek)) c eq_refl) as (i & pc & Ei & Es & Eg & (Ao & Ah & Ab & Aq & As)).
      assert (Li : i < length cs) by exact (nth_some_lt _ _ _ Ei).
      exists (PS A W Q' L rs (S n) (upd cs i (cassign A W Q' pc n s')) lz).
      split; [right; eexists; split; [eapply PAssign; [exact Ei|congruence|congruence|exact Er0|rewrite As; exact Sw]|cbn; owner_ok Ek Ei Es Eg]|].
      split; [|retired_ok Ek Ei Es Eg Li i].
      split; [reflexivity|]. split; [reflexivity|]. split; [cbn; rewrite upd_length; [exact Ln|exact (nth_some_lt _ _ _ Ek)]|]. split.
      + eapply slots_upd; [exact Ok|exact Ek|exact Ei|exact Es|exact Eg|exact Es|reflexivity|].
        unfold Abs; cbn. rewrite Aq. repeat split.
      + apply (logrel_upd cs i pc); [exact Ei|reflexivity|intros j g0 E0; exact (nth_app_old' _ _ _ _ E0)|exact Lg].
    - (* release *)
      destruct (proj2 (proj2 (Ok k _ Ek)) c eq_refl) as (i & pc & Ei & Es & Eg & (Ao & Ah & Ab & Aq & As)).
      assert (Li : i < length cs) by exact (nth_some_lt _ _ _ Ei).
      exists (PS A W Q' L rs n (upd cs i (crelease A W Q' pc)) lz).
      split; [right; eexists; split; [eapply PRelease; [exact Ei|congruence]|cbn; owner_ok Ek Ei Es Eg]|].
      split; [|retired_ok Ek Ei Es Eg Li i].
      split; [reflexivity|]. split; [reflexivity|]. split; [cbn; rewrite upd_length; [exact Ln|exact (nth_some_lt _ _ _ Ek)]|]. split.
      + eapply slots_upd; [exact Ok|exact Ek|exact Ei|exact Es|exact Eg|exact Es|reflexivity|].
        unfold Abs; cbn. repeat split; assumption.
      + apply (logrel_upd cs i pc); [exact Ei|reflexivity|intros j g0 E0; exact E0|exact Lg].
    - (* back end, no commit *)
      destruct (proj2 (proj2 (Ok k _ Ek)) c eq_refl) as (i & pc & Ei & Es & Eg & (Ao & Ah & Ab & Aq & As)).
      assert (Li : i < length cs) by exact (nth_some_lt _ _ _ Ei).
      exists (PS A W Q' L rs n (upd cs i (cmove A W Q' pc s')) lz).
      split; [right; eexists; split; [eapply PBack; [exact Ei|exact Be|rewrite As; exact Sb|rewrite As; exact Gb]|cbn; split; [owner_ok Ek Ei Es Eg|reflexivity]]|].
      split; [|retired_ok Ek Ei Es Eg Li i].
      split; [reflexivity|]. split; [reflexivity|]. split; [cbn; rewrite upd_length; [exact Ln|exact (nth_some_lt _ _ _ Ek)]|]. split.
      + eapply slots_upd; [exact Ok|exact Ek|exact Ei|exact Es|exact Eg|exact Es|reflexivity|].
        unfold Abs; cbn. repeat split; assumption.
      + apply (logrel_upd cs i pc); [exact Ei|reflexivity|intros j g0 E0; exact E0|exact Lg].
    - (* commit *)
      destruct (proj2 (proj2 (Ok k _ Ek)) c eq_refl) as (i & pc & Ei & Es & Eg & (Ao & Ah & Ab & Aq & As)).
      assert (Li : i < length cs) by exact (nth_some_lt _ _ _ Ei).
      exists (PS A W Q' L rs n (upd cs i (cmove A W Q' pc s')) (lz ++ [(i, length (got (c_s A W Q' pc)), q)])).
      split; [right; eexists; split; [eapply PCommit; [exact Ei|rewrite As; exact Sr|rewrite As; exact Gr]|cbn; split; [owner_ok Ek Ei Es Eg|reflexivity]]|].
      split; [|retired_ok Ek Ei Es Eg Li i].
      split; [reflexivity|]. split; [reflexivity|]. split; [cbn; rewrite upd_length; [exact Ln|exact (nth_some_lt _ _ _ Ek)]|]. split.
      + eapply slots_upd; [exact Ok|exact Ek|exact Ei|exact Es|exact Eg|exact Es|reflexivity|].
        unfold Abs; cbn. repeat split; assumption.
      + cbn [p_conns p_log q_log]. apply forall2_app1; [apply (logrel_upd cs i pc); [exact Ei|reflexivity|intros j g0 E0; exact E0|exact Lg]|].
        unfold LogRel. exists (cmove A W Q' pc s'). rewrite nth_upd by exact Li. rewrite Nat.eqb_refl.
        split; [reflexivity|]. cbn [l_slot l_gen l_idx l_q l_src]. rewrite (gen_upd cs i pc) by (try exact Ei; reflexivity).
        split; [cbn; congruence|]. split; [congruence|]. split; [rewrite As; reflexivity|]. split; [reflexivity|].
        intros g0 E0. cbn. rewrite Aq, As. exact E0.
    - (* close *)
      destruct (proj2 (proj2 (Ok k _ Ek)) c eq_refl) as (i & pc & Ei & Es & Eg & (Ao & Ah & Ab & Aq & As)).
      assert (Li : i < length cs) by exact (nth_some_lt _ _ _ Ei).
      exists (PS A W Q' L rs n (upd cs i (cclose A W Q' pc)) lz).
      split; [right; eexists; split; [eapply PClose; [exact Ei|congruence|congruence]|cbn; owner_ok Ek Ei Es Eg]|].
      split; [|retired_ok Ek Ei Es Eg Li i].
      split; [reflexivity|]. split; [reflexivity|]. split; [cbn; rewrite upd_length; [exact Ln|exact (nth_some_lt _ _ _ Ek)]|]. split.
      + eapply slots_upd; [exact Ok|exact Ek|exact Ei|exact Es|exact Eg|exact Es|reflexivity|].
        unfold Abs; cbn. repeat split; assumption.
      + apply (logrel_upd cs i pc); [exact Ei|reflexivity|intros j g0 E0; exact E0|exact Lg].
    - (* reclaim *)
      destruct (proj2 (proj2 (Ok k _ Ek)) c eq_refl) as (i & pc & Ei & Es & Eg & (Ao & Ah & Ab & Aq & As)).
      assert (Li : i < length cs) by exact (nth_some_lt _ _ _ Ei).
      exists (PS A W Q' L rs n (upd cs i (creclaim A W Q' pc)) lz).
      split; [right; eexists; split; [eapply PReclaim; [exact Ei|congruence|congruence]|cbn; owner_ok Ek Ei Es Eg]|].
      split; [|retired_ok Ek Ei Es Eg Li i].
      split; [reflexivity|]. split; [reflexivity|]. split; [cbn; rewrite upd_length; [exact Ln|exact (nth_some_lt _ _ _ Ek)]|]. split.
      + eapply slots_upd; [exact Ok|exact Ek|exact Ei|exact Es|exact Eg|exact Es|reflexivity|].
        unfold Abs; cbn. repeat split; assumption.
      + apply (logrel_upd cs i pc); [exact Ei|reflexivity|intros j g0 E0; exact E0|exact Lg].
    - (* wipe: internal *)
      exists (PS A W Q' L rs n cs lz). split; [left; split; [exists k; reflexivity|reflexivity]|].
      split; [|intros; reflexivity].
      split; [reflexivity|]. split; [reflexivity|]. split; [cbn; rewrite upd_length; [exact Ln|exact (nth_some_lt _ _ _ Ek)]|].
      split; [exact (slots_wipe cs sl k g c Ok Ek Hh)|exact Lg].
  Qed.

  Theorem res_refines r : QReach r -> exists z, PRe z /\ Sim r z.
  Proof.
    induction 1 as [|r e r' H IH Stp0]; [exists (pinit A W Q' L); split; [apply PR0|exact sim_init]|].
    destruct IH as (z & Hz & Sz). destruct (res_sim_step r z e r' Sz Stp0) as (z' & [(_ & ->)|(e' & Pz & _)] & Sz' & _).
    - exists z. split; [exact Hz|exact Sz'].
    - exists z'. split; [exact (PRS _ _ _ _ _ _ _ _ _ z e' z' Hz Pz)|exact Sz'].
  Qed.

  (** ** ES103-ES104: owners, generations, lifecycle *)
  Theorem res_owner r k s x : QReach r -> nth_error (q_slots r) k = Some s -> s_conn s = Some x ->
    exists z i c, PRe z /\ Sim r z /\ nth_error (cs_of z) i = Some c /\ cslot c = k /\ gen (cs_of z) i = r_gen x /\ Abs c x /\
      forall i' c', nth_error (cs_of z) i' = Some c' -> cslot c' = k -> gen (cs_of z) i' = r_gen x -> i' = i.
  Proof.
    intros H Ek Ex. destruct (res_refines r H) as (z & Hz & Sz). pose proof Sz as (_ & _ & _ & Ok & _).
    destruct (proj2 (proj2 (Ok k s Ek)) x Ex) as (i & c & Ei & Es & Eg & Ab).
    exists z, i, c. do 6 (split; [assumption|]).
    intros i' c' Ei' Es' Eg'. exact (gen_inj A W Q' _ i' i c' c Ei' Ei ltac:(congruence) ltac:(congruence)).
  Qed.

  Theorem res_lifecycle r k s x : QReach r -> nth_error (q_slots r) k = Some s -> s_conn s = Some x ->
    (r_busy x = true -> r_open x = true) /\ (r_open x = true -> r_held x = true) /\ r_gen x < s_gen s /\ k < N.
  Proof.
    intros H Ek Ex. destruct (res_owner r k s x H Ek Ex) as (z & i & c & Hz & Sz & Ei & Es & Eg & (Ao & Ah & Ab & _) & _).
    destruct (es_pinv A W Q' L wb P mr fwd N z Hz) as (_ & _ & _ & _ & (L1 & _) & _).
    destruct (L1 i c Ei) as (B1 & B2 & _). pose proof Sz as (_ & _ & Ln & Ok & _).
    split; [intros Hb; rewrite <- Ao; apply B1; congruence|]. split; [intros Ho; rewrite <- Ah; apply B2; congruence|].
    split; [rewrite (proj1 (Ok k s Ek)), <- Eg, <- Es; exact (gen_lt_cnt _ i c Ei)|rewrite <- Ln; exact (nth_some_lt _ _ _ Ek)].
  Qed.

  (** ** ES107: generations are isolated, finished history is stable *)
  Theorem res_gen_isolation r k s x : QReach r -> nth_error (q_slots r) k = Some s -> s_conn s = Some x ->
    exists t, Ex (r_s x :: t).
  Proof.
    intros H Ek Ex0. destruct (res_owner r k s x H Ek Ex0) as (z & i & c & Hz & _ & Ei & _ & _ & (_ & _ & _ & _ & As) & _).
    exists (c_t A W Q' c). rewrite <- As. exact (es_proj_exec A W Q' L wb P mr fwd N z i c Hz Ei).
  Qed.

  Theorem res_gen_log r k s x : QReach r -> nth_error (q_slots r) k = Some s -> s_conn s = Some x ->
    (forall m e, nth_error (q_log r) m = Some e -> l_slot e = k -> l_gen e = r_gen x -> nth_error (got (r_s x)) (l_idx e) = Some (l_q e)) /\
    (forall j q, nth_error (got (r_s x)) j = Some q ->
       exists m e, nth_error (q_log r) m = Some e /\ l_slot e = k /\ l_gen e = r_gen x /\ l_idx e = j /\ l_q e = q).
  Proof.
    intros H Ek Ex0. destruct (res_owner r k s x H Ek Ex0) as (z & i & c & Hz & Sz & Ei & Es & Eg & (_ & _ & _ & _ & As) & U).
    pose proof Sz as (_ & _ & _ & _ & Lg). destruct (es_pinv A W Q' L wb P mr fwd N z Hz) as (_ & _ & _ & _ & _ & (G1 & G2 & _)).
    split.
    - intros m e Em Ek' Eg'. destruct (forall2_nth_l _ _ _ m e Lg Em) as ([[i0 j] q] & Ea & (c0 & E0 & H1 & H2 & H3 & H4 & _)).
      assert (i0 = i) by (apply (U i0 c0 E0); congruence). subst i0. rewrite Ei in E0. injection E0 as <-.
      destruct (G1 m i j q Ea) as (c1 & E1 & Eq). rewrite Ei in E1. injection E1 as <-. rewrite H3, H4, <- As. exact Eq.
    - intros j q Eq. rewrite <- As in Eq. destruct (In_nth_error _ _ (G2 i c j q Ei Eq)) as (m & Em).
      destruct (forall2_nth _ _ _ _ _ Lg Em) as (e & Ee & (c0 & E0 & H1 & H2 & H3 & H4 & _)).
      rewrite Ei in E0. injection E0 as <-. exists m, e. split; [exact Ee|]. repeat split; congruence.
  Qed.

  Theorem res_log_prefix r e r' : QStep r e r' -> exists l, q_log r' = q_log r ++ l.
  Proof. destruct 1; cbn [q_log]; eexists; try (symmetry; apply app_nil_r); reflexivity. Qed.

  (** ** ES108: properties stated on runtime data *)
  Definition RProv (r : rst) : Prop :=
    forall m e, nth_error (q_log r) m = Some e ->
      exists g x, l_src e = Some g /\ g < q_next r /\ nth_error (q_reqs r) g = Some x /\ R (l_q e) (view (fwd x)).

  Definition RAMO (r : rst) : Prop :=
    forall m m' e e' g, nth_error (q_log r) m = Some e -> nth_error (q_log r) m' = Some e' ->
      l_src e = Some g -> l_src e' = Some g -> m = m'.

  Definition RIds (r : rst) : Prop :=
    forall m m' e e', nth_error (q_log r) m = Some e -> nth_error (q_log r) m' = Some e' ->
      l_slot e = l_slot e' -> l_gen e = l_gen e' -> l_idx e = l_idx e' -> m = m'.

  Theorem res_ids r : QReach r -> RIds r.
  Proof.
    intros H m m' e e' Em Em' Es Eg Ei. destruct (res_refines r H) as (z & Hz & (_ & _ & _ & _ & Lg)).
    destruct (es_pinv A W Q' L wb P mr fwd N z Hz) as (_ & _ & _ & _ & _ & (_ & _ & Nd)).
    destruct (forall2_nth_l _ _ _ m e Lg Em) as ([[i j] q] & Ea & (c & Ec & H1 & H2 & H3 & _)).
    destruct (forall2_nth_l _ _ _ m' e' Lg Em') as ([[i' j'] q'] & Ea' & (c' & Ec' & H1' & H2' & H3' & _)).
    assert (i = i') by exact (gen_inj A W Q' _ i i' c c' Ec Ec' ltac:(congruence) ltac:(congruence)). subst i'.
    apply (nth_error_in_nodup _ m m' (i, j) Nd); rewrite nth_error_map; [rewrite Ea|rewrite Ea']; cbn; congruence.
  Qed.

  Section Contract.
    Hypotheses (Hf : faithful_tr wb view R P mr) (Hs : accept_stable mr).

    Lemma got_le_reqs z i c : PRe z -> nth_error (cs_of z) i = Some c -> length (got (c_s A W Q' c)) <= length (creqs c).
    Proof.
      intros Hz Ei. pose proof (es_pool_local A W Q Q' L wb view R P mr fwd N Hf Hs z Hz i c Ei) as Lb.
      destruct (es_pinv A W Q' L wb P mr fwd N z Hz) as (_ & Is & _). pose proof (Is i c Ei) as O. unfold Owns in O.
      pose proof (prefix_by_length _ _ _ Lb) as Lgf. rewrite length_map in Lgf. pose proof (Forall2_length' _ _ _ O). lia.
    Qed.

    (** At a commit the connection always knows which request it answers. *)
    Theorem res_src r : QReach r -> Forall (fun e => l_src e <> None) (q_log r).
    Proof.
      induction 1 as [|r e r' H IH Stp0]; [constructor|]. pose proof (QRS r e r' H Stp0) as H'.
      inversion Stp0 as [| | | |
                         |rs n sl lg k g c q s' Ek Sr Gr E1 E2 E3| | |]; subst; cbn [q_log] in *; try exact IH.
      apply Forall_app. split; [exact IH|]. constructor; [|constructor]. cbn [l_src].
      destruct (res_owner _ k (SL g (Some (rmove c s'))) (rmove c s') H') as (z & i & pc & Hz & _ & Ei & _ & _ & (_ & _ & _ & Aq & As) & _);
        [cbn; rewrite nth_upd by exact (nth_some_lt _ _ _ Ek); rewrite Nat.eqb_refl; reflexivity|reflexivity|].
      pose proof (got_le_reqs z i pc Hz Ei) as Le. rewrite Aq, As in Le. cbn in Le. rewrite Gr, length_app in Le. cbn in Le.
      intros Hn. apply nth_error_None in Hn. lia.
    Qed.

    Theorem res_safe r : QReach r -> RProv r /\ RAMO r /\ RIds r.
    Proof.
      intros H. pose proof (res_src r H) as Fs. destruct (res_refines r H) as (z & Hz & (Eq & En & _ & _ & Lg)).
      destruct (es_pool_safe A W Q Q' L wb view R P mr fwd N Hf Hs z Hz) as (_ & _ & _ & _ & _ & Gp & Am).
      split; [|split; [|exact (res_ids r H)]].
      - intros m e Em. destruct (l_src e) as [g|] eqn:Eg; [|exfalso; exact (proj1 (Forall_forall _ _) Fs e (nth_error_In _ _ Em) Eg)].
        destruct (forall2_nth_l _ _ _ m e Lg Em) as ([[i j] q] & Ea & (c & Ec & _ & _ & H3 & H4 & H5)).
        destruct (Gp m i j q Ea) as (c0 & g0 & x & Ec0 & Eg0 & Ex & Rq). rewrite Ec in Ec0. injection Ec0 as <-.
        rewrite (H5 g Eg) in Eg0. injection Eg0 as <-.
        destruct (proj2 (es_ids A W Q' L wb P mr fwd N z Hz) i c j g Ec (H5 g Eg)) as (Lt & _).
        exists g, x. rewrite Eq, En, H4. auto.
      - intros m m' e e' g Em Em' Eg Eg'.
        destruct (forall2_nth_l _ _ _ m e Lg Em) as ([[i j] q] & Ea & (c & Ec & _ & _ & _ & _ & H5)).
        destruct (forall2_nth_l _ _ _ m' e' Lg Em') as ([[i' j'] q'] & Ea' & (c' & Ec' & _ & _ & _ & _ & H5')).
        exact (Am m m' i i' j j' q q' c c' g Ea Ea' Ec Ec' (H5 g Eg) (H5' g Eg')).
    Qed.

    Theorem res_sd (me : list A -> nat) (Hmf : MsgFaithful A W Q' wb P mr me) (Hne : forall w, P w -> wb w <> [])
      r k s x : QReach r -> nth_error (q_slots r) k = Some s -> s_conn s = Some x ->
      exists t, Ex (r_s x :: t) /\
        SmugglingFree (SDH1.ends A W wb (fwds (r_s x))) (recf A W Q' (r_s x :: t)) (recm A W Q' wb me (r_s x :: t)).
    Proof.
      intros H Ek Ex0. destruct (res_owner r k s x H Ek Ex0) as (z & i & c & Hz & _ & Ei & _ & _ & (_ & _ & _ & _ & As) & _).
      exists (c_t A W Q' c). rewrite <- As. split; [exact (es_proj_exec A W Q' L wb P mr fwd N z i c Hz Ei)|].
      exact (es_pool_sd A W Q Q' L wb view R P mr fwd N Hf Hs me Hmf Hne z i c Hz Ei).
    Qed.
  End Contract.

  (** ** ES109: the three parts of [LogOK] *)
  Definition LogSound (z : pst) : Prop :=
    forall m i k q, nth_error (p_log A W Q' L z) m = Some (i, k, q) ->
      exists c, nth_error (cs_of z) i = Some c /\ nth_error (got (c_s A W Q' c)) k = Some q.
  Definition LogComplete (z : pst) : Prop :=
    forall i c k q, nth_error (cs_of z) i = Some c -> nth_error (got (c_s A W Q' c)) k = Some q -> In (i, k, q) (p_log A W Q' L z).
  Definition LogUnique (z : pst) : Prop := NoDup (map fst (p_log A W Q' L z)).

  Theorem logok_split z : LogOK A W Q' L z <-> LogSound z /\ LogComplete z /\ LogUnique z.
  Proof. split; intros H; exact H. Qed.

  Theorem compose_provenance_sound z :
    LocalBoundary A W Q Q' L view R z -> Isolation A W Q' L fwd z -> LogSound z -> GlobalProvenance A W Q Q' L view R fwd z.
  Proof.
    intros Lb Is L1 m i k q Em. destruct (L1 m i k q Em) as (c & Ec & Eq).
    destruct (prefix_nth _ _ _ _ _ (Lb i c Ec) Eq) as (v & Ev & Rv).
    rewrite nth_error_map in Ev. destruct (nth_error (fwds (c_s A W Q' c)) k) as [w|] eqn:Ew; [|discriminate Ev].
    injection Ev as <-. destruct (forall2_nth _ _ _ _ _ (Is i c Ec) Ew) as (g & Eg & _ & x & Ex & ->).
    exists c, g, x. auto.
  Qed.

  Theorem compose_amo_unique z : AssignIntegrity A W Q' L z -> LogUnique z -> GlobalAMO A W Q' L z.
  Proof.
    intros As Nd m m' i i' k k' q q' c c' g Em Em' Ec Ec' Eg Eg'.
    destruct (flat_map_nodup_inj (creqs) _ _ _ _ _ _ _ _ As Ec Ec' Eg Eg') as (Hi & Hk). subst i' k'.
    apply (nth_error_in_nodup _ _ _ (i, k) Nd); rewrite nth_error_map; [rewrite Em|rewrite Em']; reflexivity.
  Qed.

  (** The system-level carrier: on every reachable pool state, each
      connection is SD-safe and has the boundary property, and the pool
      has provenance and at-most-once.  Provenance goes through the
      boundary property (content), not through [SmugglingFree]
      (positions): [ESResWitness.w_sd_not_prov]. *)
  Theorem es_pool_system (Hf : faithful_tr wb view R P mr) (Hs : accept_stable mr)
    (me : list A -> nat) (Hmf : MsgFaithful A W Q' wb P mr me) (Hne : forall w, P w -> wb w <> []) z : PRe z ->
    (forall i c, nth_error (cs_of z) i = Some c ->
       SmugglingFree (SDH1.ends A W wb (fwds (c_s A W Q' c))) (recf A W Q' (c_s A W Q' c :: c_t A W Q' c))
                     (recm A W Q' wb me (c_s A W Q' c :: c_t A W Q' c)) /\
       prefix_by R (got (c_s A W Q' c)) (map view (fwds (c_s A W Q' c)))) /\
    GlobalProvenance A W Q Q' L view R fwd z /\ GlobalAMO A W Q' L z.
  Proof.
    intros Hz. destruct (es_pool_safe A W Q Q' L wb view R P mr fwd N Hf Hs z Hz) as (Lb & _ & _ & _ & _ & Gp & Am).
    split; [|split; [exact Gp|exact Am]]. intros i c Ei.
    split; [exact (es_pool_sd A W Q Q' L wb view R P mr fwd N Hf Hs me Hmf Hne z i c Hz Ei)|exact (Lb i c Ei)].
  Qed.
End Res.
