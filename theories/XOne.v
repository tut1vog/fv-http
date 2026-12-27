(** * SD-II-T-II: HCC-X1, the cross-version candidate with message instances (T21-T23, T31, T37)

    HCC-X0 ([XCand], [XStream]) compares, per correlation key, the views
    of the messages two sides recorded; it drops which message instance a
    side took, so two histories that exchange two responses of the same
    content give one observation ([XInst.x0_instance_gap]), and a
    changed content cannot be told from a misattribution
    ([XInst.misattributed_ambiguous]).  It also drops the lifecycle
    ([XRun.x0_lifecycle_gap]) and accepts a mirrored side ([XH2.hf_safe]).

    HCC-X1 keeps four things apart for every message (T22):

    - generation: the writer's record of the instance, its identity [i]
      and the key [k] of the exchange it wrote it for ([w]);
    - delivery: the instance the reader actually took, [src] ([None]
      when there is no evidence of it: no transport stream, no position);
    - attribution: the key the reader gave it to ([r]'s key);
    - content: each side's view of it.

    The instance identity is the writer's, never the reader's
    attribution: the reader's [src] is evidence of delivery (on HTTP/2
    and HTTP/3 the stream and position it arrived on, on HTTP/1.1 its
    position on the connection), checked against the writer's record of
    which exchange the instance belongs to.  A correct attribution is not
    derived from the identity: it is a comparison of the reader's key with
    the writer's key for the instance delivered.

    Per side and per key, a lifecycle record for each direction: still
    going, ended (END_STREAM, framing complete), aborted (reset,
    cancellation, connection abort) (T31).  Each side's record carries
    its origin: from HF, an external input, or mirrored from the other
    side (T25-T28); a mirrored side never makes a safe verdict.

    Verdicts (T37): [Ill] for an ill-formed observation, [Viol] for a
    well-formed one with a conflict, [Gap] for a consistent one that is
    incomplete, [Safe] otherwise.  [PrefixOK] is a consistent observation
    whose evidence is complete for every recorded message and whose
    exchanges may still be going: safe up to now, not a completed
    exchange ([prefix_not_safe]). *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.

Inductive st := Going | Ended | Aborted.
Inductive origin := FromHF | External | Mirrored.

Definition closed (s : st) : bool := match s with Going => false | _ => true end.

Lemma lookup_in (l : list (nat * st)) k s : match find (fun x => Nat.eqb (fst x) k) l with Some x => Some (snd x) | None => None end = Some s -> In (k, s) l.
Proof.
  induction l as [|[k1 s1] l IH]; cbn; [discriminate|]. destruct (Nat.eqb k1 k) eqn:E.
  - intros X. injection X as <-. apply Nat.eqb_eq in E. subst. left. reflexivity.
  - intros X. right. exact (IH X).
Qed.

Section X1.
  Context {V : Type} (ok : V -> V -> Prop) (full : V -> Prop) (final : V -> bool).

  (** One direction: the writer's instances [(i, k, v)], the reader's
      records [(k, src, v)]. *)
  Record dir := Dir { w : list (nat * nat * V); r : list (nat * option nat * V) }.

  Record obs := Obs {
    rqs : dir;                      (* requests: client writes, server reads *)
    rsp : dir;                      (* responses: server writes, client reads *)
    cq : list (nat * st);           (* client: request sending *)
    cr : list (nat * st);           (* client: response receiving *)
    sq : list (nat * st);           (* server: request reading *)
    sr : list (nat * st);           (* server: response writing *)
    pc : origin; ps : origin }.

  Definition wid (x : nat * nat * V) := fst (fst x).
  Definition wkey (x : nat * nat * V) := snd (fst x).
  Definition rkey (x : nat * option nat * V) := fst (fst x).

  Definition lookup (l : list (nat * st)) (k : nat) : option st :=
    match find (fun x => Nat.eqb (fst x) k) l with Some x => Some (snd x) | None => None end.

  (** ** Well-formed: otherwise [Ill]. *)
  Definition DirWF (d : dir) : Prop := NoDup (map wid (w d)).

  Definition StWF (l : list (nat * st)) (keys : list nat) : Prop :=
    NoDup (map fst l) /\ forall k, In k (map fst l) -> In k keys.

  (** A key has at most one final response attributed to it by the
      reader. *)
  Definition OneFinal (o : obs) : Prop :=
    forall a b, In a (r (rsp o)) -> In b (r (rsp o)) -> rkey a = rkey b -> final (snd a) = true -> final (snd b) = true -> a = b.

  Definition WF (o : obs) : Prop :=
    DirWF (rqs o) /\ DirWF (rsp o) /\ OneFinal o /\
    StWF (cq o) (map wkey (w (rqs o))) /\ StWF (cr o) (map wkey (w (rqs o))) /\
    StWF (sq o) (map rkey (r (rqs o))) /\ StWF (sr o) (map rkey (r (rqs o))).

  (** ** Conflicts: otherwise consistent. *)

  (** The reader took instance [i] for key [k]; the writer wrote [i] for
      another key: a misattribution, whatever the contents. *)
  Definition Misattr (d : dir) : Prop :=
    exists k i v j k' v', In (k, Some i, v) (r d) /\ In (j, k', v') (w d) /\ i = j /\ k <> k'.

  (** The reader took instance [i] for the key it was written for, and
      its view disagrees with the writer's: a changed content. *)
  Definition Changed (d : dir) : Prop :=
    exists k i v v', In (k, Some i, v) (r d) /\ In (i, k, v') (w d) /\ ~ ok v' v.

  (** The reader took an instance the writer never wrote. *)
  Definition Unwritten (d : dir) : Prop :=
    exists k i v, In (k, Some i, v) (r d) /\ ~ In i (map wid (w d)).

  (** Without delivery evidence, a view no instance written for the key
      agrees with. *)
  Definition Unmatched (d : dir) : Prop :=
    exists k v, In (k, None, v) (r d) /\ forall i v', In (i, k, v') (w d) -> ~ ok v' v.

  Definition DirConflict (d : dir) : Prop := Misattr d \/ Changed d \/ Unwritten d \/ Unmatched d.

  (** The reader saw the end of a message the writer did not end. *)
  Definition EndConflict (wl rl : list (nat * st)) : Prop :=
    exists k s, lookup rl k = Some Ended /\ lookup wl k = Some s /\ s <> Ended.

  Definition Conflict (o : obs) : Prop :=
    DirConflict (rqs o) \/ DirConflict (rsp o) \/ EndConflict (cq o) (sq o) \/ EndConflict (sr o) (cr o).

  (** ** Complete *)
  Definition Sourced (d : dir) : Prop := forall x, In x (r d) -> snd (fst x) <> None.
  Definition Full (d : dir) : Prop := (forall x, In x (w d) -> full (snd x)) /\ (forall x, In x (r d) -> full (snd x)).
  Definition Indep (o : obs) : Prop := pc o <> Mirrored /\ ps o <> Mirrored.

  (** Evidence complete for what is recorded. *)
  Definition Evidence (o : obs) : Prop :=
    Indep o /\ Sourced (rqs o) /\ Sourced (rsp o) /\ Full (rqs o) /\ Full (rsp o).

  Definition Closed (l : list (nat * st)) (keys : list nat) : Prop :=
    forall k, In k keys -> exists s, lookup l k = Some s /\ closed s = true.

  (** Every exchange the client started is over on both sides, in both
      directions; every request was read or its exchange aborted; every
      exchange whose response was received in full has a final response
      attributed to it. *)
  Definition Finished (o : obs) : Prop :=
    let ks := map wkey (w (rqs o)) in
    Closed (cq o) ks /\ Closed (cr o) ks /\ Closed (sq o) ks /\ Closed (sr o) ks /\
    (forall k, In k ks -> In k (map rkey (r (rqs o))) \/ lookup (sq o) k = Some Aborted) /\
    (forall k, lookup (cr o) k = Some Ended -> exists x, In x (r (rsp o)) /\ rkey x = k /\ final (snd x) = true).

  Definition Complete (o : obs) : Prop := Evidence o /\ Finished o.

  Definition Ill (o : obs) := ~ WF o.
  Definition Viol (o : obs) := WF o /\ Conflict o.
  Definition Gap (o : obs) := WF o /\ ~ Conflict o /\ ~ Complete o.
  Definition Safe (o : obs) := WF o /\ ~ Conflict o /\ Complete o.
  Definition PrefixOK (o : obs) := WF o /\ ~ Conflict o /\ Evidence o.

  Theorem verdicts_disjoint o :
    ~ (Safe o /\ Viol o) /\ ~ (Safe o /\ Gap o) /\ ~ (Safe o /\ Ill o) /\
    ~ (Viol o /\ Gap o) /\ ~ (Viol o /\ Ill o) /\ ~ (Gap o /\ Ill o).
  Proof. unfold Safe, Viol, Gap, Ill. tauto. Qed.

  (** Up to a decision of the conflict and completeness facts, every
      observation has a verdict. *)
  Theorem verdicts_cover o : (WF o \/ ~ WF o) -> (Conflict o \/ ~ Conflict o) -> (Complete o \/ ~ Complete o) ->
    Safe o \/ Viol o \/ Gap o \/ Ill o.
  Proof. unfold Safe, Viol, Gap, Ill. tauto. Qed.

  (** A safe prefix is not a completed exchange: with one exchange still
      going, the verdict is a gap. *)
  Theorem prefix_not_safe o k : PrefixOK o -> In k (map wkey (w (rqs o))) ->
    (lookup (cq o) k = Some Going \/ lookup (cr o) k = Some Going \/ lookup (sq o) k = Some Going \/ lookup (sr o) k = Some Going) ->
    Gap o /\ ~ Safe o.
  Proof.
    intros (W & C & E) K G. assert (N : ~ Complete o).
    { intros (_ & F). unfold Finished in F. cbv zeta in F. destruct F as (C1 & C2 & C3 & C4 & _). destruct G as [G|[G|[G|G]]];
        [destruct (C1 k K) as (s & L & X)|destruct (C2 k K) as (s & L & X)|destruct (C3 k K) as (s & L & X)|destruct (C4 k K) as (s & L & X)];
        rewrite G in L; injection L as <-; discriminate X. }
    split; [exact (conj W (conj C N))|intros (_ & _ & X); exact (N X)].
  Qed.

  (** A mirrored side is never safe (T26, T28). *)
  Theorem mirror_not_safe o : (pc o = Mirrored \/ ps o = Mirrored) -> ~ Safe o.
  Proof. intros M (_ & _ & (E & _)). destruct E as ((P1 & P2) & _). destruct M as [M|M]; [exact (P1 M)|exact (P2 M)]. Qed.

  (** Missing delivery evidence is never safe (T23): the reader's record
      does not say which instance it took. *)
  Theorem unsourced_not_safe o k v : In (k, None, v) (r (rsp o)) -> ~ Safe o.
  Proof. intros I (_ & _ & (E & _)). destruct E as (_ & _ & S & _). exact (S _ I eq_refl). Qed.

  Theorem misattr_viol o : WF o -> Misattr (rsp o) -> Viol o.
  Proof. intros W M. split; [exact W|right; left; left; exact M]. Qed.

  Theorem changed_viol o : WF o -> Changed (rsp o) -> Viol o.
  Proof. intros W M. split; [exact W|right; left; right; left; exact M]. Qed.

  (** One record is not both: a misattribution names another key, a
      change the same key (T24: the two conflicts are told apart). *)
  Theorem misattr_changed_apart d k i v : NoDup (map wid (w d)) -> In (k, Some i, v) (r d) ->
    ~ ((exists k' v', In (i, k', v') (w d) /\ k <> k') /\ (exists v', In (i, k, v') (w d))).
  Proof.
    intros D _ ((k' & v' & I' & N) & (v'' & I'')).
    assert (E : (i, k', v') = (i, k, v'')).
    { revert D I' I''. generalize (w d) as l. intros l. induction l as [|x l IH]; [intros _ []|]. intros D A B. cbn in D. apply NoDup_cons_iff in D. destruct D as (Nx & D).
      destruct A as [A|A], B as [B|B]; [rewrite <- A; exact B| | |exact (IH D A B)]; exfalso; apply Nx.
      - rewrite A. exact (in_map wid _ _ B).
      - rewrite B. exact (in_map wid _ _ A). }
    injection E as E _. exact (N (eq_sym E)).
  Qed.
End X1.

Arguments Dir {V}. Arguments Obs {V}.

(** ** Sufficient conditions, for runs *)
Section Suff.
  Context {V : Type} (ok : V -> V -> Prop) (ok_refl : forall v, ok v v).

  Lemma wid_unique (l : list (nat * nat * V)) i k k' v v' : NoDup (map wid l) -> In (i, k, v) l -> In (i, k', v') l -> k = k' /\ v = v'.
  Proof.
    induction l as [|x l IH]; [intros _ []|]. intros D A B. cbn in D. apply NoDup_cons_iff in D. destruct D as (Nx & D).
    destruct A as [A|A], B as [B|B].
    - rewrite B in A. injection A as E F. split; [exact (eq_sym E)|exact (eq_sym F)].
    - exfalso. apply Nx. rewrite A. exact (in_map wid _ _ B).
    - exfalso. apply Nx. rewrite B. exact (in_map wid _ _ A).
    - exact (IH D A B).
  Qed.

  (** Every reader record names an instance written for the key it was
      given to, with the same view: no conflict in that direction. *)
  Lemma noconf_dir (d : dir) : NoDup (map wid (w d)) ->
    (forall k s v, In (k, s, v) (r d) -> exists i, s = Some i /\ In (i, k, v) (w d)) -> ~ DirConflict ok d.
  Proof.
    intros D H [C|[C|[C|C]]].
    - destruct C as (k & i & v & j & k' & v' & R & W & -> & N). destruct (H _ _ _ R) as (i' & E & W'). injection E as <-.
      destruct (wid_unique _ _ _ _ _ _ D W' W) as (E & _). exact (N E).
    - destruct C as (k & i & v & v' & R & W & N). destruct (H _ _ _ R) as (i' & E & W'). injection E as <-.
      destruct (wid_unique _ _ _ _ _ _ D W' W) as (_ & ->). exact (N (ok_refl _)).
    - destruct C as (k & i & v & R & N). destruct (H _ _ _ R) as (i' & E & W'). injection E as <-. exact (N (in_map wid _ _ W')).
    - destruct C as (k & v & R & _). destruct (H _ _ _ R) as (i' & E & _). discriminate E.
  Qed.

  Lemma noend (wl rl : list (nat * st)) : (forall k, lookup rl k = Some Ended -> lookup wl k = Some Ended) -> ~ EndConflict wl rl.
  Proof. intros H (k & s & R & W & N). rewrite (H k R) in W. injection W as <-. exact (N eq_refl). Qed.

  (** Delivery as written: the reader's records are the writer's
      instances, each given to the key it was written for. *)
  Definition delivered (l : list (nat * nat * V)) : list (nat * option nat * V) := map (fun x => (wkey x, Some (wid x), snd x)) l.

  Lemma delivered_ok l k s v : In (k, s, v) (delivered l) -> exists i, s = Some i /\ In (i, k, v) l.
  Proof.
    unfold delivered. intros I. apply in_map_iff in I as ([[i k'] v'] & E & I). cbn in E. injection E as <- <- <-. exists i. split; [reflexivity|exact I].
  Qed.

  Lemma delivered_sourced l : forall x, In x (delivered l) -> snd (fst x) <> None.
  Proof. unfold delivered. intros x I. apply in_map_iff in I as (y & <- & _). discriminate. Qed.
End Suff.
