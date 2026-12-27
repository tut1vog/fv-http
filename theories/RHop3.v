(** * SD-II-R-III (R51–R60): the candidate with observation completeness

    The review of #750 accepted the structure "per-hop consistency plus a
    forwarding association" and found that a missing relay record made a
    mismatch disappear ([RHop2Ex.n2_swap_unrecorded], F158).  Here:

    - The proxy's records say what it did, each from its own processing
      step (F160): [fq] it built upstream request [k] for client request
      [a]; [fo] it built upstream request [k] on its own (a revalidation,
      or the writer of a single connection); [fr] it committed the
      responses it took for [k] to client transaction [a], one by one;
      [fl] it answered [a] itself (a cache hit, a local error).
    - [fqc] and [frc] say whether the forwarding and the response-source
      records are complete.  Completeness is an observation claim, not a
      consequence of correct forwarding: a record that claims to be
      complete and leaves an upstream request or a client response without
      a source is ill-formed ([WF3]).
    - [Cons3] holds only determinate conflicts, judged on what is
      recorded, so a recorded mismatch is a violation even when records are
      incomplete; [Complete3] (every writer known, both records complete)
      separates Safe from Gap.  Four verdicts, pairwise disjoint
      ([verdicts3_disjoint]).
    - F161: one upstream request may serve several client requests (a
      shared fetch) and one client request may be forwarded several times
      (a retry); the uniqueness of [RHop2.FwdC] is dropped from the core.
    - F159: [e2e3] starts from the responses a client actually took: each
      is the relay of the upstream response of the same position, which
      the origin wrote for the request forwarded from that client request,
      and the origin read or was reading that request ([Proc]).
    - R57–R60: a single connection with other components is the special
      case [single]; the four verdicts coincide with those of
      [RHccI.HCCIx] ([single_verdicts]).
    - F162: the request event predicates on [HCCI] ([hcci_no_start_inside],
      [hcci_no_straddles], [hcci_no_two_in_one]). *)
From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require Import RHccI.
From FvHttp Require H1Joint SMCore SLHist SNSource RHcc.
Import ListNotations.

(** ** The request event predicates on the instance-level candidate *)
Lemma aligned_no_straddles l x r : H1Joint.Excl l -> SMCore.NonEmptyReads l -> RHcc.Aligned x l -> RHcc.Aligned r l -> ~ SNSource.Straddles x r.
Proof.
  intros Ex Ne Ax Ar (j & k & Lj & Lk & A & B). destruct (Ar j Lj) as (Lr & Er). destruct (Ax k Lk) as (Lx & Ek).
  rewrite Er in A, B. rewrite Ek in A, B.
  destruct (Nat.lt_trichotomy k j) as [C|[C|C]]; [pose proof (Ex k j C Lr); pose proof (Ne k Lx); lia|subst; lia|pose proof (Ex j k C Lx); lia].
Qed.

Lemma aligned_self (l : list span) : RHcc.Aligned l l.
Proof. intros j L. split; [exact L|reflexivity]. Qed.

Section Ev.
  Context {V : Type} (ok : V -> V -> Prop).

  Lemma hcci_spans (o : @iobs V) w H : iw o = Some w -> CompatWI o H -> map fst w = map isp H.
  Proof. intros Ew (W & _). exact (proj1 (W w Ew)). Qed.

  Theorem hcci_no_start_inside (o : @iobs V) w : iw o = Some w -> HCCI ok o -> ~ SLHist.StartInside (map fst w) (map fst (ir o)).
  Proof.
    intros Ew (H & (Ex & Ne) & W & R). rewrite (hcci_spans o w H Ew W).
    exact (RHcc.aligned_no_start_inside _ _ _ Ex Ne (aligned_self _) (readsI_aligned ok o H R)).
  Qed.

  Theorem hcci_no_straddles (o : @iobs V) w : iw o = Some w -> HCCI ok o -> ~ SNSource.Straddles (map fst w) (map fst (ir o)).
  Proof.
    intros Ew (H & (Ex & Ne) & W & R). rewrite (hcci_spans o w H Ew W).
    exact (aligned_no_straddles _ _ _ Ex Ne (aligned_self _) (readsI_aligned ok o H R)).
  Qed.

  Theorem hcci_no_two_in_one (o : @iobs V) w : iw o = Some w -> HCCI ok o -> ~ SLHist.TwoInOne (map fst w) (map fst (ir o)).
  Proof.
    intros Ew (H & (Ex & Ne) & W & R). rewrite (hcci_spans o w H Ew W).
    exact (RHcc.aligned_no_two_in_one _ _ _ Ex Ne (aligned_self _) (readsI_aligned ok o H R)).
  Qed.
End Ev.

Section Hop3.
  Context {V : Type} (ok1 ok2 fwdok : V -> V -> Prop).

  Record hop3 := Hop3 {
    cs : list (@iobs V * list cobs); up : @iobs V; ux : list cobs;
    fq : list ((nat * nat) * nat); fo : list nat; fr : list ((nat * nat) * nat); fl : list (nat * nat);
    fqc : bool; frc : bool }.

  Definition wof (o : @iobs V) : list (span * V) := match iw o with Some w => w | None => [] end.
  Definition pval (e : hop3) (k : nat) : option V := option_map snd (nth_error (wof (up e)) k).

  (** The origin read request [k] (interval [sp]), or was reading it when
      it answered (an early response). *)
  Definition Proc (o : @iobs V) (k : nat) (sp : span) : Prop :=
    (exists v, nth_error (ir o) k = Some (sp, v)) \/ (k = length (ir o) /\ exists p, ip o = Some p /\ fst p = fst sp).

  (** Observation well-formedness, completeness claims included. *)
  Definition WF3 (e : hop3) : Prop :=
    (forall c o xs, nth_error (cs e) c = Some (o, xs) -> XObsWF o xs) /\ XObsWF (up e) (ux e) /\
    (fqc e = true -> forall k, k < length (wof (up e)) -> In k (fo e) \/ exists a, In (a, k) (fq e)) /\
    (frc e = true -> forall c i o xs, nth_error (cs e) c = Some (o, xs) -> inst_at (ig o) i <> [] ->
       (exists k, In ((c, i), k) (fr e)) \/ In (c, i) (fl e)).

  (** Determinate consistency: what is recorded agrees.  A relay without
      a forwarding record is a conflict only when the forwarding record is
      claimed complete (F164): a missing entry of an incomplete record is
      missing evidence, not evidence that the forwarding did not happen. *)
  Definition Cons3 (e : hop3) : Prop :=
    (forall c o xs, nth_error (cs e) c = Some (o, xs) -> HCCIx ok1 o xs) /\ HCCIx ok2 (up e) (ux e) /\
    (forall c i k o xs v v', In ((c, i), k) (fq e) -> nth_error (cs e) c = Some (o, xs) ->
       option_map snd (nth_error (wof o) i) = Some v -> pval e k = Some v' -> fwdok v v') /\
    (forall a k, In (a, k) (fr e) -> fqc e = true -> In (a, k) (fq e)) /\
    (forall c i k o xs, In ((c, i), k) (fr e) -> nth_error (cs e) c = Some (o, xs) ->
       length (inst_at (ig o) i) = length (recs_at (ic (up e)) k)) /\
    (forall a k, In (a, k) (fr e) -> ~ In a (fl e)) /\
    (forall a k sp v, In (a, k) (fr e) -> nth_error (wof (up e)) k = Some (sp, v) -> Proc (up e) k sp).

  Definition Complete3 (e : hop3) : Prop :=
    (forall c o xs, nth_error (cs e) c = Some (o, xs) -> exists w, iw o = Some w) /\
    (exists w, iw (up e) = Some w) /\ fqc e = true /\ frc e = true.

  Definition Safe3 e : Prop := WF3 e /\ Complete3 e /\ Cons3 e.
  Definition Viol3 e : Prop := WF3 e /\ ~ Cons3 e.
  Definition Gap3 e : Prop := WF3 e /\ ~ Complete3 e /\ Cons3 e.
  Definition Ill3 e : Prop := ~ WF3 e.

  Theorem verdicts3_disjoint e :
    ~ (Safe3 e /\ Viol3 e) /\ ~ (Safe3 e /\ Gap3 e) /\ ~ (Viol3 e /\ Gap3 e) /\ ~ (Ill3 e /\ (Safe3 e \/ Viol3 e \/ Gap3 e)).
  Proof.
    split; [intros ((_ & _ & C) & (_ & N)); exact (N C)|].
    split; [intros ((_ & K & _) & (_ & N & _)); exact (N K)|].
    split; [intros ((_ & N) & (_ & _ & C)); exact (N C)|].
    intros (I & [(W & _)|[(W & _)|(W & _)]]); exact (I W).
  Qed.

  (** ** F159: the end-to-end guarantee from what the client took *)
  Lemma prefix_nth (a b : list span) n s : Prefix a b -> nth_error a n = Some s -> nth_error b n = Some s.
  Proof.
    unfold Prefix. intros P N. assert (L : n < length a) by (apply nth_error_Some; rewrite N; discriminate).
    rewrite <- (firstn_skipn (length a) b), P, nth_error_app1 by exact L. exact N.
  Qed.

  Lemma hccix_recs {W} (ok : W -> W -> Prop) (o : @iobs W) xs i n s : HCCIx ok o xs -> nth_error (recs_at (ic o) i) n = Some s ->
    nth_error (inst_at (ig o) i) n = Some s.
  Proof.
    intros (H & _ & (_ & Cp & _) & (_ & _ & G) & _) N.
    assert (Ne : recs_at (ic o) i <> []) by (intros E; rewrite E in N; destruct n; discriminate).
    rewrite (G i). exact (prefix_nth _ _ _ _ (proj2 (Cp i Ne)) N).
  Qed.

  Lemma nth_in_inst g k n s : nth_error (inst_at g k) n = Some s -> In (s, Some k) g.
  Proof.
    intros N. apply nth_error_In in N. unfold inst_at in N. apply in_map_iff in N as ((s', a) & E & I). cbn in E. subst s'.
    apply filter_In in I as (I & B). destruct a as [k'|]; [|discriminate]. apply Nat.eqb_eq in B. subst k'. exact I.
  Qed.

  Theorem e2e3 e : Cons3 e -> forall c i k o xs n s,
    In ((c, i), k) (fr e) -> nth_error (cs e) c = Some (o, xs) -> nth_error (recs_at (ic o) i) n = Some s ->
    exists s', nth_error (recs_at (ic (up e)) k) n = Some s' /\ In (s', Some k) (ig (up e)) /\ (fqc e = true -> In ((c, i), k) (fq e)) /\
      (forall sp v, nth_error (wof (up e)) k = Some (sp, v) -> Proc (up e) k sp).
  Proof.
    intros (Cc & Cu & _ & Rq & Rn & _ & Rp) c i k o xs n s I Nc N.
    pose proof (hccix_recs ok1 o xs i n s (Cc c o xs Nc) N) as Ni.
    assert (L : n < length (recs_at (ic (up e)) k)).
    { rewrite <- (Rn c i k o xs I Nc). apply nth_error_Some. rewrite Ni. discriminate. }
    destruct (nth_error (recs_at (ic (up e)) k) n) as [s'|] eqn:Ns; [|apply nth_error_None in Ns; lia].
    exists s'. split; [reflexivity|]. split; [exact (nth_in_inst _ _ _ _ (hccix_recs ok2 _ _ k n s' Cu Ns))|].
    split; [exact (Rq _ _ I)|]. intros sp v Nw. exact (Rp _ _ sp v I Nw).
  Qed.

  (** F165: with the proxy's upstream messages known, the request [k] the
      client's response is relayed from was written, and the origin read
      it or was reading it.  What Rocq derives stops at positions: that the
      octets of [s] carry the content of [s'] is the record [fr] itself,
      whose truth is IV's obligation. *)
  Lemma hccix_written {W} (ok : W -> W -> Prop) (o : @iobs W) xs w k n s : HCCIx ok o xs -> iw o = Some w ->
    nth_error (recs_at (ic o) k) n = Some s -> exists sp v, nth_error w k = Some (sp, v).
  Proof.
    intros (H & _ & (Cw & Cp & _) & _) Ew N.
    assert (Ne : recs_at (ic o) k <> []) by (intros E; rewrite E in N; destruct n; discriminate).
    destruct (Cp k Ne) as (L & _). destruct (Cw w Ew) as (Ef & _).
    assert (Lw : length w = length H) by (rewrite <- (length_map fst w), Ef, length_map; reflexivity).
    destruct (nth_error w k) as [(sp, v)|] eqn:Nw; [exists sp, v; reflexivity|apply nth_error_None in Nw; lia].
  Qed.

  Theorem e2e3_proc e w : Cons3 e -> iw (up e) = Some w -> forall c i k o xs n s,
    In ((c, i), k) (fr e) -> nth_error (cs e) c = Some (o, xs) -> nth_error (recs_at (ic o) i) n = Some s ->
    exists s' sp v, nth_error (recs_at (ic (up e)) k) n = Some s' /\ In (s', Some k) (ig (up e)) /\
      nth_error w k = Some (sp, v) /\ Proc (up e) k sp.
  Proof.
    intros C Ew c i k o xs n s I Nc N.
    destruct (e2e3 e C c i k o xs n s I Nc N) as (s' & Ns & G & _ & P).
    destruct C as (_ & Cu & _).
    destruct (hccix_written ok2 _ _ w k n s' Cu Ew Ns) as (sp & v & Nw).
    exists s', sp, v. split; [exact Ns|]. split; [exact G|]. split; [exact Nw|].
    apply (P sp v). unfold wof. rewrite Ew. exact Nw.
  Qed.

  (** F167: from an event predicate to the unified verdict.  The step from
      [~ HCCI] to [Viol3] needs the observation to be well formed, which
      the historical facts do not give by themselves. *)
  Lemma hccix_hcci {W} (ok : W -> W -> Prop) o xs : HCCIx ok o xs -> HCCI ok o.
  Proof. induction xs as [|x xs IH]; intros X; [apply hccix_nil; exact X|exact (IH (hccix_mono ok o x xs X))]. Qed.

  Theorem up_not_hcci_viol e : WF3 e -> ~ HCCI ok2 (up e) -> Viol3 e.
  Proof. intros W N. split; [exact W|]. intros (_ & Cu & _). exact (N (hccix_hcci ok2 _ _ Cu)). Qed.

  Theorem client_not_hcci_viol e c o xs : WF3 e -> nth_error (cs e) c = Some (o, xs) -> ~ HCCI ok1 o -> Viol3 e.
  Proof. intros W Nc N. split; [exact W|]. intros (Cc & _). exact (N (hccix_hcci ok1 _ _ (Cc c o xs Nc))). Qed.

  (** A recorded relay mismatch is a violation whatever the relay record's
      completeness, once the forwarding record is claimed complete. *)
  Theorem relay_unforwarded e a k : WF3 e -> fqc e = true -> In (a, k) (fr e) -> ~ In (a, k) (fq e) -> Viol3 e.
  Proof. intros W Q I N. split; [exact W|]. intros (_ & _ & _ & Rq & _). exact (N (Rq a k I Q)). Qed.

  (** ** R57–R60: one connection is the special case *)
  Definition single (o : @iobs V) (xs : list cobs) : hop3 := Hop3 [] o xs [] (seq 0 (length (wof o))) [] [] true true.

  Lemma single_wf o xs : WF3 (single o xs) <-> XObsWF o xs.
  Proof.
    split; [intros (_ & X & _); exact X|]. intros X. split; [intros [|c] ? ? N; discriminate N|split; [exact X|split]].
    - intros _ k L. left. cbn in L |- *. apply in_seq. lia.
    - intros _ [|c] ? ? ? N; discriminate N.
  Qed.

  Lemma single_cons o xs : Cons3 (single o xs) <-> HCCIx ok2 o xs.
  Proof.
    split; [intros (_ & C & _); exact C|]. intros C. split; [intros [|c] ? ? N; discriminate N|split; [exact C|]].
    split; [intros c i k ? ? ? ? []|split; [intros a k []|split; [intros c i k ? ? []|split; [intros a k []|intros a k sp v []]]]].
  Qed.

  Lemma single_complete o xs : Complete3 (single o xs) <-> exists w, iw o = Some w.
  Proof.
    split; [intros (_ & E & _); exact E|]. intros E. split; [intros [|c] ? ? N; discriminate N|split; [exact E|split; reflexivity]].
  Qed.

  Theorem single_verdicts o xs :
    (Safe3 (single o xs) <-> XSafe ok2 o xs) /\ (Viol3 (single o xs) <-> XViol ok2 o xs) /\
    (Gap3 (single o xs) <-> XGap ok2 o xs) /\ (Ill3 (single o xs) <-> XIll o xs).
  Proof.
    split; [|split; [|split]].
    - unfold Safe3, XSafe. rewrite single_wf, single_complete, single_cons. tauto.
    - unfold Viol3, XViol. rewrite single_wf, single_cons. tauto.
    - unfold Gap3, XGap. rewrite single_wf, single_complete, single_cons.
      split; [intros (W & N & C); split; [exact W|split; [destruct (iw o) as [w|]; [exfalso; apply N; exists w; reflexivity|reflexivity]|exact C]]|].
      intros (W & N & C). split; [exact W|split; [intros (w & E); rewrite N in E; discriminate E|exact C]].
    - unfold Ill3, XIll. rewrite single_wf. tauto.
  Qed.

  (** F167: the event predicates of the strict units reach the unified
      verdict on a well-formed observation with the writer known. *)
  Theorem single_start_inside_viol o xs w : iw o = Some w -> XObsWF o xs ->
    SLHist.StartInside (map fst w) (map fst (ir o)) -> Viol3 (single o xs).
  Proof.
    intros Ew X S. apply up_not_hcci_viol; [apply single_wf; exact X|]. intros Hc.
    exact (hcci_no_start_inside ok2 o w Ew Hc S).
  Qed.

  Theorem single_two_in_one_viol o xs w : iw o = Some w -> XObsWF o xs ->
    SLHist.TwoInOne (map fst w) (map fst (ir o)) -> Viol3 (single o xs).
  Proof.
    intros Ew X S. apply up_not_hcci_viol; [apply single_wf; exact X|]. intros Hc.
    exact (hcci_no_two_in_one ok2 o w Ew Hc S).
  Qed.
End Hop3.
