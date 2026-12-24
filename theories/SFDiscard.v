(** * SD256 (file SFDiscard): consumed, processed and discarded bytes on HS

    SD-II-F (docs/sd-ii-f-v1.md), SDII-F30, SDII-F31.  The PAIR model of
    [SFOrigin] records what a reader consumed and nothing else, so a
    discard there can only be read off a reader that stops (SDII-F30: the
    last read of a run is not a close).  HS's executions record more: a
    commit ([KS_commit]) processes the bytes from where it began to where
    it ended ([HSObs.o_starts], [k_ends]); an abandon ([KS_abandon])
    consumes bytes without committing them, on an open connection, and
    only after the request in flight has been answered; a close or an
    abort ([KS_close], [KS_abort]) consumes nothing.

    SD256-A, [o_account]: on every reachable execution the commits are
    ordered and disjoint, lie below the consumption pointer, and the
    consumed bytes are the processed bytes plus [k_skip] bytes that only
    [KS_abandon] counts ([skip_by_abandon]).  So "consumed and not
    processed" is not a set difference here: every such byte is the
    object of an explicit event.  [close_consumes_nothing]: closing does
    not consume, so HS has no "consume, then drop at close"; the bytes left
    at a close are simply unread.  The terminal discard of [SCPair.be_close]
    has no HS counterpart, and whether such a discard is harmless cannot be
    decided from HS's events (SD256-C).

    [ProcOrigin] (SDII-F31) is stated on the processed spans and the
    writes only: each commit processed bytes of one write, and distinct
    commits processed distinct writes.  It mentions no start or anchor.
    [KConsOrigin] is the same condition on the spans [HSKeep.kpi]
    reconstructs from the ends.

    SD256-B, [o_bad_compare]: HS-IV-C2's witness [HSObs.o_bad] (answer the
    first request, abandon its bytes, commit the second): SD 1.0 fails on
    [kpi] and holds on [opi]; the consumption origin on [kpi]'s spans fails
    (its read has two sources); the processing origin holds (the one
    commit processed write 1 only); the abandoned bytes are those of write
    0, on an open connection, and no commit processed them.  What HS does
    not record: which bytes the answer to request 0 was based on (HS-F53:
    the head stage is an abstract marker).

    No new axioms. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes SDCorrespondence SDSyntax SDGeneric SDGenericH1 SDTrans HSDomain HSExec HSConn HSKeep HSObs.
From FvHttp Require SFOrigin.
Import ListNotations.

(** ** Spans and their sources *)
Definition ssrc (cs : list nat) (a b : nat) : list nat :=
  filter (fun i => SFOrigin.ovl (prev cs i) (nth i cs 0) a b) (seq 0 (length cs)).

Definition SpanOrigin (cs : list nat) (sp : list (nat * nat)) : Prop :=
  (forall j, j < length sp -> exists i, ssrc cs (fst (nth j sp (0, 0))) (snd (nth j sp (0, 0))) = [i]) /\
  (forall j k i, j < length sp -> k < length sp ->
     ssrc cs (fst (nth j sp (0, 0))) (snd (nth j sp (0, 0))) = [i] ->
     ssrc cs (fst (nth k sp (0, 0))) (snd (nth k sp (0, 0))) = [i] -> j = k).

(** The processed spans: commit [j] from where it began to where it ended. *)
Definition ospans (o : ost) : list (nat * nat) := combine (o_starts o) (k_ends (o_k o)).
(** The spans [kpi] reconstructs: from the previous end. *)
Definition kspans (s : kst) : list (nat * nat) :=
  map (fun j => (prev (k_ends s) j, nth j (k_ends s) 0)) (seq 0 (length (k_ends s))).

Definition ProcOrigin (ws : list bytes) (o : ost) : Prop := SpanOrigin (xc ws) (ospans o).
Definition KConsOrigin (ws : list bytes) (o : ost) : Prop := SpanOrigin (xc ws) (kspans (o_k o)).

(** ** SD256-A: accounting *)
Fixpoint chain (lo : nat) (sp : list (nat * nat)) (hi : nat) : Prop :=
  match sp with [] => lo <= hi | (a, b) :: r => lo <= a /\ a <= b /\ chain b r hi end.

Lemma chain_le lo sp : forall hi hi', chain lo sp hi -> hi <= hi' -> chain lo sp hi'.
Proof.
  revert lo. induction sp as [|[a b] r IH]; intros lo hi hi' C L; cbn in *; [lia|].
  destruct C as (A & B & C). split; [exact A|split; [exact B|exact (IH b hi hi' C L)]].
Qed.

Lemma chain_snoc lo sp : forall hi a b, chain lo sp hi -> hi <= a -> a <= b -> chain lo (sp ++ [(a, b)]) b.
Proof.
  revert lo. induction sp as [|[x y] r IH]; intros lo hi a b C L1 L2; cbn in *.
  - split; [lia|split; [lia|lia]].
  - destruct C as (A & B & C). split; [exact A|split; [exact B|exact (IH y hi a b C L1 L2)]].
Qed.

Lemma combine_snoc {A B} (a : list A) (b : list B) x y : length a = length b ->
  combine (a ++ [x]) (b ++ [y]) = combine a b ++ [(x, y)].
Proof.
  revert b. induction a as [|u a IH]; intros [|v b] L; cbn in *; try discriminate; [reflexivity|].
  rewrite IH by lia. reflexivity.
Qed.

Definition plen (sp : list (nat * nat)) : nat := list_sum (map (fun p => snd p - fst p) sp).

Definition OAccount (o : ost) : Prop :=
  length (o_starts o) = length (k_ends (o_k o)) /\
  chain 0 (ospans o) (k_pos (o_k o)) /\
  plen (ospans o) + k_skip (o_k o) = k_pos (o_k o).

Lemma kstep_other_pos strict ws R s e s' : (forall m, e <> KCommit m) -> KStep strict ws R s e s' ->
  k_pos s <= k_pos s' /\ k_pos s' - k_pos s = k_skip s' - k_skip s /\ k_skip s <= k_skip s'.
Proof.
  intros Hne Hst.
  destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 Ho Eh Lp
                  |s1 m rest Ho Eh Hsk HRc|s1 i Ho Ei Lf|s1 i Ho Ei Lf
                  |s1 n Ho Ef Ln L|s1 Ho|s1]; cbn [k_pos k_skip]; try lia.
  exfalso. exact (Hne m eq_refl).
Qed.

Theorem o_account strict ws R o : OReach strict ws R o -> OAccount o.
Proof.
  intros HR. induction HR as [o0 Hi|o0 e o' HR IH Hst].
  - destruct Hi as (Hk & Hs). destruct o0 as [k0 st0]. cbn [o_k o_starts] in *. unfold KInit in Hk. subst.
    unfold OAccount, ospans. cbn. split; [reflexivity|split; [lia|reflexivity]].
  - destruct IH as (L & C & P). destruct Hst as [o1 m rest Ho Eh Hsk HRc|o1 e' s' Hne Hk].
    + unfold OAccount, ospans in *. cbn [o_k o_starts k_ends k_pos k_skip] in *.
      rewrite combine_snoc by exact L. split; [rewrite !length_app; cbn; lia|split].
      * apply (chain_snoc _ _ (k_pos (o_k o1))); [exact C|lia|lia].
      * unfold plen in *. rewrite map_app, list_sum_app. cbn. lia.
    + pose proof (kstep_ends_other strict ws R _ _ _ Hne Hk) as Ee. pose proof (kstep_other_pos strict ws R _ _ _ Hne Hk) as (Q1 & Q2 & Q3).
      unfold OAccount, ospans in *. cbn [o_k o_starts] in *. rewrite Ee. split; [exact L|split].
      * apply (chain_le _ _ (k_pos (o_k o1))); [exact C|exact Q1].
      * lia.
Qed.

(** Only [KS_abandon] consumes without committing, on an open connection,
    after the request in flight was answered. *)
Theorem skip_by_abandon strict ws R s e s' : KStep strict ws R s e s' -> k_skip s' <> k_skip s ->
  exists n, e = KAbandon n /\ k_open s = true /\ k_fin s = S (length (k_ends s)) /\ k_skip s' = k_skip s + n.
Proof.
  intros Hst N.
  destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 Ho Eh Lp
                  |s1 m rest Ho Eh Hsk HRc|s1 i Ho Ei Lf|s1 i Ho Ei Lf
                  |s1 n Ho Ef Ln L|s1 Ho|s1]; cbn [k_skip] in N; try (exfalso; exact (N eq_refl)).
  exists n. split; [reflexivity|split; [exact Ho|split; [exact Ef|reflexivity]]].
Qed.

Theorem close_consumes_nothing strict ws R s e s' : KStep strict ws R s e s' -> (e = KClose \/ e = KAbort) ->
  k_pos s' = k_pos s /\ k_skip s' = k_skip s /\ k_open s' = false.
Proof.
  intros Hst E.
  destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 Ho Eh Lp
                  |s1 m rest Ho Eh Hsk HRc|s1 i Ho Ei Lf|s1 i Ho Ei Lf
                  |s1 n Ho Ef Ln L|s1 Ho|s1]; destruct E as [E|E]; try discriminate E; cbn; auto.
Qed.

(** ** SD256-B: the two observations of HS-IV-C2's witness *)
Lemma ospans_bad : ospans o_bad = [(kg, kL)].
Proof. reflexivity. Qed.

Lemma kspans_bad : kspans (o_k o_bad) = [(0, kL)].
Proof. reflexivity. Qed.

Theorem o_bad_compare :
  ~ HopSI (kpi ws1 (o_k o_bad)) /\ HopSI (opi ws1 o_bad) /\
  ~ KConsOrigin ws1 o_bad /\ ProcOrigin ws1 o_bad /\
  ssrc (xc ws1) 0 kL = [0; 1] /\ ssrc (xc ws1) kg kL = [1] /\
  k_open (o_k o_bad) = true /\ k_skip (o_k o_bad) = kg /\ prev (xc ws1) 1 = kg /\
  (forall u, u < kg -> ~ exists j, j < length (ospans o_bad) /\ fst (nth j (ospans o_bad) (0, 0)) <= u < snd (nth j (ospans o_bad) (0, 0))).
Proof.
  pose proof kg_pos as Lg. pose proof kL_kg as Ekl.
  assert (S0 : ssrc (xc ws1) 0 kL = [0; 1]).
  { rewrite xc_ws1. unfold ssrc, SFOrigin.ovl. cbn [length seq filter prev nth].
    rewrite (Nat.min_l kg kL) by lia. rewrite (Nat.max_l kg 0) by lia. rewrite Nat.min_id, Nat.max_id.
    destruct (Nat.ltb_spec 0 kg), (Nat.ltb_spec kg kL); try lia. reflexivity. }
  assert (S1 : ssrc (xc ws1) kg kL = [1]).
  { rewrite xc_ws1. unfold ssrc, SFOrigin.ovl. cbn [length seq filter prev nth].
    rewrite (Nat.min_l kg kL) by lia. rewrite (Nat.max_r 0 kg) by lia. rewrite Nat.min_id, Nat.max_id.
    destruct (Nat.ltb_spec kg kg), (Nat.ltb_spec kg kL); try lia. reflexivity. }
  split; [exact kpi_bad_violates|]. split; [exact (proj1 opi_bad_sound)|]. split; [|split; [|split; [exact S0|split; [exact S1|]]]].
  - intros [H _]. destruct (H 0) as (i & E); [rewrite kspans_bad; cbn; lia|]. rewrite kspans_bad in E. cbn [nth fst snd] in E.
    rewrite S0 in E. discriminate E.
  - split.
    + intros j Lj. rewrite ospans_bad in Lj |- *. cbn in Lj. destruct j as [|j]; [|lia]. exists 1. exact S1.
    + intros j k i Lj Lk _ _. rewrite ospans_bad in Lj, Lk. cbn in Lj, Lk. lia.
  - split; [reflexivity|]. split; [reflexivity|]. split; [rewrite xc_ws1; reflexivity|].
    intros u Lu (j & Lj & A & B). rewrite ospans_bad in Lj, A. cbn in Lj. destruct j as [|j]; [cbn [nth fst] in A; lia|cbn [length] in Lj; lia].
Qed.
