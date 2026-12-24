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
    object of an explicit event.  [close_consumes_nothing],
    [close_keeps]: a close or an abort keeps every count; that says nothing
    about what was consumed or abandoned before it.

    SDII-F35, [o_decompose]: delivered = read + delivered and unread; read
    = consumed + read and unconsumed (buffered); consumed = committed +
    abandoned.  SDII-F36: [terminal_abandon]: a reachable execution, in the
    guarded domain as in the other, that answers a request, abandons its
    bytes and closes, with bytes still buffered; [abandoned_stays]: a
    consumed byte no commit processed is processed by no later commit,
    whatever follows; [closed_no_commit]: after a close nothing is
    committed.  These are guarantees about the *commit* spans only.

    [ProcOrigin] (SDII-F31, SDII-F37) is stated on the commit spans and the
    writes only, so it is the byte origin of *committed* requests; it does
    not cover the bytes a head check looked at, what an early answer was
    based on, what an application used, or decisions about requests never
    committed: each commit processed bytes of one write, and distinct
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
From FvHttp Require Import Bytes SDCorrespondence SDSyntax SDGeneric SDGenericH1 SDTrans INVCore HSDomain HSExec HSConn HSRel HSKeep HSObs.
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

(** ** SDII-F35: delivered, read, consumed, committed, abandoned

    On every reachable state: the delivered bytes are the bytes read plus
    the delivered bytes not yet read; the bytes read are the bytes
    consumed plus the bytes read and not yet consumed (buffered); the
    bytes consumed are the committed bytes plus the abandoned ones
    ([o_account]).  A close or an abort keeps every one of these counts:
    it says nothing about what was consumed or abandoned before it. *)
Theorem o_decompose strict ws R o : OReach strict ws R o ->
  let s := o_k o in
  k_deliv s = k_read s + (k_deliv s - k_read s) /\
  k_read s = k_pos s + (k_read s - k_pos s) /\
  k_pos s = plen (ospans o) + k_skip s /\
  k_pos s <= k_read s /\ k_read s <= k_deliv s /\ k_deliv s <= k_sent s.
Proof.
  intros HR s. pose proof (k_ord strict ws R (o_k o) (oreach_kreach strict ws R o HR)) as (A & B & C & _).
  destruct (o_account strict ws R o HR) as (_ & _ & P). fold s in A, B, C, P. lia.
Qed.

Theorem close_keeps strict ws R s e s' : KStep strict ws R s e s' -> (e = KClose \/ e = KAbort) ->
  k_sent s' = k_sent s /\ k_deliv s' = k_deliv s /\ k_read s' = k_read s /\ k_pos s' = k_pos s /\
  k_ends s' = k_ends s /\ k_skip s' = k_skip s /\ k_open s' = false.
Proof.
  intros Hst E.
  destruct Hst as [s1 n Ho L|s1 n Ho L|s1 n Ho L|s1 Ho Eh Lp
                  |s1 m rest Ho Eh Hsk HRc|s1 i Ho Ei Lf|s1 i Ho Ei Lf
                  |s1 n Ho Ef Ln L|s1 Ho|s1]; destruct E as [E|E]; try discriminate E; cbn; auto 8.
Qed.

(** ** SDII-F36: abandoned bytes never enter a later commit *)
Inductive OStar (strict : bool) (ws : list bytes) (R : rrel) : ost -> ost -> Prop :=
| OStar_refl o : OStar strict ws R o o
| OStar_step o e o1 o' : OStep strict ws R o e o1 -> OStar strict ws R o1 o' -> OStar strict ws R o o'.

Lemma ostep_ext strict ws R o e o' : OReach strict ws R o -> OStep strict ws R o e o' ->
  exists ext, ospans o' = ospans o ++ ext /\ chain (k_pos (o_k o)) ext (k_pos (o_k o')).
Proof.
  intros HR Hst. destruct (o_account strict ws R o HR) as (L & _ & _).
  destruct Hst as [o1 m rest Ho Eh Hsk HRc|o1 e' s' Hne Hk].
  - eexists. unfold ospans. cbn [o_k o_starts k_ends k_pos]. rewrite combine_snoc by exact L. split; [reflexivity|].
    cbn. lia.
  - exists []. unfold ospans. cbn [o_k o_starts]. rewrite (kstep_ends_other strict ws R _ _ _ Hne Hk), app_nil_r.
    split; [reflexivity|]. cbn. exact (proj1 (kstep_other_pos strict ws R _ _ _ Hne Hk)).
Qed.

Lemma chain_app lo a hi b c : chain lo a hi -> chain hi b c -> chain lo (a ++ b) c.
Proof.
  revert lo. induction a as [|[x y] r IH]; intros lo C1 C2; cbn in *.
  - destruct b as [|[x y] r]; cbn in *; [lia|]. destruct C2 as (A & B & C). split; [lia|split; assumption].
  - destruct C1 as (A & B & C). split; [exact A|split; [exact B|exact (IH y C C2)]].
Qed.

Lemma ostar_ext strict ws R o o' : OReach strict ws R o -> OStar strict ws R o o' ->
  OReach strict ws R o' /\ exists ext, ospans o' = ospans o ++ ext /\ chain (k_pos (o_k o)) ext (k_pos (o_k o')).
Proof.
  intros HR S. induction S as [o|o e o1 o' Hst S IH].
  - split; [exact HR|]. exists []. rewrite app_nil_r. split; [reflexivity|]. cbn. lia.
  - destruct (ostep_ext strict ws R o e o1 HR Hst) as (x1 & E1 & C1).
    destruct (IH (RNext _ _ _ _ _ _ _ HR Hst)) as (HR' & x2 & E2 & C2). split; [exact HR'|].
    exists (x1 ++ x2). rewrite E2, E1, app_assoc. split; [reflexivity|]. exact (chain_app _ _ _ _ _ C1 C2).
Qed.

Lemma chain_lo_le lo sp hi : chain lo sp hi -> forall p, In p sp -> lo <= fst p.
Proof.
  revert lo. induction sp as [|[a b] r IH]; intros lo C p I; [destruct I|]. cbn in C. destruct C as (A & B & C).
  destruct I as [<-|I]; [exact A|]. pose proof (IH b C p I). lia.
Qed.

Definition InCommit (sp : list (nat * nat)) (u : nat) : Prop := exists p, In p sp /\ fst p <= u < snd p.

(** A consumed byte that no commit processed is processed by no later commit,
    whatever follows: commits, abandons, a close. *)
Theorem abandoned_stays strict ws R o o' u : OReach strict ws R o -> OStar strict ws R o o' ->
  u < k_pos (o_k o) -> ~ InCommit (ospans o) u -> ~ InCommit (ospans o') u.
Proof.
  intros HR S Lu N (p & Ip & A & B). destruct (ostar_ext strict ws R o o' HR S) as (_ & ext & E & C).
  rewrite E in Ip. apply in_app_or in Ip as [Ip|Ip]; [apply N; exists p; split; [exact Ip|lia]|].
  pose proof (chain_lo_le _ _ _ C p Ip). lia.
Qed.

(** After a close nothing is committed. *)
Theorem closed_no_commit strict ws R o e o' : k_open (o_k o) = false -> OStep strict ws R o e o' -> ospans o' = ospans o.
Proof.
  intros Hc Hst. destruct Hst as [o1 m rest Ho Eh Hsk HRc|o1 e' s' Hne Hk]; [rewrite Hc in Ho; discriminate|].
  destruct (k_close_terminal strict ws R _ _ _ Hc Hk) as (_ & ->). reflexivity.
Qed.

(** A reachable execution, in the guarded domain as in the other: write
    and deliver two GETs, read both, mark the first head, answer it,
    abandon its bytes, close.  [kg] bytes abandoned, [kL - kg] bytes read
    and not consumed, no commit. *)
Definition ks_term : kst := KS kL kL kL kg [] false 1 [] 1 kg.

Lemma ks_term_reach strict : KReach strict ws1 RelRfc ks_term.
Proof.
  pose proof kg_pos as Lg. pose proof kL_kg as Ekl.
  assert (R1 : KReach strict ws1 RelRfc (KS kL 0 0 0 [] true 0 [] 0 0)).
  { eapply RNext; [apply RInit; reflexivity|].
    assert (E : KS kL 0 0 0 [] true 0 [] 0 0 = KS (0 + kL) 0 0 0 [] true 0 [] 0 0) by (f_equal; lia). rewrite E.
    exact (KS_write strict ws1 RelRfc (KS 0 0 0 0 [] true 0 [] 0 0) kL eq_refl ltac:(cbn; unfold kL; lia)). }
  assert (R2 : KReach strict ws1 RelRfc (KS kL kL 0 0 [] true 0 [] 0 0)).
  { eapply RNext; [exact R1|].
    assert (E : KS kL kL 0 0 [] true 0 [] 0 0 = KS kL (0 + kL) 0 0 [] true 0 [] 0 0) by (f_equal; lia). rewrite E.
    exact (KS_deliver strict ws1 RelRfc (KS kL 0 0 0 [] true 0 [] 0 0) kL eq_refl ltac:(cbn; lia)). }
  assert (R3 : KReach strict ws1 RelRfc (KS kL kL kL 0 [] true 0 [] 0 0)).
  { eapply RNext; [exact R2|].
    assert (E : KS kL kL kL 0 [] true 0 [] 0 0 = KS kL kL (0 + kL) 0 [] true 0 [] 0 0) by (f_equal; lia). rewrite E.
    exact (KS_read strict ws1 RelRfc (KS kL kL 0 0 [] true 0 [] 0 0) kL eq_refl ltac:(cbn; lia)). }
  assert (R4 : KReach strict ws1 RelRfc (KS kL kL kL 0 [] true 1 [] 0 0)).
  { eapply RNext; [exact R3|].
    exact (KS_head strict ws1 RelRfc (KS kL kL kL 0 [] true 0 [] 0 0) eq_refl eq_refl ltac:(cbn; lia)). }
  assert (R5 : KReach strict ws1 RelRfc (KS kL kL kL 0 [] true 1 [] 1 0)).
  { eapply RNext; [exact R4|].
    exact (KS_final strict ws1 RelRfc (KS kL kL kL 0 [] true 1 [] 0 0) 0 eq_refl eq_refl ltac:(cbn; lia)). }
  assert (R6 : KReach strict ws1 RelRfc (KS kL kL kL kg [] true 1 [] 1 kg)).
  { eapply RNext; [exact R5|].
    assert (E : KS kL kL kL kg [] true 1 [] 1 kg = KS kL kL kL (0 + kg) [] true 1 [] 1 (0 + kg)) by (f_equal; lia). rewrite E.
    exact (KS_abandon strict ws1 RelRfc (KS kL kL kL 0 [] true 1 [] 1 0) kg eq_refl eq_refl Lg ltac:(cbn; lia)). }
  eapply RNext; [exact R6|]. exact (KS_close strict ws1 RelRfc (KS kL kL kL kg [] true 1 [] 1 kg)).
Qed.

Theorem terminal_abandon strict : exists o, OReach strict ws1 RelRfc o /\ o_k o = ks_term /\
  k_open (o_k o) = false /\ k_skip (o_k o) = kg /\ 0 < kg /\ k_pos (o_k o) < k_read (o_k o) /\
  ospans o = [] /\ (forall o' u, OStar strict ws1 RelRfc o o' -> u < kg -> ~ InCommit (ospans o') u).
Proof.
  destruct (kreach_oreach strict ws1 RelRfc ks_term (ks_term_reach strict)) as (st & HR).
  pose proof (o_starts_length strict ws1 RelRfc _ HR) as Ls. cbn [o_starts o_k ks_term k_ends length] in Ls.
  destruct st; [|discriminate Ls]. pose proof kg_pos as Lg. pose proof kL_kg as Ekl.
  exists (OS ks_term []). split; [exact HR|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact Lg|]. split; [cbn; lia|]. split; [reflexivity|].
  intros o' u S Lu. apply (abandoned_stays strict ws1 RelRfc (OS ks_term []) o' u HR S); [cbn; exact Lu|].
  intros (p & [] & _).
Qed.
