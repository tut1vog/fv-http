(** * SD321-SD330 (file SLHist): historical facts against [DCore]

    SD-II-L (docs/sd-ii-l-v1.md).  For a unit [h] the target is

      forall x e, F_h x -> M_h x -> ~ DCore P x e,   and   exists x, F_h x /\ M_h x.

    [F_h] is a predicate on the joint execution read off one registered
    fact of EVAL (evidence/eval/evidence.json); [M_h] is the
    representation convention of [H1Joint.jexec] (the request writes are
    the messages as the front end framed them, the reads are the back
    end's, [x_prod] says which read a response answers, the client side
    gives responses to requests first in, first out) together with
    [H1Joint.WF].  Neither mentions [R1Exact], [R7j] or [DCore]: the
    facts are positions of messages on the connection and an order of
    answers.

    - [start_inside]: a back-end read that starts strictly inside a
      front-end write (F-007, PH-01: content at the start of the next
      request) breaks [R1Exact] ([ph01_core]).
    - [two_in_one]: two back-end reads inside one front-end write
      (F-025, F-110, PH-23 and PH-09: one request became two) breaks it
      ([ph09_core]).
    - [one_over_two]: one front-end read over two back-end responses
      (F-119, PH-40: the front end reads an unexpected 100 Continue to
      the close) breaks the response side ([ph40_core]).
    - [inversion]: the back end answers a later request before an earlier
      one and the front end reads both (PH-42; the frozen facts F-248,
      F-249 do not establish this premise, so the unit stays conditional)
      fails [R7j]
      whenever the transport is exact, because the client's attribution is
      monotone ([client_mono]); with an inexact transport [R1o] fails
      ([ph42_core]).

    What the theorems give: under the declared representation of the
    historical facts, every execution of the class fails [DCore].  That
    the representation is faithful to the sources is an audited external
    basis, not proved here ([H1Joint.WF] only relates list lengths).

    Each predicate has a member ([ph01_inhabited] and so on), so none of
    the implications is vacuous; each fails on every joint run
    ([ph01_not_h1] and so on: the normal-behaviour controls of SD-II-K,
    pipelining included, are not judged).

    Not here: the sensitive response fields of CL-063 and F-123 (PH-40,
    Kettle 2025), which no part of [DCore] speaks about; the response
    queue consequence of PH-09 and PH-23 (F-112, F-026). *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import TwoHop HISem SJJoint SKHist.
From FvHttp Require H1Joint.
Import ListNotations.
Import H1Joint.

(** ** Facts about message positions *)

(** [s] is a nonempty interval inside [t]. *)
Definition inside (s t : nat * nat) : Prop := fst t <= fst s /\ snd s <= snd t /\ fst s < snd s.

(** PH-01, F-007: some read starts strictly inside some write and is not
    empty. *)
Definition StartInside (w r : list (nat * nat)) : Prop :=
  exists j k, j < length r /\ k < length w /\ fst (nth j r (0, 0)) < snd (nth j r (0, 0)) /\
    fst (nth k w (0, 0)) < fst (nth j r (0, 0)) < snd (nth k w (0, 0)).

(** PH-09, PH-23, F-025, F-110: two reads inside one write. *)
Definition TwoInOne (w r : list (nat * nat)) : Prop :=
  exists k j0 j1, j0 < j1 < length r /\ k < length w /\
    inside (nth j0 r (0, 0)) (nth k w (0, 0)) /\ inside (nth j1 r (0, 0)) (nth k w (0, 0)).

(** PH-40, F-119: one read over two writes. *)
Definition OneOverTwo (w r : list (nat * nat)) : Prop :=
  exists j k0 k1, k0 < k1 < length w /\ j < length r /\
    inside (nth k0 w (0, 0)) (nth j r (0, 0)) /\ inside (nth k1 w (0, 0)) (nth j r (0, 0)).

(** PH-42, F-248, F-249: of two responses the front end read, the later
    one answers the earlier request. *)
Definition Inversion (x : jexec) : Prop :=
  exists r0 r1, r0 < r1 < length (x_cr x) /\ nth r1 (x_prod x) 0 < nth r0 (x_prod x) 0.

(** ** What [R1Exact] says about positions *)

Lemma nth_firstn_lt (l : list (nat * nat)) : forall k j, j < length (firstn k l) ->
  nth j (firstn k l) (0, 0) = nth j l (0, 0) /\ j < length l.
Proof.
  induction l as [|a l IH]; intros k j L; destruct k as [|k]; cbn in L |- *; try lia.
  destruct j as [|j]; [split; [reflexivity|lia]|]. destruct (IH k j ltac:(lia)) as [E L']. split; [exact E|lia].
Qed.

Lemma r1x_nth w r j : R1Exact w r -> j < length r -> nth j r (0, 0) = nth j w (0, 0) /\ j < length w.
Proof. intros (_ & _ & k & _ & ->) L. exact (nth_firstn_lt w k j L). Qed.

(** Two overlapping nonempty intervals of an exclusive list are one. *)
Lemma excl_one w i k : Excl w -> i < length w -> k < length w ->
  fst (nth i w (0, 0)) < snd (nth k w (0, 0)) -> fst (nth k w (0, 0)) < snd (nth i w (0, 0)) -> i = k.
Proof.
  intros X Li Lk A B. destruct (Nat.lt_trichotomy i k) as [H|[H|H]]; [|exact H|].
  - pose proof (X i k H Lk). lia.
  - pose proof (X k i H Li). lia.
Qed.

Theorem start_inside w r : StartInside w r -> ~ R1Exact w r.
Proof.
  intros (j & k & Lj & Lk & N & A & B) R. pose proof R as (_ & X & _).
  destruct (r1x_nth w r j R Lj) as [E Lw]. rewrite E in N, A, B.
  destruct (Nat.lt_trichotomy j k) as [H|[H|H]].
  - pose proof (X j k H Lk). lia.
  - subst. lia.
  - pose proof (X k j H Lw). lia.
Qed.

Theorem two_in_one w r : TwoInOne w r -> ~ R1Exact w r.
Proof.
  intros (k & j0 & j1 & L & Lk & I0 & I1) R. pose proof R as (_ & X & _).
  destruct (r1x_nth w r j0 R ltac:(lia)) as [E0 L0]. destruct (r1x_nth w r j1 R ltac:(lia)) as [E1 L1].
  rewrite E0 in I0. rewrite E1 in I1. unfold inside in I0, I1.
  assert (j0 = k) by (apply (excl_one w j0 k X); lia). assert (j1 = k) by (apply (excl_one w j1 k X); lia). lia.
Qed.

Theorem one_over_two w r : OneOverTwo w r -> ~ R1Exact w r.
Proof.
  intros (j & k0 & k1 & L & Lj & I0 & I1) R. pose proof R as (_ & X & _).
  destruct (r1x_nth w r j R Lj) as [E Lw]. rewrite E in I0, I1. unfold inside in I0, I1.
  assert (k0 = j) by (apply (excl_one w k0 j X); lia). assert (k1 = j) by (apply (excl_one w k1 j X); lia). lia.
Qed.

(** ** The client gives responses to requests in order *)

Lemma cl_from_ge fin : forall k n r a, nth r (cl_from fin k n) None = Some a -> k <= a.
Proof.
  induction fin as [|f fs IH]; intros k n r a E; [destruct r; discriminate E|].
  destruct r as [|r]; cbn [nth cl_from] in E.
  - destruct (k <? n); [injection E; lia|discriminate E].
  - apply IH in E. destruct f; lia.
Qed.

Lemma cl_from_mono fin : forall k n r0 r1 a b, r0 <= r1 ->
  nth r0 (cl_from fin k n) None = Some a -> nth r1 (cl_from fin k n) None = Some b -> a <= b.
Proof.
  induction fin as [|f fs IH]; intros k n r0 r1 a b L A B; [destruct r0; discriminate A|].
  destruct r0 as [|r0], r1 as [|r1]; cbn [nth cl_from] in A, B; try lia.
  - destruct (k <? n); [|discriminate A]. injection A as <-. injection B as <-. lia.
  - destruct (k <? n); [|discriminate A]. injection A as <-. apply cl_from_ge in B. destruct f; lia.
  - exact (IH _ n r0 r1 a b ltac:(lia) A B).
Qed.

Lemma client_mono x r0 r1 a b : r0 <= r1 -> client x r0 = Some a -> client x r1 = Some b -> a <= b.
Proof. unfold client. apply cl_from_mono. Qed.

(** With an exact transport, the request a response actually answers is
    the one it was produced for. *)
Lemma actual_exact x r i : WF x -> R1req x -> R1resp x -> r < length (x_cr x) ->
  actual x r = Some i -> i = nth r (x_prod x) 0.
Proof.
  intros (Wp & _ & _) Rq Rs L A. unfold actual, resp_src in A.
  destruct (r1x_nth _ _ r Rs L) as [E Lw]. rewrite E, (idx_nth _ r (proj1 Rs) Lw) in A.
  assert (Lp : r < length (x_prod x)) by lia. rewrite (nth_error_nth' (x_prod x) 0 Lp) in A.
  destruct (Nat.ltb_spec (nth r (x_prod x) 0) (length (x_sr x))) as [Lj|]; [|discriminate A].
  unfold req_src in A. destruct (r1x_nth _ _ _ Rq Lj) as [E' Lc].
  rewrite E', (idx_nth _ _ (proj1 Rq) Lc) in A. congruence.
Qed.

Theorem inversion_r7 x : WF x -> R1req x -> R1resp x -> Inversion x -> ~ R7j x.
Proof.
  intros W Rq Rs (r0 & r1 & L & I) R7.
  destruct (R7 r0 ltac:(lia)) as (a & A0 & C0). destruct (R7 r1 ltac:(lia)) as (b & A1 & C1).
  apply actual_exact in A0; [|assumption..|lia]. apply actual_exact in A1; [|assumption..|lia].
  pose proof (client_mono x r0 r1 a b ltac:(lia) C0 C1). lia.
Qed.

(** ** The four historical implications *)

Section Core.
  Context {A N Q : Type}.
  Variable P : @policy fview A N Q.

  Lemma core_r1o x e : DCore P x e -> R1req x /\ R1resp x.
  Proof. intros [R _]. exact R. Qed.

  Theorem ph01_core x e : StartInside (x_cw x) (x_sr x) -> ~ DCore P x e.
  Proof. intros F D. exact (start_inside _ _ F (proj1 (core_r1o x e D))). Qed.

  Theorem ph09_core x e : TwoInOne (x_cw x) (x_sr x) -> ~ DCore P x e.
  Proof. intros F D. exact (two_in_one _ _ F (proj1 (core_r1o x e D))). Qed.

  Theorem ph40_core x e : OneOverTwo (x_sw x) (x_cr x) -> ~ DCore P x e.
  Proof. intros F D. exact (one_over_two _ _ F (proj2 (core_r1o x e D))). Qed.

  Theorem ph42_core x e : WF x -> Inversion x -> ~ DCore P x e.
  Proof.
    intros W F (R & _ & _ & R7 & _). exact (inversion_r7 x W (proj1 R) (proj2 R) F R7).
  Qed.
End Core.

(** ** Not vacuous *)

Theorem ph01_inhabited : let x := JExec [(0, 4); (4, 6)] [(0, 2); (2, 6)] [0; 1] [true; true]
    [(0, 1); (1, 2)] [(0, 1); (1, 2)] [true; true] in WF x /\ StartInside (x_cw x) (x_sr x).
Proof. split; [repeat split|]. exists 1, 0. cbn. lia. Qed.

Theorem ph09_inhabited : let x := JExec [(0, 2)] [(0, 1); (1, 2)] [0; 1] [true; true]
    [(0, 1); (1, 2)] [(0, 1); (1, 2)] [true; true] in WF x /\ TwoInOne (x_cw x) (x_sr x).
Proof. split; [repeat split|]. exists 0, 0, 1. cbn. unfold inside. cbn. lia. Qed.

Theorem ph40_inhabited : let x := JExec [(0, 1)] [(0, 1)] [0; 0] [false; true]
    [(0, 1); (1, 2)] [(0, 2)] [true] in WF x /\ OneOverTwo (x_sw x) (x_cr x).
Proof. split; [repeat split|]. exists 0, 0, 1. cbn. unfold inside. cbn. lia. Qed.

Theorem ph42_inhabited : let x := j_two [1; 0] [true; true] [true; true] in WF x /\ Inversion x.
Proof. split; [repeat split|]. exists 0, 1. cbn. lia. Qed.

(** ** No joint run meets any of the four facts (SD327) *)

Section Runs.
  Variable u : h1run.
  Hypothesis X : H1Exec u.

  Theorem ph01_not_h1 : ~ StartInside (x_cw (h1x u)) (x_sr (h1x u)).
  Proof. intros F. destruct (transport_integrity u X) as (Rq & _). exact (start_inside _ _ F Rq). Qed.

  Theorem ph09_not_h1 : ~ TwoInOne (x_cw (h1x u)) (x_sr (h1x u)).
  Proof. intros F. destruct (transport_integrity u X) as (Rq & _). exact (two_in_one _ _ F Rq). Qed.

  Theorem ph40_not_h1 : ~ OneOverTwo (x_sw (h1x u)) (x_cr (h1x u)).
  Proof. intros F. destruct (transport_integrity u X) as (_ & Rs & _). exact (one_over_two _ _ F Rs). Qed.

  Theorem ph42_not_h1 : WF (h1x u) -> ~ Inversion (h1x u).
  Proof.
    intros W F. destruct (transport_integrity u X) as (Rq & Rs & R7). exact (inversion_r7 _ W Rq Rs F R7).
  Qed.
End Runs.
