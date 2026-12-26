(** * SD-II-O, second round (file SOHist): the response-queue inversion on the new records (SD357-F)

    PH-42 ([SMCore.inversion_r7p]) is a response-queue inversion: two
    responses read in one order were produced for requests in the other
    order.  On [SMCore.jexec] the producer of a read is a field
    ([x_prod]).  On the records of [SORead] it is a place: the server's
    groups tile its output ([gspans]: contiguous from 0, none empty), so
    the producer of a record is the group whose span holds its octets.

    - [groups_disjoint]: two groups' spans do not overlap.
    - [misattributed_inst]: a record whose octets lie in the group of
      another request breaks [SORead.InstSrc].  This is the inversion in
      the new representation: [InstSrc] says the producer and the request
      a record is filed under are the same.
    - [producer_mismatch_inst] (SDII-F112): two records filed under
      requests [i0 < i1] whose octets lie in the groups of producers
      [p1 < p0], the other order, break [InstSrc].  This is a structural
      fact on the mismatch of producer and filed request, not a reading
      order: [rs] is used only through [In], and on tiled groups the
      octets of the second record lie before those of the first
      ([crossed_place]), so the order of the two on the wire is that of
      the producers, not of the filed requests.

    Not proved: that PH-42's reading order is represented here (the order
    of the groups on the wire and the request each was produced for are
    one index in [GSpans]; O-O1-2 asks for them apart), the bridge from
    [jexec] ([x_prod]), and any correspondence between [InstSrc] and
    [SORead.InstAttribV] on actual runs.  PH-42 keeps its conditional
    historical correspondence (SD-II-L). *)

From Stdlib Require Import List Arith Lia.
From FvHttp Require Import SMCore SNSource SORead.
Import ListNotations.

Definition GSpans (g : list (nat * nat)) : Prop := Contig g /\ NonEmptyReads g.

Lemma groups_disjoint g : GSpans g -> forall i j, i < j -> j < length g -> snd (nth i g (0, 0)) <= fst (nth j g (0, 0)).
Proof.
  intros [[_ C] N] i j L Lj. induction j as [|j IH]; [lia|].
  pose proof (C j ltac:(lia)) as Cj. destruct (Nat.eq_dec i j) as [->|Ne]; [lia|].
  pose proof (IH ltac:(lia) ltac:(lia)) as H. pose proof (N j ltac:(lia)) as Nj. lia.
Qed.

Theorem misattributed_inst g rs i j a e : GSpans g -> In (i, a, e) rs -> a < e -> i < length g -> j < length g -> i <> j ->
  fst (nth j g (0, 0)) <= a -> e <= snd (nth j g (0, 0)) -> ~ InstSrc g rs.
Proof.
  intros G I Ae Li Lj Ne A E S. destruct (S _ _ _ I Li) as [A' E'].
  destruct (Nat.lt_ge_cases i j) as [L|L].
  - pose proof (groups_disjoint g G i j L Lj). lia.
  - pose proof (groups_disjoint g G j i ltac:(lia) Li). lia.
Qed.

(** Filed under [i0 < i1], produced by [p1 < p0]: a mismatch of producer
    and filed request (SDII-F112: not a reading order). *)
Theorem producer_mismatch_inst g rs i0 a0 e0 i1 a1 e1 p0 p1 : GSpans g ->
  In (i0, a0, e0) rs -> In (i1, a1, e1) rs -> a0 < e0 -> a1 < e1 -> i0 < i1 -> i1 < length g ->
  p0 < length g -> p1 < length g -> p1 < p0 ->
  fst (nth p0 g (0, 0)) <= a0 -> e0 <= snd (nth p0 g (0, 0)) -> fst (nth p1 g (0, 0)) <= a1 -> e1 <= snd (nth p1 g (0, 0)) ->
  ~ InstSrc g rs.
Proof.
  intros G I0 I1 A0 A1 Li L1 P0 P1 Pp B0 C0 B1 C1.
  destruct (Nat.eq_dec i0 p0) as [->|N0].
  - (* the first is filed under its producer, so the second is not *)
    apply (misattributed_inst g rs i1 p1 a1 e1 G I1 A1 L1 P1 ltac:(lia) B1 C1).
  - exact (misattributed_inst g rs i0 p0 a0 e0 G I0 A0 ltac:(lia) P0 N0 B0 C0).
Qed.

(** On tiled groups, producers [p1 < p0] put the second record's octets
    before the first's: the wire order follows the producers. *)
Lemma crossed_place g a0 e1 p0 p1 : GSpans g -> p0 < length g -> p1 < p0 ->
  fst (nth p0 g (0, 0)) <= a0 -> e1 <= snd (nth p1 g (0, 0)) -> e1 <= a0.
Proof. intros G P0 Pp B0 C1. pose proof (groups_disjoint g G p1 p0 Pp P0). lia. Qed.
