(** * DA14 (file DAEvent): an abstract event representation of one hop

    The representation is built from sends, receives and attribution of
    units to sends only.  It uses no definition of FvHttp at all (checked
    by [scripts/da-indep.py]): no anchor, no footprint, no [Owns]-like
    relation is a primitive.

    - A history [hist] has a list [tags]: unit [q] was produced by send
      [tags[q]] ([Sent E i q]); a number of sends [nsend]; and a list of
      receives, each the list of units it consumed, in order.
    - Derived notions: [FirstOf E i q] (q is the first unit send i
      produced), [Attr E j i] (receive j begins with the first unit of
      send i and consumes only units of send i).
    - Safety [EvSafe E]: every receive is attributed to a send, and no
      other receive consumes any unit of that send.  This is a statement
      about who consumed which produced unit; it does not mention start
      points or footprints, and it is not an authorisation relation given
      as an axiom: [Attr] is computed from the history.
    - Domain conditions (well-formedness, not safety): [DTags] (every
      unit is attributed to one of the [nsend] sends) and [DRecv] (every
      receive consumed at least one unit).

    General vs sequential shape (requirement of DA14): [hist] is any
    abstract history.  [SeqHist] is the class of histories with the shape
    of a sequential byte stream: sends are contiguous nonempty runs in
    send order and each receive consumes an interval.  It does not order
    receives, keep them disjoint or inside the sent bytes, so it is not
    yet the class an HTTP/1.1 hop can produce (DA21-DA22, DAH1: [H1Rep]).
    [seq_domain]: such histories meet both domain conditions.  [interleaved_safe]: there are safe histories
    (multiplexed, interleaved sends) that are not sequential, so results
    stated for [hist] are strictly more general.  [seq_recv_set]: on
    such histories a receive is determined by its set of units,
    which DA18 uses to separate the losses of the two classes. *)
From Stdlib Require Import List Arith Lia.
Import ListNotations.

Record hist := Hist { tags : list nat; nsend : nat; recvs : list (list nat) }.

Definition Sent (E : hist) (i q : nat) : Prop := nth_error (tags E) q = Some i.
Definition FirstOf (E : hist) (i q : nat) : Prop := Sent E i q /\ forall q', q' < q -> ~ Sent E i q'.
Definition Attr (E : hist) (j i : nat) : Prop :=
  exists r, nth_error (recvs E) j = Some r /\
    (exists q rest, r = q :: rest /\ FirstOf E i q) /\ (forall q, In q r -> Sent E i q).
Definition EvSafe (E : hist) : Prop :=
  forall j r, nth_error (recvs E) j = Some r -> exists i, Attr E j i /\
    forall k r' q, nth_error (recvs E) k = Some r' -> In q r' -> Sent E i q -> k = j.

(** Domain conditions. *)
Definition DTags (E : hist) : Prop := forall i q, Sent E i q -> i < nsend E.
Definition DRecv (E : hist) : Prop := forall j r, nth_error (recvs E) j = Some r -> r <> [].

(** Histories of a sequential stream. *)
Definition SeqHist (E : hist) : Prop :=
  (exists lens, length lens = nsend E /\ (forall i, i < nsend E -> 0 < nth i lens 0) /\
     tags E = concat (map (fun i => repeat i (nth i lens 0)) (seq 0 (nsend E)))) /\
  forall j r, nth_error (recvs E) j = Some r -> exists a l, 0 < l /\ r = seq a l.

Theorem seq_domain E : SeqHist E -> DTags E /\ DRecv E.
Proof.
  intros ((lens & _ & _ & T) & R). split.
  - intros i q S. unfold Sent in S. apply nth_error_In in S. rewrite T in S.
    apply in_concat in S as (l & Il & Ii). apply in_map_iff in Il as (k & <- & Ik).
    apply repeat_spec in Ii as ->. apply in_seq in Ik. lia.
  - intros j r Ej ->. destruct (R j [] Ej) as (a & l & L & X). destruct l; [lia|discriminate].
Qed.

Definition ex_inter : hist := Hist [0; 1; 0; 1] 2 [[0; 2]; [1; 3]].

Theorem interleaved_safe : EvSafe ex_inter /\ DTags ex_inter /\ DRecv ex_inter /\ ~ SeqHist ex_inter.
Proof.
  split; [|split; [|split]].
  - intros j r E. destruct j as [|[|j]]; cbn in E; [| |destruct j; discriminate].
    + injection E as <-. exists 0. split.
      * exists [0; 2]. split; [reflexivity|]. split.
        -- exists 0, [2]. split; [reflexivity|]. split; [reflexivity|]. intros q' L. lia.
        -- intros q [<-|[<-|[]]]; reflexivity.
      * intros k r' q Ek I S. unfold Sent in S. cbn in S.
        destruct k as [|[|k]]; cbn in Ek; [reflexivity| |destruct k; discriminate].
        injection Ek as <-. destruct I as [<-|[<-|[]]]; discriminate.
    + injection E as <-. exists 1. split.
      * exists [1; 3]. split; [reflexivity|]. split.
        -- exists 1, [3]. split; [reflexivity|]. split; [reflexivity|].
           intros q' L S. assert (q' = 0) as -> by lia. discriminate.
        -- intros q [<-|[<-|[]]]; reflexivity.
      * intros k r' q Ek I S. unfold Sent in S. cbn in S.
        destruct k as [|[|k]]; cbn in Ek; [|reflexivity|destruct k; discriminate].
        injection Ek as <-. destruct I as [<-|[<-|[]]]; discriminate.
  - intros i q S. unfold Sent in S. cbn. destruct q as [|[|[|[|q]]]]; cbn in S;
      try (injection S as <-; lia). destruct q; discriminate.
  - intros j r E. destruct j as [|[|j]]; cbn in E; [injection E as <-|injection E as <-|destruct j; discriminate]; discriminate.
  - intros ((lens & L & P & T) & _). cbn in L, P, T.
    destruct lens as [|a [|b [|c lens]]]; try discriminate.
    pose proof (P 0 ltac:(lia)) as Pa. cbn in Pa, T.
    destruct a as [|[|a]]; [lia| |discriminate].
    destruct b as [|[|[|b]]]; discriminate.
Qed.

Lemma seq_set a l a' l' : 0 < l -> 0 < l' -> (forall x, In x (seq a l) <-> In x (seq a' l')) -> seq a l = seq a' l'.
Proof.
  intros L L' S.
  assert (A1 := proj1 (S a) (proj2 (in_seq l a a) ltac:(lia))). apply in_seq in A1.
  assert (A2 := proj2 (S a') (proj2 (in_seq l' a' a') ltac:(lia))). apply in_seq in A2.
  assert (B1 := proj1 (S (a + l - 1)) (proj2 (in_seq l a (a + l - 1)) ltac:(lia))). apply in_seq in B1.
  assert (B2 := proj2 (S (a' + l' - 1)) (proj2 (in_seq l' a' (a' + l' - 1)) ltac:(lia))). apply in_seq in B2.
  f_equal; lia.
Qed.

Theorem seq_recv_set E r r' j k : SeqHist E -> nth_error (recvs E) j = Some r -> nth_error (recvs E) k = Some r' ->
  (forall x, In x r <-> In x r') -> r = r'.
Proof.
  intros (_ & R) Ej Ek S. destruct (R j r Ej) as (a & l & L & ->), (R k r' Ek) as (a' & l' & L' & ->).
  exact (seq_set a l a' l' L L' S).
Qed.
