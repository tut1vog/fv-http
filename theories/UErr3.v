(** * SD-II-V-4: the independent meaning of the HTTP/1.1 boundary clauses

    The clauses of HCC-X v0.1's HTTP/1.1 instance ([XOneH1B]) that compare
    intervals, read against the truth of the message division.

    The truth: [gen], the intervals of the messages the writer really
    generated, in order.  The error, stated without HCC-X:

    - [EFrame b gen]: the reader took a whole message over an interval that
      is no generated message;
    - [EPartFrame b gen]: the reader's partial take starts where no
      generated message starts, or runs past the message that starts there.

    Faithful framing ([FaithfulFrame]): a write list marked complete lists
    the interval of every generated message.

    - [boundary_err]: Boundary on a faithful record is [EFrame] or
      [EPartFrame];
    - [compconflict_err]: CompConflict against a component division that is
      the real division of that component (exclusive, every message
      nonempty) is [EFrame] against that division: the reader divided the
      octets otherwise than the component did.  Its records are sequential
      ([XOneH1B.Seq], part of [HWF]);
    - [overlap_reader]: Overlap is a fact of the reader alone: it took the
      octets between the partial take's start and the earlier take's end
      twice.  No truth of the writer is needed. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import XOne XOneH1B SLHist.
From FvHttp Require H1Joint SMCore XOneH1Ex.
Import ListNotations.

Definition EFrame (b : bdir) (gen : list (nat * nat)) : Prop :=
  exists x, In x (br b) /\ ~ In (bsp x) gen.
Definition EPartFrame (b : bdir) (gen : list (nat * nat)) : Prop :=
  exists p, bp b = Some p /\ ~ exists g, In g gen /\ fst g = fst (bsp p) /\ snd (bsp p) <= snd g.
Definition FaithfulFrame (b : bdir) (gen : list (nat * nat)) : Prop :=
  bwc b = true -> forall g, In g gen -> In g (map bsp (bw b)).

Theorem boundary_err b gen : FaithfulFrame b gen -> Boundary b -> EFrame b gen \/ EPartFrame b gen.
Proof.
  intros F (C & [(x & X & N)|(p & P & N)]).
  - left. exists x. split; [exact X|]. intros I. exact (N (F C _ I)).
  - right. exists p. split; [exact P|]. intros (g & G & S & E). apply N.
    pose proof (F C g G) as Q. apply in_map_iff in Q as (y & <- & Y). exists y. auto.
Qed.

(** ** Divisions *)
Definition pair_dec (a b : nat * nat) : {a = b} + {a <> b}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Lemma excl_same (l : list (nat * nat)) i k :
  H1Joint.Excl l -> SMCore.NonEmptyReads l -> i < length l -> k < length l ->
  fst (nth k l (0, 0)) <= fst (nth i l (0, 0)) < snd (nth k l (0, 0)) -> i = k.
Proof.
  intros E N Li Lk B. destruct (lt_eq_lt_dec i k) as [[H|H]|H]; [|exact H|].
  - pose proof (E i k H Lk). pose proof (N i Li). lia.
  - pose proof (E k i H Li). lia.
Qed.

Lemma in_nth' (l : list (nat * nat)) s : In s l -> exists i, i < length l /\ nth i l (0, 0) = s.
Proof. intros I. destruct (In_nth l s (0, 0) I) as (i & L & E). exists i. auto. Qed.

Lemma nth_read b j : j < length (map bsp (br b)) -> exists x, In x (br b) /\ bsp x = nth j (map bsp (br b)) (0, 0).
Proof.
  intros L. pose proof (nth_In _ (0, 0) L) as I. apply in_map_iff in I as (x & E & X). exists x. auto.
Qed.

Theorem startinside_err (c : list (nat * nat)) b : H1Joint.Excl c -> SMCore.NonEmptyReads c ->
  StartInside c (map bsp (br b)) -> EFrame b c.
Proof.
  intros E N (j & k & Lj & Lk & _ & B). destruct (nth_read b j Lj) as (x & X & S). exists x. split; [exact X|].
  intros I. rewrite S in I. destruct (in_nth' c _ I) as (i & Li & Ei). rewrite <- Ei in B.
  assert (i = k) as -> by (apply (excl_same c i k E N Li Lk); lia). lia.
Qed.

Theorem twoinone_err (c : list (nat * nat)) b : H1Joint.Excl c -> SMCore.NonEmptyReads c -> Seq (map bsp (br b)) ->
  TwoInOne c (map bsp (br b)) -> EFrame b c.
Proof.
  intros E N (Er & _) (k & j0 & j1 & (J & L1) & Lk & I0 & I1).
  assert (L0 : j0 < length (map bsp (br b))) by lia.
  destruct (nth_read b j0 L0) as (x0 & X0 & S0). destruct (nth_read b j1 L1) as (x1 & X1 & S1).
  destruct (in_dec pair_dec (bsp x0) c) as [G0|G0]; [|exists x0; auto].
  destruct (in_dec pair_dec (bsp x1) c) as [G1|G1]; [|exists x1; auto].
  exfalso. rewrite S0 in G0. rewrite S1 in G1.
  destruct (in_nth' c _ G0) as (i0 & Li0 & Ei0). destruct (in_nth' c _ G1) as (i1 & Li1 & Ei1).
  destruct I0 as (A0 & B0 & C0). destruct I1 as (A1 & B1 & C1).
  assert (i0 = k) as Q0 by (apply (excl_same c i0 k E N Li0 Lk); rewrite Ei0; lia).
  assert (i1 = k) as Q1 by (apply (excl_same c i1 k E N Li1 Lk); rewrite Ei1; lia).
  subst i0 i1. rewrite Ei0 in Ei1. pose proof (Er j0 j1 J L1). rewrite <- Ei1 in *. lia.
Qed.

Theorem compconflict_err b xs : (forall c, In c xs -> H1Joint.Excl c /\ SMCore.NonEmptyReads c) -> Seq (map bsp (br b)) ->
  CompConflict b xs -> exists c, In c xs /\ EFrame b c.
Proof.
  intros R S (c & I & [Si|T]); destruct (R c I) as (E & N); exists c; split; try exact I.
  - exact (startinside_err c b E N Si).
  - exact (twoinone_err c b E N S T).
Qed.

(** ** Overlap: a fact of the reader *)
Definition ERetake (b : bdir) : Prop :=
  exists p x, bp b = Some p /\ In x (br b) /\ fst (bsp p) < snd (bsp x).

Theorem overlap_reader b : Overlap b <-> ERetake b.
Proof. reflexivity. Qed.

(** Faithful framing is needed: a complete write list that leaves out the
    message the reader took gives Boundary with no error. *)
Theorem unfaithful_boundary :
  let b := BDir [] [((0, 5), Some 0, XOneH1Ex.qa)] None true true in
  Boundary b /\ ~ (EFrame b [(0, 5)] \/ EPartFrame b [(0, 5)]) /\ ~ FaithfulFrame b [(0, 5)].
Proof.
  intros b. split; [split; [reflexivity|left; exists ((0, 5), Some 0, XOneH1Ex.qa); split; [left; reflexivity|intros []]]|split].
  - intros [(x & [<-|[]] & N)|(p & P & _)]; [apply N; left; reflexivity|discriminate P].
  - intros F. specialize (F eq_refl (0, 5) (or_introl eq_refl)). destruct F.
Qed.
