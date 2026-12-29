(** * SD-2.0-X-A: what if one request had two last responses?

    [TRLife] says that [k_life] follows from the other clauses on the
    connections that there are facts of.  There a stream cannot be seen to
    have two last responses.  Suppose executions in which it can, and both
    ends hold them for two.  Is there one that the five other clauses let
    pass, and that is a desync?

    - [Backed P D]: whatever was done ([D]) is among what is claimed ([P]):
      who puts or takes a message claims it, who uses a unit for a request
      claims it for that one, and so on.  It is of facts and deeds alone.
      No protocol is named, and nothing is said of how many responses a
      request has;
    - [five_enough]: then where the five hold there is no desync.  So there
      is no such execution, whatever the executions are;
    - [twice_deeds], [twice_backed], [twice_calm]: one request, two last
      responses made for it, used for it, with both ends agreeing on where
      each ends and how it goes on after it.  The five hold, [k_life] does
      not ([TRLife.twice_life]), and it is no desync: what [k_life] would
      report there the definition does not count. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TRDesync TRHistPart TRLife.
Import ListNotations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.

Definition final_ (x : fate) : bool := match x with Goes_on => false | _ => true end.
Definition leaves_ (x : fate) : bool := match x with Leaves => true | _ => false end.
Section Backed.
Context {L : Type}.
Variables (P : @fact nat L -> Prop) (D : deed L -> Prop).
Record Backed : Prop := {
  b_put : forall l a z e, D (Put l a z e) -> exists c, P (Says c) /\ c_line c = l /\ c_from c = a /\ c_to c = z /\ (e = Over -> c_ext c = Whole) /\ (e = Cut -> c_ext c = Broken);
  b_got : forall l a z v, D (Got l a z v) -> exists c, P (Says c) /\ c_line c = l /\ c_from c = a /\ a < c_to c /\ z <= c_to c /\ (v = true -> c_to c = z /\ c_ext c = Whole);
  b_then : forall r m x, D (Then_ r m x) -> (exists c, P (Says c) /\ c_at c = m /\ Some_unit c /\ c_last c = final_ x) /\ (final_ x = true -> P (Exits m (leaves_ x)));
  b_asked : forall q n, D (Asked q n) -> exists c, P (Says c) /\ c_at c = q /\ Some_unit c /\ c_who c = Some n;
  b_made : forall m q, D (Made_at m q) -> P (Answers m q);
  b_unasked : forall m, D (Made_unasked m) -> P (Stray m);
  b_used : forall l p n, D (Used (l, p) n) -> exists c, P (Says c) /\ c_line c = l /\ c_from c <= p < c_to c /\ c_who c = Some n;
  b_passed : forall m r q, D (Passed m r q) -> P (Answers m q) /\ P (Relays m r);
  b_behalf : forall q' q, D (Behalf q' q) -> P (Relays q' q);
  b_own : forall q, D (Own_ask q) -> P (Own q);
  (** Where a response was made and a unit was used, it had been put. *)
  b_there : forall l a q n, D (Made_at (l, a) q) -> D (Used (l, a) n) -> exists z e, D (Put l a z e) /\ a < z }.
Hypothesis B : Backed.
Hypothesis F : Core_less P.
(** What is used of a message is claimed from its beginning. *)
Lemma used_there l a z e p n : D (Put l a z e) -> a <= p < z -> D (Used (l, p) n) -> exists c, P (Says c) /\ c_at c = (l, a) /\ Some_unit c /\ c_who c = Some n.
Proof.
  intros Pu R U. destruct (b_put B _ _ _ _ Pu) as (c & C & Lc & Fc & Tc & _). destruct (b_used B _ _ _ U) as (d & Dd & Ld & Rd & W).
  destruct (proj1 F c d C Dd) as (_ & E & _); [split; [congruence|lia]|]. exists d. split; [exact Dd|]. unfold c_at, Some_unit. split; [congruence|]. split; [lia|exact W].
Qed.
Lemma answer_used l a z e p q n n' : D (Put l a z e) -> a <= p < z -> D (Made_at (l, a) q) -> D (Asked q n) -> D (Used (l, p) n') -> n = n'.
Proof.
  intros Pu R M A U. destruct (used_there _ _ _ _ _ _ Pu R U) as (c & C & Ac & Sc & Wc). destruct (b_asked B _ _ A) as (d & Dd & Ad & Sd & Wd).
  symmetry. exact (proj1 (proj2 F) _ _ _ _ _ _ (b_made B _ _ M) C Dd Ac Ad Sc Sd Wc Wd).
Qed.
Theorem five_enough : ~ Desync D.
Proof.
  destruct F as (K & _ & X & S & O). intros [H|[H|[H|H]]].
  - destruct H as [l a z e a' z' v Pu Go M|l a z e a' z' v Pu Go M1 M2|l a z e z' Pu Go M|l a z z' v Pu Go M|l a z z' Pu Go M];
      destruct (b_put B _ _ _ _ Pu) as (c & C & Lc & Fc & Tc & Oc & Cc); destruct (b_got B _ _ _ _ Go) as (d & Dd & Ld & Fd & Sd & Td & Wd);
      try (destruct (Wd eq_refl) as [Zd Ed]); destruct (K c d C Dd) as (_ & E & _ & W1 & W2); try (split; [congruence|lia]); try lia.
    + destruct (W2 Ed) as [W _]. lia.
    + destruct (W1 (Oc eq_refl)) as [W _]. lia.
    + destruct (W2 Ed) as [_ W]. exact (W (Cc eq_refl)).
  - destruct H as (l & a & z & e & p & q & n & n' & Pu & R & M & A & U & N). exact (N (answer_used _ _ _ _ _ _ _ _ Pu R M A U)).
  - destruct H as [m q n n' M A U N|l a z e p n Pu R M U|m r q q' q0 Pa M Be N|m r q q' Pa M Ow|m r q Pa M].
    + destruct m as [l a]. destruct (b_there B _ _ _ _ M U) as (z & e & Pu & Lt). exact (N (answer_used _ _ _ _ a _ _ _ Pu (conj (le_n a) Lt) M A U)).
    + destruct (used_there _ _ _ _ _ _ Pu R U) as (c & C & Ac & Sc & Wc). rewrite (S _ _ (b_unasked B _ M) C Ac Sc) in Wc. discriminate Wc.
    + destruct (b_passed B _ _ _ Pa) as [A Re]. destruct (X _ _ _ A Re) as [_ Y]. destruct (Y _ (b_made B _ _ M)) as [_ Z]. exact (N (Z _ (b_behalf B _ _ Be))).
    + destruct (b_passed B _ _ _ Pa) as [A Re]. destruct (X _ _ _ A Re) as [_ Y]. destruct (Y _ (b_made B _ _ M)) as [Z _]. exact (Z (b_own B _ Ow)).
    + destruct (b_passed B _ _ _ Pa) as [A Re]. destruct (X _ _ _ A Re) as [Z _]. exact (Z (b_unasked B _ M)).
  - destruct H as (m & x & y & T1 & T2 & N). destruct (b_then B _ _ _ T1) as [(c & C & Ac & Sc & Lc) E1]. destruct (b_then B _ _ _ T2) as [(d & Dd & Ad & Sd & Ld) E2].
    destruct (K c d C Dd) as (_ & _ & La & _); [unfold c_at, Some_unit in *; split; [congruence|]; assert (c_from c = c_from d) by congruence; lia|]. rewrite Lc, Ld in La.
    assert (V : final_ x = true -> leaves_ x = leaves_ y) by (intros V; exact (O _ _ _ (E1 V) (E2 (eq_trans (eq_sym La) V)))).
    destruct x, y; try discriminate La; try (specialize (V eq_refl); discriminate V); now apply N.
Qed.
End Backed.

(** ** Two last responses *)
Inductive twice_deeds : deed bool -> Prop :=
| D_ask : twice_deeds (Put true 0 1 Over)
| D_asked : twice_deeds (Asked (true, 0) 0)
| D_take : twice_deeds (Got true 0 1 true)
| D_put n : n < 2 -> twice_deeds (Put false n (S n) Over)
| D_got n : n < 2 -> twice_deeds (Got false n (S n) true)
| D_made n : n < 2 -> twice_deeds (Made_at (false, n) (true, 0))
| D_used n : n < 2 -> twice_deeds (Used (false, n) 0)
| D_then r n : n < 2 -> twice_deeds (Then_ r (false, n) Ends_).
Theorem twice_backed : Backed twice twice_deeds.
Proof.
  assert (Q : twice (Says (Claim (Some 0) true 0 1 Whole true))) by (apply T_ask; now right).
  assert (R : forall n, n < 2 -> twice (Says (two_ n (Some 0)))) by (intros n H; apply T_two; [exact H|now right]).
  constructor.
  - intros l a z e H. inversion H as [| | |n Hn| | | |]; subst; eexists; (split; [first [exact (R _ Hn)|exact Q]|]); cbn; repeat split; auto; discriminate.
  - intros l a z v H. inversion H as [| | | |n Hn| | |]; subst; eexists; (split; [first [exact (R _ Hn)|exact Q]|]); cbn; repeat split; auto; lia.
  - intros r m x H. inversion H as [| | | | | | |r0 n Hn]; subst. split; [|intros _; exact (T_end n Hn)]. eexists. split; [exact (R _ Hn)|]. unfold Some_unit. cbn. repeat split; auto.
  - intros q n H. inversion H; subst. eexists. split; [exact Q|]. unfold Some_unit. cbn. repeat split; auto.
  - intros m q H. inversion H as [| | | | |n Hn| |]; subst. exact (T_ans n Hn).
  - intros m H. inversion H.
  - intros l p n H. inversion H as [| | | | | |k Hk|]; subst. eexists. split; [exact (R _ Hk)|]. cbn. repeat split; auto; lia.
  - intros m r q H. inversion H.
  - intros q' q H. inversion H.
  - intros q H. inversion H.
  - intros l a q n H _. inversion H as [| | | | |k Hk| |]; subst. exists (S a), Over. split; [exact (D_put a Hk)|lia].
Qed.
Theorem twice_calm : Core_less twice /\ ~ P_life twice /\ ~ Desync twice_deeds.
Proof. destruct twice_life as [A B]. split; [exact A|]. split; [exact B|]. exact (five_enough _ _ twice_backed A). Qed.
