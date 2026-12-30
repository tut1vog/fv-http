(** * IV1201, IV1202 (file PairLined): what the facts of a pair have to show

    [CommFacts.cfact] tells what a client, a proxy and an origin did, and
    [PairSD.Said], [PairSD.Did] say it in the words of SD 2.0.  Here [F k f]
    is any such account: at the moment [k], [f] is so.  [Lined F] are
    conditions on it: how messages lie on a line, what a reader took of what
    was written, and which books agree.  None of them names a clause of the
    core, a deed or a desync.

    - [core_lined]: then the five clauses of the core hold of [Said F];
    - [backed_lined]: and the deeds [Did F] are backed, all eleven;
    - [no_desync_lined]: so there is no desync in the sense of SD 2.0, with
      the units that were taken of nothing.

    A line may have a reader only ([Bare]): nothing is known of its writer.
    Then the claims of the reader are only set against each other.

    No implementation is named here.  That the facts are those of the
    programs, and that no deed is left out, is not said by these theorems:
    an account of nothing is [Lined].  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice TRHistMade.
From DMCommon Require Import Facts CommFacts.
From DMJoint Require Import PairSD.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Section LINED.
Variable F : nat -> cfact -> Prop.
Definition Bare (l : line) : Prop := forall k i a z g fin, ~ F k (Put l i a z g fin).
Record Lined : Prop := mkLined {
  li_start : forall k k' l i a z g fin a' z' g' fin', F k (Put l i a z g fin) -> F k' (Put l i a' z' g' fin') -> a = a' /\ fin = fin';
  li_apart : forall k k' l i m a z g fin a' z' g' fin', i < m -> F k (Put l i a z g fin) -> F k' (Put l m a' z' g' fin') -> z <= a';
  li_some : forall k l i a z g fin, F k (Put l i a z g fin) -> a < z;
  li_full : forall k k' l i a z fin a' z' g' fin', F k (Put l i a z Complete fin) -> F k' (Put l i a' z' g' fin') -> z' <= z /\ g' <> GivenUp;
  li_broke : forall k k' l i a z g fin a' z' fin', Broke F k l i a z g fin -> F k' (Put l i a' z' Complete fin') -> ~ F k' (Written l z');
  li_got : forall k l i a z g fin, F k (Got l i a z g fin) -> (ln_way l = ToServer /\ Bare l) \/ exists z' g', F k (Put l i a z' g' fin) /\ z <= z' /\ F k (Written l z) /\ (g = Complete -> g' = Complete /\ z = z');
  li_bare : forall k k' l i a z g fin i' a' z' g' fin', Bare l -> F k (Got l i a z g fin) -> F k' (Got l i' a' z' g' fin') -> Nat.max a a' < Nat.min z z' -> i = i' /\ a = a' /\ fin = fin' /\ (g = Complete -> z' <= z);
  li_from : forall k k' l i a z g fin a' z' g' fin', F k (Got l i a z g fin) -> F k' (Got l i a' z' g' fin') -> a = a';
  li_answer : forall k k' c i j j', F k (Answer c i j) -> F k' (Answer c i j') -> j = j';
  li_gave : forall k c i a z g fin, F k (Put (Line c ToClient) i a z g fin) -> exists j, F k (Answer c i j);
  li_took : forall k c i a z g fin, F k (Got (Line c ToClient) i a z g fin) -> exists j, F k (Paired c i j);
  li_paired : forall k c i j, F k (Paired c i j) -> F k (Answer c i j);
  li_chain : forall k k1 k2 k3 i u m j n n', F k (Source i u m) -> F k1 (Answer (Up u) m j) -> F k2 (Behalf u j n) -> F k3 (Answer Down i n') -> n = n';
  li_written : forall k l n m, F k (Written l n) -> m <= n -> F k (Written l m);
  li_made : forall k l n, F k (Arrived l n) -> F k (Generated l n) }.
Hypothesis L : Lined.
Local Abbreviation says c := (Said F (TRCommon.Says c)).

(** ** Messages of a line *)
Lemma same_number k k' l i i' a z g fin a' z' g' fin' x : F k (Put l i a z g fin) -> F k' (Put l i' a' z' g' fin') -> a <= x < z -> a' <= x < z' -> i = i'.
Proof.
  intros P P' R R'. destruct (Nat.lt_trichotomy i i') as [Q|[Q|Q]]; [|exact Q|].
  - pose proof (li_apart L _ _ _ _ _ _ _ _ _ _ _ _ _ Q P P'). lia.
  - pose proof (li_apart L _ _ _ _ _ _ _ _ _ _ _ _ _ Q P' P). lia.
Qed.
Lemma same_place k k' l i i' a z g fin z' g' fin' : F k (Put l i a z g fin) -> F k' (Put l i' a z' g' fin') -> i = i'.
Proof. intros P P'. pose proof (li_some L _ _ _ _ _ _ _ P). pose proof (li_some L _ _ _ _ _ _ _ P'). apply (same_number _ _ _ _ _ _ _ _ _ _ _ _ _ a P P'); lia. Qed.
(** The exchange of message [i] of a line, whenever it was told. *)
Definition Named (l : line) (i x : nat) : Prop := exists k, Of F k l i x.
Lemma named_one l i x y : Named l i x -> Named l i y -> x = y.
Proof. intros (k & A) (k' & B). unfold Of in *. destruct (ln_way l); [congruence|]. destruct A as (j & A & ->), B as (j' & B & ->). rewrite (li_answer L _ _ _ _ _ _ A B). reflexivity. Qed.

(** ** What a claim is about *)
Record Of_put (c : TRCommon.claim) (k i z : nat) (g : grade) : Prop := mkOfPut {
  op_put : F k (Put (TRCommon.c_line c) i (TRCommon.c_from c) z g (TRCommon.c_last c));
  op_some : TRCommon.c_from c < TRCommon.c_to c; op_to : TRCommon.c_to c <= z;
  op_sent : F k (Written (TRCommon.c_line c) (TRCommon.c_to c));
  op_who : forall x, TRCommon.c_who c = Some x -> Named (TRCommon.c_line c) i x;
  op_whole : TRCommon.c_ext c = TRCommon.Whole -> g = Complete /\ TRCommon.c_to c = z;
  op_broken : TRCommon.c_ext c = TRCommon.Broken -> Broke F k (TRCommon.c_line c) i (TRCommon.c_from c) z g (TRCommon.c_last c) }.
Record Of_got (c : TRCommon.claim) (k i : nat) (g : grade) : Prop := mkOfGot {
  og_bare : Bare (TRCommon.c_line c);
  og_got : F k (Got (TRCommon.c_line c) i (TRCommon.c_from c) (TRCommon.c_to c) g (TRCommon.c_last c));
  og_some : TRCommon.c_from c < TRCommon.c_to c;
  og_who : forall x, TRCommon.c_who c = Some x -> Named (TRCommon.c_line c) i x;
  og_ext : TRCommon.c_ext c = read_ext g }.
Lemma read_whole g : read_ext g = TRCommon.Whole -> g = Complete. Proof. destruct g; [discriminate|reflexivity|discriminate]. Qed.
Lemma read_unbroken g : read_ext g <> TRCommon.Broken. Proof. destruct g; discriminate. Qed.
Lemma claim_of c : says c -> (exists k i z g, Of_put c k i z g) \/ exists k i g, Of_got c k i g.
Proof.
  assert (Rd : forall k l i a z g fin w, F k (Got l i a z g fin) -> a < z -> (forall x, w = Some x -> Named l i x) -> let c := TRCommon.Claim w l a z (read_ext g) fin in (exists k i z g, Of_put c k i z g) \/ exists k i g, Of_got c k i g).
  { intros k l i a z g fin w G Lz W c0. destruct (li_got L _ _ _ _ _ _ _ G) as [(_ & B)|(z' & g' & P & Le & Wr & E)].
    - right. exists k, i, g. split; cbn; auto.
    - left. exists k, i, z', g'. split; cbn; auto; intros Q; [exact (E (read_whole _ Q))|destruct (read_unbroken _ Q)]. }
  intros S. remember (TRCommon.Says c) as f eqn:Ef. destruct S as [k l i a z g fin n x P W Ln Le O|k l i a z fin x P W Lz O|k l i a z g fin n x B W Ln Le O|k c0 i a z g fin G Lz|k c0 i j a z g fin G Pr Lz| | | | | |]; try discriminate Ef; injection Ef as <-.
  - left. exists k, i, z, g. split; cbn; auto; try discriminate. intros y [= <-]. exists k. exact O.
  - left. exists k, i, z, Complete. split; cbn; auto; try discriminate. intros y [= <-]. exists k. exact O.
  - left. exists k, i, z, g. split; cbn; auto; try discriminate; [exact (proj1 B)|]. intros y [= <-]. exists k. exact O.
  - exact (Rd _ _ _ _ _ _ _ None G Lz ltac:(discriminate)).
  - refine (Rd _ _ _ _ _ _ _ (Some _) G Lz _). intros x [= <-]. exists k. exists j. split; [exact (li_paired L _ _ _ _ Pr)|reflexivity].
Qed.
Lemma puts_within c d k i z g k' i' z' g' : Of_put c k i z g -> Of_put d k' i' z' g' -> TRCommon.c_line c = TRCommon.c_line d -> i = i' -> TRCommon.Within c d.
Proof.
  intros C D El <- W. destruct (op_whole _ _ _ _ _ C W) as (-> & Ez). pose proof (op_put _ _ _ _ _ C) as P. pose proof (op_put _ _ _ _ _ D) as P'. rewrite <- El in P'.
  destruct (li_full L _ _ _ _ _ _ _ _ _ _ _ P P') as (Le & _). split; [pose proof (op_to _ _ _ _ _ D); lia|]. intros Br. pose proof (op_broken _ _ _ _ _ D Br) as B. rewrite <- El in B. apply (li_broke L _ _ _ _ _ _ _ _ _ _ _ B P). rewrite <- Ez. exact (op_sent _ _ _ _ _ C).
Qed.
Lemma line_lined c d : says c -> says d -> TRCommon.Meet c d -> TRCommon.Agree c d.
Proof.
  intros Sc Sd (El & M). destruct (claim_of _ Sc) as [(k & i & z & g & C)|(k & i & g & C)], (claim_of _ Sd) as [(k' & i' & z' & g' & D)|(k' & i' & g' & D)].
  - pose proof (op_put _ _ _ _ _ C) as P. pose proof (op_put _ _ _ _ _ D) as P'. rewrite <- El in P'. pose proof (op_to _ _ _ _ _ C) as Tc. pose proof (op_to _ _ _ _ _ D) as Td.
    assert (i = i') as <- by (apply (same_number _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.max (TRCommon.c_from c) (TRCommon.c_from d)) P P'); lia).
    destruct (li_start L _ _ _ _ _ _ _ _ _ _ _ _ P P') as (Ea & Ef). split; [|split; [exact Ea|split; [exact Ef|split]]].
    + intros x y X Y. apply (op_who _ _ _ _ _ C) in X. apply (op_who _ _ _ _ _ D) in Y. rewrite <- El in Y. exact (named_one _ _ _ _ X Y).
    + exact (puts_within _ _ _ _ _ _ _ _ _ _ C D El eq_refl).
    + exact (puts_within _ _ _ _ _ _ _ _ _ _ D C (eq_sym El) eq_refl).
  - destruct (og_bare _ _ _ _ D k i (TRCommon.c_from c) z g (TRCommon.c_last c)). rewrite <- El. exact (op_put _ _ _ _ _ C).
  - destruct (og_bare _ _ _ _ C k' i' (TRCommon.c_from d) z' g' (TRCommon.c_last d)). rewrite El. exact (op_put _ _ _ _ _ D).
  - pose proof (og_bare _ _ _ _ C) as B. pose proof (og_got _ _ _ _ C) as G. pose proof (og_got _ _ _ _ D) as G'. rewrite <- El in G'.
    destruct (li_bare L _ _ _ _ _ _ _ _ _ _ _ _ _ B G G' M) as (<- & Ea & Ef & W). destruct (li_bare L _ _ _ _ _ _ _ _ _ _ _ _ _ B G' G ltac:(lia)) as (_ & _ & _ & W').
    split; [|split; [exact Ea|split; [exact Ef|split]]].
    + intros x y X Y. apply (og_who _ _ _ _ C) in X. apply (og_who _ _ _ _ D) in Y. rewrite <- El in Y. exact (named_one _ _ _ _ X Y).
    + intros Q. rewrite (og_ext _ _ _ _ C) in Q. split; [exact (W (read_whole _ Q))|rewrite (og_ext _ _ _ _ D); apply read_unbroken].
    + intros Q. rewrite (og_ext _ _ _ _ D) in Q. split; [exact (W' (read_whole _ Q))|rewrite (og_ext _ _ _ _ C); apply read_unbroken].
Qed.

(** ** The other clauses *)
(** The request that begins where the server reads its [j]-th. *)
Lemma stands_put c j q k i z g fin : Stands F c j q -> F k (Put (Line c ToServer) i q z g fin) -> i = j.
Proof.
  intros (k0 & z0 & g0 & fin0 & G) P. destruct (li_got L _ _ _ _ _ _ _ G) as [(_ & B)|(z' & g' & P' & _)]; [destruct (B _ _ _ _ _ _ P)|]. exact (same_place _ _ _ _ _ _ _ _ _ _ _ _ P P').
Qed.
Lemma stands_one c j q q' : Stands F c j q -> Stands F c j q' -> q = q'.
Proof. intros (k & z & g & fin & G) (k' & z' & g' & fin' & G'). exact (li_from L _ _ _ _ _ _ _ _ _ _ _ _ G G'). Qed.
Lemma answers_of m q : Said F (TRCommon.Answers m q) -> exists c k i j z g fin, m = (Line c ToClient, fst (snd m, tt)) /\ q = (Line c ToServer, snd q) /\ F k (Answer c i j) /\ F k (Put (Line c ToClient) i (snd m) z g fin) /\ Stands F c j (snd q).
Proof. intros S. inversion S as [| | | | |k c i j a z g fin q0 A P St| | | | |]; subst. exists c, k, i, j, z, g, fin. cbn. auto. Qed.
(** Of a request whose writer is not known, nobody says the exchange. *)
Lemma bare_server d c : says d -> TRCommon.c_line d = Line c ToServer -> Bare (Line c ToServer) -> TRCommon.c_who d = None.
Proof.
  intros S E B. remember (TRCommon.Says d) as f eqn:Ef. destruct S as [k l i a z g fin n x P W Ln Le O|k l i a z fin x P W Lz O|k l i a z g fin n x P W Ln Le O|k c0 i a z g fin G Lz|k c0 i j a z g fin G Pr Lz| | | | | |]; try discriminate Ef; injection Ef as <-; cbn in *; try discriminate E; try reflexivity; subst l.
  - destruct (B _ _ _ _ _ _ P).
  - destruct (B _ _ _ _ _ _ P).
  - destruct (B _ _ _ _ _ _ (proj1 P)).
Qed.
Theorem core_lined : TRCommon.Core (Said F).
Proof.
  constructor.
  - exact line_lined.
  - intros m q c d x y A Sc Sd Ec Ed Uc Ud Wc Wd. destruct (answers_of _ _ A) as (b & k & i & j & z & g & fin & Em & Eq & An & P & St). destruct m as (lm & am), q as (lq & aq). cbn [fst snd] in *. injection Em as ->. injection Eq as ->.
    unfold TRCommon.c_at in Ec, Ed. injection Ec as Lc Fc. injection Ed as Ld Fd.
    assert (X : x = xid b j).
    { destruct (claim_of _ Sc) as [(k1 & i1 & z1 & g1 & C)|(k1 & i1 & g1 & C)].
      - pose proof (op_put _ _ _ _ _ C) as P1. rewrite Lc, Fc in P1. assert (i1 = i) as -> by exact (same_place _ _ _ _ _ _ _ _ _ _ _ _ P1 P). destruct (op_who _ _ _ _ _ C _ Wc) as (k2 & O). rewrite Lc in O. destruct O as (j' & A' & ->). cbn in A'. rewrite (li_answer L _ _ _ _ _ _ A' An). reflexivity.
      - pose proof (og_bare _ _ _ _ C) as B. rewrite Lc in B. destruct (B _ _ _ _ _ _ P). }
    assert (Y : y = xid b j).
    { destruct (claim_of _ Sd) as [(k1 & i1 & z1 & g1 & C)|(k1 & i1 & g1 & C)].
      - pose proof (op_put _ _ _ _ _ C) as P1. rewrite Ld, Fd in P1. assert (i1 = j) as -> by exact (stands_put _ _ _ _ _ _ _ _ St P1). destruct (op_who _ _ _ _ _ C _ Wd) as (k2 & O). rewrite Ld in O. exact O.
      - pose proof (og_bare _ _ _ _ C) as B. rewrite Ld in B. rewrite (bare_server _ _ Sd Ld B) in Wd. discriminate Wd. }
    congruence.
  - intros m q r A R. split; [intros S; inversion S|]. intros q' A'. split; [intros S; destruct (answers_of _ _ A') as (b & _ & _ & _ & _ & _ & _ & _ & Eq & _); inversion S; subst; discriminate Eq|].
    intros q0 R'. destruct (answers_of _ _ A) as (b & k & i & j & z & g & fin & Em & Eq & An & P & St). destruct (answers_of _ _ A') as (b' & k' & i' & j' & z' & g' & fin' & Em' & Eq' & An' & P' & St'). destruct m as (lm & am), q as (lq & aq), r as (lr & ar), q' as (lq' & aq'). cbn [fst snd] in *. injection Em as ->. injection Eq as ->. injection Em' as ->. injection Eq' as ->.
    inversion R as [| | | | | |k1 k2 i1 u m1 a1 z1 g1 fin1 a2 z2 g2 fin2 Sr P1 P2|k1 u j1 n1 a1 z1 g1 fin1 q1 Bh P1 Sq| | |]; subst. inversion R' as [| | | | | | |k3 u3 j3 n3 a3 z3 g3 fin3 q3 Bh P3 Sq| | |]; subst.
    assert (i1 = i) as -> by exact (same_place _ _ _ _ _ _ _ _ _ _ _ _ P1 P). assert (m1 = i') as -> by exact (same_place _ _ _ _ _ _ _ _ _ _ _ _ P2 P'). assert (j3 = j') as -> by exact (stands_put _ _ _ _ _ _ _ _ St' P3).
    assert (n3 = j) as -> by exact (li_chain L _ _ _ _ _ _ _ _ _ _ Sr An' Bh An). rewrite (stands_one _ _ _ _ Sq St). reflexivity.
  - intros m c S. inversion S.
  - intros m b b' S S'. assert (E : forall x, Said F (TRCommon.Exits m x) -> x = false) by (intros x X; inversion X; reflexivity). rewrite (E _ S), (E _ S'). reflexivity.
Qed.

(** ** The deeds are backed *)
Lemma named_of k l i a z g fin : F k (Put l i a z g fin) -> exists x, Of F k l i x.
Proof. intros P. unfold Of. destruct l as [c []]; cbn; [eauto|]. destruct (li_gave L _ _ _ _ _ _ _ P) as (j & A). eauto. Qed.
(** A message of which an octet was sent is claimed so far. *)
Lemma sent_part k l i a z g fin n x : F k (Put l i a z g fin) -> F k (Written l n) -> a < n -> Of F k l i x -> exists m, a < m /\ says (TRCommon.Claim (Some x) l a m TRCommon.Part fin).
Proof. intros P W Ln O. pose proof (li_some L _ _ _ _ _ _ _ P). exists (Nat.min n z). split; [lia|]. eapply S_part; [exact P|refine (li_written L _ _ _ (Nat.min n z) W _); lia|lia|lia|exact O]. Qed.
Lemma got_says k l i a z g fin : F k (Got l i a z g fin) -> a < z -> exists w, says (TRCommon.Claim w l a z (read_ext g) fin).
Proof. intros G Lz. destruct l as [c []]; [exists None; eapply S_took; eassumption|]. destruct (li_took L _ _ _ _ _ _ _ G) as (j & Pr). eexists. eapply S_read; eassumption. Qed.
Theorem backed_lined : TRTwice.Backed (Said F) (Did F).
Proof.
  constructor.
  - intros l a z e D. inversion D as [k l0 i a0 z0 g fin n P W Ln Le|k l0 i a0 z0 fin P W Lz|k l0 i a0 z0 g fin n B W Ln Le| | | | | | | |]; subst.
    + destruct (named_of _ _ _ _ _ _ _ P) as (x & O). eexists. split; [eapply S_part; eassumption|]. cbn. repeat split; discriminate.
    + destruct (named_of _ _ _ _ _ _ _ P) as (x & O). eexists. split; [eapply S_whole; eassumption|]. cbn. repeat split; discriminate.
    + destruct (named_of _ _ _ _ _ _ _ (proj1 B)) as (x & O). eexists. split; [eapply S_broken; eassumption|]. cbn. repeat split; discriminate.
  - intros l a z v D. inversion D as [| | |k l0 i a0 z0 g fin G Lz| | | | | | |]; subst. destruct (got_says _ _ _ _ _ _ _ G Lz) as (w & S). eexists. split; [exact S|]. cbn. repeat split; auto. destruct g; [discriminate|reflexivity|discriminate].
  - intros r m x D. inversion D as [| | | | |k c i a z g fin n P W Ln Lz|k c i a z g fin G Lz| | | |]; subst.
    + destruct (named_of _ _ _ _ _ _ _ P) as (x & O). destruct (sent_part _ _ _ _ _ _ _ _ _ P W Ln O) as (m & Lm & S). split; [eexists; split; [exact S|]; unfold TRCommon.Some_unit; cbn; repeat split; [exact Lm|destruct fin; reflexivity]|]. destruct fin; [intros _; eapply S_over; exact P|discriminate].
    + destruct (got_says _ _ _ _ _ _ _ G Lz) as (w & S). split; [eexists; split; [exact S|]; unfold TRCommon.Some_unit; cbn; repeat split; [exact Lz|destruct fin; reflexivity]|]. destruct fin; [intros _; eapply S_over_read; exact G|discriminate].
  - intros q n D. inversion D as [| | | |k c i a z g fin n0 P W Ln Lz| | | | | |]; subst. destruct (sent_part _ _ _ _ _ _ _ _ (xid c i) P W Ln eq_refl) as (m & Lm & S). eexists. split; [exact S|]. unfold TRCommon.Some_unit. cbn. auto.
  - intros m q D. inversion D; subst. eapply S_answer; eassumption.
  - intros m D. inversion D.
  - intros l p n D. inversion D as [| | | | | | | |k c i j a z g fin p0 G Pr R| |]; subst. eexists. split; [eapply S_read; [exact G|exact Pr|lia]|]. cbn. auto.
  - intros m r q D. inversion D as [| | | | | | | | |k k' i u m0 n a z g fin a' z' g' fin' q0 Sr P A P' St|]; subst. split; [eapply S_answer; eassumption|eapply S_from; eassumption].
  - intros q' q D. inversion D; subst. eapply S_behalf; eassumption.
  - intros q D. inversion D.
  - intros l a q n Dm Du. inversion Dm as [| | | | | | |k c i j a0 z g fin q0 A P St| | |]; subst. inversion Du as [| | | | | | | |k' c' i' j' a' z' g' fin' p G Pr R| |]; subst.
    destruct (li_got L _ _ _ _ _ _ _ G) as [(Q & _)|(z1 & g1 & P1 & Le & W & _)]; [discriminate Q|]. pose proof (li_some L _ _ _ _ _ _ _ P) as So.
    assert (i' = i) as -> by (apply (same_number _ _ _ _ _ _ _ _ _ _ _ _ _ a P1 P); lia). destruct (li_start L _ _ _ _ _ _ _ _ _ _ _ _ P1 P) as (-> & _). exists z', TRDesync.Open_. split; [|lia]. eapply D_part; [exact P1|exact W|lia|exact Le].
Qed.

(** ** What is taken *)
(** [PairSD.Took_D] has the octets that a client took.  A server takes those
    of its request too, for the exchange that this request opens. *)
Definition Took_all (l : line) (p x : nat) : Prop := Took_D F l p x \/ exists k c i a z g fin, l = Line c ToServer /\ ~ Bare l /\ F k (Got l i a z g fin) /\ a <= p < z /\ x = xid c i.
(** An octet that no writer made, or that no writer is known to have put in a
    message. *)
Definition Unsent_all (l : line) (p : nat) : Prop := Unsent_D F l p \/ TRHistMade.Nowhere (Did F) l p.
Lemma took_put l p x : Took_all l p x -> exists k i a z z' g fin, F k (Put l i a z' g fin) /\ a <= p < z /\ z <= z' /\ F k (Written l z) /\ Named l i x.
Proof.
  intros [(k & c & i & j & a & z & g & fin & -> & G & Pr & R & ->)|(k & c & i & a & z & g & fin & -> & N & G & R & ->)]; destruct (li_got L _ _ _ _ _ _ _ G) as [(Q & B)|(z' & g' & P & Le & W & _)]; try contradiction; try discriminate Q;
    exists k, i, a, z, z', g', fin; do 4 (split; [assumption|]); exists k; [exists j; split; [exact (li_paired L _ _ _ _ Pr)|reflexivity]|reflexivity].
Qed.
Lemma took_once l p x x' : Took_all l p x -> Took_all l p x' -> x = x'.
Proof.
  intros T T'. destruct (took_put _ _ _ T) as (k & i & a & z & z1 & g & fin & P & R & Le & _ & N), (took_put _ _ _ T') as (k' & i' & a' & z' & z1' & g' & fin' & P' & R' & Le' & _ & N').
  assert (i = i') as <- by (apply (same_number _ _ _ _ _ _ _ _ _ _ _ _ _ p P P'); lia). exact (named_one _ _ _ _ N N').
Qed.
Theorem sourced_lined l p x : Took_all l p x -> ~ Unsent_all l p.
Proof.
  intros T [(k & A & N)|N]; [exact (N (li_made L _ _ _ A))|]. destruct (took_put _ _ _ T) as (k & i & a & z & z' & g & fin & P & R & Le & W & _). exact (N a z TRDesync.Open_ (D_part _ _ _ _ _ _ _ _ _ P W ltac:(lia) Le) R).
Qed.
Theorem units_lined : TRCommon.Core (TRUnits.With_units (Said F) Took_all Unsent_all).
Proof.
  pose proof (TRTwice.five_enough _ _ backed_lined core_lined) as N. apply (TRUnits.units_core (Said F) (Did F) Took_all Unsent_all took_once); [split; intros _; [exact N|exact core_lined]|].
  rewrite TRUnits.desync_u_is. intros [X|(l & p & n & T & U)]; [exact (N X)|exact (sourced_lined _ _ _ T U)].
Qed.
Theorem no_desync_lined : ~ TRUnits.Desync_u (Did F) Took_all Unsent_all.
Proof. exact (TRHistMade.five_enough_u _ _ _ _ backed_lined units_lined). Qed.
End LINED.
