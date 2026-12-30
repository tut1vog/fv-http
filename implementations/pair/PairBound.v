(** * IV1231, IV1232 (file PairBound): each deed is of its own message
      (IV-F600)

    [PairCover.Shown] says of a [Source], a [Behalf] and a [SelfMade] which
    places are registered for them.  Here is the other way about: what is
    registered at a place is about the message at that place, and nothing
    else is registered there.  A place on a line is one of one message
    ([PairLined.same_place]), so this holds whatever octets the messages are
    made of: two responses with the same text are at two places.

    - [Sourced]: six conditions on facts, beside [PairLined.Lined]: a
      response has one source, one source is passed on once, a response is not
      both made by the proxy and passed on, no two that were passed on are for
      one request, a request to the origin is for one of the client, and what
      was taken is not empty;
    - [passed_only], [passed_apart]: what is registered of a response that was
      passed on, and that two of them have two sources and two requests;
    - [own_only]: of one that the proxy made, that none was passed on there;
    - [behalf_only]: of a request to the origin;
    - [pair_sourced] (IV1232): the facts of the two nginx are such.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes.
From FvHttp Require TRCommon TRDesync.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide.
From DMNgxProxy Require NgxProxy NgxProxyLife.
From DMJoint Require PassOn.
From DMJoint Require Import NgxCorr ReqAgree RespAgree ReuseAgree PairFacts PairCause PairSD.
From IVPair Require Import PairLined.
From IVPair Require PairCover.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).
Local Abbreviation asks u := (Line (Up u) ToServer).
Local Abbreviation gives u := (Line (Up u) ToClient).

Section OF.
Variable F : nat -> cfact -> Prop.
Record Sourced : Prop := mkSourced {
  sr_one : forall k k' i u m u' m', F k (Source i u m) -> F k' (Source i u' m') -> u = u' /\ m = m';
  sr_once : forall k k' i i' u m, F k (Source i u m) -> F k' (Source i' u m) -> i = i';
  sr_own : forall k k' i u m, F k (SelfMade i) -> ~ F k' (Source i u m);
  sr_reply : forall k k' k1 k2 i i' u m u' m' n, F k (Source i u m) -> F k' (Source i' u' m') -> F k1 (Answer Down i n) -> F k2 (Answer Down i' n) -> i = i';
  sr_behalf : forall k k' u j n n', F k (Behalf u j n) -> F k' (Behalf u j n') -> n = n';
  sr_some : forall k l i a z g fin, F k (Got l i a z g fin) -> a < z }.
Hypotheses (L : Lined F) (S : Sourced).
Lemma got_place k k' l i i' a z g fin z' g' fin' : F k (Got l i a z g fin) -> F k' (Got l i' a z' g' fin') -> i = i'.
Proof.
  intros A B. pose proof (sr_some S _ _ _ _ _ _ _ A) as La. pose proof (sr_some S _ _ _ _ _ _ _ B) as Lb. destruct (li_got _ L _ _ _ _ _ _ _ A) as [(_ & Ba)|(z1 & g1 & P & _)].
  - exact (proj1 (li_bare _ L _ _ _ _ _ _ _ _ _ _ _ _ _ Ba A B ltac:(lia))).
  - destruct (li_got _ L _ _ _ _ _ _ _ B) as [(_ & Ba)|(z2 & g2 & P' & _)]; [destruct (Ba _ _ _ _ _ _ P)|exact (same_place _ L _ _ _ _ _ _ _ _ _ _ _ _ P P')].
Qed.
(** The response at [a] was made of the one at [a'] of [Up u], for the
    request at [q]; the messages at these places, by number. *)
Definition Passed_as (a u a' q i m n : nat) : Prop := exists k k' z g fin z' g' fin', F k (Source i u m) /\ F k (Put to_client i a z g fin) /\ F k' (Put (gives u) m a' z' g' fin') /\ F k (Answer Down i n) /\ Stands F Down n q.
Lemma passed_is p r q0 : Did F (TRDesync.Passed p r q0) -> exists a u a' q i m n, p = (to_client, a) /\ r = (gives u, a') /\ q0 = (from_client, q) /\ Passed_as a u a' q i m n.
Proof. intros D. inversion D; subst. do 7 eexists. do 3 (split; [reflexivity|]). do 8 eexists. eauto. Qed.
Lemma same_passed a u a' q i m n u1 a1 q1 i1 m1 n1 : Passed_as a u a' q i m n -> Passed_as a u1 a1 q1 i1 m1 n1 -> i = i1 /\ u = u1 /\ m = m1 /\ a' = a1 /\ n = n1 /\ q = q1.
Proof.
  intros (k & k' & z & g & fin & z' & g' & fin' & S1 & P1 & R1 & A1 & T1) (k0 & k0' & z0 & g0 & fin0 & z0' & g0' & fin0' & S2 & P2 & R2 & A2 & T2).
  pose proof (same_place _ L _ _ _ _ _ _ _ _ _ _ _ _ P1 P2) as <-. split; [reflexivity|]. destruct (sr_one S _ _ _ _ _ _ _ S1 S2) as (<- & <-). do 2 (split; [reflexivity|]). split; [exact (proj1 (li_start _ L _ _ _ _ _ _ _ _ _ _ _ _ R1 R2))|].
  pose proof (li_answer _ L _ _ _ _ _ _ A1 A2) as <-. split; [reflexivity|exact (stands_one _ L _ _ _ _ T1 T2)].
Qed.
(** IV1231 *)
Theorem passed_only k k' i u m a z g fin a' z' g' fin' r q0 : F k (Source i u m) -> F k (Put to_client i a z g fin) -> F k' (Put (gives u) m a' z' g' fin') -> Did F (TRDesync.Passed (to_client, a) r q0) ->
  r = (gives u, a') /\ exists k1 n q, q0 = (from_client, q) /\ F k1 (Answer Down i n) /\ Stands F Down n q.
Proof.
  intros S1 P1 R1 D. destruct (passed_is _ _ _ D) as (a0 & u1 & a1 & q1 & i1 & m1 & n1 & [= <-] & -> & -> & (k0 & k0' & z0 & g0 & fin0 & z0' & g0' & fin0' & S2 & P2 & R2 & A2 & T2)).
  pose proof (same_place _ L _ _ _ _ _ _ _ _ _ _ _ _ P1 P2) as <-. destruct (sr_one S _ _ _ _ _ _ _ S1 S2) as (<- & <-). rewrite (proj1 (li_start _ L _ _ _ _ _ _ _ _ _ _ _ _ R1 R2)). split; [reflexivity|]. exists k0, n1, q1. auto.
Qed.
(** Two responses to the client that were passed on have two sources, and are
    for two requests; and the other way about.  Of what they are made is not
    asked. *)
Theorem passed_apart p r q p' r' q' : Did F (TRDesync.Passed p r q) -> Did F (TRDesync.Passed p' r' q') -> (p = p' <-> r = r') /\ (p = p' <-> q = q').
Proof.
  intros D D'. destruct (passed_is _ _ _ D) as (a & u & a1 & q1 & i & m & n & -> & -> & -> & P). destruct (passed_is _ _ _ D') as (a' & u' & a1' & q1' & i' & m' & n' & -> & -> & -> & P').
  assert (One : a = a' -> u = u' /\ a1 = a1' /\ q1 = q1') by (intros <-; destruct (same_passed _ _ _ _ _ _ _ _ _ _ _ _ _ P P') as (_ & A1 & _ & A2 & _ & A3); auto).
  destruct P as (k & k1 & z & g & fin & z1 & g1 & fin1 & S1 & P1 & R1 & A1 & T1), P' as (k' & k1' & z' & g' & fin' & z1' & g1' & fin1' & S2 & P2 & R2 & A2 & T2).
  assert (At : i = i' -> a = a') by (intros <-; exact (proj1 (li_start _ L _ _ _ _ _ _ _ _ _ _ _ _ P1 P2))).
  split; (split; [intros [= E]; destruct (One E) as (-> & -> & ->); reflexivity|]).
  - intros [= Eu Ea]. subst u' a1'. pose proof (same_place _ L _ _ _ _ _ _ _ _ _ _ _ _ R1 R2) as <-. rewrite (At (sr_once S _ _ _ _ _ _ S1 S2)). reflexivity.
  - intros [= Eq]. subst q1'. assert (n = n') as <-.
    { destruct T1 as (k2 & z2 & g2 & f2 & T1), T2 as (k3 & z3 & g3 & f3 & T2). exact (got_place _ _ _ _ _ _ _ _ _ _ _ _ T1 T2). }
    rewrite (At (sr_reply S _ _ _ _ _ _ _ _ _ _ _ S1 S2 A1 A2)). reflexivity.
Qed.
(** At the place of one that the proxy made itself, none was passed on. *)
Theorem own_only k i a z g fin : F k (SelfMade i) -> F k (Put to_client i a z g fin) -> (forall r q, ~ Did F (TRDesync.Passed (to_client, a) r q)) /\ forall r, ~ Said F (TRCommon.Relays (to_client, a) r).
Proof.
  intros O P. split.
  - intros r q D. destruct (passed_is _ _ _ D) as (a0 & u & a1 & q1 & i1 & m & n & [= <-] & _ & _ & (k0 & k0' & z0 & g0 & fin0 & z0' & g0' & fin0' & S2 & P2 & _)). pose proof (same_place _ L _ _ _ _ _ _ _ _ _ _ _ _ P P2) as <-. exact (sr_own S _ _ _ _ _ O S2).
  - intros r D. inversion D; subst. match goal with A : F _ (Put to_client _ a _ _ _), B : F _ (Source _ _ _) |- _ => pose proof (same_place _ L _ _ _ _ _ _ _ _ _ _ _ _ P A) as <-; exact (sr_own S _ _ _ _ _ O B) end.
Qed.
(** And what is said to be the proxy's own is a response that it made. *)
Theorem own_is p : Said F (TRCommon.Own p) -> exists k i a z g fin, p = (to_client, a) /\ F k (SelfMade i) /\ F k (Put to_client i a z g fin).
Proof. intros D. inversion D; subst. do 6 eexists. eauto. Qed.
Theorem behalf_only k k' u j n a z g fin q0 : F k (Behalf u j n) -> F k' (Put (asks u) j a z g fin) -> Did F (TRDesync.Behalf (asks u, a) q0) -> exists q, q0 = (from_client, q) /\ Stands F Down n q /\ forall q', Stands F Down n q' -> q' = q.
Proof.
  intros B P D. inversion D; subst. match goal with A : F _ (Put (asks u) _ a _ _ _), B1 : F _ (Behalf u _ _), T : Stands F Down _ ?q |- _ => pose proof (same_place _ L _ _ _ _ _ _ _ _ _ _ _ _ P A) as <-; pose proof (sr_behalf S _ _ _ _ _ _ B B1) as <-; exists q; split; [reflexivity|]; split; [exact T|]; intros q' T'; exact (stands_one _ L _ _ _ _ T' T) end.
Qed.
End OF.

(** ** The facts of the two nginx *)
Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Jt := (joint (NgxProxy.nginx_proxy cd1 (zs hostv)) (sized_origin cd2)).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Variables (h : nat -> Jt) (M : nat).
Hypotheses (H : jo_hist (NgxProxy.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl B h M) (Do : Domain cd1 cd2 hostv Cl B (h M)).
Local Abbreviation F := (Upto cd1 cd2 hostv h M).
Local Abbreviation last f := (PairFacts.jsays cd1 cd2 hostv (h M) f).
Lemma at_last k f : Lasting f = true -> F k f -> last f.
Proof. intros La (K & X). exact (lasting_along _ _ _ _ _ Ct1 Ct2 Nh Ex h M f k M H Do La K (le_n M) X). Qed.
(** IV1232 *)
Theorem pair_sourced : Sourced F.
Proof.
  assert (Up0 : forall i u m, last (Source i u m) -> u = 0) by (intros i u m X; exact (proj1 (passed_cause _ _ _ _ _ Ct1 Ct2 Nh Ex (h M) i u m Do X))).
  assert (Ap : forall i m i' m', last (Source i 0 m) -> last (Source i' 0 m') -> exists n n', last (Answer Down i n) /\ last (Answer Down i' n') /\ (m = m' <-> n = n') /\ (m = m' <-> i = i')).
  { intros i m i' m' X X'. pose proof X as I. pose proof X' as I'. unfold PairFacts.jsays in I, I'. cbn [says] in I, I'. pose proof (px_of _ _ _ _ _ _ (proj1 Do)) as R1. pose proof (proj1 (XL.px_src _ _ _ R1)) as Sr. destruct (XL.so_of _ _ _ Sr _ _ _ I) as (e & _ & (E & _) & _), (XL.so_of _ _ _ Sr _ _ _ I') as (e' & _ & (E' & _) & _).
    exists (D.e_no e), (D.e_no e'). split; [unfold PairFacts.jsays; cbn [says gave_for]; rewrite E; reflexivity|]. split; [unfold PairFacts.jsays; cbn [says gave_for]; rewrite E'; reflexivity|]. exact (DMJoint.PassOn.passed_apart _ _ _ _ _ (h M) i i' m m' e e' Do I I' E E'). }
  assert (An : forall i n n', last (Answer Down i n) -> last (Answer Down i n') -> n = n') by (unfold PairFacts.jsays; cbn [says]; congruence).
  constructor.
  - intros k k' i u m u' m' X X'. apply at_last in X, X'; try reflexivity. pose proof (Up0 _ _ _ X). pose proof (Up0 _ _ _ X'). subst u u'. split; [reflexivity|]. destruct (Ap _ _ _ _ X X') as (n & n' & _ & _ & _ & Q). apply Q. reflexivity.
  - intros k k' i i' u m X X'. apply at_last in X, X'; try reflexivity. pose proof (Up0 _ _ _ X). subst u. destruct (Ap _ _ _ _ X X') as (n & n' & _ & _ & _ & Q). apply Q. reflexivity.
  - intros k k' i u m X X'. apply at_last in X, X'; try reflexivity. destruct (own_cause _ _ _ _ _ Ct1 Ct2 Nh Ex (h M) i Do X) as (_ & _ & _ & _ & _ & No). exact (No u m X').
  - intros k k' k1 k2 i i' u m u' m' n X X' A A'. apply at_last in X, X', A, A'; try reflexivity. pose proof (Up0 _ _ _ X). pose proof (Up0 _ _ _ X'). subst u u'. destruct (Ap _ _ _ _ X X') as (n1 & n1' & A1 & A1' & Q1 & Q2). apply Q2, Q1. rewrite (An _ _ _ A1 A), (An _ _ _ A1' A'). reflexivity.
  - intros k k' u j n n' X X'. apply at_last in X, X'; try reflexivity. unfold PairFacts.jsays in X, X'. cbn [says] in X, X'. congruence.
  - intros k l i a z g fin X. exact (PairCover.got_nonempty _ _ _ _ _ Ct1 Ct2 (h k) l i a z g fin (hist_dom _ _ _ _ _ h M H Do k (proj1 X)) (proj2 X)).
Qed.
End PAIR.
