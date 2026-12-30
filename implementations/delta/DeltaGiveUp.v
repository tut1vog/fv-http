(** * IV1021 (file DeltaGiveUp): a request that its sender gave up

    [DeltaHalf] says of a response that its sender closed before the end of
    it: it is broken there.  Of a request it says only how far it went
    (IV-O442).  A proxy may close its connection to the server in the midst
    of a request; a server that took such a request for a whole one would not
    be found.  Here the rule is added, for any pair of implementations.

    [Ab k c]: at the moment [k] the one who sends requests on [c] has closed
    its direction.  One thing is asked of it: nothing is sent there later
    ([Stop]).  [Said_a], [Did_a] are [Said_h], [Did_h] with one rule more
    each: the request that was sent in part is given up where the octets
    end.  What is taken does not change, and [unsent_a]: nor what is unsent.

    [no_desync_up]: with the new deeds there is no desync either.  Without
    [Ab] it is [DeltaReuse.no_desync_any].  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes RRole HFSeq HFXOctets.
From IVDelta Require Import DeltaFact DeltaLaid DeltaFactTR DeltaCore DeltaHalf.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice TRHistMade.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation tfact := (@TRCommon.fact xid line).
Local Abbreviation tdeed := (TRDesync.deed line).
Local Abbreviation req c := ((c, ToServer) : line).
Section OF.
Variables (F : nat -> ifact -> Prop) (M : nat).
Hypothesis L : Laid F M.
Variable Pt : nat -> conn -> dir -> nat -> nat -> nat -> Prop.
Hypothesis Ask : forall k c i a z, Pt k c ToServer i a z -> exists n s, F k (FPut c i a n) /\ F k (FSent c ToServer s) /\ a < z <= a + n /\ z <= length s.
Hypothesis Rsp : forall k c i a z, Pt k c ToClient i a z -> exists s, F k (FSent c ToClient s) /\ a < z <= length s /\
  ((exists p t fin, F k (FGave c p i a t fin) /\ z <= a + length t) \/ exists g, c = Front /\ F k (FGoing g) /\ go_at g = a /\ go_no g = i /\ z <= a + length (go_text g)).
Variable Ab : nat -> conn -> Prop.
Hypothesis Stop : forall k k' c z z', Ab k c -> F k (FSent c ToServer z) -> F k' (FSent c ToServer z') -> length z' <= length z.
Local Abbreviation Sh := (Said_h F Pt).
Local Abbreviation Dh := (Did_h F Pt).
Local Abbreviation Th := (Took_h F Pt).

(** Request [i] of [c] went from [a] to [e], and no farther. *)
Definition Up (c : conn) (i a e : nat) : Prop := exists k n z, F k (FPut c i a n) /\ F k (FSent c ToServer z) /\ Ab k c /\ e = length z /\ a < e < a + n.
Inductive Said_a : tfact -> Prop :=
| SA_said f : Sh f -> Said_a f
| SA_up c i a e : Up c i a e -> Said_a (TRCommon.Says (TRCommon.Claim (Some (who c i)) (req c) a e TRCommon.Broken true)).
Inductive Did_a : tdeed -> Prop :=
| DA_did d : Dh d -> Did_a d
| DA_up c i a e : Up c i a e -> Did_a (TRDesync.Put (req c) a e TRDesync.Cut).
Definition Unsent_a (l : line) (x : nat) : Prop := TRHistMade.Nowhere Did_a l x.

(** The same request, as it was claimed before. *)
Lemma up_put c i a e : Up c i a e -> Sh (TRCommon.Says (TRCommon.Claim (Some (who c i)) (req c) a e TRCommon.Part true)) /\ Dh (TRDesync.Put (req c) a e TRDesync.Open_).
Proof.
  intros (k & n & z & P & Z & _ & -> & R). assert (E : Nat.min (a + n) (length z) = length z) by lia. assert (Q : (a + n <=? length z) = false) by (apply Nat.leb_gt; lia). split.
  - apply SH_said. pose proof (S_put F _ _ _ _ _ _ P Z) as S. unfold said_ext in S. rewrite E, Q in S. exact S.
  - apply DH_did. pose proof (D_put F _ _ _ _ _ _ P Z) as D. unfold done_of in D. rewrite E, Q in D. exact D.
Qed.
Lemma unsent_a l x : Unsent_a l x <-> Unsent_h F Pt l x.
Proof.
  split; intros N a z e D R; [exact (N a z e (DA_did _ D) R)|]. inversion D as [d D'|c i a0 e0 U]; subst; [exact (N _ _ _ D' R)|]. exact (N _ _ _ (proj2 (up_put _ _ _ _ U)) R).
Qed.
(** A claim to the whole of a request: all of it was sent. *)
Lemma whole_sent c b : Sh (TRCommon.Says c) -> TRCommon.c_line c = req b -> TRCommon.c_ext c = TRCommon.Whole ->
  exists k k' i n z, F k (FPut b i (TRCommon.c_from c) n) /\ F k' (FSent b ToServer z) /\ TRCommon.c_from c + n <= length z.
Proof.
  intros S El W. inversion S as [f S'|k0 c0 w i a z d P Sd Ed Ud]; subst; [|discriminate W]. remember (TRCommon.Says c) as x eqn:Ex. destruct S'; try discriminate Ex; injection Ex as <-; cbn in *; try discriminate El; try discriminate W.
  - injection El as ->. unfold said_ext in W. destruct (a + n <=? length z) eqn:Q; [|discriminate W]. apply Nat.leb_le in Q. exists k, k, i, n, z. auto.
  - injection El as ->. destruct (ld_took _ _ L _ _ _ _ _ H) as (La & P & (z & Z & Lz)). exists k, k, i, (e - a), z. repeat split; auto. lia.
Qed.
Lemma up_not_whole c b i e : Up b i (TRCommon.c_from c) e -> Sh (TRCommon.Says c) -> TRCommon.c_line c = req b -> TRCommon.c_ext c <> TRCommon.Whole.
Proof.
  intros (k & n & z & P & Z & A & -> & R) S El W. destruct (whole_sent _ _ S El W) as (k1 & k2 & i1 & n1 & z1 & P1 & Z1 & Lz). pose proof (Stop _ _ _ _ _ A Z Z1) as Q.
  destruct (put_at F M L _ _ _ _ _ _ _ _ _ P P1 eq_refl) as (_ & <-). lia.
Qed.
Lemma says_a c : Said_a (TRCommon.Says c) -> exists d, Sh (TRCommon.Says d) /\ TRCommon.c_line c = TRCommon.c_line d /\ TRCommon.c_from c = TRCommon.c_from d /\ TRCommon.c_to c = TRCommon.c_to d /\ TRCommon.c_who c = TRCommon.c_who d /\ TRCommon.c_last c = TRCommon.c_last d /\
  (c = d \/ TRCommon.c_ext c = TRCommon.Broken /\ exists b i e, Up b i (TRCommon.c_from c) e /\ TRCommon.c_line c = req b).
Proof.
  intros S. inversion S as [f S'|b i a e U]; subst; [exists c; repeat split; auto|]. eexists. split; [exact (proj1 (up_put _ _ _ _ U))|]. cbn. repeat split; eauto 10.
Qed.
Lemma said_a_other f : Said_a f -> (forall c, f <> TRCommon.Says c) -> Sh f.
Proof. intros S N. inversion S; subst; [assumption|]. destruct (N _ eq_refl). Qed.
Theorem core_up : TRCommon.Core Said_a.
Proof.
  destruct (core_half F M L Pt Ask Rsp) as [C1 C2 C3 C4 C5]. constructor.
  - intros c d Sc Sd (El & Mt). destruct (says_a _ Sc) as (c0 & Sc0 & A1 & A2 & A3 & A4 & A5 & A6), (says_a _ Sd) as (d0 & Sd0 & B1 & B2 & B3 & B4 & B5 & B6).
    destruct (C1 c0 d0 Sc0 Sd0) as (X1 & X2 & X3 & X4 & X5); [split; [congruence|lia]|]. split; [rewrite A4, B4; exact X1|]. split; [congruence|]. split; [congruence|]. split.
    + intros W. destruct A6 as [->|(Q & _)]; [|congruence]. destruct (X4 W) as (Y1 & Y2). split; [lia|]. destruct B6 as [->|(_ & b & i & e & U & Lb)]; [exact Y2|]. exfalso. refine (up_not_whole c0 b i e _ Sc0 _ W); [rewrite X2, <- B2; exact U|congruence].
    + intros W. destruct B6 as [->|(Q & _)]; [|congruence]. destruct (X5 W) as (Y1 & Y2). split; [lia|]. destruct A6 as [->|(_ & b & i & e & U & Lb)]; [exact Y2|]. exfalso. refine (up_not_whole d0 b i e _ Sd0 _ W); [rewrite <- X2, <- A2; exact U|congruence].
  - intros m q c d x y A Sc Sd Ec Ed Uc Ud. destruct (says_a _ Sc) as (c0 & Sc0 & A1 & A2 & A3 & A4 & _), (says_a _ Sd) as (d0 & Sd0 & B1 & B2 & B3 & B4 & _). rewrite A4, B4. unfold TRCommon.Some_unit, TRCommon.c_at in *.
    apply (C2 m q c0 d0 x y); auto; unfold TRCommon.Some_unit, TRCommon.c_at; first [congruence|lia|apply said_a_other; [exact A|discriminate]].
  - intros m q r A R. apply said_a_other in A, R; try discriminate. destruct (C3 m q r A R) as (N & K). split; [intros S; apply N, said_a_other; [exact S|discriminate]|]. intros q' A'. apply said_a_other in A'; [|discriminate]. destruct (K q' A') as (N' & K').
    split; [intros S; apply N', said_a_other; [exact S|discriminate]|]. intros q0 S. apply K', said_a_other; [exact S|discriminate].
  - intros m c S Sc Ec Uc. apply said_a_other in S; [|discriminate]. destruct (says_a _ Sc) as (c0 & Sc0 & A1 & A2 & A3 & A4 & _). rewrite A4. apply (C4 m c0 S Sc0); unfold TRCommon.Some_unit, TRCommon.c_at in *; [congruence|lia].
  - intros m b b' S S'. apply said_a_other in S, S'; try discriminate. exact (C5 m b b' S S').
Qed.
Theorem backed_up : TRTwice.Backed Said_a Did_a.
Proof.
  destruct (backed_half F M L Pt Ask Rsp) as [B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11].
  assert (Lift : forall X : TRCommon.claim -> Prop, (exists c, Sh (TRCommon.Says c) /\ X c) -> exists c, Said_a (TRCommon.Says c) /\ X c) by (intros X (c & S & H); exists c; split; [apply SA_said; exact S|exact H]).
  constructor.
  - intros l a z e D. inversion D as [d D'|c i a0 e0 U]; subst; [apply Lift; exact (B1 _ _ _ _ D')|]. eexists. split; [apply SA_up; exact U|]. cbn. repeat split. discriminate.
  - intros l a z v D. inversion D; subst. apply Lift. eapply B2; eassumption.
  - intros r m x D. inversion D as [d D'|]; subst. destruct (B3 _ _ _ D') as (H1 & H2). split; [apply Lift; exact H1|intros Q; apply SA_said; exact (H2 Q)].
  - intros q n D. inversion D; subst. apply Lift. apply B4. assumption.
  - intros m q D. inversion D; subst. apply SA_said, B5. assumption.
  - intros m D. inversion D; subst. apply SA_said, B6. assumption.
  - intros l p n D. inversion D; subst. apply Lift. apply B7. assumption.
  - intros m r q D. inversion D as [d D'|]; subst. destruct (B8 _ _ _ D'). split; apply SA_said; assumption.
  - intros q' q D. inversion D; subst. apply SA_said, B9. assumption.
  - intros q D. inversion D; subst. apply SA_said, B10. assumption.
  - intros l a q n Dm Du. inversion Dm as [d Dm'|]; subst. inversion Du as [d Du'|]; subst. destruct (B11 _ _ _ _ Dm' Du') as (z & e & D & Lz). exists z, e. split; [apply DA_did; exact D|exact Lz].
Qed.
Theorem units_up : TRCommon.Core (TRUnits.With_units Said_a Th Unsent_a).
Proof.
  pose proof (TRTwice.five_enough _ _ backed_up core_up) as N. apply (TRUnits.units_core Said_a Did_a Th Unsent_a (took_one_h F M L Pt Ask Rsp)); [split; intros _; [exact N|exact core_up]|].
  rewrite TRUnits.desync_u_is. intros [X|(l & p & n & T & U)]; [exact (N X)|]. apply unsent_a in U. exact (sourced_half F M L Pt Ask Rsp _ _ _ T U).
Qed.
Theorem no_desync_up : ~ TRUnits.Desync_u Did_a Th Unsent_a.
Proof. exact (TRHistMade.five_enough_u _ _ _ _ backed_up units_up). Qed.
(** So a request that was given up was read whole by nobody. *)
Theorem up_not_read c i a e e' : Up c i a e -> ~ Dh (TRDesync.Got (req c) a e' true).
Proof.
  intros U G. apply no_desync_up. left. left. refine (TRDesync.DM_cut _ _ _ _ _ (DA_up _ _ _ _ U) (DA_did _ G) _). destruct U as (k & n & z & _ & _ & _ & -> & R). lia.
Qed.
End OF.
