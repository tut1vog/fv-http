(** * IV1245, IV1246 (file ConnSide): one connection of an account, as SD 2.1
      has it

    [CommFacts.cfact] tells what a client, a proxy and an origin did.  Here
    the part of it that is of one connection is read as a [TRRelay.side]:
    what the messages say by themselves, for which request each octet of a
    response was made, and for which it was used.  SD 2.1 keeps the last two
    apart from the first, and so does this file: nothing of them is worked
    out from a place on the line, from a number, or from a time.

    - requests, as [TRLinks.pledge1] has them: a request is told with its
      whole text once it is begun, also if the connection closes before all
      of it is written; and the end that a server holds for a request
      ([Decided]) is told as soon as it holds it, before the octets came;
    - responses: how far each is so far, that it is all, or that it was given
      up.  A response is told while it grows, so nobody has to know its end
      when it begins.  That is why [TRLinks.engine1] is not used: there a
      response is known to its end before its first octet is written;
    - [Made_c]: an octet of response [i] is made for the request at which the
      server was when it gave [i] ([Answer]), and that is a place on the line;
      [Used_c]: the client takes it for the request that it holds [i] for
      ([Paired]);
    - [conn_fair] (IV1245): this is a connection as [TRRelay] asks for one;
    - [conn_quiet]: with no desync by itself;
    - [conn_grows] (IV1246): in a longer account all of it stays.  A response
      that was so far, and is now over or given up, is still told as one that
      was so far.

    What is asked of the account is [PairLined.Lined] and [Firm].  Both are
    shown of the programs, and none of them is a premise there ([ConnRun]).
    No implementation is named here.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require TRCommon TRDesync TRUnits TRSpots TRRelay TRLink.
From DMCommon Require Import Facts CommFacts.
From DMJoint Require Import PairSD.
From IVPair Require Import PairLined.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module C := FvHttp.TRCommon.
Module T := FvHttp.TRDesync.

Section CONN.
Variable F : nat -> cfact -> Prop.
Variable c : conn.
Local Abbreviation up := (Line c ToServer).
Local Abbreviation back := (Line c ToClient).

(** ** What the messages say *)
Inductive Conn_facts : @C.fact nat way -> Prop :=
| CF_ask k i a z : F k (Put up i a z Complete true) -> Conn_facts (C.Says (C.Claim (Some i) ToServer a z C.Whole true))
| CF_took k i a z g fin : F k (Got up i a z g fin) -> a < z -> Conn_facts (C.Says (C.Claim None ToServer a z (read_ext g) fin))
| CF_bound k i a z : F k (Decided up i a z) -> Conn_facts (C.Says (C.Claim None ToServer a z C.Whole true))
| CF_part k i j a z g fin n : F k (Put back i a z g fin) -> F k (Written back n) -> a < n -> n <= z -> F k (Answer c i j) -> Conn_facts (C.Says (C.Claim (Some j) ToClient a n C.Part fin))
| CF_whole k i j a z fin : F k (Put back i a z Complete fin) -> F k (Written back z) -> a < z -> F k (Answer c i j) -> Conn_facts (C.Says (C.Claim (Some j) ToClient a z C.Whole fin))
| CF_broken k i j a z g fin n : Broke F k back i a z g fin -> F k (Written back n) -> a < n -> n <= z -> F k (Answer c i j) -> Conn_facts (C.Says (C.Claim (Some j) ToClient a n C.Broken fin))
| CF_read k i j a z g fin : F k (Got back i a z g fin) -> F k (Paired c i j) -> a < z -> Conn_facts (C.Says (C.Claim (Some j) ToClient a z (read_ext g) fin))
| CF_over k i a z g : F k (Put back i a z g true) -> Conn_facts (C.Exits (ToClient, a) false)
| CF_over_read k i a z g : F k (Got back i a z g true) -> Conn_facts (C.Exits (ToClient, a) false).
Definition all_of (g : grade) : bool := match g with Complete => true | _ => false end.
Inductive Conn_deeds : T.deed way -> Prop :=
| CD_ask k i a z : F k (Put up i a z Complete true) -> Conn_deeds (T.Put ToServer a z T.Over)
| CD_asked k i a z : F k (Put up i a z Complete true) -> Conn_deeds (T.Asked (ToServer, a) i)
| CD_took k i a z g fin : F k (Got up i a z g fin) -> a < z -> Conn_deeds (T.Got ToServer a z (all_of g))
| CD_bound k i a z : F k (Decided up i a z) -> Conn_deeds (T.Got ToServer a z true)
| CD_part k i a z g fin n : F k (Put back i a z g fin) -> F k (Written back n) -> a < n -> n <= z -> Conn_deeds (T.Put ToClient a n T.Open_)
| CD_whole k i a z fin : F k (Put back i a z Complete fin) -> F k (Written back z) -> a < z -> Conn_deeds (T.Put ToClient a z T.Over)
| CD_broken k i a z g fin n : Broke F k back i a z g fin -> F k (Written back n) -> a < n -> n <= z -> Conn_deeds (T.Put ToClient a n T.Cut)
| CD_got k i a z g fin : F k (Got back i a z g fin) -> a < z -> Conn_deeds (T.Got ToClient a z (all_of g))
| CD_then k i a z g fin n : F k (Put back i a z g fin) -> F k (Written back n) -> a < n -> a < z -> Conn_deeds (T.Then_ false (ToClient, a) (then_ fin))
| CD_then_read k i a z g fin : F k (Got back i a z g fin) -> a < z -> Conn_deeds (T.Then_ true (ToClient, a) (then_ fin)).

(** ** What an octet was made for, and used for *)
Definition In_put (k i p : nat) : Prop := exists a z g fin, F k (Put back i a z g fin) /\ a <= p < z.
Definition Made_c (_ : unit) (p : nat) (q : way * nat) : Prop := exists k i j a, In_put k i p /\ F k (Answer c i j) /\ Stands F c j a /\ q = (ToServer, a).
(** Of a response that its server gave at no request. *)
Definition Unasked_c (_ : unit) (p : nat) : Prop := exists k i, In_put k i p /\ forall j, ~ F k (Answer c i j).
Definition Used_c (_ : unit) (p n : nat) : Prop := exists k i a z g fin, F k (Got back i a z g fin) /\ a <= p < z /\ F k (Paired c i n).
(** What a reader has in a message, and what is there and is in none. *)
Definition Took_c (l : way) (p n : nat) : Prop := match l with
  | ToClient => Used_c tt p n | ToServer => exists k a z g fin, F k (Got up n a z g fin) /\ a <= p < z end.
Definition Loose_c (l : way) (p : nat) : Prop := exists k, F k (Arrived (Line c l) (S p)) /\ (~ F k (Generated (Line c l) (S p)) \/ forall i a z g fin, F k (Put (Line c l) i a z g fin) -> ~ a <= p < z).
Definition conn_side : TRRelay.side way unit := TRRelay.Side _ _ Conn_facts Conn_deeds Used_c Made_c Unasked_c Took_c Loose_c.

(** ** What is asked of the account besides [Lined] *)
Record Firm : Prop := mkFirm {
  fm_ask : forall k i a z g fin, F k (Put up i a z g fin) -> g = Complete /\ fin = true;
  fm_read : forall k i a z g fin, F k (Got up i a z g fin) -> exists z', F k (Put up i a z' Complete true) /\ z <= z' /\ fin = true /\ (g = Complete -> z = z');
  fm_bound : forall k i a z, F k (Decided up i a z) -> exists k', F k' (Put up i a z Complete true);
  fm_stands : forall k i j, F k (Answer c i j) -> exists q, Stands F c j q;
  fm_cover : forall k l p, F k (Generated (Line c l) (S p)) -> exists i a z g fin, F k (Put (Line c l) i a z g fin) /\ a <= p < z;
  fm_there : forall k i a z g fin p, F k (Put back i a z g fin) -> p < z -> F k (Generated back (S p)) }.
Hypothesis L : Lined F.
Hypothesis W : Firm.

(** ** The line of the requests *)
Lemma ask_one k k' i a z a' z' : F k (Put up i a z Complete true) -> F k' (Put up i a' z' Complete true) -> a = a' /\ z = z'.
Proof. intros P P'. destruct (li_start F L _ _ _ _ _ _ _ _ _ _ _ _ P P') as (-> & _). destruct (li_full F L _ _ _ _ _ _ _ _ _ _ _ P P'), (li_full F L _ _ _ _ _ _ _ _ _ _ _ P' P). split; [reflexivity|lia]. Qed.
(** Each claim there is about a request, and says of it what is so. *)
Lemma up_claim cl : Conn_facts (C.Says cl) -> C.c_line cl = ToServer -> exists k i z, F k (Put up i (C.c_from cl) z Complete true) /\ C.c_to cl <= z /\ C.c_last cl = true /\ (C.c_who cl = None \/ C.c_who cl = Some i) /\ (C.c_ext cl = C.Whole -> C.c_to cl = z) /\ C.c_ext cl <> C.Broken.
Proof.
  intros H E. inversion H as [k i a z P|k i a z g fin G Lz|k i a z D|k i j a z g fin n P Wr L1 L2 A|k i j a z fin P Wr L1 A|k i j a z g fin n P Wr L1 L2 A|k i j a z g fin G P L1| |]; subst cl; cbn in *; try discriminate E.
  - exists k, i, z. repeat split; auto. discriminate.
  - destruct (fm_read W _ _ _ _ _ _ G) as (z' & P & Le & -> & Ew). exists k, i, z'. repeat split; auto; [intros Q; exact (Ew (read_whole _ Q))|apply read_unbroken].
  - destruct (fm_bound W _ _ _ _ D) as (k' & P). exists k', i, z. repeat split; auto. discriminate.
Qed.
Lemma up_got a z v : Conn_deeds (T.Got ToServer a z v) -> exists k i z', F k (Put up i a z' Complete true) /\ z <= z' /\ (v = true -> z = z').
Proof.
  intros H. inversion H as [| |k i a0 z0 g fin G Lz|k i a0 z0 D| | | | | |]; subst.
  - destruct (fm_read W _ _ _ _ _ _ G) as (z' & P & Le & _ & Ew). exists k, i, z'. split; [exact P|]. split; [exact Le|]. intros Q. apply Ew. destruct g; try discriminate Q. reflexivity.
  - destruct (fm_bound W _ _ _ _ D) as (k' & P). exists k', i, z. auto.
Qed.
(** ** The line of the responses: it is that of [PairSD] *)
Local Abbreviation X := (xid c).
Lemma xid_same i j : X i = X j -> i = j. Proof. intros E. exact (proj2 (xid_one _ _ _ _ E)). Qed.
Definition lifted (cl : @C.claim nat way) : @C.claim nat line := C.Claim (option_map X (C.c_who cl)) (Line c (C.c_line cl)) (C.c_from cl) (C.c_to cl) (C.c_ext cl) (C.c_last cl).
Lemma back_claim cl : Conn_facts (C.Says cl) -> C.c_line cl = ToClient -> Said F (C.Says (lifted cl)).
Proof.
  intros H E. inversion H as [k i a z P|k i a z g fin G Lz|k i a z D|k i j a z g fin n P Wr L1 L2 A|k i j a z fin P Wr L1 A|k i j a z g fin n P Wr L1 L2 A|k i j a z g fin G P L1| |]; subst cl; cbn in E; try discriminate E; unfold lifted; cbn.
  - eapply S_part; eauto. exists j. auto.
  - eapply S_whole; eauto. exists j. auto.
  - eapply S_broken; eauto. exists j. auto.
  - eapply S_read; eauto.
Qed.
Lemma facts_line cl d : Conn_facts (C.Says cl) -> Conn_facts (C.Says d) -> C.Meet cl d -> C.Agree cl d.
Proof.
  intros H H' M. pose proof M as (El & Mn). destruct (C.c_line cl) eqn:E.
  - destruct (up_claim _ H E) as (k & i & z & P & Le & La & Wh & Ew & Nb), (up_claim _ H' (eq_sym El)) as (k' & i' & z' & P' & Le' & La' & Wh' & Ew' & Nb').
    assert (i = i') as <- by (apply (same_number F L _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.max (C.c_from cl) (C.c_from d)) P P'); lia). destruct (ask_one _ _ _ _ _ _ _ P P') as (Ea & <-).
    split; [intros x y Q Q'; destruct Wh as [Wh|Wh], Wh' as [Wh'|Wh']; congruence|]. split; [exact Ea|]. split; [congruence|]. split; intros Q; (split; [|assumption]); [rewrite (Ew Q)|rewrite (Ew' Q)]; assumption.
  - pose proof (back_claim _ H E) as S. pose proof (back_claim _ H' (eq_sym El)) as S'. destruct (C.k_line _ (core_lined F L) _ _ S S') as (A1 & A2 & A3 & A4 & A5); [split; [cbn; congruence|exact Mn]|].
    split; [|repeat split; try assumption; first [apply A4|apply A5]; assumption]. intros x y Q Q'. apply xid_same. apply A1; cbn; [rewrite Q|rewrite Q']; reflexivity.
Qed.
Theorem conn_core : C.Core Conn_facts.
Proof.
  constructor; [exact facts_line| | | |].
  - intros m q cl d x y A. inversion A.
  - intros m q r A. inversion A.
  - intros m cl A. inversion A.
  - intros m b b' A B. inversion A; inversion B; reflexivity.
Qed.

Definition line_deed (d : T.deed way) : T.deed line := match d with
  | T.Put l a z e => T.Put (Line c l) a z e | T.Got l a z v => T.Got (Line c l) a z v | T.Then_ r (l, a) x => T.Then_ r (Line c l, a) x | _ => T.Own_ask (Line c ToServer, 0) end.
Lemma back_deed d : Conn_deeds d -> match d with T.Put ToClient _ _ _ | T.Got ToClient _ _ _ | T.Then_ _ _ _ => Did F (line_deed d) | _ => True end.
Proof. intros H. destruct H; cbn; auto; [eapply D_part|eapply D_whole|eapply D_broken|eapply D_got|eapply D_then|eapply D_then_read]; eauto. Qed.
Lemma did_quiet : ~ T.D_message (Did F) /\ ~ T.D_state (Did F).
Proof. pose proof (no_desync_lined F L) as N. rewrite TRUnits.desync_u_is in N. unfold T.Desync in N. tauto. Qed.
Theorem conn_quiet : ~ T.Desync Conn_deeds.
Proof.
  assert (Pl : forall d, Conn_deeds d -> TRSpots.plain d) by (intros d H; destruct H; exact I).
  destruct did_quiet as (Qm & Qs). intros D. apply (TRSpots.wire_only _ Pl) in D as [D|(m & x & y & A & B & N)].
  - assert (UP : forall a z e, Conn_deeds (T.Put ToServer a z e) -> exists k i, F k (Put up i a z Complete true)) by (intros a z e H; inversion H; subst; eauto).
    assert (U : forall a z e a' z' v, Conn_deeds (T.Put ToServer a z e) -> Conn_deeds (T.Got ToServer a' z' v) -> forall x, a <= x < z -> a' <= x < z' -> a' = a /\ z' <= z /\ (v = true -> z' = z)).
    { intros a z e a' z' v P G x R R'. destruct (UP _ _ _ P) as (k & i & P1). destruct (up_got _ _ _ G) as (k' & i' & z1 & P2 & Le & Ew). assert (i = i') as <- by (apply (same_number F L _ _ _ _ _ _ _ _ _ _ _ _ _ x P1 P2); lia). destruct (ask_one _ _ _ _ _ _ _ P1 P2) as (<- & <-). auto. }
    assert (So : forall a z v, Conn_deeds (T.Got ToServer a z v) -> v = true -> a < z).
    { intros a z v G Ev. destruct (up_got _ _ _ G) as (k' & i' & z1 & P2 & Le & Ew). rewrite (Ew Ev). exact (li_some F L _ _ _ _ _ _ _ P2). }
    destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; (destruct l; [|apply back_deed in P, G; cbn in P, G; apply Qm]).
    + destruct (up_got _ _ _ G) as (k' & i' & z1 & P2 & Le & Ew). destruct (UP _ _ _ P) as (k & i & P1). assert (i = i') as <- by (apply (same_number F L _ _ _ _ _ _ _ _ _ _ _ _ _ a' P1 P2); pose proof (li_some F L _ _ _ _ _ _ _ P2); lia). destruct (ask_one _ _ _ _ _ _ _ P1 P2). lia.
    + exact (T.DM_inside _ _ _ _ _ _ _ _ P G M).
    + destruct (U _ _ _ _ _ _ P G a ltac:(lia) ltac:(lia)). lia.
    + exact (T.DM_across _ _ _ _ _ _ _ _ P G M1 M2).
    + pose proof (So _ _ _ G eq_refl). destruct (U _ _ _ _ _ _ P G a ltac:(lia) ltac:(lia)) as (_ & _ & Q). specialize (Q eq_refl). lia.
    + exact (T.DM_short _ _ _ _ _ _ P G M).
    + destruct (U _ _ _ _ _ _ P G a ltac:(lia) ltac:(lia)). lia.
    + exact (T.DM_long _ _ _ _ _ _ P G M).
    + inversion P.
    + exact (T.DM_cut _ _ _ _ _ P G M).
  - apply Qs. destruct m as (l & a). exists (Line c l, a), x, y. split; [exact (back_deed _ A)|]. split; [exact (back_deed _ B)|exact N].
Qed.

(** ** What it was made and used for *)
Lemma in_one k k' i i' p : In_put k i p -> In_put k' i' p -> i = i'.
Proof. intros (a & z & g & fin & P & R) (a' & z' & g' & fin' & P' & R'). exact (same_number F L _ _ _ _ _ _ _ _ _ _ _ _ _ p P P' R R'). Qed.
Lemma stands_ask j q : Stands F c j q -> exists k z, F k (Put up j q z Complete true).
Proof. intros (k & z & g & fin & G). destruct (fm_read W _ _ _ _ _ _ G) as (z' & P & _). eauto. Qed.
Lemma asked_put q j : Conn_deeds (T.Asked q j) -> exists k a z, q = (ToServer, a) /\ F k (Put up j a z Complete true).
Proof. intros H. inversion H; subst; eauto 6. Qed.
Lemma used_in p n : Used_c tt p n -> exists k i, In_put k i p /\ F k (Answer c i n) /\ F k (Written back (S p)).
Proof.
  intros (k & i & a & z & g & fin & G & R & Pr). destruct (li_got F L _ _ _ _ _ _ _ G) as [(Q & _)|(z' & g' & P & Le & Wr & _)]; [discriminate Q|]. exists k, i. split; [exists a, z', g', fin; split; [exact P|lia]|]. split; [exact (li_paired F L _ _ _ _ Pr)|]. refine (li_written F L _ _ _ (S p) Wr _). lia.
Qed.
Lemma unasked_no p : ~ Unasked_c tt p.
Proof. intros (k & i & (a & z & g & fin & P & _) & N). destruct (li_gave F L _ _ _ _ _ _ _ P) as (j & A). exact (N j A). Qed.
Lemma made_there k i j p : In_put k i p -> F k (Answer c i j) -> exists q, Made_c tt p (ToServer, q).
Proof. intros I A. destruct (fm_stands W _ _ _ A) as (q & S). exists q, k, i, j, q. auto. Qed.
Lemma made_gen p : (exists q, Made_c tt p q) <-> exists k, F k (Generated back (S p)).
Proof.
  split.
  - intros (q & k & i & j & a & (b & z & g & fin & P & R) & _). exists k. apply (fm_there W _ _ _ _ _ _ _ P). lia.
  - intros (k & G). destruct (fm_cover W _ _ _ G) as (i & a & z & g & fin & P & R). destruct (li_gave F L _ _ _ _ _ _ _ P) as (j & A). destruct (made_there k i j p) as (q & Q); [exists a, z, g, fin; auto|exact A|eauto].
Qed.
Lemma took_one l p n n' : Took_c l p n -> Took_c l p n' -> n = n'.
Proof.
  destruct l; cbn [Took_c].
  - intros (k & a & z & g & fin & G & R) (k' & a' & z' & g' & fin' & G' & R'). destruct (fm_read W _ _ _ _ _ _ G) as (z1 & P & Le & _), (fm_read W _ _ _ _ _ _ G') as (z2 & P' & Le' & _). apply (same_number F L _ _ _ _ _ _ _ _ _ _ _ _ _ p P P'); lia.
  - intros U U'. destruct (used_in _ _ U) as (k & i & I & A & _), (used_in _ _ U') as (k' & i' & I' & A' & _). rewrite <- (in_one _ _ _ _ _ I I') in A'. exact (li_answer F L _ _ _ _ _ _ A A').
Qed.
Theorem conn_sourced : ~ TRRelay.Loose_on conn_side.
Proof.
  intros (l & p & n & _ & k & A & [N|N]); [exact (N (li_made F L _ _ _ A))|]. destruct (fm_cover W _ _ _ (li_made F L _ _ _ A)) as (i & a & z & g & fin & P & R). exact (N _ _ _ _ _ P R).
Qed.
(** IV1245 *)
Theorem conn_fair : TRRelay.Fair conn_side.
Proof.
  constructor; cbn [conn_side TRRelay.s_facts TRRelay.s_deeds TRRelay.s_takes TRRelay.s_for TRRelay.s_none TRRelay.s_took TRRelay.s_unsent].
  - intros f H. destruct H; exact I.
  - intros d H. destruct H; exact I.
  - split; intros _; [exact conn_quiet|exact conn_core].
  - intros x p q (k & i & j & a & I0 & A & S & ->). destruct (stands_ask _ _ S) as (k1 & z & P). exists j. split; [exact (CD_asked _ _ _ _ P)|]. split.
    + intros n Q. destruct (asked_put _ _ Q) as (k2 & a2 & z2 & [= <-] & P2). exact (same_place F L _ _ _ _ _ _ _ _ _ _ _ _ P2 P).
    + split; [eexists; split; [exact (CF_ask _ _ _ _ P)|]; repeat split; exact (li_some F L _ _ _ _ _ _ _ P)|]. intros cl n H E Wh. unfold C.c_at in E. injection E as El Ef. destruct (up_claim _ H El) as (k2 & i2 & z2 & P2 & _ & _ & Wh2 & _). rewrite Ef in P2.
      pose proof (same_place F L _ _ _ _ _ _ _ _ _ _ _ _ P2 P) as ->. destruct Wh2; congruence.
  - exact took_one.
  - intros _ [] p n n' U U'. left. exact (took_one ToClient p n n' U U').
  - intros _ [] p n U. left. destruct (used_in _ _ U) as (k & i & I0 & A & _). destruct (made_there _ _ _ _ I0 A) as (q & Q). eauto.
  - intros [] p q q' (k & i & j & a & I0 & A & S & ->) (k' & i' & j' & a' & I1 & A' & S' & ->). rewrite <- (in_one _ _ _ _ _ I0 I1) in A'. rewrite <- (li_answer F L _ _ _ _ _ _ A A') in S'. rewrite (stands_one F L _ _ _ _ S S'). reflexivity.
  - intros [] p q _ N. exact (unasked_no p N).
  - intros q q' j A A'. destruct (asked_put _ _ A) as (k & a & z & -> & P), (asked_put _ _ A') as (k' & a' & z' & -> & P'). destruct (ask_one _ _ _ _ _ _ _ P P') as (-> & _). reflexivity.
  - intros q i j A A'. destruct (asked_put _ _ A) as (k & a & z & -> & P), (asked_put _ _ A') as (k' & a' & z' & [= <-] & P'). exact (same_place F L _ _ _ _ _ _ _ _ _ _ _ _ P P').
  - intros q j cl A H E _. destruct (asked_put _ _ A) as (k & a & z & -> & P). unfold C.c_at in E. injection E as El _. destruct (up_claim _ H El) as (_ & _ & _ & _ & _ & La & _). exact La.
Qed.
(** Nothing is wrong on it. *)
Theorem conn_right : ~ TRRelay.Desync_on conn_side.
Proof.
  intros D. apply (TRRelay.side_desync _ conn_fair) in D as [D|D]; [|exact (conn_sourced D)]. unfold TRRelay.Acts_of in D. apply (TRSpots.acts_desync _ _ _ _ (TRRelay.f_plain _ conn_fair)) in D as [D|(x & p & n & U & D)]; [exact (conn_quiet D)|].
  destruct x. cbn in U, D. destruct D as [D|(q & j & (k & i & j' & a & I0 & A & S & ->) & As & Ne)]; [exact (unasked_no _ D)|]. destruct (used_in _ _ U) as (k1 & i1 & I1 & A1 & _). rewrite <- (in_one _ _ _ _ _ I0 I1) in A1. pose proof (li_answer F L _ _ _ _ _ _ A A1) as ->.
  destruct (stands_ask _ _ S) as (k2 & z2 & P2). destruct (asked_put _ _ As) as (k3 & a3 & z3 & [= <-] & P3). exact (Ne (same_place F L _ _ _ _ _ _ _ _ _ _ _ _ P3 P2)).
Qed.
End CONN.

(** ** A longer account *)
Section MORE.
Variables (F F' : nat -> cfact -> Prop) (c : conn).
Hypothesis G : Goes F F'.
Local Abbreviation up1 := (proj1 G).
(** IV1246 *)
Theorem conn_grows : TRLink.Grows (conn_side F c) (conn_side F' c).
Proof.
  assert (I1 : forall k i p, In_put F c k i p -> In_put F' c k i p) by (intros k i p (a & z & g & fin & P & R); exists a, z, g, fin; split; [exact (up1 _ _ P)|exact R]).
  assert (U1 : forall x p n, Used_c F c x p n -> Used_c F' c x p n) by (intros x p n (k & i & a & z & g & fin & P & R & Q); exists k, i, a, z, g, fin; split; [exact (up1 _ _ P)|split; [exact R|exact (up1 _ _ Q)]]).
  constructor; cbn [conn_side TRRelay.s_facts TRRelay.s_deeds TRRelay.s_takes TRRelay.s_for TRRelay.s_none TRRelay.s_took TRRelay.s_unsent].
  - pose proof up1 as A. pose proof (broke_more _ _ G) as K. intros f H. destruct H; [eapply CF_ask|eapply CF_took|eapply CF_bound|eapply CF_part|eapply CF_whole|eapply CF_broken|eapply CF_read|eapply CF_over|eapply CF_over_read]; eauto.
  - intros q j H. inversion H; subst. eapply CD_asked. exact (up1 _ _ H1).
  - exact U1.
  - intros x p q (k & i & j & a & P & A & S & E). exists k, i, j, a. split; [exact (I1 _ _ _ P)|]. split; [exact (up1 _ _ A)|]. split; [exact (stands_more _ _ G _ _ _ S)|exact E].
  - intros x p (k & i & P & N). exists k, i. split; [exact (I1 _ _ _ P)|]. intros j A. destruct P as (a & z & g & fin & P & _). exact (N j (proj2 G _ _ _ P A)).
  - intros [] p n H; cbn in *; [|exact (U1 _ _ _ H)]. destruct H as (k & a & z & g & fin & P & R). exists k, a, z, g, fin. split; [exact (up1 _ _ P)|exact R].
  - intros l p (k & A & N). exists k. split; [exact (up1 _ _ A)|]. destruct N as [N|N]; [left; intros X; exact (N (proj2 G _ _ _ A X))|right]. intros i a z g fin P. exact (N _ _ _ _ _ (proj2 G _ _ _ A P)).
Qed.
End MORE.
