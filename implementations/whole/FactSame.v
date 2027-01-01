(** * FS87 (file FactSame): when the verdict of SD 2.2 is the same on an
      account of DELTA and on a connection of HF

    On one side is an account [F] of [CommFacts.cfact], read as a side of
    one connection ([ConnSide.conn_side]).  On the other is an execution [t]
    of [TRMade1.RRun], with the deeds of SD 2.2 ([FSCandSide.side22]).

    [Seen22 F c t] sets the facts of the two next to each other, one by one.
    It is not assumed that either is safe, or that the account is
    [PairLined.Lined]; a desync may be there on both.  That the facts are the
    same is shown elsewhere ([FactNgx] for nginx, [FactBack] for the
    executions of HF); here is what follows for the verdict.

    - [viol_there]: what SD 2.2 finds on [t] is found on the account;
    - [viol_back]: and the other way round, if what was read only in part was
      read rightly ([Read_fair]): of that [RRun] has no event;
    - [states_same] (FS87): then the three states are the same, [Viol],
      [Pending] and [Safe].  The account has no such states of its own;
      [A_pending] says in its words that the client has ended a response
      where the server has stopped so far, and its end is not in force.
    - [deeds_carry]: what is asked of two sets of deeds for a desync of the
      one to be one of the other.

    No implementation is named here.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFXRun HFXInst HFXOctets HFServerConn HFClientConn HFConn QARead QABound TRBook TRHop TRDesync TRSpots TRUnits TRRelay TRShape TRMade1 FSEnd FSCand FSCandSide FSCandState.
From FvHttp Require TRCommon TRLinks TRBreach TRSettled.
From DMCommon Require Import Facts CommFacts.
From DMJoint Require Import PairSD.
From IVPair Require Import ConnSide.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Module T := FvHttp.TRDesync.

(** ** From one set of deeds to another *)
Section Carry.
Context {L L' : Type}.
Variables (E : deed L -> Prop) (E' : deed L' -> Prop) (h : L -> L').
(** What a reader took that lies in a message as it should. *)
Variable Fine : L -> nat -> nat -> bool -> Prop.
Hypothesis Pl : forall d, E d -> plain d.
Hypothesis Gt : forall l a z v, E (T.Got l a z v) -> E' (T.Got (h l) a z v) \/ Fine l a z v.
Hypothesis Ne : forall l a z, E (T.Got l a z true) -> a < z.
Hypothesis Pt : forall l a z x, E (T.Put l a z x) -> a < z -> exists z' x', E' (T.Put (h l) a z' x') /\ z <= z' /\ (x = Open_ \/ x = x' /\ (z' = z \/ x = Cut) \/ x = Cut /\ forall z0, ~ E (T.Got l a z0 true)).
Hypothesis Fo : forall l a z x a' z' v, E (T.Put l a z x) -> Fine l a' z' v -> ~ a < a' < z.
Hypothesis Fi : forall l a z x a' z' v p, E (T.Put l a z x) -> Fine l a' z' v -> a <= p < z -> a' <= p < z' -> a = a' /\ (x = Over -> z' <= z) /\ (v = true -> z' = z /\ x <> Cut).
Hypothesis Ts : forall m x y, E (Then_ false m x) -> E (Then_ true m y) -> x = y \/ E' (Then_ false (h (fst m), snd m) x) /\ E' (Then_ true (h (fst m), snd m) y).
Theorem deeds_carry : Desync E -> Desync E'.
Proof.
  intros D. apply (wire_only _ Pl) in D as [D|(m & x & y & A & B & N)].
  - left. destruct D as [l a z x a' z' v P G M|l a z x a' z' v P G M1 M2|l a z x z' P G M|l a z z' v P G M|l a z z' P G M].
    + destruct (Gt _ _ _ _ G) as [G'|Q].
      * destruct (Pt _ _ _ _ P ltac:(lia)) as (z1 & x1 & P' & Lz & _). refine (DM_inside _ _ _ _ _ _ _ _ P' G' _). lia.
      * destruct (Fo _ _ _ _ _ _ _ P Q M).
    + destruct (Gt _ _ _ _ G) as [G'|Q].
      * destruct (Pt _ _ _ _ P M2) as (z1 & x1 & P' & Lz & _). refine (DM_across _ _ _ _ _ _ _ _ P' G' M1 _). lia.
      * destruct (Fi _ _ _ _ _ _ _ a P Q ltac:(lia) ltac:(lia)). lia.
    + pose proof (Ne _ _ _ G) as Lg. destruct (Gt _ _ _ _ G) as [G'|Q].
      * destruct (Pt _ _ _ _ P ltac:(lia)) as (z1 & x1 & P' & Lz & _). refine (DM_short _ _ _ _ _ _ P' G' _). lia.
      * destruct (Fi _ _ _ _ _ _ _ a P Q ltac:(lia) ltac:(lia)) as (_ & _ & Ez). destruct (Ez eq_refl). lia.
    + destruct (Gt _ _ _ _ G) as [G'|Q].
      * destruct (Pt _ _ _ _ P ltac:(lia)) as (z1 & x1 & P' & Lz & [X|[(<- & [->|X])|(X & _)]]); try discriminate X. exact (DM_long _ _ _ _ _ _ P' G' M).
      * destruct (Fi _ _ _ _ _ _ _ a P Q ltac:(lia) ltac:(lia)) as (_ & X & _). specialize (X eq_refl). lia.
    + pose proof (Ne _ _ _ G) as Lg. destruct (Gt _ _ _ _ G) as [G'|Q].
      * destruct (Pt _ _ _ _ P M) as (z1 & x1 & P' & Lz & [X|[(<- & _)|(_ & X)]]); [discriminate X| |destruct (X _ G)]. refine (DM_cut _ _ _ _ _ P' G' _). lia.
      * destruct (Fi _ _ _ _ _ _ _ a P Q ltac:(lia) ltac:(lia)) as (_ & _ & X). now destruct (X eq_refl).
  - destruct (Ts _ _ _ A B) as [X|(A' & B')]; [now destruct N|]. right. right. right. exists (h (fst m), snd m), x, y. auto.
Qed.
End Carry.

(** ** The two sides of one connection *)
Lemma conn_plain F c d : Conn_deeds F c d -> plain d. Proof. intros H. destruct H; exact I. Qed.
Section Seen.
Variables (r : rule) (cc : ccfg) (sc : scfg) (F : nat -> cfact -> Prop) (c : conn) (t : list rev1).
Local Abbreviation up := (Line c ToServer).
Local Abbreviation back := (Line c ToClient).
Local Abbreviation e := (TRMade1.conn t).
Local Abbreviation A := (conn_side F c).
Local Abbreviation wr := (wrote_ e).
Definition way_of (b : bool) : way := if b then ToServer else ToClient.
Definition is_up (w : way) : bool := match w with ToServer => true | ToClient => false end.
(** Octets taken for a request, from its beginning, and for the whole of it
    only if they are. *)
Definition In_request (a z : nat) (v : bool) : Prop := exists i y, nth_error (begun e) i = Some y /\ a = qi_at y /\ z <= a + len (qi_text y) /\ (v = true -> z = a + len (qi_text y)).
(** A response of which something is written, and the server of the account
    gives it up, or has closed before its end. *)
Definition Given_up (k i a n z : nat) (g : grade) (fin : bool) : Prop := Broke F k back i a z g fin /\ F k (Written back n) /\ a < n /\ n <= z.
(** The client has read a message from there. *)
Definition Filed_from (a : nat) : Prop := exists i z f s, In (i, a, z, f, s) (files_ e).

Record Seen22 : Prop := mkSeen22 {
  (* the requests: each with its number, beginning and end *)
  s_ask : forall i a z, (exists k, F k (Put up i a z Complete true)) <-> exists y, nth_error (begun e) i = Some y /\ a = qi_at y /\ z = qi_at y + len (qi_text y);
  (* what the server took for one; what is on one side only lies in a request *)
  s_take : forall a z v, TRLinks.pledged_deeds r cc sc e (T.Got true a z v) -> Conn_deeds F c (T.Got ToServer a z v) \/ In_request a z v;
  s_took : forall a z v, Conn_deeds F c (T.Got ToServer a z v) -> TRLinks.pledged_deeds r cc sc e (T.Got true a z v) \/ In_request a z v;
  (* the responses: each that is begun on the line, with its end once it is there *)
  s_give : forall g l s, In (g, l, s) (gives_ e) -> ri_at g < wr -> exists k i z gr fin, F k (Put back i (ri_at g) z gr fin) /\ F k (Written back (Nat.min (stop g) wr)) /\ Nat.min (stop g) wr <= z /\ (stop g <= wr -> gr = Complete /\ z = stop g) /\ (stop g <= wr \/ Filed_from (ri_at g) -> fin = l);
  s_put : forall k i a z g fin, F k (Put back i a z g fin) -> a < wr -> exists x l s, In (x, l, s) (gives_ e) /\ a = ri_at x /\ (z <= wr -> g = Complete -> z = stop x) /\ Nat.min z wr <= stop x /\ (stop x <= wr \/ Filed_from a -> l = fin);
  s_wrote : forall n, (exists k, F k (Written back n)) <-> n <= wr;
  s_shut : (exists k, F k (Shuts back)) <-> In XsShut e;
  (* the end in force of one that is not all written *)
  s_cut : forall g l s, In (g, l, s) (gives_ e) -> In XsShut e -> ri_at g < wr < stop g -> Is_cut by_request e g /\ exists k i z gr fin, Given_up k i (ri_at g) wr z gr fin;
  (* an account may have it before the server has closed; the client has then not read it to an end *)
  s_broke : forall k i a n z g fin, Given_up k i a n z g fin -> (In XsShut e /\ exists x l s, In (x, l, s) (gives_ e) /\ a = ri_at x /\ wr < stop x) \/ ~ Filed_from a;
  (* what the client read to its end, and for which request *)
  s_read : forall a z f, (exists k i, F k (Got back i a z Complete f)) <-> exists n s, In (n, a, z, f, s) (files_ e);
  s_used : forall p n, Takes t p n <-> exists k i a z f, F k (Got back i a z Complete f) /\ a <= p < z /\ F k (Paired c i n);
  (* for which request each octet was made *)
  s_made : forall p j, p < wr -> ((exists k i, In_put F c k i p /\ F k (Answer c i j)) <-> exists k, Octet t p k /\ Right t k j);
  s_stands : forall p j a, p < wr -> (exists k i, In_put F c k i p /\ F k (Answer c i j)) -> (Stands F c j a <-> exists y, nth_error (begun e) j = Some y /\ a = qi_at y);
  (* what neither has: a source that is none, a response that ends with the connection, a switch *)
  s_none : (forall p, ~ Made_none t tt p) /\ forall p, ~ Unasked_c F c tt p;
  s_framed : forall g l s, In (g, l, s) (gives_ e) -> Framed g /\ s = false;
  s_stay : forall n a z f s, In (n, a, z, f, s) (files_ e) -> s = false;
  (* and nothing was taken that nobody put *)
  s_there : ~ Loose_on A }.

(** Of a response that the client has read in part [RRun] has no event.  So
    it is asked of the account that such a part lies in a response from its
    beginning, with the same mark, and is held for the request that it was
    made for. *)
Definition Read_fair : Prop := forall k i a z g f, F k (Got back i a z g f) -> a < z -> g = Complete \/
  (exists x l s, In (x, l, s) (gives_ e) /\ a = ri_at x /\ z <= stop x) /\ (forall k' i' z' g' f', F k' (Put back i' a z' g' f') -> f' = f) /\
  forall p n k' i' j, a <= p < z -> p < wr /\ (F k (Paired c i n) -> In_put F c k' i' p -> F k' (Answer c i' j) -> n = j).
Definition A_viol : Prop := Desync_on A.
(** The client has the end of a response at [z], that is as far as the server
    has written, the account does not have that end for the server, and the
    server has not closed. *)
Definition A_open : Prop := exists k i a z f, F k (Got back i a z Complete f) /\ a < z /\ (exists k', F k' (Written back z)) /\ ~ (exists k', F k' (Written back (S z))) /\
  ~ (exists k' i' f', F k' (Put back i' a z Complete f')) /\ ~ exists k', F k' (Shuts back).
Definition A_pending : Prop := ~ A_viol /\ A_open.
Definition A_safe : Prop := ~ A_viol /\ ~ A_open.

Hypothesis So : Solid r.
Variable b : cconn * sconn.
Hypothesis R : RRun r cc sc t b.
Hypothesis Q : Seen22.
Local Abbreviation Rx := (rrun_x _ _ _ _ _ R).
Local Abbreviation shape := (run_shape _ _ _ _ _ So Rx).
Local Abbreviation D2 := (cand_deeds r cc sc e).
Lemma read_lies i a z f s : In (i, a, z, f, s) (files_ e) -> z <= wr. Proof. intros I. exact (proj2 (h_file _ shape _ _ _ _ _ I)). Qed.
Lemma ask_lies i y : nth_error (begun e) i = Some y -> 0 < len (qi_text y). Proof. intros N. exact (h_ask _ shape _ _ N). Qed.
Lemma got_deed a z v : D2 (T.Got false a z v) -> v = true /\ a < z /\ exists i f s, In (i, a, z, f, s) (files_ e).
Proof.
  intros H. apply back_rest in H; [|reflexivity]. destruct H as [H|(? & ? & _ & X0)]; [|discriminate X0]. inversion H as [d _ H0| |]; subst. inversion H0; subst. split; [reflexivity|]. split; [assumption|eauto].
Qed.
Lemma read_deed i a z f s : In (i, a, z, f, s) (files_ e) -> a < z -> D2 (T.Got false a z true).
Proof. intros I Lz. exact (read_there _ _ _ _ _ _ _ _ _ I Lz). Qed.
Lemma up_deed a z v : D2 (T.Got true a z v) <-> TRLinks.pledged_deeds r cc sc e (T.Got true a z v).
Proof. split; [intros H; exact (back_rest _ _ _ _ H eq_refl)|intros H; now apply F_rest]. Qed.
Lemma plain_in d : deeds1 e d -> by_maker d = false -> put_rsp d = false -> D2 d.
Proof. intros H B N. apply F_rest; [exact N|]. left. now constructor. Qed.
Lemma in_bounds a z x a' z' v : (exists i y, nth_error (begun e) i = Some y /\ a = qi_at y /\ z = qi_at y + len (qi_text y) /\ x = Over) -> In_request a' z' v ->
  ~ a < a' < z /\ forall p, a <= p < z -> a' <= p < z' -> a = a' /\ (x = Over -> z' <= z) /\ (v = true -> z' = z /\ x <> Cut).
Proof.
  intros (i & y & N & -> & -> & ->) (j & y' & N' & -> & Le & W). split.
  - intros M. pose proof (ask_lies _ _ N'). assert (i = j) as <- by (apply (h_one _ shape (qi_at y')); [exists y|exists y']; split; auto; lia). rewrite N in N'. injection N' as <-. lia.
  - intros p P P'. assert (i = j) as <- by (apply (h_one _ shape p); [exists y|exists y']; split; auto; lia). rewrite N in N'. injection N' as <-. split; [reflexivity|]. split; [auto|]. intros V. split; [auto|discriminate].
Qed.

(** *** What is found on the connection is found on the account *)
Lemma message_there : Desync D2 -> Desync (Conn_deeds F c).
Proof.
  apply (deeds_carry _ _ way_of (fun l a z v => l = true /\ In_request a z v)).
  - exact (cand_plain r cc sc e).
  - intros [|] a z v H; [apply up_deed in H; destruct (s_take Q _ _ _ H); auto|]. left. destruct (got_deed _ _ _ H) as (-> & Lz & i & f & s & I). destruct (proj2 (s_read Q a z f) (ex_intro _ i (ex_intro _ s I))) as (k & j & G). exact (CD_got F c _ _ _ _ _ _ G Lz).
  - intros [|] a z H; [|destruct (got_deed _ _ _ H) as (_ & Lz & _); exact Lz]. apply up_deed in H. destruct H as [H|(a0 & n & B & X0)].
    + inversion H as [d _ H0| |]; subst. inversion H0 as [| |t1 t2 a0 n f E I| | | | | | | | |]; subst. destruct (h_got _ shape _ _ _ _ _ E I) as (_ & P). specialize (P eq_refl). lia.
    + injection X0 as -> ->. pose proof (proj1 (TRPledge.bound_over r cc sc So _ _ _ _ Rx B)). lia.
  - intros l a z x H Lz. inversion H as [d N H0|g l0 s I|g l0 s I Fr Le|g l0 s I N0 S|g l0 s I Fr S V W|g l0 s I Fr S V W]; subst.
    + destruct l; [|discriminate N]. destruct H0 as [H0|(? & ? & _ & X0)]; [|discriminate X0]. inversion H0 as [d _ H1| |]; subst. inversion H1 as [i y Y| | | | | | | | | | |]; subst.
      destruct (proj2 (s_ask Q i _ _) (ex_intro _ y (conj Y (conj eq_refl eq_refl)))) as (k & P). exists (qi_at y + len (qi_text y)), Over. split; [exact (CD_ask F c _ _ _ _ P)|]. split; [lia|]. right. left. auto.
    + destruct (s_give Q _ _ _ I ltac:(lia)) as (k & i & zz & gr & fin & P & Wr & Le & _). exists (Nat.min (stop g) wr), Open_. split; [exact (CD_part F c _ _ _ _ _ _ _ P Wr Lz Le)|split; [lia|now left]].
    + destruct (s_give Q _ _ _ I ltac:(lia)) as (k & i & zz & gr & fin & P & Wr & _ & E0 & _). destruct (E0 Le) as (-> & ->). rewrite Nat.min_l in Wr by exact Le. exists (stop g), Over. split; [exact (CD_whole F c _ _ _ _ _ P Wr Lz)|split; [lia|right; left; auto]].
    + destruct (N0 (proj1 (s_framed Q _ _ _ I))).
    + destruct (judge_once _ _ W (proj1 (s_cut Q _ _ _ I S V))).
    + destruct (proj2 (s_cut Q _ _ _ I S V)) as (k & i & zz & gr & fin & Br & Wr & L1 & L2). exists wr, Cut. split; [exact (CD_broken F c _ _ _ _ _ _ _ Br Wr L1 L2)|]. split; [lia|right; left; auto].
  - intros l a z x a' z' v H (-> & Ir). refine (proj1 (in_bounds a z x a' z' v _ Ir)). apply back_rest in H; [|reflexivity]. destruct H as [H|(? & ? & _ & X0)]; [|discriminate X0]. inversion H as [d _ H1| |]; subst. inversion H1; subst. eauto 8.
  - intros l a z x a' z' v p H (-> & Ir). refine (proj2 (in_bounds a z x a' z' v _ Ir) p). apply back_rest in H; [|reflexivity]. destruct H as [H|(? & ? & _ & X0)]; [|discriminate X0]. inversion H as [d _ H1| |]; subst. inversion H1; subst. eauto 8.
  - intros m x y H H'. right. apply back_rest in H; [|reflexivity]. destruct H as [H|(? & ? & _ & X0)]; [|discriminate X0]. inversion H as [d _ H1| |]; subst. inversion H1 as [| | | | | |g l s I| | | | |]; subst.
    apply back_rest in H'; [|reflexivity]. destruct H' as [H'|(? & ? & _ & X0)]; [|discriminate X0]. inversion H' as [d _ H2| |]; subst. inversion H2 as [| | | | | | | | | | |i a z f s' I' Lz]; subst. cbn [fst snd way_of]. pose proof (read_lies _ _ _ _ _ I') as Lw.
    destruct (s_give Q _ _ _ I ltac:(lia)) as (k & j & zz & gr & fin & P & Wr & Le & _ & Ef). rewrite (Ef (or_intror (ex_intro _ i (ex_intro _ z (ex_intro _ f (ex_intro _ s' I')))))) in P. rewrite (proj2 (s_framed Q _ _ _ I)). pose proof (sh_some no_for no_none _ shape _ (gives_in _ _ _ _ I)). split.
    + exact (CD_then F c _ _ _ _ _ _ _ P Wr ltac:(lia) ltac:(lia)).
    + destruct (proj2 (s_read Q (ri_at g) z f) (ex_intro _ i (ex_intro _ s' I'))) as (k' & j' & G). rewrite (s_stay Q _ _ _ _ _ I'). exact (CD_then_read F c _ _ _ _ _ _ G Lz).
Qed.
Lemma no_cand_none p : ~ Made_none t tt p. Proof. exact (proj1 (s_none Q) p). Qed.
Lemma take_low p n : Takes t p n -> p < wr.
Proof. intros T. destruct (takes_ok _ _ _ _ _ _ _ R T) as ((i & a & z & f & s & I & L) & _). pose proof (read_lies _ _ _ _ _ I). lia. Qed.
Theorem viol_there : Viol r cc sc t -> A_viol.
Proof.
  intros V. unfold A_viol, Desync_on. rewrite (spots_desync _ _ _ _ (conn_plain F c)), desync_u_is. apply desync22_is in V as [D|(x & p & n & T & [Z|(q & j & M & As & N)])].
  - left. left. exact (message_there D).
  - destruct x. destruct (no_cand_none p Z).
  - destruct x. right. exists tt, p, n. cbn [conn_side s_takes s_for s_none s_deeds TRLinks.pledge1] in *. pose proof (take_low _ _ T) as Lp. split; [apply (s_used Q) in T as (k & i & a & z & f & G & L & Pr); exists k, i, a, z, Complete, f; auto|]. right.
    destruct M as (k & j0 & y & O & Rt & Y & ->). pose proof (proj2 (s_made Q p j0 Lp) (ex_intro _ k (conj O Rt))) as An. pose proof An as (k1 & i1 & Ip & A1).
    assert (St : Stands F c j0 (qi_at y)) by (apply (s_stands Q p j0 _ Lp An); eauto).
    exists (ToServer, qi_at y), j0. split; [exists k1, i1, j0, (qi_at y); auto|].
    assert (j = j0) as ->.
    { apply (TRLinks.asked1 r cc sc) in As as (y' & Y' & E0). injection E0 as E0. apply (h_one _ shape (qi_at y)); [exists y'|exists y]; (split; [assumption|]); [pose proof (ask_lies _ _ Y')|pose proof (ask_lies _ _ Y)]; lia. }
    split; [|exact N]. destruct (proj2 (s_ask Q j0 _ _) (ex_intro _ y (conj Y (conj eq_refl eq_refl)))) as (k2 & P). exact (CD_asked F c _ _ _ _ P).
Qed.

(** *** And the other way round *)
Hypothesis Wh : Read_fair.
Definition In_response (a z : nat) : Prop := a < z /\ exists x l s, In (x, l, s) (gives_ e) /\ a = ri_at x /\ z <= stop x.
Lemma got_back a z v : Conn_deeds F c (T.Got ToClient a z v) -> a < z /\ (v = true /\ (exists i f s, In (i, a, z, f, s) (files_ e)) \/ v = false /\ In_response a z).
Proof.
  intros H. inversion H as [| | | | | | |k i a0 z0 g f G Lz| |]; subst. split; [exact Lz|]. destruct g; try (right; split; [reflexivity|]; split; [exact Lz|]; destruct (Wh _ _ _ _ _ _ G Lz) as [X0|(X0 & _)]; [discriminate X0|exact X0]).
  left. split; [reflexivity|]. destruct (proj1 (s_read Q a z f) (ex_intro _ k (ex_intro _ i G))) as (n & s & I). eauto.
Qed.
Lemma low_wrote k n : F k (Written back n) -> n <= wr. Proof. intros W. apply (s_wrote Q). eauto. Qed.
(** What the account has of a response so far, next to one of the connection. *)
Lemma back_put a z x : Conn_deeds F c (T.Put ToClient a z x) -> a < z -> z <= wr /\ exists g l s, In (g, l, s) (gives_ e) /\ a = ri_at g /\ z <= stop g /\ (x = Over -> z = stop g).
Proof.
  intros H Lz. inversion H as [| | | |k i a0 z0 g f n P Wr L1 L2|k i a0 z0 f P Wr L1|k i a0 z0 g f n Br Wr L1 L2| | |]; subst; pose proof (low_wrote _ _ Wr); (split; [assumption|]).
  - destruct (s_put Q _ _ _ _ _ _ P ltac:(lia)) as (x & l & s & I & -> & _ & Le & _). exists x, l, s. repeat split; auto; [lia|discriminate].
  - destruct (s_put Q _ _ _ _ _ _ P ltac:(lia)) as (x & l & s & I & -> & E0 & Le & _). specialize (E0 ltac:(lia) eq_refl). exists x, l, s. repeat split; auto. lia.
  - destruct Br as (P & _). destruct (s_put Q _ _ _ _ _ _ P ltac:(lia)) as (x & l & s & I & -> & _ & Le & _). exists x, l, s. repeat split; auto; [lia|discriminate].
Qed.
Lemma message_back : Desync (Conn_deeds F c) -> Desync D2.
Proof.
  apply (deeds_carry _ _ is_up (fun l a z v => l = ToServer /\ In_request a z v \/ l = ToClient /\ v = false /\ In_response a z)).
  - exact (conn_plain F c).
  - intros [|] a z v H; [destruct (s_took Q _ _ _ H) as [H'|H']; [left; now apply up_deed|now right; left]|]. destruct (got_back _ _ _ H) as (Lz & [(-> & i & f & s & I)|Pt]); [left; exact (read_deed _ _ _ _ _ I Lz)|right; right; auto].
  - intros [|] a z H; [|exact (proj1 (got_back _ _ _ H))]. destruct (s_took Q _ _ _ H) as [H'|(i & y & N & -> & _ & E0)]; [|rewrite (E0 eq_refl); pose proof (ask_lies _ _ N); lia].
    destruct H' as [H'|(a0 & n & B & X0)].
    + inversion H' as [d _ H0| |]; subst. inversion H0 as [| |t1 t2 a0 n f E I| | | | | | | | |]; subst. destruct (h_got _ shape _ _ _ _ _ E I) as (_ & P). specialize (P eq_refl). lia.
    + injection X0 as -> ->. pose proof (proj1 (TRPledge.bound_over r cc sc So _ _ _ _ Rx B)). lia.
  - intros l a z x H Lz. inversion H as [k i a0 z0 P| | | |k i a0 z0 g f n P Wr L1 L2|k i a0 z0 f P Wr L1|k i a0 z0 g f n Br Wr L1 L2| | |]; subst.
    + destruct (proj1 (s_ask Q i a z) (ex_intro _ k P)) as (y & Y & -> & ->). exists (qi_at y + len (qi_text y)), Over. split; [exact (plain_in _ (H_ask e _ _ Y) eq_refl eq_refl)|]. split; [lia|right; left; auto].
    + pose proof (low_wrote _ _ Wr). destruct (s_put Q _ _ _ _ _ _ P ltac:(lia)) as (x & l & s & I & -> & _ & Le & _). exists (Nat.min (stop x) wr), Open_. split; [exact (F_sent _ _ _ _ _ _ I)|]. split; [lia|now left].
    + pose proof (low_wrote _ _ Wr) as Lw. destruct (s_put Q _ _ _ _ _ _ P ltac:(lia)) as (x & l & s & I & -> & E0 & _ & _). specialize (E0 Lw eq_refl). subst z. exists (stop x), Over. split; [exact (F_full _ _ _ _ _ _ I (proj1 (s_framed Q _ _ _ I)) Lw)|]. split; [lia|right; left; auto].
    + pose proof (low_wrote _ _ Wr) as Lw. destruct (s_broke Q _ _ _ _ _ _ _ (conj Br (conj Wr (conj L1 L2)))) as [(Sh & x & l & s & I & -> & L3)|Nf].
      * exists wr, Cut. split; [exact (F_cut _ _ _ _ _ _ I (proj1 (s_framed Q _ _ _ I)) Sh ltac:(lia) (proj1 (s_cut Q _ _ _ I Sh ltac:(lia))))|]. split; [lia|right; left; auto].
      * destruct (back_put _ _ _ H Lz) as (_ & x & l & s & I & -> & Le & _). exists (Nat.min (stop x) wr), Open_. split; [exact (F_sent _ _ _ _ _ _ I)|]. split; [lia|]. right. right. split; [reflexivity|]. intros z1 G. apply Nf. destruct (got_back _ _ _ G) as (_ & [(_ & i1 & f1 & s1 & I1)|(X0 & _)]); [|discriminate X0]. exists i1, z1, f1, s1. exact I1.
  - intros l a z x a' z' v H [(-> & Ir)|(-> & -> & Lz & x1 & l1 & s1 & I1 & -> & Le1)].
    + refine (proj1 (in_bounds a z x a' z' v _ Ir)). inversion H as [k i a0 z0 P| | | | | | | | |]; subst. destruct (proj1 (s_ask Q i a z) (ex_intro _ k P)) as (y & Y & -> & ->). eauto 8.
    + intros M. destruct (back_put _ _ _ H ltac:(lia)) as (_ & x2 & l2 & s2 & I2 & -> & Le2 & _). assert (x2 = x1) as -> by (apply (sh_same _ shape _ _ (ri_at x1) (gives_in _ _ _ _ I2) (gives_in _ _ _ _ I1)); lia). lia.
  - intros l a z x a' z' v p H [(-> & Ir)|(-> & -> & Lz & x1 & l1 & s1 & I1 & -> & Le1)].
    + refine (proj2 (in_bounds a z x a' z' v _ Ir) p). inversion H as [k i a0 z0 P| | | | | | | | |]; subst. destruct (proj1 (s_ask Q i a z) (ex_intro _ k P)) as (y & Y & -> & ->). eauto 8.
    + intros M M'. destruct (back_put _ _ _ H ltac:(lia)) as (_ & x2 & l2 & s2 & I2 & -> & Le2 & Ov). assert (x2 = x1) as -> by (apply (sh_same _ shape _ _ p (gives_in _ _ _ _ I2) (gives_in _ _ _ _ I1)); lia). split; [reflexivity|]. split; [intros X0; rewrite (Ov X0); exact Le1|discriminate].
  - intros m x y H H'. inversion H as [| | | | | | | |k i a z g f n P Wr L1 L2|]; subst. inversion H' as [| | | | | | | | |k' i' a' z' g' f' G Lz]; subst.
    assert (Cm : g' = Complete \/ g' <> Complete) by (destruct g'; [right|left|right]; congruence || discriminate). destruct Cm as [->|Ng]; [right|left; destruct (Wh _ _ _ _ _ _ G Lz) as [X0|(_ & X0 & _)]; [contradiction|now rewrite (X0 _ _ _ _ _ P)]].
    destruct (proj1 (s_read Q a z' f') (ex_intro _ k' (ex_intro _ i' G))) as (n' & s' & I'). pose proof (s_stay Q _ _ _ _ _ I') as ->.
    pose proof (low_wrote _ _ Wr). destruct (s_put Q _ _ _ _ _ _ P ltac:(lia)) as (x & l & s & I & Ea & _ & _ & Ef). pose proof (Ef (or_intror (ex_intro _ n' (ex_intro _ z' (ex_intro _ f' (ex_intro _ false I')))))) as ->. cbn [fst snd is_up]. split.
    + rewrite Ea. pose proof (proj2 (s_framed Q _ _ _ I)) as ->. exact (plain_in _ (H_then_s e _ _ _ I) eq_refl eq_refl).
    + exact (plain_in _ (H_then_c e _ _ _ _ _ I' Lz) eq_refl eq_refl).
Qed.
Theorem viol_back : A_viol -> Viol r cc sc t.
Proof.
  unfold A_viol, Desync_on. rewrite (spots_desync _ _ _ _ (conn_plain F c)), desync_u_is. intros [[D|(l & p & n & X0)]|(x & p & n & U & [Z|(q & j & M & As & N)])].
  - apply desync22_is. left. exact (message_back D).
  - destruct (s_there Q). exists l, p, n. exact X0.
  - destruct x. destruct (proj2 (s_none Q) p Z).
  - destruct x. cbn [conn_side s_takes s_for s_none s_deeds] in *. apply desync22_is. right. destruct U as (k & i & a & z & g & f & G & L & Pr).
    destruct (Wh _ _ _ _ _ _ G ltac:(lia)) as [->|(_ & _ & Fa)].
    2: { exfalso. destruct M as (k1 & i1 & j1 & a1 & Ip & An & St & ->). destruct (Fa p n k1 i1 j1 L) as (Lp & Fn). specialize (Fn Pr Ip An). subst j1. destruct (proj1 (s_stands Q p n a1 Lp (ex_intro _ k1 (ex_intro _ i1 (conj Ip An)))) St) as (y & Y & ->).
      inversion As as [|k3 i3 a3 z3 P| | | | | | | |]; subst. destruct (proj1 (s_ask Q _ _ _) (ex_intro _ k3 P)) as (y' & Y' & Ea & _). apply N. pose proof (ask_lies _ _ Y). pose proof (ask_lies _ _ Y'). apply (h_one _ shape (qi_at y)); [exists y'|exists y]; (split; [assumption|lia]). }
    assert (T : Takes t p n) by (apply (s_used Q); eauto 8). pose proof (take_low _ _ T) as Lp.
    exists tt, p, n. split; [exact T|]. right. destruct M as (k1 & i1 & j1 & a1 & Ip & An & St & ->). destruct (proj1 (s_stands Q p j1 a1 Lp (ex_intro _ k1 (ex_intro _ i1 (conj Ip An)))) St) as (y & Y & ->).
    destruct (proj1 (s_made Q p j1 Lp) (ex_intro _ k1 (ex_intro _ i1 (conj Ip An)))) as (k2 & O & Rt). exists (true, qi_at y), j. split; [exists k2, j1, y; auto|]. split; [|exact N].
    inversion As as [|k3 i3 a3 z3 P| | | | | | | |]; subst. destruct (proj1 (s_ask Q _ _ _) (ex_intro _ k3 P)) as (y' & Y' & Ea & _). apply (TRLinks.asked1 r cc sc). exists y'. split; [exact Y'|now rewrite Ea].
Qed.
(** An end of the client where the server has stopped so far. *)
Lemma open_there : Unsettled e -> A_open.
Proof.
  intros (g & (l & s & i & f & s' & I & J & Lg) & N). destruct (proj2 (s_read Q _ _ f) (ex_intro _ i (ex_intro _ s' J))) as (k & i' & G). exists k, i', (ri_at g), wr, f. split; [exact G|]. split; [lia|]. split; [apply (s_wrote Q); lia|]. split; [intros X0; apply (s_wrote Q) in X0; lia|]. split.
  - intros (k1 & i1 & f1 & P). destruct (s_put Q _ _ _ _ _ _ P ltac:(lia)) as (x & l1 & s1 & I1 & Ea & E0 & _). specialize (E0 (le_n _) eq_refl). assert (X0 : (x, l1, s1) = (g, l, s)) by (apply (sh_give _ shape _ _ I1 I); symmetry; exact Ea). injection X0 as -> _ _. lia.
  - intros Sh. apply (s_shut Q) in Sh. apply N. right. split; [exact Sh|]. right. right. exact (proj1 (s_cut Q _ _ _ I Sh Lg)).
Qed.
Lemma open_back : ~ Viol r cc sc t -> A_open -> Unsettled e.
Proof.
  intros Nv (k & i & a & z & f & G & Lz & W1 & W2 & Np & Ns). destruct (proj1 (s_read Q a z f) (ex_intro _ k (ex_intro _ i G))) as (n & s & I). apply (s_wrote Q) in W1. assert (z = wr) as -> by (destruct (Nat.lt_ge_cases z wr) as [L|L]; [destruct W2; apply (s_wrote Q); lia|lia]).
  destruct (sh_at no_for _ shape a Lz) as (g & l & s0 & Ig & Lg). pose proof (read_deed _ _ _ _ _ I Lz) as Gd. assert (Dv : Desync D2 -> False) by (intros D; apply Nv, desync22_is; now left).
  destruct (Nat.eq_dec (ri_at g) a) as [<-|Ne]; [|destruct Dv; left; refine (DM_inside _ _ _ _ _ _ _ _ (F_sent _ _ _ _ _ _ Ig) Gd _); lia].
  destruct (Nat.lt_trichotomy (stop g) wr) as [L|[L|L]].
  - destruct Dv. left. refine (DM_long _ _ _ _ _ _ (F_full _ _ _ _ _ _ Ig (proj1 (s_framed Q _ _ _ Ig)) _) Gd _); lia.
  - destruct Np. destruct (s_give Q _ _ _ Ig Lz) as (k1 & i1 & z1 & gr & fin1 & P & _ & _ & E0 & _). destruct (E0 ltac:(lia)) as (-> & ->). rewrite L in P. eauto.
  - exists g. split; [exists l, s0, n, f, s; split; [exact Ig|split; [exact I|lia]]|]. intros [X0|(Sh & _)]; [lia|]. apply Ns. now apply (s_shut Q).
Qed.
(** FS87 *)
Theorem states_same : (A_viol <-> Viol r cc sc t) /\ (A_pending <-> Pending r cc sc t) /\ (A_safe <-> Safe r cc sc t).
Proof. pose proof viol_there. pose proof viol_back. pose proof open_there. pose proof open_back. unfold A_pending, A_safe, Pending, Safe. tauto. Qed.
End Seen.
