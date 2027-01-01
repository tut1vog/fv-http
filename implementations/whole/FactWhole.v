(** * FS95-D (file FactWhole): an account that says by itself what is whole

    [FactSame.Seen22] asks that every response in the midst of which the
    server closed is given up ([s_cut]).  So it leaves out the executions
    where what was written is whole, as the header section of an answer to a
    HEAD is; and [FactBack.closed_head] shows that an account with no word on
    that finds a desync where SD 2.2 finds none.

    - [SeenW]: the same facts, but of such a response the account may say
      that it is whole where the writing stopped.  [seen_w]: [Seen22] is a
      case of it;
    - [states_whole]: then the three states are the same.  [Cut_there] is
      not asked; the other facts of [SeenW] are;
    - [acct_by W]: the account of [FactBack.acct] with [W] for its word on
      what is whole.  [by_states]: the states are the same if [W] is right;
    - [blank_states]: [FSGrammar.by_blank] is right: the method, the status
      and the first empty line will do, and [RspOctets] is not asked;
    - [closed_fixed]: then [closed_head] is gone: the account of [head8s] is
      [Safe], as SD 2.2 has it;
    - [short_kept]: and a response that was cut off, and is taken for whole
      by its client, is a desync still.  That client is not HF's ([FSEndEx]);
      [FSGrammarEx.loose_misses] has what a looser word would miss.

    No program is named.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFSeq HFXRun HFXInst HFXOctets HFServerConn HFClientConn HFConn QARead QABound TRBook TRHop TRDesync TRSpots TRUnits TRRelay TRShape TRMade1 FSEnd FSCand FSCandSide FSCandState HSDHead FSHead FSEndEx FSCandEx HSIdle HSRefuse FSGrammar FSGrammarEx.
From FvHttp Require TRCommitEx TRCommon TRLinks TRBreach TRSettled TRLinkHist TRSafe HSDBound TRPledge.
From DMCommon Require Import Facts CommFacts.
From DMJoint Require Import PairSD.
From IVPair Require Import ConnSide.
From IVWhole Require Import FactSame FactBack.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Module T := FvHttp.TRDesync.

(** ** The two sides of one connection *)
Section Seen.
Variables (r : rule) (cc : ccfg) (sc : scfg) (F : nat -> cfact -> Prop) (c : conn) (t : list rev1).
Local Abbreviation up := (Line c ToServer).
Local Abbreviation back := (Line c ToClient).
Local Abbreviation e := (TRMade1.conn t).
Local Abbreviation A := (conn_side F c).
Local Abbreviation wr := (wrote_ e).
Local Abbreviation In_request := (In_request t).
Local Abbreviation Given_up := (Given_up F c).
Local Abbreviation Filed_from := (Filed_from t).
(** The server has closed in the midst of [g], and what is written of it is
    whole for the request that it answers. *)
Definition Ended_whole (g : HFXRun.rinst) : Prop := In XsShut e /\ ri_at g < wr < stop g /\ Is_whole by_request e g.

Record SeenW : Prop := mkSeenW {
  (* the requests: each with its number, beginning and end *)
  ws_ask : forall i a z, (exists k, F k (Put up i a z Complete true)) <-> exists y, nth_error (begun e) i = Some y /\ a = qi_at y /\ z = qi_at y + len (qi_text y);
  (* what the server took for one; what is on one side only lies in a request *)
  ws_take : forall a z v, TRLinks.pledged_deeds r cc sc e (T.Got true a z v) -> Conn_deeds F c (T.Got ToServer a z v) \/ In_request a z v;
  ws_took : forall a z v, Conn_deeds F c (T.Got ToServer a z v) -> TRLinks.pledged_deeds r cc sc e (T.Got true a z v) \/ In_request a z v;
  (* the responses: each that is begun on the line, with its end once it is there *)
  ws_give : forall g l s, In (g, l, s) (gives_ e) -> ri_at g < wr -> exists k i z gr fin, F k (Put back i (ri_at g) z gr fin) /\ F k (Written back (Nat.min (stop g) wr)) /\ Nat.min (stop g) wr <= z /\ (stop g <= wr -> gr = Complete /\ z = stop g) /\ (stop g <= wr \/ Filed_from (ri_at g) -> fin = l);
  ws_put : forall k i a z g fin, F k (Put back i a z g fin) -> a < wr -> exists x l s, In (x, l, s) (gives_ e) /\ a = ri_at x /\ (z <= wr -> g = Complete -> z = stop x \/ z = wr /\ Ended_whole x) /\ Nat.min z wr <= stop x /\ (stop x <= wr \/ Filed_from a -> l = fin);
  ws_wrote : forall n, (exists k, F k (Written back n)) <-> n <= wr;
  ws_shut : (exists k, F k (Shuts back)) <-> In XsShut e;
  (* the end in force of one that is not all written *)
  ws_cut : forall g l s, In (g, l, s) (gives_ e) -> In XsShut e -> ri_at g < wr < stop g -> Is_cut by_request e g /\ (exists k i z gr fin, Given_up k i (ri_at g) wr z gr fin) \/ Is_whole by_request e g /\ (exists k i fin, F k (Put back i (ri_at g) wr Complete fin) /\ F k (Written back wr));
  (* an account may have it before the server has closed; the client has then not read it to an end *)
  ws_broke : forall k i a n z g fin, Given_up k i a n z g fin -> (In XsShut e /\ exists x l s, In (x, l, s) (gives_ e) /\ a = ri_at x /\ wr < stop x /\ Is_cut by_request e x) \/ ~ Filed_from a;
  (* what the client read to its end, and for which request *)
  ws_read : forall a z f, (exists k i, F k (Got back i a z Complete f)) <-> exists n s, In (n, a, z, f, s) (files_ e);
  ws_used : forall p n, Takes t p n <-> exists k i a z f, F k (Got back i a z Complete f) /\ a <= p < z /\ F k (Paired c i n);
  (* for which request each octet was made *)
  ws_made : forall p j, p < wr -> ((exists k i, In_put F c k i p /\ F k (Answer c i j)) <-> exists k, Octet t p k /\ Right t k j);
  ws_stands : forall p j a, p < wr -> (exists k i, In_put F c k i p /\ F k (Answer c i j)) -> (Stands F c j a <-> exists y, nth_error (begun e) j = Some y /\ a = qi_at y);
  (* what neither has: a source that is none, a response that ends with the connection, a switch *)
  ws_none : (forall p, ~ Made_none t tt p) /\ forall p, ~ Unasked_c F c tt p;
  ws_framed : forall g l s, In (g, l, s) (gives_ e) -> Framed g /\ s = false;
  ws_stay : forall n a z f s, In (n, a, z, f, s) (files_ e) -> s = false;
  (* and nothing was taken that nobody put *)
  ws_there : ~ Loose_on A }.
(** The facts of [Seen22] are such facts. *)
Lemma seen_w : Seen22 r cc sc F c t -> SeenW.
Proof.
  intros Q. constructor; try apply Q.
  - intros k i a z g fin P L. destruct (s_put _ _ _ _ _ _ Q _ _ _ _ _ _ P L) as (x & l & s & I & Ea & E0 & X). exists x, l, s. auto 8.
  - intros g l s I Sh L. left. exact (s_cut _ _ _ _ _ _ Q _ _ _ I Sh L).
  - intros k i a n z g fin G. destruct (s_broke _ _ _ _ _ _ Q _ _ _ _ _ _ _ G) as [(Sh & x & l & s & I & -> & L)|N]; [left|now right]. split; [exact Sh|]. exists x, l, s. repeat split; auto. destruct G as (_ & W & L1 & _). apply (s_cut _ _ _ _ _ _ Q _ _ _ I Sh). split; [|exact L]. apply Nat.lt_le_trans with n; [exact L1|]. apply (s_wrote _ _ _ _ _ _ Q). eauto.
Qed.

Local Abbreviation Read_fair := (Read_fair F c t).
Local Abbreviation A_viol := (A_viol F c).
Local Abbreviation A_open := (A_open F c).
Hypothesis So : Solid r.
Variable b : cconn * sconn.
Hypothesis R : RRun r cc sc t b.
Hypothesis Q : SeenW.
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
  - intros [|] a z v H; [apply up_deed in H; destruct (ws_take Q _ _ _ H); auto|]. left. destruct (got_deed _ _ _ H) as (-> & Lz & i & f & s & I). destruct (proj2 (ws_read Q a z f) (ex_intro _ i (ex_intro _ s I))) as (k & j & G). exact (CD_got F c _ _ _ _ _ _ G Lz).
  - intros [|] a z H; [|destruct (got_deed _ _ _ H) as (_ & Lz & _); exact Lz]. apply up_deed in H. destruct H as [H|(a0 & n & B & X0)].
    + inversion H as [d _ H0| |]; subst. inversion H0 as [| |t1 t2 a0 n f E I| | | | | | | | |]; subst. destruct (h_got _ shape _ _ _ _ _ E I) as (_ & P). specialize (P eq_refl). lia.
    + injection X0 as -> ->. pose proof (proj1 (TRPledge.bound_over r cc sc So _ _ _ _ Rx B)). lia.
  - intros l a z x H Lz. inversion H as [d N H0|g l0 s I|g l0 s I Fr Le|g l0 s I N0 S|g l0 s I Fr S V W|g l0 s I Fr S V W]; subst.
    + destruct l; [|discriminate N]. destruct H0 as [H0|(? & ? & _ & X0)]; [|discriminate X0]. inversion H0 as [d _ H1| |]; subst. inversion H1 as [i y Y| | | | | | | | | | |]; subst.
      destruct (proj2 (ws_ask Q i _ _) (ex_intro _ y (conj Y (conj eq_refl eq_refl)))) as (k & P). exists (qi_at y + len (qi_text y)), Over. split; [exact (CD_ask F c _ _ _ _ P)|]. split; [lia|]. right. left. auto.
    + destruct (ws_give Q _ _ _ I ltac:(lia)) as (k & i & zz & gr & fin & P & Wr & Le & _). exists (Nat.min (stop g) wr), Open_. split; [exact (CD_part F c _ _ _ _ _ _ _ P Wr Lz Le)|split; [lia|now left]].
    + destruct (ws_give Q _ _ _ I ltac:(lia)) as (k & i & zz & gr & fin & P & Wr & _ & E0 & _). destruct (E0 Le) as (-> & ->). rewrite Nat.min_l in Wr by exact Le. exists (stop g), Over. split; [exact (CD_whole F c _ _ _ _ _ P Wr Lz)|split; [lia|right; left; auto]].
    + destruct (N0 (proj1 (ws_framed Q _ _ _ I))).
    + destruct (ws_cut Q _ _ _ I S V) as [(Cu & _)|(_ & k & i & fin & P & Wr)]; [destruct (judge_once _ _ W Cu)|]. exists wr, Over. split; [exact (CD_whole F c _ _ _ _ _ P Wr (proj1 V))|]. split; [lia|right; left; auto].
    + destruct (ws_cut Q _ _ _ I S V) as [(_ & k & i & zz & gr & fin & Br & Wr & L1 & L2)|(Wo & _)]; [|destruct (judge_once _ _ Wo W)]. exists wr, Cut. split; [exact (CD_broken F c _ _ _ _ _ _ _ Br Wr L1 L2)|]. split; [lia|right; left; auto].
  - intros l a z x a' z' v H (-> & Ir). refine (proj1 (in_bounds a z x a' z' v _ Ir)). apply back_rest in H; [|reflexivity]. destruct H as [H|(? & ? & _ & X0)]; [|discriminate X0]. inversion H as [d _ H1| |]; subst. inversion H1; subst. eauto 8.
  - intros l a z x a' z' v p H (-> & Ir). refine (proj2 (in_bounds a z x a' z' v _ Ir) p). apply back_rest in H; [|reflexivity]. destruct H as [H|(? & ? & _ & X0)]; [|discriminate X0]. inversion H as [d _ H1| |]; subst. inversion H1; subst. eauto 8.
  - intros m x y H H'. right. apply back_rest in H; [|reflexivity]. destruct H as [H|(? & ? & _ & X0)]; [|discriminate X0]. inversion H as [d _ H1| |]; subst. inversion H1 as [| | | | | |g l s I| | | | |]; subst.
    apply back_rest in H'; [|reflexivity]. destruct H' as [H'|(? & ? & _ & X0)]; [|discriminate X0]. inversion H' as [d _ H2| |]; subst. inversion H2 as [| | | | | | | | | | |i a z f s' I' Lz]; subst. cbn [fst snd way_of]. pose proof (read_lies _ _ _ _ _ I') as Lw.
    destruct (ws_give Q _ _ _ I ltac:(lia)) as (k & j & zz & gr & fin & P & Wr & Le & _ & Ef). rewrite (Ef (or_intror (ex_intro _ i (ex_intro _ z (ex_intro _ f (ex_intro _ s' I')))))) in P. rewrite (proj2 (ws_framed Q _ _ _ I)). pose proof (sh_some no_for no_none _ shape _ (gives_in _ _ _ _ I)). split.
    + exact (CD_then F c _ _ _ _ _ _ _ P Wr ltac:(lia) ltac:(lia)).
    + destruct (proj2 (ws_read Q (ri_at g) z f) (ex_intro _ i (ex_intro _ s' I'))) as (k' & j' & G). rewrite (ws_stay Q _ _ _ _ _ I'). exact (CD_then_read F c _ _ _ _ _ _ G Lz).
Qed.
Lemma no_cand_none p : ~ Made_none t tt p. Proof. exact (proj1 (ws_none Q) p). Qed.
Lemma take_low p n : Takes t p n -> p < wr.
Proof. intros T. destruct (takes_ok _ _ _ _ _ _ _ R T) as ((i & a & z & f & s & I & L) & _). pose proof (read_lies _ _ _ _ _ I). lia. Qed.
Theorem viol_there : Viol r cc sc t -> A_viol.
Proof.
  intros V. unfold A_viol, Desync_on. rewrite (spots_desync _ _ _ _ (conn_plain F c)), desync_u_is. apply desync22_is in V as [D|(x & p & n & T & [Z|(q & j & M & As & N)])].
  - left. left. exact (message_there D).
  - destruct x. destruct (no_cand_none p Z).
  - destruct x. right. exists tt, p, n. cbn [conn_side s_takes s_for s_none s_deeds TRLinks.pledge1] in *. pose proof (take_low _ _ T) as Lp. split; [apply (ws_used Q) in T as (k & i & a & z & f & G & L & Pr); exists k, i, a, z, Complete, f; auto|]. right.
    destruct M as (k & j0 & y & O & Rt & Y & ->). pose proof (proj2 (ws_made Q p j0 Lp) (ex_intro _ k (conj O Rt))) as An. pose proof An as (k1 & i1 & Ip & A1).
    assert (St : Stands F c j0 (qi_at y)) by (apply (ws_stands Q p j0 _ Lp An); eauto).
    exists (ToServer, qi_at y), j0. split; [exists k1, i1, j0, (qi_at y); auto|].
    assert (j = j0) as ->.
    { apply (TRLinks.asked1 r cc sc) in As as (y' & Y' & E0). injection E0 as E0. apply (h_one _ shape (qi_at y)); [exists y'|exists y]; (split; [assumption|]); [pose proof (ask_lies _ _ Y')|pose proof (ask_lies _ _ Y)]; lia. }
    split; [|exact N]. destruct (proj2 (ws_ask Q j0 _ _) (ex_intro _ y (conj Y (conj eq_refl eq_refl)))) as (k2 & P). exact (CD_asked F c _ _ _ _ P).
Qed.

(** *** And the other way round *)
Hypothesis Wh : Read_fair.
Definition In_response (a z : nat) : Prop := a < z <= wr /\ exists x l s, In (x, l, s) (gives_ e) /\ a = ri_at x /\ z <= stop x.
Lemma got_back a z v : Conn_deeds F c (T.Got ToClient a z v) -> a < z /\ (v = true /\ (exists i f s, In (i, a, z, f, s) (files_ e)) \/ v = false /\ In_response a z).
Proof.
  intros H. inversion H as [| | | | | | |k i a0 z0 g f G Lz| |]; subst. split; [exact Lz|]. destruct g; try (right; split; [reflexivity|]; destruct (Wh _ _ _ _ _ _ G Lz) as [X0|(X0 & _ & Fa)]; [discriminate X0|split; [|exact X0]]; destruct (Fa (pred z) 0 0 0 0 ltac:(lia)) as (Lw & _); lia).
  left. split; [reflexivity|]. destruct (proj1 (ws_read Q a z f) (ex_intro _ k (ex_intro _ i G))) as (n & s & I). eauto.
Qed.
Lemma low_wrote k n : F k (Written back n) -> n <= wr. Proof. intros W. apply (ws_wrote Q). eauto. Qed.
(** What the account has of a response so far, next to one of the connection. *)
Lemma back_put a z x : Conn_deeds F c (T.Put ToClient a z x) -> a < z -> z <= wr /\ exists g l s, In (g, l, s) (gives_ e) /\ a = ri_at g /\ z <= stop g /\ (x = Over -> z = stop g \/ z = wr).
Proof.
  intros H Lz. inversion H as [| | | |k i a0 z0 g f n P Wr L1 L2|k i a0 z0 f P Wr L1|k i a0 z0 g f n Br Wr L1 L2| | |]; subst; pose proof (low_wrote _ _ Wr); (split; [assumption|]).
  - destruct (ws_put Q _ _ _ _ _ _ P ltac:(lia)) as (x & l & s & I & -> & _ & Le & _). exists x, l, s. repeat split; auto; [lia|discriminate].
  - destruct (ws_put Q _ _ _ _ _ _ P ltac:(lia)) as (x & l & s & I & -> & E0 & Le & _). specialize (E0 ltac:(lia) eq_refl). exists x, l, s. repeat split; auto; [lia|]. intros _. destruct E0 as [E0|(E0 & _)]; auto.
  - destruct Br as (P & _). destruct (ws_put Q _ _ _ _ _ _ P ltac:(lia)) as (x & l & s & I & -> & _ & Le & _). exists x, l, s. repeat split; auto; [lia|discriminate].
Qed.
Lemma message_back : Desync (Conn_deeds F c) -> Desync D2.
Proof.
  apply (deeds_carry _ _ is_up (fun l a z v => l = ToServer /\ In_request a z v \/ l = ToClient /\ v = false /\ In_response a z)).
  - exact (conn_plain F c).
  - intros [|] a z v H; [destruct (ws_took Q _ _ _ H) as [H'|H']; [left; now apply up_deed|now right; left]|]. destruct (got_back _ _ _ H) as (Lz & [(-> & i & f & s & I)|Pt]); [left; exact (read_deed _ _ _ _ _ I Lz)|right; right; auto].
  - intros [|] a z H; [|exact (proj1 (got_back _ _ _ H))]. destruct (ws_took Q _ _ _ H) as [H'|(i & y & N & -> & _ & E0)]; [|rewrite (E0 eq_refl); pose proof (ask_lies _ _ N); lia].
    destruct H' as [H'|(a0 & n & B & X0)].
    + inversion H' as [d _ H0| |]; subst. inversion H0 as [| |t1 t2 a0 n f E I| | | | | | | | |]; subst. destruct (h_got _ shape _ _ _ _ _ E I) as (_ & P). specialize (P eq_refl). lia.
    + injection X0 as -> ->. pose proof (proj1 (TRPledge.bound_over r cc sc So _ _ _ _ Rx B)). lia.
  - intros l a z x H Lz. inversion H as [k i a0 z0 P| | | |k i a0 z0 g f n P Wr L1 L2|k i a0 z0 f P Wr L1|k i a0 z0 g f n Br Wr L1 L2| | |]; subst.
    + destruct (proj1 (ws_ask Q i a z) (ex_intro _ k P)) as (y & Y & -> & ->). exists (qi_at y + len (qi_text y)), Over. split; [exact (plain_in _ (H_ask e _ _ Y) eq_refl eq_refl)|]. split; [lia|right; left; auto].
    + pose proof (low_wrote _ _ Wr). destruct (ws_put Q _ _ _ _ _ _ P ltac:(lia)) as (x & l & s & I & -> & _ & Le & _). exists (Nat.min (stop x) wr), Open_. split; [exact (F_sent _ _ _ _ _ _ I)|]. split; [lia|now left].
    + pose proof (low_wrote _ _ Wr) as Lw. destruct (ws_put Q _ _ _ _ _ _ P ltac:(lia)) as (x & l & s & I & -> & E0 & _ & _). specialize (E0 Lw eq_refl). destruct E0 as [E0|(-> & Sh & L3 & Wo)]; [subst z|exists wr, Over; split; [exact (F_whole _ _ _ _ _ _ I (proj1 (ws_framed Q _ _ _ I)) Sh L3 Wo)|]; split; [lia|right; left; auto]]. exists (stop x), Over. split; [exact (F_full _ _ _ _ _ _ I (proj1 (ws_framed Q _ _ _ I)) Lw)|]. split; [lia|right; left; auto].
    + pose proof (low_wrote _ _ Wr) as Lw. destruct (ws_broke Q _ _ _ _ _ _ _ (conj Br (conj Wr (conj L1 L2)))) as [(Sh & x & l & s & I & -> & L3 & Cu)|Nf].
      * exists wr, Cut. split; [exact (F_cut _ _ _ _ _ _ I (proj1 (ws_framed Q _ _ _ I)) Sh ltac:(lia) Cu)|]. split; [lia|right; left; auto].
      * destruct (back_put _ _ _ H Lz) as (_ & x & l & s & I & -> & Le & _). exists (Nat.min (stop x) wr), Open_. split; [exact (F_sent _ _ _ _ _ _ I)|]. split; [lia|]. right. right. split; [reflexivity|]. intros z1 G. apply Nf. destruct (got_back _ _ _ G) as (_ & [(_ & i1 & f1 & s1 & I1)|(X0 & _)]); [|discriminate X0]. exists i1, z1, f1, s1. exact I1.
  - intros l a z x a' z' v H [(-> & Ir)|(-> & -> & Lz & x1 & l1 & s1 & I1 & -> & Le1)].
    + refine (proj1 (in_bounds a z x a' z' v _ Ir)). inversion H as [k i a0 z0 P| | | | | | | | |]; subst. destruct (proj1 (ws_ask Q i a z) (ex_intro _ k P)) as (y & Y & -> & ->). eauto 8.
    + intros M. destruct (back_put _ _ _ H ltac:(lia)) as (_ & x2 & l2 & s2 & I2 & -> & Le2 & _). assert (x2 = x1) as -> by (apply (sh_same _ shape _ _ (ri_at x1) (gives_in _ _ _ _ I2) (gives_in _ _ _ _ I1)); lia). lia.
  - intros l a z x a' z' v p H [(-> & Ir)|(-> & -> & Lz & x1 & l1 & s1 & I1 & -> & Le1)].
    + refine (proj2 (in_bounds a z x a' z' v _ Ir) p). inversion H as [k i a0 z0 P| | | | | | | | |]; subst. destruct (proj1 (ws_ask Q i a z) (ex_intro _ k P)) as (y & Y & -> & ->). eauto 8.
    + intros M M'. destruct (back_put _ _ _ H ltac:(lia)) as (_ & x2 & l2 & s2 & I2 & -> & Le2 & Ov). assert (x2 = x1) as -> by (apply (sh_same _ shape _ _ p (gives_in _ _ _ _ I2) (gives_in _ _ _ _ I1)); lia). split; [reflexivity|]. split; [intros X0; destruct (Ov X0); lia|discriminate].
  - intros m x y H H'. inversion H as [| | | | | | | |k i a z g f n P Wr L1 L2|]; subst. inversion H' as [| | | | | | | | |k' i' a' z' g' f' G Lz]; subst.
    assert (Cm : g' = Complete \/ g' <> Complete) by (destruct g'; [right|left|right]; congruence || discriminate). destruct Cm as [->|Ng]; [right|left; destruct (Wh _ _ _ _ _ _ G Lz) as [X0|(_ & X0 & _)]; [contradiction|now rewrite (X0 _ _ _ _ _ P)]].
    destruct (proj1 (ws_read Q a z' f') (ex_intro _ k' (ex_intro _ i' G))) as (n' & s' & I'). pose proof (ws_stay Q _ _ _ _ _ I') as ->.
    pose proof (low_wrote _ _ Wr). destruct (ws_put Q _ _ _ _ _ _ P ltac:(lia)) as (x & l & s & I & Ea & _ & _ & Ef). pose proof (Ef (or_intror (ex_intro _ n' (ex_intro _ z' (ex_intro _ f' (ex_intro _ false I')))))) as ->. cbn [fst snd is_up]. split.
    + rewrite Ea. pose proof (proj2 (ws_framed Q _ _ _ I)) as ->. exact (plain_in _ (H_then_s e _ _ _ I) eq_refl eq_refl).
    + exact (plain_in _ (H_then_c e _ _ _ _ _ I' Lz) eq_refl eq_refl).
Qed.
Theorem viol_back : A_viol -> Viol r cc sc t.
Proof.
  unfold A_viol, Desync_on. rewrite (spots_desync _ _ _ _ (conn_plain F c)), desync_u_is. intros [[D|(l & p & n & X0)]|(x & p & n & U & [Z|(q & j & M & As & N)])].
  - apply desync22_is. left. exact (message_back D).
  - destruct (ws_there Q). exists l, p, n. exact X0.
  - destruct x. destruct (proj2 (ws_none Q) p Z).
  - destruct x. cbn [conn_side s_takes s_for s_none s_deeds] in *. apply desync22_is. right. destruct U as (k & i & a & z & g & f & G & L & Pr).
    destruct (Wh _ _ _ _ _ _ G ltac:(lia)) as [->|(_ & _ & Fa)].
    2: { exfalso. destruct M as (k1 & i1 & j1 & a1 & Ip & An & St & ->). destruct (Fa p n k1 i1 j1 L) as (Lp & Fn). specialize (Fn Pr Ip An). subst j1. destruct (proj1 (ws_stands Q p n a1 Lp (ex_intro _ k1 (ex_intro _ i1 (conj Ip An)))) St) as (y & Y & ->).
      inversion As as [|k3 i3 a3 z3 P| | | | | | | |]; subst. destruct (proj1 (ws_ask Q _ _ _) (ex_intro _ k3 P)) as (y' & Y' & Ea & _). apply N. pose proof (ask_lies _ _ Y). pose proof (ask_lies _ _ Y'). apply (h_one _ shape (qi_at y)); [exists y'|exists y]; (split; [assumption|lia]). }
    assert (T : Takes t p n) by (apply (ws_used Q); eauto 8). pose proof (take_low _ _ T) as Lp.
    exists tt, p, n. split; [exact T|]. right. destruct M as (k1 & i1 & j1 & a1 & Ip & An & St & ->). destruct (proj1 (ws_stands Q p j1 a1 Lp (ex_intro _ k1 (ex_intro _ i1 (conj Ip An)))) St) as (y & Y & ->).
    destruct (proj1 (ws_made Q p j1 Lp) (ex_intro _ k1 (ex_intro _ i1 (conj Ip An)))) as (k2 & O & Rt). exists (true, qi_at y), j. split; [exists k2, j1, y; auto|]. split; [|exact N].
    inversion As as [|k3 i3 a3 z3 P| | | | | | | |]; subst. destruct (proj1 (ws_ask Q _ _ _) (ex_intro _ k3 P)) as (y' & Y' & Ea & _). apply (TRLinks.asked1 r cc sc). exists y'. split; [exact Y'|now rewrite Ea].
Qed.
(** An end of the client where the server has stopped so far. *)
Lemma open_there : Unsettled e -> A_open.
Proof.
  intros (g & (l & s & i & f & s' & I & J & Lg) & N). destruct (proj2 (ws_read Q _ _ f) (ex_intro _ i (ex_intro _ s' J))) as (k & i' & G). exists k, i', (ri_at g), wr, f. split; [exact G|]. split; [lia|]. split; [apply (ws_wrote Q); lia|]. split; [intros X0; apply (ws_wrote Q) in X0; lia|]. split.
  - intros (k1 & i1 & f1 & P). destruct (ws_put Q _ _ _ _ _ _ P ltac:(lia)) as (x & l1 & s1 & I1 & Ea & E0 & _). specialize (E0 (le_n _) eq_refl). assert (X0 : (x, l1, s1) = (g, l, s)) by (apply (sh_give _ shape _ _ I1 I); symmetry; exact Ea). injection X0 as -> _ _. destruct E0 as [E0|(_ & Sh & _ & Wo)]; [lia|]. apply N. right. split; [exact Sh|]. right. now left.
  - intros Sh. apply (ws_shut Q) in Sh. apply N. right. split; [exact Sh|]. right. destruct (ws_cut Q _ _ _ I Sh Lg) as [(Cu & _)|(Wo & _)]; [now right|now left].
Qed.
Lemma open_back : ~ Viol r cc sc t -> A_open -> Unsettled e.
Proof.
  intros Nv (k & i & a & z & f & G & Lz & W1 & W2 & Np & Ns). destruct (proj1 (ws_read Q a z f) (ex_intro _ k (ex_intro _ i G))) as (n & s & I). apply (ws_wrote Q) in W1. assert (z = wr) as -> by (destruct (Nat.lt_ge_cases z wr) as [L|L]; [destruct W2; apply (ws_wrote Q); lia|lia]).
  destruct (sh_at no_for _ shape a Lz) as (g & l & s0 & Ig & Lg). pose proof (read_deed _ _ _ _ _ I Lz) as Gd. assert (Dv : Desync D2 -> False) by (intros D; apply Nv, desync22_is; now left).
  destruct (Nat.eq_dec (ri_at g) a) as [<-|Ne]; [|destruct Dv; left; refine (DM_inside _ _ _ _ _ _ _ _ (F_sent _ _ _ _ _ _ Ig) Gd _); lia].
  destruct (Nat.lt_trichotomy (stop g) wr) as [L|[L|L]].
  - destruct Dv. left. refine (DM_long _ _ _ _ _ _ (F_full _ _ _ _ _ _ Ig (proj1 (ws_framed Q _ _ _ Ig)) _) Gd _); lia.
  - destruct Np. destruct (ws_give Q _ _ _ Ig Lz) as (k1 & i1 & z1 & gr & fin1 & P & _ & _ & E0 & _). destruct (E0 ltac:(lia)) as (-> & ->). rewrite L in P. eauto.
  - exists g. split; [exists l, s0, n, f, s; split; [exact Ig|split; [exact I|lia]]|]. intros [X0|(Sh & _)]; [lia|]. apply Ns. now apply (ws_shut Q).
Qed.
(** FS95-D *)
Theorem states_whole : (A_viol <-> Viol r cc sc t) /\ (A_pending F c <-> Pending r cc sc t) /\ (A_safe F c <-> Safe r cc sc t).
Proof. pose proof viol_there. pose proof viol_back. pose proof open_there. pose proof open_back. unfold FactSame.A_pending, FactSame.A_safe, Pending, Safe. tauto. Qed.
End Seen.


(** ** An account that is told what is whole *)
Section BY.
Variables (W : HFXRun.rinst -> Prop) (u : conn) (cc : ccfg) (sc : scfg) (t : list rev1).
Local Abbreviation std := (QARead.std sc).
Local Abbreviation e := (TRMade1.conn t).
Local Abbreviation wr := (wrote_ e).
(** The word is asked of a response in the midst of which the server has
    closed, and of no other. *)
Definition Told (x : HFXRun.rinst) : Prop := In XsShut e /\ W x.
Definition acct_by (k : nat) (f : cfact) : Prop := match f with
  | Put (Line w ToClient) i a z g fin => w = u /\ exists x s, nth_error (gives_ e) i = Some (x, fin, s) /\ a = ri_at x /\ (stop x <= wr /\ g = Complete /\ z = stop x \/ a < wr < stop x /\ z = wr /\ (Told x /\ g = Complete \/ ~ Told x /\ g = SoFar))
  | _ => acct u cc sc t k f end.
Variable b : cconn * sconn.
Hypothesis R : RRun std cc sc t b.
Hypothesis Mt : Made_in_turn t.
Hypothesis Ut : forall p j, Takes t p j <-> Filed_as e p j.
Hypothesis Pf : forall x, In x (gives_ e) -> TRHop.Framed (fst (fst x)) /\ snd x = false.
Hypothesis Ps : forall x, In x (files_ e) -> snd x = false.
(** The word is right: of such a response it says what SD 2.2 says. *)
Hypothesis Wr : forall g l s, In (g, l, s) (gives_ e) -> In XsShut e -> ri_at g < wr < stop g -> W g /\ Is_whole by_request e g \/ ~ W g /\ Is_cut by_request e g.
Hypothesis Wd : In XsShut e \/ ~ In XsShut e.
Local Abbreviation X := (proj1 (QARead.run_std cc sc _ _) (rrun_x _ _ _ _ _ R)).
Local Abbreviation shape := (TRShape.run_shape _ _ _ _ _ (QABound.solid_std sc) (rrun_x _ _ _ _ _ R)).
Lemma told_or g l s : In (g, l, s) (gives_ e) -> ri_at g < wr < stop g -> Told g \/ ~ Told g.
Proof. intros I L. destruct Wd as [Sh|N]; [|right; intros (Sh & _); exact (N Sh)]. destruct (Wr _ _ _ I Sh L) as [(Y & _)|(N & _)]; [left; split; assumption|right; intros (_ & Y); exact (N Y)]. Qed.
Lemma by_put i g l s : nth_error (gives_ e) i = Some (g, l, s) -> ri_at g < wr -> exists gr, acct_by 0 (Put (Line u ToClient) i (ri_at g) (Nat.min (stop g) wr) gr l) /\ (stop g <= wr -> gr = Complete) /\ (wr < stop g -> Told g /\ gr = Complete \/ ~ Told g /\ gr = SoFar).
Proof.
  intros N L. destruct (Nat.le_gt_cases (stop g) wr) as [Y|Y].
  - exists Complete. rewrite Nat.min_l by exact Y. split; [split; [reflexivity|]; exists g, s; auto 6|]. split; [auto|lia].
  - rewrite Nat.min_r by lia. destruct (told_or _ _ _ (nth_error_In _ _ N) ltac:(lia)) as [T|T]; [exists Complete|exists SoFar]; (split; [split; [reflexivity|]; exists g, s; split; [exact N|]; split; [reflexivity|]; right; auto|]); (split; [lia|auto]).
Qed.
Lemma by_octet p : p < wr -> exists k, Octet t p k.
Proof. intros L. unfold Octet. destruct (nth_error (labels t) p) as [k|] eqn:N; [eauto|]. apply nth_error_None in N. rewrite (labels_len _ _ _ _ _ R) in N. lia. Qed.
Theorem by_seen : SeenW std cc sc acct_by u t.
Proof.
  constructor.
  - intros i a z. cbn. split; [intros (_ & _ & _ & _ & Y); exact Y|intros Y; exists 0; auto].
  - intros a z v H. right. exact (taken_in _ _ _ _ _ _ _ X H).
  - intros a z v H. inversion H as [| |k i a0 z0 g fin G Lz|k i a0 z0 D| | | | | |]; subst; [|destruct D]. left. destruct G as (_ & _ & _ & [(-> & _)|(w & P & ->)]); [lia|]. destruct w; exact P.
  - intros g l s I L. apply In_nth_error in I as (i & N). destruct (by_put _ _ _ _ N L) as (gr & P & G1 & _). exists 0, i, (Nat.min (stop g) wr), gr, l. split; [exact P|]. split; [split; [reflexivity|lia]|]. split; [lia|]. split; [intros Y; split; [auto|lia]|auto].
  - intros k i a z g fin (_ & x & s & N & -> & H) L. exists x, fin, s. split; [exact (nth_error_In _ _ N)|]. split; [reflexivity|]. destruct H as [(A & -> & ->)|(A & -> & B)]; [split; [auto|split; [lia|auto]]|]. split; [|split; [lia|auto]].
    intros _ ->. right. split; [reflexivity|]. destruct B as [((Sh & Y) & _)|(_ & B)]; [|discriminate B]. split; [exact Sh|]. split; [exact A|]. destruct (Wr _ _ _ (nth_error_In _ _ N) Sh A) as [(_ & V)|(N0 & _)]; [exact V|destruct (N0 Y)].
  - intros n. cbn. split; [intros (_ & _ & L); exact L|intros L; exists 0; auto].
  - cbn. split; [intros (_ & _ & L); exact L|intros L; exists 0; auto].
  - intros g l s I Sh L. pose proof (Wr _ _ _ I Sh L) as V. apply In_nth_error in I as (i & N). destruct (by_put _ _ _ _ N (proj1 L)) as (gr & P & _ & G2). rewrite Nat.min_r in P by lia. destruct (G2 (proj2 L)) as [(T & ->)|(T & ->)].
    + right. split; [destruct V as [(_ & V)|(N0 & _)]; [exact V|destruct (N0 (proj2 T))]|]. exists 0, i, l. split; [exact P|split; [reflexivity|lia]].
    + left. split; [destruct V as [(Y & _)|(_ & V)]; [destruct T; split; assumption|exact V]|]. exists 0, i, wr, SoFar, l. split; [split; [exact P|right; split; [split; [reflexivity|exact Sh]|auto]]|]. split; [split; [reflexivity|lia]|lia].
  - intros k i a n z g fin (((_ & x & s & N & -> & H) & B) & (_ & W0) & L). left. destruct H as [(A & -> & ->)|(A & -> & [(T & ->)|(T & ->)])].
    + destruct B as [B|(_ & [B|B])]; [discriminate B|discriminate B|destruct B; split; [reflexivity|exact A]].
    + destruct B as [B|(_ & [B|B])]; [discriminate B|discriminate B|destruct B; split; [reflexivity|lia]].
    + destruct B as [B|((_ & Sh) & _)]; [discriminate B|]. split; [exact Sh|]. exists x, fin, s. split; [exact (nth_error_In _ _ N)|]. split; [reflexivity|]. split; [apply A|]. destruct (Wr _ _ _ (nth_error_In _ _ N) Sh A) as [(Y & _)|(_ & V)]; [destruct T; split; assumption|exact V].
  - intros a z f. split; [intros (k & i & _ & _ & n & s & N); exists n, s; exact (nth_error_In _ _ N)|]. intros (n & s & I). apply In_nth_error in I as (i & N). exists 0, i. split; [reflexivity|]. split; [reflexivity|eauto].
  - intros p n. rewrite Ut. split.
    + intros (a & z & f & s & I & L). apply In_nth_error in I as (i & N). exists 0, i, a, z, f. split; [split; [reflexivity|]; split; [reflexivity|eauto]|]. split; [exact L|]. split; [reflexivity|eauto 6].
    + intros (k & i & a & z & f & (_ & _ & n' & s & N) & L & (_ & a' & z' & f' & s' & N')). rewrite N in N'. injection N' as -> _ _ _ _. exists a, z, f, s. split; [exact (nth_error_In _ _ N)|exact L].
  - intros p j L. destruct (by_octet _ L) as (o & O). split.
    + intros (k & i & (a & z & g & fin & (_ & x & s & N & -> & H) & Lp) & (_ & x' & l' & s' & N' & ->)). rewrite N in N'. injection N' as <- _ _. exists o. split; [exact O|]. apply (Mt p o x O (gives_in _ _ _ _ (nth_error_In _ _ N))). destruct H as [(? & _ & ->)|(? & -> & _)]; lia.
    + intros (o' & O' & Rt). destruct (TRShape.sh_at no_for _ shape p L) as (g & l & s & I & Lg). pose proof (Mt p o' g O' (gives_in _ _ _ _ I) Lg) as Rt'. unfold Right in Rt, Rt'. rewrite Rt in Rt'. injection Rt' as ->.
      apply In_nth_error in I as (i & N). destruct (by_put _ _ _ _ N ltac:(lia)) as (gr & P & _). exists 0, i. split; [exists (ri_at g), (Nat.min (stop g) wr), gr, l; split; [exact P|lia]|]. split; [reflexivity|eauto 6].
  - intros p j a L _. split; [intros (k & z & g & fin & (_ & _ & Y & _)); exact Y|]. intros Y. exists 0, a, SoFar, true. split; [reflexivity|]. split; [reflexivity|]. split; [exact Y|auto].
  - split.
    + intros p (k & O & N). assert (L : p < wr) by (rewrite <- (labels_len _ _ _ _ _ R); apply nth_error_Some; unfold Octet in O; congruence). destruct (TRShape.sh_at no_for _ shape p L) as (g & f & s & I & Lg). pose proof (Mt p k g O (gives_in _ _ _ _ I) Lg) as Rt. unfold Right in Rt. congruence.
    + intros p (k & i & (a & z & g & fin & (_ & x & s & N & _) & _) & Na). apply (Na (ri_group x)). split; [reflexivity|eauto].
  - intros g l s I. exact (Pf _ I).
  - intros n a z f s I. exact (Ps _ I).
  - intros (l & p & n & _ & (k & A & _)). exact A.
Qed.
Theorem by_states : (A_viol acct_by u <-> Viol std cc sc t) /\ (A_pending acct_by u <-> Pending std cc sc t) /\ (A_safe acct_by u <-> Safe std cc sc t).
Proof. apply (states_whole _ _ _ _ _ _ (QABound.solid_std sc) b R by_seen). intros k i a z g f (_ & -> & _) _. now left. Qed.
End BY.

(** ** What is enough to know *)
(** The method of the request, the status, and whether what was written ends
    with its first empty line.  No text is parsed. *)
Definition blank (t : list rev1) (g : HFXRun.rinst) : Prop := Is_whole by_blank (TRMade1.conn t) g.
Lemma shut_dec (l : list xev) : In XsShut l \/ ~ In XsShut l.
Proof. induction l as [|e l [I|N]]; [now right|left; now right|]. destruct e; first [left; now left|right; intros [X|X]; [discriminate X|exact (N X)]]. Qed.
Lemma blank_or t g y : nth_error (begun t) (ri_group g) = Some y -> Is_whole by_blank t g \/ Is_cut by_blank t g.
Proof.
  intros Y. cbn [by_blank Is_whole Is_cut]. destruct (bare_for (req_method (qi_req y)) (rsp_status (ri_rsp g))) eqn:B; [|right; exists y; split; [exact Y|]; rewrite B; intros [X _]; discriminate X].
  destruct (head_len (TRHop.put_of t g)) as [n|] eqn:H; [|right; exists y; split; [exact Y|]; intros [_ X]; discriminate X]. destruct (Nat.eq_dec n (len (TRHop.put_of t g))) as [->|N]; [left|right]; exists y; (split; [exact Y|]); [now rewrite B|]. intros [_ [= X]]. exact (N X).
Qed.
(** The request that such a response answers has begun: its method is there
    to be asked ([FSJoinAsk.Method_open] is what this leaves out). *)
Definition Method_there (t : list rev1) : Prop := forall g l s, In (g, l, s) (gives_ (TRMade1.conn t)) -> In XsShut (TRMade1.conn t) -> ri_at g < wrote_ (TRMade1.conn t) < stop g -> exists y, nth_error (begun (TRMade1.conn t)) (ri_group g) = Some y.
Lemma blank_right t : Method_there t -> (forall x, In x (gives_ (TRMade1.conn t)) -> TRHop.Framed (fst (fst x)) /\ snd x = false) ->
  forall g l s, In (g, l, s) (gives_ (TRMade1.conn t)) -> In XsShut (TRMade1.conn t) -> ri_at g < wrote_ (TRMade1.conn t) < stop g -> blank t g /\ Is_whole by_request (TRMade1.conn t) g \/ ~ blank t g /\ Is_cut by_request (TRMade1.conn t) g.
Proof.
  intros Ak Pf g l s I Sh L. destruct (blank_same (TRMade1.conn t) g (proj1 (Pf _ I)) L) as [Wo Cu]. destruct (Ak _ _ _ I Sh L) as (y & Y).
  destruct (blank_or (TRMade1.conn t) g y Y) as [V|V]; [left; split; [exact V|now apply Wo]|right; split; [|now apply Cu]]. intros V'. exact (judge_once _ _ (proj2 Wo V') (proj2 Cu V)).
Qed.
Theorem blank_states u cc sc t b : RRun (QARead.std sc) cc sc t b -> Method_there t -> Made_in_turn t -> (forall p j, Takes t p j <-> Filed_as (TRMade1.conn t) p j) ->
  (forall x, In x (gives_ (TRMade1.conn t)) -> TRHop.Framed (fst (fst x)) /\ snd x = false) -> (forall x, In x (files_ (TRMade1.conn t)) -> snd x = false) ->
  (A_viol (acct_by (blank t) u cc sc t) u <-> Viol (QARead.std sc) cc sc t) /\ (A_pending (acct_by (blank t) u cc sc t) u <-> Pending (QARead.std sc) cc sc t) /\ (A_safe (acct_by (blank t) u cc sc t) u <-> Safe (QARead.std sc) cc sc t).
Proof. intros R Ak Mt Ut Pf Ps. exact (by_states _ _ _ _ _ _ R Mt Ut Pf Ps (blank_right _ Ak Pf) (shut_dec _)). Qed.
(** The answer to the HEAD that [closed_head] is about. *)
Theorem closed_fixed u : A_viol (acct u cl_should origin_late (told head8s)) u /\ A_safe (acct_by (blank (told head8s)) u cl_should origin_late (told head8s)) u /\ Safe (QARead.std origin_late) cl_should origin_late (told head8s).
Proof.
  destruct (closed_head u) as (V & S & _). split; [exact V|]. split; [|exact S]. assert (Ec : TRMade1.conn (told head8s) = head8s) by (unfold told; apply TRLinkHist.enrich_conn).
  destruct (run_register _ _ _ _ (TRLinkHist.in_turn head8s) head8s_xrun ltac:(vm_compute; reflexivity)) as (R & _).
  refine (proj2 (proj2 (proj2 (blank_states u _ _ _ _ R _ (told_turn _ _ _ _ head8s_xrun) (told_used head8s) _ _))) S); change (TRMade1.conn (TRLinkHist.enrich (TRLinkHist.in_turn head8s) head8s)) with (TRMade1.conn (told head8s)); rewrite ?Ec.
  - intros g l s I _ _. change (TRMade1.conn (TRLinkHist.enrich (TRLinkHist.in_turn head8s) head8s)) with (TRMade1.conn (told head8s)) in *. rewrite Ec in *. vm_compute in I. destruct I as [[= <- _ _]|[]]. eexists. vm_compute. reflexivity.
  - apply one_framed. vm_compute. reflexivity.
  - intros x I. vm_compute in I. repeat (destruct I as [<-|I]; [reflexivity|]). destruct I.
Qed.
(** A response cut off, and a client that has it for whole. *)
Local Abbreviation g5 := TRCommitEx.g5.
Theorem short_kept u cc sc : A_viol (acct_by (blank (told trunc)) u cc sc (told trunc)) u.
Proof.
  assert (Ec : TRMade1.conn (told trunc) = trunc) by (unfold told; apply TRLinkHist.enrich_conn). destruct trunc_at as [(l & s & i & f & s' & _ & K & L) Sh].
  change (ri_at TRCommitEx.g5) with 0 in K, L.
  assert (Nb : ~ blank (told trunc) g5).
  { unfold blank. rewrite Ec. intros (y & Y & B & _). vm_compute in Y. injection Y as <-. vm_compute in B. discriminate B. }
  set (F := acct_by (blank (told trunc)) u cc sc (told trunc)).
  assert (P : F 0 (Put (Line u ToClient) 0 0 (wrote_ trunc) SoFar true)).
  { unfold F, acct_by, Told. rewrite Ec. split; [reflexivity|]. exists g5, false. split; [reflexivity|]. split; [reflexivity|]. right. split; [exact L|]. split; [reflexivity|]. right. split; [intros (_ & X); exact (Nb X)|reflexivity]. }
  assert (Wt : F 0 (Written (Line u ToClient) (wrote_ trunc))) by (unfold F, acct_by, acct; rewrite Ec; auto).
  assert (Sd : F 0 (Shuts (Line u ToClient))) by (unfold F, acct_by, acct; rewrite Ec; auto).
  apply In_nth_error in K as (k & K). assert (G : F 0 (Got (Line u ToClient) k 0 (wrote_ trunc) Complete f)) by (unfold F, acct_by, acct; rewrite Ec; split; [reflexivity|]; split; [reflexivity|]; eauto).
  unfold A_viol, TRRelay.Desync_on. rewrite (TRSpots.spots_desync _ _ _ _ (conn_plain F u)), TRUnits.desync_u_is. left. left. left.
  refine (T.DM_cut _ _ _ _ _ (CD_broken _ u 0 0 0 (wrote_ trunc) SoFar true (wrote_ trunc) (conj P (or_intror (conj Sd (or_introl eq_refl)))) Wt (proj1 L) (le_n _)) (CD_got _ u 0 _ 0 (wrote_ trunc) Complete f G (proj1 L)) _). exact (proj1 L).
Qed.
