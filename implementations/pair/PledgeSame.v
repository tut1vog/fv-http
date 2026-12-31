(** * IV1268, IV1269 (file PledgeSame): where both interfaces have an
      execution, they say the same of it

    SD 2.1 has HTTP/1.1 as [TRLinks.pledge1], on the executions of
    [TRMade1.RRun], and there a response is known to its end before its first
    octet is written.  A proxy that passes a response on while it comes has
    [ConnSide.conn_side] instead (IV-XVI).  This file is about the
    connections that both can tell of: all is over there.

    [Same_seen F c t] sets an account [F] of the connection [c] next to an
    execution [t] of [RRun].  It is about what was done, event by event: which
    requests and responses were put on the line and where, what was read, for
    which request a response was made and for which it was used.  No condition
    says that anything of it is right, and no claim, deed, clause or desync is
    named.  Those of its conditions that ask for more than the same events
    are what "over", and "expressed by both", mean:
    - [ss_over]: each response is all written, and says itself where it ends
      or the connection was closed after it.  No response is given up;
    - [ss_stay]: no response takes the connection out of HTTP;
    - [ss_loose]: no octet arrived that was not generated, or that is in no
      message put there.  [RRun] has no such octet and cannot tell of one, so
      this limits what is compared.  It has to be shown of a program; for nginx
      it is from [Lined] ([li_made]) and [Firm] ([fm_cover]), see
      [OverConn.over_seen].

    - [same_verdict] (IV1268): then there is a desync by [conn_side] exactly
      if there is one by [pledge1].  Both ways, and also where there is one;
    - [same_made], [same_none]: and the source is the same;
    - [lined_pledge] (IV1269): so for a connection that is [Lined] and
      [Firm], as those of the programs are, [pledge1] finds nothing.

    With an intermediary between such connections: [OverLink].
    No implementation is named here.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require TRCommon TRDesync TRUnits TRSpots TRRelay TRLink TRLinks TRMade1 TRHop TRShape TRBook TRBreach TROrigin HFXInst HFXRun QABound.
From DMCommon Require Import Facts CommFacts.
From DMJoint Require Import PairSD.
From IVPair Require Import PairLined ConnSide.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module M := FvHttp.TRMade1.
Module Hp := FvHttp.TRHop.
Module X := FvHttp.HFXInst.
Module E := FvHttp.HFXRun.
Local Abbreviation len := List.length.

Definition lane (l : way) : bool := match l with ToServer => true | ToClient => false end.

Section SAME.
Variables (r : FvHttp.QARead.rule) (cc : FvHttp.HFClientConn.ccfg) (sc : FvHttp.HFServerConn.scfg).
(** What the server took of the request at [a], or is bound to take. *)
Definition Taken (e : list FvHttp.HFXRun.xev) (a n : nat) (f : bool) : Prop :=
  (exists t1 t2, e = t1 ++ t2 /\ In (a, n, f) (FvHttp.TRBook.bk_got (FvHttp.TRBook.book_of t1))) \/ (f = true /\ FvHttp.TRPledge.Bound_in r cc sc e a n).

Section TWO.
Variable F : nat -> cfact -> Prop.
Variable c : conn.
Variable t : list M.rev1.
Local Abbreviation up := (Line c ToServer).
Local Abbreviation back := (Line c ToClient).
Local Abbreviation e := (M.conn t).
Record Same_seen : Prop := mkSameSeen {
  (* requests *)
  ss_ask : forall i a z, (exists k, F k (Put up i a z Complete true)) <-> exists y, nth_error (X.begun e) i = Some y /\ a = X.qi_at y /\ z = X.qi_at y + len (X.qi_text y);
  ss_take : forall a n f, Taken e a n f -> exists k i z, a < z /\ a + n <= z /\ (f = true -> z = a + n) /\ ((exists g fin, F k (Got up i a z g fin) /\ (f = true -> g = Complete)) \/ F k (Decided up i a z));
  ss_got : forall k i a z g fin, F k (Got up i a z g fin) -> exists n f, Taken e a n f /\ z <= a + n /\ (g = Complete -> f = true /\ z = a + n);
  ss_held : forall k i a z, F k (Decided up i a z) -> exists n, Taken e a n true /\ z = a + n;
  ss_number : forall k i a z g fin, F k (Got up i a z g fin) -> FvHttp.TRBook.Of_req e a i;      (* the number of a request that is read is that of the octet where the reader began *)
  (* responses *)
  ss_give : forall g l s, In (g, l, s) (Hp.gives_ e) -> exists k i, F k (Put back i (E.ri_at g) (Hp.stop g) Complete l) /\ F k (Written back (Hp.stop g));
  ss_put : forall k i a z g fin, F k (Put back i a z g fin) -> exists x s, In (x, fin, s) (Hp.gives_ e) /\ a = E.ri_at x /\ z <= Hp.stop x /\ (g = Complete -> z = Hp.stop x) /\ ~ Broke F k back i a z g fin;
  ss_file : forall n a z f s, In (n, a, z, f, s) (Hp.files_ e) -> a < z -> exists k i, F k (Got back i a z Complete f);
  ss_read : forall k i a z g fin, F k (Got back i a z g fin) -> a < z -> exists n z' s, In (n, a, z', fin, s) (Hp.files_ e) /\ z <= z' /\ (g = Complete -> z = z');
  (* whom an octet was made for, and used for *)
  ss_made : forall p j, (exists k i, In_put F c k i p /\ F k (Answer c i j) /\ exists q, Stands F c j q) <-> exists k, M.Octet t p k /\ M.Right t k j;
  ss_none : forall p, Unasked_c F c tt p <-> M.Made_none t tt p;
  ss_used : forall p n, Used_c F c tt p n <-> M.Takes t p n;
  (* all is over, and both can say it *)
  ss_over : forall g l s, In (g, l, s) (Hp.gives_ e) -> Hp.stop g <= Hp.wrote_ e /\ (Hp.Framed g \/ (~ Hp.Framed g /\ In FvHttp.HFXRun.XsShut e));
  ss_stay : (forall g l s, In (g, l, s) (Hp.gives_ e) -> s = false) /\ forall n a z f s, In (n, a, z, f, s) (Hp.files_ e) -> s = false;
  ss_loose : forall l p, ~ Loose_c F c l p }.

Hypothesis So : FvHttp.QABound.Solid r.
Variable b : FvHttp.HFClientConn.cconn * FvHttp.HFServerConn.sconn.
Hypothesis R : M.RRun r cc sc t b.
Hypothesis Q : Same_seen.
Local Abbreviation A := (conn_side F c).
Local Abbreviation B := (FvHttp.TRLinks.pledge1 r cc sc t).
Local Abbreviation DA := (Conn_deeds F c).
Local Abbreviation DB := (FvHttp.TRLinks.pledged_deeds r cc sc e).

Lemma shape_t : FvHttp.TRShape.Shape e. Proof. exact (M.shape_ _ _ _ So _ _ R). Qed.
(** ** What [pledge1] has of the messages *)
Lemma b_plain d : TRSpots.plain d -> (DB d <-> T.deeds1 e d \/ exists a n, FvHttp.TRPledge.Bound_in r cc sc e a n /\ d = T.Got true a (a + n) true).
Proof.
  intros P. unfold FvHttp.TRLinks.pledged_deeds, FvHttp.TRShape.deeds_bound. rewrite <- (M.deeds_plain t d P). unfold M.wire_deeds. tauto.
Qed.
Lemma b_got l a z v : DB (T.Got l a z v) <-> (l = true /\ exists n, z = a + n /\ Taken e a n v) \/ (l = false /\ v = true /\ exists n f s, In (n, a, z, f, s) (Hp.files_ e) /\ a < z).
Proof.
  rewrite b_plain by exact I. split.
  - intros [H|(a0 & n & H & [= -> -> -> ->])].
    + inversion H; subst; [left; split; [reflexivity|]; eexists; split; [reflexivity|]; left; eauto|right; repeat split; eauto 6].
    + left. split; [reflexivity|]. exists n. split; [reflexivity|]. right. auto.
  - intros [(-> & n & -> & [(t1 & t2 & E & H)|(-> & H)])|(-> & -> & n & f & s & H & L)]; [left; eapply T.H_take; eauto|right; eauto|left; eapply T.H_read; eauto].
Qed.
Lemma b_put_up a z x : DB (T.Put true a z x) <-> x = T.Over /\ exists i y, nth_error (X.begun e) i = Some y /\ a = X.qi_at y /\ z = X.qi_at y + len (X.qi_text y).
Proof.
  rewrite b_plain by exact I. split; [intros [H|(? & ? & _ & Ne)]; [|discriminate Ne]; inversion H; subst; eauto 6|]. intros (-> & i & y & N & -> & ->). left. eapply T.H_ask; eauto.
Qed.
Lemma b_put_back a z x : DB (T.Put false a z x) -> exists g l s, In (g, l, s) (Hp.gives_ e) /\ a = E.ri_at g /\ z = Hp.stop g /\ x <> T.Cut.
Proof.
  rewrite b_plain by exact I. intros [H|(? & ? & _ & Ne)]; [|discriminate Ne]. inversion H as [| | |g l s I0 Fr|g l s I0|g l s I0 Fr Sh| | | | | |]; subst; exists g, l, s; (split; [exact I0|]); (split; [reflexivity|]); (split; [|discriminate]); [reflexivity| |]; pose proof (proj1 (ss_over Q _ _ _ I0)); lia.
Qed.
Lemma b_whole g l s : In (g, l, s) (Hp.gives_ e) -> DB (T.Put false (E.ri_at g) (Hp.stop g) T.Over) /\ DB (T.Put false (E.ri_at g) (Hp.stop g) T.Open_).
Proof.
  intros I0. destruct (ss_over Q _ _ _ I0) as (Le & Fr). pose proof (T.H_reply_out e _ _ _ I0) as O. rewrite Nat.min_l in O by exact Le. split; (apply b_plain; [exact I|]); left; [|exact O].
  destruct Fr as [Fr|(Fr & Sh)]; [exact (T.H_reply e _ _ _ I0 Fr)|]. pose proof (T.H_reply_shut e _ _ _ I0 Fr Sh) as S. rewrite Nat.min_l in S by exact Le. exact S.
Qed.
Lemma b_then rd l a x : DB (T.Then_ rd (l, a) x) <-> l = false /\ ((rd = false /\ exists g f s, In (g, f, s) (Hp.gives_ e) /\ a = E.ri_at g /\ x = then_ f) \/ (rd = true /\ exists n z f s, In (n, a, z, f, s) (Hp.files_ e) /\ a < z /\ x = then_ f)).
Proof.
  assert (Ft : forall f, T.fate_of f false = then_ f) by (intros []; reflexivity). destruct (ss_stay Q) as (S1 & S2). rewrite b_plain by exact I. split.
  - intros [H|(? & ? & _ & Ne)]; [|discriminate Ne]. inversion H as [| | | | | |g f s I0| | | | |n a0 z f s I0 L0]; subst; (split; [reflexivity|]); [left|right]; (split; [reflexivity|]).
    + rewrite (S1 _ _ _ I0), Ft in *. eauto 6.
    + rewrite (S2 _ _ _ _ _ I0), Ft in *. eauto 8.
  - intros (-> & [(-> & g & f & s & I0 & -> & ->)|(-> & n & z & f & s & I0 & L0 & ->)]); left; rewrite <- Ft.
    + pose proof (S1 _ _ _ I0) as ->. eapply T.H_then_s; eauto.
    + pose proof (S2 _ _ _ _ _ I0) as ->. eapply T.H_then_c; eauto.
Qed.
Lemma b_asked q j : DB (T.Asked q j) <-> exists y, nth_error (X.begun e) j = Some y /\ q = (true, X.qi_at y).
Proof. exact (FvHttp.TRLinks.asked1 r cc sc e q j). Qed.
Lemma b_all d : DB d -> TRSpots.plain d.
Proof. intros [H|(a & n & _ & ->)]; [exact (M.wire_plain _ _ H)|exact I]. Qed.
Lemma a_all d : DA d -> TRSpots.plain d. Proof. intros H; destruct H; exact I. Qed.
Lemma give_some g l s : In (g, l, s) (Hp.gives_ e) -> E.ri_at g < Hp.stop g.
Proof. intros I0. exact (FvHttp.TRShape.sh_some M.no_for M.no_none _ shape_t _ (Hp.gives_in _ _ _ _ I0)). Qed.
Lemma of_req_at i y : nth_error (X.begun e) i = Some y -> FvHttp.TRBook.Of_req e (X.qi_at y) i.
Proof. intros N. exists y. split; [exact N|]. pose proof (FvHttp.TRShape.h_ask _ shape_t _ _ N). lia. Qed.
Lemma req_one p i j : FvHttp.TRBook.Of_req e p i -> FvHttp.TRBook.Of_req e p j -> i = j.
Proof. exact (FvHttp.TRShape.h_one _ shape_t p i j). Qed.

(** ** What was put, and what was taken

    The two do not tell of the same places: an account of a history also has
    how far things were on the way.  But what the one has, the other has too
    or has more of; and the end of what is over is the same. *)
Lemma put_ab l a z x : DA (T.Put l a z x) -> x <> T.Cut /\ exists z2 x2, DB (T.Put (lane l) a z2 x2) /\ z <= z2 /\ (x = T.Over -> x2 = T.Over /\ z = z2).
Proof.
  intros H. inversion H as [k i a0 z0 P| | | |k i a0 z0 g fin n P W L1 L2|k i a0 z0 fin P W L1|k i a0 z0 g fin n P W L1 L2| | |]; subst.
  - split; [discriminate|]. destruct (proj1 (ss_ask Q i a z) (ex_intro _ k P)) as (y & N & -> & ->). eexists _, _. split; [apply b_put_up; eauto 7|auto].
  - split; [discriminate|]. destruct (ss_put Q _ _ _ _ _ _ P) as (g0 & s & I0 & -> & Le & _). eexists _, _. split; [exact (proj1 (b_whole _ _ _ I0))|]. split; [lia|discriminate].
  - split; [discriminate|]. destruct (ss_put Q _ _ _ _ _ _ P) as (g0 & s & I0 & -> & Le & E & _). rewrite (E eq_refl). eexists _, _. split; [exact (proj1 (b_whole _ _ _ I0))|auto].
  - exfalso. destruct (ss_put Q _ _ _ _ _ _ (proj1 P)) as (g0 & s & _ & _ & _ & _ & N). exact (N P).
Qed.
Lemma put_ba l a z x : DB (T.Put (lane l) a z x) -> x <> T.Cut /\ exists z2 x2, DA (T.Put l a z2 x2) /\ z <= z2 /\ (x = T.Over -> x2 = T.Over /\ z = z2).
Proof.
  destruct l; intros H.
  - apply b_put_up in H as (-> & i & y & N & -> & ->). split; [discriminate|]. destruct (proj2 (ss_ask Q i _ _) (ex_intro _ y (conj N (conj eq_refl eq_refl)))) as (k & P). eexists _, _. split; [exact (CD_ask _ _ _ _ _ _ P)|auto].
  - apply b_put_back in H as (g & l & s & I0 & -> & -> & Ne). split; [exact Ne|]. destruct (ss_give Q _ _ _ I0) as (k & i & P & W). eexists _, _. split; [exact (CD_whole _ _ _ _ _ _ _ P W (give_some _ _ _ I0))|auto].
Qed.
Lemma got_ab l a z v : DA (T.Got l a z v) -> exists z2 v2, DB (T.Got (lane l) a z2 v2) /\ z <= z2 /\ (v = true -> v2 = true /\ z = z2).
Proof.
  intros H. inversion H as [| |k i a0 z0 g fin G L0|k i a0 z0 G| | | |k i a0 z0 g fin G L0| |]; subst.
  - destruct (ss_got Q _ _ _ _ _ _ G) as (n & f & Tk & Le & E). exists (a + n), f. split; [apply b_got; left; eauto|]. split; [exact Le|]. intros Eg. apply E. destruct g; try discriminate Eg. reflexivity.
  - destruct (ss_held Q _ _ _ _ G) as (n & Tk & ->). exists (a + n), true. split; [apply b_got; left; eauto|auto].
  - destruct (ss_read Q _ _ _ _ _ _ G L0) as (n & z' & s & I0 & Le & E). exists z', true. split; [apply b_got; right; repeat split; exists n, fin, s; split; [exact I0|lia]|]. split; [exact Le|]. intros Eg. split; [reflexivity|]. apply E. destruct g; try discriminate Eg. reflexivity.
Qed.
Lemma got_ba l a z v : DB (T.Got (lane l) a z v) -> exists z2 v2, DA (T.Got l a z2 v2) /\ z <= z2 /\ (v = true -> v2 = true /\ z = z2).
Proof.
  intros H. apply b_got in H as [(El & n & -> & Tk)|(El & -> & n & f & s & I0 & L0)]; destruct l; try discriminate El.
  - destruct (ss_take Q _ _ _ Tk) as (k & i & z & Lz & Le & E & [(g & fin & G & Eg)|G]).
    + exists z, (all_of g). split; [exact (CD_took _ _ _ _ _ _ _ _ G Lz)|]. split; [exact Le|]. intros Ev. rewrite (Eg Ev). split; [reflexivity|symmetry; exact (E Ev)].
    + exists z, true. split; [exact (CD_bound _ _ _ _ _ _ G)|]. split; [exact Le|]. intros Ev. split; [reflexivity|symmetry; exact (E Ev)].
  - destruct (ss_file Q _ _ _ _ _ I0 L0) as (k & i & G). exists z, true. split; [exact (CD_got _ _ _ _ _ _ _ _ G L0)|auto].
Qed.
Lemma then_ab rd l a x : DA (T.Then_ rd (l, a) x) -> DB (T.Then_ rd (lane l, a) x).
Proof.
  intros H. apply b_then. inversion H as [| | | | | | | |k i a0 z0 g fin n P W L1 L2|k i a0 z0 g fin G L0]; subst; (split; [reflexivity|]); [left|right]; (split; [reflexivity|]).
  - destruct (ss_put Q _ _ _ _ _ _ P) as (g0 & s & I0 & -> & _). eauto 6.
  - destruct (ss_read Q _ _ _ _ _ _ G L0) as (n & z' & s & I0 & Le & _). exists n, z', fin, s. repeat split; auto. lia.
Qed.
Lemma then_ba rd l a x : DB (T.Then_ rd (lane l, a) x) -> DA (T.Then_ rd (l, a) x).
Proof.
  intros H. apply b_then in H as (El & [(-> & g & f & s & I0 & -> & ->)|(-> & n & z & f & s & I0 & L0 & ->)]); destruct l; try discriminate El.
  - destruct (ss_give Q _ _ _ I0) as (k & i & P & W). pose proof (give_some _ _ _ I0). eapply CD_then; eauto.
  - destruct (ss_file Q _ _ _ _ _ I0 L0) as (k & i & G). eapply CD_then_read; eauto.
Qed.
Lemma message_to {L L'} (E : T.deed L -> Prop) (E' : T.deed L' -> Prop) (h : L -> L') :
  (forall l a z x, E (T.Put l a z x) -> x <> T.Cut /\ exists z2 x2, E' (T.Put (h l) a z2 x2) /\ z <= z2 /\ (x = T.Over -> x2 = T.Over /\ z = z2)) ->
  (forall l a z v, E (T.Got l a z v) -> exists z2 v2, E' (T.Got (h l) a z2 v2) /\ z <= z2 /\ (v = true -> v2 = true /\ z = z2)) -> T.D_message E -> T.D_message E'.
Proof.
  intros Pu Go D. destruct D as [l a z x a' z' v P G K|l a z x a' z' v P G K1 K2|l a z x z' P G K|l a z z' v P G K|l a z z' P G K]; destruct (Pu _ _ _ _ P) as (Nc & z2 & x2 & P2 & L2 & O2); destruct (Go _ _ _ _ G) as (z3 & v3 & G3 & L3 & O3).
  - refine (T.DM_inside _ _ _ _ _ _ _ _ P2 G3 _). lia.
  - refine (T.DM_across _ _ _ _ _ _ _ _ P2 G3 _ _); lia.
  - destruct (O3 eq_refl) as (-> & <-). refine (T.DM_short _ _ _ _ _ _ P2 G3 _). lia.
  - destruct (O2 eq_refl) as (-> & <-). refine (T.DM_long _ _ _ _ _ _ P2 G3 _). lia.
  - now destruct Nc.
Qed.
Lemma message_same : T.D_message DA <-> T.D_message DB.
Proof.
  split.
  - exact (message_to DA DB lane put_ab got_ab).
  - apply (message_to DB DA (fun l : bool => if l then ToServer else ToClient)); intros l; [intros a z x P; apply put_ba|intros a z v P; apply got_ba]; destruct l; assumption.
Qed.
Lemma state_same : T.D_state DA <-> T.D_state DB.
Proof.
  split; intros ((l & a) & x & y & H1 & H2 & Ne).
  - exists (lane l, a), x, y. auto using then_ab.
  - exists (if l then ToServer else ToClient, a), x, y. split; [|split; [|exact Ne]]; apply then_ba; destruct l; assumption.
Qed.

(** ** The source and the use *)
(** For the request number [j] made: by [pledge1] the request is named by
    where its sender put it, and here by where its reader began. *)
Lemma asked_a q j : DA (T.Asked q j) -> exists y, nth_error (X.begun e) j = Some y /\ q = (ToServer, X.qi_at y).
Proof. intros H. destruct (asked_put _ _ _ _ H) as (k & a & z & -> & P). destruct (proj1 (ss_ask Q j a z) (ex_intro _ k P)) as (y & N & -> & _). eauto. Qed.
Lemma a_asked y j : nth_error (X.begun e) j = Some y -> DA (T.Asked (ToServer, X.qi_at y) j).
Proof. intros N. destruct (proj2 (ss_ask Q j _ _) (ex_intro _ y (conj N (conj eq_refl eq_refl)))) as (k & P). exact (CD_asked _ _ _ _ _ _ P). Qed.
Theorem same_made p q j : Made_c F c tt p q -> DA (T.Asked q j) -> exists q', M.Made_for t tt p q' /\ DB (T.Asked q' j).
Proof.
  intros (k & i & j0 & a & I0 & An & St & ->) As. destruct (asked_a _ _ As) as (y & N & [= ->]). assert (j0 = j) as ->.
  { pose proof St as (k1 & z1 & g1 & f1 & G). exact (req_one _ _ _ (ss_number Q _ _ _ _ _ _ G) (of_req_at _ _ N)). }
  destruct (proj1 (ss_made Q p j) (ex_intro _ k (ex_intro _ i (conj I0 (conj An (ex_intro _ _ St)))))) as (m & O & Rt). exists (true, X.qi_at y). split; [exists m, j, y; auto|]. apply b_asked. eauto.
Qed.
Theorem made_same p q j : M.Made_for t tt p q -> DB (T.Asked q j) -> (exists q', Made_c F c tt p q' /\ DA (T.Asked q' j)) \/ T.D_message DA.
Proof.
  intros (k & j0 & y & O & Rt & N & ->) As. apply b_asked in As as (y' & N' & E). injection E as E. pose proof (of_req_at _ _ N) as O1. rewrite E in O1. rewrite (req_one _ _ _ O1 (of_req_at _ _ N')) in *. rewrite N in N'. injection N' as <-. clear E O1.
  destruct (proj2 (ss_made Q p j) (ex_intro _ k (conj O Rt))) as (k1 & i & I0 & An & a & St). destruct (Nat.eq_dec a (X.qi_at y)) as [->|Ne]; [left; exists (ToServer, X.qi_at y); split; [exists k1, i, j, (X.qi_at y); auto|exact (a_asked _ _ N)]|right].
  pose proof St as (k2 & z & g & fin & G). destruct (ss_number Q _ _ _ _ _ _ G) as (y1 & N1 & L1). rewrite N in N1. injection N1 as <-. destruct (proj2 (ss_ask Q j _ _) (ex_intro _ y (conj N (conj eq_refl eq_refl)))) as (k3 & P).
  destruct (ss_got Q _ _ _ _ _ _ G) as (n & f & Tk & _). destruct (ss_take Q _ _ _ Tk) as (k4 & i4 & z4 & Lz & _ & _ & [(g4 & f4 & G4 & _)|G4]).
  - refine (T.DM_inside _ _ _ _ _ _ _ _ (CD_ask _ _ _ _ _ _ P) (CD_took _ _ _ _ _ _ _ _ G4 Lz) _). lia.
  - refine (T.DM_inside _ _ _ _ _ _ _ _ (CD_ask _ _ _ _ _ _ P) (CD_bound _ _ _ _ _ _ G4) _). lia.
Qed.
Theorem same_none p : Unasked_c F c tt p <-> M.Made_none t tt p.
Proof. exact (ss_none Q p). Qed.

(** ** The verdict *)
Lemma verdict_a : TRRelay.Desync_on A <-> (T.D_message DA \/ T.D_state DA) \/ TRSpots.Strays DA (Used_c F c) (Made_c F c) (Unasked_c F c).
Proof.
  unfold TRRelay.Desync_on. rewrite (TRSpots.spots_desync _ _ _ _ a_all), TRUnits.desync_u_is, (TRSpots.wire_only _ a_all). split; [|tauto].
  intros [[D|(l & p & n & _ & D)]|D]; auto. destruct (ss_loose Q _ _ D).
Qed.
Lemma verdict_b : TRRelay.Desync_on B <-> (T.D_message DB \/ T.D_state DB) \/ TRSpots.Strays DB (fun _ => M.Takes t) (M.Made_for t) (M.Made_none t).
Proof.
  unfold TRRelay.Desync_on. rewrite (TRSpots.spots_desync _ _ _ _ b_all), TRUnits.desync_u_is, (TRSpots.wire_only _ b_all). split; [|tauto].
  intros [[D|(l & p & n & D & _)]|D]; auto. destruct D.
Qed.
(** IV1268 *)
Theorem same_verdict : TRRelay.Desync_on (conn_side F c) <-> TRRelay.Desync_on (FvHttp.TRLinks.pledge1 r cc sc t).
Proof.
  rewrite verdict_a, verdict_b, message_same, state_same. split; (intros [D|(x & p & n & U & D)]; [now left|]); destruct x.
  - right. exists tt, p, n. split; [exact (proj1 (ss_used Q p n) U)|]. destruct D as [D|(q & j & Md & As & Ne)]; [left; exact (proj1 (ss_none Q p) D)|right]. destruct (same_made _ _ _ Md As) as (q' & Md' & As'). eauto.
  - cbn in U. destruct D as [D|(q & j & Md & As & Ne)]; [right; exists tt, p, n; split; [exact (proj2 (ss_used Q p n) U)|left; exact (proj2 (ss_none Q p) D)]|].
    destruct (made_same _ _ _ Md As) as [(q' & Md' & As')|D]; [right; exists tt, p, n; split; [exact (proj2 (ss_used Q p n) U)|right; eauto]|left; left; now apply message_same].
Qed.
(** IV1269 *)
Theorem lined_pledge : Lined F -> Firm F c -> ~ TRRelay.Desync_on (FvHttp.TRLinks.pledge1 r cc sc t).
Proof. intros L W D. exact (conn_right _ _ L W (proj2 same_verdict D)). Qed.
End TWO.
End SAME.
