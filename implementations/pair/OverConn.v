(** * IV1272 (file OverConn): a connection on which all is over is one that
      [TRLinks.pledge1] can tell of

    - [All_over F c xs]: what the account [F] has of the connection [c] are the
      messages of the exchanges [xs], each read to its end;
    - [over_seen]: then [F] and the execution that [OneConn] makes of [xs] have
      seen the same ([PledgeSame.Same_seen]);
    - [over_expressed] (IV1272): so such an execution of [TRMade1.RRun] is
      there, both interfaces give the same verdict of it, and by neither is
      there a desync;
    - [Closed_out F c]: each request was read whole, or its reader has decided
      where it ends and may still have octets of it to read; each request has a
      last response; and each response was read whole.  It is about the
      exchanges: the connection need not be closed, and nothing is said of
      whom a response is for;
    - [closed_over]: from that, and from knowing which exchanges were put there,
      [All_over].

    No implementation is named here.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require TRDesync TRRelay TRLinks TRHop TRBook TRPledge TRMade1 HFXInst HFXRun QARead QABound HFServerConn HFClientConn HFServerRead HFAssoc HFXOctets.
From DMCommon Require Import Facts CommFacts.
From DMJoint Require Import PairSD.
From IVDelta Require Import DeltaSerial.
From IVPair Require Import PairLined ConnSide PledgeSame OneConn.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation B1 := FvHttp.TRBook.book_of.

Section OVER.
Variable F : nat -> cfact -> Prop.
Variable c : conn.
Variable xs : list xch.
Local Abbreviation up := (Line c ToServer).
Local Abbreviation back := (Line c ToClient).
(** All that was put on the connection is these exchanges, and all of it was
    taken. *)
Record All_over : Prop := mkAllOver {
  ao_ask : forall i a z, (exists k, F k (Put up i a z Complete true)) <-> exists y, nth_error (asks xs) i = Some y /\ a = X.qi_at y /\ z = X.qi_at y + len (X.qi_text y);
  ao_heard : forall i y, nth_error (asks xs) i = Some y -> exists k, F k (Got up i (X.qi_at y) (X.qi_at y + len (X.qi_text y)) Complete true) \/ F k (Decided up i (X.qi_at y) (X.qi_at y + len (X.qi_text y)));
  ao_put : forall k i a z g fin, F k (Put back i a z g fin) -> i < len (says_ xs);
  ao_read : forall i g, nth_error (says_ xs) i = Some g -> exists k, F k (Got back i (E.ri_at g) (Hp.stop g) Complete (fin_of g));
  ao_for : forall i g, nth_error (says_ xs) i = Some g -> exists k, F k (Answer c i (E.ri_group g)) }.
Hypothesis L : Lined F.
Hypothesis W : Firm F c.
Hypothesis O : All_over.
Variables (r : FvHttp.QARead.rule) (cc : FvHttp.HFClientConn.ccfg) (sc : FvHttp.HFServerConn.scfg) (t : list M.rev1).
Hypothesis Sh : Shown xs t.
Local Abbreviation e := (M.conn t).
Local Abbreviation ql := (map x_qu xs).

Lemma begun_is : X.begun e = asks xs. Proof. exact (td_begun _ _ (sh_told _ _ Sh)). Qed.
Lemma gives_in_ g l s : In (g, l, s) (Hp.gives_ e) <-> In g (says_ xs) /\ l = fin_of g /\ s = false.
Proof. rewrite (td_gives _ _ (sh_told _ _ Sh)), in_map_iff. unfold given. split; [intros (h & [= -> <- <-] & I); auto|intros (I & -> & ->); eauto]. Qed.
Lemma files_in_ n a z f s : In (n, a, z, f, s) (Hp.files_ e) <-> exists g, In g (says_ xs) /\ n = E.ri_group g /\ a = E.ri_at g /\ z = Hp.stop g /\ f = fin_of g /\ s = false.
Proof. rewrite (td_files _ _ (sh_told _ _ Sh)), in_map_iff. unfold filed. split; [intros (h & [= <- <- <- <- <-] & I); eauto 8|intros (g & I & -> & -> & -> & -> & ->); eauto]. Qed.
(** The server took each request whole, and holds no end before. *)
Lemma taken_is a n f : Taken r cc sc e a n f <-> f = true /\ exists i y, nth_error (asks xs) i = Some y /\ a = X.qi_at y /\ n = len (X.qi_text y).
Proof.
  destruct (td_book _ _ (sh_told _ _ Sh)) as (Al & En). split.
  - intros [(t1 & t2 & E & I)|(-> & t1 & t2 & E & P)].
    + rewrite E in Al. destruct (along_at _ _ _ _ Al) as (m & Lm & [_ Go _]). change (fold_left _ _ _) with (B1 t1) in Go. rewrite Go in I. apply in_map_iff in I as (y & [= <- <- <-] & I). split; [reflexivity|].
      apply In_nth_error in I as (i & I). exists i, y. split; [|auto]. unfold asks. rewrite <- (firstn_skipn m ql), qins_app. rewrite nth_error_app1; [exact I|]. apply nth_error_Some. congruence.
    + rewrite E in Al. destruct (along_at _ _ _ _ Al) as (m & _ & [_ _ A]). destruct P as [(A' & _) _ _]. change (fold_left _ _ _) with (B1 t1) in A. congruence.
  - intros (-> & i & y & N & -> & ->). left. exists e, []. rewrite app_nil_r. split; [reflexivity|]. rewrite (rs_got _ _ _ En), firstn_all2 by (rewrite length_map; apply le_n). exact (in_map whole_at _ _ (nth_error_In _ _ N)).
Qed.
Lemma req_put i y : nth_error (asks xs) i = Some y -> exists k, F k (Put up i (X.qi_at y) (X.qi_at y + len (X.qi_text y)) Complete true).
Proof. intros N. apply (ao_ask O). eauto. Qed.
Lemma put_req k i a z : F k (Put up i a z Complete true) -> exists y, nth_error (asks xs) i = Some y /\ a = X.qi_at y /\ z = X.qi_at y + len (X.qi_text y).
Proof. intros P. apply (ao_ask O). eauto. Qed.
Lemma item_put i g : nth_error (says_ xs) i = Some g -> exists k, F k (Got back i (E.ri_at g) (Hp.stop g) Complete (fin_of g)) /\ F k (Put back i (E.ri_at g) (Hp.stop g) Complete (fin_of g)) /\ F k (Written back (Hp.stop g)).
Proof.
  intros N. destruct (ao_read O _ _ N) as (k & G). exists k. split; [exact G|]. destruct (li_got F L _ _ _ _ _ _ _ G) as [(Q & _)|(z' & g' & P & _ & Wr & Q)]; [discriminate Q|]. destruct (Q eq_refl) as (-> & <-). auto.
Qed.
Lemma put_item k i a z g fin : F k (Put back i a z g fin) -> exists x, nth_error (says_ xs) i = Some x /\ a = E.ri_at x /\ fin = fin_of x /\ z <= Hp.stop x /\ (g = Complete -> z = Hp.stop x) /\ ~ Broke F k back i a z g fin.
Proof.
  intros P. pose proof (ao_put O _ _ _ _ _ _ P) as Li. destruct (nth_error (says_ xs) i) as [x|] eqn:N; [|apply nth_error_None in N; lia]. exists x. destruct (item_put _ _ N) as (k1 & _ & P1 & Wr). split; [reflexivity|].
  destruct (li_start F L _ _ _ _ _ _ _ _ _ _ _ _ P P1) as (-> & ->). pose proof (proj1 (li_full F L _ _ _ _ _ _ _ _ _ _ _ P1 P)) as Le. repeat split; [exact Le|intros ->; pose proof (proj1 (li_full F L _ _ _ _ _ _ _ _ _ _ _ P P1)); lia|].
  intros Br. exact (li_broke F L _ _ _ _ _ _ _ _ _ _ _ Br P1 Wr).
Qed.
Lemma got_item k i a z g fin : F k (Got back i a z g fin) -> exists x, nth_error (says_ xs) i = Some x /\ a = E.ri_at x /\ fin = fin_of x /\ z <= Hp.stop x /\ (g = Complete -> z = Hp.stop x).
Proof.
  intros G. destruct (li_got F L _ _ _ _ _ _ _ G) as [(Q & _)|(z' & g' & P & Le & _ & Q)]; [discriminate Q|]. destruct (put_item _ _ _ _ _ _ P) as (x & N & -> & -> & Lx & Ex & _). exists x. repeat split; auto; [lia|]. intros Eg. destruct (Q Eg) as (-> & ->). auto.
Qed.
Lemma answer_item k i j x : nth_error (says_ xs) i = Some x -> F k (Answer c i j) -> j = E.ri_group x.
Proof. intros N A. destruct (ao_for O _ _ N) as (k1 & A1). exact (li_answer F L _ _ _ _ _ _ A A1). Qed.
Lemma whose_item p j : whose_ xs p = Some j <-> exists i g, nth_error (says_ xs) i = Some g /\ E.ri_group g = j /\ E.ri_at g <= p < Hp.stop g.
Proof.
  unfold whose_. split.
  - intros N. destruct (lab_at _ _ 0 _ _ N) as (g & I & E & R). apply In_nth_error in I as (i & I). exists i, g. auto.
  - intros (i & g & N & <- & R). exact (at_lab _ 0 0 g p (nth_error_In _ _ N) R).
Qed.
Theorem over_seen : (forall g, In g (says_ xs) -> Hp.Framed g) -> Same_seen r cc sc F c t.
Proof.
  intros Fr. constructor.
  - intros i a z. rewrite begun_is. apply (ao_ask O).
  - intros a n f H. apply taken_is in H as (-> & i & y & N & -> & ->). destruct (ao_heard O _ _ N) as (k & H). destruct (req_put _ _ N) as (k1 & P). pose proof (li_some F L _ _ _ _ _ _ _ P) as Lz. exists k, i, (X.qi_at y + len (X.qi_text y)).
    split; [exact Lz|]. split; [lia|]. split; [auto|]. destruct H as [H|H]; [left; eauto|right; exact H].
  - intros k i a z g fin G. destruct (fm_read F c W _ _ _ _ _ _ G) as (z' & P & Le & _ & Q). destruct (put_req _ _ _ _ P) as (y & N & -> & ->). exists (len (X.qi_text y)), true. split; [apply taken_is; eauto 6|]. split; [exact Le|auto].
  - intros k i a z D. destruct (fm_bound F c W _ _ _ _ D) as (k' & P). destruct (put_req _ _ _ _ P) as (y & N & -> & ->). exists (len (X.qi_text y)). split; [apply taken_is; eauto 6|reflexivity].
  - intros k i a z g fin G. destruct (fm_read F c W _ _ _ _ _ _ G) as (z' & P & _). pose proof (li_some F L _ _ _ _ _ _ _ P) as Lz. destruct (put_req _ _ _ _ P) as (y & N & -> & ->). exists y. rewrite begun_is. split; [exact N|lia].
  - intros g l s I. apply gives_in_ in I as (I & -> & ->). apply In_nth_error in I as (i & N). destruct (item_put _ _ N) as (k & _ & P & Wr). eauto.
  - intros k i a z g fin P. destruct (put_item _ _ _ _ _ _ P) as (x & N & -> & -> & Le & Q & Nb). exists x, false. split; [apply gives_in_; repeat split; exact (nth_error_In _ _ N)|auto].
  - intros n a z f s I Lz. apply files_in_ in I as (g & I & -> & -> & -> & -> & ->). apply In_nth_error in I as (i & N). destruct (item_put _ _ N) as (k & G & _). eauto.
  - intros k i a z g fin G Lz. destruct (got_item _ _ _ _ _ _ G) as (x & N & -> & -> & Le & Q). exists (E.ri_group x), (Hp.stop x), false. split; [apply files_in_; exists x; repeat split; exact (nth_error_In _ _ N)|auto].
  - intros p j. rewrite (sh_made _ _ Sh), whose_item. split.
    + intros (k & i & (a & z & g & fin & P & R) & A & _). destruct (put_item _ _ _ _ _ _ P) as (x & N & -> & -> & Le & _). exists i, x. split; [exact N|]. split; [symmetry; exact (answer_item _ _ _ _ N A)|lia].
    + intros (i & g & N & <- & R). destruct (item_put _ _ N) as (k & _ & P & _). destruct (li_gave F L _ _ _ _ _ _ _ P) as (j & A). rewrite (answer_item _ _ _ _ N A) in A. exists k, i. split; [exists (E.ri_at g), (Hp.stop g), Complete, (fin_of g); auto|]. split; [exact A|exact (fm_stands F c W _ _ _ A)].
  - intros p. split; [intros H; destruct (unasked_no F c L _ H)|intros H; destruct (sh_none _ _ Sh _ _ H)].
  - intros p n. rewrite (sh_used _ _ Sh), whose_item. split.
    + intros (k & i & a & z & g & fin & G & R & Pr). destruct (got_item _ _ _ _ _ _ G) as (x & N & -> & -> & Le & _). exists i, x. split; [exact N|]. split; [symmetry; exact (answer_item _ _ _ _ N (li_paired F L _ _ _ _ Pr))|lia].
    + intros (i & g & N & <- & R). destruct (item_put _ _ N) as (k & G & _). destruct (li_took F L _ _ _ _ _ _ _ G) as (j & Pr). rewrite (answer_item _ _ _ _ N (li_paired F L _ _ _ _ Pr)) in Pr. exists k, i. do 4 eexists. split; [exact G|auto].
  - intros g l s I. apply gives_in_ in I as (I & _). split; [|left; exact (Fr _ I)]. rewrite (sh_wrote _ _ Sh). exact (gins_far _ _ _ _ I).
  - split; [intros g l s I; apply gives_in_ in I; tauto|intros n a z f s I; apply files_in_ in I as (g & _ & _ & _ & _ & _ & Q); exact Q].
  - intros l p (k & A & [N|N]); [exact (N (li_made F L _ _ _ A))|]. destruct (fm_cover F c W _ _ _ (li_made F L _ _ _ A)) as (i & a & z & g & fin & P & R). exact (N _ _ _ _ _ P R).
Qed.
End OVER.

(** ** Both interfaces have it, and they say the same *)
Section EXPRESSED.
Variables (cc : FvHttp.HFClientConn.ccfg) (sc : FvHttp.HFServerConn.scfg).
Hypotheses (Pc : FvHttp.HFClientConn.c_persist cc = true) (Pd : FvHttp.HFServerConn.k_persist sc = true) (Lv : FvHttp.HFServerConn.k_lv sc = FvHttp.HFContext.Must).
Local Abbreviation std := (FvHttp.QARead.std sc).
(** IV1272 *)
Theorem over_expressed F c xs : Lined F -> Firm F c -> All_over F c xs -> Talk (FvHttp.HFServerConn.k_proxy sc) xs ->
  exists t b, M.RRun std cc sc t b /\ Same_seen std cc sc F c t /\ (TRRelay.Desync_on (conn_side F c) <-> TRRelay.Desync_on (FvHttp.TRLinks.pledge1 std cc sc t)) /\ ~ TRRelay.Desync_on (FvHttp.TRLinks.pledge1 std cc sc t).
Proof.
  intros L W O T. destruct (talk_spoken cc sc Pc Pd Lv xs T) as (t & b & R & Sh). exists t, b. split; [exact R|].
  assert (Q : Same_seen std cc sc F c t) by (exact (over_seen F c xs L W O _ _ _ _ Sh (talk_framed _ _ T))). split; [exact Q|].
  split; [exact (same_verdict _ _ _ F c t (FvHttp.QABound.solid_std sc) b R Q)|exact (lined_pledge _ _ _ F c t (FvHttp.QABound.solid_std sc) b R Q L W)].
Qed.
End EXPRESSED.

(** ** A connection on which nothing is left *)
(** Each request was read whole, or its end is held; each response was read
    whole; and each request has had its last response. *)
Record Closed_out (F : nat -> cfact -> Prop) (c : conn) : Prop := {
  co_asked : forall k i a z, F k (Put (Line c ToServer) i a z Complete true) -> exists k', F k' (Got (Line c ToServer) i a z Complete true) \/ F k' (Decided (Line c ToServer) i a z);
  co_got : forall k i a z g fin, F k (Put (Line c ToClient) i a z g fin) -> exists k' z', F k' (Got (Line c ToClient) i a z' Complete fin);
  co_answered : forall k j a z, F k (Put (Line c ToServer) j a z Complete true) -> exists k' i a' z' g', F k' (Put (Line c ToClient) i a' z' g' true) /\ F k' (Answer c i j) }.
(** So it is over, once it is known which exchanges were put there. *)
Theorem closed_over F c xs : Lined F -> Closed_out F c ->
  (forall i a z, (exists k, F k (Put (Line c ToServer) i a z Complete true)) <-> exists y, nth_error (asks xs) i = Some y /\ a = X.qi_at y /\ z = X.qi_at y + len (X.qi_text y)) ->
  (forall k i a z g fin, F k (Put (Line c ToClient) i a z g fin) -> i < len (says_ xs)) ->
  (forall i g, nth_error (says_ xs) i = Some g -> exists k, F k (Put (Line c ToClient) i (E.ri_at g) (Hp.stop g) Complete (fin_of g)) /\ F k (Answer c i (E.ri_group g))) -> All_over F c xs.
Proof.
  intros L [C1 C2 _] A B D. constructor; [exact A| |exact B| |].
  - intros i y N. destruct (proj2 (A i _ _) (ex_intro _ y (conj N (conj eq_refl eq_refl)))) as (k & P). exact (C1 _ _ _ _ P).
  - intros i g N. destruct (D _ _ N) as (k & P & _). destruct (C2 _ _ _ _ _ _ P) as (k' & z' & G). exists k'. destruct (li_got F L _ _ _ _ _ _ _ G) as [(Q & _)|(z1 & g1 & P1 & _ & _ & Q)]; [discriminate Q|]. destruct (Q eq_refl) as (-> & <-).
    pose proof (proj1 (li_full F L _ _ _ _ _ _ _ _ _ _ _ P P1)). pose proof (proj1 (li_full F L _ _ _ _ _ _ _ _ _ _ _ P1 P)). replace (Hp.stop g) with z' by lia. exact G.
  - intros i g N. destruct (D _ _ N) as (k & _ & An). eauto.
Qed.
(** It is enough to look at the last moment. *)
Lemma closed_by F c M n m : Lined F -> Firm F c ->
  (forall k i a z, F k (Put (Line c ToServer) i a z Complete true) -> i < n) -> (forall i, i < n -> exists a z fin, F M (Got (Line c ToServer) i a z Complete fin)) ->
  (forall k i a z g fin, F k (Put (Line c ToClient) i a z g fin) -> i < m) -> (forall i, i < m -> exists a z fin, F M (Got (Line c ToClient) i a z Complete fin)) ->
  (forall j, j < n -> exists i a z g, F M (Put (Line c ToClient) i a z g true) /\ F M (Answer c i j)) -> Closed_out F c.
Proof.
  intros L W A B C D N. constructor.
  - intros k i a z P. destruct (B i (A _ _ _ _ P)) as (a' & z' & fin & G). destruct (fm_read F c W _ _ _ _ _ _ G) as (z1 & P1 & _ & -> & Q). rewrite <- (Q eq_refl) in P1. destruct (ask_one F c L _ _ _ _ _ _ _ P P1) as (-> & ->). eauto.
  - intros k i a z g fin P. destruct (D i (C _ _ _ _ _ _ P)) as (a' & z' & fin' & G). destruct (li_got F L _ _ _ _ _ _ _ G) as [(Q & _)|(z1 & g1 & P1 & _)]; [discriminate Q|]. destruct (li_start F L _ _ _ _ _ _ _ _ _ _ _ _ P P1) as (-> & ->). eauto.
  - intros k j a z P. destruct (N j (A _ _ _ _ P)) as (i & a' & z' & g & H). eauto 7.
Qed.
