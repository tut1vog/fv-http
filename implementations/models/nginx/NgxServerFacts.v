(** * DELTA-D3-B (file NgxServerFacts): what the life of the server says

    For each execution of [NgxServer.shist], with any keepalive_timeout of at
    least a second, any limits, and anybody at the other end.

    Octets and ends:
    - [line_fits]: read <= arrived from the other side; arrived there <= written;
      an end that has arrived there is one that happened.

    Time:
    - [idle_since]: while the keepalive timer is set, nobody has begun a request
      since the moment when it was set, and no other step has set it again;
    - [keep_closes]: if it is the keepalive timer that closes the connection,
      then by the clock of the worker, and so by that of the system, at least
      [keep_ms] have passed since that moment.  [keep_65], [keep_75]: with the
      two values;
    - [timer_due]: the same for each timer, with its own bound.

    Limits:
    - [count_cap]: no more requests than keepalive_requests; [count_last]: the
      response to the last one does not say that the connection is kept;
    - [old_one_more]: behind keepalive_time at most one more request begins;
    - [throws_end]: nothing that is thrown away is read later than lingering_time
      after that reading began.

    Workers:
    - [quit_none]: if its worker winds up, or is no more, a connection on which
      a request was begun gets no other;
    - [dead_still]: and no octet is read or written by one that is no more.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Response.
From DMCommon Require Import MsgText Facts Compose Service Hist.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk NgxServe NgxFile NgxFileRun NgxFileRole NgxTimes NgxCaps NgxServer.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Section FACTS.
Context {Tm : times}.
Variables (ca : caps) (ph : nat) (cd : code) (date : bytes -> Z) (page : nat -> bytes) (etag : stat -> bytes).
Hypothesis One : 0 < cp_req ca.
Local Abbreviation Sstep := (sstep ca ph cd date page etag).
Local Abbreviation Shist := (shist ca ph cd date page etag).
Local Abbreviation Good_ := (Good ca ph cd date page etag).
Local Abbreviation Fine_ := (Fine ca ph cd date page etag).
Local Abbreviation Works := (works ca ph cd date page etag).
Local Abbreviation Moved := (moved ca ph cd date page etag).
Implicit Types (h : nat -> server).

Lemma goods h M n : Shist h M -> n <= M -> Good_ (h n). Proof. exact (good_all ca ph cd date page etag One h M n). Qed.
Lemma steps h M n : Shist h M -> n < M -> Sstep (h n) (h (S n)). Proof. intros H L. exact (hi_step _ _ _ _ H n L). Qed.

(** ** The lines *)
Theorem line_fits h M n c : Shist h M -> n <= M -> let a := w_ln (h n) c in
  (exists z, octz (a_in a) = s_got (side_of a) ++ z) /\ (read_to (side_of a) <= Z.of_nat (len (a_in a)))%Z /\ a_out a <= wrote a /\
  (a_told a = Some Fin -> no_more (side_of a) = true /\ a_out a = wrote a) /\ (a_told a = Some Rst -> s_shut (side_of a) = true /\ took a < len (a_in a)) /\ (a_told a = Some Cut -> a_cut a = true).
Proof.
  intros H L a. destruct (go_ln _ _ _ _ _ _ _ (goods _ _ _ H L) c) as [F1 [F2 F2'] F3 F4 F5 F6 F7 F8 F9 F10 F11 F12]. fold a in F2, F2', F3, F4, F5. split; [exact F2|]. split; [exact F2'|]. split; [exact F3|].
  split; [intros E; rewrite E in F4; exact F4|]. split; [intros E; rewrite E in F4; exact (F5 F4)|intros E; rewrite E in F4; exact F4].
Qed.

(** ** The timers *)
Lemma due_entry s c W wr e : Good_ s -> a_acc (w_ln s c) = Some W -> ent_of (w_ln s c) wr = Some e -> has (w_ph s W) (w_ln s c) wr = Some (e_kind e) /\ Sound (w_clk s W) e.
Proof. intros G A E. pose proof (fn_ent _ _ _ _ _ _ _ _ _ (go_ln _ _ _ _ _ _ _ G c) wr) as R. unfold clk_of, ph_of in R. rewrite A, E in R. exact R. Qed.
Theorem timer_due s c W wr e : Good_ s -> a_acc (w_ln s c) = Some W -> ent_of (w_ln s c) wr = Some e -> First_due s W e ->
  e_set e + lo (e_kind e) <= w_clk s W + lazy_ms /\ (again_set (e_kind e) = false -> e_set e + lo (e_kind e) <= w_clk s W) /\ w_clk s W <= w_now s.
Proof.
  intros G A E (D & _). destruct (due_entry _ _ _ _ _ G A E) as (_ & _ & B & _ & O). split; [lia|]. split; [intros Q; rewrite <- (O Q); exact D|apply (go_clk _ _ _ _ _ _ _ G)].
Qed.
Lemma entry_read s c e : Good_ s -> a_rd (w_ln s c) = Some e -> side_read (side_of (w_ln s c)) = Some (e_kind e).
Proof.
  intros G E. pose proof (fn_ent _ _ _ _ _ _ _ _ _ (go_ln _ _ _ _ _ _ _ G c) false) as R. unfold Right, has, kind_in in R. cbn [ent_of] in R. rewrite E in R. destruct R as (R & _). destruct (a_acc _); [|discriminate R]. destruct (alive _); [exact R|discriminate R].
Qed.
(** Once the keepalive timer is set, it is not set again. *)
Lemma keep_once s s' c e : Good_ s -> Sstep s s' -> a_rd (w_ln s' c) = Some e -> e_kind e = KKeep ->
  a_rd (w_ln s c) = Some e \/ exists W, a_acc (w_ln s c) = Some W /\ e_set e = w_clk s W /\ side_read (side_of (w_ln s c)) <> Some KKeep.
Proof.
  intros G S E K. pose proof (go_ln _ _ _ _ _ _ _ G c) as F. destruct (step_line _ _ _ _ _ _ _ _ c S) as [Q|O|W A Wk _ _|W e1 e2 _ A Q R1 _ _|W _ _ Q|W wr y x _ _ Ag Q Kx _].
  - rewrite Q in E. auto.
  - destruct (outer_or _ _ O) as (_ & _ & _ & Q & _). rewrite Q in E. auto.
  - inversion Wk as [x e1 e2 w St La Ob Cl Li R1 R2 Ea]. rewrite <- Ea in E. cbn [worked a_rd] in E. subst e1. remember (Some e) as e' eqn:Ee. remember (kind_in _ (side_read (f_st x))) as w' eqn:Ew. destruct R1 as [|y Y|k d N _ _]; [discriminate Ee|injection Ee as <-; auto|]. injection Ee as <-. cbn [e_kind e_set] in *. subst k. right. exists W. split; [exact A|]. split; [reflexivity|].
    intros Sr. pose proof (fn_ent _ _ _ _ _ _ _ _ _ F false) as R. unfold Right, has, kind_in, ph_of in R. cbn [ent_of] in R. rewrite A, Sr in R. unfold kind_in in Ew. destruct (alive (w_ph s W)); [|discriminate Ew].
    destruct (a_rd (w_ln s c)) as [y|]; [|discriminate R]. destruct R as ([= R] & _). exact (N y eq_refl (eq_sym R)).
  - destruct (fn_new _ _ _ _ _ _ _ _ _ F A) as (R & _). unfold side_of in R1. rewrite Q in E. cbn [taken a_rd] in E. rewrite R, E in R1. destruct (reset_sound _ _ _ _ R1 ltac:(discriminate)) as ([= R2] & _). congruence.
  - rewrite Q in E. discriminate E.
  - rewrite Q in E. destruct wr; cbn [timers a_rd] in E; [auto|]. injection E as <-. rewrite <- Kx, K in Ag. discriminate Ag.
Qed.
(** While it waits, nobody begins a request, and the timer stays as it is. *)
Theorem idle_since h M n c e : Shist h M -> n <= M -> a_rd (w_ln (h n) c) = Some e -> e_kind e = KKeep ->
  exists m W, m < n /\ a_acc (w_ln (h m) c) = Some W /\ e_set e = w_clk (h m) W /\ side_read (side_of (w_ln (h m) c)) <> Some KKeep /\
    forall j, m < j -> j <= n -> a_rd (w_ln (h j) c) = Some e /\ side_read (side_of (w_ln (h j) c)) = Some KKeep.
Proof.
  intros H. induction n as [|n IH]; intros L E K; [rewrite (st_ln _ (hi_start _ _ _ _ H)) in E; discriminate E|]. pose proof (steps _ _ _ H L) as S. pose proof (goods _ _ n H ltac:(lia)) as G. pose proof (entry_read _ _ _ (goods _ _ _ H L) E) as Er. rewrite K in Er.
  destruct (keep_once _ _ _ _ G S E K) as [E0|(W & A & Se & N)].
  - destruct (IH ltac:(lia) E0 K) as (m & W & Lm & A & Se & N & St). exists m, W. repeat split; auto; try (destruct (Nat.eq_dec j (Datatypes.S n)) as [->|Nj]; [assumption|apply St; lia]).
  - exists n, W. repeat split; auto; replace j with (Datatypes.S n) by lia; assumption.
Qed.
Lemma acc_on h M n m c W : Shist h M -> n <= m -> m <= M -> a_acc (w_ln (h n) c) = Some W -> a_acc (w_ln (h m) c) = Some W.
Proof. intros H L. induction L as [|m L IH]; intros Lm A; [exact A|]. exact (acc_stays _ _ _ _ _ _ _ _ _ _ (steps _ _ _ H Lm) (IH ltac:(lia) A)). Qed.
(** What closes it, if it is a timer. *)
Lemma timer_closes h M n c k : Shist h M -> n < M -> a_why (w_ln (h n) c) = None -> a_why (w_ln (h (S n)) c) = Some (ReTimer k) ->
  exists W (wr : bool) e, a_acc (w_ln (h n) c) = Some W /\ ent_of (w_ln (h n) c) wr = Some e /\ e_kind e = k /\ First_due (h n) W e.
Proof.
  intros H L N E. destruct (step_line _ _ _ _ _ _ _ _ c (steps _ _ _ H L)) as [Q|O|W A Wk _ _|W e1 e2 _ A Q _ _ _|W _ _ Q|W wr y x _ _ Ag Q Kx _].
  - congruence.
  - destruct (outer_or _ _ O) as (_ & _ & _ & _ & _ & _ & _ & _ & Q). congruence.
  - inversion Wk as [x e1 e2 w St La Ob Cl Li R1 R2 Ea]. rewrite <- Ea in E. cbn [worked a_why] in E. subst w. inversion Cl as [Q Q1|Q Q' Q2 Q1|wr e Q Q' Ee Fd Q1|Q Q' Q2 Q1|Q Q' Q1]; [congruence|]. exists W, wr, e. auto.
  - rewrite Q in E. cbn in E. congruence.
  - rewrite Q in E. cbn in E. congruence.
  - rewrite Q in E. destruct wr; cbn in E; congruence.
Qed.
Theorem keep_closes h M n c : Shist h M -> n < M -> a_why (w_ln (h n) c) = None -> a_why (w_ln (h (S n)) c) = Some (ReTimer KKeep) ->
  exists m W, m < n /\ a_acc (w_ln (h m) c) = Some W /\ a_acc (w_ln (h n) c) = Some W /\ side_read (side_of (w_ln (h m) c)) <> Some KKeep /\ (forall j, m < j -> j <= n -> side_read (side_of (w_ln (h j) c)) = Some KKeep) /\
    w_clk (h m) W + keep_ms <= w_clk (h n) W /\ w_clk (h n) W <= w_now (h n).
Proof.
  intros H L N E. destruct (timer_closes _ _ _ _ _ H L N E) as (W & wr & e & A & Ee & K & Fd). pose proof (goods _ _ n H ltac:(lia)) as G. destruct wr.
  - exfalso. destruct (due_entry _ _ _ _ _ G A Ee) as (Hk & _). unfold has, kind_in in Hk. rewrite A, K in Hk. destruct (alive _); [|discriminate Hk]. unfold side_write in Hk. destruct (s_shut _); [discriminate Hk|]. destruct (s_out _); discriminate Hk.
  - destruct (idle_since _ _ n c e H ltac:(lia) Ee K) as (m & V & Lm & Am & Se & Ns & St). assert (V = W) as -> by (pose proof (acc_on _ _ m n c V H ltac:(lia) ltac:(lia) Am); congruence).
    destruct (timer_due _ _ _ false _ G A Ee Fd) as (_ & B & C). rewrite K in B. specialize (B eq_refl). exists m, W. rewrite <- Se. split; [exact Lm|]. do 3 (split; [assumption|]). split; [intros j J1 J2; apply St; assumption|]. split; [exact B|exact C].
Qed.

(** ** Counts *)
Theorem count_cap h M n c : Shist h M -> n <= M -> reqs (side_of (w_ln (h n) c)) <= cp_req ca.
Proof. intros H L. destruct (fn_dn _ _ _ _ _ _ _ _ _ (go_ln _ _ _ _ _ _ _ (goods _ _ _ H L) c)) as (K & _). unfold reqs. destruct (s_cur _); lia. Qed.
Theorem count_last h M n c : Shist h M -> n <= M -> reqs (side_of (w_ln (h n) c)) = cp_req ca -> exists o, s_cur (side_of (w_ln (h n) c)) = Some o /\ (o_sent o = true -> o_keep o = false).
Proof.
  intros H L E. destruct (fn_dn _ _ _ _ _ _ _ _ _ (go_ln _ _ _ _ _ _ _ (goods _ _ _ H L) c)) as (K & F). unfold reqs in E. destruct (s_cur _) as [o|]; [|lia]. exists o. split; [reflexivity|]. intros So. destruct (o_keep o) eqn:Q; [|reflexivity]. destruct (F o eq_refl) as (_ & F2 & F3). pose proof (F3 (F2 So Q)). lia.
Qed.

(** ** Ages *)
(** What may still begin. *)
Definition more_to (a : line) : nat := match s_cur (side_of a) with Some o => if o_keep o && a_ok a then 1 else 0 | None => 1 end.
Lemma old_step k p First a a' b : Fine_ k p a -> Works k p First a a' -> a_born a = Some b -> b + cp_ms ca < k -> reqs (side_of a') + more_to a' <= reqs (side_of a) + more_to a.
Proof.
  intros F Wk B A. destruct (fn_dn _ _ _ _ _ _ _ _ _ F) as (_ & Fo). assert (Y : young ca k a = false) by (unfold young; rewrite B; apply andb_false_iff; right; apply Nat.leb_gt; exact A).
  destruct Wk as [x e1 e2 w St La Ob Cl Li R1 R2]. unfold more_to, side_of in *. cbn [worked a_or a_ok]. unfold ok_then, ok_after, side_of. rewrite Y.
  destruct (role_deed _ _ _ _ _ _ St) as [->|De].
  - destruct (s_cur (f_st (a_or a))) as [o|] eqn:Eo; [|lia]. destruct (Fo o eq_refl) as (Kp & _). destruct (o_hand o); [lia|]. rewrite Kp by reflexivity. cbn. lia.
  - destruct De as [E E' Q|o E E' Ha Kp _ Q|o o' E E' Ha Kp Q|o E Se Kp E' _ Q]; unfold reqs; rewrite Q, E, E'.
    + lia.
    + rewrite Kp. cbn. lia.
    + destruct (o_hand o') eqn:H'; [|rewrite andb_false_r; lia]. destruct (o_hand o) eqn:Ho; [|rewrite andb_false_r; lia]. destruct Kp as [->|[->|(Kp & _)]]; [lia|cbn [andb]; lia|discriminate Kp].
    + destruct (Fo o E) as (_ & F2 & _). rewrite Kp, (F2 Se Kp). cbn. lia.
Qed.
Lemma born_stays s s' c W b : Good_ s -> Sstep s s' -> a_acc (w_ln s c) = Some W -> a_born (w_ln s c) = Some b -> a_born (w_ln s' c) = Some b.
Proof.
  intros G S A B. destruct (step_line _ _ _ _ _ _ _ _ c S) as [->|O|V _ Wk _ _|V e1 e2 _ N _ _ _ _|V _ _ ->|V wr e x _ _ _ -> _ _]; try exact B; [destruct (outer_or _ _ O) as (_ & _ & _ & _ & _ & -> & _); exact B|destruct Wk; exact B|congruence|destruct wr; exact B].
Qed.
Theorem old_one_more h M n m c W b : Shist h M -> n <= m -> m <= M -> a_acc (w_ln (h n) c) = Some W -> a_born (w_ln (h n) c) = Some b -> b + cp_ms ca < w_clk (h n) W ->
  reqs (side_of (w_ln (h m) c)) <= reqs (side_of (w_ln (h n) c)) + 1.
Proof.
  intros H L Lm A B O. enough (Q : a_acc (w_ln (h m) c) = Some W /\ a_born (w_ln (h m) c) = Some b /\ b + cp_ms ca < w_clk (h m) W /\ reqs (side_of (w_ln (h m) c)) + more_to (w_ln (h m) c) <= reqs (side_of (w_ln (h n) c)) + more_to (w_ln (h n) c)).
  { destruct Q as (_ & _ & _ & Q). assert (more_to (w_ln (h n) c) <= 1) by (unfold more_to; destruct (s_cur _) as [o|]; [destruct (_ && _)|]; lia). lia. }
  induction L as [|m L IH]; [auto 6|]. destruct (IH ltac:(lia)) as (A1 & B1 & O1 & C1). pose proof (steps _ _ _ H Lm) as S. pose proof (goods _ _ m H ltac:(lia)) as G.
  split; [exact (acc_stays _ _ _ _ _ _ _ _ _ _ S A1)|]. split; [exact (born_stays _ _ _ _ _ G S A1 B1)|]. split; [exact (Nat.lt_le_trans _ _ _ O1 (clk_grows _ _ _ _ _ _ _ _ W G S))|]. refine (Nat.le_trans _ _ _ _ C1).
  destruct (step_line _ _ _ _ _ _ _ _ c S) as [->|X|V A2 Wk _ _|V e1 e2 _ N _ _ _ _|V _ _ ->|V wr e x _ _ _ -> _ _]; try (unfold more_to, side_of; cbn; lia).
  - destruct (outer_or _ _ X) as (E1 & _ & _ & _ & _ & _ & _ & E2 & _). unfold more_to, side_of. rewrite E1, E2. lia.
  - assert (V = W) as -> by congruence. refine (old_step _ _ _ _ _ _ _ Wk B1 O1). pose proof (go_ln _ _ _ _ _ _ _ G c) as F. unfold clk_of, ph_of in F. rewrite A1 in F. exact F.
  - congruence.
  - unfold more_to, side_of. destruct wr; cbn; lia.
Qed.

(** ** What is thrown away *)
Theorem throws_since h M n c x : Shist h M -> n <= M -> a_last (w_ln (h n) c) = Some x -> exists m W, m < n /\ a_acc (w_ln (h m) c) = Some W /\ x = sec ph (w_clk (h m) W) + c_drain ca /\
  throws (side_of (w_ln (h m) c)) <> throws (side_of (w_ln (h n) c)) /\ forall j, m < j -> j <= n -> a_last (w_ln (h j) c) = Some x /\ throws (side_of (w_ln (h j) c)) = throws (side_of (w_ln (h n) c)).
Proof.
  intros H. induction n as [|n IH]; intros L E; [rewrite (st_ln _ (hi_start _ _ _ _ H)) in E; discriminate E|]. pose proof (steps _ _ _ H L) as S.
  assert (Old : a_last (w_ln (h (Datatypes.S n)) c) = a_last (w_ln (h n) c) -> throws (side_of (w_ln (h (Datatypes.S n)) c)) = throws (side_of (w_ln (h n) c)) ->
    exists m W, m < Datatypes.S n /\ a_acc (w_ln (h m) c) = Some W /\ x = sec ph (w_clk (h m) W) + c_drain ca /\ throws (side_of (w_ln (h m) c)) <> throws (side_of (w_ln (h (Datatypes.S n)) c)) /\
      forall j, m < j -> j <= Datatypes.S n -> a_last (w_ln (h j) c) = Some x /\ throws (side_of (w_ln (h j) c)) = throws (side_of (w_ln (h (Datatypes.S n)) c))).
  { intros E1 E2. rewrite E1 in E. destruct (IH ltac:(lia) E) as (m & W & Lm & A & X & N & St). exists m, W. rewrite E2. split; [lia|]. do 3 (split; [assumption|]). intros j J1 J2. destruct (Nat.eq_dec j (Datatypes.S n)) as [->|Nj]; [split; congruence|apply St; lia]. }
  destruct (step_line _ _ _ _ _ _ _ _ c S) as [Q|X|W A Wk _ _|V e1 e2 _ N Q _ _ _|V _ _ Q|V wr e z _ _ _ Q _ _]; try (apply Old; rewrite Q; try destruct wr; reflexivity).
  - destruct (outer_or _ _ X) as (E1 & _ & _ & _ & _ & _ & E2 & _). apply Old; [exact E2|unfold side_of; now rewrite E1].
  - inversion Wk as [y e1 e2 w St La Ob Cl Li R1 R2 Ea]. rewrite ?Ea. assert (T' : side_of (w_ln (h (Datatypes.S n)) c) = f_st y) by (rewrite <- Ea; reflexivity). pose proof E as E'. rewrite <- Ea in E'. cbn [worked a_last] in E'. unfold last_then, last_after in E'.
    destruct (throws (f_st y)) as [b|] eqn:Eb; [|discriminate E'].
    assert (New : throws (side_of (w_ln (h n) c)) <> Some b -> Some (sec ph (w_clk (h n) W) + c_drain ca) = Some x -> exists m W0, m < Datatypes.S n /\ a_acc (w_ln (h m) c) = Some W0 /\ x = sec ph (w_clk (h m) W0) + c_drain ca /\ throws (side_of (w_ln (h m) c)) <> throws (side_of (w_ln (h (Datatypes.S n)) c)) /\
      forall j, m < j -> j <= Datatypes.S n -> a_last (w_ln (h j) c) = Some x /\ throws (side_of (w_ln (h j) c)) = throws (side_of (w_ln (h (Datatypes.S n)) c))).
    { intros N [= <-]. exists n, W. split; [lia|]. split; [exact A|]. split; [reflexivity|]. split; [rewrite T', Eb; exact N|]. intros j J1 J2. replace j with (Datatypes.S n) by lia. auto. }
    destruct (throws (side_of (w_ln (h n) c))) as [b'|] eqn:Ea'; [|apply New; [discriminate|exact E']]. destruct (Bool.eqb b b') eqn:Q; [|apply New; [intros [= ->]; rewrite eqb_reflx in Q; discriminate Q|exact E']].
    apply eqb_prop in Q as <-. apply Old; [rewrite E; symmetry; exact E'|rewrite T'; exact Eb].
Qed.
(** From the moment when it began, and whatever has come since. *)
Theorem throws_end h M n c x : Shist h M -> n < M -> a_last (w_ln (h n) c) = Some x -> read_to (side_of (w_ln (h (S n)) c)) <> read_to (side_of (w_ln (h n) c)) ->
  exists m W, m < n /\ a_acc (w_ln (h m) c) = Some W /\ a_acc (w_ln (h n) c) = Some W /\ throws (side_of (w_ln (h m) c)) <> throws (side_of (w_ln (h n) c)) /\ w_clk (h n) W < w_clk (h m) W + c_drain ca * 1000.
Proof.
  intros H L E N. destruct (throws_since _ _ _ _ _ H (Nat.lt_le_incl _ _ L) E) as (m & W & Lm & A & X & Nt & _). pose proof (acc_on _ _ m n c W H ltac:(lia) ltac:(lia) A) as An. exists m, W. do 4 (split; [assumption|]).
  destruct (step_line _ _ _ _ _ _ _ _ c (steps _ _ _ H L)) as [Q|O|V A2 Wk _ _|V e1 e2 _ A2 Q _ _ _|V _ _ Q|V wr e z _ _ _ Q _ _]; try (rewrite Q in N; try destruct wr; destruct (N eq_refl)).
  - destruct (outer_or _ _ O) as (E1 & _). unfold side_of in N. rewrite E1 in N. destruct (N eq_refl).
  - assert (V = W) as -> by congruence. inversion Wk as [y e1 e2 w St La Ob Cl Li R1 R2 Ea]. rewrite <- Ea in N. pose proof (li_read _ _ _ _ _ _ Li x E N) as Q. rewrite X in Q. pose proof (sec_up ph (w_clk (h n) W)). pose proof (sec_down ph (w_clk (h m) W)). lia.
Qed.

(** ** A worker that winds up, or is no more *)
Definition Stops (s : server) (W : nat) : Prop := w_ph s W = Quit \/ w_ph s W = Dead.
Lemma stops_step s s' W : Sstep s s' -> Stops s W -> Stops s' W.
Proof. intros S [P|P]; destruct S; unfold Stops; cbn; auto; unfold at_; destruct (Nat.eqb_spec W W0) as [->|]; auto; try congruence; match goal with Q : alive _ = true |- _ => rewrite P in Q; discriminate Q end. Qed.
Lemma quit_step k p First a a' : p = Quit \/ p = Dead -> Fine_ k p a -> Works k p First a a' -> 0 < reqs (side_of a) -> reqs (side_of a') = reqs (side_of a).
Proof.
  intros P F Wk N. destruct Wk as [x e1 e2 w St La Ob Cl Li R1 R2]. change (side_of (worked ca ph k a x e1 e2 w)) with (f_st x). destruct (role_deed _ _ _ _ _ _ St) as [->|De]; [reflexivity|]. fold (side_of a) in De.
  destruct De as [E E' Q|o E E' Ha Kp Sh Q|o o' E E' Ha Kp Q|o E Ha Kp E' Sh Q]; try (unfold reqs; rewrite Q, E, E'; reflexivity).
  - exfalso. destruct P as [->| ->]; cbn in Ob; [|pose proof (hu_shut _ _ Ob); congruence]. destruct (fn_rest _ _ _ _ _ _ _ _ _ F E) as (Ct & Nn). pose proof (shut_stuck _ _ _ _ _ _ St) as So. fold (side_of a) in So.
    destruct (wi_idle _ _ Ob) as [B|B]; [|congruence|congruence]. unfold side_read. rewrite So, Ct, E. cbn. unfold reqs in N. rewrite E in N. destruct (s_next _); [reflexivity|]. exfalso. apply Nn; [lia|reflexivity].
  - exfalso. destruct P as [->| ->]; cbn in Ob; [apply (wi_keep _ _ Ob); [congruence|exact E']|pose proof (hu_shut _ _ Ob); congruence].
Qed.
Theorem quit_none h M n m c W : Shist h M -> n <= m -> m <= M -> Stops (h n) W -> a_acc (w_ln (h n) c) = Some W -> 0 < reqs (side_of (w_ln (h n) c)) -> reqs (side_of (w_ln (h m) c)) = reqs (side_of (w_ln (h n) c)).
Proof.
  intros H L Lm P A N. enough (Q : Stops (h m) W /\ reqs (side_of (w_ln (h m) c)) = reqs (side_of (w_ln (h n) c))) by apply Q. induction L as [|m L IH]; [auto|]. destruct (IH ltac:(lia)) as (P1 & R1). pose proof (steps _ _ _ H Lm) as S. split; [exact (stops_step _ _ _ S P1)|].
  pose proof (acc_on _ _ n m c W H L ltac:(lia) A) as A1. pose proof (go_ln _ _ _ _ _ _ _ (goods _ _ m H ltac:(lia)) c) as F.
  destruct (step_line _ _ _ _ _ _ _ _ c S) as [->|O|V A2 Wk _ _|V e1 e2 _ A2 _ _ _ _|V _ _ ->|V wr e z _ _ _ -> _ _]; try exact R1; [unfold side_of in *; now rewrite (proj1 (outer_or _ _ O))| |congruence|destruct wr; exact R1].
  assert (V = W) as -> by congruence. unfold clk_of, ph_of in F. rewrite A1 in F. rewrite (quit_step _ _ _ _ _ P1 F Wk) by lia. exact R1.
Qed.
Theorem dead_still h M n c W : Shist h M -> n < M -> w_ph (h n) W = Dead -> a_acc (w_ln (h n) c) = Some W ->
  s_wire (side_of (w_ln (h (S n)) c)) = s_wire (side_of (w_ln (h n) c)) /\ read_to (side_of (w_ln (h (S n)) c)) = read_to (side_of (w_ln (h n) c)) /\ s_resp (side_of (w_ln (h (S n)) c)) = s_resp (side_of (w_ln (h n) c)).
Proof.
  intros H L P A. destruct (step_line _ _ _ _ _ _ _ _ c (steps _ _ _ H L)) as [->|O|V A2 Wk _ _|V e1 e2 _ A2 _ _ _ _|V _ _ ->|V wr e z _ _ _ -> _ _]; auto; [unfold side_of; rewrite (proj1 (outer_or _ _ O)); auto| |congruence|destruct wr; auto].
  assert (V = W) as -> by congruence. destruct Wk as [x e1 e2 w St La Ob Cl Li R1 R2]. rewrite P in Ob. destruct Ob as [_ B1 B2 B3 _]. auto.
Qed.
End FACTS.

(** ** The two values of keepalive_timeout *)
Section KEEP.
Variables (ca : caps) (ph : nat) (cd : code) (date : bytes -> Z) (page : nat -> bytes) (etag : stat -> bytes) (h : nat -> server) (M n c : nat).
Hypothesis One : 0 < cp_req ca.
Hypotheses (L : n < M) (N : a_why (w_ln (h n) c) = None) (E : a_why (w_ln (h (S n)) c) = Some (ReTimer KKeep)).
(** With no directive. *)
Corollary keep_75 : shist (Tm := keep75) ca ph cd date page etag h M -> exists m W, m < n /\ a_acc (w_ln (h m) c) = Some W /\ (forall j, m < j -> j <= n -> side_read (side_of (w_ln (h j) c)) = Some KKeep) /\ w_clk (h m) W + 75 * 1000 <= w_now (h n).
Proof. intros H. destruct (keep_closes (Tm := keep75) _ _ _ _ _ _ One _ _ _ _ H L N E) as (m & W & A & B & _ & _ & C & D & F). exists m, W. do 3 (split; [assumption|]). exact (Nat.le_trans _ _ _ D F). Qed.
(** With the configuration that comes with nginx. *)
Corollary keep_65 : shist (Tm := keep65) ca ph cd date page etag h M -> exists m W, m < n /\ a_acc (w_ln (h m) c) = Some W /\ (forall j, m < j -> j <= n -> side_read (side_of (w_ln (h j) c)) = Some KKeep) /\ w_clk (h m) W + 65 * 1000 <= w_now (h n).
Proof. intros H. destruct (keep_closes (Tm := keep65) _ _ _ _ _ _ One _ _ _ _ H L N E) as (m & W & A & B & _ & _ & C & D & F). exists m, W. do 3 (split; [assumption|]). exact (Nat.le_trans _ _ _ D F). Qed.
End KEEP.
