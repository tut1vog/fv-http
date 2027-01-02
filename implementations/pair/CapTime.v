(** * DELTA-O93 (file CapTime): what the limits say of executions

    Counts:
    - [count_dn], [count_up]: no connection carries more requests, and none to
      the origin more attempts, than allowed;
    - [full_dn], [full_up]: the response to the last one allowed does not say that
      the connection is kept; and a connection to the origin that has had its last
      attempt is never one that waits to be used.

    Ages.  They are looked at only when a head is there, or an attempt is over:
    - [old_dn]: behind its time, a client connection still begins at most one
      more request ([old_told]: none, if its request was found to be the last);
    - [old_up]: the same toward the origin ([old_held]: none, if it is in use);
    - [idle_due]: in the cache it has its own timer, so it is closed there, or
      taken, not much later than its time and 60 s.
    So neither is a bound on how long a connection is open.

    Reading what is thrown away:
    - [throw_since]: the time stands from the moment when that reading began,
      whatever has come since;
    - [throw_reads]: nothing is read 30 s after that moment;
    - [throw_due]: no timer of it is set for later than 31.3 s after it;
    - [throw_clock]: and while one is set that has passed, the worker does not
      read its clock: what it does next for it is to close.

    A worker that winds up, or is no more:
    - [quit_dn]: a client connection on which a request was begun gets no other;
    - [quit_up]: no connection to the origin gets another attempt.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes HFServerRead.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxChunk.
From DMNgxProxy Require NgxProxy NgxProxyChunk.
From IVPair Require Import PoolView PoolLoans PoolWorld PoolRefuse RefuseWorld PoolChunk ChunkWorld OuterClient OuterWorld TryRule TryBook TcpLine TcpWorld LifeWorld LifeTime LifeEnd CapWorld.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation len := List.length.
Set Default Goal Selector "!".

Section WORLD.
Context {Tm : times}.
Variables (ca : caps) (ph : nat) (rd : nat -> reading) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (One : 0 < cp_req ca) (Two : 0 < cu_req ca).
Local Abbreviation Tstep := (tstep rd cd1 cd2 hostv).
Local Abbreviation Cstep := (cstep ca ph rd cd1 cd2 hostv).
Local Abbreviation Chist := (chist ca ph rd cd1 cd2 hostv).
Local Abbreviation Fact := (Fact ca ph).
Local Abbreviation At c i := (back (t_w (r_t c)) i).
Local Abbreviation Asks c d := (asks (t_w (r_t c)) d).

(** *** Of one step *)
Lemma clk_or t t' : Tstep t t' -> t_l t' = t_l t \/ t_clk t' = t_clk t. Proof. intros S. destruct S; cbn; auto. Qed.
Lemma dead_alive t t' d W : Tidy t -> Tstep t t' -> t_own t d = Some W -> alive (t_ph t W) = false -> alive (t_ph t' W) = true -> False.
Proof.
  intros T S O A B. assert (N : t_ph t W <> Off) by (intros Q; exact (td_off _ T W Q (Slot (Up d) Front false) O)). destruct S as [| |V P|V i F t' P| V P|V P Nq|V F t' P Nq| | |]; try unfold t' in *; cbn [t_ph] in B; try congruence;
    (destruct (wid_dec W V) as [->|Ne]; [rewrite ?set_w_at in B|rewrite set_w_off in B by exact Ne; congruence]); try congruence; try (rewrite P in A; discriminate A); discriminate B.
Qed.
Lemma idle_once t t' q x e : Tstep t t' -> t_ent t q = Some x -> e_kind x = KIdle -> t_ent t' q = Some e -> e_kind e = KIdle -> e = x.
Proof.
  intros S X K E K'. assert (En : Ents t t' -> e = x).
  { intros En. specialize (En q). rewrite X, E in En. inversion En as [|y Y|k d N _ _]; subst; [congruence|]. cbn in K'. subst k. destruct (N x eq_refl K). }
  destruct S as [| | | | | | | | |p y d Ey Ag _ _]; cbn [t_ent] in E; auto; try congruence. destruct (slot_eqb q p) eqn:B; [|unfold set_e in E; rewrite B in E; congruence]. apply slot_is in B as ->. assert (y = x) as -> by congruence. rewrite K in Ag. discriminate Ag.
Qed.
Lemma facts h M n : Chist h M -> n <= M -> Fact (h n). Proof. exact (fact_all ca ph rd cd1 cd2 hostv One Two h M n). Qed.
Lemma steps h M n : Chist h M -> n < M -> exists t', h (S n) = next ca ph (h n) t' /\ Tstep (r_t (h n)) t' /\ Within ca ph (h n) t'.
Proof. intros H L. pose proof (Hist.hi_step _ _ _ _ H n L) as S. inversion S as [t' T R E]. eauto. Qed.

(** ** Counts *)
Theorem count_dn h M n i : Chist h M -> n <= M -> reqs (At (h n) i) <= cp_req ca.
Proof. intros H L. destruct (fa_dn _ _ _ (facts _ _ _ H L) i) as (K & _). unfold reqs. destruct (D.s_cur _); lia. Qed.
Theorem full_dn h M n i : Chist h M -> n <= M -> reqs (At (h n) i) = cp_req ca -> exists o, D.s_cur (At (h n) i) = Some o /\ (D.o_sent o = true -> D.o_keep o = false).
Proof.
  intros H L E. destruct (fa_dn _ _ _ (facts _ _ _ H L) i) as (K & F). unfold reqs in E. destruct (D.s_cur _) as [o|]; [|lia]. exists o. split; [reflexivity|]. intros So. destruct (D.o_keep o) eqn:Q; [|reflexivity]. destruct (F o eq_refl) as (_ & F2 & F3). pose proof (F3 (F2 So Q)). lia.
Qed.
Theorem count_up h M n d : Chist h M -> n <= M -> Asks (h n) d <= cu_req ca.
Proof. intros H L. apply (fa_up _ _ _ (facts _ _ _ H L)). Qed.
Theorem full_up h M n d : Chist h M -> n <= M -> Asks (h n) d = cu_req ca -> ~ Free (t_w (r_t (h n))) d.
Proof. intros H L E F. pose proof (proj2 (fa_up _ _ _ (facts _ _ _ H L) d) F). lia. Qed.
Theorem room h M n W : Chist h M -> n <= M -> len (parks (r_t (h n)) W) <= cu_room ca.
Proof. intros H L. apply (fa_room _ _ _ (facts _ _ _ H L)). Qed.

(** ** Ages *)
Lemma born_on c t' i s b : r_born c i s = Some b -> r_born (next ca ph c t') i s = Some b. Proof. intros E. cbn. unfold born_next. now rewrite E. Qed.
Lemma reqs_same n n' : kepts n' = kepts n -> (D.s_cur n' = None <-> D.s_cur n = None) -> reqs n' = reqs n.
Proof. unfold reqs. intros -> [A B]. destruct (D.s_cur n'), (D.s_cur n); try reflexivity; [discriminate (B eq_refl)|discriminate (A eq_refl)]. Qed.
(** What may still begin. *)
Definition more (ok : bool) (n : D.st) : nat := match D.s_cur n with Some o => if D.o_keep o && ok then 1 else 0 | None => 1 end.
Lemma more_one ok n : more ok n <= 1. Proof. unfold more. destruct (D.s_cur n) as [o|]; [destruct (D.o_keep o && ok)|]; lia. Qed.
Local Abbreviation left_ c i := (reqs (At c i) + more (r_ok c i) (At c i)).
Lemma old_step c t' i : Fact c -> deed (At c i) (back (t_w t') i) -> (forall b, r_born c i Back = Some b -> b + cp_ms ca < clk_at (r_t c) (rs i)) -> left_ (next ca ph c t') i <= left_ c i.
Proof.
  intros F De O. destruct (fa_dn _ _ _ F i) as (_ & Fo). assert (Y : young ca c i = false).
  { unfold young. destruct (r_born c i Back) as [b|]; [|apply andb_false_r]. specialize (O b eq_refl). apply andb_false_iff. right. apply Nat.leb_gt. exact O. }
  cbn [next r_t r_ok]. unfold ok_next, ok_after. rewrite Y. destruct De as [E E' Q|o E E' Ha Kp _ Q|o o' E E' Ha Kp Q|o E Se Kp E' _ Q]; unfold reqs, more; rewrite Q, E, E'.
  - lia.
  - rewrite Kp. cbn. lia.
  - destruct (D.o_hand o') eqn:H'; [|rewrite andb_false_r; lia]. destruct (D.o_hand o) eqn:Ho; [|rewrite andb_false_r; lia]. destruct Kp as [->|[->|(Kp & _)]]; [lia|cbn [andb]; lia|discriminate Kp].
  - destruct (Fo o E) as (_ & F2 & _). rewrite Kp, (F2 Se Kp). cbn. lia.
Qed.
Lemma old_all h M i W b n m : Chist h M -> n <= m -> m <= M -> owner (r_t (h n)) i Back = Some W -> r_born (h n) i Back = Some b -> b + cp_ms ca < t_clk (r_t (h n)) W ->
  owner (r_t (h m)) i Back = Some W /\ r_born (h m) i Back = Some b /\ b + cp_ms ca < t_clk (r_t (h m)) W /\ left_ (h m) i <= left_ (h n) i.
Proof.
  intros H L Lm O B A. induction L as [|m L IH]; [auto 6|]. destruct (IH ltac:(lia)) as (O1 & B1 & A1 & C1). destruct (steps _ _ _ H Lm) as (t' & E & S & R). pose proof (facts _ _ m H ltac:(lia)) as F. rewrite E.
  split; [exact (t_owner _ _ _ _ _ _ _ _ _ S O1)|]. split; [exact (born_on _ _ _ _ _ B1)|]. split; [exact (Nat.lt_le_trans _ _ _ A1 (t_clock _ _ _ _ _ _ W (fa_tidy _ _ _ F) S))|]. refine (Nat.le_trans _ _ _ _ C1).
  assert (Ag : forall b', r_born (h m) i Back = Some b' -> b' + cp_ms ca < clk_at (r_t (h m)) (rs i)) by (intros b' B'; rewrite B1 in B'; injection B' as <-; unfold clk_at, qowner; cbn [rs q_i q_s]; rewrite O1; exact A1).
  destruct (t_deed _ _ _ _ _ _ i S) as [Eb|D]; [|exact (old_step _ _ _ F D Ag)]. cbn [next r_t r_ok]. unfold more, ok_next, ok_after. rewrite Eb. destruct (D.s_cur (At (h m) i)) as [o|] eqn:Eo; [|lia]. destruct (fa_dn _ _ _ F i) as (_ & Fo). destruct (Fo o Eo) as (Kp & _). destruct (D.o_hand o); [lia|]. rewrite Kp by reflexivity. cbn. lia.
Qed.
Lemma reqs_grow h M i n m : Chist h M -> n <= m -> m <= M -> reqs (At (h n) i) <= reqs (At (h m) i).
Proof.
  intros H L Lm. induction L as [|m L IH]; [lia|]. specialize (IH ltac:(lia)). destruct (steps _ _ _ H Lm) as (t' & E & S & R). rewrite E. cbn [next r_t]. destruct (t_deed _ _ _ _ _ _ i S) as [->|D]; [exact IH|]. refine (Nat.le_trans _ _ _ IH _).
  destruct D as [E0 E' Q|o E0 E' Ha Kp _ Q|o o' E0 E' Ha Kp Q|o E0 Ha Kp E' _ Q]; unfold reqs; rewrite Q, E0, E'; lia.
Qed.
Theorem old_dn h M i W b n m : Chist h M -> n <= m -> m <= M -> owner (r_t (h n)) i Back = Some W -> r_born (h n) i Back = Some b -> b + cp_ms ca < t_clk (r_t (h n)) W -> reqs (At (h m) i) <= reqs (At (h n) i) + 1.
Proof. intros H L Lm O B A. destruct (old_all _ _ _ _ _ _ _ H L Lm O B A) as (_ & _ & _ & Q). pose proof (more_one (r_ok (h n) i) (At (h n) i)). lia. Qed.
Theorem old_told h M i W b n m o : Chist h M -> n <= m -> m <= M -> owner (r_t (h n)) i Back = Some W -> r_born (h n) i Back = Some b -> b + cp_ms ca < t_clk (r_t (h n)) W -> D.s_cur (At (h n) i) = Some o -> D.o_keep o && r_ok (h n) i = false ->
  reqs (At (h m) i) = reqs (At (h n) i).
Proof. intros H L Lm O B A E K. destruct (old_all _ _ _ _ _ _ _ H L Lm O B A) as (_ & _ & _ & Q). pose proof (reqs_grow _ _ i _ _ H L Lm). unfold more in Q at 2. rewrite E, K in Q. lia. Qed.

Lemma old_up_all h M d W b n m : Chist h M -> n <= m -> m <= M -> t_own (r_t (h n)) d = Some W -> r_born (h n) (Up d) Front = Some b -> b + cu_ms ca < t_clk (r_t (h n)) W ->
  t_own (r_t (h m)) d = Some W /\ r_born (h m) (Up d) Front = Some b /\ b + cu_ms ca < t_clk (r_t (h m)) W /\
  ((Asks (h m) d = Asks (h n) d /\ (Free (t_w (r_t (h m))) d -> Free (t_w (r_t (h n))) d)) \/ (Asks (h m) d = S (Asks (h n) d) /\ Free (t_w (r_t (h n))) d /\ ~ Free (t_w (r_t (h m))) d)).
Proof.
  intros H L Lm O B A. induction L as [|m L IH]; [auto 8|]. destruct (IH ltac:(lia)) as (O1 & B1 & A1 & C1). destruct (steps _ _ _ H Lm) as (t' & E & S & R). pose proof (facts _ _ m H ltac:(lia)) as F. rewrite E.
  split; [exact (t_owner _ _ _ _ _ _ (Up d) Front _ S O1)|]. split; [exact (born_on _ _ _ _ _ B1)|]. split; [exact (Nat.lt_le_trans _ _ _ A1 (t_clock _ _ _ _ _ _ W (fa_tidy _ _ _ F) S))|]. cbn [next r_t].
  assert (Shut : forall k, Ends (t_w (r_t (h m))) (t_w t') k d -> ~ Free (t_w t') d).
  { intros k En Fr. destruct (wi_back _ _ _ _ R k d En (open_quit _ _ (proj1 Fr))) as (_ & V & b' & OV & BV & Le & _). assert (V = W) as -> by congruence. assert (b' = b) as -> by congruence. lia. }
  destruct (t_lent _ _ _ _ _ _ d S) as [-> Q _| -> Q N _].
  - assert (Fb : Free (t_w t') d -> Free (t_w (r_t (h m))) d) by (intros Fr; destruct (Q Fr) as [Q1|(k & En)]; [exact Q1|destruct (Shut k En Fr)]). destruct C1 as [(C1 & C2)|(C1 & C2 & C3)]; [left|right]; tauto.
  - destruct Q as [Q|Q]; [apply (ho_own _ (td_home _ (fa_tidy _ _ _ F))) in Q; congruence|]. destruct C1 as [(C1 & C2)|(C1 & C2 & C3)]; [right|contradiction]. split; [congruence|]. auto.
Qed.
Theorem old_up h M d W b n m : Chist h M -> n <= m -> m <= M -> t_own (r_t (h n)) d = Some W -> r_born (h n) (Up d) Front = Some b -> b + cu_ms ca < t_clk (r_t (h n)) W -> Asks (h m) d <= Asks (h n) d + 1.
Proof. intros H L Lm O B A. destruct (old_up_all _ _ _ _ _ _ _ H L Lm O B A) as (_ & _ & _ & [(Q & _)|(Q & _)]); lia. Qed.
Theorem old_held h M d W b n m : Chist h M -> n <= m -> m <= M -> t_own (r_t (h n)) d = Some W -> r_born (h n) (Up d) Front = Some b -> b + cu_ms ca < t_clk (r_t (h n)) W -> ~ Free (t_w (r_t (h n))) d ->
  Asks (h m) d = Asks (h n) d /\ ~ Free (t_w (r_t (h m))) d.
Proof. intros H L Lm O B A N. destruct (old_up_all _ _ _ _ _ _ _ H L Lm O B A) as (_ & _ & _ & [(Q & Q')|(_ & Q & _)]); [auto|contradiction]. Qed.

(** *** In the cache *)
Lemma idle_is t d W : Tidy t -> Last_user (t_w t) -> t_own t d = Some W -> alive (t_ph t W) = true -> has t (Slot (Up d) Front false) = Some KIdle <-> Free (t_w t) d.
Proof.
  intros T Lu O Al. unfold has, qowner. cbn [q_i q_s owner at_end]. rewrite O, Al. unfold kind_of, up_kind. cbn [q_i q_s q_wr]. change (l_w (t_l t)) with (t_w t). split.
  - destruct (quit (t_w t) (Up d) Front) eqn:Q; [discriminate|]. destruct (user (t_w t) d) as [k|] eqn:U.
    + destruct (tx_of (t_w t) k) as [x|]; [|discriminate]. unfold up_read. destruct (X.t_ph x); try discriminate. destruct (_ =? _); discriminate.
    + destruct (con_o (t_w t) d) as [u|] eqn:E; [|discriminate]. intros _. split; [exists u; split; [exact E|]|].
      * cbn in Q. rewrite E in Q. now apply negb_false_iff in Q.
      * intros k Tk. rewrite (user_has _ _ _ Lu Tk) in U. discriminate U.
  - intros (Op & F). rewrite (open_quit _ _ Op). destruct (user (t_w t) d) as [k|] eqn:U; [destruct (F k (user_is _ _ _ U))|]. destruct Op as (u & -> & _). reflexivity.
Qed.
Theorem idle_due h M n d b e : Chist h M -> n <= M -> t_ent (r_t (h n)) (Slot (Up d) Front false) = Some e -> e_kind e = KIdle -> r_born (h n) (Up d) Front = Some b ->
  e_set e <= b + cu_ms ca /\ e_due e <= b + cu_ms ca + 60 * 1000.
Proof.
  intros H L E K B. assert (Q : e_set e <= b + cu_ms ca).
  { revert e b E K B. induction n as [|n IH]; intros e b E K B; [rewrite (ts_ent _ (cs_t _ (Hist.hi_start _ _ _ _ H))) in E; discriminate E|].
    destruct (steps _ _ _ H L) as (t' & Eh & S & R). pose proof (facts _ _ n H ltac:(lia)) as F. pose proof (facts _ _ _ H L) as F'. rewrite Eh in E, B, F'. cbn [next r_t r_born] in E, B, F'. set (q := Slot (Up d) Front false) in *.
    pose proof (td_right _ (fa_tidy _ _ _ F') q) as Rg. unfold Right in Rg. cbn [next r_t] in Rg. rewrite E, K in Rg. destruct Rg as (Hs & _).
    assert (Ow : exists W, t_own t' d = Some W /\ alive (t_ph t' W) = true). { unfold has, qowner in Hs. cbn [q q_i q_s owner at_end] in Hs. destruct (t_own t' d) as [W|]; [|discriminate Hs]. exists W. destruct (alive (t_ph t' W)); [auto|discriminate Hs]. }
    destruct Ow as (W & Ow & Al). apply (idle_is _ _ _ (fa_tidy _ _ _ F') (fa_user _ _ _ F') Ow Al) in Hs. cbn [next r_t] in Hs.
    assert (Old : Free (t_w (r_t (h n))) d \/ exists k, Ends (t_w (r_t (h n))) (t_w t') k d) by (destruct (t_lent _ _ _ _ _ _ d S) as [_ Q _|_ _ Q _]; [exact (Q Hs)|contradiction]).
    assert (O0 : t_own (r_t (h n)) d = Some W).
    { assert (N : t_own (r_t (h n)) d <> None). { destruct Old as [((u & U & _) & _)|(k & (T & _))]; [intros N; apply (ho_own _ (td_home _ (fa_tidy _ _ _ F))) in N; congruence|exact (proj1 (ho_tx _ (td_home _ (fa_tidy _ _ _ F)) k d T))]. }
      destruct (t_own (r_t (h n)) d) as [V|] eqn:Od; [|contradiction N; reflexivity]. pose proof (t_owner _ _ _ _ _ _ (Up d) Front V S Od) as Z. cbn in Z. congruence. }
    destruct (fa_born _ _ _ F (Up d) Front W O0) as (b0 & B0 & _). assert (b0 = b) as -> by (unfold born_next in B; rewrite B0 in B; congruence).
    destruct (put_now _ _ _ _ _ _ _ _ S E) as [E0|E0]; [exact (IH ltac:(lia) e b E0 K B0)|].
    destruct (ent_dec (t_ent (r_t (h n)) q) (Some e)) as [E1|E1]; [exact (IH ltac:(lia) e b E1 K B0)|].
    assert (Cl : clk_at t' q = t_clk t' W) by (unfold clk_at, qowner; cbn [q q_i q_s owner at_end]; now rewrite Ow).
    destruct Old as [Fr|(k & En)].
    - (* it was there before, and such a timer is not set again *)
      exfalso. pose proof (td_right _ (fa_tidy _ _ _ F) q) as Rg0. unfold Right in Rg0. destruct (alive (t_ph (r_t (h n)) W)) eqn:Al0.
      + pose proof (proj2 (idle_is _ _ _ (fa_tidy _ _ _ F) (fa_user _ _ _ F) O0 Al0) Fr) as Hq. fold q in Hq. rewrite Hq in Rg0. destruct (t_ent (r_t (h n)) q) as [x|] eqn:Ex; [|discriminate Rg0]. destruct Rg0 as ([= Kx] & _). apply E1. f_equal. symmetry. exact (idle_once _ _ _ _ _ S Ex (eq_sym Kx) E K).
      + exact (dead_alive _ _ _ _ (fa_tidy _ _ _ F) S O0 Al0 Al).
    - destruct (wi_back _ _ _ _ R k d En (open_quit _ _ (proj1 Hs))) as (_ & V & b' & OV & BV & Le & _). assert (V = W) as -> by congruence. assert (b' = b) as -> by congruence.
      assert (Ck : t_clk t' W = t_clk (r_t (h n)) W) by (destruct (clk_or _ _ S) as [El|Ck]; [destruct En as (T1 & T2); unfold t_w in *; rewrite El in T2; congruence|now rewrite Ck]). rewrite E0, Cl, Ck. exact Le. }
  split; [exact Q|]. pose proof (td_right _ (fa_tidy _ _ _ (facts _ _ _ H L)) (Slot (Up d) Front false)) as Rg. unfold Right in Rg. rewrite E in Rg. destruct Rg as (_ & _ & _ & _ & D). rewrite K in D. specialize (D eq_refl). change (lo KIdle) with (60 * 1000) in D. lia.
Qed.

(** ** Reading what is thrown away *)
(** [m]: the step with which it began, [x]: the second in which it is to stop. *)
Theorem throw_since h M n i x : Chist h M -> n <= M -> r_last (h n) i = Some x -> exists m, m < n /\ x = sec ph (clk_at (r_t (h (S m))) (rs i)) + c_drain ca /\ throws (At (h m) i) <> throws (At (h n) i) /\
  forall j, m < j -> j <= n -> r_last (h j) i = Some x /\ throws (At (h j) i) = throws (At (h n) i).
Proof.
  intros H. induction n as [|n IH]; intros L E; [rewrite (cs_last _ (Hist.hi_start _ _ _ _ H)) in E; discriminate E|].
  destruct (steps _ _ _ H L) as (t' & Eh & S & R). pose proof (facts _ _ n H ltac:(lia)) as F. pose proof (fa_last _ _ _ F i) as Fl. rewrite Eh in E. cbn [next r_last] in E. unfold last_next, last_after in E.
  assert (T' : throws (At (h (Datatypes.S n)) i) = throws (back (t_w t') i)) by (rewrite Eh; reflexivity). rewrite T'. destruct (throws (back (t_w t') i)) as [b|] eqn:Eb; [|discriminate E].
  assert (New : throws (At (h n) i) <> Some b -> Some (sec ph (clk_at t' (rs i)) + c_drain ca) = Some x -> exists m, m < Datatypes.S n /\ x = sec ph (clk_at (r_t (h (Datatypes.S m))) (rs i)) + c_drain ca /\ throws (At (h m) i) <> Some b /\
    forall j, m < j -> j <= Datatypes.S n -> r_last (h j) i = Some x /\ throws (At (h j) i) = Some b).
  { intros N [= <-]. exists n. split; [lia|]. rewrite Eh at 1. split; [reflexivity|]. split; [exact N|]. intros j L1 L2. replace j with (Datatypes.S n) by lia. split; [|exact T']. rewrite Eh. cbn [next r_last]. unfold last_next, last_after. rewrite Eb.
    destruct (throws (At (h n) i)) as [b'|]; [|reflexivity]. destruct (Bool.eqb b b') eqn:Q; [apply eqb_prop in Q; congruence|reflexivity]. }
  destruct (throws (At (h n) i)) as [b'|] eqn:Ea; [|apply New; [discriminate|exact E]]. destruct (Bool.eqb b b') eqn:Q; [|apply New; [intros [= ->]; rewrite eqb_reflx in Q; discriminate Q|exact E]].
  apply eqb_prop in Q as <-. destruct (IH ltac:(lia) E) as (m & Lm & X & N & A). exists m. split; [lia|]. split; [exact X|]. split; [exact N|]. intros j L1 L2. destruct (Nat.eq_dec j (Datatypes.S n)) as [->|Nj]; [|apply A; lia].
  split; [|exact T']. rewrite Eh. cbn [next r_last]. unfold last_next, last_after. rewrite Eb, Ea, eqb_reflx. exact E.
Qed.
(** The time is there whenever it is needed. *)
Theorem throw_has h M n i : Chist h M -> n <= M -> throws (At (h n) i) <> None -> exists x, r_last (h n) i = Some x.
Proof. intros H L N. pose proof (fa_last _ _ _ (facts _ _ _ H L) i) as F. destruct (throws _); [|contradiction N; reflexivity]. destruct F as (x & E & _). eauto. Qed.
Section SINCE.
Variables (h : nat -> cworld) (M m n : nat) (i : conn) (x : nat).
Hypotheses (H : Chist h M) (L : m < n) (Ln : n <= M) (X : x = sec ph (clk_at (r_t (h (S m))) (rs i)) + c_drain ca) (E : r_last (h n) i = Some x).
Local Abbreviation began := (clk_at (r_t (h (S m))) (rs i)).
Theorem throw_reads : n < M -> took (t_w (r_t (h (S n)))) i Back <> took (t_w (r_t (h n))) i Back -> clk_at (r_t (h n)) (rs i) < began + c_drain ca * 1000.
Proof.
  intros Lt N. destruct (steps _ _ _ H Lt) as (t' & Eh & _ & R). rewrite Eh in N. cbn [next r_t] in N. pose proof (wi_read _ _ _ _ R i x E N) as Q. rewrite X in Q. set (T0 := began) in *. set (k := clk_at (r_t (h n)) (rs i)) in *. pose proof (sec_up ph k). pose proof (sec_down ph T0). lia.
Qed.
Theorem throw_due e : t_ent (r_t (h n)) (rs i) = Some e -> drains (e_kind e) = true -> e_due e < began + (c_drain ca + 1) * 1000 + lazy_ms.
Proof.
  intros Ee D. pose proof (fa_last _ _ _ (facts _ _ _ H Ln) i) as F. destruct (throws _); [|congruence]. destruct F as (y & Ey & F). assert (y = x) as -> by congruence. specialize (F e Ee D). rewrite X in F. set (T0 := began) in *. pose proof (sec_down ph T0). lia.
Qed.
Theorem throw_clock W e : n < M -> owner (r_t (h n)) i Back = Some W -> t_ent (r_t (h n)) (rs i) = Some e -> drains (e_kind e) = true -> t_clk (r_t (h (S n))) W <> t_clk (r_t (h n)) W -> t_clk (r_t (h n)) W < began + (c_drain ca + 1) * 1000 + lazy_ms.
Proof.
  intros Lt O Ee D N. destruct (Nat.le_gt_cases (e_due e) (t_clk (r_t (h n)) W)) as [Q|Q]; [|exact (Nat.lt_trans _ _ _ Q (throw_due e Ee D))]. exfalso. apply N. destruct (steps _ _ _ H Lt) as (t' & Eh & S & _). rewrite Eh. cbn [next r_t].
  refine (blocks_clock _ _ _ _ _ _ W (rs i) e S O Ee Q _). intros P. exact (td_off _ (fa_tidy _ _ _ (facts _ _ _ H Ln)) W P (rs i) O).
Qed.
End SINCE.

(** ** A worker that winds up, or is no more *)
Definition Stops (t : tworld) (W : wid) : Prop := t_ph t W = Quit \/ t_ph t W = Dead.
Lemma quit_dn_step c t' i W : Fact c -> Tstep (r_t c) t' -> Stops (r_t c) W -> t_acc (r_t c) i = Some W -> 0 < reqs (At c i) -> reqs (back (t_w t') i) = reqs (At c i).
Proof.
  intros F S P A N. destruct (work_case _ _ _ _ _ _ S) as [El|(_ & Ea & [Q|(V & Ob & On)])]; [unfold t_w; now rewrite El| |].
  { destruct (qu_ends _ _ Q i Back) as [B|(k & B)]; [|discriminate B]. assert (back (t_w t') i = At c i) as -> by (destruct i as [k|d]; cbn [same_end back] in *; unfold side_o, t_w; now rewrite B). reflexivity. }
  destruct (On i Back) as [B|B]; [assert (back (t_w t') i = At c i) as -> by (destruct i as [k|d]; cbn [same_end back] in *; unfold side_o; now rewrite B); reflexivity|].
  assert (V = W) as -> by (assert (B' : t_acc t' i = Some V) by (destruct i; exact B); congruence). destruct (t_deed _ _ _ _ _ _ i S) as [->|D]; [reflexivity|].
  assert (No : D.s_shut (back (t_w t') i) = false -> same_end (t_w (r_t c)) (t_w t') i Back \/ away (t_w t') i Back = true -> back (t_w t') i = At c i).
  { intros Sh [B1|B1]; [destruct i as [k|d]; cbn [same_end back] in *; unfold side_o; now rewrite B1|]. destruct i; cbn [away back] in *; congruence. }
  assert (O : owner (r_t c) i Back = Some W) by (destruct i; exact A).
  destruct D as [E E' Q|o E E' Ha Kp Sh Q|o o' E E' Ha Kp Q|o E Ha Kp E' Sh Q]; try (unfold reqs; rewrite Q, E, E'; reflexivity).
  - exfalso. assert (Nx : back (t_w t') i <> At c i) by congruence. apply Nx, No; [exact Sh|]. unfold Obeys in Ob. destruct P as [P|P]; rewrite P in Ob.
    + apply (wi_idle _ _ _ _ Ob); [exact A|]. destruct (fa_rest _ _ _ F i E) as (Ct & Nn). change (l_w (t_l (r_t c))) with (t_w (r_t c)). assert (So : D.s_shut (At c i) = false) by (destruct (D.s_shut (At c i)) eqn:Sq; [|reflexivity]; destruct (t_side _ _ _ _ _ _ i S) as [Eb|(cd & C)]; [congruence|rewrite (shut_client _ _ _ C Sq) in Sh; discriminate Sh]).
      unfold side_read. rewrite So, Ct, E. cbn. unfold reqs in N. rewrite E in N. destruct (D.s_next _); [reflexivity|]. exfalso. apply Nn; [lia|reflexivity].
    + apply (hu_ends _ _ _ Ob i Back O).
  - exfalso. unfold Obeys in Ob. destruct P as [P|P]; rewrite P in Ob.
    + apply (wi_keep _ _ _ _ Ob i A); [change (l_w (t_l (r_t c))) with (t_w (r_t c)); congruence|exact E'].
    + assert (Nx : back (t_w t') i <> At c i) by congruence. apply Nx, No; [exact Sh|]. apply (hu_ends _ _ _ Ob i Back O).
Qed.
Lemma stops_on h M W n m : Chist h M -> n <= m -> m <= M -> Stops (r_t (h n)) W -> Stops (r_t (h m)) W.
Proof. intros H L Lm P. induction L as [|m L IH]; [exact P|]. destruct (steps _ _ _ H Lm) as (t' & E & S & _). rewrite E. exact (proj1 (quit_on _ _ _ _ _ _ W S (IH ltac:(lia)))). Qed.
Theorem quit_dn h M i W n m : Chist h M -> n <= m -> m <= M -> Stops (r_t (h n)) W -> t_acc (r_t (h n)) i = Some W -> 0 < reqs (At (h n) i) -> reqs (At (h m) i) = reqs (At (h n) i).
Proof.
  intros H L Lm P A N. enough (Q : t_acc (r_t (h m)) i = Some W /\ reqs (At (h m) i) = reqs (At (h n) i)) by apply Q. induction L as [|m L IH]; [auto|]. destruct (IH ltac:(lia)) as (A1 & R1). destruct (steps _ _ _ H Lm) as (t' & E & S & _). rewrite E. cbn [next r_t].
  split; [exact (acc_stays _ _ _ _ _ _ _ _ S A1)|]. rewrite (quit_dn_step _ _ _ _ (facts _ _ m H ltac:(lia)) S (stops_on _ _ _ _ _ H L ltac:(lia) P) A1) by lia. exact R1.
Qed.
Theorem quit_up h M d W n m : Chist h M -> n <= m -> m <= M -> Stops (r_t (h n)) W -> t_own (r_t (h n)) d = Some W -> Asks (h m) d = Asks (h n) d.
Proof.
  intros H L Lm P O. enough (Q : t_own (r_t (h m)) d = Some W /\ Asks (h m) d = Asks (h n) d) by apply Q. induction L as [|m L IH]; [auto|]. destruct (IH ltac:(lia)) as (O1 & R1). destruct (steps _ _ _ H Lm) as (t' & E & S & _). pose proof (facts _ _ m H ltac:(lia)) as F. rewrite E. cbn [next r_t].
  pose proof (t_owner _ _ _ _ _ _ (Up d) Front W S O1) as O2. split; [exact O2|]. destruct (t_lent _ _ _ _ _ _ d S) as [-> _ _|_ _ _ (k & T & T')]; [exact R1|]. exfalso. cbn in O2.
  pose proof (ho_tx _ (home_step _ _ _ _ _ _ S (td_home _ (fa_tidy _ _ _ F))) k d T') as (_ & A). rewrite O2 in A.
  assert (A0 : t_acc (r_t (h m)) (Dn k) = Some W) by (destruct (work_case _ _ _ _ _ _ S) as [El|(_ & Ea & _)]; [unfold t_w in *; rewrite El in T'; congruence|congruence]).
  destruct (quit_connects _ _ _ _ _ _ W k d S (stops_on _ _ _ _ _ H L ltac:(lia) P) A0 T T') as (_ & N). apply (ho_own _ (td_home _ (fa_tidy _ _ _ F))) in N. congruence.
Qed.
End WORLD.

(** ** With the defaults *)
Section DEFAULT.
Context {Tm : times}.
Variables (ph : nat) (rd : nat -> reading) (cd1 cd2 : D.code) (hostv : bytes) (h : nat -> cworld) (M : nat).
Hypothesis H : chist dcaps ph rd cd1 cd2 hostv h M.
Lemma one_d : 0 < cp_req dcaps. Proof. cbn. lia. Qed.
Lemma two_d : 0 < cu_req dcaps. Proof. cbn. lia. Qed.
Corollary thousand n : n <= M -> (forall i, reqs (back (t_w (r_t (h n))) i) <= 1000) /\ (forall d, asks (t_w (r_t (h n))) d <= 1000) /\ forall W, len (parks (r_t (h n)) W) <= 32.
Proof.
  intros L. split; [intros i; exact (count_dn _ _ _ _ _ _ one_d two_d _ _ _ i H L)|]. split; [intros d; exact (count_up _ _ _ _ _ _ one_d two_d _ _ _ d H L)|intros W; exact (room _ _ _ _ _ _ one_d two_d _ _ _ W H L)].
Qed.
(** From its beginning, no octet is thrown away after 30 s, and each timer of it
    is set for less than 31.3 s. *)
Corollary thirty n i x : n <= M -> r_last (h n) i = Some x -> exists m, m < n /\ throws (back (t_w (r_t (h m))) i) <> throws (back (t_w (r_t (h n))) i) /\ let T0 := clk_at (r_t (h (S m))) (rs i) in
  (n < M -> took (t_w (r_t (h (S n)))) i Back <> took (t_w (r_t (h n))) i Back -> clk_at (r_t (h n)) (rs i) < T0 + 30 * 1000) /\
  (forall e, t_ent (r_t (h n)) (rs i) = Some e -> drains (e_kind e) = true -> e_due e < T0 + 31 * 1000 + 300).
Proof.
  intros L E. destruct (throw_since _ _ _ _ _ _ one_d two_d _ _ _ _ _ H L E) as (m & Lm & X & N & _). exists m. split; [exact Lm|]. split; [exact N|]. cbv zeta. split.
  - exact (throw_reads _ _ _ _ _ _ one_d two_d _ _ _ _ _ _ H Lm L X E).
  - intros e. exact (throw_due _ _ _ _ _ _ one_d two_d _ _ _ _ _ _ H Lm L X E e).
Qed.
End DEFAULT.
