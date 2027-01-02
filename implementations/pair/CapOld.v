(** * DELTA-O93 (file CapOld): which executions are left

    [CapWorld.chist] is [LifeWorld.thist] with limits.  Here is the other
    direction.

    - [enters]: an execution of [thist] is one of [chist], if in each of its
      states the counts are within the limits ([Few]), no clock is beyond the
      two ages, and either nothing is read to be thrown away or no time passes;
    - [few_last]: of the counts it is enough to look at the last state;
    - [retime]: an execution in which the clock of the system stands still has
      one with the same states, the same notes and the same workers, whose
      timers are set for their longest time;
    - [old_enters]: so an execution of [TcpWorld.lhist], with the notes that
      [LifeOld.timeless] gives it, is one of [chist] if its counts are within
      the limits at its end.  As there: the states of the programs are the
      same, and a timeout that [TcpWorld] noted is a trouble of nginx itself
      here; nothing is said of when it came.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes HFServerRead.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxRefuse NgxChunk.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide NgxProxyChunk.
From IVPair Require Import PoolView PoolLoans PoolWorld PoolRefuse RefuseWorld PoolChunk ChunkWorld OuterClient OuterWorld TryRule TryBook TcpLine TcpWorld TcpFacts LifeWorld LifeTime LifeEnd LifeOld CapWorld CapTime.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.

Section WORLD.
Context {Tm : times}.
Variables (ca : caps) (ph : nat) (rd : nat -> reading) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (One : 0 < cp_req ca) (Two : 0 < cu_req ca).
Local Abbreviation Step := (pstep_o rd cd1 cd2 hostv).
Local Abbreviation Lstep := (lstep rd cd1 cd2 hostv).
Local Abbreviation Tstep := (tstep rd cd1 cd2 hostv).
Local Abbreviation Thist := (thist rd cd1 cd2 hostv).
Local Abbreviation Cstep := (cstep ca ph rd cd1 cd2 hostv).
Local Abbreviation Chist := (chist ca ph rd cd1 cd2 hostv).
Local Abbreviation Fact := (Fact ca ph).

(** ** An attempt that ends changes one connection *)
Lemma ends_rest w w' k d : Step w w' -> Ends w w' k d -> (forall e, e <> d -> con_o w' e = con_o w e) /\ (forall j, j <> k -> tx_of w' j = tx_of w j).
Proof.
  intros [i e ev _ _ _ _|i p' S _ _ _|i u o' _ _ _] (A & B); unfold tx_of in A, B; cbn [o_px] in A, B; try congruence.
  assert (k = i) as -> by (destruct (Nat.eq_dec k i) as [|N]; [assumption|rewrite after_off in B by exact N; congruence]). rewrite after_at in B. cbn [q_tx] in B. split.
  - intros e N. pose proof (pbody_deal _ _ _ _ S) as De. destruct De as [(T & _)|[(c & v & T & _)|[(c & u & v & T & _ & G & _)|(c & u & _ & T & _)]]]; cbn [as_one X.p_cs X.p_tx] in *; try congruence. assert (c = d) as -> by congruence. exact (gs_else _ _ _ _ _ G e N).
  - intros j N. unfold tx_of. cbn [o_px]. now rewrite after_off by exact N.
Qed.

(** ** Counts within the limits *)
Record Few (t : tworld) : Prop := mkFew {
  fw_dn : forall i, kepts (back (t_w t) i) < cp_req ca /\ forall o, D.s_cur (back (t_w t) i) = Some o -> D.o_sent o = true -> D.o_keep o = true -> S (kepts (back (t_w t) i)) < cp_req ca;
  fw_up : forall d, Free (t_w t) d -> asks (t_w t) d < cu_req ca; fw_room : forall W, len (parks t W) <= cu_room ca }.
Definition Still (t : tworld) : Prop := forall i, throws (back (t_w t) i) = None.
Fixpoint along (h : nat -> tworld) (n : nat) : cworld := match n with 0 => CW (h 0) (fun _ _ => None) (fun _ => None) (fun _ => false) | S n => next ca ph (along h n) (h (S n)) end.
Lemma along_is h n : r_t (along h n) = h n. Proof. destruct n; reflexivity. Qed.
(** Young from the first: if it may not stay open, then it is for the count. *)
Definition Plain (c : cworld) : Prop := (forall i o, D.s_cur (back (t_w (r_t c)) i) = Some o -> D.o_hand o = true -> r_ok c i = false -> cp_req ca <= S (kepts (back (t_w (r_t c)) i))) /\
  forall i x, r_last c i = Some x -> At0 (r_t c) -> x = sec ph 0 + c_drain ca.
Lemma clk0 t q : At0 t -> clk_at t q = 0. Proof. intros (_ & Z & _). unfold clk_at. destruct (qowner t q); auto. Qed.
Lemma due0 e k : (forall y, e = Some y -> e_due y = hi (e_kind y)) -> put_due 0 e k (hi k) = hi k.
Proof.
  intros H. unfold put_due. destruct e as [y|]; [|reflexivity]. specialize (H y eq_refl). rewrite H. destruct (goes_over (e_kind y) k) eqn:G; [|reflexivity]. cbn [andb]. destruct (near (0 + hi k) (hi (e_kind y))) eqn:Nr; [exact (over_same _ _ G Nr)|reflexivity].
Qed.
Lemma drain_five k : drains k = true -> hi k = 5 * 1000. Proof. destruct k; intros E; try discriminate E; reflexivity. Qed.
Lemma young_is c i o : Fact c -> t_now (r_t c) <= cp_ms ca -> D.s_cur (back (t_w (r_t c)) i) = Some o -> owner (r_t c) i Back <> None -> young ca c i = true \/ cp_req ca <= S (kepts (back (t_w (r_t c)) i)).
Proof.
  intros F Nw E N. unfold young, reqs. rewrite E. destruct (kepts (back (t_w (r_t c)) i) + 1 <? cp_req ca) eqn:L; [left|right; apply Nat.ltb_ge in L; lia]. cbn [andb].
  destruct (owner (r_t c) i Back) as [W|] eqn:O; [|contradiction N; reflexivity]. destruct (fa_born _ _ _ F _ _ _ O) as (b & -> & _). apply Nat.leb_le. unfold clk_at, qowner. cbn [rs q_i q_s]. rewrite O. pose proof (td_clk _ (fa_tidy _ _ _ F) W). lia.
Qed.
Lemma ok_same c t' i o o' : D.s_cur (back (t_w (r_t c)) i) = Some o -> D.s_cur (back (t_w t') i) = Some o' -> ok_next ca c t' i = if D.o_hand o' then (if D.o_hand o then r_ok c i else young ca c i) else false.
Proof. intros E E'. unfold ok_next, ok_after. now rewrite E, E'. Qed.
(** The request that is there belongs to a connection that a worker has. *)
Definition Had (t : tworld) : Prop := forall i, D.s_cur (back (t_w t) i) <> None -> owner t i Back <> None.

Theorem within_step c t' : Fact c -> Plain c -> Had (r_t c) -> Tstep (r_t c) t' -> Few t' -> t_now (r_t c) <= cp_ms ca -> t_now (r_t c) <= cu_ms ca ->
  (Still (r_t c) /\ Still t') \/ (At0 (r_t c) /\ At0 t' /\ 5 <= c_drain ca) -> Within ca ph c t' /\ Plain (next ca ph c t').
Proof.
  intros F (Pl & Pr) Hd S Fw N1 N2 Qt. pose proof (tidy_step _ _ _ _ _ _ S (fa_tidy _ _ _ F)) as T'.
  assert (Last0 : At0 (r_t c) /\ At0 t' -> forall i x, last_next ca ph c t' i = Some x -> x = sec ph 0 + c_drain ca).
  { intros (Z & Z') i x E. unfold last_next, last_after in E. rewrite (clk0 _ _ Z') in E. destruct (throws (back (t_w t') i)) as [b|]; [|discriminate E]. destruct (throws (back (t_w (r_t c)) i)) as [b'|]; [|congruence]. destruct (Bool.eqb b b'); [exact (Pr _ _ E Z)|congruence]. }
  assert (Rok : forall i o o', D.s_cur (back (t_w (r_t c)) i) = Some o -> D.s_cur (back (t_w t') i) = Some o' -> D.o_hand o' = true -> ok_next ca c t' i = false -> cp_req ca <= Datatypes.S (kepts (back (t_w (r_t c)) i))).
  { intros i o o' E E' H' Q. rewrite (ok_same _ _ _ _ _ E E'), H' in Q. destruct (D.o_hand o) eqn:Ho; [exact (Pl i o E Ho Q)|]. destruct (young_is c i o F N1 E (Hd i ltac:(congruence))) as [Y|Y]; [congruence|exact Y]. }
  assert (Kq : forall i o o', D.s_cur (back (t_w (r_t c)) i) = Some o -> D.s_cur (back (t_w t') i) = Some o' -> kepts (back (t_w t') i) = kepts (back (t_w (r_t c)) i) /\ (D.o_hand o' = false -> D.o_keep o' = false)).
  { intros i o o' E E'. destruct (fa_dn _ _ _ F i) as (_ & Fo). destruct (Fo o E) as (F1 & _). destruct (t_deed _ _ _ _ _ _ i S) as [Eb|D]; [rewrite Eb in *; split; [reflexivity|]; assert (o' = o) as -> by congruence; exact F1|].
    destruct D as [_ E1 _|? E1 _ _ _ _ _|a a' E1 E1' Ha Kp Q|? E1 _ _ E1' _ _]; try congruence. assert (a = o) as -> by congruence. assert (a' = o') as -> by congruence. split; [exact Q|]. intros H. destruct (D.o_hand o) eqn:Ho; [rewrite Ha in H by reflexivity; discriminate H|]. destruct Kp as [Kp|[Kp|(_ & Kp)]]; [rewrite <- Kp; auto|exact Kp|congruence]. }
  split; [split|split].
  - intros i o o' E E' _ So Ke. destruct (ok_next ca c t' i) eqn:Q; [reflexivity|exfalso]. destruct (Kq i o o' E E') as (K1 & K2). destruct (D.o_hand o') eqn:H'; [|rewrite K2 in Ke by reflexivity; discriminate Ke]. pose proof (Rok i o o' E E' H' Q) as L. pose proof (proj2 (fw_dn _ Fw i) o' E' So Ke). lia.
  - intros k d En Op. pose proof (proj1 En) as Tk. destruct (ho_tx _ (td_home _ (fa_tidy _ _ _ F)) k d Tk) as (Ow & _). destruct (t_or_w _ _ _ _ _ _ S) as [Eq|Ps]; [destruct En as (A & B); rewrite Eq in B; congruence|]. destruct (ends_rest _ _ _ _ Ps En) as (Ec & Et).
    pose proof (moves_step _ _ _ _ _ _ Ps) as Mv. assert (Cn : con_o (t_w t') d <> None) by (apply (mo_con _ _ Mv); intros Q; apply (ho_own _ (td_home _ (fa_tidy _ _ _ F))) in Q; contradiction).
    assert (Fr : Free (t_w t') d).
    { split; [destruct (con_o (t_w t') d) as [u|] eqn:Eu; [|contradiction Cn; reflexivity]; exists u; split; [exact Eu|]; cbn [quit] in Op; rewrite Eu in Op; now apply negb_false_iff in Op|]. intros j Tj. destruct (Nat.eq_dec j k) as [->|N]; [destruct En; congruence|]. rewrite Et in Tj by exact N.
      destruct (fa_user _ _ _ F k d Tk) as (r & R1). destruct (fa_user _ _ _ F j d Tj) as (r' & R2). rewrite R1 in R2. apply app_inj_tail in R2 as (_ & R2). congruence. }
    destruct (t_lent _ _ _ _ _ _ d S) as [Aq _ _|_ _ Q _]; [|contradiction]. split; [rewrite <- Aq; exact (fw_up _ Fw d Fr)|].
    destruct (t_own (r_t c) d) as [W|] eqn:Od; [|contradiction Ow; reflexivity]. destruct (fa_born _ _ _ F (Up d) Front W Od) as (b & Bo & _). exists W, b. split; [reflexivity|]. split; [exact Bo|]. split; [pose proof (td_clk _ (fa_tidy _ _ _ F) W); lia|].
    pose proof (t_last _ _ _ _ _ _ S (fa_user _ _ _ F)) as Lu'. assert (Nd : NoDup (d :: parks (r_t c) W)) by (constructor; [intros I; apply (parks_in _ _ _ (fa_user _ _ _ F)) in I as ((_ & I) & _); exact (I k Tk)|apply parks_nd]).
    assert (Inc : incl (d :: parks (r_t c) W) (parks t' W)).
    { intros e [<-|I]; apply (parks_in _ _ _ Lu').
      - split; [exact Fr|exact (t_owner _ _ _ _ _ _ (Up d) Front W S Od)].
      - apply (parks_in _ _ _ (fa_user _ _ _ F)) in I as (((u & Eu & Ou) & Nu) & Oe). split; [|exact (t_owner _ _ _ _ _ _ (Up e) Front W S Oe)]. assert (Ne : e <> d) by (intros ->; exact (Nu k Tk)). split; [exists u; split; [rewrite Ec by exact Ne; exact Eu|exact Ou]|]. intros j Tj. destruct (Nat.eq_dec j k) as [->|N]; [destruct En; congruence|]. rewrite Et in Tj by exact N. exact (Nu j Tj). }
    pose proof (NoDup_incl_length Nd Inc) as Z. cbn [List.length] in Z. pose proof (fw_room _ Fw W). lia.
  - intros i x E _. destruct Qt as [(Q & _)|(Z & _ & L)]; [pose proof (fa_last _ _ _ F i) as Fl; rewrite (Q i) in Fl; congruence|]. rewrite (Pr _ _ E Z), (clk0 _ _ Z). lia.
  - intros i x e E Ee D. destruct Qt as [(_ & Q)|(Z & Z' & L)]; [unfold last_next, last_after in E; rewrite (Q i) in E; discriminate E|]. right. rewrite (Last0 (conj Z Z') _ _ E), (clk0 _ _ Z'). split; [lia|].
    assert (R : rest ph 0 (sec ph 0 + c_drain ca) = hi (e_kind e)) by (rewrite (drain_five _ D); unfold rest; change (hi KLinger) with (5 * 1000); lia). rewrite R. rewrite due0; [exact (proj2 (proj2 Z') _ _ Ee)|]. intros y Ey. exact (proj2 (proj2 Z) _ _ Ey).
  - intros i o E H Q. cbn [next r_t r_ok] in *. destruct (t_deed _ _ _ _ _ _ i S) as [Eb|D].
    + rewrite Eb in *. exact (Rok i o o E ltac:(rewrite Eb; exact E) H Q).
    + destruct D as [E1' E1 _|a E1 E1' Ha _ _ _|a a' E1 E1' Ha Kp K|a E1 _ _ E1' _ _]; try congruence. assert (a' = o) as -> by congruence. rewrite K. exact (Rok i a o E1 E H Q).
  - intros i x E Z'. cbn [next r_t r_last] in *. destruct Qt as [(_ & Q)|(Z & _ & _)]; [unfold last_next, last_after in E; rewrite (Q i) in E; discriminate E|exact (Last0 (conj Z Z') _ _ E)].
Qed.

(** ** One that is within the limits *)
Lemma had_all h M n : Thist h M -> n <= M -> Had (h n).
Proof. intros H L i E. intros Q0. assert (Q : t_acc (h n) i = None) by (destruct i; exact Q0). apply E. rewrite (unaccepted _ _ _ _ _ _ n i H L Q). reflexivity. Qed.
Theorem enters h M : Thist h M -> (forall n, n <= M -> Few (h n) /\ t_now (h n) <= cp_ms ca /\ t_now (h n) <= cu_ms ca) -> (forall n, n <= M -> Still (h n)) \/ (5 <= c_drain ca /\ forall n, n <= M -> At0 (h n)) -> Chist (along h) M.
Proof.
  intros H Fe Qt. assert (St : cstart (along h 0)) by (split; auto; exact (Hist.hi_start _ _ _ _ H)).
  assert (A : forall n, n <= M -> Fact (along h n) /\ Plain (along h n) /\ forall m, m < n -> Cstep (along h m) (along h (S m))).
  { induction n as [|n IH]; intros L.
    - split; [exact (fact_start ca ph rd One Two _ St)|]. split; [split; [intros i o E; exfalso; pose proof (had_all h M 0 H L i) as Q; cbn [along r_t] in E; rewrite E in Q; apply Q; [discriminate|]; destruct i; exact (ts_acc _ (Hist.hi_start _ _ _ _ H) _)|discriminate]|intros; lia].
    - destruct (IH ltac:(lia)) as (F & P & Sm). pose proof (Hist.hi_step _ _ _ _ H n L) as Sn. destruct (Fe n ltac:(lia)) as (_ & N1 & N2). destruct (Fe (S n) L) as (Fw & _).
      destruct (within_step (along h n) (h (S n)) F P) as (W & P'); rewrite ?along_is; auto; [exact (had_all h M n H ltac:(lia))|destruct Qt as [Q|(L5 & Q)]; [left; split; apply Q; lia|right; split; [|split]; [apply Q; lia|apply Q; lia|exact L5]]|].
      assert (Cs : Cstep (along h n) (along h (S n))) by (cbn [along]; apply CsStep; [rewrite along_is; exact Sn|exact W]). split; [exact (fact_step _ _ _ _ _ _ One Two _ _ Cs F)|]. split; [exact P'|]. intros m Lm. destruct (Nat.eq_dec m n) as [->|N]; [exact Cs|apply Sm; lia]. }
  split; [exact St|]. intros n L. exact (proj2 (proj2 (A (S n) L)) n ltac:(lia)).
Qed.

(** ** The last state is enough *)
Definition SentUp (n n' : D.st) : Prop := forall o o', D.s_cur n = Some o -> D.s_cur n' = Some o' -> D.o_sent o = true -> D.o_sent o' = true.
Lemma sent_side cd n n' : D.side cd n n' -> SentUp n n'.
Proof. intros S o o' E E' H. destruct S; cbn [D.s_cur] in *; try discriminate E; try discriminate E'; try congruence; (injection E as <-; injection E' as <-; exact H) || (injection E as <-; injection E' as <-; reflexivity) || idtac. Qed.
Lemma sent_chunk cd n n' : NB.chunk cd n n' -> SentUp n n'.
Proof. intros S o o' E E' H. destruct S; cbn [D.s_cur] in *; try discriminate E'; injection E as <-; injection E' as <-; exact H. Qed.
Lemma sent_last cd n n' : NgxRefuse.last cd n n' -> SentUp n n'.
Proof. intros S o o' E E' _. destruct S; cbn [D.s_cur] in *; injection E' as <-; reflexivity. Qed.
Lemma sent_answer h b u n n' : D.answer h b u n n' -> SentUp n n'.
Proof. intros S o o' E E' _. destruct S; cbn [D.s_cur] in *; injection E' as <-; reflexivity. Qed.
Lemma sent_piece x u n n' : X.piece x u n n' -> SentUp n n'.
Proof. intros S o o' E E' H. destruct S; cbn [D.s_cur] in *; injection E as <-; injection E' as <-; first [exact H|reflexivity]. Qed.
Lemma sent_same n n' : D.s_cur n' = D.s_cur n -> SentUp n n'. Proof. intros E o o' A B H. congruence. Qed.
Lemma sent_pool cd host p p' : Y.pbody cd host p p' -> SentUp (X.p_n p) (X.p_n p').
Proof.
  intros [W _|n' C ->]; [|exact (sent_chunk _ _ _ C)]. destruct W as [s s' S _|n n' cs sr L N|n cs sr a b C Sh G Lt E|n n' cs sr S|n n' cs sr no x p k ca0 u h d m o l c fr mk N E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 f A|n n' cs sr N (m & r & A & _)|n n' cs sr no x p k ca0 u N E (m & r & A & _)|n n' cs sr no x p N (m & r & A & _)]; cbn [X.p_n].
  - destruct (NgxProxyLife.pstep_moves _ _ _ _ S) as [E|[Sd|h b u A|x u Pc]]; [apply sent_same; now rewrite E|exact (sent_side _ _ _ Sd)|exact (sent_answer _ _ _ _ _ A)|exact (sent_piece _ _ _ _ Pc)].
  - exact (sent_last _ _ _ L).
  - apply sent_same. reflexivity.
  - destruct S. intros oa ob Ea Eb Q. cbn [D.s_cur] in *. injection Ea as <-. discriminate Q.
  - destruct A; intros oa ob Ea Eb _; cbn [D.s_cur] in *; injection Eb as <-; reflexivity.
  - destruct A; intros oa ob Ea Eb _; cbn [D.s_cur] in *; injection Eb as <-; reflexivity.
  - destruct A; intros oa ob Ea Eb _; cbn [D.s_cur] in *; injection Eb as <-; reflexivity.
  - destruct A; intros oa ob Ea Eb _; cbn [D.s_cur] in *; injection Eb as <-; reflexivity.
Qed.
Lemma sent_origin cd n n' : NB.body_step cd n n' -> SentUp n n'.
Proof.
  intros [[S|L|a b C Sh G Lt Ea ->] _|S]; [|exact (sent_last _ _ _ L)|apply sent_same; reflexivity|exact (sent_chunk _ _ _ S)].
  destruct (NgxRefuse.origin_base _ _ _ S) as [Sd|(h & b & u & A)]; [exact (sent_side _ _ _ Sd)|exact (sent_answer _ _ _ _ _ A)].
Qed.
Lemma sent_step t t' i : Tstep t t' -> SentUp (back (t_w t) i) (back (t_w t') i).
Proof.
  intros S. destruct (t_or_w _ _ _ _ _ _ S) as [->|Q]; [apply sent_same; reflexivity|]. destruct Q as [k e ev _ _ _ _|k p' B _ _ _|c u o' _ B _]; [apply sent_same; destruct i; reflexivity| |]; destruct i as [j|d]; cbn [back]; try (apply sent_same; reflexivity); unfold side_o; cbn [o_px o_or].
  - destruct (Nat.eq_dec j k) as [->|N]; [|rewrite after_off by exact N; apply sent_same; reflexivity]. rewrite after_at. cbn [q_n]. exact (sent_pool _ _ _ _ B).
  - destruct (Nat.eq_dec d c) as [->|N]; [rewrite put_at; exact (sent_origin _ _ _ B)|rewrite put_off by exact N; apply sent_same; reflexivity].
Qed.
(** At the end: each client connection is below its last request, or its last
    request has no response yet; each connection to the origin is below its last
    attempt, or that attempt is running. *)
Record Ends_few (w : oworld) : Prop := mkEndsFew {
  ef_dn : forall i, S (kepts (back w i)) < cp_req ca \/ (kepts (back w i) < cp_req ca /\ forall o, D.s_cur (back w i) = Some o -> D.o_sent o = false);
  ef_up : forall d, asks w d < cu_req ca \/ (asks w d <= cu_req ca /\ exists k, X.tx_on (tx_of w k) = Some d); ef_room : len (m_cs (o_px w)) <= cu_room ca }.
Lemma filter_le {A : Type} (f : A -> bool) l : len (filter f l) <= len l. Proof. clear. induction l as [|a l IH]; cbn; [lia|]. destruct (f a); cbn; lia. Qed.
Lemma cs_grow w w' : Step w w' -> len (m_cs (o_px w)) <= len (m_cs (o_px w')).
Proof.
  intros S. destruct (moves_step _ _ _ _ _ _ S) as [_ Mc _ _]. unfold con_o in Mc. destruct (Nat.le_gt_cases (len (m_cs (o_px w))) (len (m_cs (o_px w')))) as [L|L]; [exact L|exfalso]. apply nth_error_Some in L. exact (Mc _ L (proj2 (nth_error_None _ _) (le_n _))).
Qed.
Lemma parks_le t W : len (parks t W) <= len (m_cs (o_px (t_w t))).
Proof. clear. unfold parks. pose proof (filter_le (parked t W) (seq 0 (len (m_cs (o_px (t_w t)))))) as Z. rewrite length_seq in Z. exact Z. Qed.
Theorem few_last h M : Thist h M -> Ends_few (t_w (h M)) -> forall n, n <= M -> Few (h n).
Proof.
  intros H E n L.
  assert (D : forall i, kepts (back (t_w (h n)) i) < kepts (back (t_w (h M)) i) \/ (kepts (back (t_w (h n)) i) = kepts (back (t_w (h M)) i) /\ forall o, D.s_cur (back (t_w (h n)) i) = Some o -> exists o', D.s_cur (back (t_w (h M)) i) = Some o' /\ (D.o_sent o = true -> D.o_sent o' = true))).
  { intros i. clear E. induction L as [|m L IH]; [right; split; [reflexivity|eauto]|].
    assert (H' : Thist h m) by (split; [exact (Hist.hi_start _ _ _ _ H)|intros j Lj; apply (Hist.hi_step _ _ _ _ H); lia]). specialize (IH H'). pose proof (Hist.hi_step _ _ _ _ H m ltac:(lia)) as S. destruct (t_deed _ _ _ _ _ _ i S) as [->|D]; [exact IH|]. pose proof (sent_step _ _ i S) as Su.
    destruct D as [E1' E1 Q|a E1 E1' _ _ _ Q|a a' E1 E1' _ _ Q|a E1 _ _ E1' _ Q]; rewrite Q.
    - destruct IH as [IH|(IH & B)]; [left; exact IH|right; split; [exact IH|]]. intros o Eo. destruct (B o Eo) as (x & Ex & _). congruence.
    - destruct IH as [IH|(IH & B)]; [left; exact IH|right; split; [exact IH|]]. intros o Eo. destruct (B o Eo) as (x & Ex & _). congruence.
    - destruct IH as [IH|(IH & B)]; [left; exact IH|right; split; [exact IH|]]. intros o Eo. destruct (B o Eo) as (x & Ex & So). exists a'. split; [exact E1'|]. intros Q1. apply (Su x a' Ex E1' (So Q1)).
    - left. destruct IH as [IH|(IH & _)]; lia. }
  assert (U : forall d, asks (t_w (h n)) d < asks (t_w (h M)) d \/ (asks (t_w (h n)) d = asks (t_w (h M)) d /\ forall k, X.tx_on (tx_of (t_w (h M)) k) = Some d -> X.tx_on (tx_of (t_w (h n)) k) = Some d)).
  { intros d. clear E D. induction L as [|m L IH]; [right; auto|]. assert (H' : Thist h m) by (split; [exact (Hist.hi_start _ _ _ _ H)|intros j Lj; apply (Hist.hi_step _ _ _ _ H); lia]). specialize (IH H').
    destruct (t_lent _ _ _ _ _ _ d (Hist.hi_step _ _ _ _ H m ltac:(lia))) as [Q _ B|Q _ _ _]; rewrite Q; destruct IH as [IH|(IH & C)]; try (left; lia). right. auto. }
  assert (R : len (m_cs (o_px (t_w (h n)))) <= len (m_cs (o_px (t_w (h M))))).
  { clear E D U. induction L as [|m L IH]; [lia|]. assert (H' : Thist h m) by (split; [exact (Hist.hi_start _ _ _ _ H)|intros j Lj; apply (Hist.hi_step _ _ _ _ H); lia]). specialize (IH H').
    destruct (t_or_w _ _ _ _ _ _ (Hist.hi_step _ _ _ _ H m ltac:(lia))) as [->|Q]; [exact IH|]. pose proof (cs_grow _ _ Q). lia. }
  destruct E as [E1 E2 E3]. split.
  - intros i. destruct (E1 i) as [Q|(Q & Sx)]; destruct (D i) as [Z|(Z & B)]; (split; [lia|]); intros o Eo So _; try lia. destruct (B o Eo) as (x & Ex & B'). pose proof (Sx x Ex) as Sf. rewrite (B' So) in Sf. discriminate Sf.
  - intros d (_ & F). destruct (E2 d) as [Q|(Q & k & K)]; destruct (U d) as [Z|(Z & B)]; try lia. destruct (F k (B k K)).
  - intros W. pose proof (parks_le (h n) W). lia.
Qed.

(** ** No time at all *)
Lemma now_grows h M n : Thist h M -> n <= M -> t_now (h n) <= t_now (h M).
Proof.
  intros H L. induction L as [|m L IH]; [lia|]. assert (H' : Thist h m) by (split; [exact (Hist.hi_start _ _ _ _ H)|intros j Lj; apply (Hist.hi_step _ _ _ _ H); lia]). specialize (IH H'). refine (Nat.le_trans _ _ _ IH _).
  pose proof (Hist.hi_step _ _ _ _ H m ltac:(lia)) as S. destruct S; cbn; auto; lia.
Qed.
(** The same but for the deadlines. *)
Definition with_ent (t : tworld) (E : slot -> option ent) : tworld := TW (t_l t) (t_now t) (t_clk t) (t_ph t) (t_acc t) (t_own t) E.
Definition Longest (t : tworld) (E : slot -> option ent) : Prop := forall q, match E q with Some e => has t q = Some (e_kind e) /\ e_due e = hi (e_kind e) | None => has t q = None end.
Lemma set_same E k : match E with Some e => k = Some (e_kind e) | None => k = None end -> set_to 0 E k = E.
Proof. destruct E as [e|]; intros ->; [|reflexivity]. cbn. now rewrite (proj2 (tkind_is _ _) eq_refl). Qed.
Lemma longest_next t t' E : Longest t E -> Longest t' (fun q => set_to 0 (E q) (has t' q)).
Proof.
  intros Lo q. specialize (Lo q). assert (Z : forall y, E q = Some y -> e_due y = hi (e_kind y)) by (intros y Ey; rewrite Ey in Lo; apply Lo). destruct (set_to 0 (E q) (has t' q)) as [e|] eqn:S.
  - split; [|exact (set_zero _ _ _ Z S)]. unfold set_to in S. destruct (has t' q) as [k|]; [|discriminate S]. destruct (E q) as [y|]; [destruct (tkind_eqb (e_kind y) k) eqn:B; [apply tkind_is in B; congruence|]|]; injection S as <-; reflexivity.
  - unfold set_to in S. destruct (has t' q) as [k|]; [|reflexivity]. destruct (E q) as [y|]; [destruct (tkind_eqb (e_kind y) k)|]; discriminate S.
Qed.
Lemma kinds_of t E : (forall q, Right t q) -> Longest t E -> forall q, match t_ent t q, E q with Some x, Some e => e_kind e = e_kind x | None, None => True | _, _ => False end.
Proof. intros R Lo q. specialize (R q). specialize (Lo q). unfold Right in R. destruct (t_ent t q) as [x|], (E q) as [e|]; try destruct R as (R & _); try destruct Lo as (Lo & _); try congruence; exact Logic.I. Qed.
Lemma same_has t t' : Tidy t -> Tidy t' -> (forall q, match t_ent t q, t_ent t' q with Some x, Some y => e_kind y = e_kind x | None, None => True | _, _ => False end) -> forall q, has t' q = has t q.
Proof. intros T T' K q. specialize (K q). pose proof (td_right _ T q) as R. pose proof (td_right _ T' q) as R'. unfold Right in R, R'. destruct (t_ent t q), (t_ent t' q); try contradiction; [destruct R as (-> & _), R' as (-> & _); now rewrite K|congruence]. Qed.
Lemma longest_same t t' E : Tidy t -> Tidy t' -> t_ent t' = t_ent t -> Longest t E -> Longest t' E.
Proof. intros T T' K Lo q. specialize (Lo q). rewrite (same_has t t' T T'); [exact Lo|]. intros p. rewrite K. destruct (t_ent t p); auto. Qed.
Lemma reset0 t t' E q : (forall W, t_clk t' W = 0) -> Reset (clk_at (with_ent t' E) q) (t_ent (with_ent t E) q) (has (with_ent t' E) q) (set_to 0 (E q) (has t' q)).
Proof. intros C. replace (clk_at (with_ent t' E) q) with 0 by (unfold clk_at; destruct (qowner _ q); [symmetry; apply C|reflexivity]). apply set_to_reset. Qed.
Lemma retime_step t t' E : Tidy t -> Tstep t t' -> t_now t = 0 -> t_now t' = 0 -> Longest t E -> exists E', Tstep (with_ent t E) (with_ent t' E') /\ Longest t' E'.
Proof.
  intros T S N N' Lo. pose proof (tidy_step _ _ _ _ _ _ S T) as T'. pose proof (kinds_of _ _ (td_right _ T) Lo) as Ks.
  assert (C0 : forall W, t_clk t W = 0) by (intros W; pose proof (td_clk _ T W); lia). assert (C1 : forall W, t_clk t' W = 0) by (intros W; pose proof (td_clk _ T' W); lia).
  destruct S as [l' S Q|W fire l' F t1 S On Ca Ob Fi En|W P|W i F t1 P Sv Nn U En|W P|W P Nn|W F t1 P En|n L|W P Nn|q e d Ee A L L'].
  - exists E. split; [exact (TsQuiet _ _ _ _ (with_ent t E) l' S Q)|exact (longest_same _ _ _ T T' eq_refl Lo)].
  - exists (fun q => set_to 0 (E q) (has t1 q)). split; [|exact (longest_next _ _ _ Lo)]. refine (TsWork _ _ _ _ (with_ent t E) W None l' (fun q => set_to 0 (E q) (has t1 q)) S On Ca _ _ _).
    + unfold Obeys in *. cbn [with_ent t_ph]. destruct (t_ph t W); try exact Ob. destruct Ob as [O1 O2 O3 O4 O5]. split; assumption.
    + destruct fire as [q|]; [|exact Fi]. destruct Fi as (e & (_ & Ee & Du & _) & _). exfalso. pose proof (td_right _ T q) as R. unfold Right in R. rewrite Ee in R. destruct R as (_ & _ & R & _). rewrite C0 in Du. pose proof (lo_least (e_kind e)). unfold lazy_ms in *. lia.
    + intros q. exact (reset0 t t1 E q C1).
  - exists E. split; [exact (TsStart _ _ _ _ (with_ent t E) W P)|exact (longest_same _ _ _ T T' eq_refl Lo)].
  - exists (fun q => set_to 0 (E q) (has t1 q)). split; [|exact (longest_next _ _ _ Lo)]. refine (TsAccept _ _ _ _ (with_ent t E) W i (fun q => set_to 0 (E q) (has t1 q)) P Sv Nn U _). intros q. exact (reset0 t t1 E q C1).
  - exists E. split; [exact (TsQuit _ _ _ _ (with_ent t E) W P)|exact (longest_same _ _ _ T T' eq_refl Lo)].
  - exists E. split; [|exact (longest_same _ _ _ T T' eq_refl Lo)]. apply (TsExit _ _ _ _ (with_ent t E) W P). intros q O. specialize (Ks q). rewrite (Nn q O) in Ks. cbn [with_ent t_ent]. destruct (E q); [contradiction|reflexivity].
  - exists (fun q => set_to 0 (E q) (has t1 q)). split; [|exact (longest_next _ _ _ Lo)]. refine (TsDie _ _ _ _ (with_ent t E) W (fun q => set_to 0 (E q) (has t1 q)) P _). intros q. exact (reset0 t t1 E q C1).
  - exists E. split; [exact (TsTick _ _ _ _ (with_ent t E) n L)|exact (longest_same _ _ _ T T' eq_refl Lo)].
  - exists E. split; [|exact (longest_same _ _ _ T T' eq_refl Lo)]. apply (TsClock _ _ _ _ (with_ent t E) W P). intros q e O Ee. cbn [with_ent t_ent t_clk t_ph] in *. specialize (Ks q). pose proof (Lo q) as Lq. rewrite Ee in Ks, Lq. destruct (t_ent t q) as [x|] eqn:Ex; [|contradiction]. destruct (Nn q x O Ex) as (_ & I).
    rewrite C0, (proj2 Lq), Ks. split; [|exact I]. pose proof (lo_least (e_kind x)). pose proof (lo_hi (e_kind x)). lia.
  - exists E. split.
    + pose proof (TsTick rd cd1 cd2 hostv (with_ent t E) (t_now t) (le_n _)) as Z. exact Z.
    + intros p. rewrite (same_has t _ T T'); [exact (Lo p)|]. intros r. cbn [t_ent]. destruct (slot_eqb r q) eqn:B; unfold set_e; rewrite B; [apply slot_is in B as ->; rewrite Ee; reflexivity|destruct (t_ent t r); auto].
Qed.
Lemma longest0 t E : t_now t = 0 -> Tidy t -> Longest t E -> At0 (with_ent t E).
Proof. intros N T Lo. split; [exact N|]. split; [intros W; pose proof (td_clk _ T W); cbn; lia|]. intros q e Ee. cbn [with_ent t_ent] in Ee. specialize (Lo q). rewrite Ee in Lo. apply Lo. Qed.
Theorem retime h M : Thist h M -> t_now (h M) = 0 -> exists g, Thist g M /\ forall n, n <= M -> At0 (g n) /\ exists E, g n = with_ent (h n) E.
Proof.
  intros H N. enough (Q : forall n, n <= M -> exists g, Thist g n /\ (exists E, g n = with_ent (h n) E /\ Longest (h n) E) /\ forall m, m <= n -> At0 (g m) /\ exists E, g m = with_ent (h m) E) by (destruct (Q M (le_n M)) as (g & G & _ & A); eauto).
  induction n as [|n IH]; intros L.
  - assert (Lo : Longest (h 0) (fun _ => None)) by (intros q; pose proof (td_right _ (tidy_all _ _ _ _ _ _ 0 H L) q) as R; unfold Right in R; rewrite (ts_ent _ (Hist.hi_start _ _ _ _ H)) in R; exact R).
    pose proof (now_grows _ _ _ H L) as Nw. exists (fun _ => with_ent (h 0) (fun _ => None)). split; [split; [destruct (Hist.hi_start _ _ _ _ H); split; auto|intros; lia]|]. split; [eauto|]. intros m Lm. replace m with 0 by lia. split; [apply longest0; [lia|exact (tidy_all _ _ _ _ _ _ 0 H L)|exact Lo]|eauto].
  - destruct (IH ltac:(lia)) as (g & G & (E & Eg & Lo) & A). pose proof (now_grows _ _ _ H L) as N1. pose proof (now_grows _ _ n H ltac:(lia)) as N0.
    destruct (retime_step _ _ E (tidy_all _ _ _ _ _ _ n H ltac:(lia)) (Hist.hi_step _ _ _ _ H n L) ltac:(lia) ltac:(lia) Lo) as (E' & S' & Lo').
    exists (fun m => if m <=? n then g m else with_ent (h m) E'). assert (Z : (S n <=? n) = false) by (apply Nat.leb_gt; lia). split; [split; [exact (Hist.hi_start _ _ _ _ G)|]|split].
    + intros m Lm. rewrite (proj2 (Nat.leb_le m n)) by lia. destruct (Nat.eq_dec m n) as [->|Ne]; [rewrite Z, Eg; exact S'|]. rewrite (proj2 (Nat.leb_le (S m) n)) by lia. apply (Hist.hi_step _ _ _ _ G). lia.
    + rewrite Z. eauto.
    + intros m Lm. destruct (Nat.leb_spec m n) as [Le|Gt]; [exact (A m Le)|]. replace m with (S n) by lia. split; [apply longest0; [lia|exact (tidy_all _ _ _ _ _ _ (S n) H L)|exact Lo']|eauto].
Qed.

(** ** With the limits *)
Definition CReach (c : cworld) : Prop := exists h M, Chist h M /\ h M = c.
Lemma creach_one c c' : CReach c -> Cstep c c' -> CReach c'.
Proof.
  intros (h & M & [I G] & <-) S. exists (fun m => if m <=? M then h m else c'), (Datatypes.S M). assert (Z : (Datatypes.S M <=? M) = false) by (apply Nat.leb_gt; lia). split; [|now rewrite Z]. split; [exact I|]. intros n L. rewrite (proj2 (Nat.leb_le n M)) by lia. destruct (Nat.eq_dec n M) as [->|N]; [rewrite Z; exact S|]. rewrite (proj2 (Nat.leb_le (Datatypes.S n) M)) by lia. apply G. lia.
Qed.
Lemma few_ent t E : Few t -> Few (with_ent t E). Proof. intros [A B C]. split; assumption. Qed.
Theorem few_enters h M : Thist h M -> t_now (h M) = 0 -> (forall n, n <= M -> Few (h n)) -> 5 <= c_drain ca -> exists g, Chist g M /\ forall n, n <= M -> At0 (r_t (g n)) /\ exists E, r_t (g n) = with_ent (h n) E.
Proof.
  intros H N Fe L5. destruct (retime _ _ H N) as (g & G & A). exists (along g). split; [|intros n L; rewrite along_is; exact (A n L)]. apply enters; [exact G| |right; split; [exact L5|intros n L; exact (proj1 (A n L))]].
  intros n L. destruct (A n L) as ((Z & _) & (E & Eg)). split; [rewrite Eg; exact (few_ent _ _ (Fe n L))|lia].
Qed.
Theorem old_enters h M : lhist rd cd1 cd2 hostv h M -> (forall i, S (kepts (back (l_w (h M)) i)) < cp_req ca \/ (kepts (back (l_w (h M)) i) < cp_req ca /\ forall o, D.s_cur (back (l_w (h M)) i) = Some o -> D.o_sent o = false)) ->
  (forall d, asks (l_w (h M)) d < cu_req ca \/ (asks (l_w (h M)) d <= cu_req ca /\ exists k, X.tx_on (tx_of (l_w (h M)) k) = Some d)) -> len (m_cs (o_px (l_w (h M)))) <= cu_room ca -> 5 <= c_drain ca ->
  exists g N f, Chist g N /\ f M = N /\ (forall i j, i <= j -> j <= M -> f i <= f j) /\ forall n, n <= M -> t_l (r_t (g (f n))) = with_log (h n) (map plain (l_log (h n))) /\ Steady (r_t (g (f n))) /\ At0 (r_t (g (f n))).
Proof.
  intros H A B C L5. destruct (timeless _ _ _ _ _ _ H) as (g & N & f & G & Fm & Mo & Z). destruct (Z M (le_n M)) as (El & _ & (Nw & _)). rewrite Fm in El, Nw.
  destruct (few_enters g N G Nw) as (c & Cc & Q); [apply (few_last _ _ G); split; unfold t_w; rewrite El; assumption|exact L5|]. exists c, N, f. split; [exact Cc|]. split; [exact Fm|]. split; [exact Mo|]. intros n L. destruct (Z n L) as (E1 & S1 & _). assert (Lf : f n <= N) by (rewrite <- Fm; apply Mo; lia). destruct (Q _ Lf) as (Z0 & E & Eg).
  split; [rewrite Eg; exact E1|]. split; [|exact Z0]. pose proof (tidy_all _ _ _ _ _ _ (f n) (cap_under _ _ _ _ _ _ _ _ Cc) Lf) as T. cbv beta in T. rewrite Eg in *. destruct S1 as [_ S2 S3 S4 S5 S6]. split; assumption.
Qed.
End WORLD.
