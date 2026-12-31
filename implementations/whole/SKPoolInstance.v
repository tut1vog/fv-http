(** SK-II-B2. The two actual deliveries in the shared-connection witness. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes HFClientConn.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import Facts CommFacts.
From DMCommon Require Hist.
From DMNginx Require Import NgxSide NgxFacts NgxNormal.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts NgxProxyOctets.
From DMJoint Require Import PairRun PairTwo RespAgree.
From IVPair Require Import PoolView PoolWorld PoolLoans ConnDrawn.
From IVPair Require PoolTwo WholeWit TakenFrom.
From IVWhole Require Import SKPool.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** A final-response read at any prefix remains in the same response
    record, even when a later step fills in its end. *)
Definition ReadAt u q m := exists r, In r (u_rd u) /\ r_fin r = true /\
  Holds u r q /\ r_for r = m.
Definition Keeps u v := forall q m, ReadAt u q m -> ReadAt v q m.
Lemma kept u v : u_used u <= u_used v -> More (u_rd u) (u_rd v) -> Keeps u v.
Proof.
  intros L M q m (r & I & F & (B & E) & R).
  exists r. split; [exact (DMCommon.Facts.more_in _ _ _ M I)|]. split; [exact F|].
  split; [split; [exact B|]|exact R]. unfold rd_to in *. destruct (r_end r); lia.
Qed.
Lemma finished u v : u_used u <= u_used v ->
  u_rd v = fin_at (u_rd u) (u_used v) -> Keeps u v.
Proof.
  intros L V q m (r & I & F & (B & E) & R).
  destruct (last_split (u_rd u)) as [U|(l & x & U)]; [rewrite U in I; contradiction|].
  rewrite U, fin_snoc in V. rewrite U, in_app_iff in I.
  destruct I as [I|[<-|[]]].
  - exists r. split; [rewrite V; apply in_or_app; auto|]. split; [exact F|].
    split; [split; [exact B|]|exact R]. unfold rd_to in *. destruct (r_end r); lia.
  - eexists. split; [rewrite V; apply in_or_app; right; left; reflexivity|].
    split; [exact F|]. split; [split; [exact B|]|exact R].
    unfold rd_to in *. cbn [r_end]. destruct (r_end x); cbn; lia.
Qed.
Definition KeptReads cs cs' := forall c u, nth_error cs c = Some u ->
  exists v, nth_error cs' c = Some v /\ Keeps u v.
Lemma kept_set cs c u v : nth_error cs c = Some u -> Keeps u v ->
  KeptReads cs (setn c v cs).
Proof.
  intros E K j w W. destruct (Nat.eq_dec j c) as [->|N].
  - assert (w = u) as -> by congruence. exists v. split; [eapply setn_at; exact E|exact K].
  - exists w. rewrite setn_off by exact N. split; [exact W|now intros q m].
Qed.
Lemma kept_step cd host p p' : pstep cd host p p' -> KeptReads (p_cs p) (p_cs p').
Proof.
  intros P. destruct P; cbn [p_cs];
    try (intros j w W; exists w; split; [exact W|now intros q m]).
  { intros j w W. exists w. split; [exact (more_nth _ _ _ _ (more_app _ _) W)|now intros q m]. }
  all: eapply kept_set; [eassumption|].
  all: try (apply kept; [cbn; lia|first [apply more_refl|apply more_app]]).
  all: try (apply finished; [cbn; lia|reflexivity]).
  - destruct (over f'); [apply finished|apply kept]; cbn; auto using more_refl; lia.
  - apply finished; cbn; [lia|now rewrite Nat.add_0_r].
Qed.

Section WORLD.
Variables (cc : nat -> ccfg) (cd co : code) (host : bytes)
  (h : nat -> world) (M : nat).
Hypothesis H : phist_w cc cd co host h M.

Lemma at_end n c u q m : n <= M -> nth_error (m_cs (w_px (h n))) c = Some u ->
  ReadAt u q m -> exists v, nth_error (m_cs (w_px (h M))) c = Some v /\ ReadAt v q m.
Proof.
  intros L E A.
  (* Carry the read forward one world step at a time. *)
  assert (Move : forall j, n <= j -> j <= M ->
      exists v, nth_error (m_cs (w_px (h j))) c = Some v /\ ReadAt v q m).
  { intros j B. induction B as [|j B IH]; intros J; [eauto|].
    destruct (IH ltac:(lia)) as (w & W & R).
    destruct (px_step _ _ _ _ _ _ (Hist.hi_step _ _ _ _ H j J)) as [->|(k & p & P & _ & ->)]; [eauto|].
    destruct (kept_step _ _ _ _ P c w W) as (v & V & K).
    exists v. split; [exact V|exact (K _ _ R)]. }
  exact (Move M L (le_n M)).
Qed.

Theorem up_from_end c v : nth_error (m_cs (w_px (h M))) c = Some v ->
  (forall q m, ReadAt v q m -> Answers (h M) c q m) -> UpAgree h M c.
Proof.
  intros V Check n u r q B U I F R.
  destruct (at_end n c u q (r_for r) B U) as (w & W & A); [exists r; auto|].
  assert (w = v) as -> by congruence. now apply Check.
Qed.
End WORLD.

(** Every first response with an upstream source and a non-CR status
    octet at offset 9 has an actual dependency at that position. *)
Definition output s k := texts (s_resp (q_n (m_cl s k))).
Definition SourceAt s k c m := In (0,Some (c,m)) (q_src (m_cl s k)).

Lemma px_case cc cd co host w w' k :
  pstep_w cc cd co host w w' ->
  m_cl (w_px w') k = m_cl (w_px w) k \/
  (pstep cd (ReqLineStep.zs host) (as_one (w_px w) k) (as_one (w_px w') k) /\
   Alone (w_px w) k (as_one (w_px w') k) /\
   w_px w' = after (w_px w) k (as_one (w_px w') k)).
Proof.
  intros S. destruct (px_step _ _ _ _ _ _ S) as [->|(j & p & P & A & E)]; [now left|].
  destruct (Nat.eq_dec k j) as [->|N]; [right|left; rewrite E; now apply after_j].
  assert (Q : as_one (w_px w') j = p).
  { rewrite E. unfold as_one, after. cbn. rewrite Nat.eqb_refl. destruct p; reflexivity. }
  rewrite Q. auto.
Qed.

Lemma took_later cd host h n M k p c q : n <= M ->
  Took cd host h n k p c q -> Took cd host h M k p c q.
Proof.
  intros B (j & b & t & i & y & f & d & L & A).
  exists j,b,t,i,y,f,d. split; [lia|exact A].
Qed.

Theorem status_source cc cd co host h M k c m :
  phist_w cc cd co host h M -> SourceAt (w_px (h M)) k c m ->
  nth_error (output (w_px (h M)) k) 9 <> Some CR ->
  exists q, Took cd host h M k 9 c q.
Proof.
  induction M as [|M IH]; intros H I N.
  - unfold SourceAt in I. rewrite (sw_px _ (Hist.hi_start _ _ _ _ H)) in I. contradiction.
  - assert (G : phist_w cc cd co host h M) by (eapply Hist.hist_front; [|exact H]; lia).
    assert (Earlier : SourceAt (w_px (h M)) k c m ->
        More (output (w_px (h M)) k) (output (w_px (h (S M))) k) ->
        exists q, Took cd host h (S M) k 9 c q).
    { intros A B. destruct (IH G A) as (q & T0).
      - intros X. apply N. exact (more_nth _ _ _ _ B X).
      - exists q. eapply took_later; [|exact T0]; lia. }
    destruct (px_case _ _ _ _ _ _ k (Hist.hi_step _ _ _ _ H M (le_n _))) as [E|(P & A & E)].
    + apply Earlier; [unfold SourceAt in *; now rewrite E in I|unfold output; rewrite E; apply more_refl].
    + assert (D : {SourceAt (w_px (h M)) k c m} + {~ SourceAt (w_px (h M)) k c m}).
      { unfold SourceAt. apply in_dec. decide equality; decide equality; decide equality; decide equality. }
      destruct D as [Old|New].
      * apply Earlier; [exact Old|]. destruct (T.wrote_all _ _ _ _ P) as (u & b & t & W).
        exists (T.plain t). exact (T.wrote_text _ _ _ _ _ _ W).
      * destruct (T.fresh_head _ _ _ _ _ _ _ P New I) as (L & b & t & W & F).
        cbn [as_one p_n] in L.
        assert (Z : s_resp (q_n (m_cl (w_px (h M)) k)) = []) by (apply length_zero_iff_nil; symmetry; exact L).
        destruct F as [(y & d & At)|At].
        -- exists (b+d),M,b,t,9,y,(T.Copy d),d.
           repeat (split; [first [exact P|exact A|exact E|exact W|exact At|apply le_n]|]).
           rewrite Z. split; [reflexivity|]. split; [exact At|]. split; [left; reflexivity|reflexivity].
        -- exfalso. apply N. pose proof (T.wrote_text _ _ _ _ _ _ W) as V.
           cbn [as_one p_n] in V. unfold output. rewrite V,Z.
           change (nth_error (T.plain t) 9 = Some CR).
           unfold T.plain. rewrite nth_error_map, At. reflexivity.
Qed.

(** SK41. All positions, not just the witnessed status octet. *)
Lemma one_read cfg w k t z bs :
  w_ev w k = t -> w_cl w k = WholeWit.kof t ->
  C.taken_of t = [(0,0,z,true)] -> c_wait (WholeWit.kof t) = [] ->
  s_resp (q_n (m_cl (w_px w) k)) = [OutEv 0 true bs Whole] ->
  DownAgree cfg w k.
Proof.
  intros V K T0 W E i p j e (d & a & b & g & f & _ & _ & Pair) _ J.
  rewrite E in J. destruct j as [|[|j]]; try discriminate J. injection J as <-.
  cbn [C.client_facts] in Pair.
  destruct Pair as [(x & y & fin & Q)|(_ & _ & x & y & gr & fin & q & os & v & minor & st0 & rs & fs & x1 & Q & _)].
  - rewrite V,T0 in Q. destruct d as [|[|d]]; try discriminate Q. now injection Q as <-.
  - rewrite K,W in Q. discriminate.
Qed.

(** SK42. Check all the terminal rows against the actual origin list. *)
Lemma first_up cc h M :
  phist_w cc cdp cdr hostb h M -> m_cs (w_px (h M)) = [PoolTwo.first_] ->
  s_resp (w_or (h M) 0) = [OutEv 0 true wdown Whole] -> UpAgree h M 0.
Proof.
  intros H U O. apply (up_from_end _ _ _ _ _ _ H 0 PoolTwo.first_); [rewrite U; reflexivity|].
  intros q m (r & [<-|[]] & _ & B & <-).
  unfold Answers, In_resp. rewrite O.
  split; [split; [apply le_n|exact B]|eexists; split; reflexivity].
Qed.
Lemma both_up cc h M :
  phist_w cc cdp cdr hostb h M -> m_cs (w_px (h M)) = [PoolTwo.both PoolTwo.a2'] ->
  s_resp (w_or (h M) 0) = [OutEv 0 true wdown Whole; OutEv 1 true wtext Whole] ->
  UpAgree h M 0.
Proof.
  intros H U O. apply (up_from_end _ _ _ _ _ _ H 0 (PoolTwo.both PoolTwo.a2')); [rewrite U; reflexivity|].
  intros q m (r & [<-|[<-|[]]] & _ & B & <-); unfold Answers, In_resp; rewrite O.
  - split; [split; [cbn; lia|exact B]|eexists; split; reflexivity].
  - split; [split; [apply le_n|exact B]|eexists; split; reflexivity].
Qed.

(** SK43. The guarantee concerns every used position with a source in
    the write. Offset 9 separately ensures that this domain is inhabited. *)
Definition OriginFor w k q m :=
  Answers w 0 q m /\
  exists u a, nth_error (m_cs (w_px w)) 0 = Some u /\
    nth_error (u_att u) m = Some a /\ a_no a = 0 /\
    Asked (ReqLineStep.zs hostb) (q_n (m_cl (w_px w) k)) 0 (a_text a).

Definition Correct cfg h n k := forall i p c q,
  Used cfg (h n) k i p -> Took cdp hostb h n k p c q ->
  i = 0 /\ c = 0 /\ OriginFor (h n) k q k.

Definition StatusDelivery cfg h M k m :=
  exists q, Used cfg (h M) k 0 9 /\ Took cdp hostb h M k 9 0 q /\
    OriginFor (h M) k q m.

Lemma contributes cfg h M k m : StatusDelivery cfg h M k m ->
  Contributes (fun _ => cfg) cdp hostb h M k 0 0 m.
Proof.
  intros (q & U & T0 & (I & _) & _). exists 9,q. auto.
Qed.

(** The terminal loan list identifies the attempt even for an earlier
    observation. No assumption about which source was chosen. *)
Lemma all_positions cfg h M L n k :
  phist_w (fun _ => cfg) cdp cdr hostb h M ->
  lrun cdp (ReqLineStep.zs hostb) (w_px (h M)) L ->
  m_cs (w_px (h M)) = [PoolTwo.both PoolTwo.a2'] ->
  loans 0 L = [(0,0);(1,0)] ->
  n <= M -> DownAgree cfg (h n) k -> UpAgree h n 0 -> Correct cfg h n k.
Proof.
  intros H R Cs Loans B D U i p c q Use T0.
  pose proof (Hist.hist_front _ _ _ _ _ B H) as G.
  destruct (world_loans _ _ _ _ _ _ G) as (L' & R' & _).
  assert (Only : forall j u, j <= M -> nth_error (m_cs (w_px (h j))) c = Some u -> c = 0).
  { intros j u J E. destruct (onward _ _ _ _ _ _ H j J) as [X _ _ _].
    destruct (X _ _ E) as (v & V & _). rewrite Cs in V.
    destruct c as [|[|c]]; [reflexivity|discriminate|discriminate]. }
  assert (Up : UpAgree h n c).
  { intros j u r z J E. pose proof (Only j u ltac:(lia) E) as C0. subst c.
    exact (U j u r z J E). }
  destruct (delivered_for _ _ _ _ _ _ G _ R' k i p c q D Up Use T0)
    as (m & A & Loan & u & a & V & At & No & Ask).
  pose proof (Only n u B V) as C0. subst c.
  pose proof (retained _ _ _ _ _ _ H _ _ _ _ _ _ B R' R Loan) as Q.
  rewrite Loans in Q.
  assert (m = k /\ i = 0) as [-> ->].
  { destruct m as [|[|[|m]]]; try discriminate Q; injection Q; auto. }
  split; [reflexivity|]. split; [reflexivity|]. split; [exact A|].
  exists u,a. auto.
Qed.

Lemma status_delivery cfg h n k : Correct cfg h n k ->
  Used cfg (h n) k 0 9 -> (exists q, Took cdp hostb h n k 9 0 q) ->
  StatusDelivery cfg h n k k.
Proof.
  intros All U (q & A). exists q. split; [exact U|]. split; [exact A|].
  exact (proj2 (proj2 (All _ _ _ _ U A))).
Qed.

(** SK44. A shared response would identify two different clients.
    Prove the exclusion at the end and across the actual close. *)
Definition UsesResponse cfg h M k m :=
  Contributes (fun _ => cfg) cdp hostb h M k 0 0 m.

Theorem shared_delivery ro lv :
  let cfg := WholeWit.cw ro lv in
  exists h M b n L,
    phist_w (fun _ => cfg) cdp cdr hostb h M /\
    b < n /\ n <= M /\
    s_shut (q_n (m_cl (w_px (h b)) 0)) = false /\
    s_shut (q_n (m_cl (w_px (h n)) 0)) = true /\ w_ev (h n) 1 = [] /\
    m_cs (w_px (h n)) = [PoolTwo.first_] /\ u_open PoolTwo.first_ = true /\
    PoolTwo.Twice_used (h M) PoolTwo.tB /\
    lrun cdp (ReqLineStep.zs hostb) (w_px (h M)) L /\ loans 0 L = [(0,0);(1,0)] /\
    DownAgree cfg (h b) 0 /\ UpAgree h b 0 /\
    DownAgree cfg (h M) 0 /\ DownAgree cfg (h M) 1 /\ UpAgree h M 0 /\
    Correct cfg h b 0 /\ Correct cfg h M 0 /\ Correct cfg h M 1 /\
    StatusDelivery cfg h b 0 0 /\ StatusDelivery cfg h M 0 0 /\ StatusDelivery cfg h M 1 1 /\
    UsesResponse cfg h b 0 0 /\ UsesResponse cfg h M 0 0 /\ UsesResponse cfg h M 1 1 /\
    (forall m, UsesResponse cfg h M 0 m -> ~ UsesResponse cfg h M 1 m) /\
    (forall m, UsesResponse cfg h b 0 m -> ~ UsesResponse cfg h M 1 m).
Proof.
  intros cfg.
  destruct (two_reads_detailed ro lv) as
    (h & M & n & L & H & Snap & B & Idle & Shut & Cs & Op & Twice & R & Loans & U0 & U1).
  destruct Snap as ((b & Lt & (Ev & Cl & Resp & Src) & Open & Conn & Or)
    & (Ev0 & Cl0 & Resp0 & _) & Cl1 & Resp1 & Or1).
  pose proof (PoolTwo.tu_second _ _ Twice) as (_ & _ & Ev1).
  assert (Le : b <= M) by lia.
  pose proof (Hist.hist_front _ _ _ _ _ Le H) as G.
  assert (D : DownAgree cfg (h b) 0) by
    (eapply one_read; [exact Ev|exact Cl|reflexivity|reflexivity|exact Resp]).
  assert (D0 : DownAgree cfg (h M) 0) by
    (eapply one_read; [exact Ev0|exact Cl0|reflexivity|reflexivity|exact Resp0]).
  assert (D1 : DownAgree cfg (h M) 1) by
    (eapply one_read; [exact Ev1|exact Cl1|reflexivity|reflexivity|exact Resp1]).
  pose proof (first_up _ _ _ G Conn Or) as Up.
  pose proof (both_up _ _ _ H (PoolTwo.tu_conn _ _ Twice) Or1) as Up1.
  assert (Ub : Used cfg (h b) 0 0 9).
  { unfold Used in *. rewrite Ev,Cl. rewrite Ev0,Cl0 in U0. exact U0. }
  assert (Tb : exists q, Took cdp hostb h b 0 9 0 q).
  { apply (status_source _ _ _ _ _ _ 0 0 0 G).
    - unfold SourceAt. rewrite Src. now left.
    - unfold output. rewrite Resp. discriminate. }
  assert (T0 : exists q, Took cdp hostb h M 0 9 0 q).
  { destruct Tb as (q & A). exists q. exact (took_later _ _ _ _ _ _ _ _ _ Le A). }
  assert (T1 : exists q, Took cdp hostb h M 1 9 0 q).
  { apply (status_source _ _ _ _ _ _ 1 0 1 H).
    - unfold SourceAt. rewrite (PoolTwo.tu_src _ _ Twice). now left.
    - unfold output. rewrite Resp1. discriminate. }
  pose proof (PoolTwo.tu_conn _ _ Twice) as EndCs.
  pose proof (all_positions cfg h M L b 0 H R EndCs Loans Le D Up) as Ab.
  pose proof (all_positions cfg h M L M 0 H R EndCs Loans (le_n M) D0 Up1) as A0.
  pose proof (all_positions cfg h M L M 1 H R EndCs Loans (le_n M) D1 Up1) as A1.
  pose proof (status_delivery _ _ _ _ Ab Ub Tb) as Sb.
  pose proof (status_delivery _ _ _ _ A0 U0 T0) as S0.
  pose proof (status_delivery _ _ _ _ A1 U1 T1) as S1.
  pose proof (contributes _ _ _ _ _ Sb) as Cb.
  pose proof (contributes _ _ _ _ _ S0) as C0.
  pose proof (contributes _ _ _ _ _ S1) as C1.
  exists h,M,b,n,L. repeat (split; [assumption|]).
  split; intros m X Y.
  - destruct (isolation _ _ _ _ _ _ H _ R 0 0 1 0 0 m D0 D1 Up1 X Y) as (E & _).
    discriminate E.
  - destruct (across_close _ _ _ _ _ _ _ 0 0 1 0 0 m Le G H D Up D1 Up1 X Y) as (E & _).
    discriminate E.
Qed.
