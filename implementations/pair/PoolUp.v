(** * IV1409, IV1410 (file PoolUp): a connection of the pool, whoever uses it

    Of [PoolWorld].  Connection [c] of the pool has the proxy at one end and
    an origin at the other.  Its requests were made for any of the clients,
    one after the other; which of them, is not asked here.

    - [half_within] (IV1409): what was read of a response that is not read to
      its end is no more than there is of it, also after the connection was
      closed;
    - [up_server], [up_asking], [up_reading]: the connection is one that
      [OneLine] speaks of;
    - [up_part] (IV1410): so at every moment it is an execution of the
      interface of SD 2.1, and SD 2.1 finds no desync in it.

    So the safety of a connection with one client behind it, as [PartNgx] has
    it, is here that of a connection with any number of them.  [Keeps_part]
    is a premise on the texts, for each connection.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require NgxPassed.
From FvHttp Require TRRelay TRLinks TRMade1 TRPart1 QARead.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser FwdSer ReqFwd Pair ReqFwdSp Response RRole HFContext HFOctets HFServerRead HFClientRead HFPersist HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyOctets.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead PairFacts PairSD.
From IVDelta Require Import DeltaSerial.
From IVPair Require Import PairLined ClientTexts ClientRun GoodText ClientOwn OverText PageAfter PartRun PartSeen PartFull PartText PartHeld PoolView PoolPick PoolMade PoolSides PoolWorld PoolLinked PoolRows OneLine OneEnd OneRead.
From IVPair Require ClientOwn OverNgx.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.
Module XO := DMNgxProxy.NgxProxyOctets.
Module XF := DMNgxProxy.NgxProxyFacts.

(** How many were read to their end. *)
Definition ended (l : list X.rd) : nat := match rev l with r :: _ => match X.r_end r with None => pred (len l) | Some _ => len l end | [] => 0 end.
Lemma ended_snoc l r : ended (l ++ [r]) = match X.r_end r with None => len l | Some _ => S (len l) end.
Proof. unfold ended. rewrite rev_app_distr. cbn [rev app]. rewrite length_app, Nat.add_comm. reflexivity. Qed.
Lemma ended_is l i r : (forall i r, nth_error l i = Some r -> X.r_end r = None -> S i = len l) -> nth_error l i = Some r -> (X.r_end r <> None <-> i < ended l) /\ i <= ended l.
Proof.
  intros La E. destruct (XF.last_split l) as [->|(a & x & ->)]; [destruct i; discriminate E|]. rewrite ended_snoc. assert (Li : i < len (a ++ [x])) by (apply nth_error_Some; congruence). rewrite length_app in *. cbn in Li.
  assert (La' := La i r E). cbn in La'. destruct (Nat.eq_dec i (len a)) as [->|Ne].
  - rewrite nth_error_app2, Nat.sub_diag in E by lia. injection E as ->. destruct (X.r_end r); split; try lia; split; intros; try lia; try discriminate; congruence.
  - assert (X.r_end r <> None) by (intros Z; specialize (La' Z); lia). destruct (X.r_end x); split; try lia; split; intros; auto; lia.
Qed.
Lemma ended_len l : ended l <= len l. Proof. destruct (XF.last_split l) as [->|(a & x & ->)]; [apply le_n|]. rewrite ended_snoc, length_app. cbn. destruct (X.r_end x); lia. Qed.

Lemma forall2_there {A B} (P : A -> B -> Prop) l m : Forall2 P l m -> forall i x, nth_error l i = Some x -> exists y, nth_error m i = Some y /\ P x y.
Proof. induction 1 as [|a b l m Q _ IH]; intros [|i] x N; try discriminate N; [injection N as <-; exists b; auto|exact (IH _ _ N)]. Qed.
(** One text is made of one request. *)
Lemma made_one hostv p a q q' : MadeOf hostv p a q -> MadeOf hostv p a q' -> q = q'.
Proof.
  intros [(l & m0 & t & fs & lo & A1 & A2 & A3 & A4 & A5 & A6) _] [(l' & m' & t' & fs' & lo' & B1 & B2 & B3 & B4 & B5 & B6) _]. rewrite A1 in B1. injection B1 as <-. rewrite (shown_one _ _ _ A2 B2) in B3, B4. rewrite A3 in B3. rewrite A4 in B4. apply (f_equal D.zoct) in B3, B4. rewrite !zoct_zs in B3, B4. subst m' t'. cbv zeta in *. rewrite A6, B6.
  assert (fs = fs') as <-; [|reflexivity]. rewrite A5 in B5. clear - B5. revert fs' B5. induction fs as [|[n v] fs IH]; intros [|[n' v'] fs'] E; try discriminate E; [reflexivity|]. cbn in E. injection E as E1 E2 E. apply (f_equal D.zoct) in E1, E2. rewrite !zoct_zs in E1, E2. subst. f_equal. exact (IH _ E).
Qed.
Lemma made_calls hostv p a q l : MadeOf hostv p a q -> nth_error (D.s_lives (X.p_n p)) (X.a_no a) = Some l -> InDomain hostv (D.l_end l) -> req_method q <> s_CONNECT.
Proof.
  intros [(l' & m0 & t & fs & lo & A1 & A2 & A3 & _ & _ & A6) _] E (m1 & t1 & fs1 & (l1 & Ln1 & Lm1 & _) & _ & _ & Okk). cbv zeta in A6. assert (l' = l) as -> by congruence. rewrite (shown_one _ _ _ A2 Ln1), A3 in Lm1. apply (f_equal D.zoct) in Lm1. rewrite !zoct_zs in Lm1. subst m1. rewrite A6. cbn [req_method made]. pose proof (FvHttp.NgxPassed.pa_connect _ _ _ Okk) as Nn. intros Q. rewrite Q in Nn. vm_compute in Nn. discriminate Nn.
Qed.

Section WORLD.
Variables (cc : nat -> ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Exp : Expecting cd2).
Variables (h : nat -> world) (M : nat).
Hypotheses (H : phist_w cc cd1 cd2 hostv h M) (Do : Domain_p hostv (h M)).
Local Abbreviation Ba j K := (basic_all cc cd1 cd2 hostv h M j H K).
Local Abbreviation Ln j K := (linked_all cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do j K).
Local Abbreviation Dk j K := (domain_all_p cc cd1 cd2 hostv h M H Do j K).
Local Abbreviation Step j K := (Hist.hi_step _ _ _ _ H j K).
Variable c : nat.
Local Abbreviation con j := (nth_error (m_cs (w_px (h j))) c).
Local Abbreviation nd j := (w_or (h j) c).
Local Abbreviation E_ j := (D.s_resp (w_or (h j) c)).
Local Abbreviation tw j := (twin (w_px (h j)) c).

(** ** What does not change *)
Lemma con_later j j' : j <= j' -> j' <= M -> forall u, con j = Some u -> exists u', con j' = Some u' /\ XF.UOn u u'.
Proof.
  induction 1 as [|j' L IH]; intros K u E; [exists u; split; [exact E|apply XF.uon_refl]|]. destruct (IH ltac:(lia) u E) as (v & Ev & On). destruct (Step j' ltac:(lia)) as [i e k' _ _ _|i p' S _ _ _|d w o' _ _ _]; cbn [w_px]; try (exists v; split; assumption).
  pose proof (con_goes cd1 hostv _ _ _ c S) as Q. rewrite Ev in Q. destruct Q as (v' & E' & On'). exists v'. split; [exact E'|exact (uon_trans _ _ _ On On')].
Qed.
Lemma tw_later j j' : j <= j' -> j' <= M -> More (asked (tw j)) (asked (tw j')).
Proof.
  induction 1 as [|j' L IH]; intros K; [apply more_refl|]. refine (more_trans _ _ _ (IH ltac:(lia)) _). pose proof (Ba j' ltac:(lia)) as B. destruct (Step j' ltac:(lia)) as [i e k' _ _ _|i p' S Al _ _|d w o' _ _ _]; cbn [w_px]; try apply more_refl.
  exact (proj2 (twin_grows cd1 hostv _ _ _ c (ba_px _ _ _ _ B) S Al)).
Qed.
Lemma or_moves j : j < M -> nd (S j) = nd j \/ XL.moves cd2 (nd j) (nd (S j)).
Proof.
  intros K. destruct (Step j K) as [i e k' _ _ _|i p' _ _ _ _|d u o' _ S _]; cbn [w_or]; auto. destruct (Nat.eq_dec c d) as [->|N]; [rewrite put_at; right; exact (origin_moves _ _ _ S)|rewrite put_off by exact N; auto].
Qed.
Lemma or_at j : j <= M -> Nginx_at cd2 (nd j). Proof. intros K. exact (At_origin _ _ (ba_or _ _ _ _ (Ba j K) c)). Qed.
Lemma sent_at j : j <= M -> Sends hostv (tw j) (nd j).
Proof. intros K. exact (sends_p cd1 cd2 hostv Ct1 Nh (h j) c (Ba j K) (Dk j K) (ln_conn _ _ (Ln j K) c)). Qed.
Lemma row_at j u i r : j <= M -> con j = Some u -> nth_error (X.u_rd u) i = Some r -> RdOk (E_ j) i r /\ exists e, nth_error (E_ j) i = Some e /\ Gave hostv (tw j) i e.
Proof.
  intros K Eu Er. destruct (ln_conn _ _ (Ln j K) c) as [(t & _ & Hc) Gi]. destruct (Hc _ Eu) as (_ & [Ro _ _]). pose proof (Ro _ _ Er) as Q. split; [exact Q|]. destruct (nth_error (E_ j) i) as [e|] eqn:Ee; [|apply nth_error_None in Ee; destruct Q; lia]. exists e. split; [reflexivity|exact (gi_each _ _ _ Gi _ _ Ee)].
Qed.
Lemma rows_at j u : j <= M -> con j = Some u -> Pool_stands (w_px (h j)) c u.
Proof. intros K Eu. exact (pool_rows cd1 (zs hostv) _ (ba_px _ _ _ _ (Ba j K)) c u Eu). Qed.

(** ** How far a response was read *)
Lemma upto_stays j u i r : S j <= M -> con j = Some u -> nth_error (X.u_rd u) i = Some r -> upto (E_ (S j)) (S i) = upto (E_ j) (S i).
Proof.
  intros K Eu Er. destruct (row_at j u i r ltac:(lia) Eu Er) as ((L & _) & _). destruct (Step j K) as [i0 e k' _ _ _|i0 p' _ _ _ _|d w o' _ S _]; cbn [w_or]; try reflexivity.
  destruct (Nat.eq_dec c d) as [->|N]; [rewrite put_at|rewrite put_off by exact N; reflexivity]. destruct (resp_grows cd2 _ _ S) as (x & ->). apply upto_more. exact L.
Qed.
(** IV1409 *)
Theorem half_within j : j <= M -> forall u i r, con j = Some u -> nth_error (X.u_rd u) i = Some r -> X.r_end r = None -> X.u_used u <= upto (E_ j) (S i).
Proof.
  induction j as [|j IH]; intros K u i r Eu Er En; [rewrite (sw_px _ (Hist.hi_start _ _ _ _ H)) in Eu; destruct c; discriminate Eu|].
  destruct (rows_at _ _ K Eu) as (Ro & Bd). pose proof (rk_last _ Ro _ _ Er En) as Li.
  destruct (Bd (ex_intro _ i (ex_intro _ r (conj Er En)))) as [(k & x & f & d & cl & Ex & Ph)|(No & Cl)].
  - destruct (ln_conn _ _ (Ln _ K) c) as [(t & Hb & Hc) _]. destruct (Hc _ Eu) as (_ & [_ Pl _]). assert (O : X.tx_on (q_tx (m_cl (w_px (h (S j))) k)) = Some c) by (rewrite Ex; cbn; now rewrite Ph).
    rewrite (held_one cd1 hostv _ _ _ _ (ba_px _ _ _ _ (Ba _ K)) Hb O), Ex in Pl. unfold Place, X.tx_on in Pl. cbn in Pl. rewrite Ph in Pl. cbn in Pl. destruct Pl as (_ & z & _ & Z0 & Z1). rewrite Li. lia.
  - assert (Q : exists v, con j = Some v /\ X.u_rd u = X.u_rd v /\ X.u_used u = X.u_used v).
    { pose proof (Ba j ltac:(lia)) as B. pose proof (fun v => rows_at j v ltac:(lia)) as Rw. destruct (Step j K) as [i0 e k' _ _ _|k p' S Al _ _|d w o' _ _ _]; cbn [w_px] in *; [exists u; auto| |exists u; auto].
      cbn [after m_cs] in Eu. assert (N' : X.tx_on (X.p_tx p') <> Some c) by (specialize (No k); rewrite after_at in No; exact No).
      assert (Oth : forall i0, i0 <> k -> X.tx_on (q_tx (m_cl (w_px (h j)) i0)) <> Some c) by (intros i0 N; specialize (No i0); rewrite after_off in No by exact N; exact No).
      exact (step_lost cd1 (zs hostv) c _ _ S (fun v E => stands_one _ k c v (Rw v E) Oth) _ Eu N' (ex_intro _ i (ex_intro _ r (conj Er En)))). }
    destruct Q as (v & Ev & Rr & ->). rewrite Rr in Er. rewrite (upto_stays j v i r K Ev Er). exact (IH ltac:(lia) v i r Ev Er En).
Qed.

(** ** The proxy, reading *)
Definition Px_got (j i a z : nat) (g : CommFacts.grade) (fin : bool) : Prop := exists u r, con j = Some u /\ nth_error (X.u_rd u) i = Some r /\ a = X.r_beg r /\ z = XO.rd_to u r /\ fin = X.r_fin r /\ (g = Complete <-> X.r_end r <> None) /\ (g <> Complete -> g = if X.u_open u then SoFar else GivenUp).
Lemma got_there j u i r : con j = Some u -> nth_error (X.u_rd u) i = Some r -> exists g, Px_got j i (X.r_beg r) (XO.rd_to u r) g (X.r_fin r) /\ (X.r_end r <> None -> g = Complete).
Proof.
  intros Eu Er. exists (match X.r_end r with Some _ => Complete | None => if X.u_open u then SoFar else GivenUp end). split; [exists u, r; repeat (split; [assumption||reflexivity|])|]; destruct (X.r_end r); try (destruct (X.u_open u)); repeat split; intros; congruence.
Qed.
Definition done_at (j : nat) : nat := match con j with Some u => ended (X.u_rd u) | None => 0 end.
Lemma got_of j i a z g fin : j <= M -> Px_got j i a z g fin -> exists e, nth_error (E_ j) i = Some e /\ fin = D.e_final e /\ a = upto (E_ j) i /\ z <= upto (E_ j) (S i) /\ z <= len (D.s_wire (nd j)) /\ (g = Complete -> D.e_upto e = D.Whole /\ z = upto (E_ j) (S i)).
Proof.
  intros K (u & r & Eu & Er & -> & -> & -> & Ec & _). destruct (row_at _ _ _ _ K Eu Er) as ((_ & B1 & B2 & _ & B3) & e & Ee & (_ & Fe & Wh & _)). exists e. split; [exact Ee|]. split; [congruence|]. split; [exact B1|].
  destruct (rows_at _ _ K Eu) as (Ro & _). destruct (ln_conn _ _ (Ln _ K) c) as [(t & _ & Hc) _]. destruct (Hc _ Eu) as (_ & [_ _ Us]). destruct (ba_got _ _ _ _ (Ba _ K) _ _ Eu) as (y & Ey). apply (f_equal (@length Z)) in Ey. unfold octz in Ey. rewrite length_map, length_app in Ey.
  unfold XO.rd_to. destruct (X.r_end r) as [b|] eqn:En.
  - pose proof (B3 _ eq_refl) as Q. pose proof (rk_end _ Ro _ _ _ Er En). subst b. repeat split; auto; lia.
  - pose proof (half_within j K u i r Eu Er En). split; [assumption|]. split; [lia|]. intros Z. destruct (proj1 Ec Z eq_refl).
Qed.
Theorem up_reading : (forall j, j < M -> Shows (nd j) (nd (S j))) -> exists pa, Reading_end (fun j => nd j) M Px_got (done_at M) pa.
Proof.
  intros Sh. apply (reading_end (fun j => nd j) M Px_got done_at Sh).
  - intros j i a z g fin K. exact (got_of j i a z g fin K).
  - intros j K. unfold done_at at 1. destruct (con j) as [u|] eqn:Eu; [|lia]. destruct (con_later j M K (le_n M) _ Eu) as (u' & Eu' & On). unfold done_at. rewrite Eu'. destruct (ended (X.u_rd u)) as [|m] eqn:Em; [lia|].
    destruct (nth_error (X.u_rd u) m) as [r|] eqn:Er; [|apply nth_error_None in Er; pose proof (ended_len (X.u_rd u)); lia]. destruct (XF.uo_rd _ _ On _ _ Er) as (r' & Er' & (_ & _ & _ & En)).
    pose proof (proj2 (proj1 (ended_is _ _ _ (rk_last _ (proj1 (rows_at _ _ K Eu))) Er)) ltac:(lia)) as Ne. apply (proj1 (ended_is _ _ _ (rk_last _ (proj1 (rows_at _ _ (le_n M) Eu'))) Er')). destruct (X.r_end r) as [e|]; [rewrite (En _ eq_refl); discriminate|congruence].
  - intros j i a z fin K (u & r & Eu & Er & _ & _ & _ & Ec & _). unfold done_at. rewrite Eu. exact (proj1 (proj1 (ended_is _ _ _ (rk_last _ (proj1 (rows_at _ _ K Eu))) Er)) (proj1 Ec eq_refl)).
  - intros i Li. unfold done_at in Li. destruct (con M) as [u|] eqn:Eu; [|lia]. destruct (nth_error (X.u_rd u) i) as [r|] eqn:Er; [|apply nth_error_None in Er; pose proof (ended_len (X.u_rd u)); lia].
    pose proof (proj2 (proj1 (ended_is _ _ _ (rk_last _ (proj1 (rows_at _ _ (le_n M) Eu))) Er)) Li) as Ne. destruct (got_there M u i r Eu Er) as (g & G & Q). rewrite (Q Ne) in G. eauto.
  - intros j i a z g fin K (u & r & Eu & Er & _). unfold done_at. rewrite Eu. exact (proj2 (ended_is _ _ _ (rk_last _ (proj1 (rows_at _ _ K Eu))) Er)).
  - intros j K. unfold done_at. destruct (con j) as [u|] eqn:Eu; [|right; intros (z & f & a & g & (u & r & Eu' & _) & _); congruence]. destruct (nth_error (X.u_rd u) (ended (X.u_rd u))) as [r|] eqn:Er; [|right; intros (z & f & a & g & (u' & r & Eu' & Er' & _) & _); congruence].
    destruct (Nat.lt_ge_cases (X.r_beg r) (XO.rd_to u r)) as [Lt|Ge]; [left|right; intros (z & f & a & g & (u' & r' & Eu' & Er' & -> & -> & _) & Lz); assert (u' = u) as -> by congruence; assert (r' = r) as -> by congruence; lia].
    destruct (got_there j u _ r Eu Er) as (g & G & _). do 4 eexists. split; [exact G|exact Lt].
  - intros j a z g f a' z' g' f' _ (u & r & Eu & Er & _ & -> & _) (u' & r' & Eu' & Er' & _ & -> & _). assert (u' = u) as -> by congruence. assert (r' = r) as -> by congruence. reflexivity.
Qed.

(** ** What was asked on the connection *)
(** Each request with its text, in the order in which they were written.
    [twin] has the lives of those for whom they were made, of whatever client. *)
Definition Up_made (qu : list (request * bytes)) : Prop := Forall2 (fun a x => snd x = X.a_text a /\ MadeOf hostv (tw M) a (fst x)) (asked (tw M)) qu.
(** nginx may pass on requests that are not of the strict grammar, which HF-X
    has a client write by.  As in [OverNgx], that these are is a condition. *)
Definition Up_asks (qu : list (request * bytes)) : Prop := Up_made qu /\ IVPair.OverNgx.Writes qu.
Lemma asks_exist : exists qu, Up_made qu.
Proof.
  destruct (sn_made _ _ _ (sent_at M (le_n M))) as (qs & F). unfold Up_made. induction F as [|a q A qs Q _ (qu & IH)]; [exists []; constructor|]. exists ((q, X.a_text a) :: qu). constructor; [auto|exact IH].
Qed.
Definition up_count (j : nat) : nat := len (asked (tw j)).
Definition up_wrote (j : nat) : nat := match con j with Some u => len (X.u_wire u) | None => 0 end.
Section QU.
Variable qu : list (request * bytes).
Hypothesis As0 : Up_asks qu.
Local Abbreviation As := (proj1 As0).
Lemma up_first j : j <= M -> qtext (firstn (up_count j) qu) = concat (map X.a_text (asked (tw j))) /\ up_count j <= len qu.
Proof.
  intros K. destruct (tw_later j M K (le_n M)) as (x & E). pose proof As as A0. unfold Up_made in A0. rewrite E in A0. apply Forall2_app_inv_l in A0 as (l1 & l2 & F1 & _ & ->). pose proof (Forall2_length F1) as L. unfold up_count. rewrite firstn_app, L, Nat.sub_diag, firstn_all, length_app. cbn [firstn]. rewrite app_nil_r. split; [|lia].
  unfold qtext. f_equal. clear - F1. induction F1 as [|a y l1 l2 (Q & _) _ IH]; [reflexivity|]. cbn. now rewrite Q, IH.
Qed.
Lemma up_texts i q w : nth_error qu i = Some (q, w) -> exists cl, ReqOctets strict w q cl.
Proof. exact (proj2 As0 i q w). Qed.
Lemma up_line j : j <= M -> exists z, octz (qtext (firstn (up_count j) qu)) = D.s_got (nd j) ++ z.
Proof. intros K. rewrite (proj1 (up_first j K)). exact (sn_got _ _ _ (sent_at j K)). Qed.
Lemma up_rows : Rows (nd M).
Proof.
  destruct (ln_conn _ _ (Ln M (le_n M)) c) as [_ [Gi _ _]].
  assert (Al : forall l, l <= len (E_ M) -> nfin (firstn l (E_ M)) = l).
  { induction l as [|j IH]; intros Li; [reflexivity|]. destruct (nth_error (E_ M) j) as [x|] eqn:Nx; [|apply nth_error_None in Nx; lia]. rewrite (NgxFacts.firstn_snoc _ _ _ Nx), nfin_app, IH by lia. destruct (Gi _ _ Nx) as (_ & Fe & _). unfold nfin. cbn. rewrite Fe. cbn. lia. }
  split; intros i e N; destruct (Gi _ _ N) as (No & _ & W & _); [rewrite Al by (apply Nat.lt_le_incl, nth_error_Some; congruence); exact No|intros Q; destruct (Q W)].
Qed.
Lemma up_fine e : In e (E_ M) -> Fine (map fst qu) e.
Proof.
  intros I. apply In_nth_error in I as (i & N). destruct (ln_conn _ _ (Ln M (le_n M)) c) as [_ [Gi _ _]]. destruct (Gi _ _ N) as (En & Fe & Wn & b & q & r & Nb & Mo & Ok & _ & Tx).
  assert (Fl : exists x, nth_error qu i = Some x /\ MadeOf hostv (tw M) b (fst x)).
  { destruct (forall2_there _ _ _ As _ _ Nb) as (x & Nx & _ & Mx). eauto. }
  destruct Fl as (x & Nx & Mx). pose proof (made_one _ _ _ _ _ Mo Mx) as ->. exists (fst x). split; [rewrite En, nth_error_map, Nx; reflexivity|]. rewrite Fe. exists r, []. rewrite app_nil_r.
  assert (Nc : req_method (fst x) <> s_CONNECT).
  { destruct (nth_error (m_cs (w_px (h M))) c) as [u|] eqn:Eu; [|unfold asked, twin in Nb; cbn in Nb; rewrite Eu in Nb; destruct i; discriminate Nb]. rewrite (twin_asked _ _ _ Eu) in Nb. rewrite renum_nth in Nb. destruct (nth_error (X.u_att u) i) as [a0|] eqn:Ea; [|discriminate Nb]. injection Nb as <-.
    destruct (noted_life cd1 hostv _ (ba_px _ _ _ _ (Ba M (le_n M))) _ _ _ _ Eu Ea) as (k & l & _ & L & Lf). refine (made_calls hostv _ _ _ l Mx (twin_lives _ _ _ _ Lf) _). pose proof (Do k) as Dm. unfold Reach in Dm. rewrite Forall_forall in Dm. exact (Dm _ (nth_error_In _ _ L)). }
  split; [exact Ok|]. split; [apply no_tunnel; [exact (proj1 (O.ro_code _ Ok))|right; exact Nc]|]. split; [symmetry; exact Tx|]. split; [reflexivity|]. intros Nw. contradiction.
Qed.
Theorem up_server : Server_end (fun j => nd j) M qu.
Proof. exact (server_end cd2 (fun j => nd j) M qu up_count Ct2 or_at or_moves up_texts up_line up_rows up_fine). Qed.
Theorem up_asking : Asking_end cd2 (fun j => nd j) M qu up_count up_wrote.
Proof.
  refine (asking_end cd2 (fun j => nd j) M qu up_count _ Ct2 or_at up_texts up_line _ _ _ _).
  - exact (Forall2_length As).
  - intros j K. exact (proj2 (up_first j K)).
  - intros j K. rewrite (proj1 (up_first j K)). unfold up_wrote. destruct (con j) as [u|] eqn:Eu; [|lia]. rewrite (twin_asked _ _ _ Eu), renum_texts. destruct (ln_conn _ _ (Ln _ K) c) as [(t & _ & Hc) _]. destruct (Hc _ Eu) as (((l & a & p & (A1 & _ & A3) & _) & _) & _).
    rewrite A3, A1, map_app, concat_app. unfold XF.whole_of. rewrite !length_app, length_firstn. cbn. rewrite app_nil_r. lia.
  - intros j K. unfold up_wrote. destruct (con j) as [u|] eqn:Eu; [|rewrite (ba_none _ _ _ _ (Ba j K) _ Eu); cbn; lia]. destruct (ba_sent _ _ _ _ (Ba j K) _ _ Eu) as (z & Ez). apply (f_equal (@length Z)) in Ez. unfold octz in Ez. rewrite length_map, length_app in Ez. lia.
Qed.
Definition Up_on : nat -> cfact -> Prop := One cd2 (fun j => nd j) M qu up_count up_wrote Px_got (Up c).
(** IV1410 *)
Theorem up_part ck sc : c_persist ck = true -> k_persist sc = true -> k_lv sc = Must -> Keeps_part (k_proxy sc) qu (taken_n (nd M)) (E_ M) ->
  exists pa t1 t2 t b, let std := QARead.std sc in TRMade1.RRun std ck sc (t1 ++ t2) b /\ TRPart1.PRun std ck sc t b /\ (exists ll v, Partly (k_proxy sc) qu (taken_n (nd M)) ll v (done_at M) /\ Shown_full qu (taken_n (nd M)) ll v (done_at M) (D.s_shut (nd M)) pa t1 t2 t) /\
    Full_seen std ck sc Up_on (Up c) t (t1 ++ t2) /\ ~ TRRelay.Desync_on (TRLinks.pledge1 std ck sc (t1 ++ t2)) /\ ~ TRRelay.Desync_on (TRPart1.part_side std ck sc t).
Proof. intros A B C Ke. destruct (up_reading (sv_shows _ _ _ up_server)) as (pa & Rg). exists pa. exact (one_part _ _ _ _ _ _ _ _ _ _ up_server up_asking Rg ck sc A B C Ke). Qed.
End QU.
End WORLD.
