(** * DELTA-O52 (file PoolBook): each connection of the pool has a history of
      [ConnRun.crun], whatever requests are on it

    [NgxBook] does it for the first connection of a proxy with one client.
    Here it is any connection [c] of an execution of [PoolWorld], used by any
    number of clients, one after the other.

    - [at_all]: how far the responses there were read, at every moment, also
      after the connection was closed;
    - [snp]: what a moment shows of the connection, for [ConnBook];
    - [good_at], [step_snp]: the duties of [ConnBook] hold of it;
    - [pool_book]: so there is a history of [crun] that shows it, and
      [pool_conn_safe]: SD 2.1 finds no desync in that;
    - [begins_at], [taken_at]: which requests that history has as asked, and
      for which one it takes an octet that nginx read.

    The premise is [Domain_p]: the proxy can pass on what it read.  That the
    texts to the origin are of the strict grammar ([OverNgx.Writes]) is not
    asked, nor that they keep the connection open ([Keeps_part]).  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvHttp Require NgxReqLine.
From NginxFV Require SpecBodyEnd SpecRequestInit SpecTarget SpecChunked.
From FvNgxBridge Require ReqLineStep IVNgxTarget.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyWide NgxProxyChunk.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxPartial NgxLateRun NgxLateNext NgxEarly NgxFate NgxEarlyNext NgxPlace HccWhose NgxSpans.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk NgxContent NgxBodies NgxEnds.
From IVLife Require BodyCount.
From DMJoint Require RoleRun ChunkReads RespHead.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead LineRead Refused RefusedReads NoChunk PassOn BothRefuse ChunkPass BodyPair PartAll ReadEnd BodyAgree.
From IVPair Require PairPlace.
From IVConn Require HandLen.
From FvHttp Require Import TRCommon TRDesync.
From DMSource Require Import EarlyConn EarlyFacts.
From DMAttr Require Import LineCuts ConnBook ConnUnits.
From IVConn Require Import NgxHeads.
From DMJoint Require BodyFacts BodySide.
From IVConn Require Import NgxView.
From DMCommon Require Import Compose.
From IVConn Require Import NgxFront.
From DMAttr Require Import ConnRun ConnSide ConnSafe.
From IVConn Require Import NgxOwn.
From IVConn Require Import NgxBook.
From IVLife Require Import SentText.
From IVPair Require Import PairLined ClientTexts ClientRun GoodText ClientOwn OverText PageAfter PartRun PartSeen PartFull PartText PartHeld PoolView PoolPick PoolMade PoolSides PoolWorld PoolLinked PoolRows OneLine OneEnd OneRead.
From IVPair Require ClientOwn OverNgx.
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFOctets HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxNormal.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqAgree RespAgree PartRead BodyFacts.
From DMJoint Require PassOn.
From IVPair Require Import ClientTexts ClientRun GoodText PoolView PoolAlone PoolPick PoolMade PoolSides PoolWorld.
From IVPair Require ClientOwn.
From IVPair Require Import OneRead PoolUp.
From IVConn Require Import NgxBook PoolOwn.
From DMJoint Require Import RespAgree ReuseAgree.
From DMSource Require Import EarlyConn EarlyFacts.
From DMAttr Require Import ConnRun ConnSide ConnSafe LineCuts ConnBook ConnUnits.
From DMAttr Require ConnReal.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module CL := DMAttr.ConnReal.
Module XL := DMNgxProxy.NgxProxyLife.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.

(** ** The proxy alone, step by step *)
Definition Begs (u : X.uconn) : Prop := forall r, In r (X.u_rd u) -> X.r_beg r <= X.u_used u.
Lemma fin_in rs e r : In r (X.fin_at rs e) -> exists r0, In r0 rs /\ X.r_beg r = X.r_beg r0.
Proof.
  destruct (XF.last_split rs) as [->|(l & x & ->)]; [intros []|]. rewrite XF.fin_snoc. intros I. apply in_app_or in I as [I|[<-|[]]]; [exists r; split; [apply in_or_app; now left|reflexivity]|exists x; split; [apply in_or_app; right; now left|reflexivity]].
Qed.
Lemma begs_step cd host p p' : X.pstep cd host p p' -> (forall k u, nth_error (X.p_cs p) k = Some u -> Begs u) -> forall k u, nth_error (X.p_cs p') k = Some u -> Begs u.
Proof.
  intros S H0. assert (St : forall cs k u u', (forall k u, nth_error cs k = Some u -> Begs u) -> nth_error cs k = Some u -> (Begs u -> Begs u') -> forall j v, nth_error (X.setn k u' cs) j = Some v -> Begs v).
  { intros cs k u u' A E T j v Q. destruct (Nat.eq_dec j k) as [->|N]; [rewrite (XF.setn_at _ _ _ _ E) in Q; injection Q as <-; exact (T (A _ _ E))|rewrite XF.setn_off in Q by exact N; exact (A _ _ Q)]. }
  destruct S; cbn [X.p_cs] in *; try exact H0; try (eapply St; [exact H0|eassumption|]; intros U0; unfold Begs in *; cbn [X.asks X.closed X.reads X.emptied X.u_rd X.u_used]; try exact U0).
  - intros k u Q. destruct (Nat.lt_ge_cases k (len cs)) as [L|L]; [rewrite nth_error_app1 in Q by exact L; exact (H0 _ _ Q)|]. rewrite nth_error_app2 in Q by exact L. destruct (k - len cs) as [|z]; [|destruct z; discriminate Q]. injection Q as <-. intros r [].
  - intros r I. apply in_app_or in I as [I|[<-|[]]]; [specialize (U0 r I)|cbn]; lia.
  - intros r I. apply in_app_or in I as [I|[<-|[]]]; [specialize (U0 r I)|cbn]; lia.
  - intros r I. destruct (X.over f'); [apply fin_in in I as (r0 & I & ->)|]; specialize (U0 _ I); lia.
  - intros r I. apply fin_in in I as (r0 & I & ->). specialize (U0 _ I). lia.
  - intros r I. specialize (U0 _ I). lia.
Qed.
Lemma pool_begs cd host s : mrun cd host s -> forall c u, nth_error (m_cs s) c = Some u -> Begs u.
Proof. induction 1 as [|s k p' R IH S Al]; [intros [|c] u Q; discriminate Q|]. exact (begs_step _ _ _ _ S IH). Qed.
(** A closed connection that no step begins with or ends with. *)
Lemma step_shut cd host p p' c u' : X.pstep cd host p p' -> nth_error (X.p_cs p') c = Some u' -> X.u_open u' = false -> X.tx_on (X.p_tx p') <> Some c -> exists u, nth_error (X.p_cs p) c = Some u /\ X.u_att u' = X.u_att u /\
  ((X.u_rd u' = X.u_rd u /\ X.u_used u' = X.u_used u) \/ (exists x cl g, X.p_tx p = Some x /\ X.t_ph x = X.TBody c X.FEnd g cl) \/ (u' = X.emptied u /\ exists x cl, X.p_tx p = Some x /\ X.t_ph x = X.TDone c cl)).
Proof.
  intros S E' Op N'. destruct S; cbn [X.p_n X.p_cs X.p_tx X.p_src] in *;
    try (match type of E' with nth_error (X.setn ?k ?v _) _ = _ => destruct (Nat.eq_dec c k) as [Ck|Nk]; [subst k; match goal with Q : nth_error _ c = Some _ |- _ => rewrite (XF.setn_at _ _ _ _ Q) in E'; injection E' as <- end|rewrite XF.setn_off in E' by exact Nk] end);
    try (eexists; split; [eassumption|split; [reflexivity|left; split; reflexivity]]).
  all: try (cbn in N'; destruct (N' eq_refl)).
  all: try (cbn in N'; match goal with H : context [X.over ?f] |- _ => destruct (X.over f); destruct (N' eq_refl) end).
  - destruct (Nat.lt_ge_cases c (len cs)) as [L|L]; [rewrite nth_error_app1 in E' by exact L; eauto 8|]. rewrite nth_error_app2 in E' by exact L. destruct (c - len cs) as [|z] eqn:Dd; [|destruct z; discriminate E']. exfalso. apply N'. cbn. f_equal. lia.
  - eexists. split; [eassumption|]. split; [reflexivity|]. right. left. do 3 eexists. split; reflexivity.
  - eexists. split; [eassumption|]. split; [reflexivity|]. right. right. split; [reflexivity|]. do 2 eexists. split; reflexivity.
Qed.
Lemma step_closed cd host p p' c u : X.pstep cd host p p' -> nth_error (X.p_cs p) c = Some u -> X.u_open u = false -> exists u', nth_error (X.p_cs p') c = Some u' /\ X.u_open u' = false /\ X.u_wire u' = X.u_wire u.
Proof.
  intros S E Op. destruct S; cbn [X.p_cs] in *; try solve [exists u; auto];
    try solve [match goal with |- context [X.setn ?k ?v _] => destruct (Nat.eq_dec c k) as [Ck|Nk]; [subst k; match goal with Q : nth_error ?l c = Some ?w, E0 : nth_error ?l c = Some u |- _ => assert (Ew : w = u) by congruence; rewrite (XF.setn_at _ _ _ _ Q); eexists; split; [reflexivity|]; subst; cbn; try congruence; auto end|exists u; rewrite XF.setn_off by exact Nk; auto] end].
  exists u. rewrite nth_error_app1 by (apply nth_error_Some; congruence). auto.
Qed.

(** ** The requests, as they are *)
Lemma twin_text cd hostv s c : mrun cd (zs hostv) s -> forall n a, nth_error (asked (twin s c)) n = Some a -> XF.Asked (zs hostv) (X.p_n (twin s c)) (X.a_no a) (X.a_text a).
Proof.
  intros R n a E. destruct (nth_error (m_cs s) c) as [u|] eqn:Cu.
  - rewrite (twin_asked _ _ _ Cu), renum_nth in E. destruct (nth_error (X.u_att u) n) as [b|] eqn:Eb; [|discriminate E]. injection E as <-. cbn [X.a_no X.a_text].
    destruct (pool_request _ _ _ _ _ _ _ R Cu Eb) as (k & Wh & (l & o & El & Eo & Ea & Tx)). exists l, o. split; [|auto]. apply twin_lives. unfold life_of. rewrite Wh, Cu, Eb. exact El.
  - unfold asked, twin in E. cbn [X.p_cs] in E. rewrite Cu in E. destruct n; discriminate E.
Qed.

(** ** How far the responses were read *)
(** All are at their end, or all but the last. *)
Definition At (E : list D.out_ev) (u : X.uconn) : Prop :=
  (X.u_used u = upto E (len (X.u_rd u)) /\ (forall i r, nth_error (X.u_rd u) i = Some r -> X.r_end r <> None) /\ len (X.u_att u) <= S (len (X.u_rd u))) \/
  (len (X.u_att u) <= len (X.u_rd u) /\ exists l r, X.u_rd u = l ++ [r] /\ X.r_end r = None /\ upto E (len l) <= X.u_used u < upto E (S (len l))).
Lemma at_more E x u : len (X.u_rd u) <= len E -> At E u -> At (E ++ x) u.
Proof.
  intros L [(A & B & C)|(A & l & r & B & C & Q)]; [left|right].
  - rewrite upto_more by exact L. auto.
  - split; [exact A|]. exists l, r. rewrite B, length_app in L. cbn in L. rewrite !upto_more by lia. auto.
Qed.
Lemma at_same E u u' : X.u_rd u' = X.u_rd u -> X.u_used u' = X.u_used u -> X.u_att u' = X.u_att u -> At E u -> At E u'.
Proof. intros A B C. unfold At. rewrite A, B, C. auto. Qed.

Section WORLD.
Variables (cc : nat -> ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Exp : Expecting cd2).
Variables (h : nat -> world) (M : nat).
Hypotheses (H : phist_w cc cd1 cd2 hostv h M) (Do : Domain_p hostv (h M)).
Local Abbreviation Ba j K := (basic_all cc cd1 cd2 hostv h M j H K).
Local Abbreviation Ln j K := (linked_all cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do j K).
Local Abbreviation Step j K := (Hist.hi_step _ _ _ _ H j K).
Variable c : nat.
Local Abbreviation con j := (nth_error (m_cs (w_px (h j))) c).
Local Abbreviation nd j := (w_or (h j) c).
Local Abbreviation E_ j := (D.s_resp (w_or (h j) c)).
Local Abbreviation tw j := (twin (w_px (h j)) c).
Local Abbreviation px_at j K := (ba_px _ _ _ _ (Ba j K)).

Lemma gives_at j : j <= M -> Giving hostv (tw j) (nd j). Proof. intros K. exact (cn_gives _ _ _ (ln_conn _ _ (Ln j K) c)). Qed.
Lemma sends_at j : j <= M -> Sends hostv (tw j) (nd j). Proof. exact (sent_at cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do c j). Qed.
Lemma runs_at j : j <= M -> O.origin_run cd2 (nd j). Proof. intros K. exact (ba_or _ _ _ _ (Ba j K) c). Qed.
Lemma text_at j : j <= M -> forall n a, nth_error (asked (tw j)) n = Some a -> XF.Asked (zs hostv) (X.p_n (tw j)) (X.a_no a) (X.a_text a).
Proof. intros K. exact (twin_text cd1 hostv _ c (px_at j K)). Qed.
Lemma asked_len j u : con j = Some u -> len (asked (tw j)) = len (X.u_att u).
Proof. intros E. rewrite (twin_asked _ _ _ E). apply renum_len. Qed.
Lemma resp_few j : j <= M -> len (E_ j) <= len (asked (tw j)).
Proof.
  intros K. destruct (Nat.le_gt_cases (len (E_ j)) (len (asked (tw j)))) as [L|L]; [exact L|]. destruct (nth_error (E_ j) (len (asked (tw j)))) as [e|] eqn:N; [|apply nth_error_None in N; lia].
  destruct (gi_each _ _ _ (gives_at j K) _ _ N) as (_ & _ & _ & a & _ & _ & Ea & _). assert (len (asked (tw j)) < len (asked (tw j))); [|lia]. apply nth_error_Some. congruence.
Qed.
Lemma wire_few j u : j <= M -> con j = Some u -> len (X.u_got u) <= upto (E_ j) (len (E_ j)).
Proof.
  intros K Eu. destruct (ba_got _ _ _ _ (Ba j K) _ _ Eu) as (y & Ey). apply (f_equal (@List.length Z)) in Ey. unfold octz in Ey. rewrite length_map, length_app in Ey.
  pose proof (O.origin_text _ _ (runs_at j K)) as T. unfold upto. rewrite firstn_all. change (concat (map D.e_text (E_ j))) with (texts (E_ j)). rewrite T, length_app. lia.
Qed.
Lemma reads_at j u : j <= M -> con j = Some u -> exists t, Held_by (w_px (h j)) c t /\ Shape t u /\ RespAgree.Reads (E_ j) u t.
Proof. intros K Eu. destruct (cn_use _ _ _ (ln_conn _ _ (Ln j K) c)) as (t & Hb & Hc). destruct (Hc _ Eu) as (A & B). exists t. auto. Qed.
Lemma tx_body k x f d cl : X.tx_on (Some (X.Tx (X.t_no x) (X.t_text x) (X.t_put x) (on_conn 0 (X.t_ph x)))) = Some 0 -> X.t_ph x = X.TBody k f d cl -> on_conn 0 (X.t_ph x) = X.TBody 0 f d cl.
Proof. intros _ ->. reflexivity. Qed.

Theorem at_all j : j <= M -> forall u, con j = Some u -> At (E_ j) u.
Proof.
  induction j as [|j IH]; intros K u Eu; [rewrite (sw_px _ (Hist.hi_start _ _ _ _ H)) in Eu; destruct c; discriminate Eu|].
  destruct (reads_at _ _ K Eu) as (t & Hb & Sh & [Ro Pl Us]). destruct (rows_at cc cd1 cd2 hostv h M H c _ _ K Eu) as (Rw & Un). pose proof (px_at _ K) as Rp.
  assert (Full : (forall k, ~ In_body c (q_tx (m_cl (w_px (h (S j))) k))) -> ((forall k, X.tx_on (q_tx (m_cl (w_px (h (S j))) k)) <> Some c) -> X.u_open u = true) -> forall i r, nth_error (X.u_rd u) i = Some r -> X.r_end r <> None).
  { intros Nb Op i r Er En. destruct (Un (ex_intro _ i (ex_intro _ r (conj Er En)))) as [(k & I)|(No & Cl)]; [exact (Nb k I)|rewrite (Op No) in Cl; discriminate Cl]. }
  destruct Hb as [(k & O & ->)|(No & ->)].
  - (* a client has it *)
    assert (One : forall k', In_body c (q_tx (m_cl (w_px (h (S j))) k')) -> k' = k) by (intros k' I; exact (po_one _ _ _ (pool_all _ _ _ Rp) _ _ _ (body_on _ _ I) O)).
    destruct (q_tx (m_cl (w_px (h (S j))) k)) as [x|] eqn:Ex; [|discriminate O]. unfold Place, X.tx_on in Pl. cbn in Pl. pose proof O as O'. cbn in O'.
    destruct (X.t_ph x) as [|k0 ca|k0 f d cl|k0 cl] eqn:Ph; cbn in Pl; [discriminate O'| | |]; injection O' as ->.
    + destruct Pl as (P1 & P2). left. split; [exact P2|]. split; [|lia]. apply Full; [|intros N; destruct (N k); rewrite Ex; exact O]. intros k' I. pose proof (One _ I) as ->. rewrite Ex in I. destruct I as (x' & f & d & cl & [= <-] & Q). congruence.
    + destruct Pl as (P1 & z & -> & Z0 & Z1). destruct (pool_body cd1 hostv _ Rp _ _ _ _ _ _ _ Ex Ph Eu) as (Ov & _ & _ & l & r & El & _). right. split; [lia|]. exists l, r. split; [exact El|].
      assert (Zp : (0 < z)%Z) by (cbn in Ov; apply Z.leb_gt in Ov; lia). assert (Er : nth_error (X.u_rd u) (len l) = Some r) by (rewrite El, nth_error_app2, Nat.sub_diag by lia; reflexivity).
      rewrite El, length_app in Z1. cbn [len] in Z1. rewrite Nat.add_1_r in Z1. destruct (Ro _ _ Er) as (_ & B1 & _ & _ & B3). split.
      * destruct (X.r_end r) as [e|] eqn:En; [|reflexivity]. pose proof (B3 _ eq_refl). pose proof (rk_end _ Rw _ _ _ Er En). lia.
      * pose proof (pool_begs _ _ _ Rp _ _ Eu r (nth_error_In _ _ Er)). lia.
    + destruct Pl as (P1 & P2). left. split; [exact P2|]. split; [|lia]. apply Full; [|intros N; destruct (N k); rewrite Ex; exact O]. intros k' I. pose proof (One _ I) as ->. rewrite Ex in I. destruct I as (x' & f & d & cl' & [= <-] & Q). congruence.
  - (* nobody has it *)
    assert (Nb : forall k, ~ In_body c (q_tx (m_cl (w_px (h (S j))) k))) by (intros k I; exact (No k (body_on _ _ I))).
    destruct (X.u_open u) eqn:Op; [destruct (Pl Op) as (P1 & P2); left; split; [exact P2|]; split; [apply Full; auto|lia]|]. clear Pl Full.
    assert (Kj : j <= M) by lia. assert (Keep : forall x, con j = Some u -> At (E_ j ++ x) u).
    { intros x Ev. destruct (reads_at _ _ Kj Ev) as (_ & _ & _ & [Ro' _ _]). exact (at_more _ x _ (rds_few _ _ Ro') (IH Kj u Ev)). }
    destruct (Step j K) as [i e k' _ _ _|k p' S Al _ _|d w o' _ So _]; cbn [w_px w_or] in *; [rewrite <- (app_nil_r (E_ j)); exact (Keep [] Eu)| |].
    2:{ destruct (Nat.eq_dec c d) as [->|N]; [rewrite put_at; destruct (resp_grows cd2 _ _ So) as (x & ->); exact (Keep x Eu)|rewrite put_off by exact N; rewrite <- (app_nil_r (E_ j)); exact (Keep [] Eu)]. }
    cbn [after m_cs] in Eu. assert (N' : X.tx_on (X.p_tx p') <> Some c) by (specialize (No k); rewrite after_at in No; exact No).
    destruct (step_shut _ _ _ _ _ _ S Eu Op N') as (v & Ev & Att & Q). cbn [as_one X.p_cs X.p_tx] in Ev, Q. destruct (reads_at _ _ Kj Ev) as (t0 & Hb0 & _ & [_ Pl0 Us0]).
    assert (Hd : forall x, q_tx (m_cl (w_px (h j)) k) = Some x -> X.tx_on (Some x) = Some c -> t0 = moved 0 (Some x)).
    { intros x Ex O. rewrite <- Ex in O |- *. exact (held_one cd1 hostv _ _ _ _ (px_at _ Kj) Hb0 O). }
    destruct Q as [(Q1 & Q2)|[(x & cl & g & Ex & Ph)|(-> & x & cl & Ex & Ph)]].
    + exact (at_same _ _ _ Q1 Q2 Att (IH Kj v Ev)).
    + exfalso. rewrite (Hd x Ex ltac:(cbn; now rewrite Ph)) in Pl0. unfold Place, X.tx_on in Pl0. cbn in Pl0. rewrite Ph in Pl0. cbn in Pl0. destruct Pl0 as (_ & z & Z & _). discriminate Z.
    + rewrite (Hd x Ex ltac:(cbn; now rewrite Ph)) in Pl0. unfold Place, X.tx_on in Pl0. cbn in Pl0. rewrite Ph in Pl0. cbn in Pl0. destruct Pl0 as (P1 & P2).
      pose proof (wire_few _ _ Kj Ev) as Wf. pose proof (resp_few j Kj) as Rf. rewrite (asked_len _ _ Ev) in Rf. pose proof (upto_le (E_ j) _ _ Rf) as Ul. rewrite P1, <- P2 in Ul.
      assert (Z : X.u_used (X.emptied v) = X.u_used v) by (change (X.u_used v + len (X.there v) = X.u_used v); assert (Le : len (X.u_got v) <= X.u_used v) by (exact (Nat.le_trans _ _ _ Wf Ul)); unfold X.there; rewrite length_skipn; lia). exact (at_same _ v (X.emptied v) eq_refl Z eq_refl (IH Kj v Ev)).
Qed.

(** ** What a moment shows of the connection *)
Lemma made_at_ j : j <= M -> made (nd j) = items 0 (lens (nd j)). Proof. intros K. exact (made_items hostv (tw j) (nd j) (gi_each _ _ _ (gives_at j K))). Qed.
Lemma lens_at_ j : j <= M -> Forall (lt 0) (lens (nd j)). Proof. intros K. exact (lens_pos hostv (tw j) (nd j) (gi_each _ _ _ (gives_at j K))). Qed.
Lemma used_front j u : j <= M -> con j = Some u -> used_k u = firstn (X.u_used u) (kinds (lens (nd j))) /\ X.u_used u <= total (lens (nd j)).
Proof.
  intros K Eu. destruct (reads_at _ _ K Eu) as (_ & _ & _ & [Ro _ _]). pose proof (rds_few _ _ Ro) as Few.
  destruct (at_all j K u Eu) as [(Us & En & _)|(_ & l & r & El & En & Lo & Hi)].
  - split; [|rewrite Us, upto_total; apply total_firstn]. unfold used_k. rewrite (rds_kinds (E_ j) _ _ 0); [cbn [skipn]; fold (lens (nd j)); rewrite Us, upto_total, kinds_front; reflexivity| |exact Few].
    intros i r Er. destruct (Ro i r Er) as (_ & B1 & B2 & _ & B3). split; [exact B1|]. split; [exact B2|]. destruct (X.r_end r) as [e|] eqn:Ee; [now rewrite (B3 e eq_refl)|destruct (En _ _ Er Ee)].
  - assert (Er : nth_error (X.u_rd u) (len l) = Some r) by (rewrite El, nth_error_app2, Nat.sub_diag by lia; reflexivity). destruct (Ro _ _ Er) as (Ll & B1 & B2 & _). destruct (nth_error (E_ j) (len l)) as [e|] eqn:Ee; [|apply nth_error_None in Ee; lia].
    rewrite (upto_next _ _ _ Ee) in Hi. split.
    2:{ pose proof (total_firstn (lens (nd j)) (S (len l))) as T. rewrite <- upto_total, (upto_next _ _ _ Ee) in T. lia. }
    replace (X.u_used u) with (total (firstn (len l) (lens (nd j))) + (X.u_used u - upto (E_ j) (len l))) at 1 by (rewrite <- upto_total; lia).
    rewrite (kinds_part _ _ (len (D.e_text e))); [|exact (lens_at _ _ _ Ee)|lia]. unfold used_k. rewrite El, flat_map_app. cbn [flat_map]. rewrite app_nil_r. rewrite (rds_kinds (E_ j) (X.u_used u) l 0).
    + f_equal. unfold rd_k. rewrite En, B2, B1. reflexivity.
    + intros i r' F. assert (Li : i < len l) by (apply nth_error_Some; congruence). assert (F' : nth_error (X.u_rd u) i = Some r') by (rewrite El, nth_error_app1 by exact Li; exact F). destruct (Ro i r' F') as (_ & C1 & C2 & _ & C3). split; [exact C1|]. split; [exact C2|].
      destruct (X.r_end r') as [e'|] eqn:Ee'; [now rewrite (C3 e' eq_refl)|]. pose proof (rk_last _ (proj1 (rows_at cc cd1 cd2 hostv h M H c _ _ K Eu)) _ _ F' Ee') as Q. rewrite El, length_app in Q. cbn in Q. lia.
    + rewrite El, length_app in Few. cbn in Few. lia.
Qed.
Lemma got_at j : j <= M -> exists k, k <= len (made (nd j)) /\ got_of (tw j) = firstn k (map i_kind (made (nd j))) /\ k = match con j with Some u => X.u_used u | None => 0 end.
Proof.
  intros K. rewrite (made_at_ j K), items_kinds, items_len. unfold got_of, twin. cbn [X.p_cs]. destruct (con j) as [u|] eqn:Eu; [|exists 0; split; [lia|split; reflexivity]].
  destruct (used_front j u K Eu) as (A & B). exists (X.u_used u). split; [exact B|]. split; [exact A|reflexivity].
Qed.
Lemma gives_wire j : len (X.up_gives (tw j)) = match con j with Some u => len (X.u_wire u) | None => 0 end.
Proof. unfold X.up_gives, twin. cbn [X.p_cs]. destruct (con j); reflexivity. Qed.
Lemma puts_total j u : con j = Some u -> total (map snd (of_p (tw j))) = len (XF.whole_of (X.u_att u)).
Proof. intros Eu. unfold of_p. rewrite msgs_snd, <- whole_total, (twin_asked _ _ _ Eu). unfold XF.whole_of. now rewrite renum_texts. Qed.
Lemma gives_le_at j : j <= M -> len (X.up_gives (tw j)) <= len (pieces 0 (of_p (tw j))).
Proof.
  intros K. rewrite gives_wire, pieces_len. destruct (con j) as [u|] eqn:Eu; [|lia]. rewrite (puts_total j u Eu). destruct (reads_at _ _ K Eu) as (_ & _ & ((l & a & p & (A1 & A2 & A3) & _) & _) & _).
  rewrite A1, A3. unfold XF.whole_of. rewrite map_app, concat_app, !length_app. cbn. rewrite app_nil_r, length_firstn. lia.
Qed.
Lemma msgs_pos_at j : j <= M -> Forall (lt 0) (map snd (of_p (tw j))).
Proof. intros K. unfold of_p. rewrite msgs_snd. apply Forall_map, Forall_forall. intros a I. apply In_nth_error in I as (n & E). pose proof (was_long hostv (tw j) (text_at j K) n a E). lia. Qed.
Lemma put_len_at j : j <= M -> len (put_of (tw j)) = len (X.up_gives (tw j)).
Proof. intros K. unfold put_of. rewrite length_firstn. pose proof (gives_le_at j K) as L. unfold of_p in L. unfold put_msgs. lia. Qed.
Lemma put_row_at j : j <= M -> row (put_of (tw j)).
Proof. intros K. pose proof (pieces_row _ (msgs_pos_at j K)) as R. rewrite <- (firstn_skipn (len (X.up_gives (tw j))) (pieces 0 (of_p (tw j)))) in R. exact (row_front _ _ R). Qed.
Lemma put_turn_at j x : j <= M -> In x (put_of (tw j)) -> p_no x <= fins (got_of (tw j)).
Proof.
  intros K I. unfold put_of in I. assert (I' : In x (pieces 0 (put_msgs (tw j)))) by (rewrite <- (firstn_skipn (len (X.up_gives (tw j)))); apply in_or_app; now left). apply piece_low in I' as (_ & L). unfold put_msgs, msgs_of in L. rewrite length_map in L. cbn [plus] in L.
  destruct (con j) as [u|] eqn:Eu; [|unfold asked, twin in L; cbn [X.p_cs] in L; rewrite Eu in L; cbn in L; lia]. rewrite (asked_len _ _ Eu) in L. destruct (p_no x) as [|m]; [lia|].
  assert (Eg : got_of (tw j) = used_k u) by (unfold got_of, twin; cbn [X.p_cs]; rewrite Eu; reflexivity). rewrite Eg, (proj1 (used_front j u K Eu)). destruct (reads_at _ _ K Eu) as (_ & _ & _ & [Ro _ _]). pose proof (rds_few _ _ Ro) as Few.
  assert (Q : S m <= len (X.u_rd u) /\ upto (E_ j) (S m) <= X.u_used u).
  { destruct (at_all j K u Eu) as [(Us & _ & La)|(La & l & r & El & _ & Lo & _)]; [split; [lia|]; rewrite Us; apply upto_le; lia|]. rewrite El, length_app in *. cbn [len] in *. split; [lia|]. etransitivity; [|exact Lo]. apply upto_le. lia. }
  apply kinds_past; [exact (lens_at_ j K)|unfold lens; rewrite length_map; lia|rewrite <- upto_total; exact (proj2 Q)].
Qed.
Definition snp (j : nat) : snap := Snap (put_of (tw j)) (own cd2 (nd j)) (made (nd j)) (got_of (tw j)) (left_of (tw j)) (D.s_shut (nd j)).
Lemma own_put j : j <= M -> len (own cd2 (nd j)) <= len (put_of (tw j)) /\ own cd2 (nd j) = firstn (len (own cd2 (nd j))) (put_of (tw j)).
Proof.
  intros K. destruct (own_front cd2 hostv (tw j) (nd j) Ct2 (sends_at j K) (runs_at j K) (text_at j K)) as (O1 & O2). rewrite (put_len_at j K). split; [exact O1|]. unfold put_of. rewrite firstn_firstn, Nat.min_l by exact O1. exact O2.
Qed.
Theorem good_at j : j <= M -> Good (snp j).
Proof.
  intros K. destruct (got_at j K) as (m & Lm & Eg & _). destruct (own_put j K) as (O1 & O2). constructor; cbn [snp n_put n_take n_emit n_got n_left n_shut].
  - exact (put_row_at j K).
  - rewrite O2. pose proof (put_row_at j K) as R. rewrite <- (firstn_skipn (len (own cd2 (nd j))) (put_of (tw j))) in R. exact (row_front _ _ R).
  - exact O1.
  - rewrite Eg, length_firstn, length_map. lia.
  - intros x I. exact (put_turn_at j x K I).
  - rewrite (made_at_ j K). exact (items_placed _ (lens_at_ j K)).
  - intros i I. rewrite (made_at_ j K) in I. destruct (item_low _ _ _ I) as (n & C & L). unfold lens in L. rewrite length_map in L. destruct (own_begun cd2 hostv (tw j) (nd j) Ct2 (sends_at j K) (runs_at j K) (text_at j K) (gives_at j K) n ltac:(lia)) as (x & Ix & <-). exists x. auto.
Qed.
Lemma same_at j : j <= M -> exists m k, n_take (snp j) = firstn m (n_put (snp j)) /\ n_got (snp j) = firstn k (map i_kind (n_emit (snp j))).
Proof. intros K. destruct (got_at j K) as (k & _ & Eg & _). exists (len (own cd2 (nd j))), k. split; [exact (proj2 (own_put j K))|exact Eg]. Qed.

(** ** A step *)
Lemma put_grows_at j k p' : S j <= M -> X.pstep cd1 (zs hostv) (as_one (w_px (h j)) k) p' -> Alone (w_px (h j)) k p' -> w_px (h (S j)) = after (w_px (h j)) k p' -> exists a, put_of (tw (S j)) = put_of (tw j) ++ a.
Proof.
  intros K S0 Al E. destruct (twin_grows cd1 hostv _ _ _ c (px_at j ltac:(lia)) S0 Al) as (M1 & (y & M2)). rewrite <- E in M1, M2. unfold put_of, put_msgs. rewrite M2. unfold msgs_of. rewrite map_app.
  assert (E0 : map (fun a => (head_of (tw (S j)) a, len (X.a_text a))) (asked (tw j)) = of_p (tw j)).
  { apply map_ext_in. intros a I. apply In_nth_error in I as (n & Ea). destruct (text_at j ltac:(lia) n a Ea) as (l & _ & El & _). unfold head_of. rewrite (body_more _ _ _ M1); [reflexivity|congruence]. }
  rewrite E0, pieces_app. apply firstn_grow; [|exact (gives_le_at j ltac:(lia))]. rewrite !gives_wire. pose proof (PoolWorld.con_goes cd1 hostv _ _ _ c S0) as G. destruct (con j) as [u|]; [|lia]. destruct G as (u' & Eu' & On). rewrite E. cbn [after m_cs]. rewrite Eu'. destruct (XF.uo_wire _ _ On) as (z & ->). rewrite length_app. lia.
Qed.
Theorem step_snp j : S j <= M -> snp (S j) = snp j \/ Move (snp j) (snp (S j)).
Proof.
  intros K. assert (Kj : j <= M) by lia. pose proof (good_at j Kj) as Gd. destruct (got_at j Kj) as (m & Lm & Eg & Em). destruct (got_at (S j) K) as (m' & Lm' & Eg' & Em').
  pose proof (put_len_at j Kj) as Pl. pose proof (put_len_at (S j) K) as Pl'. pose proof (own_put j Kj) as (O1 & O2). pose proof (own_put (S j) K) as (O1' & O2').
  pose proof (put_grows_at j) as Pg. rewrite gives_wire in Pl, Pl'. pose proof (sends_at (S j) K) as Sn'.
  pose proof (Step j K) as St. unfold snp in *. remember (h j) as w eqn:Ew. remember (h (S j)) as w' eqn:Ew'. destruct St as [i e k' _ _ _|k p' S0 Al _ _|d v o' _ So _]; cbn [w_px w_or] in *; [left; reflexivity|right|].
  - destruct (Pg k p' K S0 Al eq_refl) as (a & Ea). assert (Lmm : m <= m').
    { rewrite Em, Em'. cbn [after m_cs]. destruct (nth_error (m_cs (w_px w)) c) as [u|] eqn:Eu; [|lia]. destruct (used_grows _ _ _ _ _ _ S0 Eu) as (u' & Eu' & L). rewrite Eu'. exact L. }
    destruct (firstn_grow (map i_kind (made (w_or w c))) [] m m' Lmm ltac:(rewrite length_map; exact Lm)) as (b & Eb). rewrite app_nil_r, <- Eg, <- Eg' in Eb.
    assert (Aw : awaited (put_of (twin (w_px w) c)) (got_of (twin (after (w_px w) k p') c))).
    { rewrite Eg'. refine (awaited_front _ m' Gd _ Lm'). cbn [n_take n_put]. intros x I. rewrite O2 in I. exists x. split; [|reflexivity]. rewrite <- (firstn_skipn (len (own cd2 (w_or w c)))). apply in_or_app. now left. }
    destruct (left_of (twin (w_px w) c)) eqn:Lf.
    + unfold left_of, twin in Lf. cbn [X.p_cs] in Lf. destruct (nth_error (m_cs (w_px w)) c) as [u|] eqn:Eu; [|discriminate Lf]. cbn in Lf. apply negb_true_iff in Lf. destruct (step_closed _ _ _ _ c u S0 Eu Lf) as (u' & Eu' & Op & Wi).
      assert (Lf' : left_of (twin (after (w_px w) k p') c) = true) by (unfold left_of, twin; cbn [X.p_cs after m_cs]; rewrite Eu'; cbn; now rewrite Op).
      apply (MvProxy _ _ [] b); cbn [n_put n_take n_emit n_got n_left n_shut]; try reflexivity; try exact Aw; [|exact Eb|intros _; auto].
      cbn [after m_cs] in Pl'. rewrite Eu', Wi, Ea, length_app, Pl in Pl'. destruct a; [now rewrite app_nil_r in Ea |- *|cbn in Pl'; lia].
    + apply (MvProxy _ _ a b); cbn [n_put n_take n_emit n_got n_left n_shut]; try reflexivity; try exact Aw; [exact Ea|exact Eb|discriminate].
  - destruct (Nat.eq_dec c d) as [<-|N]; [right|left; now rewrite !put_off by exact N]. rewrite !put_at in *.
    pose proof (own_grows cd2 hostv _ _ _ Ct2 (eq_rect _ (fun w => Sends hostv (twin (w_px w) c) (w_or w c)) (sends_at j Kj) _ (eq_sym Ew)) Sn' (eq_rect _ (fun w => O.origin_run cd2 (w_or w c)) (runs_at j Kj) _ (eq_sym Ew)) So (eq_rect _ (fun w => forall n a, nth_error (asked (twin (w_px w) c)) n = Some a -> XF.Asked (zs hostv) (X.p_n (twin (w_px w) c)) (X.a_no a) (X.a_text a)) (text_at j Kj) _ (eq_sym Ew))) as Gr.
    destruct (firstn_grow (put_of (twin (w_px w) c)) [] _ _ Gr O1) as (a & Ea). rewrite app_nil_r, <- O2, <- O2' in Ea.
    destruct (NgxBook.made_more (w_or w c) o') as (b & Eb); [destruct (resp_grows cd2 _ _ So) as (x & ->); eexists; reflexivity|].
    apply (MvSource _ _ a b); cbn [n_put n_take n_emit n_got n_left n_shut]; try reflexivity; [exact Ea|exact Eb|]. intros Sh. exfalso. destruct So as [Sd|h0 b0 m0 r Sd _ _ _]; destruct Sd; discriminate Sh.
Qed.

(** ** The history *)
Lemma snp_start : snp 0 = snap0.
Proof. unfold snp, snap0, put_of, got_of, left_of, X.up_gives, twin. rewrite (sw_px _ (Hist.hi_start _ _ _ _ H)), (sw_or _ (Hist.hi_start _ _ _ _ H)). cbn [m0 m_cs X.p_cs]. destruct c; reflexivity. Qed.
Theorem pool_book j : j <= M -> exists t, crun turned made_once t /\ shows t (snp j).
Proof.
  induction j as [|j IH]; intros K; [exists []; split; [constructor|rewrite snp_start; exact shows0]|]. destruct (IH ltac:(lia)) as (t & R & Sh).
  destruct (step_snp j K) as [->|Mv]; [exists t; auto|]. destruct (book_step _ _ _ R Sh (good_at _ K) Mv) as (x & Rx & Sx). exists (t ++ x). auto.
Qed.
Theorem pool_conn_safe j : j <= M -> exists t, crun turned made_once t /\ shows t (snp j) /\ cuts_ok (snp j) /\ attributed (px t) (sc t) /\ ~ Conn_desync (px t) (sc t).
Proof.
  intros K. destruct (pool_book j K) as (t & R & Sh). destruct (same_at j K) as (m & k & A & B). pose proof (same_cuts _ m k A B) as Cu. exists t. do 3 (split; [assumption|]). exact (book_safe t _ R Sh Cu).
Qed.

(** ** What that history has as asked, and for what it takes an octet *)
Lemma resp_later j j' : j <= j' -> j' <= M -> exists x, E_ j' = E_ j ++ x.
Proof.
  induction 1 as [|j' L IH]; intros K; [exists []; symmetry; apply app_nil_r|]. destruct (IH ltac:(lia)) as (x & Ex).
  destruct (Step j' K) as [i e k' _ _ _|k p' _ _ _ _|d v o' _ So _]; cbn [w_or]; [eauto|eauto|]. destruct (Nat.eq_dec c d) as [<-|N]; [rewrite put_at|rewrite put_off by exact N; eauto]. destruct (resp_grows cd2 _ _ So) as (y & ->). rewrite Ex, <- app_assoc. eauto.
Qed.
Lemma used_later j j' u : j <= j' -> j' <= M -> con j = Some u -> exists u', con j' = Some u' /\ X.u_used u <= X.u_used u'.
Proof.
  intros L K E. induction L as [|j' L IH]; [eauto|]. destruct (IH ltac:(lia)) as (v & Ev & Lv). destruct (Step j' K) as [i e k' _ _ _|k p' S0 _ _ _|d w o' _ _ _]; cbn [w_px]; eauto.
  destruct (used_grows _ _ _ _ _ _ S0 Ev) as (v' & Ev' & L'). exists v'. split; [exact Ev'|lia].
Qed.
(** Request [i] is on the wire, from octet [q] on. *)
Definition On_wire (j i q : nat) : Prop := exists u a, con j = Some u /\ nth_error (X.u_att u) i = Some a /\ q = X.a_beg a /\ q < len (X.u_wire u).
Lemma on_twin j i q : On_wire j i q <-> exists x, nth_error (asked (tw j)) i = Some x /\ q = X.a_beg x /\ q < len (X.up_gives (tw j)).
Proof.
  rewrite gives_wire. split.
  - intros (u & a & Eu & Ea & -> & L). rewrite (twin_asked _ _ _ Eu), Eu. eexists. rewrite renum_nth, Ea. cbn. split; [reflexivity|]. auto.
  - intros (x & Ex & -> & L). destruct (con j) as [u|] eqn:Eu; [|lia]. rewrite (twin_asked _ _ _ Eu), renum_nth in Ex. destruct (nth_error (X.u_att u) i) as [a|] eqn:Ea; [|discriminate Ex]. injection Ex as <-. exists u, a. auto.
Qed.
Lemma begins_at j i q : j <= M -> (CL.begins (snp j) i q <-> On_wire j i q).
Proof.
  intros K. rewrite on_twin. pose proof (msgs_pos_at j K) as Po. pose proof (put_len_at j K) as Pl. pose proof (gives_le_at j K) as Gl. pose proof (put_row_at j K) as Rw.
  set (ms := of_p (tw j)) in *. rewrite pieces_len in Gl.
  assert (Pc : forall i x, nth_error (asked (tw j)) i = Some x -> X.a_beg x < len (X.up_gives (tw j)) -> CL.begins (snp j) i (X.a_beg x)).
  { intros i0 x Ax Lt. pose proof (was_put hostv (tw j) (nd j) (sends_at j K) i0 x Ax) as Bg. fold ms in Bg. pose proof (was_long hostv (tw j) (text_at j K) i0 x Ax) as Bl.
    assert (Nx : nth_error (put_of (tw j)) (X.a_beg x) = Some (Piece i0 (mark (head_of (tw j) x) (len (X.a_text x)) 0))).
    { unfold put_of. rewrite nth_error_firstn. destruct (Nat.ltb_spec (X.a_beg x) (len (X.up_gives (tw j)))); [|lia]. rewrite Bg, <- (Nat.add_0_r (total _)). apply piece_nth; [exact (msgs_at _ _ _ _ Ax)|lia]. }
    apply CL.begins_place; cbn [snp n_put]; [exact Rw|exact (nth_low _ _ _ Nx)| |eauto].
    unfold put_of, lasts. rewrite <- firstn_map. fold (lasts (pieces 0 ms)). rewrite cuts_pieces. apply opens_first; [lia|]. rewrite Bg, <- firstn_map. apply cuts_open; [exact Po|]. rewrite length_map. unfold ms, of_p, msgs_of. rewrite length_map. apply Nat.lt_le_incl, nth_error_Some. congruence. }
  split; [|intros (x & Ax & -> & Lt); exact (Pc i x Ax Lt)].
  intros ((Op & Lq) & Nu). unfold put_marks in Op, Lq. rewrite CL.of_puts in Op, Lq. cbn [snp n_put] in Op, Lq. unfold lasts in Lq. rewrite length_map, Pl in Lq.
  assert (Lt : q < total (map snd ms)) by lia. destruct (total_find _ _ Lt) as (n & z & En & Bd). pose proof En as En0. unfold ms, of_p in En. rewrite msgs_snd, nth_error_map in En. destruct (nth_error (asked (tw j)) n) as [x|] eqn:Ax; [|discriminate En]. injection En as <-.
  pose proof (was_put hostv (tw j) (nd j) (sends_at j K) n x Ax) as Bg. fold ms in Bg. rewrite <- firstn_map in Bg. rewrite <- Bg in Bd.
  assert (q = X.a_beg x) as ->.
  { destruct (Nat.eq_dec q (X.a_beg x)) as [E|N]; [exact E|exfalso]. destruct q as [|q]; [lia|]. cbn [opens] in Op. unfold put_of, lasts in Op. rewrite <- firstn_map in Op. change (map (fun x : piece => is_last (p_mark x)) (pieces 0 (put_msgs (tw j)))) with (lasts (pieces 0 ms)) in Op || idtac. fold (lasts (pieces 0 (put_msgs (tw j)))) in Op. rewrite cuts_pieces, nth_error_firstn in Op. destruct (q <? _); [|discriminate Op].
    pose proof (cut_nth _ _ _ (q - X.a_beg x) En0 ltac:(lia)) as Cn. rewrite <- Bg in Cn. replace (X.a_beg x + (q - X.a_beg x)) with q in Cn by lia. change (put_msgs (tw j)) with ms in Op. rewrite Op in Cn. injection Cn as Cn. symmetry in Cn. destruct (len (X.a_text x)); [discriminate Cn|]. apply Nat.eqb_eq in Cn. lia. }
  exists x. split; [|auto]. destruct (Pc n x Ax Lq) as (_ & Nu'). congruence.
Qed.
(** What the origin answered was on the wire. *)
Lemma answered_wire j i : j <= M -> i < len (E_ j) -> exists q, On_wire j i q.
Proof.
  intros K L. destruct (own_begun cd2 hostv (tw j) (nd j) Ct2 (sends_at j K) (runs_at j K) (text_at j K) (gives_at j K) i L) as (x & Ix & Ex). rewrite (proj2 (own_put j K)) in Ix.
  assert (Ip : In x (put_of (tw j))) by (rewrite <- (firstn_skipn (len (own cd2 (nd j)))); apply in_or_app; now left). apply In_nth_error in Ip as (q & Nq). pose proof (nth_low _ _ _ Nq) as Lq. rewrite (put_len_at j K) in Lq.
  unfold put_of in Nq. rewrite nth_error_firstn in Nq. destruct (q <? _); [|discriminate Nq]. pose proof (piece_where _ _ _ _ Nq) as Wh. rewrite Ex, Nat.sub_0_r in Wh.
  pose proof (resp_few j K) as Rf. destruct (nth_error (asked (tw j)) i) as [a|] eqn:Ea; [|apply nth_error_None in Ea; lia]. pose proof (was_put hostv (tw j) (nd j) (sends_at j K) i a Ea) as Bg. unfold of_p in Bg. unfold put_msgs in Wh.
  exists (X.a_beg a). apply on_twin. exists a. split; [exact Ea|]. split; [reflexivity|]. lia.
Qed.
(** An octet that nginx has read as a part of its response [r]. *)
Lemma taken_at j u r q : j <= M -> con j = Some u -> In r (X.u_rd u) -> X.r_beg r <= q < XO.rd_to u r -> CL.used_at (snp M) tt q (X.r_for r) /\ exists a, On_wire M (X.r_for r) a.
Proof.
  intros K Eu Ir Q. apply In_nth_error in Ir as (i & Er). destruct (row_at cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do c j u i r K Eu Er) as ((Li & _ & _ & Fo & _) & _). rewrite Fo.
  destruct (got_there h c j u i r Eu Er) as (g & G & _). destruct (PoolUp.got_of cc cd1 cd2 hostv Ct1 Ct2 Nh Exp h M H Do c j i _ _ _ _ K G) as (e & Ee & _ & Bg & Up & _).
  destruct (resp_later j M K (le_n M)) as (x & Ex). pose proof (more_nth _ _ _ _ (ex_intro _ x Ex) Ee) as EM.
  assert (U0 : q < X.u_used u). { destruct (rows_at cc cd1 cd2 hostv h M H c _ _ K Eu) as (Rw & _). unfold XO.rd_to in Q. destruct (X.r_end r) as [b|] eqn:En; [pose proof (rk_end _ Rw _ _ _ Er En); lia|lia]. }
  destruct (used_later j M u K (le_n M) Eu) as (v & Ev & Lv). destruct (used_front M v (le_n M) Ev) as (Fr & Le). assert (Eg : got_of (tw M) = used_k v) by (unfold got_of, twin; cbn [X.p_cs]; rewrite Ev; reflexivity). split.
  - unfold CL.used_at. cbn [snp n_got]. rewrite Eg, Fr, length_firstn, kinds_len, firstn_firstn, !Nat.min_l by lia. split; [lia|].
    assert (B1 : upto (E_ M) i = X.r_beg r) by (rewrite Ex, upto_more by lia; symmetry; exact Bg). assert (B2 : upto (E_ M) (S i) = upto (E_ j) (S i)) by (rewrite Ex, upto_more by lia; reflexivity).
    rewrite <- B2, (upto_next _ _ _ EM), B1 in Up. replace q with (upto (E_ M) i + (q - upto (E_ M) i)) by lia. rewrite upto_total at 1. symmetry. eapply kinds_at; [exact (lens_at_ M (le_n M))|exact (lens_at _ _ _ EM)|lia].
  - apply (answered_wire M i (le_n M)). apply nth_error_Some. congruence.
Qed.
End WORLD.
