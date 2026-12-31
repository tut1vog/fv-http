(** * DELTA-IV-C (file HcGot): what HAProxy has taken of its client

    HAProxy cuts the octets of its client into requests where its parser ends
    each one ([DeltaSeqCut.reqs]), and goes on with the next one behind that.
    - [had_ends], [had_now], [got_units]: what it has taken: the requests
      that it has read to their ends, and, of the one that it reads now, the
      first octet, if it has any octet of it;
    - [Low], [low_run]: a request that a stream was opened for, or that an
      answer or a request to the server is numbered with, is one of these;
    - [refused_some]: when the parser refuses, or finds the buffer full, it
      has an octet of the request at hand.  This is where IV-F43 is: there is
      no stream then, and what is written is for that request.
    Nothing is assumed about what the client sends.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HFOctets.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From NginxFV Require SpecChunked.
From FvNgxBridge Require ReqLineStep IVNgxTarget ImplDecide.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import HapFeedOut HapFeed.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxChunk.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxPartial.
From DMJoint Require Import NgxCorr NgxReadsAs ChunkReads RespAgree.
From DMHaproxy Require Import HapProxy.
From DMHaproxy Require HapFacts.
From FvHttp Require Import RRole HFSeq HFXOctets.
From IVLife Require Import RplyLook RplyPart RespEvents.
From IVDelta Require Import DeltaCover DeltaWhose DeltaDuo DeltaJoint DeltaFact DeltaLaid DeltaTable DeltaPend DeltaPendTab.
From IVDelta Require Import DeltaAnySpans DeltaAnyRead DeltaAnyText DeltaChunkOut DeltaChunkMsg DeltaChunkRead DeltaSeqHap DeltaSeqMsg DeltaSeqPut DeltaSeqNow DeltaSeqHead DeltaSeqNgx DeltaSeqRead DeltaSeqJoint DeltaSeqAns DeltaSeqCut DeltaSeqTab DeltaSeqHalf.
From IVDelta Require Import DeltaGiveUp DeltaFactTR DeltaCore DeltaHalf DeltaReuse DeltaAnySafe.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice TRHistMade.
From DMJoint Require PartRead.
From IVDelta Require Import DeltaSeqSafe DeltaMixHap DeltaMixJoint DeltaMixTab.
From DMSource Require Import EarlyConn EarlyFacts.
From DMAttr Require Import LineCuts ConnRun ConnSide ConnBook ConnUnits ConnReal.
From IVLife Require HapOutput.
From IVHapConn Require Import HcUnits HcHap.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := (map (@length byte)).
Lemma last_contig l : forall a z, Contig a l z -> last (map snd l) a = z.
Proof.
  induction l as [|(b, c) l IH]; intros a z H; cbn [Contig] in H; [exact H|]. destruct H as (_ & _ & H). pose proof (IH _ _ H) as E. destruct l as [|p l]; [exact E|]. cbn [map] in *. cbn [last] in *. rewrite <- E. destruct l as [|q l]; [reflexivity|].
  cbn [map last]. clear. revert q. induction l as [|x l IH]; intros q; [reflexivity|exact (IH x)].
Qed.

Section HAP.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Variable B : octs.
Hypothesis LB : length B <= cap.
Local Abbreviation Run := (seq_run K Kq C kf cap B).
Local Abbreviation Step := (hxstep K Q kf cap).
Local Abbreviation Ds := (DStep K Q (no_undo K) cap).
Local Abbreviation hc x := (h_c (hx_b K x)).
Local Abbreviation hp x := (h_p (hx_b K x)).
Local Abbreviation hg x := (h_log (hx_b K x)).
Local Abbreviation cur c := (snd (c_at c)).

(** ** An octet of the request at hand *)
Definition No_way (w : dst K) : Prop := (exists s i, d_stat K w = HapDemux.DRefuse s i) \/ d_stat K w = HapDemux.DLimit.
Definition Bare (w : dst K) : Prop := (exists k, d_st K w = MHdr k) /\ d_buf K w = [] /\ ~ No_way w.
Lemma bare_run b tr x : DRun K Q (no_undo K) cap b tr x -> b = [] -> d_recvd K tr = [] -> Bare (snd x).
Proof.
  induction 1 as [Lb|tr x e y R IH S]; intros -> E.
  - split; [eexists; reflexivity|]. split; [reflexivity|]. intros [(s & i & X)|X]; discriminate X.
  - unfold d_recvd in E. rewrite flat_map_app in E. apply app_eq_nil in E as (E1 & E2). cbn [flat_map] in E2. rewrite app_nil_r in E2. destruct (IH eq_refl E1) as ((k & H) & Bf & N).
    destruct S; cbn [snd dev_recv] in *; try congruence; try (exfalso; unfold inbody in *; intuition congruence); unfold Bare, No_way in *; cbn [set_buf set_eos set_stat set_sc set_body set_tlr set_req set_hdr d_st d_buf d_stat] in *;
      try (split; [eauto|]; split; [auto|]; auto; intros [(? & ? & X)|X]; discriminate X).
    + rewrite H. cbn. rewrite Bf, skipn_nil. split; [eauto|]. auto.
    + split; [eauto|]. rewrite Bf, skipn_nil. split; [reflexivity|]. intros [(? & ? & X)|X]; discriminate X.
Qed.
Definition had_ends (x : hx K) : nat := length (concat (reqs K x)).
Definition had_now (x : hx K) : bool := (length (ends K x) =? c_n (hc x)) && (had_ends x <? length (c_had (hc x))).
Definition got_size (x : hx K) : nat := had_ends x + if had_now x then 1 else 0.
Definition got_units (x : hx K) : list piece := units (len (reqs K x)) (got_size x).
Lemma ends_len x : Run x -> length (ends K x) = c_n (hc x) + if is_whole K (cur (hc x)) then 1 else 0.
Proof. intros R. unfold ends. rewrite length_map. exact (upto_len K Kq C kf cap B _ (cli_run K Kok Kq C kf OK QOK IO cap B LB x R)). Qed.
Lemma ends_sum x : Run x -> had_ends x = last (ends K x) 0 /\ had_ends x <= length (c_had (hc x)).
Proof.
  intros R. pose proof (ends_run K Kok Kq C kf OK QOK IO cap B LB x R) as A. unfold had_ends, reqs. rewrite (cuts_all _ _ _ A). assert (Le : last (ends K x) 0 <= length (c_had (hc x))).
  { revert A. generalize (ends K x) (length (c_had (hc x))) 0. clear. intros l. induction l as [|e l IH]; intros z a H; [exact H|]. destruct H as (_ & H). pose proof (IH _ _ H) as L. destruct l as [|b l]; [exact L|]. cbn [last] in *. destruct l; [exact L|]. cbn [last] in *. clear - L. revert L. generalize n. clear. intros n. revert n. induction l as [|x l IH]; intros n; [auto|exact (IH x)]. }
  unfold at_place. cbn [fst snd skipn]. rewrite Nat.sub_0_r, length_firstn. split; [apply Nat.min_l; exact Le|]. etransitivity; [apply Nat.le_min_l|exact Le].
Qed.
Theorem now_some x : Run x -> Past K (cur (hc x)) \/ No_way (cur (hc x)) -> is_whole K (cur (hc x)) = false -> had_now x = true.
Proof.
  intros R H W. pose proof (ends_len x R) as Le. rewrite W, Nat.add_0_r in Le. unfold had_now. rewrite Le, Nat.eqb_refl. cbn [andb]. apply Nat.ltb_lt. rewrite (proj1 (ends_sum x R)).
  destruct (cli_run K Kok Kq C kf OK QOK IO cap B LB x R) as [(g & tr & L & Lg & Lh & Eu) _]. destruct (from_contig K Kok Kq C kf OK IO cap _ _ _ _ _ L false B (length B) eq_refl LB (le_n _)) as (Ct & e1 & B1 & tr1 & R1 & E1 & E2 & _). rewrite Nat.sub_diag in Ct.
  unfold ends. rewrite Eu. unfold upto_now. rewrite W, app_nil_r, (last_contig _ _ _ Ct). pose proof (got_from_all K g tr (length B)) as Ga. unfold octs, bytes in *.
  destruct B1 as [|b B1]; [|cbn [length] in E2; lia]. destruct (d_recvd K tr1) as [|d D1] eqn:Ed; [|rewrite <- E1 in Ga; cbn [length] in Ga, E2; lia].
  destruct (bare_run _ _ _ R1 eq_refl Ed) as ((k & S0) & _ & N). exfalso. destruct H as [H|H]; [exact (H k S0)|exact (N H)].
Qed.
(** The request [i] was taken, or some of it was. *)
Definition Begun_h (x : hx K) (i : nat) : Prop := i < length (ends K x) \/ i = length (ends K x) /\ had_now x = true.
Lemma begun_h x i : Run x -> Begun_h x i -> i <= length (len (reqs K x)) /\ total (firstn i (len (reqs K x))) < got_size x.
Proof.
  intros R H. assert (Lr : length (len (reqs K x)) = length (ends K x)) by (rewrite length_map; unfold reqs; generalize 0; induction (ends K x) as [|e l IH]; intros a; [reflexivity|cbn; f_equal; apply IH]).
  assert (Po : Forall (lt 0) (len (reqs K x))) by (apply Forall_forall; intros z I; apply in_map_iff in I as (u & <- & I); exact (reqs_some K Kok Kq C kf OK QOK IO cap B LB x u R I)).
  assert (Tt : total (len (reqs K x)) = had_ends x) by apply total_len. unfold got_size. destruct H as [H|(-> & H)].
  - split; [lia|]. destruct (nth_error (len (reqs K x)) i) as [z|] eqn:E; [|apply nth_error_None in E; lia]. pose proof (proj1 (Forall_forall _ _) Po z (nth_error_In _ _ E)). pose proof (total_mono (len (reqs K x)) (S i) (length (len (reqs K x))) ltac:(lia)) as M. rewrite firstn_all, Tt in M.
    pose proof (firstn_next _ _ _ E) as F. rewrite F, total_app in M. cbn in M. lia.
  - rewrite H, <- Lr, firstn_all, Tt. split; [apply le_n|lia].
Qed.
Lemma begun_on x x' i : Run x -> Step x x' -> Run x' -> Begun_h x i -> Begun_h x' i.
Proof.
  intros R S R' H. assert (M : More (c_upto (hc x)) (c_upto (hc x')) /\ More (c_had (hc x)) (c_had (hc x')) /\ c_n (hc x) <= c_n (hc x')).
  { assert (Rf : forall {T : Type} (l : list T), More l l) by (intros T l; exists []; symmetry; apply app_nil_r). destruct S; cbn [hx_b with_back h_c]; try (split; [apply Rf|split; [apply Rf|lia]]);
      match goal with X : hstep _ _ _ _ _ _ |- _ => split; [apply (HapFacts.hstep_onward _ _ _ _ _ _ X)|]; split; [apply (HapFacts.hstep_onward _ _ _ _ _ _ X)|]; destruct X; cbn [h_c feed c_n]; lia end. }
  destruct M as ((y & E) & (d & F) & N). assert (Ee : ends K x' = ends K x ++ map snd y) by (unfold ends; now rewrite E, map_app). destruct H as [H|(-> & H)]; [left; rewrite Ee, length_app; lia|].
  unfold had_now in H. apply andb_true_iff in H as (H1 & H2). apply Nat.eqb_eq in H1. apply Nat.ltb_lt in H2. pose proof (ends_len x' R') as L'. destruct (Nat.eq_dec (length (ends K x')) (length (ends K x))) as [Q0|Q0]; [right|left; rewrite Ee, length_app in *; lia].
  split; [symmetry; exact Q0|]. assert (y = []) as -> by (rewrite Ee, length_app, length_map in Q0; destruct y; [reflexivity|cbn in Q0; lia]). cbn [map] in Ee. rewrite app_nil_r in Ee. unfold had_now. apply andb_true_iff. split; [apply Nat.eqb_eq; rewrite Ee in *; lia|].
  apply Nat.ltb_lt. rewrite (proj1 (ends_sum x' R')), Ee, <- (proj1 (ends_sum x R)), F, length_app. lia.
Qed.
Theorem refused_some x : Run x -> No_way (cur (hc x)) -> p_got (hp x) = c_n (hc x) -> Begun_h x (p_got (hp x)).
Proof.
  intros R N G. rewrite G. pose proof (ends_len x R) as Le. destruct (is_whole K (cur (hc x))) eqn:W; [left; lia|right]. split; [lia|]. exact (now_some x R (or_intror N) W).
Qed.

(** ** The numbers *)
Record Low (x : hx K) : Prop := mkLow {
  lo_got : p_got (hp x) <= c_n (hc x) \/ p_got (hp x) = S (c_n (hc x)) /\ Past K (cur (hc x));
  lo_wr : forall w, In w (g_wr (hg x)) -> wv_no w < p_got (hp x);
  lo_heap : forall a s, p_heap (hp x) a = Some s -> so_no s < p_got (hp x);
  lo_for : forall i, In i (g_for (hg x)) -> i < p_got (hp x) }.
Lemma upd_low h a o n : (forall b s, h b = Some s -> so_no s < n) -> (forall s, o = Some s -> so_no s < n) -> forall b s, upd h a o b = Some s -> so_no s < n.
Proof. intros H Ho b s. unfold upd. destruct (Nat.eqb b a); eauto. Qed.
Lemma low_base s s' w t t' w' : hstep K Q kf cap s s' -> Low (HX K s w t) -> Low (HX K s' w' t').
Proof.
  intros S [G W H F]. destruct S; constructor; cbn [hx_b h_c h_p h_log feed c_at c_n p_got p_heap g_wr g_for open_stream with_heap] in *; try exact G; try exact W; try exact F; try exact H.
  all: try (destruct G as [G|(G & P)]; [left; exact G|right; split; [exact G|]; match goal with X : Ds _ _ _ |- _ => exact (past_step _ _ _ _ _ _ X P) end]).
  all: try (intros w0 I; apply in_app_iff in I as [I|[<-|[]]]; [exact (W _ I)|cbn [wv_no]]).
  all: try (match goal with X : _ = Some ?s |- pred _ < _ => pose proof (H _ _ X); lia end).
  all: try (apply upd_low; [exact H|]; first [discriminate|intros ? [= <-]; cbn [so_no]; match goal with X : ?h ?a = Some ?s |- so_no ?s < _ => exact (H _ _ X) end]).
  - right. split; [congruence|]. match goal with X : d_st K (cur c) = MData \/ _ |- _ => destruct X as [X|X]; intros k; congruence end.
  - intros w0 I. pose proof (W _ I). lia.
  - apply upd_low; [intros b s E; pose proof (H _ _ E); lia|intros ? [= <-]; cbn [so_no]; lia].
  - intros i I. pose proof (F _ I). lia.
  - left. lia.
  - intros i0 I. apply in_app_iff in I as [I|[<-|[]]]; [exact (F _ I)|exact (H _ _ H0)].
Qed.
Theorem low_run x : Run x -> Low x.
Proof.
  induction 1 as [|x x' R IH S _]; [constructor; cbn; [lia|intros w []|discriminate|intros i []]|]. destruct S; try (eapply low_base; eassumption); destruct IH as [G W Hh F].
  - constructor; cbn [hx_b h_c h_p h_log p_got p_heap open_stream] in *; [right; split; [congruence|assumption]|intros w0 I; pose proof (W _ I); lia| |intros i I; pose proof (F _ I); lia].
    apply upd_low; [intros b s E; pose proof (Hh _ _ E); lia|intros ? [= <-]; cbn [so_no]; lia].
  - constructor; assumption.
  - constructor; assumption.
  - constructor; assumption.
  - constructor; assumption.
  - constructor; cbn [hx_b h_c h_p h_log p_got p_heap g_wr g_for] in *; [exact G| | |exact F].
    + intros w0 I. apply in_app_iff in I as [I|[<-|[]]]; [exact (W _ I)|]. cbn [wv_no]. match goal with X : ?h ?a = Some _ |- _ => pose proof (Hh _ _ X); lia end.
    + apply upd_low; [exact Hh|]. intros ? [= <-]. match goal with X : ?h ?a = Some _ |- _ => exact (Hh _ _ X) end.
Qed.
Theorem got_begun x i : Run x -> i < p_got (hp x) -> Begun_h x i.
Proof.
  intros R L. pose proof (ends_len x R) as Le. destruct (lo_got _ (low_run x R)) as [G|(G & P)]; [left; lia|]. destruct (is_whole K (cur (hc x))) eqn:W; [left; lia|].
  destruct (Nat.eq_dec i (c_n (hc x))) as [->|N]; [right; split; [lia|exact (now_some x R (or_introl P) W)]|left; lia].
Qed.
End HAP.
Print Assumptions got_begun.
Print Assumptions refused_some.
