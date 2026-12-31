(** * IV1070, IV1072 (file DeltaSeqSafe): no desync, for any number of requests
      on one kept connection

    [Swide h M]: [h 0], ..., [h M] are states of a run of [DeltaSeqJoint]:
    HAProxy before nginx on one connection, any octets from the client, any
    finite number of requests, with a length or in chunks, each answered in
    time, early or not at all.

    - [s_laid]: the facts of its tables lie as [Laid_g] says.  [lg_took] and
      [lg_next] are among them, for every request;
    - [s_part]: what nginx has read of a request in part.  The place is that
      of its own parser ([PartRead.half]), in the header section and in a
      body of either form ([DeltaSeqHalf.half_reading]);
    - [s_shut]: HAProxy can send no more octet of a request ([dead]).  That a
      stream was let go is not enough (IV-F37);
    - [seq_no_desync]: there is no desync in the sense of SD 2.0;
    - [s_dec_there]: each response to the client that was made of a response
      of nginx has its record, with the first moment HAProxy had read the one
      and the first at which it had decided on the other;
    - with the runs of IV-XIV-D2-A as the other case:
      [DeltaSeqWide.either_no_desync].

    As before nothing is said of what the client meant by its octets
    ([Of_client]).  No axiom. *)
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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := (map (@length byte)).
Local Abbreviation texts := NgxFacts.texts.

Section SAFE.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)) (HM : HeadMarks (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KA : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KA.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Local Abbreviation cd := (ocd V Call Disp PCall KA IR BR CR K0 Expects).
Variables (Cl : bytes -> bytes -> bytes -> Prop) (B : octs).
Hypothesis LB : length B <= cap.
Local Abbreviation SeqP := (seq_proxy K Kq C kf cap B).
Local Abbreviation J := (Compose.joint SeqP (sq_origin cd)).
Local Abbreviation Run := (jo_run SeqP (sq_origin cd) Cl B).
Local Abbreviation Step := (jo_step SeqP (sq_origin cd) Cl).
Local Abbreviation px := (@jo_px SeqP (sq_origin cd)).
Local Abbreviation ng := (@jo_or SeqP (sq_origin cd)).
Local Abbreviation nt := (@jo_net SeqP (sq_origin cd)).
Local Abbreviation hp j := (h_p (hx_b K (px j))).
Local Abbreviation hg j := (h_log (hx_b K (px j))).
Local Abbreviation bk j := (p_back (hp j)).
Local Abbreviation asks j := (hx_t K (px j)).


(** ** Histories *)
Local Abbreviation line_t := (conn * dir)%type.
Local Abbreviation tab_ := (tab_s K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation way_ := (way_s K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation TabFact_g := DeltaPendTab.TabFact_g.
Record Swide (h : nat -> J) (M : nat) : Prop := mkSwide { sq_start : Run (h 0); sq_steps : forall k, k < M -> Step (h k) (h (S k)) }.
(** Response [p] of HAProxy was made of response [ca_src] of nginx; HAProxy
    had read that one at [ca_read] first, and decided on its own at [ca_made]
    first. *)
Definition s_dec (h : nat -> J) (M p : nat) (c : cause) : Prop := ca_made c <= M /\ nth_error (map wv_src (g_wr (hg (h (ca_made c))))) p = Some (Some (ca_src c)) /\
  First (fun k => length (g_wr (hg (h k)))) p (ca_made c) /\ First (fun k => length (g_rd (hg (h k)))) (ca_src c) (ca_read c) /\ ca_read c <= ca_made c.
Definition S_facts (h : nat -> J) (M : nat) : nat -> gfact -> Prop := TabFact_g (fun k => tab_ (h k)) (fun k => way_ (h k)) M (s_dec h M).
Definition s_part (h : nat -> J) (M k : nat) (c : conn) (w : dir) (i a z : nat) : Prop := k <= M /\ c = Back /\ w = ToServer /\ i = length (D.s_lives (ng (h k))) /\ PartRead.half (ng (h k)) = Some (a, z).
Definition s_shut (h : nat -> J) (k : nat) (c : conn) : Prop := c = Back /\ dead (bk (h k)) = true.
Section HIST.
Variables (h : nat -> J) (M : nat).
Hypothesis A : Swide h M.
Lemma sw_run k : k <= M -> Run (h k).
Proof. induction k as [|k IH]; intros Lk; [exact (sq_start _ _ A)|]. eapply JoStep; [apply IH; lia|apply (sq_steps _ _ A); lia]. Qed.
Lemma sw_sound k : k <= M -> Sound_w (tab_ (h k)) (way_ (h k)).
Proof. intros Lk. exact (sound_s K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB _ (sw_run k Lk)). Qed.
Lemma sw_on1 k : k < M -> On_w (tab_ (h k)) (way_ (h k)) (tab_ (h (S k))) (way_ (h (S k))).
Proof. intros Lk. exact (on_s K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ _ (sw_run k ltac:(lia)) (sq_steps _ _ A k Lk)). Qed.
Lemma sw_on k k' : k <= k' -> k' <= M -> On_w (tab_ (h k)) (way_ (h k)) (tab_ (h k')) (way_ (h k')).
Proof. intros L. induction L as [|k' L IH]; intros Lk; [apply on_w_refl|]. eapply on_w_trans; [apply IH; lia|apply sw_on1; lia]. Qed.
Lemma s_dec_ok p c : s_dec h M p c -> ca_made c <= M /\ nth_error (t_src (tab_ (h (ca_made c)))) p = Some (Some (ca_src c)).
Proof. intros (Lm & E & _). split; [exact Lm|exact E]. Qed.
Theorem s_laid : Laid_g (S_facts h M) M.
Proof. exact (table_laid_g _ _ M _ sw_sound sw_on s_dec_ok). Qed.
Local Abbreviation G := (S_facts h M).

(** *** The records are there *)
Theorem s_dec_there p m : nth_error (map wv_src (g_wr (hg (h M)))) p = Some (Some m) -> exists c, s_dec h M p c /\ ca_src c = m.
Proof.
  intros E. assert (Lp : p < length (g_wr (hg (h M)))) by (rewrite <- (length_map wv_src); apply nth_error_Some; congruence).
  destruct (DeltaJoint.first_there cap (fun k => length (g_wr (hg (h k)))) p M Lp) as (md & Lm & F1).
  assert (Em : nth_error (map wv_src (g_wr (hg (h md)))) p = Some (Some m)).
  { destruct (on_src _ _ (ow_t _ _ _ _ (sw_on md M Lm (le_n _)))) as (y & Ey). cbn [trim t_src tab_s] in Ey. rewrite Ey, nth_error_app1 in E by (rewrite length_map; exact (proj1 F1)). exact E. }
  rewrite nth_error_map in Em. destruct (nth_error (g_wr (hg (h md))) p) as [w|] eqn:Ew; [|discriminate Em]. cbn in Em. injection Em as Em.
  destruct (HapFacts.pa_wr _ _ (pair_seq K Kq C kf cap B _ (proj1 (run_two K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B _ (sw_run md Lm)))) w m (nth_error_In _ _ Ew) Em) as (e & Er & _).
  destruct (DeltaJoint.first_there cap (fun k => length (g_rd (hg (h k)))) m md ltac:(apply nth_error_Some; congruence)) as (rd & Lr & F2).
  exists (Cause m rd md). split; [|reflexivity]. split; [exact Lm|]. cbn [ca_made ca_src ca_read]. split; [rewrite nth_error_map, Ew; cbn; congruence|]. split; [exact F1|]. split; [exact F2|exact Lr].
Qed.

(** *** What nginx has in part *)
Lemma s_sent k : k <= M -> old G k (FSent Back ToServer (b_sent (bk (h k)))).
Proof. intros Lk. split; [exact Lk|]. apply tsent. reflexivity. Qed.
Theorem s_ask k c i a z : s_part h M k c ToServer i a z -> exists m b s, Ask_ G k c i a m b /\ old G k (FSent c ToServer s) /\ a < z <= a + m /\ z <= length s.
Proof.
  intros (Lk & -> & _ & -> & Eh). pose proof (sw_run k Lk) as R. destruct (run_two K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B _ R) as (R1 & R2).
  destruct (run_order K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ R) as ((z0 & Ez) & (L1 & L2) & _). pose proof (put_order K Kq C kf cap B _ R1) as (Op & _).
  destruct (row K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB _ R1 (run_counts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R)) as (os & y & Rw & Sh). destruct (reqs_of _ (rw_ok _ _ _ _ Rw)) as (qs & Os).
  assert (Ew : zs (concat os) = D.s_got (ng (h k)) ++ (z0 ++ zs y)) by (rewrite (rw_text _ _ _ _ Rw), zs_app, Ez, <- app_assoc; reflexivity).
  destruct (half_reading on V Call Disp PCall KA CS K0 os qs Os Sh _ _ _ (sq_line V Call Disp PCall KA IR BR CR K0 Expects IRm BRm BRi CRm _ R2) Ew Eh) as (u & Eu & Ea & Lz & Le & Lg). cbn [fst snd] in *.
  set (n := length (D.s_lives (ng (h k)))) in *. set (T := asks (h k)) in *. pose proof (rw_len _ _ _ _ Rw) as Ql. fold T in Ql. pose proof (rw_t _ _ _ _ Rw) as Qt. fold T in Qt.
  assert (Lo : n < length os) by (apply nth_error_Some; congruence). assert (Lb : length (b_sent (bk (h k))) <= length (b_put (bk (h k)))) by (rewrite Op, !length_app; lia).
  assert (Fr : length (concat (firstn n os)) = length (concat (firstn n T))).
  { apply concat_len. pose proof (f_equal (firstn n) Qt) as X. rewrite firstn_firstn, Nat.min_l in X by lia. rewrite !firstn_map in X. symmetry. exact X. }
  destruct (nth_error T n) as [t|] eqn:Et.
  - assert (Lt : length t = length u). { pose proof (map_nth_error (@length byte) _ _ Et) as X. rewrite Qt, nth_error_firstn in X. destruct (n <? length T); [|discriminate X]. rewrite (map_nth_error (@length byte) _ _ Eu) in X. congruence. }
    exists (length t), true, (b_sent (bk (h k))). split; [|split; [exact (s_sent k Lk)|lia]]. apply K_all. split; [exact Lk|]. apply tput. exists t. cbn [tab_s a_us a_z]. fold T. split; [exact Et|]. split; [rewrite Ea, Fr; reflexivity|]. split; [reflexivity|lia].
  - apply nth_error_None in Et. assert (En : n = length T) by lia. rewrite Fr, En, firstn_all in Ea.
    exists (length (b_put (bk (h k))) - length (concat T)), false, (b_sent (bk (h k))). split; [|split; [exact (s_sent k Lk)|lia]]. apply (K_part _ _ _ _ _ _ (dead (bk (h k)))). split; [exact Lk|]. cbn [pn_c pn_no pn_at pn_len pn_up].
    unfold way_s, base. cbn [tab_s a_us]. fold T. rewrite (proj2 (Nat.ltb_lt _ _)) by lia. auto.
Qed.
Theorem s_rsp k c i a z : s_part h M k c ToClient i a z -> exists s, old G k (FSent c ToClient s) /\ a < z <= length s /\
  ((exists p t fin, old G k (FGave c p i a t fin) /\ z <= a + length t) \/ exists g, c = Front /\ old G k (FGoing g) /\ go_at g = a /\ go_no g = i /\ z <= a + length (go_text g)).
Proof. intros (_ & _ & Q & _). discriminate Q. Qed.

(** *** Closed *)
Lemma dead_on k k' : k <= k' -> k' <= M -> dead (bk (h k)) = true -> dead (bk (h k')) = true /\ b_sent (bk (h k')) = b_sent (bk (h k)).
Proof.
  intros L. induction L as [|k' L IH]; intros Lk D; [auto|]. destruct (IH ltac:(lia) D) as (D1 & E1). pose proof (sw_run k' ltac:(lia)) as R. pose proof (sq_steps _ _ A k' Lk) as S0. destruct (run_two K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B _ R) as (R1 & _).
  destruct (seq_inv K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB _ R1) as (_ & [_ _ _ _ _ Pt]). pose proof (put_order K Kq C kf cap B _ R1) as Ko.
  destruct S0 as [c p r o x H|c p r o p' (H & Dm) H1 H2|c p r o x H|c p r o o' H H1]; cbn [jo_px] in *; auto.
  destruct (put_step K Kq C kf cap _ _ _ _ H Pt Ko) as (_ & [(_ & Dd)|(u & _ & Nd & _)]); [|congruence]. destruct (Dd D1) as (_ & X & Y). split; [exact Y|congruence].
Qed.
Theorem s_stop k k' c z z' : s_shut h k c -> old G k (FSent c ToServer z) -> old G k' (FSent c ToServer z') -> length z' <= length z.
Proof.
  intros (-> & D) (Lk & Z) (Lk' & Z'). apply tsent in Z, Z'. subst z z'. destruct (Nat.le_ge_cases k k') as [L|L].
  - cbn [tab_s a_z]. rewrite (proj2 (dead_on k k' L Lk' D)). apply le_n.
  - exact (ow_z _ _ _ _ (sw_on k' k L Lk) Back).
Qed.

(** ** What the programs did, and no desync *)
Local Abbreviation asks_line := ((Front, ToServer) : line_t).
Definition s_all : TRDesync.deed line_t -> Prop := Did_g G (s_part h M) (s_shut h).
Definition S_deeds (d : TRDesync.deed line_t) : Prop := s_all d /\ ~ Of_client d.
Definition S_took (l : line_t) (x : nat) (n : xid) : Prop := Took_g G (s_part h M) l x n /\ l <> asks_line.
Definition S_unsent (l : line_t) (x : nat) : Prop := TRHistMade.Nowhere S_deeds l x /\ l <> asks_line.
Lemma s_unsent l x : S_unsent l x -> Unsent_g G (s_part h M) (s_shut h) l x.
Proof. intros (N & Nl) a z e D. apply (N a z e). split; [exact D|]. exact Nl. Qed.
Theorem seq_no_desync : ~ TRUnits.Desync_u S_deeds S_took S_unsent.
Proof.
  intros D. apply (no_desync_g G M (s_part h M) (s_shut h) s_laid s_ask s_rsp s_stop). fold s_all.
  assert (Le : forall d, S_deeds d -> s_all d) by (intros d (X & _); exact X). apply TRUnits.desync_u_is in D. apply TRUnits.desync_u_is.
  destruct D as [D|(l & x & n & (T & _) & U)]; [left; exact (TRDesync.desync_more _ _ Le D)|right]. exists l, x, n. split; [exact T|exact (s_unsent _ _ U)].
Qed.
End HIST.
End SAFE.
