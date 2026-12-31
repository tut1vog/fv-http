(** * IV1080 (file DeltaMixSafe): no desync, with any number of requests,
      responses under way and refusals in one run

    [Mwide h M]: [h 0], ..., [h M] are states of a run of [DeltaMixJoint]:
    HAProxy before nginx on one connection; any octets from the client; any
    finite number of requests, with a length or in chunks, answered in time,
    early or not at all; each response written whole, or passed on while it
    comes, and cut when the client's side ends before; and a response of
    HAProxy's own when its parser refuses the octets that come next.  These
    may stand together in any order that the steps allow.

    - [m_laid], [m_ask], [m_rsp], [m_stop]: what [DeltaPend.no_desync_g]
      asks.  [m_rsp] is about something here: of the response under way
      HAProxy has read the head and a part of the content ([m_part]);
    - [mix_no_desync]: there is no desync in the sense of SD 2.0;
    - [m_dec_there]: each response to the client that is made of one of nginx
      has its record: the first moment HAProxy had taken that one up ([taken])
      and the first at which it had decided on this one;
    - [mix_embeds], [mix_deeds], [mix_took], [mix_unsent]: the runs of
      [DeltaSeqSafe.Swide] are a case, with the same deeds.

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
From IVDelta Require Import DeltaSeqSafe DeltaMixHap DeltaMixJoint DeltaMixTab.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := (map (@length byte)).
Local Abbreviation texts := NgxFacts.texts.

Section MIX.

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
Local Abbreviation MixP := (mix_proxy K Kq C kf cap B).
Local Abbreviation J := (Compose.joint MixP (sq_origin cd)).
Local Abbreviation Run := (jo_run MixP (sq_origin cd) Cl B).
Local Abbreviation Step := (jo_step MixP (sq_origin cd) Cl).
Local Abbreviation px := (@jo_px MixP (sq_origin cd)).
Local Abbreviation ng := (@jo_or MixP (sq_origin cd)).
Local Abbreviation lowr := (low K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation RunS := (jo_run SeqP (sq_origin cd) Any_client B).
Local Abbreviation StepS := (jo_step SeqP (sq_origin cd) Any_client).
Local Abbreviation tab_l := (tab_s K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation way_l := (way_s K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation xp j := (h_p (hx_b K (fx_x K (px j)))).
Local Abbreviation xg j := (h_log (hx_b K (fx_x K (px j)))).

Local Abbreviation line_t := (conn * dir)%type.
Local Abbreviation tab_ := (tab_m K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation way_ := (way_m K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation TabFact_g := DeltaPendTab.TabFact_g.
(** How many responses of nginx HAProxy has taken up: those that it read
    whole, and the one that it passes on. *)
Definition taken (j : J) : nat := Nat.max (length (g_rd (xg j))) (match fx_tail K (px j) with TNow n => S (n_rd n) | _ => 0 end).
Record Mwide (h : nat -> J) (M : nat) : Prop := mkMwide { mq_start : Run (h 0); mq_steps : forall k, k < M -> Step (h k) (h (S k)) }.
Definition m_dec (h : nat -> J) (M p : nat) (c : cause) : Prop := ca_made c <= M /\ nth_error (t_src (tab_ (h (ca_made c)))) p = Some (Some (ca_src c)) /\
  First (fun k => length (t_src (tab_ (h k)))) p (ca_made c) /\ First (fun k => taken (h k)) (ca_src c) (ca_read c) /\ ca_read c <= ca_made c.
Definition M_facts (h : nat -> J) (M : nat) : nat -> gfact -> Prop := TabFact_g (fun k => tab_ (h k)) (fun k => way_ (h k)) M (m_dec h M).
(** What a reader has in part: nginx of a request, by its own parser; and
    HAProxy of the response under way. *)
Definition m_part (h : nat -> J) (M k : nat) (c : conn) (w : dir) (i a z : nat) : Prop := k <= M /\ c = Back /\
  match w with ToServer => i = length (D.s_lives (ng (h k))) /\ PartRead.half (ng (h k)) = Some (a, z)
  | ToClient => exists n, fx_tail K (px (h k)) = TNow n /\ i = n_no n /\ a = n_at n /\ z = n_at n + oh_len (n_h n) + n_k n end.
Definition m_shut (h : nat -> J) (k : nat) (c : conn) : Prop := c = Back /\ dead (p_back (xp (h k))) = true.
Section HIST.
Variables (h : nat -> J) (M : nat).
Hypothesis A : Mwide h M.
Lemma mw_run k : k <= M -> Run (h k).
Proof. induction k as [|k IH]; intros Lk; [exact (mq_start _ _ A)|]. eapply JoStep; [apply IH; lia|apply (mq_steps _ _ A); lia]. Qed.
Lemma mw_sound k : k <= M -> Sound_w (tab_ (h k)) (way_ (h k)).
Proof. intros Lk. exact (sound_m K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB _ (mw_run k Lk)). Qed.
Lemma mw_on1 k : k < M -> On_w (tab_ (h k)) (way_ (h k)) (tab_ (h (S k))) (way_ (h (S k))).
Proof. intros Lk. exact (on_m K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ _ (mw_run k ltac:(lia)) (mq_steps _ _ A k Lk)). Qed.
Lemma mw_on k k' : k <= k' -> k' <= M -> On_w (tab_ (h k)) (way_ (h k)) (tab_ (h k')) (way_ (h k')).
Proof. intros L. induction L as [|k' L IH]; intros Lk; [apply on_w_refl|]. eapply on_w_trans; [apply IH; lia|apply mw_on1; lia]. Qed.
Lemma m_dec_ok p c : m_dec h M p c -> ca_made c <= M /\ nth_error (t_src (tab_ (h (ca_made c)))) p = Some (Some (ca_src c)).
Proof. intros (Lm & E & _). split; [exact Lm|exact E]. Qed.
Theorem m_laid : Laid_g (M_facts h M) M.
Proof. exact (table_laid_g _ _ M _ mw_sound mw_on m_dec_ok). Qed.
Local Abbreviation G := (M_facts h M).

(** *** The records are there *)
Theorem m_dec_there p m : nth_error (t_src (tab_ (h M))) p = Some (Some m) -> exists c, m_dec h M p c /\ ca_src c = m.
Proof.
  intros E. assert (Lp : p < length (t_src (tab_ (h M)))) by (apply nth_error_Some; congruence).
  destruct (DeltaJoint.first_there cap (fun k => length (t_src (tab_ (h k)))) p M Lp) as (md & Lm & F1).
  assert (Em : nth_error (t_src (tab_ (h md))) p = Some (Some m)).
  { destruct (on_src _ _ (ow_t _ _ _ _ (mw_on md M Lm (le_n _)))) as (y & Ey). change (t_src (tab_ (h M)) = t_src (tab_ (h md)) ++ y) in Ey. rewrite Ey, nth_error_app1 in E by exact (proj1 F1). exact E. }
  assert (Tk : m < taken (h md)).
  { unfold tab_m in Em. cbn [ext t_src] in Em. unfold taken. apply nth_app in Em as [(_ & Em)|(_ & Em)].
    - cbn [tab_s t_src low jo_px] in Em. rewrite nth_error_map in Em. destruct (nth_error (g_wr (xg (h md))) p) as [w|] eqn:Ew; [|discriminate Em]. cbn in Em. injection Em as Em.
      destruct (HapFacts.pa_wr _ _ (pair_seq K Kq C kf cap B _ (low_seq K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ (mw_run md Lm))) w m (nth_error_In _ _ Ew) Em) as (e & Er & _).
      assert (m < length (g_rd (xg (h md)))) by (apply nth_error_Some; congruence). lia.
    - destruct (fx_tail K (px (h md))) as [|n|i e]; cbn [tail_src] in Em; destruct (p - _) as [|q]; try discriminate Em; try (destruct q; discriminate Em). injection Em as <-. lia. }
  destruct (DeltaJoint.first_there cap (fun k => taken (h k)) m md Tk) as (rd & Lr & F2).
  exists (Cause m rd md). split; [|reflexivity]. split; [exact Lm|]. cbn [ca_made ca_src ca_read]. auto.
Qed.

(** *** What a reader has in part *)
Lemma m_sent k : k <= M -> old G k (FSent Back ToServer (b_sent (p_back (xp (h k))))).
Proof. intros Lk. split; [exact Lk|]. apply tsent. reflexivity. Qed.
Theorem m_ask k c i a z : m_part h M k c ToServer i a z -> exists m b s, Ask_ G k c i a m b /\ old G k (FSent c ToServer s) /\ a < z <= a + m /\ z <= length s.
Proof.
  intros (Lk & -> & Hi & Eh). destruct (low_of K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ (mw_run k Lk)) as (R1 & _).
  assert (A0 : Swide K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Any_client B (fun _ => lowr (h k)) 0) by (constructor; [exact R1|intros; lia]).
  destruct (s_ask K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Any_client B LB _ 0 A0 0 Back i a z) as (m & b & s & As & Se & L1 & L2); [split; [apply le_n|]; auto|].
  exists m, b, s. split; [|split; [|auto]].
  - destruct As as [O|u (_ & U)]; [apply K_all|apply (K_part _ _ _ _ _ _ u)]; [|split; [exact Lk|exact U]]. destruct O as (_ & O). split; [exact Lk|]. apply tput in O. apply tput. exact O.
  - destruct Se as (_ & Se). split; [exact Lk|]. apply tsent in Se. apply tsent. exact Se.
Qed.
Theorem m_rsp k c i a z : m_part h M k c ToClient i a z -> exists s, old G k (FSent c ToClient s) /\ a < z <= length s /\
  ((exists p t fin, old G k (FGave c p i a t fin) /\ z <= a + length t) \/ exists g, c = Front /\ old G k (FGoing g) /\ go_at g = a /\ go_no g = i /\ z <= a + length (go_text g)).
Proof.
  intros (Lk & -> & n & En & -> & -> & ->). pose proof (mw_run k Lk) as R. pose proof (tail_l K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB _ R) as T. rewrite En in T. destruct T as (_ & Lh & _ & (y & Ey & Ly) & Ea & Lc).
  pose proof (so_rc _ (sw_t _ _ (mw_sound k Lk)) Back) as Lz. exists (r_z (tab_ (h k)) Back). split; [split; [exact Lk|]; apply tsent; reflexivity|]. split; [split; [lia|exact (Nat.le_trans _ _ _ Lc Lz)]|].
  left. exists (n_rd n), y, true. split; [|lia]. split; [exact Lk|]. apply tgave. split; [exact Ey|exact Ea].
Qed.

(** *** Closed *)
Lemma dead_low (a b : Compose.joint SeqP (sq_origin cd)) : RunS a -> StepS a b -> dead (p_back (h_p (hx_b K (jo_px a)))) = true -> dead (p_back (h_p (hx_b K (jo_px b)))) = true /\ b_sent (p_back (h_p (hx_b K (jo_px b)))) = b_sent (p_back (h_p (hx_b K (jo_px a)))).
Proof.
  intros R S. assert (A0 : Swide K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Any_client B (fun k => match k with 0 => a | _ => b end) 1) by (constructor; [exact R|intros [|k] Lk; [exact S|lia]]).
  exact (dead_on K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Any_client B LB _ 1 A0 0 1 (Nat.le_0_l _) (le_n _)).
Qed.
Lemma m_dead k k' : k <= k' -> k' <= M -> dead (p_back (xp (h k))) = true -> dead (p_back (xp (h k'))) = true /\ b_sent (p_back (xp (h k'))) = b_sent (p_back (xp (h k))).
Proof.
  intros L. induction L as [|k' L IH]; intros Lk D; [auto|]. destruct (IH ltac:(lia) D) as (D1 & E1). pose proof (mw_run k' ltac:(lia)) as R. pose proof (mq_steps _ _ A k' Lk) as S0.
  destruct (low_of K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB _ R) as (R1 & T & Dm).
  destruct (low_step K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B _ _ S0 T Dm) as [E|[S1|(a & S1 & S2)]].
  - assert (Q : p_back (xp (h (S k'))) = p_back (xp (h k'))) by (exact (f_equal (fun j : Compose.joint SeqP (sq_origin cd) => p_back (h_p (hx_b K (jo_px j)))) E)). rewrite Q. auto.
  - destruct (dead_low _ _ R1 S1 D1) as (X & Y). split; [exact X|exact (eq_trans Y E1)].
  - destruct (dead_low _ _ R1 S1 D1) as (X & Y). destruct (dead_low _ _ (JoStep _ _ _ _ _ _ R1 S1) S2 X) as (X' & Y'). split; [exact X'|exact (eq_trans Y' (eq_trans Y E1))].
Qed.
Theorem m_stop k k' c z z' : m_shut h k c -> old G k (FSent c ToServer z) -> old G k' (FSent c ToServer z') -> length z' <= length z.
Proof.
  intros (-> & D) (Lk & Z) (Lk' & Z'). apply tsent in Z, Z'. subst z z'. destruct (Nat.le_ge_cases k k') as [L|L].
  - assert (Q : a_z (tab_ (h k')) Back = a_z (tab_ (h k)) Back) by exact (proj2 (m_dead k k' L Lk' D)). rewrite Q. apply le_n.
  - exact (ow_z _ _ _ _ (mw_on k' k L Lk) Back).
Qed.

(** ** What the programs did, and no desync *)
Local Abbreviation asks_line := ((Front, ToServer) : line_t).
Definition m_all : TRDesync.deed line_t -> Prop := Did_g G (m_part h M) (m_shut h).
Definition M_deeds (d : TRDesync.deed line_t) : Prop := m_all d /\ ~ Of_client d.
Definition M_took (l : line_t) (x : nat) (n : xid) : Prop := Took_g G (m_part h M) l x n /\ l <> asks_line.
Definition M_unsent (l : line_t) (x : nat) : Prop := TRHistMade.Nowhere M_deeds l x /\ l <> asks_line.
Lemma m_unsent l x : M_unsent l x -> Unsent_g G (m_part h M) (m_shut h) l x.
Proof. intros (N & Nl) a z e D. apply (N a z e). split; [exact D|]. exact Nl. Qed.
Theorem mix_no_desync : ~ TRUnits.Desync_u M_deeds M_took M_unsent.
Proof.
  intros D. apply (no_desync_g G M (m_part h M) (m_shut h) m_laid m_ask m_rsp m_stop). fold m_all.
  assert (Le : forall d, M_deeds d -> m_all d) by (intros d (X & _); exact X). apply TRUnits.desync_u_is in D. apply TRUnits.desync_u_is.
  destruct D as [D|(l & x & n & (T & _) & U)]; [left; exact (TRDesync.desync_more _ _ Le D)|right]. exists l, x, n. split; [exact T|exact (m_unsent _ _ U)].
Qed.
End HIST.

(** ** The runs of before (first and third condition of the extension) *)
Section OLD.
Local Abbreviation Js := (Compose.joint SeqP (sq_origin cd)).
Local Abbreviation Run0 := (jo_run SeqP (sq_origin cd) Cl B).
Local Abbreviation tab0 := (tab_s K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Local Abbreviation way0 := (way_s K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Definition up (j : Js) : J := @Compose.Joint MixP (sq_origin cd) (jo_client j) (FX K (jo_px j) TNone) (jo_net j) (jo_or j).
Lemma up_step j j' : jo_step SeqP (sq_origin cd) Cl j j' -> Step (up j) (up j').
Proof.
  intros S. destruct S as [c p r o x H|c p r o p' (H & Dm) H1 H2|c p r o x H|c p r o o' H H1]; unfold up; cbn [jo_client jo_px jo_net jo_or].
  - apply JoClient. cbn. unfold fx_out. cbn [fx_x fx_tail tail_text]. rewrite app_nil_r. exact H.
  - apply JoProxy; [split; [apply FBase; exact H|exact Dm]|exact H1|exact H2].
  - apply JoNet. exact H.
  - apply JoOrigin; assumption.
Qed.
Lemma up_run j : Run0 j -> Run (up j).
Proof. induction 1 as [p o -> Io Co|j j' _ IH S]; [apply JoInit; [reflexivity|exact Io|exact Co]|]. eapply JoStep; [exact IH|exact (up_step _ _ S)]. Qed.
Variables (h : nat -> Js) (M : nat).
Local Abbreviation Swide_ := (Swide K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B).
Local Abbreviation hu := (fun k => up (h k)).
Theorem mix_embeds : Swide_ h M -> Mwide hu M.
Proof. intros [S1 S2]. constructor; [exact (up_run _ S1)|]. intros k Lk. exact (up_step _ _ (S2 k Lk)). Qed.
Lemma low_of_up j : lowr (up j) = j. Proof. destruct j. reflexivity. Qed.
Lemma tab_up j : tab_ (up j) = ext (tab0 j) TNone. Proof. unfold tab_m. rewrite low_of_up. reflexivity. Qed.
Lemma way_up j : way_ (up j) = way0 j. Proof. unfold way_m. rewrite low_of_up. reflexivity. Qed.
Lemma view_same j c : view_t c (tab_ (up j)) = view_t c (tab0 j).
Proof. rewrite tab_up. unfold view_t. cbn [ext tail_items tail_text a_us a_z a_c a_n r_l r_z r_c r_n r_shut]. destruct c; rewrite ?app_nil_r; reflexivity. Qed.
Lemma src_same j : t_src (tab_ (up j)) = t_src (tab0 j). Proof. rewrite tab_up. apply app_nil_r. Qed.
Lemma dec_same p c : m_dec hu M p c <-> s_dec K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B h M p c.
Proof.
  unfold m_dec, s_dec, First. assert (L : forall k, length (t_src (tab_ (up (h k)))) = length (g_wr (h_log (hx_b K (jo_px (h k)))))) by (intros k; rewrite src_same; apply length_map).
  assert (T : forall k, taken (up (h k)) = length (g_rd (h_log (hx_b K (jo_px (h k)))))) by (intros k; apply Nat.max_0_r).
  split; intros (A1 & A2 & (A3 & A4) & (A5 & A6) & A7); cbv beta in *.
  - rewrite L in A3. rewrite T in A5. rewrite src_same in A2. split; [exact A1|]. split; [exact A2|]. split; [split; [exact A3|intros i Li; rewrite <- L; exact (A4 i Li)]|]. split; [|exact A7]. split; [exact A5|intros i Li; rewrite <- T; exact (A6 i Li)].
  - split; [exact A1|]. split; [rewrite src_same; exact A2|]. split; [split; [rewrite L; exact A3|intros i Li; rewrite L; exact (A4 i Li)]|]. split; [|exact A7]. split; [rewrite T; exact A5|intros i Li; rewrite T; exact (A6 i Li)].
Qed.
Lemma facts_same k g : M_facts hu M k g <-> S_facts K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B h M k g.
Proof.
  unfold M_facts, S_facts, DeltaPendTab.TabFact_g. apply and_iff_compat_l. destruct g as [f|p]; [|rewrite way_up, tab_up; reflexivity].
  split; intros X; destruct X as [c f V0|g Gg|p c D0 Lc|i j N|f Ef]; rewrite ?tab_up in *; try discriminate; try (apply TF_from; [apply dec_same; exact D0|exact Lc]); try (apply TF_fwd; rewrite ?tab_up; exact N).
  - rewrite <- tab_up, view_same in V0. exact (TF_view _ _ _ c _ V0).
  - apply (TF_view _ _ _ c). rewrite view_same. exact V0.
Qed.
Lemma part_same k c w i a z : m_part hu M k c w i a z <-> s_part K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B h M k c w i a z.
Proof. unfold m_part, s_part. destruct w; split; try (intros (A1 & A2 & n & A3 & _); discriminate A3); try (intros (_ & _ & A3 & _); discriminate A3); intros X; intuition. Qed.
Lemma shut_same k c : m_shut hu k c <-> s_shut K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B h k c. Proof. reflexivity. Qed.
Theorem mix_deeds d : M_deeds hu M d <-> S_deeds K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B h M d.
Proof.
  unfold M_deeds, S_deeds, m_all, s_all. split; intros (D & N); (split; [|exact N]); revert D; apply did_g_more; intros; first [apply facts_same; assumption|apply part_same; assumption|apply shut_same; assumption].
Qed.
Theorem mix_took l x n : M_took hu M l x n <-> S_took K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B h M l x n.
Proof.
  unfold M_took, S_took, Took_g. split; intros (T & N); (split; [|exact N]); destruct T as [l0 x0 n0 T|k c w i a z x0 P R].
  1, 3: apply TH_took; destruct T; [eapply T_read|eapply T_pass|eapply T_took]; try eassumption; first [exact (proj1 (facts_same _ (Fixed _)) H)|exact (proj2 (facts_same _ (Fixed _)) H)|exact H].
  - eapply TH_half; [apply part_same; exact P|exact R].
  - eapply TH_half; [apply part_same; exact P|exact R].
Qed.
Theorem mix_unsent l x : M_unsent hu M l x <-> S_unsent K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B h M l x.
Proof. unfold M_unsent, S_unsent, TRHistMade.Nowhere. split; intros (N & Nl); (split; [|exact Nl]); intros a z e D; apply (N a z e), mix_deeds; exact D. Qed.
End OLD.
End MIX.
