(** * IV1085, IV1086 (file DeltaRecv): what the client was given, step by step

    In [DeltaMixJoint] what HAProxy makes for the client counts as delivered.
    Here the way to the client has places of its own ([cend]), beside a state
    of the two programs:

    - made: [fx_out], as before;
    - written ([e_sent]): what HAProxy's writes to the socket took;
    - come ([e_got]): what is in the client's hands;
    - acknowledged ([e_ack]): what TCP has told HAProxy's side of that.  No
      step of either program looks at it, and no fact is made of it;
    - [e_shut]: HAProxy has closed its side of the socket.  It is not
      [p_fend], which says that the program makes nothing more for the
      client: what was made may still be written after that ([EvSend]);
    - [e_gone]: the client has gone, or the connection is lost.  Nothing comes
      to it any more and nothing from it.  HAProxy may learn of it later, or
      never: what it does then is a step of its own ([DeltaMixHap.FStop]).

    [end_ev]: the events; [rstp]: a step of the programs, or none, and then
    any number of events.  The client writes by a policy that sees what has
    come to it, not what was made.

    - [ends_ok]: acknowledged, come, written, made, in this order;
    - [tab_r], [sound_r], [on_r]: the table of [DeltaMixTab] with these
      places is in order, and a step goes on;
    - [Rwide]: the runs.  [recv_no_desync]: no desync in the sense of SD 2.0;
    - [recv_embeds], [recv_facts], [recv_deeds], [recv_took], [recv_unsent]:
      the runs of [DeltaMixSafe.Mwide] are those in which all is written and
      has come at once, with the same facts and deeds.

    What the client reads in its octets is not said here.  No axiom. *)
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
From IVDelta Require Import DeltaSeqSafe DeltaMixHap DeltaMixJoint DeltaMixTab DeltaMixSafe.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The way to the client *)
Record cend := CE { e_sent : nat; e_got : nat; e_ack : nat; e_shut : bool; e_gone : bool }.
Definition end0 : cend := CE 0 0 0 false false.
(** [n]: how many octets were made; [fe]: the program makes no more. *)
Inductive end_ev (n : nat) (fe : bool) : cend -> cend -> Prop :=
| EvSend s g k go s' : s < s' <= n -> end_ev n fe (CE s g k false go) (CE s' g k false go)
| EvCome s g k sh g' : g < g' <= s -> end_ev n fe (CE s g k sh false) (CE s g' k sh false)
| EvAck s g k sh go k' : k < k' <= g -> end_ev n fe (CE s g k sh go) (CE s g k' sh go)
| EvShut s g k go : fe = true -> end_ev n fe (CE s g k false go) (CE s g k true go)
| EvGone s g k sh : end_ev n fe (CE s g k sh false) (CE s g k sh true).
Inductive ends (n : nat) (fe : bool) (e : cend) : cend -> Prop :=
| En0 : ends n fe e e
| EnS e1 e2 : ends n fe e e1 -> end_ev n fe e1 e2 -> ends n fe e e2.
Record End_ok (n : nat) (fe : bool) (e : cend) : Prop := mkEndOk { ek_ack : e_ack e <= e_got e; ek_got : e_got e <= e_sent e; ek_sent : e_sent e <= n; ek_shut : e_shut e = true -> fe = true }.
Record End_on (e e' : cend) : Prop := mkEndOn {
  eo_sent : e_sent e <= e_sent e'; eo_got : e_got e <= e_got e'; eo_ack : e_ack e <= e_ack e';
  eo_shut : e_shut e = true -> e_shut e' = true /\ e_sent e' = e_sent e;
  eo_gone : e_gone e = true -> e_gone e' = true /\ e_got e' = e_got e }.
Lemma end_on_refl e : End_on e e. Proof. split; auto. Qed.
Lemma end_on_trans a b c : End_on a b -> End_on b c -> End_on a c.
Proof. intros [A1 A2 A3 A4 A5] [B1 B2 B3 B4 B5]. split; try lia; intros Q; [destruct (A4 Q) as (X & Y); destruct (B4 X)|destruct (A5 Q) as (X & Y); destruct (B5 X)]; split; auto; congruence. Qed.
Theorem ends_on n fe e e' : ends n fe e e' -> End_on e e'.
Proof.
  induction 1 as [|e1 e2 _ IH S]; [apply end_on_refl|]. apply (end_on_trans _ _ _ IH). destruct S; split; cbn; auto; try lia; try discriminate.
Qed.
Theorem ends_ok n fe e e' : ends n fe e e' -> End_ok n fe e -> End_ok n fe e'.
Proof. induction 1 as [|e1 e2 _ IH S]; [auto|]. intros O. destruct (IH O) as [A1 A2 A3 A4]. destruct S; split; cbn in *; auto; lia. Qed.
Lemma end_ok_more n n' fe fe' e : n <= n' -> (fe = true -> fe' = true) -> End_ok n fe e -> End_ok n' fe' e.
Proof. intros L F [A1 A2 A3 A4]. split; auto. lia. Qed.

(** ** A table with these places *)
Definition cut_to (T : tab) (e : cend) : tab := Tab (a_us T) (a_z T) (a_c T) (a_n T) (r_l T)
  (fun c => match c with Front => firstn (e_sent e) (r_z T Front) | Back => r_z T Back end)
  (fun c => match c with Front => firstn (e_got e) (r_z T Front) | Back => r_c T Back end)
  (r_n T) (fun c => match c with Front => e_shut e | Back => r_shut T Back end) (r_go T) (r_fr T) (t_fw T) (t_src T).
Theorem sound_cut T fe e : Sound_t T -> End_ok (length (r_z T Front)) fe e -> Sound_t (cut_to T e).
Proof.
  intros [S1 S2 S3 S4 S5 S6 S7 S8 S9 S10] [E1 E2 E3 _]. constructor; cbn [cut_to a_us a_z a_c a_n r_l r_z r_c r_n r_shut r_go r_fr t_fw t_src]; auto.
  - intros [|]; [rewrite !length_firstn; lia|exact (S5 Back)].
  - destruct S6 as (X & Y). split; [exact X|]. rewrite length_firstn. lia.
Qed.
Theorem on_cut T fe e T' fe' e' : On T T' -> End_ok (length (r_z T Front)) fe e -> End_ok (length (r_z T' Front)) fe' e' -> End_on e e' -> On (cut_to T e) (cut_to T' e').
Proof.
  intros [O1 O2 O3 O4 O5 O6 O7 O8] [_ _ E3 _] [_ _ F3 _] N. constructor; cbn [cut_to a_us a_z a_c a_n r_l r_z r_c r_n r_shut r_go r_fr t_fw t_src]; auto.
  intros [|]; [|exact (O5 Back)]. rewrite !length_firstn, !Nat.min_l by assumption. split; [exact (eo_sent _ _ N)|]. intros Q. destruct (eo_shut _ _ N Q). auto.
Qed.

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
Local Abbreviation Run := (jo_run MixP (sq_origin cd) Any_client B).
Local Abbreviation Step := (jo_step MixP (sq_origin cd) Any_client).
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
Local Abbreviation made j := (length (fx_out K (px j))).
Local Abbreviation over j := (p_fend (xp j)).

(** ** The steps *)
Record rj := RJ { rj_j : J; rj_e : cend }.
Definition come (r : rj) : bytes := firstn (e_got (rj_e r)) (fx_out K (px (rj_j r))).
(** The client writes by its policy, and while it is there. *)
Inductive jpart (r : rj) (j' : J) : Prop :=
| Jp_none : j' = rj_j r -> jpart r j'
| Jp_prog : Step (rj_j r) j' -> jo_client j' = jo_client (rj_j r) -> jpart r j'
| Jp_ask x : e_gone (rj_e r) = false -> Cl (jo_client (rj_j r)) (come r) x -> j' = @Compose.Joint MixP (sq_origin cd) (jo_client (rj_j r) ++ x) (px (rj_j r)) (jo_net (rj_j r)) (ng (rj_j r)) -> jpart r j'.
Definition rstp (r r' : rj) : Prop := jpart r (rj_j r') /\ ends (made (rj_j r')) (over (rj_j r')) (rj_e r) (rj_e r').
Lemma jpart_mix r j' : jpart r j' -> j' = rj_j r \/ Step (rj_j r) j'.
Proof. intros [E|S _|x _ _ ->]; [auto|auto|right]. destruct (rj_j r) as [c p q o]. apply JoClient. exact Logic.I. Qed.
Definition tab_r (r : rj) : tab := cut_to (tab_ (rj_j r)) (rj_e r).
Definition way_r (r : rj) : way := way_ (rj_j r).
Definition Ends_ok (r : rj) : Prop := End_ok (made (rj_j r)) (over (rj_j r)) (rj_e r).

(** What was made stays, and the end of the client's side does. *)
Lemma made_on j j' : Run j -> Step j j' -> made j <= made j' /\ (over j = true -> over j' = true).
Proof.
  intros R S. pose proof (on_m K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Any_client B LB j j' R S) as O. destruct (on_rz _ _ (ow_t _ _ _ _ O) Front) as (L & Sh). split; [exact L|].
  intros F. exact (proj2 (Sh F)).
Qed.
Lemma part_on r j' : Run (rj_j r) -> Ends_ok r -> jpart r j' -> Run j' /\ On_w (tab_ (rj_j r)) (way_ (rj_j r)) (tab_ j') (way_ j') /\ End_ok (made j') (over j') (rj_e r).
Proof.
  intros R E P. destruct (jpart_mix _ _ P) as [->|S]; [split; [exact R|]; split; [apply on_w_refl|exact E]|]. split; [eapply JoStep; eassumption|].
  split; [exact (on_m K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Any_client B LB _ _ R S)|]. destruct (made_on _ _ R S) as (L & F). exact (end_ok_more _ _ _ _ _ L F E).
Qed.
Theorem step_ok r r' : Run (rj_j r) -> Ends_ok r -> rstp r r' -> Run (rj_j r') /\ Ends_ok r' /\ End_on (rj_e r) (rj_e r').
Proof. intros R E (P & Q). destruct (part_on _ _ R E P) as (R' & _ & E'). split; [exact R'|]. split; [exact (ends_ok _ _ _ _ Q E')|exact (ends_on _ _ _ _ Q)]. Qed.
Theorem sound_r r : Run (rj_j r) -> Ends_ok r -> Sound_w (tab_r r) (way_r r).
Proof.
  intros R E. destruct (sound_m K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Any_client B LB _ R) as [A1 A2 A3]. constructor; [exact (sound_cut _ _ _ A1 E)|exact A2|exact A3].
Qed.
Theorem on_r r r' : Run (rj_j r) -> Ends_ok r -> rstp r r' -> On_w (tab_r r) (way_r r) (tab_r r') (way_r r').
Proof.
  intros R E S. destruct (step_ok _ _ R E S) as (_ & E' & N). destruct (part_on _ _ R E (proj1 S)) as (_ & [O1 O2 O3] & _). constructor; [exact (on_cut _ _ _ _ _ _ O1 E E' N)|exact O2|exact O3].
Qed.

(** ** The runs *)
Record Rwide (h : nat -> rj) (M : nat) : Prop := mkRwide { rq_start : Run (rj_j (h 0)); rq_ends : Ends_ok (h 0); rq_steps : forall k, k < M -> rstp (h k) (h (S k)) }.
Definition R_facts (h : nat -> rj) (M : nat) : nat -> gfact -> Prop :=
  TabFact_g (fun k => tab_r (h k)) (fun k => way_r (h k)) M (m_dec K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (fun k => rj_j (h k)) M).
Definition r_part (h : nat -> rj) (M : nat) := m_part K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (fun k => rj_j (h k)) M.
Definition r_shut_ (h : nat -> rj) (k : nat) (c : conn) : Prop := c = Back /\ dead (p_back (xp (rj_j (h k)))) = true.
Section HIST.
Variables (h : nat -> rj) (M : nat).
Hypothesis A : Rwide h M.
Lemma rw_at k : k <= M -> Run (rj_j (h k)) /\ Ends_ok (h k).
Proof. induction k as [|k IH]; intros Lk; [exact (conj (rq_start _ _ A) (rq_ends _ _ A))|]. destruct (IH ltac:(lia)) as (R & E). destruct (step_ok _ _ R E (rq_steps _ _ A k ltac:(lia))) as (R' & E' & _). auto. Qed.
Lemma rw_run k : k <= M -> Run (rj_j (h k)). Proof. intros Lk. exact (proj1 (rw_at k Lk)). Qed.
Lemma rw_sound k : k <= M -> Sound_w (tab_r (h k)) (way_r (h k)).
Proof. intros Lk. destruct (rw_at k Lk). apply sound_r; assumption. Qed.
Lemma rw_on k k' : k <= k' -> k' <= M -> On_w (tab_r (h k)) (way_r (h k)) (tab_r (h k')) (way_r (h k')).
Proof. intros L. induction L as [|k' L IH]; intros Lk; [apply on_w_refl|]. eapply on_w_trans; [apply IH; lia|]. destruct (rw_at k' ltac:(lia)). apply on_r; auto. apply (rq_steps _ _ A). lia. Qed.
Theorem rw_ends k k' : k <= k' -> k' <= M -> End_on (rj_e (h k)) (rj_e (h k')).
Proof. intros L. induction L as [|k' L IH]; intros Lk; [apply end_on_refl|]. eapply end_on_trans; [apply IH; lia|]. destruct (rw_at k' ltac:(lia)) as (R & E). exact (proj2 (proj2 (step_ok _ _ R E (rq_steps _ _ A k' ltac:(lia))))). Qed.
Theorem r_laid : Laid_g (R_facts h M) M.
Proof. exact (table_laid_g _ _ M _ rw_sound rw_on (m_dec_ok K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (fun k => rj_j (h k)) M)). Qed.
Local Abbreviation G := (R_facts h M).

(** *** The records are there *)
Local Abbreviation takes := (taken K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B).
Theorem r_dec_there p m : nth_error (t_src (tab_r (h M))) p = Some (Some m) -> exists c, m_dec K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (fun k => rj_j (h k)) M p c /\ ca_src c = m.
Proof.
  intros E. assert (Lp : p < length (t_src (tab_ (rj_j (h M))))) by (apply nth_error_Some; intros X; exact (eq_ind (Some (Some m)) (fun o => match o with Some _ => Logic.True | None => False end) Logic.I _ (eq_trans (eq_sym E) X))).
  destruct (DeltaJoint.first_there cap (fun k => length (t_src (tab_ (rj_j (h k))))) p M Lp) as (md & Lm & F1).
  assert (Em : nth_error (t_src (tab_ (rj_j (h md)))) p = Some (Some m)).
  { destruct (on_src _ _ (ow_t _ _ _ _ (rw_on md M Lm (le_n _)))) as (y & Ey). change (t_src (tab_ (rj_j (h M))) = t_src (tab_ (rj_j (h md))) ++ y) in Ey. change (nth_error (t_src (tab_ (rj_j (h M)))) p = Some (Some m)) in E. rewrite Ey, nth_error_app1 in E by exact (proj1 F1). exact E. }
  assert (A1 : Mwide K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Any_client B (fun _ => rj_j (h md)) 0) by (constructor; [exact (rw_run md Lm)|intros; lia]).
  destruct (m_dec_there K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Any_client B LB _ 0 A1 p m Em) as (c0 & (_ & _ & _ & F0 & _) & Ec).
  assert (Tk : m < takes (rj_j (h md))) by (rewrite <- Ec; exact (proj1 F0)).
  destruct (DeltaJoint.first_there cap (fun k => takes (rj_j (h k))) m md Tk) as (rd & Lr & F2).
  exists (Cause m rd md). split; [|reflexivity]. split; [exact Lm|]. cbn [ca_made ca_src ca_read]. auto.
Qed.

(** *** What nginx and HAProxy have in part: as before *)
Lemma r_ask k c i a z : r_part h M k c ToServer i a z -> exists m b s, Ask_ G k c i a m b /\ old G k (FSent c ToServer s) /\ a < z <= a + m /\ z <= length s.
Proof.
  intros (Lk & P0). assert (A1 : Mwide K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Any_client B (fun _ => rj_j (h k)) 0) by (constructor; [exact (rw_run k Lk)|intros; lia]).
  destruct (m_ask K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Any_client B LB _ 0 A1 0 c i a z (conj (le_n _) P0)) as (m & b & s & As & (_ & Se) & L1 & L2).
  exists m, b, s. split; [|split; [|auto]].
  - destruct As as [O|u (_ & U)]; [apply K_all|apply (K_part _ _ _ _ _ _ u)]; [|split; [exact Lk|exact U]]. destruct O as (_ & O). split; [exact Lk|]. apply tput in O. apply tput. exact O.
  - split; [exact Lk|]. apply tsent in Se. apply tsent. exact Se.
Qed.
Lemma r_rsp k c i a z : r_part h M k c ToClient i a z -> exists s, old G k (FSent c ToClient s) /\ a < z <= length s /\
  ((exists p t fin, old G k (FGave c p i a t fin) /\ z <= a + length t) \/ exists g, c = Front /\ old G k (FGoing g) /\ go_at g = a /\ go_no g = i /\ z <= a + length (go_text g)).
Proof.
  intros (Lk & P0). assert (Ec : c = Back) by exact (proj1 P0). subst c. assert (A1 : Mwide K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Any_client B (fun _ => rj_j (h k)) 0) by (constructor; [exact (rw_run k Lk)|intros; lia]).
  destruct (m_rsp K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Any_client B LB _ 0 A1 0 Back i a z (conj (le_n _) P0)) as (s & (_ & Se) & L1 & [(p & t & fin & (_ & Gv) & L2)|(g & X & _)]); [|discriminate X].
  exists s. split; [split; [exact Lk|]; apply tsent in Se; apply tsent; exact Se|]. split; [exact L1|]. left. exists p, t, fin. split; [|exact L2]. split; [exact Lk|]. apply tgave in Gv. apply tgave. exact Gv.
Qed.
Lemma r_dead k k' : k <= k' -> k' <= M -> dead (p_back (xp (rj_j (h k)))) = true -> dead (p_back (xp (rj_j (h k')))) = true /\ b_sent (p_back (xp (rj_j (h k')))) = b_sent (p_back (xp (rj_j (h k)))).
Proof.
  intros L. induction L as [|k' L IH]; intros Lk D; [auto|]. destruct (IH ltac:(lia) D) as (D1 & E1). pose proof (rw_run k' ltac:(lia)) as R. destruct (jpart_mix _ _ (proj1 (rq_steps _ _ A k' Lk))) as [->|S1]; [auto|].
  assert (A1 : Mwide K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Any_client B (fun k => match k with 0 => rj_j (h k') | _ => rj_j (h (S k')) end) 1) by (constructor; [exact R|intros [|n] Ln; [exact S1|lia]]).
  destruct (m_dead K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Any_client B LB _ 1 A1 0 1 (Nat.le_0_l _) (le_n _) D1) as (X & Y). split; [exact X|exact (eq_trans Y E1)].
Qed.
Lemma r_stop k k' c z z' : r_shut_ h k c -> old G k (FSent c ToServer z) -> old G k' (FSent c ToServer z') -> length z' <= length z.
Proof.
  intros (-> & D) (Lk & Z) (Lk' & Z'). apply tsent in Z, Z'. subst z z'. destruct (Nat.le_ge_cases k k') as [L|L].
  - assert (Q : a_z (tab_r (h k')) Back = a_z (tab_r (h k)) Back) by exact (proj2 (r_dead k k' L Lk' D)). rewrite Q. apply le_n.
  - exact (ow_z _ _ _ _ (rw_on k' k L Lk) Back).
Qed.

(** ** What the programs did, and no desync *)
Local Abbreviation asks_line := ((Front, ToServer) : line_t).
Definition r_all : TRDesync.deed line_t -> Prop := Did_g G (r_part h M) (r_shut_ h).
Definition R_deeds (d : TRDesync.deed line_t) : Prop := r_all d /\ ~ Of_client d.
Definition R_took (l : line_t) (x : nat) (n : xid) : Prop := Took_g G (r_part h M) l x n /\ l <> asks_line.
Definition R_unsent (l : line_t) (x : nat) : Prop := TRHistMade.Nowhere R_deeds l x /\ l <> asks_line.
Lemma r_unsent l x : R_unsent l x -> Unsent_g G (r_part h M) (r_shut_ h) l x.
Proof. intros (N & Nl) a z e D. apply (N a z e). split; [exact D|]. exact Nl. Qed.
Theorem recv_no_desync : ~ TRUnits.Desync_u R_deeds R_took R_unsent.
Proof.
  intros D. apply (no_desync_g G M (r_part h M) (r_shut_ h) r_laid r_ask r_rsp r_stop). fold r_all.
  assert (Le : forall d, R_deeds d -> r_all d) by (intros d (X & _); exact X). apply TRUnits.desync_u_is in D. apply TRUnits.desync_u_is.
  destruct D as [D|(l & x & n & (T & _) & U)]; [left; exact (TRDesync.desync_more _ _ Le D)|right]. exists l, x, n. split; [exact T|exact (r_unsent _ _ U)].
Qed.
End HIST.

(** ** All written, and come, at once: the runs of before *)
Section OLD.
Local Abbreviation Step0 := (jo_step MixP (sq_origin cd) Cl).
Definition full (j : J) : cend := CE (made j) (made j) (made j) (over j) false.
Lemma step_any j j' : Step0 j j' -> Step j j'.
Proof. intros [c p r o x H|c p r o p' H1 H2 H3|c p r o x H|c p r o o' H1 H2]; [apply JoClient; exact Logic.I|apply JoProxy; assumption|apply JoNet; assumption|apply JoOrigin; assumption]. Qed.
Lemma run_any j : jo_run MixP (sq_origin cd) Cl B j -> Run j.
Proof. induction 1 as [p o I1 I2 I3|j j' _ IH S]; [apply JoInit; assumption|]. eapply JoStep; [exact IH|exact (step_any _ _ S)]. Qed.
Lemma full_ok j : Ends_ok (RJ j (full j)). Proof. split; cbn; auto. Qed.
Lemma full_come j : come (RJ j (full j)) = fx_out K (px j). Proof. apply firstn_all. Qed.
Lemma full_step j j' : Run j -> Step0 j j' -> rstp (RJ j (full j)) (RJ j' (full j')).
Proof.
  intros R S. split; cbn [rj_j rj_e].
  - pose proof (step_any _ _ S) as S1. destruct S as [c p r o x H|c p r o p' H1 H2 H3|c p r o x H|c p r o o' H1 H2]; [|apply Jp_prog; [exact S1|reflexivity]..].
    apply (Jp_ask _ _ x); [reflexivity| |reflexivity]. rewrite full_come. exact H.
  - pose proof (on_m K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Any_client B LB j j' R (step_any _ _ S)) as O. destruct (on_rz _ _ (ow_t _ _ _ _ O) Front) as (L & Sh). change (made j <= made j') in L. change (over j = true -> made j' = made j /\ over j' = true) in Sh. clear O.
    unfold full. destruct (over j) eqn:F.
    + destruct (Sh eq_refl) as (-> & ->). apply En0.
    + set (n := made j') in *. set (m := made j) in *. set (b := over j') in *.
      assert (X : ends n b (CE m m m false false) (CE n n n false false)).
      { destruct (Nat.eq_dec m n) as [->|Ne]; [apply En0|]. eapply EnS; [eapply EnS; [eapply EnS; [apply En0|]|]|]; [apply (EvSend _ _ _ _ _ _ n)|apply (EvCome _ _ _ _ _ _ n)|apply (EvAck _ _ _ _ _ _ _ n)]; lia. }
      destruct b eqn:Fb; [|exact X]. eapply EnS; [exact X|]. apply EvShut. reflexivity.
Qed.
Variables (h : nat -> J) (M : nat).
Local Abbreviation Mwide_ := (Mwide K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B).
Local Abbreviation hf := (fun k => RJ (h k) (full (h k))).
Theorem recv_embeds : Mwide_ h M -> Rwide hf M.
Proof.
  intros W. constructor; cbn [rj_j].
  - exact (run_any _ (mq_start _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W)).
  - apply full_ok.
  - intros k Lk. apply full_step; [|exact (mq_steps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W k Lk)]. apply run_any. exact (mw_run K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB h M W k ltac:(lia)).
Qed.
Lemma full_view j c : view_t c (tab_r (RJ j (full j))) = view_t c (tab_ j).
Proof. unfold view_t, tab_r, full. destruct c; cbn [cut_to rj_j rj_e a_us a_z a_c a_n r_l r_z r_c r_n r_shut e_sent e_got e_shut]; [|reflexivity]. unfold tab_m. cbn [ext r_z r_c r_shut]. change (r_z (tab_s K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B (low K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B j)) Front ++ tail_text (fx_tail K (px j))) with (fx_out K (px j)). rewrite !firstn_all. reflexivity. Qed.
Local Abbreviation M_facts_ := (M_facts K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B h M).
Theorem recv_facts k g : R_facts hf M k g <-> M_facts_ k g.
Proof.
  unfold R_facts, M_facts, TabFact_g. apply and_iff_compat_l. destruct g as [f|p]; [|reflexivity].
  split; intros X; destruct X as [c f V0|g Gg|p c D0 Lc|i j N|f Ef]; try (apply TF_going; exact Gg); try (apply TF_from; assumption); try (apply TF_fwd; exact N); try (apply (TF_framed _ _ _ f); exact Ef).
  - rewrite full_view in V0. exact (TF_view _ _ _ c _ V0).
  - apply (TF_view _ _ _ c). rewrite full_view. exact V0.
Qed.
Theorem recv_deeds d : R_deeds hf M d <-> M_deeds K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B h M d.
Proof. unfold R_deeds, M_deeds, r_all, m_all. split; intros (D & N); (split; [|exact N]); revert D; apply did_g_more; intros; try (apply recv_facts; assumption); assumption. Qed.
Theorem recv_took l x n : R_took hf M l x n <-> DeltaMixSafe.M_took K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B h M l x n.
Proof.
  unfold R_took, DeltaMixSafe.M_took, Took_g. split; intros (T & N); (split; [|exact N]); destruct T as [l0 x0 n0 T|k c w i a z x0 P R]; try (eapply TH_half; [exact P|exact R]);
    apply TH_took; destruct T; [eapply T_read|eapply T_pass|eapply T_took| eapply T_read|eapply T_pass|eapply T_took]; try eassumption; first [exact (proj1 (recv_facts _ (Fixed _)) H)|exact (proj2 (recv_facts _ (Fixed _)) H)].
Qed.
Theorem recv_unsent l x : R_unsent hf M l x <-> M_unsent K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects B h M l x.
Proof. unfold R_unsent, M_unsent, TRHistMade.Nowhere. split; intros (N & Nl); (split; [|exact Nl]); intros a z e D; apply (N a z e), recv_deeds; exact D. Qed.
End OLD.
End MIX.
