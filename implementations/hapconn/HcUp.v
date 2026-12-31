(** * DELTA-IV-C (file HcUp): the connection between HAProxy and nginx, by
      the duties of SD 2.1

    The two programs of [DeltaMixJoint]: any number of requests, by length or
    in chunks, a response that HAProxy passes on while it reads it, and its
    own refusals.  For that connection the five duties of [ConnDuty.Duties]
    are proved from the two models:
    - what the state shows ([up_snap]) is made of the records of the two
      programs: the requests by the texts that HAProxy decided on, the
      responses by nginx's writes, and what HAProxy has read by its own
      reads, whole ones and the one that is under way ([part_of]);
    - [read_is]: whole reads and the read under way are one front part of
      what nginx wrote.  So there is one proof for both;
    - [up_duties]: the five duties;
    - [up_reached]: each run that can be reached is one of [ConnBook.runs].
      This is a sixth thing to prove, without which the duties say nothing.
    - [up_conn]: so, in each state, the side of SD 2.1 that the programs'
      own records give is that of a history of the largest engine, and there
      is no desync on it.
    The octets of a request that nginx has not read to its end are shown by
    the first of them ([HcNgx]).  No axiom. *)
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
From FvHttp Require TRSpots TRRelay TRLinkReal.
From DMAttr Require Import ConnDuty.
From IVDelta Require Import DeltaRespText DeltaRespPart.
From IVHapConn Require Import HcUnits HcHap HcNgx.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := (map (@length byte)).
Local Abbreviation zs := ReqLineStep.zs.

Lemma in_front {T} n (l : list T) x : In x (firstn n l) -> In x l.
Proof. intros I. rewrite <- (firstn_skipn n l). apply in_or_app. now left. Qed.
Lemma head_two p x rl fs x' : Head p x rl fs x' -> S (length x') < length x.
Proof.
  induction 1 as [x x1 rl fs x' _ E _ IH|x c x1 rl fs x' E _ HF]; destruct (pline_cut _ _ _ _ _ E) as (u & -> & Nu & _); rewrite length_app; (destruct u; [congruence|cbn [length]]); [lia|].
  apply Complete.Fields_length in HF. lia.
Qed.
Lemma req_two u : Okt u -> 2 <= length u.
Proof.
  intros (m & a & c & (_ & O) & _). specialize (O []). rewrite app_nil_r in O. inversion O; subst. match goal with H : Head _ _ _ _ _ |- _ => apply head_two in H end. lia.
Qed.
(** ** What was read is a front part of what was written *)
Definition Part_end (l l' : list rsp) (c : option (bool * nat)) : Prop := forall f z e, c = Some (f, z) -> nth_error l' (length l) = Some e -> z = r_len e -> f = true.
Theorem read_front l l' c : Part_ok l l' c -> Part_end l l' c -> read_k l c = firstn (length (read_k l c)) (kinds_e l').
Proof.
  intros Pk Pe. pose proof Pk as ((y & Ey) & P). rewrite read_len. rewrite Ey, kinds_app_e. unfold read_k. rewrite <- kinds_len_e. rewrite firstn_app, firstn_all2 by lia. f_equal.
  replace (length (kinds_e l) + _ - length (kinds_e l)) with (match c with Some (_, z) => z | None => 0 end) by lia.
  destruct c as [[f z]|]; [|reflexivity]. destruct (P f z eq_refl) as (Z & e & N & Fe & Lz & E1). pose proof (Pe f z e eq_refl N) as E2. rewrite Ey, nth_error_app2, Nat.sub_diag in N by lia. destruct y as [|x y]; [discriminate N|]. injection N as ->.
  unfold kinds_e. cbn [flat_map]. rewrite firstn_app, kind_len, (proj2 (Nat.sub_0_le z _) Lz), firstn_O, app_nil_r, Fe. cbn [kind_e]. destruct (Nat.eq_dec z (r_len e)) as [Q|Q].
  - rewrite (E2 Q), Q. cbn [part_k]. symmetry. apply firstn_all2. rewrite msg_k_len. lia.
  - destruct f; [specialize (E1 eq_refl); lia|]. cbn [part_k]. symmetry. exact (part_front true (r_len e) z ltac:(lia)).
Qed.

(** ** The records of HAProxy *)
Definition rd_rsp (e : rd_ev) : rsp := (rv_no e, rv_fin e, snd (rv_at e) - fst (rv_at e)).
Definition had_len (n : now) : nat := oh_len (n_h n) + n_k n.
(** The reader has the end of it. *)
Definition read_all (n : now) : bool := match n_c n with
  | None => match oh_bound (n_h n) with BLen b => b =? n_k n | _ => false end
  | Some c => match cp_r c with RDone => true | _ => false end end.
Section UP.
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
Local Abbreviation hx j := (fx_x K (px j)).
Local Abbreviation rds j := (g_rd (xg j)).
Local Abbreviation bk j := (p_back (xp j)).
Local Abbreviation asks j := (len (hx_t K (hx j))).
Local Abbreviation resps j := (own_rsps (ng j)).
Local Abbreviation lens j := (own_lens K0 (ng j)).
Local Abbreviation lives j := (D.s_lives (ng j)).

(** The response under way.  When the whole of it is in the record of the
    reads, it is no longer apart. *)
Definition part_f (f : fx K) : option (bool * nat) := match fx_tail K f with TNow n => if n_rd n =? length (g_rd (h_log (hx_b K (fx_x K f)))) then Some (read_all n, had_len n) else None | _ => None end.
Definition up_got (f : fx K) : list kind := read_k (map rd_rsp (g_rd (h_log (hx_b K (fx_x K f))))) (part_f f).
Definition up_snap (j : J) : snap := Snap (put_units K (hx j)) (own_units K0 (ng j)) (items_e (resps j)) (up_got (px j)) (dead (bk j)) (D.s_shut (ng j)).

(** *** The two runs *)
Lemma low_r j : Run j -> RunS (lowr j) /\ Tail_ok K (px j) /\ In_dom K (hx j).
Proof. exact (low_of K Kok Kq C kf OK QOK IO HR HM cap Hcap V Call Disp PCall KA IR BR CR K0 Expects Cl B LB j). Qed.
Lemma two_r a : RunS a -> seq_run K Kq C kf cap B (jo_px a) /\ sq_run cd (jo_or a).
Proof. exact (run_two K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Any_client B a). Qed.
Lemma hap_r j : Run j -> seq_run K Kq C kf cap B (hx j). Proof. intros R. exact (proj1 (two_r _ (proj1 (low_r j R)))). Qed.
Lemma ngx_r j : Run j -> sq_run cd (ng j). Proof. intros R. exact (proj2 (two_r _ (proj1 (low_r j R)))). Qed.
Lemma answers_r j : Run j -> Answers (rds j) (p_pos (xp j)) (D.s_resp (ng j)).
Proof. intros R. exact (answers K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Any_client B LB _ (proj1 (low_r j R))). Qed.
Lemma turn_r j : Run j -> In_turn (resps j).
Proof. intros R. exact (own_turn V Call Disp PCall KA IR BR CR K0 Expects IRm BRm BRi CRm _ (ngx_r j R)). Qed.

(** *** The requests, by the two programs *)
Record Same_lens (j : J) : Prop := mkSameLens {
  sl_two : Forall (le 2) (asks j); sl_few : length (lives j) <= length (asks j); sl_len : lens j = firstn (length (lives j)) (asks j);
  sl_got : total (lens j) <= length (D.s_got (ng j)); sl_sent : length (D.s_got (ng j)) <= length (b_sent (bk j)) }.
Theorem same_lens j : Run j -> Same_lens j.
Proof.
  intros R. pose proof (proj1 (low_r j R)) as Rl.
  destruct (took_row K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Any_client B LB _ Rl) as (os & y & qs & Rw & _ & _ & Few & Tk).
  destruct (run_order K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Any_client B LB _ Rl) as (_ & Lg & _). cbn [low jo_px jo_or jo_net] in *.
  assert (Two : Forall (le 2) (asks j)).
  { rewrite (rw_t _ _ _ _ Rw). apply Forall_forall. intros z I. apply in_front in I. apply in_map_iff in I as (u & <- & I). apply req_two. exact (proj1 (Forall_forall _ _) (rw_ok _ _ _ _ Rw) u I). }
  assert (Few' : length (lives j) <= length (asks j)) by (rewrite length_map; exact Few).
  assert (Le : lens j = firstn (length (lives j)) (asks j)).
  { unfold own_lens. rewrite <- (length_map (own_end K0) (lives j)). apply gaps_of; [rewrite length_map; exact Few'|]. intros n e N. rewrite nth_error_map in N. destruct (nth_error (lives j) n) as [l|] eqn:El; [|discriminate N]. injection N as <-.
    destruct (Tk n l El) as (u & a & t & Eu & _ & Im & Et & Lt & Eb & _). unfold own_end. rewrite (im_end _ _ _ _ _ Im), Nat2Z.id, Eb, <- Lt. rewrite firstn_map, total_len. cbn [Nat.add]. symmetry. exact (behind_S _ _ _ Et). }
  split; [exact Two|exact Few'|exact Le| |].
  - rewrite Le. destruct (length (lives j)) as [|n] eqn:Ln; [cbn; lia|]. destruct (nth_error (lives j) n) as [l|] eqn:El; [|apply nth_error_None in El; lia]. destruct (Tk n l El) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Q). rewrite firstn_map, total_len. exact Q.
  - exact (Nat.le_trans _ _ _ (proj1 Lg) (proj2 Lg)).
Qed.
Lemma pos_two l : Forall (le 2) l -> Forall (lt 0) l. Proof. apply Forall_impl. intros a. lia. Qed.
Lemma lens_pos j : Run j -> Forall (lt 0) (lens j).
Proof. intros R. destruct (same_lens j R) as [T _ E _ _]. rewrite E. apply Forall_forall. intros x I. exact (proj1 (Forall_forall _ _) (pos_two _ T) x (in_front _ _ _ I)). Qed.
Lemma lens_few j : Run j -> length (lens j) = length (lives j). Proof. intros _. unfold own_lens. rewrite gaps_len, length_map. reflexivity. Qed.
Lemma seen_got j : Run j -> total (lens j) <= own_seen K0 (ng j) <= length (D.s_got (ng j)).
Proof. intros R. destruct (same_lens j R) as [_ _ _ G _]. unfold own_seen. lia. Qed.
(** What nginx has taken is what HAProxy sent, as far as it goes. *)
Lemma take_is n ls s t : Forall (le 2) ls -> t <= s -> t <= S (total (firstn n ls)) -> units (firstn n ls) t = firstn t (units ls s).
Proof.
  intros T L1 L2. rewrite <- (firstn_skipn n ls) at 2. apply units_grow; [exact L1|]. destruct (skipn n ls) as [|u z] eqn:E; [auto|right]. assert (I : In u ls) by (rewrite <- (firstn_skipn n ls), E; apply in_or_app; right; now left). pose proof (proj1 (Forall_forall _ _) T u I). lia.
Qed.
Theorem took_front j : Run j -> n_take (up_snap j) = firstn (own_seen K0 (ng j)) (n_put (up_snap j)).
Proof.
  intros R. destruct (same_lens j R) as [T _ E _ Se]. pose proof (seen_got j R) as G. cbn [up_snap n_put n_take]. unfold own_units, put_units. rewrite E at 1. apply take_is; [exact T|lia|]. rewrite <- E. unfold own_seen. lia.
Qed.
(** Each response is for a request of which nginx has an octet. *)
Theorem there_seen j n : Run j -> There V Call Disp PCall KA K0 (ng j) n -> n <= length (lens j) /\ total (firstn n (lens j)) < own_seen K0 (ng j).
Proof.
  intros R (Ln & P & r & Ch & Eg & Nr). rewrite (lens_few j R). split; [exact Ln|]. pose proof (proj1 (low_r j R)) as Rl. destruct (same_lens j R) as [T Fe E G Se].
  assert (Lt : total (firstn n (lens j)) < length (D.s_got (ng j))); [|pose proof (total_mono (lens j) n (length (lens j)) ltac:(rewrite lens_few by exact R; exact Ln)) as M; rewrite firstn_all in M; unfold own_seen; lia].
  destruct (took_row K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Any_client B LB _ Rl) as (os & y & qs & Rw & _). cbn [low jo_px jo_or] in *.
  assert (Fe' : n <= length (hx_t K (hx j))) by (rewrite length_map in Fe; exact (Nat.le_trans _ _ _ Ln Fe)). pose proof (rw_len _ _ _ _ Rw) as Lo. set (T0 := firstn n os). assert (L0 : length T0 = n) by (unfold T0; rewrite length_firstn; apply Nat.min_l; exact (Nat.le_trans _ _ _ Fe' (proj1 Lo))).
  assert (E0 : len T0 = firstn n (asks j)) by (rewrite (rw_t _ _ _ _ Rw), firstn_firstn, Nat.min_l by exact Fe'; unfold T0; symmetry; apply firstn_map).
  assert (E1 : total (firstn n (lens j)) = length (concat T0)) by (rewrite E, firstn_firstn, Nat.min_l, <- E0 by exact Ln; apply total_len).
  assert (Lc : length (concat T0) <= length (b_put (bk j))).
  { pose proof (sent_put K Kq C kf cap B LB _ (hap_r j R)). rewrite <- E1. pose proof (total_mono (lens j) n (length (lens j)) ltac:(rewrite lens_few by exact R; exact Ln)) as M. rewrite firstn_all in M. lia. }
  assert (Eb : b_put (bk j) = concat T0 ++ skipn (length (concat T0)) (b_put (bk j))).
  { pose proof (rw_text _ _ _ _ Rw) as Tx. rewrite <- (firstn_skipn n os), concat_app in Tx. fold T0 in Tx. rewrite <- (firstn_skipn (length (concat T0)) (b_put (bk j))) at 1. f_equal. apply (f_equal (firstn (length (concat T0)))) in Tx. rewrite !firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r, (proj2 (Nat.sub_0_le _ _) Lc), firstn_O, app_nil_r in Tx. symmetry. exact Tx. }
  destruct (DeltaSeqAns.row_front K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Any_client B LB _ T0 _ n P Rl Eb) as (EP & _); cbn [low jo_px jo_or]; [exact (eq_trans E0 (f_equal (fun k => firstn k (asks j)) (eq_sym L0)))|exact (eq_sym L0)|exact Ln|exact Ch|].
  rewrite E1, Eg, EP, length_app, zs_len. destruct r; [congruence|cbn; lia].
Qed.
Lemma cause_seen j e : Run j -> In e (D.s_resp (ng j)) -> D.e_no e <= length (lens j) /\ total (firstn (D.e_no e) (lens j)) < own_seen K0 (ng j).
Proof.
  intros R I. pose proof (shaped V Call Disp PCall KA IR BR CR K0 Expects IRm BRm BRi CRm _ (ngx_r j R)) as Shp. rewrite Forall_forall in Shp. exact (there_seen j _ R (proj1 (Shp e I))).
Qed.

(** *** The reads *)
Lemma rd_ends l : ends_e (map rd_rsp l) = DeltaSeqAns.fins l.
Proof. induction l as [|e l IH]; [reflexivity|]. unfold ends_e, DeltaSeqAns.fins in *. cbn. destruct (rv_fin e); cbn; now rewrite IH. Qed.
Lemma upto_step E k e : nth_error E k = Some e -> upto E (S k) = upto E k + length (D.e_text e).
Proof. intros N. rewrite <- !own_far, (far_next _ _ (own_rsp e)); [reflexivity|]. rewrite nth_error_map, N. reflexivity. Qed.
Lemma rds_are l pos E : Answers l pos E -> map rd_rsp l = firstn (length l) (map own_rsp E).
Proof.
  intros [L _ A]. apply nth_error_ext. intros k. rewrite nth_error_map, nth_error_firstn, nth_error_map. destruct (Nat.ltb_spec k (length l)) as [Lk|Lk]; [|rewrite (proj2 (nth_error_None l k) Lk); reflexivity].
  destruct (nth_error l k) as [e|] eqn:N; [|apply nth_error_None in N; lia]. destruct (A k e N) as (ev & Ev & E1 & E2 & E3). rewrite Ev. cbn. unfold rd_rsp, own_rsp. rewrite E1, E2, E3, (upto_step _ _ _ Ev). cbn. do 2 f_equal. lia.
Qed.
Theorem now_all j n : Run j -> fx_tail K (px j) = TNow n -> exists ev, nth_error (D.s_resp (ng j)) (n_rd n) = Some ev /\ D.e_final ev = true /\ D.e_no ev = n_no n /\ n_at n = upto (D.s_resp (ng j)) (n_rd n) /\
  0 < had_len n <= length (D.e_text ev) /\ (read_all n = true <-> had_len n = length (D.e_text ev)).
Proof.
  intros R E. destruct (now_in K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB j n R E) as (ev & N1 & N2 & N3 & N4 & N5 & (z & u & N6) & _).
  destruct (low_r j R) as (_ & T & _). pose proof (mix_ngx K Kok Kq C kf OK QOK IO HR HM cap Hcap on V Call Disp PCall KA CS IR BR CR K0 Expects IRm BRm BRi CRm Cl B LB j R) as Tn. unfold Tail_ok, Tail_ngx in *. rewrite E in T, Tn. destruct Tn as [(ev' & X1 & _ & _ & X4) _]. assert (ev' = ev) as -> by congruence.
  destruct T as [_ G _ _ _]. destruct (got_len _ _ G) as (Lh & _). exists ev. do 4 (split; [assumption|]). split; [unfold had_len; lia|]. unfold read_all, had_len, Of_text, Got_ok in *. destruct (n_c n) as [c|].
  - destruct X4 as (r & o & Ok & Kr & Et). destruct G as [C1 _ (w & y & C2 & C3 & C4) _ _ _ _]. rewrite Et in N6. pose proof (read_ends_c _ _ _ _ _ _ _ _ _ _ _ Ok Kr N6 C1 C2 C4) as Q. rewrite C3 in Q. rewrite Et, <- Q. destruct (cp_r c); split; congruence.
  - destruct X4 as (b & -> & Lb). rewrite Nat.eqb_eq. lia.
Qed.
Lemma part_is j : Run j -> Part_ok (map rd_rsp (rds j)) (resps j) (part_f (px j)) /\ Part_end (map rd_rsp (rds j)) (resps j) (part_f (px j)).
Proof.
  intros R. pose proof (rds_are _ _ _ (answers_r j R)) as Er. unfold own_rsps in *. split; [split|].
  - exists (skipn (length (rds j)) (map own_rsp (D.s_resp (ng j)))). rewrite Er. symmetry. apply firstn_skipn.
  - unfold part_f. intros f z. destruct (fx_tail K (px j)) as [|n|i e] eqn:T; try discriminate. destruct (Nat.eqb_spec (n_rd n) (length (rds j))) as [Q|]; [|discriminate]. intros [= <- <-].
    destruct (now_all j n R T) as (ev & N1 & N2 & _ & _ & N5 & N6). split; [lia|]. exists (own_rsp ev). rewrite length_map, <- Q, nth_error_map, N1. split; [reflexivity|]. split; [exact N2|]. split; [exact (proj2 N5)|exact (proj1 N6)].
  - unfold part_f. intros f z e. destruct (fx_tail K (px j)) as [|n|i e0] eqn:T; try discriminate. destruct (Nat.eqb_spec (n_rd n) (length (rds j))) as [Q|]; [|discriminate]. intros [= <- <-].
    destruct (now_all j n R T) as (ev & N1 & _ & _ & _ & _ & N6). rewrite length_map, <- Q, nth_error_map, N1. intros [= <-]. exact (proj2 N6).
Qed.
Theorem read_is j : Run j -> up_got (px j) = firstn (length (up_got (px j))) (kinds_e (resps j)).
Proof. intros R. destruct (part_is j R) as (P1 & P2). exact (read_front _ _ _ P1 P2). Qed.
Lemma rds_far j : Run j -> total (map r_len (map rd_rsp (rds j))) = upto (D.s_resp (ng j)) (length (rds j)).
Proof. intros R. rewrite (rds_are _ _ _ (answers_r j R)), <- own_far. reflexivity. Qed.
Lemma rds_on x x' : hxstep K Q kf cap x x' -> exists y, g_rd (h_log (hx_b K x')) = g_rd (h_log (hx_b K x)) ++ y.
Proof.
  intros S. destruct S; cbn [hx_b with_back put_in h_log g_rd]; try (match goal with X : hstep _ _ _ _ _ _ |- _ => exact (HapFacts.on_rd _ _ _ (HapFacts.hstep_onward _ _ _ _ _ _ X)) end); exists []; symmetry; apply app_nil_r.
Qed.
(** *** Which request each octet is for, by the records *)
(** HAProxy used octet [m] of the response line for the request that its read
    has the number of. *)
Definition Takes_up (j : J) (_ : unit) (m n : nat) : Prop := (exists e, In e (rds j) /\ fst (rv_at e) <= m < snd (rv_at e) /\ n = rv_no e) \/
  exists w, fx_tail K (px j) = TNow w /\ n_rd w = length (rds j) /\ n_at w <= m < n_at w + had_len w /\ n = n_no w.
(** nginx wrote octet [m] for the request with that number, which began, by
    nginx's own marks, at that place. *)
Definition Wrote_at (j : J) (m : nat) (e : D.out_ev) : Prop := exists k, nth_error (D.s_resp (ng j)) k = Some e /\ upto (D.s_resp (ng j)) k <= m < upto (D.s_resp (ng j)) (S k).
Definition Made_up (j : J) (_ : unit) (m : nat) (q : bool * nat) : Prop := exists e, Wrote_at j m e /\ q = (true, total (firstn (D.e_no e) (lens j))).
(** An octet for a request of which nginx has nothing. *)
Definition For_none (j : J) (_ : unit) (m : nat) : Prop := exists e, Wrote_at j m e /\ (length (lens j) < D.e_no e \/ own_seen K0 (ng j) <= total (firstn (D.e_no e) (lens j))).
Lemma lies_wrote j m k e : Lies (resps j) m k e -> exists ev, nth_error (D.s_resp (ng j)) k = Some ev /\ e = own_rsp ev /\ upto (D.s_resp (ng j)) k <= m < upto (D.s_resp (ng j)) (S k).
Proof.
  intros [N L]. unfold own_rsps in *. rewrite own_far in L. rewrite nth_error_map in N. destruct (nth_error (D.s_resp (ng j)) k) as [ev|] eqn:Ev; [|discriminate N]. injection N as <-. exists ev. rewrite (upto_step _ _ _ Ev). auto.
Qed.
Lemma wrote_lies j m k ev : nth_error (D.s_resp (ng j)) k = Some ev -> upto (D.s_resp (ng j)) k <= m < upto (D.s_resp (ng j)) (S k) -> Lies (resps j) m k (own_rsp ev).
Proof. intros N L. rewrite (upto_step _ _ _ N) in L. unfold own_rsps. split; [rewrite nth_error_map, N; reflexivity|rewrite own_far; exact L]. Qed.
Lemma got_len_up j : Run j -> length (up_got (px j)) = upto (D.s_resp (ng j)) (length (rds j)) + match part_f (px j) with Some (_, z) => z | None => 0 end.
Proof. intros R. unfold up_got. rewrite read_len, (rds_far j R). reflexivity. Qed.
Theorem takes_up j : Run j -> forall m n, Takes_up j tt m n <-> used_at (up_snap j) tt m n.
Proof.
  intros R m n. unfold used_at. cbn [up_snap n_got]. destruct (part_is j R) as (Pk & _). pose proof (got_len_up j R) as Lg. pose proof (answers_r j R) as [Fw _ An]. split.
  - assert (X : forall k ev, nth_error (D.s_resp (ng j)) k = Some ev -> upto (D.s_resp (ng j)) k <= m < upto (D.s_resp (ng j)) (S k) -> m < length (up_got (px j)) -> n = D.e_no ev -> m < length (up_got (px j)) /\ n = fins (firstn m (up_got (px j)))).
    { intros k ev N L Lm ->. split; [exact Lm|]. destruct (read_who _ _ _ m Pk (turn_r j R) Lm) as (k' & e & Li & E). etransitivity; [|symmetry; exact E]. destruct (lies_one _ _ _ _ _ _ Li (wrote_lies j m k ev N L)) as (_ & ->). reflexivity. }
    intros [(e & I & L & ->)|(w & T & Q & L & ->)].
    + apply In_nth_error in I as (k & N). destruct (An k e N) as (ev & Ev & E1 & _ & E3). rewrite E3 in L. cbn [fst snd] in L. assert (Lk : k < length (rds j)) by (apply nth_error_Some; congruence). apply (X k ev Ev L); [|exact E1].
      rewrite Lg. pose proof (far_mono (resps j) (S k) (length (rds j)) Lk) as M. unfold own_rsps in M. rewrite !own_far in M. lia.
    + destruct (now_all j w R T) as (ev & N1 & _ & N3 & N4 & N5 & _). rewrite N4 in L. apply (X (n_rd w) ev N1); [rewrite (upto_step _ _ _ N1); split; [exact (proj1 L)|exact (Nat.lt_le_trans _ _ _ (proj2 L) (proj1 (Nat.add_le_mono_l _ _ _) (proj2 N5)))]| |congruence]. rewrite Lg. unfold part_f. rewrite T, (proj2 (Nat.eqb_eq _ _) Q), <- Q. exact (proj2 L).
  - intros (Lm & ->). destruct (read_who _ _ _ m Pk (turn_r j R) Lm) as (k & e & Li & E). destruct (lies_wrote j m k e Li) as (ev & Ev & -> & L). change (fins (firstn m (up_got (px j))) = D.e_no ev) in E. rewrite E.
    destruct (Nat.lt_ge_cases k (length (rds j))) as [Lk|Lk].
    + left. destruct (nth_error (rds j) k) as [e|] eqn:N; [|apply nth_error_None in N; lia]. destruct (An k e N) as (ev' & Ev' & E1 & _ & E3). assert (ev' = ev) as -> by congruence. exists e. split; [exact (nth_error_In _ _ N)|]. rewrite E3. auto.
    + right. pose proof (far_mono (resps j) (length (rds j)) k Lk) as M. unfold own_rsps in M. rewrite !own_far in M. rewrite Lg in Lm. unfold part_f in Lm. destruct (fx_tail K (px j)) as [|w|i e0] eqn:T; [lia| |lia]. destruct (Nat.eqb_spec (n_rd w) (length (rds j))) as [Q|]; [|lia].
      destruct (now_all j w R T) as (ev' & N1 & _ & N3 & N4 & N5 & _). exists w. split; [reflexivity|]. split; [exact Q|]. rewrite N4, Q. split; [split; [exact (Nat.le_trans _ _ _ M (proj1 L))|exact Lm]|].
      pose proof (wrote_lies j m (n_rd w) ev' N1) as Li'. rewrite (upto_step _ _ _ N1), Q in Li'. destruct (lies_one _ _ _ _ _ _ Li (Li' (conj (Nat.le_trans _ _ _ M (proj1 L)) (Nat.lt_le_trans _ _ _ Lm (proj1 (Nat.add_le_mono_l _ _ _) (proj2 N5)))))) as (-> & _). rewrite <- Q in *. congruence.
Qed.
Theorem made_up j : Run j -> forall m q, Made_up j tt m q <-> made_at (up_snap j) tt m q.
Proof.
  intros R m q. unfold made_at. destruct (same_lens j R) as [T Fe E G Se]. pose proof (units_begin (up_snap j) (asks j) (length (b_sent (bk j)))) as Ub.
  assert (Eq : forall e, In e (D.s_resp (ng j)) -> D.e_no e <= length (asks j) /\ total (firstn (D.e_no e) (lens j)) = total (firstn (D.e_no e) (asks j)) /\ total (firstn (D.e_no e) (lens j)) < length (b_sent (bk j))).
  { intros e I. destruct (cause_seen j e R I) as (L1 & L2). rewrite (lens_few j R) in L1. pose proof (seen_got j R). split; [lia|]. split; [rewrite E, firstn_firstn, Nat.min_l by exact L1; reflexivity|lia]. }
  split.
  - intros (e & (k & N & L) & ->). split; [reflexivity|]. destruct (lies_item _ _ _ _ (wrote_lies j m k e N L)) as (i & Ni & Ci). exists i, (D.e_no e). split; [exact Ni|]. split; [exact Ci|]. destruct (Eq e (nth_error_In _ _ N)) as (Q1 & Q2 & Q3). apply Ub; [reflexivity|exact (pos_two _ T)|]. cbn [snd]. rewrite <- Q2. auto.
  - intros (Eb & i & c & Ni & Ci & Be). destruct q as [b a]. cbn [fst snd] in *. subst b. cbn [up_snap n_emit] in Ni. assert (Lm : m < total (map r_len (resps j))) by (rewrite <- items_len_e; apply nth_error_Some; congruence).
    destruct (lies_there _ _ Lm) as (k & e & Li). destruct (lies_item _ _ _ _ Li) as (i' & Ni' & Ci'). assert (i' = i) as -> by congruence. destruct (lies_wrote _ _ _ _ Li) as (ev & Ev & -> & L). assert (c = D.e_no ev) as -> by (cbn in Ci'; congruence).
    exists ev. split; [exists k; auto|]. f_equal. destruct (Eq ev (nth_error_In _ _ Ev)) as (_ & Q2 & _). rewrite Q2. apply Ub in Be; [|reflexivity|exact (pos_two _ T)]. exact (proj1 (proj2 Be)).
Qed.
Theorem never_none j : Run j -> forall m, ~ For_none j tt m.
Proof. intros R m (e & (k & N & _) & H). destruct (cause_seen j e R (nth_error_In _ _ N)). lia. Qed.

(** *** Each state is in order *)
Theorem good_up j : Run j -> Good (up_snap j).
Proof.
  intros R. destruct (same_lens j R) as [T Fe E G Se]. pose proof (seen_got j R) as Sg. destruct (part_is j R) as (Pk & _). split; cbn [up_snap n_put n_take n_emit n_got].
  - apply units_row, pos_two, T.
  - apply units_row, lens_pos, R.
  - unfold own_units, put_units. rewrite !units_len. lia.
  - exact (read_in _ _ _ Pk).
  - intros p I. pose proof (few_begun K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB _ p (hap_r j R) I) as L. unfold up_got. rewrite (read_ends _ _ _ Pk (turn_r j R)), rd_ends. lia.
  - exact (items_placed_e _ (turn_r j R)).
  - intros i I. unfold items_e in I. apply in_flat_map in I as (e & I & J0). apply in_map_iff in J0 as (kd & <- & _). unfold own_rsps in I. apply in_map_iff in I as (ev & <- & I). destruct (cause_seen j ev R I) as (L1 & L2).
    destruct (units_there _ _ _ (lens_pos j R) L1 L2) as (p & Ip & Ep). exists p. split; [exact Ip|]. cbn. rewrite Ep. reflexivity.
Qed.
Theorem cuts_up j : Run j -> cuts_ok (up_snap j).
Proof. intros R. apply (same_cuts _ (own_seen K0 (ng j)) (length (up_got (px j)))); [exact (took_front j R)|]. cbn [up_snap n_got n_emit]. rewrite items_kinds_e. exact (read_is j R). Qed.
Lemma awaited_up j j' : Run j -> Run j' -> ng j' = ng j -> awaited (n_put (up_snap j)) (n_got (up_snap j')).
Proof.
  intros R R' En m Lm. destruct (part_is j' R') as (Pk & _). destruct (read_who _ _ _ m Pk (turn_r j' R') Lm) as (k & e & Li & Ef). destruct (lies_wrote _ _ _ _ Li) as (ev & Ev & -> & _). rewrite En in Ev. destruct (cause_seen j ev R (nth_error_In _ _ Ev)) as (L1 & L2).
  destruct (units_there _ _ _ (lens_pos j R) L1 L2) as (p & Ip & Ep). exists p. split; [|rewrite Ep; symmetry; exact Ef]. pose proof (took_front j R) as Tf. cbn [up_snap n_take] in Tf. unfold own_units in Tf. rewrite Tf in Ip. exact (in_front _ _ _ Ip).
Qed.

(** *** One step *)
Lemma put_low a b : RunS a -> StepS a b -> (exists y, put_units K (jo_px b) = put_units K (jo_px a) ++ y) /\ (dead (p_back (h_p (hx_b K (jo_px a)))) = true -> put_units K (jo_px b) = put_units K (jo_px a) /\ dead (p_back (h_p (hx_b K (jo_px b)))) = true).
Proof.
  intros R S. destruct (two_r a R) as (R1 & _). assert (Id : forall x, (exists y, put_units K x = put_units K x ++ y) /\ (dead (p_back (h_p (hx_b K x))) = true -> put_units K x = put_units K x /\ dead (p_back (h_p (hx_b K x))) = true)) by (intros x; split; [exists []; symmetry; apply app_nil_r|auto]).
  destruct S as [c p r o x H|c p r o p' (H & _) H1 H2|c p r o x H|c p r o o' H H1]; cbn [jo_px] in *; try apply Id. exact (put_grows K Kok Kq C kf OK QOK IO HR HM cap Hcap B LB p p' R1 H).
Qed.
Theorem put_up j j' : Run j -> Step j j' -> (exists y, n_put (up_snap j') = n_put (up_snap j) ++ y) /\ (n_left (up_snap j) = true -> n_put (up_snap j') = n_put (up_snap j) /\ n_left (up_snap j') = true).
Proof.
  intros R S. destruct (low_r j R) as (R1 & T & Dm). pose proof (low_step K Kq C kf cap V Call Disp PCall KA IR BR CR K0 Expects Cl B _ _ S T Dm) as Up. cbn [up_snap n_put n_left].
  change (hx j) with (jo_px (lowr j)). change (hx j') with (jo_px (lowr j')). destruct Up as [E|[S1|(a & S1 & S2)]].
  - rewrite E. split; [exists []; symmetry; apply app_nil_r|auto].
  - exact (put_low _ _ R1 S1).
  - destruct (put_low _ _ R1 S1) as ((y & E1) & D1). destruct (put_low _ _ (JoStep _ _ _ _ _ _ R1 S1) S2) as ((y' & E2) & D2). split; [exists (y ++ y'); rewrite E2, E1, app_assoc; reflexivity|]. intros D. destruct (D1 D) as (F1 & D'). destruct (D2 D') as (F2 & D''). split; [congruence|exact D''].
Qed.
Lemma tail_step f f' n : fxstep K Q kf cap f f' -> fx_tail K f = TNow n -> (exists n', fx_tail K f' = TNow n' /\ n_rd n' = n_rd n /\ had_len n <= had_len n') \/ length (g_rd (h_log (hx_b K (fx_x K f)))) < length (g_rd (h_log (hx_b K (fx_x K f')))).
Proof.
  intros S E. destruct S; cbn [fx_tail fx_x] in *; try discriminate E; injection E as <-; try (left; eexists; split; [reflexivity|]; split; [reflexivity|]; unfold had_len; cbn [given took gave stopped n_h n_k]; lia).
  right. cbn. rewrite length_app. cbn. lia.
Qed.
Theorem got_up j j' : Run j -> Run j' -> ng j' = ng j -> fxstep K Q kf cap (px j) (px j') -> exists y, up_got (px j') = up_got (px j) ++ y.
Proof.
  intros R R' En Sx. pose proof (read_is j R) as E. pose proof (read_is j' R') as E'. rewrite En in E'. assert (Le : length (up_got (px j)) <= length (up_got (px j'))).
  - rewrite (got_len_up j R), (got_len_up j' R'), En.
    assert (Mr : length (rds j) <= length (rds j')).
    { pose proof Sx as S0. destruct (low_r j R) as (_ & T & _). destruct (fx_two K Q kf cap _ _ S0 T) as [Q0|S1|x1 S1 S2 _ _ _ _ _ _ _ _ _ _].
      - rewrite Q0. apply le_n.
      - destruct (rds_on _ _ S1) as (y & ->). rewrite length_app. lia.
      - destruct (rds_on _ _ S2) as (y & ->). destruct (rds_on _ _ S1) as (y' & ->). rewrite !length_app. lia. }
    assert (Up : forall z f, part_f (px j) = Some (f, z) -> exists n, fx_tail K (px j) = TNow n /\ z = had_len n /\ n_rd n = length (rds j) /\ upto (D.s_resp (ng j)) (length (rds j)) + z <= upto (D.s_resp (ng j)) (S (length (rds j)))).
    { unfold part_f. intros z f. destruct (fx_tail K (px j)) as [|n|i e] eqn:T; try discriminate. destruct (Nat.eqb_spec (n_rd n) (length (rds j))) as [Q0|]; [|discriminate]. intros [= _ <-]. exists n. do 3 (split; [auto|]). destruct (now_all j n R T) as (ev & N1 & _ & _ & _ & N5 & _). rewrite Q0 in N1. rewrite (upto_step _ _ _ N1). lia. }
    assert (Mo : forall a b, a <= b -> upto (D.s_resp (ng j)) a <= upto (D.s_resp (ng j)) b) by (intros a b L; pose proof (far_mono (resps j) a b L) as M; unfold own_rsps in M; rewrite !own_far in M; exact M).
    destruct (part_f (px j)) as [(f, z)|] eqn:P; [|pose proof (Mo _ _ Mr); lia]. destruct (Up z f eq_refl) as (n & T & -> & Q0 & Lz). destruct (Nat.eq_dec (length (rds j')) (length (rds j))) as [Q1|Q1]; [|pose proof (Mo (S (length (rds j))) (length (rds j')) ltac:(lia)); lia].
    destruct (tail_step _ _ n Sx T) as [(n' & T' & Q2 & L2)|L]; [|lia]. unfold part_f. rewrite T', Q2, Q0, Q1, Nat.eqb_refl. lia.
  - exists (skipn (length (up_got (px j))) (up_got (px j'))). rewrite <- (firstn_skipn (length (up_got (px j))) (up_got (px j'))) at 1. f_equal. rewrite E', firstn_firstn, Nat.min_l by exact Le. symmetry. exact E.
Qed.
Theorem ngx_up j j' : Run j -> Run j' -> px j' = px j -> sq_step cd (ng j) (ng j') -> Move (up_snap j) (up_snap j').
Proof.
  intros R R' Ep S. pose proof (sq_onward _ _ _ S) as On. destruct (sq_resp _ _ _ _ _ _ _ _ _ _ _ _ S) as (x & Ex). pose proof (live_only _ _ _ S) as Sh.
  assert (Tk : exists a, n_take (up_snap j') = n_take (up_snap j) ++ a).
  { rewrite (took_front j R), (took_front j' R'). assert (Eu : n_put (up_snap j') = n_put (up_snap j)) by (cbn [up_snap n_put]; now rewrite Ep). rewrite Eu.
    assert (Le : own_seen K0 (ng j) <= own_seen K0 (ng j')).
    { destruct (NgxFacts.on_got _ _ On) as (y & Eg). destruct (NgxFacts.on_lives _ _ On) as (y' & El). destruct (same_lens j R) as [_ _ E1 _ _]. destruct (same_lens j' R') as [_ _ E2 _ _]. rewrite Ep in E2. unfold own_seen. rewrite Eg, length_app.
      assert (M : total (lens j) <= total (lens j')) by (rewrite E1, E2; apply total_mono; rewrite El, length_app; lia). lia. }
    exists (skipn (own_seen K0 (ng j)) (firstn (own_seen K0 (ng j')) (n_put (up_snap j)))). rewrite <- (firstn_skipn (own_seen K0 (ng j)) (firstn (own_seen K0 (ng j')) (n_put (up_snap j)))) at 1. f_equal. rewrite firstn_firstn, Nat.min_l by exact Le. reflexivity. }
  destruct Tk as (a & Ta). apply (MvSource _ _ a (items_e (map own_rsp x))); [exact Ta| | | | |]; cbn [up_snap n_emit n_shut n_put n_got n_left]; try (now rewrite Ep).
  - unfold own_rsps. rewrite Ex, map_app. apply items_app_e.
  - rewrite Sh. discriminate.
Qed.
Theorem keeps_up j j' : Run j -> Step j j' -> Run j' -> up_snap j' = up_snap j \/ Move (up_snap j) (up_snap j').
Proof.
  intros R S R'. pose proof (put_up j j' R S) as ((a & Pa) & Pd). destruct S as [c p r o x H|c p r o p' (H & Dm') H1 H2|c p r o x H|c p r o o' H H1].
  - left. reflexivity.
  - right. destruct (got_up _ _ R R' eq_refl H) as (b & Pb). apply (MvProxy _ _ a b); [exact Pa|exact Pb| |exact (awaited_up _ _ R R' eq_refl)|reflexivity|reflexivity|reflexivity].
    intros D. destruct (Pd D) as (E & D'). split; [|exact D']. rewrite E in Pa. rewrite <- (app_nil_r (n_put _)) in Pa at 1. symmetry. exact (app_inv_head _ _ _ Pa).
  - left. reflexivity.
  - right. exact (ngx_up _ _ R R' eq_refl H).
Qed.

(** ** The duties, and what they give *)
Definition up_view (j : J) (g : snap) : Prop := g = up_snap j.
Theorem up_duties : Duties J Run Step up_view Takes_up Made_up For_none.
Proof.
  split.
  - intros j j' g R Eg S R'. unfold up_view in Eg. subst g. destruct (keeps_up j j' R S R') as [E|M]; [left; symmetry; exact E|right]. exists (up_snap j'). split; [reflexivity|]. split; [exact (good_up j' R')|exact M].
  - intros j g R Eg. unfold up_view in Eg. subst g. exact (cuts_up j R).
  - intros j g R Eg. unfold up_view in Eg. subst g. exact (takes_up j R).
  - intros j g R Eg. unfold up_view in Eg. subst g. exact (made_up j R).
  - exact never_none.
Qed.
(** Each state that can be reached is one of which the duties speak. *)
Theorem up_reached j : Run j -> runs J Run Step up_view j.
Proof.
  induction 1 as [p o Ip Io Co|j j' R IH S].
  - apply RS0; [apply JoInit; assumption|]. cbn in Ip, Io. subst p o. reflexivity.
  - eapply RSS; [exact IH|exact S|eapply JoStep; eassumption].
Qed.
Definition up_side (j : J) : TRRelay.side bool unit := impl_side J Takes_up Made_up For_none j (up_snap j).
Theorem up_conn j : Run j -> exists t, crun turned made_once t /\ shows t (up_snap j) /\ TRLinkReal.Same_side (up_side j) (conn_side (ConnRun.px t) (sc t)) /\ ~ TRRelay.Desync_on (up_side j).
Proof. intros R. destruct (impl_conn _ _ _ _ _ _ _ up_duties j (up_reached j R)) as (t & g & H1 & H2 & -> & H4 & H5). exists t. auto. Qed.
End UP.
Print Assumptions up_duties.
Print Assumptions up_conn.
