From Stdlib Require Import ZArith NArith List Bool Arith Lia Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun HSExec H1Ser HFOctets RResp5 RField5.
From FvHttp Require SNTarget HFTargetUri HFNegotiate Ambiguity.
From HapFV Require HapInc HapDemux HapDemuxSem HapOct HapState.
From FvHapBridge Require Import HapHtx.
From FvHapBridge Require HeadSpec HapNext HapEmit HapBack.
From IVHF Require NgxHF.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import LifeHS.
From IVLife Require ConnSafe HapForward HapMany HapSafe HapOutput HapOptions HapRules HapReads.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoSafe HapToNgx.
From IVLife Require Import HapOrigin HapFwdRec HapFwdObs HapFwdKeeps HapRelay HapRespSrc HapRespObs HccView.
From IVLife Require Import RespText NgxRespGen NgxRespText HapRespOut CloseRules NgxClose HapClose NgxJoint HapPtr.
From IVLife Require NgxPartial.
From IVLife Require Import RespCut RespEvents HccExpand HapInterim NgxInterim HccInterim HapFeed HapFeedOut HapFeedSrc HccFeed NgxLate NgxLateRun NgxLateNext.
From IVLife Require Import NgxEarly NgxFate NgxEarlyNext HccEarly HapNums NgxPlace HapWire HccWhose HccEarlyRun HccXSeen NgxOctets HccOctets HccXLook HapSpans NgxSpans.
From FvHttp Require Import XOne XOneDec XOneH1B XOneH1Ex.
From FvHttp Require XOneH1Hist XOneView.
From FvHapBridge Require HeadStop.
From IVLife Require Import HccXSafe HccConn HccTwoLook HapTaken HapReason HccClient HccTwoSeen HccTwoFirst.
From FvHttp Require Import RHop4 Response XTwo.
From FvHttp Require Sender HFExact.
From IVLife Require Import HccTwoSafe.
From FvHttp Require Import RRole HFServerRead HFClientRead HFPersist HFSeq HFServerConn HFClientConn HFConn HFContext HFXRun HFXInst HFXOctets HFXProxy HFXHops XTwoEx UHfx UHfx2.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
From FvHttp Require Import HFPersist TREnds TRBook QAFrame QAPace.
From IVDelta Require Import DeltaText DeltaLife DeltaCover DeltaTexts DeltaNgx DeltaFollow DeltaUp.
From IVDelta Require DeltaLead.
From IVDelta Require Import DeltaWhose DeltaDuo DeltaDown.
From FvHttp Require QARead.
From IVDelta Require Import DeltaHop DeltaEnds DeltaBoth.
From IVLife Require Import RplyLook NgxShut RplyPlus.
From IVLife Require Import RespEvents HccClient HccInterim.

From IVDelta Require Import DeltaPast DeltaShut DeltaSide DeltaSent.
From IVLife Require Import RplyPart RplyStream.
From FvHttp Require Import HXWrite HXReply HXPledge HXGrow HXGrowFact HXGrowFrame.
From IVDelta Require Import DeltaOpen DeltaGrow DeltaFlow DeltaFlowOn.
From IVDelta Require Import DeltaJoint DeltaFlowJoint.
(** ** What an execution shows, without the values it was given with (IV992,
       IV993)

    A message is named by its number and by its places on the wire.  The
    values of HF-X (a request, a response as the grammar has it) are left
    out: a correspondence may choose them, the places it may not. *)
Definition sp : Type := nat * nat.
Definition at_us (us : list bytes) (k : nat) : nat := length (concat (firstn k us)).
Definition took_ (us : list bytes) (n : nat) : list (nat * sp) := map (fun k => (k, (at_us us k, at_us us (S k)))) (seq 0 n).
Definition txs (l : list (nat * bool * bytes)) : list bytes := map snd l.
Definition gave_ (l : list (nat * bool * bytes)) (n : nat) : list (nat * nat * bytes) := map (fun p => (fst (fst (snd p)), at_us (txs l) (fst p), snd (snd p))) (num (firstn n l)).
Definition read_ (l : list (nat * bool * bytes)) (n : nat) : list (nat * sp * bool) :=
  map (fun p => (fst (fst (snd p)), (at_us (txs l) (fst p), at_us (txs l) (S (fst p))), snd (fst (snd p)))) (num (firstn n l)).
Record hview := HView {
  v_ask : bytes; v_asked : bytes;                (* the octets of the requests: sent, and come *)
  v_rsp : bytes; v_got : bytes;                  (* of the responses *)
  v_took : list (nat * sp);                      (* the requests that the server read whole *)
  v_gave : list (nat * nat * bytes);             (* the responses that were generated to the end: of which request, where, the text *)
  v_read : list (nat * sp * bool);               (* the responses that the client read whole; is it final? *)
  v_shut : bool; v_end : bool }.                 (* the server closed; the client saw it *)
Definition of_take (x : HFXInst.taking) : nat * sp := (tk_num x, (tk_from x, tk_to x)).
Definition of_gen (x : HFXRun.rinst) : nat * nat * bytes := (ri_group x, ri_at x, ri_text x).
Definition of_read (x : HFXInst.reading) : nat * sp * bool := (rd_owner x, (rd_from x, rd_to x), rd_final x).
Definition shut_b (l : list xev) : bool := match s_write (snd (replay l)) with WShut => true | _ => false end.
Definition end_b (l : list xev) : bool := match HFClientConn.c_end (fst (replay l)) with EFin => true | _ => false end.
Definition view_x (g : list HFXRun.rinst) (l : list xev) : hview :=
  HView (outs ToServer l) (ins ToServer l) (outs ToClient l) (ins ToClient l) (map of_take (takes l)) (map of_gen g) (map of_read (reads_in l)) (shut_b l) (end_b l).
(** Of a joint execution, up to a moment. *)
Definition down_view (J : sjoint) (k : nat) : hview := let t := part_to (sj_client J) k in view_x (igens t) (wire t).
Definition up_view (J : sjoint) (k : nat) : hview := let l := part_to (sj_origin J) k in view_x (gens l) l.

Definition itx (it : itm) : nat * bool * bytes := (i_no it, i_fin it, i_txt it).
Lemma txs_itx es : txs (map itx es) = map i_txt es. Proof. unfold txs. rewrite map_map. reflexivity. Qed.
Lemma take_view (qs : list (request * bytes)) n : n <= length qs -> map of_take (map (tk_ qs) (num (firstn n qs))) = took_ (map snd qs) n.
Proof.
  intros L. rewrite map_map. unfold took_. apply list_eq_; [rewrite !length_map, num_len, length_firstn, length_seq; lia|]. intros k v Ek. rewrite nth_error_map in Ek.
  destruct (nth_error (num (firstn n qs)) k) as [(j, q)|] eqn:Ei; [|discriminate Ek]. pose proof (nth_error_In _ _ Ei) as I. pose proof (nth_lt _ _ _ Ei) as Lk. rewrite num_len, length_firstn in Lk.
  destruct (nth_some (firstn n qs) k ltac:(rewrite length_firstn; lia)) as (q' & Eq). rewrite (num_nth _ _ _ Eq) in Ei. injection Ei as <- <-. injection Ek as <-.
  rewrite nth_error_map, nth_error_seq, (proj2 (Nat.ltb_lt k n)) by lia. reflexivity.
Qed.
Lemma num_map {A B0 : Type} (h : A -> B0) (l : list A) : num (map h l) = map (fun p => (fst p, h (snd p))) (num l).
Proof.
  apply list_eq_; [rewrite length_map, !num_len, length_map; reflexivity|]. intros k v Ek. pose proof (nth_lt _ _ _ Ek) as Lk. rewrite num_len, length_map in Lk. destruct (nth_some l k Lk) as (a & Ea).
  rewrite (num_nth _ _ _ (map_nth_error h _ _ Ea)) in Ek. injection Ek as <-. rewrite nth_error_map, (num_nth _ _ _ Ea). reflexivity.
Qed.
Lemma gave_view es n : map of_gen (map (ri_ es) (num (firstn n es))) = gave_ (map itx es) n.
Proof. unfold gave_. rewrite firstn_map, num_map, !map_map. apply map_ext. intros (k & a). unfold at_us. rewrite txs_itx. reflexivity. Qed.
Lemma read_view es n : map of_read (map (rd_ es) (num (firstn n es))) = read_ (map itx es) n.
Proof. unfold read_. rewrite firstn_map, num_map, !map_map. apply map_ext. intros (k & a). unfold at_us. rewrite txs_itx. reflexivity. Qed.
Lemma at_us_old us v k : k <= length us -> at_us (us ++ v) k = at_us us k.
Proof. intros L. unfold at_us. rewrite firstn_app. replace (k - length us) with 0 by lia. rewrite firstn_O, app_nil_r. reflexivity. Qed.
Lemma num_low {A : Type} (l : list A) p : In p (num l) -> fst p < length l.
Proof. destruct p as (k & a). intros I. apply num_in in I. exact (nth_lt _ _ _ I). Qed.
Lemma gave_old l l2 n : n <= length l -> gave_ (l ++ l2) n = gave_ l n.
Proof.
  intros L. unfold gave_, txs. rewrite firstn_app. replace (n - length l) with 0 by lia. rewrite firstn_O, app_nil_r, map_app. apply map_ext_in. intros p I. apply num_low in I. rewrite length_firstn in I. rewrite at_us_old by (rewrite length_map; lia). reflexivity.
Qed.
Lemma read_old l l2 n : n <= length l -> read_ (l ++ l2) n = read_ l n.
Proof.
  intros L. unfold read_, txs. rewrite firstn_app. replace (n - length l) with 0 by lia. rewrite firstn_O, app_nil_r, map_app. apply map_ext_in. intros p I. apply num_low in I. rewrite length_firstn in I. rewrite !at_us_old by (rewrite length_map; lia). reflexivity.
Qed.
Lemma gave_next l n x : nth_error l n = Some x -> gave_ l (S n) = gave_ l n ++ [(fst (fst x), at_us (txs l) n, snd x)].
Proof. intros E. unfold gave_. rewrite (next_firstn _ _ _ E), num_snoc, map_app, length_firstn. pose proof (nth_lt _ _ _ E). rewrite Nat.min_l by lia. reflexivity. Qed.
(** *** The two ends of a run with responses under way, as the events on the
        wire have them *)
Definition Not_closed (w : HFServerConn.wmode) : Prop := w <> WShut /\ w <> WGone.
Definition Alike (w w' : HFServerConn.wmode) : Prop := w = w' \/ Not_closed w /\ Not_closed w'.
Lemma alike_shut w w' : Alike w w' -> (w = WShut <-> w' = WShut).
Proof. intros [->|((A & _) & (B0 & _))]; [reflexivity|]. split; intros X; contradiction. Qed.
Lemma run_replay hd g c d t x : HXGrow.IRun hd g c d t x -> fst (i_two x) = fst (replay (wire t)) /\ Alike (s_write (snd (i_two x))) (s_write (snd (replay (wire t)))).
Proof.
  induction 1 as [|t x e x' R (F & W) S]; [split; [reflexivity|left; reflexivity]|]. rewrite wire_app. unfold replay. rewrite fold_left_app. fold (replay (wire t)).
  inversion S as [b x0 e0 b' G St|k s op u Bg Cm|k s op v u Cm|k s op Cm|b op Sh]; subst; cbn [i_two fst snd] in *.
  - assert (X : exists l, wire [IEv e0] = l /\ (l = [] /\ b' = b \/ exists y, l = [y] /\ b' = xapply y b)).
    { eexists. split; [reflexivity|]. destruct e0 as [y|y cl f|i h a]; cbn in St |- *.
      - right. exists y. split; [reflexivity|]. exact (proj1 (gstep_facts _ _ _ _ _ _ (proj2 St))).
      - right. eexists. split; [reflexivity|]. destruct St as ((_ & _ & Eb) & _); exact Eb.
      - left. split; [reflexivity|]. exact (proj1 St). }
    destruct X as (l & -> & [(-> & ->)|(y & -> & ->)]); [split; assumption|]. cbn [fold_left xapply fst snd]. rewrite F. split; [reflexivity|]. destruct y; cbn [sapply s_write]; try exact W; left; reflexivity.
  - split; [exact F|]. destruct Bg as [_ Bw _ _ _ _ _ _ _]. rewrite Bw in W. right. split; [cbn; destruct (op_cl op); split; discriminate|]. change (wire [IStart op]) with (@nil xev). cbn [fold_left]. destruct W as [<-|(_ & W)]; [split; discriminate|exact W].
  - split; [exact F|exact W].
  - split; [exact F|]. unfold fill. destruct (op_place op); exact W.
  - split; [exact F|exact W].
Qed.
Section GEN.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variable Expects : cst -> Prop.
Variables (Cl : policy) (B : HapOct.octs) (K0 : list Z).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (qs : list request) (cx : HFTargetUri.inbound).
Hypothesis HS : HeadStop.HeadStops K C Kq.                                      (* IV-O411 *)
Variable rp : RProfile.
Variables (ck cd : ccfg) (sd su : scfg).
Hypotheses (P1 : c_persist cd = true) (P2 : k_persist su = true) (Lv : k_lv su = Must).
Hypotheses (Q1 : c_persist ck = true) (Q2 : k_persist sd = true) (Lw : k_lv sd = Must).

Variable hr : hrule.
Local Abbreviation TRun := (trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation TStep := (tstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation Env2 := (Env2 K cap B qs [] cx).
Local Abbreviation later := (later K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp).
Local Abbreviation PRun := (plrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation PStp := (pstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation usteps := (under_steps K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation FRun := (frun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation FStep := (fstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation hp t := (p_of K (h_s K (t_e K t))).
Local Abbreviation wrote t := (evs (l_W (h_l K (t_e K t)))).
Local Abbreviation Wa := (Wrote_as K qs).
Local Abbreviation rqs := (asks_of qs).
Local Abbreviation str := (str K).
Local Abbreviation at_t s := (pl_t K (st_p K s)).
Local Abbreviation wr0 t := (length (p_out (hp t))).

Local Abbreviation nR t := (length (l_R (h_l K (t_e K t)))).
Local Abbreviation nx t := (h_n K (t_e K t)).
Local Abbreviation lr t := (l_R (h_l K (t_e K t))).
Local Abbreviation lw t := (l_W (h_l K (t_e K t))).
Local Abbreviation plus := (plus K).
Local Abbreviation wait_on := (wait_on K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs [] cx rp).
Local Abbreviation USide := (USide K qs cd su).
Local Abbreviation UFol := (UFol K qs).
Local Abbreviation Flow := (Flow K B qs ck sd hr).
Local Abbreviation SFol := (SFol K B qs).
Local Abbreviation FShown := (FShown K ck sd hr).
Local Abbreviation marks_of := (marks_of K).
Local Abbreviation begun := (begun K).

Local Abbreviation SDom := (SDom K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs cx rp).
Local Abbreviation SJRel := (SJRel K B qs ck cd sd su hr).
Local Abbreviation Decided := (Decided K).
Local Abbreviation sources := (sources K).
Local Abbreviation taken := (taken K).
Local Abbreviation fcount := (fcount K B).
Local Abbreviation wrote' t := (evs (l_W (h_l K (t_e K t)))).
Local Abbreviation made := (made K).
Local Abbreviation text s := (text K s).
(** ** The same, read from a state of the programs *)
Definition ev_tx (out : bytes) (x : RespEvents.ev) : nat * bool * bytes := (ev_no x, ev_fin x, at_place out (ev_at x)).
Definition out_items (s : str) : list (nat * bool * bytes) := map (ev_tx (p_out (hp (at_t s)))) (wrote (at_t s)).
(** The response that was all passed on when the client was lost. *)
Definition last_item (s : str) : list (nat * bool * bytes) := match st_c K s with Some c => [(no_of K s, true, the_part K (st_p K s) c)] | None => [] end.
Definition dropped (s : str) : bool := match st_c K s with Some c => begun s && whole_now c && (match st_fate K s with RplyStream.Lost => true | _ => false end) | None => false end.
Definition down_state (s : str) : hview := let n := down_count K B (at_t s) in
  HView (h_c K (t_e K (at_t s))) (had K B (h_s K (t_e K (at_t s)))) (firstn (st_out K s) (text s)) (firstn (st_got K s) (text s))
    (took_ (map ser qs) (u_done n)) (gave_ (out_items s ++ last_item s) (made s + if dropped s then 1 else 0)) (read_ (out_items s) (length (c_log (t_k K (at_t s))))) (st_shut K s) (st_ceof K s).
Definition up_items (t : two_st K) : list (nat * bool * bytes) := map (fun te => (t_no te, t_fin te, t_txt te)) (x_e (nx t)).
Definition up_state (s : str) : hview := let t := at_t s in let n := up_count K qs t in
  HView (sent_of K (h_s K (t_e K t))) (firstn (u_in n) (concat (otexts K qs t))) (i_wire (x_i (nx t))) (p_in (hp t))
    (took_ (otexts K qs t) (u_done n)) (gave_ (up_items t) (length (up_items t))) (read_ (up_items t) (nR t)) (closed_n (nx t)) (pl_eof K (st_p K s)).
Lemma shut_view l b : (s_write (snd (replay l)) = WShut <-> b = true) -> shut_b l = b.
Proof. unfold shut_b. intros H. destruct (s_write (snd (replay l))), b; try reflexivity; destruct H as (H1 & H2); try (specialize (H2 eq_refl); discriminate H2); specialize (H1 eq_refl); discriminate H1. Qed.
Lemma end_view l b : (HFClientConn.c_end (fst (replay l)) = EFin <-> b = true) -> end_b l = b.
Proof. unfold end_b. intros H. destruct (HFClientConn.c_end (fst (replay l))), b; try reflexivity; destruct H as (H1 & H2); try (specialize (H2 eq_refl); discriminate H2); specialize (H1 eq_refl); discriminate H1. Qed.
Lemma nums_same {A B0 X : Type} (f : A -> X) (g : B0 -> X) (l : list A) (l' : list B0) : length l = length l' -> (forall k a b, nth_error l k = Some a -> nth_error l' k = Some b -> f a = g b) -> map f l = map g l'.
Proof.
  intros L H. apply list_eq_; [rewrite !length_map; exact L|]. intros k v Ek. rewrite nth_error_map in Ek. destruct (nth_error l k) as [a|] eqn:Ea; [|discriminate Ek]. injection Ek as <-.
  destruct (nth_some l' k ltac:(pose proof (nth_lt _ _ _ Ea); lia)) as (b & Eb). rewrite (map_nth_error _ _ _ Eb). f_equal. symmetry. exact (H k a b Ea Eb).
Qed.
Theorem up_view_is h M J k : SDom h M -> SJRel h M J -> k <= M -> up_view J k = up_state (h k).
Proof.
  intros D A L. assert (Dl : FRun (h k) /\ Env2 (at_t (h k))) by (split; [eapply sdom_run|eapply sdom_env]; eassumption). destruct Dl as (R & E). assert (Rp : PRun (st_p K (h k))) by (eapply RplyStream.under; exact R).
  pose proof (sr_up _ _ _ _ _ _ _ _ _ _ _ A k L) as U. pose proof U as U0. assert (Us : DeltaJoint.UShown K cd su (st_p K (h k)) (part_to (sj_origin J) k)) by (eapply u_shows; eassumption).
  destruct U0 as (ps & es & Ls & Sd). pose proof (side_shows cd su ps head_size es _ _ _ _ Sd) as (_ & (_ & S3) & _ & (S6 & S7 & S8) & S9 & S10).
  assert (F : DeltaDuo.Fits ps head_size es (up_count K qs (at_t (h k)))) by (eapply fits_t; [..|eapply forgets_run; exact Rp|exact E|exact Ls]; eassumption).
  assert (Ei : map itx es = up_items (at_t (h k))) by (unfold up_items; symmetry; apply nums_same; [exact (Forall2_length (ls_item _ _ _ _ _ Ls))|]; intros j x y Ex Ey; destruct (forall2_at _ _ _ (ls_item _ _ _ _ _ Ls) j y Ey) as (te & Em & (N & Fi & T & _)); rewrite Ex in Em; injection Em as <-; unfold itx; rewrite N, Fi, T; reflexivity).
  destruct F as [_ (Fd & _) _ _ (Fg & _) _ (_ & Fr)]. destruct Us as [_ U2 U3 U4 _ _ _ _]. unfold up_view, view_x, up_state. cbv zeta. f_equal.
  - exact U4.
  - rewrite S3. unfold TT. rewrite (ls_text _ _ _ _ _ Ls). reflexivity.
  - exact U2.
  - exact U3.
  - rewrite S6, take_view by exact Fd. rewrite (ls_text _ _ _ _ _ Ls). reflexivity.
  - rewrite S7, gave_view, Ei. f_equal. unfold up_items. rewrite length_map. reflexivity.
  - rewrite S8, read_view, Ei. reflexivity.
  - apply shut_view. exact S9.
  - apply end_view. rewrite S10. split; [intros (_ & Q); exact Q|]. intros Q. split; [|exact Q]. apply closed_is. eapply eof_closed; eassumption.
Qed.
Lemma out_is s es : FRun s -> Env2 (at_t s) -> Wa (at_t s) es -> map itx es = out_items s.
Proof.
  intros R E W. unfold out_items. apply nums_same; [eapply len_s; eassumption|]. intros j x y Ex Ey. destruct (forall2_fwd _ _ _ W j y Ey) as (it & Ei & (N & Fi & T & _)). rewrite Ex in Ei. injection Ei as <-. unfold itx, ev_tx. rewrite N, Fi, T. reflexivity.
Qed.
Lemma asked_front s : FRun s -> Env2 (at_t s) -> exists z, TT rqs = had K B (h_s K (t_e K (at_t s))) ++ z.
Proof.
  intros R E. assert (Rt : TRun (at_t s)) by (eapply forgets_run; eapply RplyStream.under; exact R). assert (Wr : exists z, had K B (h_s K (t_e K (at_t s))) ++ z = xs (map ser qs) ++ xs []) by (eapply t_wr; eassumption). destruct Wr as (z & Wr). rewrite app_nil_r, xs_concat in Wr. exists z. rewrite tt_asks. symmetry. exact Wr.
Qed.
(** The part that does not depend on which message is begun. *)
Lemma view_grow s es' x u m d tr : FRun s -> Env2 (at_t s) -> FShown s tr -> GrowAt hr ck sd rqs head_size es' x u tr (st_shut K s) (st_ceof K s) (fcount s) m d ->
  view_x (igens tr) (wire tr) = HView (h_c K (t_e K (at_t s))) (had K B (h_s K (t_e K (at_t s)))) (firstn (st_out K s) (text s)) (firstn (st_got K s) (text s))
    (took_ (map ser qs) (u_done (down_count K B (at_t s)))) (map of_gen (igens tr)) (read_ (map itx es') (length (c_log (t_k K (at_t s))))) (st_shut K s) (st_ceof K s).
Proof.
  intros R E Sh G. destruct (asked_front s R E) as (z & Az). destruct Sh as [(b & y & (Rp & _) & W1 & W2) S1 S2 S3 _]. destruct (grow_shows _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) as [_ (_ & G2) _ G3 _ G5].
  assert (Fd : u_done (down_count K B (at_t s)) <= length rqs) by (exact (v_k _ _ _ _ _ _ _ _ _ _ _ _ _ (ga_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ G))).
  unfold view_x. f_equal.
  - exact S3.
  - rewrite G2. cbn [fcount cnt down_count u_in]. exact (front_is_ _ _ _ Az).
  - exact S1.
  - exact S2.
  - rewrite G3. cbn [fcount cnt u_done]. rewrite take_view by exact Fd. unfold asks_of. rewrite map_map. reflexivity.
  - rewrite G5. cbn [fcount cnt down_count u_rd]. apply read_view.
  - apply shut_view. rewrite <- (alike_shut _ _ (proj2 (run_replay _ _ _ _ _ _ Rp))). exact W1.
  - apply end_view. rewrite <- (proj1 (run_replay _ _ _ _ _ _ Rp)). exact W2.
Qed.
Theorem down_view_is h M J k : SDom h M -> SJRel h M J -> k <= M -> down_view J k = down_state (h k).
Proof.
  intros D A L. assert (Dl : FRun (h k) /\ Env2 (at_t (h k))) by (split; [eapply sdom_run|eapply sdom_env]; eassumption). destruct Dl as (R & E).
  assert (Rt : TRun (at_t (h k))) by (eapply forgets_run; eapply RplyStream.under; exact R). pose proof (sr_down _ _ _ _ _ _ _ _ _ _ _ A k L) as Fw. destruct Fw as (x & Fw).
  assert (Sh : FShown (h k) (part_to (sj_client J) k)) by (eapply flow_shows; eassumption). destruct Fw as (es & W & Fl). unfold down_view. set (tr := part_to (sj_client J) k) in *. set (s := h k) in *. clearbody tr s.
  pose proof (out_is s es R E W) as Oi. assert (Le : length es = length (wrote (at_t s))) by (eapply len_s; eassumption). assert (Lr : length (c_log (t_k K (at_t s))) <= length (map itx es)) by (rewrite length_map; eapply reads_low; eassumption).
  destruct (begun s) eqn:Bg.
  - destruct Fl as (c & q & r & te & Ec & Op & Fl). assert (Ok : cu_k c <= length (ngx_body (cu_m c) r) /\ cu_ka c = p_keep (hp (at_t s)) /\ the_part K (st_p K s) c = head_text (cu_ka c) (cu_h c) ++ firstn (cu_k c) (ngx_body (cu_m c) r)) by (eapply opened_k; eassumption). destruct Ok as (Lk & _ & Tp).
    assert (Lw0 : wr0 (at_t s) <= st_out K s) by (eapply is_begun; exact Bg). assert (Cb : fcount s = cnt K B (at_t s) (S (length es)) (st_out K s) (st_got K s)) by (eapply count_b; eassumption).
    assert (Md : made s = length es) by (rewrite Le; eapply started_all; [..|exact Rt|exact E|exact Lw0]; eassumption). pose proof (whole_is _ _ _ c _ q r te Op) as Wi.
    destruct Fl as [(op & U & Ob & Ft)|(Fe & Ek & -> & (m & d & G))].
    + assert (Dr : dropped s = false) by (unfold dropped; rewrite Ec, Bg, Wi; destruct Ft as [(-> & _)|(_ & _ & Lx)]; [apply andb_false_r|rewrite (proj2 (Nat.leb_gt _ _) Lx); reflexivity]).
      destruct U as (Xo & _ & _ & _ & _ & _ & _ & u & m & _ & G). rewrite (view_grow s _ x u m _ tr R E Sh G). destruct (grow_shows _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) as [_ _ _ _ Q _].
      unfold down_state. cbv zeta. rewrite Dr, Nat.add_0_r, map_app, Oi. f_equal; [|rewrite <- Oi, !read_old by exact Lr; reflexivity].
      rewrite Cb in Q. cbn [cnt u_gen] in Q. apply (f_equal (map of_gen)) in Q. rewrite gave_view, !map_app, Oi in Q. rewrite Md.
      assert (Lo : length es <= length (out_items s)) by (rewrite <- Oi, length_map; lia).
      match type of Q with _ = gave_ (?a ++ ?b) _ => rewrite (gave_next (a ++ b) (length es) (itx (item es (res c r) (bdy c r)))) in Q by (rewrite <- Oi, nth_error_app2 by (rewrite length_map; lia); rewrite length_map, Nat.sub_diag; reflexivity) end.
      destruct Xo as [-> | ->]; cbn [HXGrow.under map] in Q; apply app_inj_tail in Q as (Q & _); rewrite Q, !gave_old by exact Lo; reflexivity.
    + assert (Dr : dropped s = true) by (unfold dropped; rewrite Ec, Bg, Wi, Ek, Nat.leb_refl, Fe; reflexivity).
      rewrite (view_grow s _ Idle [] m d tr R E Sh G). destruct (grow_shows _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) as [_ _ _ _ Q _]. cbn [HXGrow.under map] in Q. rewrite app_nil_r in Q. rewrite Q, gave_view.
      assert (La : map itx (es ++ [item es (res c r) (bdy c r)]) = out_items s ++ last_item s).
      { rewrite map_app, Oi. f_equal. unfold last_item. rewrite Ec, Tp, Ek. unfold bdy. rewrite firstn_all. cbn [map itx item i_no i_fin i_txt res resp_of rs_head]. assert (Fw0 : DeltaDuo.fins es (length es) = length (finals (wrote (at_t s)))) by (eapply fins_wrote; eassumption). unfold no_of. rewrite <- Fw0. reflexivity. }
      unfold down_state. cbv zeta. rewrite Dr, La, <- Oi. f_equal; [unfold DeltaFlow.fcount; rewrite Bg; reflexivity|]. apply read_old. exact Lr.
  - destruct Fl as (-> & (m & d & G)). rewrite (view_grow s _ Idle [] m d tr R E Sh G). destruct (grow_shows _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) as [_ _ _ _ Q _]. cbn [HXGrow.under map] in Q. rewrite app_nil_r in Q. rewrite Q, gave_view.
    assert (Dr : dropped s = false) by (unfold dropped; rewrite Bg; destruct (st_c K s); reflexivity). unfold down_state. cbv zeta. rewrite Dr, Oi. unfold DeltaFlow.fcount. rewrite Bg. cbn [cnt u_gen]. rewrite Nat.add_0_r, gave_old; [reflexivity|].
    unfold out_items. rewrite length_map. apply started_le.
Qed.
End GEN.
