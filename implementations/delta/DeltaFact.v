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
(** *** The response that is generated at the end of an execution *)
Definition gen_ev (x : gen) (e : iev) : gen :=
  match e with
  | IStart op => Open op
  | IAppend _ v => match x with Open op => Open (grown op v) | _ => x end
  | IFinish _ => Idle
  | IAbort op => Stopped op
  | IEv _ => x end.
Definition gen_of (t : list iev) : gen := fold_left gen_ev t Idle.
Lemma run_gen hd g c d t x : HXGrow.IRun hd g c d t x -> gen_of t = i_gen x.
Proof.
  induction 1 as [|t x e x' R IH S]; [reflexivity|]. unfold gen_of in *. rewrite fold_left_app, IH. inversion S; subst; reflexivity.
Qed.
(** Of which request, where, its text so far; was it given up? *)
Definition way_view (x : gen) : option (nat * nat * bytes * bool) :=
  match x with Idle => None | Open op => Some (op_num op, op_at op, op_text op, false) | Stopped op => Some (op_num op, op_at op, op_text op, true) end.
Definition going_view (J : sjoint) (k : nat) : option (nat * nat * bytes * bool) := way_view (gen_of (part_to (sj_client J) k)).

(** ** The facts *)
(** Which connection: of the client with HAProxy, or of HAProxy with nginx. *)
Inductive conn := Front | Back.
Inductive ifact :=
| FSent (c : conn) (w : dir) (z : bytes)          (* these octets were taken by the kernel so far *)
| FCame (c : conn) (w : dir) (z : bytes)          (* these octets were received so far *)
| FTook (c : conn) (i a e : nat)                  (* the server read request [i] whole, from [a] to [e] *)
| FGave (c : conn) (i a : nat) (t : bytes)        (* a response to [i] was generated to its end, for the octets from [a] on *)
| FRead (c : conn) (i a e : nat) (fin : bool)     (* the client read a response whole, as one to its request [i] *)
| FShut (c : conn) | FSaw (c : conn)              (* the server closed; the client saw the end *)
| FGoing (i a : nat) (t : bytes) (up : bool)      (* a response of HAProxy to [i] is not generated to its end: so far it has [t]; was it given up? *)
| FFrom (p m rd md : nat)                         (* the [p]-th response of HAProxy is made from the [m]-th of nginx, taken up at [rd], decided on at [md] *)
| FFwd (i j : nat)                                (* request [i] of the client was forwarded as request [j] *)
| FFramed (m a l : nat) (b : bound).              (* HAProxy has decided: response [m] of nginx begins at [a], its head has [l] octets, and it ends so *)
Inductive ViewFact (c : conn) (v : hview) : ifact -> Prop :=
| VF_ask : ViewFact c v (FSent c ToServer (v_ask v))
| VF_asked : ViewFact c v (FCame c ToServer (v_asked v))
| VF_rsp : ViewFact c v (FSent c ToClient (v_rsp v))
| VF_got : ViewFact c v (FCame c ToClient (v_got v))
| VF_took i a e : In (i, (a, e)) (v_took v) -> ViewFact c v (FTook c i a e)
| VF_gave i a t : In (i, a, t) (v_gave v) -> ViewFact c v (FGave c i a t)
| VF_read i a e fin : In (i, (a, e), fin) (v_read v) -> ViewFact c v (FRead c i a e fin)
| VF_shut : v_shut v = true -> ViewFact c v (FShut c)
| VF_saw : v_end v = true -> ViewFact c v (FSaw c).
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
Lemma all_out_ s es : FRun s -> Env2 (at_t s) -> Wa (at_t s) es -> RR es = p_out (hp (at_t s)).
Proof. intros R E W. eapply all_out; eassumption. Qed.
Definition going_state (s : str) : option (nat * nat * bytes * bool) :=
  match st_c K s with
  | Some c => if begun s && negb (dropped s) then Some (no_of K s, wr0 (at_t s), the_part K (st_p K s) c, match st_fate K s with RplyStream.Runs => false | _ => true end) else None
  | None => None end.
Theorem going_view_is h M J k : SDom h M -> SJRel h M J -> k <= M -> going_view J k = going_state (h k).
Proof.
  intros D A L. assert (Dl : FRun (h k) /\ Env2 (at_t (h k))) by (split; [eapply sdom_run|eapply sdom_env]; eassumption). destruct Dl as (R & E).
  assert (Rt : TRun (at_t (h k))) by (eapply forgets_run; eapply RplyStream.under; exact R). pose proof (sr_down _ _ _ _ _ _ _ _ _ _ _ A k L) as Fw. destruct Fw as (x & Fw).
  destruct Fw as (es & W & Fl). unfold going_view. set (tr := part_to (sj_client J) k) in *. set (s := h k) in *. clearbody tr s.
  assert (Gx : forall es' u m d, GrowAt hr ck sd rqs head_size es' x u tr (st_shut K s) (st_ceof K s) (fcount s) m d -> gen_of tr = x).
  { intros es' u m d G. destruct (grow_shows _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) as [(b & (Rn & _) & _) _ _ _ _ _]. exact (run_gen _ _ _ _ _ _ Rn). }
  destruct (begun s) eqn:Bg.
  - destruct Fl as (c & q & r & te & Ec & Op & Fl). assert (Ok : cu_k c <= length (ngx_body (cu_m c) r) /\ cu_ka c = p_keep (hp (at_t s)) /\ the_part K (st_p K s) c = head_text (cu_ka c) (cu_h c) ++ firstn (cu_k c) (ngx_body (cu_m c) r)) by (eapply opened_k; eassumption). destruct Ok as (Lk & _ & Tp).
    pose proof (whole_is _ _ _ c _ q r te Op) as Wi. pose proof (all_out_ s es R E W) as Ao. assert (Fw0 : DeltaDuo.fins es (length es) = length (finals (wrote (at_t s)))) by (eapply fins_wrote; eassumption).
    unfold going_state, dropped. rewrite Ec, Bg, Wi. destruct Fl as [(op & U & Ob & Ft)|(Fe & Ek & -> & (m & d & G))].
    + destruct U as (Xo & [O1 _ O3 _ O5 _ _] & _ & _ & _ & _ & _ & u & m & _ & G). rewrite (Gx _ _ _ _ G). assert (Ve : (op_num op, op_at op, op_text op) = (no_of K s, wr0 (at_t s), the_part K (st_p K s) c)).
      { unfold op_text, no_of. rewrite O1, O3, O5, Ob, Tp, Ao, <- Fw0. reflexivity. }
      destruct Ft as [(-> & ->)|(Nf & -> & Lx)]; cbn [way_view]; injection Ve as -> -> ->; [rewrite andb_false_r; reflexivity|]. rewrite (proj2 (Nat.leb_gt _ _) Lx). cbn [andb negb]. destruct (st_fate K s); [congruence|reflexivity..].
    + rewrite (Gx _ _ _ _ G), Ek, Nat.leb_refl, Fe. reflexivity.
  - destruct Fl as (-> & (m & d & G)). rewrite (Gx _ _ _ _ G). unfold going_state. rewrite Bg. destruct (st_c K s); reflexivity.
Qed.

(** ** The facts (IV992 to IV995, IV997)

    [FactAt h J k f]: at the moment [k], [f] can be seen.  What is on a
    connection is taken from the execution [J] of that moment; which
    request was forwarded as which message, and what HAProxy has decided
    about a response, are in no execution and are taken from the history. *)
Local Abbreviation fwd s i j := (HccWhose.Forwarded K qs (gof K (t_e K (at_t s))) (t_n K (at_t s)) i j).
Inductive FactAt (h : nat -> str) (J : sjoint) (k : nat) : ifact -> Prop :=
| FA_view c f : ViewFact c (match c with Front => down_view J k | Back => up_view J k end) f -> FactAt h J k f
| FA_going i a t b : going_view J k = Some (i, a, t, b) -> FactAt h J k (FGoing i a t b)
| FA_from p c : nth_error (sj_causes J) p = Some c -> ca_made c <= k -> FactAt h J k (FFrom p (ca_src c) (ca_read c) (ca_made c))
| FA_fwd i j : fwd (h k) i j -> FactAt h J k (FFwd i j)
| FA_framed c : st_c K (h k) = Some c -> FactAt h J k (FFramed (nR (at_t (h k))) (p_pos (hp (at_t (h k)))) (oh_len (cu_h c)) (oh_bound (cu_h c))).

(** *** They do not depend on the execution that was chosen (IV998) *)
Theorem views_free h M J1 J2 k : SDom h M -> SJRel h M J1 -> SJRel h M J2 -> k <= M ->
  down_view J1 k = down_view J2 k /\ up_view J1 k = up_view J2 k /\ going_view J1 k = going_view J2 k /\ sj_causes J1 = sj_causes J2.
Proof.
  intros D A1 A2 L. repeat split.
  - rewrite (down_view_is h M J1 k D A1 L), (down_view_is h M J2 k D A2 L). reflexivity.
  - rewrite (up_view_is h M J1 k D A1 L), (up_view_is h M J2 k D A2 L). reflexivity.
  - rewrite (going_view_is h M J1 k D A1 L), (going_view_is h M J2 k D A2 L). reflexivity.
  - eapply scauses_same; eassumption.
Qed.
Lemma fact_same h J1 J2 k f : down_view J1 k = down_view J2 k -> up_view J1 k = up_view J2 k -> going_view J1 k = going_view J2 k ->
  (forall p c, ca_made c <= k -> nth_error (sj_causes J1) p = Some c -> nth_error (sj_causes J2) p = Some c) -> FactAt h J1 k f -> FactAt h J2 k f.
Proof.
  intros E1 E2 E3 E4 [c g Vf|i a t b G|p c Ec Lc|i j F|c Ec].
  - apply (FA_view _ _ _ c). destruct c; [rewrite <- E1|rewrite <- E2]; exact Vf.
  - apply FA_going. rewrite <- E3. exact G.
  - apply FA_from; auto.
  - apply FA_fwd. exact F.
  - apply FA_framed. exact Ec.
Qed.
Theorem facts_free h M J1 J2 k f : SDom h M -> SJRel h M J1 -> SJRel h M J2 -> k <= M -> FactAt h J1 k f <-> FactAt h J2 k f.
Proof.
  intros D A1 A2 L. destruct (views_free h M J1 J2 k D A1 A2 L) as (E1 & E2 & E3 & E4). split; apply fact_same; auto; intros p c _; rewrite E4; auto.
Qed.

(** *** They stay as the history goes on (IV998) *)
Lemma view_kept J J' k : k < length (sj_client J) -> k < length (sj_origin J) -> SExtends J J' -> down_view J' k = down_view J k /\ up_view J' k = up_view J k /\ going_view J' k = going_view J k.
Proof. intros L1 L2 (x & y & c & E1 & E2 & _). unfold down_view, up_view, going_view. rewrite E1, E2, !part_old by assumption. auto. Qed.
Theorem facts_kept h M J h' M' J' k f : SDom h M -> SJRel h M J -> SDom h' M' -> SJRel h' M' J' -> Same_hist K h h' M -> M <= M' -> SExtends J J' -> k <= M -> FactAt h' J' k f <-> FactAt h J k f.
Proof.
  intros D A D' A' Sp Lm X L. destruct (sr_len _ _ _ _ _ _ _ _ _ _ _ A) as (L1 & L2). destruct (view_kept J J' k ltac:(lia) ltac:(lia) X) as (E1 & E2 & E3). pose proof (Sp k L) as Ek. destruct X as (x & y & z & _ & _ & E4).
  assert (Cs : forall p c, ca_made c <= k -> nth_error (sj_causes J') p = Some c <-> nth_error (sj_causes J) p = Some c).
  { intros p c Lc. rewrite E4. split; [|intros Ec; rewrite nth_error_app1 by exact (nth_lt _ _ _ Ec); exact Ec]. intros Ec.
    destruct (Nat.lt_ge_cases p (length (sj_causes J))) as [Lp|Lp]; [rewrite nth_error_app1 in Ec by exact Lp; exact Ec|exfalso]. rewrite <- E4 in Ec. destruct (sr_cause _ _ _ _ _ _ _ _ _ _ _ A' p c Ec) as (B1 & _). rewrite Sp in B1 by lia. pose proof (nth_lt _ _ _ B1) as Lq.
    rewrite (sr_all _ _ _ _ _ _ _ _ _ _ _ A) in Lp. assert (Ll : length (sources (h (ca_made c))) <= length (sources (h M))) by (eapply src_len; [exact D|lia]). lia. }
  assert (G : FactAt h' J' k f <-> FactAt h J' k f).
  { split; intros [c g Vf|i a t b G|p c Ec Lc|i j F|c Ec]; try (econstructor; eassumption); try (rewrite Ek in *; econstructor; eassumption); try (rewrite <- Ek in *; econstructor; eassumption). }
  rewrite G. split; apply fact_same; auto; intros p c Lc; apply (Cs p c Lc).
Qed.
Local Abbreviation E t := (x_e (nx t)).
(** Whose response is under way: its request was forwarded as the message
    that it answers. *)
Theorem open_fwd t a m h : TRun t -> Env2 t -> Ready K t a m -> opens m (waits (hp t)) = Some h -> exists te, nth_error (x_e (nx t)) (nR t) = Some te /\ t_fin te = true /\
  HccWhose.Forwarded K qs (gof K (t_e K t)) (t_n K t) (length (finals (wrote t))) (t_no te).
Proof.
  intros Rn En [U1 (st & U2 & U2') U3 (U4 & U5 & U6) (rq & U7) U8] Oh.
  assert (Rr : egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 (t_e K t)) by (eapply t_run; exact Rn).
  pose proof (e2_env _ _ _ _ _ _ _ En) as Ev.
  assert (Pt : exists aa n, Parts K Kq C kf cap B qs (t_e K t) aa n) by (eapply parts; eassumption). destruct Pt as (aa & n1 & Pa). pose proof (t_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp _ Rn) as Nl.
  assert (Mt : l_R (h_l K (t_e K t)) = firstn (length (l_R (h_l K (t_e K t)))) (NgxInterim.put 0 (E t)) /\ forall m0 r, nth_error (l_R (h_l K (t_e K t))) m0 = Some r -> exists te, nth_error (E t) m0 = Some te /\ ev_no r = t_no te /\ ev_fin r = t_fin te /\ at_place (p_in (hp t)) (ev_at r) = t_txt te) by (eapply matches; eassumption).
  destruct Mt as (Mt & _). destruct (read_places _ _ _ _ _ _ _ _ Nl) as (Rp & Lp & CoR & CoW & _). destruct (owned _ _ _ _ _ _ _ _ Nl) as (Pp & _). fold (hp t) in Rp, Lp, Pp.
  assert (El : elog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects (x_i (h_n K (t_e K t))) (E t)) by (exact (eo_ngx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rr)))).
  destruct (early_octets _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ El) as (z3 & W3).
  destruct (eo_wire _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rr))) as (zw & W6). cbn [gof g_s g_n] in W6. fold (hp t) in W6.
  set (k := nR t) in *.
  assert (Ps : p_pos (hp t) = length (NgxInterim.texts (firstn k (E t)))) by (rewrite NgxInterim.put_firstn in Mt; rewrite Mt in Rp; exact (put_end _ _ Rp)).
  assert (Wt : waits (hp t) ++ zw ++ z3 = NgxInterim.texts (skipn k (E t))).
  { assert (X : skipn (p_pos (hp t)) (NgxInterim.texts (E t)) = waits (hp t) ++ zw ++ z3) by (rewrite W3, W6, <- app_assoc; unfold waits; apply skipn_less; exact Lp). rewrite <- X, Ps. rewrite <- (firstn_skipn k (E t)) at 2. rewrite NgxInterim.texts_app, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  destruct (opens_more _ _ _ (zw ++ z3) Oh) as (Oh0 & Lh & Ct). assert (Oh' : opens m (NgxInterim.texts (skipn k (E t))) = Some h) by (rewrite <- Wt; exact Oh0). clear Oh0.
  destruct (nth_error (E t) k) as [te|] eqn:Ek.
  2:{ exfalso. rewrite (skipn_all2 (E t)) in Oh' by (apply nth_error_None; exact Ek). destruct (opens_more _ _ _ [] Oh') as (_ & X & _). cbn in X. lia. }
  set (rest := NgxInterim.texts (skipn (S k) (E t))). assert (Tw : NgxInterim.texts (skipn k (E t)) = t_txt te ++ rest) by (rewrite (skipn_at _ _ _ Ek); reflexivity). rewrite Tw in Oh', Wt.
  destruct (t_fin te) eqn:Ft.
  2:{ exfalso. rewrite (hundreds V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ k te El Ek Ft), no_early in Oh'. discriminate Oh'. }
  (* the message *)
  unfold reading in U1. rewrite U2, U3 in U1. destruct (p_res (hp t)) eqn:Rs; [discriminate U1|]. injection U1 as Um.
  destruct (pt_back _ _ _ _ _ _ Pp a U3) as (_ & Ab & Nr). rewrite Rs in Nr. pose proof (pt_st _ _ _ _ _ _ Pp st U2) as Es. destruct (pt_front _ _ _ _ _ _ Pp a U4) as (_ & _ & _ & Nw). rewrite U5 in Nw.
  assert (Tn : t_no te = now_up (hp t)).
  { rewrite (early_counted _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ El k te Ek), <- Nr. unfold finals. rewrite Mt, NgxInterim.put_firstn. generalize (firstn k (E t)) 0. induction l as [|x l IH]; intros b; [reflexivity|]. unfold NgxInterim.tfin in *. cbn [NgxInterim.put filter ev_fin]. destruct (t_fin x); cbn [length]; rewrite <- (IH (b + length (t_txt x))); reflexivity. }
  assert (Tx : exists r, nresp_ok r /\ t_txt te = ngx_text (meth_of (HapBack.s_h st)) r /\ bytes_eqb (meth_of (HapBack.s_h st)) s_CONNECT = false).
  { assert (A : if t_fin te then exists r, nresp_ok r /\ t_txt te = ngx_text (meth_of (snd (HapBack.s_p st, HapBack.s_h st))) r /\ bytes_eqb (meth_of (snd (HapBack.s_p st, HapBack.s_h st))) s_CONNECT = false else t_txt te = s100) by (eapply ans_text; try eassumption; rewrite Tn; exact Es). rewrite Ft in A. exact A. }
  rewrite Um in Tx. destruct Tx as (r & Ok & Et & Nc). rewrite Et in Oh', Wt.
  (* the client's request *)
  pose proof (pt_msgs _ _ _ _ _ _ Pp _ _ Es) as (i & Ei & (w0 & Ew & So)). pose proof Ei as Ei0. rewrite Ab in Ei. injection Ei as Ei. cbn [snd] in So. destruct (so_some K w0 _ So) as (lin & Hl & Cs).
  destruct (en_scene _ _ _ _ _ _ _ Ev) as [S1 S2 S3 S4 S5 S6 S7 S8 S9].
  assert (Wr : exists z, had K B (h_s K (t_e K t)) ++ z = xs (map ser qs) ++ xs []) by (eapply t_wr; eassumption). destruct Wr as (z & Wr).
  assert (Sl : slog K (HapDemuxSem.quiet_stages K Kq C) kf cap (HapMany.begin K (HapDemuxSem.quiet_stages K Kq C) false B) (h_s K (t_e K t)) (h_l K (t_e K t))) by (eapply t_slog; eassumption).
  destruct (wire_texts K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 Sl Wr S4 S5 S6 _ Nl S7) as (aa' & _ & _ & Each).
  destruct (Each _ _ Es) as (i' & q & o & a' & Ei' & Eq & Eo & _ & [Co (c0 & Ro) Me0 _]). pose proof Me0 as Me. rewrite Ab in Ei'. injection Ei' as Ei'. rewrite (HapForward.fc_method _ _ Co) in Me. cbn [snd] in Me. rewrite Um in Me.
  assert (Ni : i = length (finals (wrote t))) by congruence. assert (Ni' : i' = i) by congruence. rewrite Ni' in Eq, Ei'.
  exists te. split; [reflexivity|]. split; [exact Ft|]. rewrite Tn, <- Ni. split; [exact Ei0|]. exists q, (HapBack.s_p st, HapBack.s_h st), a'. split; [exact Eq|]. split; [exact Es|]. split; [exists w0; auto|]. split; [exact Co|]. split; [exact Me0|]. exists o, c0. split; [exact Eo|exact Ro].
Qed.

(** *** Whose response it is, at both places (IV994)

    For each response of HAProxy with a cause, whole or under way: the
    message of nginx that it is made from, the number [j] of the request that
    nginx made it for, and the number [i] of the client's request that was
    forwarded as [j]. *)
Theorem from_linked h M J k p c : SDom h M -> SJRel h M J -> k <= M -> nth_error (sj_causes J) p = Some c -> ca_made c <= k -> exists te i,
  nth_error (x_e (nx (at_t (h k)))) (ca_src c) = Some te /\ fwd (h k) i (t_no te) /\
  ((exists x, nth_error (lw (at_t (h k))) p = Some (x, Some (ca_src c)) /\ ev_no x = i /\ ev_fin x = t_fin te) \/
   (exists cu, st_c K (h k) = Some cu /\ p = length (lw (at_t (h k))) /\ ca_src c = nR (at_t (h k)) /\ i = no_of K (h k) /\ t_fin te = true)).
Proof.
  intros D A L Ec Lc. assert (Dl : FRun (h k) /\ Env2 (at_t (h k))) by (split; [eapply sdom_run|eapply sdom_env]; eassumption). destruct Dl as (R & E0).
  assert (Rt : TRun (at_t (h k))) by (eapply forgets_run; eapply RplyStream.under; exact R).
  destruct (sr_cause _ _ _ _ _ _ _ _ _ _ _ A p c Ec) as (B1 & _). assert (So : (exists y, sources (h k) = sources (h (ca_made c)) ++ y) /\ taken (h (ca_made c)) <= taken (h k)) by (eapply src_on; [exact D|lia]). destruct So as ((y & Ey) & _).
  assert (Es : nth_error (sources (h k)) p = Some (Some (ca_src c))) by (rewrite Ey, nth_error_app1 by exact (nth_lt _ _ _ B1); exact B1). unfold DeltaFlowJoint.sources in Es.
  destruct (Nat.lt_ge_cases p (length (lw (at_t (h k))))) as [Lp|Lp].
  - rewrite nth_error_app1 in Es by (rewrite length_map; exact Lp). destruct (nth_some _ _ Lp) as ((x, o) & Ex). rewrite (map_nth_error _ _ _ Ex) in Es. cbn [snd] in Es. injection Es as ->.
    destruct (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (DeltaTexts.t_run K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp _ Rt)) as (Od & _). pose proof (t_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp _ Rt) as Nl.
    destruct (HccWhose.whose K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR on V Call Disp PCall KR Expects B K0 IRm BRm BRi CRm Xf CS qs [] (gof K (t_e K (at_t (h k)))) (t_n K (at_t (h k))) p x (ca_src c) Od Nl (en_scene _ _ _ _ _ _ _ (e2_env _ _ _ _ _ _ _ E0)) Ex) as (n & Fw & (te & Em & Nk & _) & (_ & te' & r & Em' & _ & Fi & _)).
    rewrite Em in Em'. injection Em' as <-. exists te, (ev_no x). split; [exact Em|]. split; [rewrite Nk; exact Fw|]. left. exists x. auto.
  - rewrite nth_error_app2, length_map in Es by (rewrite length_map; exact Lp). destruct (st_c K (h k)) as [cu|] eqn:Ecu; [|apply nth_lt in Es; cbn in Es; lia]. match type of Es with nth_error _ ?q = _ => destruct q as [|z] eqn:Ez end; [|apply nth_lt in Es; cbn in Es; lia]. cbn in Es. injection Es as Es.
    assert (I : SInv K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs (h k)) by (eapply sinv; exact R). destruct I as [_ _ Icu _ _ _ _ _ _]. destruct (Icu _ Ecu) as ([Rd Op _ _ _ _] & _). destruct (open_fwd _ _ _ _ Rt E0 Rd Op) as (te & Em & Ft & Fw).
    exists te, (no_of K (h k)). rewrite <- Es. split; [exact Em|]. split; [exact Fw|]. right. exists cu. split; [reflexivity|]. split; [apply Nat.le_antisymm; [apply Nat.sub_0_le; exact Ez|exact Lp]|]. auto.
Qed.
End GEN.
