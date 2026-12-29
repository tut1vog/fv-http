(** * IV-XI, IV935 to IV938 (file DeltaCover): a state at rest as a table

    A state of HAProxy, nginx and the client where both hops are at rest
    ([HccTwoSafe.Settled2]) gives a [DeltaRows.table], and what IV-X shows of
    this state is what [DeltaRows] shows of the table.

    - [asked]: the requests: what the client wrote, what HAProxy wrote for
      it, and that all four records of the two are of these;
    - [up_event], [down_event]: the responses, one text at a time: which
      response it is, whether the connection goes on, and that both records
      of it are of this response;
    - [state_table], [state_seen]: the table, and the equality of the two
      observations.

    From IV-X the facts about the programs are taken (who wrote what, for
    which number, and that the readers agree on the ends); [HSafe], [TSafe]
    and the theorems that conclude them are not used.  No axiom. *)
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
From IVDelta Require Import DeltaExact DeltaHop DeltaHopSafe DeltaTwo DeltaPath DeltaSerial DeltaObs DeltaPict.
From IVDelta Require Import DeltaRows DeltaSem DeltaText DeltaEvs DeltaLife.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Lemma same_keep m r r' : nresp_ok r -> nresp_ok r' -> bytes_eqb m s_CONNECT = false -> ngx_text m r = ngx_text m r' -> nr_keep r = nr_keep r'.
Proof.
  intros O O' Nc E. pose proof (ngx_item m r O Nc) as A. pose proof (ngx_item m r' O' Nc) as B. rewrite <- E in B. destruct (rsp_same _ _ _ _ _ _ A B eq_refl) as (_ & _ & F & _). cbn [ngx_rsp rsp_fields] in F. rewrite <- (ngx_persistent r O), <- (ngx_persistent r' O'), F. reflexivity.
Qed.
Lemma place_length (z : bytes) s : fst s < snd s <= length z -> length (at_place z s) = snd s - fst s.
Proof. intros L. unfold at_place. rewrite length_firstn, length_skipn. lia. Qed.
Lemma dom_open cx q : Dom cx q -> ser_ok q = true -> persistent 1 (req_fields q) = true.
Proof.
  intros [N _] Ok. assert (E : field_values s_connection (req_fields q) = []).
  { apply none_in. intros f I Q. rewrite forallb_forall in N. pose proof (N f I) as D. unfold dom_name in D. apply andb_true_iff in D as (_ & D). apply negb_true_iff in D. assert (X : SNField.memb (lower (fst f)) own_names = true) by (apply SNField.memb_in; rewrite Q; left; reflexivity). congruence. }
  unfold persistent, conn_options. rewrite E. reflexivity.
Qed.
Lemma ser_minor q : ser_ok q = true -> snd (req_version q) = 1.
Proof. unfold ser_ok. rewrite !andb_true_iff. intros H. apply Nat.eqb_eq. tauto. Qed.
Lemma dom_reads cx q : Dom cx q -> ser_ok q = true -> ReqOctets strict (ser q) q false /\ HFPersist.ReqPersists false q.
Proof.
  intros D Ok. pose proof (dom_open cx q D Ok) as P. split.
  - apply HapForward.octets_all. intros z. pose proof (ser_roundtrip q z Ok) as R. rewrite P in R. exact R.
  - apply HFPersist.persists_iff. rewrite (ser_minor q Ok). auto.
Qed.
(** At HTTP/1.1 a request that persists does so for a proxy too. *)
Lemma persists_any px q : ser_ok q = true -> HFPersist.ReqPersists false q -> HFPersist.ReqPersists px q.
Proof. intros Ok P. apply HFPersist.persists_iff in P as (P & _). apply HFPersist.persists_iff. rewrite (ser_minor q Ok) in *. auto. Qed.
Definition rq0 : request := mkRequest [] [] (1, 1) [] [] [].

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
Variables (qs : list request) (us : list bytes) (cx : HFTargetUri.inbound).
Local Abbreviation Run := (egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0).
Hypothesis HS : HeadStop.HeadStops K C Kq.                                      (* IV-O411 *)
Variable rp : RProfile.
Local Abbreviation TRun := (trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).

Local Abbreviation Env2 := (Env2 K cap B qs us cx).
Local Abbreviation Settled := (HccXSafe.Settled K).

(** What is asked of a state: all that HAProxy forwarded is over, on both
    connections, and it has read no other request to its end.  The client
    may have begun another; when it has not, this is [Settled2]. *)
Definition Rested (t : two_st K) : Prop :=
  Settled (t_e K t) /\ done_count K (s_f K (h_s K (t_e K t))) = length (hlog K (t_e K t)) /\
  forall k, k < length (hlog K (t_e K t)) -> exists x, In x (c_evs (t_k K t)) /\ ev_fin x = true /\ ev_no x = k.

Section STATE.
Variable t : two_st K.
Hypotheses (Rn : TRun t) (En : Env2 t).
Local Abbreviation e := (t_e K t).
Local Abbreviation n := (t_n K t).
Local Abbreviation f := (s_f K (h_s K e)).
Local Abbreviation p := (p_of K (h_s K e)).
Local Abbreviation log := (hlog K e).
Local Abbreviation N := (length log).
Local Abbreviation lw := (l_W (h_l K e)).
Local Abbreviation R2 := (l_R (h_l K e)).
Local Abbreviation X := (x_e (h_n K e)).
Local Abbreviation E := (NgxInterim.put 0 X).
Local Abbreviation lives := (j_lives (nj K e)).
Local Abbreviation Dn := (done_count K f).
Local Abbreviation RE := (c_evs (t_k K t)).
Local Abbreviation qts := (map ser qs).
Local Abbreviation ats := (map HC.text log).
Variables v1 v2 : views.
Hypotheses (Vw1 : Views1 K cx qs us t v1) (Vw2 : HccXSeen.Views K cx K0 e v2) (St : Rested t).

(** ** At rest *)
Lemma c_parts : exists aa, Parts K Kq C kf cap B qs e aa n. Proof. eapply t_parts; eassumption. Qed.
Lemma c_run : Run e. Proof. eapply t_run; eassumption. Qed.
Lemma c_env : Env K cap B qs us cx e. Proof. exact (e2_env _ _ _ _ _ _ _ En). Qed.
Lemma c_num : nlog K (HapDemuxSem.quiet_stages K Kq C) kf cap (HapMany.begin K (HapDemuxSem.quiet_stages K Kq C) false B) (h_s K e) (h_l K e) n. Proof. eapply t_num; eassumption. Qed.
Lemma c_front : Front (c_places K qs us t) (fun k => snd (place (qts ++ us) k) <=? length (h_c K e)) (HapTaken.taken K f) (HapTaken.taking K f) (evs lw) RE v1. Proof. eapply state_front; eassumption. Qed.
Lemma c_done : Dn = N. Proof. exact (proj1 (proj2 St)). Qed.
Lemma c_lives : length lives = N. Proof. exact (proj1 (proj1 St)). Qed.
Lemma c_rest : NgxPartial.ngx_ip (nj K e) = None /\ R2 = E /\ (forall k x, nth_error log k = Some x -> hx_eom (snd x) = true /\ snd (place ats k) <= length (j_got (nj K e))) /\ length (sent_of K (h_s K e)) = length (concat ats).
Proof. destruct c_parts as (aa & Pa). eapply state_settled; try eassumption; [exact c_run|exact c_env|exact (proj1 St)]. Qed.
Lemma c_taken k : k < N -> nth_error (HapTaken.taken K f) k = Some (place qts k) /\ snd (place qts k) <= length (h_c K e).
Proof.
  intros L. assert (Ln : length (HapTaken.taken K f) = Dn) by (eapply taken_len; eassumption). rewrite c_done in Ln. destruct (nth_some (HapTaken.taken K f) k ltac:(lia)) as (s & Q). assert (P : k < Dn /\ s = place qts k) by (eapply taken_nth; eassumption). destruct P as (Lk & ->). split; [exact Q|].
  assert (A : HapTaken.taken K f = map (place qts) (seq 0 Dn) /\ forall k, k < Dn -> snd (place qts k) <= length (h_c K e)) by (eapply taken_is; eassumption). exact (proj2 A k Lk).
Qed.
Lemma c_att k : k < N -> nth_error (n_att n) k = Some k.
Proof.
  intros L. destruct (forwarded _ _ _ _ _ _ _ _ c_num) as (La & So & _). destruct c_rest as (_ & _ & Wh & _).
  assert (Al : n_att n = seq 0 N).
  { change (length (n_att n) = N) in La. rewrite <- La. apply sorted_all; [exact So|]. apply Forall_forall. intros i I. rewrite La, <- c_done. apply In_nth_error in I as (j & Ej).
    assert (Sf : Sent_for K qs t j i) by (eapply HccTwoSafe.sent_for; eassumption). destruct Sf as [_ (x & _ & Ex & _) W _]. pose proof (W x Ex (proj1 (Wh j x Ex))); lia. }
  rewrite Al, (nth_error_nth' (seq 0 N) 0) by (rewrite length_seq; exact L). rewrite List.seq_nth by exact L. reflexivity.
Qed.
Lemma c_nos x : In x (evs lw) -> ev_no x < N.
Proof.
  intros I. apply In_nth_error in I as (k & Ex). apply evs_nth in Ex as ([m|] & Ey); [|destruct (e2_src _ _ _ _ _ _ _ En x (nth_error_In _ _ Ey))].
  assert (Dl : Delivered K qs t x m) by (eapply delivered; eassumption). destruct Dl as [(r & g & q & w0 & lin & Er & _ & At & _) _]. destruct c_parts as (aa & Pa).
  assert (L : ev_no r < N) by (eapply low_read; [exact Pa|exact (nth_error_In _ _ Er)]). rewrite (c_att _ L) in At. injection At as <-. exact L.
Qed.
Lemma c_reads : RE = evs lw.
Proof.
  pose proof c_front as Fr. pose proof (ft_rd _ _ _ _ _ _ _ Fr) as Rd. assert (Le : length RE <= length (evs lw)) by (rewrite Rd, length_firstn; lia).
  assert (A : length RE = length (evs lw)); [|rewrite Rd, A; apply firstn_all].
  destruct (Nat.eq_dec (length RE) (length (evs lw))) as [Q|Q]; [exact Q|]. exfalso. destruct (nth_some (evs lw) (length RE) ltac:(lia)) as (x & X). pose proof (ft_cnt _ _ _ _ _ _ _ Fr _ _ X) as Cx. rewrite <- Rd in Cx.
  destruct (proj2 (proj2 St) _ (c_nos x (nth_error_In _ _ X))) as (y & Y & Fy & Ky). apply In_nth_error in Y as (m & Y). pose proof (ft_cnt _ _ _ _ _ _ _ Fr _ _ (HccTwoLook.read_at _ _ _ _ _ _ _ Fr _ _ Y)) as Cy. pose proof (nth_lt _ _ _ Y) as Ny.
  pose proof (firstn_skipn (S m) RE) as Sp. apply (f_equal (fun l => length (finals l))) in Sp. rewrite finals_app, length_app, (firstn_at _ _ _ Y), finals_app, length_app in Sp. unfold finals at 2 in Sp. cbn [filter] in Sp. rewrite Fy in Sp. cbn [length] in Sp.
  replace (firstn m (evs lw)) with (firstn m RE) in Cy by (rewrite Rd at 1; rewrite firstn_firstn; f_equal; lia). lia.
Qed.

(** ** The requests *)
Record Asked (k : nat) (x : HapEmit.phi * htx) (a : request) : Prop := mkAsked {
  as_q : exists q, nth_error qs k = Some q /\ Sends cx q a /\ req_method a = req_method q /\ v_wr v1 k = qv_of cx (place qts k) q /\ v_rd v1 k = qv_of cx (place qts k) q;
  as_text : exists cl, ReqOctets strict (HC.text x) a cl /\ (S k < N -> cl = false /\ HFPersist.ReqPersists false a);
  as_meth : meth_of (snd x) = req_method a /\ bytes_eqb (req_method a) s_CONNECT = false;
  as_wr : v_wr v2 k = qv_of cx (place ats k) a; as_rd : v_rd v2 k = qv_of cx (place ats k) a }.
Lemma asked k x : nth_error log k = Some x -> exists a, Asked k x a.
Proof.
  intros Ex. pose proof (nth_lt _ _ _ Ex) as Lk. destruct c_rest as (_ & _ & Wh & _). destruct (Wh k x Ex) as (Em & _). destruct c_parts as (aa & Pa).
  destruct (en_scene _ _ _ _ _ _ _ c_env) as [S1 S2 S3 S4 S5 S6 S7 S8 S9]. destruct (t_wr K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs us cx rp t Rn En) as (z & Wr).
  assert (Sl : slog K (HapDemuxSem.quiet_stages K Kq C) kf cap (HapMany.begin K (HapDemuxSem.quiet_stages K Kq C) false B) (h_s K e) (h_l K e)) by (eapply t_slog; eassumption).
  destruct (made_whole K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 Sl Wr S4 S5 S6 n k x c_num Ex Em) as (i & q & a & c2 & Ei & Eq & Ok & U & Oa & Mo & Me). rewrite (c_att k Lk) in Ei. injection Ei as <-.
  assert (Ld : k < Dn) by (rewrite c_done; exact Lk).
  destruct (done_there K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs us cx rp t Rn En k Ld) as (q1 & w0 & lin & cc & Eq1 & Ew & _ & _ & Rc & _ & Iq & Hd & Nm). rewrite Eq in Eq1. injection Eq1 as <-.
  pose proof (proj1 (Forall_forall _ _) (en_dom _ _ _ _ _ _ _ c_env) q Iq) as D. destruct (c_taken k Lk) as (Es & Le). pose proof (ser_trailers a Oa) as Ta. destruct Mo as [Co Mu Mus Mte Mop] eqn:EMo. clear EMo.
  assert (Pf : place (qts ++ us) k = place qts k) by (apply HapReads.place_front; rewrite length_map; exact (nth_lt _ _ _ Eq)).
  exists a. split.
  - exists q. split; [exact Eq|]. split; [split; [exact D|split; [exact Ok|split; [exact Oa|split; assumption]]]|]. split; [exact (HapForward.fc_method _ _ Co)|]. split.
    + pose proof (v1_wr _ _ _ _ _ _ Vw1 k) as A. rewrite Eq in A. unfold HccTwoSeen.c_sent in A. rewrite Pf in A. rewrite (proj2 (Nat.leb_le _ _) Le) in A. exact A.
    + rewrite (v1_rd _ _ _ _ _ _ Vw1 k w0 cc _ Ew Rc Es). unfold qv_of. pose proof (HccView.held_same cx q _ D Ok Hd Nm) as F. rewrite (tview_same cx q (HapReads.held cc) (HapReads.hd_method _ _ Hd) (HapReads.hd_target _ _ Hd)) by (rewrite F; reflexivity).
      rewrite F, (HapReads.hd_method _ _ Hd), (HapReads.hd_body _ _ Hd), (HapReads.hd_trailers _ _ Hd), (ser_trailers q Ok). reflexivity.
  - destruct (Nat.eq_dec (S k) N) as [La|La].
    + exists c2. split; [exact U|]. intros Q. lia.
    + destruct (open_before K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 Sl Wr S4 S5 S6 n k x c_num S7 Ex Em ltac:(unfold hlog in *; lia)) as (a' & U' & Ps & _).
      pose proof (octets_same _ _ _ _ _ U U' Ta) as Q. subst a'. exists false. auto.
  - split; [exact Me|]. destruct (pa_msg _ _ _ _ _ _ _ _ _ _ Pa k x Ex) as (a1 & _ & Me1 & Nc). rewrite Me in Me1. rewrite Me1. exact Nc.
  - pose proof (vw_wr _ _ _ _ _ Vw2 k x Ex) as W. rewrite Em in W. destruct W as (a' & c' & U' & ->). rewrite (octets_same _ _ _ _ _ U U' Ta). reflexivity.
  - destruct (nth_some lives k ltac:(rewrite c_lives; exact Lk)) as (l & El). destruct (vw_rd _ _ _ _ _ Vw2 k l El) as (d & Hd' & ->).
    assert (A : exists x a c d q, nth_error log k = Some x /\ hx_eom (snd x) = true /\ In q qs /\ FwdMore q a /\ ser_ok q = true /\ ReqOctets strict (HC.text x) a c /\ NgxJoint.Held (l_end l) d /\
      forall a' c' d', ReqOctets strict (HC.text x) a' c' -> NgxJoint.Held (l_end l) d' -> (req_method d' = req_method a' /\ req_target d' = req_target a' /\ req_fields d' = req_fields a' /\ req_body d' = req_body a' /\ req_trailers d' = req_trailers a') /\ req_method a' = req_method a /\ req_target a' = req_target a /\ req_fields a' = req_fields a)
      by (eapply life_view; try eassumption; [exact c_run|exact c_env]).
    destruct A as (x1 & a1 & c1 & d1 & q1 & Ex1 & _ & _ & _ & _ & _ & _ & Un). rewrite Ex in Ex1. injection Ex1 as <-. destruct (Un a c2 d U Hd') as ((D1 & D2 & D3 & D4 & D5) & _).
    assert (A : exists x, nth_error log k = Some x /\ hx_eom (snd x) = true /\ life_at K0 l = place ats k /\ snd (place ats k) <= length (j_got (nj K e))) by (eapply life_read; try eassumption; [exact c_run|exact c_env]).
    destruct A as (x2 & _ & _ & Pl & _). rewrite Pl. unfold qv_of, fview_of. rewrite D1, D2, D3, D4, D5. reflexivity.
Qed.
Section Choice.
Variable aF : nat -> request.
Hypothesis HA : forall k x, nth_error log k = Some x -> Asked k x (aF k).
Lemma ask_at k : k < N -> exists x, nth_error log k = Some x /\ Asked k x (aF k).
Proof. intros L. destruct (nth_some log k L) as (x & Ex). eauto. Qed.
Local Abbreviation me k := (req_method (aF k)).

(** ** The responses of nginx *)
Record Up (m : nat) (y : ev) (z : item * bool) : Prop := mkUp {
  up_seen : seen_as (ev_fin y) (snd z) (me (ev_no y)) (fst z);
  up_last : snd z = false -> S m = length E;
  up_len : length (snd (fst z)) = snd (ev_at y) - fst (ev_at y);
  up_at : at_place (p_in p) (ev_at y) = snd (fst z);
  up_fin : if ev_fin y then exists r, nresp_ok r /\ snd (fst z) = ngx_text (me (ev_no y)) r /\ fst (fst z) = ngx_rsp (me (ev_no y)) r else snd (fst z) = s100 /\ fst (fst z) = go_rsp;
  up_ans : v_ans v2 m = vrD (Some (me (ev_no y))) (fst (fst z)); up_got : v_got v2 m = vrD (Some (me (ev_no y))) (fst (fst z)) }.
Lemma c_low y : In y E -> ev_no y < N.
Proof. intros I. destruct c_parts as (aa & Pa). destruct c_rest as (_ & Q & _). rewrite <- Q in I. eapply low_read; eassumption. Qed.
Lemma c_match m te : nth_error X m = Some te -> exists y, nth_error E m = Some y /\ nth_error R2 m = Some y /\ ev_no y = t_no te /\ ev_fin y = t_fin te /\ at_place (p_in p) (ev_at y) = t_txt te /\ snd (ev_at y) - fst (ev_at y) = length (t_txt te).
Proof.
  intros Em. pose proof (put_nth _ 0 _ _ Em) as Ee. eexists. split; [exact Ee|]. destruct c_parts as (aa & Pa). destruct c_rest as (_ & Q & _). rewrite Q. split; [exact Ee|]. cbn [ev_no ev_fin ev_at fst snd]. do 2 (split; [reflexivity|]). split; [|lia].
  assert (M : R2 = firstn (length R2) E /\ forall m r, nth_error R2 m = Some r -> exists te, nth_error X m = Some te /\ ev_no r = t_no te /\ ev_fin r = t_fin te /\ at_place (p_in (p_of K (h_s K e))) (ev_at r) = t_txt te) by (eapply matches; try eassumption; [exact c_run|exact c_env]).
  destruct (proj2 M m _ ltac:(rewrite Q; exact Ee)) as (te' & Em' & _ & _ & Tx). cbn [ev_at] in Tx. rewrite Em in Em'. injection Em' as <-. exact Tx.
Qed.
Lemma up_event m y : nth_error E m = Some y -> exists z, Up m y z.
Proof.
  intros Ey. destruct (put_back _ _ _ _ Ey) as (te & Em & _). destruct (c_match m te Em) as (y' & Ey' & Er & Nn & Fe & Tx & Ln). rewrite Ey in Ey'. injection Ey' as <-. pose proof (c_low y (nth_error_In _ _ Ey)) as Lk.
  destruct (ask_at _ Lk) as (x & Ex & A). destruct (as_meth _ _ _ A) as (Me & Nc). destruct c_parts as (aa & Pa).
  assert (Rg : elog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects (x_i (h_n K e)) X) by (eapply ngx_run; exact c_run).
  assert (Mt : exists x a, nth_error log (t_no te) = Some x /\ nth_error aa (t_no te) = Some a /\ meth_of (snd x) = req_method a /\ bytes_eqb (req_method a) s_CONNECT = false /\ (exists m0, of_object (nj K e) (t_no te) m0) /\ forall m0, of_object (nj K e) (t_no te) m0 -> m0 = req_method a)
    by (eapply ev_message; try eassumption; [exact c_run|exact c_env]).
  destruct Mt as (x1 & a1 & Ex1 & _ & Me1 & _ & _ & Un). rewrite <- Nn, Ex in Ex1. injection Ex1 as <-. rewrite <- Me1, Me in Un.
  destruct (vw_ans _ _ _ _ _ Vw2 m te Em) as (m0 & Ob & An). rewrite (Un _ Ob) in An. destruct (vw_got _ _ _ _ _ Vw2 m y Er) as (g & Eg & Go). rewrite Ex in Eg. injection Eg as <-. cbv zeta in Go. rewrite Me, Tx, Fe in Go. destruct (t_fin te) eqn:Ft.
  - destruct An as (r & Ok & Et & An), Go as (r1 & Rd & Go). exists ((ngx_rsp (me (ev_no y)) r, t_txt te), nr_keep r).
    rewrite Et in Rd. destruct (reads1_same _ _ _ _ _ _ _ _ _ Rd (ngx_reads true _ r [] Ok Nc) eq_refl) as (_ & _ & ->).
    split; cbn [fst snd]; rewrite ?Fe; auto.
    + split; [cbn [fst snd]; rewrite Et; exact (ngx_item _ r Ok Nc)|]. split; [reflexivity|]. exact (proj1 (no_code _ Ok)).
    + intros Kp. rewrite put_len. destruct (ngx_last _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ Rg) with (m := m) (x := te) as (l & d & r2 & El & Hd & Ok2 & Et2 & La); [|exact Em|exact Ft|].
      { intros te' I'. change (t_no te' < length lives). rewrite c_lives. apply In_nth_error in I' as (m' & Em'). destruct (c_match m' te' Em') as (y' & Ey' & _ & <- & _). exact (c_low y' (nth_error_In _ _ Ey')). }
      apply La. assert (Dm : req_method d = me (ev_no y)).
      { change (nth_error lives (t_no te) = Some l) in El. assert (Lv : exists x a c d q, nth_error log (t_no te) = Some x /\ hx_eom (snd x) = true /\ In q qs /\ FwdMore q a /\ ser_ok q = true /\ ReqOctets strict (HC.text x) a c /\ NgxJoint.Held (l_end l) d /\
          forall a' c' d', ReqOctets strict (HC.text x) a' c' -> NgxJoint.Held (l_end l) d' -> (req_method d' = req_method a' /\ req_target d' = req_target a' /\ req_fields d' = req_fields a' /\ req_body d' = req_body a' /\ req_trailers d' = req_trailers a') /\ req_method a' = req_method a /\ req_target a' = req_target a /\ req_fields a' = req_fields a)
          by (eapply life_view; try eassumption; [exact c_run|exact c_env]).
        destruct Lv as (x2 & a2 & c2 & d2 & q2 & Ex2 & _ & _ & _ & _ & _ & _ & Uv). rewrite <- Nn, Ex in Ex2. injection Ex2 as <-. destruct (as_text _ _ _ A) as (cl & U & _). exact (proj1 (proj1 (Uv _ _ _ U Hd))). }
      rewrite Dm in Et2. rewrite <- Kp. symmetry. apply (same_keep _ _ _ Ok Ok2 Nc). congruence.
    + exists r. auto.
    + rewrite An. symmetry. exact (ngx_seen _ r Ok).
    + rewrite Go. cbn [value_of rp_code rp_fields rp_body rp_close]. rewrite plain_kept. symmetry. exact (ngx_seen _ r Ok).
  - destruct An as (Et & An), Go as (why & _ & Go). exists ((go_rsp, t_txt te), true). split; cbn [fst snd]; rewrite ?Fe; auto; try (intros Q; discriminate Q).
    + split; [cbn [fst snd]; rewrite Et; apply s100_item|]. repeat split; reflexivity.
    + rewrite An. symmetry. apply s100_seen.
    + rewrite Go. symmetry. apply s100_seen.
Qed.

(** ** The responses of HAProxy *)
Record Down (k : nat) (y : wev) (z : item * bool) : Prop := mkDown {
  dn_from : exists m, snd y = Some m /\ m < length E /\ exists w q, nth_error E m = Some w /\ ev_no w = ev_no (fst y) /\ ev_fin w = ev_fin (fst y) /\ nth_error qs (ev_no (fst y)) = Some q /\ req_method q = me (ev_no (fst y)) /\
    if ev_fin (fst y) then exists r ka why, nresp_ok r /\ at_place (p_in p) (ev_at w) = ngx_text (req_method q) r /\ fst (fst z) = hap_rsp ka (req_method q) why r else fst (fst z) = go_rsp;
  dn_seen : seen_as (ev_fin (fst y)) (snd z) (me (ev_no (fst y))) (fst z);
  dn_last : snd z = false -> S k = length lw;
  dn_len : length (snd (fst z)) = snd (ev_at (fst y)) - fst (ev_at (fst y));
  dn_ans : v_ans v1 k = vrD (Some (me (ev_no (fst y)))) (fst (fst z)); dn_got : v_got v1 k = vrD (Some (me (ev_no (fst y)))) (fst (fst z));
  dn_at : at_place (p_out p) (ev_at (fst y)) = snd (fst z) }.
Lemma down_event k y : nth_error lw k = Some y -> exists z, Down k y z.
Proof.
  intros Ey. destruct y as [x [m|]]; [|destruct (e2_src _ _ _ _ _ _ _ En x (nth_error_In _ _ Ey))].
  assert (Dl : Delivered K qs t x m) by (eapply delivered; eassumption). destruct Dl as [(r & g & q & w0 & lin & Er & Fr & At & Eg & Eq & Mg & Nc & _ & _ & _ & Tx) _].
  destruct c_rest as (_ & Q & _). pose proof Er as Ew. rewrite Q in Ew. pose proof (c_low r (nth_error_In _ _ Ew)) as Lk. rewrite (c_att _ Lk) in At. injection At as At.
  destruct (ask_at _ Lk) as (x1 & Ex1 & A). rewrite Eg in Ex1. injection Ex1 as <-. destruct (as_meth _ _ _ A) as (Me & _). rewrite At in Me, A. rewrite Mg in Me.
  assert (Sd : exists q r, nth_error qs (ev_no x) = Some q /\ Says (p_out p) x q r /\ ev_fin x = (200 <=? rsp_status r) /\ rsp_trailers r = [] /\ forall v, Views1 K cx qs us t v -> v_ans v k = client_view (req_method q) (ev_fin x) r) by (eapply said; eassumption).
  destruct Sd as (q1 & r1 & Eq1 & (c1 & Sa) & Fi & Tr & Va). rewrite Eq in Eq1. injection Eq1 as <-. specialize (Va v1 Vw1).
  assert (Go : v_got v1 k = v_ans v1 k).
  { assert (Ek : nth_error RE k = Some x) by (rewrite c_reads; apply evs_nth; eauto). assert (Cr : exists r, nth_error (c_log (t_k K t)) k = Some r /\ cr_ev r = x) by (eapply c_ev_at; eassumption). destruct Cr as (cr & Ec & _).
    assert (Ca : exists x m q, nth_error lw k = Some (x, Some m) /\ cr_ev cr = x /\ nth_error qs (ev_no x) = Some q /\ forall v, Views1 K cx qs us t v -> v_ans v k = v_got v k /\ v_got v k = client_view (req_method q) (ev_fin x) (cr_rsp cr)) by (eapply client_at; eassumption).
    destruct Ca as (? & ? & ? & _ & _ & _ & U). symmetry. exact (proj1 (U v1 Vw1)). }
  assert (Pl : HapRelay.Run 0 (map ev_at (evs lw)) (length (p_out p)) /\ Counted (evs lw)) by (eapply w_places; eassumption). destruct Pl as (Rw & _).
  assert (Ln : length (at_place (p_out p) (ev_at x)) = snd (ev_at x) - fst (ev_at x)).
  { apply place_length. pose proof (run_le _ _ _ Rw (ev_at x) (in_map ev_at _ _ (in_map fst _ _ (nth_error_In _ _ Ey)))). lia. }
  (* any strict reading of the text gives the view *)
  assert (Vs : forall r2 c2, RspOctets rstrict (req_method q) (at_place (p_out p) (ev_at x)) r2 c2 -> v_ans v1 k = vrD (Some (me (ev_no x))) r2).
  { intros r2 c2 O2. rewrite Va, <- Me. destruct (O2 false) as (_ & O2'). destruct (resp_agree _ _ _ _ _ _ _ _ _ _ (Sa []) (O2' [])) as (_ & V' & S' & F' & B' & T'). unfold vrD. rewrite S', <- Fi. symmetry. apply client_same; [|exact Tr]. repeat split; assumption. }
  assert (Lm : m < length E) by exact (nth_lt _ _ _ Ew). rewrite Me in *. destruct (ev_fin x) eqn:Fx.
  - destruct Tx as (r0 & ka0 & Ok & Tp & To0 & _ & _ & U1 & U2).
    assert (Ka : exists ka, at_place (p_out p) (ev_at x) = hap_text ka (nr_why r0) (value_of (me (ev_no x)) r0) /\ (ka = false -> S k = length lw)).
    { destruct (shut_last _ _ _ _ _ _ _ _ c_num k x m Ey Fx) as [(r2 & why & Rd2 & Rs2 & To2)|(_ & La)]; [|exists ka0; split; [exact To0|intros _; exact La]]. rewrite (U1 _ Rd2), (U2 _ Rs2) in To2. exists true. split; [exact To2|discriminate]. }
    destruct Ka as (ka & To & La). exists ((hap_rsp ka (me (ev_no x)) (nr_why r0) r0, at_place (p_out p) (ev_at x)), ka).
    assert (It : RspOctets rstrict (me (ev_no x)) (at_place (p_out p) (ev_at x)) (hap_rsp ka (me (ev_no x)) (nr_why r0) r0) (go_on ka)) by (rewrite To; exact (hap_item ka _ _ r0 Ok (no_why _ Ok) Nc)).
    split; cbn [fst snd]; rewrite ?Fx; auto.
    + exists m. split; [reflexivity|]. split; [exact Lm|]. exists r, q. do 3 (split; [assumption|]). split; [exact Eq|]. split; [exact Me|]. rewrite Me. exists r0, ka, (nr_why r0). auto.
    + split; [exact It|]. split; [reflexivity|]. exact (proj1 (no_code _ Ok)).
    + exact (Vs _ _ It).
    + rewrite Go. exact (Vs _ _ It).
  - destruct Tx as (_ & To). exists ((go_rsp, at_place (p_out p) (ev_at x)), true).
    assert (It : RspOctets rstrict (me (ev_no x)) (at_place (p_out p) (ev_at x)) go_rsp CKeep) by (rewrite To; apply s100_item).
    split; cbn [fst snd]; rewrite ?Fx; auto; try (intros X0; discriminate X0).
    + exists m. split; [reflexivity|]. split; [exact Lm|]. exists r, q. do 3 (split; [assumption|]). split; [exact Eq|]. split; [exact Me|reflexivity].
    + split; [exact It|]. repeat split; reflexivity.
    + exact (Vs _ _ It).
    + rewrite Go. exact (Vs _ _ It).
Qed.
(** ** The table *)
Local Abbreviation qF := (fun k => nth k qs rq0).
Local Abbreviation uF := (fun k => ser (nth k qs rq0)).
Local Abbreviation vF := (fun k => nth k ats []).
Definition from_ (k : nat) : nat := match nth_error lw k with Some (_, Some m) => m | _ => 0 end.
Variables (iu id : nat -> item * bool).
Hypotheses (HU : forall m y, nth_error E m = Some y -> Up m y (iu m)) (HD : forall k y, nth_error lw k = Some y -> Down k y (id k)).
Local Abbreviation LW := (evs lw).
Lemma q_at k : k < N -> nth_error qs k = Some (qF k) /\ Sends cx (qF k) (aF k) /\ me k = req_method (qF k) /\ v_wr v1 k = qv_of cx (place qts k) (qF k) /\ v_rd v1 k = qv_of cx (place qts k) (qF k).
Proof. intros L. destruct (ask_at k L) as (x & _ & A). destruct (as_q _ _ _ A) as (q & Eq & Q). cbn beta. rewrite (nth_error_nth _ _ rq0 Eq). auto. Qed.
Lemma v_at k x : nth_error log k = Some x -> vF k = HC.text x.
Proof. intros Ex. cbn beta. apply nth_error_nth. exact (map_nth_error _ _ _ Ex). Qed.
Lemma in_fin k : k < N -> exists x, In x E /\ ev_fin x = true /\ ev_no x = k.
Proof. intros L. destruct c_rest as (_ & <- & _). exact (proj2 (proj1 St) k L). Qed.
Lemma out_fin k : k < N -> exists x, In x LW /\ ev_fin x = true /\ ev_no x = k.
Proof. intros L. rewrite <- c_reads. exact (proj2 (proj2 St) k L). Qed.
Lemma from_at k x : nth_error LW k = Some x -> exists y, nth_error lw k = Some y /\ fst y = x /\ Down k y (id k).
Proof. intros Ex. apply evs_nth in Ex as (s & Ey). exists (x, s). split; [exact Ey|]. split; [reflexivity|exact (HD k _ Ey)]. Qed.
Lemma from_is k y m : nth_error lw k = Some y -> snd y = Some m -> from_ k = m.
Proof. intros Ey Es. unfold from_. rewrite Ey. destruct y as [x s]. cbn in Es. subst s. reflexivity. Qed.
Lemma c_counts : Counted E /\ (exists z, HapRelay.Run 0 (map ev_at E) z).
Proof.
  destruct c_parts as (aa & Pa). split.
  - apply put_counted. eapply ev_counts; first [exact c_run|eassumption].
  - eapply ev_run; first [exact c_run|exact c_env|eassumption].
Qed.
Theorem state_table px pu : table px pu (Sends cx) Gives N (length E) (length LW) qF aF uF vF (e_no E) (e_no LW) (e_fin E) (e_fin LW) (fun m => snd (iu m)) (fun k => snd (id k)) (e_at E) (e_at LW) (fun m => fst (iu m)) (fun k => fst (id k)) from_.
Proof.
  destruct c_counts as (Ce & (z & Re)). assert (Pl : HapRelay.Run 0 (map ev_at LW) (length (p_out p)) /\ Counted LW) by (eapply w_places; eassumption). destruct Pl as (Rw & Cw).
  assert (Up' : evs_ok N (length E) (e_no E) (e_fin E) (fun m => snd (iu m)) (e_at E) (fun m => fst (iu m)) (fun k => me k)).
  { refine (evs_table E N z _ _ (fun k => me k) Re Ce c_low in_fin _). intros m y Ey. destruct (HU m y Ey) as [A1 A2 A3 _ _ _ _]. auto. }
  assert (Low : forall x, In x LW -> ev_no x < N).
  { intros x I. apply In_nth_error in I as (k & Ex). destruct (from_at k x Ex) as (y & _ & <- & [(m & _ & _ & w & q & Ew & <- & _) _ _ _ _ _ _]). exact (c_low w (nth_error_In _ _ Ew)). }
  split.
  - split. intros k L. destruct (q_at k L) as (_ & (D & Ok & _) & _). split; [exact (ser_trailers _ Ok)|]. exists false. destruct (dom_reads cx _ D Ok) as (U & Ps). split; [exact U|]. intros _. split; [reflexivity|exact (persists_any px _ Ok Ps)].
  - split. intros k L. destruct (q_at k L) as (_ & (_ & _ & Oa & _) & _). split; [exact (ser_trailers _ Oa)|]. destruct (ask_at k L) as (x & Ex & A). rewrite (v_at k x Ex). destruct (as_text _ _ _ A) as (cl & U & Ps). exists cl. split; [exact U|]. intros La. destruct (Ps La) as (-> & Pa'). split; [reflexivity|exact (persists_any pu _ Oa Pa')].
  - intros k L. exact (proj1 (proj2 (q_at k L))).
  - exact Up'.
  - refine (evs_table LW N _ _ _ (fun k => req_method (qF k)) Rw Cw Low out_fin _). intros k x Ex. pose proof (Low x (nth_error_In _ _ Ex)) as Lx. destruct (from_at k x Ex) as (y & Ey & <- & [_ A2 A3 A4 _ _ _]). rewrite <- (proj1 (proj2 (proj2 (q_at _ Lx)))). unfold evs. rewrite length_map. auto.
  - intros k L. destruct (nth_some LW k L) as (x & Ex). destruct (from_at k x Ex) as (y & Ey & Ux & [(m & Es & Lm & w & q & Ew & En' & Fw & _ & Mq & Te) _ _ _ _ _ _]). rewrite Ux in *. rewrite (from_is k y m Ey Es). split; [exact Lm|].
    destruct (e_is _ _ _ Ew) as (-> & _). destruct (e_is _ _ _ Ex) as (-> & _). split; [exact En'|]. destruct (HU m w Ew) as [_ _ _ At Fi _ _]. rewrite Fw in Fi. rewrite En' in Fi. destruct (ev_fin x).
    + destruct Fi as (r1 & Ok1 & T1 & ->), Te as (r & ka & why & Ok & T & ->). rewrite At, T1, Mq in T. rewrite Mq.
      assert (Nc : bytes_eqb (me (ev_no x)) s_CONNECT = false) by (destruct (ask_at _ (Low x (nth_error_In _ _ Ex))) as (x0 & _ & A); exact (proj2 (as_meth _ _ _ A))).
      pose proof (ngx_item _ _ Ok1 Nc) as I1. pose proof (ngx_item _ _ Ok Nc) as I2. rewrite <- T in I2. destruct (rsp_same _ _ _ _ _ _ I1 I2 eq_refl) as (_ & S1 & F1 & B1 & _). destruct (gives_same (aF (ev_no x)) (me (ev_no x)) ka why r Ok) as [G1 G2 G3 G4].
      split; [congruence|congruence|exact G3|]. intros n0 Nn. rewrite (G4 n0 Nn), F1. reflexivity.
    + destruct Fi as (_ & ->). rewrite Te. apply gives_100.
  - intros j k (L1 & L2). destruct (nth_some LW j ltac:(lia)) as (x & Ex), (nth_some LW k L2) as (x' & Ex'). destruct (from_at j x Ex) as ([y s] & Ey & _ & [(m & Es & _) _ _ _ _ _ _]). destruct (from_at k x' Ex') as ([y' s'] & Ey' & _ & [(m' & Es' & _) _ _ _ _ _ _]).
    rewrite (from_is j _ m Ey Es), (from_is k _ m' Ey' Es'). cbn in Es, Es'. subst s s'. exact (HapNums.apart _ _ _ _ _ _ _ _ _ _ _ _ _ _ c_num Ey Ey' L1).
  - intros m Lm Fm. destruct (nth_some E m Lm) as (w & Ew). destruct (e_is _ _ _ Ew) as (_ & Q & _). rewrite Q in Fm. pose proof (c_low w (nth_error_In _ _ Ew)) as Lk. destruct (out_fin _ Lk) as (x & I & Fx & Kx). apply In_nth_error in I as (k & Ex). destruct (from_at k x Ex) as (y & Ey & Ux & [(m' & Es & Lm' & w' & q & Ew' & En' & Fw & _) _ _ _ _ _ _]). rewrite Ux in *.
    exists k. split; [exact (nth_lt _ _ _ Ex)|]. rewrite (from_is k y m' Ey Es).
    (* one final response for each number *)
    apply (counted_once E m' m w' w Ce Ew' Ew); congruence.
Qed.
(** ** The two observations *)
Definition state_two : two hobs hobs :=
  Two (tobs N External (tq N (vqD cx) qF uF) (tr vrD (length LW) (e_no LW) (e_at LW) (fun k => fst (id k)) (fun k => req_method (qF k)))) (tobs N External (tq N (vqD cx) aF vF) (tr vrD (length E) (e_no E) (e_at E) (fun m => fst (iu m)) (fun k => me k)))
    (map (fun i => (i, i)) (seq 0 N)) true [] (map (fun p => ((0, p), Relayed (0, from_ p))) (seq 0 (length LW))) true [] [].
Lemma qts_at k : k < N -> nth_error qts k = Some (uF k).
Proof. intros L. destruct (q_at k L) as (Eq & _). exact (map_nth_error ser _ _ Eq). Qed.
Lemma back_seen : HccXSeen.seen K K0 true true e v2 = tobs N External (tq N (vqD cx) aF vF) (tr vrD (length E) (e_no E) (e_at E) (fun m => fst (iu m)) (fun k => me k)).
Proof.
  destruct c_rest as (Ip & Er & Wh & Sn). destruct c_parts as (aa & Pa).
  assert (Lv : map (life_at K0) lives = map (place ats) (seq 0 N)).
  { apply list_is; [rewrite length_map; exact c_lives|]. intros k L. destruct (nth_some lives k ltac:(rewrite c_lives; exact L)) as (l & El). rewrite nth_error_map, El. cbn [option_map]. f_equal.
    assert (A : exists x, nth_error log k = Some x /\ hx_eom (snd x) = true /\ life_at K0 l = place ats k /\ snd (place ats k) <= length (j_got (nj K e))) by (eapply life_read; try eassumption; [exact c_run|exact c_env]).
    destruct A as (x2 & _ & _ & Pl & _). exact Pl. }
  assert (Li : listed log true = seq 0 N) by (unfold listed; apply HccView.filter_all; reflexivity).
  assert (Fa : forall k, k < N -> fin_of k E = true) by (intros k L; apply fin_is; exact (in_fin k L)).
  unfold HccXSeen.seen, look, tobs. rewrite Ip, Er, Li, Lv. unfold reqs. rewrite length_map, length_seq, app_nil_r. unfold look_q, look_r. rewrite Li. cbn [option_map]. rewrite indexed_map, indexed_seq, !map_map. cbn [fst snd].
  assert (Va : forall k, k < N -> nth_error ats k = Some (vF k)) by (intros k L; destruct (ask_at k L) as (x & Ex & _); rewrite (v_at k x Ex); exact (map_nth_error _ _ _ Ex)).
  f_equal.
  - f_equal; apply q_rows; intros k L; destruct (ask_at k L) as (x & Ex & A); (split; [exact (Va k L)|]); [exact (as_wr _ _ _ A)|exact (as_rd _ _ _ A)].
  - f_equal; apply r_rows; intros m y Ey; destruct (HU m y Ey) as [_ _ _ _ _ A6 A7]; assumption.
  - apply ended_all. intros k L. destruct (nth_some log k L) as (x & Ex). unfold sent_whole. rewrite Ex, (proj1 (Wh k x Ex)), Sn. cbn [andb]. rewrite (proj2 (Nat.leb_le _ _)); [reflexivity|]. apply xlen_le.
  - apply ended_all. intros k L. rewrite (Fa k L). reflexivity.
  - apply ended_all. intros k L. rewrite (proj2 (Nat.ltb_lt _ _) L). reflexivity.
  - apply ended_all. intros k L. rewrite (Fa k L). reflexivity.
Qed.
(** All but the front hop's own observation; nothing is asked of what the
    client has begun. *)
Theorem state_rest : seen_two K K0 qs us t v1 v2 = Two (seen_front K qs us t v1) (tb state_two) (fq state_two) true [] (fr state_two) true [] [].
Proof.
  unfold seen_two, state_two. cbn [tb fq fr]. rewrite back_seen. f_equal.
  - unfold forwards. assert (Ea : n_att n = map (fun k => k) (seq 0 N)).
    { apply list_is; [eapply att_len; eassumption|exact c_att]. }
    rewrite Ea, map_id, length_seq. generalize (seq 0 N). intros l. induction l as [|x l IH]; [reflexivity|]. cbn. f_equal. exact IH.
  - unfold relays. rewrite (indexed_nths (T:=wev) (ev0, None) lw), map_map. unfold evs. rewrite length_map. apply map_ext_in. intros k I. apply in_seq in I. cbn [fst snd]. destruct (nth_some lw k (proj2 I)) as (y & Ey). rewrite (nth_error_nth _ _ _ Ey).
    destruct (HD k y Ey) as [(m & Es & _) _ _ _ _ _ _]. rewrite Es, (from_is k y m Ey Es). reflexivity.
Qed.
Hypothesis Bg : c_begun K qs us t = N.
Lemma c_begins : c_begun K qs us t = N. Proof. exact Bg. Qed.
Lemma c_taking : HapTaken.taking K f = None.
Proof.
  apply (HccTwoLook.no_part _ _ _ _ _ _ _ c_front). assert (length (HapTaken.taken K f) = Dn) as -> by (eapply taken_len; eassumption). assert (length (c_places K qs us t) = c_begun K qs us t) as -> by (eapply ws_len; eassumption). rewrite c_done, c_begins. reflexivity.
Qed.
Lemma front_seen : seen_front K qs us t v1 = tobs N External (tq N (vqD cx) qF uF) (tr vrD (length LW) (e_no LW) (e_at LW) (fun k => fst (id k)) (fun k => req_method (qF k))).
Proof.
  assert (Lt : length (HapTaken.taken K f) = N) by (rewrite <- c_done; eapply taken_len; eassumption). assert (Lw : length (c_places K qs us t) = N) by (rewrite <- c_begins; eapply ws_len; eassumption).
  assert (Pf : forall k, k < N -> place (qts ++ us) k = place qts k) by (intros k L; apply HapReads.place_front; exact (nth_lt _ _ _ (qts_at k L))).
  assert (Et : HapTaken.taken K f = map (place qts) (seq 0 N)) by (apply list_is; [exact Lt|]; intros k L; exact (proj1 (c_taken k L))).
  assert (Ew : c_places K qs us t = map (place qts) (seq 0 N)).
  { apply list_is; [exact Lw|]. intros k L. assert (A : nth_error (c_places K qs us t) k = Some (fst (place (qts ++ us) k), Nat.min (snd (place (qts ++ us) k)) (length (h_c K e)))) by (eapply ws_at; try eassumption; rewrite c_begins; exact L).
    rewrite A, (Pf k L), Nat.min_l by exact (proj2 (c_taken k L)). destruct (place qts k); reflexivity. }
  unfold seen_front, front_look, tobs. rewrite c_taking, c_reads, Lt, Lw. unfold reqs. rewrite Lt, app_nil_r. unfold front_q, look_r. cbn [option_map]. rewrite Ew, Et, indexed_map, indexed_seq, !map_map. cbn [fst snd].
  assert (Fa : forall k, k < N -> fin_of k LW = true) by (intros k L; apply fin_is; exact (out_fin k L)).
  assert (Low : forall k x, nth_error LW k = Some x -> v_ans v1 k = vrD (Some (req_method (qF (ev_no x)))) (fst (fst (id k))) /\ v_got v1 k = vrD (Some (req_method (qF (ev_no x)))) (fst (fst (id k)))).
  { intros k x Ex. destruct (from_at k x Ex) as (y & _ & <- & [(m & _ & _ & w & q & Ew' & En' & _ & Eq & Mq & _) _ _ _ A5 A6 _]). rewrite (nth_error_nth _ _ rq0 Eq), Mq. auto. }
  f_equal.
  - f_equal; apply q_rows; intros k L; destruct (q_at k L) as (_ & _ & _ & Q1 & Q2); (split; [exact (qts_at k L)|assumption]).
  - f_equal; apply r_rows; intros k x Ex; apply (Low k x Ex).
  - apply ended_all. intros k L. unfold HccTwoSeen.c_sent. rewrite (Pf k L), (proj2 (Nat.leb_le _ _) (proj2 (c_taken k L))). reflexivity.
  - apply ended_all. intros k L. rewrite (Fa k L). reflexivity.
  - apply ended_all. intros k L. rewrite (proj2 (Nat.ltb_lt _ _) L). reflexivity.
  - apply ended_all. intros k L. rewrite (Fa k L). reflexivity.
Qed.
Theorem state_seen : seen_two K K0 qs us t v1 v2 = state_two.
Proof. rewrite state_rest, front_seen. reflexivity. Qed.
End Choice.

(** IV935 to IV938: a state at rest is a list of rounds of the delta, and
    what IV-X shows of the state is what the rounds show. *)
Theorem rested_rounds px pu : c_begun K qs us t = N -> exists l, Valid px pu (Sends cx) Gives l /\ Clean l /\ seen_two K K0 qs us t v1 v2 = pict (vqD cx) vrD External l.
Proof.
  intros Bg. destruct (choose rq0 Asked log asked) as (aF & HA). destruct (choose ((go_rsp, []), true) (Up aF) E (up_event aF HA)) as (iu & HU). destruct (choose ((go_rsp, []), true) (Down aF) lw (down_event aF HA)) as (id & HD).
  destruct (table_cover _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (state_table aF HA iu id HU HD px pu)) as (l & Va & Cn & _ & P). exists l. split; [exact Va|]. split; [exact Cn|]. rewrite P. exact (state_seen aF HA iu id HU HD Bg).
Qed.
End STATE.
Lemma settled_rested t v1 : TRun t -> Env2 t -> Views1 K cx qs us t v1 -> Settled2 K qs us t -> Rested t.
Proof. intros Rn En V1 St. split; [exact (proj1 St)|]. split; [eapply rest_done; eassumption|exact (proj2 (proj2 St))]. Qed.
Theorem state_rounds t v1 v2 px pu : TRun t -> Env2 t -> Views1 K cx qs us t v1 -> HccXSeen.Views K cx K0 (t_e K t) v2 -> Settled2 K qs us t ->
  exists l, Valid px pu (Sends cx) Gives l /\ Clean l /\ seen_two K K0 qs us t v1 v2 = pict (vqD cx) vrD External l.
Proof. intros Rn En V1 V2 St. pose proof (settled_rested _ _ Rn En V1 St). eapply rested_rounds; try eassumption. exact (proj1 (proj2 St)). Qed.
End GEN.
