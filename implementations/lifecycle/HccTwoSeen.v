(** * IV891 to IV912: one execution on both connections, and its observation
      by HCC-X's two-hop definition

    The state [two_st] is one execution of the three programs ([HccEarly])
    with the client beside it ([HccClient.cli]), and HAProxy's numbers of the
    messages ([HapNums.num]): which client request each message was made
    from.  The numbers are read off the steps ([note]), as in [nlog].

    From it, with nothing chosen but the views:
    - [seen_front], O1: the hop between client and HAProxy ([front_look]).
      Written requests: the client's, begun by the octets that it has sent.
      Read requests: those of HAProxy, by its own counts ([HapTaken]).
      Written responses: HAProxy's events.  Read responses: the client's own
      events;
    - [seen], O2: the hop between HAProxy and nginx, as in [HccXSeen];
    - [forwards], F: message [k] was made from request [n_att k];
    - [relays], F: event [p] to the client was made from event [m] that
      HAProxy read from nginx, or by HAProxy itself.
    [seen_two] puts them into [XTwo.two], the frozen definition; its judge
    [J] is the one of HCC-X v0.1 for HTTP/1.1 on both hops.

    [Views1] says what the views of the first hop are of: the client's
    requests, what HAProxy holds of them, what HAProxy wrote, and what the
    client's own parser gave.

    Nothing here says that a view agrees with another, that a response is
    for the request it is given for, or what the verdict is.  No axiom. *)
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
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
From IVLife Require Import HccConn HccTwoLook HapTaken HapReason HccClient.
From FvHttp Require Import Response XTwo.

(** ** The views of the first hop *)
Definition keeps_open (v : response) : bool := persistent (snd (rsp_version v)) (rsp_fields v).
Definition client_view (m : bytes) (fin : bool) (v : response) : hv :=
  HV (Some (if fin then XOneView.QFinal else XOneView.QInterim)) (Some (H1Ser.dec (rsp_status v))) None (Some (plain (rsp_fields v))) (Some (rsp_body v)) (Some (rsp_trailers v)) None
    (Some m) (Some (bnd_of m (rsp_status v) (rsp_body v))) (Some (fin && negb (keeps_open v))).

Section SEEN.
Variables (K : Type) (cx : HFTargetUri.inbound) (K0 : list Z) (rp : RProfile) (qs : list request) (us : list bytes).
Record two_st := T2 { t_e : est K; t_n : num; t_k : cli }.
Local Abbreviation ts := (map H1Ser.ser qs ++ us).
Local Abbreviation prog t := (p_of K (h_s K (t_e t))).
Local Abbreviation fr_of t := (s_f K (h_s K (t_e t))).
Local Abbreviation lw t := (l_W (h_l K (t_e t))).
Definition c_sent (t : two_st) : nat := length (h_c K (t_e t)).
Definition c_begun (t : two_st) : nat := HapFwdObs.begun (c_sent t) ts.
(** The places of the requests that it has begun, each as far as it has
    written it: no octet that is still to be written is in one. *)
Definition c_places (t : two_st) : list (nat * nat) := firstn (c_begun t) (map (fun s => (fst s, Nat.min (snd s) (c_sent t))) (places ts)).
Definition seen_front (t : two_st) (v : views) : hobs :=
  front_look (c_places t) (fun k => snd (place ts k) <=? c_sent t) (taken K (fr_of t)) (taking K (fr_of t)) (evs (lw t)) (c_evs (t_k t)) v.
Definition forwards (n : num) : list (nat * nat) := combine (n_att n) (seq 0 (length (n_att n))).
Definition relays (l : list wev) : list (iid * src) := map (fun x => ((0, fst x), match snd (snd x) with Some m => Relayed (0, m) | None => Local end)) (indexed l).
Definition seen_two (t : two_st) (v1 v2 : views) : two hobs hobs :=
  Two (seen_front t v1) (seen K K0 true true (t_e t) v2) (forwards (t_n t)) true [] (relays (lw t)) true [] [].
Definition J : judge hobs hobs hv hv := jd h1p h1p v1of v1of.

(** *** What the views are of *)
Record Views1 (t : two_st) (v : views) : Prop := mkViews1 {
  (* the client's requests that it has written whole; of one that it has not, nothing is said, nor of a text behind them *)
  v1_wr : forall k, match nth_error qs k with Some q => v_wr v k = if snd (place ts k) <=? c_sent t then qv_of cx (place ts k) q else XOneH1Hist.qnone | None => v_wr v k = XOneH1Hist.qnone end;
  (* HAProxy's record of each request that it has read *)
  v1_rd : forall k w c sp, nth_error (HapNums.seen K (fr_of t)) k = Some w -> HapHtx.rec_of K w = Some c -> nth_error (taken K (fr_of t)) k = Some sp -> v_rd v k = qv_of cx sp (HapReads.held c);
  (* HAProxy's events to the client: the response that it had read, as it wrote it *)
  v1_ans : forall p x m, nth_error (lw t) p = Some (x, Some m) -> exists w lin, nth_error (HapNums.seen K (fr_of t)) (ev_no x) = Some w /\ HapDemux.d_line K w = Some lin /\ let mt := HapState.hl_m lin in
    if ev_fin x then exists r kp why, Read_as (prog t) (l_R (h_l K (t_e t))) m r /\ Reason_is (prog t) (l_R (h_l K (t_e t))) m why /\ at_place (p_out (prog t)) (ev_at x) = hap_text kp why r /\
      v_ans v p = fin_view mt (HapRelay.rp_code r) (plain (put_fields kp r)) (HapRelay.rp_body r) (negb (persistent 1 (put_fields kp r)))
    else at_place (p_out (prog t)) (ev_at x) = s100 /\ v_ans v p = mid_view mt;
  (* the client's own events *)
  v1_got : forall n r, nth_error (c_log (t_k t)) n = Some r -> exists q, nth_error qs (ev_no (cr_ev r)) = Some q /\ v_got v n = client_view (req_method q) (ev_fin (cr_ev r)) (cr_rsp r) }.
End SEEN.

(** ** The run *)
Section RUN.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variable Expects : cst -> Prop.
Variables (Cl : policy) (B : HapOct.octs) (K0 : list Z) (rp : RProfile) (qs : list request).
Local Abbreviation Step := (egstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0).
Local Abbreviation Run := (egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0).
Local Abbreviation Nlog := (nlog K (HapDemuxSem.quiet_stages K Kq C) kf cap (HapMany.begin K (HapDemuxSem.quiet_stages K Kq C) false B)).
(** A step of the three programs, with the client's writing as one of them;
    the client receives; the client reads a response. *)
Inductive tstep : two_st K -> two_st K -> Prop :=
| TProg e e' n k : Step e e' -> tstep (T2 K e n k) (T2 K e' (note (nreq K (s_f K (h_s K e))) (p_of K (h_s K e)) (p_of K (h_s K e')) n) k)
| TRecv e n k x : starts (c_got k ++ x) (out_of K (h_s K e)) -> tstep (T2 K e n k) (T2 K e n (Cli (c_got k ++ x) (c_log k)))
| TTake e n k k' : creads rp qs (length (h_c K e)) k k' -> tstep (T2 K e n k) (T2 K e n k').
Definition two0 : two_st K := T2 K (e0 K Kq C B) n0 cli0.
Inductive trun : two_st K -> Prop :=
| TR0 : trun two0
| TRS t t' : trun t -> tstep t t' -> trun t'.

Lemma out_more s l s' l' : sstep K (HapDemuxSem.quiet_stages K Kq C) kf cap s l s' l' -> exists x, out_of K s' = out_of K s ++ x.
Proof.
  assert (Nz : forall z : bytes, exists x, z = z ++ x) by (intros z; exists []; symmetry; apply app_nil_r).
  intros S. destruct S; unfold out_of, p_of; cbn [s_q q_p gave took with_heap p_out]; try apply Nz; [|eauto].
  match goal with H : _ |- _ => destruct (HapInterim.kind _ _ _ _ H) as [_ E _ _|? ? ? ? _ _ _ _ _ _ _ _ _ E _|? ? ? t _ _ _ _ _ _ _ E _ _ _ _]; [exists []; rewrite app_nil_r; exact E|exists []; rewrite app_nil_r; exact E|exists t; exact E] end.
Qed.
Lemma prog_more e e' : Step e e' -> length (h_c K e) <= length (h_c K e') /\ exists x, out_of K (h_s K e') = out_of K (h_s K e) ++ x.
Proof.
  assert (Nz : forall z : bytes, exists x, z = z ++ x) by (intros z; exists []; symmetry; apply app_nil_r).
  intros S. destruct S; cbn [h_c h_s]; (split; [try rewrite length_app; lia|]); try apply Nz. eapply out_more; eassumption.
Qed.
Record Beside (t : two_st K) : Prop := mkBeside {
  bs_run : Run (t_e K t); bs_num : Nlog (h_s K (t_e K t)) (h_l K (t_e K t)) (t_n K t);
  bs_own : Reads_own rp qs (length (h_c K (t_e K t))) (t_k K t); bs_got : starts (c_got (t_k K t)) (out_of K (h_s K (t_e K t))) }.
Theorem beside t : trun t -> Beside t.
Proof.
  induction 1 as [|t t' _ IH S].
  - split; cbn [two0 t_e t_n t_k]; [constructor|constructor|apply own0|exists (out_of K (h_s K (e0 K Kq C B))); reflexivity].
  - destruct IH as [R1 R2 R3 R4]. destruct S as [e e' n k S|e n k x S|e n k k' S]; cbn [t_e t_n t_k] in *.
    + destruct (prog_more _ _ S) as (Lc & x & Ex). split; cbn [t_e t_n t_k].
      * eapply EGS; eassumption.
      * destruct S; cbn [h_s h_l] in *; try (rewrite note_same by reflexivity; exact R2). eapply NLS; eassumption.
      * destruct k as [got log]. pose proof (own_more rp qs _ _ _ [] log Lc R3) as Q. rewrite app_nil_r in Q. exact Q.
      * rewrite Ex. apply starts_app. exact R4.
    + destruct k as [got log]. split; cbn [t_e t_n t_k c_got c_log] in *; auto. exact (own_more rp qs _ _ _ x log (le_n _) R3).
    + split; cbn [t_e t_n t_k]; auto; [exact (own_take rp qs _ _ _ R3 S)|]. destruct S. exact R4.
Qed.
(** Each run of the three programs is one with the client beside it. *)
Theorem run_beside e : Run e -> exists n, trun (T2 K e n cli0).
Proof.
  induction 1 as [|e e' _ (n & IH) S]; [exists n0; exact TR0|]. eexists. eapply TRS; [exact IH|]. apply TProg. exact S.
Qed.
End RUN.
