(** * IV836, IV838 to IV840: whose response it is, at both hops, while
      requests are still arriving

    The runs are those of [HccEarly.egrun]: client, HAProxy and nginx in
    time, with responses of nginx ahead of the body of a request.  At a
    moment of such a run let HAProxy have written an event [x] to the client,
    with the event number [m] of the server connection as its source.
    [whose]: then there are a client request number [i] and a message number
    [k] on the server connection with

    - [Forwarded]: message [k] was made from what HAProxy had of request [i];
    - [GeneratedFor]: event [m] is event [m] of nginx, which it made for its
      request object number [k], finished or at hand; this object began at
      the end of the messages before [k], and the text of a final response is
      one for the method of message [k];
    - [DeliveredFor]: HAProxy counts [x] for request [i], and wrote what
      belongs to the text that it had read.

    Neither request needs to be at its end, at any of the three programs.
    Two responses with the same octets have two numbers ([whose_apart]).

    What is assumed, and what is not (IV839).  The premises are in [Scene]:
    what the client writes is a front part of well-formed requests [qs], and
    what the flags of HAProxy say of a header section that was read
    (IV-O380); the contracts of the parsers and callers; and [Going]: nginx
    did not refuse the request at hand.  None of them speaks of a response,
    of its source, or of a pair of requests.  [EOrder], the order of the
    octets and the log of each program, is a theorem for [egrun]
    ([HccEarly.early_order]); IV-O419 and IV-O420b are used there: when a
    connection goes on with a body that is not at its end, the next request
    object does not begin at a message.  [n_att], [t_no] and the source
    in [l_W] are read off the steps of the programs ([HapNums.nlog_any],
    [HapInterim], [NgxInterim]); the matching of events across the
    connection is proved from the octets ([matched]).
    [body_now] is the body of the client's request at hand, as the client
    writes it, not as it arrived.  It is used in [msgs] only, for front parts
    of texts and the method.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser HFOctets.
From HapFV Require HapInc HapDemux HapDemuxSem HapOct HapState.
From FvHapBridge Require Import HapHtx.
From FvHapBridge Require HeadSpec HapNext HapEmit HapBack.
From IVHF Require NgxHF.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import LifeHS.
From IVLife Require ConnSafe HapForward HapMany HapSafe HapOutput HapOptions.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoSafe HapToNgx.
From IVLife Require Import HapOrigin HapFwdRec HapFwdObs HapRelay HapRespSrc HapRespObs.
From IVLife Require Import RespText NgxRespGen NgxRespText HapRespOut CloseRules NgxClose HapClose NgxJoint HapPtr.
From IVLife Require NgxPartial.
From IVLife Require Import RespCut RespEvents HccExpand HapInterim NgxInterim HccInterim HapFeed HapFeedOut HapFeedSrc HccFeed NgxLate NgxLateRun NgxLateNext.
From IVLife Require Import NgxEarly NgxFate NgxEarlyNext HccEarly HapNums NgxPlace HapWire.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** nginx's events and octets *)
Section NGX.
Variables (C : Q.conf) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Local Abbreviation Klog := (klog C V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Elog := (elog C V Call Disp PCall KR IR BR CR K0 Expects).
Lemma early_octets i E : Elog i E -> exists z, NgxInterim.texts E = i_wire i ++ z.
Proof.
  intros R. pose proof (beside_inv _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf i E R) as X. unfold EInv in X.
  assert (G : forall i1 E1, Klog i1 E1 -> exists j', NgxInterim.texts E1 = i_wire i1 ++ pend j' /\ Same (i_j i1) j').
  { intros i1 E1 L. destruct (brought _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ L) as (j' & L' & Sm). exists j'. split; [exact (proj1 (octets _ _ _ _ _ _ _ _ _ _ _ _ L'))|exact Sm]. }
  destruct (early (i_j i)); [|destruct (G _ _ X) as (j' & Q & _); eauto]. destruct X as (o & j' & w' & E' & m & r & u & [L _ _ Ej _ _ _ Tx _ (_ & Wi) ->]). destruct (G _ _ L) as (j2 & Q & Sm). cbn [i_j i_wire] in *.
  rewrite NgxInterim.texts_app, Q, Wi. unfold pend. rewrite (sm_cur _ _ Sm), (sm_out _ _ Sm), Ej. cbn [j_cur j_out o_rest app]. rewrite app_nil_r. unfold NgxInterim.texts. cbn [map concat t_txt]. rewrite app_nil_r, Tx. eexists. rewrite <- app_assoc. reflexivity.
Qed.
(** An event is numbered with a request object that was made: a finished
    one, or the one at hand. *)
Definition Made (j : jst) (k : nat) : Prop := k < length (j_lives j) \/ k = length (j_lives j) /\ exists o, j_cur j = Some o /\ o_left o = true.
Lemma now_made j o : j_cur j = Some o -> (o_left o = false -> j_lives j <> []) -> Made j (now j).
Proof. intros E H. unfold now, Made. rewrite E. destruct (o_left o) eqn:L; [right; eauto|left]. specialize (H eq_refl). destruct (j_lives j); [congruence|cbn; lia]. Qed.
Lemma left_lives i E o : Elog i E -> j_cur (i_j i) = Some o -> o_left o = false -> j_lives (i_j i) <> [].
Proof.
  intros R. revert o. induction R as [|j j1 t w x E R IH S Ex|j w o1 E R IH O1 Ov Oh O2 X]; intros o Eo Lo; cbn [i_j] in *; [discriminate Eo| |exact (IH _ Eo Lo)].
  destruct S as [ja jb [jc jd S|]|]; [|discriminate Eo|cbn [j_cur] in Eo; injection Eo as <-; discriminate Lo].
  destruct S; cbn [j_cur j_lives] in *; try discriminate Eo; try (injection Eo as <-; cbn [o_left] in *; first [discriminate Lo|exact (IH _ eq_refl Lo)|destruct ls; discriminate]); exact (IH _ Eo Lo).
Qed.
Theorem numbered i E x : Elog i E -> In x E -> Made (i_j i) (t_no x).
Proof.
  induction 1 as [|j j1 t w y E R IH S Ex|j w o1 E R IH O1 Ov Oh O2 X]; intros I; [destruct I| |].
  2:{ apply in_app_or in I as [I|[<-|[]]]; [exact (IH I)|]. exact (now_made j o1 O1 (left_lives _ _ _ R O1)). }
  assert (Mv : forall k, Made j k -> Made j1 k).
  { intros k [Lk|(-> & o & Eo & Lo)].
    - left. destruct S as [ja jb [jc jd S|]|]; [destruct S| |]; cbn [j_lives] in *; rewrite ?length_app; cbn; lia.
    - destruct S as [ja jb [jc jd S|]|]; [destruct S| |]; cbn [j_cur j_lives] in *; try discriminate Eo; try (injection Eo as <-; cbn [o_left] in *; try discriminate Lo); try (right; split; [reflexivity|eexists; split; [first [exact Eo|reflexivity]|first [assumption|reflexivity]]]); left; cbn [j_lives]; rewrite length_app; cbn; lia. }
  cbn [i_j] in *. apply in_app_or in I as [I|I]; [exact (Mv _ (IH I))|]. unfold head_of in I. destruct (j_cur j) as [o|] eqn:Eo; [|destruct I]. destruct (j_cur j1) as [o'|]; [|destruct I]. destruct (negb (o_sent o) && o_sent o'); [|destruct I]. destruct I as [<-|[]]. cbn [t_no]. apply Mv. exact (now_made j o Eo (left_lives _ _ _ R Eo)).
Qed.
End NGX.

(** ** The events of the two sides are the same (IV836)

    From the octets alone.  [H100], [Hfin]: what nginx's texts are, for the
    message that the number names. *)
Section MATCH.
Variables (p : pst) (R : list ev) (E : list tev) (z : bytes).
Local Abbreviation log := (HB.b_log (p_back p)).
Hypotheses (Wire : NgxInterim.texts E = p_in p ++ z) (Rr : Run 0 (map ev_at R) (p_pos p)) (Lp : p_pos p <= length (p_in p)) (CR : Counted R) (CE : TCounted E).
Hypotheses (Low : forall r, In r R -> ev_no r < length log) (Sr : forall m r, nth_error R m = Some r -> Src p R m r).
Hypothesis (H100 : forall m x, nth_error E m = Some x -> t_fin x = false -> t_txt x = s100).
Hypothesis (Hfin : forall m x g, nth_error E m = Some x -> t_fin x = true -> nth_error log (t_no x) = Some g -> exists r, nresp_ok r /\ t_txt x = ngx_text (meth_of (snd g)) r /\ bytes_eqb (meth_of (snd g)) s_CONNECT = false).
Local Abbreviation U := (put 0 E).
Lemma one_event m r : nth_error R m = Some r -> firstn m R = firstn m U -> nth_error U m = Some r /\ exists x, nth_error E m = Some x /\ ev_no r = t_no x /\ ev_fin r = t_fin x /\ at_place (p_in p) (ev_at r) = t_txt x.
Proof.
  intros Er Pre. pose proof (put_counted E 0 CE) as CU. pose proof (Sr m r Er) as Tk. pose proof (run_start R 0 _ m r Rr Er) as St. rewrite Pre, put_firstn, put_stop in St. cbn [Nat.add] in St.
  pose proof (run_le _ _ _ Rr (ev_at r) (in_map ev_at _ _ (nth_error_In _ _ Er))) as (_ & Lr & Hi).
  set (u := at_place (p_in p) (ev_at r)) in *. assert (Lu : length u = snd (ev_at r) - fst (ev_at r)) by (unfold u, at_place; rewrite length_firstn, length_skipn; lia).
  assert (Cut : exists r1, u ++ r1 = NgxInterim.texts (skipn m E)).
  { exists (skipn (snd (ev_at r) - fst (ev_at r)) (skipn (fst (ev_at r)) (NgxInterim.texts E))). transitivity (skipn (fst (ev_at r)) (NgxInterim.texts E)).
    - replace u with (firstn (snd (ev_at r) - fst (ev_at r)) (skipn (fst (ev_at r)) (NgxInterim.texts E))); [apply firstn_skipn|]. unfold u. rewrite Wire. change (at_place (p_in p ++ z) (ev_at r) = at_place (p_in p) (ev_at r)). apply place_app. lia.
    - rewrite St. replace (NgxInterim.texts E) with (NgxInterim.texts (firstn m E) ++ NgxInterim.texts (skipn m E)) by (rewrite <- NgxInterim.texts_app, firstn_skipn; reflexivity). rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  destruct Cut as (r1 & Cut). destruct (nth_error E m) as [x|] eqn:Ex.
  2: { exfalso. apply nth_error_None in Ex. rewrite skipn_all2 in Cut by exact Ex. cbn in Cut. apply app_eq_nil in Cut as (Z & _). rewrite Z in Lu. cbn in Lu. lia. }
  rewrite (cons_at _ _ _ Ex) in Cut. unfold NgxInterim.texts in Cut. cbn [map concat] in Cut. fold (NgxInterim.texts (skipn (S m) E)) in Cut. set (r2 := NgxInterim.texts (skipn (S m) E)) in *.
  pose proof (put_nth E 0 m x Ex) as Eu. cbn [Nat.add] in Eu.
  assert (Nn : ev_no r = t_no x). { rewrite (CR m r Er), Pre. pose proof (CU m _ Eu) as Q. cbn [ev_no] in Q. symmetry. exact Q. }
  assert (Same : u = t_txt x /\ ev_fin r = t_fin x).
  { unfold Src in Tk. destruct (ev_fin r) eqn:Fr, (t_fin x) eqn:Fx.
    - split; [|reflexivity]. destruct Tk as (v & r' & q11 & g & Er' & _ & Eg & Rd). rewrite Er in Er'. injection Er' as <-. fold u in Rd. rewrite Nn in Eg. destruct (Hfin m x g Ex Fx Eg) as (r0 & Ok & Et & Nc).
      rewrite Et in Cut |- *. destruct (reads1_same _ _ _ _ _ _ _ _ _ (reads1_app _ _ _ _ _ r1 Rd) (ngx_reads true _ r0 r2 Ok Nc) Cut) as (Q & _). exact Q.
    - exfalso. destruct Tk as (v & r' & q11 & g & Er' & _ & Eg & Rd). rewrite Er in Er'. injection Er' as <-. fold u in Rd. rewrite (H100 m x Ex Fx) in Cut. exact (reads100_not _ _ _ _ _ _ _ _ (reads_s100 r2) (reads1_app _ _ _ _ _ r1 Rd) (eq_sym Cut)).
    - exfalso. destruct Tk as (why & r' & Er' & _ & Rd). rewrite Er in Er'. injection Er' as <-. fold u in Rd. destruct (nth_some log (t_no x) ltac:(rewrite <- Nn; exact (Low r (nth_error_In _ _ Er)))) as (g & Eg). destruct (Hfin m x g Ex Fx Eg) as (r0 & Ok & Et & Nc). rewrite Et in Cut.
      exact (reads100_not _ _ _ _ _ _ _ _ (reads100_any _ _ _ r1 Rd) (ngx_reads true _ r0 r2 Ok Nc) Cut).
    - split; [|reflexivity]. destruct Tk as (why & r' & Er' & _ & Rd). rewrite Er in Er'. injection Er' as <-. fold u in Rd. rewrite (H100 m x Ex Fx) in Cut |- *. destruct (reads100_same _ _ _ _ _ _ (reads100_any _ _ _ r1 Rd) (reads_s100 r2) Cut) as (Q & _). exact Q. }
  destruct Same as (Qt & Qf). split; [|exists x; auto]. rewrite Eu. f_equal. destruct r as [n0 f0 (a0, b0)]. cbn [ev_no ev_fin ev_at fst snd] in *. subst n0 f0 a0. f_equal. f_equal. rewrite <- Qt, Lu. lia.
Qed.
Theorem matched : R = firstn (length R) U.
Proof.
  assert (X : forall m, m <= length R -> firstn m R = firstn m U); [|rewrite <- (firstn_all R) at 1; apply X; apply le_n].
  induction m as [|m IH]; intros L; [reflexivity|]. specialize (IH ltac:(lia)). destruct (nth_some R m ltac:(lia)) as (r & Er). rewrite (firstn_at _ _ _ Er), (firstn_at _ _ _ (proj1 (one_event m r Er IH))), IH. reflexivity.
Qed.
Theorem same_event m r : nth_error R m = Some r -> exists x, nth_error E m = Some x /\ ev_no r = t_no x /\ ev_fin r = t_fin x /\ at_place (p_in p) (ev_at r) = t_txt x.
Proof.
  intros Er. refine (proj2 (one_event m r Er _)). pose proof (nth_lt _ _ _ Er) as L. rewrite matched at 1. rewrite firstn_firstn. f_equal. lia.
Qed.
End MATCH.

Section WHOSE.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variable Expects : cst -> Prop.
Local Abbreviation Qs := (HapDemuxSem.quiet_stages K Kq C).
Variables (Cl : policy) (B : HapOct.octs) (K0 : list Z).
Local Abbreviation EOrd := (EOrder K Kq C kf cap IR BR CR V Call Disp PCall KR Expects B K0).
Local Abbreviation Nlog := (nlog K Qs kf cap (HapMany.begin K Qs false B)).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (qs : list request) (us : list bytes).
Local Abbreviation prog g := (p_of K (g_s K g)).
Local Abbreviation logm g := (HB.b_log (p_back (p_of K (g_s K g)))).
Local Abbreviation ngx g := (i_j (g_n K g)).

(** The whole texts of the messages: with the body that the client's
    request has, for the message that is still written on. *)
Definition msgs (g : gst K) : list bytes := map (whole_text (body_now K qs (g_s K g))) (logm g).
(** The premises.  Nothing in them speaks of a response, or says that a
    request has arrived. *)
Record Scene (g : gst K) : Prop := mkScene {
  sc_plain : Forall HapMany.Plain qs; sc_fit : length B <= cap; sc_writes : Writes qs us (g_c K g); sc_here : nreq K (s_f K (g_s K g)) < length qs;
  sc_flags : FlagsSeen K qs (g_s K g);                                           (* IV-O380 *)
  sc_live : HapDemux.d_stat K (cur K (s_f K (g_s K g))) = HapDemux.DGo \/ HapDemux.d_stat K (cur K (s_f K (g_s K g))) = HapDemux.DBlk;
  sc_hand : At_hand K (g_s K g); sc_short : NgxHF.Short (concat (msgs g)); sc_going : NgxPartial.Going (ngx g) }.

(** Message [k] was made from what HAProxy had of client request [i]. *)
Definition Forwarded (g : gst K) (n : num) (i k : nat) : Prop := nth_error (n_att n) k = Some i /\ exists q x a, nth_error qs i = Some q /\ nth_error (logm g) k = Some x /\ Of K (s_f K (g_s K g)) i (snd x) /\
  HapForward.FwdCorr q a /\ meth_of (snd x) = req_method a /\ exists o c, nth_error (msgs g) k = Some o /\ ReqOctets strict o a c.
(** nginx's request object [k] has the octets from message [k] on. *)
Definition Reads_from (g : gst K) (k : nat) : Prop := exists s tb H R0 q D z, begun (ngx g) k s tb /\ s = start_in H R0 q /\ K0 ++ j_got (ngx g) = tb ++ D /\ enc (concat (skipn k (msgs g))) = R0 ++ D ++ z.
(** nginx made its event [m] for message [k]. *)
Definition GeneratedFor (g : gst K) (m k : nat) : Prop := exists te, nth_error (g_e K g) m = Some te /\ t_no te = k /\ Made (ngx g) k /\ Reads_from g k /\
  if t_fin te then exists x r, nth_error (logm g) k = Some x /\ nresp_ok r /\ t_txt te = ngx_text (meth_of (snd x)) r else t_txt te = s100.
(** HAProxy wrote event [m] as an answer to request [i]. *)
Definition DeliveredFor (g : gst K) (x : ev) (m i : nat) : Prop := ev_no x = i /\ exists te r, nth_error (g_e K g) m = Some te /\ nth_error (l_R (g_l K g)) m = Some r /\ ev_fin x = t_fin te /\ at_place (p_in (prog g)) (ev_at r) = t_txt te /\
  if t_fin te then exists mt v kp why, nresp_ok v /\ t_txt te = ngx_text mt v /\ at_place (p_out (prog g)) (ev_at x) = hap_text kp why (value_of mt v) else at_place (p_out (prog g)) (ev_at x) = s100.

Lemma put_there g : EOrd g -> forall y, concat (msgs g) = HB.b_put (p_back (prog g)) ++ y -> exists z, enc (concat (msgs g)) = j_got (ngx g) ++ z.
Proof.
  intros [H1 _ _ (z1 & H4) (z2 & H5) _] y Ey. destruct (sent_order _ _ _ _ _ _ _ H1) as (Ord & _). unfold sent_of in H4. rewrite Ey, Ord, H4. exists (z2 ++ enc (z1 ++ (HB.b_lost (p_back (prog g)) ++ HB.b_buf (p_back (prog g))) ++ y)).
  rewrite (app_assoc (j_got (ngx g))), <- H5. unfold ReqLineStep.zs. rewrite <- map_app, <- !app_assoc. reflexivity.
Qed.
Lemma made_begun j k : Made j k -> exists s tb, begun j k s tb.
Proof. intros [L|(-> & o & E & Lo)]; [destruct (nth_some _ _ L) as (l & El); do 2 eexists; left; eauto|do 2 eexists; right; split; [reflexivity|]; exists o; auto]. Qed.

(** *** IV840 *)
Theorem whose g n p x m : EOrd g -> Nlog (g_s K g) (g_l K g) n -> Scene g -> nth_error (l_W (g_l K g)) p = Some (x, Some m) ->
  exists k, Forwarded g n (ev_no x) k /\ GeneratedFor g m k /\ DeliveredFor g x m (ev_no x).
Proof.
  intros Od Nl [S1 S2 S3 S4 S5 S6 S7 S8 S9] Ep. pose proof Od as [H1 H2 H3 H4 H5 (zw & H6)].
  assert (Wr : exists z, had K B (g_s K g) ++ z = xs (map H1Ser.ser qs) ++ xs us) by (destruct (starts_trans _ _ _ H3 S3) as (z & E); exists z; rewrite xs_app in E; symmetry; exact E). destruct Wr as (z & Wr).
  destruct (wire_texts K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 H1 Wr S4 S5 S6 n Nl S7) as (aa & Oa & (y & Ey) & Each). fold (msgs g) in Oa, Ey, Each.
  destruct (put_there g Od y Ey) as (zg & Eg). destruct (early_octets _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ H2) as (z3 & W3).
  destruct (read_places _ _ _ _ _ _ _ _ Nl) as (Rr & Lp & CoR & _ & Low). destruct (forwarded _ _ _ _ _ _ _ _ Nl) as (Ln & _ & Fw).
  pose proof (early_counted _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ H2) as CoE.
  assert (Ans : forall j te gk, nth_error (g_e K g) j = Some te -> nth_error (logm g) (t_no te) = Some gk -> if t_fin te then exists r, nresp_ok r /\ t_txt te = ngx_text (meth_of (snd gk)) r /\ bytes_eqb (meth_of (snd gk)) s_CONNECT = false else t_txt te = s100).
  { intros j te gk Ej Ek. destruct (Each _ _ Ek) as (i & q & o & a & _ & _ & _ & Ea & [_ _ Me Nc]). pose proof (answers_message on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf (msgs g) aa Oa S8 _ _ zg j te a H2 Eg S9 Ej Ea) as A.
    destruct (t_fin te); [|exact A]. destruct A as ((r & Ok & Et) & _). exists r. rewrite Me. auto. }
  assert (Same : forall j r, nth_error (l_R (g_l K g)) j = Some r -> exists te, nth_error (g_e K g) j = Some te /\ ev_no r = t_no te /\ ev_fin r = t_fin te /\ at_place (p_in (prog g)) (ev_at r) = t_txt te).
  { refine (same_event (prog g) (l_R (g_l K g)) (g_e K g) (zw ++ z3) _ Rr Lp CoR CoE _ (fun j r => read_text _ _ _ _ _ _ _ _ j r Nl) _ _).
    - rewrite W3, H6, <- app_assoc. reflexivity.
    - intros r I. rewrite <- Ln. exact (Low r I).
    - intros j te Ej Fe. exact (hundreds V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ j te H2 Ej Fe).
    - intros j te gk Ej Fe Ek. pose proof (Ans j te gk Ej Ek) as A. rewrite Fe in A. exact A. }
  destruct (relayed_unfinished _ _ _ _ _ _ _ _ _ _ _ Nl Ep) as (r & Er & Fr & At & (gk & Ek & Ofi) & Pu). destruct (Same m r Er) as (te & Ete & N1 & N2 & Tx). rewrite N1 in *.
  destruct (Each _ _ Ek) as (i & q & o & a & Ei & Eq & Eo & Ea & [Co (c & U) Me Nc]). rewrite At in Ei. injection Ei as <-. pose proof (Ans m te gk Ete Ek) as An.
  assert (Md : Made (ngx g) (t_no te)) by exact (numbered _ _ _ _ _ _ _ _ _ _ _ _ _ te H2 (nth_error_In _ _ Ete)).
  exists (t_no te). split; [|split].
  - split; [exact At|]. exists q, gk, a. split; [exact Eq|]. split; [exact Ek|]. split; [exact Ofi|]. split; [exact Co|]. split; [exact Me|eauto].
  - exists te. split; [exact Ete|]. split; [reflexivity|]. split; [exact Md|]. split.
    + destruct (made_begun _ _ Md) as (s0 & tb & Bn). destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ H2) as (i' & E' & L & Ls & Gt & Cu). rewrite <- Gt in Eg.
      destruct (begins_at on V Call Disp PCall KR CS IR BR CR K0 Expects IRm BRm BRi CRm Xf (msgs g) aa Oa S8 i' E' zg L Eg (t_no te) s0 tb ltac:(pose proof (nth_lt _ _ _ Eo); lia)) as (K1 & R0 & q1 & D & Es & _ & Ed & Ec).
      { refine (begun_same _ _ _ _ _ Ls _ Bn). intros o0 Eo0. rewrite Eo0 in Cu. destruct Cu as (o' & A1 & _ & A2 & _ & A3 & A4 & _). exists o'. auto. }
      rewrite Gt in Ed. exists s0, tb, K1, R0, q1, D, zg. auto.
    + destruct (t_fin te); [|exact An]. destruct An as (r0 & Ok & Et & _). exists gk, r0. auto.
  - split; [reflexivity|]. exists te, r. split; [exact Ete|]. split; [exact Er|]. split; [congruence|]. split; [exact Tx|]. unfold Put in Pu. cbn [fst snd] in Pu. rewrite <- Fr, N2 in Pu. destruct (t_fin te) eqn:Fe.
    + destruct An as (r0 & Ok & Et & Nc'). destruct (Pu m eq_refl) as (v & kp & why & (r1 & q11 & g1 & Er1 & _ & Eg1 & Rd) & _ & Out). rewrite Er in Er1. injection Er1 as <-. rewrite N1, Ek in Eg1. injection Eg1 as <-. rewrite Tx, Et in Rd.
      destruct (reads1_same _ _ _ _ _ _ _ _ _ Rd (ngx_reads true _ r0 [] Ok Nc') eq_refl) as (_ & _ & ->). exists (meth_of (snd gk)), r0, kp, why. auto.
    + destruct Pu as (m1 & why & Q & (r1 & Er1 & _ & Rd) & Out). injection Q as <-. rewrite Er in Er1. injection Er1 as <-. rewrite Tx, An in Rd. rewrite Out. exact (s100_why why Rd).
Qed.

(** *** IV838: by number, not by content

    Two events to the client have two sources, in the same order.  They are
    for one client request exactly when they are for one message, and one
    request object of nginx.  Their octets are not looked at. *)
Theorem whose_apart g n p p' x x' m m' k k' : Nlog (g_s K g) (g_l K g) n -> nth_error (l_W (g_l K g)) p = Some (x, Some m) -> nth_error (l_W (g_l K g)) p' = Some (x', Some m') ->
  Forwarded g n (ev_no x) k -> Forwarded g n (ev_no x') k' -> (p < p' -> m < m') /\ (ev_no x = ev_no x' <-> k = k').
Proof.
  intros Nl E E' (A & _) (A' & _). split; [exact (apart _ _ _ _ _ _ _ _ _ _ _ _ _ _ Nl E E')|]. destruct (forwarded _ _ _ _ _ _ _ _ Nl) as (_ & So & _). split; [|intros <-; congruence].
  intros Q. apply (proj1 (NoDup_nth_error _) (sorted_nodup _ So)); [exact (nth_lt _ _ _ A)|congruence].
Qed.
End WHOSE.
