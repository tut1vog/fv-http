(** * IV726, IV733 to IV737: both programs, with "100 Continue"

    [IJoint] is [HccJoint.Joint] for the two models with informational
    responses: HAProxy is a run [HapInterim.qlog], nginx a run
    [NgxInterim.ilog], and what HAProxy has from the server connection is a
    beginning of all that nginx's kernel took, the 100s among it.  The
    other premises are those of [Joint].  None speaks of a response, of its
    number, or of the two lists of events together.

    Results:
    - [matched] (IV726): the events that HAProxy read are the first events
      of nginx, one by one: number, kind and place.  It comes from the
      octets alone; no number is compared in a premise;
    - [projected] (IV732): the run without its 100s is one of [Joint];
    - [plain_joint] (IV732): and each run of [Joint] is one here;
    - [relayed_for] (IV734): an event that HAProxy relays to request [i]
      was made by nginx for the message that was forwarded for [i];
    - [interim_verdict] (IV736, IV737): the observation with all events is
      well-formed and consistent in HCC v1 as it is, and safe if that of
      [HccPartial] is; both readings in progress are the ones computed
      from the states;
    - [client_events] (IV733): a client that takes a 100 for the request it
      waits on, and goes to the next at a final response, reads these
      places;
    - [interim_observed_at]: [interim_observed] with the places of nginx's
      two requests;
    - [interim_observed]: all of it for one execution: such an observation
      exists, with the places of the runs, and is as said.

    The views of the final responses are those of [HccPartial], read from
    the octets without the 100s; the text of each is the same as in the
    whole ([HapInterim.tx_lg]).
    No axiom. *)
From Stdlib Require Import List Bool NArith ZArith Arith Lia Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser SpRun HSExec HFOctets.
From FvHttp Require Import RHccI RHop2 RHop5 RResp5 RCore5 RField5.
From FvHttp Require RHop3 RHop4 HCCv1 SNTarget HFTargetUri Client.
From HapFV Require HapInc HapDemux HapDemuxSem HapOct.
From FvHapBridge Require Import HapHtx.
From FvHapBridge Require HeadSpec HeadStop HapNext HapEmit HapBack.
From IVHF Require NgxHF.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import LifeHS.
From IVLife Require ConnSafe HapForward HapMany HapSafe HapOutput HapOptions.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoSafe HapToNgx.
From IVLife Require Import HapOrigin HapFwdRec HapFwdObs HapFwdC HapReads NgxReads ReqProj HapReqC HapRelay HapRespSrc HapRespObs HapRespHop4.
From IVLife Require Import HapLength RespText NgxRespGen NgxRespText NgxServed HapRespOut NgxToClient HccMap HccView HccConn HccLife CloseRules NgxClose HapClose HccClose NgxJoint HapPtr HccJoint.
From IVLife Require HapPartial NgxPartial.
From IVLife Require Import HccPartial RespCut RespEvents HccExpand HccMerge HapInterim NgxInterim.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** Where the events before one end. *)
Definition stop (a : nat) (l : list ev) : nat := fold_left (fun _ x => snd (ev_at x)) l a.
Lemma run_start l : forall a z m r, Run a (map ev_at l) z -> nth_error l m = Some r -> fst (ev_at r) = stop a (firstn m l).
Proof.
  induction l as [|x l IH]; intros a z [|m] r R E; try discriminate E; cbn [map Run] in R; destruct (ev_at x) as (u, v) eqn:Q; destruct R as (-> & L & R).
  - injection E as <-. rewrite Q. reflexivity.
  - cbn [firstn stop fold_left]. rewrite Q. exact (IH _ _ m r R E).
Qed.
Lemma put_stop E : forall a, stop a (put a E) = a + length (NgxInterim.texts E).
Proof. induction E as [|x E IH]; intros a; [cbn; lia|]. cbn [put stop fold_left ev_at snd]. unfold stop in IH. rewrite IH. unfold NgxInterim.texts. cbn [map concat]. rewrite length_app. lia. Qed.
Lemma cons_at {T : Type} (l : list T) m x : nth_error l m = Some x -> skipn m l = x :: skipn (S m) l.
Proof. revert l. induction m as [|m IH]; intros [|y l] E; try discriminate E; cbn in *; [injection E as ->; reflexivity|exact (IH l E)]. Qed.
Lemma reads_s100 rest : Reads100 s100 rest [x43; x6f; x6e; x74; x69; x6e; x75; x65].
Proof. apply (reads100_any _ []). unfold Reads100. eexists _, _, _. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity. Qed.
Lemma s100_some : s100 <> []. Proof. discriminate. Qed.
Lemma fins_put E a : length (finals (put a E)) = length (tfin E).
Proof. rewrite <- (length_map ev_no), put_finals, length_map. reflexivity. Qed.

(** ** A client that reads events (IV733)

    One response after the other, each with [Response.spec_resp] for the
    method of the request at hand.  A status below 200 leaves the client at
    this request; any other takes it to the next.  (101 is not in the
    models.)  It looks at the octets and at its own requests only. *)
Fixpoint cl_events (rp : RProfile) (eof : bool) (w : bytes) (n : nat) (ms : list bytes) (k pos : nat) : list ev :=
  match n, ms with
  | S n', m :: ms' => match spec_resp rp eof m (skipn pos w) with
    | RAccept v rest _ => let q := length w - length rest in
        if rsp_status v <? 200 then Ev k false (pos, q) :: cl_events rp eof w n' ms k q else Ev k true (pos, q) :: cl_events rp eof w n' ms' (S k) q
    | _ => []
    end
  | _, _ => []
  end.
(** [ms]: the methods from number [k] on. *)
Lemma cl_events_run rp eof w L : forall ms k a z, Run a (map ev_at L) z -> (forall m x, nth_error L m = Some x -> ev_no x = k + length (finals (firstn m L))) ->
  (forall x, In x L -> snd (ev_at x) <= length w /\ exists m v c, nth_error ms (ev_no x - k) = Some m /\ spec_resp rp eof m (skipn (fst (ev_at x)) w) = RAccept v (skipn (snd (ev_at x)) w) c /\ (rsp_status v <? 200) = negb (ev_fin x)) ->
  cl_events rp eof w (length L) ms k a = L.
Proof.
  induction L as [|x L IH]; intros ms k a z R Cn A; [reflexivity|]. destruct (A x (or_introl eq_refl)) as (Lw & m & v & c & Em & E & Sv). pose proof (Cn 0 x eq_refl) as N0. cbn in N0. rewrite Nat.add_0_r in N0. rewrite N0, Nat.sub_diag in Em. destruct ms as [|m0 ms]; [discriminate Em|]. injection Em as ->.
  cbn [map Run] in R. destruct x as [no fi (b, d)]. cbn [ev_at ev_no ev_fin fst snd] in *. destruct R as (-> & Lt & R). subst no. cbn [length cl_events]. rewrite E, Sv, length_skipn. replace (length w - (length w - d)) with d by lia.
  destruct fi; cbn [negb]; f_equal.
  - apply (IH ms (S k) d z R).
    + intros j x Ej. pose proof (Cn (S j) x Ej) as Q. cbn [firstn finals filter ev_fin length] in Q. unfold finals. lia.
    + intros x Ix. destruct (A x (or_intror Ix)) as (Lx & m1 & v1 & c1 & Em & X). split; [exact Lx|]. exists m1, v1, c1. split; [|exact X].
      apply In_nth_error in Ix as (j & Ej). pose proof (Cn (S j) x Ej) as Q. cbn [firstn finals filter ev_fin length] in Q. replace (ev_no x - k) with (S (ev_no x - S k)) in Em by lia. exact Em.
  - apply (IH (m :: ms) k d z R).
    + intros j x Ej. exact (Cn (S j) x Ej).
    + intros x Ix. exact (A x (or_intror Ix)).
Qed.
(** The 100 of nginx, written by HAProxy, is the same text; any client that
    follows RFC 9112 takes it for a status 100 without content. *)
Lemma s100_text : text100 [x43; x6f; x6e; x74; x69; x6e; x75; x65] = s100. Proof. vm_compute. reflexivity. Qed.
Lemma s100_why why : Reads100 s100 [] why -> text100 why = s100.
Proof. intros (v & x & st & P & _). rewrite app_nil_r in P. rewrite <- s100_text. f_equal. vm_compute in P. injection P as _ <- _. reflexivity. Qed.
Lemma s100_client rp eof m x : exists v c, spec_resp rp eof m (s100 ++ x) = RAccept v x c /\ rsp_status v = 100.
Proof.
  assert (H : exists v c, Response.Resp rstrict eof m (s100 ++ x) v x c /\ rsp_status v = 100).
  { set (why := [x43; x6f; x6e; x74; x69; x6e; x75; x65]). set (l := s_HTTP11 ++ SP :: [x31; x30; x30] ++ SP :: why).
    assert (E : s100 ++ x = l ++ CR :: LF :: (CRLF_b ++ x)) by reflexivity.
    assert (HL : StatusLine rstrict l (1, 1) 100 why).
    { pose proof (SL_strict rstrict s_HTTP11 [x31; x30; x30] why) as X. apply X; apply matchb_spec; vm_compute; reflexivity. }
    assert (HH : RHead rstrict (s100 ++ x) (1, 1) 100 why [] x).
    { rewrite E. eapply RH_intro; [apply pline_strict; repeat constructor|exact HL|]. exact (DowngradeAgree.ser_fields_sp_ok [] None [] true x eq_refl eq_refl). }
    eexists _, _. split; [eapply Rs_intro; [exact HH|reflexivity|apply RB_nobody; [unfold tunnel; cbn; rewrite andb_false_r; reflexivity|unfold no_body; cbn; rewrite orb_true_r; reflexivity]|cbn; right; auto]|reflexivity]. }
  destruct H as (v & c & H & Sv). destruct (spec_resp_complete rp _ _ _ _ _ _ (Resp_mono rstrict rp (rprofile_le_strict rp) _ _ _ _ _ _ H)) as (r & c' & E & (_ & Hs & _)). exists r, c'. split; [exact E|congruence].
Qed.

Section MAIN.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis HS : HeadStop.HeadStops K C Kq.                                      (* IV-O411 *)
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variable Expects : cst -> Prop.                                                 (* nginx's test of the "Expect" field *)
Local Abbreviation Qs := (HapDemuxSem.quiet_stages K Kq C).
Local Abbreviation Jt := (Joint K Kq C kf cap IR BR V Call Disp PCall KR).
Local Abbreviation Uw := (Unwired K Kq C kf cap IR BR V Call Disp PCall KR).
Local Abbreviation Hp := (Hops K Kq C kf cap IR BR V Call Disp PCall KR).

Record IJoint (qs : list request) (us : list bytes) (B : HapOct.octs) (F : HS1.exec K) (q : qst) (l : lst) (K0 : list Z) (i : ist) (E : list tev) (rcv : bytes) : Prop := mkIJoint {
  ij_plain : Forall HapMany.Plain qs; ij_count : length qs = Datatypes.S (length (HS1.x_kept F)); ij_fit : length B <= cap; ij_start : HS1.x_start F = HapMany.begin K Qs false B;
  ij_exe : HS1.Exe K Qs (HapDemuxSem.no_undo K) kf cap cap F; ij_last : HapDemux.d_stat K (snd (HS1.x_end F)) = HapDemux.DBlk; ij_wrote : HS1.Wrote K qs F us; ij_flags : HO.FlagsRead K qs F;
  ij_hap : qlog K F q l;                                                        (* IV-O412 *)
  ij_net : exists y, HB.b_sent (p_back (q_p q)) = rcv ++ y; ij_short : NgxHF.Short (concat (map HC.text (HB.b_log (p_back (q_p q)))) ++ probe ++ probe);
  ij_ngx : ilog Q.conf_default V Call Disp PCall KR IR BR K0 Expects i E;       (* IV-O413 *)
  ij_two : length (j_lives (i_j i)) = 2; ij_read : exists z, enc rcv = j_got (i_j i) ++ z;
  ij_wire : exists z, i_wire i = p_in (q_p q) ++ z }.

Lemma unwired qs us B F q l K0 i E rcv ph lg y av nm : IJoint qs us B F q l K0 i E rcv -> Inv K F q l ph lg y av nm -> Uw qs us B F ph K0 (i_j i) rcv lg.
Proof.
  intros [] (N & Sa & _). split; rewrite ?(sa_back _ _ Sa); try assumption; [exact (proj1 N)|]. eapply projects. eassumption.
Qed.

Section Of.
Variables (qs : list request) (us : list bytes) (B : HapOct.octs) (F : HS1.exec K) (q : qst) (l : lst) (K0 : list Z) (i : ist) (E : list tev) (rcv : bytes).
Hypothesis J : IJoint qs us B F q l K0 i E rcv.
Variables (ph : pst) (lg : list ((nat * nat) * bool)) (y : yst) (av : list bool) (nm : nat -> nat).
Hypothesis I : Inv K F q l ph lg y av nm.
Variables (t : hops K) (ds : list request).
Hypotheses (H : Hp qs us B t) (Ey : y_x y = t_mid K t) (Hd : NgxReads.Holds K t ds) (Lv : forall i0 b u, AnsL (j_lives (i_j i)) i0 b u -> Ans ds i0 b u).
Local Abbreviation U := (put 0 E).
Local Abbreviation R := (l_R l).

Lemma back_is : HB.b_log (p_back (q_p q)) = HB.b_log (x_back (t_mid K t)).
Proof. destruct I as ((_ & k & _ & [_ _ _ _ _ _ _ _ (_ & _ & _ & E4 & _)]) & Sa & _). rewrite <- Ey, E4, (sa_back _ _ Sa). reflexivity. Qed.
Lemma method_at n d : nth_error ds n = Some d -> n < length (HB.b_log (p_back (q_p q))) -> exists x, nth_error (HB.b_log (p_back (q_p q))) n = Some x /\ meth_of (snd x) = req_method d /\ bytes_eqb (req_method d) s_CONNECT = false.
Proof.
  intros Ed L. destruct (nth_some _ _ L) as (x & Ex). exists x. split; [exact Ex|]. rewrite back_is in Ex. exact (log_method K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H ds n d x Hd Ed Ex).
Qed.
Lemma att_len : length (y_att y) = length (HB.b_log (p_back (q_p q))).
Proof. destruct I as (N & Sa & _). exact (fa_len _ _ _ _ _ _ (facts K F _ ph lg y av nm N Sa)). Qed.
Lemma wire_all : exists z, NgxInterim.texts E = p_in (q_p q) ++ z.
Proof. destruct J as [_ _ _ _ _ _ _ _ _ _ _ X _ _ (z & W)]. rewrite (proj1 (octets _ _ _ _ _ _ _ _ _ _ _ _ X)), W, <- app_assoc. eexists. reflexivity. Qed.
Lemma one_event m r : nth_error R m = Some r -> firstn m R = firstn m U -> nth_error U m = Some r.
Proof.
  intros Er Pre. pose proof I as (N & Sa & Co & T & _). pose proof J as [_ _ _ _ _ _ _ _ _ _ _ Lo _ _ _]. pose proof (co_R _ _ _ _ _ _ Co) as CR. pose proof (put_counted E 0 (counted _ _ _ _ _ _ _ _ _ _ _ _ Lo)) as CU.
  pose proof (tx_runR _ _ _ _ _ _ T) as Rr. pose proof (tx_src _ _ _ _ _ _ T r (nth_error_In _ _ Er)) as Tk. pose proof (run_start R 0 _ m r Rr Er) as St. rewrite Pre, put_firstn, put_stop in St. cbn [Nat.add] in St.
  pose proof (run_le _ _ _ Rr (ev_at r) (in_map ev_at _ _ (nth_error_In _ _ Er))) as (_ & Lr & Hi). pose proof (tx_pos _ _ _ _ _ _ T) as Lp. destruct wire_all as (z & W).
  set (u := at_place (p_in (q_p q)) (ev_at r)) in *. assert (Lu : length u = snd (ev_at r) - fst (ev_at r)) by (unfold u, at_place; rewrite length_firstn, length_skipn; lia).
  assert (Cut : exists r1, u ++ r1 = NgxInterim.texts (skipn m E)).
  { exists (skipn (snd (ev_at r) - fst (ev_at r)) (skipn (fst (ev_at r)) (NgxInterim.texts E))).
    transitivity (skipn (fst (ev_at r)) (NgxInterim.texts E)).
    - replace u with (firstn (snd (ev_at r) - fst (ev_at r)) (skipn (fst (ev_at r)) (NgxInterim.texts E))); [apply firstn_skipn|]. unfold u. rewrite W. change (at_place (p_in (q_p q) ++ z) (ev_at r) = at_place (p_in (q_p q)) (ev_at r)). apply place_app. lia.
    - rewrite St. replace (NgxInterim.texts E) with (NgxInterim.texts (firstn m E) ++ NgxInterim.texts (skipn m E)) by (rewrite <- texts_app, firstn_skipn; reflexivity). rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  destruct Cut as (r1 & Cut). destruct (nth_error E m) as [x|] eqn:Ex.
  2: { exfalso. apply nth_error_None in Ex. rewrite skipn_all2 in Cut by exact Ex. cbn in Cut. apply app_eq_nil in Cut as (Z & _). rewrite Z in Lu. cbn in Lu. lia. }
  rewrite (cons_at _ _ _ Ex) in Cut. unfold NgxInterim.texts in Cut. cbn [map concat] in Cut. fold (NgxInterim.texts (skipn (S m) E)) in Cut. set (r2 := NgxInterim.texts (skipn (S m) E)) in *.
  pose proof (put_nth E 0 m x Ex) as Eu. cbn [Nat.add] in Eu.
  assert (Nn : ev_no r = t_no x). { rewrite (CR m r Er), Pre. pose proof (CU m _ Eu) as Q. cbn [ev_no] in Q. symmetry. exact Q. }
  assert (Ln : ev_no r < length (HB.b_log (p_back (q_p q)))) by (rewrite <- att_len; exact (co_att _ _ _ _ _ _ Co r (nth_error_In _ _ Er))).
  pose proof (answered _ _ _ _ _ _ _ _ _ _ _ _ m x Lo Ex) as An. unfold Taken_by in Tk. fold u in Tk.
  assert (Same : u = t_txt x /\ ev_fin r = t_fin x).
  { destruct (ev_fin r) eqn:Fr, (t_fin x) eqn:Fx.
    - split; [|reflexivity]. destruct Tk as (q11 & g & v & Eg & Rd). destruct An as (b & A & _). destruct (Lv _ _ _ A) as (d & r0 & Ed & Ok & Et & _). rewrite <- Nn in Ed. destruct (method_at _ _ Ed Ln) as (g' & Eg' & Me & Nc).
      rewrite Eg in Eg'. injection Eg' as <-. rewrite Me in Rd. rewrite Et in Cut |- *. destruct (reads1_same _ _ _ _ _ _ _ _ _ (reads1_app _ _ _ _ _ r1 Rd) (ngx_reads true (req_method d) r0 r2 Ok Nc) Cut) as (Q & _). exact Q.
    - exfalso. destruct Tk as (q11 & g & v & Eg & Rd). rewrite An in Cut. exact (reads100_not _ _ _ _ _ _ _ _ (reads_s100 r2) (reads1_app _ _ _ _ _ r1 Rd) (eq_sym Cut)).
    - exfalso. destruct Tk as (why & Rd). destruct An as (b & A & _). destruct (Lv _ _ _ A) as (d & r0 & Ed & Ok & Et & _). rewrite <- Nn in Ed. destruct (method_at _ _ Ed Ln) as (g' & Eg' & Me & Nc). rewrite Et in Cut.
      exact (reads100_not _ _ _ _ _ _ _ _ (reads100_any _ _ _ r1 Rd) (ngx_reads true (req_method d) r0 r2 Ok Nc) Cut).
    - split; [|reflexivity]. destruct Tk as (why & Rd). rewrite An in Cut |- *. destruct (reads100_same _ _ _ _ _ _ (reads100_any _ _ _ r1 Rd) (reads_s100 r2) Cut) as (Q & _). exact Q. }
  destruct Same as (Qt & Qf). rewrite Eu. f_equal. destruct r as [n0 f0 (a0, b0)]. cbn [ev_no ev_fin ev_at fst snd] in *. subst n0 f0 a0. f_equal. f_equal. rewrite <- Qt, Lu. lia.
Qed.
(** *** IV726 *)
Theorem matched : R = firstn (length R) U.
Proof.
  assert (X : forall m, m <= length R -> firstn m R = firstn m U); [|rewrite <- (firstn_all R) at 1; apply X; apply le_n].
  induction m as [|m IH]; intros L; [reflexivity|]. specialize (IH ltac:(lia)). destruct (nth_some R m ltac:(lia)) as (r & Er). rewrite (firstn_at _ _ _ Er), (firstn_at _ _ _ (one_event m r Er IH)), IH. reflexivity.
Qed.
(** What HAProxy read at a place is the text of that event of nginx. *)
Lemma read_text m r : nth_error R m = Some r -> exists te, nth_error E m = Some te /\ ev_no r = t_no te /\ ev_fin r = t_fin te /\ at_place (p_in (q_p q)) (ev_at r) = t_txt te.
Proof.
  intros Er. pose proof matched as M. rewrite M, nth_error_firstn in Er. destruct (m <? length R) eqn:Lm; [|discriminate Er].
  destruct (nth_some E m ltac:(rewrite <- (put_len E 0); exact (nth_lt _ _ _ Er))) as (te & Ete). pose proof (put_nth E 0 m te Ete) as Q. rewrite Er in Q. injection Q as ->. exists te. cbn [ev_no ev_fin ev_at]. split; [exact Ete|]. split; [reflexivity|]. split; [reflexivity|].
  pose proof I as (_ & _ & _ & T & _). destruct wire_all as (z & W). assert (Ir : In (Ev (t_no te) (t_fin te) (0 + length (NgxInterim.texts (firstn m E)), 0 + length (NgxInterim.texts (firstn m E)) + length (t_txt te))) R).
  { rewrite M. apply (nth_error_In _ m). rewrite nth_error_firstn, Lm. exact Er. }
  pose proof (run_le _ _ _ (tx_runR _ _ _ _ _ _ T) _ (in_map ev_at _ _ Ir)) as (_ & _ & Hi). pose proof (tx_pos _ _ _ _ _ _ T) as Lp. cbn [ev_at snd] in Hi. etransitivity; [symmetry; apply (place_app _ z); cbn [snd]; lia|]. rewrite <- W. unfold at_place. cbn [fst snd ev_at Nat.add].
  replace (NgxInterim.texts E) with (NgxInterim.texts (firstn m E) ++ NgxInterim.texts (skipn m E)) by (rewrite <- texts_app, firstn_skipn; reflexivity). rewrite skipn_app, skipn_all, Nat.sub_diag, (cons_at E m te Ete). rewrite skipn_O. cbn [app]. set (Z := skipn (S m) E). change (NgxInterim.texts (te :: Z)) with (t_txt te ++ NgxInterim.texts Z).
  replace (_ + _ - _) with (length (t_txt te)) by lia. rewrite firstn_app, firstn_all, Nat.sub_diag. apply app_nil_r.
Qed.
(** *** IV732: without the 100s, [Joint] *)
Lemma pin_is : p_in ph = NgxInterim.texts (tfin (firstn (length R) E)).
Proof.
  pose proof I as (_ & _ & _ & T & _). rewrite (tx_in _ _ _ _ _ _ T). destruct wire_all as (z & W). pose proof matched as M. rewrite put_firstn in M. rewrite M at 1.
  assert (Lp : length (NgxInterim.texts (firstn (length R) E)) <= length (p_in (q_p q))).
  { pose proof (tx_runR _ _ _ _ _ _ T) as Rr. pose proof (tx_pos _ _ _ _ _ _ T). enough (length (NgxInterim.texts (firstn (length R) E)) = p_pos (q_p q)) by lia. rewrite M in Rr.
    assert (Q : forall l0 a z0, Run a (map ev_at l0) z0 -> stop a l0 = z0). { intros l0. induction l0 as [|x l0 IH]; intros a z0 X; [exact X|]. cbn [map Run] in X. unfold stop. cbn [fold_left]. destruct (ev_at x) as (u, v). destruct X as (_ & _ & X). exact (IH _ _ X). }
    apply Q in Rr. rewrite put_stop in Rr. exact Rr. }
  assert (Sp : p_in (q_p q) = NgxInterim.texts (firstn (length R) E) ++ skipn (length (NgxInterim.texts (firstn (length R) E))) (p_in (q_p q))).
  { rewrite <- (firstn_skipn (length (NgxInterim.texts (firstn (length R) E))) (p_in (q_p q))) at 1. f_equal. transitivity (firstn (length (NgxInterim.texts (firstn (length R) E))) (NgxInterim.texts E)).
    - rewrite W, firstn_app. replace (length (NgxInterim.texts (firstn (length R) E)) - length (p_in (q_p q))) with 0 by lia. symmetry. apply app_nil_r.
    - replace (NgxInterim.texts E) with (NgxInterim.texts (firstn (length R) E) ++ NgxInterim.texts (skipn (length R) E)) by (rewrite <- texts_app, firstn_skipn; reflexivity). rewrite firstn_app, firstn_all, Nat.sub_diag. apply app_nil_r. }
  rewrite Sp. exact (put_fin_texts (firstn (length R) E) 0 [] _ eq_refl).
Qed.
Theorem projected : exists z, j_wire (i_j i) = p_in ph ++ z.
Proof.
  pose proof J as [_ _ _ _ _ _ _ _ _ _ _ Lo _ _ (z & Wi)]. pose proof I as (_ & _ & _ & T & _). pose proof (proj2 (octets _ _ _ _ _ _ _ _ _ _ _ _ Lo)) as Oc.
  assert (Lw : length (NgxInterim.texts (firstn (length R) E)) <= length (i_wire i)).
  { pose proof (tx_pos _ _ _ _ _ _ T). rewrite Wi, length_app. pose proof (tx_runR _ _ _ _ _ _ T) as Rr. pose proof matched as M. rewrite put_firstn in M. rewrite M in Rr.
    assert (Q : forall l0 a z0, Run a (map ev_at l0) z0 -> stop a l0 = z0). { intros l0. induction l0 as [|x l0 IH]; intros a z0 X; [exact X|]. cbn [map Run] in X. unfold stop. cbn [fold_left]. destruct (ev_at x) as (u, v). destruct X as (_ & _ & X). exact (IH _ _ X). }
    apply Q in Rr. rewrite put_stop in Rr. cbn in Rr. lia. }
  pose proof (finals_sent _ _ _ _ _ _ _ _ _ _ _ _ _ Lo Lw) as Lf. rewrite <- pin_is in Lf. exists (skipn (length (p_in ph)) (j_wire (i_j i))).
  assert (X : firstn (length (p_in ph)) (j_wire (i_j i)) = p_in ph); [|pose proof (firstn_skipn (length (p_in ph)) (j_wire (i_j i))) as Y; rewrite X in Y; symmetry; exact Y].
  transitivity (firstn (length (p_in ph)) (NgxInterim.texts (tfin E))).
  - rewrite Oc, firstn_app. replace (length (p_in ph) - length (j_wire (i_j i))) with 0 by lia. symmetry. apply app_nil_r.
  - rewrite pin_is. replace (tfin E) with (tfin (firstn (length R) E) ++ tfin (skipn (length R) E)) by (rewrite <- tfin_app, firstn_skipn; reflexivity). rewrite texts_app, firstn_app, firstn_all, Nat.sub_diag. apply app_nil_r.
Qed.
(** The final texts are those of the run [n] of [NgxClose]. *)
Lemma same_texts (P : nat -> bytes -> Prop) : (forall k u, P k u -> exists d r, nth_error ds k = Some d /\ nresp_ok r /\ bytes_eqb (req_method d) s_CONNECT = false /\ u = ngx_text (req_method d) r) ->
  forall A B0 k0, (forall k u, nth_error A k = Some u -> P (k0 + k) u) -> (forall k u, nth_error B0 k = Some u -> P (k0 + k) u) -> concat A = concat B0 -> A = B0.
Proof.
  intros HP. induction A as [|a A IH]; intros [|b B0] k0 PA PB Q; [reflexivity| | |].
  - exfalso. destruct (HP _ _ (PB 0 b eq_refl)) as (d & r & _ & _ & _ & ->). discriminate Q.
  - exfalso. destruct (HP _ _ (PA 0 a eq_refl)) as (d & r & _ & _ & _ & ->). discriminate Q.
  - destruct (HP _ _ (PA 0 a eq_refl)) as (d & r & Ed & Ok & Nc & Ea), (HP _ _ (PB 0 b eq_refl)) as (d' & r' & Ed' & Ok' & _ & Eb). rewrite Ed in Ed'. injection Ed' as <-. cbn [concat] in Q. rewrite Ea, Eb in Q.
    destruct (reads1_same _ _ _ _ _ _ _ _ _ (ngx_reads true (req_method d) r _ Ok Nc) (ngx_reads true (req_method d) r' _ Ok' Nc) Q) as (X & Y & _). f_equal; [congruence|].
    apply (IH B0 (S k0)); [intros k u E1; replace (S k0 + k) with (k0 + S k) by lia; exact (PA (S k) u E1)|intros k u E1; replace (S k0 + k) with (k0 + S k) by lia; exact (PB (S k) u E1)|exact Y].
Qed.
Variables (n : nst) (kn : bool) (an : list bool).
Hypotheses (Hn : crun as_read (length ds) (Ans ds) n kn an) (Hs : shown (i_j i) n) (L2 : length ds = 2).
Lemma log_two : 2 <= length (HB.b_log (p_back (q_p q))).
Proof. destruct (ngx_texts K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H) as (_ & X). rewrite back_is, <- (length_map HC.text). exact X. Qed.
Lemma ans_good k b u : Ans ds k b u -> exists d r, nth_error ds k = Some d /\ nresp_ok r /\ bytes_eqb (req_method d) s_CONNECT = false /\ u = ngx_text (req_method d) r.
Proof. intros (d & r & Ed & Ok & Eu & _). pose proof (nth_lt _ _ _ Ed). pose proof log_two. destruct (method_at k d Ed ltac:(lia)) as (_ & _ & _ & Nc). exists d, r. auto. Qed.
Theorem finals_are : map snd (n_gen n) = map t_txt (tfin E).
Proof.
  pose proof J as [_ _ _ _ _ _ _ _ _ _ _ Lo _ _ _]. pose proof (counted _ _ _ _ _ _ _ _ _ _ _ _ Lo) as Tc.
  apply (same_texts (fun k u => exists b, Ans ds k b u) (fun k u '(ex_intro _ b X) => ans_good k b u X) _ _ 0).
  - intros k u Eu. rewrite nth_error_map in Eu. destruct (nth_error (n_gen n) k) as [(sid, u')|] eqn:Eg; [|discriminate Eu]. injection Eu as <-. destruct (ann_says _ _ _ _ _ _ _ _ _ Hn Eg) as (_ & b & _ & X & _). exists b. exact X.
  - intros k u Eu. rewrite nth_error_map in Eu. destruct (nth_error (tfin E) k) as [x|] eqn:Ex; [|discriminate Eu]. injection Eu as <-. destruct (tfin_nth E Tc k x Ex) as (m & Em & Fx & <-).
    pose proof (answered _ _ _ _ _ _ _ _ _ _ _ _ m x Lo Em) as An. rewrite Fx in An. destruct An as (b & A & _). exists b. exact (Lv _ _ _ A).
  - pose proof (gen_octets _ _ _ (crun_n _ _ _ _ _ _ Hn)) as Go. rewrite Go. change (concat (map t_txt (tfin E))) with (NgxInterim.texts (tfin E)). rewrite (proj2 (octets _ _ _ _ _ _ _ _ _ _ _ _ Lo)).
    destruct Hs as (_ & -> & -> & _ & X). unfold pend. destruct (j_cur (i_j i)) as [ob|]; [destruct X as (_ & _ & _ & -> & _)|destruct X as (_ & _ & _ & _ & _ & ->)]; reflexivity.
Qed.
(** Behind a response after which nginx decided to close there is none, of
    either kind. *)
Theorem shut_up : ctl_end an = true -> exists l0 z, U = l0 ++ [z] /\ ev_fin z = true.
Proof.
  intros Ce. pose proof J as [_ _ _ _ _ _ _ _ _ _ _ Lo _ _ _]. pose proof (counted _ _ _ _ _ _ _ _ _ _ _ _ Lo) as Tc. pose proof (ann_len _ _ _ _ _ _ Hn) as Ln.
  assert (Ea : exists k, nth_error an k = Some false /\ S k = length an).
  { unfold ctl_end in Ce. destruct an as [|b a0] using rev_ind; [discriminate Ce|]. rewrite rev_app_distr in Ce. cbn in Ce. destruct b; [discriminate Ce|]. exists (length a0). rewrite length_app. split; [apply nth_new|cbn; lia]. }
  destruct Ea as (k & Ek & Lk). destruct (nth_some (n_gen n) k ltac:(lia)) as ((sid, u) & Eg). destruct (ann_says _ _ _ _ _ _ _ _ _ Hn Eg) as (k0 & b & Ek' & A & Hb). rewrite Ek in Ek'. injection Ek' as <-. specialize (Hb eq_refl). subst b.
  pose proof (map_nth_error snd _ _ Eg) as Eu. rewrite finals_are, nth_error_map in Eu. destruct (nth_error (tfin E) k) as [x|] eqn:Ex; [|discriminate Eu]. injection Eu as Eu. destruct (tfin_nth E Tc k x Ex) as (m & Em & Fx & Nx).
  pose proof (answered _ _ _ _ _ _ _ _ _ _ _ _ m x Lo Em) as An. rewrite Fx in An. destruct An as (b & A' & La). apply Lv in A'. rewrite Nx in A'. destruct (ans_good _ _ _ A) as (d & r1 & Ed & _ & Nc & _). destruct A as (d1 & r & Ed1 & Ok & Tu & Kr), A' as (d2 & r' & Ed2 & Ok' & Tu' & Kr').
  rewrite Ed in Ed1, Ed2. injection Ed1 as <-. injection Ed2 as <-. rewrite Eu, Tu in Tu'. pose proof (same_keep _ _ _ Ok Ok' Nc Tu') as Kk. assert (b = false) as -> by congruence. specialize (La eq_refl).
  assert (Sp : E = firstn m E ++ [x]). { rewrite <- (firstn_at _ _ _ Em), La. symmetry. apply firstn_all. }
  exists (put 0 (firstn m E)), (Ev (t_no x) (t_fin x) (0 + length (NgxInterim.texts (firstn m E)), 0 + length (NgxInterim.texts (firstn m E)) + length (t_txt x))). split; [|exact Fx].
  pose proof (put_nth E 0 m x Em) as Q. rewrite <- put_firstn, <- (firstn_at _ _ _ Q). symmetry. apply firstn_all2. rewrite put_len. lia.
Qed.
End Of.

(** A request is served in one way: no final response of HAProxy's own
    behind a relayed event of the same request.  [HccExpand.mixed_viol]
    says what HCC v1 does with the other case. *)
Definition Clean (W : list wev) : Prop := forall p p' e e' s, nth_error W p = Some (e, Some s) -> nth_error W p' = Some (e', None) -> ev_no e' <> ev_no e.
Lemma final_at (W : list wev) : forall p e s, nth_error W p = Some (e, s) -> ev_fin e = true -> nth_error (filter (fun x => ev_fin (fst x)) W) (length (finals (firstn p (evs W)))) = Some (e, s).
Proof.
  induction W as [|(a, b) W IH]; intros [|p] e s Q F; try discriminate Q.
  - injection Q as -> ->. cbn. rewrite F. reflexivity.
  - cbn [nth_error] in Q. specialize (IH p e s Q F). cbn [evs map fst firstn finals filter]. unfold finals, evs in IH. destruct (ev_fin a); exact IH.
Qed.
Lemma both_at {S T : Type} (P : S -> T -> Prop) l l' : Forall2 P l l' -> forall m x, nth_error l m = Some x -> exists y, nth_error l' m = Some y /\ P x y.
Proof. induction 1 as [|a b l l' A _ IH]; intros [|m] x Q; try discriminate Q; [injection Q as <-; exists b; auto|exact (IH m x Q)]. Qed.
Lemma ctl_false a : ctl_end a = true -> exists k, nth_error a k = Some false.
Proof. unfold ctl_end. destruct a as [|b a] using rev_ind; [discriminate|]. rewrite rev_app_distr. cbn. destruct b; [discriminate|]. intros _. exists (length a). apply nth_new. Qed.

(** The run without its 100s, with all of its numbers. *)
Theorem numbered_events qs us B F q l K0 i E rcv ph lg y av nm : IJoint qs us B F q l K0 i E rcv -> Inv K F q l ph lg y av nm ->
  Jt qs us B F ph K0 (i_j i) rcv lg /\ exists t n kn an ds, Numbering K Kq C kf cap IR BR V Call Disp PCall KR qs us B F ph (i_j i) rcv lg t y av n an ds /\
    crun as_read (length ds) (Ans ds) n kn an /\ shown (i_j i) n /\ length ds = 2 /\ (forall i0 b u, AnsL (j_lives (i_j i)) i0 b u -> Ans ds i0 b u).
Proof.
  intros J I. pose proof (unwired _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J I) as Un. pose proof I as ((_ & k & (Hr & Hl) & Re) & _).
  destruct (joined_at K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B F ph K0 (i_j i) rcv lg y k av nm Un Hr Re) as (t & n & kn & an & ds & H & Ef & Er & Ey & Hd & Hn & Sh & L & Lv & Wr).
  destruct (projected qs us B F q l K0 i E rcv J ph lg y av nm I t ds H Ey Hd Lv) as (z & Jw).
  split; [apply joint_unwired; split; [exact Un|eauto]|]. exists t, n, kn, an, ds. split; [|auto].
  pose proof Re as [_ _ _ _ _ _ _ _ (_ & _ & _ & Eb & _ & Ei & _)]. split; [|exists k; rewrite Ef; exact Hr|exact Hd|exists kn; exact Hn|exact (Wr z Jw)].
  split; [exact H|]. split; [exact Ef|]. split; [exact Er|]. split; [exact Eb|]. split; [exact Ei|]. split; [apply Sh|]. split; [exact (hrun_z _ _ _ _ _ _ _ Hr)|]. split; [exact Ey|exact Hl].
Qed.

(** The methods, as they are on the two connections. *)
Definition meth_in (w : list ((nat * nat) * request)) (k : nat) : bytes := match nth_error w k with Some (_, v) => req_method v | None => [] end.
Lemma texts_there qs us B F q l K0 i E rcv ds : IJoint qs us B F q l K0 i E rcv -> (forall i0 b u, AnsL (j_lives (i_j i)) i0 b u -> Ans ds i0 b u) -> forall x, In x E -> t_txt x <> [].
Proof.
  intros [_ _ _ _ _ _ _ _ _ _ _ Lo _ _ _] Lv x Ix. apply In_nth_error in Ix as (m & Em). pose proof (answered _ _ _ _ _ _ _ _ _ _ _ _ m x Lo Em) as An. destruct (t_fin x); [|rewrite An; exact s100_some].
  destruct An as (b & A & _). destruct (Lv _ _ _ A) as (d & g & _ & _ & -> & _). discriminate.
Qed.

(** *** IV732: every run without 100s, as one here *)
Lemma plain_hap F p lg : plog true K F p lg -> exists ic l, (forall a, ic a = []) /\ qlog K F (Q p ic) l /\ forall x, In x (evs (l_W l)) -> ev_fin x = true.
Proof.
  induction 1 as [|p p' lg0 _ (ic & l & E & R & A) S]; [exists (fun _ => []), l0; split; [reflexivity|]; split; [constructor|intros x []]|].
  exists (live p' ic), (base_l p p' l). split; [intros a; destruct (live_or p' ic a) as [->| ->]; auto|]. split; [apply QLBase; auto|].
  intros x Ix. unfold evs in Ix. cbn [base_l l_W] in Ix. rewrite map_app in Ix. apply in_app_iff in Ix as [Ix|Ix]; [exact (A x Ix)|]. destruct (_ =? _); [destruct Ix|]. destruct Ix as [<-|[]]. reflexivity.
Qed.
Lemma plain_ngx K0 j : jrun Q.conf_default V Call Disp PCall KR IR BR K0 j -> exists t E, ilog Q.conf_default V Call Disp PCall KR IR BR K0 Expects (I j t (j_wire j)) E /\ forall x, In x E -> t_fin x = true.
Proof.
  induction 1 as [|j j' _ (t & E & R & A) S]; [exists false, []; split; [constructor|intros x []]|]. destruct (wire_grows _ _ _ _ _ _ _ _ _ _ _ S) as (x & Ex). eexists _, _. split; [rewrite Ex; eapply ILBase; [exact R|exact S|exact Ex]|].
  intros z Iz. apply in_app_iff in Iz as [Iz|Iz]; [exact (A z Iz)|]. unfold head_of in Iz. repeat match type of Iz with In _ (match ?x with _ => _ end) => destruct x end; cbn [In] in Iz; try tauto; destruct Iz as [<-|[]]; reflexivity.
Qed.
Theorem plain_joint qs us B F p K0 j rcv lg : Jt qs us B F p K0 j rcv lg -> exists q l i E, IJoint qs us B F q l K0 i E rcv /\ q_p q = p /\ i_j i = j /\ i_wire i = j_wire j /\
  (forall x, In x (evs (l_W l)) -> ev_fin x = true) /\ forall x, In x E -> t_fin x = true.
Proof.
  intros [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15]. destruct (plain_hap _ _ _ A9) as (ic & l & _ & R1 & F1). destruct (plain_ngx _ _ A12) as (t & E & R2 & F2). exists (Q p ic), l, (I j t (j_wire j)), E. split; [split; assumption|auto].
Qed.
(** *** IV734: whose response a relayed event is

    Told from the two runs alone: nginx made the [s]-th event for its
    message [t_no te]; that message is the one that HAProxy forwarded for
    request [ev_no x]; and the client got it for that request. *)
Theorem relayed_for qs us B F q l K0 i E rcv p x s : IJoint qs us B F q l K0 i E rcv -> nth_error (l_W l) p = Some (x, Some s) ->
  exists te m, nth_error E s = Some te /\ t_fin te = ev_fin x /\ nth_error (HB.b_log (p_back (q_p q))) (t_no te) = Some m /\ Decided K F (ev_no x) (snd m) /\
    (if t_fin te then exists b, AnsL (j_lives (i_j i)) (t_no te) b (t_txt te) else t_txt te = s100 /\ at_place (p_out (q_p q)) (ev_at x) = s100).
Proof.
  intros J Ep. pose proof J as [_ _ _ _ _ _ _ _ Lh _ _ Lo _ _ _]. destruct (inv K F q l Lh) as (ph & lg & y & av & nm & I). destruct (numbered_events _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J I) as (_ & t & n & kn & an & ds & Nu0 & _ & _ & _ & Lv).
  destruct Nu0 as [(Hh & _ & _ & _ & _ & _ & _ & Ey & _) _ Hd _ _]. destruct (owner K F q l Lh) as (ns & Dn & _ & _ & Ow). destruct (Ow p x s Ep) as (r & Er & Fr & Wh).
  destruct (read_text qs us B F q l K0 i E rcv J ph lg y av nm I t ds Hh Ey Hd Lv s r Er) as (te & Ete & N1 & N2 & Tx). destruct (both_at _ _ _ Dn _ _ Wh) as (m & Em & D). exists te, m. rewrite <- N1, <- N2. split; [exact Ete|]. split; [exact Fr|]. split; [exact Em|]. split; [exact D|].
  pose proof (answered _ _ _ _ _ _ _ _ _ _ _ _ s te Lo Ete) as An. rewrite <- N2 in An. destruct (ev_fin r) eqn:Fe; [destruct An as (b & A & _); exists b; rewrite N1; exact A|]. split; [exact An|].
  destruct (text_of K F q l p x (Some s) Lh Ep ltac:(congruence)) as (m1 & r1 & why & Q & Er1 & _ & Rd & At). injection Q as <-. rewrite Er in Er1. injection Er1 as <-. rewrite Tx, An in Rd. rewrite At. exact (s100_why why Rd).
Qed.
(** *** IV733: the client

    It gets each event of a relayed response, and only by a final one does it
    leave a request.  It is given the octets and its own methods. *)
Theorem client_events qs us B F q l K0 i E rcv rp eof w more n : IJoint qs us B F q l K0 i E rcv -> p_out (q_p q) = w ++ more -> n <= length (l_W l) ->
  (forall p x s, p < n -> nth_error (l_W l) p = Some (x, s) -> s <> None /\ snd (ev_at x) <= length w) -> cl_events rp eof w n (map req_method qs) 0 0 = firstn n (evs (l_W l)).
Proof.
  intros J Ew Ln Al. pose proof J as [_ _ _ _ _ _ _ _ Lh _ _ _ _ _ _]. destruct (inv K F q l Lh) as (ph & lg & y & av & nm & I). destruct (numbered_events _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J I) as (_ & t & n0 & kn & an & ds & Nu0 & Hn & _ & L2 & _).
  destruct Nu0 as [(Hh & Efr & _ & _ & _ & _ & Rz & Ey & Hl) _ Hd _ Wi]. rewrite <- Efr in Rz. pose proof (crun_answers _ _ _ _ _ Hn) as Rn. pose proof I as (N & Sa & Co & T & _). pose proof (tx_runW _ _ _ _ _ _ T) as RW.
  assert (Le : length (firstn n (evs (l_W l))) = n) by (apply firstn_length_le; unfold evs; rewrite length_map; exact Ln). rewrite <- Le at 1.
  eapply cl_events_run.
  - rewrite <- firstn_map. exact (run_firstn _ _ _ n RW).
  - intros m x Em. cbn [Nat.add]. exact (counted_firstn _ n (co_W _ _ _ _ _ _ Co) m x Em).
  - intros x Ix. apply In_nth_error in Ix as (p & Ep). pose proof (nth_lt _ _ _ Ep) as Lp. rewrite Le in Lp. rewrite nth_error_firstn in Ep. rewrite (proj2 (Nat.ltb_lt _ _) Lp) in Ep. pose proof Ep as Ep'. apply evs_nth in Ep' as (s & Ex). destruct (Al p x s Lp Ex) as (Ns & Lw). split; [exact Lw|]. rewrite Nat.sub_0_r.
    destruct s as [s|]; [|destruct (Ns eq_refl)]. pose proof (run_le _ _ _ RW _ (in_map ev_at _ _ (nth_error_In _ _ Ep))) as (_ & Lt & _). rewrite (cut_place w (ev_at x) ltac:(lia) Lw). rewrite <- (place_app w more (ev_at x) Lw), <- Ew.
    destruct (relayed_for _ _ _ _ _ _ _ _ _ _ _ _ _ J Ex) as (te & m0 & _ & Fe & _ & _ & X). destruct (ev_fin x) eqn:Fx.
    + pose proof (final_at _ _ _ _ Ex Fx) as Q. rewrite <- (co_W _ _ _ _ _ _ Co p x Ep) in Q. destruct (both_at _ _ _ (tx_lg _ _ _ _ _ _ T) _ _ Q) as (b & Eb & Pl & Rb). cbn [fst snd] in Pl, Rb. rewrite <- Hl, nth_error_map in Eb. destruct (nth_error (y_wr y) (ev_no x)) as [wx|] eqn:Ewx; [|discriminate Eb]. injection Eb as <-.
      assert (Rl : exists k, Relayed y (ev_no x) k). { pose proof (proj2 Rb ltac:(discriminate)) as Tb. unfold wr_is in Tb. cbn [snd] in Tb. destruct (wr_from wx) as [(k, g)|] eqn:Ef; [|discriminate Tb]. exists k, wx, g. auto. }
      destruct Rl as (k & Rl). destruct (relayed_octets K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t Hh y (p_out ph) n0 ds Rz Ey Hd Rn Wi _ k Rl) as (xw & g & d & sid & r & ka & Exw & Eg & _ & _ & _ & Nc & Ok & _ & _ & _ & At).
      rewrite Ewx in Exw. injection Exw as <-. rewrite Pl. unfold wr_is. cbn [fst]. rewrite At.
      destruct (put_status ka (req_method g) (nr_why r) _ (value_out (req_method g) r Ok) (no_why _ Ok) (value_fits (req_method g) r Ok) Nc rp eof (skipn (snd (ev_at x)) w)) as (v & c & E1 & Sv & _).
      exists (req_method g), v, c. split; [exact (map_nth_error req_method _ _ Eg)|]. split; [exact E1|]. rewrite Sv. destruct (oo_code _ (value_out (req_method g) r Ok)) as (Hc & _). apply Nat.ltb_ge. apply Hc.
    + rewrite Fe in X. destruct X as (_ & ->). assert (Lq : ev_no x < length qs).
      { pose proof (co_src _ _ _ _ _ _ Co p x s Ex) as (r0 & _ & _ & Wh). rewrite (fa_who _ _ _ _ _ _ (facts K F _ ph lg y av nm N Sa)) in Wh. pose proof (z_run _ _ _ _ _ Rz) as Ry.
        pose proof (co_got _ (counts K _ _ (run_x code K _ y Ry))) as Fg. rewrite Forall_forall in Fg. pose proof (Fg _ (nth_error_In _ _ Wh)) as Lg.
        destruct (ngx_texts K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t Hh) as (_ & X2). unfold HapFwdObs.texts in X2. rewrite length_map in X2.
        pose proof (got_asked K Kq C kf cap IR BR V Call Disp PCall KR qs us B t Hh y Ry 2 (le_n 2) X2). lia. }
      destruct (nth_some qs _ Lq) as (g & Eg). destruct (s100_client rp eof (req_method g) (skipn (snd (ev_at x)) w)) as (v & c & E1 & Sv). exists (req_method g), v, c. split; [exact (map_nth_error req_method _ _ Eg)|]. split; [exact E1|]. rewrite Sv. reflexivity.
Qed.
Section Verdict.
Variables (qs : list request) (us : list bytes) (B : HapOct.octs) (F : HS1.exec K) (q : qst) (l : lst) (K0 : list Z) (i : ist) (E : list tev) (rcv : bytes) (r : HapOct.octs) (nw : option (HapDemux.dst K)) (vs : list request).
Hypotheses (J : IJoint qs us B F q l K0 i E rcv) (Re : Reading K Kq C kf cap qs us vs F r nw (i_j i)) (Cl : Clean (l_W l)).
Variables (ph : pst) (lg : list ((nat * nat) * bool)) (y : yst) (av : list bool) (nm : nat -> nat).
Hypothesis I : Inv K F q l ph lg y av nm.
Variables (t : hops K) (n : nst) (kn : bool) (an : list bool) (ds : list request).
Hypotheses (Nu0 : Numbering K Kq C kf cap IR BR V Call Disp PCall KR qs us B F ph (i_j i) rcv lg t y av n an ds) (Hn : crun as_read (length ds) (Ans ds) n kn an) (Hs : shown (i_j i) n) (L2 : length ds = 2)
  (Lv : forall i0 b u, AnsL (j_lives (i_j i)) i0 b u -> Ans ds i0 b u).
Hypothesis Jh : Jt qs us B F ph K0 (i_j i) rcv lg.
Variables (o : @iobs request) (e2 : @hop2 request) (c : nat) (cx : HFTargetUri.inbound) (w more : bytes) (Wu Wc Rc : list rview) (cd : nat).
Hypothesis Po : PObserved K qs us t y (p_out ph) n ds lg ph (i_j i) nw vs o e2 c cx w more Wu Wc Rc.
Hypothesis Cd : length (finals (firstn cd (evs (l_W l)))) = c.
Local Abbreviation U := (put 0 E).
Local Abbreviation f := (qv_of cx).
Local Abbreviation ups := (firstn (on_wire ph) (up_w K (t_front K t) (t_mid K t))).
Definition interim_obs : HCCv1.Observation :=
  merge (vm f o) (vm f (up e2)) (fq e2) Wc Rc Wu (map (rd_view y) (y_rd y)) (ctl_end av) (ctl_end an) U (length (l_R l)) (l_W l) cd (meth_in (client_all qs us vs)) (meth_in ups).

Lemma tie_hops : Hp qs us B t. Proof. exact (proj1 (nu_ties _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Nu0)). Qed.
Lemma mid_y : y_x y = t_mid K t. Proof. destruct (nu_ties _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Nu0) as (_ & _ & _ & _ & _ & _ & _ & Ey & _). exact Ey. Qed.
Lemma holds_ds : NgxReads.Holds K t ds. Proof. exact (nu_holds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Nu0). Qed.
Lemma read_front : l_R l = firstn (length (l_R l)) U.
Proof. exact (matched qs us B F q l K0 i E rcv J ph lg y av nm I t ds tie_hops mid_y holds_ds Lv). Qed.
Lemma same_shape : Shape (y_att y) U (length (l_R l)) (l_W l).
Proof.
  pose proof I as (N & Sa & Co & T & _). pose proof J as [_ _ _ _ _ _ _ _ Lh _ _ Lo _ _ _]. pose proof (facts K F _ ph lg y av nm N Sa) as Fa. pose proof read_front as M. split.
  - exact (put_counted E 0 (counted _ _ _ _ _ _ _ _ _ _ _ _ Lo)).
  - exact (co_W _ _ _ _ _ _ Co).
  - intros p e s Ep. destruct (co_src _ _ _ _ _ _ Co p e s Ep) as (r0 & Er & X). exists r0. split; [rewrite <- M; exact Er|exact X].
  - intros p p' e e' s s'. exact (ordered K F q l p p' e e' s s' Lh).
  - intros p e s s' r0 r' Ep Er Er' En Ls. destruct (co_src _ _ _ _ _ _ Co p e s Ep) as (r1 & Er1 & _). assert (r1 = r0) as ->.
    { rewrite M in Er1. rewrite nth_error_firstn in Er1. destruct (s <? length (l_R l)); [congruence|discriminate Er1]. }
    refine (none_lost K F q l p e s s' r0 r' Lh Ep Er1 _ En Ls). rewrite M, nth_error_firstn. pose proof (nth_lt _ _ _ Er1). destruct (Nat.ltb_spec s' (length (l_R l))); [exact Er'|lia].
  - exact Cl.
  - exact (co_nd _ _ _ _ _ _ Co).
Qed.
Lemma who_mid : y_att y = x_who (t_mid K t).
Proof. pose proof I as (N & Sa & _). rewrite (fa_who _ _ _ _ _ _ (facts K F _ ph lg y av nm N Sa)), mid_y. reflexivity. Qed.
Lemma lg_len : length lg = length (y_wr y).
Proof. destruct (nu_ties _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Nu0) as (_ & _ & _ & _ & _ & _ & _ & _ & <-). apply length_map. Qed.
Lemma ry : yrun code K F y.
Proof. destruct (nu_ties _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Nu0) as (_ & _ & _ & _ & _ & _ & Rz & _). exact (z_run _ _ _ _ _ Rz). Qed.
Lemma relay_same p e s r0 : nth_error (l_W l) p = Some (e, Some s) -> nth_error U s = Some r0 -> ev_fin e = true -> In ((0, ev_no e), 0, (ev_no r0, 0)) (fr4 y).
Proof.
  intros Ep Er Fe. pose proof I as (N & Sa & Co & T & _). pose proof (final_at _ _ _ _ Ep Fe) as Q. rewrite <- (co_W _ _ _ _ _ _ Co p e ltac:(apply evs_nth; eauto)) in Q.
  assert (X : exists b, nth_error lg (ev_no e) = Some b /\ snd b = true).
  { destruct (both_at _ _ _ (tx_lg _ _ _ _ _ _ T) _ _ Q) as (b & Eb & _ & A). exists b. split; [exact Eb|]. apply A. discriminate. }
  destruct X as (b & Eb & Tb). destruct (nu_ties _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Nu0) as (_ & _ & _ & _ & _ & _ & _ & _ & Hl). rewrite <- Hl, nth_error_map in Eb. destruct (nth_error (y_wr y) (ev_no e)) as [x|] eqn:Ex; [|discriminate Eb]. injection Eb as <-.
  unfold wr_is in Tb. cbn [snd] in Tb. destruct (wr_from x) as [(m, g)|] eqn:Ef; [|discriminate Tb]. assert (Rl : Relayed y (ev_no e) m) by (exists x, g; auto).
  destruct (sh_src _ _ _ _ same_shape p e s Ep) as (r1 & Er1 & _ & Wh). assert (r1 = r0) as ->. { rewrite nth_error_firstn in Er1. destruct (s <? length (l_R l)); [congruence|discriminate Er1]. }
  pose proof (relay_numbers code K F y (ev_no e) m eq_refl eq_refl ry Rl) as Rn. unfold fwds in Rn. apply entries_in in Rn as (_ & Rn). rewrite mid_y, <- who_mid in Rn.
  assert (m = ev_no r0) as ->. { pose proof (co_nd _ _ _ _ _ _ Co) as Nd. rewrite NoDup_nth_error in Nd. apply Nd; [exact (nth_lt _ _ _ Rn)|congruence]. }
  apply (fr4_in y). split; [reflexivity|]. split; [reflexivity|]. apply (rel_relayed K F y ry). split; [reflexivity|exact Rl].
Qed.
Local Ltac tie := destruct (nu_ties _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Nu0) as (Hh & Efr & Erc & Exb & Exi & Ewi & Rz & Ey & Hl).
Lemma back_same : HO.x_back (t_mid K t) = p_back ph.
Proof. tie. rewrite <- Ey. exact Exb. Qed.
Lemma on_wire_ok : 2 <= on_wire ph <= length (HB.b_log (x_back (t_mid K t))).
Proof. rewrite back_same. eapply kernel_begun; try eassumption; [exact tie_hops|exact back_same]. Qed.
Lemma ups_len : length ups = on_wire ph.
Proof. eapply sent_len; [exact tie_hops|apply on_wire_ok|apply on_wire_ok]. Qed.
Lemma ups_entry k : k < on_wire ph -> exists i0 x g a, HapFwdObs.Entry K Kq C cap qs (t_front K t) (t_mid K t) k i0 x g a /\ nth_error ups k = Some (place (HapFwdObs.texts (t_mid K t)) k, a).
Proof.
  intros L. pose proof on_wire_ok as (_ & Lo). assert (Lk : k < length (HB.b_log (HO.x_back (t_mid K t)))) by (eapply Nat.lt_le_trans; eassumption).
  destruct (ents_ K Kok Kq C kf cap OK QOK IO HR Hcap IR BR V Call Disp PCall KR qs us B t tie_hops k Lk) as (i0 & x & g & a & En). exists i0, x, g, a. split; [exact En|]. exact (ups_at K Kq C cap qs t (on_wire ph) k _ _ _ _ L En).
Qed.
Lemma client_no x : In x (evs (l_W l)) -> ev_no x < length qs.
Proof.
  intros Ix. apply In_nth_error in Ix as (p & Ep). pose proof I as (N & Sa & Co & T & _). pose proof on_wire_ok as (O1 & O2). tie. assert (Ry : yrun code K (t_front K t) y) by (rewrite Efr; exact ry).
  pose proof (got_asked K Kq C kf cap IR BR V Call Disp PCall KR qs us B t Hh y Ry (on_wire ph) O1 O2) as Ga. destruct (ev_fin x) eqn:Fx.
  - pose proof (proj2 (counted_below _ (co_W _ _ _ _ _ _ Co) p x Ep) Fx) as Lx. rewrite (tx_nW _ _ _ _ _ _ T), lg_len in Lx. pose proof (wt_le _ (writes code K _ y eq_refl Ry)) as Le. rewrite (na_len _ (names code K _ y Ry)) in Le. lia.
  - apply evs_nth in Ep as (s & Ep). destruct (tx_100 _ _ _ _ _ _ T p x s Ep Fx) as (m & _ & _ & -> & _). destruct (co_src _ _ _ _ _ _ Co p x m Ep) as (r0 & _ & _ & Wh). rewrite who_mid, <- Ey in Wh.
    pose proof (co_got _ (counts K _ _ (run_x code K _ y Ry))) as Fg. rewrite Forall_forall in Fg. pose proof (Fg _ (nth_error_In _ _ Wh)). lia.
Qed.
Lemma lives_two : length (j_lives (i_j i)) = 2. Proof. destruct J. assumption. Qed.
(** A 100 of nginx is for a request that nginx has, or for the one that it
    still reads; then a reading is in progress. *)
Lemma server_no x : In x U -> ev_no x < 2 \/ ev_no x = 2 /\ exists sp, NgxPartial.ngx_ip (i_j i) = Some sp.
Proof.
  intros Ix. pose proof J as [_ _ _ _ _ _ _ _ _ _ _ Lo _ _ _]. apply In_nth_error in Ix as (m & Em). destruct (nth_some E m ltac:(rewrite <- (put_len E 0); exact (nth_lt _ _ _ Em))) as (te & Ete). rewrite (put_nth E 0 m te Ete) in Em. injection Em as <-. cbn [ev_no].
  destruct (t_fin te) eqn:Fe.
  - left. pose proof (put_nth E 0 m te Ete) as Q. pose proof (proj2 (counted_below _ (put_counted E 0 (counted _ _ _ _ _ _ _ _ _ _ _ _ Lo)) m _ Q) Fe) as X. cbn [ev_no] in X. rewrite fins_put in X.
    pose proof (finals_are qs us B F q l K0 i E rcv J ph lg y av nm I t ds tie_hops mid_y holds_ds Lv n kn an Hn Hs L2) as Fi. apply (f_equal (@length _)) in Fi. rewrite !length_map in Fi. pose proof (gen_bound _ _ _ (crun_n _ _ _ _ _ _ Hn)). lia.
  - pose proof lives_two as L0. destruct (unread _ _ _ _ _ _ _ _ _ _ _ _ te Lo (nth_error_In _ _ Ete) Fe ltac:(lia)) as (X & Y). rewrite L0 in X, Y. destruct (Nat.eq_dec (t_no te) 2) as [Q|Q]; [right|left; lia]. split; [exact Q|].
    destruct (Y Q) as (ob & Eo & Lf & Hd0). destruct (NgxPartial.ngx_ip (i_j i)) as [sp|] eqn:Ei; [eauto|exfalso]. revert Ei. eapply server_handed; try eassumption; [exact (re_going _ _ _ _ _ _ _ _ _ _ _ _ Re)|exact tie_hops|exact back_same].
Qed.
Lemma server_there sp : NgxPartial.ngx_ip (i_j i) = Some sp -> 2 < on_wire ph /\ fst sp = fst (place (HapFwdObs.texts (t_mid K t)) 2).
Proof.
  intros Ei. assert (X : exists u, nth_error (HapFwdObs.texts (t_mid K t)) 2 = Some u /\ fst sp = fst (place (HapFwdObs.texts (t_mid K t)) 2) /\ fst sp < snd sp /\ snd sp <= snd (place (HapFwdObs.texts (t_mid K t)) 2) /\ snd sp <= length rcv /\ 2 < on_wire ph).
  { eapply server_place; try eassumption; [exact (re_going _ _ _ _ _ _ _ _ _ _ _ _ Re)|exact tie_hops|exact back_same]. }
  destruct X as (_ & _ & X & _ & _ & _ & Y). auto.
Qed.
Lemma vm_method (w0 : list ((nat * nat) * request)) k sp v : nth_error (map (vm1 f) w0) k = Some (sp, v) -> exists v0, nth_error w0 k = Some (sp, v0) /\ qm v = Some (req_method v0).
Proof. intros Q. apply vm_nth in Q as (v0 & Q & ->). exists v0. auto. Qed.
Lemma meth_at (w0 : list ((nat * nat) * request)) k sp v : nth_error w0 k = Some (sp, v) -> meth_in w0 k = req_method v.
Proof. intros Q. unfold meth_in. rewrite Q. reflexivity. Qed.
(** *** IV736, IV737: the verdict *)
Theorem interim_verdict : HCCv1.WF interim_obs /\ HCCv1.Consistent interim_obs /\ (Full lg /\ All_ident vs cx -> HCCv1.Safe interim_obs).
Proof.
  destruct (partial_verdict K Kok Kq C kf cap OK QOK IO HR HS Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B F ph K0 (i_j i) rcv lg r nw vs Jh Re t y av n an ds o e2 c cx w more Wu Wc Rc Nu0 Po) as (Wf & Cs & Sf & _).
  pose proof Po as (Se & Sn & _ & _ & _ & Vu & Vc & Vr & P1 & P2). pose proof I as (N & Sa & Co & T & Sh). pose proof J as [_ _ _ _ _ _ _ _ Lh _ _ Lo _ _ _]. pose proof on_wire_ok as (O1 & O2). pose proof tie_hops as Hh. pose proof mid_y as Ey. pose proof holds_ds as Hd.
  destruct (nu_ties _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Nu0) as (_ & Efr & _ & _ & _ & _ & Rz & _ & _). rewrite <- Efr in Rz. pose proof (crun_answers _ _ _ _ _ Hn) as Rn.
  pose proof (nu_wire _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Nu0) as Wi.
  pose proof (finals_are qs us B F q l K0 i E rcv J ph lg y av nm I t ds Hh Ey Hd Lv n kn an Hn Hs L2) as Fi. apply (f_equal (@length _)) in Fi. rewrite !length_map in Fi.
  pose proof lg_len as Lg. pose proof (tx_nW _ _ _ _ _ _ T) as NW. pose proof (tx_nR _ _ _ _ _ _ T) as NR.
  assert (Le : length (y_rd y) <= length (places (map snd (made n)))) by (eapply rd_len; eassumption).
  assert (G : HCCv1.WF interim_obs /\ HCCv1.Consistent interim_obs /\ (HCCv1.Complete (hcc_ctl y av n an o e2 c cx Wu Wc Rc) -> HCCv1.Safe interim_obs)).
  { refine (merged (vm f o) (vm f (up e2)) (fq e2) (fr4 y) (own_answers y) (statuses y) (map wr_at (y_wr y)) (places (map snd (made n))) c (length (y_rd y)) Wc Rc Wu (map (rd_view y) (y_rd y)) (ctl_end av) (ctl_end an)
      Wf Cs _ _ _ _ _ _ _ _ (y_att y) U (length (l_R l)) (l_W l) cd (meth_in (client_all qs us vs)) (meth_in ups) same_shape _ _ _ _ _ _ _ _ (map (vm1 f) (client_all qs us vs)) (map (vm1 f) ups) _ _ _ _ _ _ _ _ _ _ _ _).
    - change (ig o = made_for (map wr_at (y_wr y))). eapply ig_cl; eassumption.
    - exact (sn_took _ _ _ _ _ Sn).
    - change (ig (up e2) = made_for (places (map snd (made n)))). eapply ig_up; eassumption.
    - change (ic (up e2) = taken_as (firstn (length (y_rd y)) (places (map snd (made n))))). eapply ic_up; eassumption.
    - rewrite length_map. exact (proj1 Vc).
    - exact (proj1 Vr).
    - rewrite places_len. exact (proj1 Vu).
    - rewrite length_map, firstn_length_le by exact Le. reflexivity.
    - rewrite NW, length_map. exact Lg.
    - rewrite Cd, length_firstn, length_map, <- Lg, <- NW. pose proof (finals_more (evs (l_W l)) cd (Nat.max cd (length (evs (l_W l)))) ltac:(lia)) as X. rewrite (firstn_all2 (n := Nat.max _ _)) in X by lia. lia.
    - rewrite fins_put, places_len, made_texts, length_map. symmetry. exact Fi.
    - rewrite <- read_front, NR, firstn_length_le by exact Le. reflexivity.
    - intros Q. destruct (ctl_false _ Q) as (k & Ek). destruct (Sh k Ek) as (W0 & x & EW & Fx). exists (evs W0), (fst x). rewrite EW. unfold evs. rewrite map_app. auto.
    - intros Q. exact (shut_up qs us B F q l K0 i E rcv J ph lg y av nm I t ds Hh Ey Hd Lv n kn an Hn Hs L2 Q).
    - exact (run_seq _ _ _ (tx_runW _ _ _ _ _ _ T)).
    - refine (run_seq _ _ _ (put_run E 0 _)). exact (texts_there qs us B F q l K0 i E rcv ds J Lv).
    - cbn [vm iw]. rewrite (se_wrote _ _ _ _ _ _ _ _ _ Se). reflexivity.
    - cbn [vm iw]. rewrite (se_sent _ _ _ _ _ _ _ _ _ Se). reflexivity.
    - intros x Ix. rewrite length_map. pose proof (client_no x Ix) as Lx. destruct (nth_some qs _ Lx) as (g & Eg). exact (nth_lt _ _ _ (client_all_nth qs us vs _ _ Eg)).
    - intros x Ix. rewrite length_map, ups_len. destruct (server_no x Ix) as [X|(-> & sp & Ei)]; [lia|]. exact (proj1 (server_there sp Ei)).
    - intros k i0 Wh Lk. rewrite length_map, ups_len in Lk. rewrite (se_fwd _ _ _ _ _ _ _ _ _ Se). apply (noted_in (t_mid K t) (on_wire ph) (on_wire ph) O2 O2). rewrite <- who_mid. auto.
    - intros x sp v Ix Ev. rewrite <- read_front in Ix. assert (Iu : In x U) by (rewrite read_front in Ix; rewrite <- (firstn_skipn (length (l_R l)) U); apply in_or_app; left; exact Ix).
      apply vm_method in Ev as (v0 & Ev & _). assert (Li : length (ngx_ir K t ds) = 2).
      { unfold ngx_ir. rewrite length_combine, L2. destruct (ngx_texts K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t Hh) as (-> & _). reflexivity. }
      unfold RHop3.Proc. cbn [vm ir ip]. rewrite (se_took _ _ _ _ _ _ _ _ _ Se), length_map, Li, P2. destruct (server_no x Iu) as [X|(X & sp' & Ei)].
      + left. destruct (nth_some (ngx_ir K t ds) (ev_no x) ltac:(lia)) as ((sp1 & v1) & E1). destruct (ngx_read K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t Hh ds _ _ _ Hd E1) as (_ & Es & _).
        destruct (ups_entry (ev_no x) ltac:(lia)) as (_ & _ & _ & a & _ & Eu). rewrite Ev in Eu. injection Eu as -> _. rewrite <- Es. eexists. rewrite nth_error_map, E1. reflexivity.
      + right. split; [exact X|]. exists sp'. split; [exact Ei|]. destruct (server_there sp' Ei) as (L3 & Q). destruct (ups_entry (ev_no x) ltac:(lia)) as (_ & _ & _ & a & _ & Eu). rewrite Ev in Eu. injection Eu as -> _. rewrite X. exact Q.
    - intros k sp v Ev. apply vm_method in Ev as (v0 & Ev & ->). assert (Lk : k < length qs).
      { pose proof (nth_lt _ _ _ Ev) as Q. rewrite (se_read _ _ _ _ _ _ _ _ _ Se) in Q. destruct Hh. erewrite hap_ir_len in Q; eassumption. }
      destruct (nth_some qs k Lk) as (g & Eg). assert (X : exists sp0 v1, nth_error (ir o) k = Some (sp0, v1) /\ req_method v1 = req_method g) by (eapply ir_method; eassumption). destruct X as (sp0 & v1 & Ev' & M). rewrite Ev in Ev'. injection Ev' as <- <-.
      rewrite (meth_at _ _ _ _ (client_all_nth qs us vs _ _ Eg)), M. intros a b Qa Qb. congruence.
    - intros k sp v Ev. apply vm_method in Ev as (v0 & Ev & ->). rewrite (meth_at _ _ _ _ Ev). intros a b Qa Qb. congruence.
    - intros k sp v Ev. apply vm_method in Ev as (v0 & Ev & ->). rewrite (se_took _ _ _ _ _ _ _ _ _ Se) in Ev. unfold ngx_ir in Ev. rewrite nth_combine in Ev. destruct (nth_error (ngx_places (t_ngx K t)) k); [|discriminate Ev]. destruct (nth_error ds k) as [d|] eqn:Ed; [|discriminate Ev]. injection Ev as _ <-.
      destruct (ups_entry k ltac:(pose proof (nth_lt _ _ _ Ed); lia)) as (_ & _ & _ & a & _ & Eu). rewrite (meth_at _ _ _ _ Eu). assert (M : req_method d = req_method a) by (eapply up_method; eassumption). rewrite M. intros a0 b Qa Qb. congruence.
    - intros k sp v Ev. apply vm_method in Ev as (v0 & Ev & ->). rewrite (meth_at _ _ _ _ Ev). intros a b Qa Qb. congruence.
    - intros k i0 Wh Lk. rewrite length_map, ups_len in Lk. destruct (ups_entry k Lk) as (i1 & x & g & a & [_ En Eg _ Sr] & Eu). rewrite <- who_mid, Wh in En. injection En as <-. rewrite (meth_at _ _ _ _ Eu), (meth_at _ _ _ _ (client_all_nth qs us vs _ _ Eg)).
      apply HapForward.fc_method. eapply source_corr; eassumption.
    - exact relay_same. }
  destruct G as (G1 & G2 & G3). split; [exact G1|]. split; [exact G2|]. intros A. apply G3. apply Sf in A. exact (proj1 (proj2 A)).
Qed.
End Verdict.

(** All finals relayed: said on the events themselves; and then no request
    is served in two ways. *)
Lemma full_events qs us B F q l K0 i E rcv ph lg y av nm : IJoint qs us B F q l K0 i E rcv -> Inv K F q l ph lg y av nm -> (Full lg <-> forall x s, In (x, s) (l_W l) -> s <> None).
Proof.
  intros J (_ & _ & _ & T & _). pose proof J as [_ _ _ _ _ _ _ _ Lh _ _ _ _ _ _]. pose proof (tx_lg _ _ _ _ _ _ T) as A. split.
  - intros Fu x s Ix. destruct (ev_fin x) eqn:Fx.
    + assert (If : In (x, s) (filter (fun x => ev_fin (fst x)) (l_W l))) by (apply filter_In; auto). apply In_nth_error in If as (m & Em). destruct (both_at _ _ _ A _ _ Em) as (b & Eb & _ & Q). apply Q. unfold Full in Fu. rewrite Forall_forall in Fu. exact (Fu b (nth_error_In _ _ Eb)).
    + apply In_nth_error in Ix as (p & Ep). destruct (text_of K F q l p x s Lh Ep Fx) as (m & _ & _ & -> & _). discriminate.
  - intros Al. assert (G : forall x, In x (filter (fun x => ev_fin (fst x)) (l_W l)) -> snd x <> None) by (intros (x, s) Ix; apply filter_In in Ix as (Ix & _); exact (Al x s Ix)). clear - A G. unfold Full. induction A as [|x b l0 l1 (_ & Q) A IH]; constructor; [apply Q, G; left; reflexivity|apply IH; intros z Iz; apply G; right; exact Iz].
Qed.
Lemma relayed_clean (W : list wev) : (forall x s, In (x, s) W -> s <> None) -> Clean W.
Proof. intros Al p p' e e' s _ E'. destruct (Al e' None (nth_error_In _ _ E') eq_refl). Qed.

(** *** The main theorem

    [w]: what the client has received; [cd] events of it are read.  Everything
    is relayed.  There is an observation of the run with all of its events:
    the places of [obs5] are those of the runs, [ip] on both sides is what
    the states say, and the verdict is by the targets alone. *)
Definition Arrived (q : qst) (l : lst) (w : bytes) (cd : nat) : Prop := (exists more, p_out (q_p q) = w ++ more) /\ cd <= length (l_W l) /\ forall p x, p < cd -> nth_error (evs (l_W l)) p = Some x -> snd (ev_at x) <= length w.
Theorem interim_observed_at qs us B F q l K0 i E rcv r nw vs cx w cd : IJoint qs us B F q l K0 i E rcv -> Reading K Kq C kf cap qs us vs F r nw (i_j i) -> Forall (Dom cx) qs ->
  (forall x s, In (x, s) (l_W l) -> s <> None) -> Arrived q l w cd ->
  exists o u fqs Wc Rc Wu Ru b1 b2 mc mu, let e := merge o u fqs Wc Rc Wu Ru b1 b2 (put 0 E) (length (l_R l)) (l_W l) cd mc mu in
    HCCv1.WF e /\ HCCv1.Consistent e /\ (All_ident vs cx -> HCCv1.Safe e) /\
    ip o = HapPartial.hap_ip K F nw /\ ip u = NgxPartial.ngx_ip (i_j i) /\ (forall rp eof, cl_events rp eof w cd (map req_method qs) 0 0 = firstn cd (evs (l_W l))) /\
    (let ts := map HC.text (HB.b_log (p_back (q_p q))) in map fst (ir u) = [place ts 0; place ts 1]).
Proof.
  intros J Re Dq Al ((more & Ew) & Ln & Ar). pose proof J as [_ _ _ _ _ _ _ _ Lh _ _ _ _ _ _]. destruct (inv K F q l Lh) as (ph & lg & y & av & nm & I). destruct (numbered_events _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J I) as (Jh & t & n & kn & an & ds & Nu0 & Hn & Hs & L2 & Lv).
  pose proof (proj2 (full_events _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J I) Al) as Fu. pose proof I as (N & Sa & Co & T & _).
  set (c := length (finals (firstn cd (evs (l_W l))))).
  assert (Lc : c <= length lg). { rewrite <- (tx_nW _ _ _ _ _ _ T). unfold c. pose proof (finals_more (evs (l_W l)) cd (Nat.max cd (length (evs (l_W l)))) ltac:(lia)) as X. rewrite (firstn_all2 (n := Nat.max _ _)) in X by lia. exact X. }
  destruct (partial_exists K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B F ph (i_j i) rcv lg r nw vs Re t y av n an ds c cx (p_out ph) [] Nu0 Dq (eq_sym (app_nil_r _)) Lc) as (o & e2 & Wu & Wc & Rc & Po & _).
  - unfold Full in *. rewrite Forall_forall in *. intros b Ib. apply Fu. rewrite <- (firstn_skipn c lg). apply in_or_app. left. exact Ib.
  - intros j p Ep. destruct (nu_ties _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Nu0) as (_ & _ & _ & _ & _ & _ & Rz & _ & Hl). rewrite <- (log_places _ _ Hl) in Ep. rewrite nth_error_firstn in Ep. destruct (j <? c); [|discriminate Ep].
    rewrite (z_len _ _ _ _ _ Rz). exact (proj2 (proj2 (run_le _ _ _ (pl_out _ (places_ok _ _ _ _ (z_run _ _ _ _ _ Rz))) _ (nth_error_In _ _ Ep)))).
  - destruct (interim_verdict qs us B F q l K0 i E rcv r nw vs J Re (relayed_clean _ Al) ph lg y av nm I t n kn an ds Nu0 Hn Hs L2 Lv Jh o e2 c cx (p_out ph) [] Wu Wc Rc cd Po eq_refl) as (V1 & V2 & V3).
    destruct (nu_ties _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Nu0) as (Hh & Efr & _ & _ & _ & _ & _ & Ey & _). destruct Po as (Se & _ & _ & _ & _ & _ & _ & _ & P1 & P2). rewrite Efr in P1.
    exists (vm (qv_of cx) o), (vm (qv_of cx) (up e2)), (fq e2), Wc, Rc, Wu, (map (rd_view y) (y_rd y)), (ctl_end av), (ctl_end an), (meth_in (client_all qs us vs)), (meth_in (firstn (on_wire ph) (up_w K (t_front K t) (t_mid K t)))).
    split; [exact V1|]. split; [exact V2|]. split; [intros A; exact (V3 (conj Fu A))|]. split; [exact P1|]. split; [exact P2|]. split.
    2: { cbv zeta. pose proof (back_is F q l ph lg y av nm I t Ey) as Bk. destruct (ngx_texts K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t Hh) as (Tp & _). unfold HapFwdObs.texts in Tp. rewrite <- Bk in Tp. rewrite <- Tp.
         cbn [vm ir]. rewrite (se_took _ _ _ _ _ _ _ _ _ Se). unfold ngx_ir. rewrite map_map. change (map fst (combine (ngx_places (t_ngx K t)) ds) = ngx_places (t_ngx K t)). apply map_fst_combine. rewrite Tp, L2. reflexivity. }
    intros rp eof. eapply client_events; [exact J|exact Ew|exact Ln|].
    intros p x s Lp Ex. split; [exact (Al x s (nth_error_In _ _ Ex))|]. apply (Ar p x Lp). apply evs_nth. eauto.
Qed.
Theorem interim_observed qs us B F q l K0 i E rcv r nw vs cx w cd : IJoint qs us B F q l K0 i E rcv -> Reading K Kq C kf cap qs us vs F r nw (i_j i) -> Forall (Dom cx) qs ->
  (forall x s, In (x, s) (l_W l) -> s <> None) -> Arrived q l w cd ->
  exists o u fqs Wc Rc Wu Ru b1 b2 mc mu, let e := merge o u fqs Wc Rc Wu Ru b1 b2 (put 0 E) (length (l_R l)) (l_W l) cd mc mu in
    HCCv1.WF e /\ HCCv1.Consistent e /\ (All_ident vs cx -> HCCv1.Safe e) /\
    ip o = HapPartial.hap_ip K F nw /\ ip u = NgxPartial.ngx_ip (i_j i) /\ (forall rp eof, cl_events rp eof w cd (map req_method qs) 0 0 = firstn cd (evs (l_W l))).
Proof.
  intros J Re Dq Al Ar. destruct (interim_observed_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J Re Dq Al Ar) as (o & u & fqs & Wc & Rc & Wu & Ru & b1 & b2 & mc & mu & V1 & V2 & V3 & V4 & V5 & V6 & _).
  exists o, u, fqs, Wc, Rc, Wu, Ru, b1, b2, mc, mu. cbv zeta. auto 10.
Qed.
End MAIN.
