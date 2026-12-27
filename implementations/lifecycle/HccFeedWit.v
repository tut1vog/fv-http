(** * IV767, IV768: a body that is sent only after a 100 came through

    One client connection carries a POST without an expectation and then a
    POST with "Expect: 100-continue".  The client [Waits]: it sends the body
    of the second only when a "100 Continue" stands behind the first response
    in HAProxy's output ([out_of]).  There is no step for the way to the
    client or for its reading of the 100 (IV-O417): "HAProxy has put it out",
    "the client has it" and "the client acts on it" are one moment here.
    [waits_run] is one run of client, HAProxy and nginx in time
    ([HccFeed.grun]) with four moments in it:

    - [g1] (IV767): HAProxy has written the second header section on, and
      nginx has read it.  Neither has an octet of the body: the client has
      not sent any;
    - [g2] (IV768): HAProxy has put the 100 of nginx out to the client.
      Still no octet of the body was sent;
    - [g3]: the client sends the body;
    - [g4]: HAProxy has written it behind the header section, nginx has read
      it and answered, and the response is relayed.

    [body_waits] is about every run with this client: HAProxy has an octet of
    that body only after the 100 is in its output.  A model that
    starts to forward a request when it is complete can therefore not get to
    [g2] with this client (said, not stated as a theorem).

    [waits_arriving]: [g2] satisfies the premises of [HccFeed.feed_ngx].
    [waits_safe]: the verdict of HCC v1 on [g4] for four places of the client
    in the one output, after 0 to 3 responses.  These are four observations
    of one state, not four runs.

    The second request is the last of the connection.  [NgxJoint.JKeep] goes
    on to a next request only if the body was in the buffer with the header
    section ([SpecBodyEnd.kept_in]).  For a connection that is used again
    after a body that came later see [HccLate] and [HccLateWit].

    Runs of function models; no octet of them was sent to a real program.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia Relation_Operators.
From FvHttp Require Import Bytes Abnf Grammar Spec Response SpRun HSExec H1Ser RSer RHccI RHop2 RResp5 RField5.
From FvHttp Require HCCv1 SNTarget.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapMode HapStream HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapHFWitness HapHFConn.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF NgxHFWitness.
From IVLife Require ConnSafe.
From IVLife Require Import HapOutput HapForward HapForwardWit HapBackConn HapBackWit HapLife HapReuse LifeHS HapMany HapServer HapServerWit HapSafe HapOrigin.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoHS HapToNgx HapToNgxWit.
From IVLife Require Import HapFwdRec HapFwdObs HapReads NgxReads HapFwdHops ReqProj HapReqC HapReqWit HapRelay HapRespSrc HapRelayRules HapRespObs HapRespHop4.
From IVLife Require Import RespText NgxRespGen NgxRespText NgxServed NgxRespGenWit HapRespOut NgxToClient NgxToClientWit HccMap HccView HccConn HccLife HccLifeWit CloseRules NgxClose HapClose HccClose HccCloseWit NgxJoint HapPtr HccJoint HccJointWit.
From IVLife Require HapPartial NgxPartial HapStops.
From IVLife Require Import HccPartial RespCut RespEvents HccExpand HccMerge HapInterim NgxInterim HccInterim HccInterimWit HapFeed HapFeedOut HapFeedSrc HccFeed.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecHash.
From IVLife Require HapNgxWit ConnWit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** The octets *)
Definition B1 : bytes := Eval vm_compute in ser q_post.
Definition bd : bytes := Eval vm_compute in req_body q_exp.
Definition hd2 : bytes := Eval vm_compute in firstn (length (ser q_exp) - 5) (ser q_exp).
Lemma exp_cut : ser q_exp = hd2 ++ bd. Proof. vm_compute. reflexivity. Qed.
(** The second message as HAProxy writes it: without its body. *)
Definition th : bytes := Eval vm_compute in firstn (length t_exp - 5) t_exp.
Lemma th_cut : t_exp = th ++ bd. Proof. vm_compute. reflexivity. Qed.
Definition h_part : htx := Eval vm_compute in Htx (removelast (hx_blks h_exp)) false.

(** ** The client connection *)
Local Abbreviation Q1 := (quiet_stages unit top CF).
Local Abbreviation T1 := (whole unit Q1 tt).
Local Abbreviation from B := (LOut, begin unit Q1 false B).
Local Abbreviation Ds := (DStar unit Q1 (no_undo unit) 1024).
(** A call for the body that finds nothing. *)
Lemma body_none w t : d_st unit w = MData -> d_curr unit w <> 0%N -> skipn t (d_buf unit w) = [] ->
  BodyCall unit Q1 1024 w t (RdOk 0) [] (set_body unit w MData (d_curr unit w) (d_body unit w) (d_data unit w) (d_buf unit w)).
Proof.
  intros S C E. exists (d_view unit w t). split; [apply br_nil; unfold BInv; cbn; rewrite S; intros _; exact C|]. split; [reflexivity|]. split; [cbn; rewrite Nat.add_0_r, E; reflexivity|].
  split; [exists (d_data unit w); cbn; rewrite S; split; [reflexivity|intros _; rewrite app_nil_r; reflexivity]|]. split; [reflexivity|]. split; [reflexivity|]. split; [left; apply wait_data; [reflexivity|exact S|exact C]|].
  intros (_ & _ & _ & X). cbn in X. congruence.
Qed.
Ltac none_s R := let S := fresh in
  match type of R with Stream _ _ _ _ _ _ (LLoop ?t, ?w) _ =>
    pose proof (body_none w t eq_refl ltac:(discriminate) ltac:(vm_compute; reflexivity)) as S; apply (XBody unit Q1 (no_undo unit) 1024 w t) in S; [|right; left; reflexivity]; step_s R S; clear S end.
(** The first request, whole. *)
Lemma post_b1 : ReadsOne q_post r_post 5 (b "hello") []. Proof. exact post_only. Qed.
(** The second: its header section first; then the body, and the end. *)
Lemma exp_parts : exists trA wA wB y1 y2 wC,
  Ds (from hd2) trA (LOut, wA) /\ d_recvd unit trA = [] /\ d_stat unit wA = DGo /\ d_st unit wA = MData /\ d_curr unit wA = 5%N /\ d_data unit wA = [] /\ so_far unit wA = Some h_part /\ FlagsOf q_exp (d_flags unit wA) /\
  DStep unit Q1 (no_undo unit) 1024 (LOut, wA) (HapDemux.DFwd unit bd bd) (LOut, wB) /\ d_data unit wB = bd /\ so_far unit wB = Some h_exp /\
  DStep unit Q1 (no_undo unit) 1024 (LOut, wB) (DEnter unit) y1 /\ so_far unit (snd y1) = Some h_exp /\ DStep unit Q1 (no_undo unit) 1024 y1 (DDone unit) y2 /\ so_far unit (snd y2) = Some h_exp /\
  DStep unit Q1 (no_undo unit) 1024 y2 (DReturn unit) (LOut, wC) /\ so_far unit wC = Some h_exp /\ HapServerWit.Done wC [] bd /\ FlagsOf q_exp (d_flags unit wC).
Proof.
  pose proof (StStart unit Q1 (no_undo unit) 1024 (from hd2)) as R. calc R. enter_s R. head_s R (length hd2) MData 17%N 5%N q_exp (req_fields q_exp). none_s R. leave_s R.
  match type of R with Stream _ _ _ _ _ _ (LOut, ?w) _ =>
    pose proof (XFwd unit Q1 (no_undo unit) 1024 w bd bd [] eq_refl eq_refl eq_refl eq_refl ltac:(discriminate) ltac:(vm_compute; reflexivity) (or_intror eq_refl) ltac:(vm_compute; discriminate)) as F end.
  do 6 eexists. split; [exact (stream_star _ _ _ _ _ _ _ _ R)|]. do 6 (split; [vm_compute; reflexivity|]). split; [flags|].
  split; [exact F|]. do 2 (split; [vm_compute; reflexivity|]). split; [apply XEnter; reflexivity|]. split; [vm_compute; reflexivity|]. split; [apply XDone; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [apply XLeave; discriminate|]. split; [vm_compute; reflexivity|]. split; [repeat split; vm_compute; reflexivity|flags].
Qed.

(** ** nginx *)
Module NW := HapNgxWit.
Definition hP : list Z := Eval vm_compute in enc t_post.
Definition nP : nat := Eval vm_compute in length t_post.
Definition memP : list Z := Eval vm_compute in NW.nul_at [25; 36; 50; 62; 78; 81]%nat hP.
Definition handP : SpecHandoff.handoff := Eval vm_compute in SpecHandoff.mkHand memP nP [] SpecRequestInit.new_request.
Definition keptP : SpecBodyEnd.kept := Eval vm_compute in SpecBodyEnd.mkKept memP (nP - 5) 5 handP.
Definition callsP (x : SE.kept) : Prop := x = keptP.
Lemma okP x : callsP x -> SE.kept_ok x /\ SE.kept_in x.
Proof. intros ->. split; [split; [|split]; vm_compute; reflexivity|vm_compute; lia]. Qed.
Local Abbreviation Star := (CStar Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep).
Local Abbreviation fresh0 := ConnWit.NgxC.fresh0.
Local Ltac norm := match goal with |- CStar _ _ _ _ _ _ (IVNgxCaller.St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (phase_norm _ _ _ _ _ _ p p'); [vm_compute; reflexivity|] end.
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1%Z); [first [eapply HK.HpSome; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; discriminate|vm_compute; reflexivity]|apply HK.HpNone; left; vm_compute; reflexivity]|vm_compute; discriminate].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1%Z); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].
Local Ltac to_body := norm; eapply CS1; [eapply SEmpty; vm_compute; reflexivity|]; norm; eapply CS1; [apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]|]; norm.
Local Ltac to_last := norm; eapply CS1; [host_ok|]; norm; eapply CS1; [store|]; norm; eapply CS1; [store|]; norm; eapply CS1; [store|]; to_body.
(** What nginx holds of a request, from its state. *)
Local Ltac held := eexists; split; [exists (@nil Z); do 3 eexists; split; [vm_compute; eexists; split; [do 3 eexists; split; [first [eapply ST.SpOrigin; vm_compute; first [reflexivity|discriminate]]|reflexivity]|reflexivity]|reflexivity]|vm_compute; reflexivity].
Lemma firstP : exists s0 s1, Star (start_in [] hP fresh0) s0 /\ ExitAt s0 keptP /\ Star s0 s1 /\
  c_ph s1 = IVNgxCaller.PEnd (EAcc hP (Z.of_nat nP) NW.body) /\ Q.rq_keep (c_rq s1) <> 0%Z /\ got (c_ph s1) = got (c_ph s0) /\ exists d, NgxJoint.Held s1 d /\ req_method d = m_post.
Proof.
  do 2 eexists. split; [eapply CS1; [eapply SLineOk; vm_compute; reflexivity|]; to_last; apply CS0|].
  split.
  { do 2 eexists. split; [reflexivity|]. split; [|split; [vm_compute; discriminate|vm_compute; reflexivity]].
    split; [vm_compute; split; discriminate|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; reflexivity]. }
  split; [eapply CS1; [eapply SClose; reflexivity|]; norm; eapply CS1; [apply SLen; apply (BSC.LTake _ 5); vm_compute; [split; [reflexivity|discriminate]|discriminate]|]; norm; eapply CS1; [apply SLenEnd; vm_compute; reflexivity|]; norm; apply CS0|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|]. split; [vm_compute; reflexivity|]. held.
Qed.

(** The second life: with nothing in the buffer.  At the end of the header
    section nginx has read it, and no octet of the body. *)
Definition kP : list Z := Eval vm_compute in firstn nP memP.
Lemma secondP : exists h k q ls tr r, let m := IVNgxCaller.St (IVNgxCaller.PClose h k) q ls tr in let n := IVNgxCaller.St (IVNgxCaller.body_of q h k) (with_keep q r) ls (tr ++ [CaClose]) in
  Star (start_in kP [] fresh0) m /\ got (c_ph m) = kP ++ enc th /\ gKeep (Q.ka_of q) r /\ (r =? 0)%Z = false /\ got (c_ph n) = kP ++ enc th /\ Asks100 n /\ (forall h0 k0, c_ph n <> IVNgxCaller.PClose h0 k0) /\ IVNgxCaller.PClose h k <> c_ph n /\
  exists s, Star n s /\ c_ph s = IVNgxCaller.PEnd (EAcc (kP ++ enc th ++ enc bd) (Z.of_nat (nP + length t_exp)) (enc bd)) /\ exists d, NgxJoint.Held s d /\ req_method d = m_post.
Proof.
  do 6 eexists. cbv zeta. split.
  { eapply CS1; [apply SLine; apply CL.LAgain; vm_compute; reflexivity|]. norm; eapply CS1; [apply SLine; apply (CL.LRead _ (enc th))|]. norm; eapply CS1; [eapply SLineOk; vm_compute; reflexivity|]. to_last. apply CS0. }
  split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [intros h0 k0; vm_compute; discriminate|]. split; [vm_compute; discriminate|].
  eexists. split.
  { norm. eapply CS1; [apply SLen; apply BSC.LReset; vm_compute; reflexivity|]. norm; eapply CS1; [apply SLen; apply (BSC.LRead _ (enc bd))|]. norm; eapply CS1; [apply SLen; apply (BSC.LTake _ 5); vm_compute; [split; [reflexivity|discriminate]|discriminate]|]. norm; eapply CS1; [apply SLenEnd; vm_compute; reflexivity|]. norm. apply CS0. }
  split; [vm_compute; reflexivity|]. held.
Qed.

(** ** HAProxy: computing steps *)
Definition starts_b (a x : bytes) : bool := (length a <=? length x) && bytes_eqb (firstn (length a) x) a.
Lemma starts_ok a x : starts_b a x = true -> starts a x.
Proof. intros E. apply andb_true_iff in E as (_ & E). apply bytes_eqb_eq in E. exists (skipn (length a) x). rewrite <- E at 1. symmetry. apply firstn_skipn. Qed.
(** The steps that ask nothing of the client connection. *)
Definition is_read (c : qcmd) : bool := match c with QP (MRead _ _) => true | _ => false end.
Definition hdo (wr : bytes) (x : qst * lst) (c : qcmd) : option (qst * lst) :=
  if is_read c then None else match qdo x c with Some x' => if starts_b (p_in (q_p (fst x'))) wr then Some x' else None | None => None end.
Fixpoint hgo (wr : bytes) (x : qst * lst) (cs : list qcmd) : option (qst * lst) := match cs with [] => Some x | c :: cs' => match hdo wr x c with Some x' => hgo wr x' cs' | None => None end end.
(** A stream is made with the message [h]. *)
Definition hread (x : qst * lst) (a : nat) (h : htx) : qst * lst :=
  let '(Q p ic, l) := x in let p' := with_stream p a (Some h) true in (Q p' (live p' ic), base_l p p' l).
Definition hmore (x : qst * lst) (h : htx) (z : bytes) : qst * lst :=
  let '(Q p ic, l) := x in (Q (with_heap p (p_heap p) (more_back h z (p_back p))) ic, l).
Definition get (x : option (qst * lst)) : qst * lst := match x with Some y => y | None => (q0, l0) end.
Definition fin1 : bytes := nt true.
Definition in1 : bytes := fin1.
Definition in2 : bytes := fin1 ++ s100.
Definition in4 : bytes := in2 ++ fin1.
Definition out1 : bytes := ht true true.
Definition put_all (n : nat) : list qcmd := map QP (write_out n).
Definition cA : list qcmd := QP MTake :: put_all 9.
Definition cB : list qcmd := [QP (MRecv fin1); QP MResp; QP MPut; QP (MBack KDetach); QP MNext; QP (MFree 3)].
Definition cC : list qcmd := QP MTake :: put_all 6.
Definition cD : list qcmd := [QP (MRecv s100); Q100; QW].
Definition cE : list qcmd := put_all 3.
Definition cF : list qcmd := [QP (MRecv fin1); QP MResp; QP MPut].
Definition X1 := hread (q0, l0) 3 h_post.
Definition X2 := get (hgo [] X1 cA).
Definition X3 := get (hgo in1 X2 cB).
Definition X4 := hread X3 3 h_part.
Definition X5 := get (hgo in1 X4 cC).
Definition X6 := get (hgo in2 X5 cD).
Definition X7 := hmore X6 h_exp bd.
Definition X8 := get (hgo in2 X7 cE).
Definition X9 := get (hgo in4 X8 cF).
Definition sent (x : qst * lst) := b_sent (p_back (q_p (fst x))).

(** ** The client

    It does not send the body of the second request before it has got a
    "100 Continue" behind the first response. *)
Definition upto : nat := Eval vm_compute in length (B1 ++ hd2).
Definition Waits : policy := fun c out x => length (c ++ x) <= upto \/ starts (out1 ++ s100) out.

Local Abbreviation IRw := (fun i : SI.req_init => i = SI.new_request).
Local Abbreviation Gs := (gstep unit top CF kf 1024 IRw callsP gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Waits B1 []).
Local Abbreviation Grun := (grun unit top CF kf 1024 IRw callsP gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Waits B1 []).
Local Abbreviation Hst := (sstep unit Q1 kf 1024).
Local Abbreviation Jst := (jstep Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw callsP []).
Local Abbreviation Gst := (Gst unit).
Local Abbreviation Sst := (Sst unit).
Local Abbreviation had := (had unit B1).
Inductive goes (g : gst unit) : gst unit -> Prop :=
| Go0 : goes g g
| GoS g1 g2 : goes g g1 -> Gs g1 g2 -> goes g g2.
Lemma goes_run g g' : Grun g -> goes g g' -> Grun g'.
Proof. intros R. induction 1; [exact R|econstructor; eassumption]. Qed.
Lemma goes_goes a b c : goes a b -> goes b c -> goes a c.
Proof. intros R. induction 1; [exact R|econstructor; eassumption]. Qed.

(** *** HAProxy's part *)
Lemma hdo_goes c0 f r n E q l c q' l' : hdo (i_wire n) (q, l) c = Some (q', l') -> (forall a rq v why, c = QP MPut -> p_fcur (q_p q) = Some a -> p_heap (q_p q) a = Some (Strm_obj rq (Some (v, why))) -> Out_ok v) -> starts (had (Sst f q)) c0 ->
  Gs (Gst c0 (Sst f q) l r n E) (Gst c0 (Sst f q') l' r n E).
Proof.
  unfold hdo. destruct (is_read c) eqn:Rd; [discriminate|]. destruct (qdo (q, l) c) as [[q1 l1]|] eqn:H; [|discriminate]. cbn [fst]. destruct (starts_b _ _) eqn:Wi; [|discriminate]. intros X N Hc. injection X as -> ->. apply starts_ok in Wi.
  apply GHap; [|exact Hc|exact Wi]. clear Wi Hc. destruct q as [p ic]. cbn [q_p] in *. destruct c as [c| |]; cbn [qdo] in H.
  - destruct (pdo p c) as [p'|] eqn:Ep; [|discriminate]. match type of H with (if ?x then _ else _) = _ => destruct x eqn:G; [discriminate|] end. injection H as <- <-.
    apply COther; [apply (pdo_step _ _ _ _ _ Ep); destruct c; cbn; auto; [discriminate Rd|intros a rq v why; apply N; reflexivity]|].
    intros S0 S1 a Ea. rewrite S0, S1, Ea in G. cbn in G. destruct (ic a); [reflexivity|discriminate G].
  - destruct (p_bcur p) as [a|] eqn:Eb; [|discriminate]. destruct (b_cur (p_back p)) as [st|] eqn:Ec; [|discriminate]. destruct (p_heap p a) eqn:Eh; [|discriminate]. destruct (s_put st) eqn:Es; [discriminate|]. destruct (p_res p) eqn:Er; [discriminate|].
    match type of H with (if ?x then _ else _) = _ => destruct x eqn:G; [|discriminate] end. apply andb_true_iff in G as (G1 & G2). apply bytes_eqb_eq in G2. injection H as <- <-.
    eapply (CRead100 unit Q1 kf 1024 f p ic l a st s100 (skipn (length s100) (skipn (p_pos p) (p_in p))) w100); [exact Eb|rewrite Eh; discriminate|exact Ec|rewrite Es; discriminate|exact G1|exact Er|rewrite <- G2 at 1; symmetry; apply firstn_skipn|apply reads_s100].
  - destruct (p_fcur p) as [a|] eqn:Ef; [|discriminate]. destruct (p_heap p a) eqn:Eh; [|discriminate]. destruct (p_fsent p) eqn:Es; [discriminate|]. destruct (ic a) as [|why r0] eqn:Ei; [discriminate|]. injection H as <- <-.
    eapply CWrite100; [exact Ef|rewrite Eh; discriminate|exact Es|exact Ei].
Qed.
Lemma hgo_goes c0 f r n E cs : forall q l q' l', hgo (i_wire n) (q, l) cs = Some (q', l') -> Forall Out_ok (qputs (q, l) cs) -> starts (had (Sst f q)) c0 -> goes (Gst c0 (Sst f q) l r n E) (Gst c0 (Sst f q') l' r n E).
Proof.
  induction cs as [|c cs IH]; intros q l q' l' H O Hc; cbn [hgo qputs] in *; [injection H as -> ->; constructor|]. destruct (hdo _ _ _) as [[q1 l1]|] eqn:Eh; [|discriminate]. apply Forall_app in O as (O1 & O2).
  refine (goes_goes _ _ _ (GoS _ _ _ (Go0 _) (hdo_goes _ _ _ _ _ _ _ _ _ _ Eh _ Hc)) (IH _ _ _ _ H _ Hc)).
  - intros a rq v why -> Ea Er. unfold puts_of in O1. cbn [fst] in O1. rewrite Ea, Er in O1. inversion_clear O1 as [|? ? X _]. exact X.
  - unfold hdo in Eh. destruct (is_read c); [discriminate|]. destruct (qdo (q, l) c) as [y|]; [|discriminate]. destruct (starts_b _ _); [|discriminate]. injection Eh as ->. exact O2.
Qed.
Lemma had_more a k w tr z y y' q : had (Sst (Fr unit a k w (tr ++ z) y) q) = had (Sst (Fr unit a k w tr y') q) ++ d_recvd unit z.
Proof. unfold HapFeedSrc.had, later_got. change (s_f unit (Sst ?f q)) with f. change (f_kept unit (Fr unit a k w ?t ?x)) with k. change (f_tr unit (Fr unit a k w ?t ?x)) with t. unfold d_recvd at 2. rewrite flat_map_app, !app_assoc. reflexivity. Qed.
Lemma star_goes c0 f q l r n E tr y : p_got (q_p q) = nreq unit f -> Ds (f_at unit f) tr y -> starts (p_in (q_p q)) (i_wire n) -> starts (had (Sst (Fr unit (f_from unit f) (f_kept unit f) (f_now unit f) (f_tr unit f ++ tr) y) q)) c0 ->
  goes (Gst c0 (Sst f q) l r n E) (Gst c0 (Sst (Fr unit (f_from unit f) (f_kept unit f) (f_now unit f) (f_tr unit f ++ tr) y) q) l r n E).
Proof.
  intros G S W. induction S as [|tr y e z S IH St]; intros Hc; [rewrite app_nil_r; destruct f; constructor|].
  assert (H1 : starts (had (Sst (Fr unit (f_from unit f) (f_kept unit f) (f_now unit f) (f_tr unit f ++ tr) y) q)) c0).
  { eapply starts_trans; [|exact Hc]. exists (d_recvd unit [e]). rewrite app_assoc. exact (had_more _ _ _ (f_tr unit f ++ tr) [e] z y q). }
  eapply GoS; [exact (IH H1)|]. rewrite app_assoc in *. apply GHap; [|exact Hc|exact W]. exact (CQuiet unit Q1 kf 1024 (Fr unit (f_from unit f) (f_kept unit f) (f_now unit f) (f_tr unit f ++ tr) y) q l e z St (or_introl G)).
Qed.

(** *** nginx's part *)
Lemma step_got j j' : Jst j j' -> exists d, j_got j' = j_got j ++ d.
Proof. intros S. destruct S; cbn [j_got]; try (exists []; symmetry; apply app_nil_r); eexists; reflexivity. Qed.
(** A run up to nginx's state [j], if what nginx has read there had reached it. *)
Definition Upto (ts : bool) c0 s l r w E g0 (j : jst) : Prop := (exists z, enc r = j_got j ++ z) -> exists t, goes g0 (Gst c0 s l r (I j t w) E) /\ match j_cur j with None => ts = false | Some _ => t = ts end.
Lemma upto_step ts c0 s l r w E g0 j j' : Upto ts c0 s l r w E g0 j -> Jst j j' -> j_wire j' = j_wire j -> (exists o, j_cur j' = Some o /\ o_sent o = false) -> Upto ts c0 s l r w E g0 j'.
Proof.
  intros U S Wi (o & O1 & O2) (z & Z). destruct (step_got _ _ S) as (d & Ed). destruct U as (t & G & Tt); [exists (d ++ z); rewrite Z, Ed, <- app_assoc; reflexivity|].
  exists ts. rewrite O1. split; [|reflexivity]. eapply GoS; [exact G|]. pose proof (GNgx unit top CF kf 1024 IRw callsP gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Waits B1 [] c0 s l r E j j' t w [] S ltac:(rewrite app_nil_r; exact Wi) (ex_intro _ z Z)) as X.
  replace (match j_cur j with None => false | Some _ => t end) with ts in X by (destruct (j_cur j); congruence). rewrite app_nil_r in X.
  replace (E ++ head_of j j') with E in X; [exact X|]. unfold head_of. rewrite O1, O2. destruct (j_cur j); [rewrite andb_false_r|]; symmetry; apply app_nil_r.
Qed.
Lemma answer ts c0 s l r w E g0 a m kp bg at0 tb nx g wj ls d v : Upto ts c0 s l r w E g0 (J (Some (Obj a m true false false [] kp bg at0 tb)) nx [] false g wj ls) -> (exists z, enc r = g ++ z) -> NgxJoint.Held m d -> nresp_ok v -> nr_keep v = kp ->
  goes g0 (Gst c0 s l r (I (J (Some (Obj a m true false true [] kp bg at0 tb)) nx [] false g (wj ++ ngx_text (req_method d) v) ls) ts (w ++ ngx_text (req_method d) v)) (E ++ [Tev (pred (length ls)) true (ngx_text (req_method d) v)])).
Proof.
  intros U Z H O Kp. destruct (U Z) as (t & G & ->). cbn [j_cur] in G.
  pose proof (GNgx unit top CF kf 1024 IRw callsP gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Waits B1 [] c0 s l r E _ _ ts w [] (JHead _ _ _ _ _ _ _ _ _ a m kp bg at0 tb nx [] g wj ls (ngx_text (req_method d) v) [] d v H O Kp (app_nil_r _) (text_ne _ _)) (eq_sym (app_nil_r _)) Z) as R2.
  unfold head_of, now in R2. cbn [j_cur j_lives j_out o_left o_sent o_rest negb andb length skipn app] in R2. rewrite !app_nil_r in R2.
  assert (S : Jst (J (Some (Obj a m true false true [] kp bg at0 tb)) nx (ngx_text (req_method d) v) false g wj ls) (J (Some (Obj a m true false true [] kp bg at0 tb)) nx [] false g (wj ++ ngx_text (req_method d) v) ls)).
  { rewrite <- (app_nil_r (ngx_text (req_method d) v)) at 1. exact (JSend _ _ _ _ _ _ _ _ _ _ nx (ngx_text (req_method d) v) [] g wj ls (text_ne _ _)). }
  pose proof (GNgx unit top CF kf 1024 IRw callsP gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Waits B1 [] c0 s l r (E ++ [Tev (pred (length ls)) true (ngx_text (req_method d) v)]) _ _ ts w _ S eq_refl Z) as R3. unfold head_of in R3. cbn [j_cur o_sent negb andb] in R3. rewrite !app_nil_r in R3.
  exact (GoS _ _ _ (GoS _ _ _ G R2) R3).
Qed.

(** *** All three *)
Lemma hgo_x c0 f r n E w x cs x' : i_wire n = w -> hgo w x cs = Some x' -> Forall Out_ok (qputs x cs) -> starts (had (Sst f q0)) c0 -> goes (Gst c0 (Sst f (fst x)) (snd x) r n E) (Gst c0 (Sst f (fst x')) (snd x') r n E).
Proof. destruct x as [q l], x' as [q' l']. intros <- H O Hc. exact (hgo_goes _ _ _ _ _ _ _ _ _ _ H O Hc). Qed.
Lemma then_x g0 c0 f r n E w x cs x' : goes g0 (Gst c0 (Sst f (fst x)) (snd x) r n E) -> i_wire n = w -> hgo w x cs = Some x' -> Forall Out_ok (qputs x cs) -> starts (had (Sst f q0)) c0 -> goes g0 (Gst c0 (Sst f (fst x')) (snd x') r n E).
Proof. intros G Ew H O Hc. exact (goes_goes _ _ _ G (hgo_x _ _ _ _ _ _ _ _ _ Ew H O Hc)). Qed.
Lemma then_net g0 c0 s l r n E x : goes g0 (Gst c0 s l r n E) -> starts_b (r ++ x) (sent_of unit s) = true -> goes g0 (Gst c0 s l (r ++ x) n E).
Proof. intros G H. exact (GoS _ _ _ G (GNet unit top CF kf 1024 IRw callsP gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Waits B1 [] _ _ _ _ _ _ x (starts_ok _ _ H))). Qed.
Lemma then_client g0 c0 s l r n E x : goes g0 (Gst c0 s l r n E) -> Waits c0 (out_of unit s) x -> goes g0 (Gst (c0 ++ x) s l r n E).
Proof. intros G H. exact (GoS _ _ _ G (GClient unit top CF kf 1024 IRw callsP gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Waits B1 [] _ _ _ _ _ _ x H)). Qed.
Lemma read_x c0 f r n E x a h : starts (p_in (q_p (fst x))) (i_wire n) -> starts (had (Sst f q0)) c0 -> p_got (q_p (fst x)) = nreq unit f -> p_wait (q_p (fst x)) = None -> p_fcur (q_p (fst x)) = None -> p_fend (q_p (fst x)) = false -> p_heap (q_p (fst x)) a = None ->
  d_st unit (cur unit f) = MData \/ d_st unit (cur unit f) = MDone -> so_far unit (cur unit f) = Some h -> Gs (Gst c0 (Sst f (fst x)) (snd x) r n E) (Gst c0 (Sst f (fst (hread x a h))) (snd (hread x a h)) r n E).
Proof.
  destruct x as [[p ic] l]. cbn [fst snd q_p hread]. intros W Hc A1 A2 A3 A4 A5 A6 A7. apply GHap; [|exact Hc|exact W]. pose proof (CRead unit Q1 kf 1024 f p ic l a true A1 A2 A3 A4 A5 A6) as X. cbv zeta in X. rewrite A7 in X. exact X.
Qed.
Lemma then_read g0 c0 f r n E x a h x' : goes g0 (Gst c0 (Sst f (fst x)) (snd x) r n E) -> x' = hread x a h -> starts_b (p_in (q_p (fst x))) (i_wire n) = true -> starts (had (Sst f q0)) c0 -> p_got (q_p (fst x)) = nreq unit f ->
  (p_wait (q_p (fst x)), p_fcur (q_p (fst x)), p_fend (q_p (fst x)), p_heap (q_p (fst x)) a) = (None, None, false, None) -> d_st unit (cur unit f) = MData \/ d_st unit (cur unit f) = MDone -> so_far unit (cur unit f) = Some h -> goes g0 (Gst c0 (Sst f (fst x')) (snd x') r n E).
Proof. intros G -> W Hc Gt E0 S So. injection E0 as E1 E2 E3 E4. eapply GoS; [exact G|]. apply read_x; auto. apply starts_ok. exact W. Qed.
Lemma done_so_far w r h : d_st unit w = MDone -> HapHtx.rec_of unit w = Some r -> D r = HapHtx.DFwd h -> so_far unit w = Some h.
Proof. unfold HapHtx.rec_of, so_far, rec_now. intros ->. destruct (d_line unit w); [|discriminate]. intros E Dr. injection E as <-. rewrite Dr. reflexivity. Qed.
Lemma run_A : hgo [] X1 cA = Some X2. Proof. vm_compute. reflexivity. Qed.
Lemma run_B : hgo in1 X2 cB = Some X3. Proof. vm_compute. reflexivity. Qed.
Lemma run_C : hgo in1 X4 cC = Some X5. Proof. vm_compute. reflexivity. Qed.
Lemma run_D : hgo in2 X5 cD = Some X6. Proof. vm_compute. reflexivity. Qed.
Lemma run_E : hgo in2 X7 cE = Some X8. Proof. vm_compute. reflexivity. Qed.
Lemma run_F : hgo in4 X8 cF = Some X9. Proof. vm_compute. reflexivity. Qed.
Lemma puts_B : Forall Out_ok (qputs X2 cB).
Proof. assert (X : qputs X2 cB = [value_of m_post (rep true)]) by (vm_compute; reflexivity). rewrite X. constructor; [exact (value_out _ _ (rep_ok true))|constructor]. Qed.
Lemma puts_F : Forall Out_ok (qputs X8 cF).
Proof. assert (X : qputs X8 cF = [value_of m_post (rep true)]) by (vm_compute; reflexivity). rewrite X. constructor; [exact (value_out _ _ (rep_ok true))|constructor]. Qed.
Lemma puts_none : Forall Out_ok (qputs X1 cA) /\ Forall Out_ok (qputs X4 cC) /\ Forall Out_ok (qputs X5 cD) /\ Forall Out_ok (qputs X7 cE).
Proof. repeat split; (match goal with |- Forall _ ?x => assert (X : x = []) by (vm_compute; reflexivity); rewrite X end; constructor). Qed.
Lemma more_x c0 f r n E x v y z h h' a : starts (p_in (q_p (fst x))) (i_wire n) -> starts (had (Sst (move unit f v y) q0)) c0 -> p_got (q_p (fst x)) = S (nreq unit f) -> DStep unit Q1 (no_undo unit) 1024 (f_at unit f) v y ->
  so_far unit (cur unit f) = Some h -> so_far unit (snd y) = Some h' -> d_data unit (snd y) = d_data unit (cur unit f) ++ z -> z <> [] -> p_bcur (q_p (fst x)) = Some a -> p_fcur (q_p (fst x)) = Some a -> b_cur (p_back (q_p (fst x))) <> None ->
  Gs (Gst c0 (Sst f (fst x)) (snd x) r n E) (Gst c0 (Sst (move unit f v y) (fst (hmore x h' z))) (snd (hmore x h' z)) r n E).
Proof. destruct x as [[p ic] l]. cbn [fst snd q_p hmore]. intros W Hc A1 A2 A3 A4 A5 A6 A7 A8 A9. apply GHap; [|exact Hc|exact W]. eapply CMore; eassumption. Qed.
Lemma same_x c0 f r n E q l v y : starts (p_in (q_p q)) (i_wire n) -> starts (had (Sst (move unit f v y) q)) c0 -> DStep unit Q1 (no_undo unit) 1024 (f_at unit f) v y -> so_far unit (snd y) = so_far unit (cur unit f) -> Gs (Gst c0 (Sst f q) l r n E) (Gst c0 (Sst (move unit f v y) q) l r n E).
Proof. intros W Hc S A. apply GHap; [|exact Hc|exact W]. apply CQuiet; auto. Qed.
Lemma x1_eq : X1 = hread (q0, l0) 3 h_post. Proof. reflexivity. Qed.
Lemma x4_eq : X4 = hread X3 3 h_part. Proof. reflexivity. Qed.
Lemma x7_eq : X7 = hmore X6 h_exp bd. Proof. reflexivity. Qed.
Lemma x3_idle : p_got (q_p (fst X3)) = 1 /\ p_wait (q_p (fst X3)) = None /\ p_fcur (q_p (fst X3)) = None /\ p_fend (q_p (fst X3)) = false /\ p_heap (q_p (fst X3)) 3 = None. Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma x6_at : p_got (q_p (fst X6)) = 2 /\ p_bcur (q_p (fst X6)) = Some 3 /\ p_fcur (q_p (fst X6)) = Some 3. Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma x6_st : exists st, b_cur (p_back (q_p (fst X6))) = Some st /\ s_put st = th. Proof.
  assert (E : option_map s_put (b_cur (p_back (q_p (fst X6)))) = Some th) by (vm_compute; reflexivity). destruct (b_cur _) as [st|]; [|discriminate E]. injection E as E. exists st. auto.
Qed.
Lemma x7_got : p_got (q_p (fst X7)) = 2. Proof. vm_compute. reflexivity. Qed.
Lemma x_in : p_in (q_p (fst X2)) = [] /\ p_in (q_p (fst X3)) = in1 /\ p_in (q_p (fst X5)) = in1 /\ p_in (q_p (fst X6)) = in2 /\ p_in (q_p (fst X7)) = in2 /\ p_in (q_p (fst X8)) = in2 /\ p_in (q_p (fst X9)) = in4. Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma x_sent : b_sent (p_back (q_p (fst X2))) = t_post /\ b_sent (p_back (q_p (fst X5))) = t_post ++ th /\ b_sent (p_back (q_p (fst X8))) = t_post ++ t_exp. Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma x_out : p_out (q_p (fst X5)) = out1 /\ p_out (q_p (fst X6)) = out1 ++ s100 /\ p_out (q_p (fst X9)) = out1 ++ s100 ++ out1. Proof. repeat split; vm_compute; reflexivity. Qed.
(** The events: the second request has two, a 100 and a final response. *)
Definition W4 : list wev := [(Ev 0 true (0, 95), Some 0); (Ev 1 false (95, 120), Some 1); (Ev 1 true (120, 215), Some 2)].
Lemma x9_W : l_W (snd X9) = W4. Proof. vm_compute. reflexivity. Qed.
Lemma x9_log : b_log (p_back (q_p (fst X9))) = [(phi0, h_post); (phi0, h_exp)]. Proof. vm_compute. reflexivity. Qed.
Global Opaque X1 X2 X3 X4 X5 X6 X7 X8 X9.

Definition front_data (g : gst unit) : bytes := d_data unit (cur unit (s_f unit (g_s unit g))).
Definition put_now (g : gst unit) : bytes := match b_cur (p_back (p_of unit (g_s unit g))) with Some st => s_put st | None => [] end.
Definition E4 : list tev := [Tev 0 true fin1; Tev 1 false s100; Tev 1 true fin1].
Local Abbreviation got_of g := (j_got (i_j (g_n unit g))).
Local Abbreviation Out := (out_of unit).

Lemma in_body_on h k q lh tr r m : gKeep (Q.ka_of q) r -> Star (IVNgxCaller.St (IVNgxCaller.body_of q h k) (with_keep q r) lh (tr ++ [CaClose])) m -> forall h0 k0, c_ph m <> IVNgxCaller.PClose h0 k0.
Proof.
  intros Kr R h0 k0 Q. pose proof (enters Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep (IVNgxCaller.St (IVNgxCaller.PClose h k) q lh tr) _ h k eq_refl (SClose Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep h k q r lh tr Kr)) as Ib.
  destruct (in_body_star _ _ _ _ _ _ _ _ _ R Ib) as (_ & N). rewrite Q in N. exact N.
Qed.
Theorem waits_run : exists g1 g2 g3 g4, Grun g1 /\ goes g1 g2 /\ Gs g2 g3 /\ goes g3 g4 /\
  (* the header section is with nginx, and nobody but the client has the body *)
  (g_c unit g1 = B1 ++ hd2 /\ front_data g1 = [] /\ g_r unit g1 = t_post ++ th /\ got_of g1 = enc (t_post ++ th) /\ Out (g_s unit g1) = out1 /\ g_e unit g1 = [Tev 0 true fin1]) /\
  (* the 100 is in HAProxy's output, and the client has sent no octet of the body *)
  (g_c unit g2 = B1 ++ hd2 /\ front_data g2 = [] /\ g_r unit g2 = t_post ++ th /\ Out (g_s unit g2) = out1 ++ s100 /\ g_e unit g2 = [Tev 0 true fin1; Tev 1 false s100] /\ g_l unit g2 = snd X6 /\ p_of unit (g_s unit g2) = q_p (fst X6) /\
    nreq unit (s_f unit (g_s unit g2)) = 1 /\ so_far unit (cur unit (s_f unit (g_s unit g2))) = Some h_part /\ d_stat unit (cur unit (s_f unit (g_s unit g2))) = DGo /\ d_st unit (cur unit (s_f unit (g_s unit g2))) = MData /\ d_curr unit (cur unit (s_f unit (g_s unit g2))) = 5%N /\
    FlagsSeen unit [q_post; q_exp] (g_s unit g2)) /\
  (* it sends the body now *)
  (g_c unit g3 = B1 ++ hd2 ++ bd /\ front_data g3 = []) /\
  (* and all is done *)
  (g_c unit g4 = B1 ++ hd2 ++ bd /\ front_data g4 = bd /\ g_r unit g4 = t_post ++ t_exp /\ got_of g4 = enc (t_post ++ t_exp) /\ g_e unit g4 = E4 /\ g_l unit g4 = snd X9 /\ p_of unit (g_s unit g4) = q_p (fst X9) /\
    nreq unit (s_f unit (g_s unit g4)) = 1 /\ d_stat unit (cur unit (s_f unit (g_s unit g4))) = DBlk /\ HapToNgx.HO.FlagsRead unit [q_post; q_exp] (exec_of unit g4) /\ length (j_lives (i_j (g_n unit g4))) = 2 /\ (forall o, j_cur (i_j (g_n unit g4)) = Some o -> o_left o = false) /\
    HS1.arrived unit (exec_of unit g4) = B1 ++ hd2 ++ bd).
Proof.
  destruct x_in as (I2 & I3 & I5 & I6 & I7 & I8 & I9). destruct x_sent as (T2 & T5 & T8). destruct x_out as (W5 & W6 & W9). destruct x3_idle as (N1 & N2 & N3 & N4 & N5). destruct x6_at as (K1 & K2 & K3).
  destruct post_b1 as (trP & wP & RP & VP & DP & RcP & FP). replace (ser q_post ++ []) with B1 in RP by (vm_compute; reflexivity).
  destruct exp_parts as (trA & wA & wB & y1 & y2 & wC & RA & VA & GA & SA & CA & DA & HA & FA & StB & DB & HB' & Y1 & H1' & Y2 & H2' & Y3 & HC' & DC & FC).
  destruct firstP as (s0 & s1 & S0 & Ex & Bo & Es1 & Kp & Gs1 & d1 & Hd1 & Md1).
  destruct secondP as (h & k & rq & lh & trn & rk & M1 & Gm & Kr & Rk & Gn & An & Nn & _ & s2 & M2 & Es2 & d2 & Hd2 & Md2). cbv zeta in *.
  destruct puts_none as (O1 & O2 & O3 & O4). pose proof puts_B as OB. pose proof puts_F as OF.
  assert (ST : starts [] (@nil Byte.byte)) by apply starts_refl.
  (* the first request at HAProxy *)
  set (b0 := begin unit Q1 false B1) in *. set (f1 := Fr unit b0 [] b0 ([] ++ trP) (LOut, wP)).
  assert (Hf1 : forall q, had (Sst f1 q) = B1) by (intros q; unfold HapFeedSrc.had, later_got; cbn [s_f f1 f_kept f_tr flat_map app]; rewrite VP; apply app_nil_r).
  assert (A1 : goes (g0 unit top CF B1) (Gst B1 (Sst f1 q0) l0 [] i0 [])).
  { exact (star_goes B1 (front0 unit b0) q0 l0 [] i0 [] trP (LOut, wP) eq_refl RP ST ltac:(rewrite <- (Hf1 q0) at 2; apply starts_refl)). }
  assert (Sf1 : so_far unit (cur unit f1) = Some h_post) by (refine (done_so_far _ _ _ _ RcP _); [apply DP|vm_compute; reflexivity]).
  assert (A2 : goes (g0 unit top CF B1) (Gst B1 (Sst f1 (fst X2)) (snd X2) [] i0 [])).
  { refine (then_x _ _ _ _ _ _ [] X1 cA X2 (then_read _ _ _ _ _ _ (q0, l0) 3 h_post X1 A1 x1_eq eq_refl _ eq_refl eq_refl (or_intror (proj1 (proj2 (proj2 DP)))) Sf1) eq_refl run_A O1 _); rewrite Hf1; apply starts_refl. }
  (* nginx *)
  assert (A3 : goes (g0 unit top CF B1) (Gst B1 (Sst f1 (fst X2)) (snd X2) t_post i0 [])).
  { refine (then_net _ _ _ _ _ _ _ t_post A2 _). unfold sent_of, p_of. cbn [s_q]. rewrite T2. vm_compute. reflexivity. }
  set (U1 := Upto false B1 (Sst f1 (fst X2)) (snd X2) t_post [] [] (g0 unit top CF B1)).
  destruct (life_along Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw callsP [] U1 (upto_step false _ _ _ _ _ _ _) 7 None [] [] [] [] (start_in [] hP fresh0) hP s0 s1
    ltac:(intros _; exists false; split; [exact A3|reflexivity]) ltac:(apply (BFirst _ _ SI.new_request); [reflexivity|repeat split]) S0 ltac:(destruct Ex as (h1 & k1 & E & _); eauto) Bo ltac:(do 3 eexists; exact Es1)) as (e1 & Q1' & J1).
  assert (e1 = []) as ->. { rewrite Es1 in Q1'. change (hP = hP ++ e1) in Q1'. rewrite <- (app_nil_r hP) in Q1' at 1. apply app_inv_head in Q1'. auto. }
  cbn [app] in J1. rewrite app_nil_r in J1. replace (negb (Q.rq_keep (c_rq s1) =? 0)%Z) with true in J1 by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Kp).
  pose proof (answer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rep true) J1 (ex_intro _ [] (eq_sym (app_nil_r _))) Hd1 (rep_ok true) eq_refl) as A4. rewrite Md1 in A4. cbn [app length Nat.pred] in A4. fold (nt true) in A4. fold fin1 in A4.
  match type of A4 with goes _ (HccFeed.Gst _ ?c0 ?s ?l ?r (I ?j ?t ?w) ?E) =>
    pose proof (GoS _ _ _ A4 (GNgx unit top CF kf 1024 IRw callsP gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Waits B1 [] c0 s l r E j _ t w [] (JKeep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ keptP eq_refl Ex Gs1) (eq_sym (app_nil_r _)) (ex_intro _ [] (eq_sym (app_nil_r _))))) as A5 end.
  unfold head_of in A5. cbn [j_cur] in A5. rewrite !app_nil_r in A5. set (ls1 := [Life _ _ _ _ _]) in A5.
  (* the first response, and the client's second header section *)
  assert (Hc1 : starts (had (Sst f1 q0)) B1) by (rewrite Hf1; apply starts_refl).
  pose proof (then_x _ _ _ _ _ _ in1 X2 cB X3 A5 eq_refl run_B OB Hc1) as A6.
  pose proof (then_client _ _ _ _ _ _ _ hd2 A6 ltac:(left; apply Nat.leb_le; vm_compute; reflexivity)) as A7.
  set (wN := begin unit Q1 false hd2) in *. set (it := Item unit ([] ++ trP) wP ([] : list mstep) hd2 wN). set (f2 := Fr unit b0 ([] ++ [it]) wN [] (LOut, wN)).
  assert (Hf2 : forall q, had (Sst f2 q) = B1 ++ hd2) by (intros q; unfold HapFeedSrc.had, later_got; cbn [s_f f2 it f_kept f_tr flat_map app i_steps i_idle]; rewrite VP; cbn [app]; rewrite !app_nil_r; reflexivity).
  assert (A8 : goes (g0 unit top CF B1) (Gst (B1 ++ hd2) (Sst f2 (fst X3)) (snd X3) t_post (I (J None (Some keptP) [] false hP fin1 ls1) false fin1) [Tev 0 true fin1])).
  { refine (GoS _ _ _ A7 _). apply GHap; [|rewrite Hf2; apply starts_refl|unfold p_of; cbn [s_q i_wire]; rewrite I3; apply starts_refl].
    refine (CNext unit Q1 kf 1024 f1 (fst X3) (snd X3) [] _ hd2 false _ wN _ _ _ eq_refl (at_done _ _ _ DP) (next_done _ _ _ hd2 DP ltac:(discriminate) _ _) (HapServerWit.at_new _) _).
    - exact N1. - exact N3. - change (cur unit f1) with wP. rewrite RcP. discriminate.
    - apply Nat.leb_le. vm_compute. reflexivity. - intros (z & E). discriminate E.
    - change (cur unit f1) with wP. replace (d_buf unit wP) with (@nil Byte.byte) by (symmetry; apply DP). apply Nat.leb_le. vm_compute. reflexivity. }
  set (f3 := Fr unit b0 ([] ++ [it]) wN ([] ++ trA) (LOut, wA)).
  assert (Hf3 : forall q, had (Sst f3 q) = B1 ++ hd2) by (intros q; unfold f3; rewrite (had_more _ _ _ [] trA _ (LOut, wN)), VA, app_nil_r; apply Hf2).
  assert (Hc3 : starts (had (Sst f3 q0)) (B1 ++ hd2)) by (rewrite Hf3; apply starts_refl).
  assert (A9 : goes (g0 unit top CF B1) (Gst (B1 ++ hd2) (Sst f3 (fst X3)) (snd X3) t_post (I (J None (Some keptP) [] false hP fin1 ls1) false fin1) [Tev 0 true fin1])).
  { refine (goes_goes _ _ _ A8 (star_goes (B1 ++ hd2) f2 (fst X3) (snd X3) t_post (I (J None (Some keptP) [] false hP fin1 ls1) false fin1) [Tev 0 true fin1] trA (LOut, wA) N1 RA _ _)).
    - cbn [i_wire]. rewrite I3. apply starts_refl. - change (starts (had (Sst f3 (fst X3))) (B1 ++ hd2)). rewrite Hf3. apply starts_refl. }
  assert (A10 : goes (g0 unit top CF B1) (Gst (B1 ++ hd2) (Sst f3 (fst X4)) (snd X4) t_post (I (J None (Some keptP) [] false hP fin1 ls1) false fin1) [Tev 0 true fin1])).
  { refine (then_read _ _ _ _ _ _ X3 3 h_part X4 A9 x4_eq _ Hc3 N1 _ (or_introl SA) HA); [cbn [i_wire]; rewrite I3; vm_compute; reflexivity|rewrite N2, N3, N4, N5; reflexivity]. }
  pose proof (then_x _ _ _ _ _ _ in1 X4 cC X5 A10 eq_refl run_C O2 Hc3) as A11.
  pose proof (then_net _ _ _ _ _ _ _ th A11 ltac:(unfold sent_of, p_of; cbn [s_q]; rewrite T5; vm_compute; reflexivity)) as A12.
  (* nginx reads it *)
  set (U2 := Upto false (B1 ++ hd2) (Sst f3 (fst X5)) (snd X5) (t_post ++ th) fin1 [Tev 0 true fin1] (g0 unit top CF B1)).
  assert (P0 : U2 (J None (Some keptP) [] false hP fin1 ls1)) by (intros _; exists false; split; [exact A12|reflexivity]).
  pose proof (upto_step _ _ _ _ _ _ _ _ _ _ P0 (JNew _ _ _ _ _ _ _ _ _ (Some keptP) [] hP fin1 ls1 7 (start_in kP [] fresh0) [] ltac:(apply (BLater _ _ keptP); repeat split)) eq_refl ltac:(eexists; split; reflexivity)) as P1. fold U2 in P1.
  destruct (lets_along Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw callsP [] U2 (upto_step false _ _ _ _ _ _ _) _ _ M1 (Obj 7 (start_in kP [] fresh0) false true false [] false (start_in kP [] fresh0) None ([] ++ hP ++ [])) (Some keptP) [] (hP ++ []) fin1 ls1 eq_refl eq_refl
    ltac:(intros m _ R; destruct (head_only _ _ _ _ _ _ _ _ _ _ R eq_refl) as [Q|(? & _ & _ & N)]; auto) P1) as (e2 & Q2' & P2).
  assert (e2 = enc th) as ->. { rewrite Gm in Q2'. change (kP ++ enc th = (kP ++ []) ++ e2) in Q2'. rewrite app_nil_r in Q2'. apply app_inv_head in Q2'. auto. }
  unfold with_req in P2. cbn [o_adr o_hand o_left o_sent o_rest o_keep o_beg o_at o_tb] in P2. rewrite !app_nil_r in P2.
  pose proof (upto_step _ _ _ _ _ _ _ _ _ _ P2 (JHand _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rk Kr) eq_refl ltac:(eexists; split; reflexivity)) as P3. rewrite Rk in P3. cbn [negb] in P3.
  destruct P3 as (t3 & G1 & Et3); [exists []; rewrite app_nil_r; vm_compute; reflexivity|]. cbn [j_cur] in Et3. subst t3.
  match type of G1 with goes _ ?g => match g with HccFeed.Gst _ ?c0 ?s ?l ?r (I ?j _ ?w) ?E => 
    pose proof (GoS _ _ _ (Go0 g) (G100 unit top CF kf 1024 IRw callsP gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Waits B1 [] c0 s l r E j w _ eq_refl eq_refl eq_refl eq_refl An)) as B1' end; set (g1 := g) in * end.
  (* the 100, and back to the client *)
  unfold now in B1'. cbn [j_cur j_lives o_left ls1 length app] in B1'.
  pose proof (then_x _ _ _ _ _ _ in2 X5 cD X6 B1' eq_refl run_D O3 Hc3) as B2.
  match type of B2 with goes _ ?g => set (g2 := g) in * end.
  assert (B3 : Gs g2 (HccFeed.Gst unit (g_c unit g2 ++ bd) (g_s unit g2) (g_l unit g2) (g_r unit g2) (g_n unit g2) (g_e unit g2))).
  { apply (GClient unit top CF kf 1024 IRw callsP gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Waits B1 []). right. unfold out_of, p_of. cbn [g_s g2 s_q]. rewrite W6. apply starts_refl. }
  cbn [g_c g_s g_l g_r g_n g_e g2] in B3. match type of B3 with Gs _ ?g => set (g3 := g) in * end.
  (* the body, through HAProxy *)
  set (f4 := move unit f3 (HapDemux.DFwd unit bd bd) (LOut, wB)). set (f5 := move unit f4 (DEnter unit) y1). set (f6 := move unit f5 (DDone unit) y2). set (f7 := move unit f6 (DReturn unit) (LOut, wC)).
  assert (Hf4 : forall q, had (Sst f4 q) = (B1 ++ hd2) ++ bd) by (intros q; unfold f4, move; rewrite (had_more _ _ _ _ _ _ (LOut, wA)); change (had (Sst f3 q) ++ d_recvd unit [HapDemux.DFwd unit bd bd] = (B1 ++ hd2) ++ bd); rewrite Hf3; reflexivity).
  assert (Hf5 : forall q, had (Sst f5 q) = (B1 ++ hd2) ++ bd) by (intros q; unfold f5, move; rewrite (had_more _ _ _ _ _ _ (LOut, wB)); change (had (Sst f4 q) ++ [] = (B1 ++ hd2) ++ bd); rewrite Hf4; apply app_nil_r).
  assert (Hf6 : forall q, had (Sst f6 q) = (B1 ++ hd2) ++ bd) by (intros q; unfold f6, move; rewrite (had_more _ _ _ _ _ _ y1); change (had (Sst f5 q) ++ [] = (B1 ++ hd2) ++ bd); rewrite Hf5; apply app_nil_r).
  assert (Hf7 : forall q, had (Sst f7 q) = (B1 ++ hd2) ++ bd) by (intros q; unfold f7, move; rewrite (had_more _ _ _ _ _ _ y2); change (had (Sst f6 q) ++ [] = (B1 ++ hd2) ++ bd); rewrite Hf6; apply app_nil_r).
  assert (Hc7 : starts (had (Sst f7 q0)) ((B1 ++ hd2) ++ bd)) by (rewrite Hf7; apply starts_refl).
  assert (I6' : starts (p_in (q_p (fst X6))) (i_wire (g_n unit g3))) by (rewrite I6; apply starts_refl). assert (I7' : starts (p_in (q_p (fst X7))) (i_wire (g_n unit g3))) by (rewrite I7; apply starts_refl).
  assert (C1 : goes g3 (Gst ((B1 ++ hd2) ++ bd) (Sst f4 (fst X7)) (snd X7) (t_post ++ th) (g_n unit g3) (g_e unit g3))).
  { eapply GoS; [apply Go0|]. destruct x6_st as (st & Est & _). rewrite x7_eq. refine (more_x _ f3 _ _ _ X6 _ (LOut, wB) bd h_part h_exp 3 I6' _ K1 StB HA HB' _ ltac:(discriminate) K2 K3 _); [rewrite Hf4; apply starts_refl|change (cur unit f3) with wA; cbn [snd]; rewrite DB, DA; reflexivity|rewrite Est; discriminate]. }
  assert (C2 : goes g3 (Gst ((B1 ++ hd2) ++ bd) (Sst f5 (fst X7)) (snd X7) (t_post ++ th) (g_n unit g3) (g_e unit g3))).
  { refine (GoS _ _ _ C1 (same_x _ f4 _ _ _ (fst X7) _ _ y1 I7' _ Y1 (eq_trans H1' (eq_sym HB')))). change (starts (had (Sst f5 (fst X7))) ((B1 ++ hd2) ++ bd)). rewrite Hf5. apply starts_refl. }
  assert (C3 : goes g3 (Gst ((B1 ++ hd2) ++ bd) (Sst f6 (fst X7)) (snd X7) (t_post ++ th) (g_n unit g3) (g_e unit g3))).
  { refine (GoS _ _ _ C2 (same_x _ f5 _ _ _ (fst X7) _ _ y2 I7' _ Y2 (eq_trans H2' (eq_sym H1')))). change (starts (had (Sst f6 (fst X7))) ((B1 ++ hd2) ++ bd)). rewrite Hf6. apply starts_refl. }
  assert (C4 : goes g3 (Gst ((B1 ++ hd2) ++ bd) (Sst f7 (fst X7)) (snd X7) (t_post ++ th) (g_n unit g3) (g_e unit g3))).
  { refine (GoS _ _ _ C3 (same_x _ f6 _ _ _ (fst X7) _ _ (LOut, wC) I7' _ Y3 (eq_trans HC' (eq_sym H2')))). change (starts (had (Sst f7 (fst X7))) ((B1 ++ hd2) ++ bd)). rewrite Hf7. apply starts_refl. }
  pose proof (then_x _ _ _ _ _ _ in2 X7 cE X8 C4 eq_refl run_E O4 Hc7) as C5.
  pose proof (then_net _ _ _ _ _ _ _ bd C5 ltac:(unfold sent_of, p_of; cbn [s_q]; rewrite T8; vm_compute; reflexivity)) as C6.
  (* and nginx *)
  cbn [g_n g_e g3 g2] in C6. match type of C6 with goes _ (HccFeed.Gst _ ?c0 ?s ?l ?r (I ?j ?t ?w) ?E) => set (U3 := Upto true c0 s l r w E g3); assert (R0 : U3 j) by (intros _; exists true; split; [exact C6|reflexivity]) end.
  assert (Nb : forall m, Star (IVNgxCaller.St (IVNgxCaller.body_of rq h k) (with_keep rq rk) lh (trn ++ [CaClose])) m -> Star m s2 -> m = s2 \/ forall h k, c_ph m <> IVNgxCaller.PClose h k).
  { intros m R _. right. exact (in_body_on _ _ _ _ _ _ _ Kr R). }
  match type of R0 with U3 (J (Some ?o) ?nx ?out _ ?g ?w ?ls) => destruct (lets_along Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw callsP [] U3 (upto_step true _ _ _ _ _ _ _) _ _ M2 o nx out g w ls eq_refl eq_refl Nb R0) as (e3 & Q3' & R1) end.
  assert (e3 = enc bd) as ->. { rewrite Es2, Gn in Q3'. change (kP ++ enc th ++ enc bd = (kP ++ enc th) ++ e3) in Q3'. rewrite <- app_assoc in Q3'. apply app_inv_head, app_inv_head in Q3'. auto. }
  assert (Ac2 : accepted s2) by (do 3 eexists; exact Es2).
  unfold with_req in R1. cbn [o_adr o_hand o_left o_sent o_rest o_keep o_beg o_at o_tb] in R1.
  pose proof (upto_step _ _ _ _ _ _ _ _ _ _ R1 (JBody _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ac2) eq_refl ltac:(eexists; split; reflexivity)) as R2.
  pose proof (answer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rep true) R2 ltac:(exists []; rewrite app_nil_r; vm_compute; reflexivity) Hd2 (rep_ok true) eq_refl) as C7. rewrite Md2 in C7. fold (nt true) in C7. fold fin1 in C7. cbn [app length Nat.pred ls1] in C7.
  pose proof (then_x _ _ _ _ _ _ in4 X8 cF X9 C7 eq_refl run_F OF Hc7) as C8.
  match type of C8 with goes _ ?g => set (g4 := g) in * end.
  exists g1, g2, g3, g4. split; [exact (goes_run _ _ (GR0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) G1)|]. split; [exact B2|]. split; [exact B3|]. split; [exact C8|].
  split; [|split; [|split]].
  - split; [reflexivity|]. split; [exact DA|]. split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [exact W5|reflexivity].
  - do 2 (split; [first [reflexivity|exact DA]|]). split; [reflexivity|]. split; [exact W6|]. do 4 (split; [reflexivity|]). split; [exact HA|]. split; [exact GA|]. split; [exact SA|]. split; [exact CA|].
    intros [|[|n]] w0 q E1 E2 _; [injection E1 as <-; injection E2 as <-; exact FP|injection E1 as <-; injection E2 as <-; exact FA|destruct n; discriminate E1].
  - split; [symmetry; apply app_assoc|exact DA].
  - split; [symmetry; apply app_assoc|]. split; [apply DC|]. split; [rewrite th_cut; symmetry; apply app_assoc|]. split; [vm_compute; reflexivity|]. do 4 (split; [reflexivity|]). split; [apply DC|].
    split; [constructor; [exact FP|constructor; [exact FC|constructor]]|]. split; [reflexivity|]. split; [intros o Eo; injection Eo as <-; reflexivity|].
    rewrite app_assoc, <- (Hf7 q0). unfold HS1.arrived. change (HS1.x_start (exec_of unit g4)) with b0. unfold b0. rewrite begin_buf. reflexivity.
Qed.

(** ** Every run with this client

    Not only the run above: whenever HAProxy has an octet of the second body,
    the 100 is in its output already. *)
Lemma out_grows s l s' l' : Hst s l s' l' -> exists x, Out s' = Out s ++ x.
Proof.
  intros S. destruct S as [| | | |f p ic l p' Sp _| | |]; unfold out_of, p_of; cbn [s_q q_p]; try (exists []; symmetry; apply app_nil_r); [|eexists; reflexivity].
  destruct Sp; cbn [p_out]; first [exists []; symmetry; apply app_nil_r|eexists; reflexivity].
Qed.
Theorem body_waits g : Grun g -> length (had (g_s unit g)) <= upto \/ starts (out1 ++ s100) (Out (g_s unit g)).
Proof.
  intros R. assert (I : length (g_c unit g) <= upto \/ starts (out1 ++ s100) (Out (g_s unit g))).
  { induction R as [|g g' R IH S]; [left; apply Nat.leb_le; vm_compute; reflexivity|]. destruct S; cbn [g_c g_s] in *; auto.
    destruct IH as [IH|IH]; [auto|right]. destruct (out_grows _ _ _ _ H) as (x & ->). apply starts_app. exact IH. }
  destruct I as [I|I]; [left|auto]. destruct (ca_client _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (causal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R)) as (z & E). rewrite E, length_app in I. lia.
Qed.

(** ** The state of IV768 satisfies the premises of [feed_ngx] *)
Local Abbreviation QS := [q_post; q_exp].
Lemma plain_qs : Forall Plain QS.
Proof. repeat constructor; try discriminate; vm_compute; reflexivity. Qed.
Lemma writes_qs c : starts c (B1 ++ hd2 ++ bd) -> Writes QS [] c.
Proof. intros S. unfold Writes. replace (xs (map ser QS ++ [])) with (B1 ++ hd2 ++ bd) by (vm_compute; reflexivity). exact S. Qed.
Theorem waits_arriving : exists g st, Grun g /\ Arriving unit 1024 B1 QS [] g h_part st /\ s_put st = th /\ g_c unit g = B1 ++ hd2 /\ Out (g_s unit g) = out1 ++ s100 /\ front_data g = [].
Proof.
  destruct waits_run as (g1 & g2 & g3 & g4 & R1 & R2 & _ & _ & _ & (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13) & _). destruct x6_st as (st & Es & Ep). destruct x6_at as (K1 & K2 & K3).
  exists g2, st. split; [exact (goes_run _ _ R1 R2)|]. split; [|auto 6]. split; rewrite ?A7, ?A8; auto.
  - exact plain_qs. - apply Nat.leb_le. vm_compute. reflexivity. - apply writes_qs. rewrite A1. exists bd. apply app_assoc.
  - exists 3. auto. - rewrite A12. discriminate.
Qed.

(** ** The verdict *)
Local Abbreviation READING := (Reading unit top CF kf 1024 QS [] []).
Definition ends4 (c : nat) : nat := nth c [0; length out1; length (out1 ++ s100); length (out1 ++ s100 ++ out1)] 0.
Theorem waits_safe : exists g, Grun g /\ HccFeed.Done unit 1024 B1 QS [] g /\ READING (exec_of unit g) [] None (i_j (g_n unit g)) /\ g_e unit g = E4 /\ Out (g_s unit g) = out1 ++ s100 ++ out1 /\
  forall cd, cd <= 3 -> exists o u fqs Wc Rc Wu Ru b1 b2 mc mu, let e := merge o u fqs Wc Rc Wu Ru b1 b2 (put 0 E4) (length (l_R (g_l unit g))) (l_W (g_l unit g)) cd mc mu in
    HCCv1.WF e /\ HCCv1.Consistent e /\ HCCv1.Safe e /\ (forall rp eof, cl_events rp eof (firstn (ends4 cd) (out1 ++ s100 ++ out1)) cd [m_post; m_post] 0 0 = firstn cd (evs (l_W (g_l unit g)))).
Proof.
  destruct waits_run as (g1 & g2 & g3 & g & R1 & R2 & R3 & R4 & _ & _ & _ & (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13)).
  assert (G : Grun g) by exact (goes_run _ _ (goes_run _ _ R1 R2) (goes_goes _ _ _ (GoS _ _ _ (Go0 _) R3) R4)). destruct x_out as (_ & _ & W9). assert (Eo : Out (g_s unit g) = out1 ++ s100 ++ out1) by (unfold out_of; rewrite A7; exact W9).
  assert (D : HccFeed.Done unit 1024 B1 QS [] g).
  { split; auto; [exact plain_qs|apply Nat.leb_le; vm_compute; reflexivity|apply writes_qs; rewrite A1; apply starts_refl|rewrite A8; reflexivity|rewrite A7]. unfold NgxHF.Short. rewrite x9_log. vm_compute. discriminate. }
  assert (Re : READING (exec_of unit g) [] None (i_j (g_n unit g))).
  { split; [apply HapPartial.AhNone; left; reflexivity| |exact (ConnSafe.sers_texts [] ltac:(constructor))|intros w E; discriminate E|intros o Oo Lo; rewrite (A12 o Oo) in Lo; discriminate Lo].
    destruct (writes_qs _ (starts_refl _)) as (z & E). exists z. rewrite A13, E. reflexivity. }
  exists g. do 5 (split; [assumption|]). intros cd Lc. pose proof (fun x X => proj1 (okP x X)) as Y1. pose proof (fun x X => proj2 (okP x X)) as Y2.
  destruct (feed_observed unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ callsP _ _ _ _ _ _ Asks100 Waits B1 [] QS [] (fun i X => X) Y1 Y2 NgxHFWitness.calls HapStops.cf_stops g [] [] None cxh (firstn (ends4 cd) (out1 ++ s100 ++ out1)) cd G D Re)
    as (o & u & fqs & Wc & Rc & Wu & Ru & b1 & b2 & mc & mu & V1 & V2 & V3 & _ & _ & V4).
  - repeat constructor; vm_compute; reflexivity.
  - rewrite A6, x9_W. intros x s Ix. repeat (destruct Ix as [Ix|Ix]; [injection Ix as _ <-; discriminate|]). destruct Ix.
  - rewrite Eo. exists (skipn (ends4 cd) (out1 ++ s100 ++ out1)). symmetry. apply firstn_skipn.
  - rewrite A6, x9_W. exact Lc.
  - rewrite A6, x9_W. intros p x Lp Ep. do 4 (destruct cd as [|cd]; [do 3 (destruct p as [|p]; [try lia; injection Ep as <-; apply Nat.leb_le; vm_compute; reflexivity|]); destruct p; discriminate Ep|]). lia.
  - rewrite A5 in *. exists o, u, fqs, Wc, Rc, Wu, Ru, b1, b2, mc, mu. split; [exact V1|]. split; [exact V2|]. split; [apply V3; constructor|exact V4].
Qed.
