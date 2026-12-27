(** * IV796 to IV798: two requests that each wait for their 100, on one
      connection to nginx

    A client that waits, HAProxy and nginx in time ([HccLate.kgrun]).  Both
    requests are the POST of [HccFeedWit] with "Expect: 100-continue"; each
    body is sent only when the 100 for it stands in HAProxy's output
    ([Waits2]; as in [HccFeedWit] the way from that output to the client is
    not modelled, IV-O417).

    [both_wait] is one run with six moments, three for each request:

    - [a1], [b1]: HAProxy has written the header section on, and nginx has
      read it.  The client has not sent the body;
    - [a2], [b2]: HAProxy has put nginx's 100 out.  Still no octet of the
      body was sent;
    - [a3], [b3]: the body was sent, written on, read and answered, and the
      response is relayed.  At [a3] nginx has gone on to the next request
      ([NgxLateRun.KLate]): the object of the first request is freed, the
      connection is open, and nothing of the second request was sent.

    [NgxJoint.JKeep] cannot take the step to [a3]: it asks that nothing was
    read behind the header section, and both lives have the five octets of the
    body there ([Late_life]).

    [both_wait_at] says besides what nginx holds at [b2].

    [both_safe]: the verdict of HCC v1 on [b3], for five places of the client
    in the one output.  These are five observations of one state, not five
    runs.  [both_order]: in every run with this client, HAProxy has an octet
    of a body only after the 100 for it is in its output.

    [read_ahead] (IV798), for nginx alone: the read of the body gives octets
    of the next request too, and that request begins on them.  The C code
    bounds that read, so this is a run of the wider model only.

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
From IVLife Require Import HccPartial RespCut RespEvents HccExpand HccMerge HapInterim NgxInterim HccInterim HccInterimWit HapFeed HapFeedOut HapFeedSrc HccFeed HccFeedWit NgxLate NgxLateRun NgxLateNext HccLate.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecHash.
From IVLife Require HapNgxWit ConnWit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** nginx: one request, its body later than its header section *)
Definition nT : nat := Eval vm_compute in length th.
(** The header's buffer at the empty line: nginx has put NULs into the lines
    that are done. *)
Definition memT : list Z := Eval vm_compute in NW.nul_at [25; 36; 44; 58; 74; 77]%nat (enc th).
Definition handT : SpecHandoff.handoff := Eval vm_compute in SpecHandoff.mkHand memT nT [] SpecRequestInit.new_request.
Definition keptT : SpecBodyEnd.kept := Eval vm_compute in SpecBodyEnd.mkKept memT nT 5 handT.
(** The call of [ngx_http_copy_pipelined_header]: both buffers are used up. *)
Definition copyT : SpecBodyEnd.copied := Eval vm_compute in SpecBodyEnd.mkCopied [] [] handT.
Definition none1 (x : SE.kept) : Prop := False.
Definition calls1 (c : SE.copied) : Prop := c = copyT.
Lemma ok1 c : calls1 c -> SE.copied_ok c.
Proof. intros ->. split; [vm_compute; reflexivity|split; vm_compute; reflexivity]. Qed.
(** The body reader: nothing in the header's buffer; one read of the body,
    with the bound of the C code; the filter. *)
Definition readT : rst := Rst [] true [] 0 (enc bd) (enc bd).
Lemma reader1 : rrun true (skipn nT memT) 5 readT.
Proof.
  assert (R1 : rrun true (skipn nT memT) 5 (Rst [] true [] 5 [] [])) by (eapply RRS; [apply RR0|]; exact (RIn true [] [] 5 [] [])).
  assert (R2 : rrun true (skipn nT memT) 5 (Rst [] true (enc bd) 5 [] (enc bd))) by (eapply RRS; [exact R1|]; apply (RRecv true [] [] 5 [] [] (enc bd)); [lia|discriminate|intros _; vm_compute; discriminate]).
  eapply RRS; [exact R2|]. exact (RTake true [] (enc bd) 5 [] (enc bd)).
Qed.
Lemma hand1 : LateHand calls1 keptT (enc bd).
Proof. exists copyT, readT. split; [reflexivity|]. split; [exact (rrun_wide _ _ _ _ reader1)|]. repeat split. Qed.

Local Abbreviation Star := (CStar Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep).
Local Abbreviation fresh0 := ConnWit.NgxC.fresh0.
Local Ltac norm := match goal with |- CStar _ _ _ _ _ _ (IVNgxCaller.St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (phase_norm _ _ _ _ _ _ p p'); [vm_compute; reflexivity|] end.
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1%Z); [first [eapply HK.HpSome; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; discriminate|vm_compute; reflexivity]|apply HK.HpNone; left; vm_compute; reflexivity]|vm_compute; discriminate].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1%Z); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].
Local Ltac to_body := norm; eapply CS1; [eapply SEmpty; vm_compute; reflexivity|]; norm; eapply CS1; [apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]|]; norm.
Local Ltac to_last := norm; eapply CS1; [host_ok|]; norm; eapply CS1; [store|]; norm; eapply CS1; [store|]; norm; eapply CS1; [store|]; to_body.
Local Ltac held := eexists; split; [exists (@nil Z); do 3 eexists; split; [vm_compute; eexists; split; [do 3 eexists; split; [first [eapply ST.SpOrigin; vm_compute; first [reflexivity|discriminate]]|reflexivity]|reflexivity]|reflexivity]|vm_compute; reflexivity].
(** From the start behind [K] to the end of the header section, and with the
    body to the end of the request. *)
Definition OneLife (K : list Z) : Prop := exists h k q ls tr r, let m := IVNgxCaller.St (IVNgxCaller.PClose h k) q ls tr in let n := IVNgxCaller.St (IVNgxCaller.body_of q h k) (with_keep q r) ls (tr ++ [CaClose]) in
  Star (start_in K [] fresh0) m /\ got (c_ph m) = K ++ enc th /\ gKeep (Q.ka_of q) r /\ (r =? 0)%Z = false /\ got (c_ph n) = K ++ enc th /\ Asks100 n /\ (K = [] -> ExitAt m keptT) /\
  ((exists c, c_ph n = IVNgxCaller.PLen c /\ BSC.l_rest c = 5%Z /\ NgxPartial.Counted n /\ NgxLife.scan n <> None) /\ (HSC.h_d h + (k + 1))%Z = Z.of_nat (length K + length th)) /\
  exists s, Star n s /\ (exists out, c_ph s = IVNgxCaller.PEnd (EAcc (K ++ enc th ++ enc bd) (Z.of_nat (length K + length t_exp)) out)) /\ exists d, NgxJoint.Held s d /\ req_method d = m_post.
Local Ltac life := do 6 eexists; cbv zeta; split;
  [eapply CS1; [apply SLine; apply CL.LAgain; vm_compute; reflexivity|]; norm; eapply CS1; [apply SLine; apply (CL.LRead _ (enc th))|]; norm; eapply CS1; [eapply SLineOk; vm_compute; reflexivity|]; to_last; apply CS0|];
  split; [vm_compute; reflexivity|]; split; [reflexivity|]; split; [vm_compute; reflexivity|]; split; [vm_compute; reflexivity|]; split; [vm_compute; reflexivity|];
  split; [first [intros X; discriminate X|intros _; do 2 eexists; split; [reflexivity|]; split; [split; [vm_compute; split; discriminate|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; reflexivity]|split; [vm_compute; discriminate|vm_compute; reflexivity]]]|];
  split; [split; [eexists; split; [vm_compute; reflexivity|]; split; [vm_compute; reflexivity|]; split; [vm_compute; discriminate|vm_compute; discriminate]|vm_compute; reflexivity]|];
  eexists; split;
  [norm; eapply CS1; [apply SLen; apply BSC.LReset; vm_compute; reflexivity|]; norm; eapply CS1; [apply SLen; apply (BSC.LRead _ (enc bd))|]; norm; eapply CS1; [apply SLen; apply (BSC.LTake _ 5); vm_compute; [split; [reflexivity|discriminate]|discriminate]|]; norm; eapply CS1; [apply SLenEnd; vm_compute; reflexivity|]; norm; apply CS0|];
  split; [eexists; vm_compute; reflexivity|]; held.
Lemma life_a : OneLife []. Proof. life. Qed.
Lemma life_b : OneLife memT. Proof. life. Qed.

(** ** HAProxy: the states between *)
Definition i1 : bytes := s100.
Definition i2 : bytes := i1 ++ fin1.
Definition i3 : bytes := i2 ++ s100.
Definition i4 : bytes := i3 ++ fin1.
Definition Y1 := hread (q0, l0) 3 h_part.
Definition Y2 := get (hgo [] Y1 cC).
Definition Y3 := get (hgo i1 Y2 cD).
Definition Y4 := hmore Y3 h_exp bd.
Definition Y5 := get (hgo i1 Y4 cE).
Definition Y6 := get (hgo i2 Y5 cB).
Definition Z1 := hread Y6 3 h_part.
Definition Z2 := get (hgo i2 Z1 cC).
Definition Z3 := get (hgo i3 Z2 cD).
Definition Z4 := hmore Z3 h_exp bd.
Definition Z5 := get (hgo i3 Z4 cE).
Definition Z6 := get (hgo i4 Z5 cF).
Definition Ends (x : qst * lst) (i o t : bytes) : Prop := p_in (q_p (fst x)) = i /\ p_out (q_p (fst x)) = o /\ sent x = t.
Local Ltac all_vm := repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity.
Lemma run_1 : hgo [] Y1 cC = Some Y2 /\ hgo i1 Y2 cD = Some Y3 /\ hgo i1 Y4 cE = Some Y5 /\ hgo i2 Y5 cB = Some Y6. Proof. all_vm. Qed.
Lemma run_2 : hgo i2 Z1 cC = Some Z2 /\ hgo i3 Z2 cD = Some Z3 /\ hgo i3 Z4 cE = Some Z5 /\ hgo i4 Z5 cF = Some Z6. Proof. all_vm. Qed.
Lemma puts_1 : Forall Out_ok (qputs Y1 cC) /\ Forall Out_ok (qputs Y2 cD) /\ Forall Out_ok (qputs Y4 cE) /\ Forall Out_ok (qputs Y5 cB).
Proof.
  repeat match goal with |- _ /\ _ => split end; try (match goal with |- Forall _ ?x => assert (X : x = []) by (vm_compute; reflexivity); rewrite X end; constructor).
  assert (X : qputs Y5 cB = [value_of m_post (rep true)]) by (vm_compute; reflexivity). rewrite X. constructor; [exact (value_out _ _ (rep_ok true))|constructor].
Qed.
Lemma puts_2 : Forall Out_ok (qputs Z1 cC) /\ Forall Out_ok (qputs Z2 cD) /\ Forall Out_ok (qputs Z4 cE) /\ Forall Out_ok (qputs Z5 cF).
Proof.
  repeat match goal with |- _ /\ _ => split end; try (match goal with |- Forall _ ?x => assert (X : x = []) by (vm_compute; reflexivity); rewrite X end; constructor).
  assert (X : qputs Z5 cF = [value_of m_post (rep true)]) by (vm_compute; reflexivity). rewrite X. constructor; [exact (value_out _ _ (rep_ok true))|constructor].
Qed.
(** Received, given to the client, sent to nginx. *)
Lemma ends_1 : Ends Y2 ([]) ([]) (th) /\ Ends Y3 (i1) (s100) (th) /\ p_in (q_p (fst Y4)) = i1 /\ Ends Y5 (i1) (s100) (th ++ bd) /\ Ends Y6 (i2) (s100 ++ out1) (th ++ bd). Proof. unfold Ends. all_vm. Qed.
Lemma ends_2 : Ends Z2 (i2) (s100 ++ out1) ((th ++ bd) ++ th) /\ Ends Z3 (i3) (s100 ++ out1 ++ s100) ((th ++ bd) ++ th) /\ p_in (q_p (fst Z4)) = i3 /\ Ends Z5 (i3) (s100 ++ out1 ++ s100) ((th ++ bd) ++ th ++ bd) /\
  Ends Z6 (i4) (s100 ++ out1 ++ s100 ++ out1) ((th ++ bd) ++ th ++ bd). Proof. unfold Ends. all_vm. Qed.
Definition is_none {T} (x : option T) : bool := match x with Some _ => false | None => true end.
Definition idle (x : qst * lst) (n : nat) : Prop := p_got (q_p (fst x)) = n /\ p_wait (q_p (fst x)) = None /\ p_fcur (q_p (fst x)) = None /\ p_fend (q_p (fst x)) = false /\ p_heap (q_p (fst x)) 3 = None.
Definition busy (x : qst * lst) (n : nat) : Prop := p_got (q_p (fst x)) = n /\ p_bcur (q_p (fst x)) = Some 3 /\ p_fcur (q_p (fst x)) = Some 3 /\ is_none (b_cur (p_back (q_p (fst x)))) = false.
Lemma at_1 : idle (q0, l0) 0 /\ busy Y3 1 /\ idle Y6 1 /\ busy Z3 2. Proof. unfold idle, busy. all_vm. Qed.
Lemma states_eq : Y1 = hread (q0, l0) 3 h_part /\ Y4 = hmore Y3 h_exp bd /\ Z1 = hread Y6 3 h_part /\ Z4 = hmore Z3 h_exp bd. Proof. repeat split. Qed.
Definition W5 : list wev := [(Ev 0 false (0, 25), Some 0); (Ev 0 true (25, 120), Some 1); (Ev 1 false (120, 145), Some 2); (Ev 1 true (145, 240), Some 3)].
Lemma z6_W : l_W (snd Z6) = W5. Proof. vm_compute. reflexivity. Qed.
Lemma z6_log : b_log (p_back (q_p (fst Z6))) = [(phi0, h_exp); (phi0, h_exp)]. Proof. vm_compute. reflexivity. Qed.
Global Opaque Y1 Y2 Y3 Y4 Y5 Y6 Z1 Z2 Z3 Z4 Z5 Z6.

(** ** The client

    The header section of the first request; its body when a 100 stands in
    HAProxy's output, and the header section of the second at any time after
    it; the second body when the 100 for it stands there too. *)
Definition len1 : nat := Eval vm_compute in length hd2.
Definition len2 : nat := Eval vm_compute in length (hd2 ++ bd ++ hd2).
Definition Waits2 : policy := fun c out x => length (c ++ x) <= len1 \/ (length (c ++ x) <= len2 /\ starts s100 out) \/ starts (s100 ++ out1 ++ s100) out.

Local Abbreviation Q1 := (quiet_stages unit top CF).
Local Abbreviation Ds := (DStar unit Q1 (no_undo unit) 1024).
Local Abbreviation IRw := (fun i : SI.req_init => i = SI.new_request).
Local Abbreviation Gs := (kgstep unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Waits2 hd2 []).
Local Abbreviation Grun := (kgrun unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Waits2 hd2 []).
Local Abbreviation Hst := (sstep unit Q1 kf 1024).
Local Abbreviation Jst := (jstep Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 []).
Local Abbreviation Gst := (Gst unit).
Local Abbreviation Sst := (Sst unit).
Local Abbreviation had := (had unit hd2).
Local Abbreviation got_of g := (j_got (i_j (g_n unit g))).
Local Abbreviation Out := (out_of unit).
Inductive goes (g : gst unit) : gst unit -> Prop :=
| Go0 : goes g g
| GoS g1 g2 : goes g g1 -> Gs g1 g2 -> goes g g2.
Lemma goes_run g g' : Grun g -> goes g g' -> Grun g'.
Proof. intros R. induction 1; [exact R|econstructor; eassumption]. Qed.
Lemma goes_goes a b c : goes a b -> goes b c -> goes a c.
Proof. intros R. induction 1; [exact R|econstructor; eassumption]. Qed.

(** *** HAProxy's part

    A step of it, with what it has of the client in front of [c0] and what it
    has of nginx in front of [w]. *)
Definition Hone (c0 w : bytes) (s : sst unit) (l : lst) (s' : sst unit) (l' : lst) : Prop := sstep unit Q1 kf 1024 s l s' l' /\ starts (had s') c0 /\ starts (p_in (p_of unit s')) w.
Inductive Hchain (c0 w : bytes) (s : sst unit) (l : lst) : sst unit -> lst -> Prop :=
| HC0 : Hchain c0 w s l s l
| HCS s1 l1 s2 l2 : Hchain c0 w s l s1 l1 -> Hone c0 w s1 l1 s2 l2 -> Hchain c0 w s l s2 l2.
Lemma chain_app c0 w s l s1 l1 s2 l2 : Hchain c0 w s l s1 l1 -> Hchain c0 w s1 l1 s2 l2 -> Hchain c0 w s l s2 l2.
Proof. intros A. induction 1; [exact A|econstructor; eauto]. Qed.
Lemma one_goes c0 s l s' l' r n E : Hone c0 (i_wire n) s l s' l' -> Gs (Gst c0 s l r n E) (Gst c0 s' l' r n E).
Proof. intros (S & Hc & Wi). apply KHap; assumption. Qed.
Lemma chain_goes c0 s l s' l' r n E : Hchain c0 (i_wire n) s l s' l' -> goes (Gst c0 s l r n E) (Gst c0 s' l' r n E).
Proof. induction 1; [constructor|eapply GoS; [eassumption|apply one_goes; assumption]]. Qed.
Lemma hdo_one c0 f w q l c q' l' : hdo w (q, l) c = Some (q', l') -> (forall a rq v why, c = QP MPut -> p_fcur (q_p q) = Some a -> p_heap (q_p q) a = Some (Strm_obj rq (Some (v, why))) -> Out_ok v) -> starts (had (Sst f q)) c0 ->
  Hone c0 w (Sst f q) l (Sst f q') l'.
Proof.
  unfold hdo. destruct (is_read c) eqn:Rd; [discriminate|]. destruct (qdo (q, l) c) as [[q1 l1]|] eqn:H; [|discriminate]. cbn [fst]. destruct (starts_b _ _) eqn:Wi; [|discriminate]. intros X N Hc. injection X as -> ->. apply starts_ok in Wi.
  split; [|split; [exact Hc|exact Wi]]. clear Wi Hc. destruct q as [p ic]. cbn [q_p] in *. destruct c as [c| |]; cbn [qdo] in H.
  - destruct (pdo p c) as [p'|] eqn:Ep; [|discriminate]. match type of H with (if ?x then _ else _) = _ => destruct x eqn:G; [discriminate|] end. injection H as <- <-.
    apply COther; [apply (pdo_step _ _ _ _ _ Ep); destruct c; cbn; auto; [discriminate Rd|intros a rq v why; apply N; reflexivity]|].
    intros S0 S1 a Ea. rewrite S0, S1, Ea in G. cbn in G. destruct (ic a); [reflexivity|discriminate G].
  - destruct (p_bcur p) as [a|] eqn:Eb; [|discriminate]. destruct (b_cur (p_back p)) as [st|] eqn:Ec; [|discriminate]. destruct (p_heap p a) eqn:Eh; [|discriminate]. destruct (s_put st) eqn:Es; [discriminate|]. destruct (p_res p) eqn:Er; [discriminate|].
    match type of H with (if ?x then _ else _) = _ => destruct x eqn:G; [|discriminate] end. apply andb_true_iff in G as (G1 & G2). apply bytes_eqb_eq in G2. injection H as <- <-.
    eapply (CRead100 unit Q1 kf 1024 f p ic l a st s100 (skipn (length s100) (skipn (p_pos p) (p_in p))) w100); [exact Eb|rewrite Eh; discriminate|exact Ec|rewrite Es; discriminate|exact G1|exact Er|rewrite <- G2 at 1; symmetry; apply firstn_skipn|apply reads_s100].
  - destruct (p_fcur p) as [a|] eqn:Ef; [|discriminate]. destruct (p_heap p a) eqn:Eh; [|discriminate]. destruct (p_fsent p) eqn:Es; [discriminate|]. destruct (ic a) as [|why r0] eqn:Ei; [discriminate|]. injection H as <- <-.
    eapply CWrite100; [exact Ef|rewrite Eh; discriminate|exact Es|exact Ei].
Qed.
Lemma hgo_chain c0 f w cs : forall q l q' l', hgo w (q, l) cs = Some (q', l') -> Forall Out_ok (qputs (q, l) cs) -> starts (had (Sst f q)) c0 -> Hchain c0 w (Sst f q) l (Sst f q') l'.
Proof.
  induction cs as [|c cs IH]; intros q l q' l' H O Hc; cbn [hgo qputs] in *; [injection H as -> ->; constructor|]. destruct (hdo _ _ _) as [[q1 l1]|] eqn:Eh; [|discriminate]. apply Forall_app in O as (O1 & O2).
  refine (chain_app _ _ _ _ _ _ _ _ (HCS _ _ _ _ _ _ _ _ (HC0 _ _ _ _) (hdo_one _ _ _ _ _ _ _ _ Eh _ Hc)) (IH _ _ _ _ H _ Hc)).
  - intros a rq v why -> Ea Er. unfold puts_of in O1. cbn [fst] in O1. rewrite Ea, Er in O1. inversion_clear O1 as [|? ? X _]. exact X.
  - unfold hdo in Eh. destruct (is_read c); [discriminate|]. destruct (qdo (q, l) c) as [y|]; [|discriminate]. destruct (starts_b _ _); [|discriminate]. injection Eh as ->. exact O2.
Qed.
Lemma had_more a k w tr z y y' q : had (Sst (Fr unit a k w (tr ++ z) y) q) = had (Sst (Fr unit a k w tr y') q) ++ d_recvd unit z.
Proof. unfold HapFeedSrc.had, later_got. change (s_f unit (Sst ?f q)) with f. change (f_kept unit (Fr unit a k w ?t ?x)) with k. change (f_tr unit (Fr unit a k w ?t ?x)) with t. unfold d_recvd at 2. rewrite flat_map_app, !app_assoc. reflexivity. Qed.
Lemma star_chain c0 f w q l tr y : p_got (q_p q) = nreq unit f -> Ds (f_at unit f) tr y -> starts (p_in (q_p q)) w -> starts (had (Sst (Fr unit (f_from unit f) (f_kept unit f) (f_now unit f) (f_tr unit f ++ tr) y) q)) c0 ->
  Hchain c0 w (Sst f q) l (Sst (Fr unit (f_from unit f) (f_kept unit f) (f_now unit f) (f_tr unit f ++ tr) y) q) l.
Proof.
  intros G S W. induction S as [|tr y e z S IH St]; intros Hc; [rewrite app_nil_r; destruct f; constructor|].
  assert (H1 : starts (had (Sst (Fr unit (f_from unit f) (f_kept unit f) (f_now unit f) (f_tr unit f ++ tr) y) q)) c0).
  { eapply starts_trans; [|exact Hc]. exists (d_recvd unit [e]). rewrite app_assoc. exact (had_more _ _ _ (f_tr unit f ++ tr) [e] z y q). }
  eapply HCS; [exact (IH H1)|]. rewrite app_assoc in *. split; [|split; [exact Hc|exact W]]. exact (CQuiet unit Q1 kf 1024 (Fr unit (f_from unit f) (f_kept unit f) (f_now unit f) (f_tr unit f ++ tr) y) q l e z St (or_introl G)).
Qed.
Lemma star_goes c0 f q l r n E tr y : p_got (q_p q) = nreq unit f -> Ds (f_at unit f) tr y -> starts (p_in (q_p q)) (i_wire n) -> starts (had (Sst (Fr unit (f_from unit f) (f_kept unit f) (f_now unit f) (f_tr unit f ++ tr) y) q)) c0 ->
  goes (Gst c0 (Sst f q) l r n E) (Gst c0 (Sst (Fr unit (f_from unit f) (f_kept unit f) (f_now unit f) (f_tr unit f ++ tr) y) q) l r n E).
Proof. intros A B D H. exact (chain_goes _ _ _ _ _ _ _ _ (star_chain _ _ _ _ _ _ _ A B D H)). Qed.

(** *** nginx's part *)
Lemma step_got j j' : Jst j j' -> exists d, j_got j' = j_got j ++ d.
Proof. intros S. destruct S; cbn [j_got]; try (exists []; symmetry; apply app_nil_r); eexists; reflexivity. Qed.
(** A run up to nginx's state [j], if what nginx has read there had reached it. *)
Definition Upto (ts : bool) c0 s l r w E g0 (j : jst) : Prop := (exists z, enc r = j_got j ++ z) -> exists t, goes g0 (Gst c0 s l r (I j t w) E) /\ match j_cur j with None => ts = false | Some _ => t = ts end.
Lemma upto_step ts c0 s l r w E g0 j j' : Upto ts c0 s l r w E g0 j -> Jst j j' -> j_wire j' = j_wire j -> (exists o, j_cur j' = Some o /\ o_sent o = false) -> Upto ts c0 s l r w E g0 j'.
Proof.
  intros U S Wi (o & O1 & O2) (z & Z). destruct (step_got _ _ S) as (d & Ed). destruct U as (t & G & Tt); [exists (d ++ z); rewrite Z, Ed, <- app_assoc; reflexivity|].
  exists ts. rewrite O1. split; [|reflexivity]. eapply GoS; [exact G|]. pose proof (KNgx unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Waits2 hd2 [] c0 s l r E j j' t w [] (KBase _ _ _ _ _ _ _ _ _ _ _ _ S) ltac:(rewrite app_nil_r; exact Wi) (ex_intro _ z Z)) as X.
  replace (match j_cur j with None => false | Some _ => t end) with ts in X by (destruct (j_cur j); congruence). rewrite app_nil_r in X.
  replace (E ++ head_of j j') with E in X; [exact X|]. unfold head_of. rewrite O1, O2. destruct (j_cur j); [rewrite andb_false_r|]; symmetry; apply app_nil_r.
Qed.
Lemma answer ts c0 s l r w E g0 a m kp bg at0 tb nx g wj ls d v : Upto ts c0 s l r w E g0 (J (Some (Obj a m true false false [] kp bg at0 tb)) nx [] false g wj ls) -> (exists z, enc r = g ++ z) -> NgxJoint.Held m d -> nresp_ok v -> nr_keep v = kp ->
  goes g0 (Gst c0 s l r (I (J (Some (Obj a m true false true [] kp bg at0 tb)) nx [] false g (wj ++ ngx_text (req_method d) v) ls) ts (w ++ ngx_text (req_method d) v)) (E ++ [Tev (pred (length ls)) true (ngx_text (req_method d) v)])).
Proof.
  intros U Z H O Kp. destruct (U Z) as (t & G & ->). cbn [j_cur] in G.
  pose proof (KNgx unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Waits2 hd2 [] c0 s l r E _ _ ts w [] (KBase _ _ _ _ _ _ _ _ _ _ _ _ (JHead _ _ _ _ _ _ _ _ _ a m kp bg at0 tb nx [] g wj ls (ngx_text (req_method d) v) [] d v H O Kp (app_nil_r _) (text_ne _ _))) (eq_sym (app_nil_r _)) Z) as R2.
  unfold head_of, now in R2. cbn [j_cur j_lives j_out o_left o_sent o_rest negb andb length skipn app] in R2. rewrite !app_nil_r in R2.
  assert (S : Jst (J (Some (Obj a m true false true [] kp bg at0 tb)) nx (ngx_text (req_method d) v) false g wj ls) (J (Some (Obj a m true false true [] kp bg at0 tb)) nx [] false g (wj ++ ngx_text (req_method d) v) ls)).
  { rewrite <- (app_nil_r (ngx_text (req_method d) v)) at 1. exact (JSend _ _ _ _ _ _ _ _ _ _ nx (ngx_text (req_method d) v) [] g wj ls (text_ne _ _)). }
  pose proof (KNgx unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Waits2 hd2 [] c0 s l r (E ++ [Tev (pred (length ls)) true (ngx_text (req_method d) v)]) _ _ ts w _ (KBase _ _ _ _ _ _ _ _ _ _ _ _ S) eq_refl Z) as R3. unfold head_of in R3. cbn [j_cur o_sent negb andb] in R3. rewrite !app_nil_r in R3.
  exact (GoS _ _ _ (GoS _ _ _ G R2) R3).
Qed.

(** *** All three *)
Lemma hgo_x c0 f r n E w x cs x' : i_wire n = w -> hgo w x cs = Some x' -> Forall Out_ok (qputs x cs) -> starts (had (Sst f q0)) c0 -> goes (Gst c0 (Sst f (fst x)) (snd x) r n E) (Gst c0 (Sst f (fst x')) (snd x') r n E).
Proof. destruct x as [q l], x' as [q' l']. intros <- H O Hc. exact (chain_goes _ _ _ _ _ _ _ _ (hgo_chain _ _ _ _ _ _ _ _ H O Hc)). Qed.
Lemma then_x g0 c0 f r n E w x cs x' : goes g0 (Gst c0 (Sst f (fst x)) (snd x) r n E) -> i_wire n = w -> hgo w x cs = Some x' -> Forall Out_ok (qputs x cs) -> starts (had (Sst f q0)) c0 -> goes g0 (Gst c0 (Sst f (fst x')) (snd x') r n E).
Proof. intros G Ew H O Hc. exact (goes_goes _ _ _ G (hgo_x _ _ _ _ _ _ _ _ _ Ew H O Hc)). Qed.
Lemma then_net g0 c0 s l r n E x : goes g0 (Gst c0 s l r n E) -> starts_b (r ++ x) (sent_of unit s) = true -> goes g0 (Gst c0 s l (r ++ x) n E).
Proof. intros G H. exact (GoS _ _ _ G (KNet unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Waits2 hd2 [] _ _ _ _ _ _ x (starts_ok _ _ H))). Qed.
Lemma then_client g0 c0 s l r n E x : goes g0 (Gst c0 s l r n E) -> Waits2 c0 (out_of unit s) x -> goes g0 (Gst (c0 ++ x) s l r n E).
Proof. intros G H. exact (GoS _ _ _ G (KClient unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Waits2 hd2 [] _ _ _ _ _ _ x H)). Qed.
Lemma read_one c0 w f x a h : starts (p_in (q_p (fst x))) w -> starts (had (Sst f q0)) c0 -> p_got (q_p (fst x)) = nreq unit f -> p_wait (q_p (fst x)) = None -> p_fcur (q_p (fst x)) = None -> p_fend (q_p (fst x)) = false -> p_heap (q_p (fst x)) a = None ->
  d_st unit (cur unit f) = MData \/ d_st unit (cur unit f) = MDone -> so_far unit (cur unit f) = Some h -> Hone c0 w (Sst f (fst x)) (snd x) (Sst f (fst (hread x a h))) (snd (hread x a h)).
Proof.
  destruct x as [[p ic] l]. cbn [fst snd q_p hread]. intros W Hc A1 A2 A3 A4 A5 A6 A7. split; [|split; [exact Hc|exact W]]. pose proof (CRead unit Q1 kf 1024 f p ic l a true A1 A2 A3 A4 A5 A6) as X. cbv zeta in X. rewrite A7 in X. exact X.
Qed.
Lemma read_x c0 f r n E x a h : starts (p_in (q_p (fst x))) (i_wire n) -> starts (had (Sst f q0)) c0 -> p_got (q_p (fst x)) = nreq unit f -> p_wait (q_p (fst x)) = None -> p_fcur (q_p (fst x)) = None -> p_fend (q_p (fst x)) = false -> p_heap (q_p (fst x)) a = None ->
  d_st unit (cur unit f) = MData \/ d_st unit (cur unit f) = MDone -> so_far unit (cur unit f) = Some h -> Gs (Gst c0 (Sst f (fst x)) (snd x) r n E) (Gst c0 (Sst f (fst (hread x a h))) (snd (hread x a h)) r n E).
Proof. intros. apply one_goes. eapply read_one; eassumption. Qed.
Lemma then_read g0 c0 f r n E x a h x' : goes g0 (Gst c0 (Sst f (fst x)) (snd x) r n E) -> x' = hread x a h -> starts_b (p_in (q_p (fst x))) (i_wire n) = true -> starts (had (Sst f q0)) c0 -> p_got (q_p (fst x)) = nreq unit f ->
  (p_wait (q_p (fst x)), p_fcur (q_p (fst x)), p_fend (q_p (fst x)), p_heap (q_p (fst x)) a) = (None, None, false, None) -> d_st unit (cur unit f) = MData \/ d_st unit (cur unit f) = MDone -> so_far unit (cur unit f) = Some h -> goes g0 (Gst c0 (Sst f (fst x')) (snd x') r n E).
Proof. intros G -> W Hc Gt E0 S So. injection E0 as E1 E2 E3 E4. eapply GoS; [exact G|]. apply read_x; auto. apply starts_ok. exact W. Qed.
Lemma more_one c0 w f x v y z h h' a : starts (p_in (q_p (fst x))) w -> starts (had (Sst (move unit f v y) q0)) c0 -> p_got (q_p (fst x)) = S (nreq unit f) -> DStep unit Q1 (no_undo unit) 1024 (f_at unit f) v y ->
  so_far unit (cur unit f) = Some h -> so_far unit (snd y) = Some h' -> d_data unit (snd y) = d_data unit (cur unit f) ++ z -> z <> [] -> p_bcur (q_p (fst x)) = Some a -> p_fcur (q_p (fst x)) = Some a -> b_cur (p_back (q_p (fst x))) <> None ->
  Hone c0 w (Sst f (fst x)) (snd x) (Sst (move unit f v y) (fst (hmore x h' z))) (snd (hmore x h' z)).
Proof. destruct x as [[p ic] l]. cbn [fst snd q_p hmore]. intros W Hc A1 A2 A3 A4 A5 A6 A7 A8 A9. split; [|split; [exact Hc|exact W]]. eapply CMore; eassumption. Qed.
Lemma more_x c0 f r n E x v y z h h' a : starts (p_in (q_p (fst x))) (i_wire n) -> starts (had (Sst (move unit f v y) q0)) c0 -> p_got (q_p (fst x)) = S (nreq unit f) -> DStep unit Q1 (no_undo unit) 1024 (f_at unit f) v y ->
  so_far unit (cur unit f) = Some h -> so_far unit (snd y) = Some h' -> d_data unit (snd y) = d_data unit (cur unit f) ++ z -> z <> [] -> p_bcur (q_p (fst x)) = Some a -> p_fcur (q_p (fst x)) = Some a -> b_cur (p_back (q_p (fst x))) <> None ->
  Gs (Gst c0 (Sst f (fst x)) (snd x) r n E) (Gst c0 (Sst (move unit f v y) (fst (hmore x h' z))) (snd (hmore x h' z)) r n E).
Proof. intros. apply one_goes. eapply more_one; eassumption. Qed.
Lemma same_one c0 w f q l v y : starts (p_in (q_p q)) w -> starts (had (Sst (move unit f v y) q)) c0 -> DStep unit Q1 (no_undo unit) 1024 (f_at unit f) v y -> so_far unit (snd y) = so_far unit (cur unit f) -> Hone c0 w (Sst f q) l (Sst (move unit f v y) q) l.
Proof. intros W Hc S A. split; [|split; [exact Hc|exact W]]. apply CQuiet; auto. Qed.
Lemma same_x c0 f r n E q l v y : starts (p_in (q_p q)) (i_wire n) -> starts (had (Sst (move unit f v y) q)) c0 -> DStep unit Q1 (no_undo unit) 1024 (f_at unit f) v y -> so_far unit (snd y) = so_far unit (cur unit f) -> Gs (Gst c0 (Sst f q) l r n E) (Gst c0 (Sst (move unit f v y) q) l r n E).
Proof. intros. apply one_goes. eapply same_one; eassumption. Qed.
(** ** One request, from its header section to the response

    The first hop is at the start of a request whose header section came, and
    nginx has no object.  Three moments: the header section is with nginx;
    the 100 is in HAProxy's output; the response is written. *)
Definition front_data (g : gst unit) : bytes := d_data unit (cur unit (s_f unit (g_s unit g))).
Definition mid (g : gst unit) (n : nat) : Prop := front_data g = [] /\ nreq unit (s_f unit (g_s unit g)) = n /\ so_far unit (cur unit (s_f unit (g_s unit g))) = Some h_part /\ d_stat unit (cur unit (s_f unit (g_s unit g))) = DGo.
Definition Answered (K : list Z) (n : ist) (nx : option SE.kept) (gg : list Z) (wj w : bytes) (ls : list life) : Prop := exists bg s0 s tb te,
  n = I (J (Some (Obj 7 s true false true [] true bg (Some s0) tb)) nx [] false ((gg ++ enc th) ++ enc bd) wj (ls ++ [Life bg s0 s tb te])) true w /\
  got (c_ph s) = got (c_ph s0) ++ enc bd /\ (K = [] -> ExitAt s0 keptT) /\ (exists d, NgxJoint.Held s d /\ req_method d = m_post) /\ exists out, c_ph s = IVNgxCaller.PEnd (EAcc (K ++ enc th ++ enc bd) (Z.of_nat (length K + length t_exp)) out).
(** nginx in front of the body: the request is with its handler, no octet of
    the response was given, and the octets that end the request are known. *)
Definition Waiting (j : jst) (nx : option SE.kept) (g : list Z) (wj : bytes) (ls : list life) : Prop := exists bg s0 m0 tb s2 d c r,
  j = J (Some (Obj 7 s0 true true false [] true bg (Some m0) tb)) nx [] false g wj ls /\ c_ph s0 = IVNgxCaller.PLen c /\ in_body r s0 /\ Star s0 s2 /\ NgxJoint.Held s2 d /\ req_method d = m_post /\ BSC.l_rest c = 5%Z /\ NgxPartial.Going j.
Lemma starts_b_of a x : starts a x -> starts_b a x = true.
Proof.
  intros (z & ->). unfold starts_b. apply andb_true_intro. split; [apply Nat.leb_le; rewrite length_app; lia|]. apply bytes_eqb_eq. clear. induction a as [|b a IH]; [reflexivity|]. cbn [length app firstn]. f_equal. exact IH.
Qed.
Lemma round K a0 c0 f0 x0 r0 nx t0 wj w ls E x1 x2 x3 x4 x5 :
  OneLife K -> Begins IRw [] nx (start_in K [] fresh0) [] ->
  goes a0 (Gst c0 (Sst f0 (fst x0)) (snd x0) r0 (I (J None nx [] false (enc r0) wj ls) t0 w) E) ->
  f_at unit f0 = (LOut, begin unit Q1 false hd2) -> f_tr unit f0 = [] -> (forall q, had (Sst f0 q) = c0) -> idle x0 (nreq unit f0) -> starts (p_in (q_p (fst x0))) w ->
  x1 = hread x0 3 h_part -> x4 = hmore x3 h_exp bd ->
  hgo w x1 cC = Some x2 -> hgo (w ++ s100) x2 cD = Some x3 -> hgo (w ++ s100) x4 cE = Some x5 -> Forall Out_ok (qputs x1 cC) -> Forall Out_ok (qputs x2 cD) -> Forall Out_ok (qputs x4 cE) ->
  sent x2 = r0 ++ th -> sent x5 = (r0 ++ th) ++ bd -> p_in (q_p (fst x3)) = w ++ s100 -> p_in (q_p (fst x4)) = w ++ s100 -> busy x3 (S (nreq unit f0)) -> Waits2 c0 (p_out (q_p (fst x3))) bd ->
  exists g1 g2 g3 g4 f3 f7 j wC, goes a0 g1 /\ goes g1 g2 /\ Gs g2 g3 /\ goes g3 g4 /\
    g1 = Gst c0 (Sst f3 (fst x2)) (snd x2) (r0 ++ th) (I j false w) E /\ g2 = Gst c0 (Sst f3 (fst x3)) (snd x3) (r0 ++ th) (I j true (w ++ s100)) (E ++ [Tev (length ls) false s100]) /\
    g3 = Gst (c0 ++ bd) (g_s unit g2) (g_l unit g2) (g_r unit g2) (g_n unit g2) (g_e unit g2) /\ mid g1 (nreq unit f0) /\ mid g2 (nreq unit f0) /\ j_got j = enc r0 ++ enc th /\ j_lives j = ls /\ Waiting j nx (enc r0 ++ enc th) wj ls /\
    g_c unit g4 = c0 ++ bd /\ g_s unit g4 = Sst f7 (fst x5) /\ g_l unit g4 = snd x5 /\ g_r unit g4 = (r0 ++ th) ++ bd /\ g_e unit g4 = (E ++ [Tev (length ls) false s100]) ++ [Tev (length ls) true fin1] /\
    Answered K (g_n unit g4) nx (enc r0) (wj ++ fin1) ((w ++ s100) ++ fin1) ls /\
    f_from unit f7 = f_from unit f0 /\ f_kept unit f7 = f_kept unit f0 /\ f_now unit f7 = f_now unit f0 /\ f_at unit f7 = (LOut, wC) /\ (forall q, had (Sst f7 q) = c0 ++ bd) /\ HapServerWit.Done wC [] bd /\ so_far unit wC = Some h_exp /\ FlagsOf q_exp (d_flags unit wC).
Proof.
  intros OL Bg A0 Fa Ft Hf0 (N1 & N2 & N3 & N4 & N5) I0 Ex1 Ex4 G1' G2' G3' O1 O2 O3 T2 T5 I3 I4 (K1 & K2 & K3 & K4) Pw.
  destruct exp_parts as (trA & wA & wB & y1 & y2 & wC & RA & VA & GA & SA & CA & DA & HA & FA & StB & DB & HB' & Y1' & H1' & Y2' & H2' & Y3' & HC' & DC & FC).
  destruct OL as (h & k & rq & lh & trn & rk & M1 & Gm & Kr & Rk & Gn & An & Xt & (Pl & _) & s2 & M2 & (ou & Es2) & d2 & Hd2 & Md2). cbv zeta in *.
  destruct f0 as [ff fk fn ftr fat]. cbn [f_at f_tr f_from f_kept f_now] in *. subst fat ftr.
  assert (Hc0 : starts (had (Sst (Fr unit ff fk fn [] (LOut, begin unit Q1 false hd2)) q0)) c0) by (rewrite Hf0; apply starts_refl).
  set (f3 := Fr unit ff fk fn ([] ++ trA) (LOut, wA)).
  assert (Hf3 : forall q, had (Sst f3 q) = c0) by (intros q; unfold f3; rewrite (had_more _ _ _ [] trA _ (LOut, begin unit Q1 false hd2)), VA, app_nil_r; apply Hf0).
  assert (Hc3 : starts (had (Sst f3 q0)) c0) by (rewrite Hf3; apply starts_refl).
  assert (A1 := goes_goes _ _ _ A0 (star_goes c0 (Fr unit ff fk fn [] (LOut, begin unit Q1 false hd2)) (fst x0) (snd x0) r0 (I (J None nx [] false (enc r0) wj ls) t0 w) E trA (LOut, wA) N1 RA I0 ltac:(change (starts (had (Sst f3 (fst x0))) c0); rewrite Hf3; apply starts_refl))).
  change (Fr unit ff fk fn ([] ++ trA) (LOut, wA)) with f3 in A1.
  assert (A2 : goes a0 (Gst c0 (Sst f3 (fst x1)) (snd x1) r0 (I (J None nx [] false (enc r0) wj ls) t0 w) E)).
  { refine (then_read _ _ _ _ _ _ x0 3 h_part x1 A1 Ex1 _ Hc3 N1 _ (or_introl SA) HA); [apply starts_b_of; exact I0|rewrite N2, N3, N4, N5; reflexivity]. }
  pose proof (then_x _ _ _ _ _ _ w x1 cC x2 A2 eq_refl G1' O1 Hc3) as A3.
  pose proof (then_net _ _ _ _ _ _ _ th A3 ltac:(unfold sent_of, p_of; cbn [s_q]; unfold sent in T2; rewrite T2; apply starts_b_of, starts_refl)) as A4.
  (* nginx reads the header section *)
  set (U2 := Upto false c0 (Sst f3 (fst x2)) (snd x2) (r0 ++ th) w E a0).
  assert (P0 : U2 (J None nx [] false (enc r0) wj ls)) by (intros _; exists t0; split; [exact A4|reflexivity]).
  pose proof (upto_step _ _ _ _ _ _ _ _ _ _ P0 (JNew _ _ _ _ _ _ _ _ _ nx [] (enc r0) wj ls 7 (start_in K [] fresh0) [] Bg) eq_refl ltac:(eexists; split; reflexivity)) as P1. fold U2 in P1.
  destruct (lets_along Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 [] U2 (upto_step false _ _ _ _ _ _ _) _ _ M1 (Obj 7 (start_in K [] fresh0) false true false [] false (start_in K [] fresh0) None ([] ++ enc r0 ++ [])) nx [] (enc r0 ++ []) wj ls eq_refl eq_refl
    ltac:(intros m _ R; destruct (head_only _ _ _ _ _ _ _ _ _ _ R eq_refl) as [Q|(? & _ & _ & N)]; auto) P1) as (e2 & Q2' & P2).
  assert (e2 = enc th) as ->. { rewrite Gm in Q2'. change (K ++ enc th = (K ++ []) ++ e2) in Q2'. rewrite app_nil_r in Q2'. apply app_inv_head in Q2'. auto. }
  unfold with_req in P2. cbn [o_adr o_hand o_left o_sent o_rest o_keep o_beg o_at o_tb] in P2. rewrite !app_nil_r in P2.
  pose proof (upto_step _ _ _ _ _ _ _ _ _ _ P2 (JHand _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rk Kr) eq_refl ltac:(eexists; split; reflexivity)) as P3. rewrite Rk in P3. cbn [negb] in P3.
  destruct P3 as (t3 & G1 & Et3); [exists []; rewrite app_nil_r; unfold ReqLineStep.zs; apply map_app|]. cbn [j_cur] in Et3. subst t3.
  match type of G1 with goes _ ?g => match g with HccFeed.Gst _ ?c0 ?s ?l ?r (I ?j _ ?w) ?E =>
    pose proof (GoS _ _ _ (Go0 g) (K100 unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Waits2 hd2 [] c0 s l r E j w _ eq_refl eq_refl eq_refl eq_refl An)) as B1'; set (j1 := j) in * end; set (g1 := g) in * end.
  (* the 100, and back to the client *)
  change (now j1) with (length ls) in B1'.
  pose proof (then_x _ _ _ _ _ _ (w ++ s100) x2 cD x3 B1' eq_refl G2' O2 Hc3) as B2.
  match type of B2 with goes _ ?g => set (g2 := g) in * end.
  assert (B3 : Gs g2 (Gst (c0 ++ bd) (g_s unit g2) (g_l unit g2) (g_r unit g2) (g_n unit g2) (g_e unit g2))) by (apply (KClient unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Waits2 hd2 []); exact Pw).
  match type of B3 with Gs _ ?g => set (g3 := g) in * end.
  (* the body, through HAProxy *)
  set (f4 := move unit f3 (HapDemux.DFwd unit bd bd) (LOut, wB)). set (f5 := move unit f4 (DEnter unit) y1). set (f6 := move unit f5 (DDone unit) y2). set (f7 := move unit f6 (DReturn unit) (LOut, wC)).
  assert (Hf4 : forall q, had (Sst f4 q) = c0 ++ bd) by (intros q; unfold f4, move; rewrite (had_more _ _ _ _ _ _ (LOut, wA)); change (had (Sst f3 q) ++ d_recvd unit [HapDemux.DFwd unit bd bd] = c0 ++ bd); rewrite Hf3; reflexivity).
  assert (Hf5 : forall q, had (Sst f5 q) = c0 ++ bd) by (intros q; unfold f5, move; rewrite (had_more _ _ _ _ _ _ (LOut, wB)); change (had (Sst f4 q) ++ [] = c0 ++ bd); rewrite Hf4; apply app_nil_r).
  assert (Hf6 : forall q, had (Sst f6 q) = c0 ++ bd) by (intros q; unfold f6, move; rewrite (had_more _ _ _ _ _ _ y1); change (had (Sst f5 q) ++ [] = c0 ++ bd); rewrite Hf5; apply app_nil_r).
  assert (Hf7 : forall q, had (Sst f7 q) = c0 ++ bd) by (intros q; unfold f7, move; rewrite (had_more _ _ _ _ _ _ y2); change (had (Sst f6 q) ++ [] = c0 ++ bd); rewrite Hf6; apply app_nil_r).
  assert (Hc7 : starts (had (Sst f7 q0)) (c0 ++ bd)) by (rewrite Hf7; apply starts_refl).
  assert (I3' : starts (p_in (q_p (fst x3))) (i_wire (g_n unit g3))) by (rewrite I3; apply starts_refl). assert (I4' : starts (p_in (q_p (fst x4))) (i_wire (g_n unit g3))) by (rewrite I4; apply starts_refl).
  assert (C1 : goes g3 (Gst (c0 ++ bd) (Sst f4 (fst x4)) (snd x4) (r0 ++ th) (g_n unit g3) (g_e unit g3))).
  { eapply GoS; [apply Go0|]. rewrite Ex4. refine (more_x _ f3 _ _ _ x3 _ (LOut, wB) bd h_part h_exp 3 I3' _ K1 StB HA HB' _ ltac:(discriminate) K2 K3 _); [rewrite Hf4; apply starts_refl|change (cur unit f3) with wA; cbn [snd]; rewrite DB, DA; reflexivity|intros X; rewrite X in K4; discriminate K4]. }
  assert (C2 : goes g3 (Gst (c0 ++ bd) (Sst f5 (fst x4)) (snd x4) (r0 ++ th) (g_n unit g3) (g_e unit g3))).
  { refine (GoS _ _ _ C1 (same_x _ f4 _ _ _ (fst x4) _ _ y1 I4' _ Y1' (eq_trans H1' (eq_sym HB')))). change (starts (had (Sst f5 (fst x4))) (c0 ++ bd)). rewrite Hf5. apply starts_refl. }
  assert (C3 : goes g3 (Gst (c0 ++ bd) (Sst f6 (fst x4)) (snd x4) (r0 ++ th) (g_n unit g3) (g_e unit g3))).
  { refine (GoS _ _ _ C2 (same_x _ f5 _ _ _ (fst x4) _ _ y2 I4' _ Y2' (eq_trans H2' (eq_sym H1')))). change (starts (had (Sst f6 (fst x4))) (c0 ++ bd)). rewrite Hf6. apply starts_refl. }
  assert (C4 : goes g3 (Gst (c0 ++ bd) (Sst f7 (fst x4)) (snd x4) (r0 ++ th) (g_n unit g3) (g_e unit g3))).
  { refine (GoS _ _ _ C3 (same_x _ f6 _ _ _ (fst x4) _ _ (LOut, wC) I4' _ Y3' (eq_trans HC' (eq_sym H2')))). change (starts (had (Sst f7 (fst x4))) (c0 ++ bd)). rewrite Hf7. apply starts_refl. }
  pose proof (then_x _ _ _ _ _ _ (w ++ s100) x4 cE x5 C4 eq_refl G3' O3 Hc7) as C5.
  pose proof (then_net _ _ _ _ _ _ _ bd C5 ltac:(unfold sent_of, p_of; cbn [s_q]; unfold sent in T5; rewrite T5; apply starts_b_of, starts_refl)) as C6.
  (* and nginx *)
  change (g_n unit g3) with (I j1 true (w ++ s100)) in C6. change (g_e unit g3) with (E ++ [Tev (length ls) false s100]) in C6.
  match type of C6 with goes _ (HccFeed.Gst _ ?c0 ?s ?l ?r (I ?j ?t ?w) ?E) => set (U3 := Upto true c0 s l r w E g3); assert (R0 : U3 j) by (intros _; exists true; split; [exact C6|reflexivity]) end.
  assert (Nb : forall m, Star (IVNgxCaller.St (IVNgxCaller.body_of rq h k) (with_keep rq rk) lh (trn ++ [CaClose])) m -> Star m s2 -> m = s2 \/ forall h k, c_ph m <> IVNgxCaller.PClose h k).
  { intros m R _. right. exact (in_body_on _ _ _ _ _ _ _ Kr R). }
  unfold j1 in R0. match type of R0 with U3 (J (Some ?o) ?nx ?out _ ?g ?w ?ls) => destruct (lets_along Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 [] U3 (upto_step true _ _ _ _ _ _ _) _ _ M2 o nx out g w ls eq_refl eq_refl Nb R0) as (e3 & Q3' & R1) end.
  assert (e3 = enc bd) as ->. { rewrite Es2, Gn in Q3'. change (K ++ enc th ++ enc bd = (K ++ enc th) ++ e3) in Q3'. rewrite <- app_assoc in Q3'. apply app_inv_head, app_inv_head in Q3'. auto. }
  assert (Ac2 : accepted s2) by (do 3 eexists; exact Es2).
  unfold with_req in R1. cbn [o_adr o_hand o_left o_sent o_rest o_keep o_beg o_at o_tb] in R1.
  pose proof (upto_step _ _ _ _ _ _ _ _ _ _ R1 (JBody _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ac2) eq_refl ltac:(eexists; split; reflexivity)) as R2.
  pose proof (answer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rep true) R2 ltac:(exists []; rewrite app_nil_r; unfold ReqLineStep.zs; rewrite !map_app; reflexivity) Hd2 (rep_ok true) eq_refl) as C7. rewrite Md2 in C7. fold (nt true) in C7. fold fin1 in C7. cbn [app] in C7.
  match type of C7 with goes _ ?g => set (g4 := g) in * end.
  exists g1, g2, g3, g4, f3, f7, j1, wC. split; [exact G1|]. split; [exact B2|]. split; [exact B3|]. split; [exact C7|].
  do 3 (split; [reflexivity|]). do 2 (split; [split; [exact DA|split; [reflexivity|split; [exact HA|exact GA]]]|]). do 2 (split; [reflexivity|]).
  split. { destruct Pl as (cl & Pl & Rs & Ct & Sc). do 8 eexists. split; [reflexivity|]. split; [exact Pl|]. split; [exact (enters Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep (IVNgxCaller.St (IVNgxCaller.PClose h k) rq lh trn) _ h k eq_refl (SClose Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep h k rq rk lh trn Kr))|]. split; [exact M2|]. split; [exact Hd2|]. split; [exact Md2|]. split; [exact Rs|]. intros o Eo _. injection Eo as <-. exact (conj Sc Ct). }
  do 4 (split; [reflexivity|]).
  split; [unfold g4; cbn [g_e]; rewrite length_app, Nat.add_comm; reflexivity|].
  split. { unfold Answered. do 5 eexists. split; [reflexivity|]. split; [rewrite Es2, Gm; change (K ++ enc th ++ enc bd = (K ++ enc th) ++ enc bd); apply app_assoc|]. split; [exact Xt|]. split; [exists d2; auto|]. exists ou. exact Es2. }
  do 4 (split; [reflexivity|]). auto.
Qed.

(** ** Both requests *)
Definition T2 : bytes := (th ++ bd) ++ th ++ bd.
Definition E5 : list tev := [Tev 0 false s100; Tev 0 true fin1; Tev 1 false s100; Tev 1 true fin1].
Lemma lens : length hd2 = len1 /\ length ((hd2 ++ bd) ++ hd2) <= len2. Proof. split; [vm_compute; reflexivity|apply Nat.leb_le; vm_compute; reflexivity]. Qed.
Lemma t_texts : (th ++ bd) = t_exp /\ T2 = t_exp ++ t_exp. Proof. split; vm_compute; reflexivity. Qed.
(** A life whose body came later than its header section: [JKeep] asks for
    the equality of the two. *)
Definition Late_life (l : life) : Prop := got (c_ph (l_end l)) = got (c_ph (l_at l)) ++ enc bd /\ got (c_ph (l_end l)) <> got (c_ph (l_at l)).
Lemma late_life bg s0 s tb te : got (c_ph s) = got (c_ph s0) ++ enc bd -> Late_life (Life bg s0 s tb te).
Proof. intros E. split; cbn [l_end l_at]; [exact E|]. rewrite E. intros X. rewrite <- (app_nil_r (got (c_ph s0))) in X at 2. apply app_inv_head in X. vm_compute in X. discriminate X. Qed.
Theorem both_wait_at : exists a1 a2 a2' a3 b1 b2 b2' b3,
  Grun a1 /\ goes a1 a2 /\ Gs a2 a2' /\ goes a2' a3 /\ goes a3 b1 /\ goes b1 b2 /\ Gs b2 b2' /\ goes b2' b3 /\
  (* the first header section is with nginx; only the client has the body *)
  (g_c unit a1 = hd2 /\ mid a1 0 /\ g_r unit a1 = th /\ got_of a1 = enc th /\ Out (g_s unit a1) = [] /\ g_e unit a1 = []) /\
  (* the 100 is out, and no octet of the body was sent *)
  (g_c unit a2 = hd2 /\ mid a2 0 /\ g_r unit a2 = th /\ Out (g_s unit a2) = s100 /\ g_e unit a2 = [Tev 0 false s100]) /\
  (* the body is sent now *)
  (g_c unit a2' = hd2 ++ bd /\ front_data a2' = []) /\
  (* the first request is answered; nginx waits for the next one on the same connection *)
  (g_c unit a3 = hd2 ++ bd /\ g_r unit a3 = th ++ bd /\ Out (g_s unit a3) = s100 ++ out1 /\ g_e unit a3 = [Tev 0 false s100; Tev 0 true fin1] /\
    exists l, i_j (g_n unit a3) = J None (Some keptT) [] false (enc (th ++ bd)) fin1 [l] /\ Late_life l) /\
  (* the second header section is with nginx *)
  (g_c unit b1 = (hd2 ++ bd) ++ hd2 /\ mid b1 1 /\ g_r unit b1 = (th ++ bd) ++ th /\ got_of b1 = enc (th ++ bd) ++ enc th /\ Out (g_s unit b1) = s100 ++ out1 /\ g_e unit b1 = [Tev 0 false s100; Tev 0 true fin1] /\ length (j_lives (i_j (g_n unit b1))) = 1) /\
  (* its 100 is out, and no octet of its body was sent *)
  (g_c unit b2 = (hd2 ++ bd) ++ hd2 /\ mid b2 1 /\ g_r unit b2 = (th ++ bd) ++ th /\ Out (g_s unit b2) = s100 ++ out1 ++ s100 /\ g_e unit b2 = [Tev 0 false s100; Tev 0 true fin1; Tev 1 false s100]) /\
  (g_c unit b2' = ((hd2 ++ bd) ++ hd2) ++ bd /\ front_data b2' = []) /\
  (* all is done *)
  (g_c unit b3 = ((hd2 ++ bd) ++ hd2) ++ bd /\ g_r unit b3 = ((th ++ bd) ++ th) ++ bd /\ got_of b3 = (enc (th ++ bd) ++ enc th) ++ enc bd /\ g_e unit b3 = E5 /\ g_l unit b3 = snd Z6 /\ p_of unit (g_s unit b3) = q_p (fst Z6) /\
    nreq unit (s_f unit (g_s unit b3)) = 1 /\ d_stat unit (cur unit (s_f unit (g_s unit b3))) = DBlk /\ HapToNgx.HO.FlagsRead unit [q_exp; q_exp] (exec_of unit b3) /\
    (exists l1 l2, j_lives (i_j (g_n unit b3)) = [l1; l2] /\ Late_life l1 /\ Late_life l2) /\ (forall o, j_cur (i_j (g_n unit b3)) = Some o -> o_left o = false) /\
    HS1.arrived unit (exec_of unit b3) = ((hd2 ++ bd) ++ hd2) ++ bd) /\
  (* nginx at [b2] *)
  (exists j l, g_n unit b2 = I j true i3 /\ Waiting j (Some keptT) (enc (th ++ bd) ++ enc th) fin1 [l]).
Proof.
  destruct at_1 as (D0 & D1 & D2 & D3). destruct run_1 as (R1 & R2 & R3 & R4). destruct run_2 as (S1 & S2 & S3 & S4). destruct puts_1 as (P1 & P2 & P3 & P4). destruct puts_2 as (O1 & O2 & O3 & O4). destruct states_eq as (X1 & X2 & X3 & X4).
  destruct ends_1 as (U2 & U3 & U4 & U5 & U6). destruct ends_2 as (V2 & V3 & V4 & V5 & V6). destruct lens as (L1 & L2).
  destruct U2 as (U2i & U2o & U2s), U3 as (U3i & U3o & U3s), U5 as (U5i & U5o & U5s), U6 as (U6i & U6o & U6s), V2 as (V2i & V2o & V2s), V3 as (V3i & V3o & V3s), V5 as (V5i & V5o & V5s), V6 as (V6i & V6o & V6s).
  assert (LW : forall x, starts [] (x : bytes)) by (intros x; exists x; reflexivity).
  set (b0 := begin unit Q1 false hd2) in *.
  (* the first request *)
  assert (H0 : forall q, had (Sst (front0 unit b0) q) = hd2) by (intros q; vm_compute; reflexivity).
  destruct (round [] (g0 unit top CF hd2) hd2 (front0 unit b0) (q0, l0) [] None false [] [] [] [] Y1 Y2 Y3 Y4 Y5 life_a (BFirst IRw [] SI.new_request fresh0 [] eq_refl ltac:(repeat split)) (Go0 _) eq_refl eq_refl H0 D0 (LW _) X1 X2 R1 R2 R3 P1 P2 P3 U2s U5s U3i U4 D1 ltac:(right; left; split; [apply Nat.leb_le; vm_compute; reflexivity|rewrite U3o; apply starts_refl]))
    as (a1 & a2 & a2' & a2e & f3 & f7 & j1 & wC & G1 & G2 & G3 & G4 & Ea1 & Ea2 & Ea2' & M1 & M2 & J1 & J2 & _ & C1 & C2 & C3 & C4 & C5 & (bg & s0 & s & tb & te & C6 & C7 & C8 & C9 & ou & C10) & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  destruct a2e as [zc zs zl zr zn ze]. cbn [g_c g_s g_l g_r g_n g_e] in *. subst zc zs zl zr zn ze.
  (* nginx takes the next request *)
  set (l1 := Life bg s0 s tb te) in *. assert (Ll1 : Late_life l1) by (apply late_life; exact C7).
  assert (Z0 : exists z, enc (([] ++ th) ++ bd) = ((enc [] ++ enc th) ++ enc bd) ++ z) by (exists []; vm_compute; reflexivity).
  match type of G4 with goes _ (HccFeed.Gst _ ?c0 ?s ?l ?r (I ?j ?t ?w) ?E) =>
    assert (S0 : kstep Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 calls1 [] j (J None (Some keptT) [] false ((enc [] ++ enc th) ++ enc bd) fin1 [l1])) by exact (KLate _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ keptT (enc bd) (C8 eq_refl) C7 hand1);
    pose proof (GoS _ _ _ G4 (KNgx unit top CF kf 1024 IRw none1 calls1 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 Waits2 hd2 [] c0 s l r E j _ t w [] S0 (eq_sym (app_nil_r _)) Z0)) as A5 end.
  unfold head_of in A5. cbn [j_cur j_lives length] in A5. rewrite !app_nil_r in A5.
  assert (Hc1 : starts (had (Sst f7 q0)) (hd2 ++ bd)) by (rewrite F5; apply starts_refl).
  pose proof (then_x _ _ _ _ _ _ i2 Y5 cB Y6 A5 eq_refl R4 P4 Hc1) as A6. clear A5.
  match type of A6 with goes _ ?g => set (a3 := g) in * end.
  (* the client's second header section *)
  assert (A7 := then_client _ _ _ _ _ _ _ hd2 (Go0 a3) ltac:(right; left; split; [exact L2|unfold out_of, p_of; cbn [s_q]; rewrite U6o; exists out1; reflexivity])).
  destruct f7 as [ff fk fn ftr fat]. cbn [f_from f_kept f_now f_at] in F1, F2, F3, F4. subst ff fk fn fat. cbn [f_from f_kept f_now front0] in *.
  set (it := Item unit ftr wC ([] : list mstep) hd2 b0). set (f2 := Fr unit b0 ([] ++ [it]) b0 [] (LOut, b0)).
  assert (Hf2 : forall q, had (Sst f2 q) = (hd2 ++ bd) ++ hd2).
  { intros q. rewrite <- (F5 q). unfold HapFeedSrc.had, later_got. cbn [s_f f2 it f_kept f_tr flat_map app i_steps i_idle]. rewrite !app_nil_r. apply app_assoc. }
  assert (A8 : goes a3 (Gst ((hd2 ++ bd) ++ hd2) (Sst f2 (fst Y6)) (snd Y6) (([] ++ th) ++ bd) (g_n unit a3) (g_e unit a3))).
  { refine (GoS _ _ _ A7 _). apply KHap; [|rewrite Hf2; apply starts_refl|unfold p_of; cbn [s_q]; rewrite U6i; apply starts_refl]. destruct D2 as (N1 & N2 & N3 & N4 & N5).
    refine (CNext unit Q1 kf 1024 (Fr unit b0 [] b0 ftr (LOut, wC)) (fst Y6) (snd Y6) [] _ hd2 false _ b0 _ _ _ eq_refl (at_done _ _ _ F6) (next_done _ _ _ hd2 F6 ltac:(discriminate) _ _) (HapServerWit.at_new _) _).
    - exact N1. - exact N3. - change (HapHtx.rec_of unit wC <> None). destruct F6 as (_ & _ & Q & _). unfold HapHtx.rec_of. unfold so_far in F7. rewrite Q in *. destruct (d_line unit wC); discriminate.
    - apply Nat.leb_le. vm_compute. reflexivity. - intros (z & E). discriminate E.
    - change (cur unit _) with wC. replace (d_buf unit wC) with (@nil Byte.byte) by (symmetry; apply F6). apply Nat.leb_le. vm_compute. reflexivity. }
  (* the second request *)
  change (g_n unit a3) with (I (J None (Some keptT) [] false ((enc [] ++ enc th) ++ enc bd) fin1 [l1]) true i2) in A8. replace ((enc [] ++ enc th) ++ enc bd) with (enc (([] ++ th) ++ bd)) in A8 by (vm_compute; reflexivity).
  assert (H2 : forall q, had (Sst f2 q) = (hd2 ++ bd) ++ hd2) by exact Hf2.
  destruct (round memT a3 ((hd2 ++ bd) ++ hd2) f2 Y6 (([] ++ th) ++ bd) (Some keptT) true fin1 i2 [l1] (g_e unit a3) Z1 Z2 Z3 Z4 Z5 life_b ltac:(apply (BLater _ _ keptT); repeat split) A8 eq_refl eq_refl H2 D2 ltac:(rewrite U6i; apply starts_refl) X3 X4 S1 S2 S3 O1 O2 O3 V2s (eq_trans V5s (app_assoc _ _ _)) V3i V4 D3 ltac:(right; right; rewrite V3o; apply starts_refl))
    as (b1 & b2 & b2' & b2e & k3 & k7 & j2 & wD & K1 & K2 & K3 & K4 & Eb1 & Eb2 & Eb2' & N1 & N2 & I1 & I2 & Wt & Q1' & Q2 & Q3 & Q4 & Q5 & (bg' & s0' & s' & tb' & te' & Q6 & Q7 & _ & Q9 & ou' & Q10) & T1 & T2' & T3 & T4 & T5 & T6 & T7 & T8).
  destruct b2e as [zc zs zl zr zn ze]. cbn [g_c g_s g_l g_r g_n g_e] in *. subst zc zs zl zr zn ze.
  assert (Hc2 : starts (had (Sst k7 q0)) (((hd2 ++ bd) ++ hd2) ++ bd)) by (rewrite T5; apply starts_refl).
  pose proof (then_x _ _ _ _ _ _ i4 Z5 cF Z6 K4 eq_refl S4 O4 Hc2) as K5. match type of K5 with goes _ ?g => set (b3 := g) in * end.
  exists a1, a2, a2', a3, b1, b2, b2', b3. split; [exact (goes_run _ _ (KG0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) G1)|]. do 7 (split; [assumption|]).
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]].
  - rewrite Ea1 at 1. split; [reflexivity|]. split; [exact M1|]. rewrite Ea1. split; [reflexivity|]. split; [exact J1|]. split; [exact U2o|reflexivity].
  - split; [rewrite Ea2; reflexivity|]. split; [exact M2|]. rewrite Ea2. split; [reflexivity|]. split; [exact U3o|reflexivity].
  - rewrite Ea2'. split; [rewrite Ea2; reflexivity|]. exact (proj1 M2).
  - split; [reflexivity|]. split; [reflexivity|]. split; [exact U6o|]. split; [reflexivity|]. exists l1. split; [|exact Ll1]. unfold a3. cbn [g_n i_j]. f_equal.
  - split; [rewrite Eb1; reflexivity|]. split; [exact N1|]. rewrite Eb1. split; [reflexivity|]. split; [exact I1|]. split; [exact V2o|]. split; [reflexivity|]. cbn [g_n i_j]. rewrite I2. reflexivity.
  - split; [rewrite Eb2; reflexivity|]. split; [exact N2|]. rewrite Eb2. split; [reflexivity|]. split; [exact V3o|reflexivity].
  - rewrite Eb2'. split; [rewrite Eb2; reflexivity|]. exact (proj1 N2).
  - split; [reflexivity|]. split; [reflexivity|]. unfold b3. cbn [g_n g_e g_l g_s]. split; [reflexivity|]. split; [reflexivity|]. do 2 (split; [reflexivity|]).
    destruct k7 as [ff fk fn ftr2 fat]. cbn [f_from f_kept f_now f_at f2] in T1, T2', T3, T4. subst ff fk fn fat.
    split; [reflexivity|]. split; [apply T6|]. split; [constructor; [exact F8|constructor; [exact T8|constructor]]|].
    split; [do 2 eexists; split; [reflexivity|]; split; [exact Ll1|apply late_life; exact Q7]|]. split; [intros o Eo; injection Eo as <-; reflexivity|].
    rewrite <- (T5 q0). unfold HS1.arrived. match goal with |- d_buf _ (HS1.x_start ?e) ++ _ = _ => change (HS1.x_start e) with b0 end. unfold b0. rewrite begin_buf. reflexivity.
  - exists j2, l1. split; [rewrite Eb2; reflexivity|exact Wt].
Qed.
Theorem both_wait : exists a1 a2 a2' a3 b1 b2 b2' b3,
  Grun a1 /\ goes a1 a2 /\ Gs a2 a2' /\ goes a2' a3 /\ goes a3 b1 /\ goes b1 b2 /\ Gs b2 b2' /\ goes b2' b3 /\
  (* the first header section is with nginx; only the client has the body *)
  (g_c unit a1 = hd2 /\ mid a1 0 /\ g_r unit a1 = th /\ got_of a1 = enc th /\ Out (g_s unit a1) = [] /\ g_e unit a1 = []) /\
  (* the 100 is out, and no octet of the body was sent *)
  (g_c unit a2 = hd2 /\ mid a2 0 /\ g_r unit a2 = th /\ Out (g_s unit a2) = s100 /\ g_e unit a2 = [Tev 0 false s100]) /\
  (* the body is sent now *)
  (g_c unit a2' = hd2 ++ bd /\ front_data a2' = []) /\
  (* the first request is answered; nginx waits for the next one on the same connection *)
  (g_c unit a3 = hd2 ++ bd /\ g_r unit a3 = th ++ bd /\ Out (g_s unit a3) = s100 ++ out1 /\ g_e unit a3 = [Tev 0 false s100; Tev 0 true fin1] /\
    exists l, i_j (g_n unit a3) = J None (Some keptT) [] false (enc (th ++ bd)) fin1 [l] /\ Late_life l) /\
  (* the second header section is with nginx *)
  (g_c unit b1 = (hd2 ++ bd) ++ hd2 /\ mid b1 1 /\ g_r unit b1 = (th ++ bd) ++ th /\ got_of b1 = enc (th ++ bd) ++ enc th /\ Out (g_s unit b1) = s100 ++ out1 /\ g_e unit b1 = [Tev 0 false s100; Tev 0 true fin1] /\ length (j_lives (i_j (g_n unit b1))) = 1) /\
  (* its 100 is out, and no octet of its body was sent *)
  (g_c unit b2 = (hd2 ++ bd) ++ hd2 /\ mid b2 1 /\ g_r unit b2 = (th ++ bd) ++ th /\ Out (g_s unit b2) = s100 ++ out1 ++ s100 /\ g_e unit b2 = [Tev 0 false s100; Tev 0 true fin1; Tev 1 false s100]) /\
  (g_c unit b2' = ((hd2 ++ bd) ++ hd2) ++ bd /\ front_data b2' = []) /\
  (* all is done *)
  (g_c unit b3 = ((hd2 ++ bd) ++ hd2) ++ bd /\ g_r unit b3 = ((th ++ bd) ++ th) ++ bd /\ got_of b3 = (enc (th ++ bd) ++ enc th) ++ enc bd /\ g_e unit b3 = E5 /\ g_l unit b3 = snd Z6 /\ p_of unit (g_s unit b3) = q_p (fst Z6) /\
    nreq unit (s_f unit (g_s unit b3)) = 1 /\ d_stat unit (cur unit (s_f unit (g_s unit b3))) = DBlk /\ HapToNgx.HO.FlagsRead unit [q_exp; q_exp] (exec_of unit b3) /\
    (exists l1 l2, j_lives (i_j (g_n unit b3)) = [l1; l2] /\ Late_life l1 /\ Late_life l2) /\ (forall o, j_cur (i_j (g_n unit b3)) = Some o -> o_left o = false) /\
    HS1.arrived unit (exec_of unit b3) = ((hd2 ++ bd) ++ hd2) ++ bd).
Proof.
  destruct both_wait_at as (a1 & a2 & a2' & a3 & b1 & b2 & b2' & b3 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & _).
  exists a1, a2, a2', a3, b1, b2, b2', b3. do 15 (split; [assumption|]). assumption.
Qed.

(** ** Every run with this client

    Whenever HAProxy has an octet of the first body, the first 100 is in its
    output already; and for an octet of the second body the whole first
    response and the second 100 are there. *)
Theorem both_order g : Grun g ->
  length (had (g_s unit g)) <= len1 \/ (length (had (g_s unit g)) <= len2 /\ starts s100 (Out (g_s unit g))) \/ starts (s100 ++ out1 ++ s100) (Out (g_s unit g)).
Proof.
  intros R. assert (I : length (g_c unit g) <= len1 \/ (length (g_c unit g) <= len2 /\ starts s100 (Out (g_s unit g))) \/ starts (s100 ++ out1 ++ s100) (Out (g_s unit g))).
  { induction R as [|g g' R IH S]; [left; apply Nat.leb_le; vm_compute; reflexivity|]. destruct S; cbn [g_c g_s] in *; auto.
    destruct (out_grows _ _ _ _ H) as (x & ->). destruct IH as [IH|[(IH & IH2)|IH]]; [auto|right; left; split; [exact IH|apply starts_app; exact IH2]|right; right; apply starts_app; exact IH]. }
  destruct (od_client _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (late_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R)) as (z & E). rewrite E, length_app in I.
  destruct I as [I|[(I & I2)|I]]; [left; lia|right; left; split; [lia|exact I2]|auto].
Qed.

(** ** The verdict *)
Local Abbreviation QS := [q_exp; q_exp].
Local Abbreviation bs := (((hd2 ++ bd) ++ hd2) ++ bd).
Lemma plain_qs : Forall Plain QS.
Proof. repeat constructor; try discriminate; vm_compute; reflexivity. Qed.
Lemma writes_qs c : starts c bs -> Writes QS [] c.
Proof. intros S. unfold Writes. replace (xs (map ser QS ++ [])) with bs by (vm_compute; reflexivity). exact S. Qed.
(** The test for the 100 looks at the fields of the request only. *)
Lemma asks_same s s' : c_rq s' = c_rq s -> c_ls s' = c_ls s -> Asks100 s -> Asks100 s'.
Proof. unfold Asks100, asks100. intros -> ->. auto. Qed.
Local Abbreviation READING := (Reading unit top CF kf 1024 QS [] []).
Definition all5 : bytes := s100 ++ out1 ++ s100 ++ out1.
Definition ends5 (c : nat) : nat := nth c [0; length s100; length (s100 ++ out1); length (s100 ++ out1 ++ s100); length all5] 0.
Theorem both_safe : exists g, Grun g /\ HccFeed.Done unit 1024 hd2 QS [] g /\ READING (exec_of unit g) [] None (i_j (g_n unit g)) /\ g_e unit g = E5 /\ Out (g_s unit g) = all5 /\ l_W (g_l unit g) = W5 /\
  forall cd, cd <= 4 -> exists o u fqs Wc Rc Wu Ru b1 b2 mc mu, let e := merge o u fqs Wc Rc Wu Ru b1 b2 (put 0 E5) (length (l_R (g_l unit g))) (l_W (g_l unit g)) cd mc mu in
    HCCv1.WF e /\ HCCv1.Consistent e /\ HCCv1.Safe e /\ (forall rp eof, cl_events rp eof (firstn (ends5 cd) all5) cd [m_post; m_post] 0 0 = firstn cd (evs (l_W (g_l unit g)))).
Proof.
  destruct both_wait as (g1 & g2 & g2' & g3 & g4 & g5 & g5' & g & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & _ & _ & _ & _ & _ & _ & _ & (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & (l1 & l2 & A10 & _) & A11 & A12)).
  assert (G : Grun g) by exact (goes_run _ _ (goes_run _ _ R1 R2) (goes_goes _ _ _ (GoS _ _ _ (Go0 _) R3) (goes_goes _ _ _ R4 (goes_goes _ _ _ R5 (goes_goes _ _ _ R6 (goes_goes _ _ _ (GoS _ _ _ (Go0 _) R7) R8)))))).
  assert (Eo : Out (g_s unit g) = all5) by (unfold out_of; rewrite A6; exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 ends_2))))))).
  assert (D : HccFeed.Done unit 1024 hd2 QS [] g).
  { split; auto; [exact plain_qs|apply Nat.leb_le; vm_compute; reflexivity|apply writes_qs; rewrite A1; apply starts_refl|rewrite A7; reflexivity|rewrite A6|rewrite A10; reflexivity]. unfold NgxHF.Short. rewrite z6_log. vm_compute. discriminate. }
  assert (Re : READING (exec_of unit g) [] None (i_j (g_n unit g))).
  { split; [apply HapPartial.AhNone; left; reflexivity| |exact (ConnSafe.sers_texts [] ltac:(constructor))|intros w E; discriminate E|intros o Oo Lo; rewrite (A11 o Oo) in Lo; discriminate Lo].
    destruct (writes_qs _ (starts_refl _)) as (z & E). exists z. rewrite A12, E. reflexivity. }
  exists g. do 5 (split; [assumption|]). split; [rewrite A5; exact z6_W|]. intros cd Lc.
  destruct (late_observed unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ none1 calls1 _ _ _ _ _ _ Asks100 Waits2 hd2 [] (fun i X => X) (fun x X => False_ind _ X) (fun x X => False_ind _ X) ok1 asks_same QS [] NgxHFWitness.calls HapStops.cf_stops g [] [] None cxh (firstn (ends5 cd) all5) cd G D Re)
    as (o & u & fqs & Wc & Rc & Wu & Ru & b1 & b2 & mc & mu & V1 & V2 & V3 & _ & _ & V4).
  - repeat constructor; vm_compute; reflexivity.
  - rewrite A5, z6_W. intros x s Ix. repeat (destruct Ix as [Ix|Ix]; [injection Ix as _ <-; discriminate|]). destruct Ix.
  - rewrite Eo. exists (skipn (ends5 cd) all5). symmetry. apply firstn_skipn.
  - rewrite A5, z6_W. exact Lc.
  - rewrite A5, z6_W. intros p x Lp Ep. do 5 (destruct cd as [|cd]; [do 4 (destruct p as [|p]; [try lia; injection Ep as <-; apply Nat.leb_le; vm_compute; reflexivity|]); destruct p; discriminate Ep|]). lia.
  - rewrite A4 in *. exists o, u, fqs, Wc, Rc, Wu, Ru, b1, b2, mc, mu. split; [exact V1|]. split; [exact V2|]. split; [apply V3; constructor|exact V4].
Qed.

(** ** Octets of the next request that are read together with the body
    (IV798)

    In the C code there is one way to it: the whole body is in the header's
    buffer, and more behind it.  That is [NgxJoint.JKeep], and
    [HccInterimWit.twice_joint] is such a run (20 octets of the second
    request).  A read of a body that is late has the bound of the body's
    length ([NgxLate.reader_tight]), so nothing of the next request is read
    with it.  [read_ahead] is a run of the model without that bound: one read
    gives the body and 20 octets more, and the next request begins on
    them. *)
Definition ext : list Z := Eval vm_compute in firstn 20 (enc th).
Definition handX : SpecHandoff.handoff := Eval vm_compute in SpecHandoff.mkHand (memT ++ ext) nT ext SpecRequestInit.new_request.
Definition keptX : SpecBodyEnd.kept := Eval vm_compute in SpecBodyEnd.mkKept memT nT 5 handX.
Definition copyX : SpecBodyEnd.copied := Eval vm_compute in SpecBodyEnd.mkCopied [] ext handX.
Definition callsX (c : SE.copied) : Prop := c = copyX.
Lemma okX c : callsX c -> SE.copied_ok c.
Proof. intros ->. split; [vm_compute; reflexivity|split; vm_compute; reflexivity]. Qed.
Lemma handX_late : LateHand callsX keptX (enc bd ++ ext).
Proof.
  assert (R1 : rrun false (skipn nT memT) 5 (Rst [] true [] 5 [] [])) by (eapply RRS; [apply RR0|]; exact (RIn false [] [] 5 [] [])).
  assert (R2 : rrun false (skipn nT memT) 5 (Rst [] true (enc bd ++ ext) 5 [] (enc bd ++ ext))) by (eapply RRS; [exact R1|]; apply (RRecv false [] [] 5 [] [] (enc bd ++ ext)); [lia|discriminate|discriminate]).
  exists copyX, (Rst [] true ext 0 (enc bd) (enc bd ++ ext)). split; [reflexivity|]. split; [|repeat split].
  eapply RRS; [exact R2|]. exact (RTake false [] (enc bd ++ ext) 5 [] (enc bd ++ ext)).
Qed.
Local Abbreviation Kx := (kstep Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 callsX []).
Local Abbreviation LogX := (klog Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 callsX [] Asks100).
Definition Logged (j : jst) : Prop := exists t w E, LogX (I j t w) E.
Lemma logged_k j j' x : Logged j -> Kx j j' -> j_wire j' = j_wire j ++ x -> Logged j'.
Proof. intros (t & w & E & L) S W. do 3 eexists. eapply KLBase; [exact L|exact S|exact W]. Qed.
Lemma logged_j j j' : Logged j -> Jst j j' -> j_wire j' = j_wire j -> (exists o, j_cur j' = Some o /\ o_sent o = false) -> Logged j'.
Proof. intros L S W _. apply (logged_k j j' [] L); [apply KBase; exact S|rewrite app_nil_r; exact W]. Qed.
Lemma life_x : exists s0 s1, Star (start_in [] [] fresh0) s0 /\ ExitAt s0 keptX /\ Star s0 s1 /\
  (exists out, c_ph s1 = IVNgxCaller.PEnd (EAcc (enc th ++ enc bd ++ ext) (Z.of_nat (length t_exp)) out)) /\ negb (Q.rq_keep (c_rq s1) =? 0)%Z = true /\ got (c_ph s1) = got (c_ph s0) ++ enc bd ++ ext /\ exists d, NgxJoint.Held s1 d /\ req_method d = m_post.
Proof.
  do 2 eexists. split; [eapply CS1; [apply SLine; apply CL.LAgain; vm_compute; reflexivity|]; norm; eapply CS1; [apply SLine; apply (CL.LRead _ (enc th))|]; norm; eapply CS1; [eapply SLineOk; vm_compute; reflexivity|]; to_last; apply CS0|].
  split; [do 2 eexists; split; [reflexivity|]; split; [split; [vm_compute; split; discriminate|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; reflexivity]|split; [vm_compute; discriminate|vm_compute; reflexivity]]|].
  split; [eapply CS1; [eapply SClose; reflexivity|]; norm; eapply CS1; [apply SLen; apply BSC.LReset; vm_compute; reflexivity|]; norm; eapply CS1; [apply SLen; apply (BSC.LRead _ (enc bd ++ ext))|]; norm; eapply CS1; [apply SLen; apply (BSC.LTake _ 5); vm_compute; [split; [reflexivity|discriminate]|discriminate]|]; norm; eapply CS1; [apply SLenEnd; vm_compute; reflexivity|]; norm; apply CS0|].
  split; [eexists; vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. held.
Qed.
Theorem read_ahead : exists i E l, LogX i E /\ j_lives (i_j i) = [l] /\ got (c_ph (l_end l)) = got (c_ph (l_at l)) ++ enc bd ++ ext /\ begun (i_j i) 1 (start_in memT ext fresh0) (l_te l) /\
  l_te l = enc t_exp ++ ext /\ ext <> [].
Proof.
  destruct life_x as (s0 & s1 & S0 & Ex & S1 & (ou & Es) & Kp & Gs1 & d & Hd & Md).
  destruct (life_along Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep IRw none1 [] Logged logged_j 7 None [] [] [] [] (start_in [] [] fresh0) [] s0 s1
    ltac:(do 3 eexists; apply KL0) ltac:(apply (BFirst _ _ SI.new_request); [reflexivity|repeat split]) S0 ltac:(destruct Ex as (h1 & k1 & E & _); eauto) S1 ltac:(do 3 eexists; exact Es)) as (e1 & Q1' & J1).
  assert (e1 = enc th ++ enc bd ++ ext) as -> by (rewrite Es in Q1'; symmetry; exact Q1'). rewrite Kp in J1.
  pose proof (logged_k _ _ [] J1 (KBase _ _ _ _ _ _ _ _ _ _ _ _ (JHead _ _ _ _ _ _ _ _ _ 7 s1 true _ _ _ None [] _ [] _ (ngx_text (req_method d) (rep true)) [] d (rep true) Hd (rep_ok true) eq_refl (app_nil_r _) (text_ne _ _))) eq_refl) as J2.
  cbn [app] in J2. rewrite <- (app_nil_r (ngx_text (req_method d) (rep true))) in J2.
  pose proof (logged_k _ _ _ J2 (KBase _ _ _ _ _ _ _ _ _ _ _ _ (JSend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (text_ne _ _))) eq_refl) as J3.
  pose proof (logged_k _ _ [] J3 (KLate _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ keptX (enc bd ++ ext) Ex Gs1 handX_late) (eq_sym (app_nil_r _))) as J4.
  pose proof (logged_k _ _ [] J4 (KBase _ _ _ _ _ _ _ _ _ _ _ _ (JNew _ _ _ _ _ _ _ _ _ (Some keptX) [] _ _ _ 7 (start_in memT ext fresh0) [] ltac:(apply (BLater _ _ keptX); repeat split))) (eq_sym (app_nil_r _))) as (t & w & E & J5).
  do 3 eexists. split; [exact J5|]. cbn [i_j j_lives app]. split; [reflexivity|]. cbn [l_end l_at l_te]. split; [exact Gs1|]. split; [|split; [vm_compute; reflexivity|discriminate]].
  right. split; [reflexivity|]. eexists. split; [reflexivity|]. cbn [o_left o_beg o_tb]. split; [reflexivity|]. split; [reflexivity|]. vm_compute. reflexivity.
Qed.
