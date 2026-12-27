(** * IV731, IV735, IV738: two equal requests, each answered twice

    One client connection carries the same POST twice, with the field
    "Expect: 100-continue".  HAProxy forwards both with the field; nginx
    reads both, writes "100 Continue" and then a 200 for each; HAProxy
    relays all four, and the client reads them.

    - [ngx_twice]: nginx's events, by both requests' own fields ([Asks100]:
      the value of the stored line, as in [ngx_http_test_expect]);
    - [hap_twice]: HAProxy's.  For the first request the 100 and the final
      response are both read before the first is written; for the second the
      100 is written before the final response is read;
    - [twice_joint]: all premises of [HccInterim] hold at once;
    - [twice_safe]: the verdict is [HCCv1.Safe] at each of the five points
      where a client has read 0, 1, 2, 3 or 4 of them, and that client reads
      them for the requests 0, 0, 1, 1;
    - [same_texts], [told_apart] (IV735): the two 100s have the same octets,
      the two final responses too.  Only their places differ, and the
      events they relay;
    - [expect_removed] (IV723): a proxy that answers the expectation itself
      and drops the field does not agree with HCC v1's forwarding rule.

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
From IVLife Require Import HccPartial RespCut RespEvents HccExpand HccMerge HapInterim NgxInterim HccInterim.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecHash.
From IVLife Require HapNgxWit ConnWit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.



(** ** The request *)
Definition q_exp : request := mkRequest (req_method q_post) (req_target q_post) (1, 1)
  [(b "Host", b "a.example"); (b "Expect", b "100-continue"); (b "Content-Length", b "5")] (req_body q_post) [].
Definition r_exp : hreq := HapForwardWit.held q_exp (req_fields q_exp) 17.
Definition h_exp : htx := Eval vm_compute in h_of (rec_from r_exp 5).
Definition t_exp : bytes := Eval vm_compute in text (phi0, h_exp).
Lemma exp_sent : t_exp = HapForwardWit.lines ["POST /form HTTP/1.1"; "host: a.example"; "expect: 100-continue"; "content-length: 5"] (b "hello").
Proof. vm_compute. reflexivity. Qed.

(** ** The client connection *)
Local Abbreviation Q1 := (quiet_stages unit top CF).
Local Abbreviation from B := (LOut, begin unit Q1 false B).
Local Abbreviation qs2 := [q_exp; q_exp].
Local Abbreviation B2 := (ser q_exp ++ firstn 9 (ser q_exp)).
Lemma exp_exp9 : ReadsOne q_exp r_exp 5 (b "hello") (firstn 9 (ser q_exp)).
Proof.
  pose proof (StStart unit Q1 (no_undo unit) 1024 (from B2)) as R. calc R. enter_s R. head_s R (length (ser q_exp) - 5) MData 17%N 5%N q_exp (req_fields q_exp). data_s R 5. fin_s R. one_done R.
Qed.
Lemma exp_only : ReadsOne q_exp r_exp 5 (b "hello") [].
Proof.
  pose proof (StStart unit Q1 (no_undo unit) 1024 (from (ser q_exp ++ []))) as R. calc R. enter_s R. head_s R (length (ser q_exp) - 5) MData 17%N 5%N q_exp (req_fields q_exp). data_s R 5. fin_s R. one_done R.
Qed.
Record FrontE (f : HapSafe.exec unit) : Prop := mkFrontE {
  fe_start : x_start f = begin unit Q1 false B2;
  fe_count : length (x_kept f) = 1;
  fe_exe : Exe unit Q1 (no_undo unit) kf 1024 1024 f;
  fe_last : d_stat unit (snd (x_end f)) = DBlk;
  fe_wrote : Wrote unit qs2 f [];
  fe_got : arrived unit f = ser q_exp ++ ser q_exp;
  fe_flags : FlagsRead unit qs2 f;
  fe_one : Decided unit f 0 h_exp;
  fe_two : Decided unit f 1 h_exp }.
Lemma front_exp : exists f, FrontE f.
Proof.
  destruct exp_exp9 as (tr1 & w1 & R1 & V1 & D1 & Rc1 & F1). destruct exp_only as (tr2 & w2 & R2 & V2 & D2 & Rc2 & F2).
  assert (L : length (ser q_exp) <= 1024) by (apply Nat.leb_le; vm_compute; reflexivity).
  assert (J : firstn 9 (ser q_exp) ++ skipn 9 (ser q_exp) = ser q_exp ++ []) by (rewrite app_nil_r; apply firstn_skipn).
  pose proof (next_done _ _ _ (skipn 9 (ser q_exp)) D1 ltac:(vm_compute; discriminate) ltac:(rewrite J, app_nil_r; exact L) ltac:(rewrite J, app_nil_r; intros (z & E); discriminate E)) as N1. pose proof (at_done _ _ _ D1) as A1.
  pose proof D1 as (_ & _ & _ & _ & _ & B1 & _). pose proof D2 as (_ & _ & _ & G2 & _ & _ & _). rewrite J in N1.
  assert (Ga : arrived unit (HapSafe.Exec unit (begin unit Q1 false B2) [Item unit tr1 w1 [] (skipn 9 (ser q_exp)) (begin unit Q1 false (ser q_exp ++ []))] tr2 (LOut, w2)) = ser q_exp ++ ser q_exp).
  { unfold arrived, later_got. cbn [x_start x_kept x_steps flat_map i_steps i_idle map]. rewrite V1, V2, begin_buf. vm_compute. reflexivity. }
  exists (HapSafe.Exec unit (begin unit Q1 false B2) [Item unit tr1 w1 [] (skipn 9 (ser q_exp)) (begin unit Q1 false (ser q_exp ++ []))] tr2 (LOut, w2)). split; cbn [x_start x_kept x_steps x_end].
  - reflexivity.
  - reflexivity.
  - unfold Exe. cbn [x_start x_kept x_steps x_end]. eapply LKept; [exact R1|exact Logic.I|exact A1|exact N1|exact (HapServerWit.at_new _)|rewrite B1, J, app_nil_r; exact L|apply LLast; exact R2].
  - exact G2.
  - exists []. rewrite Ga. vm_compute. reflexivity.
  - exact Ga.
  - unfold FlagsRead, HapServer.ends. cbn [x_kept x_end map app i_end snd]. constructor; [exact F1|constructor; [exact F2|constructor]].
  - exists w1, (rec_from r_exp 5). split; [reflexivity|]. split; [exact Rc1|vm_compute; reflexivity].
  - exists w2, (rec_from r_exp 5). split; [reflexivity|]. split; [exact Rc2|vm_compute; reflexivity].
Qed.

(** ** nginx *)
Module NW := HapNgxWit.
Local Abbreviation rcv2 := (t_exp ++ t_exp).
Definition str3 : list Z := Eval vm_compute in enc rcv2.
Definition n3 : nat := Eval vm_compute in length t_exp.
Definition here3 : list Z := Eval vm_compute in firstn (n3 + 20) str3.
Definition mem3 : list Z := Eval vm_compute in NW.nul_at [25; 36; 44; 58; 74; 77]%nat here3.
Definition hand3 : SpecHandoff.handoff := Eval vm_compute in SpecHandoff.mkHand mem3 n3 (skipn n3 here3) SpecRequestInit.new_request.
Definition kept3 : SpecBodyEnd.kept := Eval vm_compute in SpecBodyEnd.mkKept mem3 (n3 - 5) 5 hand3.
Definition calls3 (x : SE.kept) : Prop := x = kept3.
Lemma ok3 x : calls3 x -> SE.kept_ok x /\ SE.kept_in x.
Proof. intros ->. split; [split; [|split]; vm_compute; reflexivity|vm_compute; lia]. Qed.
(** The test of [ngx_http_test_expect] on the caller's state: HTTP/1.1 or
    later, and the value of the field, without regard to case. *)
Definition asks100 (s : cst) : bool :=
  (1001 <=? Q.rq_ver (c_rq s))%Z && existsb (fun l => if list_eq_dec Z.eq_dec (S.key l) (enc (b "expect")) then if list_eq_dec Z.eq_dec (SpecHash.lower (snd l)) (enc (b "100-continue")) then true else false else false) (c_ls s).
Definition Asks100 (s : cst) : Prop := asks100 s = true.
Local Abbreviation Star := (CStar Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep).
Local Abbreviation fresh0 := ConnWit.NgxC.fresh0.
Local Ltac norm := match goal with |- CStar _ _ _ _ _ _ (IVNgxCaller.St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (phase_norm _ _ _ _ _ _ p p'); [vm_compute; reflexivity|] end.
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1%Z); [first [eapply HK.HpSome; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; discriminate|vm_compute; reflexivity]|apply HK.HpNone; left; vm_compute; reflexivity]|vm_compute; discriminate].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1%Z); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].
Local Ltac to_body := norm; eapply CS1; [eapply SEmpty; vm_compute; reflexivity|]; norm; eapply CS1; [apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]|]; norm.
Local Ltac to_last := norm; eapply CS1; [host_ok|]; norm; eapply CS1; [store|]; norm; eapply CS1; [store|]; norm; eapply CS1; [store|]; to_body.
Local Ltac post_end := eapply CS1; [eapply SClose; reflexivity|]; norm; eapply CS1; [apply SLen; apply (BSC.LTake _ 5); vm_compute; [split; [reflexivity|discriminate]|discriminate]|];
  norm; eapply CS1; [apply SLenEnd; vm_compute; reflexivity|]; norm; apply CS0.
Lemma first3 : exists s0 s1, Star (start_in [] here3 fresh0) s0 /\ ExitAt s0 kept3 /\ Star s0 s1 /\
  c_ph s1 = IVNgxCaller.PEnd (EAcc here3 (Z.of_nat n3) NW.body) /\ Q.rq_keep (c_rq s1) <> 0%Z /\ got (c_ph s1) = got (c_ph s0) /\ Asks100 s1.
Proof.
  do 2 eexists. split; [eapply CS1; [eapply SLineOk; vm_compute; reflexivity|]; to_last; apply CS0|].
  split.
  { do 2 eexists. split; [reflexivity|]. split; [|split; [vm_compute; discriminate|vm_compute; reflexivity]].
    split; [vm_compute; split; discriminate|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; reflexivity]. }
  split; [post_end|]. split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|]. split; vm_compute; reflexivity.
Qed.
Definition k33 : list Z := Eval vm_compute in firstn n3 mem3.
Definition r33 : list Z := Eval vm_compute in skipn n3 here3.
Lemma second3 : exists m s2, Star (start_in k33 r33 fresh0) m /\ (exists h k, c_ph m = IVNgxCaller.PClose h k) /\ Star m s2 /\
  c_ph s2 = IVNgxCaller.PEnd (EAcc (k33 ++ skipn n3 str3) (Z.of_nat (List.length str3)) NW.body) /\ negb (Q.rq_keep (c_rq s2) =? 0)%Z = true /\ Asks100 s2.
Proof.
  do 2 eexists. split.
  { eapply CS1; [apply SLine; apply CL.LAgain; vm_compute; reflexivity|]. norm; eapply CS1; [apply SLine; apply (CL.LRead _ (skipn (n3 + 20) str3))|].
    norm; eapply CS1; [eapply SLineOk; vm_compute; reflexivity|]. to_last. apply CS0. }
  split; [do 2 eexists; reflexivity|]. split; [post_end|]. split; [reflexivity|]. split; vm_compute; reflexivity.
Qed.
Theorem ngx_exp : exists e, TwoExec Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep str3 e /\ TwoRepr (fun i => i = SI.new_request) calls3 kept3 e /\ Continuous e /\ e_k0 e = [] /\
  negb (Q.rq_keep (c_rq (e_s2 e)) =? 0)%Z = true /\ exists h k m, Star (start_in (e_k e) (e_r e) (e_q2 e)) m /\ c_ph m = IVNgxCaller.PClose h k /\ Star m (e_s2 e) /\ Asks100 (e_s1 e) /\ Asks100 (e_s2 e).
Proof.
  destruct first3 as (s0 & s1 & S0 & Ex & Bo & E1 & Kp & G & X1). destruct second3 as (m & s2 & N1 & (h & k & Em) & N2 & E2 & K2 & X2).
  exists (mkExec [] here3 fresh0 s0 s1 k33 r33 fresh0 s2). split; [|split; [|split; [exact G|split; [reflexivity|split; [exact K2|exists h, k, m; auto 10]]]]].
  - split; cbn [e_k0 e_w1 e_q1 e_s0 e_s1 e_k e_r e_q2 e_s2].
    + exact S0.
    + destruct Ex as (h1 & k1 & E & _). exists h1, k1. exact E.
    + exact Bo.
    + do 3 eexists. exact E1.
    + exact Kp.
    + exact (cstar_trans _ _ _ _ _ _ _ _ _ N1 N2).
    + do 3 eexists. exact E2.
    + rewrite E1. exists (skipn (n3 + 20) str3). vm_compute. reflexivity.
    + intros d E. rewrite E2 in E. change (k33 ++ skipn n3 str3 = k33 ++ r33 ++ d) in E. apply app_inv_head, (f_equal (skipn 20)) in E.
      change (skipn 20 (r33 ++ d)) with d in E. exists []. rewrite <- E, <- G, E1. vm_compute. reflexivity.
  - split; cbn [e_k0 e_w1 e_q1 e_s0 e_s1 e_k e_r e_q2 e_s2].
    + exists SI.new_request. split; [reflexivity|]. repeat split.
    + reflexivity.
    + exact Ex.
    + vm_compute. reflexivity.
    + reflexivity.
    + repeat split.
Qed.


(** ** The responses *)
Definition fin3 : bytes := nt true.
Definition in3 : bytes := s100 ++ fin3 ++ s100 ++ fin3.
Definition out3 : bytes := s100 ++ ht true true ++ s100 ++ ht true true.
Definition E3 : list tev := [Tev 0 false s100; Tev 0 true fin3; Tev 1 false s100; Tev 1 true fin3].

(** ** HAProxy: computing steps, with the 100s *)
Inductive qcmd := QP (c : pcmd) | Q100 | QW.
Definition w100 : bytes := [x43; x6f; x6e; x74; x69; x6e; x75; x65].
Definition qdo (x : qst * lst) (c : qcmd) : option (qst * lst) :=
  let '(Q p ic, l) := x in
  match c with
  | QP c => match pdo p c with
      | Some p' => if negb (p_fsent p) && p_fsent p' && match p_fcur p with Some a => match ic a with [] => false | _ => true end | None => false end then None else Some (Q p' (live p' ic), base_l p p' l)
      | None => None end
  | Q100 => match p_bcur p, b_cur (p_back p) with
      | Some a, Some st => match p_heap p a, s_put st, p_res p with
          | Some _, _ :: _, false => if HapReq.ver11 (ver_of (s_h st)) && bytes_eqb (firstn (length s100) (skipn (p_pos p) (p_in p))) s100 then Some (Q (took p (length s100)) (upd ic a (ic a ++ [w100])), read_l p a (length s100) l) else None
          | _, _, _ => None end
      | _, _ => None end
  | QW => match p_fcur p with
      | Some a => match p_heap p a, p_fsent p, ic a with Some _, false, why :: r => Some (Q (gave p (text100 why)) (upd ic a r), write_l p a (length (text100 why)) l) | _, _, _ => None end
      | None => None end
  end.
Section QDO.
Variables (K : Type) (e : HapSafe.exec K).
Definition QCan (x : qst * lst) (c : qcmd) : Prop := match c with QP c => PCan K e (q_p (fst x)) c | _ => True end.
Lemma qdo_step x c x' : qlog K e (fst x) (snd x) -> qdo x c = Some x' -> QCan x c -> qlog K e (fst x') (snd x').
Proof.
  destruct x as [[p ic] l]. cbn [fst snd]. intros R. destruct c as [c| |]; cbn [qdo QCan fst q_p].
  - destruct (pdo p c) as [p'|] eqn:E; [|discriminate]. match goal with |- (if ?x then _ else _) = _ -> _ => destruct x eqn:G; [discriminate|] end. intros H N. injection H as <-. cbn [fst snd].
    eapply QLBase; [exact R|exact (pdo_step _ _ _ _ _ E N)|]. intros S0 S1 a Ea. rewrite S0, S1, Ea in G. cbn in G. destruct (ic a); [reflexivity|discriminate G].
  - destruct (p_bcur p) as [a|] eqn:Eb; [|discriminate]. destruct (b_cur (p_back p)) as [st|] eqn:Ec; [|discriminate]. destruct (p_heap p a) eqn:Eh; [|discriminate]. destruct (s_put st) eqn:Ep; [discriminate|]. destruct (p_res p) eqn:Er; [discriminate|].
    match goal with |- (if ?x then _ else _) = _ -> _ => destruct x eqn:G; [|discriminate] end. apply andb_true_iff in G as (G1 & G2). apply bytes_eqb_eq in G2. intros H _. injection H as <-. cbn [fst snd].
    eapply (QLRead K e p ic l a st s100 (skipn (length s100) (skipn (p_pos p) (p_in p))) w100); [exact R|exact Eb|rewrite Eh; discriminate|exact Ec|rewrite Ep; discriminate|exact G1|exact Er|rewrite <- G2 at 1; symmetry; apply firstn_skipn|apply reads_s100].
  - destruct (p_fcur p) as [a|] eqn:Ef; [|discriminate]. destruct (p_heap p a) eqn:Eh; [|discriminate]. destruct (p_fsent p) eqn:Es; [discriminate|]. destruct (ic a) as [|why r] eqn:Ei; [discriminate|]. intros H _. injection H as <-. cbn [fst snd].
    eapply QLWrite; [exact R|exact Ef|rewrite Eh; discriminate|exact Es|exact Ei].
Qed.
Fixpoint qgo (x : qst * lst) (cs : list qcmd) : option (qst * lst) := match cs with [] => Some x | c :: cs' => match qdo x c with Some x' => qgo x' cs' | None => None end end.
Fixpoint qreads (x : qst * lst) (cs : list qcmd) : list (nat * htx) :=
  match cs with [] => [] | c :: cs' => match c with QP c => reads_of (q_p (fst x)) c | _ => [] end ++ match qdo x c with Some x' => qreads x' cs' | None => [] end end.
Fixpoint qputs (x : qst * lst) (cs : list qcmd) : list resp :=
  match cs with [] => [] | c :: cs' => match c with QP c => puts_of (q_p (fst x)) c | _ => [] end ++ match qdo x c with Some x' => qputs x' cs' | None => [] end end.
Lemma qgo_run cs : forall x r, qlog K e (fst x) (snd x) -> qgo x cs = Some r -> Forall (fun x => Decided K e (fst x) (snd x)) (qreads x cs) -> Forall Out_ok (qputs x cs) -> qlog K e (fst r) (snd r).
Proof.
  induction cs as [|c cs IH]; intros x r R H A B; cbn [qgo qreads qputs] in *; [injection H as <-; exact R|]. destruct (qdo x c) as [x1|] eqn:E; [|discriminate H]. apply Forall_app in A as (A1 & A2), B as (B1 & B2).
  refine (IH _ _ (qdo_step _ _ _ R E _) H A2 B2). destruct c as [c| |]; [|exact Logic.I|exact Logic.I]. cbn [QCan]. destruct c; cbn; auto; [inversion_clear A1 as [|? ? X _]; exact X|].
  intros a rq r0 why Ea Eh. unfold puts_of in B1. rewrite Ea, Eh in B1. inversion_clear B1 as [|? ? X _]. exact X.
Qed.
End QDO.
Definition send9 : list qcmd := map QP (write_out 9).
Definition cmdsE : list qcmd :=
  [QP (MRead 3 h_exp); QP MTake] ++ send9 ++ [QP (MRecv (s100 ++ fin3)); Q100; QP MResp; QW; QP MPut; QP (MBack KDetach); QP MNext; QP (MFree 3)] ++
  [QP (MRead 3 h_exp); QP MTake] ++ send9 ++ [QP (MRecv (s100 ++ fin3)); Q100; QW; QP MResp; QP MPut].
Definition i100 : nat := 25.
Definition n1i : nat := Eval vm_compute in length (s100 ++ fin3).
Definition n2i : nat := Eval vm_compute in length in3.
Definition n1o : nat := Eval vm_compute in length (s100 ++ ht true true).
Definition n2o : nat := Eval vm_compute in length out3.
(** Request 0 has the events 0 and 1, request 1 the events 2 and 3. *)
Definition W3 : list wev := [(Ev 0 false (0, 25), Some 0); (Ev 0 true (25, n1o), Some 1); (Ev 1 false (n1o, n1o + 25), Some 2); (Ev 1 true (n1o + 25, n2o), Some 3)].
Theorem hap_twice f : FrontE f -> exists q l, qlog unit f q l /\ p_out (q_p q) = out3 /\ p_in (q_p q) = in3 /\ b_sent (p_back (q_p q)) = rcv2 /\ b_log (p_back (q_p q)) = [(phi0, h_exp); (phi0, h_exp)] /\
  l_W l = W3 /\ l_R l = put 0 E3.
Proof.
  intros F. destruct (qgo (q0, l0) cmdsE) as [(q, l)|] eqn:E; [|exfalso; clear F; vm_compute in E; discriminate E].
  assert (R : qlog unit f q l).
  { refine (qgo_run unit f cmdsE (q0, l0) (q, l) (QL0 _ _) E _ _).
    - assert (X : qreads (q0, l0) cmdsE = [(0, h_exp); (1, h_exp)]) by (clear; vm_compute; reflexivity). rewrite X. constructor; [exact (fe_one _ F)|constructor; [exact (fe_two _ F)|constructor]].
    - assert (X : qputs (q0, l0) cmdsE = [value_of m_post (rep true); value_of m_post (rep true)]) by (clear; vm_compute; reflexivity). rewrite X. constructor; [exact (value_out _ _ (rep_ok true))|constructor; [exact (value_out _ _ (rep_ok true))|constructor]]. }
  exists q, l. split; [exact R|]. clear R F. vm_compute in E. injection E as <- <-. repeat (split; [vm_compute; reflexivity|]). vm_compute. reflexivity.
Qed.

(** ** Both programs *)
Local Abbreviation IJT := (IJoint unit top CF kf 1024 (fun i => i = SI.new_request) calls3 gHost (gCall 1001) (gDisp gT) gPrh gKeep Asks100 qs2 [] B2).
Local Abbreviation READING := (Reading unit top CF kf 1024 qs2 [] []).
Lemma plain2 : Forall Plain qs2.
Proof. repeat constructor; try discriminate; vm_compute; reflexivity. Qed.
Theorem twice_joint : exists f q l i, IJT f q l [] i E3 rcv2 /\ READING f [] None (i_j i) /\ p_out (q_p q) = out3 /\ l_W l = W3.
Proof.
  destruct front_exp as (f & F). destruct (hap_twice f F) as (q & l & R & Eo & Ei & Es & El & Ew & _). pose proof F as [F1 F2 F3 F4 F5 Ga F6 _ _]. destruct ngx_exp as (e & T & Rp & Co & K0e & Kp & h & k & m & M1 & M2 & M3 & X1 & X2).
  assert (LB : length B2 <= 1024) by (apply Nat.leb_le; vm_compute; reflexivity). assert (Sh : NgxHF.Short (concat (map HC.text [(phi0, h_exp); (phi0, h_exp)]) ++ probe ++ probe)) by (unfold NgxHF.Short; vm_compute; discriminate).
  destruct (inv unit f q l R) as (ph & lg & y & av & nm & ((_ & k0 & (Hr & _) & [_ _ _ _ _ _ _ _ (_ & _ & _ & Eb & _)]) & Sa & _)). pose proof (sa_back _ _ Sa) as Ep. rewrite Ep in Eb.
  set (t := mkHops unit f (y_x y) rcv2 e kept3).
  assert (Hp : Hops unit top CF kf 1024 (fun i => i = SI.new_request) calls3 gHost (gCall 1001) (gDisp gT) gPrh gKeep qs2 [] B2 t).
  { split; cbn [t t_front t_mid t_rcv t_ngx t_kept]; auto; [exact plain2|rewrite F2; reflexivity|exact (run_x _ _ _ _ (z_run _ _ _ _ _ (hrun_z _ _ _ _ _ _ _ Hr)))|rewrite Eb, Es; exists []; rewrite app_nil_r; reflexivity|unfold sent_texts; cbn [t t_mid]; rewrite Eb, El; exact Sh]. }
  pose proof (fun x X => proj1 (ok3 x X)) as K1. pose proof (fun x X => proj2 (ok3 x X)) as K2.
  destruct (ngx_values unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ calls3 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs2 [] B2 t Hp) as (ds & Hd & _).
  assert (Ld : length ds = 2) by (rewrite (proj1 Hd), (proj1 (ngx_texts unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ calls3 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs2 [] B2 t Hp)); reflexivity).
  destruct ds as [|d1 [|d2 [|? ?]]]; try discriminate Ld.
  assert (Me : forall n d, nth_error [d1; d2] n = Some d -> n < 2 -> req_method d = m_post).
  { intros n d En Ln. destruct (log_method unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ calls3 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs2 [] B2 t Hp _ n d (phi0, h_exp) Hd En) as (Q & _); [cbn [t t_mid]; rewrite Eb, El; destruct n as [|[|n]]; [reflexivity|reflexivity|lia]|]. rewrite <- Q. vm_compute. reflexivity. }
  pose proof (Me 0 d1 eq_refl ltac:(lia)) as D1m. pose proof (Me 1 d2 eq_refl ltac:(lia)) as D2m.
  destruct (proj2 Hd 0 d1 eq_refl) as (r1 & o1 & z1 & A1 & D1). destruct (proj2 Hd 1 d2 eq_refl) as (r2 & o2 & ? & ? & z2 & z2' & _ & A2 & D2). cbn [t t_ngx] in A1, A2.
  destruct (both_asked Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep (fun i => i = SI.new_request) calls3 [] Asks100 7 7 str3 kept3 e d1 d2 (rep true) (rep true) T Rp Co K0e) as (i & Li & Lj & _ & Wj & Go & zj & Ej).
  { do 4 eexists. split; [exact A1|exact D1]. } { do 4 eexists. split; [exact A2|exact D2]. } { exact (rep_ok true). } { exact (rep_ok true). } { reflexivity. } { rewrite Kp. reflexivity. } { exists h, k, m. auto. } { exact X1. } { exact X2. }
  rewrite D1m, D2m in Li, Wj. exists f, q, l, i. split; [|split; [|split; [exact Eo|exact Ew]]].
  - split; auto.
    + exact plain2.
    + rewrite F2. reflexivity.
    + rewrite Es. exists []. rewrite app_nil_r. reflexivity.
    + rewrite El. exact Sh.
    + exists zj. exact Ej.
    + exists []. rewrite app_nil_r, Wj, Ei. reflexivity.
  - split.
    + apply HapPartial.AhNone. left. reflexivity.
    + rewrite Ga. exists []. vm_compute. reflexivity.
    + exact (ConnSafe.sers_texts [] ltac:(constructor)).
    + intros w E. discriminate E.
    + intros o Oo Lo. rewrite (Go o Oo) in Lo. discriminate Lo.
Qed.

(** What the client has: the first [c] of the four. *)
Definition ends3 (c : nat) : nat := nth c [0; 25; n1o; n1o + 25; n2o] n2o.
Theorem twice_safe : exists f q l i, IJT f q l [] i E3 rcv2 /\ READING f [] None (i_j i) /\ p_out (q_p q) = out3 /\ l_W l = W3 /\
  forall cd, cd <= 4 -> exists o u fqs Wc Rc Wu Ru b1 b2 mc mu, let e := merge o u fqs Wc Rc Wu Ru b1 b2 (put 0 E3) (length (l_R l)) W3 cd mc mu in
    HCCv1.WF e /\ HCCv1.Consistent e /\ HCCv1.Safe e /\ (forall rp eof, cl_events rp eof (firstn (ends3 cd) out3) cd [m_post; m_post] 0 0 = firstn cd (evs W3)).
Proof.
  destruct twice_joint as (f & q & l & i & J & Re & Eo & Ew). exists f, q, l, i. split; [exact J|]. split; [exact Re|]. split; [exact Eo|]. split; [exact Ew|]. intros cd Lc.
  pose proof (fun x X => proj1 (ok3 x X)) as K1. pose proof (fun x X => proj2 (ok3 x X)) as K2.
  destruct (interim_observed unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads HapStops.cf_stops cap_ok _ calls3 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls Asks100
    _ _ _ _ _ _ _ _ _ _ _ _ _ cxh (firstn (ends3 cd) out3) cd J Re) as (o & u & fqs & Wc & Rc & Wu & Ru & b1 & b2 & mc & mu & V1 & V2 & V3 & _ & _ & V4).
  - repeat constructor; vm_compute; reflexivity.
  - rewrite Ew. intros x s Ix. repeat (destruct Ix as [Ix|Ix]; [injection Ix as _ <-; discriminate|]). destruct Ix.
  - split; [|split].
    + exists (skipn (ends3 cd) out3). rewrite Eo. symmetry. apply firstn_skipn.
    + rewrite Ew. exact Lc.
    + rewrite Ew. intros p x Lp Ex. do 5 (destruct cd as [|cd]; [do 4 (destruct p as [|p]; [try lia; injection Ex as <-; apply Nat.leb_le; vm_compute; reflexivity|]); destruct p; discriminate Ex|]). lia.
  - rewrite Ew in *. exists o, u, fqs, Wc, Rc, Wu, Ru, b1, b2, mc, mu. split; [exact V1|]. split; [exact V2|]. split; [apply V3; constructor|exact V4].
Qed.

(** ** IV735: equal responses *)
Definition cut_at (w : bytes) (x : ev) : bytes := firstn (snd (ev_at x) - fst (ev_at x)) (skipn (fst (ev_at x)) w).
Theorem same_out : map (cut_at out3) (evs W3) = [s100; ht true true; s100; ht true true].
Proof. vm_compute. reflexivity. Qed.
(** The two final responses stand for the requests 0 and 1, and relay the
    events 1 and 3 of nginx: the statement names event numbers and requests,
    and compares no octets. *)
Theorem told_apart f q l i : IJT f q l [] i E3 rcv2 -> forall p x s, nth_error (l_W l) p = Some (x, Some s) ->
  exists te m, nth_error E3 s = Some te /\ t_fin te = ev_fin x /\ nth_error (b_log (p_back (q_p q))) (t_no te) = Some m /\ Decided unit f (ev_no x) (snd m).
Proof.
  intros J p x s Ex. pose proof (fun x X => proj1 (ok3 x X)) as K1. pose proof (fun x X => proj2 (ok3 x X)) as K2.
  destruct (relayed_for unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads cap_ok _ calls3 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls Asks100 _ _ _ _ _ _ _ _ _ _ p x s J Ex) as (te & m & A & B & C & D & _). exists te, m. auto.
Qed.

(** ** A 100 by the proxy itself (IV723)

    [http_handle_expect_hdr] answers "100 Continue" and removes the field
    from the request before it is forwarded.  Besides [HccExpand.mixed_hcc],
    which is about the response, HCC v1's comparison of the forwarded
    request has no place for it: [HCCv1.fwd1] lets a proxy add an
    expectation, and not take one away. *)
Theorem expect_removed (v v' : qview) : qf v = Some (req_fields q_exp) -> qf v' = Some [(b "Host", b "a.example"); (b "Content-Length", b "5")] -> ~ HCCv1.fwd1 v v'.
Proof.
  intros E E'.
  assert (N : ~ fkept (opts_of (req_fields q_exp)) (req_fields q_exp) [(b "Host", b "a.example"); (b "Content-Length", b "5")]).
  { intros F. specialize (F (b "expect") ltac:(vm_compute; reflexivity)). vm_compute in F. destruct F as (F & _). discriminate F. }
  intros [(_ & _ & F & _)|((fs & fs' & A & _ & X & _) & _)]; [exact (N (F _ _ E E'))|]. rewrite E in A. injection A as <-. vm_compute in X. discriminate X.
Qed.
