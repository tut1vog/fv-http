(** * IV1311 (file WideFrontWit): a client whose request nginx as a proxy
      refuses

    The client writes "get / HTTP/1.1" with a Host.  RFC 9112 lets a method
    be in small letters, so this is a request; nginx's parser takes capital
    letters alone, and refuses at the first octet, before it has read any
    request.  It gives a page of its own and closes; the origin is not asked.

    - [refused_client] (IV1311): the execution is in the domain, the client
      took the whole page for its request 0, the proxy made the page itself
      and has no connection to the origin; the page has the place of the
      client's request; and there is no desync.  Had the client used an octet
      of it for a second request, there would be one.

    So [WideWhole.both_safe] is not said of nothing where the proxy refuses.
    Of the origin's refusal [RefusedFrontWit] is the execution.  No axiom. *)
From Stdlib Require Import String ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main H1Ser Response RRole HFContext HFOctets HFServerRead HFClientRead HFServerConn HFClientConn HFConn HFXRun.
From FvHttp Require TRCommon TRDesync TRUnits.
From NginxFV Require SpecRequestLine SpecRequestInit.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxNormal NgxRefuse NgxRefuseNormal.
From DMNgxProxy Require NgxProxy NgxProxyVersions NgxProxyWide.
From DMJoint Require PairRun.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqAgree RespAgree PairFacts PairSD Refused RefusedReads BothRefuse.
From IVPair Require Import PairLined ClientRun ClientOwn RefusedFacts JoinLined FrontRun RefusedPassed RefusedWhole WideLined WidePassed WideWhole.
From IVPair Require WholeWit RefusedWit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module RN := DMNginx.NgxRefuseNormal.
Local Abbreviation cdw := DMNginx.NgxNormal.cdw.
Local Abbreviation hostb := PairRun.hostb.
Local Abbreviation fresh0 := DMNginx.NgxNormal.fresh0.
Local Abbreviation len := List.length.
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).
Local Abbreviation Ct := PairRun.cdw_contracts.
Local Abbreviation Ex := RefusedWit.cdw_expecting.
Local Abbreviation Nh := RefusedWit.host_there.
Local Abbreviation Ps := (wide_steps cdw hostb).
Local Abbreviation Os := (refusing_steps cdw).
Local Abbreviation PX := (proxy_by Ps).
Local Abbreviation OX := (origin_by Os).
Local Abbreviation seen := (seen Ps Os).

(** ** The request and the page *)
Definition cbytes : bytes := [x67; x65; x74; SP; x2f; SP; x48; x54; x54; x50; x2f; x31; x2e; x31] ++ CR :: LF :: [x48; x6f; x73; x74; COLON; SP; x62; x61; x63; x6b; x65; x6e; x64] ++ CR :: LF :: CRLF_b.
Definition rqc : request := Eval vm_compute in match Exec.spec strict cbytes with OAccept q _ _ => q | _ => WholeWit.no_req end.
Definition ptext : bytes := Eval vm_compute in NR.refusal false false (RN.refuser 400).
Definition rsc : response := Eval vm_compute in match resp_exec rlenient false 200 (req_method rqc) ptext with Exec.Ok (r, _) _ => r | _ => WholeWit.no_rsp end.
Lemma textc : exists cl, ReqOctets strict cbytes rqc cl. Proof. eexists. apply WholeWit.req_text. vm_compute. reflexivity. Qed.
Section WIT.
Variables (ro : rrole) (lv : level).
Local Abbreviation cw := (WholeWit.cw ro lv).
Local Abbreviation kof := WholeWit.kof.
Local Abbreviation fstep := (front_step cw Ps Os).
Local Abbreviation fhist := (front_hist cw Ps Os).
Lemma readsc : ClientSays ro EOpen (req_method rqc) ptext (CRead rsc [] CClose).
Proof. apply CS_read. apply (resp_exec_sound rlenient false 200). vm_compute. reflexivity. Qed.
Definition u1 : list xev := [XcStart 0 rqc cbytes 0; XcWrite cbytes].
Definition u2 : list xev := u1 ++ [XcArrive ptext; XcRead 0 rsc 0 (len ptext) true MClosed].
Inductive Go (w : seen) : seen -> Prop := G0 : Go w w | GS a b : Go w a -> fstep a b -> Go w b.
Lemma go_app a b d : Go a b -> Go b d -> Go a d. Proof. intros A. induction 1; [exact A|econstructor; eauto]. Qed.
Lemma client_does t e out out' p r o : c_out (kof (t ++ [e])) = out' -> Kstep cw e (kof t) -> HFConn.Begins (c_all (kof (t ++ [e]))) (D.s_wire (X.p_n p)) -> c_end (kof (t ++ [e])) = EOpen ->
  Go (mkSeen t (kof t) (@Joint PX OX out p r o)) (mkSeen (t ++ [e]) (kof (t ++ [e])) (@Joint PX OX out' p r o)).
Proof.
  assert (E : kof (t ++ [e]) = kapply e (kof t)) by (unfold WholeWit.kof; rewrite fold_left_app; reflexivity). rewrite E. intros <- K B Op. eapply GS; [apply G0|]. apply (FClient cw Ps Os (mkSeen t (kof t) (@Joint PX OX out p r o)) e K B). intros _ Q. cbn [f_k] in Q. congruence.
Qed.
Lemma first_out (p : X.pst) r o : Go (mkSeen [] (kof []) (@Joint PX OX [] p r o)) (mkSeen u1 (kof u1) (@Joint PX OX cbytes p r o)).
Proof.
  eapply go_app; [apply (client_does [] (XcStart 0 rqc cbytes 0)); [reflexivity| |eexists; reflexivity|reflexivity]|].
  { apply WholeWit.ks; [reflexivity|cbn; repeat split; auto using WholeWit.always; exact textc|cbn; repeat split; exact textc]. }
  apply (client_does [XcStart 0 rqc cbytes 0] (XcWrite cbytes)); [reflexivity| |eexists; reflexivity|reflexivity].
  apply WholeWit.ks; [reflexivity|split; [left; reflexivity|exists []; vm_compute; reflexivity]|exists []; vm_compute; reflexivity].
Qed.
Lemma page_read (p : X.pst) r o : D.s_wire (X.p_n p) = ptext -> Go (mkSeen u1 (kof u1) (@Joint PX OX cbytes p r o)) (mkSeen u2 (kof u2) (@Joint PX OX cbytes p r o)).
Proof.
  intros W. assert (B : HFConn.Begins ptext (D.s_wire (X.p_n p))) by (exists []; rewrite app_nil_r; exact W).
  eapply go_app; [apply (client_does u1 (XcArrive ptext)); [reflexivity| |exact B|reflexivity]|].
  { apply WholeWit.ks; [reflexivity|split; [reflexivity|discriminate]|exact Logic.I]. }
  apply (client_does (u1 ++ [XcArrive ptext]) (XcRead 0 rsc 0 (len ptext) true MClosed)); [reflexivity| |exact B|reflexivity].
  apply WholeWit.ks; [reflexivity| |].
  - split; [left; reflexivity|]. exists rqc, [], CClose. split; [reflexivity|]. split; [exact readsc|]. split; vm_compute; reflexivity.
  - split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; lia|]. exists rqc, []. split; [reflexivity|vm_compute; reflexivity].
Qed.

(** ** The proxy *)
Definition cz : list Z := Eval vm_compute in D.octz cbytes.
Definition line0 : cst := D.start_in [] cz fresh0.
Definition line1 : cst := St (PEnd (ELine cz (RL.r_rc (line_call (CL.Cfg cz 0 0 RL.PNull 0 RL.fresh))))) fresh0 [] [].
(** The proxy's state, with a page [E], and [a] of it to be sent, [b] sent. *)
Definition gave (a b : bytes) (sh : bool) (k : D.ctl) (F : list D.oct_ev) : D.st := D.N (Some (D.Obj line1 false true true [] false false line0 None cz)) None a sh cz b false k [] [D.OutEv 0 true ptext D.Whole] F.
Definition px0 (n : D.st) (src : list (nat * option (nat * nat))) : X.pst := X.P n [] None src.
Definition kz : D.ctl := D.lingers (D.final NR.kr false (D.k_open NR.kr)).
Definition done : X.pst := px0 (gave [] ptext true kz [D.Closed]) [(0, None)].
Lemma px_does p p' o : Ps p p' -> D.covers_down (X.p_n p') cbytes -> X.p_cs p' = [] -> Go (mkSeen u1 (kof u1) (@Joint PX OX cbytes p [] o)) (mkSeen u1 (kof u1) (@Joint PX OX cbytes p' [] o)).
Proof.
  intros S C E. eapply GS; [apply G0|]. refine (FServer cw Ps Os (mkSeen u1 (kof u1) (@Joint PX OX cbytes p [] o)) (@Joint PX OX cbytes p' [] o) (JoProxy PX OX Nobody cbytes p [] o p' S C _)). cbn. unfold X.up_covers. rewrite E. exact Logic.I.
Qed.
Lemma side_does a b src o : D.side cdw a b -> D.covers_down b cbytes -> Go (mkSeen u1 (kof u1) (@Joint PX OX cbytes (px0 a src) [] o)) (mkSeen u1 (kof u1) (@Joint PX OX cbytes (px0 b src) [] o)).
Proof. intros S C. apply px_does; [|exact C|reflexivity]. refine (W.WBase _ _ _ _ (X.PSide _ _ _ _ _ _ _ S) _). intros _. exact (NgxProxyVersions.side_unheaded _ _ _ S). Qed.
Lemma cover (n : D.st) : D.s_got n = cz -> D.lost (D.s_octs n) = 0%Z -> D.covers_down n cbytes.
Proof. intros G L. split; [exists []; rewrite G; vm_compute; reflexivity|]. unfold D.read_to. rewrite G, L. vm_compute. discriminate. Qed.
Lemma refuses_it o : Go (mkSeen u1 (kof u1) (@Joint PX OX cbytes X.p0 [] o)) (mkSeen u1 (kof u1) (@Joint PX OX cbytes done [] o)).
Proof.
  assert (Nx : ptext <> []) by discriminate.
  assert (Rf : NR.refuses cdw line0 line1 400 false false) by (refine (NR.RfLine cdw (CL.Cfg cz 0 0 RL.PNull 0 RL.fresh) fresh0 [] [] _ _); vm_compute; discriminate).
  eapply go_app; [apply (side_does D.s0 (D.N (Some (D.Obj line0 false true false [] false false line0 None cz)) None [] false cz [] false D.c0 [] [] []) []); [|apply cover; reflexivity]|].
  { refine (D.NNew cdw None [] [] [] false D.c0 [] [] [] _ cz _ eq_refl). apply (D.StFirst cdw SpecRequestInit.new_request); [reflexivity|]. repeat split. }
  eapply go_app; [apply (px_does _ (px0 (gave ptext [] false NR.kr []) [(0, None)])); [|apply cover; reflexivity|reflexivity]|].
  { pose proof (NR.LRefuse cdw line0 line1 400 false false false line0 None cz None [] cz [] false [] [] [] ptext [] (RN.refuser 400) Rf (RN.refuser_ok 400 ltac:(lia)) eq_refl ltac:(cbn; lia) eq_refl ltac:(vm_compute; reflexivity) Nx ltac:(vm_compute; reflexivity)) as L. rewrite !app_nil_r in L.
    refine (W.WRefuse cdw (ReqLineStep.zs hostb) _ _ [] [] L _). intros (x & v & E & _ & P). injection E as <-. vm_compute in P. discriminate P. }
  eapply go_app; [apply (side_does _ (gave [] ptext false NR.kr [])); [|apply cover; reflexivity]|].
  { pose proof (D.NSend cdw (D.Obj line1 false true true [] false false line0 None cz) None ptext [] cz [] false NR.kr [] [D.OutEv 0 true ptext D.Whole] [] Nx) as Y. rewrite app_nil_r in Y. exact Y. }
  eapply go_app; [apply (side_does _ (gave [] ptext false (D.final NR.kr false (D.k_open NR.kr)) [])); [|apply cover; reflexivity]|].
  { apply D.NFinResp; [reflexivity|discriminate|discriminate]. }
  eapply go_app; [apply (side_does _ (gave [] ptext false kz [])); [|apply cover; reflexivity]|].
  { apply D.NLinger. reflexivity. }
  apply side_does; [apply D.NShut|apply cover; reflexivity].
Qed.
Definition over : seen := mkSeen u2 (kof u2) (@Joint PX OX cbytes done [] D.s0).
Lemma go_hist a b : Go a b -> front_start Ps Os a -> exists h M, fhist h M /\ h M = b.
Proof.
  intros R I. induction R as [|x y _ (h & M & H & <-) S]; [exists (fun _ => a), 0; split; [split; [exact I|intros k K; lia]|reflexivity]|]. exists (goes_on h M y), (Datatypes.S M). split; [exact (hist_on _ _ _ _ _ H S)|apply goes_last].
Qed.
Lemma page_history : exists h M, fhist h M /\ h M = over.
Proof.
  apply (go_hist (mkSeen [] (kof []) (@Joint PX OX [] X.p0 [] D.s0))).
  - eapply go_app; [apply first_out|]. eapply go_app; [apply refuses_it|]. apply page_read. reflexivity.
  - split; [reflexivity|]. split; [reflexivity|]. exists X.p0, D.s0. split; [reflexivity|]. split; [reflexivity|]. split; [|reflexivity]. split; [exists []; reflexivity|apply Z.le_refl].
Qed.
(** IV1311 *)
Theorem refused_client : exists h M, fhist h M /\ BDom cdw cdw hostb (h M) /\ let G := Both_all cw cdw cdw hostb h M in
  (G M (Got to_client 0 0 (len ptext) Complete true) /\ G M (Paired Down 0 0) /\ G M (SelfMade 0) /\ G M (Shuts to_client)) /\
  X.p_cs (jo_px (f_j (h M))) = [] /\ D.s_lives (X.p_n (jo_px (f_j (h M)))) = [] /\
  Did G (TRDesync.Made_at (to_client, 0) (from_client, 0)) /\ TRCommon.Core (Said G) /\ ~ TRUnits.Desync_u (Did G) (Took_all G) (Unsent_all G) /\
  TRDesync.Desync (fun d => Did G d \/ d = TRDesync.Used (to_client, 0) (xid Down 1)).
Proof.
  destruct page_history as (h & M & H & E). exists h, M. split; [exact H|]. assert (Do : BDom cdw cdw hostb (h M)) by (rewrite E; split; constructor). split; [exact Do|]. cbv zeta. set (G := Both_all cw cdw cdw hostb h M).
  assert (Uc : forall f, client_facts cw u2 (kof u2) f -> G M f) by (intros f X; left; split; [apply le_n|right; rewrite E; exact X]).
  assert (Us : forall f, wsays cdw cdw hostb (f_j over) f -> WUpto cdw cdw hostb (hj cdw cdw hostb h) M M f) by (intros f X; split; [apply le_n|unfold hj; rewrite E; exact X]).
  assert (Lf : forall f, WUpto cdw cdw hostb (hj cdw cdw hostb h) M M f -> G M f) by (intros f X; exact (f_all cw cdw cdw hostb h M H M f X)).
  assert (P0 : WUpto cdw cdw hostb (hj cdw cdw hostb h) M M (Put to_client 0 0 (len ptext) Complete true)) by (apply Us; vm_compute; reflexivity).
  assert (W0 : WUpto cdw cdw hostb (hj cdw cdw hostb h) M M (Written to_client (len ptext))) by (apply Us; apply le_n).
  assert (A0 : WUpto cdw cdw hostb (hj cdw cdw hostb h) M M (Answer Down 0 0)) by (apply Us; reflexivity).
  assert (Pc : G M (Put from_client 0 0 (0 + len cbytes) Complete true)) by (apply Uc; split; [reflexivity|]; split; [reflexivity|]; exists (rqc, cbytes, 0); repeat split).
  assert (Wc : G M (Written from_client 1)) by (apply Uc; cbn [client_facts]; vm_compute; lia).
  split; [split; [|split; [|split]]|].
  - apply Uc. left. split; [reflexivity|exists 0; reflexivity].
  - apply Uc. left. exists 0, (len ptext), true. reflexivity.
  - apply Lf, Us. left. reflexivity.
  - apply Lf, Us. reflexivity.
  - split; [rewrite E; reflexivity|]. split; [rewrite E; reflexivity|]. split; [|split; [exact (both_core cw cdw cdw hostb Ct Ct Nh Ex h M H Do)|split; [exact (both_safe cw cdw cdw hostb Ct Ct Nh Ex h M H Do)|]]].
    + destruct (both_looked cw cdw cdw hostb Ct Ct Nh Ex h M H Do M Down 0 0 _ _ _ P0) as (j & q & A & Md & _). assert (j = 0) as -> by (destruct A as (_ & A), A0 as (_ & A0); unfold wsays in A, A0; cbn [says] in A, A0; congruence).
      destruct (f_stands cw cdw cdw hostb Ct Ct Nh Ex h M H Do M Down 0 0 (or_introl eq_refl) A0) as (q0 & S).
      assert (q0 = 0) as ->. { destruct S as (k2 & z2 & g2 & f2 & S). pose proof (both_lined cw cdw cdw hostb Ct Ct Nh Ex h M H Do) as Ln. destruct (li_got _ Ln _ _ _ _ _ _ _ S) as [(_ & B)|(z3 & g3 & P3 & _)]; [destruct (B _ _ _ _ _ _ Pc)|]. exact (proj1 (li_start _ Ln _ _ _ _ _ _ _ _ _ _ _ _ P3 Pc)). }
      exact (D_made _ M Down 0 0 0 (len ptext) Complete true 0 (Lf _ A0) (Lf _ P0) S).
    + exact (both_checked cw cdw cdw hostb Ct Ct Nh Ex h M H Do M Down 0 0 0 (len ptext) true 0 1 M 0 _ 1 P0 W0 A0 ltac:(vm_compute; lia) ltac:(discriminate) Pc Wc ltac:(lia)).
Qed.
End WIT.
