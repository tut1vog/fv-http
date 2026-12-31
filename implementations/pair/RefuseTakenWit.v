(** * IV1388-IV1389 (file RefuseTakenWit): what the two pages were really
      taken from, on the two executions of [RefuseWit]

    - [own_page_real] (IV1388): the proxy refuses the request.  The client
      uses every octet of the page for request 0; each is on record as taken
      from nothing, and none was taken from anything;
    - [passed_page_real] (IV1389): the origin refuses the request without
      having read it all, and the proxy passes the page on.  Every octet is
      used for request 0; the first digit of the status code was really taken
      from an octet that came from the origin, and that is on record; and the
      origin made whatever any octet was really taken from for the upstream
      request that was sent for request 0.

    On both the record registers the program ([TRLinkReal.Registers]) and
    there is no desync in fact.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide NgxProxyOctets.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PairFacts PairSD PartRead Refused RefusedReads BothRefuse.
From IVPair Require Import PairLined ClientRun GoodText ClientOwn RefusedFacts RefusedLined RefusedStood JoinLined FrontRun RefusedPassed RefusedWhole PageAfter WideTwin WideLined WidePassed WideWhole ConnSide PledgeSame OneConn OverConn OverText OverNgx PartRun PartSeen PartFull PartText PartConn PartHeld RefuseRun RefuseConn RefuseTurn RefuseFirm RefuseSeen ConnDrawn PartLink RefuseNgx.
From FvHttp Require TRCommon TRUnits TROrigin TRRelay TRLink TRLinks TRMade1 TRPart1 TRHop TRDesync QARead QABound HFXInst HFXOctets.
From IVPair Require RefusedFrontWit WideFrontWit WholeWit RefusedWit PartWhole PairInst PairCover PartNgx ClientTold WholeConn ClientTexts.
From DMNgxProxy Require NgxProxyWide.
From IVDelta Require Import DeltaSerial.
From FvHttp Require TRLinkReal.
From IVPair Require Import RefuseWit TakenFrom RefuseTaken.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation cdw := DMNginx.NgxNormal.cdw.
Local Abbreviation hostb := PairRun.hostb.
Local Abbreviation Ct := PairRun.cdw_contracts.
Local Abbreviation Ex := RefusedWit.cdw_expecting.
Local Abbreviation Nh := RefusedWit.host_there.
Section WIT.
Variables (ro : rrole) (lv : level) (cc cu : ccfg) (sc su : scfg).
Hypotheses (Pc : c_persist cc = true /\ k_persist sc = true /\ k_lv sc = Must) (Pu : c_persist cu = true /\ k_persist su = true /\ k_lv su = Must).
Local Abbreviation cw := (WholeWit.cw ro lv).
Local Abbreviation Ws := (wide_steps cdw hostb).
Local Abbreviation Os := (refusing_steps cdw).
Local Abbreviation took h M := (real_took_b cw cdw cdw hostb h M tt).
(** IV1388 *)
Theorem own_page_real : exists h M qd, front_hist cw Ws Os h M /\ BDom cdw cdw hostb (h M) /\ Kept_b cdw cdw hostb h M cc cu sc su qd [] /\ refused_b cdw cdw hostb h M Down = true /\
  let EA := V.engine_part (rule_b cdw cdw hostb h M Down sc) cc sc in let EB := V.engine_part (rule_b cdw cdw hostb h M (Up 0) su) cu su in exists t : list (TRLink.jev EA EB),
    let r := real_b cw cdw cdw hostb EA EB (fun x => x) (fun x => x) h M t in
    TRLink.JRun EA EB t /\ TRLinkReal.Registers EA EB t r /\ ~ TRLinkReal.Real_desync EA EB r /\
    forall p, p < len WF.ptext -> V.Ptakes (TRLink.dn EA EB t) p 0 /\ TRLink.Rec_of EA EB t tt p (Some []) /\ forall u q, ~ took h M p u tt q.
Proof.
  destruct (proxy_refuses ro lv cc cu sc su Pc Pu) as (h & M & qd & H & Do & Ke & R1 & _ & Er & Us & _). exists h, M, qd. split; [exact H|]. split; [exact Do|]. split; [exact Ke|]. split; [exact R1|]. intros EA EB.
  destruct (both_registers cw cdw cdw hostb Ct Ct Nh Ex h M H Do cc cu sc su qd [] Ke) as (t & Rn & Rg & _ & Nr & S1 & _ & Rc & Sr). exists t. cbv zeta. split; [exact Rn|]. split; [exact Rg|]. split; [exact Nr|]. intros p Lp.
  pose proof (proj2 (shown_used _ _ _ _ _ _ _ _ _ _ _ _ _ S1) (Us p Lp)) as Tk. split; [exact Tk|].
  destruct (own_page cw cdw cdw hostb Ct h M H (refused_stops cw cdw cdw hostb Ct h M H R1)) as (l & e & El & _ & _ & _ & _ & Pg). rewrite Er in El, Pg.
  assert (l = []) as -> by (destruct l as [|x [|y l]]; [reflexivity|discriminate El|discriminate El]). assert (Tx : NgxFacts.texts [D.OutEv 0 true WF.ptext D.Whole] = WF.ptext) by exact (app_nil_r _). rewrite Tx in Pg. destruct (Pg p) as (T & N); [split; [apply Nat.le_0_l|exact Lp]|]. split; [|exact N].
  apply Rc. split; [|symmetry; exact T]. destruct (proj1 (Sr p 0 (Us p Lp))) as (l & Rl). exact (proj1 (proj1 (Rc _ _ _) Rl)).
Qed.
(** IV1389 *)
Theorem passed_page_real : exists h M qd qu, front_hist cw Ws Os h M /\ BDom cdw cdw hostb (h M) /\ Kept_b cdw cdw hostb h M cc cu sc su qd qu /\ refused_b cdw cdw hostb h M (Up 0) = true /\
  let EA := V.engine_part (rule_b cdw cdw hostb h M Down sc) cc sc in let EB := V.engine_part (rule_b cdw cdw hostb h M (Up 0) su) cu su in exists t : list (TRLink.jev EA EB),
    let r := real_b cw cdw cdw hostb EA EB (fun x => x) (fun x => x) h M t in
    TRLink.JRun EA EB t /\ TRLinkReal.Registers EA EB t r /\ ~ TRLinkReal.Real_desync EA EB r /\
    (exists q, took h M 9 0 tt q /\ exists l, TRLink.Rec_of EA EB t tt 9 (Some l) /\ In (0, (tt, q)) l) /\
    forall p, p < len RR.ptext -> V.Ptakes (TRLink.dn EA EB t) p 0 /\ forall u y q, took h M p u y q -> exists q' j,
      TRRelay.s_for (TRLink.g_side EB (TRLink.ups EA EB u t)) y q q' /\ TRRelay.s_deeds (TRLink.g_side EB (TRLink.ups EA EB u t)) (TRDesync.Asked q' j) /\ real_sent_b cw cdw cdw hostb h M u j (TROrigin.ClientRequest 0).
Proof.
  destruct (origin_refuses ro lv cc cu sc su Pc Pu) as (h & M & qd & qu & H & Do & Ke & _ & R2 & So & Er & Us & _). exists h, M, qd, qu. split; [exact H|]. split; [exact Do|]. split; [exact Ke|]. split; [exact R2|]. intros EA EB.
  destruct (both_registers cw cdw cdw hostb Ct Ct Nh Ex h M H Do cc cu sc su qd qu Ke) as (t & Rn & Rg & _ & Nr & S1 & _ & Rc & Sr). exists t. cbv zeta. split; [exact Rn|]. split; [exact Rg|]. split; [exact Nr|].
  assert (Tk : forall p, p < len RR.ptext -> V.Ptakes (TRLink.dn EA EB t) p 0) by (intros p Lp; exact (proj2 (shown_used _ _ _ _ _ _ _ _ _ _ _ _ _ S1) (Us p Lp))). split.
  2:{ intros p Lp. split; [exact (Tk p Lp)|exact (proj2 (Sr p 0 (Us p Lp)))]. }
  assert (L9 : 9 < len RR.ptext) by (vm_compute; lia). assert (Is : In (0, Some (0, 0)) (X.p_src (jo_px (WidePassed.hj cdw cdw hostb h M)))) by exact (proj2 (proj1 (made_from cw cdw cdw hostb h M H _ _ _ _) So)).
  destruct (passed_page cw cdw cdw hostb Ct h M H 0 0 0 Is) as (k & b & y & f & K & Ac & Hf). change (upto _ 0 + 9) with 9 in Ac. pose proof (account_says cw cdw cdw hostb Ct h M H _ _ _ _ _ _ K Ac) as Ay. rewrite Er in Ay.
  destruct Hf as [(q & ->)|(-> & _)]; [|exfalso; vm_compute in Ay; discriminate Ay]. assert (Rt : took h M 9 0 tt (b + q)).
  { split; [apply (shown_wrote cw cdw cdw hostb h M cc sc Down qd _ 10 S1); destruct (proj1 (Sr 9 0 (Us 9 L9))) as (l & Rl); exact (proj1 (proj1 (Rc _ _ _) Rl))|]. exists k, b, y, (Copy q), q. split; [exact K|]. split; [exact Ac|]. split; [left; reflexivity|reflexivity]. }
  exists (b + q). split; [exact Rt|]. exact (TRLinkReal.rg_took _ _ _ _ Rg tt 9 0 tt (b + q) Rt).
Qed.
End WIT.
