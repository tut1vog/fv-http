(** * DELTA-IV (B4): a witness

    - [passed_page_one]: the origin refuses a request that it has not read
      whole, and the proxy passes the page on ([RefuseWit.origin_refuses]).
      The one execution of [OneRegister] is there for it; the client uses the
      page for request 0, and an octet of it was really taken from an octet
      that nginx's own records say was made for the request that was sent
      for request 0.
    No axiom. *)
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
From IVPair Require Import RefuseWit.
From IVPair Require TakenFrom RefuseTaken.
From IVConn Require NgxBook NgxReal.
From IVWhole Require Import OneDomain OneConnUp OneRegister.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module RT := IVPair.RefuseTaken.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.

(** ** A page that was passed on *)
Local Abbreviation cdw := DMNginx.NgxNormal.cdw.
Local Abbreviation hostb := PairRun.hostb.
Local Abbreviation Ct := PairRun.cdw_contracts.
Local Abbreviation Exw := RefusedWit.cdw_expecting.
Local Abbreviation Nhw := RefusedWit.host_there.
Section WIT.
Variables (ro : rrole) (lv : level) (cc cu : ccfg) (sc su : scfg).
Hypotheses (Pc : c_persist cc = true /\ k_persist sc = true /\ k_lv sc = Must) (Pu : c_persist cu = true /\ k_persist su = true /\ k_lv su = Must).
Local Abbreviation cw := (WholeWit.cw ro lv).
Local Abbreviation Ws := (wide_steps cdw hostb).
Local Abbreviation Os := (refusing_steps cdw).
Theorem passed_page_one : exists h M qd, front_hist cw Ws Os h M /\ BDom cdw cdw hostb (h M) /\ Kept_down cdw cdw hostb h M cc sc qd /\ refused_b cdw cdw hostb h M (Up 0) = true /\
  let EA := V.engine_part (rule_b cdw cdw hostb h M Down sc) cc sc in let jM := jb cdw cdw hostb h M in
  exists (t : list (TRLink.jev EA up_engine)) (g : CB.snap), let r := real_one cw cdw cdw hostb h M cc sc g t in
    TRLink.JRun EA up_engine t /\ CB.shows (TRLink.ups EA up_engine 0 t) g /\ NgxBook.shown cdw cdw hostb jM g /\ TRLinkReal.Registers EA up_engine t r /\ ~ TRLinkReal.Real_desync EA up_engine r /\
    (forall p, p < len RR.ptext -> TRRelay.s_takes (TRLink.g_side EA (TRLink.dn EA up_engine t)) tt p 0) /\
    exists q a j, TRLinkReal.r_took r tt 9 0 tt q /\ NgxReal.nx_for cdw cdw hostb jM tt q (true, a) /\ On_wire (jo_px jM) j a /\ TRLinkReal.r_sent r 0 j (TROrigin.ClientRequest 0).
Proof.
  destruct (origin_refuses ro lv cc cu sc su Pc Pu) as (h & M & qd & qu & H & Do & Ke & _ & R2 & So & Er & Us & _). pose proof (kept_down _ _ _ _ _ _ _ _ _ _ _ Ke) as Kd.
  exists h, M, qd. split; [exact H|]. split; [exact Do|]. split; [exact Kd|]. split; [exact R2|]. intros EA jM.
  destruct (one_registers cw cdw cdw hostb Ct Ct Nhw Exw h M H Do cc sc qd Kd) as (t & g & Rn & Sh & Vw & _ & Rg & _ & Nr & S1 & Rc). exists t, g. cbv zeta. split; [exact Rn|]. split; [exact Sh|]. split; [exact Vw|]. split; [exact Rg|]. split; [exact Nr|].
  split; [intros p Lp; exact (proj2 (shown_used _ _ _ _ _ _ _ _ _ _ _ _ _ S1) (Us p Lp))|].
  assert (L9 : 9 < len RR.ptext) by (vm_compute; lia). assert (Is : In (0, Some (0, 0)) (X.p_src (jo_px (WidePassed.hj cdw cdw hostb h M)))) by exact (proj2 (proj1 (RT.made_from cw cdw cdw hostb h M H _ _ _ _) So)).
  destruct (RT.passed_page cw cdw cdw hostb Ct h M H 0 0 0 Is) as (k & b & y & f & K & Ac & Hf). change (upto _ 0 + 9) with 9 in Ac. pose proof (RT.account_says cw cdw cdw hostb Ct h M H _ _ _ _ _ _ K Ac) as Ay. rewrite Er in Ay.
  destruct Hf as [(q & ->)|(-> & _)]; [|exfalso; vm_compute in Ay; discriminate Ay].
  assert (Tk : RT.real_took_b cw cdw cdw hostb h M tt 9 0 tt (b + q)).
  { split; [|exists k, b, y, (IVPair.TakenFrom.Copy q), q; split; [exact K|]; split; [exact Ac|]; split; [left; reflexivity|reflexivity]].
    exact (proj1 (proj1 (one_real_source cw cdw cdw hostb Ct Ct Nhw Exw h M H Do cc sc qd 9 0 Kd (Us 9 L9)))). }
  destruct (proj2 (one_real_source cw cdw cdw hostb Ct Ct Nhw Exw h M H Do cc sc qd 9 0 Kd (Us 9 L9)) 0 (b + q) Tk) as (_ & a & j & F1 & W & Sf).
  exists (b + q), a, j. split; [exact Tk|]. split; [exact F1|]. split; [exact W|]. split; [reflexivity|]. split; [eauto|]. exists 0. auto.
Qed.
End WIT.
